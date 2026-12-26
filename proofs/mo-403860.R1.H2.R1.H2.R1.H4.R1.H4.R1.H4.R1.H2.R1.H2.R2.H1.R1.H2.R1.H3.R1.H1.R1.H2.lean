import OMAReductions.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R1_H3_R1_H1_R1
import Mathlib


-- Credit: @bigdegenenergy

open Turing StateTransition

namespace Linker

inductive Tape where
  | inp | out | rev | layout | scan | temp | offset | result
  | node | row | col | count | field | closeRev | spare
  | hit | found | budget | work | gas
  deriving DecidableEq

instance : Fintype Tape :=
  Fintype.ofList [.inp, .out, .rev, .layout, .scan, .temp, .offset, .result,
    .node, .row, .col, .count, .field, .closeRev, .spare, .hit, .found, .budget, .work, .gas]
    (by intro x; cases x <;> simp)

abbrev Mem := Tape → List Bool

def set (s : Mem) (k : Tape) (xs : List Bool) : Mem := Function.update s k xs

inductive Act where
  | skip
  | push (k : Tape) (b : Bool)
  | pop (k : Tape)
  | copy (k dst : Tape)
  | move (k dst : Tape)
  | seq (a b : Act)

def Act.run : Act → Mem → Mem
  | .skip, s => s
  | .push k b, s => set s k (b :: s k)
  | .pop k, s => set s k (s k).tail
  | .copy k dst, s => set s dst ((s k).headD false :: s dst)
  | .move k dst, s =>
    let t := set s k (s k).tail
    set t dst ((s k).headD false :: t dst)
  | .seq a b, s => b.run (a.run s)

abbrev Stmt (L : Type) := TM2.Stmt (fun _ : Tape => Bool) L (Option Bool)

def Act.emit {L : Type} : Act → Stmt L → Stmt L
  | .skip, q => q
  | .push k b, q => .push k (fun _ => b) q
  | .pop k, q => .pop k (fun v _ => v) q
  | .copy k dst, q => .peek k (fun _ x => x) (.push dst (fun x => x.getD false) q)
  | .move k dst, q => .pop k (fun _ x => x) (.push dst (fun x => x.getD false) q)
  | .seq a b, q => a.emit (b.emit q)

theorem Act.emit_correct {L : Type} (a : Act) (q : Stmt L)
    (f : Mem → TM2.Cfg (fun _ : Tape => Bool) L (Option Bool))
    (hq : ∀ v s, TM2.stepAux q v s = f s) (v : Option Bool) (s : Mem) :
    TM2.stepAux (a.emit q) v s = f (a.run s) := by
  induction a generalizing q f v s with
  | seq a b ha hb =>
    exact ha (b.emit q) (fun s => f (b.run s)) (fun v s => hb q f hq v s) v s
  | skip | push | pop =>
    simp only [Act.emit, Act.run, TM2.stepAux.eq_1, TM2.stepAux.eq_3, set]
    apply hq
  | copy | move =>
    simp only [Act.emit, Act.run, TM2.stepAux.eq_1, TM2.stepAux.eq_2, TM2.stepAux.eq_3, set]
    rw [hq, List.headD_eq_head?_getD]

inductive Test where
  | empty (k : Tape)
  | top (k : Tape)
  | neg (a : Test)
  | and (a b : Test)

def Test.run : Test → Mem → Bool
  | .empty k, s => (s k).isEmpty
  | .top k, s => (s k).headD false
  | .neg a, s => !(a.run s)
  | .and a b, s => a.run s && b.run s

def Test.emit {L : Type} : Test → Stmt L → Stmt L → Stmt L
  | .empty k, p, q => .peek k (fun _ x => x) (.branch Option.isNone p q)
  | .top k, p, q => .peek k (fun _ x => x) (.branch (fun x => x.getD false) p q)
  | .neg a, p, q => a.emit q p
  | .and a b, p, q => a.emit (b.emit p q) q

theorem Test.emit_correct {L : Type} (t : Test) (p q : Stmt L)
    (f g : Mem → TM2.Cfg (fun _ : Tape => Bool) L (Option Bool))
    (hp : ∀ v s, TM2.stepAux p v s = f s)
    (hq : ∀ v s, TM2.stepAux q v s = g s) (v : Option Bool) (s : Mem) :
    TM2.stepAux (t.emit p q) v s = if t.run s then f s else g s := by
  induction t generalizing p q f g v s with
  | empty k =>
    simp only [Test.emit, Test.run, TM2.stepAux.eq_2, TM2.stepAux.eq_5, hp, hq]
    simp [Bool.cond_eq_ite]
  | top k =>
    simp only [Test.emit, Test.run, TM2.stepAux.eq_2, TM2.stepAux.eq_5, hp, hq]
    simp [Bool.cond_eq_ite]
  | neg a ih =>
    rw [Test.emit, ih q p g f hq hp, Test.run]
    cases a.run s <;> rfl
  | and a b ia ib =>
    rw [Test.emit, ia (b.emit p q) q (fun s => if b.run s then f s else g s) g
      (fun v s => ib p q f g hp hq v s) hq, Test.run]
    cases a.run s <;> rfl

inductive Code where
  | act (a : Act)
  | seq (p q : Code)
  | branch (t : Test) (p q : Code)
  | loop (t : Test) (p : Code)



inductive Run : Code → Mem → Mem → Nat → Prop where
  | act (a s) : Run (.act a) s (a.run s) 1
  | seq : Run p s u m → Run q u v n → Run (.seq p q) s v (m + n)
  | yes : t.run s = true → Run p s u n → Run (.branch t p q) s u (n + 1)
  | no : t.run s = false → Run q s u n → Run (.branch t p q) s u (n + 1)
  | done : t.run s = false → Run (.loop t p) s s 1
  | more : t.run s = true → Run p s u m → Run (.loop t p) u v n →
      Run (.loop t p) s v (m + n + 1)

inductive Instr where
  | act (a : Act) (next : Nat)
  | branch (t : Test) (yes no : Nat)
  | halt

def Code.size : Code → Nat
  | .act _ => 1
  | .seq p q => p.size + q.size
  | .branch _ p q => 1 + p.size + q.size
  | .loop _ p => 1 + p.size

theorem Code.size_pos (p : Code) : 0 < p.size := by
  induction p <;> simp [Code.size, *] <;> omega

def Code.asm : Code → Nat → Nat → List Instr
  | .act a, _, next => [.act a next]
  | .seq p q, base, next =>
    p.asm base (base + p.size) ++ q.asm (base + p.size) next
  | .branch t p q, base, next =>
    .branch t (base + 1) (base + 1 + p.size) ::
      (p.asm (base + 1) next ++ q.asm (base + 1 + p.size) next)
  | .loop t p, base, next =>
    .branch t (base + 1) next :: p.asm (base + 1) base

theorem Code.asm_length (p : Code) (base next : Nat) :
    (p.asm base next).length = p.size := by
  induction p generalizing base next <;> simp [Code.asm, Code.size, *] <;> omega

def Slice (P : List Instr) (p : Code) (base next : Nat) : Prop :=
  ∃ pre post, pre.length = base ∧ P = pre ++ p.asm base next ++ post

theorem Slice.start_le {P p base next} (h : Slice P p base next) :
    base + Code.size p ≤ List.length P := by
  obtain ⟨pre, post, hpre, rfl⟩ := h
  simp only [List.length_append, Code.asm_length, hpre]
  omega

def Code.first : Code → Nat → Nat → Instr
  | .act a, _, next => .act a next
  | .seq p _, base, _ => p.first base (base + p.size)
  | .branch t p _, base, _ => .branch t (base + 1) (base + 1 + p.size)
  | .loop t _, base, next => .branch t (base + 1) next

theorem Code.head_asm (p : Code) (base next : Nat) :
    (p.asm base next).head? = some (p.first base next) := by
  induction p generalizing base next with
  | seq p q hp _ =>
    rw [Code.asm, List.head?_append, hp]
    rfl
  | _ => rfl

theorem Slice.first {P p base next} (h : Slice P p base next) :
    P[base]? = some (p.first base next) := by
  obtain ⟨pre, post, hp, rfl⟩ := h
  rw [List.append_assoc, List.getElem?_append_right (by omega), ← hp,
    Nat.sub_self, ← List.head?_eq_getElem?, List.head?_append, Code.head_asm]
  rfl

theorem Slice.seq_left {P p q base next} (h : Slice P (.seq p q) base next) :
    Slice P p base (base + p.size) := by
  obtain ⟨pre, post, hp, rfl⟩ := h
  exact ⟨pre, q.asm (base + p.size) next ++ post, hp, by simp [Code.asm, List.append_assoc]⟩

theorem Slice.seq_right {P p q base next} (h : Slice P (.seq p q) base next) :
    Slice P q (base + p.size) next := by
  obtain ⟨pre, post, hp, rfl⟩ := h
  exact ⟨pre ++ p.asm base (base + p.size), post, by simp [hp, Code.asm_length],
    by simp [Code.asm, List.append_assoc]⟩

theorem Slice.branch_left {P t p q base next} (h : Slice P (.branch t p q) base next) :
    Slice P p (base + 1) next := by
  obtain ⟨pre, post, hp, rfl⟩ := h
  exact ⟨pre ++ [.branch t (base + 1) (base + 1 + p.size)],
    q.asm (base + 1 + p.size) next ++ post, by simp [hp],
    by simp [Code.asm, List.append_assoc]⟩

theorem Slice.branch_right {P t p q base next} (h : Slice P (.branch t p q) base next) :
    Slice P q (base + 1 + p.size) next := by
  obtain ⟨pre, post, hp, rfl⟩ := h
  exact ⟨pre ++ [.branch t (base + 1) (base + 1 + p.size)] ++ p.asm (base + 1) next,
    post, by simp [hp, Code.asm_length] <;> omega, by simp [Code.asm, List.append_assoc]⟩

theorem Slice.loop_body {P t p base next} (h : Slice P (.loop t p) base next) :
    Slice P p (base + 1) base := by
  obtain ⟨pre, post, hp, rfl⟩ := h
  exact ⟨pre ++ [.branch t (base + 1) next], post, by simp [hp],
    by simp [Code.asm, List.append_assoc]⟩

end Linker

namespace Linker

def pc (P : List Instr) (n : Nat) : Fin (P.length + 1) :=
  ⟨min n P.length, by omega⟩

def go (P : List Instr) (n : Nat) : Stmt (Fin (P.length + 1)) :=
  .load (fun _ => none) (.goto (fun _ => pc P n))

def translated (P : List Instr) : Instr → Stmt (Fin (P.length + 1))
  | .act a n => a.emit (go P n)
  | .branch t j k => t.emit (go P j) (go P k)
  | .halt => .load (fun _ => none) .halt

abbrev machine (P : List Instr) : FinTM2 where
  K := Tape
  k₀ := .inp
  k₁ := .out
  Γ _ := Bool
  Λ := Fin (P.length + 1)
  main := pc P 0
  σ := Option Bool
  initialState := none
  m l := translated P (P[l.val]?.getD .halt)

def cfg (P : List Instr) (l : Nat) (s : Mem) : (machine P).Cfg :=
  ⟨some (pc P l), none, s⟩

theorem one_act {P base next s a} (h : P[base]? = some (.act a next)) :
    (machine P).step (cfg P base s) = some (cfg P next (a.run s)) := by
  obtain ⟨hb, _⟩ := List.getElem?_eq_some_iff.mp h
  have hmin : min base P.length = base := min_eq_left (by omega)
  change some (TM2.stepAux (translated P (P[min base P.length]?.getD .halt)) none s) = _
  rw [hmin, h]
  simp only [Option.getD_some, translated]
  rw [Act.emit_correct a (go P next) (fun s => cfg P next s) (by intros; rfl)] <;> rfl

theorem one_branch {P base j k s t} (h : P[base]? = some (.branch t j k)) :
    (machine P).step (cfg P base s) = some (cfg P (if t.run s then j else k) s) := by
  obtain ⟨hb, _⟩ := List.getElem?_eq_some_iff.mp h
  have hmin : min base P.length = base := min_eq_left (by omega)
  change some (TM2.stepAux (translated P (P[min base P.length]?.getD .halt)) none s) = _
  rw [hmin, h]
  simp only [Option.getD_some, translated]
  rw [Test.emit_correct t (go P j) (go P k) (fun s => cfg P j s) (fun s => cfg P k s)
    (by intros; rfl) (by intros; rfl)]
  split <;> (simp_all <;> rfl)

def stepOnce {σ : Type} {f : σ → Option σ} {x y : σ} (h : f x = some y) :
    EvalsToInTime f x (some y) 1 :=
  ⟨⟨1, h⟩, le_rfl⟩

def join {σ : Type} {f : σ → Option σ} {x y : σ} {z : Option σ} {m n : Nat}
    (a : EvalsToInTime f x (some y) m) (b : EvalsToInTime f y z n) :
    EvalsToInTime f x z (m + n) :=
  ⟨EvalsTo.trans f x y z a.toEvalsTo b.toEvalsTo,
    by have ha := a.steps_le_m; have hb := b.steps_le_m; simp only [EvalsTo.trans]; omega⟩

theorem Run.sim {P p s u n base next} (r : Run p s u n) (h : Slice P p base next) :
    Nonempty (EvalsToInTime (machine P).step (cfg P base s) (some (cfg P next u)) n) := by
  induction r generalizing base next with
  | act a s =>
    exact ⟨stepOnce (one_act h.first)⟩
  | seq _ _ ha hb =>
    obtain ⟨a⟩ := ha h.seq_left
    obtain ⟨b⟩ := hb h.seq_right
    exact ⟨join a b⟩
  | @yes t st p u n q ht _ ih =>
    obtain ⟨r⟩ := ih h.branch_left
    have he := one_branch (s := st) h.first
    simp only [ht, if_true] at he
    exact ⟨Nat.add_comm 1 _ ▸ join (stepOnce he) r⟩
  | @no t st q u n p ht _ ih =>
    obtain ⟨r⟩ := ih h.branch_right
    have he := one_branch (s := st) h.first
    simp only [ht, Bool.false_eq_true, if_false] at he
    exact ⟨Nat.add_comm 1 _ ▸ join (stepOnce he) r⟩
  | @done t p st ht =>
    have he := one_branch (s := st) h.first
    simp only [ht, Bool.false_eq_true, if_false] at he
    exact ⟨stepOnce he⟩
  | @more t st p u m v n ht _ _ ha hb =>
    obtain ⟨a⟩ := ha h.loop_body
    obtain ⟨b⟩ := hb h
    have he := one_branch (s := st) h.first
    simp only [ht, if_true] at he
    exact ⟨Nat.add_comm _ 1 ▸ join (stepOnce he) (join a b)⟩

end Linker

namespace Linker

def Exec (p : Code) (s u : Mem) (bound : Nat) : Prop :=
  ∃ n ≤ bound, Run p s u n

theorem Exec.mono (h : Exec p s u n) (hle : n ≤ m) : Exec p s u m := by
  obtain ⟨k, hk, r⟩ := h
  exact ⟨k, hk.trans hle, r⟩

theorem Exec.act (a : Act) (s : Mem) : Exec (.act a) s (a.run s) 1 :=
  ⟨1, le_rfl, .act a s⟩

theorem Exec.seq (ha : Exec p s u m) (hb : Exec q u v n) :
    Exec (.seq p q) s v (m + n) := by
  obtain ⟨i, hi, ra⟩ := ha
  obtain ⟨j, hj, rb⟩ := hb
  exact ⟨i + j, Nat.add_le_add hi hj, ra.seq rb⟩

theorem Exec.yes (ht : t.run s = true) (h : Exec p s u n) :
    Exec (.branch t p q) s u (n + 1) := by
  obtain ⟨k, hk, r⟩ := h
  exact ⟨k + 1, Nat.add_le_add_right hk 1, .yes ht r⟩

theorem Exec.no (ht : t.run s = false) (h : Exec q s u n) :
    Exec (.branch t p q) s u (n + 1) := by
  obtain ⟨k, hk, r⟩ := h
  exact ⟨k + 1, Nat.add_le_add_right hk 1, .no ht r⟩

theorem Exec.done (ht : t.run s = false) : Exec (.loop t p) s s 1 :=
  ⟨1, le_rfl, .done ht⟩

theorem Exec.more (ht : t.run s = true) (hp : Exec p s u m) (h : Exec (.loop t p) u v n) :
    Exec (.loop t p) s v (m + n + 1) := by
  obtain ⟨i, hi, ra⟩ := hp
  obtain ⟨j, hj, rb⟩ := h
  exact ⟨i + j + 1, by omega, .more ht ra rb⟩

theorem set_set (s : Mem) (k : Tape) (a b : List Bool) : set (set s k a) k b = set s k b := by
  apply Function.update_idem

theorem set_self (s : Mem) (k : Tape) : set s k (s k) = s :=
  Function.update_eq_self k s

theorem set_comm (s : Mem) {i j : Tape} (h : i ≠ j) (x y : List Bool) :
    set (set s i x) j y = set (set s j y) i x := by
  apply Function.update_comm
  exact h

def transfer (a b : Tape) : Code :=
  .loop (.neg (.empty a)) (.act (.move a b))

def clear (a : Tape) : Code :=
  .loop (.neg (.empty a)) (.act (.pop a))

def duplicate (a b tmp : Tape) : Code :=
  .seq (transfer a tmp)
    (.loop (.neg (.empty tmp)) (.act (.seq (.copy tmp b) (.move tmp a))))

def countBits (n : Nat) : List Bool := List.replicate n true

def unary (a b : Tape) : Code :=
  .seq (.loop (.top a) (.act (.seq (.pop a) (.push b true)))) (.act (.pop a))

def unaryKeep (a b : Tape) : Code :=
  .seq (.loop (.top a) (.act (.move a b))) (.act (.move a b))

theorem transfer_exec {a b : Tape} (hab : a ≠ b) (s : Mem) :
    Exec (transfer a b) s (set (set s a []) b ((s a).reverse ++ s b))
      (2 * (s a).length + 1) := by
  generalize hx : s a = xs
  induction xs generalizing s with
  | nil =>
    have he : set (set s a []) b ([].reverse ++ s b) = s := by
      have hbase : set s a [] = s := by rw [← hx, set_self]
      rw [hbase, List.reverse_nil, List.nil_append, set_self]
    rw [he]
    exact Exec.done (by simp [Test.run, hx])
  | cons x xs ih =>
    have hstep : Act.run (.move a b) s = set (set s a xs) b (x :: s b) := by
      simp [Act.run, hx, set, Function.update_of_ne hab.symm]
    have hs : (set (set s a xs) b (x :: s b)) a = xs := by
      simp [set, Function.update_of_ne hab]
    have hr := ih (set (set s a xs) b (x :: s b)) hs
    have he :
        set (set (set (set s a xs) b (x :: s b)) a []) b (xs.reverse ++ (set (set s a xs) b (x :: s b)) b) =
          set (set s a []) b ((x :: xs).reverse ++ s b) := by
      rw [set_comm (set s a xs) hab.symm, set_set, set_set]
      simp [set, List.reverse_cons, List.append_assoc]
    rw [he] at hr
    have hp := Exec.act (.move a b) s
    rw [hstep] at hp
    exact (Exec.more (by simp [Test.run, hx]) hp hr).mono (by simp only [List.length_cons]; omega)

theorem clear_exec (a : Tape) (s : Mem) :
    Exec (clear a) s (set s a []) (2 * (s a).length + 1) := by
  generalize hx : s a = xs
  induction xs generalizing s with
  | nil =>
    rw [show set s a [] = s by rw [← hx, set_self]]
    exact Exec.done (t := .neg (.empty a)) (by simp [Test.run, hx])
  | cons x xs ih =>
    have hstep : Act.run (.pop a) s = set s a xs := by simp [Act.run, hx]
    have hr := ih (set s a xs) (by simp [set])
    rw [set_set] at hr
    have hp := Exec.act (.pop a) s
    rw [hstep] at hp
    exact (Exec.more (by simp [Test.run, hx]) hp hr).mono (by simp only [List.length_cons]; omega)

theorem unary_loop_exec {a b : Tape} (hab : a ≠ b) (s : Mem) (n : Nat)
    (xs : List Bool) (hs : s a = countBits n ++ false :: xs) :
    Exec (.loop (.top a) (.act (.seq (.pop a) (.push b true)))) s
      (set (set s a (false :: xs)) b (countBits n ++ s b)) (2 * n + 1) := by
  induction n generalizing s with
  | zero =>
    have ht : s a = false :: xs := by simpa [countBits] using hs
    rw [show set (set s a (false :: xs)) b (countBits 0 ++ s b) = s by
      simp [← ht, set_self, countBits]]
    exact Exec.done (by simp [Test.run, ht])
  | succ n ih =>
    have ht : s a = true :: (countBits n ++ false :: xs) := by
      simpa [countBits, List.replicate_succ] using hs
    have hstep : Act.run (.seq (.pop a) (.push b true)) s =
        set (set s a (countBits n ++ false :: xs)) b (true :: s b) := by
      simp [Act.run, ht, set, Function.update_of_ne hab.symm]
    let u := set (set s a (countBits n ++ false :: xs)) b (true :: s b)
    have hu : u a = countBits n ++ false :: xs := by
      simp [u, set, Function.update_of_ne hab]
    have hr := ih u hu
    have he :
        set (set u a (false :: xs)) b (countBits n ++ u b) =
          set (set s a (false :: xs)) b (countBits (n + 1) ++ s b) := by
      dsimp only [u]
      rw [set_comm (set s a _) hab.symm, set_set, set_set]
      simp [set, countBits, List.replicate_succ', List.append_assoc]
    rw [he] at hr
    have hp := Exec.act (.seq (.pop a) (.push b true)) s
    rw [hstep] at hp
    exact (Exec.more (by simp [Test.run, ht]) hp hr).mono (by omega)

theorem unary_exec {a b : Tape} (hab : a ≠ b) (s : Mem) (n : Nat)
    (xs : List Bool) (hs : s a = countBits n ++ false :: xs) :
    Exec (unary a b) s (set (set s a xs) b (countBits n ++ s b)) (2 * n + 2) := by
  have h := unary_loop_exec hab s n xs hs
  let u := set (set s a (false :: xs)) b (countBits n ++ s b)
  have he : Act.run (.pop a) u = set (set s a xs) b (countBits n ++ s b) := by
    simp only [Act.run, u, show (set (set s a (false :: xs)) b (countBits n ++ s b)) a = false :: xs by
      simp [set, Function.update_of_ne hab], List.tail_cons]
    rw [set_comm (set s a _) hab.symm, set_set]
  have hstep := Exec.act (.pop a) u
  rw [he] at hstep
  exact h.seq hstep

end Linker

open private natE from OMAReductions.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1
open private Sign Address addressBits Cell Cell.literal Cell.copy Cell.mul
  Out Out.literal Out.test listBits cellBits outBits
  from OMAReductions.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R1
open private Shape rowIndex locate refAt slots VM.Op VM.Op.save VM.Op.saveA VM.Op.saveProduct
  VM.Op.shift VM.Op.restore VM.Op.readA VM.Op.readB VM.Op.zeroA VM.Op.zeroB VM.Op.emit VM.Op.test
  VM.opCode from OMAReductions.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R1_H3_R1
open private Event Event.cell Event.close Event.emit streamBits eventBits
  Repetition recordBits wordBits wordOf wordOf_correct once readSlot cellRecords outputRecords resolve
  from OMAReductions.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R1_H3_R1_H1_R1

namespace Linker

def nonempty (t : Tape) : Test := .neg (.empty t)

def both (a b : Tape) : Test := .and (nonempty a) (nonempty b)

def pieces : List Code → Code
  | [] => .act .skip
  | [p] => p
  | p :: q :: ps => .seq p (pieces (q :: ps))

def actions : List Act → Act
  | [] => .skip
  | [a] => a
  | a :: b :: as => .seq a (actions (b :: as))

def dropAct (k : Tape) : Nat → Act
  | 0 => .skip
  | n + 1 => .seq (.pop k) (dropAct k n)

def word (o : VM.Op) : Act :=
  actions ((VM.opCode o).map (Act.push .rev))

def emitOnce (o : VM.Op) : Act :=
  actions [word o, .push .rev true, .push .rev false]

def dupUnary (a b c : Tape) : Code :=
  .seq (.loop (.top a) (.act (actions [.copy a b, .move a c]))) (.act (.move a c))

def shapeBits (s : Shape) : List Bool :=
  natE s.1 ++ listBits natE s.2

def layoutBits (l : List Shape) : List Bool := l.flatMap shapeBits

def closeCode : Code :=
  pieces [.act (dropAct .inp 2), unaryKeep .inp .closeRev,
    dupUnary .inp .count .closeRev,
    .loop (nonempty .count) (.seq (.act (.pop .count)) (unaryKeep .inp .closeRev)),
    transfer .closeRev .layout, clear .offset]

def cmpNode : Code :=
  pieces [unary .scan .field,
    .loop (both .node .field) (.act (actions [.move .node .spare, .pop .field])),
    .branch (.and (.empty .node) (.empty .field)) (.act (.push .hit true)) (.act .skip),
    transfer .spare .node, clear .field]

def scanRow : Code :=
  pieces [.loop (both .row .count)
      (.seq (.act (actions [.pop .row, .pop .count])) (unary .scan .result)),
    .branch (nonempty .count)
      (pieces [unary .scan .field,
        .loop (both .col .field) (.act (actions [.move .col .result, .pop .field])),
        .branch (.and (.empty .col) (nonempty .field)) (.act (.push .found true)) (.act .skip)])
      (.act .skip)]

def scanBlock : Code :=
  pieces [cmpNode, unary .scan .count,
    .branch (nonempty .hit) scanRow
      (.loop (nonempty .count) (.seq (.act (.pop .count)) (unary .scan .result)))]

def clears : List Tape → Code
  | [] => .act .skip
  | k :: ks => .seq (clear k) (clears ks)

def seekCleanup : List Tape := [.scan, .node, .row, .col, .count, .field, .hit]

def loadKey : Code :=
  pieces [unary .inp .node, unary .inp .row, unary .inp .col]

def scanLoop : Code := .loop (.and (nonempty .scan) (.empty .hit)) scanBlock

def lookupCode (cell : Bool) : Code :=
  pieces [loadKey, (if cell then duplicate .offset .result .temp else .act .skip),
    duplicate .layout .scan .temp, scanLoop, clears seekCleanup]

def pushResult (a : Bool) : Code :=
  .branch (nonempty .found)
    (pieces [.act (actions [.pop .found, word VM.Op.shift]),
      duplicate .result .rev .temp,
      .act (actions [.push .rev false, emitOnce (if a then VM.Op.readA else VM.Op.readB), word VM.Op.restore]),
      transfer .result .rev, .act (.push .rev false)])
    (pieces [clear .result, .act (emitOnce (if a then VM.Op.zeroA else VM.Op.zeroB))])

def readCode (a cell : Bool) : Code :=
  .seq (lookupCode cell) (pushResult a)

def isBit (k : Tape) (b : Bool) : Test := if b then .top k else .neg (.top k)

def outCode : Code :=
  .seq (.act (dropAct .inp 2))
    (.branch (.top .inp)
      (.seq (.act (.pop .inp))
        (.branch (.top .inp)
          (.seq (.act (.pop .inp)) (.seq (readCode true false) (.act (emitOnce (VM.Op.test true)))))
          (.seq (.act (.pop .inp)) (.seq (readCode true false) (.act (emitOnce (VM.Op.test false)))))))
      (.seq (.act (.pop .inp))
        (.branch (.top .inp)
          (.act (actions [.pop .inp, emitOnce (VM.Op.emit true)]))
          (.act (actions [.pop .inp, emitOnce (VM.Op.emit false)])))))

def cellCode : Code :=
  .seq (.act (dropAct .inp 2))
    (.seq
      (.branch (.top .inp)
        (.seq (.act (.pop .inp))
          (.branch (.top .inp)
            (pieces [.act (.pop .inp), readCode true true, readCode false true,
              .act (emitOnce VM.Op.saveProduct)])
            (pieces [.act (.pop .inp), readCode true true, .act (emitOnce VM.Op.saveA)])))
        (.seq (.act (.pop .inp))
          (.branch (.top .inp)
            (.seq (.act (.pop .inp))
              (.branch (.top .inp)
                (.act (actions [.pop .inp, emitOnce (VM.Op.save (some true))]))
                (.act (actions [.pop .inp, emitOnce (VM.Op.save (some false))]))))
            (.act (actions [dropAct .inp 2, emitOnce (VM.Op.save none)])))))
      (.act (.push .offset true)))

def eventCode : Code :=
  .branch (.top .inp) outCode
    (.seq (.act (.move .inp .temp))
      (.branch (.top .inp)
        (.seq (.act (.move .temp .inp)) closeCode)
        (.seq (.act (.move .temp .inp)) cellCode)))

def linkCode : Code :=
  .loop (nonempty .inp) eventCode

end Linker

namespace Linker

theorem loop_exec {p : Code} {t : Test} (st : Nat → Mem) (budget n : Nat)
    (h0 : t.run (st 0) = false)
    (hstep : ∀ i < n, t.run (st (i + 1)) = true ∧ Exec p (st (i + 1)) (st i) budget) :
    Exec (.loop t p) (st n) (st 0) ((budget + 1) * n + 1) := by
  induction n with
  | zero => simpa using (Exec.done (p := p) h0)
  | succ n ih =>
    obtain ⟨ht, hp⟩ := hstep n (by omega)
    have hr := ih (fun i hi => hstep i (by omega))
    exact (Exec.more ht hp hr).mono (by rw [Nat.mul_succ]; omega)

theorem dup_restore_exec {a b tmp : Tape} (hab : a ≠ b) (hat : a ≠ tmp) (hbt : b ≠ tmp)
    (s : Mem) :
    Exec (.loop (.neg (.empty tmp)) (.act (.seq (.copy tmp b) (.move tmp a))))
      s (set (set (set s tmp []) a ((s tmp).reverse ++ s a)) b ((s tmp).reverse ++ s b))
      (2 * (s tmp).length + 1) := by
  generalize hx : s tmp = xs
  induction xs generalizing s with
  | nil =>
    have he : set (set (set s tmp []) a ([].reverse ++ s a)) b ([].reverse ++ s b) = s := by
      have hbase : set s tmp [] = s := by rw [← hx, set_self]
      simp only [hbase, List.reverse_nil, List.nil_append, set_self]
    rw [he]
    exact Exec.done (by simp [Test.run, hx])
  | cons x xs ih =>
    let u := set (set (set s tmp xs) a (x :: s a)) b (x :: s b)
    have he : Act.run (.seq (.copy tmp b) (.move tmp a)) s = u := by
      simp only [Act.run, u, hx, List.headD_cons]
      simp only [show set s b (x :: s b) tmp = s tmp by
        simp [set, Function.update_of_ne hbt.symm], hx, List.tail_cons]
      have ha : set (set s b (x :: s b)) tmp xs a = s a := by
        simp [set, Function.update_of_ne hat, Function.update_of_ne hab]
      rw [ha, set_comm s hbt, set_comm (set s tmp xs) hab.symm]; rfl
    have hu : u tmp = xs := by
      simp [u, set, Function.update_of_ne hat.symm, Function.update_of_ne hbt.symm]
    have hr := ih u hu
    have hf :
        set (set (set u tmp []) a (xs.reverse ++ u a)) b (xs.reverse ++ u b) =
        set (set (set s tmp []) a ((x :: xs).reverse ++ s a)) b ((x :: xs).reverse ++ s b) := by
      have ha : u a = x :: s a := by simp [u, set, Function.update_of_ne hab]
      have hb : u b = x :: s b := by simp [u, set]
      rw [ha, hb]
      dsimp only [u]
      rw [set_comm (set (set s tmp xs) a _) hbt, set_comm (set s tmp xs) hat, set_set,
        set_comm (set (set s tmp []) a _) hab.symm, set_set, set_set]
      simp [List.reverse_cons, List.append_assoc]
    rw [hf] at hr
    have hp := Exec.act (.seq (.copy tmp b) (.move tmp a)) s
    rw [he] at hp
    exact (Exec.more (by simp [Test.run, hx]) hp hr).mono (by simp only [List.length_cons]; omega)

theorem duplicate_exec {a b tmp : Tape} (hab : a ≠ b) (hat : a ≠ tmp) (hbt : b ≠ tmp)
    (s : Mem) (ht : s tmp = []) :
    Exec (duplicate a b tmp) s (set s b (s a ++ s b)) (4 * (s a).length + 2) := by
  let u := set (set s a []) tmp ((s a).reverse ++ s tmp)
  have h1 : Exec (transfer a tmp) s u (2 * (s a).length + 1) := transfer_exec hat s
  have h2 := dup_restore_exec hab hat hbt u
  have hA : u a = [] := by simp [u, set, Function.update_of_ne hat]
  have hB : u b = s b := by simp [u, set, Function.update_of_ne hab.symm, Function.update_of_ne hbt]
  have hT : u tmp = (s a).reverse := by simp [u, set, ht]
  rw [hA, hB, hT, List.reverse_reverse, List.append_nil, List.length_reverse] at h2
  have hnorm : set (set (set u tmp []) a (s a)) b (s a ++ s b) = set s b (s a ++ s b) := by
    dsimp only [u]
    rw [set_set, set_comm s hat, ← ht, set_self, set_set, set_self]
  rw [hnorm] at h2
  exact (h1.seq h2).mono (by omega)

theorem unaryKeep_loop {a b : Tape} (hab : a ≠ b) (s : Mem) (n : Nat) (xs : List Bool)
    (hs : s a = countBits n ++ false :: xs) :
    Exec (.loop (.top a) (.act (.move a b))) s
      (set (set s a (false :: xs)) b (countBits n ++ s b)) (2 * n + 1) := by
  induction n generalizing s with
  | zero =>
    have ht : s a = false :: xs := by simpa [countBits] using hs
    rw [show set (set s a (false :: xs)) b (countBits 0 ++ s b) = s by
      simp [← ht, set_self, countBits]]
    exact Exec.done (by simp [Test.run, ht])
  | succ n ih =>
    have ht : s a = true :: (countBits n ++ false :: xs) := by
      simpa [countBits, List.replicate_succ] using hs
    let u := set (set s a (countBits n ++ false :: xs)) b (true :: s b)
    have hstep : Act.run (.move a b) s = u := by
      simp [u, Act.run, ht, set, Function.update_of_ne hab.symm]
    have hu : u a = countBits n ++ false :: xs := by
      simp [u, set, Function.update_of_ne hab]
    have hr := ih u hu
    have he :
        set (set u a (false :: xs)) b (countBits n ++ u b) =
          set (set s a (false :: xs)) b (countBits (n + 1) ++ s b) := by
      dsimp only [u]
      rw [set_comm (set s a _) hab.symm, set_set, set_set]
      simp [set, countBits, List.replicate_succ', List.append_assoc]
    rw [he] at hr
    have hp := Exec.act (.move a b) s
    rw [hstep] at hp
    exact (Exec.more (by simp [Test.run, ht]) hp hr).mono (by omega)

theorem unaryKeep_exec {a b : Tape} (hab : a ≠ b) (s : Mem) (n : Nat)
    (xs : List Bool) (hs : s a = countBits n ++ false :: xs) :
    Exec (unaryKeep a b) s (set (set s a xs) b (false :: (countBits n ++ s b))) (2 * n + 2) := by
  have h := unaryKeep_loop hab s n xs hs
  let u := set (set s a (false :: xs)) b (countBits n ++ s b)
  have ha : u a = false :: xs := by simp [u, set, Function.update_of_ne hab]
  have hb : u b = countBits n ++ s b := by simp [u, set]
  have he : Act.run (.move a b) u = set (set s a xs) b (false :: (countBits n ++ s b)) := by
    simp only [Act.run, ha, List.headD_cons, List.tail_cons,
      show set u a xs b = u b by simp [set, Function.update_of_ne hab.symm], hb]
    dsimp only [u]
    rw [set_comm (set s a _) hab.symm, set_set, set_set]
  have hstep := Exec.act (.move a b) u
  rw [he] at hstep
  exact h.seq hstep

end Linker

namespace Linker

theorem countBits_add (n m : Nat) : countBits (n + m) = countBits n ++ countBits m := by
  simp only [countBits, List.replicate_add]

@[simp] theorem countBits_length (n : Nat) : (countBits n).length = n := by
  simp [countBits]

@[simp] theorem countBits_zero : countBits 0 = [] := rfl

theorem countBits_succ (n : Nat) : countBits (n + 1) = true :: countBits n := by
  simp [countBits, List.replicate_succ]

@[simp] theorem countBits_empty (n : Nat) : (countBits n).isEmpty = (n == 0) := by
  cases n <;> rfl

@[simp] theorem countBits_reverse (n : Nat) : (countBits n).reverse = countBits n :=
  List.reverse_replicate

theorem natE_eq (n : Nat) : natE n = countBits n ++ [false] := rfl

theorem drainBoth_exec {a b c : Tape} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (s : Mem) (j k : Nat) (ha : s a = countBits j) (hb : s b = countBits k) :
    Exec (.loop (both a b) (.act (.seq (.move a c) (.pop b)))) s
      (set (set (set s a (countBits (j - k))) b (countBits (k - j))) c
        (countBits (min j k) ++ s c)) (2 * min j k + 1) := by
  induction j generalizing k s with
  | zero =>
    simp only [Nat.zero_sub, Nat.sub_zero, Nat.zero_min, countBits_zero, List.nil_append]
    rw [← countBits_zero, ← ha, ← hb, set_self, set_self, set_self]
    exact Exec.done (t := both a b) (by simp [both, nonempty, Test.run, ha])
  | succ j ih =>
    cases k with
    | zero =>
      simp only [Nat.zero_sub, Nat.sub_zero, Nat.min_zero, countBits_zero, List.nil_append]
      rw [← countBits_zero, ← ha, ← hb, set_self, set_self, set_self]
      exact Exec.done (t := both a b) (by simp [both, nonempty, Test.run, hb])
    | succ k =>
      let u := set (set (set s a (countBits j)) b (countBits k)) c (true :: s c)
      have hstep : Act.run (.seq (.move a c) (.pop b)) s = u := by
        simp only [Act.run, ha, countBits_succ, List.headD_cons, List.tail_cons]
        have hc : set s a (countBits j) c = s c := Function.update_of_ne hac.symm _ _
        rw [hc]
        have hB : set (set s a (countBits j)) c (true :: s c) b = s b := by
          simp [set, Function.update_of_ne hbc, Function.update_of_ne hab.symm]
        rw [hB, hb, countBits_succ, List.tail_cons, set_comm _ hbc.symm]
      have hua : u a = countBits j := by
        simp [u, set, Function.update_of_ne hab, Function.update_of_ne hac]
      have hub : u b = countBits k := by
        simp [u, set, Function.update_of_ne hbc]
      have hr := ih u k hua hub
      have hout :
          set (set (set u a (countBits (j - k))) b (countBits (k - j))) c
            (countBits (min j k) ++ u c) =
          set (set (set s a (countBits (j + 1 - (k + 1)))) b (countBits (k + 1 - (j + 1)))) c
            (countBits (min (j + 1) (k + 1)) ++ s c) := by
        have hcu : u c = true :: s c := by simp [u, set]
        rw [hcu, Nat.succ_min_succ, Nat.succ_sub_succ_eq_sub, Nat.succ_sub_succ_eq_sub]
        rw [show countBits ((min j k).succ) ++ s c = countBits (min j k) ++ true :: s c by
          simp [countBits, List.replicate_succ', List.append_assoc]]
        funext z
        simp only [u, set, Function.update_apply]
        split_ifs <;> simp_all
      rw [hout] at hr
      have hp := Exec.act (.seq (.move a c) (.pop b)) s
      rw [hstep] at hp
      have ht : (both a b).run s = true := by
        simp [both, nonempty, Test.run, ha, hb, countBits_succ]
      exact (Exec.more ht hp hr).mono (by rw [Nat.succ_min_succ]; omega)

theorem dupUnary_loop_exec {a b c : Tape} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (s : Mem) (n : Nat) (xs : List Bool) (hs : s a = countBits n ++ false :: xs) :
    Exec (.loop (.top a) (.act (actions [.copy a b, .move a c]))) s
      (set (set (set s a (false :: xs)) b (countBits n ++ s b)) c (countBits n ++ s c))
      (2 * n + 1) := by
  induction n generalizing s with
  | zero =>
    have hs' : s a = false :: xs := by simpa using hs
    simp only [countBits_zero, List.nil_append, ← hs', set_self]
    exact Exec.done (t := .top a) (by simp [Test.run, hs'])
  | succ n ih =>
    have ht : s a = true :: (countBits n ++ false :: xs) := by
      simpa [countBits_succ] using hs
    let u := set (set (set s a (countBits n ++ false :: xs)) b (true :: s b)) c (true :: s c)
    have hstep : Act.run (actions [.copy a b, .move a c]) s = u := by
      have ha : set s b (true :: s b) a = s a := by simp [set, Function.update_of_ne hab]
      have hc : set (set s b (true :: s b)) a (countBits n ++ false :: xs) c = s c := by
        simp [set, Function.update_of_ne hac.symm, Function.update_of_ne hbc.symm]
      simp only [actions, Act.run, ht, List.headD_cons, ha, List.tail_cons, hc, u]
      rw [set_comm _ hab.symm]
    have hu : u a = countBits n ++ false :: xs := by
      simp [u, set, Function.update_of_ne hab, Function.update_of_ne hac]
    have hr := ih u hu
    have hf :
        set (set (set u a (false :: xs)) b (countBits n ++ u b)) c (countBits n ++ u c) =
          set (set (set s a (false :: xs)) b (countBits (n + 1) ++ s b)) c (countBits (n + 1) ++ s c) := by
      have hb : u b = true :: s b := by simp [u, set, Function.update_of_ne hbc]
      have hc : u c = true :: s c := by simp [u, set]
      rw [hb, hc]
      simp only [countBits, List.replicate_succ', List.append_assoc, List.singleton_append]
      funext k
      simp only [u, set, Function.update_apply]
      split_ifs <;> simp_all
    rw [hf] at hr
    have hp := Exec.act (actions [.copy a b, .move a c]) s
    rw [hstep] at hp
    exact (Exec.more (by simp [Test.run, ht]) hp hr).mono (by omega)

theorem dupUnary_exec {a b c : Tape} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (s : Mem) (n : Nat) (xs : List Bool) (hs : s a = countBits n ++ false :: xs) :
    Exec (dupUnary a b c) s
      (set (set (set s a xs) b (countBits n ++ s b)) c (false :: (countBits n ++ s c)))
      (2 * n + 2) := by
  have h := dupUnary_loop_exec hab hac hbc s n xs hs
  let u := set (set (set s a (false :: xs)) b (countBits n ++ s b)) c (countBits n ++ s c)
  have ha : u a = false :: xs := by simp [u, set, Function.update_of_ne hab, Function.update_of_ne hac]
  have hc : u c = countBits n ++ s c := by simp [u, set]
  have hf :
      Act.run (.move a c) u =
        set (set (set s a xs) b (countBits n ++ s b)) c (false :: (countBits n ++ s c)) := by
    simp only [Act.run, ha, List.headD_cons, List.tail_cons,
      show set u a xs c = u c by simp [set, Function.update_of_ne hac.symm], hc]
    funext z
    simp only [u, set, Function.update_apply]
    split_ifs <;> simp_all
  have hstep := Exec.act (.move a c) u
  rw [hf] at hstep
  exact h.seq hstep

end Linker

namespace Linker

def rowsBits (ns : List Nat) : List Bool := ns.flatMap natE

@[simp] theorem rowsBits_len (ns : List Nat) : (rowsBits ns).length = ns.sum + ns.length := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    simp [rowsBits, natE_eq, ih, List.length_append]
    omega

theorem rowsBits_cons (n : Nat) (ns : List Nat) :
    rowsBits (n :: ns) = countBits n ++ false :: rowsBits ns := by
  simp [rowsBits, natE_eq, List.append_assoc]

def keepState (s : Mem) (input : List Bool) (count : Nat) (rev : List Bool) : Mem :=
  set (set (set s .inp input) .count (countBits count)) .closeRev rev

theorem keepRows_exec (sizes : List Nat) (s : Mem) (tail rev : List Bool) :
    Exec (.loop (nonempty .count) (.seq (.act (.pop .count)) (unaryKeep .inp .closeRev)))
      (keepState s (rowsBits sizes ++ tail) sizes.length rev)
      (keepState s tail 0 ((rowsBits sizes).reverse ++ rev)) (4 * (rowsBits sizes).length + 1) := by
  induction sizes generalizing rev with
  | nil =>
    exact Exec.done (t := nonempty .count) (by simp [keepState, nonempty, Test.run, set])
  | cons n ns ih =>
    let start := keepState s (rowsBits (n :: ns) ++ tail) (ns.length + 1) rev
    let mid := keepState s (rowsBits (n :: ns) ++ tail) ns.length rev
    let next := keepState s (rowsBits ns ++ tail) ns.length (false :: (countBits n ++ rev))
    have hpop : Act.run (.pop .count) start = mid := by
      simp only [start, mid, keepState, Act.run]
      have ht : (keepState s (rowsBits (n :: ns) ++ tail) (ns.length + 1) rev .count).tail =
          countBits ns.length := by
        simp [keepState, set, countBits_succ]
      simp only [keepState] at ht
      rw [ht, set_comm _ (show Tape.closeRev ≠ Tape.count by decide), set_set]
    have hinput : mid .inp = countBits n ++ false :: (rowsBits ns ++ tail) := by
      simp [mid, keepState, set, rowsBits_cons, List.append_assoc]
    have hmove := unaryKeep_exec (a := .inp) (b := .closeRev) (by decide) mid n _ hinput
    have hout : set (set mid .inp (rowsBits ns ++ tail)) .closeRev
        (false :: (countBits n ++ mid .closeRev)) = next := by
      funext z
      cases z <;> simp [mid, next, keepState, set]
    rw [hout] at hmove
    have h1 := Exec.act (.pop .count) start
    rw [hpop] at h1
    have hrest := ih (false :: (countBits n ++ rev))
    change Exec _ next _ _ at hrest
    have heq : (rowsBits (n :: ns)).reverse ++ rev =
        (rowsBits ns).reverse ++ false :: (countBits n ++ rev) := by
      simp [rowsBits_cons, List.reverse_append, List.reverse_cons, List.append_assoc]
    rw [heq]
    have ht : (nonempty .count).run start = true := by
      simp [nonempty, Test.run, start, keepState, set, countBits_succ]
    exact (Exec.more ht (h1.seq hmove) hrest).mono (by simp only [rowsBits_len, List.sum_cons, List.length_cons]; omega)

theorem close_exec (s : Mem) (t : Nat) (sizes : List Nat) (tail : List Bool)
    (hi : s .inp = eventBits (Event.close (t, sizes)) ++ tail)
    (hc : s .count = [])
    (hr : s .closeRev = []) :
    Exec closeCode s
      (set (set (set s .inp tail) .layout (shapeBits (t, sizes) ++ s .layout)) .offset [])
      (12 * (eventBits (Event.close (t, sizes))).length + 2 * (s .offset).length + 10) := by
  let tagTail := natE t ++ natE sizes.length ++ rowsBits sizes ++ tail
  let s₁ := set s .inp tagTail
  have htag : Act.run (dropAct .inp 2) s = s₁ := by
    simp [dropAct, Act.run, hi, s₁, tagTail, eventBits, listBits, rowsBits, set_set,
      List.append_assoc, set]
  have hstart := Exec.act (dropAct .inp 2) s
  rw [htag] at hstart
  have h1 : s₁ .inp = countBits t ++ false :: (natE sizes.length ++ rowsBits sizes ++ tail) := by
    simp [s₁, tagTail, set, natE_eq, List.append_assoc]
  have hnode := unaryKeep_exec (a := .inp) (b := .closeRev) (by decide) s₁ t _ h1
  let s₂ := set (set s .inp (natE sizes.length ++ rowsBits sizes ++ tail)) .closeRev (false :: countBits t)
  have hnorm1 : set (set s₁ .inp (natE sizes.length ++ rowsBits sizes ++ tail))
      .closeRev (false :: (countBits t ++ s₁ .closeRev)) = s₂ := by
    simp [s₁, s₂, set, hr]
  rw [hnorm1] at hnode
  have h2 : s₂ .inp = countBits sizes.length ++ false :: (rowsBits sizes ++ tail) := by
    simp [s₂, set, natE_eq, List.append_assoc]
  have hcount := dupUnary_exec (a := .inp) (b := .count) (c := .closeRev)
    (by decide) (by decide) (by decide) s₂ sizes.length _ h2
  let p := natE t ++ natE sizes.length
  let rev := p.reverse
  have hrev : rev = false :: (countBits sizes.length ++ false :: countBits t) := by
    simp [rev, p, natE_eq, List.reverse_append, List.append_assoc]
  have hnorm2 : set (set (set s₂ .inp (rowsBits sizes ++ tail)) .count
      (countBits sizes.length ++ s₂ .count)) .closeRev
        (false :: (countBits sizes.length ++ s₂ .closeRev)) =
      keepState s (rowsBits sizes ++ tail) sizes.length rev := by
    funext k
    cases k <;> simp [s₂, keepState, set, hc, hrev]
  rw [hnorm2] at hcount
  have hrows := keepRows_exec sizes s tail rev
  let s₃ := keepState s tail 0 ((rowsBits sizes).reverse ++ rev)
  have hcontents : s₃ .closeRev = (shapeBits (t, sizes)).reverse := by
    simp [s₃, keepState, set, rev, p, shapeBits, listBits, rowsBits,
      List.reverse_append, List.append_assoc]
  have htransfer := transfer_exec (a := .closeRev) (b := .layout) (by decide) s₃
  rw [hcontents, List.reverse_reverse, List.length_reverse] at htransfer
  let s₄ := set (set s .inp tail) .layout (shapeBits (t, sizes) ++ s .layout)
  have hnorm3 : set (set s₃ .closeRev []) .layout (shapeBits (t, sizes) ++ s₃ .layout) = s₄ := by
    funext k
    cases k <;> simp [s₃, s₄, keepState, set, hr, hc]
  rw [hnorm3] at htransfer
  have hoff : s₄ .offset = s .offset := by simp [s₄, set]
  have hclear := clear_exec .offset s₄
  rw [hoff] at hclear
  refine (hstart.seq (hnode.seq (hcount.seq (hrows.seq (htransfer.seq hclear))))).mono ?_
  simp [eventBits, shapeBits, listBits, natE_eq, ← show ∀ ns : List Nat, ns.flatMap natE = rowsBits ns from fun _ => rfl]
  omega

def skipState (s : Mem) (scan : List Bool) (count : Nat) (res : List Bool) : Mem :=
  set (set (set s .scan scan) .count (countBits count)) .result res

theorem skipRows_exec (sizes : List Nat) (s : Mem) (tail res : List Bool) :
    Exec (.loop (nonempty .count) (.seq (.act (.pop .count)) (unary .scan .result)))
      (skipState s (rowsBits sizes ++ tail) sizes.length res)
      (skipState s tail 0 (countBits sizes.sum ++ res)) (4 * (rowsBits sizes).length + 1) := by
  induction sizes generalizing res with
  | nil =>
    exact Exec.done (t := nonempty .count) (by simp [skipState, nonempty, Test.run, set])
  | cons n ns ih =>
    let start := skipState s (rowsBits (n :: ns) ++ tail) (ns.length + 1) res
    let mid := skipState s (rowsBits (n :: ns) ++ tail) ns.length res
    let next := skipState s (rowsBits ns ++ tail) ns.length (countBits n ++ res)
    have hpop : Act.run (.pop .count) start = mid := by
      funext k
      cases k <;> simp [Act.run, start, mid, skipState, set, countBits_succ]
    have hscan : mid .scan = countBits n ++ false :: (rowsBits ns ++ tail) := by
      simp [mid, skipState, set, rowsBits_cons, List.append_assoc]
    have hmove := unary_exec (a := .scan) (b := .result) (by decide) mid n _ hscan
    have hout : set (set mid .scan (rowsBits ns ++ tail)) .result (countBits n ++ mid .result) = next := by
      funext k
      cases k <;> simp [mid, next, skipState, set]
    rw [hout] at hmove
    have h1 := Exec.act (.pop .count) start
    rw [hpop] at h1
    have hrest := ih (countBits n ++ res)
    change Exec _ next _ _ at hrest
    have heq : countBits (n :: ns).sum ++ res =
        countBits ns.sum ++ (countBits n ++ res) := by
      rw [List.sum_cons, Nat.add_comm, countBits_add, List.append_assoc]
    rw [heq]
    have ht : (nonempty .count).run start = true := by
      simp [nonempty, Test.run, start, skipState, set, countBits_succ]
    exact (Exec.more ht (h1.seq hmove) hrest).mono (by simp only [rowsBits_len, List.sum_cons, List.length_cons]; omega)

end Linker

namespace Linker

theorem Exec.more_seq {t : Test} {p q : Code} (ht : t.run s = true)
    (hp : Exec p s u m) (hr : Exec (.seq (.loop t p) q) u v n) :
    Exec (.seq (.loop t p) q) s v (m + n + 1) := by
  obtain ⟨k, hk, r⟩ := hp
  obtain ⟨l, hl, h⟩ := hr
  cases h with
  | seq ra rb =>
    exact ⟨_, by omega, (Run.more ht r ra).seq rb⟩

def flagTape (b : Bool) : List Bool := if b then [true] else []

theorem cmpNode_exec (s : Mem) (u t : Nat) (tail : List Bool)
    (hs : s .scan = natE t ++ tail) (hn : s .node = countBits u)
    (hf : s .field = []) (hp : s .spare = []) (hh : s .hit = []) :
    Exec cmpNode s (set (set s .scan tail) .hit (flagTape (u == t))) (8 * (u + t) + 12) := by
  have hs' : s .scan = countBits t ++ false :: tail := by
    simpa [natE_eq, List.append_assoc] using hs
  have hread := unary_exec (a := .scan) (b := .field) (by decide) s t tail hs'
  let s₁ := set (set s .scan tail) .field (countBits t)
  have hread' : Exec (unary .scan .field) s s₁ (2 * t + 2) := by
    simpa [s₁, hf] using hread
  have hpair := drainBoth_exec (a := .node) (b := .field) (c := .spare)
    (by decide) (by decide) (by decide) s₁ u t
    (by simp [s₁, set, hn]) (by simp [s₁, set])
  let s₂ := set (set (set s₁ .node (countBits (u - t))) .field (countBits (t - u)))
    .spare (countBits (min u t))
  have hpair' : Exec (.loop (both .node .field) (.act (.seq (.move .node .spare) (.pop .field)))) s₁ s₂ (2 * min u t + 1) := by
    simpa [s₁, s₂, set, hp] using hpair
  let condTest := Test.and (.empty .node) (.empty .field)
  have ht : condTest.run s₂ = (u == t) := by
    apply Bool.eq_iff_iff.mpr
    simp [condTest, Test.run, s₂, set]
    omega
  let s₃ := set s₂ .hit (flagTape (u == t))
  have hflag : Exec (.branch condTest (.act (.push .hit true)) (.act .skip)) s₂ s₃ 2 := by
    by_cases he : u = t
    · apply Exec.yes (by simp [ht, he])
      have heq : Act.run (.push .hit true) s₂ = s₃ := by
        simp [Act.run, s₃, s₂, s₁, set, hh, flagTape, he]
      rw [← heq]
      exact Exec.act _ _
    · apply Exec.no (by simp [ht, he])
      have heq : s₃ = s₂ := by
        have hhit : s₂ .hit = [] := by simp [s₂, s₁, set, hh]
        simp [s₃, flagTape, he, ← hhit, set_self]
      rw [heq]
      exact Exec.act .skip s₂
  have hrestore := transfer_exec (a := .spare) (b := .node) (by decide) s₃
  have hnrestore : (s₃ .spare).reverse ++ s₃ .node = countBits u := by
    simp only [s₃, s₂, set, Function.update_of_ne (show Tape.spare ≠ Tape.hit by decide),
      Function.update_of_ne (show Tape.node ≠ Tape.hit by decide),
      Function.update_self, Function.update_of_ne (show Tape.node ≠ Tape.spare by decide),
      Function.update_of_ne (show Tape.node ≠ Tape.field by decide), countBits_reverse]
    rw [← countBits_add]
    congr 1
    omega
  have hlen : (s₃ .spare).length = min u t := by simp [s₃, s₂, set]
  rw [hnrestore, hlen] at hrestore
  let s₄ := set (set s₃ .spare []) .node (countBits u)
  have hclear := clear_exec .field s₄
  have hlen' : (s₄ .field).length = t - u := by simp [s₄, s₃, s₂, set]
  have hout : set s₄ .field [] = set (set s .scan tail) .hit (flagTape (u == t)) := by
    funext k
    cases k <;> simp [s₄, s₃, s₂, s₁, set, hf, hn, hp]
  rw [hlen', hout] at hclear
  refine (hread'.seq (hpair'.seq (hflag.seq (hrestore.seq hclear)))).mono ?_
  omega

def rowState (s : Mem) (scan : List Bool) (i count : Nat) (res : List Bool) : Mem :=
  set (skipState s scan count res) .row (countBits i)

def rowEnd (s : Mem) (sizes : List Nat) (tail : List Bool) (i j : Nat) (res : List Bool) : Mem :=
  let size := (sizes.drop i).headD 0
  let acc := (sizes.take i).sum + min j size
  let start := rowState s (rowsBits (sizes.drop (i + 1)) ++ tail)
    (i - sizes.length) (sizes.length - i) (countBits acc ++ res)
  set (set (set start .col (countBits (j - size))) .field (countBits (size - j))) .found
    (flagTape (decide (j < size)))

theorem rowEnd_frame (s : Mem) (sizes : List Nat) (tail : List Bool) (i j : Nat) (res : List Bool)
    (k : Tape) (h₁ : k ≠ .scan) (h₂ : k ≠ .row) (h₃ : k ≠ .count) (h₄ : k ≠ .result)
    (h₅ : k ≠ .col) (h₆ : k ≠ .field) (h₇ : k ≠ .found) :
    rowEnd s sizes tail i j res k = s k := by
  simp [rowEnd, rowState, skipState, set, Function.update_of_ne, h₁, h₂, h₃, h₄, h₅, h₆, h₇]

theorem rowIndex_repr (sizes : List Nat) (i j : Nat) :
    rowIndex sizes i j =
      if j < (sizes.drop i).headD 0 then some ((sizes.take i).sum + j) else none := by
  induction sizes generalizing i with
  | nil => cases i <;> simp [rowIndex]
  | cons n ns ih =>
    cases i with
    | zero => simp [rowIndex]
    | succ i => rw [rowIndex, ih]; simp [List.drop_succ_cons, List.take_succ_cons]; split <;> simp [Nat.add_assoc, Nat.add_left_comm]

theorem rowAccum_le (sizes : List Nat) (i j : Nat) :
    (sizes.take i).sum + min j ((sizes.drop i).headD 0) ≤ sizes.sum := by
  have h : ((sizes.take i) ++ sizes.drop i).sum = sizes.sum := by rw [List.take_append_drop]
  rw [List.sum_append] at h
  have hd : (sizes.drop i).headD 0 ≤ (sizes.drop i).sum := by
    cases sizes.drop i <;> simp
  omega

end Linker

namespace Linker

def clipped (s : Mem) (sizes : List Nat) (tail : List Bool) (i : Nat) (res : List Bool) : Mem :=
  rowState s (rowsBits (sizes.drop i) ++ tail) (i - sizes.length)
    (sizes.drop i).length (countBits (sizes.take i).sum ++ res)

theorem skipToRow_exec (s : Mem) (sizes : List Nat) (tail : List Bool) (i : Nat) (res : List Bool) :
    Exec (.loop (both .row .count)
      (.seq (.act (actions [.pop .row, .pop .count])) (unary .scan .result)))
      (rowState s (rowsBits sizes ++ tail) i sizes.length res)
      (clipped s sizes tail i res) (4 * (rowsBits sizes).length + 1) := by
  induction sizes generalizing i res with
  | nil =>
    have he : clipped s [] tail i res = rowState s (rowsBits [] ++ tail) i 0 res := by
      simp [clipped, rowsBits]
    rw [he]
    simpa using (Exec.done (t := both .row .count) (s := rowState s (rowsBits [] ++ tail) i 0 res)
      (by simp [both, nonempty, Test.run, rowState, skipState, set]))
  | cons n ns ih =>
    cases i with
    | zero =>
      have he : clipped s (n :: ns) tail 0 res =
          rowState s (rowsBits (n :: ns) ++ tail) 0 (n :: ns).length res := by
        simp [clipped]
      rw [he]
      exact (Exec.done (t := both .row .count)
        (by simp [both, nonempty, Test.run, rowState, skipState, set])).mono (by omega)
    | succ i =>
      let start := rowState s (rowsBits (n :: ns) ++ tail) (i + 1) (ns.length + 1) res
      let mid := rowState s (rowsBits (n :: ns) ++ tail) i ns.length res
      let next := rowState s (rowsBits ns ++ tail) i ns.length (countBits n ++ res)
      have hpop : Act.run (actions [.pop .row, .pop .count]) start = mid := by
        funext k
        cases k <;> simp [actions, Act.run, start, mid, rowState, skipState, set, countBits_succ]
      have hscan : mid .scan = countBits n ++ false :: (rowsBits ns ++ tail) := by
        simp [mid, rowState, skipState, set, rowsBits_cons, List.append_assoc]
      have hmove := unary_exec (a := .scan) (b := .result) (by decide) mid n _ hscan
      have hout : set (set mid .scan (rowsBits ns ++ tail)) .result (countBits n ++ mid .result) = next := by
        funext k
        cases k <;> simp [mid, next, rowState, skipState, set]
      rw [hout] at hmove
      have h1 := Exec.act (actions [.pop .row, .pop .count]) start
      rw [hpop] at h1
      have hrest := ih i (countBits n ++ res)
      change Exec _ next _ _ at hrest
      have heq : clipped s (n :: ns) tail (i + 1) res =
          clipped s ns tail i (countBits n ++ res) := by
        simp only [clipped, List.drop_succ_cons, List.take_succ_cons, List.length_cons,
          Nat.succ_sub_succ_eq_sub, List.sum_cons, countBits_add, List.append_assoc]
        rw [← List.append_assoc, ← countBits_add, Nat.add_comm, countBits_add, List.append_assoc]
      rw [heq]
      have ht : (both .row .count).run start = true := by
        simp [both, nonempty, Test.run, start, rowState, skipState, set, countBits_succ]
      exact (Exec.more ht (h1.seq hmove) hrest).mono
        (by simp only [rowsBits_len, List.sum_cons, List.length_cons]; omega)

theorem scanRow_exec (s : Mem) (sizes : List Nat) (tail : List Bool) (i j : Nat) (res : List Bool)
    (hc : s .col = countBits j) (hf : s .field = []) (hp : s .found = []) :
    Exec scanRow (rowState s (rowsBits sizes ++ tail) i sizes.length res)
      (rowEnd s sizes tail i j res) (12 * (rowsBits sizes).length + 4 * j + 12) := by
  have hloop := skipToRow_exec s sizes tail i res
  let mid := clipped s sizes tail i res
  have hc' : mid .col = countBits j := by simp [mid, clipped, rowState, skipState, set, hc]
  have hf' : mid .field = [] := by simp [mid, clipped, rowState, skipState, set, hf]
  let testRow := nonempty .count
  let compare := Test.and (.empty .col) (nonempty .field)
  let body := Code.loop (both .col .field) (.act (actions [.move .col .result, .pop .field]))
  let branch := Code.branch compare (.act (.push .found true)) (.act .skip)
  let finish := Code.seq (unary .scan .field) (.seq body branch)
  suffices hfinish : Exec (.branch testRow finish (.act .skip)) mid (rowEnd s sizes tail i j res)
      (8 * (rowsBits sizes).length + 4 * j + 11) by
    exact (hloop.seq hfinish).mono (by omega)
  have hdrop : sizes.drop (i + 1) = (sizes.drop i).tail := by
    rw [← List.drop_one, List.drop_drop, Nat.add_comm]
  cases h : sizes.drop i with
  | nil =>
    have he : rowEnd s sizes tail i j res = mid := by
      have hz : sizes.length - i = 0 := by
        have he := congrArg List.length h
        simpa using he
      funext k
      cases k <;> simp [mid, clipped, rowEnd, rowState, skipState, set, hdrop, h, hc, hf, hp,
        flagTape, hz]
    rw [he]
    exact (Exec.no (t := testRow) (by simp [testRow, nonempty, Test.run, mid, clipped, rowState,
      skipState, set, h]) (Exec.act .skip mid)).mono (by omega)
  | cons n ns =>
    have hcount : (sizes.drop i).length = ns.length + 1 := by simp [h]
    have hn : n ≤ (rowsBits sizes).length := by
      have hs : (sizes.take i).sum + (sizes.drop i).sum = sizes.sum := by
        rw [← List.sum_append, List.take_append_drop]
      rw [h, List.sum_cons] at hs
      simp only [rowsBits_len]
      omega
    have hr : mid .scan = countBits n ++ false :: (rowsBits ns ++ tail) := by
      simp [mid, clipped, rowState, skipState, set, h, rowsBits_cons, List.append_assoc]
    have hread := unary_exec (a := .scan) (b := .field) (by decide) mid n _ hr
    rw [hf', List.append_nil] at hread
    let s₁ := set (set mid .scan (rowsBits ns ++ tail)) .field (countBits n)
    have hpair := drainBoth_exec (a := .col) (b := .field) (c := .result)
      (by decide) (by decide) (by decide) s₁ j n (by simp [s₁, set, hc']) (by simp [s₁, set])
    let s₂ := set (set (set s₁ .col (countBits (j - n))) .field (countBits (n - j))) .result
      (countBits (min j n) ++ s₁ .result)
    have ht : compare.run s₂ = decide (j < n) := by
      apply Bool.eq_iff_iff.mpr
      simp [compare, nonempty, Test.run, s₂, set]
      omega
    have hout : rowEnd s sizes tail i j res = set s₂ .found (flagTape (decide (j < n))) := by
      have hz : sizes.length - i = (sizes.drop i).length := by simp
      funext k
      cases k <;> simp [mid, clipped, rowEnd, rowState, skipState, s₁, s₂, set, hdrop, h, hz,
        countBits_add, List.append_assoc, Nat.add_comm (sizes.take i).sum]
    have hflag : Exec branch s₂ (rowEnd s sizes tail i j res) 2 := by
      rw [hout]
      by_cases hj : j < n
      · exact Exec.yes (t := compare) (by simp [ht, hj]) (by
          have hh : s₂ .found = [] := by simp [s₂, s₁, mid, clipped, rowState, skipState, set, hp]
          simpa [Act.run, hh, flagTape, hj] using Exec.act (.push .found true) s₂)
      · exact Exec.no (t := compare) (by simp [ht, hj]) (by
          have hh : s₂ .found = [] := by simp [s₂, s₁, mid, clipped, rowState, skipState, set, hp]
          simpa [Act.run, flagTape, hj, ← hh, set_self] using Exec.act .skip s₂)
    have hrun : Exec finish mid (rowEnd s sizes tail i j res) _ :=
      hread.seq (hpair.seq hflag)
    exact (Exec.yes (t := testRow)
      (by simp [testRow, nonempty, Test.run, mid, clipped, rowState, skipState, set, h, countBits_succ])
      hrun).mono (by omega)

end Linker

namespace Linker

structure ScanResult where
  scan : List Bool
  index : Nat
  row : Nat
  col : Nat
  count : Nat
  field : Nat
  hit : Bool
  found : Bool

def ScanResult.bump (r : ScanResult) (n : Nat) : ScanResult :=
  { r with index := n + r.index }

def scanModel (u i j : Nat) : List Shape → ScanResult
  | [] => ⟨[], 0, i, j, 0, 0, false, false⟩
  | (t, sizes) :: ls =>
    if u = t then
      let n := (sizes.drop i).headD 0
      ⟨rowsBits (sizes.drop (i + 1)) ++ layoutBits ls,
        (sizes.take i).sum + min j n, i - sizes.length, j - n, sizes.length - i,
        n - j, true, decide (j < n)⟩
    else (scanModel u i j ls).bump sizes.sum

def scanMem (s : Mem) (u off : Nat) (r : ScanResult) : Mem :=
  fun k =>
    match k with
    | .scan => r.scan
    | .result => countBits (off + r.index)
    | .node => countBits u
    | .row => countBits r.row
    | .col => countBits r.col
    | .count => countBits r.count
    | .field => countBits r.field
    | .hit => flagTape r.hit
    | .found => flagTape r.found
    | .spare => []
    | _ => s k

def scanInput (s : Mem) (u i j off : Nat) (ls : List Shape) : Mem :=
  scanMem s u off ⟨layoutBits ls, 0, i, j, 0, 0, false, false⟩

@[simp] theorem shapeBits_len (u : Nat) (ns : List Nat) :
    (shapeBits (u, ns)).length = u + ns.length + (rowsBits ns).length + 2 := by
  simp [shapeBits, listBits, natE_eq, ← show ∀ ns : List Nat, ns.flatMap natE = rowsBits ns from fun _ => rfl]
  omega

theorem scanModel_index (l : List Shape) (u i j : Nat) :
    (scanModel u i j l).index ≤ slots l := by
  induction l with
  | nil => rfl
  | cons sh ls ih =>
    obtain ⟨t, ns⟩ := sh
    by_cases h : u = t
    · have hacc := rowAccum_le ns i j
      simp only [scanModel, h, if_true, slots, List.map_cons, List.sum_cons]
      omega
    · simp only [scanModel, h, if_false, ScanResult.bump, slots, List.map_cons, List.sum_cons] at *
      omega

theorem scanModel_correct (l : List Shape) (u i j : Nat) :
    (if (scanModel u i j l).found then some (scanModel u i j l).index else none) =
      locate l (u, i, j) := by
  induction l with
  | nil => rfl
  | cons sh ls ih =>
    obtain ⟨t, ns⟩ := sh
    by_cases h : u = t
    · simp only [scanModel, locate, h, if_true, rowIndex_repr, decide_eq_true_eq]
      split
      · simp only [Nat.min_eq_left (by omega : j ≤ (ns.drop i).headD 0)]
      · rfl
    · simp only [scanModel, locate, h, if_false, ScanResult.bump]
      rw [← ih]
      split <;> rfl

theorem scanLoop_exec (ls : List Shape) (s : Mem) (u i j off : Nat) :
    Exec scanLoop (scanInput s u i j off ls) (scanMem s u off (scanModel u i j ls))
      (50 * (u + j + 1) * (layoutBits ls).length + 1) := by
  induction ls generalizing off with
  | nil => exact Exec.done (by rfl)
  | cons sh ls ih =>
    obtain ⟨t, ns⟩ := sh
    let start := scanInput s u i j off ((t, ns) :: ls)
    let tail := layoutBits ls
    let rest := natE ns.length ++ rowsBits ns ++ tail
    have hstart : start .scan = natE t ++ rest := by
      simp [start, scanInput, scanMem, layoutBits, shapeBits, listBits, rest, tail,
        rowsBits, List.append_assoc]
    have hcmp := cmpNode_exec start u t rest hstart
      (by simp [start, scanInput, scanMem]) (by simp [start, scanInput, scanMem])
      (by simp [start, scanInput, scanMem]) (by simp [start, scanInput, scanMem, flagTape])
    let s₁ := set (set start .scan rest) .hit (flagTape (u == t))
    have hread : s₁ .scan = countBits ns.length ++ false :: (rowsBits ns ++ tail) := by
      simp [s₁, set, rest, natE_eq, List.append_assoc]
    have hcnt := unary_exec (a := .scan) (b := .count) (by decide) s₁ ns.length _ hread
    have hb : s₁ .count = [] := by simp [s₁, start, scanInput, scanMem, set]
    rw [hb, List.append_nil] at hcnt
    let s₂ := set (set s₁ .scan (rowsBits ns ++ tail)) .count (countBits ns.length)
    have hguards : (.and (nonempty .scan) (.empty .hit) : Test).run start = true := by
      have hh : start .hit = [] := rfl
      simp [Test.run, nonempty, hstart, natE_eq, hh]
    have hlen : (layoutBits ((t, ns) :: ls)).length =
        t + ns.length + (rowsBits ns).length + 2 + tail.length := by
      simp [layoutBits, tail]
    have hmul : 50 * (u + j + 1) * (layoutBits ((t, ns) :: ls)).length =
        50 * (u + j + 1) * (t + ns.length + (rowsBits ns).length + 2) +
          50 * (u + j + 1) * (layoutBits ls).length := by
      rw [hlen, Nat.mul_add]
    have hbudget : 8 * (u + t) + 12 + (2 * ns.length + 2) +
        (12 * (rowsBits ns).length + 4 * j + 13) + 1 ≤
        50 * (u + j + 1) * (t + ns.length + (rowsBits ns).length + 2) := by
      have hf : 1 ≤ u + j + 1 := by omega
      have he : 50 * (t + ns.length + (rowsBits ns).length) ≤
          50 * (u + j + 1) * (t + ns.length + (rowsBits ns).length) := by
        apply Nat.mul_le_mul_right
        omega
      rw [Nat.mul_add]
      simp only [Nat.mul_comm _ 2, Nat.mul_assoc, Nat.mul_add, Nat.mul_one] at *
      omega
    change Exec _ _ s₂ _ at hcnt
    by_cases h : u = t
    · let base := set start .hit [true]
      have hcfg : s₂ = rowState base (rowsBits ns ++ tail) i ns.length (countBits off) := by
        funext k
        cases k <;> simp [s₂, s₁, base, start, scanInput, scanMem, rowState, skipState, set,
          flagTape, h]
      rw [hcfg] at hcnt
      have hrow := scanRow_exec base ns tail i j (countBits off)
        (by simp [base, start, scanInput, scanMem, set])
        (by simp [base, start, scanInput, scanMem, set])
        (by simp [base, start, scanInput, scanMem, set, flagTape])
      have hfinish : rowEnd base ns tail i j (countBits off) =
          scanMem s u off (scanModel u i j ((t, ns) :: ls)) := by
        funext k
        cases k <;> simp [rowEnd, base, start, scanInput, scanMem, rowState, skipState, set, h,
          scanModel, tail, flagTape, countBits_add, List.append_assoc, Nat.add_comm off]
      rw [hfinish] at hrow
      have ht : (nonempty .hit).run (rowState base (rowsBits ns ++ tail) i ns.length (countBits off)) = true := by
        simp [rowState, skipState, base, nonempty, Test.run, set]
      have hrun : Exec scanBlock start _ _ := hcmp.seq (hcnt.seq (Exec.yes ht hrow))
      have hdone : Exec scanLoop (scanMem s u off (scanModel u i j ((t, ns) :: ls)))
          (scanMem s u off (scanModel u i j ((t, ns) :: ls))) 1 :=
        Exec.done (by simp [Test.run, scanMem, scanModel, h, flagTape])
      exact (Exec.more hguards hrun hdone).mono (by
        rw [hmul]
        omega)
    · have hcfg : s₂ = skipState start (rowsBits ns ++ tail) ns.length (countBits off) := by
        funext k
        cases k <;> simp [s₂, s₁, start, scanInput, scanMem, skipState, set, flagTape, h]
      rw [hcfg] at hcnt
      have hskip := skipRows_exec ns start tail (countBits off)
      have hafter : skipState start tail 0 (countBits ns.sum ++ countBits off) =
          scanInput s u i j (off + ns.sum) ls := by
        funext k
        cases k <;> simp [start, scanInput, scanMem, skipState, set, tail, countBits_add, Nat.add_comm off]
      rw [hafter] at hskip
      have ht : (nonempty .hit).run (skipState start (rowsBits ns ++ tail) ns.length (countBits off)) = false := by
        simp [skipState, start, scanInput, scanMem, flagTape, nonempty, Test.run, set]
      have hrun : Exec scanBlock start _ _ := hcmp.seq (hcnt.seq (Exec.no ht hskip))
      have hrest := ih (off + ns.sum)
      have hfinish : scanMem s u (off + ns.sum) (scanModel u i j ls) =
          scanMem s u off (scanModel u i j ((t, ns) :: ls)) := by
        funext k
        cases k <;> simp [scanMem, scanModel, h, ScanResult.bump, Nat.add_assoc]
      rw [hfinish] at hrest
      exact (Exec.more hguards hrun hrest).mono (by rw [hmul]; omega)

end Linker

namespace Linker

def cleared (ls : List Tape) (s : Mem) : Mem := fun k => if k ∈ ls then [] else s k

theorem clears_exec (ls : List Tape) (s : Mem) (B : Nat)
    (hB : ∀ k ∈ ls, (s k).length ≤ B) :
    Exec (clears ls) s (cleared ls s) (ls.length * (2 * B + 1) + 1) := by
  induction ls generalizing s with
  | nil =>
    have he : cleared [] s = s := by funext k; simp [cleared]
    rw [he]
    simpa only [clears, Act.run, List.length_nil, Nat.zero_mul, Nat.zero_add] using Exec.act .skip s
  | cons k ks ih =>
    let u := set s k []
    have hk := clear_exec k s
    have hrest := ih u (by
      intro j hj
      by_cases he : j = k
      · subst j; simp [u, set]
      · simpa [u, set, Function.update_of_ne he] using hB j (List.mem_cons_of_mem _ hj))
    have hnorm : cleared ks u = cleared (k :: ks) s := by
      funext j
      by_cases he : j = k
      · subst j; simp [cleared, u, set]
      · simp [cleared, u, set, Function.update_apply, he]
    rw [hnorm] at hrest
    have hkB := hB k (by simp)
    exact (hk.seq hrest).mono (by simp only [List.length_cons, Nat.succ_mul]; omega)

theorem scanModel_limits (ls : List Shape) (u i j : Nat) :
    let r := scanModel u i j ls
    let n := (layoutBits ls).length
    r.scan.length ≤ n ∧ r.row ≤ i ∧ r.col ≤ j ∧ r.count ≤ n ∧ r.field ≤ n := by
  induction ls with
  | nil => simp [scanModel, layoutBits]
  | cons sh ls ih =>
    obtain ⟨t, ns⟩ := sh
    have hlen : (layoutBits ((t, ns) :: ls)).length =
        t + ns.length + (rowsBits ns).length + 2 + (layoutBits ls).length := by simp [layoutBits]
    have hd : ((ns.drop i).headD 0) ≤ ns.sum := by
      have hh : (ns.take i).sum + (ns.drop i).sum = ns.sum := by
        rw [← List.sum_append, List.take_append_drop]
      have hi : (ns.drop i).headD 0 ≤ (ns.drop i).sum := by cases ns.drop i <;> simp
      omega
    have hs : (rowsBits (ns.drop (i + 1))).length ≤ (rowsBits ns).length := by
      have hh : (rowsBits (ns.take (i + 1))).length + (rowsBits (ns.drop (i + 1))).length =
          (rowsBits ns).length := by
        simp only [← List.length_append, rowsBits, ← List.flatMap_append, List.take_append_drop]
      omega
    by_cases h : u = t
    · simp only [scanModel, h, if_true, List.length_append, hlen]
      simp only [rowsBits_len] at *
      omega
    · dsimp only at ih
      simp only [scanModel, h, if_false, ScanResult.bump, hlen]
      omega

def active (xs : List Bool) (ls : List Shape) (off : Nat) (rev : List Bool) : Mem :=
  fun k =>
    match k with
    | .inp => xs
    | .layout => layoutBits ls
    | .offset => countBits off
    | .rev => rev
    | _ => []

theorem loadKey_exec (k : Address) (xs : List Bool) (ls : List Shape) (off : Nat) (rev : List Bool) :
    Exec loadKey (active (addressBits k ++ xs) ls off rev)
      (set (set (set (active xs ls off rev) .node (countBits k.1)) .row (countBits k.2.1))
        .col (countBits k.2.2)) (2 * k.1 + 2 * k.2.1 + 2 * k.2.2 + 6) := by
  obtain ⟨u, i, j⟩ := k
  let s := active (addressBits (u, i, j) ++ xs) ls off rev
  have hu : s .inp = countBits u ++ false :: (natE i ++ natE j ++ xs) := by
    simp [s, active, addressBits, natE_eq, List.append_assoc]
  have ha := unary_exec (a := .inp) (b := .node) (by decide) s u _ hu
  let s₁ := set (set s .inp (natE i ++ natE j ++ xs)) .node (countBits u)
  have ha' : Exec (unary .inp .node) s s₁ (2 * u + 2) := by
    simpa [s, s₁, active] using ha
  have hi : s₁ .inp = countBits i ++ false :: (natE j ++ xs) := by
    simp [s₁, active, set, natE_eq, List.append_assoc]
  have hb := unary_exec (a := .inp) (b := .row) (by decide) s₁ i _ hi
  let s₂ := set (set s₁ .inp (natE j ++ xs)) .row (countBits i)
  have hb' : Exec (unary .inp .row) s₁ s₂ (2 * i + 2) := by
    simpa [s₂, s₁, s, active, set] using hb
  have hj : s₂ .inp = countBits j ++ false :: xs := by
    simp [s₂, s₁, set, natE_eq, List.append_assoc]
  have hread := unary_exec (a := .inp) (b := .col) (by decide) s₂ j _ hj
  have hnorm : set (set s₂ .inp xs) .col (countBits j ++ s₂ .col) =
      set (set (set (active xs ls off rev) .node (countBits u)) .row (countBits i)) .col (countBits j) := by
    funext t
    cases t <;> simp [s₂, s₁, s, active, set]
  rw [hnorm] at hread
  exact (ha'.seq (hb'.seq hread)).mono (by dsimp; omega)

def foundState (s : Mem) (ok : Bool) (n : Nat) : Mem :=
  set (set s .result (countBits n)) .found (flagTape ok)

def seekIndex (cell : Bool) (ls : List Shape) (off : Nat) (k : Address) : Option Nat :=
  if cell then refAt ls off k else locate ls k

theorem lookup_exec (cell : Bool) (k : Address) (xs : List Bool) (ls : List Shape) (off : Nat) (rev : List Bool)
    (N : Nat) (hkey : k.1 + k.2.1 + k.2.2 ≤ N) (hl : (layoutBits ls).length ≤ N) (hoff : off ≤ N) :
    ∃ n ≤ 2 * N,
      ((seekIndex cell ls off k).isSome → seekIndex cell ls off k = some n) ∧
      Exec (lookupCode cell) (active (addressBits k ++ xs) ls off rev)
        (foundState (active xs ls off rev) (seekIndex cell ls off k).isSome n)
        (100 * (N + 1) ^ 2 + 100) := by
  obtain ⟨u, i, j⟩ := k
  change u + i + j ≤ N at hkey
  let base := active xs ls off rev
  let s₁ := set (set (set base .node (countBits u)) .row (countBits i)) .col (countBits j)
  let add := if cell then off else 0
  let s₂ := set s₁ .result (countBits add)
  have hload := loadKey_exec (u, i, j) xs ls off rev
  have hcopy : Exec (if cell then duplicate .offset .result .temp else .act .skip)
      s₁ s₂ (4 * off + 2) := by
    cases cell with
    | false =>
      have he : s₂ = s₁ := by
        have hr : s₁ .result = [] := by simp [s₁, base, active, set]
        simp [s₂, add, ← hr, set_self]
      rw [he]
      exact (Exec.act .skip s₁).mono (by omega)
    | true =>
      have hc := duplicate_exec (a := .offset) (b := .result) (tmp := .temp)
        (by decide) (by decide) (by decide) s₁ (by simp [s₁, base, active, set])
      simpa [s₂, add, s₁, base, active, set] using hc
  have hdup := duplicate_exec (a := .layout) (b := .scan) (tmp := .temp)
    (by decide) (by decide) (by decide) s₂ (by simp [s₂, s₁, base, active, set])
  have hcfg : set s₂ .scan (s₂ .layout ++ s₂ .scan) = scanInput base u i j add ls := by
    funext t
    cases t <;> simp [s₂, s₁, base, active, set, scanInput, scanMem, flagTape]
  have hlen : (s₂ .layout).length = (layoutBits ls).length := by simp [s₂, s₁, base, active, set]
  rw [hcfg, hlen] at hdup
  have hscan := scanLoop_exec ls base u i j add
  let sr := scanModel u i j ls
  let out := scanMem base u add sr
  have hlim := scanModel_limits ls u i j
  dsimp only at hlim
  have hclear := clears_exec seekCleanup out (N + 1) (by
    intro t ht
    simp only [seekCleanup, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp only [out, scanMem, sr] <;>
      try simp only [countBits_length]
    all_goals first | omega | unfold flagTape; split <;> simp)
  let res := seekIndex cell ls off (u, i, j)
  have hres :
      res = if sr.found then some (add + sr.index) else none := by
    have hloc := scanModel_correct ls u i j
    change (if sr.found then some sr.index else none) = _ at hloc
    cases cell <;> simp only [res, seekIndex, refAt, Bool.false_eq_true, if_false, if_true, add] <;>
      rw [← hloc] <;> split <;> simp
  have hflag : res.isSome = sr.found := by rw [hres]; split <;> simp_all
  have hout : cleared seekCleanup out = foundState base res.isSome (add + sr.index) := by
    funext t
    cases t <;> simp [cleared, seekCleanup, out, scanMem, foundState, base, active, set, hflag]
  rw [hout] at hclear
  refine ⟨add + sr.index, ?_, ?_, ?_⟩
  · have hb : sr.index ≤ slots ls := scanModel_index ls u i j
    have hc : ∀ ls : List Shape, slots ls ≤ (layoutBits ls).length := by
      intro shapes
      induction shapes with
      | nil => rfl
      | cons sh ls ih =>
        obtain ⟨t, ns⟩ := sh
        simp only [slots, List.map_cons, List.sum_cons, layoutBits, List.flatMap_cons,
          List.length_append, shapeBits_len, rowsBits_len] at *
        omega
    have hc' := hc ls
    cases cell <;> simp [add] <;> omega
  · change res.isSome = true → res = some (add + sr.index)
    rw [hres]
    split <;> simp
  · have hb : u + j + 1 ≤ N + 1 := by omega
    have hx : 50 * (u + j + 1) * (layoutBits ls).length ≤ 50 * (N + 1) ^ 2 := by
      rw [pow_two, Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hb (by omega))
    refine (hload.seq (hcopy.seq (hdup.seq (hscan.seq hclear)))).mono ?_
    simp only [seekCleanup, List.length_cons, List.length_nil,
      Nat.succ_eq_add_one] at *
    dsimp
    nlinarith only [hx, hkey, hl, hoff, Nat.zero_le N, Nat.zero_le (N * N)]

end Linker

namespace Linker

def records (rs : List Repetition) : List Bool := rs.flatMap recordBits

theorem word_run (o : VM.Op) (s : Mem) :
    (word o).run s = set s .rev ((VM.opCode o).reverse ++ s .rev) := by
  cases o with
  | save v =>
    cases v with
    | none => simp [word, actions, Act.run, VM.opCode, set_set, set]
    | some b => cases b <;> simp [word, actions, Act.run, VM.opCode, set_set, set]
  | emit b | test b => cases b <;> simp [word, actions, Act.run, VM.opCode, set_set, set]
  | _ => simp [word, actions, Act.run, VM.opCode, set_set, set]

theorem emitOnce_run (o : VM.Op) (s : Mem) :
    (emitOnce o).run s = set s .rev ((recordBits (once o)).reverse ++ s .rev) := by
  simp [emitOnce, actions, Act.run, word_run, recordBits, once, natE_eq, wordOf_correct,
    countBits, List.reverse_append, List.append_assoc, set_set, set]

theorem active_set_inp (xs ys : List Bool) (ls : List Shape) (off : Nat) (rev : List Bool) :
    set (active xs ls off rev) .inp ys = active ys ls off rev := by
  funext k
  cases k <;> simp [active, set]

theorem active_set_rev (xs : List Bool) (ls : List Shape) (off : Nat) (rev ys : List Bool) :
    set (active xs ls off rev) .rev ys = active xs ls off ys := by
  funext k
  cases k <;> simp [active, set]

theorem active_inc (xs : List Bool) (ls : List Shape) (off : Nat) (rev : List Bool) :
    Act.run (.push .offset true) (active xs ls off rev) = active xs ls (off + 1) rev := by
  funext k
  cases k <;> simp [active, set, Act.run, countBits_succ]

theorem dropAct_run (r : Tape) (n : Nat) (s : Mem) :
    (dropAct r n).run s = set s r ((s r).drop n) := by
  induction n generalizing s with
  | zero => simp [dropAct, Act.run, set_self]
  | succ n ih =>
    simp only [dropAct, Act.run, ih]
    rw [set_set]
    simp only [set, Function.update_self]
    cases s r <;> simp

theorem dropInput_act (header xs : List Bool) (ls : List Shape) (off : Nat) (rev : List Bool) :
    Exec (.act (dropAct .inp header.length)) (active (header ++ xs) ls off rev)
      (active xs ls off rev) 1 := by
  simpa [dropAct_run, active, List.drop_append_length, active_set_inp] using
    Exec.act (dropAct .inp header.length) (active (header ++ xs) ls off rev)

theorem emit_act (o : VM.Op) (xs : List Bool) (ls : List Shape) (off : Nat) (rev : List Bool) :
    Exec (.act (emitOnce o)) (active xs ls off rev)
      (active xs ls off ((recordBits (once o)).reverse ++ rev)) 1 := by
  simpa [emitOnce_run, active, active_set_rev] using Exec.act (emitOnce o) (active xs ls off rev)

theorem pushResult_exec (a : Bool) (xs : List Bool) (ls : List Shape) (off : Nat) (rev : List Bool)
    (n : Nat) (found : Bool) :
    Exec (pushResult a) (foundState (active xs ls off rev) found n)
      (active xs ls off ((records (readSlot a (if found then some n else none))).reverse ++ rev))
      (6 * n + 9) := by
  let base := active xs ls off rev
  cases found with
  | false =>
    let r := foundState base false n
    have hr : set r .result [] = base := by
      funext t
      cases t <;> simp [r, foundState, base, active, set, flagTape]
    have hclear := clear_exec .result r
    have hlen : (r .result).length = n := by simp [r, foundState, set]
    rw [hr, hlen] at hclear
    have ht : (nonempty .found).run r = false := by rfl
    have he := emit_act (if a then VM.Op.zeroA else VM.Op.zeroB) xs ls off rev
    simpa [records, readSlot, pushResult, pieces] using (Exec.no (p := _) ht (hclear.seq he)).mono
      (m := 6 * n + 9) (by omega)
  | true =>
    let r := foundState base true n
    let s₁ := set base .result (countBits n)
    let shift := (VM.opCode VM.Op.shift).reverse ++ rev
    let s₂ := set s₁ .rev shift
    have h₁ : Act.run (actions [.pop .found, word VM.Op.shift]) r = s₂ := by
      funext t
      cases t <;> simp [r, foundState, s₁, s₂, shift, actions, Act.run, word_run, base,
        active, set, flagTape]
    have hstart := Exec.act (actions [.pop .found, word VM.Op.shift]) r
    rw [h₁] at hstart
    have hcopy := duplicate_exec (a := .result) (b := .rev) (tmp := .temp)
      (by decide) (by decide) (by decide) s₂ (by simp [s₂, s₁, base, active, set])
    let s₃ := set s₁ .rev (countBits n ++ shift)
    have h₂ : set s₂ .rev (s₂ .result ++ s₂ .rev) = s₃ := by
      simp [s₂, s₁, set, set_set, s₃]
    have hlen : (s₂ .result).length = n := by simp [s₂, s₁, set]
    rw [h₂, hlen] at hcopy
    let read := if a then VM.Op.readA else VM.Op.readB
    let middle := (VM.opCode VM.Op.restore).reverse ++ (recordBits (once read)).reverse ++
      false :: (countBits n ++ shift)
    let s₄ := set s₁ .rev middle
    have h₃ : Act.run (actions [.push .rev false, emitOnce read, word VM.Op.restore]) s₃ = s₄ := by
      simp [actions, Act.run, emitOnce_run, word_run, s₃, s₄, middle, set_set,
        List.append_assoc, set]
    have hmid := Exec.act (actions [.push .rev false, emitOnce read, word VM.Op.restore]) s₃
    rw [h₃] at hmid
    have hmove := transfer_exec (a := .result) (b := .rev) (by decide) s₄
    have hlen₄ : (s₄ .result).length = n := by simp [s₄, s₁, set]
    have h₄ : set (set s₄ .result []) .rev ((s₄ .result).reverse ++ s₄ .rev) =
        active xs ls off (countBits n ++ middle) := by
      funext t
      cases t <;> simp [s₄, s₁, base, active, set]
    rw [h₄, hlen₄] at hmove
    have hout : Act.run (.push .rev false) (active xs ls off (countBits n ++ middle)) =
        active xs ls off ((records (readSlot a (some n))).reverse ++ rev) := by
      simp [Act.run, active_set_rev, active, middle, shift, read, readSlot, records,
        recordBits, wordOf_correct, natE_eq, List.reverse_append, List.reverse_cons, List.append_assoc]
    have hlast := Exec.act (.push .rev false) (active xs ls off (countBits n ++ middle))
    rw [hout] at hlast
    have hent : (nonempty .found).run r = true := by rfl
    exact (Exec.yes hent (hstart.seq (hcopy.seq (hmid.seq (hmove.seq hlast))))).mono (by omega)

theorem readCode_exec (a cell : Bool) (k : Address) (xs : List Bool) (ls : List Shape)
    (off : Nat) (rev : List Bool) (N : Nat)
    (hk : k.1 + k.2.1 + k.2.2 ≤ N) (hl : (layoutBits ls).length ≤ N) (ho : off ≤ N) :
    Exec (readCode a cell) (active (addressBits k ++ xs) ls off rev)
      (active xs ls off ((records (readSlot a (seekIndex cell ls off k))).reverse ++ rev))
      (300 * (N + 1) ^ 2) := by
  obtain ⟨n, hn, hloc, hlook⟩ := lookup_exec cell k xs ls off rev N hk hl ho
  let pick := seekIndex cell ls off k
  have he : (if pick.isSome then some n else none) = pick := by
    cases hp : pick with
    | none => rfl
    | some j =>
      have ht : pick.isSome = true := by simp [hp]
      simpa [pick, hp] using (hloc ht).symm
  have hpush := pushResult_exec a xs ls off rev n pick.isSome
  rw [he] at hpush
  have hseq := hlook.seq hpush
  have hle : 100 * (N + 1) ^ 2 + 100 + (6 * n + 9) ≤ 300 * (N + 1) ^ 2 := by
    nlinarith only [hn, Nat.zero_le N, Nat.zero_le (N * N)]
  exact hseq.mono hle

end Linker

namespace Linker

@[simp] theorem inpTop (b : Bool) (xs : List Bool) (ls : List Shape) (off : Nat) (rev : List Bool) :
    (Test.top .inp).run (active (b :: xs) ls off rev) = b := rfl

theorem popInput_act (b : Bool) (xs : List Bool) (ls : List Shape) (off : Nat) (rev : List Bool) :
    Exec (.act (.pop .inp)) (active (b :: xs) ls off rev) (active xs ls off rev) 1 := by
  simpa [Act.run, active, active_set_inp] using Exec.act (.pop .inp) (active (b :: xs) ls off rev)

theorem popEmit_act (b : Bool) (o : VM.Op) (xs : List Bool) (ls : List Shape) (off : Nat) (rev : List Bool) :
    Exec (.act (actions [.pop .inp, emitOnce o])) (active (b :: xs) ls off rev)
      (active xs ls off ((recordBits (once o)).reverse ++ rev)) 1 := by
  simpa [actions, Act.run, emitOnce_run, active, active_set_inp, active_set_rev] using
    Exec.act (actions [.pop .inp, emitOnce o]) (active (b :: xs) ls off rev)

@[simp] theorem records_once (o : VM.Op) : records [once o] = recordBits (once o) := by
  simp [records]

theorem records_append (a b : List Repetition) : records (a ++ b) = records a ++ records b :=
  List.flatMap_append

theorem addressBits_len (k : Address) :
    (addressBits k).length = k.1 + k.2.1 + k.2.2 + 3 := by
  simp [addressBits, natE_eq]
  omega

theorem out_exec (o : Out) (xs : List Bool) (ls : List Shape) (off : Nat) (rev : List Bool) (N : Nat)
    (hl : (layoutBits ls).length ≤ N) (ho : off ≤ N)
    (he : (eventBits (Event.emit o)).length ≤ N) :
    Exec outCode (active (eventBits (Event.emit o) ++ xs) ls off rev)
      (active xs ls off ((records (outputRecords ls o)).reverse ++ rev)) (320 * (N + 1) ^ 2) := by
  have quad : N + 1 ≤ (N + 1) ^ 2 := by
    nlinarith only [Nat.zero_le N, Nat.zero_le (N * N)]
  cases o with
  | literal b =>
    have htag := dropInput_act [true, false] (false :: b :: xs) ls off rev
    have hpop := popInput_act false (b :: xs) ls off rev
    have hbit := popEmit_act b (VM.Op.emit b) xs ls off rev
    cases b
    · exact (htag.seq (Exec.no (t := .top .inp) (by rfl)
        (hpop.seq (Exec.no (t := .top .inp) (by rfl) hbit)))).mono (by omega)
    · exact (htag.seq (Exec.no (t := .top .inp) (by rfl)
        (hpop.seq (Exec.yes (t := .top .inp) (by rfl) hbit)))).mono (by omega)
  | test k b =>
    have hk : k.1 + k.2.1 + k.2.2 ≤ N := by
      simp only [eventBits, outBits, List.length_append, List.length_cons, List.length_nil,
        addressBits_len] at he
      omega
    let rest := addressBits k ++ xs
    let acc := (records (readSlot true (locate ls k))).reverse ++ rev
    have htag := dropInput_act [true, false] (true :: b :: rest) ls off rev
    have hpop := popInput_act true (b :: rest) ls off rev
    have hread := readCode_exec true false k xs ls off rev N hk hl ho
    change Exec _ _ (active xs ls off acc) _ at hread
    have hemit := emit_act (VM.Op.test b) xs ls off acc
    have hout : active xs ls off ((recordBits (once (VM.Op.test b))).reverse ++ acc) =
        active xs ls off ((records (outputRecords ls (Out.test k b))).reverse ++ rev) := by
      simp [acc, outputRecords, records_append, List.reverse_append, List.append_assoc]
    rw [hout] at hemit
    have hcore := (popInput_act b rest ls off rev).seq (hread.seq hemit)
    cases b
    · exact (htag.seq (Exec.yes (t := .top .inp) (by rfl)
        (hpop.seq (Exec.no (t := .top .inp) (by rfl) hcore)))).mono (by omega)
    · exact (htag.seq (Exec.yes (t := .top .inp) (by rfl)
        (hpop.seq (Exec.yes (t := .top .inp) (by rfl) hcore)))).mono (by omega)

theorem cell_exec (c : Cell) (xs : List Bool) (ls : List Shape) (off : Nat) (rev : List Bool) (N : Nat)
    (hl : (layoutBits ls).length ≤ N) (ho : off ≤ N)
    (he : (eventBits (Event.cell c)).length ≤ N) :
    Exec cellCode (active (eventBits (Event.cell c) ++ xs) ls off rev)
      (active xs ls (off + 1) ((records (cellRecords ls off c)).reverse ++ rev)) (650 * (N + 1) ^ 2) := by
  have quad : N + 1 ≤ (N + 1) ^ 2 := by
    nlinarith only [Nat.zero_le N, Nat.zero_le (N * N)]
  let acc := (records (cellRecords ls off c)).reverse ++ rev
  have hi := Exec.act (.push .offset true) (active xs ls off acc)
  rw [active_inc] at hi
  cases c with
  | literal v =>
    cases v with
    | none =>
      have htag := dropInput_act [false, false] (false :: false :: false :: xs) ls off rev
      have hp := popInput_act false (false :: false :: xs) ls off rev
      have hstep : Act.run (actions [dropAct .inp 2, emitOnce (VM.Op.save none)])
          (active (false :: false :: xs) ls off rev) = active xs ls off acc := by
        simp [acc, cellRecords, actions, Act.run, dropAct_run, emitOnce_run, active,
          active_set_inp, active_set_rev]
      have hlin := Exec.act (actions [dropAct .inp 2, emitOnce (VM.Op.save none)])
        (active (false :: false :: xs) ls off rev)
      rw [hstep] at hlin
      exact (htag.seq ((Exec.no (t := .top .inp) (by rfl)
        (hp.seq (Exec.no (t := .top .inp) (by rfl) hlin))).seq hi)).mono (by omega)
    | some b =>
      have htag := dropInput_act [false, false] (false :: true :: b :: xs) ls off rev
      have ha := popInput_act false (true :: b :: xs) ls off rev
      have hb := popInput_act true (b :: xs) ls off rev
      have hc := popEmit_act b (VM.Op.save (some b)) xs ls off rev
      change Exec _ _ (active xs ls off acc) _ at hc
      cases b
      · exact (htag.seq ((Exec.no (t := .top .inp) (by rfl)
          (ha.seq (Exec.yes (t := .top .inp) (by rfl)
            (hb.seq (Exec.no (t := .top .inp) (by rfl) hc))))).seq hi)).mono (by omega)
      · exact (htag.seq ((Exec.no (t := .top .inp) (by rfl)
          (ha.seq (Exec.yes (t := .top .inp) (by rfl)
            (hb.seq (Exec.yes (t := .top .inp) (by rfl) hc))))).seq hi)).mono (by omega)
  | copy k =>
    have hk : k.1 + k.2.1 + k.2.2 ≤ N := by
      simp only [eventBits, cellBits, List.length_append, List.length_cons, List.length_nil,
        addressBits_len] at he
      omega
    let rest := addressBits k ++ xs
    let acc₁ := (records (readSlot true (refAt ls off k))).reverse ++ rev
    have htag := dropInput_act [false, false] (true :: false :: rest) ls off rev
    have hpop := popInput_act true (false :: rest) ls off rev
    have hread := readCode_exec true true k xs ls off rev N hk hl ho
    change Exec _ _ (active xs ls off acc₁) _ at hread
    have hemit := emit_act VM.Op.saveA xs ls off acc₁
    have hout : active xs ls off ((recordBits (once VM.Op.saveA)).reverse ++ acc₁) = active xs ls off acc := by
      simp [acc₁, acc, cellRecords, records_append, List.reverse_append, List.append_assoc]
    rw [hout] at hemit
    have hcore := (popInput_act false rest ls off rev).seq (hread.seq hemit)
    exact (htag.seq ((Exec.yes (t := .top .inp) (by rfl)
      (hpop.seq (Exec.no (t := .top .inp) (by rfl) hcore))).seq hi)).mono (by omega)
  | mul k l =>
    have hk : k.1 + k.2.1 + k.2.2 ≤ N := by
      simp only [eventBits, cellBits, List.length_append, List.length_cons, List.length_nil,
        addressBits_len] at he
      omega
    have hl' : l.1 + l.2.1 + l.2.2 ≤ N := by
      simp only [eventBits, cellBits, List.length_append, List.length_cons, List.length_nil,
        addressBits_len] at he
      omega
    let rest := addressBits k ++ (addressBits l ++ xs)
    let acc₁ := (records (readSlot true (refAt ls off k))).reverse ++ rev
    let acc₂ := (records (readSlot false (refAt ls off l))).reverse ++ acc₁
    have htag := dropInput_act [false, false] (true :: true :: rest) ls off rev
    have hpop := popInput_act true (true :: rest) ls off rev
    have hread₁ := readCode_exec true true k (addressBits l ++ xs) ls off rev N hk hl ho
    have hread₂ := readCode_exec false true l xs ls off acc₁ N hl' hl ho
    change Exec _ _ (active (addressBits l ++ xs) ls off acc₁) _ at hread₁
    change Exec _ _ (active xs ls off acc₂) _ at hread₂
    have hemit := emit_act VM.Op.saveProduct xs ls off acc₂
    have hout : active xs ls off ((recordBits (once VM.Op.saveProduct)).reverse ++ acc₂) = active xs ls off acc := by
      simp [acc₂, acc₁, acc, cellRecords, records_append, List.reverse_append, List.append_assoc]
    rw [hout] at hemit
    have hcore := (popInput_act true rest ls off rev).seq (hread₁.seq (hread₂.seq hemit))
    simp only [eventBits, cellBits, List.append_assoc, List.cons_append, List.nil_append]
    exact (htag.seq ((Exec.yes (t := .top .inp) (by rfl)
      (hpop.seq (Exec.yes (t := .top .inp) (by rfl) hcore))).seq hi)).mono (by omega)

end Linker

namespace Linker

def afterLayout (ls : List Shape) (e : Event) : List Shape := by
  cases e with
  | close sh => exact sh :: ls
  | cell _ | emit _ => exact ls

def afterOffset (off : Nat) (e : Event) : Nat := by
  cases e with
  | cell _ => exact off + 1
  | close _ => exact 0
  | emit _ => exact off

def eventRecords (ls : List Shape) (off : Nat) (e : Event) : List Repetition := by
  cases e with
  | cell c => exact cellRecords ls off c
  | close _ => exact []
  | emit o => exact outputRecords ls o

theorem event_dispatch_false (b : Bool) (xs : List Bool) (ls : List Shape) (off : Nat) (rev : List Bool)
    {out : Mem} {n : Nat}
    (h : Exec (if b then closeCode else cellCode) (active (false :: b :: xs) ls off rev) out n) :
    Exec eventCode (active (false :: b :: xs) ls off rev) out (n + 4) := by
  let start := active (false :: b :: xs) ls off rev
  let mid := set (active (b :: xs) ls off rev) .temp [false]
  have hmove : Act.run (.move .inp .temp) start = mid := by
    change set (set (active (false :: b :: xs) ls off rev) .inp (b :: xs)) .temp
      [false] = mid
    rw [active_set_inp]
  have hret : Act.run (.move .temp .inp) mid = start := by
    funext k
    cases k <;> simp [start, mid, Act.run, active, set]
  have ha := Exec.act (.move .inp .temp) start
  rw [hmove] at ha
  have hb := Exec.act (.move .temp .inp) mid
  rw [hret] at hb
  have ht : (Test.top .inp).run mid = b := rfl
  cases b
  · exact (Exec.no (t := .top .inp) (by rfl)
      (ha.seq (Exec.no (t := .top .inp) ht (hb.seq h)))).mono (by omega)
  · exact (Exec.no (t := .top .inp) (by rfl)
      (ha.seq (Exec.yes (t := .top .inp) ht (hb.seq h)))).mono (by omega)

theorem event_exec (e : Event) (xs : List Bool) (ls : List Shape) (off : Nat) (rev : List Bool) (N : Nat)
    (hl : (layoutBits ls).length ≤ N) (ho : off ≤ N) (he : (eventBits e).length ≤ N) :
    Exec eventCode (active (eventBits e ++ xs) ls off rev)
      (active xs (afterLayout ls e) (afterOffset off e) ((records (eventRecords ls off e)).reverse ++ rev))
      (700 * (N + 1) ^ 2) := by
  have quad : N + 1 ≤ (N + 1) ^ 2 := by
    nlinarith only [Nat.zero_le N, Nat.zero_le (N * N)]
  cases e with
  | emit o =>
    have h := out_exec o xs ls off rev N hl ho he
    exact (Exec.yes (t := .top .inp) (by rfl) h).mono (by omega)
  | cell c =>
    have h := cell_exec c xs ls off rev N hl ho he
    exact (event_dispatch_false false (cellBits c ++ xs) ls off rev h).mono (by omega)
  | close sh =>
    obtain ⟨t, ns⟩ := sh
    let start := active (eventBits (Event.close (t, ns)) ++ xs) ls off rev
    have h := close_exec start t ns xs rfl rfl rfl
    have heq : set (set (set start .inp xs) .layout (shapeBits (t, ns) ++ start .layout)) .offset [] =
        active xs ((t, ns) :: ls) 0 rev := by
      funext k
      cases k <;> simp [start, active, set, layoutBits]
    rw [heq] at h
    have hw := event_dispatch_false true (shapeBits (t, ns) ++ xs) ls off rev h
    exact hw.mono (by simp only [start, active, countBits_length]; omega)

theorem eventBits_pos (e : Event) : 0 < (eventBits e).length := by
  cases e with
  | close sh => cases sh; simp [eventBits]
  | _ => simp [eventBits]

theorem streamBits_len (es : List Event) : es.length ≤ (streamBits es).length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have hp := eventBits_pos e
    simp only [streamBits, List.flatMap_cons, List.length_cons, List.length_append] at *
    omega

theorem potential_event (e : Event) (ls : List Shape) (off : Nat) :
    (layoutBits (afterLayout ls e)).length + afterOffset off e ≤
      (layoutBits ls).length + off + (eventBits e).length := by
  cases e with
  | close sh =>
    obtain ⟨t, ns⟩ := sh
    simp [afterLayout, afterOffset, layoutBits, eventBits, shapeBits]
    omega
  | cell c =>
    simp [afterLayout, afterOffset, eventBits]
    omega
  | emit o => simp [afterLayout, afterOffset]

theorem resolve_cons (e : Event) (es : List Event) (ls : List Shape) (off : Nat) :
    resolve ls off (e :: es) =
      eventRecords ls off e ++ resolve (afterLayout ls e) (afterOffset off e) es := by
  cases e <;> simp [resolve, eventRecords, afterLayout, afterOffset]

set_option maxHeartbeats 1200000 in
theorem linkCode_exec (es : List Event) (ls : List Shape) (off : Nat) (rev : List Bool)
    (N : Nat) (hn : (layoutBits ls).length + off + (streamBits es).length ≤ N) :
    ∃ endLS endOff,
      Exec linkCode (active (streamBits es) ls off rev)
        (active [] endLS endOff ((records (resolve ls off es)).reverse ++ rev))
        ((700 * (N + 1) ^ 2 + 1) * es.length + 1) := by
  induction es generalizing ls off rev with
  | nil => exact ⟨ls, off, Exec.done (by rfl)⟩
  | cons e es ih =>
    have hp := eventBits_pos e
    have hcons : streamBits (e :: es) = eventBits e ++ streamBits es := rfl
    rw [hcons, List.length_append] at hn
    have h := event_exec e (streamBits es) ls off rev N (by omega) (by omega) (by omega)
    have hpot := potential_event e ls off
    obtain ⟨endLS, endOff, hr⟩ := ih (afterLayout ls e) (afterOffset off e)
      ((records (eventRecords ls off e)).reverse ++ rev) (by omega)
    have hout := congrArg records (resolve_cons e es ls off)
    rw [records_append] at hout
    have ht : (nonempty .inp).run (active (streamBits (e :: es)) ls off rev) = true := by
      have hnon : streamBits (e :: es) ≠ [] := by
        rw [hcons]
        intro he
        have hz := congrArg List.length he
        simp only [List.length_append, List.length_nil] at hz
        omega
      simp [Test.run, nonempty, active, hnon]
    have hexec := Exec.more ht h hr
    refine ⟨endLS, endOff, ?_⟩
    rw [hout, List.reverse_append, List.append_assoc]
    exact hexec.mono (by simp only [List.length_cons, Nat.mul_succ]; omega)

end Linker

open private maxPushBound from OMAReductions.R_mo_403860_R1_H2_R1_H2_R1

namespace Linker

abbrev ATape := Tape ⊕ Unit
abbrev AMem := ATape → List Bool
abbrev AStmt (L : Type) := TM2.Stmt (fun _ : ATape => Bool) L (Option Bool)

def fuelTape : ATape := .inr ()

def embMem (s : Mem) (gas : List Bool) : AMem := Sum.elim s (fun _ => gas)

def rawMem (s : AMem) : Mem := fun k => s (.inl k)

@[simp] theorem embMem_left (s : Mem) (gas : List Bool) (k : Tape) :
    embMem s gas (.inl k) = s k := rfl

@[simp] theorem embMem_fuel (s : Mem) (gas : List Bool) :
    embMem s gas fuelTape = gas := rfl

theorem embMem_update (s : Mem) (gas : List Bool) (k : Tape) (xs : List Bool) :
    Function.update (embMem s gas) (.inl k) xs = embMem (set s k xs) gas := by
  funext j
  cases j <;> simp [embMem, set, Function.update_apply]

theorem embMem_update_fuel (s : Mem) (gas xs : List Bool) :
    Function.update (embMem s gas) fuelTape xs = embMem s xs := by
  funext j
  cases j with
  | inl j => simp [fuelTape, Function.update_apply, embMem]
  | inr j => cases j; simp [fuelTape, embMem]

theorem mem_decomp (s : AMem) : embMem (rawMem s) (s fuelTape) = s := by
  funext k
  cases k with
  | inl k => rfl
  | inr k => cases k; rfl

def liftStmt {L Q : Type} (f : L → Q) (stop : Q) : Stmt L → AStmt Q
  | .push k g q => .push (.inl k) g (liftStmt f stop q)
  | .pop k g q => .pop (.inl k) g (liftStmt f stop q)
  | .peek k g q => .peek (.inl k) g (liftStmt f stop q)
  | .load g q => .load g (liftStmt f stop q)
  | .branch g q p => .branch g (liftStmt f stop q) (liftStmt f stop p)
  | .goto g => .goto (f ∘ g)
  | .halt => .goto (fun _ => stop)

def liftCfg {L Q : Type} (f : L → Q) (stop : Q) (gas : List Bool)
    (c : TM2.Cfg (fun _ : Tape => Bool) L (Option Bool)) :
      TM2.Cfg (fun _ : ATape => Bool) Q (Option Bool) :=
  ⟨some (c.l.elim stop f), c.var, embMem c.stk gas⟩

theorem liftAux {L Q : Type} (f : L → Q) (stop : Q)
    (q : Stmt L) (v : Option Bool) (s : Mem) (gas : List Bool) :
    TM2.stepAux (liftStmt f stop q) v (embMem s gas) =
      liftCfg f stop gas (TM2.stepAux q v s) := by
  induction q generalizing v s with
  | push k g q ih =>
    rw [liftStmt, TM2.stepAux.eq_1, TM2.stepAux.eq_1, embMem_update]
    exact ih v (set s k (g v :: s k))
  | pop k g q ih =>
    rw [liftStmt, TM2.stepAux.eq_3, TM2.stepAux.eq_3, embMem_update]
    exact ih (g v (s k).head?) (set s k (s k).tail)
  | peek k g q ih => exact ih (g v (s k).head?) s
  | load g q ih => exact ih (g v) s
  | branch g q p hq hp =>
    simp only [liftStmt, TM2.stepAux.eq_5]
    cases g v <;> first | exact hq v s | exact hp v s
  | goto | halt => rfl

inductive Phase (A B : Type) where
  | prep (l : A)
  | exec (l : B)
  | fill
  | wipe

def phaseEquiv {A B : Type} : Phase A B ≃ A ⊕ B ⊕ Bool where
  toFun
    | .prep a => .inl a
    | .exec b => .inr (.inl b)
    | .fill => .inr (.inr false)
    | .wipe => .inr (.inr true)
  invFun
    | .inl a => .prep a
    | .inr (.inl b) => .exec b
    | .inr (.inr false) => .fill
    | .inr (.inr true) => .wipe
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with a | b | b <;> first | rfl | cases b <;> rfl

instance [Fintype A] [Fintype B] : Fintype (Phase A B) := Fintype.ofEquiv _ phaseEquiv.symm

def wipeTapes : List ATape :=
  fuelTape :: ([.inp, .rev, .layout, .scan, .temp, .offset, .result, .node, .row,
    .col, .count, .field, .closeRev, .spare, .hit, .found, .budget, .work, .gas] : List Tape).map Sum.inl

def wipeStmt {L : Type} (next : L) : List ATape → AStmt L
  | [] => .load (fun _ => none) .halt
  | k :: ks => .peek k (fun _ o => o)
    (.branch Option.isNone (wipeStmt next ks)
      (.pop k (fun _ _ => none) (.goto (fun _ => next))))

abbrev wrapped (pre core : List Instr) : FinTM2 where
  K := ATape
  k₀ := .inl .inp
  k₁ := .inl .out
  Γ _ := Bool
  Λ := Phase (Fin (pre.length + 1)) (Fin (core.length + 1))
  main := .prep (pc pre 0)
  σ := Option Bool
  initialState := none
  m
    | .prep l => liftStmt Phase.prep Phase.fill ((machine pre).m l)
    | .exec l => .peek fuelTape (fun _ o => o)
        (.branch Option.isNone (.load (fun _ => none) (.goto (fun _ => .wipe)))
          (.pop fuelTape (fun _ _ => none) (liftStmt Phase.exec Phase.wipe ((machine core).m l))))
    | .fill => .pop (.inl .gas) (fun _ o => o)
        (.branch Option.isNone (.load (fun _ => none) (.goto (fun _ => .exec (pc core 0))))
          (.push fuelTape (fun _ => true) (.load (fun _ => none) (.goto (fun _ => .fill)))))
    | .wipe => wipeStmt .wipe wipeTapes

def rawLabel (c : (machine P).Cfg) : Prop := ∃ l, c.l = some l

def wCfg (pre core : List Instr) (lbl : (wrapped pre core).Λ) (s : Mem) (gas : List Bool) :
    (wrapped pre core).Cfg := ⟨some lbl, none, embMem s gas⟩

theorem prepStep {pre core : List Instr} {x y : (machine pre).Cfg}
    (h : (machine pre).step x = some y) (gas : List Bool) :
    (wrapped pre core).step (liftCfg Phase.prep Phase.fill gas x) =
      some (liftCfg Phase.prep Phase.fill gas y) := by
  obtain ⟨l, v, s⟩ := x
  cases l with
  | none => simp [FinTM2.step, TM2.step] at h
  | some l =>
    change some (TM2.stepAux ((machine pre).m l) v s) = some y at h
    rw [← Option.some.inj h]
    exact congrArg some (liftAux Phase.prep Phase.fill _ _ _ _)

theorem coreStep {pre core : List Instr} {x y : (machine core).Cfg}
    (h : (machine core).step x = some y) (hv : x.var = none) (a : Bool) (gas : List Bool) :
    (wrapped pre core).step (liftCfg Phase.exec Phase.wipe (a :: gas) x) =
      some (liftCfg Phase.exec Phase.wipe gas y) := by
  obtain ⟨l, v, s⟩ := x
  change v = none at hv
  subst v
  cases l with
  | none => simp [FinTM2.step, TM2.step] at h
  | some l =>
    change some (TM2.stepAux ((machine core).m l) none s) = some y at h
    rw [← Option.some.inj h]
    change some (TM2.stepAux (liftStmt Phase.exec Phase.wipe ((machine core).m l)) none
      (Function.update (embMem s (a :: gas)) fuelTape gas)) = _
    rw [embMem_update_fuel, liftAux]

theorem coreVar {P : List Instr} {x y : (machine P).Cfg}
    (h : (machine P).step x = some y) : y.var = none := by
  obtain ⟨l, v, s⟩ := x
  cases l with
  | none => simp [FinTM2.step, TM2.step] at h
  | some l =>
    change some (TM2.stepAux (translated P (P[l.val]?.getD .halt)) v s) = some y at h
    rw [← Option.some.inj h]
    cases P[l.val]?.getD .halt with
    | halt => rfl
    | act a next =>
      rw [translated, Act.emit_correct a (go P next) (fun s => cfg P next s) (by intros; rfl)]
      rfl
    | branch t j k =>
      rw [translated, Test.emit_correct t (go P j) (go P k) (fun s => cfg P j s) (fun s => cfg P k s)
        (by intros; rfl) (by intros; rfl)]
      cases ht : t.run s <;> simp only [ht, Bool.false_eq_true, if_false, if_true] <;> rfl

theorem iterNone {X : Type} (f : X → Option X) (n : Nat) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

theorem liftTimed {X Y : Type} {f : X → Option X} {g : Y → Option Y}
    (ok : X → Prop)
    (invariant : ∀ x y, f x = some y → ok y)
    (F : Nat → X → Y)
    (one : ∀ n x y, ok x → f x = some y → g (F (n + 1) x) = some (F n y))
    {x y : X} (n rem : Nat)
    (hx : ok x) (h : (flip bind f)^[n] (some x) = some y) :
    (flip bind g)^[n] (some (F (rem + n) x)) = some (F rem y) := by
  induction n generalizing x with
  | zero =>
    change some x = some y at h
    rw [Option.some.inj h]
    rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    change (flip bind f)^[n] (f x) = some y at h
    change (flip bind g)^[n] (g (F ((rem + n) + 1) x)) = _
    cases hf : f x with
    | none => rw [hf, iterNone] at h; cases h
    | some z =>
      rw [one _ _ _ hx hf]
      exact ih (invariant _ _ hf) (by simpa [hf] using h)

def prepLift {pre core : List Instr} {x y : (machine pre).Cfg} {n : Nat}
    (h : EvalsToInTime (machine pre).step x (some y) n) :
    EvalsToInTime (wrapped pre core).step (liftCfg Phase.prep Phase.fill [] x)
      (some (liftCfg Phase.prep Phase.fill [] y)) n := by
  exact ⟨⟨h.steps, liftTimed (fun _ => True) (by intros; trivial)
    (fun _ => liftCfg Phase.prep Phase.fill []) (by intros; apply prepStep; assumption)
    h.steps 0 trivial h.evals_in_steps⟩, h.steps_le_m⟩

def coreLift {pre core : List Instr} {x y : (machine core).Cfg} {n fuel : Nat}
    (h : EvalsToInTime (machine core).step x (some y) n) (hx : x.var = none) (hf : n ≤ fuel) :
    EvalsToInTime (wrapped pre core).step (liftCfg Phase.exec Phase.wipe (countBits fuel) x)
      (some (liftCfg Phase.exec Phase.wipe (countBits (fuel - h.steps)) y)) n := by
  have he : fuel - h.steps + h.steps = fuel := by have := h.steps_le_m; omega
  refine ⟨⟨h.steps, ?_⟩, h.steps_le_m⟩
  have hh := liftTimed (g := (wrapped pre core).step) (fun x => x.var = none) (fun _ _ he => coreVar he)
    (fun n => liftCfg Phase.exec Phase.wipe (countBits n)) (by
      intro n x y hx h
      rw [countBits_succ]
      exact coreStep (pre := pre) h hx true _) h.steps (fuel - h.steps) hx h.evals_in_steps
  simpa [he] using hh

end Linker

namespace Linker

def fillRun (pre core : List Instr) (s : Mem) (gas : List Bool) :
    EvalsToInTime (wrapped pre core).step (wCfg pre core .fill s gas)
      (some (wCfg pre core (.exec (pc core 0)) (set s .gas [])
        (countBits (s .gas).length ++ gas))) ((s .gas).length + 1) := by
  generalize hs : s .gas = xs
  induction xs generalizing s gas with
  | nil =>
    have hnorm : set s .gas [] = s := by rw [← hs, set_self]
    rw [hnorm]
    refine stepOnce ?_
    change some (TM2.stepAux ((wrapped pre core).m .fill) none (embMem s gas)) = _
    simp only [wrapped, TM2.stepAux.eq_3, TM2.stepAux.eq_5, embMem_left, hs, List.head?_nil,
      List.tail_nil, Option.isNone_none, Bool.cond_true, TM2.stepAux.eq_4, TM2.stepAux.eq_6,
      embMem_update, hnorm]
    rfl
  | cons b xs ih =>
    let u := set s .gas xs
    have ht : u .gas = xs := by simp [u, set]
    have hr := ih u (true :: gas) ht
    have hnorm : set u .gas [] = set s .gas [] := by simp [u, set_set]
    rw [hnorm] at hr
    have hstep : (wrapped pre core).step (wCfg pre core .fill s gas) =
        some (wCfg pre core .fill u (true :: gas)) := by
      change some (TM2.stepAux ((wrapped pre core).m .fill) none (embMem s gas)) = _
      cases b <;> (simp [wrapped, hs, embMem_update, embMem_update_fuel, wCfg, u] <;> rfl)
    have he : countBits (b :: xs).length ++ gas = countBits xs.length ++ true :: gas := by
      simp [countBits, List.replicate_succ', List.append_assoc]
    rw [he]
    have hh := join (stepOnce hstep) hr
    exact ⟨hh.toEvalsTo, by have := hh.steps_le_m; simp only [List.length_cons]; omega⟩

theorem coreTerminates {pre core : List Instr} (gas : List Bool) (x : (machine core).Cfg) (hx : x.var = none) :
    ∃ s g, Nonempty (EvalsToInTime (wrapped pre core).step (liftCfg Phase.exec Phase.wipe gas x)
      (some (wCfg pre core .wipe s g)) (gas.length + 1)) := by
  induction gas generalizing x with
  | nil =>
    obtain ⟨l, v, s⟩ := x
    change v = none at hx
    subst v
    cases l with
    | none =>
      exact ⟨s, [], ⟨⟨EvalsTo.refl _ _, Nat.zero_le _⟩⟩⟩
    | some l =>
      exact ⟨s, [], ⟨stepOnce rfl⟩⟩
  | cons a gas ih =>
    cases hl : x.l with
    | none =>
      exact ⟨x.stk, a :: gas, ⟨⟨⟨0, by simp [liftCfg, hl, hx, wCfg]⟩, Nat.zero_le _⟩⟩⟩
    | some l =>
      let y := TM2.stepAux ((machine core).m l) x.var x.stk
      have hstep : (machine core).step x = some y := by
        obtain ⟨l', v, st⟩ := x
        change l' = some l at hl
        subst l'
        rfl
      obtain ⟨s, g, ⟨hr⟩⟩ := ih y (coreVar hstep)
      have he := join (stepOnce (coreStep hstep hx a gas)) hr
      refine ⟨s, g, ⟨⟨he.toEvalsTo, ?_⟩⟩⟩
      have := he.steps_le_m
      simp only [List.length_cons]
      omega

def wipeWeight (ks : List ATape) (s : AMem) : Nat := (ks.map fun k => (s k).length).sum

theorem wipeWeight_pop (ks : List ATape) (s : AMem) (k : ATape) :
    wipeWeight ks (Function.update s k (s k).tail) ≤ wipeWeight ks s := by
  induction ks with
  | nil => simp [wipeWeight]
  | cons j js ih =>
    simp only [wipeWeight, List.map_cons, List.sum_cons] at *
    by_cases h : j = k
    · subst j
      simp only [Function.update_self, List.length_tail]
      omega
    · rw [Function.update_of_ne h]
      omega

theorem wipeWeight_pop_lt (ks : List ATape) (s : AMem) (k : ATape)
    (hmem : k ∈ ks) (h : s k ≠ []) :
    wipeWeight ks (Function.update s k (s k).tail) < wipeWeight ks s := by
  induction ks with
  | nil => simp at hmem
  | cons j js ih =>
    by_cases hEq : j = k
    · subst j
      have hm := wipeWeight_pop js s k
      have hlen : 0 < (s k).length := List.length_pos_iff.mpr h
      simp only [wipeWeight, List.map_cons, List.sum_cons, Function.update_self, List.length_tail] at *
      omega
    · have hmem' : k ∈ js := by simpa [Ne.symm hEq] using hmem
      have hm := ih hmem'
      simp only [wipeWeight, List.map_cons, List.sum_cons, Function.update_of_ne hEq] at hm ⊢
      omega

theorem wipeAux {L : Type} (ks : List ATape) (s : AMem) (next : L) (v : Option Bool) :
    ((∀ k ∈ ks, s k = []) ∧ TM2.stepAux (wipeStmt next ks) v s = ⟨none, none, s⟩) ∨
      ∃ k ∈ ks, s k ≠ [] ∧ TM2.stepAux (wipeStmt next ks) v s =
        ⟨some next, none, Function.update s k (s k).tail⟩ := by
  induction ks generalizing v with
  | nil => exact Or.inl ⟨by simp, rfl⟩
  | cons k ks ih =>
    cases h : s k with
    | nil =>
      rcases ih none with ⟨he, heq⟩ | ⟨j, hj, hn, heq⟩
      · left
        refine ⟨?_, ?_⟩
        · intro j hj
          rcases List.mem_cons.mp hj with rfl | hj
          · exact h
          · exact he _ hj
        · simpa [wipeStmt, h] using heq
      · exact Or.inr ⟨j, List.mem_cons_of_mem _ hj, hn, by simpa [wipeStmt, h] using heq⟩
    | cons b bs =>
      exact Or.inr ⟨k, by simp, by simp [h], by simp [wipeStmt, h]⟩

def wipeCfg (pre core : List Instr) (s : AMem) : (wrapped pre core).Cfg :=
  ⟨some .wipe, none, s⟩

def finalStk (ys : List Bool) : AMem := fun k => if k = Sum.inl Tape.out then ys else []

theorem wipe_all_empty {s : AMem} (he : ∀ k ∈ wipeTapes, s k = []) :
    s = finalStk (s (Sum.inl Tape.out)) := by
  have hEmpty (j : ATape) (h : j ≠ Sum.inl Tape.out) : s j = [] := by
    apply he
    cases j with
    | inl k => cases k <;> first | exact False.elim (h rfl) | simp [wipeTapes, fuelTape]
    | inr k => cases k; simp [wipeTapes, fuelTape]
  funext j
  by_cases hj : j = Sum.inl Tape.out
  · simp [finalStk, hj]
  · simp [finalStk, hj, hEmpty j hj]

abbrev WCfg (L : Type) := TM2.Cfg (fun _ : ATape => Bool) L (Option Bool)

set_option maxHeartbeats 1500000 in
theorem wipe_eval {L : Type} (f : WCfg L → Option (WCfg L)) (next : L)
    (hf : ∀ s, f ⟨some next, none, s⟩ =
      some (TM2.stepAux (wipeStmt next wipeTapes) none s)) (s : AMem) :
    Nonempty (EvalsToInTime f ⟨some next, none, s⟩
      (some ⟨none, none, finalStk (s (.inl .out))⟩) (wipeWeight wipeTapes s + 1)) := by
  generalize h : wipeWeight wipeTapes s = n
  induction n using Nat.strong_induction_on generalizing s with
  | h n ih =>
    rcases wipeAux wipeTapes s next none with ⟨he, heq⟩ | ⟨k, hk, hn, heq⟩
    · have hstk := wipe_all_empty he
      have hstep : f ⟨some next, none, s⟩ = some ⟨none, none, finalStk (s (.inl .out))⟩ := by
        rw [hf, heq]
        exact congrArg (fun st : AMem => some (⟨none, none, st⟩ : WCfg L)) hstk
      exact ⟨⟨(stepOnce hstep).toEvalsTo, Nat.succ_le_succ (Nat.zero_le n)⟩⟩
    · let u := Function.update s k (s k).tail
      have hw := wipeWeight_pop_lt wipeTapes s k hk hn
      rw [h] at hw
      change wipeWeight wipeTapes u < n at hw
      obtain ⟨hr⟩ := ih (wipeWeight wipeTapes u) hw u rfl
      have hkout : Sum.inl Tape.out ≠ k := by
        intro hEq
        rw [← hEq] at hk
        exact (by simp [wipeTapes, fuelTape] : Sum.inl Tape.out ∉ wipeTapes) hk
      have hu : u (.inl .out) = s (.inl .out) := Function.update_of_ne hkout _ _
      rw [hu] at hr
      have hstep : f ⟨some next, none, s⟩ = some ⟨some next, none, u⟩ := by
        rw [hf, heq]
      let hjoin := join (stepOnce hstep) hr
      exact ⟨⟨hjoin.toEvalsTo, by have := hjoin.steps_le_m; omega⟩⟩

theorem wipe_run (pre core : List Instr) (s : AMem) :
    Nonempty (EvalsToInTime (wrapped pre core).step (wipeCfg pre core s)
      (some (haltList (wrapped pre core) (s (.inl .out)))) (wipeWeight wipeTapes s + 1)) := by
  have hc : (⟨none, none, finalStk (s (.inl .out))⟩ : (wrapped pre core).Cfg) =
      haltList (wrapped pre core) (s (.inl .out)) := by
    have hh : finalStk (s (.inl .out)) = (haltList (wrapped pre core) (s (.inl .out))).stk := by
      funext k
      by_cases h : k = Sum.inl Tape.out
      · subst k; rfl
      · change (if k = Sum.inl Tape.out then s (.inl .out) else []) =
            (if _ : k = Sum.inl Tape.out then s (.inl .out) else [])
        rfl
    exact congrArg (fun st : AMem => (⟨none, none, st⟩ : (wrapped pre core).Cfg)) hh
  rw [← hc]
  exact wipe_eval (wrapped pre core).step .wipe (fun _ => rfl) s

theorem wipeWeight_le (ks : List ATape) (s : AMem) (B : Nat)
    (hB : ∀ k, (s k).length ≤ B) : wipeWeight ks s ≤ ks.length * B := by
  induction ks with
  | nil => simp [wipeWeight]
  | cons k ks ih =>
    have hk := hB k
    simp only [wipeWeight, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul] at *
    omega

end Linker

namespace Linker

def pushFuel : Nat → Act
  | 0 => .skip
  | n + 1 => .seq (.push .gas true) (pushFuel n)

theorem pushFuel_run (n : Nat) (s : Mem) :
    (pushFuel n).run s = set s .gas (countBits n ++ s .gas) := by
  induction n generalizing s with
  | zero => simp [pushFuel, Act.run, set_self]
  | succ n ih =>
    simp only [pushFuel, Act.run, ih]
    rw [set_set, countBits_succ]
    simp only [set, Function.update_self, List.cons_append]
    have he : countBits n ++ [true] = true :: countBits n := by
      rw [← show countBits 1 = [true] by rfl, ← countBits_add, countBits_succ]
    rw [← List.singleton_append, ← List.append_assoc, he]
    rfl

def pump (counter : Tape) (body : Code) : Code :=
  .loop (nonempty counter) (.seq (.act (.pop counter)) body)

theorem pump_exec {ctr : Tape} (hc : ctr ≠ .gas) (body : Code) (A B : Nat)
    (Good : Mem → Prop) (stable : ∀ (s : Mem), Good s →
      (∀ xs, Good (set s ctr xs)) ∧ (∀ xs, Good (set s .gas xs)))
    (work : ∀ s, Good s → Exec body s (set s .gas (countBits A ++ s .gas)) B)
    (s : Mem) (hg : Good s) :
    Exec (pump ctr body) s
      (set (set s ctr []) .gas (countBits (A * (s ctr).length) ++ s .gas))
      ((B + 2) * (s ctr).length + 1) := by
  generalize hs : s ctr = xs
  induction xs generalizing s with
  | nil =>
    have he : set s ctr [] = s := by rw [← hs, set_self]
    simp only [he, List.length_nil, Nat.mul_zero, Nat.zero_add, countBits_zero,
      List.nil_append, set_self]
    exact Exec.done (t := nonempty ctr) (by simp [nonempty, Test.run, hs])
  | cons b xs ih =>
    let mid := set s ctr xs
    let next := set mid .gas (countBits A ++ s .gas)
    have hmid : Act.run (.pop ctr) s = mid := by simp [Act.run, mid, hs]
    have hp := Exec.act (.pop ctr) s
    rw [hmid] at hp
    have hw := work mid ((stable s hg).1 xs)
    have hm : mid .gas = s .gas := by simp [mid, set, Function.update_of_ne hc.symm]
    rw [hm] at hw
    have hnext : next ctr = xs := by simp [next, mid, set, Function.update_of_ne hc]
    have hn : Good next := (stable mid ((stable s hg).1 xs)).2 _
    have hrest := ih next hn hnext
    have hnorm :
        set (set next ctr []) .gas (countBits (A * xs.length) ++ next .gas) =
          set (set s ctr []) .gas (countBits (A * (b :: xs).length) ++ s .gas) := by
      have hgas : next .gas = countBits A ++ s .gas := by simp [next, set]
      rw [hgas]
      dsimp only [next, mid]
      rw [set_comm (set s ctr xs) hc.symm, set_set, set_set, List.length_cons,
        Nat.mul_succ, countBits_add, List.append_assoc]
    rw [hnorm] at hrest
    have ht : (nonempty ctr).run s = true := by simp [nonempty, Test.run, hs]
    exact (Exec.more ht (hp.seq hw) hrest).mono (by
      simp only [List.length_cons, Nat.mul_succ]
      omega)

def clockOne (K : Nat) : Code := pump .col (.act (pushFuel K))

def clockTwo (K : Nat) : Code :=
  pump .row (.seq (duplicate .budget .col .temp) (clockOne K))

def clockThree (K : Nat) : Code :=
  pump .node (.seq (duplicate .budget .row .temp) (clockTwo K))

def clockCode (K : Nat) : Code :=
  pieces [duplicate .inp .budget .temp, .act (.push .budget true),
    duplicate .budget .node .temp, clockThree K, clear .budget]

theorem clockOne_exec (K : Nat) (s : Mem) :
    Exec (clockOne K) s (set (set s .col []) .gas (countBits (K * (s .col).length) ++ s .gas))
      (3 * (s .col).length + 1) := by
  exact pump_exec (by decide) (.act (pushFuel K)) K 1 (fun _ => True) (by simp)
    (fun s _ => by simpa only [pushFuel_run] using Exec.act (pushFuel K) s) s trivial

theorem clockTwo_exec (K T : Nat) (s : Mem) (hb : (s .budget).length = T)
    (hc : s .col = []) (ht : s .temp = []) :
    Exec (clockTwo K) s (set (set s .row []) .gas (countBits (K * T * (s .row).length) ++ s .gas))
      ((7 * T + 5) * (s .row).length + 1) := by
  refine pump_exec (by decide) _ (K * T) (7 * T + 3)
    (fun s => (s .budget).length = T ∧ s .col = [] ∧ s .temp = []) ?_ ?_ s ⟨hb, hc, ht⟩
  · intro t h
    simp [set, h]
  · intro t h
    obtain ⟨h1, h2, h3⟩ := h
    have hdup := duplicate_exec (a := .budget) (b := .col) (tmp := .temp)
      (by decide) (by decide) (by decide) t h3
    rw [h2, List.append_nil, h1] at hdup
    have hone := clockOne_exec K (set t .col (t .budget))
    have hlen : (set t .col (t .budget) .col).length = T := by simp [set, h1]
    have hh : set (set (set t .col (t .budget)) .col []) .gas
        (countBits (K * T) ++ set t .col (t .budget) .gas) =
        set t .gas (countBits (K * T) ++ t .gas) := by
      simp only [set_set, show set t .col (t .budget) .gas = t .gas by simp [set], ← h2, set_self]
    rw [hlen, hh] at hone
    exact (hdup.seq hone).mono (by omega)

theorem clockThree_exec (K T : Nat) (s : Mem) (hb : (s .budget).length = T)
    (hr : s .row = []) (hc : s .col = []) (ht : s .temp = []) :
    Exec (clockThree K) s
      (set (set s .node []) .gas (countBits (K * T * T * (s .node).length) ++ s .gas))
      ((((7 * T + 5) * T + 4 * T + 5)) * (s .node).length + 1) := by
  let B := (7 * T + 5) * T + 4 * T + 3
  change Exec _ _ _ ((B + 2) * (s .node).length + 1)
  refine pump_exec (by decide) _ (K * T * T) B
    (fun s => (s .budget).length = T ∧ s .row = [] ∧ s .col = [] ∧ s .temp = []) ?_ ?_ s ⟨hb, hr, hc, ht⟩
  · intro t h
    simp [set, h]
  · intro t h
    obtain ⟨h1, h2, h3, h4⟩ := h
    have hdup := duplicate_exec (a := .budget) (b := .row) (tmp := .temp)
      (by decide) (by decide) (by decide) t h4
    rw [h2, List.append_nil, h1] at hdup
    let r := set t .row (t .budget)
    have htwo := clockTwo_exec K T r (by simp [r, h1, set])
      (by simp [r, h3, set]) (by simp [r, h4, set])
    have hlen : (r .row).length = T := by simp [r, h1, set]
    have hn : set (set r .row []) .gas (countBits (K * T * T) ++ r .gas) =
        set t .gas (countBits (K * T * T) ++ t .gas) := by
      dsimp only [r]
      rw [set_set, show set t .row (t .budget) .gas = t .gas by simp [set], ← h2, set_self]
    rw [hlen, hn] at htwo
    exact (hdup.seq htwo).mono (by dsimp [B]; omega)

def initial (xs : List Bool) : Mem := active xs [] 0 []

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
theorem clock_exec (K : Nat) (xs : List Bool) :
    Exec (clockCode K) (initial xs) (set (initial xs) .gas (countBits (K * (xs.length + 1) ^ 3)))
      (40 * (xs.length + 1) ^ 3) := by
  let start := initial xs
  let T := xs.length + 1
  let s₁ := set start .budget xs
  let s₂ := set start .budget (true :: xs)
  let s₃ := set s₂ .node (true :: xs)
  have hcopy := duplicate_exec (a := .inp) (b := .budget) (tmp := .temp)
    (by decide) (by decide) (by decide) start rfl
  have ha : Exec (duplicate .inp .budget .temp) start s₁ (4 * xs.length + 2) := by
    simpa [start, s₁, initial, active] using hcopy
  have hb : Exec (.act (.push .budget true)) s₁ s₂ 1 := by
    simpa [s₁, s₂, Act.run, set_set, set] using Exec.act (.push .budget true) s₁
  have hfill := duplicate_exec (a := .budget) (b := .node) (tmp := .temp)
    (by decide) (by decide) (by decide) s₂ (by simp [s₂, start, initial, active, set])
  have hc : Exec (duplicate .budget .node .temp) s₂ s₃ (4 * T + 2) := by
    simpa [s₂, s₃, start, initial, active, set, T] using hfill
  have hp := clockThree_exec K T s₃ (by simp [s₃, s₂, T, set])
    (by simp [s₃, s₂, start, initial, active, set])
    (by simp [s₃, s₂, start, initial, active, set])
    (by simp [s₃, s₂, start, initial, active, set])
  have hdlen : (s₃ .node).length = T := by simp [s₃, set, T]
  have hdgas : s₃ .gas = [] := by simp [s₃, s₂, start, initial, active, set]
  rw [hdlen, hdgas, List.append_nil, show K * T * T * T = K * T ^ 3 by ring] at hp
  let s₄ := set (set s₃ .node []) .gas (countBits (K * T ^ 3))
  have he := clear_exec .budget s₄
  have hlen : (s₄ .budget).length = T := by simp [s₄, s₃, s₂, set, T]
  have hout : set s₄ .budget [] = set start .gas (countBits (K * T ^ 3)) := by
    funext k
    cases k <;> simp [s₄, s₃, s₂, start, initial, active, set]
  rw [hlen, hout] at he
  refine (ha.seq (hb.seq (hc.seq (hp.seq he)))).mono ?_
  change _ ≤ 40 * T ^ 3
  have h₁ : 1 ≤ T := by omega
  have h₂ : T ≤ T * T := by simpa using Nat.mul_le_mul_left T h₁
  have h₃ : T * T ≤ T * T * T := by simpa using Nat.mul_le_mul_left (T * T) h₁
  nlinarith only [h₁, h₂, h₃, Nat.zero_le xs.length, show T = xs.length + 1 from rfl]

end Linker

namespace Linker

open OMA.R_mo_403860_R1_H2_R1_H2_R1 (iter_step_stk_length_le initList_stk_length_le)

def program (p : Code) : List Instr := p.asm 0 p.size

theorem program_slice (p : Code) : Slice (program p) p 0 p.size :=
  ⟨[], [], rfl, by simp [program]⟩

theorem Exec.eval {P : List Instr} (h : Exec p s t m) (sl : Slice P p a b) :
    Nonempty (EvalsToInTime (machine P).step (cfg P a s) (some (cfg P b t)) m) := by
  obtain ⟨n, hn, hr⟩ := h
  obtain ⟨he⟩ := hr.sim sl
  exact ⟨⟨he.toEvalsTo, he.steps_le_m.trans hn⟩⟩

theorem endStep (p : Code) (s : Mem) :
    (machine (program p)).step (cfg (program p) p.size s) = some ⟨none, none, s⟩ := by
  have hlen : (program p).length = p.size := Code.asm_length _ _ _
  have hout : (program p)[min p.size (program p).length]? = none := by simp [hlen]
  change some (TM2.stepAux (translated (program p)
    ((program p)[min p.size (program p).length]?.getD .halt)) none s) = _
  rw [hout]
  rfl

def finalCode : Code := .seq (transfer .rev .out) (.act (.push .out true))

def coreCode : Code := .seq linkCode finalCode

def coreP : List Instr := program coreCode

def cap : Nat := 1000 + 2000 * maxPushBound (machine coreP)

def prepP : List Instr := program (clockCode cap)

abbrev tm : FinTM2 := wrapped prepP coreP

def setup (xs : List Bool) : Mem := set (initial xs) .gas (countBits (cap * (xs.length + 1) ^ 3))

theorem rawInit_eq (P : List Instr) (xs : List Bool) :
    initList (machine P) xs = cfg P 0 (initial xs) := by
  have hstk : (initList (machine P) xs).stk = initial xs := by
    funext k
    cases k <;> rfl
  exact congrArg (fun st : Mem => (⟨some (pc P 0), none, st⟩ : (machine P).Cfg)) hstk

theorem actualInit_eq (xs : List Bool) :
    initList tm xs = liftCfg Phase.prep Phase.fill [] (cfg prepP 0 (initial xs)) := by
  have hstk : (initList tm xs).stk = embMem (initial xs) [] := by
    funext k
    cases k with
    | inl k => cases k <;> rfl
    | inr k => cases k; rfl
  exact congrArg (fun st : AMem =>
    (⟨some (Phase.prep (pc prepP 0)), none, st⟩ : tm.Cfg)) hstk

theorem boot (xs : List Bool) :
    Nonempty (EvalsToInTime tm.step (initList tm xs)
      (some (liftCfg Phase.exec Phase.wipe (countBits (cap * (xs.length + 1) ^ 3))
        (cfg coreP 0 (initial xs)))) ((cap + 42) * (xs.length + 1) ^ 3)) := by
  obtain ⟨hr⟩ := (clock_exec cap xs).eval (program_slice (clockCode cap))
  have hp : EvalsToInTime tm.step (initList tm xs)
      (some (wCfg prepP coreP .fill (setup xs) [])) (40 * (xs.length + 1) ^ 3 + 1) := by
    rw [actualInit_eq]
    exact join (prepLift hr) (stepOnce (prepStep (endStep (clockCode cap) (setup xs)) []))
  have hfill := fillRun prepP coreP (setup xs) []
  have hnorm : set (setup xs) .gas [] = initial xs := by
    rw [setup, set_set, ← show initial xs .gas = [] by rfl, set_self]
  have hlen : ((setup xs) .gas).length = cap * (xs.length + 1) ^ 3 := by
    simp [setup, set]
  rw [hnorm, hlen, List.append_nil] at hfill
  have hu := join hp hfill
  have hlo : 1 ≤ (xs.length + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
  refine ⟨⟨hu.toEvalsTo, ?_⟩⟩
  have := hu.steps_le_m
  rw [Nat.add_mul]
  omega

noncomputable def prefixPoly : Polynomial Nat :=
  Polynomial.C (2 * cap + 44) * (Polynomial.X + 1) ^ 3

noncomputable def totalPoly : Polynomial Nat :=
  prefixPoly + Polynomial.C wipeTapes.length *
    (Polynomial.X + prefixPoly * Polynomial.C (maxPushBound tm)) + 1

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
theorem totalRun (xs : List Bool) :
    ∃ ys : List Bool, Nonempty (TM2OutputsInTime tm xs (some ys) (totalPoly.eval xs.length)) := by
  obtain ⟨hboot⟩ := boot xs
  obtain ⟨s, g, ⟨hc⟩⟩ := coreTerminates
    (pre := prepP) (countBits (cap * (xs.length + 1) ^ 3))
    (cfg coreP 0 (initial xs)) rfl
  have hpre := join hboot hc
  let c := wCfg prepP coreP .wipe s g
  have hlo : 1 ≤ (xs.length + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
  have hprefix : hpre.steps ≤ prefixPoly.eval xs.length := by
    have h := hpre.steps_le_m
    simp only [prefixPoly, countBits_length, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
      Nat.add_mul, Nat.mul_assoc] at h ⊢
    omega
  have hlen (k : ATape) : (c.stk k).length ≤ xs.length + prefixPoly.eval xs.length * maxPushBound tm := by
    have hi := initList_stk_length_le tm xs k
    have hj := iter_step_stk_length_le tm hpre.steps (initList tm xs) c hpre.evals_in_steps k
    have hk := Nat.mul_le_mul_right (maxPushBound tm) hprefix
    exact hj.trans (Nat.add_le_add hi hk)
  let ys := s .out
  obtain ⟨hclean⟩ := wipe_run prepP coreP (embMem s g)
  let hh := join hpre hclean
  have hw := wipeWeight_le wipeTapes (embMem s g) _ hlen
  refine ⟨ys, ⟨⟨hh.toEvalsTo, ?_⟩⟩⟩
  have hsteps : hh.steps = hpre.steps + hclean.steps := by
    exact Nat.add_comm hclean.steps hpre.steps
  have hcleanup := hclean.steps_le_m
  change hh.steps ≤ _
  simp only [totalPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_one]
  omega

noncomputable def link (xs : List Bool) : List Bool := Classical.choose (totalRun xs)

noncomputable def witness : TM2ComputableInPolyTime id id link where
  tm := tm
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := totalPoly
  outputsFun xs := by
    change TM2OutputsInTime tm (xs.map id) (some ((link xs).map id)) _
    rw [List.map_id xs, List.map_id (link xs)]
    exact Classical.choice (Classical.choose_spec (totalRun xs))

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
theorem coreValid (es : List Event) :
    ∃ (ls : List Shape) (off : Nat), Nonempty (EvalsToInTime (machine coreP).step (cfg coreP 0 (initial (streamBits es)))
      (some (cfg coreP coreCode.size
        (set (active [] ls off []) .out (true :: records (resolve [] 0 es))))) 
      (cap * ((streamBits es).length + 1) ^ 3)) := by
  -- The successful run can leave the layout and offset on their work stacks.
  -- The wrapper clears those stacks after this run.
  revert es
  intro es
  let xs := streamBits es
  let T := xs.length + 1
  let rev := (records (resolve [] 0 es)).reverse
  obtain ⟨ls, off, hlink⟩ := linkCode_exec es [] 0 [] xs.length (by simp [xs, layoutBits])
  let mid := active [] ls off rev
  have hlink' : Exec linkCode (initial xs) mid ((700 * T ^ 2 + 1) * es.length + 1) := by
    simpa [initial, xs, T, mid, rev] using hlink
  obtain ⟨hfirst⟩ := hlink'.eval (program_slice coreCode).seq_left
  have hbound : hfirst.steps ≤ 702 * T ^ 3 := by
    have hx := hfirst.steps_le_m
    have hn : es.length ≤ xs.length := streamBits_len es
    have hn' : es.length ≤ T := hn.trans (by dsimp [T]; omega)
    have h₁ : 1 ≤ T ^ 3 := Nat.one_le_pow _ _ (by omega)
    have h₂ : T ≤ T ^ 3 := by
      rw [show T ^ 3 = T * (T ^ 2) by ring]
      simpa using Nat.mul_le_mul_left T (Nat.one_le_pow 2 T (by omega))
    have hp : T ^ 2 * es.length ≤ T ^ 3 := by
      rw [show T ^ 3 = T ^ 2 * T by ring]
      exact Nat.mul_le_mul_left _ hn'
    have hx' : hfirst.steps ≤ 700 * (T ^ 2 * es.length) + es.length + 1 := by
      simpa only [Nat.add_mul, Nat.mul_assoc, Nat.one_mul] using hx
    omega
  let C := maxPushBound (machine coreP)
  have hrs : rev.length ≤ 702 * T ^ 3 * C := by
    have hh := iter_step_stk_length_le (machine coreP) hfirst.steps
      (cfg coreP 0 (initial xs)) (cfg coreP linkCode.size mid) hfirst.evals_in_steps .rev
    change rev.length ≤ 0 + hfirst.steps * C at hh
    exact (by simpa using hh : rev.length ≤ hfirst.steps * C).trans
      (Nat.mul_le_mul_right _ hbound)
  have hmove := transfer_exec (a := .rev) (b := .out) (by decide) mid
  let out := set (active [] ls off []) .out (records (resolve [] 0 es))
  have hcfg : set (set mid .rev []) .out ((mid .rev).reverse ++ mid .out) = out := by
    funext k
    cases k <;> simp [out, mid, rev, active, set]
  rw [hcfg] at hmove
  have hwrap := Exec.act (.push .out true) out
  have hout : Act.run (.push .out true) out =
      set (active [] ls off []) .out (true :: records (resolve [] 0 es)) := by
    simp [out, Act.run, set_set, set]
  rw [hout] at hwrap
  obtain ⟨hend⟩ := (hmove.seq hwrap).eval (program_slice coreCode).seq_right
  let hrun := join hfirst hend
  have ht : hrun.steps ≤ cap * (xs.length + 1) ^ 3 := by
    have ha := hfirst.steps_le_m
    have hb := hend.steps_le_m
    change hend.steps ≤ (2 * rev.length + 1) + 1 at hb
    have he : hrun.steps = hfirst.steps + hend.steps := by
      exact Nat.add_comm hend.steps hfirst.steps
    have h₁ : 1 ≤ T ^ 3 := Nat.one_le_pow _ _ (by omega)
    rw [he]
    have hrs' : rev.length ≤ 702 * (T ^ 3 * C) := by simpa only [Nat.mul_assoc] using hrs
    have hsum : hfirst.steps + hend.steps ≤ 1000 * T ^ 3 + 2000 * (T ^ 3 * C) := by omega
    have heq : 1000 * T ^ 3 + 2000 * (T ^ 3 * C) = cap * (xs.length + 1) ^ 3 := by
      change _ = (1000 + 2000 * C) * T ^ 3
      ring
    exact hsum.trans_eq heq
  exact ⟨ls, off, ⟨⟨hrun.toEvalsTo, ht⟩⟩⟩

end Linker

namespace Linker

theorem iter_reaches {X : Type} {f : X → Option X} {x y : X} (n : Nat)
    (h : (flip bind f)^[n] (some x) = some y) : StateTransition.Reaches f x y := by
  induction n generalizing x with
  | zero =>
    change some x = some y at h
    rw [Option.some.inj h]
    exact Relation.ReflTransGen.refl
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h
    change (flip bind f)^[n] (f x) = some y at h
    cases he : f x with
    | none => rw [he, iterNone] at h; cases h
    | some z =>
      exact Relation.ReflTransGen.head (b := z) (by rw [he]; rfl)
        (ih (x := z) (by simpa [he] using h))

theorem terminal_unique {X : Type} {f : X → Option X} {x a b : X}
    (ha : EvalsTo f x (some a)) (hb : EvalsTo f x (some b))
    (ha0 : f a = none) (hb0 : f b = none) : a = b := by
  exact Part.mem_unique (StateTransition.mem_eval.mpr ⟨iter_reaches ha.steps ha.evals_in_steps, ha0⟩)
    (StateTransition.mem_eval.mpr ⟨iter_reaches hb.steps hb.evals_in_steps, hb0⟩)

theorem finishCore (p : Code) (pre : List Instr) (s : Mem) (gas : List Bool) :
    ∃ gas', (wrapped pre (program p)).step (liftCfg Phase.exec Phase.wipe gas (cfg (program p) p.size s)) =
      some (wCfg pre (program p) .wipe s gas') := by
  cases gas with
  | nil => exact ⟨[], rfl⟩
  | cons a gas => exact ⟨gas, coreStep (endStep p s) rfl a gas⟩

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
theorem link_spec (es : List Event) : link (streamBits es) = true :: records (resolve [] 0 es) := by
  let xs := streamBits es
  let ys := true :: records (resolve [] 0 es)
  obtain ⟨ls, off, ⟨hcore⟩⟩ := coreValid es
  let s := set (active [] ls off []) .out ys
  obtain ⟨hboot⟩ := boot xs
  have hlift := coreLift (pre := prepP) hcore rfl (le_refl _)
  let gas := countBits (cap * (xs.length + 1) ^ 3 - hcore.steps)
  obtain ⟨g, hg⟩ := finishCore coreCode prepP s gas
  have hcoreW := join (join hboot hlift) (stepOnce hg)
  obtain ⟨hclean⟩ := wipe_run prepP coreP (embMem s g)
  have hd : embMem s g (.inl .out) = ys := by simp [s, set]
  rw [hd] at hclean
  have hactual := join hcoreW hclean
  have hlink := Classical.choice (Classical.choose_spec (totalRun xs))
  have hs : haltList tm (link xs) = haltList tm ys :=
    terminal_unique hlink.toEvalsTo hactual.toEvalsTo rfl rfl
  exact congrArg (fun c : tm.Cfg => c.stk tm.k₁) hs

end Linker

theorem OMA.solution : OMA.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
  refine ⟨Linker.link, ⟨Linker.witness⟩, ?_⟩
  exact Linker.link_spec
