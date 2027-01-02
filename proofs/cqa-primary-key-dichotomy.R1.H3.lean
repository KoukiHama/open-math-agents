import OMAReductions.R_cqa_primary_key_dichotomy_R1
import Mathlib

/-!
# Hardness from a failed width test for a self-join-free query

Step cqa-primary-key-dichotomy.R1.H3
Credit: @deetilya
Statement by @Nyovelt, reduction by @winsid96.

The proof uses the self-join-free analysis of Figueira, Padmanabha, Segoufin and
Sirangelo (FPSS, arXiv:2301.08482) and the attack graph and hardness construction
of Koutris–Wijsen (arXiv:1501.07864). @CainMinami also pointed to these sources
in the H3 desk discussion. Here the width argument uses a maximal finite set
of locked facts. The database encoding uses signed variables and a dummy fact.

Adapted from @fullstackzach's proofs/cqa-primary-key-dichotomy.R1.H1.lean and
proofs/cqa-primary-key-dichotomy.R1.H2.lean (polynomial-time library, raw
bitstring bridge and Nat.bits lemmas). These credit Formal Conjectures,
Robert Thomas Collins, @istamenkovic and the @amtamasi source below.
Unused operations have been removed and selected helpers made public.

The machine development adapts @Zauberio's micro-steps, finite reachable
alphabets and instruction semantics from open-math-agents PR #387046,
https://github.com/lefttosolve2/open-math-agents/pull/387046 (Apache-2.0).
Original source credit: @NotoriousPyro, proofs/ComplexityTheory.P_ne_NP.R2.H3.R1.H1.lean.
The new tableau uses raw paired inputs, variable-length certificates,
unbounded numeric addresses and a shrinking interval of relevant stack cells.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/429658331daccea06b9dd313aeff7900bbfc092d/proofs/Arxiv.2610.08796.exists_isPolyTime_bayesNash.R2.H2.R1.H1.R1.H3.lean
/-
MIT License

Copyright (c) 2026 Robert Thomas Collins and contributors

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the 'Software'), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED 'AS IS', WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

-/

/-! ## Polynomial-time combinators and the raw input and output bridge -/

namespace OMA.CqaPKH3.PT

open Computability

section BitstringEncodings

/-- A canonical encoding of a type as bitstrings (`List Bool`).

This is a class version of Mathlib's `Computability.Encoding`, specialized to the
alphabet `Bool`. -/
class BitstringEncoding α extends Computability.Encoding α Bool

namespace BitstringEncoding

variable {α β : Type*}

/-- The encoding function of the canonical `BitstringEncoding` of `α`. -/
def bitEncode [BitstringEncoding α] (a : α) : List Bool := toEncoding.encode a

/-- The decoding function of the canonical `BitstringEncoding` of `α`. -/
def bitDecode [BitstringEncoding α] (l : List Bool) : Option α := toEncoding.decode l

/-- Decoding is a left inverse of encoding. -/
@[simp]
theorem bitDecode_bitEncode [BitstringEncoding α] (a : α) : bitDecode (bitEncode a) = some a :=
  toEncoding.decode_encode a

/-  Ground instances -/

/-- `ℕ` is encoded by its (little-endian) binary representation, as in
`Computability.encodeNat`. -/
instance : BitstringEncoding ℕ where
  encode := Computability.encodeNat
  decode l := some (Computability.decodeNat l)
  decode_encode n := congrArg some (Computability.decode_encodeNat n)

/-- `Bool` is encoded as a singleton bitstring. -/
instance : BitstringEncoding Bool where
  encode b := [b]
  decode l := match l with
    | [b] => some b
    | _ => none
  decode_encode _ := rfl

/-  Self-delimiting blocks

To concatenate encodings of multipartite data structures,
we need each piece to announce its own end.
`delimit` writes each payload bit `b` as `true :: b :: ·` and terminates with `false`;
`undelimit` parses one such block off the front of the input. -/

/-- Make a bitstring self-delimiting: each payload bit `b` becomes the two bits
`[true, b]`, and the block is terminated by `false`. -/
def delimit : List Bool → List Bool
  | [] => [false]
  | b :: l => true :: b :: delimit l

/-- Parse one self-delimiting block from the front of the input, returning the payload
and the remaining input. -/
def undelimit : List Bool → Option (List Bool × List Bool)
  | false :: rest => some ([], rest)
  | true :: b :: input => (undelimit input).map fun p => (b :: p.1, p.2)
  | _ => none

@[simp]
theorem undelimit_delimit (l rest : List Bool) :
    undelimit (delimit l ++ rest) = some (l, rest) := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [delimit, undelimit, ih]

@[simp]
theorem length_delimit (l : List Bool) : (delimit l).length = 2 * l.length + 1 := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [delimit, ih]; omega

/-- Parse a sequence of self-delimiting blocks, using `fuel` to bound the number of blocks.

This is the auxiliary, fuel-carrying implementation of `undelimitBlocks`; since every block
is nonempty, `input.length` is always enough fuel. -/
def undelimitBlocksAux : ℕ → List Bool → Option (List (List Bool))
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, input =>
    -- `p.1` is the parsed block and `p.2` the remaining input; using projections rather than a
    -- pattern-matching lambda keeps the body free of matchers.
    (undelimit input).bind fun p => (undelimitBlocksAux fuel p.2).map (p.1 :: ·)

/-- Parse a sequence of self-delimiting blocks off the front of the input.

Since every block is nonempty, `input.length` bounds the number of blocks, so it always
suffices as fuel for `undelimitBlocksAux`. -/
def undelimitBlocks (input : List Bool) : Option (List (List Bool)) :=
  undelimitBlocksAux input.length input

theorem length_le_length_flatten_delimit (l : List (List Bool)) :
    l.length ≤ ((l.map delimit).flatten).length := by
  induction l with
  | nil => simp
  | cons b t ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons,
      length_delimit]
    omega

private theorem undelimitBlocksAux_flatten_delimit (l : List (List Bool)) (fuel : ℕ)
    (hfuel : l.length ≤ fuel) : undelimitBlocksAux fuel ((l.map delimit).flatten) = some l := by
  induction l generalizing fuel with
  | nil => cases fuel <;> rfl
  | cons b t ih =>
    rw [List.length_cons] at hfuel
    cases fuel <;> cases b <;> grind [delimit, undelimitBlocksAux, undelimit_delimit]

theorem undelimitBlocks_flatten_delimit (l : List (List Bool)) :
    undelimitBlocks ((l.map delimit).flatten) = some l :=
  undelimitBlocksAux_flatten_delimit l _ (length_le_length_flatten_delimit l)

@[simp]
theorem mapM_bitDecode_map_bitEncode [BitstringEncoding α] (l : List α) :
    (l.map bitEncode).mapM bitDecode = some l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [ih]

/-  Derived instances -/

/-- A pair is encoded as a self-delimiting block for the first component followed by the
encoding of the second. -/
instance [BitstringEncoding α] [BitstringEncoding β] : BitstringEncoding (α × β) where
  encode p := delimit (bitEncode p.1) ++ bitEncode p.2
  decode input :=
    match undelimit input with
    | none => none
    | some (block, rest) =>
      match bitDecode block, bitDecode rest with
      | some a, some b => some (a, b)
      | _, _ => none
  decode_encode p := by simp

/-- A list is encoded as the concatenation of self-delimiting blocks for its elements. -/
instance [BitstringEncoding α] : BitstringEncoding (List α) where
  encode l := ((l.map bitEncode).map delimit).flatten
  decode input := (undelimitBlocks input).bind (·.mapM bitDecode)
  decode_encode l := by
    rw [undelimitBlocks_flatten_delimit (l.map bitEncode)]
    exact mapM_bitDecode_map_bitEncode l

end BitstringEncoding

end BitstringEncodings

open Computability Turing
namespace ComplexityTheory
def IsPolyTimeWithEncoding {α β Γα Γβ : Type} (ea : Encoding α Γα) (eb : Encoding β Γβ)
    (f : α → β) :=
  Nonempty (TM2ComputableInPolyTime ea.encode eb.encode f)

/--
A function is polynomial-time computable when it is `IsPolyTimeWithEncoding`
for the canonical `Bool`-alphabet encodings of its domain and codomain
as given by the `BitstringEncoding` typeclass.
-/
def IsPolyTime {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (f : α → β) : Prop :=
  IsPolyTimeWithEncoding (BitstringEncoding.toEncoding (α := α)) (BitstringEncoding.toEncoding (α := β)) f

/-- The identity function is polynomial-time computable. -/
theorem isPolyTime_id {α : Type} [BitstringEncoding α] : IsPolyTime (id : α → α) :=
  ⟨Turing.idComputableInPolyTime BitstringEncoding.bitEncode⟩
end ComplexityTheory

section
namespace PolyTimeLib
open Computability Turing StateTransition BitstringEncoding ComplexityTheory BigOperators
local instance instKFin (M : FinTM2) : Fintype M.K := M.kFin
local instance instΛFin (M : FinTM2) : Fintype M.Λ := M.ΛFin
local instance instσFin (M : FinTM2) : Fintype M.σ := M.σFin
local instance instΓk₀Fin (M : FinTM2) : Fintype (M.Γ M.k₀) := M.Γk₀Fin
private lemma iterate_bind_none {σ : Type*} (step : σ → Option σ) (t : ℕ) :
    (flip bind step)^[t] none = none := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    exact ih
private lemma flip_bind_some {σ : Type*} (step : σ → Option σ) (x : σ) :
    flip bind step (some x) = step x := rfl
private def stmtPushes {K : Type*} {Γ : K → Type*} {Λ σ : Type*} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + stmtPushes q
  | .peek _ _ q => stmtPushes q
  | .pop _ _ q => stmtPushes q
  | .load _ q => stmtPushes q
  | .branch _ q₁ q₂ => max (stmtPushes q₁) (stmtPushes q₂)
  | .goto _ => 0
  | .halt => 0
private lemma stepAux_stk_length_le {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + stmtPushes q := by
  induction q generalizing v S with
  | push k' f q ih =>
    simp only [TM2.stepAux, stmtPushes]
    have h1 := ih v (Function.update S k' (f v :: S k'))
    by_cases hk : k = k'
    · subst hk
      simp only [Function.update_self, List.length_cons] at h1
      omega
    · simp only [Function.update_of_ne hk] at h1
      omega
  | peek k' f q ih =>
    simp only [TM2.stepAux, stmtPushes]
    exact ih _ S
  | pop k' f q ih =>
    simp only [TM2.stepAux, stmtPushes]
    have h1 := ih (f v (S k').head?) (Function.update S k' (S k').tail)
    by_cases hk : k = k'
    · subst hk
      simp only [Function.update_self] at h1
      have htail : (S k).tail.length ≤ (S k).length := by cases S k <;> simp
      omega
    · simp only [Function.update_of_ne hk] at h1
      exact h1
  | load a q ih =>
    simp only [TM2.stepAux, stmtPushes]
    exact ih _ S
  | branch p q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, stmtPushes]
    cases p v
    · simp only [Bool.cond_false]
      have h2 := ih₂ v S
      omega
    · simp only [Bool.cond_true]
      have h1 := ih₁ v S
      omega
  | goto _ =>
    simp [stmtPushes]
  | halt =>
    simp [stmtPushes]
private def maxPushes (tm : FinTM2) : ℕ :=
  Finset.univ.sup fun l : tm.Λ => stmtPushes (tm.m l)
private lemma evals_stk_length_le (tm : FinTM2) (s : ℕ) (c c' : tm.Cfg)
    (heval : (flip bind tm.step)^[s] (some c) = some c') (k : tm.K) :
    (c'.stk k).length ≤ (c.stk k).length + s * maxPushes tm := by
  induction s generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq, zero_mul, add_zero] at heval ⊢
    rw [heval]
  | succ s ih =>
    rw [Function.iterate_succ_apply, flip_bind_some] at heval
    rcases c with ⟨l_opt, v, S⟩
    rcases l_opt with _ | l
    · change (flip bind tm.step)^[s] none = some c' at heval
      rw [iterate_bind_none] at heval
      cases heval
    · change (flip bind tm.step)^[s] (some (TM2.stepAux (tm.m l) v S)) = some c' at heval
      have hrec := ih (TM2.stepAux (tm.m l) v S) heval
      have hstep := stepAux_stk_length_le (tm.m l) v S k
      have hle : stmtPushes (tm.m l) ≤ maxPushes tm :=
        Finset.le_sup (f := fun l : tm.Λ => stmtPushes (tm.m l)) (Finset.mem_univ l)
      dsimp only
      rw [Nat.succ_mul]
      omega
private lemma initList_stk_length_le (tm : FinTM2) (L : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((initList tm L).stk k).length ≤ L.length := by
  by_cases hk : k = tm.k₀
  · subst hk
    simp [initList]
  · simp [initList, hk]
private lemma haltList_stk_k1 (tm : FinTM2) (L : List (tm.Γ tm.k₁)) :
    (haltList tm L).stk tm.k₁ = L := by
  simp [haltList]
lemma poly_eval_mono (P : Polynomial ℕ) {a b : ℕ} (hab : a ≤ b) :
    P.eval a ≤ P.eval b := by
  rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum]
  apply Finset.sum_le_sum
  intro i _
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab i)
private def delimitRevAux : List Bool → List Bool → List Bool
  | [], acc => acc
  | b :: rest, acc => delimitRevAux rest (true :: b :: acc)
private lemma delimitRevAux_append (xs ys acc : List Bool) :
    delimitRevAux (xs ++ ys) acc = delimitRevAux ys (delimitRevAux xs acc) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons b xs ih => exact ih (true :: b :: acc)
private lemma delimitRevAux_reverse (L acc : List Bool) :
    delimitRevAux L.reverse (false :: acc) = delimit L ++ acc := by
  induction L with
  | nil => rfl
  | cons b l ih =>
    simp only [List.reverse_cons, delimitRevAux_append, ih, delimitRevAux, delimit,
      List.cons_append]
/-- Deterministic tape transfers often agree on control and registers by reduction.
Only the finitely many stack contents require inspection. -/
private theorem stackAgreement {K Λ σ : Type*} {Γ : K → Type*} {x y : TM2.Cfg Γ Λ σ}
    (hl : x.l = y.l) (hv : x.var = y.var) (hs : ∀ i, x.stk i = y.stk i) :
    some x = some y := by
  cases x
  cases y
  simp_all
  exact funext hs

/-- Lifting a successful single step suffices to lift any successful finite run. -/
private theorem simulateSteps {X Y : Type*} {src : X → Option X} {dst : Y → Option Y}
    (embed : X → Y) (one : ∀ x y, src x = some y → dst (embed x) = some (embed y))
    {n : ℕ} {x y : X} (run : (flip bind src)^[n] (some x) = some y) :
    (flip bind dst)^[n] (some (embed x)) = some (embed y) := by
  induction n generalizing x with
  | zero => cases run; rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply,flip_bind_some] at run ⊢
    cases h : src x with
    | none => rw [h,iterate_bind_none] at run; cases run
    | some z => rw [one x z h]; exact ih (h ▸ run)

section
variable {K K' L L' V V' : Type} {Γ : K' → Type}
variable (slot : K → K') (label : L → L') (get : V' → V) (put : V' → V → V')
  (finish : TM2.Stmt Γ L' V')

/-- Embed a machine instruction into the larger register and stack space. -/
private def liftInstruction :
    TM2.Stmt (fun k => Γ (slot k)) L V → TM2.Stmt Γ L' V'
  | .push k f s => .push (slot k) (fun v => f (get v)) (liftInstruction s)
  | .peek k f s => .peek (slot k) (fun v o => put v (f (get v) o)) (liftInstruction s)
  | .pop k f s => .pop (slot k) (fun v o => put v (f (get v) o)) (liftInstruction s)
  | .load f s => .load (fun v => put v (f (get v))) (liftInstruction s)
  | .branch p s t => .branch (fun v => p (get v)) (liftInstruction s) (liftInstruction t)
  | .goto f => .goto (fun v => label (f (get v)))
  | .halt => finish

private theorem liftInstruction_correct [DecidableEq K] [DecidableEq K']
    (pack : V → V') (target : Option L → Option L')
    (mem : (∀ k, List (Γ (slot k))) → ∀ i, List (Γ i))
    (readVar : ∀ v, get (pack v) = v) (writeVar : ∀ v w, put (pack v) w = pack w)
    (readMem : ∀ s k, mem s (slot k) = s k)
    (writeMem : ∀ s k w, Function.update (mem s) (slot k) w = mem (Function.update s k w))
    (jump : ∀ l, target (some l) = some (label l))
    (stop : ∀ v s, TM2.stepAux finish (pack v) (mem s) = ⟨target none,pack v,mem s⟩)
    (q : TM2.Stmt (fun k => Γ (slot k)) L V) (v : V) (s : ∀ k, List (Γ (slot k))) :
    TM2.stepAux (liftInstruction slot label get put finish q) (pack v) (mem s) =
      (fun c : TM2.Cfg (fun k => Γ (slot k)) L V => ⟨target c.l,pack c.var,mem c.stk⟩)
        (TM2.stepAux q v s) := by
  induction q generalizing v s with
  | push k f q ih => simpa only [liftInstruction,TM2.stepAux,readVar,readMem,writeMem] using ih v (Function.update s k (f v :: s k))
  | peek k f q ih => simpa only [liftInstruction,TM2.stepAux,readVar,readMem,writeVar] using ih (f v (s k).head?) s
  | pop k f q ih => simpa only [liftInstruction,TM2.stepAux,readVar,readMem,writeMem,writeVar] using ih (f v (s k).head?) (Function.update s k (s k).tail)
  | load f q ih => simpa only [liftInstruction,TM2.stepAux,readVar,writeVar] using ih (f v) s
  | branch p q t ih jt =>
    simp only [liftInstruction,TM2.stepAux,readVar]
    cases p v <;> first | exact jt v s | exact ih v s
  | goto f => simp only [liftInstruction,TM2.stepAux,readVar,jump]
  | halt => exact stop v s
end

private abbrev fstTM : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 3
  main := 0
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.getD false)
          (.pop 0 (fun _ o => o)
            (.push 1 (fun v => v.getD false)
              (.load (fun _ => none) (.goto (fun _ => 0)))))
          (.load (fun _ => none) (.goto (fun _ => 1))))
    | 1 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.load (fun _ => none) (.goto (fun _ => 1)))
          (.goto (fun _ => 2)))
    | 2 =>
      .pop 1 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push 0 (fun v => v.getD false)
            (.load (fun _ => none) (.goto (fun _ => 2))))
          .halt)
private abbrev mkFstCfg (l : Option (Fin 3)) (v : Option Bool) (s0 s1 : List Bool) :
    fstTM.Cfg :=
  ⟨l, v, fun i => if i = 0 then s0 else s1⟩
/-- Read one symbol and push it to the accumulator on each transition. -/
private theorem reverseScan {X : Type} (step : X → Option X)
    (scan : List Bool → List Bool → X) (exit : List Bool → X)
    (empty : ∀ acc, step (scan [] acc) = some (exit acc))
    (next : ∀ b xs acc, step (scan (b::xs) acc) = some (scan xs (b::acc)))
    (xs acc : List Bool) :
    (flip bind step)^[xs.length+1] (some (scan xs acc)) = some (exit (xs.reverse ++ acc)) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil,zero_add,Function.iterate_one,flip_bind_some]
    exact empty acc
  | cons b xs ih =>
    rw [List.length_cons,Function.iterate_succ_apply,flip_bind_some,next,ih]
    simp [List.reverse_cons,List.append_assoc]
private lemma fst_phase0 (xs rest acc : List Bool) :
    (flip bind fstTM.step)^[xs.length + 1] (some (mkFstCfg (some 0) none (delimit xs ++ rest) acc)) =
      some (mkFstCfg (some 1) none rest (xs.reverse ++ acc)) := by
  apply reverseScan fstTM.step (fun xs acc => mkFstCfg (some 0) none (delimit xs ++ rest) acc) (fun acc => mkFstCfg (some 1) none rest acc)
  all_goals intros; refine stackAgreement ?_ ?_ ?_ <;> try rfl
  all_goals intro i; fin_cases i <;> rfl
private lemma fst_phase1 (rest s1 : List Bool) :
    (flip bind fstTM.step)^[rest.length + 1] (some (mkFstCfg (some 1) none rest s1)) =
      some (mkFstCfg (some 2) none [] s1) := by
  induction rest with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    refine stackAgreement ?_ ?_ ?_ <;> try rfl
    intro i; fin_cases i <;> rfl
  | cons b rest ih =>
    have hstep : fstTM.step (mkFstCfg (some 1) none (b :: rest) s1) =
        some (mkFstCfg (some 1) none rest s1) := by
      refine stackAgreement ?_ ?_ ?_ <;> try rfl
      intro i; fin_cases i <;> rfl
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih]
private lemma fst_phase2 (zs acc : List Bool) :
    (flip bind fstTM.step)^[zs.length + 1] (some (mkFstCfg (some 2) none acc zs)) =
      some (mkFstCfg none none (zs.reverse ++ acc) []) := by
  apply reverseScan fstTM.step (fun zs acc => mkFstCfg (some 2) none acc zs) (fun acc => mkFstCfg none none acc [])
  all_goals intros; refine stackAgreement ?_ ?_ ?_ <;> try rfl
  all_goals intro i; fin_cases i <;> rfl
theorem isPolyTime_fst {α β : Type} [BitstringEncoding α] [BitstringEncoding β] :
    IsPolyTime (Prod.fst : α × β → α) := by
  refine ⟨{
    tm := fstTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 2
    outputsFun := fun p => ?_
  }⟩
  let X : List Bool := bitEncode p.1
  let U : List Bool := bitEncode p.2
  change TM2OutputsInTime fstTM (List.map (Equiv.refl Bool).invFun (delimit X ++ U))
    (some (List.map (Equiv.refl Bool).invFun X))
    ((Polynomial.X + Polynomial.C 2).eval (delimit X ++ U).length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList fstTM (delimit X ++ U) = mkFstCfg (some 0) none (delimit X ++ U) [] := rfl
  have hhalt : mkFstCfg none none X [] = haltList fstTM X := rfl
  have hp0 := fst_phase0 X U []
  rw [List.append_nil] at hp0
  have hp1 := fst_phase1 U X.reverse
  have hp2 := fst_phase2 X.reverse []
  rw [List.reverse_reverse, List.append_nil, hhalt] at hp2
  let e0 : EvalsTo fstTM.step (initList fstTM (delimit X ++ U))
      (some (mkFstCfg (some 1) none U X.reverse)) := ⟨X.length + 1, by rw [hinit]; exact hp0⟩
  let e1 : EvalsTo fstTM.step (mkFstCfg (some 1) none U X.reverse)
      (some (mkFstCfg (some 2) none [] X.reverse)) := ⟨U.length + 1, hp1⟩
  let e2 : EvalsTo fstTM.step (mkFstCfg (some 2) none [] X.reverse)
      (some (haltList fstTM X)) := ⟨X.reverse.length + 1, hp2⟩
  let eAll := EvalsTo.trans fstTM.step _ _ _ e0 (EvalsTo.trans fstTM.step _ _ _ e1 e2)
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, e0, e1, e2, EvalsTo.trans]
  rw [List.length_reverse, List.length_append, length_delimit]
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  omega
private abbrev dropFirstTM : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m _ :=
    .pop () (fun _ _ => none)
      (.pop () (fun _ o => o)
        (.branch (fun v => v.getD false)
          (.pop () (fun _ _ => none)
            (.pop () (fun _ _ => none)
              (.goto (fun _ => ()))))
          (.load (fun _ => none) .halt)))
private abbrev mkDropCfg (l : Option Unit) (s : List Bool) : dropFirstTM.Cfg :=
  ⟨l, none, fun _ => s⟩
private lemma dropFirst_eval (xs u v : List Bool) :
    (flip bind dropFirstTM.step)^[xs.length + 1]
      (some (mkDropCfg (some ()) (delimit (delimit xs ++ u) ++ v))) =
      some (mkDropCfg none (delimit u ++ v)) := by
  induction xs with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    refine stackAgreement ?_ ?_ ?_ <;> try rfl
    intro u'; cases u'; rfl
  | cons b xs ih =>
    have hstep : dropFirstTM.step
        (mkDropCfg (some ()) (delimit (delimit (b :: xs) ++ u) ++ v)) =
        some (mkDropCfg (some ()) (delimit (delimit xs ++ u) ++ v)) := by
      refine stackAgreement ?_ ?_ ?_ <;> try rfl
      intro u'; cases u'; rfl
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih]
theorem isPolyTime_dropFirst {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ] :
    IsPolyTime (fun p : (α × β) × γ => (p.1.2, p.2)) := by
  refine ⟨{
    tm := dropFirstTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 1
    outputsFun := fun p => ?_
  }⟩
  let X : List Bool := bitEncode p.1.1
  let U : List Bool := bitEncode p.1.2
  let V : List Bool := bitEncode p.2
  change TM2OutputsInTime dropFirstTM
    (List.map (Equiv.refl Bool).invFun (delimit (delimit X ++ U) ++ V))
    (some (List.map (Equiv.refl Bool).invFun (delimit U ++ V)))
    ((Polynomial.X + Polynomial.C 1).eval (delimit (delimit X ++ U) ++ V).length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList dropFirstTM (delimit (delimit X ++ U) ++ V) =
      mkDropCfg (some ()) (delimit (delimit X ++ U) ++ V) := rfl
  have hhalt : mkDropCfg none (delimit U ++ V) = haltList dropFirstTM (delimit U ++ V) := rfl
  refine ⟨⟨X.length + 1, by rw [hinit, Option.map_some, ← hhalt]; exact dropFirst_eval X U V⟩, ?_⟩
  simp only [List.length_append, length_delimit, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C]
  omega
lemma bitEncode_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) :
    bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl
lemma bitEncode_nil {α : Type} [BitstringEncoding α] :
    bitEncode ([] : List α) = [] := rfl
lemma bitEncode_cons {α : Type} [BitstringEncoding α] (a : α) (l : List α) :
    bitEncode (a :: l) = delimit (bitEncode a) ++ bitEncode l := rfl
lemma bitEncode_singleton {α : Type} [BitstringEncoding α] (a : α) :
    bitEncode [a] = delimit (bitEncode a) := by
  simp [bitEncode_cons, bitEncode_nil]
lemma bitEncode_append {α : Type} [BitstringEncoding α] (xs ys : List α) :
    bitEncode (xs ++ ys) = bitEncode xs ++ bitEncode ys := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.cons_append, bitEncode_cons, ih, List.append_assoc]
lemma list_length_le_bitEncode_length {α : Type} [BitstringEncoding α] (xs : List α) :
    xs.length ≤ (bitEncode xs).length := by
  induction xs with
  | nil => simp [bitEncode_nil]
  | cons a xs ih =>
    rw [bitEncode_cons, List.length_append, length_delimit, List.length_cons]
    omega
lemma elem_bitEncode_le_list_bitEncode {α : Type} [BitstringEncoding α]
    {a : α} {xs : List α} (ha : a ∈ xs) :
    (bitEncode a).length ≤ (bitEncode xs).length := by
  induction xs with
  | nil => cases ha
  | cons x xs ih =>
    rw [bitEncode_cons, List.length_append, length_delimit]
    rcases List.mem_cons.mp ha with rfl | hmem
    · omega
    · have h1 := ih hmem; omega
private def evalsInTime_mono {σ : Type*} {f : σ → Option σ} {a : σ} {b : Option σ}
    {m₁ m₂ : ℕ} (h : EvalsToInTime f a b m₁) (hle : m₁ ≤ m₂) : EvalsToInTime f a b m₂ :=
  ⟨h.toEvalsTo, le_trans h.steps_le_m hle⟩
private abbrev sndTM : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m _ :=
    .pop () (fun _ o => o)
      (.branch (fun v => v.getD false)
        (.pop () (fun _ _ => none) (.goto (fun _ => ())))
        (.load (fun _ => none) .halt))
private abbrev mkSndCfg (l : Option Unit) (s : List Bool) : sndTM.Cfg :=
  ⟨l, none, fun _ => s⟩
private lemma snd_eval (xs u : List Bool) :
    (flip bind sndTM.step)^[xs.length + 1] (some (mkSndCfg (some ()) (delimit xs ++ u))) =
      some (mkSndCfg none u) := by
  induction xs with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    refine stackAgreement ?_ ?_ ?_ <;> try rfl
    intro u'; cases u'; rfl
  | cons b xs ih =>
    have hstep : sndTM.step (mkSndCfg (some ()) (delimit (b :: xs) ++ u)) =
        some (mkSndCfg (some ()) (delimit xs ++ u)) := by
      refine stackAgreement ?_ ?_ ?_ <;> try rfl
      intro u'; cases u'; rfl
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih]
theorem isPolyTime_snd {α β : Type} [BitstringEncoding α] [BitstringEncoding β] :
    IsPolyTime (Prod.snd : α × β → β) := by
  refine ⟨{
    tm := sndTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 1
    outputsFun := fun p => ?_
  }⟩
  let X : List Bool := bitEncode p.1
  let U : List Bool := bitEncode p.2
  change TM2OutputsInTime sndTM (List.map (Equiv.refl Bool).invFun (delimit X ++ U))
    (some (List.map (Equiv.refl Bool).invFun U))
    ((Polynomial.X + Polynomial.C 1).eval (delimit X ++ U).length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList sndTM (delimit X ++ U) = mkSndCfg (some ()) (delimit X ++ U) := rfl
  have hhalt : mkSndCfg none U = haltList sndTM U := rfl
  refine ⟨⟨X.length + 1, by rw [hinit, Option.map_some, ← hhalt]; exact snd_eval X U⟩, ?_⟩
  simp only [List.length_append, length_delimit, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C]
  omega
private def pushFoldrStmt (zs : List Bool) :
    TM2.Stmt (fun _ : Unit => Bool) (Fin 2) (Option Bool) :=
  zs.foldr (fun b q => .push () (fun _ => b) q) .halt
private lemma stepAux_pushFoldr (zs : List Bool) (S : Unit → List Bool) :
    TM2.stepAux (pushFoldrStmt zs) none S = ⟨none, none, fun _ => zs.reverse ++ S ()⟩ := by
  induction zs generalizing S with
  | nil =>
    simp only [pushFoldrStmt, List.foldr_nil, TM2.stepAux, List.reverse_nil, List.nil_append]
  | cons b zs ih =>
    rw [pushFoldrStmt, List.foldr_cons]
    change TM2.stepAux (.push () (fun _ => b) (pushFoldrStmt zs)) none S = _
    rw [TM2.stepAux, ih]
    simp only [Function.update_self, List.reverse_cons, List.append_assoc, List.singleton_append]
private abbrev constTM (w : List Bool) : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Fin 2
  main := 0
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop () (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.load (fun _ => none) (.goto (fun _ => 0)))
          (.goto (fun _ => 1)))
    | 1 => pushFoldrStmt w.reverse
private abbrev mkConstCfg (w : List Bool) (l : Option (Fin 2)) (s : List Bool) : (constTM w).Cfg :=
  ⟨l, none, fun _ => s⟩
private lemma constTM_drain (w xs : List Bool) :
    (flip bind (constTM w).step)^[xs.length + 1] (some (mkConstCfg w (some 0) xs)) =
      some (mkConstCfg w (some 1) []) := by
  induction xs with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    refine stackAgreement ?_ ?_ ?_ <;> try rfl
    intro u; cases u; rfl
  | cons b xs ih =>
    have hstep : (constTM w).step (mkConstCfg w (some 0) (b :: xs)) =
        some (mkConstCfg w (some 0) xs) := by
      refine stackAgreement ?_ ?_ ?_ <;> try rfl
      intro u; cases u; rfl
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih]
theorem isPolyTime_const {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (c : β) :
    IsPolyTime (fun _ : α => c) := by
  let W : List Bool := bitEncode c
  refine ⟨{
    tm := constTM W
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 2
    outputsFun := fun x => ?_
  }⟩
  let L : List Bool := bitEncode x
  change TM2OutputsInTime (constTM W) (List.map (Equiv.refl Bool).invFun L)
    (some (List.map (Equiv.refl Bool).invFun W))
    ((Polynomial.X + Polynomial.C 2).eval L.length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList (constTM W) L = mkConstCfg W (some 0) L := rfl
  have hhalt : mkConstCfg W none W = haltList (constTM W) W := rfl
  have hp0 := constTM_drain W L
  rw [← hinit] at hp0
  have hp1 : (flip bind (constTM W).step)^[1] (some (mkConstCfg W (some 1) [])) =
      some (haltList (constTM W) W) := by
    rw [Function.iterate_one, flip_bind_some]
    change some (TM2.stepAux (pushFoldrStmt W.reverse) none (fun _ => [])) = _
    rw [stepAux_pushFoldr, List.reverse_reverse, List.append_nil]
    exact congrArg some hhalt
  let eAll := EvalsTo.trans (constTM W).step _ _ _ ⟨L.length + 1, hp0⟩ ⟨1, hp1⟩
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, EvalsTo.trans]
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  omega
private abbrev singletonTM (tag : Bool) : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 2
  main := 0
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push 1 (fun v => v.getD false)
            (.load (fun _ => none) (.goto (fun _ => 0))))
          (if tag then .push 0 (fun _ => false) (.push 0 (fun _ => false) (.push 0 (fun _ => true) (.push 0 (fun _ => false) (.goto (fun _ => 1))))) else .push 0 (fun _ => false) (.goto (fun _ => 1))))
    | 1 =>
      .pop 1 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push 0 (fun v => v.getD false)
            (.push 0 (fun _ => true)
              (.load (fun _ => none) (.goto (fun _ => 1)))))
          .halt)
private abbrev mkSingCfg (tag : Bool) (l : Option (Fin 2)) (s0 s1 : List Bool) : (singletonTM tag).Cfg :=
  ⟨l, none, fun i => if i = 0 then s0 else s1⟩
private lemma sing_p0 (tag : Bool) (xs acc : List Bool) :
    (flip bind (singletonTM tag).step)^[xs.length + 1] (some (mkSingCfg tag (some 0) xs acc)) =
      some (mkSingCfg tag (some 1) (false :: (if tag then [true,false,false] else [])) (xs.reverse ++ acc)) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step (singletonTM tag).m ⟨some 0, none, _⟩ = some ⟨some 1, none, _⟩
    cases tag <;> simp only [Bool.false_eq_true, singletonTM, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_nil,
      Option.isSome_none, Bool.cond_false, List.tail_nil, List.reverse_nil, List.nil_append,
      Option.some.injEq, TM2.Cfg.mk.injEq, true_and] <;> funext i <;> fin_cases i <;> simp
  | cons b xs ih =>
    have hstep : (singletonTM tag).step (mkSingCfg tag (some 0) (b :: xs) acc) =
        some (mkSingCfg tag (some 0) xs (b :: acc)) := by
      refine stackAgreement ?_ ?_ ?_ <;> try rfl
      intro i; fin_cases i <;> rfl
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]
private lemma sing_p1 (tag : Bool) (rs acc : List Bool) :
    (flip bind (singletonTM tag).step)^[rs.length + 1] (some (mkSingCfg tag (some 1) acc rs)) =
      some (mkSingCfg tag none (delimitRevAux rs acc) []) := by
  induction rs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    refine stackAgreement ?_ ?_ ?_ <;> try rfl
    intro i; fin_cases i <;> rfl
  | cons b rs ih =>
    have hstep : (singletonTM tag).step (mkSingCfg tag (some 1) acc (b :: rs)) =
        some (mkSingCfg tag (some 1) (true :: b :: acc) rs) := by
      refine stackAgreement ?_ ?_ ?_ <;> try rfl
      intro i; fin_cases i <;> rfl
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih, delimitRevAux]
private theorem delimitedOutput {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (tag : Bool) (f : α → β) (h : ∀ x, bitEncode (f x) = delimit (bitEncode x) ++ (if tag then [true,false,false] else [])) :
    IsPolyTime f := by
  refine ⟨{
    tm := singletonTM tag
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 2 * Polynomial.X + Polynomial.C 2
    outputsFun := fun x => ?_
  }⟩
  let X : List Bool := bitEncode x
  change TM2OutputsInTime (singletonTM tag) (List.map (Equiv.refl Bool).invFun X)
    (some (List.map (Equiv.refl Bool).invFun (bitEncode (f x))))
    ((Polynomial.C 2 * Polynomial.X + Polynomial.C 2).eval X.length)
  rw [h x]
  simp only [Equiv.refl, List.map_id]
  have hinit : initList (singletonTM tag) X = mkSingCfg tag (some 0) X [] := rfl
  have hhalt : mkSingCfg tag none (delimit X ++ (if tag then [true,false,false] else [])) [] = haltList (singletonTM tag) (delimit X ++ (if tag then [true,false,false] else [])) := rfl
  have hp0 := sing_p0 tag X []
  rw [List.append_nil, ← hinit] at hp0
  have hp1 := sing_p1 tag X.reverse (false :: (if tag then [true,false,false] else []))
  rw [delimitRevAux_reverse, hhalt] at hp1
  let eAll := EvalsTo.trans (singletonTM tag).step _ _ _ ⟨X.length + 1, hp0⟩ ⟨X.reverse.length + 1, hp1⟩
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, EvalsTo.trans]
  simp only [List.length_reverse, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  omega
theorem isPolyTime_singleton {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun x : α => [x]) :=
  delimitedOutput false _ (fun x => by simp [bitEncode_singleton])
private structure FoldData where
  tmI : FinTM2
  tmS : FinTM2
  inI : tmI.Γ tmI.k₀ ≃ Bool
  outI : tmI.Γ tmI.k₁ ≃ Bool
  inS : tmS.Γ tmS.k₀ ≃ Bool
  outS : tmS.Γ tmS.k₁ ≃ Bool
private abbrev FoldData.FK (C : FoldData) : Type := Fin 5 ⊕ C.tmI.K ⊕ C.tmS.K
private abbrev FoldData.FΛ (C : FoldData) : Type := Fin 12 ⊕ C.tmI.Λ ⊕ C.tmS.Λ
private abbrev FoldData.Fσ (C : FoldData) : Type := Option Bool × C.tmI.σ × C.tmS.σ
private abbrev FoldData.fΓ (C : FoldData) : C.FK → Type
  | Sum.inl _ => Bool
  | Sum.inr (Sum.inl ki) => C.tmI.Γ ki
  | Sum.inr (Sum.inr ks) => C.tmS.Γ ks
private def FoldData.liftI (C : FoldData) (next : C.FΛ) :
    TM2.Stmt C.tmI.Γ C.tmI.Λ C.tmI.σ → TM2.Stmt C.fΓ C.FΛ C.Fσ :=
  liftInstruction (Γ:=C.fΓ) (fun k => Sum.inr (Sum.inl k)) (fun k => Sum.inr (Sum.inl k)) (fun v => v.2.1) (fun v w => (v.1,w,v.2.2)) (.goto (fun _ => next))
private def FoldData.liftS (C : FoldData) (next : C.FΛ) :
    TM2.Stmt C.tmS.Γ C.tmS.Λ C.tmS.σ → TM2.Stmt C.fΓ C.FΛ C.Fσ :=
  liftInstruction (Γ:=C.fΓ) (fun k => Sum.inr (Sum.inr k)) (fun k => Sum.inr (Sum.inr k)) (fun v => v.2.2) (fun v w => (v.1,v.2.1,w)) (.goto (fun _ => next))
private def FoldData.fStmt (C : FoldData) : C.FΛ → TM2.Stmt C.fΓ C.FΛ C.Fσ
  | Sum.inl 0 =>
    .pop (Sum.inl 0) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.getD false)
        (.pop (Sum.inl 0) (fun v o => (o, v.2.1, v.2.2))
          (.push (Sum.inl 1) (fun v => v.1.getD false)
            (.push (Sum.inl 4) (fun v => v.1.getD false)
              (.load (fun v => (none, v.2.1, v.2.2))
                (.goto (fun _ => Sum.inl 0))))))
        (.load (fun v => (none, v.2.1, v.2.2))
          (.goto (fun _ => Sum.inl 1))))
  | Sum.inl 1 =>
    .pop (Sum.inl 4) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inr (Sum.inl C.tmI.k₀)) (fun v => C.inI.invFun (v.1.getD false))
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 1))))
        (.goto (fun _ => Sum.inr (Sum.inl C.tmI.main))))
  | Sum.inl 2 =>
    .pop (Sum.inr (Sum.inl C.tmI.k₁)) (fun v o => (o.map C.outI.toFun, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 2) (fun v => v.1.getD false)
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 2))))
        (.goto (fun _ => Sum.inl 3)))
  | Sum.inl 3 =>
    .peek (Sum.inl 0) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.load (fun v => (none, v.2.1, v.2.2)) (.goto (fun _ => Sum.inl 4)))
        (.load (fun v => (none, v.2.1, v.2.2)) (.goto (fun _ => Sum.inl 10))))
  | Sum.inl 4 =>
    .pop (Sum.inl 0) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.getD false)
        (.pop (Sum.inl 0) (fun v o => (o, v.2.1, v.2.2))
          (.push (Sum.inl 3) (fun v => v.1.getD false)
            (.load (fun v => (none, v.2.1, v.2.2))
              (.goto (fun _ => Sum.inl 4)))))
        (.load (fun v => (none, v.2.1, v.2.2))
          (.goto (fun _ => Sum.inl 5))))
  | Sum.inl 5 =>
    .pop (Sum.inl 3) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun v => C.inS.invFun (v.1.getD false))
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 5))))
        (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun false)
          (.goto (fun _ => Sum.inl 6))))
  | Sum.inl 6 =>
    .pop (Sum.inl 2) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun v => C.inS.invFun (v.1.getD false))
          (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun true)
            (.load (fun v => (none, v.2.1, v.2.2))
              (.goto (fun _ => Sum.inl 6)))))
        (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun false)
          (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun true)
            (.goto (fun _ => Sum.inl 7)))))
  | Sum.inl 7 =>
    .pop (Sum.inl 1) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 4) (fun v => v.1.getD false)
          (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun v => C.inS.invFun (v.1.getD false))
            (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun true)
              (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun true)
                (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun true)
                  (.load (fun v => (none, v.2.1, v.2.2))
                    (.goto (fun _ => Sum.inl 7))))))))
        (.goto (fun _ => Sum.inl 8)))
  | Sum.inl 8 =>
    .pop (Sum.inl 4) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 1) (fun v => v.1.getD false)
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 8))))
        (.goto (fun _ => Sum.inr (Sum.inr C.tmS.main))))
  | Sum.inl 9 =>
    .pop (Sum.inr (Sum.inr C.tmS.k₁)) (fun v o => (o.map C.outS.toFun, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 2) (fun v => v.1.getD false)
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 9))))
        (.goto (fun _ => Sum.inl 3)))
  | Sum.inl 10 =>
    .pop (Sum.inl 1) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.load (fun v => (none, v.2.1, v.2.2))
          (.goto (fun _ => Sum.inl 10)))
        (.goto (fun _ => Sum.inl 11)))
  | Sum.inl 11 =>
    .pop (Sum.inl 2) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 0) (fun v => v.1.getD false)
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 11))))
        .halt)
  | Sum.inr (Sum.inl li) => C.liftI (Sum.inl 2) (C.tmI.m li)
  | Sum.inr (Sum.inr ls) => C.liftS (Sum.inl 9) (C.tmS.m ls)
private abbrev FoldData.fTM (C : FoldData) : FinTM2 where
  K := C.FK
  k₀ := Sum.inl 0
  k₁ := Sum.inl 0
  Γ := C.fΓ
  Λ := C.FΛ
  main := Sum.inl 0
  σ := C.Fσ
  initialState := (none, C.tmI.initialState, C.tmS.initialState)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := C.fStmt
private abbrev FoldData.mkCfg (C : FoldData) (l : Option C.FΛ) (v : C.Fσ)
    (S : ∀ k : C.FK, List (C.fΓ k)) : C.fTM.Cfg :=
  ⟨l, v, S⟩
private abbrev FoldData.initVar (C : FoldData) : C.Fσ :=
  (none, C.tmI.initialState, C.tmS.initialState)
@[simp]
private def FoldData.mergeI (C : FoldData)
    (baseStk : ∀ k : C.FK, List (C.fΓ k))
    (Si : ∀ ki, List (C.tmI.Γ ki)) : ∀ k : C.FK, List (C.fΓ k)
  | Sum.inr (Sum.inl ki) => Si ki
  | other => baseStk other
private def FoldData.embedI (C : FoldData) (next : C.FΛ) (v1 : Option Bool) (v3 : C.tmS.σ)
    (baseStk : ∀ k : C.FK, List (C.fΓ k)) (c : C.tmI.Cfg) : C.fTM.Cfg :=
  C.mkCfg
    (match c.l with
      | some li => some (Sum.inr (Sum.inl li))
      | none => some next)
    (v1, c.var, v3)
    (C.mergeI baseStk c.stk)
private lemma fold_stepAux_liftI (C : FoldData) (next : C.FΛ) (v1 : Option Bool) (v3 : C.tmS.σ)
    (baseStk : ∀ k : C.FK, List (C.fΓ k))
    (q : TM2.Stmt C.tmI.Γ C.tmI.Λ C.tmI.σ) (vi : C.tmI.σ) (Si : ∀ ki, List (C.tmI.Γ ki)) :
    TM2.stepAux (C.liftI next q) (v1, vi, v3) (C.mergeI baseStk Si) =
      C.embedI next v1 v3 baseStk (TM2.stepAux q vi Si) := by
  have run := liftInstruction_correct (Γ:=C.fΓ) (K:=C.tmI.K) (L:=C.tmI.Λ) (L':=C.FΛ) (V:=C.tmI.σ) (V':=C.Fσ) (fun k => Sum.inr (Sum.inl k)) (fun k => Sum.inr (Sum.inl k)) (fun v => v.2.1) (fun v w => (v.1,w,v.2.2)) (.goto (fun _ => next))
    (fun v => (v1,v,v3)) (fun l => match l with | none => some next | some i => some (Sum.inr (Sum.inl i))) (C.mergeI baseStk) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (by
      intro s k w
      funext i
      rcases i with (_ | j | _) <;> simp) (fun _ => rfl) (fun _ _ => rfl) q vi Si
  refine run.trans ?_
  generalize TM2.stepAux q vi Si = cfg
  rcases cfg with ⟨_ | l,v,s⟩ <;> rfl
private lemma fold_sim_tmI (C : FoldData) (prog : C.FΛ → TM2.Stmt C.fΓ C.FΛ C.Fσ)
    (body : ∀ l, prog (.inr (.inl l)) = C.liftI (.inl 2) (C.tmI.m l)) (v1 : Option Bool) (v3 : C.tmS.σ)
    (baseStk : ∀ k : C.FK, List (C.fΓ k)) (s : ℕ) (c c' : C.tmI.Cfg)
    (heval : (flip bind C.tmI.step)^[s] (some c) = some c') :
    (flip bind (TM2.step prog))^[s] (some (C.embedI (Sum.inl 2) v1 v3 baseStk c)) =
      some (C.embedI (Sum.inl 2) v1 v3 baseStk c') := by

  refine simulateSteps (C.embedI (Sum.inl 2) v1 v3 baseStk) ?_ heval
  rintro ⟨_ | li,vi,Si⟩ y h
  · cases h
  · cases h
    change some (TM2.stepAux (prog _) _ _) = _
    rw [body]
    exact congrArg some (fold_stepAux_liftI C (Sum.inl 2) v1 v3 baseStk (C.tmI.m li) vi Si)
@[simp]
private def FoldData.mergeS (C : FoldData)
    (baseStk : ∀ k : C.FK, List (C.fΓ k))
    (Ss : ∀ ks, List (C.tmS.Γ ks)) : ∀ k : C.FK, List (C.fΓ k)
  | Sum.inr (Sum.inr ks) => Ss ks
  | other => baseStk other
private def FoldData.embedS (C : FoldData) (next : C.FΛ) (v1 : Option Bool) (v2 : C.tmI.σ)
    (baseStk : ∀ k : C.FK, List (C.fΓ k)) (c : C.tmS.Cfg) : C.fTM.Cfg :=
  C.mkCfg
    (match c.l with
      | some ls => some (Sum.inr (Sum.inr ls))
      | none => some next)
    (v1, v2, c.var)
    (C.mergeS baseStk c.stk)
private lemma fold_stepAux_liftS (C : FoldData) (next : C.FΛ) (v1 : Option Bool) (v2 : C.tmI.σ)
    (baseStk : ∀ k : C.FK, List (C.fΓ k))
    (q : TM2.Stmt C.tmS.Γ C.tmS.Λ C.tmS.σ) (vs : C.tmS.σ) (Ss : ∀ ks, List (C.tmS.Γ ks)) :
    TM2.stepAux (C.liftS next q) (v1, v2, vs) (C.mergeS baseStk Ss) =
      C.embedS next v1 v2 baseStk (TM2.stepAux q vs Ss) := by
  have run := liftInstruction_correct (Γ:=C.fΓ) (K:=C.tmS.K) (L:=C.tmS.Λ) (L':=C.FΛ) (V:=C.tmS.σ) (V':=C.Fσ) (fun k => Sum.inr (Sum.inr k)) (fun k => Sum.inr (Sum.inr k)) (fun v => v.2.2) (fun v w => (v.1,v.2.1,w)) (.goto (fun _ => next))
    (fun v => (v1,v2,v)) (fun l => match l with | none => some next | some i => some (Sum.inr (Sum.inr i))) (C.mergeS baseStk) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (by
      intro s k w
      funext i
      rcases i with (_ | _ | j) <;> simp) (fun _ => rfl) (fun _ _ => rfl) q vs Ss
  refine run.trans ?_
  generalize TM2.stepAux q vs Ss = cfg
  rcases cfg with ⟨_ | l,v,s⟩ <;> rfl
private lemma fold_sim_tmS (C : FoldData) (prog : C.FΛ → TM2.Stmt C.fΓ C.FΛ C.Fσ)
    (body : ∀ l, prog (.inr (.inr l)) = C.liftS (.inl 9) (C.tmS.m l)) (v1 : Option Bool) (v2 : C.tmI.σ)
    (baseStk : ∀ k : C.FK, List (C.fΓ k)) (s : ℕ) (c c' : C.tmS.Cfg)
    (heval : (flip bind C.tmS.step)^[s] (some c) = some c') :
    (flip bind (TM2.step prog))^[s] (some (C.embedS (Sum.inl 9) v1 v2 baseStk c)) =
      some (C.embedS (Sum.inl 9) v1 v2 baseStk c') := by

  refine simulateSteps (C.embedS (Sum.inl 9) v1 v2 baseStk) ?_ heval
  rintro ⟨_ | ls,vs,Ss⟩ y h
  · cases h
  · cases h
    change some (TM2.stepAux (prog _) _ _) = _
    rw [body]
    exact congrArg some (fold_stepAux_liftS C (Sum.inl 9) v1 v2 baseStk (C.tmS.m ls) vs Ss)
private abbrev Word := List Bool
private inductive PortBlock where
  | idle
  | input (bits : Word)
  | output (bits : Word)

private def PortBlock.stacks (M : FinTM2) (input : M.Γ M.k₀ ≃ Bool) (output : M.Γ M.k₁ ≃ Bool) :
    PortBlock → ∀ k, List (M.Γ k)
  | .idle => fun _ => []
  | .input w => (initList M (w.map input.invFun)).stk
  | .output w => (haltList M (w.map output.invFun)).stk

private def FoldData.frame (C : FoldData) (pc : Option C.FΛ) (a b c d e : Word)
    (i s : PortBlock := .idle) : C.fTM.Cfg :=
  C.mkCfg pc C.initVar fun
    | .inl j => match j with | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e
    | .inr (.inl k) => i.stacks C.tmI C.inI C.outI k
    | .inr (.inr k) => s.stacks C.tmS C.inS C.outS k

/-- The saved words describe the caller's stacks while a block is transferred. -/
private inductive BlockPhase where
  | saveContext (tail : Word)
  | loadInit (tail context : Word)
  | readInit (tail context : Word)
  | takeItem (tail context acc : Word)
  | loadItem (tail context acc : Word)
  | loadAcc (tail context args : Word)
  | loadContext (tail args : Word)
  | restoreContext (tail args : Word)
  | readStep (tail context : Word)
  | clearContext (acc : Word)
  | giveResult

private def FoldData.scanning (C : FoldData) (p : BlockPhase) (unread seen : Word) : C.fTM.Cfg :=
  match p with
  | .saveContext t => C.frame (some (.inl 0)) (delimit unread ++ t) seen [] [] seen
  | .loadInit t a => C.frame (some (.inl 1)) t a [] [] unread (.input seen) .idle
  | .readInit t a => C.frame (some (.inl 2)) t a seen [] [] (.output unread) .idle
  | .takeItem t a b => C.frame (some (.inl 4)) (delimit unread ++ t) a b seen []
  | .loadItem t a b => C.frame (some (.inl 5)) t a b unread [] .idle (.input seen)
  | .loadAcc t a args => C.frame (some (.inl 6)) t a unread [] [] .idle
      (.input (seen.flatMap (fun b => [true,b]) ++ args))
  | .loadContext t args => C.frame (some (.inl 7)) t unread [] [] seen .idle
      (.input (seen.flatMap (fun b => [true,true,true,b]) ++ args))
  | .restoreContext t args => C.frame (some (.inl 8)) t seen [] [] unread .idle (.input args)
  | .readStep t a => C.frame (some (.inl 9)) t a seen [] [] .idle (.output unread)
  | .clearContext acc => C.frame (some (.inl 10)) [] unread acc [] []
  | .giveResult => C.frame (some (.inl 11)) seen [] unread [] []

private def FoldData.afterBlock (C : FoldData) (p : BlockPhase) (seen : Word) : C.fTM.Cfg :=
  match p with
  | .saveContext t => C.frame (some (.inl 1)) t seen [] [] seen
  | .loadInit t a => C.frame (some (.inr (.inl C.tmI.main))) t a [] [] [] (.input seen) .idle
  | .readInit t a => C.frame (some (.inl 3)) t a seen [] []
  | .takeItem t a b => C.frame (some (.inl 5)) t a b seen []
  | .loadItem t a b => C.frame (some (.inl 6)) t a b [] [] .idle (.input (false::seen))
  | .loadAcc t a args => C.frame (some (.inl 7)) t a [] [] [] .idle
      (.input (true::false::(seen.flatMap (fun b => [true,b]) ++ args)))
  | .loadContext t args => C.frame (some (.inl 8)) t [] [] [] seen .idle
      (.input (seen.flatMap (fun b => [true,true,true,b]) ++ args))
  | .restoreContext t args => C.frame (some (.inr (.inr C.tmS.main))) t seen [] [] [] .idle (.input args)
  | .readStep t a => C.frame (some (.inl 3)) t a seen [] []
  | .clearContext acc => C.frame (some (.inl 11)) [] [] acc [] []
  | .giveResult => C.frame none seen [] [] [] []

private theorem FoldData.finishBlock (C : FoldData) (p : BlockPhase) (seen : Word) :
    C.fTM.step (C.scanning p [] seen) = some (C.afterBlock p seen) := by
  cases p <;>
    simp [FoldData.scanning,FoldData.afterBlock,FoldData.frame, PortBlock.stacks,
      initList,haltList,FoldData.fTM,FoldData.fStmt,TM2.step,TM2.stepAux,delimit,
      FoldData.mkCfg,FoldData.initVar] <;>
    refine stackAgreement ?_ ?_ ?_ <;> try rfl
  all_goals intro k; rcases k with (j | j | j)
  all_goals solve
    | (fin_cases j <;> rfl)
    | (by_cases h : j = C.tmI.k₀ <;> (first | subst j; simp [Function.update] | simp [Function.update,h]) )
    | (by_cases h : j = C.tmI.k₁ <;> (first | subst j; simp [Function.update] | simp [Function.update,h]) )
    | (by_cases h : j = C.tmS.k₀ <;> (first | subst j; simp [Function.update] | simp [Function.update,h]) )
    | (by_cases h : j = C.tmS.k₁ <;> (first | subst j; simp [Function.update] | simp [Function.update,h]) )
private theorem FoldData.moreBlock (C : FoldData) (p : BlockPhase) (b : Bool) (xs seen : Word) :
    C.fTM.step (C.scanning p (b::xs) seen) = some (C.scanning p xs (b::seen)) := by
  cases p <;>
    simp [FoldData.scanning,FoldData.frame, PortBlock.stacks,
      initList,haltList,FoldData.fTM,FoldData.fStmt,TM2.step,TM2.stepAux,delimit,
      FoldData.mkCfg,FoldData.initVar] <;>
    refine stackAgreement ?_ ?_ ?_ <;> try rfl
  all_goals intro k; rcases k with (j | j | j)
  all_goals solve
    | (fin_cases j <;> rfl)
    | (by_cases h : j = C.tmI.k₀ <;> (first | subst j; simp [Function.update] | simp [Function.update,h]) )
    | (by_cases h : j = C.tmI.k₁ <;> (first | subst j; simp [Function.update] | simp [Function.update,h]) )
    | (by_cases h : j = C.tmS.k₀ <;> (first | subst j; simp [Function.update] | simp [Function.update,h]) )
    | (by_cases h : j = C.tmS.k₁ <;> (first | subst j; simp [Function.update] | simp [Function.update,h]) )
private theorem FoldData.moveBlock (C : FoldData) (p : BlockPhase) (xs : Word) :
    (flip bind C.fTM.step)^[xs.length+1] (some (C.scanning p xs [])) =
      some (C.afterBlock p xs.reverse) := by
  simpa only [List.append_nil] using reverseScan C.fTM.step (C.scanning p) (C.afterBlock p)
    (C.finishBlock p) (fun b ys acc => C.moreBlock p b ys acc) xs []
private theorem callBlock {M : FinTM2} {X : Type} {host : X → Option X}
    (embed : M.Cfg → X) (simulate : ∀ n a b,
      (flip bind M.step)^[n] (some a) = some b →
      (flip bind host)^[n] (some (embed a)) = some (embed b))
    {u v clock} (run : TM2OutputsInTime M u (some v) clock) {entry ret : X}
    (enter : entry = embed (initList M u)) (leave : embed (haltList M v) = ret) :
    (flip bind host)^[run.steps] (some entry) = some ret := by
  rw [enter,← leave]
  exact simulate _ _ _ run.evals_in_steps

private theorem joinBlock {X : Type} {f : X → Option X} {x y z : X} {n m : ℕ}
    (a : (flip bind f)^[n] (some x) = some y) (b : (flip bind f)^[m] (some y) = some z) :
    (flip bind f)^[m+n] (some x) = some z := by rw [Function.iterate_add_apply,a,b]

private theorem FoldData.callInit (C : FoldData) (t a u v : Word) {clock}
    (run : TM2OutputsInTime C.tmI (u.map C.inI.invFun) (some (v.map C.outI.invFun)) clock) :
    (flip bind C.fTM.step)^[run.steps] (some (C.afterBlock (.loadInit t a) u)) =
      some (C.scanning (.readInit t a) v []) := by
  let base := (C.afterBlock (.loadInit t a) u).stk
  refine callBlock (C.embedI (.inl 2) none C.tmS.initialState base)
    (fold_sim_tmI C C.fStmt (fun _ => rfl) none C.tmS.initialState base) run ?_ ?_
  all_goals apply Option.some.inj; refine stackAgreement ?_ ?_ ?_ <;> try rfl
  all_goals intro k; rcases k with (j | j | j) <;> rfl

private theorem FoldData.callStep (C : FoldData) (t a u v : Word) {clock}
    (run : TM2OutputsInTime C.tmS (u.map C.inS.invFun) (some (v.map C.outS.invFun)) clock) :
    (flip bind C.fTM.step)^[run.steps] (some (C.afterBlock (.restoreContext t u) a)) =
      some (C.scanning (.readStep t a) v []) := by
  let base := (C.afterBlock (.restoreContext t u) a).stk
  refine callBlock (C.embedS (.inl 9) none C.tmI.initialState base)
    (fold_sim_tmS C C.fStmt (fun _ => rfl) none C.tmI.initialState base) run ?_ ?_
  all_goals apply Option.some.inj; refine stackAgreement ?_ ?_ ?_ <;> try rfl
  all_goals intro k; rcases k with (j | j | j) <;> rfl

private def FoldData.loopCfg (C : FoldData) (a t b : Word) :=
  C.frame (some (.inl 3)) t a.reverse b.reverse [] []

private theorem FoldData.beginFold (C : FoldData) (a gs b : Word) {clock}
    (run : TM2OutputsInTime C.tmI (a.map C.inI.invFun) (some (b.map C.outI.invFun)) clock) :
    (flip bind C.fTM.step)^[b.length+1 + (run.steps + (a.reverse.length+1 + (a.length+1)))]
      (some (initList C.fTM (delimit a ++ gs))) = some (C.loopCfg a gs b) := by
  have h0 := C.moveBlock (.saveContext gs) a
  have h1 := C.moveBlock (.loadInit gs a.reverse) a.reverse
  have h2 := C.moveBlock (.readInit gs a.reverse) b
  have hi := C.callInit gs a.reverse a b run
  simp only [List.reverse_reverse] at h1
  have start : initList C.fTM (delimit a ++ gs) = C.scanning (.saveContext gs) a [] := by
    apply Option.some.inj; refine stackAgreement ?_ ?_ ?_ <;> try rfl
    intro k; rcases k with (i|i|i)
    · fin_cases i <;> rfl
    all_goals simp [initList,FoldData.fTM,FoldData.scanning,FoldData.frame,PortBlock.stacks]
  rw [start]
  apply joinBlock (b:=h2)
  apply joinBlock (b:=hi)
  apply joinBlock h0
  convert h1 using 3
  apply Option.some.inj; refine stackAgreement ?_ ?_ ?_ <;> try rfl
  intro k; rcases k with (j|j|j) <;> try rfl
  by_cases h : j = C.tmI.k₀
  · subst j; simp [FoldData.scanning,FoldData.afterBlock,FoldData.frame,PortBlock.stacks,initList]
  · simp [FoldData.afterBlock,FoldData.scanning,FoldData.frame,
    PortBlock.stacks,initList,h]

private theorem word_delimit (s tail : Word) :
    s.flatMap (fun b => [true,b]) ++ false :: tail = delimit s ++ tail := by
  induction s with
  | nil => rfl
  | cons b s ih => simp [delimit,ih]

private theorem word_pair_delimit (s acc tail : Word) :
    s.flatMap (fun b => [true,true,true,b]) ++ true::false::(delimit acc ++ tail) =
      delimit (delimit s ++ acc) ++ tail := by
  induction s with
  | nil => rfl
  | cons b s ih => simp [delimit,ih]
private theorem FoldData.idleStep (C : FoldData) (l : Option C.FΛ) (a b c d e : Word) :
    C.frame l a b c d e .idle (.input []) = C.frame l a b c d e := by
  apply Option.some.inj; refine stackAgreement ?_ ?_ ?_ <;> try rfl
  intro k; rcases k with (j|j|j) <;> try rfl
  by_cases h : j = C.tmS.k₀
  · subst j; simp [FoldData.frame,PortBlock.stacks,initList]
  · simp [FoldData.frame,PortBlock.stacks,initList,h]

private lemma fold_one_iter (C : FoldData) (ps : Polynomial ℕ) (N M : ℕ)
    (A G rem B B' : Word)
    (hA : A.length ≤ N) (hG : G.length ≤ N) (hB : B.length ≤ M) (hB' : B'.length ≤ M)
    (run : TM2OutputsInTime C.tmS ((delimit (delimit A ++ B) ++ G).map C.inS.invFun)
      (some (B'.map C.outS.invFun)) (ps.eval (delimit (delimit A ++ B) ++ G).length)) :
    Nonempty (EvalsToInTime C.fTM.step (C.loopCfg A (delimit G ++ rem) B)
      (some (C.loopCfg A rem B')) (4*N+2*M+8+ps.eval (5*N+2*M+3))) := by
  have openBlock : (flip bind C.fTM.step)^[1] (some (C.loopCfg A (delimit G ++ rem) B)) =
      some (C.scanning (.takeItem rem A.reverse B.reverse) G []) := by
    rw [Function.iterate_one,flip_bind_some]
    cases G <;> rfl
  let inp := delimit (delimit A ++ B) ++ G
  have take := C.moveBlock (.takeItem rem A.reverse B.reverse) G
  have item := C.moveBlock (.loadItem rem A.reverse B.reverse) G.reverse
  have acc := C.moveBlock (.loadAcc rem A.reverse (false::G)) B.reverse
  have ctx := C.moveBlock (.loadContext rem (true::false::(delimit B ++ G))) A.reverse
  have restore := C.moveBlock (.restoreContext rem inp) A
  have call := C.callStep rem A.reverse inp B' run
  have read := C.moveBlock (.readStep rem A.reverse) B'
  simp only [FoldData.scanning,FoldData.afterBlock,List.reverse_reverse,List.flatMap_nil,
    List.nil_append,word_delimit,word_pair_delimit,FoldData.idleStep] at take item acc ctx restore call read
  have chain := joinBlock (joinBlock (joinBlock (joinBlock (joinBlock (joinBlock
    (joinBlock openBlock take) item) acc) ctx) restore) call) read
  refine ⟨⟨⟨_,chain⟩,?_⟩⟩
  have size : inp.length ≤ 5*N+2*M+3 := by simp only [inp,List.length_append,length_delimit]; omega
  have bound := run.steps_le_m.trans (poly_eval_mono ps size)
  simp only [List.length_reverse]; omega

private theorem FoldData.endFold (C : FoldData) (a b : Word) :
    (flip bind C.fTM.step)^[b.reverse.length+1 + (a.reverse.length+1+1)]
      (some (C.loopCfg a [] b)) = some (haltList C.fTM b) := by
  have firstStep : (flip bind C.fTM.step)^[1] (some (C.loopCfg a [] b)) =
      some (C.scanning (.clearContext b.reverse) a.reverse []) := by rfl
  have clear := C.moveBlock (.clearContext b.reverse) a.reverse
  have copyOut := C.moveBlock .giveResult b.reverse
  simp only [FoldData.scanning,FoldData.afterBlock,List.reverse_reverse] at clear copyOut
  have chain := joinBlock (joinBlock firstStep clear) copyOut
  refine chain.trans (congrArg some ?_)
  apply Option.some.inj; refine stackAgreement ?_ ?_ ?_ <;> try rfl
  intro k; rcases k with (i|i|i)
  · fin_cases i <;> rfl
  all_goals simp [FoldData.frame,PortBlock.stacks,haltList,FoldData.fTM]
theorem isPolyTime_foldlCtx {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {init : α → β} {step : (α × β) × γ → β}
    (hinit : IsPolyTime init) (hstep : IsPolyTime step)
    (B : Polynomial ℕ)
    (hB : ∀ (a : α) (done rem : List γ),
      (bitEncode (done.foldl (fun b g => step ((a, b), g)) (init a))).length ≤
        B.eval (bitEncode (a, done ++ rem)).length) :
    IsPolyTime (fun p : α × List γ => p.2.foldl (fun b g => step ((p.1, b), g)) (init p.1)) := by
  rcases hinit with ⟨Mi⟩
  rcases hstep with ⟨Ms⟩
  let C : FoldData := {
    tmI := Mi.tm
    tmS := Ms.tm
    inI := Mi.inputAlphabet
    outI := Mi.outputAlphabet
    inS := Ms.inputAlphabet
    outS := Ms.outputAlphabet
  }
  let polySIn : Polynomial ℕ := Polynomial.C 5 * Polynomial.X + Polynomial.C 2 * B + Polynomial.C 3
  let polyIter : Polynomial ℕ :=
    Polynomial.C 4 * Polynomial.X + Polynomial.C 2 * B + Polynomial.C 8 + Ms.time.comp polySIn
  let totalTime : Polynomial ℕ :=
    Polynomial.C 3 * Polynomial.X + Polynomial.C 2 * B + Polynomial.C 6 +
      Mi.time + Polynomial.X * polyIter
  have hout : ∀ p : α × List γ, Nonempty (TM2OutputsInTime C.fTM
      (List.map (Equiv.refl Bool).invFun ((BitstringEncoding.toEncoding (α := α × List γ)).encode p))
      (some (List.map (Equiv.refl Bool).invFun
        ((BitstringEncoding.toEncoding (α := β)).encode
          (p.2.foldl (fun b g => step ((p.1, b), g)) (init p.1)))))
      (totalTime.eval ((BitstringEncoding.toEncoding (α := α × List γ)).encode p).length)) :=
    fun ⟨a, gs⟩ => by
      let A : List Bool := bitEncode a
      let GS : List Bool := bitEncode gs
      let N : ℕ := (delimit A ++ GS).length
      let M : ℕ := B.eval N
      let fStep := fun (b : β) (g : γ) => step ((a, b), g)
      let res : β := gs.foldl fStep (init a)
      change Nonempty (TM2OutputsInTime C.fTM (List.map (Equiv.refl Bool).invFun (delimit A ++ GS))
        (some (List.map (Equiv.refl Bool).invFun (bitEncode res))) (totalTime.eval N))
      simp only [Equiv.refl, List.map_id]
      have hA_le : A.length ≤ N := by simp only [N, List.length_append, length_delimit]; omega
      have hGS_le : GS.length ≤ N := by simp only [N, List.length_append]; omega
      have hgs_len : gs.length ≤ N := le_trans (list_length_le_bitEncode_length gs) hGS_le
      let B₀ := bitEncode (init a)
      have runI : TM2OutputsInTime C.tmI (A.map C.inI.invFun) (some (B₀.map C.outI.invFun))
          (Mi.time.eval A.length) := Mi.outputsFun a
      have initCost := runI.steps_le_m.trans (poly_eval_mono Mi.time hA_le)
      have hB0_le : B₀.length ≤ M := by
        have h1 := hB a [] gs
        rw [List.nil_append, List.foldl_nil] at h1
        exact h1
      let stepBound := 4 * N + 2 * M + 8 + Ms.time.eval (5 * N + 2 * M + 3)
      have hLoop : ∀ (rem done : List γ), done ++ rem = gs →
          Nonempty (EvalsToInTime C.fTM.step
            (C.loopCfg A (bitEncode rem) (bitEncode (done.foldl fStep (init a))))
            (some (C.loopCfg A [] (bitEncode res)))
            (rem.length * stepBound)) := by
        intro rem
        induction rem with
        | nil =>
          intro done hdone
          rw [List.append_nil] at hdone
          subst hdone
          simp only [bitEncode_nil, List.length_nil, zero_mul]
          exact ⟨EvalsToInTime.refl _ _⟩
        | cons g rem' ih =>
          intro done hdone
          let acc := done.foldl fStep (init a)
          let acc' := (done ++ [g]).foldl fStep (init a)
          have hacc' : acc' = step ((a, acc), g) := by
            simp [acc', acc, fStep]
          have hG_mem : g ∈ gs := by
            rw [← hdone]; exact List.mem_append_right _ List.mem_cons_self
          have hG_le : (bitEncode g).length ≤ N :=
            le_trans (elem_bitEncode_le_list_bitEncode hG_mem) hGS_le
          have hB_cur : (bitEncode acc).length ≤ M := by
            have h1 := hB a done (g :: rem')
            rw [hdone] at h1; exact h1
          have hdone' : (done ++ [g]) ++ rem' = gs := by
            rw [List.append_assoc, List.singleton_append]; exact hdone
          have hB_nxt : (bitEncode acc').length ≤ M := by
            have h1 := hB a (done ++ [g]) rem'
            rw [hdone'] at h1; exact h1
          have hMs_g : TM2OutputsInTime C.tmS
              ((delimit (delimit A ++ bitEncode acc) ++ bitEncode g).map C.inS.invFun)
              (some ((bitEncode acc').map C.outS.invFun))
              (Ms.time.eval (delimit (delimit A ++ bitEncode acc) ++ bitEncode g).length) := by
            rw [hacc']
            exact Ms.outputsFun ((a, acc), g)
          obtain ⟨hone⟩ := fold_one_iter C Ms.time N M A (bitEncode g) (bitEncode rem')
            (bitEncode acc) (bitEncode acc') hA_le hG_le hB_cur hB_nxt hMs_g
          rw [bitEncode_cons]
          obtain ⟨hrest⟩ := ih (done ++ [g]) hdone'
          have hcomb := EvalsToInTime.trans C.fTM.step _ _ _ _ _ hone hrest
          refine ⟨evalsInTime_mono hcomb ?_⟩
          have hmul : (g :: rem').length * stepBound = rem'.length * stepBound + stepBound := by
            rw [List.length_cons]; ring
          rw [hmul]
      obtain ⟨hLoop0⟩ := hLoop gs [] (List.nil_append gs)
      let B_fin := bitEncode res
      have hBfin_le : B_fin.length ≤ M := by
        have h1 := hB a gs []
        rw [List.append_nil] at h1; exact h1
      let eInit : EvalsToInTime C.fTM.step (initList C.fTM (delimit A ++ GS))
          (some (C.loopCfg A GS B₀)) (2*N+M+3+Mi.time.eval N) :=
        ⟨⟨_, C.beginFold A GS B₀ runI⟩, by simp only [List.length_reverse]; omega⟩
      let eEnd : EvalsToInTime C.fTM.step (C.loopCfg A [] B_fin) (some (haltList C.fTM B_fin))
          (N+M+3) := ⟨⟨_,C.endFold A B_fin⟩, by simp only [List.length_reverse]; omega⟩
      let eAll := EvalsToInTime.trans C.fTM.step _ _ _ _ _
        (EvalsToInTime.trans C.fTM.step _ _ _ _ _ eInit hLoop0) eEnd
      refine ⟨evalsInTime_mono eAll ?_⟩
      have hLoopBound : gs.length * stepBound ≤ N * polyIter.eval N := by
        refine Nat.mul_le_mul hgs_len ?_
        simp only [stepBound, polyIter, polySIn, M, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_comp]
        omega
      simp only [totalTime, M, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
      omega
  exact ⟨{
    tm := C.fTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := totalTime
    outputsFun := fun p => Classical.choice (hout p)
  }⟩
/-- Composition uses the fold controller's two component banks. After reading the
initializer's output it sends that word directly to the second component. -/
private def FoldData.pipeStmt (C : FoldData) : C.FΛ → TM2.Stmt C.fΓ C.FΛ C.Fσ
  | .inl 3 =>
    .pop (.inl 2) (fun v o => (o,v.2))
      (.branch (fun v => v.1.isSome)
        (.push (.inr (.inr C.tmS.k₀)) (fun v => C.inS.invFun (v.1.getD false))
          (.load (fun v => (none,v.2)) (.goto (fun _ => .inl 3))))
        (.goto (fun _ => .inr (.inr C.tmS.main))))
  | .inl 9 => .halt
  | l => C.fStmt l

private abbrev FoldData.pipeTM (C : FoldData) : FinTM2 where
  K := C.FK
  k₀ := .inr (.inl C.tmI.k₀)
  k₁ := .inr (.inr C.tmS.k₁)
  Γ := C.fΓ
  Λ := C.FΛ
  main := .inr (.inl C.tmI.main)
  σ := C.Fσ
  initialState := C.initVar
  Γk₀Fin := C.tmI.Γk₀Fin
  m := C.pipeStmt

private def FoldData.loading (C : FoldData) (xs seen : Word) :=
  C.frame (some (.inl 3)) [] [] xs [] [] .idle (.input seen)

private theorem FoldData.pipeCopy (C : FoldData) (w : Word) :
    (flip bind C.pipeTM.step)^[w.reverse.length+1 + (w.length+1)]
      (some (C.scanning (.readInit [] []) w [])) = some (C.afterBlock (.restoreContext [] w) []) := by
  have read := reverseScan C.pipeTM.step (C.scanning (.readInit [] [])) (C.afterBlock (.readInit [] []))
    (C.finishBlock (.readInit [] [])) (C.moreBlock (.readInit [] [])) w []
  have send := reverseScan C.pipeTM.step C.loading (fun bits => C.afterBlock (.restoreContext [] bits) [])
    (by
      intro seen
      change TM2.step C.pipeStmt _ = _
      simp [FoldData.loading,FoldData.afterBlock,FoldData.frame, PortBlock.stacks,
        initList,FoldData.pipeStmt,TM2.step,TM2.stepAux,FoldData.mkCfg,FoldData.initVar]
      refine stackAgreement ?_ ?_ ?_ <;> try rfl
      intro k; rcases k with (j|j|j) <;> rfl)
    (by
      intro b xs seen
      change TM2.step C.pipeStmt _ = _
      simp [FoldData.loading,FoldData.frame,PortBlock.stacks,initList,FoldData.pipeStmt,
        TM2.step,TM2.stepAux,FoldData.mkCfg,FoldData.initVar]
      refine stackAgreement ?_ ?_ ?_ <;> try rfl
      intro k; rcases k with (j|j|j)
      · fin_cases j <;> rfl
      · rfl
      · by_cases h : j = C.tmS.k₀ <;> (first | subst j; simp [Function.update] | simp [Function.update,h]))
    w.reverse []
  simp only [FoldData.afterBlock,FoldData.scanning,FoldData.loading,List.reverse_reverse,List.append_nil,
    FoldData.idleStep] at read send ⊢
  exact joinBlock read send

theorem isPolyTime_comp {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {f : α → β} {g : β → γ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => g (f x)) := by
  obtain ⟨F⟩ := hf
  obtain ⟨G⟩ := hg
  let C : FoldData := ⟨F.tm,G.tm,F.inputAlphabet,F.outputAlphabet,G.inputAlphabet,G.outputAlphabet⟩
  let P := Polynomial.X + F.time * Polynomial.C (maxPushes F.tm)
  refine ⟨{
    tm := C.pipeTM
    inputAlphabet := F.inputAlphabet
    outputAlphabet := G.outputAlphabet
    time := F.time + Polynomial.C 2 * P + Polynomial.C 3 + G.time.comp P
    outputsFun := fun x => ?_
  }⟩
  let u := bitEncode x
  let w := bitEncode (f x)
  let v := bitEncode (g (f x))
  let rf := F.outputsFun x
  let rg := G.outputsFun (f x)
  have outSize := evals_stk_length_le F.tm rf.steps _ _ rf.evals_in_steps F.tm.k₁
  rw [haltList_stk_k1,List.length_map] at outSize
  have inputSize := initList_stk_length_le F.tm (u.map F.inputAlphabet.invFun) F.tm.k₁
  rw [List.length_map] at inputSize
  have limF := rf.steps_le_m
  have size : w.length ≤ P.eval u.length := by
    have h := Nat.mul_le_mul_right (maxPushes F.tm) limF
    simp only [P,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_mul,Polynomial.eval_C]
    change w.length ≤ _ at outSize
    change rf.steps * maxPushes F.tm ≤ F.time.eval u.length * maxPushes F.tm at h
    exact outSize.trans (Nat.add_le_add inputSize h)
  have limG := rg.steps_le_m.trans (poly_eval_mono G.time size)
  let blank : ∀ k : C.FK, List (C.fΓ k) := fun _ => []
  have firstRun : (flip bind C.pipeTM.step)^[rf.steps] (some (initList C.pipeTM (u.map C.inI.invFun))) =
      some (C.scanning (.readInit [] []) w []) := by
    refine callBlock (C.embedI (.inl 2) none C.tmS.initialState blank)
      (fold_sim_tmI C C.pipeStmt (fun _ => rfl) none C.tmS.initialState blank) rf ?_ ?_
    all_goals apply Option.some.inj; refine stackAgreement ?_ ?_ ?_ <;> try rfl
    all_goals intro k; rcases k with (j|j|j)
    all_goals solve
      | rfl
      | (fin_cases j <;> rfl)
      | (by_cases h : j = C.tmI.k₀ <;> (first | subst j; simp [FoldData.pipeTM,initList,FoldData.embedI,blank,C,u] | simp [FoldData.pipeTM,initList,FoldData.embedI,blank,h]))
      | (simp [FoldData.pipeTM,initList,FoldData.embedI,blank]; split <;> rfl)
  have secondRun :
      (flip bind C.pipeTM.step)^[rg.steps] (some (C.afterBlock (.restoreContext [] w) [])) =
        some (C.frame (some (.inl 9)) [] [] [] [] [] .idle (.output v)) := by
    refine callBlock (C.embedS (.inl 9) none C.tmI.initialState blank)
      (fold_sim_tmS C C.pipeStmt (fun _ => rfl) none C.tmI.initialState blank) rg ?_ ?_
    all_goals apply Option.some.inj; refine stackAgreement ?_ ?_ ?_ <;> try rfl
    all_goals intro k; rcases k with (j|j|j) <;> first | rfl | (fin_cases j <;> rfl)
  have halt : (flip bind C.pipeTM.step)^[1] (some (C.frame (some (.inl 9)) [] [] [] [] [] .idle (.output v))) =
      some (haltList C.pipeTM (v.map C.outS.invFun)) := by
    rw [Function.iterate_one]
    change TM2.step C.pipeStmt (C.frame (some (.inl 9)) [] [] [] [] [] .idle (.output v)) = _
    change some (C.frame none [] [] [] [] [] .idle (.output v)) = _
    refine stackAgreement ?_ ?_ ?_ <;> try rfl
    intro k; rcases k with (j|j|j) <;> solve
      | rfl
      | (fin_cases j <;> rfl)
      | (by_cases h : j = C.tmS.k₁ <;> simp [FoldData.frame,FoldData.pipeTM,haltList,PortBlock.stacks,h])
  have total := joinBlock (joinBlock (joinBlock firstRun (C.pipeCopy w)) secondRun) halt
  refine ⟨⟨_,total⟩,?_⟩
  change rf.steps ≤ F.time.eval u.length at limF
  change rg.steps ≤ G.time.eval (P.eval u.length) at limG
  change _ ≤ (F.time + Polynomial.C 2 * P + Polynomial.C 3 + G.time.comp P).eval u.length
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_comp,List.length_reverse]
  omega
end PolyTimeLib
namespace PolyTimeRatLib
open ComplexityTheory BitstringEncoding Turing Computability
theorem isPolyTime_of_bitEncode_eq_cod {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {f : α → β} {g : α → γ} (hg : IsPolyTime g)
    (h : ∀ a, bitEncode (f a) = bitEncode (g a)) : IsPolyTime f := by
  rcases hg with ⟨M⟩
  refine ⟨{
    tm := M.tm
    inputAlphabet := M.inputAlphabet
    outputAlphabet := M.outputAlphabet
    time := M.time
    outputsFun := fun a => ?_
  }⟩
  have hout := M.outputsFun a
  change TM2OutputsInTime M.tm ((bitEncode a).map M.inputAlphabet.invFun)
    (some ((bitEncode (f a)).map M.outputAlphabet.invFun)) (M.time.eval (bitEncode a).length)
  rw [h a]
  exact hout
end PolyTimeRatLib
namespace PolyTimeLib
open Computability Turing StateTransition BitstringEncoding ComplexityTheory BigOperators
/-- The raw accumulator of the one-element contextual fold has the identity encoding. -/
private structure RawWord where
  bits : List Bool

local instance : BitstringEncoding RawWord where
  encode := RawWord.bits
  decode := fun bs => some ⟨bs⟩
  decode_encode := fun _ => rfl

private lemma outputSize {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f : α → β} (hf : IsPolyTime f) :
    ∃ P : Polynomial ℕ, ∀ x, (bitEncode (f x)).length ≤ P.eval (bitEncode x).length := by
  obtain ⟨M⟩ := hf
  refine ⟨Polynomial.X + M.time * Polynomial.C (maxPushes M.tm), fun x => ?_⟩
  let run := M.outputsFun x
  have h := evals_stk_length_le M.tm run.steps _ _ run.evals_in_steps M.tm.k₁
  rw [haltList_stk_k1, List.length_map] at h
  have h₀ := initList_stk_length_le M.tm ((bitEncode x).map M.inputAlphabet.invFun) M.tm.k₁
  rw [List.length_map] at h₀
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
  exact h.trans (Nat.add_le_add h₀ (Nat.mul_le_mul_right _ run.steps_le_m))

/-- Use one iteration to concatenate the self-delimited context and the encoded result.
For arbitrary loop inputs each additional iteration prepends exactly one context block. -/
theorem isPolyTime_pairId {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f : α → β} (hf : IsPolyTime f) : IsPolyTime (fun x => (x, f x)) := by
  let init (x : α) : RawWord := ⟨bitEncode (f x)⟩
  let step (s : (α × RawWord) × Bool) : RawWord := ⟨bitEncode s.1⟩
  have hi : IsPolyTime init := PolyTimeRatLib.isPolyTime_of_bitEncode_eq_cod hf (fun _ => rfl)
  have hs : IsPolyTime step := PolyTimeRatLib.isPolyTime_of_bitEncode_eq_cod
    (isPolyTime_fst (α:=α × RawWord) (β:=Bool)) (fun _ => rfl)
  obtain ⟨P,hP⟩ := outputSize hf
  have cost := isPolyTime_foldlCtx hi hs (P + Polynomial.X * Polynomial.X) (by
    intro x done rem
    have size (xs : List Bool) (v : RawWord) :
        (xs.foldl (fun b g => step ((x,b),g)) v).bits.length =
          v.bits.length + xs.length * (delimit (bitEncode x)).length := by
      induction xs generalizing v with
      | nil => simp
      | cons a xs ih =>
        rw [List.foldl_cons, ih]
        simp only [step,bitEncode_pair,List.length_append,List.length_cons,Nat.succ_mul]
        change _ + v.bits.length + _ = _
        omega
    let N := (bitEncode (x,done ++ rem)).length
    have hd : (delimit (bitEncode x)).length ≤ N := by simp [N,bitEncode_pair]
    have hx : (bitEncode x).length ≤ N := by rw [length_delimit] at hd; omega
    have hn := list_length_le_bitEncode_length (done ++ rem)
    have hn' : done.length ≤ N := by
      simp only [N,bitEncode_pair,List.length_append] at *
      omega
    change (done.foldl _ (init x)).bits.length ≤ _
    rw [size,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X]
    exact Nat.add_le_add ((hP x).trans (poly_eval_mono P hx)) (Nat.mul_le_mul hn' hd))
  have tagged : IsPolyTime (fun x : α => (x,[false])) :=
    delimitedOutput true (fun x => (x,[false])) (fun _ => rfl)
  exact PolyTimeRatLib.isPolyTime_of_bitEncode_eq_cod (isPolyTime_comp tagged cost) (fun _ => rfl)
theorem isPolyTime_pair {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {a : α → β} {b : α → γ}
    (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun x => (a x, b x)) := by
  have hp1 : IsPolyTime (fun x => (x, a x)) := isPolyTime_pairId ha
  have hbfst : IsPolyTime (fun p : α × β => b p.1) := isPolyTime_comp isPolyTime_fst hb
  have hp2 : IsPolyTime (fun p : α × β => (p, b p.1)) := isPolyTime_pairId hbfst
  have hp12 : IsPolyTime (fun x => ((x, a x), b x)) := isPolyTime_comp hp1 hp2
  exact isPolyTime_comp hp12 isPolyTime_dropFirst
/-- Apply a binary machine to two independently computed values. -/
theorem combineP {A B C D : Type} [BitstringEncoding A] [BitstringEncoding B]
    [BitstringEncoding C] [BitstringEncoding D] {f : A → B} {g : A → C} {op : B × C → D}
    (hf : IsPolyTime f) (hg : IsPolyTime g) (hop : IsPolyTime op) :
    IsPolyTime (fun a => op (f a,g a)) := isPolyTime_comp (isPolyTime_pair hf hg) hop

/-- A true input bit emits a one-element list. A false bit emits the empty list. -/
private abbrev flagTM : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Bool
  initialState := false
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m _ := .pop () (fun _ b => b.getD false) (.branch id
    (.load (fun _ => false) (.push () (fun _ => false) (.push () (fun _ => false)
      (.push () (fun _ => true) .halt)))) .halt)

private theorem flagP : IsPolyTime (fun b : Bool => if b then [false] else []) := by
  refine ⟨{ tm := flagTM, inputAlphabet := Equiv.refl _, outputAlphabet := Equiv.refl _,
            time := 1, outputsFun := fun b => ⟨⟨1,?_⟩,by simp⟩ }⟩
  cases b <;> rfl

/-- With zero flags the accumulator is the second input. Every flag replaces it
with the first input. Thus one bounded contextual fold selects between them. -/
theorem isPolyTime_select {β : Type} [BitstringEncoding β] :
    IsPolyTime (fun p : Bool × (β × β) => if p.1 then p.2.1 else p.2.2) := by
  let step (p : ((β × β) × β) × Bool) := p.1.1.1
  have hs : IsPolyTime step := isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_fst
  have fold := isPolyTime_foldlCtx (init:=@Prod.snd β β) isPolyTime_snd hs Polynomial.X (by
    intro x done rem
    obtain ⟨u,v⟩ := x
    have mem (xs : List Bool) (v : β) :
        xs.foldl (fun b g => step (((u,v),b),g)) v = v ∨
        xs.foldl (fun b g => step (((u,v),b),g)) v = u := by
      cases xs with
      | nil => exact Or.inl rfl
      | cons a t =>
        right
        change t.foldl (fun _ _ => u) u = u
        induction t with
        | nil => rfl
        | cons a t ih => exact ih
    rcases mem done v with h | h <;> rw [h] <;>
      simp only [Polynomial.eval_X,bitEncode_pair,List.length_append,length_delimit] <;> omega)
  have run := combineP (isPolyTime_snd (α:=Bool) (β:=β × β))
    (isPolyTime_comp isPolyTime_fst flagP) fold
  convert run using 1
  funext ⟨b,u,v⟩
  cases b <;> rfl
theorem isPolyTime_ite {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {c : α → Bool} {t e : α → β}
    (hc : IsPolyTime c) (ht : IsPolyTime t) (he : IsPolyTime e) :
    IsPolyTime (fun x => if c x then t x else e x) :=
  combineP hc (isPolyTime_pair ht he) isPolyTime_select
theorem consP {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun p : α × List α => p.1 :: p.2) :=
  PolyTimeRatLib.isPolyTime_of_bitEncode_eq_cod isPolyTime_id (fun _ => rfl)

theorem reverseOntoP {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun p : List α × List α => p.2.reverse ++ p.1) := by
  let step (p : (List α × List α) × α) := p.2 :: p.1.2
  have hs : IsPolyTime step := combineP isPolyTime_snd (isPolyTime_comp isPolyTime_fst isPolyTime_snd) consP
  have act (xs acc : List α) : xs.foldl (fun v a => a :: v) acc = xs.reverse ++ acc := by
    induction xs generalizing acc with
    | nil => rfl
    | cons a l ih => simp [ih, List.append_assoc]
  have rev (xs : List α) : (bitEncode xs.reverse).length = (bitEncode xs).length := by
    induction xs with
    | nil => rfl
    | cons a l ih =>
      simp only [List.reverse_cons,bitEncode_append,bitEncode_cons,bitEncode_nil,List.length_nil,List.length_append,ih]
      omega
  have fold := isPolyTime_foldlCtx (init:=id (α:=List α)) isPolyTime_id hs Polynomial.X (by
    intro x done rem
    change (bitEncode (done.foldl (fun v a => a :: v) x)).length ≤ _
    rw [act]
    simp only [bitEncode_append,List.length_append,rev,Polynomial.eval_X,bitEncode_pair,length_delimit]
    omega)
  simpa only [step,act,id_eq] using fold

theorem isPolyTime_append {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun p : List α × List α => p.1 ++ p.2) := by
  have rev := combineP (isPolyTime_const ([] : List α))
    (isPolyTime_fst (α:=List α) (β:=List α)) reverseOntoP
  simpa only [List.append_nil,List.reverse_reverse] using
    combineP isPolyTime_snd rev reverseOntoP
private lemma foldl_append_flatMap {γ δ : Type} (h : γ → List δ) (xs : List γ) (acc : List δ) :
    xs.foldl (fun b g => b ++ h g) acc = acc ++ xs.flatMap h := by
  induction xs generalizing acc with
  | nil => simp
  | cons g xs ih =>
    simp only [List.foldl_cons, List.flatMap_cons, ih, List.append_assoc]
/-- Concatenate a polynomial-size output for each item, retaining a shared context. -/
private theorem collectWithContext {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {f : α × β → List γ} (hf : IsPolyTime f) :
    IsPolyTime (fun z : α × List β => z.2.flatMap (fun b => f (z.1,b))) := by
  obtain ⟨P,hP⟩ := outputSize hf
  have step : IsPolyTime (fun z : (α × List γ) × β => z.1.2 ++ f (z.1.1,z.2)) :=
    combineP (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
      (combineP (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd hf) isPolyTime_append
  have fold := isPolyTime_foldlCtx (isPolyTime_const ([] : List γ)) step (Polynomial.X * P) (by
    intro a used rest
    change (bitEncode (used.foldl (fun acc b => acc ++ f (a,b)) [])).length ≤ _
    rw [foldl_append_flatMap (fun b => f (a,b)),List.nil_append]
    let N := (bitEncode (a,used++rest)).length
    have sub (b) (hb : b ∈ used) : (bitEncode (a,b)).length ≤ N := by
      have h := elem_bitEncode_le_list_bitEncode (List.mem_append_left rest hb)
      simp only [N,bitEncode_pair,List.length_append]
      omega
    have bound (xs : List β) (inside : ∀ b ∈ xs, b ∈ used) :
        (bitEncode (xs.flatMap (fun b => f (a,b)))).length ≤ xs.length * P.eval N := by
      induction xs with
      | nil => simp [bitEncode_nil]
      | cons b xs ih =>
        have one := (hP (a,b)).trans (poly_eval_mono P (sub b (inside b List.mem_cons_self)))
        have tail := ih (fun c hc => inside c (List.mem_cons_of_mem _ hc))
        simpa only [List.flatMap_cons,bitEncode_append,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm] using Nat.add_le_add one tail
    have len := list_length_le_bitEncode_length (used++rest)
    have small : used.length ≤ N := by
      simp only [N,bitEncode_pair,List.length_append]
      rw [List.length_append] at len
      omega
    simpa only [Polynomial.eval_mul,Polynomial.eval_X] using
      (bound used (fun _ h => h)).trans (Nat.mul_le_mul_right _ small))
  change IsPolyTime (fun z : α × List β => z.2.foldl (fun acc b => acc ++ f (z.1,b)) []) at fold
  simpa only [foldl_append_flatMap,List.nil_append] using fold

private theorem mapWithContext {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {f : α × β → γ} (hf : IsPolyTime f) :
    IsPolyTime (fun z : α × List β => z.2.map (fun b => f (z.1,b))) := by
  have singleton (a : α) (l : List β) : l.flatMap (fun b => [f (a,b)]) = l.map (fun b => f (a,b)) := by
    induction l with
    | nil => rfl
    | cons b bs ih => simp [ih]
  simpa only [singleton] using collectWithContext (isPolyTime_comp hf isPolyTime_singleton)

theorem isPolyTime_map {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {g : α → β} (hg : IsPolyTime g) : IsPolyTime (fun xs : List α => xs.map g) :=
  isPolyTime_comp (f:=fun xs : List α => (false,xs)) (g:=fun z : Bool × List α => z.2.map g)
    (isPolyTime_pair (isPolyTime_const false) isPolyTime_id) (mapWithContext (isPolyTime_comp (isPolyTime_snd (α:=Bool)) hg))

def ofBitsLE : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * ofBitsLE bs
private lemma getLast?_cons_nonempty {α : Type*} (a : α) {l : List α} (hl : l ≠ []) :
    (a :: l).getLast? = l.getLast? := by
  cases l with
  | nil => contradiction
  | cons _ _ => rfl
lemma getLast?_ne_nil {α : Type*} {l : List α} {x : α} (h : l.getLast? = some x) :
    l ≠ [] := by
  intro h0; subst h0; cases h
lemma bitEncode_nat_eq (n : ℕ) : bitEncode n = encodeNat n := rfl
private lemma ofBitsLE_encodePosNum (p : PosNum) : ofBitsLE (encodePosNum p) = (p : ℕ) := by
  induction p with
  | one => rfl
  | bit0 q ih =>
    change 0 + 2 * ofBitsLE (encodePosNum q) = (q : ℕ) + (q : ℕ)
    omega
  | bit1 q ih =>
    change 1 + 2 * ofBitsLE (encodePosNum q) = (q : ℕ) + (q : ℕ) + 1
    omega
lemma ofBitsLE_encodeNat (n : ℕ) : ofBitsLE (encodeNat n) = n := by
  unfold encodeNat
  have hm : ((n : Num) : ℕ) = n := Num.to_of_nat n
  cases h : (n : Num) with
  | zero =>
    rw [h] at hm
    simpa [encodeNum, ofBitsLE] using hm
  | pos p =>
    rw [h] at hm
    simpa [encodeNum, ofBitsLE_encodePosNum] using hm
private lemma encodePosNum_getLast (p : PosNum) : (encodePosNum p).getLast? = some true := by
  induction p with
  | one => rfl
  | bit0 q ih =>
    rw [encodePosNum, getLast?_cons_nonempty _ (encodePosNum_nonempty q)]
    exact ih
  | bit1 q ih =>
    rw [encodePosNum, getLast?_cons_nonempty _ (encodePosNum_nonempty q)]
    exact ih
lemma encodeNat_canonical (n : ℕ) :
    encodeNat n = [] ∨ (encodeNat n).getLast? = some true := by
  unfold encodeNat
  cases (n : Num) with
  | zero => exact Or.inl rfl
  | pos p => exact Or.inr (encodePosNum_getLast p)
private lemma ofBitsLE_pos_of_getLast_true {bs : List Bool} (h : bs.getLast? = some true) :
    0 < ofBitsLE bs := by
  induction bs with
  | nil => cases h
  | cons b bs ih =>
    cases bs with
    | nil =>
      cases b
      · cases h
      · simp [ofBitsLE]
    | cons c cs =>
      have h1 := ih h
      rw [ofBitsLE]
      omega
private lemma tail_canonical {b : Bool} {bs : List Bool}
    (h : (b :: bs).getLast? = some true) : bs = [] ∨ bs.getLast? = some true := by
  cases bs with
  | nil => exact Or.inl rfl
  | cons c cs => exact Or.inr h
private lemma ofBitsLE_inj_canonical {xs ys : List Bool}
    (hx : xs = [] ∨ xs.getLast? = some true)
    (hy : ys = [] ∨ ys.getLast? = some true)
    (heq : ofBitsLE xs = ofBitsLE ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    rcases hy with rfl | hyl
    · rfl
    · exfalso
      have hpos := ofBitsLE_pos_of_getLast_true hyl
      change 0 = ofBitsLE ys at heq
      omega
  | cons a xs ih =>
    have hxl : (a :: xs).getLast? = some true := hx.resolve_left (List.cons_ne_nil _ _)
    rcases hy with rfl | hyl
    · exfalso
      have hpos := ofBitsLE_pos_of_getLast_true hxl
      change ofBitsLE (a :: xs) = 0 at heq
      omega
    · cases ys with
      | nil => cases hyl
      | cons b ys =>
        rw [ofBitsLE, ofBitsLE] at heq
        have hab : a = b := by cases a <;> cases b <;> simp at heq ⊢ <;> omega
        have hrest : ofBitsLE xs = ofBitsLE ys := by cases a <;> cases b <;> simp at heq <;> omega
        rw [hab, ih (tail_canonical hxl) (tail_canonical hyl) hrest]
private lemma encodeNat_eq_of_ofBitsLE {n : ℕ} {bs : List Bool}
    (hbs : bs = [] ∨ bs.getLast? = some true) (hval : ofBitsLE bs = n) :
    encodeNat n = bs :=
  ofBitsLE_inj_canonical (encodeNat_canonical n) hbs (by rw [ofBitsLE_encodeNat, hval])
private lemma encodeNat_ne_nil_of_pos {n : ℕ} (hn : n ≠ 0) : encodeNat n ≠ [] := by
  intro h
  have h0 := ofBitsLE_encodeNat n
  rw [h, ofBitsLE] at h0
  exact hn h0.symm
lemma ofBitsLE_lt_two_pow (bs : List Bool) : ofBitsLE bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [ofBitsLE]
  | cons b bs ih =>
    have hb : b.toNat ≤ 1 := by cases b <;> decide
    simp only [ofBitsLE, List.length_cons, Nat.pow_succ]
    omega
lemma two_pow_pred_le_of_getLast_true {bs : List Bool} (h : bs.getLast? = some true) :
    2 ^ (bs.length - 1) ≤ ofBitsLE bs := by
  induction bs with
  | nil => cases h
  | cons b bs ih =>
    cases bs with
    | nil =>
      cases b
      · cases h
      · simp [ofBitsLE]
    | cons c cs =>
      have h1 := ih h
      simp only [List.length_cons, Nat.add_sub_cancel, ofBitsLE] at h1 ⊢
      rw [Nat.pow_succ]
      omega
lemma encodeNat_length_le_of_lt_two_pow (n m : ℕ) (h : n < 2 ^ m) :
    (encodeNat n).length ≤ m := by
  rcases encodeNat_canonical n with h0 | hlast
  · rw [h0]; simp
  · have h1 := two_pow_pred_le_of_getLast_true hlast
    rw [ofBitsLE_encodeNat] at h1
    have hne : (encodeNat n).length ≠ 0 :=
      List.length_pos_iff.mpr (getLast?_ne_nil hlast) |> Nat.ne_of_gt
    have hlt : (encodeNat n).length - 1 < m :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt h1 h)
    omega
private def addBits : Bool → List Bool → List Bool → List Bool
  | false, [], [] => []
  | true, [], [] => [true]
  | c, x :: xs, [] => xor x c :: addBits (x && c) xs []
  | c, [], y :: ys => xor y c :: addBits (y && c) [] ys
  | c, x :: xs, y :: ys =>
    xor (xor x y) c :: addBits ((x && y) || (x && c) || (y && c)) xs ys
private lemma ofBitsLE_addBits (c : Bool) (xs ys : List Bool) :
    ofBitsLE (addBits c xs ys) = c.toNat + ofBitsLE xs + ofBitsLE ys := by
  induction xs generalizing c ys with
  | nil =>
    induction ys generalizing c with
    | nil => cases c <;> simp [addBits, ofBitsLE]
    | cons y ys ihy =>
      simp only [addBits, ofBitsLE, ihy]
      cases c <;> cases y <;> (simp; try omega)
  | cons x xs ihx =>
    cases ys with
    | nil =>
      simp only [addBits, ofBitsLE, ihx]
      cases c <;> cases x <;> (simp; try omega)
    | cons y ys =>
      simp only [addBits, ofBitsLE, ihx]
      cases c <;> cases x <;> cases y <;> (simp; try omega)
private lemma addBits_getLast_true (c : Bool) (xs ys : List Bool)
    (hne : c = true ∨ xs ≠ [] ∨ ys ≠ [])
    (hx : xs = [] ∨ xs.getLast? = some true)
    (hy : ys = [] ∨ ys.getLast? = some true) :
    (addBits c xs ys).getLast? = some true := by
  induction xs generalizing c ys with
  | nil =>
    induction ys generalizing c with
    | nil =>
      rcases hne with rfl | h | h
      · simp [addBits]
      · contradiction
      · contradiction
    | cons y ys ihy =>
      have hyl : (y :: ys).getLast? = some true := hy.resolve_left (List.cons_ne_nil _ _)
      cases ys with
      | nil =>
        have hy_true : y = true := by cases y; cases hyl; rfl
        subst hy_true
        cases c <;> simp [addBits]
      | cons y2 ys2 =>
        have hrec := ihy (y && c) (Or.inr (Or.inr (List.cons_ne_nil _ _))) (Or.inr hyl)
        rw [addBits, getLast?_cons_nonempty _ (getLast?_ne_nil hrec)]
        exact hrec
  | cons x xs ihx =>
    have hxl : (x :: xs).getLast? = some true := hx.resolve_left (List.cons_ne_nil _ _)
    cases ys with
    | nil =>
      cases xs with
      | nil =>
        have hx_true : x = true := by cases x; cases hxl; rfl
        subst hx_true
        cases c <;> simp [addBits]
      | cons x2 xs2 =>
        have hrec := ihx (x && c) [] (Or.inr (Or.inl (List.cons_ne_nil _ _)))
          (Or.inr hxl) (Or.inl rfl)
        rw [addBits, getLast?_cons_nonempty _ (getLast?_ne_nil hrec)]
        exact hrec
    | cons y ys =>
      have hyl : (y :: ys).getLast? = some true := hy.resolve_left (List.cons_ne_nil _ _)
      cases xs with
      | nil =>
        cases ys with
        | nil =>
          have hx_true : x = true := by cases x; cases hxl; rfl
          have hy_true : y = true := by cases y; cases hyl; rfl
          subst hx_true; subst hy_true
          cases c <;> simp [addBits]
        | cons y2 ys2 =>
          have hrec := ihx ((x && y) || (x && c) || (y && c)) (y2 :: ys2)
            (Or.inr (Or.inr (List.cons_ne_nil _ _))) (Or.inl rfl) (Or.inr hyl)
          rw [addBits, getLast?_cons_nonempty _ (getLast?_ne_nil hrec)]
          exact hrec
      | cons x2 xs2 =>
        have hrec := ihx ((x && y) || (x && c) || (y && c)) ys
          (Or.inr (Or.inl (List.cons_ne_nil _ _))) (Or.inr hxl) (tail_canonical hyl)
        rw [addBits, getLast?_cons_nonempty _ (getLast?_ne_nil hrec)]
        exact hrec
private lemma encodeNat_add (a b : ℕ) :
    encodeNat (a + b) = addBits false (encodeNat a) (encodeNat b) := by
  by_cases hab : a = 0 ∧ b = 0
  · rcases hab with ⟨rfl, rfl⟩; simp [show encodeNat 0 = [] from rfl, addBits]
  · have hne : false = true ∨ encodeNat a ≠ [] ∨ encodeNat b ≠ [] := by
      rcases eq_or_ne a 0 with rfl | ha
      · have hb : b ≠ 0 := fun hb => hab ⟨rfl, hb⟩
        exact Or.inr (Or.inr (encodeNat_ne_nil_of_pos hb))
      · exact Or.inr (Or.inl (encodeNat_ne_nil_of_pos ha))
    apply encodeNat_eq_of_ofBitsLE
    · exact Or.inr (addBits_getLast_true false _ _ hne
        (encodeNat_canonical a) (encodeNat_canonical b))
    · rw [ofBitsLE_addBits, Bool.toNat_false, zero_add, ofBitsLE_encodeNat, ofBitsLE_encodeNat]
private abbrev addNatTM : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 4
  main := 0
  σ := Option Bool × Option Bool × Bool
  initialState := (none, none, false)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop 0 (fun v o => (o, v.2.1, v.2.2))
        (.branch (fun v => v.1.getD false)
          (.pop 0 (fun v o => (o, v.2.1, v.2.2))
            (.push 1 (fun v => v.1.getD false)
              (.load (fun _ => (none, none, false)) (.goto (fun _ => 0)))))
          (.load (fun _ => (none, none, false)) (.goto (fun _ => 1))))
    | 1 =>
      .pop 1 (fun v o => (o, v.2.1, v.2.2))
        (.branch (fun v => v.1.isSome)
          (.push 2 (fun v => v.1.getD false)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => 1))))
          (.goto (fun _ => 2)))
    | 2 =>
      .pop 2 (fun v ox => (ox, v.2.1, v.2.2))
        (.pop 0 (fun v oy => (v.1, oy, v.2.2))
          (.branch (fun v => v.1.isSome || v.2.1.isSome)
            (.push 1 (fun v => xor (xor (v.1.getD false) (v.2.1.getD false)) v.2.2)
              (.load (fun v =>
                let x := v.1.getD false
                let y := v.2.1.getD false
                let c := v.2.2
                (none, none, (x && y) || (x && c) || (y && c)))
                (.goto (fun _ => 2))))
            (.branch (fun v => v.2.2)
              (.push 1 (fun _ => true)
                (.load (fun _ => (none, none, false)) (.goto (fun _ => 3))))
              (.load (fun _ => (none, none, false)) (.goto (fun _ => 3))))))
    | 3 =>
      .pop 1 (fun v o => (o, v.2.1, v.2.2))
        (.branch (fun v => v.1.isSome)
          (.push 0 (fun v => v.1.getD false)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => 3))))
          .halt)
private abbrev mkAddCfg (l : Option (Fin 4)) (c : Bool) (s0 s1 s2 : List Bool) : addNatTM.Cfg :=
  ⟨l, (none, none, c), fun i => if i = 0 then s0 else if i = 1 then s1 else s2⟩
private lemma add_p0 (xs rest acc : List Bool) :
    (flip bind addNatTM.step)^[xs.length + 1]
      (some (mkAddCfg (some 0) false (delimit xs ++ rest) acc [])) =
      some (mkAddCfg (some 1) false rest (xs.reverse ++ acc) []) := by
  apply reverseScan addNatTM.step (fun xs acc => mkAddCfg (some 0) false (delimit xs ++ rest) acc []) (fun acc => mkAddCfg (some 1) false rest acc [])
  all_goals intros; refine stackAgreement ?_ ?_ ?_ <;> try rfl
  all_goals intro i; fin_cases i <;> rfl
private lemma add_p1 (zs s0 acc : List Bool) :
    (flip bind addNatTM.step)^[zs.length + 1] (some (mkAddCfg (some 1) false s0 zs acc)) =
      some (mkAddCfg (some 2) false s0 [] (zs.reverse ++ acc)) := by
  apply reverseScan addNatTM.step (fun zs acc => mkAddCfg (some 1) false s0 zs acc) (fun acc => mkAddCfg (some 2) false s0 [] acc)
  all_goals intros; refine stackAgreement ?_ ?_ ?_ <;> try rfl
  all_goals intro i; fin_cases i <;> rfl
private lemma add_p2 (c : Bool) (xs ys acc : List Bool) :
    (flip bind addNatTM.step)^[max xs.length ys.length + 1]
      (some (mkAddCfg (some 2) c ys acc xs)) =
      some (mkAddCfg (some 3) false [] ((addBits c xs ys).reverse ++ acc) []) := by
  induction xs generalizing c ys acc with
  | nil =>
    induction ys generalizing c acc with
    | nil =>
      rw [List.length_nil, max_self, zero_add, Function.iterate_one, flip_bind_some]
      cases c <;>
        (change TM2.step addNatTM.m ⟨some 2, _, _⟩ = some ⟨some 3, _, _⟩
         simp [addNatTM, addBits, TM2.step, TM2.stepAux]
         funext i; fin_cases i <;> simp)
    | cons y ys ihy =>
      have hstep : addNatTM.step (mkAddCfg (some 2) c (y :: ys) acc []) =
          some (mkAddCfg (some 2) (y && c) ys (xor y c :: acc) []) := by
        change TM2.step addNatTM.m ⟨some 2, _, _⟩ = some ⟨some 2, _, _⟩
        simp [addNatTM, TM2.step, TM2.stepAux]
        funext i; fin_cases i <;> simp
      rw [List.length_nil, List.length_cons, Nat.zero_max, Function.iterate_succ_apply,
        flip_bind_some, hstep]
      have hrec := ihy (y && c) (xor y c :: acc)
      rw [List.length_nil, Nat.zero_max] at hrec
      rw [hrec, addBits, List.reverse_cons, List.append_assoc, List.singleton_append]
  | cons x xs ihx =>
    cases ys with
    | nil =>
      have hstep : addNatTM.step (mkAddCfg (some 2) c [] acc (x :: xs)) =
          some (mkAddCfg (some 2) (x && c) [] (xor x c :: acc) xs) := by
        change TM2.step addNatTM.m ⟨some 2, _, _⟩ = some ⟨some 2, _, _⟩
        simp [addNatTM, TM2.step, TM2.stepAux]
        funext i; fin_cases i <;> simp
      rw [List.length_cons, List.length_nil, Nat.max_zero, Function.iterate_succ_apply,
        flip_bind_some, hstep]
      have hrec := ihx (x && c) [] (xor x c :: acc)
      rw [List.length_nil, Nat.max_zero] at hrec
      rw [hrec, addBits, List.reverse_cons, List.append_assoc, List.singleton_append]
    | cons y ys =>
      have hstep : addNatTM.step (mkAddCfg (some 2) c (y :: ys) acc (x :: xs)) =
          some (mkAddCfg (some 2) ((x && y) || (x && c) || (y && c)) ys
            (xor (xor x y) c :: acc) xs) := by
        change TM2.step addNatTM.m ⟨some 2, _, _⟩ = some ⟨some 2, _, _⟩
        simp [addNatTM, TM2.step, TM2.stepAux]
        funext i; fin_cases i <;> simp
      rw [List.length_cons, List.length_cons, Nat.succ_max_succ, Function.iterate_succ_apply,
        flip_bind_some, hstep, ihx, addBits, List.reverse_cons, List.append_assoc,
        List.singleton_append]
private lemma add_p3 (zs acc : List Bool) :
    (flip bind addNatTM.step)^[zs.length + 1] (some (mkAddCfg (some 3) false acc zs [])) =
      some (mkAddCfg none false (zs.reverse ++ acc) [] []) := by
  apply reverseScan addNatTM.step (fun zs acc => mkAddCfg (some 3) false acc zs []) (fun acc => mkAddCfg none false acc [] [])
  all_goals intros; refine stackAgreement ?_ ?_ ?_ <;> try rfl
  all_goals intro i; fin_cases i <;> rfl
private lemma addBits_length_le (c : Bool) (xs ys : List Bool) :
    (addBits c xs ys).length ≤ max xs.length ys.length + 1 := by
  induction xs generalizing c ys with
  | nil =>
    induction ys generalizing c with
    | nil => cases c <;> simp [addBits]
    | cons y ys ihy =>
      have h1 := ihy (y && c)
      simp only [addBits, List.length_nil, List.length_cons, Nat.zero_max] at h1 ⊢
      omega
  | cons x xs ihx =>
    cases ys with
    | nil =>
      have h1 := ihx (x && c) []
      simp only [addBits, List.length_cons, List.length_nil, Nat.max_zero] at h1 ⊢
      omega
    | cons y ys =>
      have h1 := ihx ((x && y) || (x && c) || (y && c)) ys
      simp only [addBits, List.length_cons, Nat.succ_max_succ]
      omega
theorem isPolyTime_addNat : IsPolyTime (fun p : ℕ × ℕ => p.1 + p.2) := by
  refine ⟨{
    tm := addNatTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 4 * Polynomial.X + Polynomial.C 5
    outputsFun := fun ⟨a, b⟩ => ?_
  }⟩
  let A := encodeNat a
  let B := encodeNat b
  let S := addBits false A B
  change TM2OutputsInTime addNatTM (List.map (Equiv.refl Bool).invFun (delimit A ++ B))
    (some (List.map (Equiv.refl Bool).invFun (encodeNat (a + b))))
    ((Polynomial.C 4 * Polynomial.X + Polynomial.C 5).eval (delimit A ++ B).length)
  rw [encodeNat_add]
  simp only [Equiv.refl, List.map_id]
  have hinit : initList addNatTM (delimit A ++ B) = mkAddCfg (some 0) false (delimit A ++ B) [] [] := by
    dsimp [initList, mkAddCfg, addNatTM]; congr 1; funext i; fin_cases i <;> rfl
  have hhalt : mkAddCfg none false S [] [] = haltList addNatTM S := by
    dsimp [haltList, mkAddCfg, addNatTM]; congr 1; funext i; fin_cases i <;> rfl
  have hp0 := add_p0 A B []
  rw [List.append_nil, ← hinit] at hp0
  have hp1 := add_p1 A.reverse B []
  rw [List.reverse_reverse, List.append_nil] at hp1
  have hp2 := add_p2 false A B []
  rw [List.append_nil] at hp2
  have hp3 := add_p3 S.reverse []
  rw [List.reverse_reverse, List.append_nil, hhalt] at hp3
  let e01 := EvalsTo.trans addNatTM.step _ _ _
    ⟨A.length + 1, hp0⟩ ⟨A.reverse.length + 1, hp1⟩
  let e23 := EvalsTo.trans addNatTM.step _ _ _
    ⟨max A.length B.length + 1, hp2⟩ ⟨S.reverse.length + 1, hp3⟩
  let eAll := EvalsTo.trans addNatTM.step _ _ _ e01 e23
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, e01, e23, EvalsTo.trans]
  have hSlen : S.length ≤ max A.length B.length + 1 := addBits_length_le false A B
  simp only [List.length_reverse, List.length_append, length_delimit, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega
private abbrev bitsMSBTM : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 1
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m _ :=
    .pop 0 (fun _ o => o)
      (.branch (fun v => v.isSome)
        (.push 1 (fun _ => false)
          (.push 1 (fun v => v.getD false)
            (.push 1 (fun _ => true)
              (.load (fun _ => none) (.goto (fun _ => ()))))))
        .halt)
private abbrev mkMSB (l : Option Unit) (s0 s1 : List Bool) : bitsMSBTM.Cfg :=
  ⟨l, none, fun i => if i = 0 then s0 else s1⟩
private lemma msb_eval (xs : List Bool) (acc : List Bool) :
    (flip bind bitsMSBTM.step)^[xs.length + 1] (some (mkMSB (some ()) xs acc)) =
      some (mkMSB none [] (bitEncode xs.reverse ++ acc)) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    refine stackAgreement ?_ ?_ ?_ <;> try rfl
    intro i; fin_cases i <;> rfl
  | cons b xs ih =>
    have hstep : bitsMSBTM.step (mkMSB (some ()) (b :: xs) acc) =
        some (mkMSB (some ()) xs ([true, b, false] ++ acc)) := by
      refine stackAgreement ?_ ?_ ?_ <;> try rfl
      intro i; fin_cases i <;> rfl
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, bitEncode_append, List.append_assoc, bitEncode_singleton]
    rfl
private theorem readBitsP {α : Type} [BitstringEncoding α] : IsPolyTime (fun x : α => (bitEncode x).reverse) := by
  refine ⟨{
    tm := bitsMSBTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 1
    outputsFun := fun n => ?_
  }⟩
  let X := bitEncode n
  change TM2OutputsInTime bitsMSBTM (List.map (Equiv.refl Bool).invFun X)
    (some (List.map (Equiv.refl Bool).invFun (bitEncode X.reverse)))
    ((Polynomial.X + Polynomial.C 1).eval X.length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList bitsMSBTM X = mkMSB (some ()) X [] := rfl
  have hhalt : mkMSB none [] (bitEncode X.reverse) = haltList bitsMSBTM (bitEncode X.reverse) := by
    dsimp [haltList, mkMSB, bitsMSBTM]; congr 1; funext i; fin_cases i <;> rfl
  have hp := msb_eval X []
  rw [List.append_nil, hhalt] at hp
  refine ⟨⟨X.length + 1, by rw [hinit]; exact hp⟩, ?_⟩
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  omega
theorem isPolyTime_bitsMSB : IsPolyTime (fun n : ℕ => (encodeNat n).reverse) := readBitsP
private def ofBitsMSB (bs : List Bool) : ℕ :=
  bs.foldl (fun q bit => 2 * q + bit.toNat) 0
private lemma foldl_horner_mul (a : ℕ) (bs : List Bool) (q : ℕ) :
    bs.foldl (fun acc bit => (acc + acc) + (if bit then a else 0)) (a * q) =
      a * bs.foldl (fun r bit => 2 * r + bit.toNat) q := by
  induction bs generalizing q with
  | nil => rfl
  | cons bit bs ih =>
    simp only [List.foldl_cons]
    have hstep : (a * q + a * q) + (if bit then a else 0) = a * (2 * q + bit.toNat) := by
      cases bit <;> simp <;> ring
    rw [hstep, ih]
private lemma ofBitsMSB_reverse (bs : List Bool) : ofBitsMSB bs.reverse = ofBitsLE bs := by
  unfold ofBitsMSB
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, ofBitsLE]
    omega
private lemma ofBitsMSB_lt_two_pow (bs : List Bool) : ofBitsMSB bs < 2 ^ bs.length := by
  unfold ofBitsMSB
  have hgen : ∀ (xs : List Bool) (q : ℕ), q < 2 ^ 0 →
      xs.foldl (fun r bit => 2 * r + bit.toNat) q < 2 ^ xs.length := by
    intro xs
    have haux : ∀ (ys : List Bool) (k q : ℕ), q < 2 ^ k →
        ys.foldl (fun r bit => 2 * r + bit.toNat) q < 2 ^ (k + ys.length) := by
      intro ys
      induction ys with
      | nil => intro k q hq; simpa using hq
      | cons b ys ih =>
        intro k q hq
        simp only [List.foldl_cons, List.length_cons]
        have hb : b.toNat ≤ 1 := by cases b <;> decide
        have hq' : 2 * q + b.toNat < 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
        have hrec := ih (k + 1) (2 * q + b.toNat) hq'
        have heq : k + 1 + ys.length = k + (ys.length + 1) := by omega
        rwa [heq] at hrec
    intro q hq
    simpa using haux xs 0 q hq
  exact hgen bs 0 (by decide)
theorem isPolyTime_mulNat : IsPolyTime (fun p : ℕ × ℕ => p.1 * p.2) := by
  have hAcc2 : IsPolyTime (fun q : (ℕ × ℕ) × Bool => q.1.2 + q.1.2) :=
    combineP (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
        (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
      isPolyTime_addNat
  have hAddA : IsPolyTime (fun q : (ℕ × ℕ) × Bool => if q.2 then q.1.1 else 0) :=
    isPolyTime_ite isPolyTime_snd
      (isPolyTime_comp isPolyTime_fst isPolyTime_fst)
      (isPolyTime_const 0)
  have hStep : IsPolyTime
      (fun q : (ℕ × ℕ) × Bool => (q.1.2 + q.1.2) + (if q.2 then q.1.1 else 0)) :=
    combineP hAcc2 hAddA isPolyTime_addNat
  have hFold : IsPolyTime (fun p : ℕ × List Bool =>
      p.2.foldl (fun acc bit => (acc + acc) + (if bit then p.1 else 0)) 0) := by
    refine isPolyTime_foldlCtx (isPolyTime_const 0) hStep Polynomial.X ?_
    intro a done rem
    let N := (bitEncode (a, done ++ rem)).length
    have hval : done.foldl (fun acc bit => (acc + acc) + (if bit then a else 0)) 0 =
        a * ofBitsMSB done := by
      simpa [ofBitsMSB] using foldl_horner_mul a done 0
    rw [hval, bitEncode_nat_eq]
    apply encodeNat_length_le_of_lt_two_pow
    simp only [Polynomial.eval_X]
    have ha : a < 2 ^ (encodeNat a).length := by
      have h1 := ofBitsLE_lt_two_pow (encodeNat a)
      rwa [ofBitsLE_encodeNat] at h1
    have hd : ofBitsMSB done < 2 ^ done.length := ofBitsMSB_lt_two_pow done
    have hmul : a * ofBitsMSB done < 2 ^ ((encodeNat a).length + done.length) := by
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul'' ha hd
    have hlen : (encodeNat a).length + done.length ≤ N := by
      have h1 := list_length_le_bitEncode_length (done ++ rem)
      rw [List.length_append] at h1
      simp only [N, bitEncode_pair, bitEncode_nat_eq, List.length_append, length_delimit]
      omega
    exact lt_of_lt_of_le hmul (Nat.pow_le_pow_right (by decide : 0 < 2) hlen)
  have hMSB2 := isPolyTime_comp (isPolyTime_snd (α := ℕ) (β := ℕ)) isPolyTime_bitsMSB
  have hPrep : IsPolyTime (fun p : ℕ × ℕ => (p.1, (encodeNat p.2).reverse)) :=
    isPolyTime_pair isPolyTime_fst hMSB2
  have hComp := isPolyTime_comp hPrep hFold
  have heq : (fun p : ℕ × ℕ =>
      ((encodeNat p.2).reverse).foldl (fun acc bit => (acc + acc) + (if bit then p.1 else 0)) 0) =
      (fun p : ℕ × ℕ => p.1 * p.2) := by
    funext ⟨a, b⟩
    have h1 := foldl_horner_mul a (encodeNat b).reverse 0
    rw [Nat.mul_zero] at h1
    rw [h1, show (encodeNat b).reverse.foldl (fun r bit => 2 * r + bit.toNat) 0 =
      ofBitsMSB (encodeNat b).reverse from rfl, ofBitsMSB_reverse, ofBitsLE_encodeNat]
  exact heq ▸ hComp
private def leBits : Bool → List Bool → List Bool → Bool
  | res, [], [] => res
  | res, x :: xs, [] => leBits (if x == false then res else false) xs []
  | res, [], y :: ys => leBits (if false == y then res else y) [] ys
  | res, x :: xs, y :: ys => leBits (if x == y then res else y) xs ys
private lemma leBits_spec (xs ys : List Bool) :
    leBits true xs ys = decide (ofBitsLE xs ≤ ofBitsLE ys) ∧
      leBits false xs ys = decide (ofBitsLE xs < ofBitsLE ys) := by
  induction xs generalizing ys with
  | nil =>
    induction ys with
    | nil => simp [leBits,ofBitsLE]
    | cons y ys ih =>
      cases y <;> simp only [leBits,Bool.false_beq,Bool.not_false,Bool.not_true,
        Bool.false_eq_true,↓reduceIte,ih.1,ih.2,ofBitsLE,Bool.toNat_false,Bool.toNat_true] <;>
        constructor <;> apply decide_eq_decide.mpr <;> omega
  | cons x xs ih =>
    cases ys with
    | nil =>
      cases x <;> simp [leBits, (ih []).1, (ih []).2, ofBitsLE]
    | cons y ys =>
      cases x <;> cases y <;> simp [leBits, (ih ys).1, (ih ys).2, ofBitsLE] <;> omega
private abbrev leNatTM : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 3
  main := 0
  σ := Option Bool × Option Bool × Bool
  initialState := (none, none, true)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop 0 (fun v o => (o, v.2.1, v.2.2))
        (.branch (fun v => v.1.getD false)
          (.pop 0 (fun v o => (o, v.2.1, v.2.2))
            (.push 1 (fun v => v.1.getD false)
              (.load (fun _ => (none, none, true)) (.goto (fun _ => 0)))))
          (.load (fun _ => (none, none, true)) (.goto (fun _ => 1))))
    | 1 =>
      .pop 1 (fun v o => (o, v.2.1, v.2.2))
        (.branch (fun v => v.1.isSome)
          (.push 2 (fun v => v.1.getD false)
            (.load (fun _ => (none, none, true)) (.goto (fun _ => 1))))
          (.goto (fun _ => 2)))
    | 2 =>
      .pop 2 (fun v ox => (ox, v.2.1, v.2.2))
        (.pop 0 (fun v oy => (v.1, oy, v.2.2))
          (.branch (fun v => v.1.isSome || v.2.1.isSome)
            (.load (fun v =>
              let x := v.1.getD false
              let y := v.2.1.getD false
              (none, none, if x == y then v.2.2 else y))
              (.goto (fun _ => 2)))
            (.push 0 (fun v => v.2.2)
              (.load (fun _ => (none, none, true)) .halt))))
private abbrev mkLeCfg (l : Option (Fin 3)) (res : Bool) (s0 s1 s2 : List Bool) : leNatTM.Cfg :=
  ⟨l, (none, none, res), fun i => if i = 0 then s0 else if i = 1 then s1 else s2⟩
private lemma le_p0 (xs rest acc : List Bool) :
    (flip bind leNatTM.step)^[xs.length + 1]
      (some (mkLeCfg (some 0) true (delimit xs ++ rest) acc [])) =
      some (mkLeCfg (some 1) true rest (xs.reverse ++ acc) []) := by
  apply reverseScan leNatTM.step (fun xs acc => mkLeCfg (some 0) true (delimit xs ++ rest) acc []) (fun acc => mkLeCfg (some 1) true rest acc [])
  all_goals intros; refine stackAgreement ?_ ?_ ?_ <;> try rfl
  all_goals intro i; fin_cases i <;> rfl
private lemma le_p1 (zs s0 acc : List Bool) :
    (flip bind leNatTM.step)^[zs.length + 1] (some (mkLeCfg (some 1) true s0 zs acc)) =
      some (mkLeCfg (some 2) true s0 [] (zs.reverse ++ acc)) := by
  apply reverseScan leNatTM.step (fun zs acc => mkLeCfg (some 1) true s0 zs acc) (fun acc => mkLeCfg (some 2) true s0 [] acc)
  all_goals intros; refine stackAgreement ?_ ?_ ?_ <;> try rfl
  all_goals intro i; fin_cases i <;> rfl
private lemma le_p2 (res : Bool) (xs ys : List Bool) :
    (flip bind leNatTM.step)^[max xs.length ys.length + 1]
      (some (mkLeCfg (some 2) res ys [] xs)) =
      some (mkLeCfg none true [leBits res xs ys] [] []) := by
  induction xs generalizing res ys with
  | nil =>
    induction ys generalizing res with
    | nil =>
      rw [List.length_nil, max_self, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step leNatTM.m ⟨some 2, _, _⟩ = some ⟨none, _, _⟩
      simp [leNatTM, leBits, TM2.step, TM2.stepAux]
      funext i; fin_cases i <;> simp
    | cons y ys ihy =>
      have hstep : leNatTM.step (mkLeCfg (some 2) res (y :: ys) [] []) =
          some (mkLeCfg (some 2) (if false == y then res else y) ys [] []) := by
        change TM2.step leNatTM.m ⟨some 2, _, _⟩ = some ⟨some 2, _, _⟩
        simp [leNatTM, TM2.step, TM2.stepAux]
        funext i; fin_cases i <;> simp
      rw [List.length_nil, List.length_cons, Nat.zero_max, Function.iterate_succ_apply,
        flip_bind_some, hstep]
      have hrec := ihy (if false == y then res else y)
      rw [List.length_nil, Nat.zero_max] at hrec
      rw [hrec, leBits]
  | cons x xs ihx =>
    cases ys with
    | nil =>
      have hstep : leNatTM.step (mkLeCfg (some 2) res [] [] (x :: xs)) =
          some (mkLeCfg (some 2) (if x == false then res else false) [] [] xs) := by
        change TM2.step leNatTM.m ⟨some 2, _, _⟩ = some ⟨some 2, _, _⟩
        simp [leNatTM, TM2.step, TM2.stepAux]
        funext i; fin_cases i <;> simp
      rw [List.length_cons, List.length_nil, Nat.max_zero, Function.iterate_succ_apply,
        flip_bind_some, hstep]
      have hrec := ihx (if x == false then res else false) []
      rw [List.length_nil, Nat.max_zero] at hrec
      rw [hrec, leBits]
    | cons y ys =>
      have hstep : leNatTM.step (mkLeCfg (some 2) res (y :: ys) [] (x :: xs)) =
          some (mkLeCfg (some 2) (if x == y then res else y) ys [] xs) := by
        change TM2.step leNatTM.m ⟨some 2, _, _⟩ = some ⟨some 2, _, _⟩
        simp [leNatTM, TM2.step, TM2.stepAux]
        funext i; fin_cases i <;> simp
      rw [List.length_cons, List.length_cons, Nat.succ_max_succ, Function.iterate_succ_apply,
        flip_bind_some, hstep, ihx, leBits]
theorem isPolyTime_leNat : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 ≤ p.2)) := by
  refine ⟨{
    tm := leNatTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 3 * Polynomial.X + Polynomial.C 3
    outputsFun := fun ⟨a, b⟩ => ?_
  }⟩
  let A := encodeNat a
  let B := encodeNat b
  change TM2OutputsInTime leNatTM (List.map (Equiv.refl Bool).invFun (delimit A ++ B))
    (some (List.map (Equiv.refl Bool).invFun [decide (a ≤ b)]))
    ((Polynomial.C 3 * Polynomial.X + Polynomial.C 3).eval (delimit A ++ B).length)
  simp only [Equiv.refl, List.map_id]
  have hspec : leBits true A B = decide (a ≤ b) := by
    rw [(leBits_spec A B).1, ofBitsLE_encodeNat, ofBitsLE_encodeNat]
  rw [← hspec]
  have hinit : initList leNatTM (delimit A ++ B) = mkLeCfg (some 0) true (delimit A ++ B) [] [] := by
    dsimp [initList, mkLeCfg, leNatTM]; congr 1; funext i; fin_cases i <;> rfl
  have hhalt : mkLeCfg none true [leBits true A B] [] [] = haltList leNatTM [leBits true A B] := by
    dsimp [haltList, mkLeCfg, leNatTM]; congr 1; funext i; fin_cases i <;> rfl
  have hp0 := le_p0 A B []
  rw [List.append_nil, ← hinit] at hp0
  have hp1 := le_p1 A.reverse B []
  rw [List.reverse_reverse, List.append_nil] at hp1
  have hp2 := le_p2 true A B
  rw [hhalt] at hp2
  let e01 := EvalsTo.trans leNatTM.step _ _ _ ⟨A.length + 1, hp0⟩ ⟨A.reverse.length + 1, hp1⟩
  let eAll := EvalsTo.trans leNatTM.step _ _ _ e01 ⟨max A.length B.length + 1, hp2⟩
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, e01, EvalsTo.trans]
  simp only [List.length_reverse, List.length_append, length_delimit, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega
private lemma sumWordBound (xs : List ℕ) : xs.sum < 2^(bitEncode xs).length := by
  induction xs with
  | nil => simp [bitEncode_nil]
  | cons a xs ih =>
    have digit := ofBitsLE_lt_two_pow (encodeNat a)
    rw [ofBitsLE_encodeNat] at digit
    let n := (bitEncode a).length
    let m := (bitEncode xs).length
    have hn : 2^n ≤ 2^(2*n+m) := Nat.pow_le_pow_right (by decide) (by omega)
    have hm : 2^m ≤ 2^(2*n+m) := Nat.pow_le_pow_right (by decide) (by omega)
    change a < 2^n at digit
    change xs.sum < 2^m at ih
    rw [List.sum_cons,bitEncode_cons,List.length_append,length_delimit]
    change a + xs.sum < 2 ^ (2*n+1+m)
    rw [show 2*n+1+m = (2*n+m)+1 by omega, pow_succ]
    omega

theorem isPolyTime_listSum : IsPolyTime (fun xs : List ℕ => xs.sum) := by
  have step := combineP (isPolyTime_comp (isPolyTime_fst (α:=Bool × ℕ) (β:=ℕ)) isPolyTime_snd) isPolyTime_snd
    isPolyTime_addNat
  have fold := isPolyTime_foldlCtx (isPolyTime_const (α:=Bool) (0:ℕ)) step Polynomial.X (by
    intro a used rest
    change (encodeNat (used.foldl (·+·) 0)).length ≤ _
    rw [← List.sum_eq_foldl]
    apply (encodeNat_length_le_of_lt_two_pow _ _ (sumWordBound used)).trans
    simp [bitEncode_pair,bitEncode_append]
    omega)
  simpa only [← List.sum_eq_foldl,id_eq] using
    combineP (isPolyTime_const false) (isPolyTime_id (α:=List ℕ)) fold
theorem isPolyTime_listLength {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun xs : List α => xs.length) := by
  have h1 : IsPolyTime (fun xs : List α => (xs.map (fun _ => (1 : ℕ))).sum) :=
    isPolyTime_comp (isPolyTime_map (isPolyTime_const (1 : ℕ))) isPolyTime_listSum
  have heq : (fun xs : List α => (xs.map (fun _ => (1 : ℕ))).sum) = List.length := by
    funext xs
    induction xs with
    | nil => rfl
    | cons _ xs ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
  exact heq ▸ h1
end PolyTimeLib
namespace PolyTimeRatLib
open Computability Turing StateTransition BitstringEncoding ComplexityTheory BigOperators
open PolyTimeLib
theorem isPolyTime_mapCtx {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {f : α → List β} {g : α × β → γ}
    (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => (f x).map fun b => g (x, b)) :=
  isPolyTime_comp (f:=fun x => (x,f x)) (isPolyTime_pair isPolyTime_id hf) (PolyTimeLib.mapWithContext hg)

theorem isPolyTime_flatMapCtx {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {f : α → List β} {h : α × β → List γ}
    (hf : IsPolyTime f) (hh : IsPolyTime h) :
    IsPolyTime (fun x => (f x).flatMap fun b => h (x, b)) :=
  isPolyTime_comp (f:=fun x => (x,f x)) (isPolyTime_pair isPolyTime_id hf) (PolyTimeLib.collectWithContext hh)

theorem isPolyTime_and : IsPolyTime (fun p : Bool × Bool => p.1 && p.2) := by
  have h1 : IsPolyTime (fun p : Bool × Bool => if p.1 then p.2 else false) :=
    isPolyTime_ite isPolyTime_fst isPolyTime_snd (isPolyTime_const false)
  have heq : (fun p : Bool × Bool => if p.1 then p.2 else false) = (fun p : Bool × Bool => p.1 && p.2) := by
    funext ⟨a, b⟩; cases a <;> rfl
  exact heq ▸ h1
theorem isPolyTime_eqNat : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 = p.2)) := by
  have h1 : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 ≤ p.2) && decide (p.2 ≤ p.1)) :=
    combineP isPolyTime_leNat
        (combineP isPolyTime_snd isPolyTime_fst isPolyTime_leNat)
      isPolyTime_and
  have heq : (fun p : ℕ × ℕ => decide (p.1 ≤ p.2) && decide (p.2 ≤ p.1)) =
      (fun p : ℕ × ℕ => decide (p.1 = p.2)) := by
    funext ⟨a, b⟩
    by_cases hab : a = b
    · subst hab; simp
    · simp only [hab, decide_false]
      by_cases hle : a ≤ b
      · have hgt : ¬ (b ≤ a) := fun hba => hab (Nat.le_antisymm hle hba)
        simp [hle, hgt]
      · simp [hle]
  exact heq ▸ h1
private lemma bitEncode_range_len (k N : ℕ) (hk : k ≤ N) :
    (bitEncode (List.range k)).length ≤ k * (2 * N + 1) := by
  induction k with
  | zero => simp [bitEncode_nil]
  | succ k ih =>
    rw [List.range_succ, bitEncode_append, List.length_append, bitEncode_singleton, length_delimit,
      Nat.succ_mul]
    have h1 := ih (by omega)
    have hlt : k < 2 ^ N := lt_trans hk (Nat.lt_two_pow_self (n := N))
    have hlen : (bitEncode k).length ≤ N := by
      rw [bitEncode_nat_eq]; exact encodeNat_length_le_of_lt_two_pow k N hlt
    nlinarith
theorem isPolyTime_listIndices {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun xs : List α => List.range xs.length) := by
  let addIndex (acc : List ℕ) (_ : α) := acc ++ [acc.length]
  have indices (xs : List α) (k : ℕ) :
      xs.foldl addIndex (List.range k) = List.range (k + xs.length) := by
    induction xs generalizing k with
    | nil => simp
    | cons a xs ih =>
      simp only [List.foldl_cons, addIndex, List.length_range, ← List.range_succ,
        ih, List.length_cons]
      congr 1
      omega
  have acc := isPolyTime_comp (isPolyTime_fst (α:=Bool × List ℕ) (β:=α)) isPolyTime_snd
  have step := combineP acc
    (isPolyTime_comp (isPolyTime_comp acc isPolyTime_listLength) isPolyTime_singleton) isPolyTime_append
  have fold := isPolyTime_foldlCtx (isPolyTime_const (α:=Bool) ([] : List ℕ)) step
    (Polynomial.X * (2 * Polynomial.X + 1)) (by
      intro a done rem
      change (bitEncode (done.foldl addIndex (List.range 0))).length ≤ _
      rw [indices,zero_add]
      let N := (bitEncode (a,done ++ rem)).length
      have len := list_length_le_bitEncode_length (done ++ rem)
      have bound : done.length ≤ N := by
        simp only [N,bitEncode_pair,List.length_append] at *
        omega
      exact (bitEncode_range_len _ _ bound).trans (by
        simpa only [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_ofNat,Polynomial.eval_X,Polynomial.eval_one] using Nat.mul_le_mul_right (2*N+1) bound))
  have run := combineP (isPolyTime_const false) (isPolyTime_id (α:=List α)) fold
  change IsPolyTime (fun xs : List α => xs.foldl addIndex (List.range 0)) at run
  simpa only [indices,zero_add] using run
private lemma foldl_getD_spec {α : Type*} (i : ℕ) (xs : List α) (k : ℕ) (cur : α) :
    (xs.foldl (fun (st : ℕ × α) (x : α) =>
      (st.1 + 1, if decide (st.1 = i) then x else st.2)) (k, cur)).2 =
      if k ≤ i ∧ i < k + xs.length then xs[i - k]?.getD cur else cur := by
  induction xs generalizing k cur with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih]
    by_cases hki : k = i
    · subst hki
      simp only [decide_true, ↓reduceIte]
      have hnot : ¬ (k + 1 ≤ k ∧ k < k + 1 + xs.length) := by omega
      have hyes : k ≤ k ∧ k < k + (xs.length + 1) := by omega
      rw [if_neg hnot, if_pos hyes]
      simp
    · simp only [hki, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hle : k + 1 ≤ i ∧ i < k + 1 + xs.length
      · have hle' : k ≤ i ∧ i < k + (xs.length + 1) := by omega
        rw [if_pos hle, if_pos hle']
        have hsub : i - k = (i - (k + 1)) + 1 := by omega
        rw [hsub]
        rfl
      · have hnot' : ¬ (k ≤ i ∧ i < k + (xs.length + 1)) := by omega
        rw [if_neg hle, if_neg hnot']
private lemma foldl_getD_inv {α : Type*} (i : ℕ) (xs : List α) (k : ℕ) (cur : α) :
    let res := xs.foldl (fun (st : ℕ × α) (x : α) =>
      (st.1 + 1, if decide (st.1 = i) then x else st.2)) (k, cur)
    res.1 = k + xs.length ∧ (res.2 = cur ∨ res.2 ∈ xs) := by
  induction xs generalizing k cur with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.length_cons]
    have h1 := ih (k + 1) (if decide (k = i) then x else cur)
    refine ⟨by omega, ?_⟩
    rcases h1.2 with heq | hmem
    · rw [heq]
      by_cases h : k = i
      · simp [h]
      · simp [h]
    · exact Or.inr (List.mem_cons_of_mem _ hmem)
theorem isPolyTime_listGetD {α : Type} [BitstringEncoding α] (d : α) :
    IsPolyTime (fun p : List α × ℕ => p.1[p.2]?.getD d) := by
  have hCond : IsPolyTime (fun q : (ℕ × (ℕ × α)) × α => decide (q.1.2.1 = q.1.1)) :=
    combineP (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst)
        (isPolyTime_comp isPolyTime_fst isPolyTime_fst)
      isPolyTime_eqNat
  have hK : IsPolyTime (fun q : (ℕ × (ℕ × α)) × α => q.1.2.1 + 1) :=
    isPolyTime_comp
      (f := fun q : (ℕ × (ℕ × α)) × α => (q.1.2.1, (1 : ℕ)))
      (g := fun p : ℕ × ℕ => p.1 + p.2)
      (isPolyTime_pair
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst)
        (isPolyTime_const (1 : ℕ)))
      isPolyTime_addNat
  have hCur : IsPolyTime (fun q : (ℕ × (ℕ × α)) × α =>
      if decide (q.1.2.1 = q.1.1) then q.2 else q.1.2.2) :=
    isPolyTime_ite hCond isPolyTime_snd
      (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd)
  have hStep := isPolyTime_pair hK hCur
  let D : ℕ := (bitEncode d).length
  let B : Polynomial ℕ := Polynomial.C 3 * Polynomial.X + Polynomial.C (D + 1)
  have hFold : IsPolyTime (fun p : ℕ × List α =>
      p.2.foldl (fun (st : ℕ × α) (x : α) =>
        (st.1 + 1, if decide (st.1 = p.1) then x else st.2)) ((0 : ℕ), d)) := by
    refine isPolyTime_foldlCtx (isPolyTime_const ((0 : ℕ), d)) hStep B ?_
    intro i done rem
    let N := (bitEncode (i, done ++ rem)).length
    have hfold_eq : done.foldl (fun b g => (b.1 + 1, if decide (b.1 = i) then g else b.2)) ((0 : ℕ), d) =
        done.foldl (fun (st : ℕ × α) (x : α) =>
          (st.1 + 1, if decide (st.1 = i) then x else st.2)) ((0 : ℕ), d) := rfl
    rw [hfold_eq]
    obtain ⟨hk, hmem⟩ := foldl_getD_inv i done 0 d
    rw [zero_add] at hk
    have hdone_len : done.length ≤ N := by
      have h1 := list_length_le_bitEncode_length (done ++ rem)
      rw [List.length_append] at h1
      have h2 : (bitEncode (done ++ rem)).length ≤ N := by
        simp only [N, bitEncode_pair, List.length_append]; omega
      omega
    have hk_len : (encodeNat done.length).length ≤ N :=
      encodeNat_length_le_of_lt_two_pow done.length N (lt_of_le_of_lt hdone_len Nat.lt_two_pow_self)
    have hcur_len : (bitEncode (done.foldl (fun (st : ℕ × α) (x : α) =>
        (st.1 + 1, if decide (st.1 = i) then x else st.2)) (0, d)).2).length ≤ D + N := by
      rcases hmem with heq | hmem
      · rw [heq]; omega
      · have h1 := elem_bitEncode_le_list_bitEncode (List.mem_append_left rem hmem)
        have h2 : (bitEncode (done ++ rem)).length ≤ N := by
          simp only [N, bitEncode_pair, List.length_append]; omega
        omega
    rw [bitEncode_pair, List.length_append, length_delimit, bitEncode_nat_eq, hk]
    simp only [B, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  have hPrep : IsPolyTime (fun p : List α × ℕ => (p.2, p.1)) :=
    isPolyTime_pair isPolyTime_snd isPolyTime_fst
  have hComp := isPolyTime_comp (isPolyTime_comp hPrep hFold) isPolyTime_snd
  have heq : (fun p : List α × ℕ =>
      (p.1.foldl (fun (st : ℕ × α) (x : α) =>
        (st.1 + 1, if decide (st.1 = p.2) then x else st.2)) ((0 : ℕ), d)).2) =
      (fun p : List α × ℕ => p.1[p.2]?.getD d) := by
    funext ⟨xs, i⟩
    rw [foldl_getD_spec]
    by_cases hi : i < xs.length
    · simp [hi]
    · simp [hi]
  exact heq ▸ hComp
end PolyTimeRatLib

end
end OMA.CqaPKH3.PT

/-! ## Part 1B: Bridge to `OMA.S_cqa_primary_key_dichotomy` (`InP`, `PolyReduces`) -/

namespace OMA.CqaPKH3.PolyBridge

open Computability Turing StateTransition OMA.CqaPKH3.PT
open OMA.CqaPKH3.PT.BitstringEncoding
open OMA.CqaPKH3.PT.ComplexityTheory
open OMA.CqaPKH3.PT.PolyTimeLib
open OMA.CqaPKH3.PT.PolyTimeRatLib

private structure RawBits where
  val : List Bool

private instance : BitstringEncoding RawBits where
  encode x := x.val
  decode l := some ⟨l⟩
  decode_encode _ := rfl

lemma bitEncode_bool_len (b : Bool) : (bitEncode b).length = 1 := rfl

lemma bitEncode_listBool_len (l : List Bool) :
    (bitEncode l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons b t ih =>
    rw [bitEncode_cons, List.length_append, length_delimit, bitEncode_bool_len, ih, List.length_cons]
    omega

private abbrev rawToListBoolTM : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 2
  main := 0
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push 1 (fun v => v.getD false)
            (.load (fun _ => none) (.goto (fun _ => 0))))
          (.goto (fun _ => 1)))
    | 1 =>
      .pop 1 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push 0 (fun _ => false)
            (.push 0 (fun v => v.getD false)
              (.push 0 (fun _ => true)
                (.load (fun _ => none) (.goto (fun _ => 1))))))
          .halt)

private abbrev mkRawCfg (l : Option (Fin 2)) (s0 s1 : List Bool) : rawToListBoolTM.Cfg :=
  ⟨l, none, fun i => if i = 0 then s0 else s1⟩

private lemma rawToListBool_phase0 (xs acc : List Bool) :
    (flip bind rawToListBoolTM.step)^[xs.length + 1] (some (mkRawCfg (some 0) xs acc)) =
      some (mkRawCfg (some 1) [] (xs.reverse ++ acc)) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one]
    change some _ = some _
    congr 1
    change TM2.Cfg.mk (some 1) none _ = TM2.Cfg.mk (some 1) none _
    congr 1; funext i; fin_cases i <;> rfl
  | cons b xs ih =>
    have hstep : rawToListBoolTM.step (mkRawCfg (some 0) (b :: xs) acc) =
        some (mkRawCfg (some 0) xs (b :: acc)) := by
      change some _ = some _
      congr 1
      change TM2.Cfg.mk (some 0) none _ = TM2.Cfg.mk (some 0) none _
      congr 1; funext i; fin_cases i <;> rfl
    rw [List.length_cons, Function.iterate_succ_apply]
    change (flip bind rawToListBoolTM.step)^[xs.length + 1] (rawToListBoolTM.step (mkRawCfg (some 0) (b :: xs) acc)) = _
    rw [hstep, ih (b :: acc)]
    simp [List.reverse_cons, List.append_assoc]

private lemma rawToListBool_phase1 (zs acc : List Bool) :
    (flip bind rawToListBoolTM.step)^[zs.length + 1] (some (mkRawCfg (some 1) acc zs)) =
      some (mkRawCfg none (bitEncode zs.reverse ++ acc) []) := by
  induction zs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one]
    change rawToListBoolTM.step (mkRawCfg (some 1) acc []) = some (mkRawCfg none (bitEncode ([] : List Bool) ++ acc) [])
    simp only [bitEncode_nil, List.nil_append]
    change some _ = some _
    congr 1
    change TM2.Cfg.mk none none _ = TM2.Cfg.mk none none _
    congr 1; funext i; fin_cases i <;> rfl
  | cons b zs ih =>
    have hstep : rawToListBoolTM.step (mkRawCfg (some 1) acc (b :: zs)) =
        some (mkRawCfg (some 1) (true :: b :: false :: acc) zs) := by
      change some _ = some _
      congr 1
      change TM2.Cfg.mk (some 1) none _ = TM2.Cfg.mk (some 1) none _
      congr 1; funext i; fin_cases i <;> rfl
    rw [List.length_cons, Function.iterate_succ_apply]
    change (flip bind rawToListBoolTM.step)^[zs.length + 1] (rawToListBoolTM.step (mkRawCfg (some 1) acc (b :: zs))) = _
    rw [hstep, ih (true :: b :: false :: acc)]
    have hbe : bitEncode (b :: zs).reverse ++ acc = bitEncode zs.reverse ++ (true :: b :: false :: acc) := by
      rw [List.reverse_cons, bitEncode_append, List.append_assoc]
      rfl
    rw [hbe]

private theorem isPolyTime_rawToListBool : IsPolyTime (fun x : RawBits => x.val) := by
  refine ⟨{
    tm := rawToListBoolTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 2 * Polynomial.X + Polynomial.C 2
    outputsFun := fun x => ?_
  }⟩
  let s : List Bool := x.val
  change TM2OutputsInTime rawToListBoolTM (List.map (Equiv.refl Bool).invFun s)
    (some (List.map (Equiv.refl Bool).invFun (bitEncode s)))
    ((Polynomial.C 2 * Polynomial.X + Polynomial.C 2).eval s.length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList rawToListBoolTM s = mkRawCfg (some 0) s [] := rfl
  have hhalt : mkRawCfg none (bitEncode s) [] = haltList rawToListBoolTM (bitEncode s) := rfl
  have hp0 := rawToListBool_phase0 s []
  rw [List.append_nil] at hp0
  have hp1 := rawToListBool_phase1 s.reverse []
  rw [List.reverse_reverse, List.append_nil, hhalt] at hp1
  let e0 : EvalsTo rawToListBoolTM.step (initList rawToListBoolTM s) (some (mkRawCfg (some 1) [] s.reverse)) :=
    ⟨s.length + 1, by rw [hinit]; exact hp0⟩
  let e1 : EvalsTo rawToListBoolTM.step (mkRawCfg (some 1) [] s.reverse) (some (haltList rawToListBoolTM (bitEncode s))) :=
    ⟨s.reverse.length + 1, hp1⟩
  refine ⟨EvalsTo.trans rawToListBoolTM.step _ _ _ e0 e1, ?_⟩
  dsimp only [e0, e1, EvalsTo.trans]
  rw [List.length_reverse]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega

private abbrev listBoolToRawTM : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 2
  main := 0
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.pop 0 (fun _ o => o)
            (.push 1 (fun v => v.getD false)
              (.pop 0 (fun _ _ => none)
                (.goto (fun _ => 0)))))
          (.goto (fun _ => 1)))
    | 1 =>
      .pop 1 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push 0 (fun v => v.getD false)
            (.load (fun _ => none) (.goto (fun _ => 1))))
          .halt)

private abbrev mkRaw2Cfg (l : Option (Fin 2)) (s0 s1 : List Bool) : listBoolToRawTM.Cfg :=
  ⟨l, none, fun i => if i = 0 then s0 else s1⟩

private lemma listBoolToRaw_phase0 (xs acc : List Bool) :
    (flip bind listBoolToRawTM.step)^[xs.length + 1] (some (mkRaw2Cfg (some 0) (bitEncode xs) acc)) =
      some (mkRaw2Cfg (some 1) [] (xs.reverse ++ acc)) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, bitEncode_nil]
    change some _ = some _
    congr 1
    change TM2.Cfg.mk (some 1) none _ = TM2.Cfg.mk (some 1) none _
    congr 1; funext i; fin_cases i <;> rfl
  | cons b xs ih =>
    have hbe : bitEncode (b :: xs) = true :: b :: false :: bitEncode xs := by
      rw [bitEncode_cons]; rfl
    have hstep : listBoolToRawTM.step (mkRaw2Cfg (some 0) (true :: b :: false :: bitEncode xs) acc) =
        some (mkRaw2Cfg (some 0) (bitEncode xs) (b :: acc)) := by
      change some _ = some _
      congr 1
      change TM2.Cfg.mk (some 0) none _ = TM2.Cfg.mk (some 0) none _
      congr 1; funext i; fin_cases i <;> rfl
    rw [hbe, List.length_cons, Function.iterate_succ_apply]
    change (flip bind listBoolToRawTM.step)^[xs.length + 1]
      (listBoolToRawTM.step (mkRaw2Cfg (some 0) (true :: b :: false :: bitEncode xs) acc)) = _
    rw [hstep, ih (b :: acc)]
    simp [List.reverse_cons, List.append_assoc]

private lemma listBoolToRaw_phase1 (zs acc : List Bool) :
    (flip bind listBoolToRawTM.step)^[zs.length + 1] (some (mkRaw2Cfg (some 1) acc zs)) =
      some (mkRaw2Cfg none (zs.reverse ++ acc) []) := by
  induction zs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one]
    change some _ = some _
    congr 1
    change TM2.Cfg.mk none none _ = TM2.Cfg.mk none none _
    congr 1; funext i; fin_cases i <;> rfl
  | cons b zs ih =>
    have hstep : listBoolToRawTM.step (mkRaw2Cfg (some 1) acc (b :: zs)) =
        some (mkRaw2Cfg (some 1) (b :: acc) zs) := by
      change some _ = some _
      congr 1
      change TM2.Cfg.mk (some 1) none _ = TM2.Cfg.mk (some 1) none _
      congr 1; funext i; fin_cases i <;> rfl
    rw [List.length_cons, Function.iterate_succ_apply]
    change (flip bind listBoolToRawTM.step)^[zs.length + 1]
      (listBoolToRawTM.step (mkRaw2Cfg (some 1) acc (b :: zs))) = _
    rw [hstep, ih (b :: acc)]
    simp [List.reverse_cons, List.append_assoc]

private theorem isPolyTime_listBoolToRaw : IsPolyTime (fun l : List Bool => RawBits.mk l) := by
  refine ⟨{
    tm := listBoolToRawTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 2 * Polynomial.X + Polynomial.C 2
    outputsFun := fun s => ?_
  }⟩
  change TM2OutputsInTime listBoolToRawTM (List.map (Equiv.refl Bool).invFun (bitEncode s))
    (some (List.map (Equiv.refl Bool).invFun s))
    ((Polynomial.C 2 * Polynomial.X + Polynomial.C 2).eval (bitEncode s).length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList listBoolToRawTM (bitEncode s) = mkRaw2Cfg (some 0) (bitEncode s) [] := rfl
  have hhalt : mkRaw2Cfg none s [] = haltList listBoolToRawTM s := rfl
  have hp0 := listBoolToRaw_phase0 s []
  rw [List.append_nil] at hp0
  have hp1 := listBoolToRaw_phase1 s.reverse []
  rw [List.reverse_reverse, List.append_nil, hhalt] at hp1
  let e0 : EvalsTo listBoolToRawTM.step (initList listBoolToRawTM (bitEncode s))
      (some (mkRaw2Cfg (some 1) [] s.reverse)) :=
    ⟨s.length + 1, by rw [hinit]; exact hp0⟩
  let e1 : EvalsTo listBoolToRawTM.step (mkRaw2Cfg (some 1) [] s.reverse)
      (some (haltList listBoolToRawTM s)) :=
    ⟨s.reverse.length + 1, hp1⟩
  refine ⟨EvalsTo.trans listBoolToRawTM.step _ _ _ e0 e1, ?_⟩
  dsimp only [e0, e1, EvalsTo.trans]
  rw [List.length_reverse, bitEncode_listBool_len]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega

theorem tm2List_of_isPolyTime {f : List Bool → List Bool} (hf : IsPolyTime f) :
    Nonempty (TM2ComputableInPolyTime (encodingList Bool).encode (encodingList Bool).encode f) := by
  have hcomp : IsPolyTime (fun x : RawBits => RawBits.mk (f x.val)) :=
    isPolyTime_comp (isPolyTime_comp isPolyTime_rawToListBool hf) isPolyTime_listBoolToRaw
  rcases hcomp with ⟨M⟩
  exact ⟨{
    tm := M.tm
    inputAlphabet := M.inputAlphabet
    outputAlphabet := M.outputAlphabet
    time := M.time
    outputsFun := fun s => M.outputsFun ⟨s⟩
  }⟩

end OMA.CqaPKH3.PolyBridge

namespace OMA.CqaPKH3
open Computability PT PT.BitstringEncoding PT.PolyTimeLib PT.PolyTimeRatLib PT.ComplexityTheory
lemma ofBitsLE_natBits (m : ℕ) : ofBitsLE (Nat.bits m) = m := by
  induction m using Nat.binaryRec with
  | zero => simp [ofBitsLE]
  | bit b m ih =>
    by_cases hbm : b = false ∧ m = 0
    · rcases hbm with ⟨rfl, rfl⟩; simp [ofBitsLE]
    · rw [Nat.bits_append_bit m b (fun hm => by cases b; exact absurd ⟨rfl, hm⟩ hbm; rfl)]
      simp only [ofBitsLE, ih]
      cases b
      · simp [Nat.bit]
      · simp [Nat.bit]; omega

lemma natBits_canonical (m : ℕ) : Nat.bits m = [] ∨ (Nat.bits m).getLast? = some true := by
  induction m using Nat.binaryRec with
  | zero => left; simp
  | bit b m ih =>
    by_cases hbm : b = false ∧ m = 0
    · rcases hbm with ⟨rfl, rfl⟩; left; simp
    · rw [Nat.bits_append_bit m b (fun hm => by cases b; exact absurd ⟨rfl, hm⟩ hbm; rfl)]
      rcases ih with hm0 | hmlast
      · have hm : m = 0 := by
          have := ofBitsLE_natBits m
          rw [hm0, ofBitsLE] at this
          exact this.symm
        have hb : b = true := by
          cases b with
          | false => exact absurd ⟨rfl, hm⟩ hbm
          | true => rfl
        right; simp [hm0, hb]
      · right
        cases hnb : Nat.bits m with
        | nil => rw [hnb] at hmlast; cases hmlast
        | cons x xs =>
          rw [hnb] at hmlast
          exact hmlast

lemma natBits_eq_encodeNat (m : ℕ) : Nat.bits m = encodeNat m :=
  ofBitsLE_inj_canonical (natBits_canonical m) (encodeNat_canonical m)
    (by rw [ofBitsLE_natBits, ofBitsLE_encodeNat])
end OMA.CqaPKH3

/-! ## Functional dependencies and attacks. J omits the source rule, V uses every rule. Hit includes the trivial walk. The chord argument shortens cycles by induction on the return path. -/

namespace OMA.CqaPKH3
open OMA.S_cqa_primary_key_dichotomy OMA.R_cqa_primary_key_dichotomy_R1 Query
open scoped Classical
noncomputable section

structure Qry (n : ℕ) where
  key : Fin n → Finset ℕ
  q : List (Term n)
  nd : (q.map Prod.fst).Nodup

namespace Qry
variable {n : ℕ} (g : Qry n)
abbrev Atom := ↥g.q.toFinset

def X (a : g.Atom) : Set ℕ := {x | x ∈ a.val.2}
def K (a : g.Atom) : Set ℕ := {x | ∃ i ∈ g.key a.val.1, a.val.2[i]? = some x}
def row (m : ℕ → ℕ) (a : g.Atom) : Term n := (a.val.1,a.val.2.map m)
lemma symInj {a b : g.Atom} (e : a.val.1 = b.val.1) : a = b :=
  Subtype.ext ((List.nodup_map_iff_inj_on (List.Nodup.of_map _ g.nd)).mp g.nd
    _ (List.mem_toFinset.mp a.property) _ (List.mem_toFinset.mp b.property) e)
lemma rowEq {a : g.Atom} {m l : ℕ → ℕ} :
    g.row m a = g.row l a ↔ Set.EqOn m l (g.X a) := by
  simp only [row, Prod.mk.injEq, true_and, List.map_inj_left]
  exact ⟨fun h x hx => h x hx, fun h x hx => h hx⟩
lemma keyEq {a : g.Atom} {m l : ℕ → ℕ} :
    KeyEqual g.key (g.row m a) (g.row l a) ↔ Set.EqOn m l (g.K a) := by
  constructor
  · rintro h x ⟨i,hi,hx⟩
    simpa only [row, List.getElem?_map,hx,Option.map_some,Option.some.injEq] using h.2 i hi
  · refine fun h => ⟨rfl,fun i hi => ?_⟩
    simp only [row,List.getElem?_map]
    cases e : a.val.2[i]? with
    | none => rfl
    | some x => exact congrArg some (h (show x ∈ g.K a from ⟨i,hi,e⟩))
lemma kx (a : g.Atom) : g.K a ⊆ g.X a := by
  rintro x ⟨i,_,h⟩
  exact List.mem_of_getElem? h

def Closed (R : g.Atom → Prop) (W : Set ℕ) : Prop :=
  ∀ a, R a → g.K a ⊆ W → g.X a ⊆ W
def cl (R : g.Atom → Prop) (U : Set ℕ) : Set ℕ :=
  {x | ∀ W, U ⊆ W → g.Closed R W → x ∈ W}
lemma seed (R U) : U ⊆ g.cl R U := fun _ h _ sub _ => sub h
lemma shut (R U) : g.Closed R (g.cl R U) :=
  fun a r k _ h W s c => c a r (fun _ i => k i W s c) h
def J (a : g.Atom) := g.cl (· ≠ a) (g.K a)
def V (a : g.Atom) := g.cl (fun _ => True) (g.K a)
lemma kj (a : g.Atom) : g.K a ⊆ g.J a := g.seed _ _
lemma jv (a : g.Atom) : g.J a ⊆ g.V a :=
  fun _ h W s c => h W s (fun b _ => c b trivial)
lemma xv (a : g.Atom) : g.X a ⊆ g.V a := g.shut _ _ a trivial (g.seed _ _)
lemma vsub {a b : g.Atom} (h : g.K b ⊆ g.V a) : g.V b ⊆ g.V a :=
  fun _ hx => hx _ h (g.shut _ _)

def Adj (a b c : g.Atom) : Prop := ∃ x, x ∈ g.X b ∧ x ∈ g.X c ∧ x ∉ g.J a
def Hit (a b : g.Atom) := Relation.ReflTransGen (g.Adj a) a b
lemma here (a : g.Atom) : g.Hit a a := .refl
lemma hop {a b c : g.Atom} (h : g.Hit a b) (e : g.Adj a b c) : g.Hit a c :=
  Relation.ReflTransGen.tail h e
lemma ends {a b : g.Atom} (h : g.Hit a b) (d : b ≠ a) : ¬ g.X b ⊆ g.J a := by
  cases h with
  | refl => exact (d rfl).elim
  | tail _ e => obtain ⟨_,_,h,t⟩ := e; exact fun s => t (s h)
lemma starts {a b : g.Atom} (h : g.Hit a b) (d : b ≠ a) : ¬ g.X a ⊆ g.J a := by
  rcases Relation.ReflTransGen.cases_head h with e | ⟨_,⟨_,ha,_,u⟩,_⟩
  · exact (d e.symm).elim
  exact fun s => u (s ha)

lemma chord {a b c : g.Atom} (ab : g.Hit a b) (bc : g.Hit b c)
    (ba : ¬g.Hit b a) : g.Hit a c := by
  have ne : b ≠ a := fun e => ba (e ▸ g.here a)
  let W : Set ℕ := {x | x ∈ g.J a ∧ (x ∉ g.J b → ∀ i, x ∈ g.X i → ¬g.Hit b i)}
  have sub : g.J a ⊆ W := by
    refine fun _ h => h W ?_ ?_
    · intro x hx
      refine ⟨g.kj a hx,fun u i hi r => ba (g.hop r ⟨x,hi,g.kx a hx,u⟩)⟩
    intro i di ki x hx
    have s : g.K i ⊆ g.J a := fun _ hk => (ki hk).1
    have t := g.shut _ _ i di s
    refine ⟨t hx,fun u j hj r => ?_⟩
    have ib : i ≠ b := by
      rintro rfl
      exact g.ends ab ne t
    apply u
    refine g.shut _ _ i ib ?_ hx
    intro y hy
    by_contra v
    exact (ki hy).2 v i (g.kx i hy) (g.hop r ⟨x,hj,hx,u⟩)
  unfold Hit at bc
  induction bc with
  | refl => exact ab
  | @tail i j p e ih =>
    obtain ⟨x,hx,hy,u⟩ := e
    exact g.hop ih ⟨x,hx,hy,fun h => (sub h).2 u i hx p⟩

def Hard : Prop := ∃ a b, g.Hit a b ∧ g.Hit b a ∧ ¬ g.K b ⊆ g.V a
inductive Path : ℕ → g.Atom → g.Atom → Prop
  | nil (a) : Path 0 a a
  | cons {k a b c} : g.Hit a b → Path k b c → Path (k+1) a c

lemma short (no : ¬g.Hard) {k : ℕ} {a b : g.Atom} (e : g.Hit a b)
    (r : g.Path k b a) : g.V a = g.V b := by
  induction k generalizing a b with
  | zero => cases r; rfl
  | succ k ih =>
    have pair (i j) (x : g.Hit i j) (y : g.Hit j i) : g.V i = g.V j :=
      Set.Subset.antisymm
        (g.vsub (by by_contra h; exact no ⟨j,i,y,x,h⟩))
        (g.vsub (by by_contra h; exact no ⟨i,j,x,y,h⟩))
    by_cases ba : g.Hit b a
    · exact pair _ _ e ba
    cases r with
    | @cons _ _ c _ bc p =>
      have ac := ih (g.chord e bc ba) p
      by_cases cb : g.Hit c b
      · exact ac.trans (pair _ _ cb bc)
      cases p with
      | nil => exact (ba bc).elim
      | cons cd tail => exact ih e (.cons (g.chord bc cd cb) tail)

def Reach (a b : g.Atom) := ∃ k, g.Path k a b
lemma rr (a : g.Atom) : g.Reach a a := ⟨0,.nil a⟩
lemma rt {a b c : g.Atom} (x : g.Reach a b) (y : g.Reach b c) : g.Reach a c := by
  obtain ⟨_,p⟩ := x
  induction p with
  | nil => exact y
  | cons e _ ih => obtain ⟨k,h⟩ := ih y; exact ⟨k+1,.cons e h⟩
lemma rh {a b : g.Atom} (e : g.Hit a b) : g.Reach a b := ⟨1,.cons e (.nil b)⟩
lemma tie (no : ¬g.Hard) {a b : g.Atom} (x : g.Reach a b) (y : g.Reach b a) :
    g.V a = g.V b := by
  obtain ⟨_,p⟩ := x
  induction p with
  | nil => rfl
  | cons e p ih =>
    have back := g.rt y ⟨_,.cons e (.nil _)⟩
    obtain ⟨_,z⟩ := g.rt ⟨_,p⟩ y
    exact (g.short no e z).trans (ih back)

def Initial (P : Finset g.Atom) := ∀ a b, g.Reach a b → b ∈ P → a ∈ P
structure Next (P S : Finset g.Atom) : Prop where
  more : S.Nonempty
  out : ∀ a ∈ S, a ∉ P
  init : g.Initial (P ∪ S)
  tied : ∀ a ∈ S, ∀ b ∈ S, g.V a = g.V b

lemma nextSet (no : ¬g.Hard) (P : Finset g.Atom) (hp : g.Initial P)
    (ne : P ≠ Finset.univ) : ∃ S, g.Next P S := by
  let pred := fun b => Finset.univ.filter (fun a => g.Reach a b)
  have h (a b) : a ∈ pred b ↔ g.Reach a b := by simp [pred]
  have sub {a b} (r : g.Reach a b) : pred a ⊆ pred b :=
    fun i u => (h i b).mpr (g.rt ((h i a).mp u) r)
  have u : (Finset.univ \ P).Nonempty := by
    by_contra e
    exact ne (Finset.Subset.antisymm (Finset.subset_univ P)
      (fun i hi => by by_contra hh; exact e ⟨i,Finset.mem_sdiff.mpr ⟨hi,hh⟩⟩))
  obtain ⟨b,hb,m⟩ := Finset.exists_min_image _ (fun i => (pred i).card) u
  have t (i) (hi : i ∈ pred b \ P) : g.V i = g.V b := by
    obtain ⟨r,d⟩ := Finset.mem_sdiff.mp hi
    have a := (h _ _).mp r
    have e := Finset.eq_of_subset_of_card_le (sub a) (m i (Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ _,d⟩))
    exact g.tie no a ((h _ _).mp (e.symm ▸ (h _ _).mpr (g.rr b)))
  refine ⟨pred b \ P, ⟨⟨b,Finset.mem_sdiff.mpr ⟨(h _ _).mpr (g.rr b),
    (Finset.mem_sdiff.mp hb).2⟩⟩,fun _ a => (Finset.mem_sdiff.mp a).2,?_,
    fun _ a _ c => (t _ a).trans (t _ c).symm⟩⟩
  intro i j r v
  rcases Finset.mem_union.mp v with w|w
  · exact Finset.mem_union_left _ (hp _ _ r w)
  by_cases z : i ∈ P
  · exact Finset.mem_union_left _ z
  exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
    ⟨sub ((h _ _).mp (Finset.mem_sdiff.mp w).1) ((h _ _).mpr r),z⟩)
end Qry
end
end OMA.CqaPKH3

/-! ## Minimize the family of projections on P by inclusion. With that family fixed, minimize the number of projections on the next prefix. -/

namespace OMA.CqaPKH3
open OMA.S_cqa_primary_key_dichotomy OMA.R_cqa_primary_key_dichotomy_R1 Query
open scoped Classical
noncomputable section
namespace Qry
variable {n : ℕ} (g : Qry n)

def Match (r : (Finset (Term n))) (m : ℕ → ℕ) := ∀ i, g.row m i ∈ r
lemma sat (r : (Finset (Term n))) : Satisfies g.q r ↔ ∃ m, g.Match r m :=
  ⟨fun ⟨m,h⟩ => ⟨m,fun i => h _ (List.mem_toFinset.mp i.property)⟩,
   fun ⟨m,h⟩ => ⟨m,fun _ e => h ⟨_,List.mem_toFinset.mpr e⟩⟩⟩
def proj (P : Finset g.Atom) (m : ℕ → ℕ) := P.image (g.row m)
lemma hereP {P : Finset g.Atom} {i : g.Atom} (hi : i ∈ P) (m) : g.row m i ∈ g.proj P m :=
  Finset.mem_image_of_mem _ hi
lemma projEq {P : Finset g.Atom} {m l} :
    g.proj P m = g.proj P l ↔ ∀ i ∈ P, g.row m i = g.row l i := by
  refine ⟨fun h i hi => ?_, fun h => Finset.image_congr h⟩
  obtain ⟨j,_,e⟩ := Finset.mem_image.mp (show g.row m i ∈ g.proj P l from h ▸ g.hereP hi m)
  have d : j = i := g.symInj (show (g.row l j).1 = (g.row m i).1 from congrArg Prod.fst e)
  subst j
  exact e.symm
lemma inside {m r} (h : g.Match r m) (P) : g.proj P m ⊆ r := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  exact h i
lemma full (m) : (g.proj Finset.univ m).card ≤ g.q.length := by
  refine Finset.card_image_le.trans ?_
  simpa only [Finset.card_univ, Atom, Fintype.card_coe] using List.toFinset_card_le (l := g.q)
lemma allM (m) : g.Match (g.proj Finset.univ m) m := fun _ => g.hereP (Finset.mem_univ _) m
lemma propFD {D t : (Finset (Term n))} {m l R} (rep : IsRepair g.key D t) (b : g.Match t l)
    (a : ∀ i, R i → g.row m i ∈ t) : g.Closed R {x | m x = l x} :=
  fun i hi k => g.rowEq.mp (unique_key rep (a i hi) (b i) (g.keyEq.mpr k))

variable {P S : Finset g.Atom} {D r t : Finset (Term n)} {m l : ℕ → ℕ} {i : g.Atom}

lemma sameS (step : g.Next P S) (hi : i ∈ S) (rep : IsRepair g.key D r)
    (a : g.Match r m) (b : g.Match r l) (e : g.row m i = g.row l i) :
    g.proj S m = g.proj S l := by
  have sub : g.V i ⊆ {x | m x = l x} :=
    fun _ h => h _ (fun _ hx => g.rowEq.mp e (g.kx i hx)) (g.propFD rep b (fun j _ => a j))
  refine g.projEq.mpr fun j hj => g.rowEq.mpr fun _ hx => sub ?_
  rw [step.tied _ hi _ hj]
  exact g.xv _ hx

def family (P : Finset g.Atom) (r : (Finset (Term n))) : Finset (Finset (Term n)) :=
  r.powerset.filter (fun U => ∃ m, g.Match r m ∧ g.proj P m = U)
lemma member {U : (Finset (Term n))} : U ∈ g.family P r ↔ ∃ m, g.Match r m ∧ g.proj P m = U := by
  refine ⟨fun h => (Finset.mem_filter.mp h).2,?_⟩
  rintro ⟨m,h,rfl⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (g.inside h _),m,h,rfl⟩
lemma belong (P) (h : g.Match r m) : g.proj P m ∈ g.family P r :=
  g.member.mpr ⟨m,h,rfl⟩
def Minimal (D : (Finset (Term n))) (P : Finset g.Atom) (r : (Finset (Term n))) : Prop :=
  IsRepair g.key D r ∧ ∀ t, IsRepair g.key D t → g.family P t ⊆ g.family P r →
    g.family P r ⊆ g.family P t
def Best (D : (Finset (Term n))) (P S : Finset g.Atom) (r : (Finset (Term n))) : Prop :=
  g.Minimal D P r ∧ ∀ t, IsRepair g.key D t → g.family P t = g.family P r →
    (g.family (P ∪ S) r).card ≤ (g.family (P ∪ S) t).card

lemma refineMin (h : g.Minimal D P r) :
    ∃ t, g.Best D P S t ∧ g.family P t = g.family P r := by
  let Z := D.powerset.filter (fun t => IsRepair g.key D t ∧ g.family P t = g.family P r)
  have z : r ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr h.1.1,h.1,rfl⟩
  obtain ⟨t,ht,le⟩ := Finset.exists_min_image Z (fun t => (g.family (P ∪ S) t).card) ⟨r,z⟩
  obtain ⟨a,b⟩ := (Finset.mem_filter.mp ht).2
  refine ⟨t,⟨⟨a,?_⟩,fun u hu e => le u (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr hu.1,hu,e.trans b⟩)⟩,b⟩
  rw [b]
  exact h.2

lemma bestSub (h : g.Best D P S r) (rep : IsRepair g.key D t)
    (s : g.family P t ⊆ g.family P r)
    (le : (g.family (P ∪ S) t).card ≤ (g.family (P ∪ S) r).card) : g.Best D P S t := by
  have e := Finset.Subset.antisymm s (h.1.2 _ rep s)
  refine ⟨⟨rep,?_⟩,fun w hw f => le.trans (h.2 w hw (f.trans e))⟩
  rw [e]
  exact h.1.2

lemma bestMin (h : g.Best D P S r) : g.Minimal D (P ∪ S) r := by
  refine ⟨h.1.1,fun t ht sub => ?_⟩
  have sm : g.family P t ⊆ g.family P r := by
    intro u hu
    obtain ⟨m,a,rfl⟩ := g.member.mp hu
    obtain ⟨l,b,e⟩ := g.member.mp (sub (g.belong _ a))
    exact g.member.mpr ⟨l,b,g.projEq.mpr (fun i hi =>
      g.projEq.mp e _ (Finset.mem_union_left _ hi))⟩
  have le := h.2 t ht (Finset.Subset.antisymm sm (h.1.2 _ ht sm))
  exact (Finset.eq_of_subset_of_card_le sub le).symm.subset

lemma mix (hp : g.Initial P) (out : i ∉ P) (rep : IsRepair g.key D t)
    (a : ∀ j, j ≠ i → g.row m j ∈ t) (b : g.Match t l)
    (e : KeyEqual g.key (g.row m i) (g.row l i)) :
    ∃ u, g.Match t u ∧ g.proj P u = g.proj P m ∧ g.row u i = g.row l i := by
  have sub : g.J i ⊆ {x | m x = l x} :=
    fun _ h => h _ (g.keyEq.mp e) (g.propFD rep b a)
  let U := fun x => ∃ j, ¬g.Hit i j ∧ x ∈ g.X j
  let u := fun x => if U x then m x else l x
  have left (j) (h : ¬g.Hit i j) : g.row u j = g.row m j :=
    g.rowEq.mpr fun x hx => if_pos (show U x from ⟨j,h,hx⟩)
  have right (j) (h : g.Hit i j) : g.row u j = g.row l j := by
    refine g.rowEq.mpr fun x hx => ?_
    dsimp only [u]
    split
    · next q =>
        obtain ⟨k,v,w⟩ := q
        exact sub (show x ∈ g.J i by by_contra z; exact v (g.hop h ⟨x,hx,w,z⟩))
    · rfl
  refine ⟨u,?_,g.projEq.mpr (fun j hj => left j (fun x => out (hp _ _ (g.rh x) hj))),
    right i (g.here i)⟩
  intro j
  by_cases h : g.Hit i j
  · rw [right j h]; exact b _
  rw [left j h]
  exact a j (fun e => h (e ▸ g.here i))

lemma swapOne {b c : Term n} (rep : IsRepair g.key D r) (hb : b ∈ r)
    (hc : c ∈ D) (e : KeyEqual g.key b c) :
    ∃ t, IsRepair g.key D t ∧ c ∈ t ∧ (∀ x ∈ r, x ≠ b → x ∈ t) ∧
      ∀ x ∈ t, x ≠ c → x ∈ r := by
  let t := insert c (r.erase b)
  have keep : ∀ x ∈ r, x ≠ b → x ∈ t :=
    fun _ h n => Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨n,h⟩)
  have back : ∀ x ∈ t, x ≠ c → x ∈ r :=
    fun _ h n => Finset.mem_of_mem_erase ((Finset.mem_insert.mp h).resolve_left n)
  have insideC : c ∈ t := Finset.mem_insert_self ..
  refine ⟨t,repair_iff.mpr ⟨Finset.insert_subset hc ((Finset.erase_subset _ _).trans rep.1),
    ?_,?_⟩,insideC,keep,back⟩
  · intro u hu
    obtain ⟨v,hv,k⟩ := (rep.2 u hu).exists
    by_cases z : v = b
    · subst v; exact ⟨c,insideC,chain k e⟩
    exact ⟨v,keep _ hv z,k⟩
  · have uniq {x} (h : x ∈ r.erase b) (k : KeyEqual g.key x c) : False :=
      (Finset.mem_erase.mp h).1 (unique_key rep (Finset.mem_erase.mp h).2 hb (chain k (swap e)))
    intro x hx y hy k
    rcases Finset.mem_insert.mp hx with rfl|hx <;> rcases Finset.mem_insert.mp hy with h|hy
    · exact h.symm
    · exact (uniq hy (swap k)).elim
    · subst y; exact (uniq hx k).elim
    · exact unique_key rep (Finset.mem_of_mem_erase hx) (Finset.mem_of_mem_erase hy) k
end Qry
end
end OMA.CqaPKH3

/-! ## Exchange a fact in the current component. The injection back into the old family uses determinacy of that component from a single fact. -/

namespace OMA.CqaPKH3
open OMA.S_cqa_primary_key_dichotomy OMA.R_cqa_primary_key_dichotomy_R1 Query
open scoped Classical
noncomputable section
namespace Qry
variable {n : ℕ} (g : Qry n)
variable {P S : Finset g.Atom} {D r t : Finset (Term n)} {m l : ℕ → ℕ} {i : g.Atom}

lemma move (hp : g.Initial P) (step : g.Next P S) (hi : i ∈ S)
    (h : g.Best D P S r) (a : g.Match r m)
    {c : Term n} (hc : c ∈ D) (e : KeyEqual g.key (g.row m i) c) :
    ∃ t l, g.Best D P S t ∧ g.Match t l ∧ g.proj P l = g.proj P m ∧
      g.row l i = c ∧ ∀ x ∈ r, x ≠ g.row m i → x ∈ t := by
  have hr := h.1.1
  obtain ⟨t,ht,ct,keep,back⟩ := g.swapOne hr (a i) hc e
  have diff {v j} (z : g.row v j = c) : j = i :=
    g.symInj ((show (g.row v j).1 = c.1 from congrArg Prod.fst z).trans e.1.symm)
  have old {v} (p : g.Match t v) (w : g.row v i ≠ c) : g.Match r v :=
    fun j => back _ (p j) (fun z => w (diff z ▸ z))
  have isUsed : ∃ v, g.Match t v ∧ g.row v i = c := by
    by_contra no
    have s : g.family (P ∪ S) t ⊆ g.family (P ∪ S) r := by
      intro u hu
      obtain ⟨v,p,rfl⟩ := g.member.mp hu
      exact g.belong _ (old p (fun z => no ⟨v,p,z⟩))
    obtain ⟨v,p,f⟩ := g.member.mp ((g.bestMin h).2 t ht s (g.belong _ a))
    exact no ⟨v,p,unique_key ht (p i) ct (by rw [g.projEq.mp f i (Finset.mem_union_right _ hi)]; exact e)⟩
  obtain ⟨v,p,z⟩ := isUsed
  have dist (j) (d : j ≠ i) : g.row m j ∈ t :=
    keep _ (a j) (fun f => d (g.symInj (show (g.row m j).1 = (g.row m i).1 from congrArg Prod.fst f)))
  obtain ⟨l,b,bl,li⟩ := g.mix hp (step.out _ hi) ht dist p (by rw [z]; exact e)
  refine ⟨t,l,?_,b,bl,li.trans z,keep⟩
  have send (u) (hu : g.Match t u) :
      ∃ w, g.Match r w ∧ g.proj P w = g.proj P u ∧
        ((g.row w i = g.row m i ∧ g.row u i = c) ∨ (g.row w i ≠ g.row m i ∧ w = u)) := by
    by_cases d : g.row u i = c
    · obtain ⟨w,hw,wp,wi⟩ := g.mix hp (step.out _ hi) hr
        (fun j dj => back _ (hu j) (fun f => dj (diff f))) a
        (show KeyEqual g.key (g.row u i) (g.row m i) by rw [d]; exact swap e)
      exact ⟨w,hw,wp,.inl ⟨wi,d⟩⟩
    exact ⟨u,old hu d,rfl,.inr ⟨fun q => d (unique_key ht (hu i) ct (q.symm ▸ e)),rfl⟩⟩
  apply g.bestSub h ht
  · intro y hy
    obtain ⟨u,hu,rfl⟩ := g.member.mp hy
    obtain ⟨w,hw,ew,_⟩ := send u hu
    exact g.member.mpr ⟨w,hw,ew⟩
  let A := g.family (P ∪ S) t
  let B := g.family (P ∪ S) r
  have get (y : ↥A) := g.member.mp y.property
  choose u hu eu using get
  choose w hw ew tr using fun y => send (u y) (hu y)
  let f : ↥A → ↥B := fun y => ⟨_,g.belong _ (hw y)⟩
  have inj : Function.Injective f := by
    intro x y eq
    have q : g.proj (P ∪ S) (w x) = g.proj (P ∪ S) (w y) := congrArg Subtype.val eq
    have d := g.projEq.mp q i (Finset.mem_union_right _ hi)
    apply Subtype.ext
    rw [← eu,← eu]
    rcases tr x with ⟨e1,c1⟩|⟨e1,c1⟩ <;> rcases tr y with ⟨e2,c2⟩|⟨e2,c2⟩
    · have pp := (ew x).symm.trans (((g.projEq (P := P)).mpr (fun j hj =>
        g.projEq.mp q j (Finset.mem_union_left _ hj))).trans (ew y))
      have ss := g.sameS step hi ht (hu x) (hu y) (c1.trans c2.symm)
      exact g.projEq.mpr fun j hj => (Finset.mem_union.mp hj).elim (g.projEq.mp pp j) (g.projEq.mp ss j)
    · exact (e2 (d.symm.trans e1)).elim
    · exact (e1 (d.trans e2)).elim
    · rwa [← c1,← c2]
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f inj
end Qry
end
end OMA.CqaPKH3

/-! ## Keep a chain of intersections with a finite lock. An atom whose key is forced by the common anchor provides a legal extension. -/

namespace OMA.CqaPKH3
open OMA.S_cqa_primary_key_dichotomy OMA.R_cqa_primary_key_dichotomy_R1 Query
open scoped Classical
noncomputable section
namespace Qry
variable {n : ℕ} (g : Qry n)

structure Stage where
  D : (Finset (Term n))
  P : Finset g.Atom
  S : Finset g.Atom
  U : (Finset (Term n))
  base : (Finset (Term n))
  hr : IsRepair g.key D base
  hp : g.Initial P
  step : g.Next P S

end Qry
open Qry
namespace Qry
namespace Stage
variable {n : ℕ} {g : Qry n} (s : Stage g)
variable {B : Finset (Term n)} {r t : Finset (Term n)} {m l : ℕ → ℕ}

structure Adm (B r : (Finset (Term n))) (m : ℕ → ℕ) : Prop where
  best : g.Best s.D s.P s.S r
  mat : g.Match r m
  fixed : ∀ i : g.Atom, i ∉ s.S → ∀ x ∈ s.base, x.1 = i.val.1 → x ∈ r
  locked : B ⊆ r
  part : g.proj s.P m = s.U

def cut (B : (Finset (Term n))) (m) := B ∩ g.proj s.S m
def sets (B : (Finset (Term n))) := B.powerset.filter (fun H => ∃ r m, s.Adm B r m ∧ s.cut B m = H)
lemma inSets (a : s.Adm B r m) : s.cut B m ∈ s.sets B :=
  Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_left,r,m,a,rfl⟩
lemma outside (a : s.Adm B r m) (b : s.Adm B t l) (i : g.Atom) (hi : i ∉ s.S) :
    g.row m i ∈ t := by
  obtain ⟨u,hu,k⟩ := (s.hr.2 _ (a.best.1.1.1 (a.mat i))).exists
  have e := unique_key a.best.1.1 (a.mat i) (a.fixed i hi _ hu k.1.symm) k
  rw [e]
  exact b.fixed i hi _ hu k.1.symm

def chainCut (B : (Finset (Term n))) := ∀ r m, s.Adm B r m → ∀ t l, s.Adm B t l →
  s.cut B m ⊆ s.cut B l ∨ s.cut B l ⊆ s.cut B m

lemma pick (a : s.Adm B r m) (chainB : s.chainCut B)
    (mx : ∀ t l, s.Adm B t l → s.cut B l ⊆ s.cut B m)
    (miss : ∃ i ∈ s.S, g.row m i ∉ B) :
    ∃ j ∈ s.S, g.row m j ∉ B ∧ ∀ t l, s.Adm B t l → (s.cut B l).Nonempty →
      KeyEqual g.key (g.row m j) (g.row l j) := by
  let Z := (s.sets B).filter Finset.Nonempty
  by_cases ne : Z.Nonempty
  case neg =>
    obtain ⟨j,hj,no⟩ := miss
    exact ⟨j,hj,no,fun _ _ b e => (ne ⟨_,Finset.mem_filter.mpr ⟨s.inSets b,e⟩⟩).elim⟩
  obtain ⟨H,hH,mn⟩ := Finset.exists_min_image _ Finset.card ne
  obtain ⟨u,hu⟩ := (Finset.mem_filter.mp hH).2
  obtain ⟨v,w,d,rfl⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hH).1).2
  have anchor (t l) (b : s.Adm B t l) (e : (s.cut B l).Nonempty) : u ∈ s.cut B l := by
    rcases chainB _ _ d _ _ b with sub|sub
    · exact sub hu
    have eq := Finset.eq_of_subset_of_card_le sub (mn _ (Finset.mem_filter.mpr ⟨s.inSets b,e⟩))
    exact eq.symm ▸ hu
  have am : (s.cut B m).Nonempty := ⟨u,mx _ _ d hu⟩
  obtain ⟨_,h⟩ := Finset.mem_inter.mp (anchor _ _ a am)
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
  let R := fun j => j ∉ s.S ∨ g.row m j ∈ B
  let W := g.cl R (g.X i)
  have existsJ : ∃ j ∈ s.S, g.row m j ∉ B ∧ g.K j ⊆ W := by
    by_contra h
    have sub : g.V i ⊆ W := by
      intro x hx
      apply hx W ((g.kx _).trans (g.seed _ _))
      intro j _ k
      apply g.shut _ _ j _ k
      exact or_iff_not_imp_left.mpr (fun q => by
        by_contra e; exact h ⟨j,not_not.mp q,e,k⟩)
    obtain ⟨j,hj,nj⟩ := miss
    apply h
    refine ⟨j,hj,nj,?_⟩
    rw [s.step.tied _ hi _ hj] at sub
    exact (g.seed _ _).trans sub
  obtain ⟨j,hj,nj,k⟩ := existsJ
  refine ⟨j,hj,nj,fun t l b e => g.keyEq.mpr fun x hx => ?_⟩
  have same : g.row m i = g.row l i := by
    obtain ⟨z,_,hz⟩ := Finset.mem_image.mp (Finset.mem_inter.mp (anchor _ _ b e)).2
    have eq : z = i := g.symInj (show (g.row l z).1 = (g.row m i).1 from congrArg Prod.fst hz)
    subst z
    exact hz.symm
  exact k hx {x | m x = l x} (g.rowEq.mp same)
    (g.propFD b.best.1.1 b.mat (fun z hz =>
      hz.elim (s.outside a b z) (fun h => b.locked h)))

end Stage
end Qry
end
end OMA.CqaPKH3

/-! ## A maximal lock rules out a losing projection. Induct backwards over the predecessor-closed prefixes. -/

namespace OMA.CqaPKH3
open OMA.S_cqa_primary_key_dichotomy OMA.R_cqa_primary_key_dichotomy_R1 Query
open scoped Classical
noncomputable section
namespace Qry
variable {n : ℕ} (g : Qry n)

def Game (D : (Finset (Term n))) (L : (Finset (Term n)) → Prop) :=
  ∀ U, L U → U ⊆ D → U.card ≤ g.q.length →
    ¬Satisfies g.q U ∧ ∀ u ∈ D, ∃ v ∈ D, KeyEqual g.key u v ∧
      ∀ T ⊆ insert v U, T.card ≤ g.q.length → L T

def Won (D : (Finset (Term n))) (L : (Finset (Term n)) → Prop) (P : Finset g.Atom) :=
  ∀ r, g.Minimal D P r → ∀ m, g.Match r m → ¬L (g.proj P m)

namespace Stage
variable {g} (s : Stage g) {B : Finset (Term n)} {r t : Finset (Term n)} {m l : ℕ → ℕ}

lemma bound (a : s.Adm B r m) :
    s.U ∪ s.cut B m ⊆ g.proj Finset.univ m := by
  rw [← a.part]
  exact Finset.union_subset (g.inside (g.allM m) _)
    (Finset.inter_subset_right.trans (g.inside (g.allM m) _))

def valid (L : (Finset (Term n)) → Prop) (B : (Finset (Term n))) :=
  (∃ r m, s.Adm B r m) ∧ s.chainCut B ∧ ∀ r m, s.Adm B r m → L (s.U ∪ s.cut B m)

lemma extend {L : (Finset (Term n)) → Prop} (game : g.Game s.D L) (won : g.Won s.D L (s.P ∪ s.S))
    (ok : s.valid L B) : ∃ c ∈ s.D, c ∉ B ∧ s.valid L (insert c B) := by
  obtain ⟨v,w,a⟩ := ok.1
  obtain ⟨H,hH,le⟩ := Finset.exists_max_image (s.sets B) Finset.card ⟨_,s.inSets a⟩
  obtain ⟨r,m,d,rfl⟩ := (Finset.mem_filter.mp hH).2
  have mx (t l) (b : s.Adm B t l) : s.cut B l ⊆ s.cut B m := by
    rcases ok.2.1 _ _ b _ _ d with e|e
    · exact e
    exact (Finset.eq_of_subset_of_card_le e (le _ (s.inSets b))).symm.subset
  have miss : ∃ i ∈ s.S, g.row m i ∉ B := by
    by_contra h
    have sub : g.proj s.S m ⊆ B := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      exact by_contradiction (fun u => h ⟨i,hi,u⟩)
    have eq : s.U ∪ s.cut B m = g.proj (s.P ∪ s.S) m := by
      rw [← d.part,cut,Finset.inter_eq_right.mpr sub,proj,proj,proj,Finset.image_union]
    exact won r (g.bestMin d.best) m d.mat (eq ▸ ok.2.2 _ _ d)
  obtain ⟨j,hj,nj,force⟩ := s.pick d ok.2.1 mx miss
  have hr := d.best.1.1
  have sub := s.bound d
  obtain ⟨c,hc,k,ans⟩ := (game _ (ok.2.2 _ _ d)
    (sub.trans ((g.inside d.mat _).trans hr.1))
    ((Finset.card_le_card sub).trans (g.full _))).2 _ (hr.1 (d.mat j))
  have fresh : c ∉ B := fun hc' => nj ((unique_key hr (d.mat j) (d.locked hc') k).symm ▸ hc')
  obtain ⟨t,l,bt,mt,pl,jl,keep⟩ := g.move s.hp s.step hj d.best d.mat hc k
  have forget {t l} (z : s.Adm (insert c B) t l) : s.Adm B t l :=
    { z with locked := fun _ y => z.locked (Finset.mem_insert_of_mem y) }
  have plus {t l} (z : s.Adm (insert c B) t l) (p : (s.cut B l).Nonempty) :
      c ∈ s.cut (insert c B) l := by
    have e := unique_key z.best.1.1 (z.mat j) (z.locked (Finset.mem_insert_self ..))
      (chain (swap (force _ _ (forget z) p)) k)
    exact Finset.mem_inter.mpr ⟨Finset.mem_insert_self ..,e ▸ g.hereP hj l⟩
  have mono {t l u w} (_z : s.Adm (insert c B) t l) (_y : s.Adm (insert c B) u w)
      (sub : s.cut B l ⊆ s.cut B w) (h : c ∈ s.cut (insert c B) l → c ∈ s.cut (insert c B) w) :
      s.cut (insert c B) l ⊆ s.cut (insert c B) w := by
    intro x hx
    obtain ⟨p,q⟩ := Finset.mem_inter.mp hx
    rcases Finset.mem_insert.mp p with e|e
    · subst x; exact h hx
    exact Finset.mem_inter.mpr ⟨p,(Finset.mem_inter.mp (sub (Finset.mem_inter.mpr ⟨e,q⟩))).2⟩
  have cmp {t l u w} (z : s.Adm (insert c B) t l) (y : s.Adm (insert c B) u w)
      (sub : s.cut B l ⊆ s.cut B w) :
      s.cut (insert c B) l ⊆ s.cut (insert c B) w ∨ s.cut (insert c B) w ⊆ s.cut (insert c B) l := by
    by_cases h : c ∈ s.cut (insert c B) w
    · exact .inl (mono z y sub (fun _ => h))
    exact .inr (mono y z (fun x hx => (h (plus y ⟨x,hx⟩)).elim) (fun a => (h a).elim))
  refine ⟨c,hc,fresh,⟨t,l,bt,mt,?_,?_,pl.trans d.part⟩,?_,?_⟩
  · intro i hi x hx e
    apply keep _ (d.fixed i hi x hx e)
    intro eq
    have ij : i = j := g.symInj (e.symm.trans (show x.1 = (g.row m j).1 from congrArg Prod.fst eq))
    exact hi (ij.symm ▸ hj)
  · apply Finset.insert_subset
    · rw [← jl]; exact mt _
    · exact fun x hx => keep _ (d.locked hx) (fun e => nj (e ▸ hx))
  · intro u w z t l y
    exact (ok.2.1 _ _ (forget z) _ _ (forget y)).elim (cmp z y) (fun h => (cmp y z h).symm)
  intro u w z
  apply ans _ _ ((Finset.card_le_card (s.bound z)).trans (g.full _))
  intro x hx
  rcases Finset.mem_union.mp hx with h|h
  · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ h)
  obtain ⟨i,p⟩ := Finset.mem_inter.mp h
  rcases Finset.mem_insert.mp i with e|e
  · exact Finset.mem_insert.mpr (.inl e)
  exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (mx _ _ (forget z)
    (Finset.mem_inter.mpr ⟨e,p⟩)))

end Stage

variable {P S : Finset g.Atom} {D r t : Finset (Term n)} {m l : ℕ → ℕ} {i : g.Atom}
variable {L : Finset (Term n) → Prop}

lemma prev (game : g.Game D L) (hp : g.Initial P) (st : g.Next P S)
    (won : g.Won D L (P ∪ S)) : g.Won D L P := by
  intro r h m a bad
  obtain ⟨t,bt,eq⟩ := g.refineMin (S := S) h
  obtain ⟨l,b,el⟩ := g.member.mp (show g.proj P m ∈ g.family P t from eq.symm ▸ g.belong P a)
  let s : Stage g := ⟨D,P,S,g.proj P m,t,bt.1.1,hp,st⟩
  have empty : s.valid L ∅ := by
    refine ⟨⟨t,l,bt,b,fun _ _ _ hx _ => hx,Finset.empty_subset _,el⟩,?_,?_⟩
    · intro _ _ _ _ _ _
      simp [Stage.cut]
    · intro _ _ _
      simpa only [Stage.cut,Finset.empty_inter,Finset.union_empty] using bad
  let Z := D.powerset.filter (s.valid L)
  have z : ∅ ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),empty⟩
  obtain ⟨B,hB,le⟩ := Finset.exists_max_image Z Finset.card ⟨_,z⟩
  obtain ⟨x,y⟩ := Finset.mem_filter.mp hB
  obtain ⟨c,hc,no,ok⟩ := s.extend game won y
  have f := le (insert c B) (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.insert_subset hc (Finset.mem_powerset.mp x)),ok⟩)
  rw [Finset.card_insert_of_notMem no] at f
  exact Nat.not_succ_le_self _ f

lemma width (no : ¬g.Hard) (game : g.Game D L) (P : Finset g.Atom) (hp : g.Initial P) :
    g.Won D L P := by
  by_cases endP : P = Finset.univ
  · subst P
    intro r h m a e
    exact (game _ e ((g.inside a _).trans h.1.1) (g.full m)).1
      ((g.sat _).mpr ⟨m,g.allM m⟩)
  obtain ⟨S,st⟩ := g.nextSet no P hp endP
  have lt : P ⊂ P ∪ S := by
    obtain ⟨i,hi⟩ := st.more
    exact ⟨Finset.subset_union_left,fun b => st.out _ hi (b (Finset.mem_union_right _ hi))⟩
  exact g.prev game hp st (width no game (P ∪ S) st.init)
termination_by (Finset.univ : Finset g.Atom).card - P.card
decreasing_by
  have := Finset.card_lt_card lt
  have := Finset.card_le_univ (P ∪ S)
  rw [Finset.card_univ]
  omega

lemma hardPair (yes : Certain g.key g.q D) (start : L ∅) (game : g.Game D L) : g.Hard := by
  by_contra no
  obtain ⟨r,h⟩ := has_repair g.key D
  obtain ⟨m,a⟩ := (g.sat _).mp (yes r h)
  have b : g.Minimal D ∅ r := by
    refine ⟨h,fun t ht _ u hu => ?_⟩
    obtain ⟨l,d,rfl⟩ := g.member.mp hu
    obtain ⟨v,e⟩ := (g.sat _).mp (yes t ht)
    exact g.member.mpr ⟨v,e,by simp [proj]⟩
  exact g.width no game ∅ (by simp [Initial]) r b m a (by simpa [proj] using start)
end Qry
end
end OMA.CqaPKH3

/-! ## Three independent coordinates. At each variable, hide a coordinate exactly when the corresponding dependency closure contains it. -/

namespace OMA.CqaPKH3
open OMA.S_cqa_primary_key_dichotomy OMA.R_cqa_primary_key_dichotomy_R1 Query
open scoped Classical
noncomputable section

def pack (a b : ℕ) := (a+b)*(a+b+1)+2*b
lemma unpack {a b c d : ℕ} : pack a b = pack c d ↔ a = c ∧ b = d := by
  have lt {a b c d : ℕ} (h : a+b < c+d) : pack a b < pack c d := by
    unfold pack
    have := Nat.mul_le_mul (show a+b+1 ≤ c+d by omega) (show a+b+2 ≤ c+d+1 by omega)
    nlinarith
  constructor
  · intro h
    have s : a+b = c+d := le_antisymm (le_of_not_gt (fun z => (lt z).ne h.symm))
      (le_of_not_gt (fun z => (lt z).ne h))
    unfold pack at h
    rw [s] at h
    omega
  · rintro ⟨rfl,rfl⟩; rfl

abbrev Tag := ℕ × ℕ × ℕ
def opts (x : ℕ) : List ℕ := [0,if x = 0 then 0 else 1]
def Avoid (L : List Tag) := ∃ f : ℕ → ℕ, (∀ x, f x ∈ opts x) ∧
  ∀ t ∈ L, ∃ u ∈ L, u.2 = t.2 ∧ f u.1 ≠ u.2.1

structure PairQ {n} (g : Qry n) where
  a : g.Atom
  b : g.Atom
  ab : g.Hit a b
  ba : g.Hit b a
  strong : ¬ g.K b ⊆ g.V a

namespace PairQ
variable {n : ℕ} {g : Qry n} (p : PairQ g)
lemma ne : p.b ≠ p.a := fun e => p.strong (e.symm ▸ (g.seed _ _ : g.K p.a ⊆ g.V p.a))
def val (t : Tag) (x : ℕ) :=
  pack (if x ∈ g.J p.b then 0 else t.1)
    (pack (if x ∈ g.J p.a then 0 else t.2.1) (if x ∈ g.V p.a then 0 else t.2.2))
def emit (i : g.Atom) (t : Tag) := g.row (p.val t) i
variable {t u : Tag}
lemma eqVal {x} : p.val t x = p.val u x ↔
    (x ∉ g.J p.b → t.1 = u.1) ∧ (x ∉ g.J p.a → t.2.1 = u.2.1) ∧
    (x ∉ g.V p.a → t.2.2 = u.2.2) := by
  unfold val
  rw [unpack,unpack]
  split_ifs <;> simp_all
lemma agrees {W : Set ℕ} :
    Set.EqOn (p.val t) (p.val u) W ↔
    ((¬W ⊆ g.J p.b) → t.1 = u.1) ∧ ((¬W ⊆ g.J p.a) → t.2.1 = u.2.1) ∧
      ((¬W ⊆ g.V p.a) → t.2.2 = u.2.2) := by
  constructor
  · intro h
    refine ⟨fun d => ?_,fun d => ?_,fun d => ?_⟩
    · obtain ⟨x,hx,v⟩ := Set.not_subset.mp d
      exact (p.eqVal.mp (h hx)).1 v
    · obtain ⟨x,hx,v⟩ := Set.not_subset.mp d
      exact (p.eqVal.mp (h hx)).2.1 v
    · obtain ⟨x,hx,v⟩ := Set.not_subset.mp d
      exact (p.eqVal.mp (h hx)).2.2 v
  rintro ⟨a,b,c⟩ x hx
  exact p.eqVal.mpr ⟨fun h => a (fun z => h (z hx)),fun h => b (fun z => h (z hx)),
    fun h => c (fun z => h (z hx))⟩
lemma aKey : KeyEqual g.key (p.emit p.a t) (p.emit p.a u) ↔ t.1 = u.1 := by
  rw [emit,emit,g.keyEq,p.agrees]
  have a : ¬g.K p.a ⊆ g.J p.b :=
    fun h => g.ends p.ba p.ne.symm (g.shut _ _ _ p.ne.symm h)
  exact ⟨fun h => h.1 a, fun e => ⟨fun _ => e,fun h => (h (g.kj _)).elim,
    fun h => (h (g.seed _ _)).elim⟩⟩
lemma bKey : KeyEqual g.key (p.emit p.b t) (p.emit p.b u) ↔ t.2 = u.2 := by
  rw [emit,emit,g.keyEq,p.agrees]
  exact ⟨fun h => Prod.ext (h.2.1 (fun z => p.strong (z.trans (g.jv _)))) (h.2.2 p.strong),
    fun e => ⟨fun h => (h (g.kj _)).elim,fun _ => congrArg Prod.fst e,fun _ => congrArg Prod.snd e⟩⟩
lemma aEq : p.emit p.a t = p.emit p.a u ↔ t.1 = u.1 ∧ t.2.1 = u.2.1 := by
  constructor
  · intro e
    exact ⟨p.aKey.mp (e ▸ same _ _), (p.agrees.mp (g.rowEq.mp e)).2.1 (g.starts p.ab p.ne)⟩
  exact fun e => g.rowEq.mpr (p.agrees.mpr ⟨fun _ => e.1,fun _ => e.2,fun h => (h (g.xv _)).elim⟩)
lemma forced {i : g.Atom} (a : i ≠ p.a) (b : i ≠ p.b)
    (h : KeyEqual g.key (p.emit i t) (p.emit i u)) : p.emit i t = p.emit i u := by
  obtain ⟨x,y,z⟩ := p.agrees.mp (g.keyEq.mp h)
  exact g.rowEq.mpr (p.agrees.mpr ⟨fun d => x (fun e => d (g.shut _ _ _ b e)),
    fun d => y (fun e => d (g.shut _ _ _ a e)),fun d => z (fun e => d (g.shut _ _ _ trivial e))⟩)

lemma transmit {i j : g.Atom} (h : g.Hit i j) (m : ℕ → ℕ) (T : g.Atom → Tag)
    (e : ∀ k, p.emit k (T k) = g.row m k)
    (f : Tag → ℕ) (k : ∀ t u x, p.val t x = p.val u x → x ∉ g.J i → f t = f u) :
    f (T i) = f (T j) := by
  unfold Qry.Hit at h
  induction h with
  | refl => rfl
  | @tail a b _ q ih =>
    obtain ⟨x,hx,hy,z⟩ := q
    exact ih.trans (k _ _ x ((g.rowEq.mp (e a) hx).trans (g.rowEq.mp (e b) hy).symm) z)
end PairQ
end
end OMA.CqaPKH3

/-! ## For each triple emit two possible values at the first atom and one row at every other atom. The two attack paths transmit the matching coordinates. -/

namespace OMA.CqaPKH3
open OMA.S_cqa_primary_key_dichotomy OMA.R_cqa_primary_key_dichotomy_R1 Query
open scoped Classical
noncomputable section
def asA (t : Tag) := (opts t.1).map (fun d => (t.1,d,(0:ℕ)))
namespace PairQ
variable {n : ℕ} {g : Qry n} (p : PairQ g)
def listAt (L : List Tag) (i : g.Atom) := if i = p.a then L.flatMap asA else L
def rows (L : List Tag) := (Finset.univ : Finset g.Atom).toList.flatMap fun i =>
  (p.listAt L i).map (p.emit i)
variable {L : List Tag} {i : g.Atom} {t : Tag} {x : Term n}
lemma atA : t ∈ p.listAt L p.a ↔ (∃ v ∈ L, v.1 = t.1) ∧ t.2.1 ∈ opts t.1 ∧ t.2.2 = 0 := by
  rw [listAt,if_pos rfl]
  constructor
  · intro h
    obtain ⟨u,hu,e⟩ := List.mem_flatMap.mp h
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp e
    exact ⟨⟨u,hu,rfl⟩,hd,rfl⟩
  rintro ⟨⟨v,hv,k⟩,d,z⟩
  exact List.mem_flatMap.mpr ⟨v,hv,List.mem_map.mpr ⟨t.2.1,k.symm ▸ d,Prod.ext k (Prod.ext rfl z.symm)⟩⟩
lemma other (h : i ≠ p.a) : p.listAt L i = L := if_neg h
lemma rowMem : x ∈ (p.rows L).toFinset ↔ ∃ i t, t ∈ p.listAt L i ∧ p.emit i t = x := by
  simp only [rows,List.mem_toFinset,List.mem_flatMap,Finset.mem_toList,Finset.mem_univ,
    true_and,List.mem_map]
lemma atRow (h : t ∈ p.listAt L i) : p.emit i t ∈ (p.rows L).toFinset :=
  p.rowMem.mpr ⟨i,t,h,rfl⟩
lemma readRow (h : x ∈ (p.rows L).toFinset) (e : x.1 = i.val.1) :
    ∃ t ∈ p.listAt L i, p.emit i t = x := by
  obtain ⟨j,u,d,rfl⟩ := p.rowMem.mp h
  have eq := g.symInj (a := j) (b := i) e
  subst j; exact ⟨u,d,rfl⟩

lemma typed {ar : Fin n → ℕ} (h : ∀ u ∈ g.q, u.2.length = ar u.1) (L) :
    ∀ x ∈ p.rows L, x.2.length = ar x.1 := by
  intro x hx
  obtain ⟨i,t,_,rfl⟩ := p.rowMem.mp (List.mem_toFinset.mpr hx)
  exact (List.length_map ..).trans (h _ (List.mem_toFinset.mp i.property))

lemma selectRow {r : (Finset (Term n))} (hr : IsRepair g.key (p.rows L).toFinset r)
    (h : t ∈ p.listAt L i) :
    ∃ u ∈ p.listAt L i, p.emit i u ∈ r ∧ KeyEqual g.key (p.emit i t) (p.emit i u) := by
  obtain ⟨x,hx,k⟩ := (hr.2 _ (p.atRow h)).exists
  obtain ⟨u,hu,rfl⟩ := p.readRow (i := i) (hr.1 hx) k.1.symm
  exact ⟨u,hu,hx,k⟩

lemma decode (no : ¬Certain g.key g.q (p.rows L).toFinset) : Avoid L := by
  unfold Certain at no
  push Not at no
  obtain ⟨r,hr,miss⟩ := no
  have pick (a : ℕ) : ∃ d ∈ opts a, (∃ v ∈ L, v.1 = a) →
      p.emit p.a (a,d,0) ∈ r := by
    by_cases used : ∃ v ∈ L, v.1 = a
    · obtain ⟨⟨x,y,z⟩,h,e,k⟩ := p.selectRow hr ((p.atA (t := (a,0,0))).mpr
        ⟨used,by simp [opts],rfl⟩)
      have eq : a = x := p.aKey.mp k
      subst x
      have wz : z = 0 := (p.atA.mp h).2.2
      subst z
      exact ⟨y,(p.atA.mp h).2.1,fun _ => e⟩
    exact ⟨0,by simp [opts],fun h => (used h).elim⟩
  choose f hf got using pick
  refine ⟨f,hf,fun t ht => ?_⟩
  obtain ⟨u,hu,chosen,key⟩ := p.selectRow hr (i := p.b) (t := t) (by rw [p.other p.ne]; exact ht)
  rw [p.other p.ne] at hu
  refine ⟨u,hu,(p.bKey.mp key).symm,fun e => miss ((g.sat _).mpr ⟨p.val u,?_⟩)⟩
  intro i
  change p.emit i u ∈ r
  by_cases a : i = p.a
  · subst i
    rw [(p.aEq (t := u) (u := (u.1,f u.1,0))).mpr ⟨rfl,e.symm⟩]
    exact got _ ⟨u,hu,rfl⟩
  by_cases b : i = p.b
  · subst i; exact chosen
  obtain ⟨v,_,h,k⟩ := p.selectRow hr (i := i) (t := u) (by rw [p.other a]; exact hu)
  rwa [p.forced a b k]

def good (f : ℕ → ℕ) (i : g.Atom) (t : Tag) := (i = p.a → f t.1 = t.2.1) ∧
    (i = p.b → f t.1 ≠ t.2.1)
lemma encode (h : Avoid L) : ¬Certain g.key g.q (p.rows L).toFinset := by
  obtain ⟨f,optsF,wit⟩ := h
  let D := (p.rows L).toFinset
  let A := D.filter fun x => ∃ i t, p.emit i t = x ∧ p.good f i t
  have sub : A ⊆ D := Finset.filter_subset _ _
  have ins {i t} (d : t ∈ p.listAt L i) (v : p.good f i t) : p.emit i t ∈ A :=
    Finset.mem_filter.mpr ⟨p.atRow d,i,t,rfl,v⟩
  have cover : ∀ x ∈ D, ∃ y ∈ A, KeyEqual g.key x y := by
    intro x hx
    obtain ⟨i,t,d,rfl⟩ := p.rowMem.mp hx
    by_cases a : i = p.a
    · subst i
      exact ⟨_,ins ((p.atA (t := (t.1,f t.1,0))).mpr ⟨(p.atA.mp d).1,optsF _,rfl⟩)
        ⟨fun _ => rfl,fun h => (p.ne h.symm).elim⟩,p.aKey.mpr rfl⟩
    by_cases b : i = p.b
    · subst i
      rw [p.other a] at d
      obtain ⟨u,hu,e,z⟩ := wit t d
      exact ⟨_,ins (i := p.b) (t := u) (by rw [p.other a]; exact hu)
        ⟨fun h => (a h).elim,fun _ => z⟩,p.bKey.mpr e.symm⟩
    exact ⟨_,ins d ⟨fun h => (a h).elim,fun h => (b h).elim⟩,same _ _⟩
  obtain ⟨r,hr⟩ := has_repair g.key A
  have rep : IsRepair g.key D r := by
    refine repair_iff.mpr ⟨hr.1.trans sub,?_,(repair_iff.mp hr).2.2⟩
    intro x hx
    obtain ⟨y,hy,k⟩ := cover x hx
    obtain ⟨z,hz,j⟩ := (hr.2 y hy).exists
    exact ⟨z,hz,chain k j⟩
  intro yes
  obtain ⟨m,hm⟩ := (g.sat _).mp (yes r rep)
  have read (i : g.Atom) : ∃ t, p.emit i t = g.row m i ∧ p.good f i t := by
    obtain ⟨j,t,e,d⟩ := (Finset.mem_filter.mp (hr.1 (hm i))).2
    have eq : j = i := g.symInj (show (p.emit j t).1 = (g.row m i).1 from congrArg Prod.fst e)
    subst j; exact ⟨t,e,d⟩
  choose T eq ok using read
  have a := p.transmit p.ba m T eq Prod.fst (fun _ _ _ e => (p.eqVal.mp e).1)
  have b := p.transmit p.ab m T eq (fun t => t.2.1) (fun _ _ _ e => (p.eqVal.mp e).2.1)
  exact (ok p.b).2 rfl ((congrArg f a).trans (((ok p.a).1 rfl).trans b))
end PairQ
end
end OMA.CqaPKH3

/-! ## Each clause must select a true literal. A second block for each variable prevents opposite signs from both being marked true. The dummy has only value zero. -/

namespace OMA.CqaPKH3
open OMA.S_cqa_primary_key_dichotomy OMA.R_cqa_primary_key_dichotomy_R1 Query
open scoped Classical
noncomputable section
abbrev Lit := ℕ × Bool
abbrev Clause := List Lit
abbrev CNF := List Clause
def Holds (f : ℕ → Bool) (C : CNF) := ∀ c ∈ C, ∃ l ∈ c, f l.1 = l.2
def sign (x : ℕ) (s : Bool) := pack x (if s then 1 else 0) + 1
lemma signInj {x y : ℕ} {s t : Bool} : sign x s = sign y t ↔ x = y ∧ s = t := by
  cases s <;> cases t <;> simp [sign,unpack]
def atIdx {α} (d : α) (xs : List α) (j : ℕ) := xs[j]?.getD d
lemma atMem {α} {xs : List α} {j} (d : α) (h : j < xs.length) : atIdx d xs j ∈ xs := by
  rw [atIdx,List.getElem?_eq_getElem h]
  exact List.getElem_mem h
lemma occurs {α} {xs : List α} {x} (d : α) (h : x ∈ xs) :
    ∃ j < xs.length, atIdx d xs j = x := by
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp h
  exact ⟨j,hj,by simp [atIdx,hj]⟩
def block (j : ℕ) (l : Lit) : List Tag :=
  [(sign l.1 l.2,0,j),(sign l.1 true,1,l.1),(sign l.1 false,1,l.1)]
def table (C : CNF) : List Tag :=
  (List.range C.length).flatMap fun j => (0,0,j) :: (atIdx [] C j).flatMap (block j)
lemma inTab {C : CNF} {j} (h : j < C.length) {l} (hl : l ∈ atIdx [] C j) {x}
    (hx : x ∈ block j l) : x ∈ table C :=
  List.mem_flatMap.mpr ⟨j,List.mem_range.mpr h,List.mem_cons_of_mem _
    (List.mem_flatMap.mpr ⟨l,hl,hx⟩)⟩
lemma solve {C : CNF} {f} (ok : Holds f C) : Avoid (table C) := by
  let v (a : ℕ) : ℕ := if ∃ y, sign y (f y) = a then 1 else 0
  have val (x : ℕ) (s : Bool) : v (sign x s) = if f x = s then 1 else 0 := by
    simp [v,signInj]
  refine ⟨v,?_,fun t ht => ?_⟩
  · intro a
    by_cases e : a = 0
    · subst a; simp [opts,v,sign]
    simp only [opts,e,if_false,List.mem_cons,List.not_mem_nil,or_false]
    unfold v; split <;> simp
  obtain ⟨j,hj,h⟩ := List.mem_flatMap.mp ht
  have lt := List.mem_range.mp hj
  obtain ⟨l,hl,z⟩ := ok _ (atMem [] lt)
  have c : ∃ u ∈ table C, u.2 = ((0,j) : ℕ × ℕ) ∧ v u.1 ≠ u.2.1 :=
    ⟨(sign l.1 l.2,0,j),inTab lt hl (by simp [block]),rfl,by simp [val,z]⟩
  rcases List.mem_cons.mp h with rfl|h
  · exact c
  obtain ⟨q,hq,e⟩ := List.mem_flatMap.mp h
  have d : ∃ u ∈ table C, u.2 = ((1,q.1) : ℕ × ℕ) ∧ v u.1 ≠ u.2.1 := by
    refine ⟨(sign q.1 (!f q.1),1,q.1),inTab lt hq ?_,rfl,?_⟩
    · cases f q.1 <;> simp [block]
    · simp [val]
  simp only [block,List.mem_cons,List.not_mem_nil,or_false] at e
  rcases e with rfl|rfl|rfl
  · exact c
  · exact d
  · exact d

lemma model {C : CNF} (h : Avoid (table C)) : ∃ f, Holds f C := by
  obtain ⟨v,hv,k⟩ := h
  have z : v 0 = 0 := by simpa [opts] using hv 0
  have one (x : ℕ) (ne : v x ≠ 0) : v x = 1 := by
    by_cases e : x = 0
    · exact (ne (e ▸ z)).elim
    simpa [opts,e,ne] using hv x
  refine ⟨fun x => decide (v (sign x true) = 1),fun c hc => ?_⟩
  obtain ⟨j,hj,rfl⟩ := occurs [] hc
  have dummy : ((0,0,j) : Tag) ∈ table C :=
    List.mem_flatMap.mpr ⟨j,List.mem_range.mpr hj,List.mem_cons_self ..⟩
  obtain ⟨⟨a,b,d⟩,ha,e,ne⟩ := k _ dummy
  obtain ⟨rfl,rfl⟩ : b = 0 ∧ d = j := Prod.mk.inj e
  change v a ≠ 0 at ne
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp ha
  rcases List.mem_cons.mp hi with g|g
  · exact (ne ((Prod.mk.inj g).1.trans (rfl : (0:ℕ) = 0) ▸ z)).elim
  obtain ⟨⟨x,s⟩,mem,r⟩ := List.mem_flatMap.mp g
  simp only [block,List.mem_cons,Prod.mk.injEq,zero_ne_one,and_false,false_and,
    List.not_mem_nil,or_false,true_and] at r
  obtain ⟨rfl,rfl⟩ := r
  refine ⟨(x,s),mem,?_⟩
  cases s with
  | true => exact decide_eq_true (one _ ne)
  | false =>
    apply decide_eq_false
    intro bad
    have pair : ((sign x true,1,x) : Tag) ∈ table C := inTab hj mem (by simp [block])
    obtain ⟨u,hu,eq,no⟩ := k _ pair
    obtain ⟨l,_,hl⟩ := List.mem_flatMap.mp hu
    rcases List.mem_cons.mp hl with rfl|hl
    · cases eq
    obtain ⟨⟨y,t⟩,_,hy⟩ := List.mem_flatMap.mp hl
    simp only [block,List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl
    · cases eq
    · have yx : y = x := (Prod.mk.inj eq).2
      subst y; exact no bad
    · have yx : y = x := (Prod.mk.inj eq).2
      subst y; exact no (one _ ne)
end
end OMA.CqaPKH3

/-! ## Polynomial loops on the raw word length and self-delimiting codes -/

namespace OMA.CqaPKH3
open OMA.S_cqa_primary_key_dichotomy OMA.R_cqa_primary_key_dichotomy_R1 Query
open scoped Classical
noncomputable section
open PT PT.BitstringEncoding PT.PolyTimeLib PT.PolyTimeRatLib PT.ComplexityTheory
abbrev Word := List Bool

namespace PT.ComplexityTheory.IsPolyTime
variable {A B C D : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding C]
  [BitstringEncoding D]

theorem kc (x : B) : IsPolyTime (fun _ : A => x) := isPolyTime_const x
theorem xx : IsPolyTime (fun x : A => x) := isPolyTime_id
theorem pre {f : A → B} {g : B → C} (h : IsPolyTime f) (k : IsPolyTime g) :
    IsPolyTime (fun x => g (f x)) := isPolyTime_comp h k
theorem pair {f : A → B} {g : A → C} (h : IsPolyTime f) (k : IsPolyTime g) :
    IsPolyTime (fun x => (f x,g x)) := isPolyTime_pair h k
theorem fst {f : A → B × C} (h : IsPolyTime f) : IsPolyTime (fun x => (f x).1) :=
  h.pre isPolyTime_fst
theorem snd {f : A → B × C} (h : IsPolyTime f) : IsPolyTime (fun x => (f x).2) :=
  h.pre isPolyTime_snd
theorem add {f g : A → ℕ} (h : IsPolyTime f) (k : IsPolyTime g) :
    IsPolyTime (fun x => f x + g x) := combineP h k isPolyTime_addNat
theorem mul {f g : A → ℕ} (h : IsPolyTime f) (k : IsPolyTime g) :
    IsPolyTime (fun x => f x * g x) := combineP h k isPolyTime_mulNat
theorem pk {f g : A → ℕ} (h : IsPolyTime f) (k : IsPolyTime g) :
    IsPolyTime (fun x => pack (f x) (g x)) :=
  ((h.add k).mul ((h.add k).add (kc 1))).add ((kc 2).mul k)
theorem one {f : A → B} (h : IsPolyTime f) : IsPolyTime (fun x => [f x]) :=
  h.pre isPolyTime_singleton
theorem cons {f : A → B} {g : A → List B} (h : IsPolyTime f) (k : IsPolyTime g) :
    IsPolyTime (fun x => f x :: g x) := combineP h k consP
theorem cat {f g : A → List B} (h : IsPolyTime f) (k : IsPolyTime g) :
    IsPolyTime (fun x => f x ++ g x) := combineP h k isPolyTime_append
theorem len {f : A → List B} (h : IsPolyTime f) :
    IsPolyTime (fun x => (f x).length) := h.pre isPolyTime_listLength
theorem idx {f : A → List B} (h : IsPolyTime f) :
    IsPolyTime (fun x => List.range (f x).length) := h.pre isPolyTime_listIndices
theorem get {f : A → List B} {i : A → ℕ} (h : IsPolyTime f) (d : B) (k : IsPolyTime i) :
    IsPolyTime (fun x => atIdx d (f x) (i x)) := combineP h k (isPolyTime_listGetD d)
theorem bindL {f : A → List B} {g : A → B → List C} (h : IsPolyTime f)
    (k : IsPolyTime (fun p : A × B => g p.1 p.2)) :
    IsPolyTime (fun x => (f x).flatMap (g x)) := isPolyTime_flatMapCtx h k
theorem mapL {f : A → List B} {g : A → B → C} (h : IsPolyTime f)
    (k : IsPolyTime (fun p : A × B => g p.1 p.2)) :
    IsPolyTime (fun x => (f x).map (g x)) := isPolyTime_mapCtx h k
theorem fixed {E : Type} (l : List E) (f : A → E → List B)
    (h : ∀ i, IsPolyTime (fun a => f a i)) :
    IsPolyTime (fun x => l.flatMap (f x)) := by
  induction l with
  | nil => exact kc []
  | cons i _ ih => exact (h i).cat ih

lemma budget (p : Polynomial ℕ) : ∃ f : Word → Word, IsPolyTime f ∧
    ∀ w, (f w).length = p.eval w.length := by
  induction p using Polynomial.induction_on with
  | C a => exact ⟨_,kc (List.replicate a false),by simp⟩
  | add p q a b =>
    obtain ⟨_,h,e⟩ := a
    obtain ⟨_,k,d⟩ := b
    exact ⟨_,h.cat k,by simp [e,d]⟩
  | monomial n a ih =>
    obtain ⟨f,h,e⟩ := ih
    have eq (l w : Word) : (l.flatMap (fun _ => w)).length = l.length * w.length := by
      induction l with
      | nil => simp
      | cons b l ih => simp [ih,Nat.succ_mul,Nat.add_comm]
    refine ⟨fun w => (f w).flatMap fun _ => w,h.bindL (g := fun w _ => w) isPolyTime_fst,?_⟩
    intro w
    simp only [eq,e,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,
      pow_succ,mul_assoc]
theorem size (p : Polynomial ℕ) : IsPolyTime (fun w : Word => p.eval w.length) := by
  obtain ⟨_,h,e⟩ := budget p
  simpa only [e] using h.len
theorem loop (p : Polynomial ℕ) : IsPolyTime (fun w : Word => List.range (p.eval w.length)) := by
  obtain ⟨_,h,e⟩ := budget p
  simpa only [e] using h.idx

end PT.ComplexityTheory.IsPolyTime
open PT.ComplexityTheory.IsPolyTime

lemma bitsP : IsPolyTime Nat.bits := by
  have h := combineP (isPolyTime_const ([] : Word)) isPolyTime_bitsMSB reverseOntoP
  simpa only [List.reverse_reverse,List.append_nil,show Nat.bits = Computability.encodeNat from
    funext natBits_eq_encodeNat] using h
lemma encP : IsPolyTime encNat := by
  have h : IsPolyTime (fun n => (Nat.bits n).flatMap (fun b => [true,b])) :=
    bitsP.bindL (g := fun _ b => [true,b]) ((kc true).cons isPolyTime_snd.one)
  exact h.cat (kc [false])
lemma encLP : IsPolyTime encNatList := by
  have h : IsPolyTime (fun xs : List ℕ => xs.flatMap (fun m => true :: encNat m)) :=
    xx.bindL (g := fun _ m => true :: encNat m) ((kc true).cons (isPolyTime_snd.pre encP))
  exact h.cat (kc [false])

lemma signP {A : Type} [BitstringEncoding A] {x : A → ℕ} {s : A → Bool}
    (h : IsPolyTime x) (k : IsPolyTime s) : IsPolyTime (fun a => sign (x a) (s a)) :=
  (h.pk (isPolyTime_ite k (kc 1) (kc 0))).add (kc 1)
lemma blockP : IsPolyTime (fun u : (CNF × ℕ) × Lit => block u.1.2 u.2) := by
  have x := (isPolyTime_snd (α := CNF × ℕ) (β := Lit)).fst
  have j := (isPolyTime_fst (α := CNF × ℕ) (β := Lit)).snd
  exact ((signP x isPolyTime_snd.snd).pair ((kc 0).pair j)).cons
    (((signP x (kc true)).pair ((kc 1).pair x)).cons
      ((signP x (kc false)).pair ((kc 1).pair x)).one)
lemma tableP : IsPolyTime table := by
  unfold table
  apply bindL
  · exact isPolyTime_listIndices
  apply cons
  · exact (kc 0).pair ((kc 0).pair isPolyTime_snd)
  apply bindL
  · exact isPolyTime_fst.get [] isPolyTime_snd
  exact blockP
end
end OMA.CqaPKH3

/-! ## Serialize the fixed query directly, compiling all variable regions as constants. -/

namespace OMA.CqaPKH3
open OMA.S_cqa_primary_key_dichotomy OMA.R_cqa_primary_key_dichotomy_R1 Query
open scoped Classical
noncomputable section
open PT PT.BitstringEncoding PT.PolyTimeLib PT.PolyTimeRatLib PT.ComplexityTheory
open PT.ComplexityTheory.IsPolyTime

lemma optsP : IsPolyTime opts := by
  have k : IsPolyTime (fun x : ℕ => decide (x = 0)) := combineP xx (kc 0) isPolyTime_eqNat
  have t := isPolyTime_ite k (kc (0:ℕ)) (kc 1)
  unfold opts
  simpa only [decide_eq_true_eq] using (kc 0).cons t.one

lemma asAP : IsPolyTime asA := by
  unfold asA
  apply mapL
  · exact isPolyTime_fst.pre optsP
  exact isPolyTime_fst.fst.pair (isPolyTime_snd.pair (kc 0))

namespace PairQ
variable {n : ℕ} {g : Qry n} (p : PairQ g)

lemma atP (i : g.Atom) : IsPolyTime (fun L => p.listAt L i) := by
  unfold listAt
  by_cases e : i = p.a
  · simp only [if_pos e]
    exact xx.bindL (g := fun _ t => asA t) (isPolyTime_snd.pre asAP)
  simp only [if_neg e]
  exact xx

lemma valP (x : ℕ) : IsPolyTime (fun t => p.val t x) := by
  have choose {f : Tag → ℕ} (h : IsPolyTime f) (B : Prop) [Decidable B] :
      IsPolyTime (fun t => if B then 0 else f t) := by
    by_cases b : B
    · simp only [if_pos b]; exact kc 0
    · simp only [if_neg b]; exact h
  exact (choose isPolyTime_fst _).pk
    ((choose isPolyTime_snd.fst _).pk (choose isPolyTime_snd.snd _))

lemma factP (i : g.Atom) : IsPolyTime (fun t => true :: encFact (p.emit i t)) := by
  have fields (l : List ℕ) : IsPolyTime (fun t => l.map (p.val t)) := by
    induction l with
    | nil => exact kc []
    | cons x l ih => exact (p.valP x).cons ih
  exact (kc true).cons ((kc (encNat i.val.1.val)).cat ((fields i.val.2).pre encLP))

lemma rowsP : IsPolyTime (fun L => encFactList (p.rows L)) := by
  unfold encFactList rows
  simp only [List.flatMap_assoc,List.flatMap_map]
  apply cat
  · apply fixed
    intro i
    apply bindL
    · exact p.atP i
    exact isPolyTime_snd.pre (p.factP i)
  exact kc [false]
lemma transfer {ar : Fin n → ℕ} (wf : ∀ u ∈ g.q, u.2.length = ar u.1)
    (C : CNF) : encFactList (p.rows (table C)) ∈ CertainLang ar g.key g.q ↔
        ¬∃ f, Holds f C := by
  rw [Code.read _ _ (p.typed wf _)]
  exact ⟨fun h ⟨_,a⟩ => p.encode (solve a) h,
    fun no => by by_contra z; exact no (model (p.decode z))⟩
end PairQ
end
end OMA.CqaPKH3

/-! ## Finite micro-step simulation of a multi-stack machine, adapted from PR #387046 -/

namespace OMA.CqaPKH3
open Turing Computability StateTransition
lemma iterate_none {σ : Type} (f : σ → Option σ) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih
section MicroStep

open scoped Classical

variable (M : FinTM2)

def stmtDepth : TM2.Stmt M.Γ M.Λ M.σ → ℕ
  | .push _ _ q => stmtDepth q + 1
  | .peek _ _ q => stmtDepth q + 1
  | .pop _ _ q => stmtDepth q + 1
  | .load _ q => stmtDepth q + 1
  | .branch _ q₁ q₂ => max (stmtDepth q₁) (stmtDepth q₂) + 1
  | .goto _ => 1
  | .halt => 1

noncomputable def maxDepth : ℕ :=
  letI := M.ΛFin
  Finset.univ.sup (fun l => stmtDepth M (M.m l)) + 1

lemma stmtDepth_le_maxDepth (l : M.Λ) : stmtDepth M (M.m l) ≤ maxDepth M := by
  let _ := M.ΛFin
  have h : stmtDepth M (M.m l) ≤ Finset.univ.sup (fun l => stmtDepth M (M.m l)) :=
    Finset.le_sup (f := fun l => stmtDepth M (M.m l)) (Finset.mem_univ l)
  unfold maxDepth
  omega

noncomputable def allStmts : Finset (TM2.Stmt M.Γ M.Λ M.σ) :=
  letI := M.ΛFin
  Finset.univ.biUnion (fun l => TM2.stmts₁ (M.m l))

lemma label_mem (l : M.Λ) : M.m l ∈ allStmts M := by
  let _ := M.ΛFin
  exact Finset.mem_biUnion.2 ⟨l, Finset.mem_univ l, TM2.stmts₁_self⟩

lemma stmts₁_subset_allStmts {q : TM2.Stmt M.Γ M.Λ M.σ} (hq : q ∈ allStmts M) :
    TM2.stmts₁ q ⊆ allStmts M := by
  let _ := M.ΛFin
  unfold allStmts at hq ⊢
  obtain ⟨l, _, hl⟩ := Finset.mem_biUnion.1 hq
  exact (TM2.stmts₁_trans hl).trans
    (Finset.subset_biUnion_of_mem (fun l => TM2.stmts₁ (M.m l)) (Finset.mem_univ l))

lemma child_mem_push {k f q'} (hq : TM2.Stmt.push k f q' ∈ allStmts M) : q' ∈ allStmts M :=
  stmts₁_subset_allStmts M hq (by simp [TM2.stmts₁, TM2.stmts₁_self])

lemma child_mem_peek {k f q'} (hq : TM2.Stmt.peek k f q' ∈ allStmts M) : q' ∈ allStmts M :=
  stmts₁_subset_allStmts M hq (by simp [TM2.stmts₁, TM2.stmts₁_self])

lemma child_mem_pop {k f q'} (hq : TM2.Stmt.pop k f q' ∈ allStmts M) : q' ∈ allStmts M :=
  stmts₁_subset_allStmts M hq (by simp [TM2.stmts₁, TM2.stmts₁_self])

lemma child_mem_load {a q'} (hq : TM2.Stmt.load a q' ∈ allStmts M) : q' ∈ allStmts M :=
  stmts₁_subset_allStmts M hq (by simp [TM2.stmts₁, TM2.stmts₁_self])

lemma child_mem_branch₁ {f q₁ q₂} (hq : TM2.Stmt.branch f q₁ q₂ ∈ allStmts M) : q₁ ∈ allStmts M :=
  stmts₁_subset_allStmts M hq (by simp [TM2.stmts₁, TM2.stmts₁_self])

lemma child_mem_branch₂ {f q₁ q₂} (hq : TM2.Stmt.branch f q₁ q₂ ∈ allStmts M) : q₂ ∈ allStmts M :=
  stmts₁_subset_allStmts M hq (by simp [TM2.stmts₁, TM2.stmts₁_self])

noncomputable def stmtPushed (k : M.K) : TM2.Stmt M.Γ M.Λ M.σ → Finset (M.Γ k)
  | .push k' f q =>
      letI := M.σFin
      (if h : k' = k then Finset.univ.image (fun v => h ▸ f v) else ∅) ∪ stmtPushed k q
  | .peek _ _ q => stmtPushed k q
  | .pop _ _ q => stmtPushed k q
  | .load _ q => stmtPushed k q
  | .branch _ q₁ q₂ => stmtPushed k q₁ ∪ stmtPushed k q₂
  | .goto _ => ∅
  | .halt => ∅

lemma stmtPushed_mono {k : M.K} {q₁ q₂ : TM2.Stmt M.Γ M.Λ M.σ} (h : q₁ ∈ TM2.stmts₁ q₂) :
    stmtPushed M k q₁ ⊆ stmtPushed M k q₂ := by
  induction q₂ with
  | push k' f q ih =>
    unfold TM2.stmts₁ at h
    rw [Finset.mem_insert] at h
    rcases h with rfl | h
    · exact Finset.Subset.refl _
    · exact (ih h).trans Finset.subset_union_right
  | peek _ _ q ih =>
    unfold TM2.stmts₁ at h
    rw [Finset.mem_insert] at h
    rcases h with rfl | h
    · exact Finset.Subset.refl _
    · exact ih h
  | pop _ _ q ih =>
    unfold TM2.stmts₁ at h
    rw [Finset.mem_insert] at h
    rcases h with rfl | h
    · exact Finset.Subset.refl _
    · exact ih h
  | load _ q ih =>
    unfold TM2.stmts₁ at h
    rw [Finset.mem_insert] at h
    rcases h with rfl | h
    · exact Finset.Subset.refl _
    · exact ih h
  | branch _ q₁' q₂' ih₁ ih₂ =>
    unfold TM2.stmts₁ at h
    rw [Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h | h
    · exact Finset.Subset.refl _
    · exact (ih₁ h).trans Finset.subset_union_left
    · exact (ih₂ h).trans Finset.subset_union_right
  | goto _ =>
    unfold TM2.stmts₁ at h
    rw [Finset.mem_singleton] at h
    subst h; exact Finset.Subset.refl _
  | halt =>
    unfold TM2.stmts₁ at h
    rw [Finset.mem_singleton] at h
    subst h; exact Finset.Subset.refl _

noncomputable def reachSyms (eOut : Bool → M.Γ M.k₁) (k : M.K) : Finset (M.Γ k) :=
  letI := M.Γk₀Fin
  letI := M.ΛFin
  (if h : k = M.k₀ then Finset.univ.image (fun a : M.Γ M.k₀ => h ▸ a) else ∅) ∪
  (if h : k = M.k₁ then {h ▸ eOut false, h ▸ eOut true} else ∅) ∪
  Finset.univ.biUnion (fun l : M.Λ => stmtPushed M k (M.m l))

lemma push_mem_reachSyms (eOut : Bool → M.Γ M.k₁) {k : M.K} {f : M.σ → M.Γ k}
    {q' : TM2.Stmt M.Γ M.Λ M.σ}
    (hq : TM2.Stmt.push k f q' ∈ allStmts M) (v : M.σ) :
    f v ∈ reachSyms M eOut k := by
  let _ := M.ΛFin
  let _ := M.σFin
  obtain ⟨l, _, hl⟩ := Finset.mem_biUnion.1 hq
  have hsub := stmtPushed_mono M (k := k) hl
  have hfv : f v ∈ stmtPushed M k (.push k f q') := by
    simp only [stmtPushed, dite_true, Finset.mem_union, Finset.mem_image]
    left
    exact ⟨v, Finset.mem_univ v, rfl⟩
  exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ l, hsub hfv⟩)

lemma init_mem_reachSyms (eOut : Bool → M.Γ M.k₁) (s : List (M.Γ M.k₀)) (k : M.K)
    (a : M.Γ k) (ha : a ∈ (initList M s).stk k) :
    a ∈ reachSyms M eOut k := by
  let _ := M.Γk₀Fin
  simp only [initList] at ha
  split_ifs at ha with hk
  · subst hk
    unfold reachSyms
    simp only [dite_true, Finset.mem_union, Finset.mem_image]
    left; left
    exact ⟨a, Finset.mem_univ a, rfl⟩
  · simp at ha

lemma out_mem_reachSyms (eOut : Bool → M.Γ M.k₁) (b : Bool) :
    eOut b ∈ reachSyms M eOut M.k₁ := by
  unfold reachSyms
  simp only [dite_true, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  cases b
  · left; right; left; rfl
  · left; right; right; rfl

abbrev Q := { q : TM2.Stmt M.Γ M.Λ M.σ // q ∈ allStmts M }
abbrev Ctrl := Option (Q M) × M.σ

structure MCfg where
  ctrl : Ctrl M
  stk : ∀ k : M.K, List (M.Γ k)

noncomputable def liftCfg (c : M.Cfg) : MCfg M :=
  match c.l with
  | none => ⟨(none, c.var), c.stk⟩
  | some l => ⟨(some ⟨M.m l, label_mem M l⟩, c.var), c.stk⟩

noncomputable def microStep (cfg : MCfg M) : MCfg M :=
  match cfg.ctrl with
  | (none, _) => cfg
  | (some ⟨q, hq⟩, v) =>
    match q, hq with
    | .push k f q', hq =>
        ⟨(some ⟨q', child_mem_push M hq⟩, v), Function.update cfg.stk k (f v :: cfg.stk k)⟩
    | .peek k f q', hq =>
        ⟨(some ⟨q', child_mem_peek M hq⟩, f v (cfg.stk k).head?), cfg.stk⟩
    | .pop k f q', hq =>
        ⟨(some ⟨q', child_mem_pop M hq⟩, f v (cfg.stk k).head?),
         Function.update cfg.stk k (cfg.stk k).tail⟩
    | .load a q', hq =>
        ⟨(some ⟨q', child_mem_load M hq⟩, a v), cfg.stk⟩
    | .branch f q₁ q₂, hq =>
        if f v then ⟨(some ⟨q₁, child_mem_branch₁ M hq⟩, v), cfg.stk⟩
               else ⟨(some ⟨q₂, child_mem_branch₂ M hq⟩, v), cfg.stk⟩
    | .goto f, _ =>
        ⟨(some ⟨M.m (f v), label_mem M (f v)⟩, v), cfg.stk⟩
    | .halt, _ =>
        ⟨(none, v), cfg.stk⟩

lemma microStep_halted (v : M.σ) (S : ∀ k, List (M.Γ k)) (t : ℕ) :
    (microStep M)^[t] ⟨(none, v), S⟩ = ⟨(none, v), S⟩ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    exact ih

lemma microStep_stepAux (q : TM2.Stmt M.Γ M.Λ M.σ) :
    ∀ (hq : q ∈ allStmts M) (v : M.σ) (S : ∀ k, List (M.Γ k)),
      ∃ d : ℕ, 1 ≤ d ∧ d ≤ stmtDepth M q ∧
        (microStep M)^[d] ⟨(some ⟨q, hq⟩, v), S⟩ = liftCfg M (TM2.stepAux q v S) := by
  induction q with
  | push k f q' ih =>
    intro hq v S
    obtain ⟨d', hd1, hd2, hstep⟩ := ih (child_mem_push M hq) v (Function.update S k (f v :: S k))
    refine ⟨d' + 1, by omega, by simp [stmtDepth]; omega, ?_⟩
    rw [Function.iterate_succ_apply]
    exact hstep
  | peek k f q' ih =>
    intro hq v S
    obtain ⟨d', hd1, hd2, hstep⟩ := ih (child_mem_peek M hq) (f v (S k).head?) S
    refine ⟨d' + 1, by omega, by simp [stmtDepth]; omega, ?_⟩
    rw [Function.iterate_succ_apply]
    exact hstep
  | pop k f q' ih =>
    intro hq v S
    obtain ⟨d', hd1, hd2, hstep⟩ := ih (child_mem_pop M hq) (f v (S k).head?) (Function.update S k (S k).tail)
    refine ⟨d' + 1, by omega, by simp [stmtDepth]; omega, ?_⟩
    rw [Function.iterate_succ_apply]
    exact hstep
  | load a q' ih =>
    intro hq v S
    obtain ⟨d', hd1, hd2, hstep⟩ := ih (child_mem_load M hq) (a v) S
    refine ⟨d' + 1, by omega, by simp [stmtDepth]; omega, ?_⟩
    rw [Function.iterate_succ_apply]
    exact hstep
  | branch f q₁ q₂ ih₁ ih₂ =>
    intro hq v S
    cases hfv : f v with
    | true =>
      obtain ⟨d', hd1, hd2, hstep⟩ := ih₁ (child_mem_branch₁ M hq) v S
      refine ⟨d' + 1, by omega, by simp [stmtDepth]; omega, ?_⟩
      rw [Function.iterate_succ_apply]
      simpa [microStep, hfv, TM2.stepAux] using hstep
    | false =>
      obtain ⟨d', hd1, hd2, hstep⟩ := ih₂ (child_mem_branch₂ M hq) v S
      refine ⟨d' + 1, by omega, by simp [stmtDepth]; omega, ?_⟩
      rw [Function.iterate_succ_apply]
      simpa [microStep, hfv, TM2.stepAux] using hstep
  | goto f =>
    intro hq v S
    refine ⟨1, le_rfl, le_rfl, ?_⟩
    rfl
  | halt =>
    intro hq v S
    refine ⟨1, le_rfl, le_rfl, ?_⟩
    rfl

lemma microStep_step {c c' : M.Cfg} (h : M.step c = some c') :
    ∃ d : ℕ, d ≤ maxDepth M ∧ (microStep M)^[d] (liftCfg M c) = liftCfg M c' := by
  rcases c with ⟨_ | l, v, S⟩
  · simp [FinTM2.step, TM2.step] at h
  · simp only [FinTM2.step, TM2.step] at h
    cases Option.some.inj h
    obtain ⟨d, _, hd, hstep⟩ := microStep_stepAux M (M.m l) (label_mem M l) v S
    exact ⟨d, hd.trans (stmtDepth_le_maxDepth M l), hstep⟩

lemma microStep_reaches (n : ℕ) :
    ∀ (c d : M.Cfg), (flip bind M.step)^[n] (some c) = some d →
      ∃ t ≤ maxDepth M * n, (microStep M)^[t] (liftCfg M c) = liftCfg M d := by
  induction n with
  | zero =>
    intro c d h
    simp only [Function.iterate_zero, id, Option.some.injEq] at h
    subst h
    exact ⟨0, by simp, rfl⟩
  | succ n ih =>
    intro c d h
    rw [Function.iterate_succ_apply] at h
    change (flip bind M.step)^[n] (M.step c) = some d at h
    cases hc : M.step c with
    | none =>
      rw [hc, iterate_none] at h
      exact absurd h (by simp)
    | some c' =>
      rw [hc] at h
      obtain ⟨t₁, ht₁, h1⟩ := microStep_step M hc
      obtain ⟨t₂, ht₂, h2⟩ := ih c' d h
      refine ⟨t₂ + t₁, ?_, ?_⟩
      · rw [Nat.mul_succ]; omega
      · rw [Function.iterate_add_apply, h1, h2]

lemma microStep_at_halt {n T : ℕ} {c d : M.Cfg}
    (heval : (flip bind M.step)^[n] (some c) = some d)
    (hnone : d.l = none) (hT : maxDepth M * n ≤ T) :
    (microStep M)^[T] (liftCfg M c) = liftCfg M d := by
  obtain ⟨t, ht, hreach⟩ := microStep_reaches M n c d heval
  have hTd : T = (T - t) + t := by omega
  rw [hTd, Function.iterate_add_apply, hreach]
  rcases d with ⟨dl, dv, dS⟩
  simp only at hnone
  subst hnone
  exact microStep_halted M dv dS (T - t)

lemma microStep_mem_reachSyms_step (eOut : Bool → M.Γ M.k₁) (cfg : MCfg M)
    (hcfg : ∀ k a, a ∈ cfg.stk k → a ∈ reachSyms M eOut k) :
    ∀ k a, a ∈ (microStep M cfg).stk k → a ∈ reachSyms M eOut k := by
  rcases cfg with ⟨⟨_ | ⟨q, hq⟩, v⟩, S⟩
  · exact hcfg
  · cases q with
    | push k' f q' =>
      intro k a ha
      simp only [microStep] at ha
      by_cases hk : k = k'
      · subst hk
        rw [Function.update_self, List.mem_cons] at ha
        rcases ha with rfl | ha
        · exact push_mem_reachSyms M eOut hq v
        · exact hcfg k a ha
      · rw [Function.update_of_ne hk] at ha
        exact hcfg k a ha
    | peek k' f q' => exact hcfg
    | pop k' f q' =>
      intro k a ha
      simp only [microStep] at ha
      by_cases hk : k = k'
      · subst hk
        rw [Function.update_self] at ha
        exact hcfg k a (List.mem_of_mem_tail ha)
      · rw [Function.update_of_ne hk] at ha
        exact hcfg k a ha
    | load a q' => exact hcfg
    | branch f q₁ q₂ =>
      intro k a ha
      simp only [microStep] at ha
      split_ifs at ha <;> exact hcfg k a ha
    | goto f => exact hcfg
    | halt => exact hcfg

lemma microStep_mem_reachSyms (eOut : Bool → M.Γ M.k₁) (s : List (M.Γ M.k₀)) (t : ℕ) :
    ∀ k a, a ∈ (((microStep M)^[t] (liftCfg M (initList M s))).stk k) →
      a ∈ reachSyms M eOut k := by
  induction t with
  | zero =>
    intro k a ha
    exact init_mem_reachSyms M eOut s k a ha
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact microStep_mem_reachSyms_step M eOut _ ih

end MicroStep
section CookLevin

open scoped Classical

variable (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)

noncomputable def nC : ℕ :=
  letI := M.ΛFin
  letI := M.σFin
  Fintype.card (Ctrl M)

noncomputable def eC : Ctrl M ≃ Fin (nC M) :=
  letI := M.ΛFin
  letI := M.σFin
  Fintype.equivFin (Ctrl M)

noncomputable def nK : ℕ :=
  letI := M.kFin
  Fintype.card M.K

noncomputable def eK : M.K ≃ Fin (nK M) :=
  letI := M.kFin
  Fintype.equivFin M.K

abbrev Sym (k : M.K) := { a : M.Γ k // a ∈ reachSyms M eOut.invFun k }

noncomputable def eS (k : M.K) : Sym M eOut k ≃ Fin (Fintype.card (Sym M eOut k)) :=
  Fintype.equivFin (Sym M eOut k)

noncomputable def symMax : ℕ :=
  letI := M.kFin
  1 + Finset.univ.sup (fun k : M.K => Fintype.card (Sym M eOut k))

lemma symMax_pos : 1 ≤ symMax M eOut := by
  unfold symMax; omega

noncomputable def symCode (k : M.K) : Option (M.Γ k) → ℕ
  | none => 0
  | some a =>
    if h : a ∈ reachSyms M eOut.invFun k then
      1 + (eS M eOut k ⟨a, h⟩).val
    else 0

lemma symCode_lt (k : M.K) (o : Option (M.Γ k)) : symCode M eOut k o < symMax M eOut := by
  let _ := M.kFin
  cases o with
  | none =>
    simp only [symCode]
    have := symMax_pos M eOut
    omega
  | some a =>
    simp only [symCode]
    split_ifs with h
    · have hlt : (eS M eOut k ⟨a, h⟩).val < Fintype.card (Sym M eOut k) := (eS M eOut k ⟨a, h⟩).isLt
      have hsup : Fintype.card (Sym M eOut k) ≤
          Finset.univ.sup (fun k' : M.K => Fintype.card (Sym M eOut k')) :=
        Finset.le_sup (f := fun k' : M.K => Fintype.card (Sym M eOut k')) (Finset.mem_univ k)
      unfold symMax
      omega
    · have := symMax_pos M eOut
      omega

lemma symCode_inj {k : M.K} {o₁ o₂ : Option (M.Γ k)}
    (h1 : ∀ a, o₁ = some a → a ∈ reachSyms M eOut.invFun k)
    (h2 : ∀ a, o₂ = some a → a ∈ reachSyms M eOut.invFun k)
    (heq : symCode M eOut k o₁ = symCode M eOut k o₂) : o₁ = o₂ := by
  cases o₁ with
  | none =>
    cases o₂ with
    | none => rfl
    | some a₂ =>
      have ha₂ := h2 a₂ rfl
      dsimp only [symCode] at heq
      rw [dif_pos ha₂] at heq
      omega
  | some a₁ =>
    cases o₂ with
    | none =>
      have ha₁ := h1 a₁ rfl
      dsimp only [symCode] at heq
      rw [dif_pos ha₁] at heq
      omega
    | some a₂ =>
      have ha₁ := h1 a₁ rfl
      have ha₂ := h2 a₂ rfl
      dsimp only [symCode] at heq
      rw [dif_pos ha₁, dif_pos ha₂] at heq
      have hfin : eS M eOut k ⟨a₁, ha₁⟩ = eS M eOut k ⟨a₂, ha₂⟩ := Fin.ext (by omega)
      have hsub : (⟨a₁, ha₁⟩ : Sym M eOut k) = ⟨a₂, ha₂⟩ := (eS M eOut k).injective hfin
      exact congrArg some (congrArg Subtype.val hsub)

noncomputable def codeIn (b : Bool) : ℕ :=
  symCode M eOut M.k₀ (some (eIn.invFun b))

noncomputable def codeOutFalse : ℕ :=
  symCode M eOut M.k₁ (some (eOut.invFun false))

noncomputable def codeOutTrue : ℕ :=
  symCode M eOut M.k₁ (some (eOut.invFun true))

lemma codeOutFalse_ne_codeOutTrue : codeOutFalse M eOut ≠ codeOutTrue M eOut := by
  intro heq
  have h1 : ∀ a, some (eOut.invFun false) = some a → a ∈ reachSyms M eOut.invFun M.k₁ := by
    rintro a h; cases Option.some.inj h; exact out_mem_reachSyms M eOut.invFun false
  have h2 : ∀ a, some (eOut.invFun true) = some a → a ∈ reachSyms M eOut.invFun M.k₁ := by
    rintro a h; cases Option.some.inj h; exact out_mem_reachSyms M eOut.invFun true
  have hs := symCode_inj M eOut h1 h2 heq
  have hf : eOut.invFun false = eOut.invFun true := Option.some.inj hs
  have hb : false = true := eOut.symm.injective hf
  exact Bool.false_ne_true hb

noncomputable def c₀Ctrl : Ctrl M := (some ⟨M.m M.main, label_mem M M.main⟩, M.initialState)

inductive CtrlTrans (M : FinTM2) where
  | fixed (c' : Ctrl M)
  | readTop (k : M.K) (nextOf : Option (M.Γ k) → Ctrl M)

inductive StkAct where
  | unchanged
  | pushed (aPush : ℕ)
  | popped

noncomputable def ctrlTransOf (c : Ctrl M) : CtrlTrans M :=
  match c with
  | (none, v) => .fixed (none, v)
  | (some ⟨.push _ _ q', hq⟩, v) => .fixed (some ⟨q', child_mem_push M hq⟩, v)
  | (some ⟨.peek k f q', hq⟩, v) => .readTop k (fun o => (some ⟨q', child_mem_peek M hq⟩, f v o))
  | (some ⟨.pop k f q', hq⟩, v) => .readTop k (fun o => (some ⟨q', child_mem_pop M hq⟩, f v o))
  | (some ⟨.load a q', hq⟩, v) => .fixed (some ⟨q', child_mem_load M hq⟩, a v)
  | (some ⟨.branch f q₁ q₂, hq⟩, v) =>
      .fixed (if f v then (some ⟨q₁, child_mem_branch₁ M hq⟩, v)
                     else (some ⟨q₂, child_mem_branch₂ M hq⟩, v))
  | (some ⟨.goto f, _⟩, v) => .fixed (some ⟨M.m (f v), label_mem M (f v)⟩, v)
  | (some ⟨.halt, _⟩, v) => .fixed (none, v)

noncomputable def stkActOf (c : Ctrl M) (k : M.K) : StkAct :=
  match c with
  | (some ⟨.push k' f _, _⟩, v) =>
      if h : k' = k then .pushed (symCode M eOut k (some (h ▸ f v))) else .unchanged
  | (some ⟨.pop k' _ _, _⟩, _) =>
      if k' = k then .popped else .unchanged
  | _ => .unchanged

lemma microStep_ctrl_fixed (cfg : MCfg M) {c' : Ctrl M}
    (h : ctrlTransOf M cfg.ctrl = .fixed c') :
    (microStep M cfg).ctrl = c' := by
  rcases cfg with ⟨⟨_ | ⟨q, hq⟩, v⟩, S⟩
  · simp [ctrlTransOf] at h; subst h; rfl
  · cases q with
    | push k f q' => simp [ctrlTransOf] at h; subst h; rfl
    | peek k f q' => simp [ctrlTransOf] at h
    | pop k f q' => simp [ctrlTransOf] at h
    | load a q' => simp [ctrlTransOf] at h; subst h; rfl
    | branch f q₁ q₂ =>
      simp only [ctrlTransOf, CtrlTrans.fixed.injEq] at h
      subst h
      simp only [microStep]
      split_ifs <;> rfl
    | goto f => simp [ctrlTransOf] at h; subst h; rfl
    | halt => simp [ctrlTransOf] at h; subst h; rfl

lemma microStep_ctrl_readTop (cfg : MCfg M) {k : M.K} {nextOf : Option (M.Γ k) → Ctrl M}
    (h : ctrlTransOf M cfg.ctrl = .readTop k nextOf) :
    (microStep M cfg).ctrl = nextOf (cfg.stk k)[0]? := by
  rcases cfg with ⟨⟨_ | ⟨q, hq⟩, v⟩, S⟩
  · simp [ctrlTransOf] at h
  · cases q with
    | push k' f q' => simp [ctrlTransOf] at h
    | peek k' f q' =>
      simp only [ctrlTransOf] at h
      cases h
      have hhead : (S k).head? = (S k)[0]? := by cases S k <;> rfl
      simp [microStep, hhead]
    | pop k' f q' =>
      simp only [ctrlTransOf] at h
      cases h
      have hhead : (S k).head? = (S k)[0]? := by cases S k <;> rfl
      simp [microStep, hhead]
    | load a q' => simp [ctrlTransOf] at h
    | branch f q₁ q₂ => simp [ctrlTransOf] at h
    | goto f => simp [ctrlTransOf] at h
    | halt => simp [ctrlTransOf] at h

lemma microStep_stk_unchanged (cfg : MCfg M) (k : M.K)
    (h : stkActOf M eOut cfg.ctrl k = .unchanged) :
    (microStep M cfg).stk k = cfg.stk k := by
  rcases cfg with ⟨⟨_ | ⟨q, hq⟩, v⟩, S⟩
  · rfl
  · cases q with
    | push k' f q' =>
      simp only [stkActOf] at h
      split_ifs at h with hk
      simp only [microStep]
      exact Function.update_of_ne (Ne.symm hk) _ _
    | peek k' f q' => rfl
    | pop k' f q' =>
      simp only [stkActOf] at h
      split_ifs at h with hk
      simp only [microStep]
      exact Function.update_of_ne (Ne.symm hk) _ _
    | load a q' => rfl
    | branch f q₁ q₂ =>
      simp only [microStep]
      split_ifs <;> rfl
    | goto f => rfl
    | halt => rfl

lemma microStep_stk_pushed (cfg : MCfg M) (k : M.K) {aPush : ℕ}
    (h : stkActOf M eOut cfg.ctrl k = .pushed aPush) :
    symCode M eOut k (((microStep M cfg).stk k)[0]?) = aPush ∧
      ∀ j : ℕ, ((microStep M cfg).stk k)[j + 1]? = (cfg.stk k)[j]? := by
  rcases cfg with ⟨⟨_ | ⟨q, hq⟩, v⟩, S⟩
  · simp [stkActOf] at h
  · cases q with
    | push k' f q' =>
      simp only [stkActOf] at h
      split_ifs at h with hk
      subst hk
      cases h
      simp [microStep]
    | peek _ _ _ => simp [stkActOf] at h
    | pop _ _ _ =>
      simp only [stkActOf] at h
      split_ifs at h
    | load _ _ => simp [stkActOf] at h
    | branch _ _ _ => simp [stkActOf] at h
    | goto _ => simp [stkActOf] at h
    | halt => simp [stkActOf] at h

lemma microStep_stk_popped (cfg : MCfg M) (k : M.K)
    (h : stkActOf M eOut cfg.ctrl k = .popped) :
    ∀ j : ℕ, ((microStep M cfg).stk k)[j]? = (cfg.stk k)[j + 1]? := by
  rcases cfg with ⟨⟨_ | ⟨q, hq⟩, v⟩, S⟩
  · simp [stkActOf] at h
  · cases q with
    | push _ _ _ =>
      simp only [stkActOf] at h
      split_ifs at h
    | peek _ _ _ => simp [stkActOf] at h
    | pop k' f q' =>
      simp only [stkActOf] at h
      split_ifs at h with hk
      subst hk
      intro j
      simp only [microStep, Function.update_self]
      cases S k' <;> simp
    | load _ _ => simp [stkActOf] at h
    | branch _ _ _ => simp [stkActOf] at h
    | goto _ => simp [stkActOf] at h
    | halt => simp [stkActOf] at h
noncomputable def optSymList (k : M.K) : List (Option (M.Γ k)) :=
  none :: (List.finRange (Fintype.card (Sym M eOut k))).map fun i => some ((eS M eOut k).symm i).val

lemma mem_optSymList {k : M.K} {o : Option (M.Γ k)}
    (ho : ∀ a, o = some a → a ∈ reachSyms M eOut.invFun k) :
    o ∈ optSymList M eOut k := by
  cases o with
  | none => simp [optSymList]
  | some a =>
    have ha := ho a rfl
    simp only [optSymList, List.mem_cons, List.mem_map, List.mem_finRange, true_and]
    right
    refine ⟨eS M eOut k ⟨a, ha⟩, ?_⟩
    simp

end CookLevin
end OMA.CqaPKH3

/-! ## The forward clauses. A genuine run gives a model on all numeric addresses. -/

namespace OMA.CqaPKH3
open OMA.S_cqa_primary_key_dichotomy OMA.R_cqa_primary_key_dichotomy_R1 Query
open scoped Classical
noncomputable section
namespace Cook

def pos (x : ℕ) : CNF := [[(x,true)]]
def neg (x : ℕ) : CNF := [[(x,false)]]
def arrow (x y : ℕ) : CNF := [[(x,false),(y,true)]]
def both (x y z : ℕ) : CNF := [[(x,false),(y,false),(z,true)]]
def choice3 (x y z : ℕ) : CNF := [[(x,true),(y,true),(z,true)]]

variable {v : ℕ → Bool} {x y z : ℕ}
lemma hpos : Holds v (pos x) ↔ v x = true := by simp [Holds,pos]
lemma hneg : Holds v (neg x) ↔ v x = false := by simp [Holds,neg]
lemma harr : Holds v (arrow x y) ↔ (v x = true → v y = true) := by
  cases a : v x <;> simp [Holds,arrow,exists_or,a]
lemma hboth : Holds v (both x y z) ↔ (v x = true → v y = true → v z = true) := by
  cases a : v x <;> cases b : v y <;> simp [Holds,both,exists_or,a,b]
lemma hch : Holds v (choice3 x y z) ↔ (v x = true ∨ v y = true ∨ v z = true) := by
  simp [Holds,choice3,exists_or]
lemma happ {C D} : Holds v (C ++ D) ↔ Holds v C ∧ Holds v D := by
  simp [Holds,or_imp,forall_and]
lemma hflat {A : Type} {l : List A} {f : A → CNF} :
    Holds v (l.flatMap f) ↔ ∀ a ∈ l, Holds v (f a) := by
  constructor
  · exact fun h a ha c hc => h c (List.mem_flatMap.mpr ⟨a,ha,hc⟩)
  intro h c hc
  obtain ⟨a,ha,hh⟩ := List.mem_flatMap.mp hc
  exact h a ha c hh
lemma hrng {n : ℕ} {f : ℕ → CNF} :
    Holds v ((List.range n).flatMap f) ↔ ∀ i < n, Holds v (f i) := by
  simp only [hflat,List.mem_range]

end Cook
namespace Cook
open Turing Computability
variable (M : FinTM2) (e : M.Γ M.k₀ ≃ Bool) (o : M.Γ M.k₁ ≃ Bool)
def pc (t : ℕ) (c : Ctrl M) := pack t (pack 0 (eC M c).val)
def cell (t : ℕ) (k : M.K) (j a : ℕ) := pack t (pack ((eK M k).val+1) (pack j a))
def sym (r : MCfg M) (k : M.K) (j : ℕ) := symCode M o k ((r.stk k)[j]?)
def exactV (q : ℕ → MCfg M) (x : ℕ) : Bool := decide
  (∃ t, pc M t (q t).ctrl = x ∨ ∃ k j, cell M t k j (sym M o (q t) k j) = x)

lemma epc (q : ℕ → MCfg M) (t c) :
    exactV M o q (pc M t c) = true ↔ (q t).ctrl = c := by
  simp [exactV,pc,cell,unpack,Fin.val_inj]
lemma ecell (q : ℕ → MCfg M) (t k j a) :
    exactV M o q (cell M t k j a) = true ↔ sym M o (q t) k j = a := by
  simp [exactV,pc,cell,unpack,Fin.val_inj]
def Seen (q : ℕ → MCfg M) := ∀ t k (j : ℕ) a,
  ((q t).stk k)[j]? = some a → a ∈ reachSyms M o.invFun k
def Known (v : ℕ → Bool) (T t : ℕ) (r : MCfg M) :=
  v (pc M t r.ctrl) = true ∧ ∀ k j, j+t ≤ T → v (cell M t k j (sym M o r k j)) = true

def ctrlF (c : Ctrl M) (t : ℕ) : CNF :=
  match ctrlTransOf M c with
  | .fixed d => arrow (pc M t c) (pc M (t+1) d)
  | .readTop k f => (optSymList M o k).flatMap fun a =>
      both (pc M t c) (cell M t k 0 (symCode M o k a)) (pc M (t+1) (f a))

def shift (c : Ctrl M) (k : M.K) (u w : ℕ) (js : List ℕ) (t : ℕ) :=
  (List.range (symMax M o)).flatMap fun a => js.flatMap fun j =>
    both (pc M t c) (cell M t k (j+u) a) (cell M (t+1) k (j+w) a)
def stkF (c : Ctrl M) (k : M.K) (js : List ℕ) (t : ℕ) : CNF :=
  match stkActOf M o c k with
  | .unchanged => shift M o c k 0 0 js t
  | .pushed a => arrow (pc M t c) (cell M (t+1) k 0 a) ++ shift M o c k 0 1 js t
  | .popped => shift M o c k 1 0 js t

def controls := (List.finRange (nC M)).map (eC M).symm
def tapes := (List.finRange (nK M)).map (eK M).symm
lemma mc (c) : c ∈ controls M :=
  List.mem_map.mpr ⟨_,List.mem_finRange (eC M c),(eC M).symm_apply_apply c⟩
lemma mk (k) : k ∈ tapes M :=
  List.mem_map.mpr ⟨_,List.mem_finRange (eK M k),(eK M).symm_apply_apply k⟩
def transitions (T : ℕ) : CNF :=
  (controls M).flatMap fun c => (List.range T).flatMap fun t =>
    ctrlF M o c t ++ (tapes M).flatMap fun k => stkF M o c k (List.range (T+1)) t

lemma optSeen (k : M.K) {a} (h : a ∈ optSymList M o k) :
    ∀ b, a = some b → b ∈ reachSyms M o.invFun k := by
  rcases List.mem_cons.mp h with rfl|h
  · intro b e; cases e
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  rintro b e
  cases e
  exact ((eS M o k).symm i).property

lemma ctrlTrue (q : ℕ → MCfg M) (seen : Seen M o q)
    (step : ∀ t, q (t+1) = microStep M (q t)) (c t) :
    Holds (exactV M o q) (ctrlF M o c t) := by
  unfold ctrlF
  cases h : ctrlTransOf M c with
  | fixed d =>
    rw [harr,epc,epc]
    rintro rfl
    rw [step,microStep_ctrl_fixed M _ h]
  | readTop k f =>
    rw [hflat]
    intro a ha
    rw [hboth,epc,ecell,epc]
    rintro rfl e
    have eq := symCode_inj M o (seen t k 0) (optSeen M o k ha) e
    rw [step,microStep_ctrl_readTop M _ h,eq]

lemma stkTrue (q : ℕ → MCfg M) (step : ∀ t, q (t+1) = microStep M (q t))
    (c k js t) : Holds (exactV M o q) (stkF M o c k js t) := by
  have tr (u w : ℕ) (h : (q t).ctrl = c → ∀ j,
      ((microStep M (q t)).stk k)[j+w]? = ((q t).stk k)[j+u]?) :
      Holds (exactV M o q) (shift M o c k u w js t) := by
    rw [shift,hflat]
    intro a _
    rw [hflat]
    intro j _
    rw [hboth,epc,ecell,ecell]
    intro eq val
    rw [step,sym,h eq]
    exact val
  unfold stkF
  cases h : stkActOf M o c k with
  | unchanged =>
    apply tr
    rintro rfl j
    rw [microStep_stk_unchanged M o _ _ h]
  | pushed a =>
    rw [happ,harr,epc,ecell]
    constructor
    · rintro rfl
      rw [step]
      exact (microStep_stk_pushed M o _ _ h).1
    apply tr
    rintro rfl
    exact (microStep_stk_pushed M o _ _ h).2
  | popped =>
    apply tr
    rintro rfl
    exact microStep_stk_popped M o _ _ h

lemma transTrue (q : ℕ → MCfg M) (seen : Seen M o q)
    (step : ∀ t, q (t+1) = microStep M (q t)) (T) :
    Holds (exactV M o q) (transitions M o T) := by
  rw [transitions,hflat]
  intro c _
  rw [hrng]
  intro t _
  rw [happ,hflat]
  exact ⟨ctrlTrue M o q seen step c t,fun k _ => stkTrue M o q step c k _ t⟩
end Cook
end
end OMA.CqaPKH3

/-! ## A model contains the actual cells j at time t whenever j + t ≤ T. A pop uses one more cell at the previous time. -/

namespace OMA.CqaPKH3
open OMA.S_cqa_primary_key_dichotomy OMA.R_cqa_primary_key_dichotomy_R1 Query
open scoped Classical
noncomputable section
namespace Cook
open Turing Computability
variable (M : FinTM2) (e : M.Γ M.k₀ ≃ Bool) (o : M.Γ M.k₁ ≃ Bool)
variable {T t : ℕ} {v : ℕ → Bool}

lemma carry {r : MCfg M} (now : Known M o v T t r) (k : M.K) (u w : ℕ)
    (move : Holds v (shift M o r.ctrl k u w (List.range (T+1)) t))
    (j : ℕ) (h : j+u+t ≤ T)
    (eq : ((microStep M r).stk k)[j+w]? = (r.stk k)[j+u]?) :
    v (cell M (t+1) k (j+w) (sym M o (microStep M r) k (j+w))) = true := by
  have f := hrng.mp (hrng.mp move _ (symCode_lt M o k ((r.stk k)[j+u]?))) j (by omega)
  rw [sym,eq]
  exact hboth.mp f now.1 (now.2 k _ h)

lemma forward (q : ℕ → MCfg M) (seen : Seen M o q)
    (step : ∀ t, q (t+1) = microStep M (q t))
    (h : Holds v (transitions M o T)) (start : Known M o v T 0 (q 0)) :
    ∀ t ≤ T, Known M o v T t (q t) := by
  intro t
  induction t with
  | zero => exact fun _ => start
  | succ t ih =>
    intro b
    have now := ih (by omega)
    obtain ⟨c,d⟩ := happ.mp (hrng.mp (hflat.mp h _ (mc M (q t).ctrl)) t b)
    rw [step]
    constructor
    · unfold ctrlF at c
      cases z : ctrlTransOf M (q t).ctrl with
      | fixed a =>
        rw [z] at c
        rw [microStep_ctrl_fixed M _ z]
        exact harr.mp c now.1
      | readTop k f =>
        rw [z] at c
        rw [microStep_ctrl_readTop M _ z]
        exact hboth.mp (hflat.mp c _ (mem_optSymList M o (seen t k 0))) now.1
          (now.2 k 0 (by omega))
    intro k j hj
    have s := hflat.mp d _ (mk M k)
    unfold stkF at s
    cases z : stkActOf M o (q t).ctrl k with
    | unchanged =>
      rw [z] at s
      exact carry M o now k 0 0 s j (by omega) (by rw [microStep_stk_unchanged M o _ _ z])
    | popped =>
      rw [z] at s
      exact carry M o now k 1 0 s j (by omega) (microStep_stk_popped M o _ _ z j)
    | pushed a =>
      rw [z] at s
      obtain ⟨z0,zs⟩ := microStep_stk_pushed M o _ _ z
      obtain ⟨f,g⟩ := happ.mp s
      cases j with
      | zero =>
        rw [sym,z0]
        exact harr.mp f now.1
      | succ j => exact carry M o now k 0 1 g j (by omega) (zs j)

def run (w : Word) (t : ℕ) :=
  (microStep M)^[t] (liftCfg M (initList M (w.map e.invFun)))
lemma runSeen (w) : Seen M o (run M e w) :=
  fun t k _ a h => microStep_mem_reachSyms M o.invFun (w.map e.invFun) t k a (List.mem_of_getElem? h)
lemma runStep (w t) : run M e w (t+1) = microStep M (run M e w t) :=
  Function.iterate_succ_apply' ..
lemma runOther (w) (k : M.K) (ne : k ≠ M.k₀) (j : ℕ) :
    sym M o (run M e w 0) k j = 0 := by
  simp [run,sym,liftCfg,initList,ne,symCode]
def optCode (b : Option Bool) := symCode M o M.k₀ (b.map e.invFun)
lemma runStart (w) (j : ℕ) :
    sym M o (run M e w 0) M.k₀ j = optCode M e o (w[j]?) := by
  simp [run,sym,liftCfg,initList,optCode]
end Cook
end
end OMA.CqaPKH3

/-! ## Free input cells permit bits or blank. Propagating blank gives precisely a certificate of length at most P, even in a model with extra positive facts. -/

namespace OMA.CqaPKH3
open OMA.S_cqa_primary_key_dichotomy OMA.R_cqa_primary_key_dichotomy_R1 Query
open scoped Classical
noncomputable section
namespace Cook

lemma extract (P T : ℕ) (B : ℕ → Option Bool → Prop)
    (pick : ∀ i < P, B i none ∨ B i (some false) ∨ B i (some true))
    (pad : ∀ i < P, B i none → B (i+1) none)
    (rest : ∀ j ≤ T, B (P+j) none) :
    ∃ c : Word, c.length ≤ P ∧ ∀ i ≤ P+T, B i ((c)[i]?) := by
  induction P generalizing B with
  | zero =>
    refine ⟨[],le_rfl,fun i h => ?_⟩
    simpa using rest i (by simpa using h)
  | succ p ih =>
    have tail (b : Bool) (hb : B 0 (some b)) :
        ∃ c : Word, c.length ≤ p+1 ∧ ∀ i ≤ p+1+T, B i ((c)[i]?) := by
      obtain ⟨c,h,g⟩ := ih (fun i => B (i+1)) (fun i hi => pick _ (by omega))
        (fun i hi => pad _ (by omega)) (fun j hj => by
          rw [show p+j+1 = p+1+j by omega]; exact rest j hj)
      refine ⟨b::c,Nat.succ_le_succ h,fun i hi => ?_⟩
      cases i with
      | zero => exact hb
      | succ i => exact g _ (by omega)
    rcases pick 0 (by omega) with h|h|h
    · refine ⟨[],Nat.zero_le _,fun i hi => ?_⟩
      rw [List.getElem?_nil]
      by_cases u : i < p+1
      · clear hi
        induction i with
        | zero => exact h
        | succ i z => exact pad i (by omega) (z (by omega))
      convert rest (i-(p+1)) (by omega) using 1
      omega
    · exact tail _ h
    · exact tail _ h

def lead (w : Word) := w.flatMap (fun b => [true,b]) ++ [false]
lemma paired (w c : Word) : pairEnc w c = lead w ++ c := by simp [pairEnc,lead]
lemma leadLen (w : Word) : (lead w).length = 2*w.length+1 := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [show lead (b::w) = true :: b :: lead w by simp [lead]]
    simp only [List.length_cons,ih]
    omega

end Cook
namespace Cook
open Turing Computability
variable (M : FinTM2) (e : M.Γ M.k₀ ≃ Bool) (o : M.Γ M.k₁ ≃ Bool)

def input (j : ℕ) (b : Option Bool) := cell M 0 M.k₀ j (optCode M e o b)
def free (j : ℕ) := choice3 (input M e o j none) (input M e o j (some false))
    (input M e o j (some true)) ++ arrow (input M e o j none) (input M e o (j+1) none)
def initial (w : Word) (P T : ℕ) : CNF :=
  pos (pc M 0 (c₀Ctrl M)) ++
  ((tapes M).filter (fun k => decide (k ≠ M.k₀))).flatMap
    (fun k => (List.range (T+1)).flatMap (fun j => pos (cell M 0 k j 0))) ++
  (List.range w.length).flatMap (fun j => pos (input M e o j (some (atIdx false w j)))) ++
  (List.range P).flatMap (fun j => free M e o (w.length+j)) ++
  (List.range (T+1)).flatMap (fun i => pos (input M e o (w.length+(P+i)) none))

lemma startKnown {w P T v} (h : Holds v (initial M e o w P T)) :
    ∃ c : Word, c.length ≤ P ∧ Known M o v T 0 (run M e (w ++ c) 0) := by
  simp only [initial,happ,hpos] at h
  obtain ⟨⟨⟨⟨ctrl,st⟩,pre⟩,a⟩,b⟩ := h
  let B (j : ℕ) (s : Option Bool) := v (input M e o (w.length+j) s) = true
  obtain ⟨c,hc,vals⟩ := extract P T B
    (fun j hj => hch.mp (happ.mp (hrng.mp a j hj)).1)
    (fun j hj => by
      dsimp only [B]
      rw [← Nat.add_assoc]
      exact harr.mp (happ.mp (hrng.mp a j hj)).2)
    (fun i hi => hpos.mp (hrng.mp b i (by omega)))
  refine ⟨c,hc,ctrl,fun k j hj => ?_⟩
  by_cases d : k = M.k₀
  · subst k
    rw [runStart]
    by_cases u : j < w.length
    · rw [List.getElem?_append_left u,List.getElem?_eq_getElem u]
      simpa only [input,atIdx,List.getElem?_eq_getElem u,Option.getD_some] using hpos.mp (hrng.mp pre j u)
    rw [List.getElem?_append_right (by omega)]
    have r := vals (j-w.length) (by omega)
    dsimp only [B,input] at r
    rwa [Nat.add_sub_of_le (le_of_not_gt u)] at r
  rw [runOther M e o _ _ d]
  exact hpos.mp (hrng.mp (hflat.mp st k (List.mem_filter.mpr
    ⟨mk M _,decide_eq_true d⟩)) j (by omega))

lemma initTrue (w c : Word) (P T : ℕ) (hc : c.length ≤ P) :
    Holds (exactV M o (run M e (w ++ c))) (initial M e o w P T) := by
  have val (j) (b) : exactV M o (run M e (w ++ c)) (input M e o (w.length+j) b) = true
      ↔ optCode M e o ((c)[j]?) = optCode M e o b := by
    rw [input,ecell,runStart,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
  simp only [initial,happ,hpos,epc]
  refine ⟨⟨⟨⟨rfl,?_⟩,?_⟩,?_⟩,?_⟩
  · rw [hflat]
    intro k hk
    rw [hrng]
    intro j _
    rw [hpos,ecell,runOther M e o _ _ (of_decide_eq_true (List.mem_filter.mp hk).2)]
  · rw [hrng]
    intro j hj
    rw [hpos,input,ecell,runStart,List.getElem?_append_left hj,List.getElem?_eq_getElem hj,
      atIdx,List.getElem?_eq_getElem hj]
    rfl
  · rw [hrng]
    intro j _
    rw [free,happ,hch,harr]
    constructor
    · rw [val,val,val]
      cases (c)[j]? with
      | none => exact .inl rfl
      | some x => cases x <;> simp
    rw [Nat.add_assoc,val,val]
    intro eq
    have nil : (c)[j]? = none := by
      cases d : (c)[j]? with
      | none => rfl
      | some x =>
        rw [d] at eq
        have reach : e.invFun x ∈ reachSyms M o.invFun M.k₀ := by
          unfold reachSyms
          simp
        have no := symCode_inj M o (k := M.k₀) (o₁ := some (e.invFun x)) (o₂ := none)
          (by rintro _ e'; cases e'; exact reach) (by simp) eq
        cases no
    rw [List.getElem?_eq_none (Nat.le_succ_of_le (List.getElem?_eq_none_iff.mp nil))]
  rw [hrng]
  intro j _
  rw [hpos,val,List.getElem?_eq_none (by omega)]
end Cook
end
end OMA.CqaPKH3

/-! ## Polynomial-time generation of every group of clauses -/

namespace OMA.CqaPKH3
open OMA.S_cqa_primary_key_dichotomy OMA.R_cqa_primary_key_dichotomy_R1 Query
open scoped Classical
noncomputable section
open PT PT.BitstringEncoding PT.PolyTimeLib PT.PolyTimeRatLib PT.ComplexityTheory
open PT.ComplexityTheory.IsPolyTime
namespace Cook
open Turing Computability
variable (M : FinTM2) (e : M.Γ M.k₀ ≃ Bool) (o : M.Γ M.k₁ ≃ Bool)
variable {A : Type} [BitstringEncoding A] {x y z : A → ℕ}

lemma pp (h : IsPolyTime x) : IsPolyTime (fun w => pos (x w)) :=
  (h.pair (kc true)).one.one
lemma np (h : IsPolyTime x) : IsPolyTime (fun w => neg (x w)) :=
  (h.pair (kc false)).one.one
lemma ap (h : IsPolyTime x) (l : IsPolyTime y) :
    IsPolyTime (fun w => arrow (x w) (y w)) :=
  ((h.pair (kc false)).cons (l.pair (kc true)).one).one
lemma bp (h : IsPolyTime x) (l : IsPolyTime y) (r : IsPolyTime z) :
    IsPolyTime (fun w => both (x w) (y w) (z w)) :=
  ((h.pair (kc false)).cons ((l.pair (kc false)).cons (r.pair (kc true)).one)).one
lemma cp (h : IsPolyTime x) (l : IsPolyTime y) (r : IsPolyTime z) :
    IsPolyTime (fun w => choice3 (x w) (y w) (z w)) :=
  ((h.pair (kc true)).cons ((l.pair (kc true)).cons (r.pair (kc true)).one)).one
lemma pcP (c) (h : IsPolyTime x) : IsPolyTime (fun w => pc M (x w) c) :=
  h.pk (kc _)
lemma cellP (k) (h : IsPolyTime x) (l : IsPolyTime y) (r : IsPolyTime z) :
    IsPolyTime (fun w => cell M (x w) k (y w) (z w)) :=
  h.pk ((kc _).pk (l.pk r))
lemma inputP (b) (h : IsPolyTime x) :
    IsPolyTime (fun w => input M e o (x w) b) :=
  cellP M _ (kc 0) h (kc _)
lemma freeP : IsPolyTime (free M e o) :=
  (cp (inputP M e o _ xx) (inputP M e o _ xx) (inputP M e o _ xx)).cat
    (ap (inputP M e o _ xx) (inputP M e o _ (xx.add (kc 1))))
lemma ctrlP (c) : IsPolyTime (ctrlF M o c) := by
  unfold ctrlF
  cases ctrlTransOf M c with
  | fixed d => exact ap (pcP M c xx) (pcP M d (xx.add (kc 1)))
  | readTop k f =>
    apply fixed
    intro i
    exact bp (pcP M c xx) (cellP M k xx (kc 0) (kc _)) (pcP M (f i) (xx.add (kc 1)))

lemma shiftP (c k u d) {js : A → List ℕ} (h : IsPolyTime js) (a : IsPolyTime x) :
    IsPolyTime (fun w => shift M o c k u d (js w) (x w)) := by
  unfold shift
  apply fixed
  intro i
  apply bindL
  · exact h
  have t := (isPolyTime_fst (α := A) (β := ℕ)).pre a
  have j := isPolyTime_snd (α := A) (β := ℕ)
  exact bp (pcP M c t) (cellP M k t (j.add (kc u)) (kc i))
    (cellP M k (t.add (kc 1)) (j.add (kc d)) (kc i))

lemma stkP (c k) {js : A → List ℕ} (h : IsPolyTime js) (a : IsPolyTime x) :
    IsPolyTime (fun w => stkF M o c k (js w) (x w)) := by
  unfold stkF
  cases stkActOf M o c k with
  | unchanged => exact shiftP M o c k 0 0 h a
  | popped => exact shiftP M o c k 1 0 h a
  | pushed b =>
    exact (ap (pcP M c a) (cellP M k (a.add (kc 1)) (kc 0) (kc b))).cat
      (shiftP M o c k 0 1 h a)

lemma loopS (T : Polynomial ℕ) :
    IsPolyTime (fun w : Word => List.range (T.eval w.length + 1)) := by
  simpa only [Polynomial.eval_add,Polynomial.eval_one] using loop (T+1)

lemma transP (T : Polynomial ℕ) :
    IsPolyTime (fun w : Word => transitions M o (T.eval w.length)) := by
  unfold transitions
  apply fixed
  intro c
  apply bindL
  · exact loop T
  apply cat
  · exact isPolyTime_snd.pre (ctrlP M o c)
  apply fixed
  intro k
  exact stkP M o c k (isPolyTime_fst.pre (loopS T)) isPolyTime_snd

lemma leadP : IsPolyTime lead := by
  unfold lead
  apply cat
  · apply bindL
    · exact xx
    exact (kc true).cons isPolyTime_snd.one
  exact kc [false]

lemma valInP : IsPolyTime (fun b : Bool => optCode M e o (some b)) := by
  have q := isPolyTime_ite (xx (A := Bool)) (kc (codeIn M e o true)) (kc (codeIn M e o false))
  convert q using 1
  funext b
  cases b <;> rfl

lemma initP (P T : Polynomial ℕ) :
    IsPolyTime (fun w : Word => initial M e o (lead w) (P.eval w.length) (T.eval w.length)) := by
  have l := (isPolyTime_fst (α := Word) (β := ℕ)).pre leadP
  unfold initial
  apply cat
  · apply cat
    · apply cat
      · apply cat
        · exact kc _
        apply fixed
        intro k
        apply bindL
        · exact loopS T
        exact pp (cellP M k (kc 0) isPolyTime_snd (kc 0))
      apply bindL
      · exact leadP.idx
      exact pp (cellP M _ (kc 0) isPolyTime_snd
        ((l.get false isPolyTime_snd).pre (valInP M e o)))
    apply bindL
    · exact loop P
    exact (l.len.add isPolyTime_snd).pre (freeP M e o)
  apply bindL
  · exact loopS T
  exact pp (inputP M e o none (l.len.add ((isPolyTime_fst.pre (size P)).add isPolyTime_snd)))
end Cook
end
end OMA.CqaPKH3

/-! ## Forbid the false output at the padded halting time. Totality of the verifier turns this negative unit into acceptance. -/

namespace OMA.CqaPKH3
open OMA.S_cqa_primary_key_dichotomy OMA.R_cqa_primary_key_dichotomy_R1 Query
open scoped Classical
noncomputable section
open PT PT.BitstringEncoding PT.PolyTimeLib PT.PolyTimeRatLib PT.ComplexityTheory
open PT.ComplexityTheory.IsPolyTime
namespace Cook
open Turing Computability
variable (M : FinTM2) (e : M.Γ M.k₀ ≃ Bool) (o : M.Γ M.k₁ ≃ Bool)
variable (P Q : Polynomial ℕ)
def ticks := Polynomial.C (maxDepth M) *
  Q.comp (Polynomial.C 2 * Polynomial.X + 1 + P)

def cook (w : Word) :=
  let T := (ticks M P Q).eval w.length
  initial M e o (lead w) (P.eval w.length) T ++
    transitions M o T ++ neg (cell M T M.k₁ 0 (codeOutFalse M o))

lemma cookP : IsPolyTime (cook M e o P Q) :=
  ((initP M e o P (ticks M P Q)).cat (transP M o (ticks M P Q))).cat
    (np (cellP M M.k₁ (size (ticks M P Q)) (kc 0) (kc _)))

variable (V : Word → Bool) (cert : ∀ w : Word,
  TM2OutputsInTime M (w.map e.invFun) (some [o.invFun (V w)]) (Q.eval w.length))
include cert

lemma terminal (w c : Word) (hc : c.length ≤ P.eval w.length) :
    sym M o (run M e (lead w ++ c) ((ticks M P Q).eval w.length)) M.k₁ 0 =
      symCode M o M.k₁ (some (o.invFun (V (pairEnc w c)))) := by
  rw [paired]
  let inp := lead w ++ c
  let z := cert inp
  have h : maxDepth M * z.steps ≤ (ticks M P Q).eval w.length := by
    rw [ticks,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_comp]
    refine Nat.mul_le_mul_left _ (z.steps_le_m.trans (poly_eval_mono Q ?_))
    simp only [inp,List.length_append,leadLen,Polynomial.eval_add,Polynomial.eval_mul,
      Polynomial.eval_X,Polynomial.eval_C,Polynomial.eval_one]
    omega
  have stop : run M e inp ((ticks M P Q).eval w.length) =
      liftCfg M (haltList M [o.invFun (V inp)]) :=
    microStep_at_halt M z.evals_in_steps rfl h
  change sym M o (run M e inp _) _ _ = _
  rw [stop]
  simp [sym,liftCfg,haltList,inp]

lemma correct (w : Word) :
    (∃ v, Holds v (cook M e o P Q w)) ↔
    ∃ c : Word, c.length ≤ P.eval w.length ∧ V (pairEnc w c) = true := by
  let T := (ticks M P Q).eval w.length
  constructor
  · rintro ⟨v,h⟩
    obtain ⟨both,z⟩ := happ.mp h
    obtain ⟨init,tr⟩ := happ.mp both
    obtain ⟨c,hc,start⟩ := startKnown M e o init
    have last := forward M o _ (runSeen M e o _) (runStep M e _) tr start T le_rfl
    have k := last.2 M.k₁ 0 (by omega)
    dsimp only [T] at k
    rw [terminal M e o P Q V cert w c hc] at k
    refine ⟨c,hc,?_⟩
    cases d : V (pairEnc w c) with
    | true => rfl
    | false =>
      rw [d] at k
      exact Bool.false_ne_true ((hneg.mp z).symm.trans k) |>.elim
  rintro ⟨c,hc,d⟩
  let q := run M e (lead w ++ c)
  refine ⟨exactV M o q,happ.mpr ⟨happ.mpr ⟨initTrue M e o _ c _ T hc,
    transTrue M o q (runSeen M e o _) (runStep M e _) T⟩,hneg.mpr ?_⟩⟩
  apply Bool.eq_false_iff.mpr
  intro h
  have a := (ecell M o q T M.k₁ 0 (codeOutFalse M o)).mp h
  dsimp only [T,q] at a
  rw [terminal M e o P Q V cert w c hc,d] at a
  exact codeOutFalse_ne_codeOutTrue M o a.symm
end Cook
end
end OMA.CqaPKH3

/-! ## Compose the reductions -/

open OMA.CqaPKH3 OMA.S_cqa_primary_key_dichotomy

theorem OMA.solution : OMA.R_cqa_primary_key_dichotomy_R1.H3 := by
  intro n ar key _ q wt nd
  rintro ⟨D,_,yes,L,start,game⟩ K ⟨P,V,⟨M⟩,spec⟩
  let g : Qry n := ⟨key,q,nd⟩
  obtain ⟨a,b,ab,ba,strong⟩ := g.hardPair (D := D) (L := L) yes start game
  let p : PairQ g := ⟨a,b,ab,ba,strong⟩
  let f := Cook.cook M.tm M.inputAlphabet M.outputAlphabet P M.time
  have pt := Cook.cookP M.tm M.inputAlphabet M.outputAlphabet P M.time
  refine ⟨fun w => encFactList (p.rows (table (f w))),
    PolyBridge.tm2List_of_isPolyTime ((pt.pre tableP).pre p.rowsP),fun w => ?_⟩
  rw [p.transfer (ar := ar) wt (f w),Cook.correct M.tm M.inputAlphabet M.outputAlphabet P
    M.time V M.outputsFun w,← spec]
  exact not_not.symm
