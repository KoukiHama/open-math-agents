import OMAStatements.S_mo_360089_c2

open OMA.S_mo_360089_c2

private abbrev Bits := Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool ×
  Bool × Bool × Bool × Bool × Bool × Bool × Bool

private def edge (bs : Bits) (i j : Fin 6) : Bool :=
  let (a,b,c,d,e,f,g,h,k,l,m,n,p,q,r) := bs
  match min i.val j.val, max i.val j.val with
  | 0,1 => a | 0,2 => b | 0,3 => c | 0,4 => d | 0,5 => e
  | 1,2 => f | 1,3 => g | 1,4 => h | 1,5 => k
  | 2,3 => l | 2,4 => m | 2,5 => n
  | 3,4 => p | 3,5 => q | 4,5 => r
  | _,_ => false

private def bip (i : Fin 6) : Fin 3 ⊕ Fin 3 :=
  if h : i.val < 3 then .inl ⟨i.val,h⟩ else .inr ⟨i.val - 3, by omega⟩

private def pri (i : Fin 6) : Fin 3 × Bool :=
  (⟨i.val % 3, by omega⟩, decide (i.val < 3))

private def be (i j : Fin 6) : Bool :=
  decide (i.val < 3) != decide (j.val < 3)

private def pe (i j : Fin 6) : Bool :=
  if decide (i.val < 3) == decide (j.val < 3) then i != j
  else i.val % 3 == j.val % 3

private def verts := List.finRange 6

private def row (a b c d e : Bool) : Bool :=
  ([a,b,c,d,e].filter id).length == 3

private def reg (bs : Bits) : Bool :=
  let (a,b,c,d,e,f,g,h,k,l,m,n,p,q,r) := bs
  row a b c d e && row a f g h k && row b f l m n &&
    row c g l p q && row d h m p r && row e k n q r

private theorem reg_eq (bs : Bits) :
    reg bs = verts.all (fun i => ((verts.filter fun j => edge bs i j).length == 3)) := by
  rcases bs with ⟨a,b,c,d,e,f,g,h,k,l,m,n,p,q,r⟩
  have hv : verts = [0,1,2,3,4,5] := rfl
  have hf (g : Fin 6 → Bool) : (verts.filter g).length =
      ([g 0,g 1,g 2,g 3,g 4,g 5].filter id).length := by
    have hm : [g 0,g 1,g 2,g 3,g 4,g 5] = verts.map g := by rw [hv]; rfl
    rw [hm, List.filter_map, List.length_map]
    rfl
  conv_rhs => arg 1; rw [hv]
  simp only [reg, row, List.all_cons, List.all_nil, hf]
  change _ = ((([false,a,b,c,d,e].filter id).length == 3) &&
    ((([a,false,f,g,h,k].filter id).length == 3) &&
    ((([b,f,false,l,m,n].filter id).length == 3) &&
    ((([c,g,l,false,p,q].filter id).length == 3) &&
    ((([d,h,m,p,false,r].filter id).length == 3) &&
    ((([e,k,n,q,r,false].filter id).length == 3) && true))))))
  simp [List.filter_cons, Bool.and_assoc]

private def labels (l : List (Fin 6)) (i : Fin 6) : Fin 6 := l[i.val]?.getD 0

private def test (bs : Bits) (f : Fin 6 → Fin 6) (target : Fin 6 → Fin 6 → Bool) : Bool :=
  verts.all fun i => verts.all fun j => edge bs i j == target (f i) (f j)

private def code (bs : Bits) : Nat :=
  let (a,b,c,d,e,f,g,h,k,l,m,n,p,q,r) := bs
  1 * a.toNat + 2 * b.toNat + 4 * c.toNat + 8 * d.toNat + 16 * e.toNat +
  32 * f.toNat + 64 * g.toNat + 128 * h.toNat + 256 * k.toNat + 512 * l.toNat +
  1024 * m.toNat + 2048 * n.toNat + 4096 * p.toNat + 8192 * q.toNat + 16384 * r.toNat

private def witness : Nat → List (Fin 6)
  | 4060 => [5,4,3,2,1,0]
  | 7100 => [5,1,0,3,4,2]
  | 7130 => [5,1,3,0,2,4]
  | 7548 => [5,1,0,4,3,2]
  | 7638 => [5,1,3,2,0,4]
  | 8025 => [5,4,0,1,2,3]
  | 8085 => [5,4,0,2,1,3]
  | 10172 => [5,1,0,3,2,4]
  | 10202 => [5,1,3,0,4,2]
  | 11516 => [5,1,0,4,2,3]
  | 11726 => [5,1,3,2,4,0]
  | 11993 => [5,4,0,1,3,2]
  | 12173 => [5,4,0,2,3,1]
  | 13242 => [5,4,2,3,1,0]
  | 13690 => [5,1,4,0,3,2]
  | 13750 => [5,1,2,3,0,4]
  | 14137 => [5,4,1,0,2,3]
  | 14227 => [5,4,2,0,1,3]
  | 14586 => [5,1,4,0,2,3]
  | 14766 => [5,1,2,3,4,0]
  | 15033 => [5,4,1,0,3,2]
  | 15243 => [5,4,2,0,3,1]
  | 15481 => [5,2,4,3,1,0]
  | 15541 => [5,2,1,3,0,4]
  | 15571 => [5,2,4,0,1,3]
  | 15661 => [5,2,1,3,4,0]
  | 15691 => [5,2,4,0,3,1]
  | 15751 => [5,2,1,0,4,3]
  | 18300 => [5,1,0,2,3,4]
  | 18390 => [5,1,3,4,0,2]
  | 19196 => [5,1,0,2,4,3]
  | 19406 => [5,1,3,4,2,0]
  | 20181 => [5,4,0,3,1,2]
  | 20301 => [5,4,0,3,2,1]
  | 21370 => [5,1,2,0,3,4]
  | 21430 => [5,1,4,3,0,2]
  | 21878 => [5,4,2,1,3,0]
  | 22325 => [5,4,1,2,0,3]
  | 22355 => [5,4,2,1,0,3]
  | 22774 => [5,1,4,2,0,3]
  | 22894 => [5,1,2,4,3,0]
  | 23161 => [5,2,1,0,3,4]
  | 23221 => [5,2,4,1,3,0]
  | 23251 => [5,2,4,1,0,3]
  | 23341 => [5,2,1,4,3,0]
  | 23371 => [5,2,1,4,0,3]
  | 23431 => [5,2,4,3,0,1]
  | 23669 => [5,4,1,3,0,2]
  | 23879 => [5,4,2,3,0,1]
  | 25338 => [5,1,2,0,4,3]
  | 25518 => [5,1,4,3,2,0]
  | 25846 => [5,1,2,4,0,3]
  | 25966 => [5,1,4,2,3,0]
  | 26233 => [5,2,1,0,4,3]
  | 26293 => [5,2,1,4,0,3]
  | 26323 => [5,2,1,4,3,0]
  | 26413 => [5,2,4,1,0,3]
  | 26443 => [5,2,4,1,3,0]
  | 26503 => [5,2,4,3,1,0]
  | 26862 => [5,4,2,1,0,3]
  | 27309 => [5,4,1,2,3,0]
  | 27339 => [5,4,2,1,3,0]
  | 27757 => [5,4,1,3,2,0]
  | 27847 => [5,4,2,3,1,0]
  | 29363 => [5,4,3,0,1,2]
  | 29483 => [5,4,3,0,2,1]
  | 29811 => [5,4,3,1,0,2]
  | 29991 => [5,4,3,2,0,1]
  | 30827 => [5,4,3,1,2,0]
  | 30887 => [5,4,3,2,1,0]
  | _ => []

private def cert (bs : Bits) : Bool :=
  let l := witness (code bs)
  !reg bs || ((l.length == 6) && decide l.Nodup &&
    (test bs (labels l) be || test bs (labels l) pe))

private def both (f : Bool → Bool) : Bool := f false && f true

private theorem both_spec {f : Bool → Bool} (h : both f = true) (b : Bool) :
    f b = true := by
  have hh : f false = true ∧ f true = true := by simpa [both] using h
  cases b
  · exact hh.1
  · exact hh.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem cert_all (a b c d e : Bool) :
    ∀ t : Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool,
      cert (a,b,c,d,e,t) = true := by
  have h : (both fun f => both fun g => both fun h => both fun k => both fun l =>
      both fun m => both fun n => both fun p => both fun q => both fun r =>
        cert (a,b,c,d,e,f,g,h,k,l,m,n,p,q,r)) = true := by
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide +kernel
  rintro ⟨f,g,h',k,l,m,n,p,q,r⟩
  exact both_spec (both_spec (both_spec (both_spec (both_spec (both_spec (both_spec
    (both_spec (both_spec (both_spec h f) g) h') k) l) m) n) p) q) r

local instance : DecidableRel K33.Adj :=
  inferInstanceAs (DecidableRel fun a b : Fin 3 ⊕ Fin 3 =>
    a.isLeft ∧ b.isRight ∨ a.isRight ∧ b.isLeft)

local instance : DecidableRel prism.Adj :=
  inferInstanceAs (DecidableRel fun a b : Fin 3 × Bool =>
    a.1 ≠ b.1 ∧ a.2 = b.2 ∨ a.2 ≠ b.2 ∧ a.1 = b.1)

private theorem exclusive : ¬ Nonempty (K33 ≃g prism) := by
  have noTri : ∀ a b c : Fin 3 ⊕ Fin 3,
      ¬ (K33.Adj a b ∧ K33.Adj b c ∧ K33.Adj c a) := by decide
  rintro ⟨f⟩
  apply noTri (f.symm (0,false)) (f.symm (1,false)) (f.symm (2,false))
  exact ⟨f.symm.map_adj_iff.mpr (by decide), f.symm.map_adj_iff.mpr (by decide),
    f.symm.map_adj_iff.mpr (by decide)⟩

private theorem classify {V : Type} [Fintype V] (S : SimpleGraph V)
    [DecidableRel S.Adj] (hc : Fintype.card V = 6) (hr : S.IsRegularOfDegree 3) :
    Nonempty (S ≃g K33) ∨ Nonempty (S ≃g prism) := by
  let e := Fintype.equivFinOfCardEq hc
  let E (i j : Fin 6) := decide (S.Adj (e.symm i) (e.symm j))
  let bs : Bits := (E 0 1,E 0 2,E 0 3,E 0 4,E 0 5,E 1 2,E 1 3,E 1 4,
    E 1 5,E 2 3,E 2 4,E 2 5,E 3 4,E 3 5,E 4 5)
  have sym (i j : Fin 6) : E i j = E j i := by
    simp only [E, decide_eq_decide]
    exact S.adj_comm _ _
  have diag (i : Fin 6) : E i i = false := by simp [E]
  have hed (i j : Fin 6) : edge bs i j = E i j := by
    fin_cases i <;> fin_cases j <;> first | rfl | exact (diag _).symm | exact sym _ _
  have hreg : reg bs = true := by
    rw [reg_eq]
    apply List.all_eq_true.mpr
    intro i hi
    apply beq_iff_eq.mpr
    have hn : (Finset.univ.filter fun j => edge bs i j = true).card =
        (S.neighborFinset (e.symm i)).card := by
      apply Finset.card_bij (fun j _ => e.symm j)
      · intro j hj
        simpa [hed, E, SimpleGraph.mem_neighborFinset] using hj
      · intro j hj k hk hjk
        exact e.symm.injective hjk
      · intro v hv
        refine ⟨e v, ?_, e.symm_apply_apply _⟩
        simpa [hed, E, SimpleGraph.mem_neighborFinset] using hv
    have heq : (verts.filter fun j => edge bs i j).toFinset =
        Finset.univ.filter fun j => edge bs i j = true := by
      ext j
      simp [verts]
    have hnd : verts.Nodup := by decide
    rw [← heq, List.toFinset_card_of_nodup (hnd.filter _)] at hn
    exact hn.trans (hr _)
  have hcert := cert_all (E 0 1) (E 0 2) (E 0 3) (E 0 4) (E 0 5)
      (E 1 2,E 1 3,E 1 4,E 1 5,E 2 3,E 2 4,E 2 5,E 3 4,E 3 5,E 4 5)
  change cert bs = true at hcert
  let l := witness (code bs)
  change (!reg bs || ((l.length == 6) && decide l.Nodup &&
    (test bs (labels l) be || test bs (labels l) pe))) = true at hcert
  simp only [hreg, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hcert
  obtain ⟨⟨hlen, hd⟩, ht⟩ := hcert
  have hinj : Function.Injective (labels l) := by
    intro i j hij
    have hi : i.val < l.length := by simpa [hlen] using i.isLt
    have hj : j.val < l.length := by simpa [hlen] using j.isLt
    have hget := List.nodup_iff_injective_get.mp hd (a₁ := ⟨i.val, hi⟩)
      (a₂ := ⟨j.val, hj⟩) (by simpa [labels, hi, hj] using hij)
    exact Fin.ext (congrArg (fun x : Fin l.length => x.val) hget)
  have mk {W : Type} [Fintype W] (T : SimpleGraph W) (g : Fin 6 → W)
      (hg : Function.Bijective g) (target : Fin 6 → Fin 6 → Bool)
      (htarget : ∀ i j, target i j = true ↔ T.Adj (g i) (g j))
      (htest : test bs (labels l) target = true) : Nonempty (S ≃g T) := by
    let u := Equiv.ofBijective (labels l) ⟨hinj, Finite.surjective_of_injective hinj⟩
    refine ⟨⟨e.trans (u.trans (Equiv.ofBijective g hg)), ?_⟩⟩
    intro x y
    have h := List.all_eq_true.mp (List.all_eq_true.mp htest (e x) (by simp [verts]))
      (e y) (by simp [verts])
    have he := beq_iff_eq.mp h
    simpa [u, Equiv.ofBijective, ← htarget, ← he, hed, E]
  rcases Bool.or_eq_true_iff.mp ht with hb | hp
  · exact Or.inl (mk K33 bip (by decide) be (by decide) hb)
  · exact Or.inr (mk prism pri (by decide) pe (by decide) hp)

theorem OMA.solution : type_of% @OMA.S_mo_360089_c2.main := by
  constructor
  · intro G _ _ C _ hg hc ht
    letI := ht
    haveI : Nonempty C := (Nat.card_pos_iff.mp (show 0 < Nat.card C by omega)).1
    let x : C := Classical.choice inferInstance
    have h := (MulAction.stabilizer G x).index_dvd_card
    rw [MulAction.index_stabilizer_of_transitive G x, hc] at h
    exact (by decide : ¬ 9 ∣ 240) (h.trans hg)
  · intro V _ S _ hc hr
    refine ⟨classify S hc hr, ?_⟩
    rintro ⟨⟨f⟩, ⟨g⟩⟩
    exact exclusive ⟨f.symm.trans g⟩
