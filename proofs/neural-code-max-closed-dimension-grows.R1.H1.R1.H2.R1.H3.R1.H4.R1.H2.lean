import OMAReductions.R_neural_code_max_closed_dimension_grows_R1_H1_R1_H2_R1_H3_R1_H4_R1

-- Proof of neural-code-max-closed-dimension-grows.R1.H1.R1.H2.R1.H3.R1.H4.R1.H2
-- Uses core convex-code sampling, score-field extension, and local restoration lemmas
-- adapted from merged proofs by @leviathofnoesia and @PythonProgrammer77.
open OMA.S_neural_code_max_closed_dimension_grows

section
/-!
Closed code definitions from Qwert-ly and the cap lemma from PythonProgrammer77.
These excerpts avoid importing the conjecture as an unproved declaration.
https://github.com/lefttosolve2/open-math-agents/blob/a90d661d9e/statements/neural-code-max-closed-dimension-grows.lean
https://github.com/lefttosolve2/open-math-agents/blob/a90d661d9e/reductions/neural-code-max-closed-dimension-grows.R3.lean
-/
open Set
namespace ClosedGrowth

variable {n : ℕ}

lemma pattern {E : Type} (U : Fin n → Set E) (x : E) :
    ∃ s : Finset (Fin n), ∀ i, x ∈ U i ↔ i ∈ s := by
  classical
  exact ⟨Finset.univ.filter fun i => x ∈ U i, fun i => by simp⟩


lemma polytopeCuts {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Finite I]
    (q : I → E) (f : I → E →L[ℝ] ℝ)
    (sep : ∀ i j, i ≠ j → f i (q i) < f i (q j))
    (O : I → Set E) (op : ∀ i, IsOpen (O i)) (mem : ∀ i, q i ∈ O i) :
    ∃ H : I → Set E, (∀ i, IsClosed (H i) ∧ Convex ℝ (H i)) ∧
      (∀ i, q i ∉ H i) ∧
      ∀ z ∈ convexHull ℝ (range q), ∀ i, z ∉ H i →
        z ∈ O i ∧ ∀ j, i ≠ j → z ∈ H j := by
  classical
  let K := convexHull ℝ (range q)
  have kc : IsCompact K := (finite_range q).isCompact_convexHull ℝ
  have inj : Function.Injective q := by
    intro i j h
    by_contra hn
    exact (sep i j hn).ne (congrArg (f i) h)
  obtain ⟨N,hN,dis⟩ := (finite_range q).t2_separation
  have expose (i : I) : K ⊆ {z | z = q i ∨ f i (q i) < f i z} := by
    apply convexHull_min
    · rintro _ ⟨j,rfl⟩
      by_cases h : i = j
      · exact Or.inl (congrArg q h.symm)
      · exact Or.inr (sep i j h)
    · apply convex_iff_forall_pos.mpr
      rintro x hx y hy a b ha hb hab
      change _ = q i ∨ f i (q i) < f i (a • x + b • y)
      rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
      rcases hx with rfl|hx <;> rcases hy with rfl|hy
      · left
        rw [← add_smul,hab,one_smul]
      · right
        nlinarith [mul_lt_mul_of_pos_left hy hb,congrArg (fun t => t * f i (q i)) hab]
      · right
        nlinarith [mul_lt_mul_of_pos_left hx ha,congrArg (fun t => t * f i (q i)) hab]
      · right
        nlinarith [mul_lt_mul_of_pos_left hx ha,mul_lt_mul_of_pos_left hy hb,
          congrArg (fun t => t * f i (q i)) hab]
  have cutoff (i : I) : ∃ r : ℝ, f i (q i) < r ∧
      ∀ z ∈ K, f i z < r → z ∈ O i ∩ N (q i) := by
    let A := K \ (O i ∩ N (q i))
    rcases A.eq_empty_or_nonempty with ha|ha
    · refine ⟨f i (q i) + 1, by linarith, fun z hz _ => ?_⟩
      by_contra bad
      exact (Set.notMem_empty z) (ha ▸ (show z ∈ A from ⟨hz,bad⟩))
    · have compact : IsCompact A := kc.diff ((op i).inter (hN _).2)
      obtain ⟨z,hz,hmin⟩ := compact.exists_isMinOn ha (f i).continuous.continuousOn
      have ne : z ≠ q i := fun e => hz.2 (e.symm ▸ (show q i ∈ O i ∩ N (q i)
        from ⟨mem i,(hN _).1⟩))
      refine ⟨f i z, (expose i hz.1).resolve_left ne, fun w hw hw' => ?_⟩
      by_contra bad
      exact hw'.not_ge (hmin (show w ∈ A from ⟨hw,bad⟩))
  choose r hr good using cutoff
  refine ⟨fun i => {z | r i ≤ f i z}, fun i => ⟨isClosed_le continuous_const (f i).continuous,
    convex_halfSpace_ge (f i).toLinearMap.isLinear _⟩, fun i => (hr i).not_ge, ?_⟩
  intro z hz i hi
  have hzi := good i z hz (lt_of_not_ge hi)
  refine ⟨hzi.1,fun j hij => ?_⟩
  by_contra bad
  exact Set.disjoint_left.mp
    (dis (mem_range_self i) (mem_range_self j) (inj.ne hij)) hzi.2
    (good j z hz (lt_of_not_ge bad)).2


end ClosedGrowth
end

section
/-!
The witness restriction and the convex hull argument adapt PythonProgrammer77's
R3 and R1.H1.R2. Here only the neurons used in the additional words cost axes.
https://github.com/lefttosolve2/open-math-agents/blob/a90d661d9e/reductions/neural-code-max-closed-dimension-grows.R1.H1.R2.lean
https://github.com/lefttosolve2/open-math-agents/blob/a90d661d9e/reductions/neural-code-max-closed-dimension-grows.R3.lean
-/
open Set Module
namespace ClosedGrowth
variable {n d r : ℕ}

/-- Restrict all fields to one compact convex body, preserving every word. -/
lemma compactModel {C : Set (Finset (Fin n))} (he : ∅ ∈ C) (h : RealizableIn C d) :
    ∃ U : Fin n → Set (EuclideanSpace ℝ (Fin d)), Codes C U ∧
      ∀ i, IsCompact (U i) ∧ Convex ℝ (U i) := by
  obtain ⟨U, hc, hu⟩ := h
  choose p hp using fun a : C => (hc a.val).mp a.property
  let B := convexHull ℝ (Set.range p)
  refine ⟨fun i => B ∩ U i, ?_, fun i =>
    ⟨((finite_range p).isCompact_convexHull ℝ).inter_right (hu i).1,
    (convex_convexHull ℝ _).inter (hu i).2⟩⟩
  intro a
  constructor
  · intro ha
    have hb : p ⟨a, ha⟩ ∈ B := subset_convexHull ℝ _ (mem_range_self _)
    exact ⟨p ⟨a, ha⟩, fun i => ⟨fun h => (hp ⟨a, ha⟩ i).mp h.2,
      fun hi => ⟨hb, (hp ⟨a, ha⟩ i).mpr hi⟩⟩⟩
  · rintro ⟨x,hx⟩
    by_cases hb : x ∈ B
    · exact (hc a).mpr ⟨x, fun i => ⟨fun hi => (hx i).mp ⟨hb, hi⟩,
        fun hi => ((hx i).mpr hi).2⟩⟩
    · have : a = ∅ := Finset.ext fun i => by
        simp only [Finset.notMem_empty, iff_false]
        exact fun hi => hb ((hx i).mpr hi).1
      rwa [this]

lemma compactPlus {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : Set E} (hc : IsCompact A) (hv : Convex ℝ A) (hb : B.Finite) :
    IsCompact (convexHull ℝ (A ∪ B)) := by
  rcases A.eq_empty_or_nonempty with e|ha
  · rw [e,empty_union]
    exact hb.isCompact_convexHull ℝ
  rcases B.eq_empty_or_nonempty with e|hn
  · rwa [e,union_empty,convexHull_eq_self.mpr hv]
  rw [convexHull_union ha hn,convexHull_eq_self.mpr hv]
  let f (z : E × E × ℝ) := (1 - z.2.2) • z.1 + z.2.2 • z.2.1
  have cont : Continuous f := by unfold f; fun_prop
  have same : convexJoin ℝ A (convexHull ℝ B) =
      f '' (A ×ˢ (convexHull ℝ B ×ˢ Icc (0 : ℝ) 1)) := by
    ext z
    rw [mem_convexJoin]
    constructor
    · rintro ⟨x,hx,y,hy,h⟩
      rw [segment_eq_image] at h
      obtain ⟨t,ht,e⟩ := h
      exact ⟨(x,y,t),⟨hx,hy,ht⟩,e⟩
    · rintro ⟨⟨x,y,t⟩,⟨hx,hy,ht⟩,rfl⟩
      exact ⟨x,hx,y,hy,by rw [segment_eq_image]; exact ⟨t,ht,rfl⟩⟩
  rw [same]
  exact (hc.prod ((hb.isCompact_convexHull ℝ).prod isCompact_Icc)).image cont


/-- Give each missing word a linear score maximized precisely on its neurons. -/
theorem scoreFields {C B D : Set (Finset (Fin n))} (he : ∅ ∈ B)
    (nf : Finset.univ ∉ C) (sub : B ⊆ C) (h : RealizableIn B d)
    (live : ∀ a ∈ D, a.Nonempty)
    (free : ∀ a ∈ D, ∀ b ⊆ a, b ∈ C)
    (scoreMap : Fin n → EuclideanSpace ℝ (Fin r) →ₗ[ℝ] ℝ)
    (pos : Finset (Fin n) → EuclideanSpace ℝ (Fin r))
    (support : ∀ s ∈ D, ∀ i ∈ s, ∀ j,
      scoreMap j (pos s) ≤ scoreMap i (pos s) ∧
      (scoreMap j (pos s) = scoreMap i (pos s) → j ∈ s)) :
    ∃ (U : Fin n → Set (EuclideanSpace ℝ (Fin d)))
      (V : Fin n → Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin r))),
      Codes B U ∧ (∀ i, IsCompact (U i) ∧ Convex ℝ (U i)) ∧
      (∀ i, IsCompact (V i) ∧ Convex ℝ (V i)) ∧
      (∀ x i, (x,0) ∈ V i ↔ x ∈ U i) ∧
      (∀ a ∈ D, ∀ i, (0,pos a) ∈ V i ↔ i ∈ a) ∧
      ∀ z a, (∀ i, z ∈ V i ↔ i ∈ a) → a ∈ C := by
  classical
  obtain ⟨U,hu,geo⟩ := compactModel he h
  let E := EuclideanSpace ℝ (Fin d)
  let G := EuclideanSpace ℝ (Fin r)
  let X := E × G
  let L (i : Fin n) := (scoreMap i).comp (LinearMap.snd ℝ E G)
  let q (s : Finset (Fin n)) : X := (0,pos s)
  have score (s) (sc : s ∈ D) (i) (si : i ∈ s) (j) :
      L j (q s) ≤ L i (q s) ∧ (L j (q s) = L i (q s) → j ∈ s) :=
    support s sc i si j
  let A (i) := U i ×ˢ ({0} : Set G)
  let R (i : Fin n) := q '' {s | s ∈ D ∧ i ∈ s}
  let V (i) := convexHull ℝ (A i ∪ R i)
  have cv (i) : Convex ℝ (A i) := (geo i).2.prod (convex_singleton _)
  have cc (i) : IsCompact (V i) :=
    (compactPlus ((geo i).1.prod isCompact_singleton) (cv i)
      (Set.Finite.image q (Set.toFinite _)))
  have height (i z) (hz : z ∈ A i) (j) : L j z = 0 := by
    change scoreMap j z.2 = 0
    rw [show z.2 = 0 from hz.2,map_zero]
  have control (i) (a : Finset (Fin n)) (bad : a ∉ C) :
      V i ⊆ {z | (∀ j, L j z ≤ L i z) ∧ ((∀ j ∈ a, L j z = L i z) → z ∈ A i)} := by
    apply convexHull_min
    · rintro z (hz|⟨s,⟨sc,si⟩,rfl⟩)
      · exact ⟨fun j => le_of_eq ((height i z hz j).trans (height i z hz i).symm),fun _ => hz⟩
      · refine ⟨fun j => ?_,fun ties => ?_⟩
        · exact (score s sc i si j).1
        · apply False.elim (bad (free s sc a ?_))
          intro j hj
          exact (score s sc i si j).2 (ties j hj)
    · apply convex_iff_forall_pos.mpr
      rintro x ⟨tx,ax⟩ y ⟨ty,ay⟩ u w up wp sum
      have val (j) : L j (u • x + w • y) = u * L j x + w * L j y := by
        rw [map_add,map_smul,map_smul]; rfl
      refine ⟨fun j => ?_,fun ties => ?_⟩
      · rw [val,val]
        exact add_le_add (mul_le_mul_of_nonneg_left (tx j) up.le)
          (mul_le_mul_of_nonneg_left (ty j) wp.le)
      · apply cv i (ax ?_) (ay ?_) up.le wp.le sum
        · intro j hj
          have e := ties j hj
          rw [val,val] at e
          exact le_antisymm (tx j) (le_of_not_gt fun lt =>
            (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left lt up)
              (mul_le_mul_of_nonneg_left (ty j) wp.le)).ne e)
        · intro j hj
          have e := ties j hj
          rw [val,val] at e
          exact le_antisymm (ty j) (le_of_not_gt fun lt =>
            (add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (tx j) up.le)
              (mul_lt_mul_of_pos_left lt wp)).ne e)
  have old (x : E) (i) : (x,(0 : G)) ∈ V i ↔ x ∈ U i := by
    constructor
    · intro hx
      have ties (j) (_ : j ∈ (Finset.univ : Finset (Fin n))) :
          L j (x,0) = L i (x,0) := by change scoreMap j 0 = scoreMap i 0; simp
      exact ((control i _ nf hx).2 ties).1
    · exact fun hx => subset_convexHull ℝ _ (Or.inl ⟨hx,rfl⟩)
  refine ⟨U,V,hu,geo,fun i => ⟨cc i,convex_convexHull ℝ _⟩,old,?_,?_⟩
  · intro a ha i
    obtain ⟨j,hj⟩ := live a ha
    change q a ∈ V i ↔ i ∈ a
    constructor
    · intro hi
      have le := (control i _ nf hi).1 j
      exact (score a ha j hj i).2 (le_antisymm (score a ha j hj i).1 le)
    · exact fun hi => subset_convexHull ℝ _ (Or.inr ⟨a,⟨ha,hi⟩,rfl⟩)
  · intro z a hx
    by_contra bad
    obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr
      (show a ≠ ∅ from fun eq => bad (eq ▸ sub he))
    have ties (j) (hj : j ∈ a) : L j z = L i z :=
      le_antisymm ((control i a bad ((hx i).mpr hi)).1 j)
        ((control j a bad ((hx j).mpr hj)).1 i)
    have z0 : z.2 = 0 := ((control i a bad ((hx i).mpr hi)).2 ties).2
    have eq : (z.1,(0 : G)) = z := Prod.ext rfl z0.symm
    exact bad (sub ((hu a).mpr ⟨z.1,fun j => by rw [← old,eq,hx]⟩))


theorem addByScores {C B : Set (Finset (Fin n))} (he : ∅ ∈ B)
    (nf : Finset.univ ∉ C) (sub : B ⊆ C) (h : RealizableIn B d)
    (free : ∀ a ∈ C, a ∉ B → ∀ b ⊆ a, b ∈ C)
    (scoreMap : Fin n → EuclideanSpace ℝ (Fin r) →ₗ[ℝ] ℝ)
    (pos : Finset (Fin n) → EuclideanSpace ℝ (Fin r))
    (support : ∀ s ∈ C, s ∉ B → ∀ i ∈ s, ∀ j,
      scoreMap j (pos s) ≤ scoreMap i (pos s) ∧
      (scoreMap j (pos s) = scoreMap i (pos s) → j ∈ s)) :
    RealizableIn C (d+r) := by
  let D := C \ B
  have live (a) (ha : a ∈ D) : a.Nonempty := Finset.nonempty_iff_ne_empty.mpr
    (fun eq => ha.2 (eq ▸ he))
  obtain ⟨U,V,hu,_,gv,old,add,legal⟩ := scoreFields he nf sub h live
    (fun a ha => free a ha.1 ha.2) scoreMap pos (fun s hs => support s hs.1 hs.2)
  let X := EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin r)
  let e : EuclideanSpace ℝ (Fin (d+r)) ≃ₗ[ℝ] X :=
    LinearEquiv.ofFinrankEq _ _ (by simp [X,finrank_prod])
  refine ⟨fun i => e ⁻¹' V i,?_,fun i =>
    ⟨(gv i).1.isClosed.preimage e.toLinearMap.continuous_of_finiteDimensional,
      (gv i).2.linear_preimage e.toLinearMap⟩⟩
  intro a
  constructor
  · intro ha
    by_cases hb : a ∈ B
    · obtain ⟨x,hx⟩ := (hu a).mp hb
      exact ⟨e.symm (x,0),fun i => by rw [mem_preimage,e.apply_symm_apply,old,hx]⟩
    exact ⟨e.symm (0,pos a),fun i => by rw [mem_preimage,e.apply_symm_apply]; exact add a ⟨ha,hb⟩ i⟩
  · rintro ⟨x,hx⟩
    exact legal (e x) a hx

/-- If all added labels use proper subsets of a fixed group of r+1
neurons, only r extra coordinates are needed, regardless of the others. -/
theorem addSupported {C B : Set (Finset (Fin n))} (he : ∅ ∈ B)
    (nf : Finset.univ ∉ C) (sub : B ⊆ C) (h : RealizableIn B d)
    (free : ∀ a ∈ C, a ∉ B → ∀ b ⊆ a, b ∈ C)
    (e : Fin (r+1) ↪ Fin n)
    (supp : ∀ a ∈ C, a ∉ B → (∀ i ∈ a, i ∈ range e) ∧ ∃ j, e j ∉ a) :
    RealizableIn C (d+r) := by
  classical
  let G := EuclideanSpace ℝ (Fin r)
  let P : Fin (r+1) → G →ₗ[ℝ] ℝ := Fin.cases 0 fun j => (EuclideanSpace.proj j).toLinearMap
  let L (i : Fin n) : G →ₗ[ℝ] ℝ :=
    if i ∈ range e then ∑ j, (P (Function.invFun e i) - P j) else 0
  let v (s : Finset (Fin n)) (j : Fin (r+1)) : ℝ := if e j ∈ s then 1 else 0
  let q (s : Finset (Fin n)) : G :=
    (EuclideanSpace.equiv (Fin r) ℝ).symm fun j => v s j.succ - v s 0
  have base (s j) : P j (q s) = v s j - v s 0 := by
    induction j using Fin.cases with
    | zero => change (0 : ℝ) = _; rw [sub_self]
    | succ j => rfl
  have eval (s j) : L (e j) (q s) = ∑ k, (v s j - v s k) := by
    simp only [L,if_pos (mem_range_self j),Function.leftInverse_invFun e.injective j,
      LinearMap.sum_apply,LinearMap.sub_apply,base,sub_sub_sub_cancel_right]
  apply addByScores he nf sub h free L q
  intro s sc sb i si j
  obtain ⟨inside,k,hk⟩ := supp s sc sb
  obtain ⟨a,rfl⟩ := inside i si
  rw [eval]
  have va : v s a = 1 := if_pos si
  have pos : 0 < ∑ t, (v s a - v s t) := by
    apply Finset.sum_pos' _ ⟨k,Finset.mem_univ _,by simp [va,v,hk]⟩
    intro t _
    rw [va]
    unfold v
    split <;> simp
  by_cases hj : j ∈ range e
  · obtain ⟨b,rfl⟩ := hj
    rw [eval]
    by_cases sm : e b ∈ s
    · rw [show v s b = v s a by simp [v,sm,si]]
      exact ⟨le_rfl,fun _ => sm⟩
    have neg : (∑ t, (v s b - v s t)) ≤ 0 := by
      apply Finset.sum_nonpos
      intro t _
      rw [show v s b = 0 by simp [v,sm]]
      unfold v
      split <;> simp
    exact ⟨neg.trans pos.le,fun eq => ((neg.trans_lt pos).ne eq).elim⟩
  · rw [show L j = 0 from if_neg hj, LinearMap.zero_apply]
    exact ⟨pos.le,fun eq => (pos.ne eq).elim⟩

end ClosedGrowth
end

section
/-!
A last missed maximal word. A compact convex restriction that misses
some disjoint compact targets can be enlarged to miss exactly one.
The other targets do not need to be convex.
-/
open Set
namespace ClosedGrowth

variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Finite I]

theorem lastMiss (F : I → Set E) (compact : ∀ i, IsCompact (F i))
    (inh : ∀ i, (F i).Nonempty) (apart : ∀ i j, i ≠ j → Disjoint (F i) (F j))
    (S : Set E) (sc : IsCompact S) (sv : Convex ℝ S) (sn : S.Nonempty)
    (miss : ∃ i, Disjoint S (F i)) :
    ∃ K : Set E, S ⊆ K ∧ IsCompact K ∧ Convex ℝ K ∧
      ∃ i, Disjoint K (F i) ∧ ∀ j, j ≠ i → (K ∩ F j).Nonempty := by
  classical
  let M (K : Set E) := {i | Disjoint K (F i)}
  let A : Set (Set I) := {T | T.Nonempty ∧
    ∃ K : Set E, S ⊆ K ∧ IsCompact K ∧ Convex ℝ K ∧ M K = T}
  have an : A.Nonempty := ⟨M S,miss,S,Subset.rfl,sc,sv,rfl⟩
  obtain ⟨T,minimal⟩ := (Set.toFinite A).exists_minimal an
  obtain ⟨⟨a,ha⟩,K,sk,kc,kv,rfl⟩ := minimal.1
  have kn := sn.mono sk
  let W := ⋃ i ∈ M K, F i
  have wc : IsCompact W := (Set.toFinite (M K)).isCompact_biUnion fun i _ => compact i
  have wn : W.Nonempty := (inh a).mono (subset_biUnion_of_mem ha)
  obtain ⟨⟨z,w⟩,⟨zw,wk⟩,best⟩ := (wc.prod kc).exists_isMinOn (wn.prod kn)
    (continuous_fst.dist continuous_snd).continuousOn
  obtain ⟨i,im,zi⟩ := mem_iUnion₂.mp zw
  have pos : 0 < dist z w := dist_pos.mpr fun e =>
    disjoint_left.mp (show Disjoint K (F i) from im) wk (e ▸ zi)
  let D := convexHull ℝ (insert z K)
  have kd : K ⊆ D := (subset_insert z K).trans (subset_convexHull ℝ _)
  have dc : IsCompact D := by
    unfold D
    rw [show insert z K = K ∪ {z} by ext; simp]
    exact compactPlus kc kv (finite_singleton _)
  have first (v : E) (vd : v ∈ D) (vw : v ∈ W) : v = z := by
    unfold D at vd
    rw [convexHull_insert kn,convexHull_eq_self.mpr kv,convexJoin_singleton_left] at vd
    obtain ⟨y,yk,b,c,hb,hc,sum,eq⟩ := mem_iUnion₂.mp vd
    by_cases h : c = 0
    · have one : b = 1 := by linarith
      simpa [h,one] using eq.symm
    have le : dist z w ≤ dist v (b • w + c • y) :=
      best (show (v,b • w + c • y) ∈ W ×ˢ K from ⟨vw,kv wk yk hb hc sum⟩)
    rw [← eq,dist_eq_norm (b • z + c • y),add_sub_add_right_eq_sub,
      ← smul_sub,norm_smul,Real.norm_of_nonneg hb,← dist_eq_norm] at le
    exact ((mul_lt_of_lt_one_left pos (show b < 1 by
      linarith [lt_of_le_of_ne hc (Ne.symm h)])).not_ge le).elim
  refine ⟨K,sk,kc,kv,i,im,?_⟩
  intro j ji
  by_contra lost
  have jm : j ∈ M K := disjoint_left.mpr fun v vk vj => lost ⟨v,vk,vj⟩
  have jd : j ∈ M D := by
    apply disjoint_left.mpr
    intro v vd vj
    have vz := first v vd (mem_iUnion₂.mpr ⟨j,jm,vj⟩)
    exact disjoint_left.mp (apart j i ji) (vz ▸ vj) zi
  have md : M D ∈ A := ⟨⟨j,jd⟩,D,sk.trans kd,dc,convex_convexHull ℝ _,rfl⟩
  have back : M K ⊆ M D := minimal.2 md fun l hl =>
    (show Disjoint D (F l) from hl).mono_left kd
  exact disjoint_left.mp (show Disjoint D (F i) from back im)
    (subset_convexHull ℝ _ (mem_insert z K)) zi

end ClosedGrowth
end

section
/-!
Euler cancellation for missing words, excerpted from PythonProgrammer77's
R1.H1.R2. The retention theorem uses it after enlarging a convex section.
https://github.com/lefttosolve2/open-math-agents/blob/a90d661d9e/reductions/neural-code-max-closed-dimension-grows.R1.H1.R2.lean
-/
open Set Module
namespace ClosedGrowth
variable {n d : ℕ}

open scoped Classical

lemma cancel (H : Finset (Finset (Fin n))) (i : Fin n)
    (down : ∀ t ∈ H, t.erase i ∈ H) (up : ∀ t ∈ H, insert i t ∈ H) :
    ∑ t ∈ H, (-1 : ℤ)^t.card = 0 := by
  let flip (t : Finset (Fin n)) := if i ∈ t then t.erase i else insert i t
  refine Finset.sum_involution (fun t _ => flip t) ?_ ?_ ?_ ?_
  · intro t _
    unfold flip
    by_cases h : i ∈ t
    · rw [if_pos h,← Finset.card_erase_add_one h,pow_succ]
      ring
    · rw [if_neg h,Finset.card_insert_of_notMem h,pow_succ]
      ring
  · intro t _ _ eq
    by_cases h : i ∈ t
    · have bad : i ∉ flip t := by simp [flip,h]
      exact bad (eq.symm ▸ h)
    · have bad : i ∈ flip t := by simp [flip,h]
      exact h (eq ▸ bad)
  · intro t ht
    unfold flip
    split
    · exact down _ ht
    · exact up _ ht
  · intro t _
    by_cases h : i ∈ t
    · simp [flip,h,Finset.insert_erase h]
    · simp [flip,h,Finset.erase_insert h]

section Geometry
variable {E : Type}
variable (U : Fin n → Set E) (s : Finset (Fin n))

lemma mem_hits {P : Set E} {t : Finset (Fin n)} :
    t ∈ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ P, ∀ j ∈ t, x ∈ U j) ↔ s ⊆ t ∧ ∃ x ∈ P, ∀ j ∈ t, x ∈ U j := by
  classical
  simp

lemma mono_hits {P Q : Set E} (pq : P ⊆ Q) : (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ P, ∀ j ∈ t, x ∈ U j) ⊆ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ Q, ∀ j ∈ t, x ∈ U j) := by
  intro t ht
  obtain ⟨st,x,hx,h⟩ := (mem_hits U s).mp ht
  exact (mem_hits U s).mpr ⟨st,x,pq hx,h⟩

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Count intersections on the two sides of a hyperplane. Any convex
intersection seen on both closed sides is seen on the section. -/
lemma splitSum (g : ∀ i, Convex ℝ (U i)) (P : Set E) (hp : Convex ℝ P)
    (f : E →L[ℝ] ℝ) (z : ℝ) :
    (∑ t ∈ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ P, ∀ j ∈ t, x ∈ U j), (-1 : ℤ)^t.card) +
    (∑ t ∈ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ (P ∩ {x | f x = z}), ∀ j ∈ t, x ∈ U j), (-1 : ℤ)^t.card) =
    (∑ t ∈ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ (P ∩ {x | f x ≤ z}), ∀ j ∈ t, x ∈ U j), (-1 : ℤ)^t.card) +
    (∑ t ∈ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ (P ∩ {x | z ≤ f x}), ∀ j ∈ t, x ∈ U j), (-1 : ℤ)^t.card) := by
  let L := P ∩ {x | f x ≤ z}
  let R := P ∩ {x | z ≤ f x}
  let Q := P ∩ {x | f x = z}
  have un : (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ P, ∀ j ∈ t, x ∈ U j) = (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ L, ∀ j ∈ t, x ∈ U j) ∪ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ R, ∀ j ∈ t, x ∈ U j) := by
    apply Finset.Subset.antisymm _ (Finset.union_subset
      (mono_hits U s inter_subset_left) (mono_hits U s inter_subset_left))
    intro t ht
    obtain ⟨st,x,hx,h⟩ := (mem_hits U s).mp ht
    apply Finset.mem_union.mpr
    rcases le_total (f x) z with low|high
    · exact Or.inl ((mem_hits U s).mpr ⟨st,x,⟨hx,low⟩,h⟩)
    · exact Or.inr ((mem_hits U s).mpr ⟨st,x,⟨hx,high⟩,h⟩)
  have both : (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ Q, ∀ j ∈ t, x ∈ U j) = (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ L, ∀ j ∈ t, x ∈ U j) ∩ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ R, ∀ j ∈ t, x ∈ U j) := by
    apply Finset.Subset.antisymm
    · intro t ht
      obtain ⟨st,x,⟨hx,he⟩,h⟩ := (mem_hits U s).mp ht
      change f x = z at he
      exact Finset.mem_inter.mpr ⟨(mem_hits U s).mpr ⟨st,x,⟨hx,he.le⟩,h⟩,
        (mem_hits U s).mpr ⟨st,x,⟨hx,he.ge⟩,h⟩⟩
    · intro t ht
      obtain ⟨hl,hr⟩ := Finset.mem_inter.mp ht
      obtain ⟨st,x,⟨hx,lo⟩,ux⟩ := (mem_hits U s).mp hl
      obtain ⟨_,y,⟨hy,hi⟩,uy⟩ := (mem_hits U s).mp hr
      obtain ⟨w,hw,eq⟩ := (convex_segment x y).isPreconnected.intermediate_value
        (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
        f.continuous.continuousOn (show z ∈ Icc (f x) (f y) from ⟨lo,hi⟩)
      exact (mem_hits U s).mpr ⟨st,w,⟨hp.segment_subset hx hy hw,eq⟩,
        fun j hj => (g j).segment_subset (ux _ hj) (uy _ hj) hw⟩
  rw [un,show (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ (P ∩ {x | f x = z}), ∀ j ∈ t, x ∈ U j) = _ from both]
  exact Finset.sum_union_inter

/-- An alternating sum with all compatible indices vanishes when the
sets indexed outside s cover P. Induct on the set of intersections. -/
theorem coverSum (g : ∀ i, IsClosed (U i) ∧ Convex ℝ (U i))
    (P : Set E) (pc : IsCompact P) (pv : Convex ℝ P)
    (incl : ∀ x ∈ P, ∀ i ∈ s, x ∈ U i) (cov : ∀ x ∈ P, ∃ i ∉ s, x ∈ U i) :
    ∑ t ∈ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ P, ∀ j ∈ t, x ∈ U j), (-1 : ℤ)^t.card = 0 := by
  classical
  suffices main : ∀ k : ℕ, ∀ D : Set E, ((Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ D, ∀ j ∈ t, x ∈ U j)).card ≤ k → D ⊆ P →
      IsCompact D → Convex ℝ D → ∑ t ∈ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ D, ∀ j ∈ t, x ∈ U j), (-1 : ℤ)^t.card = 0 from
    main _ P le_rfl (Set.Subset.refl _) pc pv
  intro k
  induction k with
  | zero =>
    intro D num _ _ _
    rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero num),Finset.sum_empty]
  | succ k ih =>
    intro D num dp dc dv
    rcases D.eq_empty_or_nonempty with rfl|⟨x,dx⟩
    · simp
    obtain ⟨i,is',xi⟩ := cov x (dp dx)
    have down (t) (ht : t ∈ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ D, ∀ j ∈ t, x ∈ U j)) : t.erase i ∈ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ D, ∀ j ∈ t, x ∈ U j) := by
      obtain ⟨st,y,hy,h⟩ := (mem_hits U s).mp ht
      exact (mem_hits U s).mpr ⟨Finset.subset_erase.mpr ⟨st,is'⟩,y,hy,
        fun j hj => h j (Finset.mem_of_mem_erase hj)⟩
    by_cases up : ∀ t ∈ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ D, ∀ j ∈ t, x ∈ U j), insert i t ∈ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ D, ∀ j ∈ t, x ∈ U j)
    · exact cancel _ i down up
    push Not at up
    obtain ⟨t,ht,miss⟩ := up
    obtain ⟨st,y,dy,uy⟩ := (mem_hits U s).mp ht
    let A := D ∩ ⋂ j ∈ t, U j
    have dis : Disjoint A (U i) := by
      apply Set.disjoint_left.mpr
      rintro w ⟨dw,uw⟩ wi
      apply miss
      refine (mem_hits U s).mpr ⟨st.trans (Finset.subset_insert _ _),w,dw,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact wi
      · exact mem_iInter₂.mp uw _ hj
    have ac : IsCompact A := dc.inter_right
      (isClosed_iInter fun j => isClosed_iInter fun _ => (g j).1)
    have av : Convex ℝ A := dv.inter (convex_iInter fun j => convex_iInter fun _ => (g j).2)
    obtain ⟨f,z,z',lo,lt,hi⟩ := geometric_hahn_banach_compact_closed av ac (g i).2 (g i).1 dis
    let L := D ∩ {w | f w ≤ z}
    let R := D ∩ {w | z ≤ f w}
    let Q := D ∩ {w | f w = z}
    have gone : insert i s ∉ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ L, ∀ j ∈ t, x ∈ U j) := by
      intro h
      obtain ⟨_,w,⟨_,wl⟩,ww⟩ := (mem_hits U s).mp h
      exact (lt.trans (hi w (ww i (Finset.mem_insert_self _ _)))).not_ge wl
    have gone' : t ∉ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ R, ∀ j ∈ t, x ∈ U j) := by
      intro h
      obtain ⟨_,w,⟨dw,wr⟩,ww⟩ := (mem_hits U s).mp h
      exact (lo w ⟨dw,mem_iInter₂.mpr ww⟩).not_ge wr
    have seen : insert i s ∈ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ D, ∀ j ∈ t, x ∈ U j) := by
      refine (mem_hits U s).mpr ⟨Finset.subset_insert _ _,x,dx,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact xi
      · exact incl x (dp dx) j hj
    have lesser {W : Set E} (wd : W ⊆ D) {a} (da : a ∈ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ D, ∀ j ∈ t, x ∈ U j))
        (wa : a ∉ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ W, ∀ j ∈ t, x ∈ U j)) : ((Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ W, ∀ j ∈ t, x ∈ U j)).card ≤ k := by
      have hlt := Finset.card_lt_card
        ((Finset.ssubset_iff_of_subset (mono_hits U s wd)).mpr ⟨a,da,wa⟩)
      omega
    have lm := lesser (W := L) inter_subset_left seen gone
    have rm := lesser (W := R) inter_subset_left ht gone'
    have ql : Q ⊆ L := fun _ h => ⟨h.1,le_of_eq h.2⟩
    have qm := le_trans (Finset.card_le_card (mono_hits U s ql)) lm
    have sl := ih L lm (inter_subset_left.trans dp)
      (dc.inter_right (isClosed_le f.continuous continuous_const))
      (dv.inter (convex_halfSpace_le f.toLinearMap.isLinear _))
    have sr := ih R rm (inter_subset_left.trans dp)
      (dc.inter_right (isClosed_le continuous_const f.continuous))
      (dv.inter (convex_halfSpace_ge f.toLinearMap.isLinear _))
    have sq := ih Q qm (inter_subset_left.trans dp)
      (dc.inter_right (isClosed_eq f.continuous continuous_const))
      (dv.inter (convex_hyperplane f.toLinearMap.isLinear _))
    have sp := splitSum U s (fun i => (g i).2) D dv f z
    rw [show ∑ a ∈ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ (D ∩ {w | f w = z}), ∀ j ∈ t, x ∈ U j), (-1 : ℤ)^a.card = 0 from sq,
      show ∑ a ∈ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ (D ∩ {w | f w ≤ z}), ∀ j ∈ t, x ∈ U j), (-1 : ℤ)^a.card = 0 from sl,
      show ∑ a ∈ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ (D ∩ {w | z ≤ f w}), ∀ j ∈ t, x ∈ U j), (-1 : ℤ)^a.card = 0 from sr,
      add_zero,add_zero] at sp
    exact sp
end Geometry

lemma mem_cofaces {C : Set (Finset (Fin n))} {s t : Finset (Fin n)} :
    t ∈ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ a ∈ C, t ⊆ a) ↔ s ⊆ t ∧ ∃ a ∈ C, t ⊆ a := by
  classical
  simp

/-- A missing label forces the alternating sum on all its cofaces
(including the face itself, if present) to vanish. -/
theorem missing {C : Set (Finset (Fin n))} (he : ∅ ∈ C) (h : RealizableIn C d)
    {s : Finset (Fin n)} (miss : s ∉ C) :
    ∑ t ∈ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ a ∈ C, t ⊆ a), (-1 : ℤ)^t.card = 0 := by
  obtain ⟨U,hu,g⟩ := compactModel he h
  obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr (show s ≠ ∅ from fun e => miss (e ▸ he))
  let P := ⋂ j ∈ s, U j
  have pc : IsCompact P :=
    (g i).1.of_isClosed_subset (isClosed_iInter fun j => isClosed_iInter fun _ => (g j).1.isClosed)
      (fun _ hx => mem_iInter₂.mp hx i hi)
  have pv : Convex ℝ P := convex_iInter fun j => convex_iInter fun _ => (g j).2
  have cover (x) (hx : x ∈ P) : ∃ j ∉ s, x ∈ U j := by
    by_contra! out
    exact miss ((hu s).mpr ⟨x,fun j => ⟨fun h => Classical.byContradiction fun hj => out j hj h,
      fun h => mem_iInter₂.mp hx j h⟩⟩)
  have eq : (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ a ∈ C, t ⊆ a) = (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ P, ∀ j ∈ t, x ∈ U j) := by
    ext t
    rw [mem_cofaces,mem_hits]
    constructor
    · rintro ⟨st,a,ha,ta⟩
      obtain ⟨x,hx⟩ := (hu a).mp ha
      exact ⟨st,x,mem_iInter₂.mpr fun j hj => (hx j).mpr (ta (st hj)),
        fun j hj => (hx j).mpr (ta hj)⟩
    · rintro ⟨st,x,_,hx⟩
      obtain ⟨a,ha⟩ := pattern U x
      exact ⟨st,a,(hu a).mpr ⟨x,ha⟩,fun j hj => (ha j).mp (hx _ hj)⟩
  rw [eq]
  exact coverSum U s (fun j => ⟨(g j).1.isClosed,(g j).2⟩) P pc pv
    (fun _ hx => mem_iInter₂.mp hx) cover

/-- A realizable subcode may lose cofaces, but any loss above a
missing label has zero total signed count. -/
theorem balance {C D : Set (Finset (Fin n))} (de : ∅ ∈ D) (dc : D ⊆ C)
    (h : RealizableIn C d) (r : RealizableIn D e)
    {s : Finset (Fin n)} (miss : s ∉ C) :
    ∑ t ∈ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ a ∈ C, t ⊆ a) \ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ a ∈ D, t ⊆ a), (-1 : ℤ)^t.card = 0 := by
  have sub : (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ a ∈ D, t ⊆ a) ⊆ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ a ∈ C, t ⊆ a) := by
    intro t ht
    obtain ⟨st,a,ha,ta⟩ := mem_cofaces.mp ht
    exact mem_cofaces.mpr ⟨st,a,dc ha,ta⟩
  have eq := Finset.sum_sdiff (f := fun t => (-1 : ℤ)^t.card) sub
  rw [missing de r (show s ∉ D from fun hs => miss (dc hs)), add_zero,
    missing (dc de) h miss] at eq
  exact eq

/-- A nonempty collection of cofaces of a single parity cannot vanish. -/
theorem keep {C D : Set (Finset (Fin n))} (de : ∅ ∈ D) (dc : D ⊆ C)
    (h : RealizableIn C d) (r : RealizableIn D e)
    {s : Finset (Fin n)} (miss : s ∉ C) {k : ℕ}
    (uniform : ∀ t ∈ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ a ∈ C, t ⊆ a), t ∉ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ a ∈ D, t ⊆ a) → (-1 : ℤ)^t.card = (-1 : ℤ)^k) :
    (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ a ∈ C, t ⊆ a) ⊆ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ a ∈ D, t ⊆ a) := by
  intro t ht
  by_contra lost
  let L := (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ a ∈ C, t ⊆ a) \ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ a ∈ D, t ⊆ a)
  have pos : 0 < L.card :=
    Finset.card_pos.mpr ⟨t,Finset.mem_sdiff.mpr ⟨ht,lost⟩⟩
  have eq : ∑ u ∈ L, (-1 : ℤ)^u.card = L.card • ((-1 : ℤ)^k) :=
    Finset.sum_eq_card_nsmul fun u hu =>
      uniform u (Finset.mem_sdiff.mp hu).1 (Finset.mem_sdiff.mp hu).2
  have zero : ∑ u ∈ L, (-1 : ℤ)^u.card = 0 := balance de dc h r miss
  rw [eq,nsmul_eq_mul] at zero
  exact (mul_ne_zero (by exact_mod_cast pos.ne') (pow_ne_zero k (by norm_num))) zero
end ClosedGrowth
end

section
/-! A witness rule that works across different sizes of maximal words. -/
open Set
open scoped Classical
namespace ClosedGrowth
variable {n d : ℕ} {C : Set (Finset (Fin n))}

/-- Maximal words that have at least one forbidden subset. -/
def Critical (C : Set (Finset (Fin n))) (M : Finset (Fin n)) : Prop :=
  Maximal (· ∈ C) M ∧ ∃ s ⊆ M, s ∉ C

def Region (U : Fin n → Set (EuclideanSpace ℝ (Fin d))) (a : Finset (Fin n)) :=
  {x | ∀ i ∈ a, x ∈ U i}

/-- The restriction need only hit those one-letter deletions containing
the chosen missing word which belong to no other maximal word. -/
theorem retainMaxima (he : ∅ ∈ C)
    (U : Fin n → Set (EuclideanSpace ℝ (Fin d))) (hu : Codes C U)
    (geo : ∀ i, IsCompact (U i) ∧ Convex ℝ (U i))
    (S : Set (EuclideanSpace ℝ (Fin d))) (sc : IsCompact S) (sv : Convex ℝ S)
    (sn : S.Nonempty)
    (seed : ∀ M, Critical C M → ∃ s ⊆ M, s ∉ C ∧ ∀ i ∈ M, i ∉ s →
      (∀ N, Maximal (· ∈ C) N → M.erase i ⊆ N → N = M) →
        (S ∩ Region U (M.erase i)).Nonempty) :
    ∀ M, Critical C M → (S ∩ Region U M).Nonempty := by
  let I := {M // Critical C M}
  let F (M : I) := Region U M.val
  have nz (M : I) : M.val.Nonempty := by
    obtain ⟨s,sm,miss⟩ := M.property.2
    exact (Finset.nonempty_iff_ne_empty.mpr (show s ≠ ∅ from fun e => miss (e ▸ he))).mono sm
  have cp (M : I) : IsCompact (F M) := by
    obtain ⟨i,hi⟩ := nz M
    refine (geo i).1.of_isClosed_subset ?_ (fun x hx => hx i hi)
    have eq : F M = ⋂ j ∈ M.val, U j := by ext; simp [F,Region]
    rw [eq]
    exact isClosed_iInter fun j => isClosed_iInter fun _ => (geo j).1.isClosed
  have live (M : I) : (F M).Nonempty := by
    obtain ⟨x,hx⟩ := (hu _).mp M.property.1.1
    exact ⟨x,fun i hi => (hx i).mpr hi⟩
  have apart (M N : I) (ne : M ≠ N) : Disjoint (F M) (F N) := by
    apply disjoint_left.mpr
    intro x xm xn
    obtain ⟨w,hw⟩ := pattern U x
    have wc := (hu w).mpr ⟨x,hw⟩
    have mw : M.val ⊆ w := fun i hi => (hw i).mp (xm i hi)
    have nw : N.val ⊆ w := fun i hi => (hw i).mp (xn i hi)
    exact ne (Subtype.ext (Finset.Subset.antisymm
      (mw.trans (N.property.1.2 wc nw)) (nw.trans (M.property.1.2 wc mw))))
  intro A ha
  by_contra bad
  obtain ⟨K,sk,kc,kv,M,miss,others⟩ := lastMiss F cp live apart S sc sv sn
    ⟨⟨A,ha⟩,disjoint_left.mpr fun x xs xa => bad ⟨x,xs,xa⟩⟩
  obtain ⟨s,sm,absent,need⟩ := seed M.val M.property
  let V := fun i => K ∩ U i
  let B := {a : Finset (Fin n) | ∃ x, ∀ i, x ∈ V i ↔ i ∈ a}
  have real : RealizableIn B d :=
    ⟨V,fun _ => Iff.rfl,fun i => ⟨kc.isClosed.inter (geo i).1.isClosed,kv.inter (geo i).2⟩⟩
  have be : ∅ ∈ B := by
    obtain ⟨x,hx⟩ := (hu _).mp he
    exact ⟨x,fun i => ⟨fun hi => (hx i).mp hi.2,fun hi => (Finset.notMem_empty i hi).elim⟩⟩
  have sub : B ⊆ C := by
    rintro a ⟨x,hx⟩
    by_cases h : x ∈ K
    · exact (hu a).mpr ⟨x,fun i => ⟨fun hi => (hx i).mp ⟨h,hi⟩,
        fun hi => ((hx i).mpr hi).2⟩⟩
    · have e : a = ∅ := Finset.eq_empty_of_forall_notMem fun i hi => h ((hx i).mpr hi).1
      rwa [e]
  have hit {t} (st : s ⊆ t) {x} (kx : x ∈ K) (xt : x ∈ Region U t) :
      t ∈ (Finset.univ.filter fun a : Finset (Fin n) => s ⊆ a ∧ ∃ b ∈ B, a ⊆ b) := by
    obtain ⟨w,hw⟩ := pattern V x
    exact mem_cofaces.mpr ⟨st,w,⟨x,hw⟩,fun i hi => (hw i).mp ⟨kx,xt i hi⟩⟩
  have recover := keep be sub (show RealizableIn C d from
    ⟨U,hu,fun i => ⟨(geo i).1.isClosed,(geo i).2⟩⟩) real absent (k := M.val.card)
  have uniform : ∀ t ∈ (Finset.univ.filter fun t : Finset (Fin n) =>
      s ⊆ t ∧ ∃ a ∈ C, t ⊆ a), t ∉ (Finset.univ.filter fun t : Finset (Fin n) =>
      s ⊆ t ∧ ∃ a ∈ B, t ⊆ a) → (-1 : ℤ)^t.card = (-1 : ℤ)^M.val.card := by
    intro t ht lost
    obtain ⟨st,a,ac,ta⟩ := mem_cofaces.mp ht
    have only (N) (hn : Maximal (· ∈ C) N) (tn : t ⊆ N) : N = M.val := by
      let j : I := ⟨N,hn,s,st.trans tn,absent⟩
      by_contra ne
      obtain ⟨x,kx,xj⟩ := others j (fun e => ne (congrArg Subtype.val e))
      exact lost (hit st kx (fun i hi => xj i (tn hi)))
    obtain ⟨N,an,hn⟩ := (Set.toFinite C).exists_le_maximal ac
    have tm : t ⊆ M.val := (only N hn (ta.trans an)) ▸ (ta.trans an)
    have mt : M.val ⊆ t := by
      intro i hi
      by_contra it
      have te := Finset.subset_erase.mpr ⟨tm,it⟩
      obtain ⟨x,xs,xe⟩ := need i hi (fun h => it (st h))
        (fun L hl el => only L hl (te.trans el))
      exact lost (hit st (sk xs) (fun j hj => xe j (te hj)))
    rw [Finset.Subset.antisymm tm mt]
  obtain ⟨_,b,⟨x,hx⟩,mb⟩ := mem_cofaces.mp (recover uniform
    (mem_cofaces.mpr ⟨sm,M.val,M.property.1.1,Finset.Subset.refl _⟩))
  obtain ⟨i,hi⟩ := nz M
  exact disjoint_left.mp miss ((hx i).mpr (mb hi)).1 (fun j hj => ((hx j).mpr (mb hj)).2)

end ClosedGrowth
end

section
/-! A dimension bound from local Euler sums. Interpolation follows
PythonProgrammer77's R1.H1.R2, using the center and basis vectors.
https://github.com/lefttosolve2/open-math-agents/blob/a90d661d9e/reductions/neural-code-max-closed-dimension-grows.R1.H1.R2.lean
-/
open Set Metric ContinuousLinearMap
open scoped Classical
namespace ClosedGrowth
variable {n d r : ℕ}

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma interpolateFull (p : Fin (r + 1) → E) :
    ∃ F : (EuclideanSpace ℝ (Fin r)) →ᵃ[ℝ] E, ∀ j, ∃ v, ‖v‖ ≤ 1 ∧ F v = p j := by
  let b := p (Fin.last r)
  let L : (EuclideanSpace ℝ (Fin r)) →L[ℝ] E :=
    ∑ i : Fin r, (EuclideanSpace.proj i).smulRight (p i.castSucc - b)
  let e : Fin r → (EuclideanSpace ℝ (Fin r)) := fun i => EuclideanSpace.single i 1
  have he (i : Fin r) : ‖e i‖ = 1 := by simp [e]
  have hL (i : Fin r) : L (e i) = p i.castSucc - b := by
    unfold L
    rw [sum_apply]
    change (∑ j : Fin r, e i j • (p j.castSucc - b)) = _
    simp [e, ite_smul]
  refine ⟨L.toLinearMap.toAffineMap + AffineMap.const ℝ (EuclideanSpace ℝ (Fin r)) b, ?_⟩
  intro j
  induction j using Fin.lastCases with
  | last =>
    refine ⟨0,by simp,?_⟩
    change L 0 + b = _
    rw [map_zero,zero_add]
  | cast i =>
    refine ⟨e i, (he i).le, ?_⟩
    change L (e i) + b = _
    rw [hL, sub_add_cancel]

lemma interpolate {I : Type} [Fintype I]
    (hc : Fintype.card I ≤ r + 1) (p : I → E) :
    ∃ F : (EuclideanSpace ℝ (Fin r)) →ᵃ[ℝ] E, ∀ j, ∃ v, ‖v‖ ≤ 1 ∧ F v = p j := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card I ≤ Fintype.card (Fin (r + 1)) by simpa using hc)
  obtain ⟨F, hF⟩ := interpolateFull (r := r) (Function.extend f p (fun _ => 0))
  refine ⟨F, fun j => ?_⟩
  simpa only [f.injective.extend_apply] using hF (f j)

end


def Needs (a : Finset (Fin n)) (C : Set (Finset (Fin n))) : Prop :=
  ∃ s ⊆ a, s ∉ C

/-- The alternating sum over the faces containing a. -/
noncomputable def weight (C : Set (Finset (Fin n))) (a : Finset (Fin n)) : ℤ :=
  ∑ t ∈ (Finset.univ.filter fun t : Finset (Fin n) =>
    a ⊆ t ∧ ∃ b ∈ C, t ⊆ b), (-1 : ℤ)^t.card

variable {C S : Set (Finset (Fin n))}

/-- A small sample retaining the maximal words with a forbidden subset. -/
theorem sample (he : ∅ ∈ C) (h : RealizableIn C d)
    (sub : S ⊆ C) (hr : 1 ≤ r) (size : Nat.card S ≤ r+1)
    (ridges : ∀ M, Critical C M → ∃ s ⊆ M, s ∉ C ∧ ∀ i ∈ M, i ∉ s →
      (∀ N, Maximal (· ∈ C) N → M.erase i ⊆ N → N = M) →
        ∃ a ∈ S, M.erase i ⊆ a) :
    ∃ A, ∅ ∈ A ∧ S ⊆ A ∧ A ⊆ C ∧ (∀ M, Critical C M → M ∈ A) ∧ RealizableIn A r := by
  classical
  obtain ⟨U,hU,geo⟩ := compactModel he h
  choose p hp using fun a : S => (hU a.val).mp (sub a.property)
  rw [Nat.card_eq_fintype_card] at size
  obtain ⟨L,hl⟩ := interpolate (r := r) size p
  let E := EuclideanSpace ℝ (Fin r)
  let K := closedBall (0 : E) 1
  let V := fun i => K ∩ (L ⁻¹' U i)
  let A := {a : Finset (Fin n) | ∃ x, ∀ i, x ∈ V i ↔ i ∈ a}
  refine ⟨A,?_,?_,?_,?_,V,fun _ => Iff.rfl,fun i =>
    ⟨isClosed_closedBall.inter ((geo i).1.isClosed.preimage L.continuous_of_finiteDimensional),
     (convex_closedBall _ _).inter ((geo i).2.affine_preimage L)⟩⟩
  · let x : E := (2 : ℝ) • EuclideanSpace.single ⟨0, by omega⟩ 1
    have bad : x ∉ K := by
      simp [K,E,x,mem_closedBall,norm_smul]
    exact ⟨x,fun i => iff_of_false (fun h => bad h.1) (Finset.notMem_empty _)⟩
  · intro a ha
    obtain ⟨x,hx,hL⟩ := hl ⟨a,ha⟩
    have ok : x ∈ K := by simpa [K,mem_closedBall] using hx
    refine ⟨x,fun i => ?_⟩
    change (x ∈ K ∧ L x ∈ U i) ↔ _
    rw [and_iff_right ok,hL]
    exact hp ⟨a,ha⟩ i
  · rintro a ⟨x,hx⟩
    by_cases inside : x ∈ K
    · refine (hU a).mpr ⟨L x,fun i => ?_⟩
      exact (and_iff_right inside).symm.trans (hx i)
    · have eq : a = ∅ :=
        Finset.eq_empty_of_forall_notMem fun i hi => inside ((hx i).mpr hi).1
      rwa [eq]

  · intro M hm
    have seed : ∀ N, Critical C N → ∃ s ⊆ N, s ∉ C ∧ ∀ i ∈ N, i ∉ s →
        (∀ T, Maximal (· ∈ C) T → N.erase i ⊆ T → T = N) →
          (L '' K ∩ Region U (N.erase i)).Nonempty := by
      intro N hn
      obtain ⟨s,hs,miss,touch⟩ := ridges N hn
      refine ⟨s,hs,miss,?_⟩
      intro i hi ni priv
      obtain ⟨a,ha,ea⟩ := touch i hi ni priv
      obtain ⟨x,hx,hL⟩ := hl ⟨a,ha⟩
      exact ⟨p ⟨a,ha⟩,⟨x,by simpa [K,mem_closedBall] using hx,hL⟩,
        fun j hj => (hp ⟨a,ha⟩ j).mpr (ea hj)⟩
    have comp := (isCompact_closedBall (0 : E) 1).image L.continuous_of_finiteDimensional
    have cv := (convex_closedBall (0 : E) (1 : ℝ)).affine_image L
    obtain ⟨_,⟨x,hx,rfl⟩,xm⟩ := retainMaxima he U hU geo (L '' K) comp cv
      ⟨L 0,0,by simp [K],rfl⟩ seed M hm
    obtain ⟨w,hw⟩ := pattern U (L x)
    have mw : M ⊆ w := fun j hj => (hw j).mp (xm j hj)
    have eq := Finset.Subset.antisymm mw (hm.1.2 ((hU _).mpr ⟨_,hw⟩) mw)
    rw [eq]
    exact ⟨x,fun j => (and_iff_right hx).trans (hw j)⟩

/-- A word absent from the sample but with a forbidden subset must have
zero weight, since all of its cofaces survive in the sample. -/
theorem sampleCore (he : ∅ ∈ C) (h : RealizableIn C d)
    (sub : S ⊆ C) (hr : 1 ≤ r) (size : Nat.card S ≤ r+1)
    (zeros : ∀ a ∈ C, Needs a C → weight C a = 0 → a ∈ S)
    (ridges : ∀ M, Critical C M → ∃ s ⊆ M, s ∉ C ∧ ∀ i ∈ M, i ∉ s →
      (∀ N, Maximal (· ∈ C) N → M.erase i ⊆ N → N = M) →
        ∃ a ∈ S, M.erase i ⊆ a) :
    ∃ A, ∅ ∈ A ∧ S ⊆ A ∧ A ⊆ C ∧ RealizableIn A r ∧
      ∀ a ∈ C, a ∉ A → ∀ b ⊆ a, b ∈ C := by
  obtain ⟨A,ae,sa,ac,retain,ar⟩ := sample he h sub hr size ridges
  refine ⟨A,ae,sa,ac,ar,?_⟩
  intro a ha lost s ss
  by_contra miss
  have eq : (Finset.univ.filter fun t : Finset (Fin n) => a ⊆ t ∧ ∃ b ∈ C, t ⊆ b) =
      (Finset.univ.filter fun t : Finset (Fin n) => a ⊆ t ∧ ∃ b ∈ A, t ⊆ b) := by
    ext t
    rw [mem_cofaces,mem_cofaces]
    constructor
    · rintro ⟨at',b,hb,tb⟩
      obtain ⟨M,bm,hm⟩ := (Set.toFinite C).exists_le_maximal hb
      have tm : t ⊆ M := tb.trans bm
      exact ⟨at',M,retain M ⟨hm,s,ss.trans (at'.trans tm),miss⟩,tm⟩
    · rintro ⟨at',b,hb,tb⟩
      exact ⟨at',b,ac hb,tb⟩
  apply lost
  apply sa
  apply zeros a ha ⟨s,ss,miss⟩
  unfold weight
  rw [eq]
  exact missing ae ar lost

/-- A general dimension bound using only a sample and the neurons
occurring in the remaining downward-closed part of the code. -/
theorem sampleBound {p : ℕ} (he : ∅ ∈ C) (nf : Finset.univ ∉ C) (h : RealizableIn C d)
    (sub : S ⊆ C) (hr : 1 ≤ r) (size : Nat.card S ≤ r+1)
    (zeros : ∀ a ∈ C, Needs a C → weight C a = 0 → a ∈ S)
    (ridges : ∀ M, Critical C M → ∃ s ⊆ M, s ∉ C ∧ ∀ i ∈ M, i ∉ s →
      (∀ N, Maximal (· ∈ C) N → M.erase i ⊆ N → N = M) →
        ∃ a ∈ S, M.erase i ⊆ a)
    (e : Fin (p+1) ↪ Fin n)
    (supp : ∀ a ∈ C, a ∉ S → (∀ b ⊆ a, b ∈ C) →
      (∀ i ∈ a, i ∈ range e) ∧ ∃ j, e j ∉ a) :
    RealizableIn C (r+p) := by
  obtain ⟨A,ae,sa,ac,ar,free⟩ := sampleCore he h sub hr size zeros ridges
  -- Keep the chosen words in the restriction for the support test.
  exact addSupported ae nf ac ar free e (fun a ha na => supp a ha (fun sa' => na (sa sa')) (free a ha na))

end ClosedGrowth
end


section
open Set Module Metric
open scoped RealInnerProductSpace Classical Topology
namespace ClosedGrowth

abbrev Word (n : ℕ) := Finset (Fin n)
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Variant of local restoration cutting caps only for missing codewords `s ∉ B`.
Existing codewords in `B` keep their witnesses intact without needing local intersection safety. -/
theorem restoreLocalMissing {n d : ℕ} {C B : Set (Word n)} (he : ∅ ∈ C) (sub : B ⊆ C)
    (U : Fin n → Set (Space d)) (hU : Codes B U)
    (geom : ∀ i, IsClosed (U i) ∧ Convex ℝ (U i))
    (p : C → Space d) (O₀ : C → Set (Space d))
    (op₀ : ∀ s, IsOpen (O₀ s)) (mem₀ : ∀ s, p s ∈ O₀ s)
    (hp : ∀ s, ∀ i ∈ s.val, p s ∈ U i)
    (hpB : ∀ s : C, s.val ∈ B → ∀ i, p s ∈ U i ↔ i ∈ s.val)
    (ok : ∀ s : C, s.val ∉ B → ∀ x ∈ O₀ s, ∀ w, (∀ i, x ∈ U i ↔ i ∈ w) → w ∩ s.val ∈ C)
    (distinct : ∀ s w, s ≠ w → p s ≠ p w) :
    RealizableIn C (d + 1) := by
  classical
  let E := Space d
  let F := E × ℝ
  obtain ⟨L, hL⟩ := (finite_range (fun s => ‖p s‖ ^ 2)).bddAbove
  let R := L + 1
  have lt (s : C) : ‖p s‖ ^ 2 < R :=
    lt_of_le_of_lt (hL (mem_range_self s)) (lt_add_one _)
  let P := ContinuousLinearMap.fst ℝ E ℝ
  let Y := ContinuousLinearMap.snd ℝ E ℝ
  let sign (s : C) : ℝ := if s.val ∈ B then 1 else -1
  let q : C → F := fun s => (p s, sign s * (‖p s‖ ^ 2 - R))
  let f := fun s => sign s • Y - (2 : ℝ) • (innerSL ℝ (p s)).comp P
  have sep (s w : C) (ne : s ≠ w) : f s (q s) < f s (q w) := by
    change sign s * (sign s * (‖p s‖ ^ 2 - R)) - 2 * ⟪p s, p s⟫ <
      sign s * (sign w * (‖p w‖ ^ 2 - R)) - 2 * ⟪p s, p w⟫
    rw [real_inner_self_eq_norm_sq]
    have pos : 0 < ‖p s - p w‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (distinct s w ne)))
    rw [norm_sub_sq_real] at pos
    unfold sign
    by_cases a : s.val ∈ B <;> by_cases b : w.val ∈ B <;>
      simp only [a, b, if_true, if_false] <;> linarith [lt w]
  let O := fun s => P ⁻¹' O₀ s
  have op (s) : IsOpen (O s) := (op₀ s).preimage P.continuous
  have mem (s) : q s ∈ O s := mem₀ s
  obtain ⟨H, hH, out, locality⟩ := polytopeCuts q f sep O op mem
  let K := convexHull ℝ (range q)
  let V := fun i : Fin n => (K ∩ P ⁻¹' U i) ∩ ⋂ s : C, ⋂ (_ : s.val ∉ B), ⋂ (_ : i ∉ s.val), H s
  have reg (i) : IsClosed (V i) ∧ Convex ℝ (V i) :=
    ⟨(((finite_range q).isCompact_convexHull ℝ).isClosed.inter
        ((geom i).1.preimage P.continuous)).inter
        (isClosed_iInter fun s => isClosed_iInter fun _ => isClosed_iInter fun _ => (hH s).1),
     ((convex_convexHull ℝ _).inter ((geom i).2.linear_preimage P.toLinearMap)).inter
        (convex_iInter fun s => convex_iInter fun _ => convex_iInter fun _ => (hH s).2)⟩
  have cap (z : F) (hz : z ∈ K) (s : C) (hsB : s.val ∉ B) (hs : z ∉ H s) (i : Fin n) :
      z ∈ V i ↔ P z ∈ U i ∧ i ∈ s.val := by
    constructor
    · rintro ⟨⟨_, hi⟩, cut⟩
      refine ⟨hi, Classical.byContradiction fun bad => hs ?_⟩
      exact mem_iInter.mp (mem_iInter.mp (mem_iInter.mp cut s) hsB) bad
    · rintro ⟨hi, hm⟩
      refine ⟨⟨hz, hi⟩, mem_iInter.mpr fun w => mem_iInter.mpr fun _ => mem_iInter.mpr fun hw => ?_⟩
      exact (locality z hz s hs).2 w (fun e => hw (e ▸ hm))
  let e : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗ[ℝ] F :=
    LinearEquiv.ofFinrankEq _ _ (by simp [F, E, Space, finrank_prod])
  refine ⟨fun i => e ⁻¹' V i, ?_, fun i =>
    ⟨(reg i).1.preimage e.toLinearMap.continuous_of_finiteDimensional,
     (reg i).2.linear_preimage e.toLinearMap⟩⟩
  intro a
  constructor
  · intro ha
    let s : C := ⟨a, ha⟩
    have hk : q s ∈ K := subset_convexHull ℝ _ (mem_range_self _)
    by_cases hsB : s.val ∈ B
    · refine ⟨e.symm (q s), fun i => ?_⟩
      change e (e.symm (q s)) ∈ V i ↔ i ∈ s.val
      rw [e.apply_symm_apply]
      constructor
      · intro hvi
        exact (hpB s hsB i).mp hvi.1.2
      · intro hi
        refine ⟨⟨hk, (hpB s hsB i).mpr hi⟩,
          mem_iInter.mpr fun w => mem_iInter.mpr fun hwB => mem_iInter.mpr fun _ => ?_⟩
        exact (locality (q s) hk s (out s)).2 w (fun e => hwB (e ▸ hsB))
    · refine ⟨e.symm (q s), fun i => ?_⟩
      change e (e.symm (q s)) ∈ V i ↔ i ∈ s.val
      rw [e.apply_symm_apply, cap _ hk s hsB (out s)]
      exact ⟨And.right, fun hi => ⟨hp s i hi, hi⟩⟩
  · rintro ⟨x, hx⟩
    let z := e x
    change ∀ i, z ∈ V i ↔ i ∈ a at hx
    by_cases hz : z ∈ K
    · obtain ⟨w, hw⟩ := pattern U (P z)
      have hwB := (hU w).mpr ⟨_, hw⟩
      by_cases h : ∀ s : C, s.val ∉ B → z ∈ H s
      · have eq : a = w := Finset.ext fun i => (hx i).symm.trans
          (Iff.trans ⟨fun hi => hi.1.2, fun hi =>
            ⟨⟨hz, hi⟩, mem_iInter.mpr fun s => mem_iInter.mpr fun hsB =>
              mem_iInter.mpr fun _ => h s hsB⟩⟩ (hw i))
        rw [eq]
        exact sub hwB
      · push Not at h
        obtain ⟨s, hsB, hs⟩ := h
        have eq : a = w ∩ s.val := by
          ext i
          rw [← hx, cap _ hz s hsB hs, Finset.mem_inter, hw]
        rw [eq]
        exact ok s hsB (P z) (locality z hz s hs).1 w hw
    · have eq : a = ∅ := Finset.eq_empty_of_forall_notMem fun i hi =>
        hz ((hx i).mpr hi).1.1
      rwa [eq]

/-- Adding a single downward-closed codeword costs at most one dimension. -/
lemma addOneFree {n d : ℕ} {C A : Set (Word n)} (he : ∅ ∈ A) (nf : Finset.univ ∉ C)
    (sub : A ⊆ C) (hA : RealizableIn A d) (q : Word n) (hq : q ∈ C)
    (hfree : ∀ t ⊆ q, t ∈ C) :
    ∃ A', ∅ ∈ A' ∧ A ⊆ A' ∧ q ∈ A' ∧ A' ⊆ C ∧ RealizableIn A' (d + 1) := by
  classical
  by_cases hqA : q ∈ A
  · obtain ⟨U, hU, geo⟩ := hA
    let e : Space (d + 1) ≃ₗ[ℝ] Space d × ℝ :=
      LinearEquiv.ofFinrankEq _ _ (by simp [Space, finrank_prod])
    let P := (ContinuousLinearMap.fst ℝ (Space d) ℝ).comp e.toContinuousLinearMap
    refine ⟨A, he, Subset.rfl, hqA, sub, fun i => P ⁻¹' U i, ?_, fun i =>
      ⟨(geo i).1.preimage P.continuous, (geo i).2.linear_preimage P.toLinearMap⟩⟩
    intro a
    constructor
    · intro ha
      obtain ⟨x, hx⟩ := (hU a).mp ha
      refine ⟨e.symm (x, 0), fun i => ?_⟩
      simpa [P] using hx i
    · rintro ⟨x, hx⟩
      exact (hU a).mpr ⟨P x, hx⟩
  · have hqne : q.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun e => hqA (e ▸ he)
    let scoreMap : Fin n → Space 1 →ₗ[ℝ] ℝ :=
      fun i => if i ∈ q then (EuclideanSpace.proj (0 : Fin 1)).toLinearMap else 0
    let pos : Word n → Space 1 := fun _ => EuclideanSpace.single (0 : Fin 1) 1
    obtain ⟨U, V, hU, _, gv, old, add, legal⟩ :=
      scoreFields (D := {q}) he nf sub hA
        (fun a ha => by rwa [mem_singleton_iff.mp ha])
        (fun a ha b hb => hfree b (mem_singleton_iff.mp ha ▸ hb))
        scoreMap pos
        (by
          intro s hs i hi j
          have hsq : s = q := mem_singleton_iff.mp hs
          rw [hsq] at hi ⊢
          have h1 : scoreMap i (pos q) = 1 := by
            simp [scoreMap, pos, hi]
          by_cases hj : j ∈ q
          · have h2 : scoreMap j (pos q) = 1 := by simp [scoreMap, pos, hj]
            rw [h1, h2]
            exact ⟨le_rfl, fun _ => hj⟩
          · have h2 : scoreMap j (pos q) = 0 := by simp [scoreMap, hj]
            rw [h1, h2]
            exact ⟨by norm_num, fun h => by norm_num at h⟩)
    let X := Space d × Space 1
    let e : Space (d + 1) ≃ₗ[ℝ] X :=
      LinearEquiv.ofFinrankEq _ _ (by simp [X, Space, finrank_prod])
    let V' : Fin n → Set (Space (d + 1)) := fun i => e ⁻¹' V i
    let A' : Set (Word n) := {a | ∃ x : Space (d + 1), ∀ i, x ∈ V' i ↔ i ∈ a}
    have hA_sub : A ⊆ A' := by
      intro a ha
      obtain ⟨x, hx⟩ := (hU a).mp ha
      refine ⟨e.symm (x, 0), fun i => ?_⟩
      change e (e.symm (x, 0)) ∈ V i ↔ i ∈ a
      rw [e.apply_symm_apply, old, hx]
    refine ⟨A', hA_sub he, hA_sub, ?_, ?_, V', fun _ => Iff.rfl, fun i =>
      ⟨(gv i).1.isClosed.preimage e.toLinearMap.continuous_of_finiteDimensional,
       (gv i).2.linear_preimage e.toLinearMap⟩⟩
    · refine ⟨e.symm (0, pos q), fun i => ?_⟩
      change e (e.symm (0, pos q)) ∈ V i ↔ i ∈ q
      rw [e.apply_symm_apply]
      exact add q (mem_singleton q) i
    · rintro a ⟨x, hx⟩
      exact legal (e x) a hx

/-- Iteratively add all free codewords from a finite set `Q`, costing at most `Q.card` dimensions. -/
lemma addQFree {n : ℕ} {C : Set (Word n)} (nf : Finset.univ ∉ C) (Q : Finset (Word n)) :
    ∀ {d : ℕ} {A : Set (Word n)}, ∅ ∈ A → A ⊆ C → RealizableIn A d →
      ∃ A', ∅ ∈ A' ∧ A ⊆ A' ∧ A' ⊆ C ∧
        (∀ q ∈ Q, q ∈ C → (∀ t ⊆ q, t ∈ C) → q ∈ A') ∧
        RealizableIn A' (d + Q.card) := by
  classical
  induction Q using Finset.induction_on with
  | empty =>
    intro d A he sub hA
    exact ⟨A, he, Subset.rfl, sub, by simp, by simpa using hA⟩
  | @insert q Q hq ih =>
    intro d A he sub hA
    obtain ⟨A1, he1, sub1, subC1, hQ1, hR1⟩ := ih he sub hA
    rw [Finset.card_insert_of_notMem hq, ← Nat.add_assoc]
    by_cases hgood : q ∈ C ∧ ∀ t ⊆ q, t ∈ C
    · obtain ⟨A2, he2, sub2, hq2, subC2, hR2⟩ := addOneFree he1 nf subC1 hR1 q hgood.1 hgood.2
      refine ⟨A2, he2, sub1.trans sub2, subC2, ?_, hR2⟩
      intro x hx hxC hxfree
      rcases Finset.mem_insert.mp hx with rfl | hxQ
      · exact hq2
      · exact sub2 (hQ1 x hxQ hxC hxfree)
    · obtain ⟨A2, he2, sub2, _, subC2, hR2⟩ :=
        addOneFree he1 nf subC1 hR1 ∅ (subC1 he1) (fun t ht => by
          rw [Finset.subset_empty.mp ht]; exact subC1 he1)
      refine ⟨A2, he2, sub1.trans sub2, subC2, ?_, hR2⟩
      intro x hx hxC hxfree
      rcases Finset.mem_insert.mp hx with rfl | hxQ
      · exact (hgood ⟨hxC, hxfree⟩).elim
      · exact sub2 (hQ1 x hxQ hxC hxfree)

/-- Iteratively add all free codewords strictly inside sets of `B`, costing `∑ P ∈ B, (P.card - 1)`. -/
lemma addBFree {n : ℕ} {C : Set (Word n)} (nf : Finset.univ ∉ C) (B : Finset (Word n)) :
    (∀ P ∈ B, P.Nonempty) →
    ∀ {d : ℕ} {A : Set (Word n)}, ∅ ∈ A → A ⊆ C → RealizableIn A d →
      ∃ A', ∅ ∈ A' ∧ A ⊆ A' ∧ A' ⊆ C ∧
        (∀ P ∈ B, ∀ a ∈ C, (∀ t ⊆ a, t ∈ C) → a ⊂ P → a ∈ A') ∧
        RealizableIn A' (d + ∑ P ∈ B, (P.card - 1)) := by
  classical
  induction B using Finset.induction_on with
  | empty =>
    intro _ d A he sub hA
    exact ⟨A, he, Subset.rfl, sub, by simp, by simpa using hA⟩
  | @insert P B hP ih =>
    intro hne d A he sub hA
    obtain ⟨A1, he1, sub1, subC1, hB1, hR1⟩ :=
      ih (fun Q hQ => hne Q (Finset.mem_insert_of_mem hQ)) he sub hA
    rw [Finset.sum_insert hP, show d + ((P.card - 1) + ∑ x ∈ B, (x.card - 1)) =
      (d + ∑ x ∈ B, (x.card - 1)) + (P.card - 1) by omega]
    have hPne : P.Nonempty := hne P (Finset.mem_insert_self P B)
    have hPcard : P.card - 1 + 1 = P.card := Nat.sub_add_cancel hPne.card_pos
    let A2 : Set (Word n) := A1 ∪ {a | a ∈ C ∧ (∀ t ⊆ a, t ∈ C) ∧ a ⊂ P}
    have hA12 : A1 ⊆ A2 := subset_union_left
    have hA2C : A2 ⊆ C := union_subset subC1 (fun _ ha => ha.1)
    let e : Fin ((P.card - 1) + 1) ↪ Fin n :=
      ((finCongr hPcard).trans P.equivFin.symm).toEmbedding.trans (Function.Embedding.subtype _)
    have hrange : range e = (P : Set (Fin n)) := by
      ext i
      simp only [mem_range, Finset.mem_coe, e]
      constructor
      · rintro ⟨j, rfl⟩
        exact (P.equivFin.symm (finCongr hPcard j)).2
      · intro hi
        refine ⟨(finCongr hPcard).symm (P.equivFin ⟨i, hi⟩), ?_⟩
        simp
    have hR2 : RealizableIn A2 ((d + ∑ x ∈ B, (x.card - 1)) + (P.card - 1)) := by
      apply addSupported he1 (fun h => nf (hA2C h)) hA12 hR1
      · intro a ha na b hba
        have ha2 : a ∈ C ∧ (∀ t ⊆ a, t ∈ C) ∧ a ⊂ P := ha.resolve_left na
        exact Or.inr ⟨ha2.2.1 b hba, fun t ht => ha2.2.1 t (ht.trans hba), hba.trans_ssubset ha2.2.2⟩
      · intro a ha na
        have ha2 : a ∈ C ∧ (∀ t ⊆ a, t ∈ C) ∧ a ⊂ P := ha.resolve_left na
        constructor
        · intro i hi
          rw [hrange]
          exact ha2.2.2.1 hi
        · obtain ⟨x, hxP, hxa⟩ := Finset.exists_of_ssubset ha2.2.2
          have hxR : x ∈ range e := hrange.symm ▸ hxP
          obtain ⟨j, hj⟩ := hxR
          exact ⟨j, hj.symm ▸ hxa⟩
    refine ⟨A2, hA12 he1, sub1.trans hA12, hA2C, ?_, hR2⟩
    intro Q hQ a haC hafree haQ
    rcases Finset.mem_insert.mp hQ with rfl | hQB
    · exact Or.inr ⟨haC, hafree, haQ⟩
    · exact hA12 (hB1 Q hQB a haC hafree haQ)

/-- Compact separation: if finitely many compact sets have empty intersection, small closed
thickenings of them also have empty intersection. -/
lemma exists_delta_disjoint_cthickening {n d : ℕ}
    (U : Fin n → Set (Space d)) (hcomp : ∀ i, IsCompact (U i))
    (b : Word n) (hempty : ⋂ i ∈ b, U i = ∅) :
    ∃ δ : ℝ, 0 < δ ∧ ⋂ i ∈ b, cthickening δ (U i) = ∅ := by
  classical
  by_cases hne : ∃ i ∈ b, U i = ∅
  · obtain ⟨i, hib, hi0⟩ := hne
    refine ⟨1, one_pos, eq_empty_iff_forall_notMem.mpr fun x hx => ?_⟩
    have hx' : x ∈ cthickening 1 (U i) := (mem_iInter₂.mp hx) i hib
    rw [hi0, cthickening_empty] at hx'
    exact hx'
  · push Not at hne
    rcases b.eq_empty_or_nonempty with rfl | hbne
    · exfalso
      have : (0 : Space d) ∈ ⋂ i ∈ (∅ : Word n), U i := by simp
      rw [hempty] at this
      exact this
    · obtain ⟨i₀, hi₀b⟩ := hbne
      have hi₀ne : (U i₀).Nonempty := hne i₀ hi₀b
      let g : Space d → ℝ := fun y => ∑ i ∈ b, infDist y (U i)
      have hg_cont : Continuous g :=
        continuous_finsetSum b fun i _ => continuous_infDist_pt (U i)
      obtain ⟨y₀, hy₀, hmin⟩ := (hcomp i₀).exists_isMinOn hi₀ne hg_cont.continuousOn
      have hg_pos : 0 < g y₀ := by
        have hnotall : ∃ i ∈ b, y₀ ∉ U i := by
          by_contra hall
          push Not at hall
          have : y₀ ∈ ⋂ i ∈ b, U i := mem_iInter₂.mpr hall
          rw [hempty] at this
          exact this
        obtain ⟨i₁, hi₁b, hy₀n⟩ := hnotall
        have hpos1 : 0 < infDist y₀ (U i₁) := by
          have hnn : 0 ≤ infDist y₀ (U i₁) := infDist_nonneg
          have hne0 : infDist y₀ (U i₁) ≠ 0 := by
            intro hz
            rw [(hcomp i₁).isClosed.mem_iff_infDist_zero (hne i₁ hi₁b)] at hy₀n
            exact hy₀n hz
          exact lt_of_le_of_ne hnn (Ne.symm hne0)
        exact Finset.sum_pos' (fun i _ => infDist_nonneg) ⟨i₁, hi₁b, hpos1⟩
      let δ : ℝ := g y₀ / (2 * (b.card : ℝ) + 1)
      have hδpos : 0 < δ := div_pos hg_pos (by positivity)
      refine ⟨δ, hδpos, eq_empty_iff_forall_notMem.mpr fun x hx => ?_⟩
      have hxi₀ : x ∈ cthickening δ (U i₀) := mem_iInter₂.mp hx i₀ hi₀b
      rw [(hcomp i₀).cthickening_eq_biUnion_closedBall hδpos.le] at hxi₀
      obtain ⟨y, hyU, hxy⟩ := mem_iUnion₂.mp hxi₀
      have hdist : dist y x ≤ δ := by
        rw [dist_comm]
        exact mem_closedBall.mp hxy
      have hbound : g y ≤ (b.card : ℝ) * (2 * δ) := by
        have hterm : ∀ i ∈ b, infDist y (U i) ≤ 2 * δ := by
          intro i hib
          have hxi : x ∈ cthickening δ (U i) := mem_iInter₂.mp hx i hib
          rw [(hcomp i).cthickening_eq_biUnion_closedBall hδpos.le] at hxi
          obtain ⟨z, hzU, hxz⟩ := mem_iUnion₂.mp hxi
          have hxz' : dist x z ≤ δ := mem_closedBall.mp hxz
          calc infDist y (U i)
              ≤ dist y z := infDist_le_dist_of_mem hzU
            _ ≤ dist y x + dist x z := dist_triangle y x z
            _ ≤ δ + δ := add_le_add hdist hxz'
            _ = 2 * δ := by ring
        calc g y = ∑ i ∈ b, infDist y (U i) := rfl
          _ ≤ ∑ _i ∈ b, (2 * δ) := Finset.sum_le_sum hterm
          _ = (b.card : ℝ) * (2 * δ) := by simp
      have hle_min : g y₀ ≤ g y := hmin hyU
      have hlt : (b.card : ℝ) * (2 * δ) < g y₀ := by
        have hden : 0 < 2 * (b.card : ℝ) + 1 := by positivity
        dsimp only [δ]
        rw [← mul_assoc, mul_div_assoc', div_lt_iff₀ hden]
        nlinarith [hg_pos]
      linarith

/-- Uniform thickening of the letters in `G` preserves all witnesses of `A`, keeps all
patterns legal in `C` under the group-enlargement condition, and puts `U i` into `interior (V i)`. -/
lemma uniformEnlargeG {n d : ℕ} {C A : Set (Word n)} (he : ∅ ∈ A) (hAC : A ⊆ C)
    (G : Word n)
    (hEnlarge : ∀ t, t ∉ C → (∃ a ∈ C, t ⊆ a) →
      (∀ x ∈ C, t \ G ⊆ x → ¬ x ⊆ t) ∨
      ∃ i ∈ t, i ∈ G ∧ ∀ x ∈ C, i ∈ x → ∃ j ∈ x, j ∈ G ∧ j ∉ t)
    (U : Fin n → Set (Space d)) (hU : Codes A U) (geo : ∀ i, IsCompact (U i) ∧ Convex ℝ (U i))
    (wit : A → Space d) (hwit : ∀ a : A, ∀ i, wit a ∈ U i ↔ i ∈ a.val) :
    ∃ V : Fin n → Set (Space d),
      (∀ i, IsCompact (V i) ∧ Convex ℝ (V i)) ∧
      (∀ i, U i ⊆ V i) ∧
      (∀ i ∈ G, U i ⊆ interior (V i)) ∧
      (∀ a : A, ∀ i, wit a ∈ V i ↔ i ∈ a.val) ∧
      (∀ x w, (∀ i, x ∈ V i ↔ i ∈ w) → w ∈ C) := by
  classical
  -- Step 1: positive radii separating every non-face `b`
  let BadB : Finset (Word n) := Finset.univ.filter fun b => ¬ ∃ a ∈ A, b ⊆ a
  have hbad_delta : ∀ b ∈ BadB, ∃ δ : ℝ, 0 < δ ∧ ⋂ i ∈ b, cthickening δ (U i) = ∅ := by
    intro b hb
    have hno : ¬ ∃ a ∈ A, b ⊆ a := (Finset.mem_filter.mp hb).2
    refine exists_delta_disjoint_cthickening U (fun i => (geo i).1) b ?_
    refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
    obtain ⟨w, hw⟩ := pattern U x
    have hwA : w ∈ A := (hU w).mpr ⟨x, hw⟩
    exact hno ⟨w, hwA, fun i hib => (hw i).mp (mem_iInter₂.mp hx i hib)⟩
  choose δB hδB_pos hδB_disj using hbad_delta
  -- Step 2: positive radii keeping every witness `wit a` outside `U i` when `i ∉ a`
  let BadP : Finset (A × Fin n) := Finset.univ.filter fun p => p.2 ∉ p.1.val
  have hbad_pt : ∀ p ∈ BadP, ∃ δ : ℝ, 0 < δ ∧ wit p.1 ∉ cthickening δ (U p.2) := by
    intro p hp
    have hnot : wit p.1 ∉ U p.2 := fun h => (Finset.mem_filter.mp hp).2 ((hwit p.1 p.2).mp h)
    rcases (U p.2).eq_empty_or_nonempty with h0 | hne
    · exact ⟨1, one_pos, by rw [h0, cthickening_empty]; exact notMem_empty _⟩
    · have hpos : 0 < infDist (wit p.1) (U p.2) := by
        have hnn : 0 ≤ infDist (wit p.1) (U p.2) := infDist_nonneg
        have hne0 : infDist (wit p.1) (U p.2) ≠ 0 := by
          intro hz
          rw [(geo p.2).1.isClosed.mem_iff_infDist_zero hne] at hnot
          exact hnot hz
        exact lt_of_le_of_ne hnn (Ne.symm hne0)
      refine ⟨infDist (wit p.1) (U p.2) / 2, half_pos hpos, ?_⟩
      intro hmem
      rw [(geo p.2).1.cthickening_eq_biUnion_closedBall (half_pos hpos).le] at hmem
      obtain ⟨y, hyU, hdist⟩ := mem_iUnion₂.mp hmem
      have h1 : infDist (wit p.1) (U p.2) ≤ dist (wit p.1) y := infDist_le_dist_of_mem hyU
      have h2 : dist (wit p.1) y ≤ infDist (wit p.1) (U p.2) / 2 := mem_closedBall.mp hdist
      linarith
  choose δP hδP_pos hδP_out using hbad_pt
  -- Combine into one single uniform positive radius δ
  let Rset : Finset ℝ :=
    insert (1 : ℝ) ((BadB.attach.image fun b => δB b.1 b.2) ∪ (BadP.attach.image fun p => δP p.1 p.2))
  have hRne : Rset.Nonempty := Finset.insert_nonempty _ _
  let δ : ℝ := Rset.min' hRne
  have hδpos : 0 < δ := by
    have hmem := Rset.min'_mem hRne
    rcases Finset.mem_insert.mp hmem with h1 | hu
    · dsimp only [δ]; linarith
    · rcases Finset.mem_union.mp hu with hb | hp
      · obtain ⟨b, _, hb'⟩ := Finset.mem_image.mp hb
        dsimp only [δ]; rw [← hb']; exact hδB_pos b.1 b.2
      · obtain ⟨p, _, hp'⟩ := Finset.mem_image.mp hp
        dsimp only [δ]; rw [← hp']; exact hδP_pos p.1 p.2
  have hδ_le_B : ∀ b (hb : b ∈ BadB), δ ≤ δB b hb := fun b hb =>
    Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨⟨b, hb⟩, Finset.mem_attach _ _, rfl⟩)))
  have hδ_le_P : ∀ p (hp : p ∈ BadP), δ ≤ δP p hp := fun p hp =>
    Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨⟨p, hp⟩, Finset.mem_attach _ _, rfl⟩)))
  let V : Fin n → Set (Space d) := fun i => if i ∈ G then cthickening δ (U i) else U i
  have hUV : ∀ i, U i ⊆ V i := by
    intro i
    dsimp only [V]
    split_ifs
    · exact self_subset_cthickening (U i)
    · exact Subset.rfl
  refine ⟨V, ?_, hUV, ?_, ?_, ?_⟩
  · intro i
    dsimp only [V]
    split_ifs
    · exact ⟨(geo i).1.cthickening, (geo i).2.cthickening δ⟩
    · exact geo i
  · intro i hiG
    simp only [V, if_pos hiG]
    exact (self_subset_thickening hδpos (U i)).trans (thickening_subset_interior_cthickening _ _)
  · intro a i
    constructor
    · intro hmem
      by_contra hni
      have hp : (a, i) ∈ BadP := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hni⟩
      dsimp only [V] at hmem
      split_ifs at hmem with hiG
      · exact hδP_out (a, i) hp (cthickening_mono (hδ_le_P (a, i) hp) (U i) hmem)
      · exact hni ((hwit a i).mp hmem)
    · intro hi
      exact hUV i ((hwit a i).mpr hi)
  · intro x t ht
    by_contra htC
    have hface : ∃ a ∈ C, t ⊆ a := by
      by_contra hno
      have hb : t ∈ BadB := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun ⟨a, haA, hta⟩ =>
        hno ⟨a, hAC haA, hta⟩⟩
      have hxin : x ∈ ⋂ i ∈ t, cthickening (δB t hb) (U i) := by
        refine mem_iInter₂.mpr fun i hit => ?_
        have hxV : x ∈ V i := (ht i).mpr hit
        dsimp only [V] at hxV
        split_ifs at hxV with hiG
        · exact cthickening_mono (hδ_le_B t hb) (U i) hxV
        · exact self_subset_cthickening (U i) hxV
      rw [hδB_disj t hb] at hxin
      exact hxin
    rcases hEnlarge t htC hface with h1 | ⟨i, hit, hiG, h2⟩
    · obtain ⟨y, hy⟩ := pattern U x
      have hyC : y ∈ C := hAC ((hU y).mpr ⟨x, hy⟩)
      have hsub1 : t \ G ⊆ y := by
        intro j hj
        obtain ⟨hjt, hjG⟩ := Finset.mem_sdiff.mp hj
        have hxV : x ∈ V j := (ht j).mpr hjt
        simp only [V, if_neg hjG] at hxV
        exact (hy j).mp hxV
      have hsub2 : y ⊆ t := fun j hj => (ht j).mp (hUV j ((hy j).mpr hj))
      exact h1 y hyC hsub1 hsub2
    · have hxi : x ∈ cthickening δ (U i) := by
        have hxV := (ht i).mpr hit
        simpa only [V, if_pos hiG] using hxV
      rw [(geo i).1.cthickening_eq_biUnion_closedBall hδpos.le] at hxi
      obtain ⟨y, hyU, hxy⟩ := mem_iUnion₂.mp hxi
      obtain ⟨wy, hwy⟩ := pattern U y
      have hwyC : wy ∈ C := hAC ((hU wy).mpr ⟨y, hwy⟩)
      have hiwy : i ∈ wy := (hwy i).mp hyU
      obtain ⟨j, hjwy, hjG, hjt⟩ := h2 wy hwyC hiwy
      have hyUj : y ∈ U j := (hwy j).mpr hjwy
      have hxj : x ∈ cthickening δ (U j) := by
        rw [(geo j).1.cthickening_eq_biUnion_closedBall hδpos.le]
        exact mem_iUnion₂.mpr ⟨y, hyUj, hxy⟩
      have hxVj : x ∈ V j := by simpa only [V, if_pos hjG] using hxj
      exact hjt ((ht j).mp hxVj)

end ClosedGrowth
end

open Set Module Metric
open scoped Classical BigOperators

theorem OMA.solution : OMA.R_neural_code_max_closed_dimension_grows_R1_H1_R1_H2_R1_H3_R1_H4_R1.H2 := by
  rintro n C he nf ⟨d, hreal⟩ ⟨S, m, Q, B, G, hSC, hm2, hSm, hBne, hdim, hCrit, hFree, hEnlarge, hAnchor⟩
  -- Step 1: sample from S in dimension m - 1
  have hr1 : 1 ≤ m - 1 := by omega
  have hSsize : Nat.card S ≤ (m - 1) + 1 := by omega
  have hridges : ∀ M, ClosedGrowth.Critical C M → ∃ s ⊆ M, s ∉ C ∧ ∀ i ∈ M, i ∉ s →
      (∀ N, Maximal (· ∈ C) N → M.erase i ⊆ N → N = M) → ∃ a ∈ S, M.erase i ⊆ a := by
    intro M hm
    rcases hCrit M hm.1 hm.2 with hMS | ⟨t, htM, htC, hshare⟩
    · obtain ⟨t, htM, htC⟩ := hm.2
      exact ⟨t, htM, htC, fun i _ _ _ => ⟨M, hMS, Finset.erase_subset i M⟩⟩
    · refine ⟨t, htM, htC, fun i hiM hit hpriv => ?_⟩
      obtain ⟨N, hNmax, hMN, hne⟩ := hshare i hiM hit
      exact (hne (hpriv N hNmax hMN)).elim
  obtain ⟨A0, he0, hSA0, hA0C, hCritA0, hR0⟩ :=
    ClosedGrowth.sample (r := m - 1) he hreal hSC hr1 hSsize hridges
  -- Every critical word with nonzero Euler weight is automatically in A0
  have hWeightA0 : ∀ a ∈ C, (∃ t ⊆ a, t ∉ C) →
      (∑ t ∈ Finset.univ.filter (fun t => a ⊆ t ∧ ∃ b ∈ C, t ⊆ b), (-1 : ℤ) ^ t.card) ≠ 0 →
      a ∈ A0 := by
    intro a ha ⟨s, hsa, hsC⟩ hne0
    by_contra ha0
    have heq : (Finset.univ.filter fun t : Finset (Fin n) => a ⊆ t ∧ ∃ b ∈ C, t ⊆ b) =
        (Finset.univ.filter fun t : Finset (Fin n) => a ⊆ t ∧ ∃ b ∈ A0, t ⊆ b) := by
      ext t
      rw [ClosedGrowth.mem_cofaces, ClosedGrowth.mem_cofaces]
      constructor
      · rintro ⟨hat, b, hbC, htb⟩
        obtain ⟨M, hbM, hMmax⟩ := (Set.toFinite C).exists_le_maximal hbC
        have htM : t ⊆ M := htb.trans hbM
        exact ⟨hat, M, hCritA0 M ⟨hMmax, s, hsa.trans (hat.trans htM), hsC⟩, htM⟩
      · rintro ⟨hat, b, hbA0, htb⟩
        exact ⟨hat, b, hA0C hbA0, htb⟩
    rw [heq] at hne0
    exact hne0 (ClosedGrowth.missing he0 hR0 ha0)
  -- Step 2: add free maximal words via Q and B
  obtain ⟨AQ, heQ, hA0AQ, hAQC, hQmem, hRQ⟩ := ClosedGrowth.addQFree nf Q he0 hA0C hR0
  obtain ⟨A1, he1, hAQA1, hA1C, hBmem, hR1⟩ := ClosedGrowth.addBFree nf B hBne heQ hAQC hRQ
  set d1 : ℕ := (m - 1) + Q.card + ∑ P ∈ B, (P.card - 1)
  have hA0A1 : A0 ⊆ A1 := hA0AQ.trans hAQA1
  have hMaxA1 : ∀ M, Maximal (· ∈ C) M → M ∈ A1 := by
    intro M hMmax
    by_cases hcr : ∃ t ⊆ M, t ∉ C
    · exact hA0A1 (hCritA0 M ⟨hMmax, hcr⟩)
    · push Not at hcr
      by_cases hMS : M ∈ S
      · exact hA0A1 (hSA0 hMS)
      · rcases hFree M hMmax hMS hcr with hMQ | ⟨P, hPB, hMP⟩
        · exact hAQA1 (hQmem M hMQ hMmax.1 hcr)
        · exact hBmem P hPB M hMmax.1 hcr hMP
  -- Step 3: take compact model of A1 and uniformly thicken G
  obtain ⟨U, hU, hgeoU⟩ := ClosedGrowth.compactModel he1 hR1
  choose wit hwit using fun a : A1 => (hU a.val).mp a.property
  obtain ⟨V, hgeoV, hUV, hGint, hwitV, hVlegal⟩ :=
    ClosedGrowth.uniformEnlargeG he1 hA1C G hEnlarge U hU hgeoU wit hwit
  let B1 : Set (ClosedGrowth.Word n) := {w | ∃ x : ClosedGrowth.Space d1, ∀ i, x ∈ V i ↔ i ∈ w}
  have hA1B1 : A1 ⊆ B1 := fun a ha => ⟨wit ⟨a, ha⟩, hwitV ⟨a, ha⟩⟩
  have hB1C : B1 ⊆ C := fun _ ⟨x, hx⟩ => hVlegal x _ hx
  -- Step 4: lift V to Space (d1 + 1) by crossing with [0, 1] to assign distinct heights
  let X1 := ClosedGrowth.Space d1 × ℝ
  let e1 : ClosedGrowth.Space (d1 + 1) ≃ₗ[ℝ] X1 :=
    LinearEquiv.ofFinrankEq _ _ (by simp [X1, ClosedGrowth.Space, finrank_prod])
  let V1 : Fin n → Set (ClosedGrowth.Space (d1 + 1)) :=
    fun i => e1 ⁻¹' (V i ×ˢ Icc (0 : ℝ) 1)
  have hgeoV1 : ∀ i, IsClosed (V1 i) ∧ Convex ℝ (V1 i) := fun i =>
    ⟨((hgeoV i).1.isClosed.prod isClosed_Icc).preimage e1.toLinearMap.continuous_of_finiteDimensional,
     ((hgeoV i).2.prod (convex_Icc 0 1)).linear_preimage e1.toLinearMap⟩
  have hCodesV1 : Codes B1 V1 := by
    intro a
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨e1.symm (x, (1 / 2 : ℝ)), fun i => ?_⟩
      change e1 (e1.symm (x, (1 / 2 : ℝ))) ∈ V i ×ˢ Icc (0 : ℝ) 1 ↔ i ∈ a
      rw [e1.apply_symm_apply, mem_prod]
      have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
      rw [and_iff_left hhalf]
      exact hx i
    · rintro ⟨z, hz⟩
      by_cases ht : (e1 z).2 ∈ Icc (0 : ℝ) 1
      · refine ⟨(e1 z).1, fun i => ?_⟩
        have hzi := hz i
        change e1 z ∈ V i ×ˢ Icc (0 : ℝ) 1 ↔ i ∈ a at hzi
        rw [mem_prod, and_iff_left ht] at hzi
        exact hzi
      · have ha0 : a = ∅ := Finset.eq_empty_of_forall_notMem fun i hi => by
          have hzi := (hz i).mpr hi
          change e1 z ∈ V i ×ˢ Icc (0 : ℝ) 1 at hzi
          exact ht hzi.2
        rw [ha0]
        exact hA1B1 he1
  -- Enumerate C to assign distinct heights in (0, 1)
  let eC : C ≃ Fin (Fintype.card C) := Fintype.equivFin C
  let height : C → ℝ := fun s => ((eC s : ℕ) + 1 : ℝ) / ((Fintype.card C : ℝ) + 1)
  have hheight_mem : ∀ s : C, height s ∈ Ioo (0 : ℝ) 1 := by
    intro s
    have hlt : (eC s : ℕ) < Fintype.card C := (eC s).isLt
    have hden : (0 : ℝ) < (Fintype.card C : ℝ) + 1 := by positivity
    constructor
    · exact div_pos (by positivity) hden
    · rw [div_lt_one hden]
      have : ((eC s : ℕ) : ℝ) + 1 ≤ (Fintype.card C : ℝ) := by exact_mod_cast hlt
      linarith
  have hheight_inj : Function.Injective height := by
    intro s w h
    have hden : (Fintype.card C : ℝ) + 1 ≠ 0 := by positivity
    have h1 : ((eC s : ℕ) : ℝ) + 1 = ((eC w : ℕ) : ℝ) + 1 := by
      dsimp only [height] at h
      exact (div_left_inj' hden).mp h
    have h2 : (eC s : ℕ) = (eC w : ℕ) := by exact_mod_cast add_right_cancel h1
    exact eC.injective (Fin.ext h2)
  -- For each s : C choose its base point xBase s ∈ Space d1 and open neighborhood OBase s ⊆ Space d1
  have hchoice : ∀ s : C, ∃ (x : ClosedGrowth.Space d1) (O : Set (ClosedGrowth.Space d1)),
      IsOpen O ∧ x ∈ O ∧ (∀ i ∈ s.val, x ∈ V i) ∧
      (s.val ∈ B1 → ∀ i, x ∈ V i ↔ i ∈ s.val) ∧
      (s.val ∉ B1 → ∀ y ∈ O, ∀ w, (∀ i, y ∈ V i ↔ i ∈ w) → w ∩ s.val ∈ C) := by
    intro s
    by_cases hsB : s.val ∈ B1
    · obtain ⟨x, hx⟩ := hsB
      exact ⟨x, Set.univ, isOpen_univ, mem_univ x, fun i hi => (hx i).mpr hi,
        fun _ => hx, fun hno => (hno ⟨x, hx⟩).elim⟩
    · by_cases hcr : ∃ t ⊆ s.val, t ∉ C
      · have hsS : s.val ∉ S := fun h => hsB (hA1B1 (hA0A1 (hSA0 h)))
        have hsW : (∑ t ∈ Finset.univ.filter (fun t => s.val ⊆ t ∧ ∃ b ∈ C, t ⊆ b),
            (-1 : ℤ) ^ t.card) = 0 := by
          by_contra hne0
          exact hsB (hA1B1 (hA0A1 (hWeightA0 s.val s.property hcr hne0)))
        rcases hAnchor s.val s.property hcr with h1 | h2 | ⟨M, hMmax, hsM, hsafe⟩
        · exact (hsS h1).elim
        · exact (h2 hsW).elim
        · have hMA1 : M ∈ A1 := hMaxA1 M hMmax
          let x : ClosedGrowth.Space d1 := wit ⟨M, hMA1⟩
          let O : Set (ClosedGrowth.Space d1) :=
            (⋂ i ∈ G ∩ M, interior (V i)) ∩ (⋂ j, ⋂ (_ : j ∉ M), (V j)ᶜ)
          have hOopen : IsOpen O :=
            (isOpen_biInter_finset fun _ _ => isOpen_interior).inter
              (isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ =>
                (hgeoV j).1.isClosed.isOpen_compl)
          have hxO : x ∈ O := by
            refine ⟨mem_iInter₂.mpr fun i hi => ?_, mem_iInter₂.mpr fun j hj hxj => ?_⟩
            · obtain ⟨hiG, hiM⟩ := Finset.mem_inter.mp hi
              exact hGint i hiG ((hwit ⟨M, hMA1⟩ i).mpr hiM)
            · exact hj ((hwitV ⟨M, hMA1⟩ j).mp hxj)
          refine ⟨x, O, hOopen, hxO, fun i hi => (hwitV ⟨M, hMA1⟩ i).mpr (hsM hi),
            fun h => (hsB h).elim, fun _ y hy w hw => ?_⟩
          have hwC : w ∈ C := hVlegal y w hw
          have hGMw : G ∩ M ⊆ w := fun i hi =>
            (hw i).mp (interior_subset (mem_iInter₂.mp hy.1 i hi))
          have hwM : w ⊆ M := fun j hj => Classical.byContradiction fun hjM =>
            mem_iInter₂.mp hy.2 j hjM ((hw j).mpr hj)
          exact hsafe w hwC hGMw hwM
      · push Not at hcr
        obtain ⟨M, hsM, hMmax⟩ := (Set.toFinite C).exists_le_maximal s.property
        have hMA1 : M ∈ A1 := hMaxA1 M hMmax
        refine ⟨wit ⟨M, hMA1⟩, Set.univ, isOpen_univ, mem_univ _,
          fun i hi => (hwitV ⟨M, hMA1⟩ i).mpr (hsM hi),
          fun h => (hsB h).elim,
          fun _ _ _ w _ => hcr (w ∩ s.val) Finset.inter_subset_right⟩
  choose xBase OBase hOopen hxO hxV hxB hsafe using hchoice
  let p1 : C → ClosedGrowth.Space (d1 + 1) := fun s => e1.symm (xBase s, height s)
  let O1 : C → Set (ClosedGrowth.Space (d1 + 1)) :=
    fun s => e1 ⁻¹' (OBase s ×ˢ Ioo (0 : ℝ) 1)
  have hfinal : RealizableIn C (d1 + 1 + 1) := by
    apply ClosedGrowth.restoreLocalMissing he hB1C V1 hCodesV1 hgeoV1 p1 O1
    · intro s
      exact ((hOopen s).prod isOpen_Ioo).preimage e1.toLinearMap.continuous_of_finiteDimensional
    · intro s
      change e1 (e1.symm (xBase s, height s)) ∈ OBase s ×ˢ Ioo (0 : ℝ) 1
      rw [e1.apply_symm_apply]
      exact ⟨hxO s, hheight_mem s⟩
    · intro s i hi
      change e1 (e1.symm (xBase s, height s)) ∈ V i ×ˢ Icc (0 : ℝ) 1
      rw [e1.apply_symm_apply]
      have hh := hheight_mem s
      exact ⟨hxV s i hi, hh.1.le, hh.2.le⟩
    · intro s hsB i
      change e1 (e1.symm (xBase s, height s)) ∈ V i ×ˢ Icc (0 : ℝ) 1 ↔ i ∈ s.val
      rw [e1.apply_symm_apply, mem_prod]
      have hh := hheight_mem s
      rw [and_iff_left (show height s ∈ Icc (0 : ℝ) 1 from ⟨hh.1.le, hh.2.le⟩)]
      exact hxB s hsB i
    · intro s hsB z hz w hw
      have hz' : (e1 z).1 ∈ OBase s ∧ (e1 z).2 ∈ Ioo (0 : ℝ) 1 := hz
      have hcc : (e1 z).2 ∈ Icc (0 : ℝ) 1 := ⟨hz'.2.1.le, hz'.2.2.le⟩
      have hwV : ∀ i, (e1 z).1 ∈ V i ↔ i ∈ w := fun i => by
        have hwi := hw i
        change e1 z ∈ V i ×ˢ Icc (0 : ℝ) 1 ↔ i ∈ w at hwi
        rwa [mem_prod, and_iff_left hcc] at hwi
      exact hsafe s hsB (e1 z).1 hz'.1 w hwV
    · intro s w hne heq
      have h1 : (xBase s, height s) = (xBase w, height w) := e1.symm.injective heq
      exact hne (hheight_inj (congrArg Prod.snd h1))
  refine ⟨d1 + 1 + 1, ?_, hfinal⟩
  have : d1 + 1 + 1 = m + 1 + (Q.card + ∑ P ∈ B, (P.card - 1)) := by
    dsimp only [d1]
    omega
  omega
