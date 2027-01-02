import OMAReductions.R_mo_308367_R1

/-!
# Bounded matrix realization for depth three

Reduction and statement by @SirMacke, using earlier definitions by @deepqntm.
Proof for H1 by @deetilya.

We work in the relative commutants. Compression against a scalar corner gives
a trace bound for projections one level higher. After splitting projections,
we count the simple summands of the inclusion. The reverse trace equation
comes from reconstructing a projection on the stabilized sandwich span.

Write t and s for the traces of representatives of the simple summands
at levels two and three. The matrix b of multiplicities satisfies
b s = t and bᵀ t = x s. Thus (t, √x s) is a positive eigenvector for the
bipartite adjacency matrix with eigenvalue √x. A weighted Cauchy–Schwarz
bound also applies on adding isolated vertices.
-/

noncomputable section
namespace JonesGraph
open OMA.S_mo_308367 VonNeumannAlgebra
open scoped InnerProductSpace ComplexConjugate
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A B C : VonNeumannAlgebra H} {ξ : H} {p q r y z e : H →L[ℂ] H} {x : ℝ}

/-- The relative commutant as a concrete von Neumann algebra. -/
def rel (N M : VonNeumannAlgebra H) : VonNeumannAlgebra H where
  toStarSubalgebra := M.toStarSubalgebra ⊓ N.commutant.toStarSubalgebra
  centralizer_centralizer' := by
    refine Set.Subset.antisymm ?_ Set.subset_centralizer_centralizer
    intro a ha
    constructor
    · have h := Set.centralizer_subset (Set.centralizer_subset
        (show (↑(M.toStarSubalgebra ⊓ N.commutant.toStarSubalgebra) : Set (H →L[ℂ] H)) ⊆ M
          from fun _ h => h.1)) ha
      rwa [M.centralizer_centralizer] at h
    · have h := Set.centralizer_subset (Set.centralizer_subset
        (show (↑(M.toStarSubalgebra ⊓ N.commutant.toStarSubalgebra) : Set (H →L[ℂ] H)) ⊆ N.commutant
          from fun _ h => h.2)) ha
      rwa [N.commutant.centralizer_centralizer] at h

lemma mem_rel : y ∈ rel A B ↔ y ∈ B ∧ ∀ a ∈ A, a * y = y * a := by
  change y ∈ B ∧ y ∈ A.commutant ↔ _
  rw [mem_commutant_iff]

lemma vsmul (c : ℂ) (hy : y ∈ A) : c • y ∈ A :=
  A.toStarSubalgebra.smul_mem hy c

def tr (ξ : H) : (H →L[ℂ] H) →ₗ[ℂ] ℂ where
  toFun := traceValue ξ
  map_add' a b := by simp [traceValue]
  map_smul' c a := by simp [traceValue]

def wt (ξ : H) (a : H →L[ℂ] H) : ℝ := (tr ξ a).re

omit [CompleteSpace H] in
lemma wt_add (ξ : H) (a b : H →L[ℂ] H) : wt ξ (a + b) = wt ξ a + wt ξ b := by
  simp [wt]
omit [CompleteSpace H] in
lemma wt_sub (ξ : H) (a b : H →L[ℂ] H) : wt ξ (a - b) = wt ξ a - wt ξ b := by
  simp [wt]

lemma cycle (h : IsII₁ ξ C) (hp : p ∈ C) (hq : q ∈ C) :
    tr ξ (p * q) = tr ξ (q * p) := h.2.2.2.2 p hp q hq

omit [CompleteSpace H] in
lemma tr_one (h : ‖ξ‖ = 1) : tr ξ 1 = 1 := by
  change ⟪ξ, (1 : H →L[ℂ] H) ξ⟫_ℂ = 1
  simp [inner_self_eq_norm_sq_to_K, h]

lemma tr_sq (ξ : H) (a : H →L[ℂ] H) : tr ξ (star a * a) = (‖a ξ‖ ^ 2 : ℝ) := by
  change ⟪ξ, a.adjoint (a ξ)⟫_ℂ = _
  rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
  rfl

lemma sq_pos (h : IsII₁ ξ C) (hy : y ∈ C) (hn : y ≠ 0) :
    0 < wt ξ (star y * y) := by
  rw [wt, tr_sq, Complex.ofReal_re]
  exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr fun he => hn (h.2.2.2.1 y hy he))

lemma tr_proj (ξ : H) (h : IsStarProjection p) : tr ξ p = (wt ξ p : ℂ) := by
  have he := tr_sq ξ p
  rw [h.isSelfAdjoint.star_eq, h.isIdempotentElem.eq] at he
  rw [wt, he, Complex.ofReal_re]

lemma proj_nonneg (ξ : H) (h : IsStarProjection p) : 0 ≤ wt ξ p := by
  have he := tr_sq ξ p
  rw [h.isSelfAdjoint.star_eq, h.isIdempotentElem.eq] at he
  rw [wt, he, Complex.ofReal_re]
  exact sq_nonneg _

structure Piece (A : VonNeumannAlgebra H) (p : H →L[ℂ] H) : Prop where
  mem : p ∈ A
  proj : IsStarProjection p
  ne : p ≠ 0

lemma Piece.idem (h : Piece A p) : p * p = p := h.proj.isIdempotentElem.eq
lemma Piece.sa (h : Piece A p) : star p = p := h.proj.isSelfAdjoint.star_eq
lemma Piece.pos (hp : Piece A p) (h : IsII₁ ξ C) (ac : A ≤ C) : 0 < wt ξ p := by
  simpa only [hp.sa, hp.idem] using sq_pos h (ac hp.mem) hp.ne
lemma Piece.mono (hp : Piece A p) (ab : A ≤ B) : Piece B p :=
  ⟨ab hp.mem, hp.proj, hp.ne⟩

lemma piece_one (A : VonNeumannAlgebra H) (h : ‖ξ‖ = 1) : Piece A 1 := by
  refine ⟨one_mem A, .one _, ?_⟩
  intro he
  have ht := tr_one h
  rw [he, map_zero] at ht
  exact zero_ne_one ht

/-- A nonzero projection with scalar corner. -/
structure Atom (A : VonNeumannAlgebra H) (p : H →L[ℂ] H) : Prop extends Piece A p where
  scalar : ∀ a ∈ A, ∃ c : ℂ, p * a * p = c • p

lemma Atom.corner (hp : Atom A p) (hy : y ∈ A) (hl : p * y = y) (hr : y * p = y) :
    ∃ c : ℂ, y = c • p := by
  simpa only [hl, hr] using hp.scalar y hy

/-! ## Closed range projections and functional calculus -/

lemma tr_star (ξ : H) (a : H →L[ℂ] H) : tr ξ (star a) = conj (tr ξ a) := by
  change ⟪ξ, a.adjoint ξ⟫_ℂ = conj ⟪ξ, a ξ⟫_ℂ
  rw [ContinuousLinearMap.adjoint_inner_right, inner_conj_symm]

lemma pos_faithful (h : IsII₁ ξ C) (hy : y ∈ C) (hy' : 0 ≤ y)
    (ht : tr ξ y = 0) : y = 0 := by
  have hm : CFC.sqrt y ∈ C := by
    rw [← C.commutant_commutant, mem_commutant_iff]
    intro a ha
    exact ((show Commute y a from mem_commutant_iff.mp ha y hy).cfcₙ_nnreal NNReal.sqrt).symm
  have hs : star (CFC.sqrt y) * CFC.sqrt y = y := by
    rw [(CFC.sqrt_nonneg y).isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self _ hy']
  by_contra hn
  have hne : CFC.sqrt y ≠ 0 := by
    intro hz
    exact hn (by rw [← hs, hz, mul_zero])
  have hp := sq_pos h hm hne
  rw [hs, wt, ht, Complex.zero_re] at hp
  exact lt_irrefl _ hp

lemma supp (hy : y ∈ A) (hn : y ≠ 0) :
    ∃ q, Piece A q ∧ ∀ a : H →L[ℂ] H, a * y = 0 → a * q = 0 := by
  let K := y.range.topologicalClosure
  have : CompleteSpace K := y.range.isClosed_topologicalClosure.completeSpace_coe
  let P := K.starProjection
  have hp : IsStarProjection P := isStarProjection_starProjection
  have hm : P ∈ A := by
    rw [VonNeumannAlgebra.IsStarProjection.mem_iff hp]
    intro a ha
    rw [show P.range = K from Submodule.range_starProjection K]
    apply Submodule.topologicalClosure_mem_invtSubmodule
    rintro _ ⟨v, rfl⟩
    exact ⟨a v, DFunLike.congr_fun (mem_commutant_iff.mp ha y hy) v⟩
  have hf : P * y = y := by
    apply ContinuousLinearMap.ext
    intro v
    exact Submodule.starProjection_eq_self_iff.mpr
      (y.range.le_topologicalClosure (show y v ∈ y.range from ⟨v, rfl⟩))
  refine ⟨P, ⟨hm, hp, fun hz => hn (by rw [← hf, hz, zero_mul])⟩, ?_⟩
  intro a ha
  have hk : K ≤ a.ker := by
    apply Submodule.topologicalClosure_minimal _ _ a.isClosed_ker
    rintro _ ⟨v, rfl⟩
    exact DFunLike.congr_fun ha v
  apply ContinuousLinearMap.ext
  intro v
  exact hk (show P v ∈ K by
    rw [← show P.range = K from Submodule.range_starProjection K]
    exact ⟨v, rfl⟩)

lemma part_mem (hy : y ∈ A) : y⁺ ∈ A := by
  rw [← A.commutant_commutant, mem_commutant_iff]
  intro a ha
  exact ((show Commute y a from mem_commutant_iff.mp ha y hy).cfcₙ_real (·⁺)).symm

lemma part_support (hy : IsSelfAdjoint y) (he : p * y = y) : p * y⁺ = y⁺ := by
  have h : (1 - p) * y⁺ * y⁺ = 0 := by
    have he' : (1 - p) * y = 0 := by rw [sub_mul, one_mul, he, sub_self]
    have hu : y * y⁺ = y⁺ * y⁺ := by
      calc
        _ = (y⁺ - y⁻) * y⁺ := congrArg (· * y⁺) (CFC.posPart_sub_negPart y hy).symm
        _ = _ := by rw [sub_mul, CFC.negPart_mul_posPart, sub_zero]
    rw [mul_assoc, ← hu, ← mul_assoc, he', zero_mul]
  have hz : (1 - p) * y⁺ = 0 := by
    apply (CStarRing.mul_star_self_eq_zero_iff _).mp
    rw [star_mul, (CFC.posPart_nonneg y).isSelfAdjoint.star_eq, ← mul_assoc, h, zero_mul]
  rw [sub_mul, one_mul, sub_eq_zero] at hz
  exact hz.symm

/-! ## Splitting a nonscalar corner at the mean trace -/

lemma centered (h : IsII₁ ξ C) (ac : A ≤ C) (hp : Piece A p) (hn : ¬ Atom A p) :
    ∃ a ∈ A, IsSelfAdjoint a ∧ p * a = a ∧ tr ξ a = 0 ∧ a ≠ 0 := by
  have hns : ¬ ∀ b ∈ A, ∃ c : ℂ, p * b * p = c • p := fun he => hn ⟨hp, he⟩
  push Not at hns
  obtain ⟨b, hb, hb'⟩ := hns
  let c := tr ξ (p * b * p) / tr ξ p
  let a := p * b * p - c • p
  have ha : a ∈ A := sub_mem (mul_mem (mul_mem hp.mem hb) hp.mem) (vsmul c hp.mem)
  have hl : p * a = a := by
    unfold a
    rw [mul_sub, mul_smul_comm, ← mul_assoc, ← mul_assoc, hp.idem]
  have hr : a * p = a := by
    unfold a
    rw [sub_mul, smul_mul_assoc, mul_assoc, hp.idem]
  have hs : p * star a = star a := by simpa only [star_mul, hp.sa] using congrArg star hr
  have ht : tr ξ a = 0 := by
    have hne : tr ξ p ≠ 0 := by
      rw [tr_proj ξ hp.proj]
      exact_mod_cast (hp.pos h ac).ne'
    unfold a c
    rw [map_sub, map_smul, smul_eq_mul,
      div_mul_cancel₀ _ hne, sub_self]
  have ht' : tr ξ (star a) = 0 := by rw [tr_star, ht, map_zero]
  by_cases hk : a + star a = 0
  · refine ⟨Complex.I • a, vsmul _ ha, ?_, by rw [mul_smul_comm, hl],
      by rw [map_smul, ht, smul_zero], ?_⟩
    · have hstar : star a = -a := eq_neg_of_add_eq_zero_right hk
      change star _ = _
      rw [star_smul, Complex.star_def, Complex.conj_I, hstar, neg_smul, smul_neg, neg_neg]
    · exact smul_ne_zero Complex.I_ne_zero (fun he => hb' c (sub_eq_zero.mp he))
  · refine ⟨a + star a, add_mem ha (star_mem ha), ?_, by rw [mul_add, hl, hs],
      by rw [map_add, ht, ht', add_zero], hk⟩
    change star _ = _
    rw [star_add, star_star, add_comm]

lemma split_piece (h : IsII₁ ξ C) (ac : A ≤ C) (hp : Piece A p) (hn : ¬ Atom A p) :
    ∃ q, Piece A q ∧ Piece A (p - q) ∧ p * q = q := by
  obtain ⟨a, ha, hs, hl, ht, hnz⟩ := centered h ac hp hn
  have hu : a⁺ ≠ 0 := by
    intro he
    have ha' : a = -a⁻ := by simpa only [he, zero_sub] using (CFC.posPart_sub_negPart a hs).symm
    have hnn : 0 ≤ -a := by rw [ha', neg_neg]; exact CFC.negPart_nonneg _
    exact hnz (neg_eq_zero.mp (pos_faithful h (ac (neg_mem ha)) hnn (by rw [map_neg, ht, neg_zero])))
  obtain ⟨q, hq, hq'⟩ := supp (part_mem ha) hu
  have hpq : p * q = q := by
    have he := hq' (1 - p) (by rw [sub_mul, one_mul, part_support hs hl, sub_self])
    rwa [sub_mul, one_mul, sub_eq_zero, eq_comm] at he
  refine ⟨q, hq, ⟨sub_mem hp.mem hq.mem, hq.proj.sub_of_mul_eq_right hp.proj hpq, ?_⟩, hpq⟩
  intro he
  have hb : p * a⁻ = a⁻ := by
    simpa only [CFC.posPart_neg] using part_support hs.neg (show p * -a = -a by rw [mul_neg, hl])
  have hz := hq' a⁻ (CFC.negPart_mul_posPart a)
  rw [← sub_eq_zero.mp he] at hz
  have hv := congrArg star hz
  rw [star_mul, hp.sa, (CFC.negPart_nonneg a).isSelfAdjoint.star_eq, star_zero, hb] at hv
  have ha' : a⁺ = a := by simpa only [hv, sub_zero] using CFC.posPart_sub_negPart a hs
  exact hnz (pos_faithful h (ac ha) (ha' ▸ CFC.posPart_nonneg a) ht)

/-! ## Finite decomposition and choice of representatives -/

/-- A bound on the number of mutually orthogonal pieces of the identity. -/
def FloorBound (ξ : H) (A : VonNeumannAlgebra H) (L : ℝ) : Prop :=
  ∀ ⦃p⦄, Piece A p → 1 ≤ L * wt ξ p

/-- It suffices to verify an additive assertion on the scalar corners. -/
lemma on_parts {L : ℝ} (h : IsII₁ ξ C) (ac : A ≤ C) (hf : FloorBound ξ A L)
    (P : (H →L[ℂ] H) → Prop) (base : ∀ ⦃p⦄, Atom A p → P p)
    (add : ∀ a b, (a + b) * b = b → P a → P b → P (a + b)) (hp : Piece A p) : P p := by
  obtain ⟨n, hn⟩ := exists_nat_gt (L * wt ξ p)
  induction n generalizing p with
  | zero =>
    rw [Nat.cast_zero] at hn
    exact False.elim (by linarith [hf hp])
  | succ n ih =>
    by_cases hs : Atom A p
    · exact base hs
    obtain ⟨q, hq, hr, hpq⟩ := split_piece h ac hp hs
    rw [Nat.cast_succ] at hn
    have hh := hf hr
    rw [wt_sub, mul_sub] at hh
    have h₁ := ih hq (by linarith)
    have h₂ := ih hr (by rw [wt_sub, mul_sub]; linarith [hf hq])
    simpa only [sub_add_cancel] using add (p - q) q (by rw [sub_add_cancel, hpq]) h₂ h₁

lemma on_pieces {L : ℝ} (h : IsII₁ ξ C) (ac : A ≤ C) (hf : FloorBound ξ A L)
    (P : (H →L[ℂ] H) → Prop) (base : ∀ ⦃p⦄, Atom A p → P p)
    (add : ∀ a b, P a → P b → P (a + b)) (hp : Piece A p) : P p :=
  on_parts h ac hf P base (fun a b _ => add a b) hp

/-- Vanishing of a whole rectangular corner. -/
def Apart (A : VonNeumannAlgebra H) (p q : H →L[ℂ] H) : Prop :=
  ∀ a ∈ A, p * a * q = 0

lemma Apart.flip (ha : Apart A p q) (hp : Piece A p) (hq : Piece A q) : Apart A q p := by
  intro a h
  have he := congrArg star (ha _ (star_mem h))
  rwa [star_mul, star_mul, star_star, hp.sa, hq.sa, star_zero, ← mul_assoc] at he

lemma Apart.orth (ha : Apart A p q) : p * q = 0 := by
  simpa only [mul_one] using ha 1 (one_mem A)

def Family (A : VonNeumannAlgebra H) (s : Finset (H →L[ℂ] H)) : Prop :=
  (∀ a ∈ s, Atom A a) ∧ ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Apart A a b

lemma family_sum {s : Finset (H →L[ℂ] H)} (hs : Family A s) : IsStarProjection (∑ a ∈ s, a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero _
  | @insert a s hn ih =>
    have ht : Family A s := ⟨fun b hb => hs.1 b (Finset.mem_insert_of_mem hb),
      fun b hb c hc => hs.2 b (Finset.mem_insert_of_mem hb) c (Finset.mem_insert_of_mem hc)⟩
    rw [Finset.sum_insert hn]
    apply (hs.1 a (Finset.mem_insert_self _ _)).proj.add (ih ht)
    rw [Finset.mul_sum]
    exact Finset.sum_eq_zero fun b hb => (hs.2 a (Finset.mem_insert_self _ _) b
      (Finset.mem_insert_of_mem hb) (by rintro rfl; contradiction)).orth

lemma family_bound {L : ℝ} (hξ : ‖ξ‖ = 1) (hl : 0 ≤ L) (hf : FloorBound ξ A L)
    {s : Finset (H →L[ℂ] H)} (hs : Family A s) : (s.card : ℝ) ≤ L := by
  have hm := proj_nonneg ξ (family_sum hs).one_sub
  rw [wt_sub, wt, tr_one hξ, Complex.one_re, wt, map_sum, Complex.re_sum] at hm
  calc
    (s.card : ℝ) = ∑ _a ∈ s, (1 : ℝ) := by simp
    _ ≤ ∑ a ∈ s, L * (tr ξ a).re := Finset.sum_le_sum fun a ha => hf (hs.1 a ha).toPiece
    _ ≤ L := by rw [← Finset.mul_sum]; exact mul_le_of_le_one_right hl (sub_nonneg.mp hm)

structure Reps (A : VonNeumannAlgebra H) (s : Finset (H →L[ℂ] H)) : Prop where
  family : Family A s
  covers : ∀ ⦃q⦄, Atom A q → ∃ a ∈ s, ¬ Apart A q a

lemma representatives {L : ℝ} (hξ : ‖ξ‖ = 1) (hl : 0 ≤ L) (hf : FloorBound ξ A L) :
    ∃ s, Reps A s ∧ (s.card : ℝ) ≤ L := by
  classical
  obtain ⟨n, hn⟩ := exists_nat_gt L
  let good := fun k : ℕ => ∃ s, Family A s ∧ s.card = k
  have h0 : good 0 := ⟨∅, by simp [Family], rfl⟩
  obtain ⟨s, hs, hcard⟩ := Nat.findGreatest_spec (P := good) (Nat.zero_le n) h0
  refine ⟨s, ⟨hs, ?_⟩, family_bound hξ hl hf hs⟩
  intro q hq
  by_contra! hall
  have hnot : q ∉ s := fun he => hq.ne (hq.idem.symm.trans (hall q he).orth)
  have ht : Family A (insert q s) := by
    constructor
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact hq
      · exact hs.1 a ha
    · intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with rfl | ha' <;> rcases Finset.mem_insert.mp hb with rfl | hb'
      · contradiction
      · exact hall _ hb'
      · exact (hall _ ha').flip hq.toPiece (hs.1 _ ha').toPiece
      · exact hs.2 _ ha' _ hb' hab
  have hle : (insert q s).card ≤ n := by
    exact_mod_cast (family_bound hξ hl hf ht).trans hn.le
  have hx := Nat.le_findGreatest hle (show good (insert q s).card from ⟨_, ht, rfl⟩)
  rw [Finset.card_insert_of_notMem hnot] at hx
  omega

/-! ## Intertwiners between scalar corners -/

/-- A pair of inverse arrows supported on two projections.
No choice of square root for normalizing the arrows will be needed. -/
structure Link (A : VonNeumannAlgebra H) (p q u v : H →L[ℂ] H) : Prop where
  um : u ∈ A
  vm : v ∈ A
  pu : p * u = u
  uq : u * q = u
  qv : q * v = v
  vp : v * p = v
  uv : u * v = p
  vu : v * u = q

lemma link {u : H →L[ℂ] H} (hp : Atom A p) (hq : Atom A q) (hu : u ∈ A)
    (hl : p * u = u) (hr : u * q = u) (hn : u ≠ 0) :
    ∃ v, Link A p q u v := by
  have h' : q * star u = star u := by simpa only [star_mul, hq.sa] using congrArg star hr
  have h'' : star u * p = star u := by simpa only [star_mul, hp.sa] using congrArg star hl
  obtain ⟨a, ha⟩ := hq.corner (mul_mem (star_mem hu) hu)
    (by rw [← mul_assoc, h']) (by rw [mul_assoc, hr])
  have hne : a ≠ 0 := by
    intro hz
    rw [hz, zero_smul] at ha
    exact hn ((CStarRing.star_mul_self_eq_zero_iff _).mp ha)
  let v := a⁻¹ • star u
  have hm : v ∈ A := vsmul _ (star_mem hu)
  have hv : v * u = q := by
    unfold v
    rw [smul_mul_assoc, ha, inv_smul_smul₀ hne]
  have hvp : v * p = v := by unfold v; rw [smul_mul_assoc, h'']
  refine ⟨v, hu, hm, hl, hr, by unfold v; rw [mul_smul_comm, h'], hvp, ?_, hv⟩
  obtain ⟨b, hb⟩ := hp.corner (mul_mem hu hm)
    (by rw [← mul_assoc, hl]) (by rw [mul_assoc, hvp])
  have he : b • u = (1 : ℂ) • u := by
    rw [one_smul]
    calc
      b • u = (b • p) * u := by rw [smul_mul_assoc, hl]
      _ = u := by rw [← hb, mul_assoc, hv, hr]
  rw [hb, smul_left_injective ℂ hn he, one_smul]

lemma get_link (hp : Atom A p) (hq : Atom A q) (hn : ¬ Apart A p q) :
    ∃ u v, Link A p q u v := by
  unfold Apart at hn
  push Not at hn
  obtain ⟨a, ha, hne⟩ := hn
  exact ⟨_, link hp hq (mul_mem (mul_mem hp.mem ha) hq.mem)
    (by rw [← mul_assoc, ← mul_assoc, hp.idem]) (by rw [mul_assoc, hq.idem]) hne⟩

lemma not_apart_unique {u v : H →L[ℂ] H} (l : Link A p q u v)
    (hpr : Apart A p r) : Apart A q r := by
  intro a ha
  rw [← l.vu, mul_assoc, mul_assoc]
  have he := hpr (u * a) (mul_mem l.um ha)
  rw [← mul_assoc, l.pu, mul_assoc] at he
  rw [he, mul_zero]

lemma Link.weight {u v : H →L[ℂ] H} (l : Link A p q u v) (h : IsII₁ ξ C) (ac : A ≤ C) :
    wt ξ p = wt ξ q := by
  unfold wt
  rw [← l.uv, ← l.vu, cycle h (ac l.um) (ac l.vm)]

/-! ## Comparing traces using a compressed product -/

lemma comparison (h : IsII₁ ξ C) (hp : IsStarProjection p) (hq : IsStarProjection q)
    (hz : z ∈ C) (hn : z ≠ 0) (hl : q * z = z) (hr : z * p = z)
    {c : ℂ} (he : star z * z = c • p) : wt ξ p ≤ wt ξ q := by
  have hc : c ≠ 0 := by
    intro hc
    rw [hc, zero_smul] at he
    exact hn ((CStarRing.star_mul_self_eq_zero_iff _).mp he)
  have hp' : p ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hr
    exact hn hr.symm
  have hreal : star c = c := by
    have hs := congrArg star he
    rw [star_mul, star_star, star_smul, hp.isSelfAdjoint.star_eq, he] at hs
    exact smul_left_injective ℂ hp' hs.symm
  let u := c⁻¹ • z
  have hu : u * p = u := by unfold u; rw [smul_mul_assoc, hr]
  have hv : star z * u = p := by unfold u; rw [mul_smul_comm, he, inv_smul_smul₀ hc]
  have hd : IsStarProjection (u * star z) := by
    constructor
    · change u * star z * (u * star z) = _
      rw [← mul_assoc, mul_assoc u, hv, hu]
    · change star (u * star z) = _
      unfold u
      rw [star_mul, star_star, star_smul, star_inv₀, hreal, mul_smul_comm, smul_mul_assoc]
  have hqd : q * (u * star z) = u * star z := by
    unfold u
    rw [← mul_assoc, mul_smul_comm, hl]
  have ht := proj_nonneg ξ (hd.sub_of_mul_eq_right hq hqd)
  rw [wt_sub, wt, wt, cycle h (vsmul c⁻¹ hz) (star_mem hz), hv] at ht
  exact sub_nonneg.mp ht

/-! ## Jones compression on relative commutants -/

section

/-- The part of a basic step used on the relative commutants. -/
structure Step (ξ : H) (A B C : VonNeumannAlgebra H) (e : H →L[ℂ] H) (x : ℝ) : Prop where
  top : IsII₁ ξ C
  ab : A ≤ B
  bc : B ≤ C
  em : e ∈ C
  ep : IsStarProjection e
  comm : ∀ ⦃a⦄, a ∈ A → e * a = a * e
  comp : ∀ ⦃a⦄, a ∈ B → ∃ b ∈ A, e * a * e = b * e
  mark : ∀ ⦃a⦄, a ∈ B → (x : ℂ) * tr ξ (a * e) = tr ξ a

lemma restricted {D F : VonNeumannAlgebra H}
    (h : IsII₁ ξ C) (dc : D ≤ C) (fa : F ≤ A) (hs : BasicStep ξ A B D e x) :
    Step ξ (rel F A) (rel F B) C e x := by
  obtain ⟨ab, bd, he, he', hei, hec, hc, hm, -⟩ := hs
  have bc := bd.trans dc
  have cancel : ∀ a ∈ B, a * e = 0 → a = 0 := by
    intro a ha hz
    have ht : (x : ℂ) * tr ξ (star a * a * e) = tr ξ (star a * a) :=
      hm _ (mul_mem (star_mem ha) ha)
    rw [mul_assoc, hz, mul_zero, map_zero, mul_zero] at ht
    by_contra ha'
    have hp := sq_pos h (bc ha) ha'
    rw [wt, ← ht, Complex.zero_re] at hp
    exact lt_irrefl _ hp
  refine ⟨h, fun _ ha => ⟨ab ha.1, ha.2⟩, fun _ hb => bc hb.1, dc he,
    ⟨hei, he'⟩, fun _ ha => hec _ ha.1, ?_, fun _ ha => hm _ ha.1⟩
  intro a ha
  obtain ⟨b, hb, heq, -⟩ := hc a ha.1
  refine ⟨b, mem_rel.mpr ⟨hb, ?_⟩, heq⟩
  intro f hf
  have hfa := fa hf
  have hfe := hec _ hfa
  apply sub_eq_zero.mp
  apply cancel _ (ab (sub_mem (mul_mem hfa hb) (mul_mem hb hfa)))
  rw [sub_mul, mul_assoc f, ← heq, mul_assoc b, ← hfe, ← mul_assoc b, ← heq,
    ← mul_assoc, ← mul_assoc, ← hfe, mul_assoc e f, (mem_rel.mp ha).2 f hf, ← mul_assoc,
    mul_assoc _ f, ← hfe, ← mul_assoc, sub_self]

variable (s : Step ξ A B C e x)
include s

lemma Step.ac : A ≤ C := s.ab.trans s.bc

lemma Step.trace_comp (hy : y ∈ B) (hz : z ∈ B) (he : e * y * e = z * e) :
    tr ξ z = tr ξ y := by
  rw [← s.mark hz, ← he, mul_assoc, cycle s.top s.em (mul_mem (s.bc hy) s.em),
    mul_assoc, s.ep.isIdempotentElem.eq, s.mark hy]

lemma Step.block (hp : Atom A p) (hq : Atom A q) (hy : y ∈ B)
    (hpy : p * y = y) (hyq : y * q = y) :
    ∃ b ∈ A, p * b * q = b ∧ e * y * e = b * e ∧ tr ξ b = tr ξ y := by
  obtain ⟨b, hb, he⟩ := s.comp hy
  have he' : e * y * e = (p * b * q) * e := by
    symm
    rw [mul_assoc _ q, ← s.comm hq.mem, ← mul_assoc _ e, mul_assoc p, ← he,
      ← mul_assoc p, ← mul_assoc p, ← s.comm hp.mem, mul_assoc e p, hpy,
      mul_assoc _ e, s.comm hq.mem, ← mul_assoc _ q, mul_assoc e y, hyq]
  have hm := mul_mem (mul_mem hp.mem hb) hq.mem
  exact ⟨_, hm, by rw [← mul_assoc p (p * b), ← mul_assoc p p, hp.idem, mul_assoc, hq.idem],
    he', s.trace_comp hy (s.ab hm) he'⟩

lemma Step.diag (hp : Atom A p) (hy : y ∈ B) (hpy : p * y = y) (hyp : y * p = y) :
    ∃ c : ℂ, e * y * e = c • (p * e) ∧ c * tr ξ p = tr ξ y := by
  obtain ⟨b, hb, he, he', ht⟩ := s.block hp hp hy hpy hyp
  obtain ⟨c, hc⟩ := hp.scalar b hb
  rw [he] at hc
  rw [hc, map_smul, smul_eq_mul] at ht
  exact ⟨c, by rw [he', hc, smul_mul_assoc], ht⟩

end

/-! ## Propagation of trace bounds -/

section

variable (s : Step ξ A B C e x)
include s

lemma Step.cancel (hy : y ∈ B) (he : y * e = 0) : y = 0 := by
  have ht := s.mark (mul_mem (star_mem hy) hy)
  rw [mul_assoc, he, mul_zero, map_zero, mul_zero] at ht
  by_contra hn
  have hp := sq_pos s.top (s.bc hy) hn
  rw [wt, ← ht, Complex.zero_re] at hp
  exact lt_irrefl _ hp

/-- A single nonzero overlap with a scalar corner transfers its trace bound. -/
lemma Step.transfer (hx : 0 < x) (hp : Atom A p) (hr : Piece B r)
    (hne : r * p ≠ 0) : wt ξ p ≤ x * wt ξ r := by
  have hpb := s.ab hp.mem
  have hz : r * p * e ≠ 0 := fun he => hne (s.cancel (mul_mem hr.mem hpb) he)
  obtain ⟨c, hc, -⟩ := s.diag hp (mul_mem (mul_mem hpb hr.mem) hpb)
    (by rw [← mul_assoc, ← mul_assoc, hp.idem]) (by rw [mul_assoc, hp.idem])
  have hzz : star (r * p * e) * (r * p * e) = c • (p * e) := by
    rw [star_mul, star_mul, s.ep.isSelfAdjoint.star_eq, hp.sa, hr.sa, ← hc]
    simp only [mul_assoc]
    rw [← mul_assoc r r, hr.idem]
  have hpe : IsStarProjection (p * e) := hp.proj.mul s.ep (s.comm hp.mem).symm
  have hle := comparison s.top hpe hr.proj (mul_mem (s.bc (mul_mem hr.mem hpb)) s.em) hz
    (by rw [← mul_assoc, ← mul_assoc, hr.idem])
    (by rw [mul_assoc _ e, ← mul_assoc e, s.comm hp.mem, mul_assoc p, s.ep.isIdempotentElem.eq,
      ← mul_assoc, mul_assoc r, hp.idem]) hzz
  have he := congrArg Complex.re (s.mark hpb)
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at he
  exact he.ge.trans (mul_le_mul_of_nonneg_left hle hx.le)

lemma Step.floor {L : ℝ} (hx : 0 < x) (hl : 0 ≤ L) (hf : FloorBound ξ A L) :
    FloorBound ξ B (L * x) := by
  intro r hr
  have hex : ∃ p, Atom A p ∧ r * p ≠ 0 := by
    by_contra! hn
    have hh := on_pieces s.top s.ac hf (fun p => r * p = 0) (fun p hp => hn p hp)
      (fun a b ha hb => by rw [mul_add, ha, hb, zero_add]) (piece_one A s.top.2.2.1)
    exact hr.ne ((mul_one r).symm.trans hh)
  obtain ⟨p, hp, hn⟩ := hex
  rw [mul_assoc]
  exact (hf hp.toPiece).trans (mul_le_mul_of_nonneg_left (s.transfer hx hp hr hn) hl)

end

/-! ## Action of an individual sandwich -/

section

lemma Atom.nonzero (hp : Atom A p) (h : IsII₁ ξ C) (ac : A ≤ C) : tr ξ p ≠ 0 := by
  rw [tr_proj ξ hp.proj]
  exact_mod_cast (hp.pos h ac).ne'

variable (s : Step ξ A B C e x)
include s

lemma Step.off (hp : Atom A p) (hq : Atom A q) (hap : Apart A p q) (hy : y ∈ B)
    (hl : p * y = y) (hr : y * q = y) : e * y * e = 0 := by
  obtain ⟨b, hb, hb', he, -⟩ := s.block hp hq hy hl hr
  rw [he, ← hb', hap b hb, zero_mul]

/-- The scaled Jones sandwich for a child of p has exactly the trace of p
divided by the index. Its action selects this child on the right. -/
lemma Step.rank {u v : H →L[ℂ] H} (hp : Atom A p) (hq : Atom B q) (hpq : p * q = q)
    (l : Link B r q u v) :
    ∃ d : H →L[ℂ] H, x * wt ξ d = wt ξ p ∧
      (∀ y ∈ B, y * p = y → d * (y * e) = r * y * q * e) ∧
      ∀ k, Atom A k → Apart A p k → ∀ y ∈ B, y * k = y → d * (y * e) = 0 := by
  let t := tr ξ p / tr ξ q
  have hp0 := hp.nonzero s.top s.ac
  have hq0 := hq.nonzero s.top s.bc
  have ht : t * tr ξ q = tr ξ p := div_mul_cancel₀ _ hq0
  have hpv : p * v = v := by rw [← l.qv, ← mul_assoc, hpq]
  have hup : u * p = u := by
    have hqp : q * p = q := by simpa only [star_mul, hq.sa, hp.sa] using congrArg star hpq
    rw [← l.uq, mul_assoc, hqp]
  let d := t • (u * e * v)
  have hd : ∀ y : H →L[ℂ] H, d * (y * e) = t • (u * (e * (v * y) * e)) := by
    intro y
    unfold d
    rw [smul_mul_assoc]
    simp only [mul_assoc]
  refine ⟨d, ?_, ?_, ?_⟩
  · have he : (x : ℂ) * tr ξ d = tr ξ p := by
      unfold d
      rw [map_smul, smul_eq_mul, cycle s.top (mul_mem (s.bc l.um) s.em) (s.bc l.vm),
        ← mul_assoc v, l.vu, mul_left_comm, s.mark hq.mem, ht]
    simpa only [wt, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      using congrArg Complex.re he
  · intro y hy hpy
    have hm := mul_mem l.vm hy
    have hqv : q * (v * y) = v * y := by rw [← mul_assoc, l.qv]
    obtain ⟨c, hc, hc'⟩ := s.diag hp hm (by rw [← mul_assoc, hpv]) (by rw [mul_assoc, hpy])
    obtain ⟨b, hb⟩ := hq.scalar _ hm
    rw [hqv] at hb
    have htc : t * c = b := by
      apply mul_right_cancel₀ hq0
      rw [mul_comm t, mul_assoc, ht, hc', ← smul_eq_mul b, ← map_smul, ← hb,
        cycle s.top (s.bc hm) (s.bc hq.mem), hqv]
    have hu : r * y * q = b • u := by
      rw [← l.uv, mul_assoc u v, mul_assoc u, hb, mul_smul_comm, l.uq]
    rw [hd, hc, mul_smul_comm, ← mul_assoc, hup, smul_smul, htc, hu, smul_mul_assoc]
  · intro k hk hap y hy hyk
    rw [hd, s.off hp hk hap (mul_mem l.vm hy) (by rw [← mul_assoc, hpv])
      (by rw [mul_assoc, hyk]), mul_zero, smul_zero]

end

/-! ## Counting children in each equivalence class -/

section

/-- Each child supplies a multiplicity and an operator supported on the
corresponding parent column. Adding the data adds the multiplicities. -/
def Entry (ξ : H) (A B : VonNeumannAlgebra H) (e : H →L[ℂ] H) (x : ℝ)
    (p q r : H →L[ℂ] H) (n : ℕ) : Prop :=
  ∃ d : H →L[ℂ] H, x * wt ξ d = n * wt ξ p ∧
    (∀ y ∈ B, y * p = y → d * (y * e) = r * y * q * e) ∧
    ∀ k, Atom A k → Apart A p k → ∀ y ∈ B, y * k = y → d * (y * e) = 0

lemma Entry.add {a b : H →L[ℂ] H} {m n : ℕ} (h₁ : Entry ξ A B e x p a r m)
    (h₂ : Entry ξ A B e x p b r n) : Entry ξ A B e x p (a + b) r (m + n) := by
  obtain ⟨u, hu, h, h'⟩ := h₁
  obtain ⟨v, hv, g, g'⟩ := h₂
  refine ⟨u + v, ?_, ?_, ?_⟩
  · rw [wt_add, mul_add, hu, hv, Nat.cast_add, add_mul]
  · intro y hy he
    rw [add_mul, h y hy he, g y hy he, mul_add, add_mul]
  · intro k hk hap y hy he
    rw [add_mul, h' k hk hap y hy he, g' k hk hap y hy he, add_zero]

lemma empty_entry (ha : Apart B r q) : Entry ξ A B e x p q r 0 := by
  refine ⟨0, by simp [wt], ?_, fun _ _ _ _ _ _ => zero_mul _⟩
  intro y hy _
  rw [ha y hy, zero_mul, zero_mul]

variable {J : Finset (H →L[ℂ] H)}

def Row (ξ : H) (A B : VonNeumannAlgebra H) (e : H →L[ℂ] H) (x : ℝ) (J : Finset (H →L[ℂ] H))
    (p q : H →L[ℂ] H) : Prop :=
  ∃ f : J → ℕ, wt ξ q = ∑ j : J, (f j : ℝ) * wt ξ j.val ∧
    ∀ j : J, Entry ξ A B e x p q j.val (f j)

lemma Row.add {a b : H →L[ℂ] H} (h₁ : Row ξ A B e x J p a) (h₂ : Row ξ A B e x J p b) :
    Row ξ A B e x J p (a + b) := by
  obtain ⟨f, hf, h⟩ := h₁
  obtain ⟨g, hg, k⟩ := h₂
  refine ⟨fun j => f j + g j, ?_, fun j => (h j).add (k j)⟩
  simp only [wt_add, hf, hg, Nat.cast_add, add_mul, Finset.sum_add_distrib]

variable (s : Step ξ A B C e x)
include s

lemma Step.atom_row (hj : Reps B J) (hp : Atom A p) (hq : Atom B q) (hpq : p * q = q) :
    Row ξ A B e x J p q := by
  classical
  obtain ⟨r, hr, hn⟩ := hj.covers hq
  have har := hj.family.1 r hr
  obtain ⟨u, v, l⟩ := get_link har hq (fun ha => hn (ha.flip har.toPiece hq.toPiece))
  let j₀ : J := ⟨r, hr⟩
  refine ⟨fun j => if j = j₀ then 1 else 0, ?_, ?_⟩
  · simpa [j₀] using (l.weight s.top s.bc).symm
  intro j
  by_cases he : j = j₀
  · subst j
    simp only [if_true]
    simpa only [Entry, Nat.cast_one, one_mul] using s.rank hp hq hpq l
  · simp only [if_neg he]
    have hap := hj.family.2 r hr j.val j.property
      (show r ≠ j.val from fun h => he (Subtype.ext h.symm))
    exact empty_entry ((not_apart_unique l hap).flip hq.toPiece (hj.family.1 _ j.property).toPiece)

lemma Step.row {L : ℝ} (hf : FloorBound ξ B L) (hj : Reps B J) (hp : Atom A p) :
    Row ξ A B e x J p p := by
  have h := on_parts s.top s.bc hf (fun q => p * q = q → Row ξ A B e x J p q)
    (fun _ hq => s.atom_row hj hp hq) (by
      intro a b hab ha hb he
      have hb' : p * b = b := by rw [← hab, ← mul_assoc, he]
      rw [mul_add, hb'] at he
      exact (ha (add_right_cancel he)).add (hb hb')) (hp.toPiece.mono s.ab)
  exact h hp.idem

end

/-! ## Determination by representative columns -/

section

lemma span_cancel (hst : 1 ∈ sandwich (B : Set (H →L[ℂ] H)) e)
    (hy : ∀ a ∈ B, y * (a * e) = 0) : y = 0 := by
  suffices h : y * 1 = 0 by rwa [mul_one] at h
  refine Submodule.span_induction (p := fun z _ => y * z = 0) ?_ (mul_zero _) ?_ ?_ hst
  · rintro _ ⟨a, ha, b, _, rfl⟩
    rw [← mul_assoc, hy a ha, zero_mul]
  · intro a b _ _ ha hb
    rw [mul_add, ha, hb, add_zero]
  · intro c a _ ha
    rw [mul_smul_comm, ha, smul_zero]

variable {I : Finset (H →L[ℂ] H)} {L : ℝ}
variable (s : Step ξ A B C e x)
include s

lemma Step.determine (hf : FloorBound ξ A L) (hi : Reps A I)
    (hst : 1 ∈ sandwich (B : Set (H →L[ℂ] H)) e)
    (hy : ∀ i : I, ∀ a ∈ B, a * i.val = a → y * (a * e) = 0) : y = 0 := by
  apply span_cancel hst
  intro a ha
  have h := on_pieces s.top s.ac hf (fun p => y * (a * p * e) = 0) (by
    intro p hp
    obtain ⟨q, hq, hn⟩ := hi.covers hp
    obtain ⟨u, v, l⟩ := get_link hp (hi.family.1 q hq) hn
    have he := hy ⟨q, hq⟩ (a * u) (mul_mem ha (s.ab l.um)) (by rw [mul_assoc, l.uq])
    rw [← l.uv, ← mul_assoc a u, mul_assoc (a * u), ← s.comm l.vm,
      ← mul_assoc (a * u), ← mul_assoc, he, zero_mul]) (by
    intro b c hb hc
    rw [mul_add, add_mul, mul_add, hb, hc, add_zero]) (piece_one A s.top.2.2.1)
  rwa [mul_one] at h

/-- Reconstruction on all the columns forces equality of the reverse traces. -/
lemma Step.reverse (hf : FloorBound ξ A L) (hi : Reps A I)
    (hst : 1 ∈ sandwich (B : Set (H →L[ℂ] H)) e) (f : I → ℕ)
    (hf' : ∀ i : I, Entry ξ A B e x i.val i.val r (f i)) :
    (∑ i : I, (f i : ℝ) * wt ξ i.val) = x * wt ξ r := by
  classical
  unfold Entry at hf'
  choose d hd hd₁ hd₂ using hf'
  have he : ∑ i, d i = r := by
    apply sub_eq_zero.mp
    apply s.determine hf hi hst
    intro i a ha hai
    rw [sub_mul, Finset.sum_mul, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · rw [hd₁ i a ha hai, mul_assoc r a i.val, hai, mul_assoc, sub_self]
    · intro k _ hki
      exact hd₂ k _ (hi.family.1 _ i.property)
        (hi.family.2 _ k.property _ i.property (fun he => hki (Subtype.ext he))) a ha hai
  simp_rw [← hd]
  rw [← Finset.mul_sum, ← he, wt, map_sum, Complex.re_sum]
  rfl

end

/-! ## The bipartite matrix and the L² operator norm -/

section

open scoped Matrix.Norms.L2Operator
open Finset
variable {K : Type} [Fintype K] {μ : ℝ}

/-- A weighted row estimate, with no connectivity hypothesis. -/
lemma weighted (m : K → K → ℝ) (hs : ∀ i j, m i j = m j i)
    (hm : ∀ i j, 0 ≤ m i j) (hμ : 0 ≤ μ) (w : K → ℝ)
    (hw : ∀ i, 0 < w i) (hb : ∀ i, (∑ j, m i j * w j) ≤ μ * w i) (z : K → ℝ) :
    (∑ i, (∑ j, m i j * z j) ^ 2) ≤ μ ^ 2 * ∑ i, z i ^ 2 := by
  let g := fun j => z j ^ 2 / w j
  have hg : ∀ j, 0 ≤ g j := fun j => div_nonneg (sq_nonneg _) (hw j).le
  calc
    _ ≤ ∑ i, μ * w i * ∑ j, m i j * g j := by
      apply sum_le_sum
      intro i _
      have hn : ∀ j ∈ univ, 0 ≤ m i j * g j := fun j _ => mul_nonneg (hm i j) (hg j)
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (hb i) (sum_nonneg hn))
      apply sum_sq_le_sum_mul_sum_of_sq_le_mul _
        (fun j _ => mul_nonneg (hm i j) (hw j).le) hn
      intro j _
      apply le_of_eq
      unfold g
      field_simp [(hw j).ne']
    _ = ∑ j, μ * g j * ∑ i, m j i * w i := by
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
      rw [hs i j]
      ring
    _ ≤ ∑ j, μ * g j * (μ * w j) :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hb j) (mul_nonneg hμ (hg j))
    _ = _ := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      unfold g
      field_simp [(hw j).ne']

lemma op_norm [DecidableEq K] (m : K → K → ℝ) (hs : ∀ i j, m i j = m j i)
    (hm : ∀ i j, 0 ≤ m i j) (hμ : 0 ≤ μ) (w v : K → ℝ)
    (hw : ∀ i, 0 < w i) (hb : ∀ i, (∑ j, m i j * w j) ≤ μ * w i)
    (hv : ∃ i, v i ≠ 0) (he : ∀ i, (∑ j, m i j * v j) = μ * v i) :
    ‖Matrix.of m‖ = μ := by
  let T := Matrix.toEuclideanCLM (n := K) (𝕜 := ℝ) (Matrix.of m)
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine le_antisymm (T.opNorm_le_bound hμ fun z => ?_) ?_
  · apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hμ (norm_nonneg z))).mp
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq z]
    simp only [Real.norm_eq_abs, sq_abs]
    exact weighted m hs hm hμ w hw hb z.ofLp
  · let u : EuclideanSpace ℝ K := WithLp.toLp 2 v
    have hu : u ≠ 0 := by
      intro h0
      obtain ⟨i, hi⟩ := hv
      exact hi (congrArg (fun q : EuclideanSpace ℝ K => q.ofLp i) h0)
    have he' : T u = μ • u := by
      ext i
      exact he i
    have hh := T.le_opNorm u
    rw [he', norm_smul, Real.norm_eq_abs, abs_of_nonneg hμ] at hh
    exact le_of_mul_le_mul_right hh (norm_pos_iff.mpr hu)

def Realizes (N : ℕ) (x : ℝ) : Prop :=
  ∃ A : Fin ((N + 1)^3) → Fin ((N + 1)^3) → Fin (N + 1),
    x = ‖(Matrix.of fun i j => ((A i j).val : ℝ))‖ ^ 2

lemma bound_entry (m : K → K → ℕ) (hs : ∀ i j, m i j = m j i) (hμ : 0 ≤ μ)
    (w : K → ℝ) (hw : ∀ i, 0 < w i)
    (he : ∀ i, (∑ j, (m i j : ℝ) * w j) = μ * w i) (i j : K) :
    (m i j : ℝ) ≤ μ := by
  have h : ∀ a b, w a ≤ w b → (m a b : ℝ) ≤ μ := by
    intro a b hab
    apply le_of_mul_le_mul_right _ (hw b)
    calc
      _ ≤ ∑ k, (m a k : ℝ) * w k :=
        single_le_sum (f := fun k => (m a k : ℝ) * w k)
          (fun k _ => mul_nonneg (Nat.cast_nonneg _) (hw k).le) (mem_univ b)
      _ ≤ _ := (he a).le.trans (mul_le_mul_of_nonneg_left hab hμ)
  rcases le_total (w i) (w j) with h' | h'
  · exact h i j h'
  · rw [hs]; exact h j i h'

def pad {P : Type} (m : K → K → ℕ) : K ⊕ P → K ⊕ P → ℕ
  | .inl i, .inl j => m i j
  | _, _ => 0

def extendBy {P : Type} (w : K → ℝ) (c : ℝ) : K ⊕ P → ℝ
  | .inl i => w i
  | .inr _ => c

lemma pad_sum {P : Type} [Fintype P] (m : K → K → ℕ) (w : K → ℝ)
    (he : ∀ i, (∑ j, (m i j : ℝ) * w j) = μ * w i) (c : ℝ) (a : K ⊕ P) :
    (∑ b, (pad m a b : ℝ) * extendBy w c b) = μ * extendBy w 0 a := by
  rw [Fintype.sum_sum_type]
  cases a with
  | inl i => simpa [pad, extendBy] using he i
  | inr i => simp [pad, extendBy]

lemma realize_pad {N : ℕ} (hc : Fintype.card K ≤ (N + 1)^3) (hμ : 0 ≤ μ) (hn : μ ≤ N)
    (m : K → K → ℕ) (hs : ∀ i j, m i j = m j i)
    (w : K → ℝ) (hw : ∀ i, 0 < w i) (k : K)
    (he : ∀ i, (∑ j, (m i j : ℝ) * w j) = μ * w i) :
    Realizes N (μ ^ 2) := by
  let D := (N + 1)^3
  let P := Fin (D - Fintype.card K)
  let f : Fin D ≃ K ⊕ P := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_sum, Fintype.card_fin, Nat.add_sub_of_le hc])
  have hm : ∀ a b : K ⊕ P, pad m a b ≤ N := by
    rintro (i | i) (j | j) <;> try exact Nat.zero_le _
    exact_mod_cast (bound_entry m hs hμ w hw he i j).trans hn
  let M := fun i j => (pad m (f i) (f j) : ℝ)
  let u := fun c i => extendBy w c (f i)
  have hu (c : ℝ) (i : Fin D) : (∑ j, M i j * u c j) = μ * u 0 i := by
    exact (f.sum_comp (fun b => (pad m (f i) b : ℝ) * extendBy w c b)).trans (pad_sum m w he c (f i))
  have hsym : ∀ a b : K ⊕ P, pad m a b = pad m b a := by
    rintro (i | i) (j | j) <;> simp [pad, hs]
  have hnorm : ‖Matrix.of M‖ = μ := by
    apply op_norm M (fun i j => congrArg Nat.cast (hsym (f i) (f j)))
      (fun _ _ => Nat.cast_nonneg _) hμ (u 1) (u 0) _ _ _ (hu 0)
    · intro i
      unfold u
      cases f i with
      | inl a => exact hw a
      | inr _ => exact zero_lt_one
    · intro i
      rw [hu]
      apply mul_le_mul_of_nonneg_left _ hμ
      unfold u
      cases f i with
      | inl _ => exact le_rfl
      | inr _ => exact zero_le_one
    · refine ⟨f.symm (.inl k), ?_⟩
      unfold u
      rw [f.apply_symm_apply]
      exact (hw k).ne'
  exact ⟨fun i j => ⟨_, Nat.lt_succ_of_le (hm (f i) (f j))⟩, congrArg (· ^ 2) hnorm.symm⟩

variable {I J : Type} [Fintype I] [Fintype J]

def edges (b : I → J → ℕ) : I ⊕ J → I ⊕ J → ℕ
  | .inl i, .inr j => b i j
  | .inr j, .inl i => b i j
  | _, _ => 0

/-- The two trace equations give a strictly positive eigenvector on
every active component of the symmetric bipartite matrix. -/
lemma graph {N : ℕ} {x : ℝ} (hx : 0 < x) (hn : x ≤ N)
    (hi : Fintype.card I ≤ N) (hj : Fintype.card J ≤ N ^ 2) (i₀ : I)
    (b : I → J → ℕ) (t : I → ℝ) (s : J → ℝ)
    (ht : ∀ i, 0 < t i) (hs : ∀ j, 0 < s j)
    (h₁ : ∀ i, t i = ∑ j, (b i j : ℝ) * s j)
    (h₂ : ∀ j, (∑ i, (b i j : ℝ) * t i) = x * s j) :
    Realizes N x := by
  let μ := Real.sqrt x
  have hμ : 0 < μ := Real.sqrt_pos.mpr hx
  have hm : μ ^ 2 = x := Real.sq_sqrt hx.le
  have hn' : μ ≤ N := by
    apply (sq_le_sq₀ hμ.le (Nat.cast_nonneg _)).mp
    rw [hm]
    exact hn.trans (by exact_mod_cast (Nat.le_self_pow (by decide : 2 ≠ 0) N))
  let w := Sum.elim t (fun j => μ * s j)
  have hw : ∀ k, 0 < w k := by
    rintro (i | j)
    · exact ht i
    · exact mul_pos hμ (hs j)
  have hc : Fintype.card (I ⊕ J) ≤ (N + 1)^3 := by
    rw [Fintype.card_sum]
    exact (Nat.add_le_add hi hj).trans (by nlinarith [Nat.zero_le (N ^ 3)])
  rw [← hm]
  refine realize_pad hc hμ.le hn' (edges b) ?_ w hw (.inl i₀) ?_
  · rintro (i | j) (k | l) <;> rfl
  rintro (i | j) <;> rw [Fintype.sum_sum_type]
  · simp only [edges, w, Sum.elim_inl, Sum.elim_inr, Nat.cast_zero, zero_mul, sum_const_zero,
      zero_add]
    rw [h₁ i, mul_sum]
    exact sum_congr rfl fun j _ => mul_left_comm _ _ _
  · simp only [edges, w, Sum.elim_inl, Sum.elim_inr, Nat.cast_zero, zero_mul, sum_const_zero,
      add_zero]
    rw [h₂ j, ← mul_assoc, ← sq, hm]

end

/-! ## Application to the tower -/

lemma Step.first (s : Step ξ A B C e x) (hx : 0 < x) (ha : Atom A 1) :
    FloorBound ξ B x := by
  intro r hr
  have h := s.transfer hx ha hr (by rw [mul_one]; exact hr.ne)
  rwa [wt, tr_one s.top.2.2.1, Complex.one_re] at h

lemma Step.finish {N : ℕ} (s : Step ξ A B C e x) (hx : 0 < x) (hn : x ≤ N)
    (hf : FloorBound ξ A x) (hst : 1 ∈ sandwich (B : Set (H →L[ℂ] H)) e) : Realizes N x := by
  have ht := s.top
  have hξ := ht.2.2.1
  have hg := s.floor hx hx.le hf
  obtain ⟨I, hi, hI⟩ := representatives hξ hx.le hf
  obtain ⟨J, hj, hJ⟩ := representatives hξ (mul_nonneg hx.le hx.le) hg
  have h₁ : Fintype.card I ≤ N := by
    rw [Fintype.card_coe]
    exact_mod_cast hI.trans hn
  have h₂ : Fintype.card J ≤ N ^ 2 := by
    rw [Fintype.card_coe, sq]
    exact_mod_cast hJ.trans (mul_self_le_mul_self hx.le hn)
  have hne : Nonempty I := by
    refine on_pieces ht s.ac hf (fun _ => Nonempty I) ?_ (fun _ _ ha _ => ha) (piece_one A hξ)
    intro p hp
    obtain ⟨a, ha, -⟩ := hi.covers hp
    exact ⟨⟨a, ha⟩⟩
  have rows : ∀ i : I, Row ξ A B e x J i.val i.val :=
    fun i => s.row hg hj (hi.family.1 _ i.property)
  unfold Row at rows
  choose b hb hentry using rows
  exact graph hx hn h₁ h₂ (Classical.choice hne) b (fun i => wt ξ i.val) (fun j => wt ξ j.val)
    (fun i => (hi.family.1 _ i.property).pos ht s.ac)
    (fun j => (hj.family.1 _ j.property).pos ht s.bc) hb
    (fun j => s.reverse hf hi hst (fun i => b i j) (fun i => hentry i j))

lemma tower {N : ℕ} (hx : 0 < x) (hn : x ≤ N)
    (M : ℕ → VonNeumannAlgebra H) (f : ℕ → H →L[ℂ] H)
    (ht : IsII₁ ξ (M 4)) (hirr : IsIrreducible (M 0) (M 1))
    (hb : ∀ k < 3, BasicStep ξ (M k) (M (k + 1)) (M (k + 2)) (f k) x)
    (hst : Stabilizes M f 2) : Realizes N x := by
  have h01 : M 0 ≤ M 1 := (hb 0 (by decide)).1
  have h12 : M 1 ≤ M 2 := (hb 1 (by decide)).1
  have h34 : M 3 ≤ M 4 := (hb 2 (by decide)).2.1
  have s := restricted ht h34 h01 (hb 1 (by decide))
  have t := restricted ht le_rfl (h01.trans h12) (hb 2 (by decide))
  have ha : Atom (rel (M 0) (M 1)) 1 := by
    refine ⟨piece_one _ ht.2.2.1, ?_⟩
    intro a h
    obtain ⟨hm, hc⟩ := mem_rel.mp h
    simpa only [one_mul, mul_one] using hirr a hm hc
  apply t.finish hx hn (s.first hx ha)
  have hrel (D : VonNeumannAlgebra H) : (rel (M 0) D : Set (H →L[ℂ] H)) = relative (M 0) D :=
    Set.ext fun _ => mem_rel
  rw [hrel]
  unfold Stabilizes at hst
  rw [← hst, ← hrel]
  exact one_mem _

end JonesGraph
end

theorem OMA.solution : OMA.R_mo_308367_R1.H1 := by
  intro N x hx hn
  change x ∈ OMA.S_mo_308367.exactIndices 3 at hx
  obtain ⟨hpos, _, H, instH, instI, instC, M, f, ξ, ht, hirr, hb, hs, _⟩ := hx
  exact JonesGraph.tower hpos hn M f (ht 4 (by decide)) hirr hb hs
