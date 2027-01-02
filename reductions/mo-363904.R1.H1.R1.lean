import OMAReductions.R_mo_363904_R1

-- Reduction mo-363904.R1.H1.R1 of step mo-363904.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_mo_363904_R1_H1_R1

/-!
We prove the interpolation argument in two stages.

* For matching presentations by m forms in n variables with m + 2 ≤ n,
  lift the forms coefficientwise. The height theorem forces some ratio of
  coordinates to be transcendental on a component of the affine cone.
  Setting those coordinates to 1 and t thus gives a proper ideal over ℚ(t).
  H1 only asks for this one chart test outside the matching case.
* H2 supplies the ordinary projective model of a system of forms. The test
  gives infinitely many points over the generic point of Spec ℤ. Taking
  the scheme-theoretic image of the rational fiber makes the model flat.
  Properness forces the special fibers to remain infinite. Their closed
  immersions into the prescribed integral curves are then isomorphisms.

In particular, H2 alone suffices for matching complete intersections.
-/

open OMA.S_mo_363904
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry.Scheme.IdealSheafData
open MvPolynomial

/-- For the remaining pairs, find integral forms giving prime presentations at both
primes and a proper ideal when one affine coordinate is fixed at an indeterminate. -/
def H1 : Prop :=
  ∀ (q : ℕ), q.Prime → 2 ≠ q → ∀ (g : ℤ), 0 < g →
  ∀ (A : Scheme.{0}) (a : A ⟶ Spec (CommRingCat.of (ZMod 2))),
    Smooth a → IsProper a → GeometricallyConnected a → topologicalKrullDim A = 1 →
    HasGenus 2 g A →
  ∀ (D : Scheme.{0}) (b : D ⟶ Spec (CommRingCat.of (ZMod q))),
    Smooth b → IsProper b → GeometricallyConnected b → topologicalKrullDim D = 1 →
    HasGenus q g D →
  let model := fun (r : ℕ) (Y : Scheme.{0}) (n m : ℕ) (F : Fin m → MvPolynomial (Fin n) ℤ) ↦
    let G := homogeneousSubmodule (Fin n) (ZMod r)
    letI : GradedRing G := MvPolynomial.gradedAlgebra
    let V := Set.range (fun l ↦ MvPolynomial.map (Int.castRingHom (ZMod r)) (F l))
    let Z := (vanishingIdeal (X := Proj G) ⟨ProjectiveSpectrum.zeroLocus G V,
      ProjectiveSpectrum.isClosed_zeroLocus G V⟩).subscheme
    (Ideal.span V).IsPrime ∧ Nonempty (Z ≅ Y)
  (¬ ∃ (n m : ℕ) (F G : Fin m → MvPolynomial (Fin n) ℤ), m + 2 ≤ n ∧
    (∀ l, ∃ d, 0 < d ∧ (F l).IsHomogeneous d ∧ (G l).IsHomogeneous d) ∧
    model 2 A n m F ∧ model q D n m G) →
  ∃ (n m : ℕ) (F : Fin m → MvPolynomial (Fin n) ℤ) (i k : Fin n),
    (∀ l, ∃ d, 0 < d ∧ (F l).IsHomogeneous d) ∧
    model 2 A n m F ∧ model q D n m F ∧
    let B := MvPolynomial (Fin n) (RatFunc ℚ)
    let J := Ideal.span (insert (X i - 1 : B) (insert (X k - C RatFunc.X)
      (Set.range (fun l ↦ MvPolynomial.map (algebraMap ℤ (RatFunc ℚ)) (F l)))))
    J ≠ ⊤

/-- Projective realization of forms. Only inclusions are needed on the prime
fibers and only an injection on points is needed from the rational chart. -/
def H2 : Prop :=
  ∀ (n m : ℕ) (F : Fin m → MvPolynomial (Fin n) ℤ) (i : Fin n),
    (∀ l, ∃ d, 0 < d ∧ (F l).IsHomogeneous d) →
    ∃ (W : Scheme.{0}) (f : W ⟶ Spec (CommRingCat.of ℤ)), IsProper f ∧
    (∀ (r : ℕ), r.Prime →
    let G := homogeneousSubmodule (Fin n) (ZMod r)
    letI : GradedRing G := MvPolynomial.gradedAlgebra
    let V := Set.range (fun l ↦ MvPolynomial.map (Int.castRingHom (ZMod r)) (F l))
    let Z := (vanishingIdeal (X := Proj G) ⟨ProjectiveSpectrum.zeroLocus G V,
      ProjectiveSpectrum.isClosed_zeroLocus G V⟩).subscheme
    (Ideal.span V).IsPrime → ∃ e : (fiberOverPrime f r).left ⟶ Z, IsClosedImmersion e) ∧
    let P := MvPolynomial (Fin n) ℚ
    let I := Ideal.span (insert (X i - 1 : P) (Set.range (fun l ↦ MvPolynomial.map (algebraMap ℤ ℚ) (F l))))
    ∃ u : Spec (CommRingCat.of (P ⧸ I)) ⟶ W, Function.Injective u

-- The affine rings of the reduced closed locus are quotients by radical ideals.
lemma reducedLocus {W : Scheme.{0}} (T : Closeds W) :
    AlgebraicGeometry.IsReduced (vanishingIdeal T).subscheme := by
  let I := vanishingIdeal T
  have hr : I.radical = I := by
    rw [← vanishingIdeal_support]
    show vanishingIdeal I.support = vanishingIdeal T
    rw [show I.support = T from SetLike.coe_injective (coe_support_vanishingIdeal T)]
  apply (AlgebraicGeometry.IsReduced.iff_of_openCover _ I.subschemeCover.openCover).mpr
  intro U
  change ↥W.affineOpens at U
  change AlgebraicGeometry.IsReduced (Spec (CommRingCat.of (Γ(W, (U : W.Opens)) ⧸ I.ideal U)))
  have hir : (I.ideal U).IsRadical := by
    intro x hx
    change x ∈ (I.ideal U).radical at hx
    rwa [← radical_ideal, hr] at hx
  have := (Ideal.isRadical_iff_quotient_reduced _).mp hir
  infer_instance

private lemma integralLocus {W : Scheme.{0}} (T : Closeds W) (ht : IsIrreducible (T : Set W)) :
    IsIntegral (vanishingIdeal T).subscheme := by
  have hr : IsIrreducible (Set.range (vanishingIdeal T).subschemeι) := by
    rw [range_subschemeι, coe_support_vanishingIdeal]; exact ht
  have := isIrreducible_iff_irreducibleSpace.mp hr
  let e := (vanishingIdeal T).subschemeι.isClosedEmbedding.isEmbedding.toHomeomorph
  exact (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr
    ⟨Function.Surjective.irreducibleSpace e.symm.continuous e.symm.surjective, reducedLocus T⟩

-- The given prime is a generic point whenever the projective zero locus is nonempty.
private lemma primeIntegral (n m : ℕ) (F : Fin m → MvPolynomial (Fin n) ℤ)
    (hf : ∀ l, ∃ d, 0 < d ∧ (F l).IsHomogeneous d)
    (r : ℕ) (Y : Scheme.{0}) (dy : topologicalKrullDim Y = 1) :
    let G := homogeneousSubmodule (Fin n) (ZMod r)
    letI : GradedRing G := MvPolynomial.gradedAlgebra
    let V := Set.range (fun l ↦ MvPolynomial.map (Int.castRingHom (ZMod r)) (F l))
    let Z := (vanishingIdeal (X := Proj G) ⟨ProjectiveSpectrum.zeroLocus G V,
      ProjectiveSpectrum.isClosed_zeroLocus G V⟩).subscheme
    (Ideal.span V).IsPrime → Nonempty (Z ≅ Y) → IsIntegral Y := by
  intro G V Z hp he
  let : GradedRing G := MvPolynomial.gradedAlgebra
  let T : Closeds (Proj G) := ⟨ProjectiveSpectrum.zeroLocus G V,
    ProjectiveSpectrum.isClosed_zeroLocus G V⟩
  obtain ⟨e⟩ := he
  have hn : (T : Set (Proj G)).Nonempty := by
    have hd : 0 < topologicalKrullDim Y := by rw [dy]; exact zero_lt_one
    obtain ⟨A, _, _⟩ := Order.krullDim_pos_iff.mp hd
    obtain ⟨y, _⟩ := A.isIrreducible.nonempty
    rw [← coe_support_vanishingIdeal T, ← range_subschemeι]
    exact ⟨_, e.inv y, rfl⟩
  have hhom : Ideal.IsHomogeneous G (Ideal.span V) := by
    apply Ideal.homogeneous_span
    rintro _ ⟨l, rfl⟩
    obtain ⟨d, _, hd⟩ := hf l
    exact ⟨d,(mem_homogeneousSubmodule _ _).mpr (hd.map _)⟩
  let I : HomogeneousIdeal G := ⟨Ideal.span V, hhom⟩
  have hi : ¬HomogeneousIdeal.irrelevant G ≤ I := by
    obtain ⟨p, hp'⟩ := hn
    change ProjectiveSpectrum G at p
    change p ∈ ProjectiveSpectrum.zeroLocus G V at hp'
    rw [← ProjectiveSpectrum.zeroLocus_span, ProjectiveSpectrum.mem_zeroLocus] at hp'
    exact fun h ↦ p.not_irrelevant_le (h.trans hp')
  let p : ProjectiveSpectrum G := ⟨I, hp, hi⟩
  have hir : IsIrreducible (T : Set (Proj G)) := by
    change IsIrreducible (ProjectiveSpectrum.zeroLocus G V)
    have hc := ProjectiveSpectrum.zeroLocus_vanishingIdeal_eq_closure G {p}
    rw [ProjectiveSpectrum.vanishingIdeal_singleton] at hc
    rw [← ProjectiveSpectrum.zeroLocus_span]
    change IsIrreducible (ProjectiveSpectrum.zeroLocus G (p.asHomogeneousIdeal : Set _))
    rw [hc]
    exact isIrreducible_singleton.closure
  have : IsIntegral Z := integralLocus T hir
  exact AlgebraicGeometry.IsIntegral.of_isIso e.hom
private lemma normalize_even (p : ℕ) (hp : p.Prime) (he : p % 2 = 0) : p = 2 :=
  (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.dvd_of_mod_eq_zero he) |>.symm

private lemma simultaneous (q : ℕ) (hq : q.Prime) (hn : 2 ≠ q)
    (a : ZMod 2) (b : ZMod q) : ∃ z : ℤ, (z : ZMod 2) = a ∧ (z : ZMod q) = b := by
  let : NeZero q := ⟨hq.ne_zero⟩
  have hq2 : (q : ZMod 2) = 1 := by
    have ho := hq.eq_two_or_odd.resolve_left (Ne.symm hn)
    rw [← ZMod.natCast_mod q 2, ho]
    simp
  refine ⟨(b.val : ℤ) + q * (a.val - (b.val : ℤ)), ?_, ?_⟩
  · push_cast
    rw [hq2, one_mul, ZMod.natCast_zmod_val]
    abel
  · push_cast
    simp

-- The two residue conditions can share the same pair of interpolation weights.
private lemma splice {n m : ℕ} (q : ℕ) (hq : q.Prime) (hn : 2 ≠ q)
    (F G : Fin m → MvPolynomial (Fin n) ℤ)
    (hd : ∀ l, ∃ d, 0 < d ∧ (F l).IsHomogeneous d ∧ (G l).IsHomogeneous d) :
    ∃ H : Fin m → MvPolynomial (Fin n) ℤ,
      (∀ l, ∃ d, 0 < d ∧ (H l).IsHomogeneous d) ∧
      (∀ l, MvPolynomial.map (Int.castRingHom (ZMod 2)) (H l) =
        MvPolynomial.map (Int.castRingHom (ZMod 2)) (F l)) ∧
      ∀ l, MvPolynomial.map (Int.castRingHom (ZMod q)) (H l) =
        MvPolynomial.map (Int.castRingHom (ZMod q)) (G l) := by
  obtain ⟨a, ha, hb⟩ := simultaneous q hq hn 1 0
  refine ⟨fun l ↦ C a * F l + C (1 - a) * G l, fun l ↦ ?_, fun l ↦ ?_, fun l ↦ ?_⟩
  · obtain ⟨d, hd, hf, hg⟩ := hd l
    refine ⟨d, hd, ?_⟩
    simpa only [zero_add] using ((isHomogeneous_C (σ := Fin n) a).mul hf).add
      ((isHomogeneous_C (σ := Fin n) (1 - a)).mul hg)
  · have h' := congrArg (C (σ := Fin n)) ha
    simp only [map_intCast, map_one] at h'
    simp [h']
  · have h' := congrArg (C (σ := Fin n)) hb
    simp only [map_intCast, map_zero] at h'
    simp [h']

-- Substitution on a subset of the variables leaves all other variables free.
private lemma freeze_mem {n : ℕ} {K : Type} [Field K] [Algebra ℚ K] [Infinite K]
    (b : Fin n → K) (s : Finset (Fin n)) (f : MvPolynomial (Fin n) ℚ) :
    f ∈ RingHom.ker (aeval (R := ℚ) (fun j ↦ if j ∈ s then C (b j) else X j)) ↔
    ∀ x : Fin n → K, (∀ j ∈ s, x j = b j) → aeval x f = 0 := by
  classical
  let v : Fin n → MvPolynomial (Fin n) K := fun j ↦ if j ∈ s then C (b j) else X j
  have ev (x : Fin n → K) : MvPolynomial.eval x (aeval v f) =
      aeval (fun j ↦ if j ∈ s then b j else x j) f := by
    let E := (aeval (R := K) x).restrictScalars ℚ
    change (E.comp (aeval v)) f = _
    rw [comp_aeval]
    congr 2
    funext j
    by_cases hj : j ∈ s <;> simp [E, v, hj]
  rw [RingHom.mem_ker]
  constructor
  · intro h x hx
    have he := ev x
    have hfun : (fun j ↦ if j ∈ s then b j else x j) = x :=
      funext fun j ↦ by split <;> [exact (hx j ‹_›).symm; rfl]
    rw [hfun, show (aeval v) f = 0 from h, map_zero] at he
    exact he.symm
  · intro h
    apply MvPolynomial.funext
    intro x
    rw [show (aeval (fun j ↦ if j ∈ s then C (b j) else X j)) f = aeval v f from rfl,
      ev, map_zero]
    exact h _ (by intro j hj; simp [hj])

-- Each additional coordinate relation forces a strict inclusion of prime kernels.
private lemma constraints_height {n : ℕ} {K : Type} [Field K] [Algebra ℚ K] [Infinite K]
    (b : Fin n → K) (i : Fin n)
    (dep : ∀ j, j ≠ i → ∃ f : MvPolynomial (Fin n) ℚ,
      (∀ x : Fin n → K, x i = b i → x j = b j → aeval x f = 0) ∧
      ∃ y : K, aeval (Function.update b j y) f ≠ 0) :
    ((n - 1 : ℕ) : ℕ∞) ≤ (RingHom.ker (aeval (R := ℚ) b)).height := by
  let P := fun s : Finset (Fin n) ↦
    RingHom.ker (aeval (R := ℚ) (fun j ↦ if j ∈ s then C (b j) else X j))
  have hp (s : Finset (Fin n)) : (P s).IsPrime := RingHom.ker_isPrime _
  have h (s : Finset (Fin n)) (hi : i ∉ s) : (s.card : ℕ∞) ≤ (P (insert i s)).height := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      have hji : j ≠ i := by grind
      have hlt : P (insert i s) < P (insert i (insert j s)) := by
        constructor
        · intro f hf
          exact (freeze_mem b _ f).mpr fun x hx ↦ (freeze_mem b _ f).mp hf x
            (fun k hk ↦ hx k (by simp at hk ⊢; tauto))
        · obtain ⟨f, hf, y, hy⟩ := dep j hji
          intro hle
          have hF : f ∈ P (insert i (insert j s)) :=
            (freeze_mem b _ f).mpr fun x hx ↦ hf x (hx i (by simp)) (hx j (by simp))
          apply hy
          apply (freeze_mem b _ f).mp (hle hF)
          intro k hk
          have hkj : k ≠ j := by grind
          exact Function.update_of_ne hkj y b
      rw [Finset.card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one]
      exact (add_le_add_left (ih (by grind)) 1).trans
        (Ideal.height_add_one_le_of_lt_of_isPrime hlt)
  have hlast := h (Finset.univ.erase i) (by simp)
  rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at hlast
  apply hlast.trans
  apply Ideal.height_mono
  intro f hf
  exact (freeze_mem b _ f).mp hf b (fun _ _ ↦ rfl)

-- If every ratio were algebraic, homogenizing the individual relations
-- would give n - 1 strict height increases.
private lemma ratio_free {n m : ℕ} (h : m + 2 ≤ n) {K : Type}
    [Field K] [Algebra ℚ K] [Infinite K] (b : Fin n → K)
    (hl : (RingHom.ker (aeval (R := ℚ) b)).height ≤ (m : ℕ∞)) :
    ∃ i j, b i ≠ 0 ∧ Transcendental ℚ (b j / b i) := by
  have hc (i : Fin n) := not_le.mpr
    (show (m : ℕ∞) < ((n - 1 : ℕ) : ℕ∞) by exact_mod_cast (show m < n - 1 by omega))
  obtain ⟨i, hi⟩ : ∃ i, b i ≠ 0 := by
    by_contra! hz
    let i : Fin n := ⟨0, by omega⟩
    apply hc i
    refine le_trans (constraints_height b i ?_) hl
    intro j _
    exact ⟨X j, fun x _ hx ↦ by simp [hx, hz], 1, by simp⟩
  by_contra! hn
  apply hc i
  refine le_trans (constraints_height b i ?_) hl
  intro j hji
  have halg : IsAlgebraic ℚ (b j / b i) := not_not.mp (hn i j hi)
  obtain ⟨p, hp, hp0⟩ := halg
  let k : Fin 2 → Fin n := ![j, i]
  let f := rename k (p.homogenize p.natDegree)
  have ev (x : Fin n → K) (hx : x i = b i) :
      aeval x f = (p.map (algebraMap ℚ K)).eval (x j / b i) * b i ^ p.natDegree := by
    let w := x ∘ k
    have hw : w 1 = b i := hx
    unfold f
    rw [aeval_rename, aeval_eq_eval₂Hom]
    change eval₂ (algebraMap ℚ K) w _ = _
    rw [← MvPolynomial.eval_map, ← Polynomial.homogenize_map,
      Polynomial.eval_homogenize Polynomial.natDegree_map_le w (hw.symm ▸ hi), hw]
    rfl
  refine ⟨f, fun x hx hj ↦ ?_, ?_⟩
  · rw [ev x hx, hj, Polynomial.eval_map, ← Polynomial.aeval_def, hp0, zero_mul]
  · by_contra! he
    apply Polynomial.map_ne_zero (f := algebraMap ℚ K) hp
    apply Polynomial.funext
    intro y
    have hv := he (y * b i)
    rw [ev _ (Function.update_of_ne hji.symm _ _), Function.update_self, mul_div_cancel_right₀ _ hi] at hv
    rw [Polynomial.eval_zero]
    exact (mul_eq_zero.mp hv).resolve_right (pow_ne_zero _ hi)

private lemma scale_zero {n d : ℕ} {K : Type} [Field K] [Algebra ℚ K]
    {f : MvPolynomial (Fin n) ℚ} (hf : f.IsHomogeneous d)
    (x : Fin n → K) (hx : aeval x f = 0) (t : K) :
    aeval (fun j ↦ x j / t) f = 0 := by
  suffices h : aeval (fun j ↦ x j / t) f = aeval x f / t ^ d by rw [h, hx, zero_div]
  simp only [aeval_def, eval₂_eq', Finset.sum_div]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hd : e.degree = d := by
    by_contra h
    exact (mem_support_iff.mp he) (hf.coeff_eq_zero h)
  rw [Finsupp.degree_eq_sum] at hd
  simp only [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, hd, mul_div_assoc]

-- Apply the height estimate to the fraction field of a minimal component.
private lemma many_variables {n m : ℕ} (F : Fin m → MvPolynomial (Fin n) ℚ) (h : m + 2 ≤ n)
    (hF : ∀ l, ∃ d, 0 < d ∧ (F l).IsHomogeneous d) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K) (x : Fin n → K) (i j : Fin n),
      x i = 1 ∧ Transcendental ℚ (x j) ∧ ∀ l, aeval x (F l) = 0 := by
  classical
  have hne : Ideal.span (Set.range F) ≠ ⊤ := by
    apply ne_top_of_le_ne_top (RingHom.ker_ne_top (constantCoeff (σ := Fin n) (R := ℚ)))
    apply Ideal.span_le.mpr
    rintro _ ⟨l, rfl⟩
    obtain ⟨d, hd, hh⟩ := hF l
    change constantCoeff (F l) = 0
    rw [constantCoeff_eq]
    exact hh.coeff_eq_zero (by simp [hd.ne])
  obtain ⟨P, hP⟩ := Ideal.nonempty_minimalPrimes hne
  have hp : P.IsPrime := hP.1.1
  let A := MvPolynomial (Fin n) ℚ ⧸ P
  let K := FractionRing A
  let g := (IsScalarTower.toAlgHom ℚ A K).comp (Ideal.Quotient.mkₐ ℚ P)
  let b : Fin n → K := g ∘ X
  have he : RingHom.ker (aeval (R := ℚ) b) = P := by
    have hg : aeval (R := ℚ) b = g := (aeval_unique g).symm
    rw [hg]
    change RingHom.ker ((algebraMap A K).comp (Ideal.Quotient.mk P)) = P
    rw [RingHom.ker_comp_of_injective _ (IsFractionRing.injective A K), Ideal.mk_ker]
  have hl : (RingHom.ker (aeval (R := ℚ) b)).height ≤ (m : ℕ∞) := by
    rw [he]
    apply le_trans (Ideal.height_le_card_of_mem_minimalPrimes_span (Set.finite_range F) hP)
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    exact_mod_cast (Fintype.card_range_le F).trans_eq (Fintype.card_fin m)
  have : Infinite K := Infinite.of_injective _ (algebraMap ℚ K).injective
  obtain ⟨i, j, hi, hj⟩ := ratio_free h b hl
  refine ⟨K, inferInstance, inferInstance, fun k ↦ b k / b i, i, j, div_self hi, hj, fun l ↦ ?_⟩
  obtain ⟨d, _, hd⟩ := hF l
  apply scale_zero hd
  change F l ∈ RingHom.ker (aeval (R := ℚ) b)
  rw [he]
  exact hP.1.2 (Ideal.subset_span (Set.mem_range_self l))

-- A finite spectrum for the chart would make its finite type algebra
-- quasi-finite over the field, hence finite and algebraic.
private lemma infiniteSolutions {n : ℕ}
    (F : Set (MvPolynomial (Fin n) ℚ)) {K : Type} [CommRing K] [Algebra ℚ K]
    (a : Fin n → K) (ha : ∀ f ∈ F, MvPolynomial.aeval a f = 0)
    (k : Fin n) (hk : Transcendental ℚ (a k)) :
    Infinite (PrimeSpectrum (MvPolynomial (Fin n) ℚ ⧸ Ideal.span F)) := by
  let I := Ideal.span F
  let A := MvPolynomial (Fin n) ℚ ⧸ I
  change Infinite (PrimeSpectrum A)
  by_contra! hf
  have : Algebra.FiniteType ℚ A := Algebra.FiniteType.quotient ℚ I
  have : Algebra.QuasiFinite ℚ A :=
    Algebra.QuasiFinite.iff_finite_comap_preimage_singleton.mpr fun _ ↦ Set.toFinite _
  have : Module.Finite ℚ A := Module.Finite.of_quasiFinite
  have : Algebra.IsAlgebraic ℚ A := Algebra.IsAlgebraic.of_finite ℚ A
  have hI : I ≤ RingHom.ker (MvPolynomial.aeval a : MvPolynomial (Fin n) ℚ →ₐ[ℚ] K).toRingHom := by
    refine Ideal.span_le.mpr ?_
    exact fun f hf ↦ ha f hf
  let L := Ideal.Quotient.liftₐ I (MvPolynomial.aeval a) (fun _ hx ↦ hI hx)
  have he : L ((Ideal.Quotient.mkₐ ℚ I) (MvPolynomial.X k)) = a k := by
    exact MvPolynomial.aeval_X a k
  exact hk (he ▸ (Algebra.IsAlgebraic.isAlgebraic (R := ℚ)
    ((Ideal.Quotient.mkₐ ℚ I) (MvPolynomial.X k))).algHom L)

private lemma infiniteGeneric {A : Type} [CommRing A] [Algebra ℚ A]
    [Infinite (PrimeSpectrum A)] {W : Scheme.{0}} (g : W ⟶ Spec (CommRingCat.of ℤ))
    (u : Spec (CommRingCat.of A) ⟶ W) (hu : Function.Injective u) :
    (g ⁻¹' {(⊥ : PrimeSpectrum ℤ)}).Infinite := by
  have : Infinite ↥(Spec (CommRingCat.of A)) := (inferInstance : Infinite (PrimeSpectrum A))
  have h := specZIsTerminal.hom_ext (u ≫ g) (Spec.map (CommRingCat.ofHom (algebraMap ℚ A)) ≫
    Spec.map (CommRingCat.ofHom (Int.castRingHom ℚ)))
  apply Set.Infinite.mono _ (Set.infinite_range_of_injective hu)
  rintro _ ⟨x, rfl⟩
  change (u ≫ g) x = (⊥ : PrimeSpectrum ℤ)
  rw [h, Scheme.Hom.comp_apply]
  let z : PrimeSpectrum ℚ := Spec.map (CommRingCat.ofHom (algebraMap ℚ A)) x
  apply PrimeSpectrum.ext
  change Ideal.comap (Int.castRingHom ℚ) ((z : PrimeSpectrum ℚ).asIdeal) = ⊥
  rw [Ideal.eq_bot_of_prime z.asIdeal]
  ext n
  simp

private lemma overPrimeUnique {V : Scheme.{0}} {r : ℕ}
    (u v : V ⟶ Spec (CommRingCat.of (ZMod r))) : u = v := by
  apply ext_to_Spec
  apply CommRingCat.hom_ext
  exact Subsingleton.elim _ _

-- Evaluate t at a transcendental coordinate to rule out the unit ideal.
private lemma chart_proper {n m : ℕ} (F : Fin m → MvPolynomial (Fin n) ℤ)
    (h : m + 2 ≤ n) (hF : ∀ l, ∃ d, 0 < d ∧ (F l).IsHomogeneous d) :
    ∃ (i k : Fin n), Ideal.span (insert (X i - 1 : MvPolynomial (Fin n) (RatFunc ℚ))
      (insert (X k - C RatFunc.X)
      (Set.range (fun l ↦ MvPolynomial.map (algebraMap ℤ (RatFunc ℚ)) (F l))))) ≠ ⊤ := by
  have he (l) : ∃ d, 0 < d ∧ (MvPolynomial.map (algebraMap ℤ ℚ) (F l)).IsHomogeneous d := by
    obtain ⟨d, hd, hfl⟩ := hF l
    exact ⟨d, hd, hfl.map _⟩
  obtain ⟨K, hK, aK, x, i, k, hi, hk, hx⟩ :=
    many_variables (fun l ↦ MvPolynomial.map (algebraMap ℤ ℚ) (F l)) h he
  have hn : nonZeroDivisors (Polynomial ℚ) ≤
      Submonoid.comap (Polynomial.aeval (x k)) (nonZeroDivisors K) :=
    fun _ hp ↦ mem_nonZeroDivisors_iff_ne_zero.mpr
      (map_ne_zero_of_mem_nonZeroDivisors _ (transcendental_iff_injective.mp hk) hp)
  let e := RatFunc.liftRingHom (Polynomial.aeval (x k)).toRingHom hn
  have he' : e RatFunc.X = x k := by
    simp [e, RatFunc.liftRingHom_apply]
  let ev := eval₂Hom e x
  refine ⟨i, k, ne_top_of_le_ne_top (RingHom.ker_ne_top ev) (Ideal.span_le.mpr ?_)⟩
  rintro p (rfl | rfl | ⟨l, rfl⟩)
  · change ev (X i - 1) = 0
    simp [ev, hi]
  · change ev (X k - C RatFunc.X) = 0
    simp [ev, he']
  · change eval₂Hom e x _ = 0
    rw [eval₂Hom_map_hom]
    have hl := hx l
    rw [aeval_map_algebraMap, aeval_eq_eval₂Hom] at hl
    rw [show e.comp (algebraMap ℤ (RatFunc ℚ)) = algebraMap ℤ K from Subsingleton.elim _ _]
    exact hl

-- Conversely use the nonzero quotient over ℚ(t) itself as a solution algebra.
private lemma chart_infinite {n m : ℕ} (F : Fin m → MvPolynomial (Fin n) ℤ)
    (i k : Fin n) (hc : Ideal.span (insert (X i - 1 : MvPolynomial (Fin n) (RatFunc ℚ))
      (insert (X k - C RatFunc.X)
      (Set.range (fun l ↦ MvPolynomial.map (algebraMap ℤ (RatFunc ℚ)) (F l))))) ≠ ⊤) :
    Infinite (PrimeSpectrum (MvPolynomial (Fin n) ℚ ⧸ Ideal.span (insert (X i - 1)
      (Set.range (fun l ↦ MvPolynomial.map (algebraMap ℤ ℚ) (F l)))))) := by
  let J := Ideal.span (insert (X i - 1 : MvPolynomial (Fin n) (RatFunc ℚ)) (insert (X k - C RatFunc.X)
    (Set.range (fun l ↦ MvPolynomial.map (algebraMap ℤ (RatFunc ℚ)) (F l)))))
  let A := MvPolynomial (Fin n) (RatFunc ℚ) ⧸ J
  have : Nontrivial A := Ideal.Quotient.nontrivial_iff.mpr hc
  let e := Ideal.Quotient.mkₐ (RatFunc ℚ) J
  let : Algebra ℚ (RatFunc ℚ) := RatFunc.instAlgebraOfPolynomial ℚ ℚ
  let x : Fin n → A := e ∘ X
  have he : aeval (R := RatFunc ℚ) x = e := (aeval_unique e).symm
  have hi : x i = 1 := by
    change e (X i) = 1
    rw [← sub_eq_zero, ← map_one e, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert _ _))
  have hk : x k = algebraMap (RatFunc ℚ) A RatFunc.X := by
    change e (X k) = _
    rw [← e.commutes, algebraMap_eq, ← sub_eq_zero, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have ht : Transcendental ℚ (x k) := by
    rw [hk, transcendental_algebraMap_iff (algebraMap (RatFunc ℚ) A).injective]
    exact RatFunc.transcendental_X (K := ℚ)
  apply infiniteSolutions _ x _ k ht
  rintro p (rfl | ⟨l, rfl⟩)
  · simp [hi]
  · have eq : aeval x (MvPolynomial.map (algebraMap ℤ ℚ) (F l)) =
        aeval x (MvPolynomial.map (algebraMap ℤ (RatFunc ℚ)) (F l)) := by
      rw [aeval_eq_eval₂Hom, aeval_eq_eval₂Hom, eval₂Hom_map_hom, eval₂Hom_map_hom]
      congr 2
    rw [eq, he]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by
      exact Or.inr (Or.inr (Set.mem_range_self l))))

private lemma regular_flat {R A : Type} [CommRing R] [CommRing A] [IsBezout R] [IsDomain R]
    (φ : R →+* A) (h : ∀ r : R, r ≠ 0 → ∀ a : A, φ r * a = 0 → a = 0) :
    RingHom.Flat φ := by
  let := φ.toAlgebra
  change Module.Flat R A
  rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout]
  apply (Submodule.eq_bot_iff _).mpr
  intro a ha
  obtain ⟨r, hr⟩ := (Submodule.mem_torsion_iff a).mp ha
  exact h r.val (nonZeroDivisors.ne_zero r.property) a hr

private lemma flat_of_injection {A B : Type} [CommRing A] [CommRing B] (φ : ℤ →+* A)
    (i : A →+* B) (hi : Function.Injective i) (ρ : ℚ →+* B) : RingHom.Flat φ := by
  apply regular_flat
  intro r hr a h
  have hu : IsUnit (i (φ r)) := by
    have hui := (isUnit_iff_ne_zero.mpr (Int.cast_ne_zero (α := ℚ) |>.mpr hr)).map ρ
    simpa using hui
  apply hi
  rw [map_zero]
  apply hu.mul_right_eq_zero.mp
  rw [← map_mul, h, map_zero]

-- Sections on an affine open of the image inject into sections on the source,
-- where every nonzero integer is a unit. Over ℤ torsion freeness gives flatness.
private lemma flatImage {T W : Scheme.{0}} (u : T ⟶ W) [QuasiCompact u]
    (b : T ⟶ Spec (CommRingCat.of ℚ)) (g : u.image ⟶ Spec (CommRingCat.of ℤ)) :
    Flat g := by
  refine HasRingHomProperty.of_source_openCover u.image.affineCover ?_
  intro k
  let j := u.image.affineCover.f k
  let U := j ''ᵁ (⊤ : (u.image.affineCover.X k).Opens)
  let V := u.toImage ⁻¹ᵁ U
  let i := (j.appIso ⊤).inv ≫ u.toImage.app U
  have hi : Function.Injective i.hom := by
    have hi' : Function.Injective (u.toImage.app U).hom :=
      TopCat.Presheaf.app_injective_of_stalkFunctor_map_injective
        (F := u.image.sheaf) u.toImage.c U (fun x _ ↦ u.stalkFunctor_toImage_injective x)
    exact hi'.comp (ConcreteCategory.bijective_of_isIso (j.appIso ⊤).inv).injective
  let ρ := (Scheme.ΓSpecIso (CommRingCat.of ℚ)).inv ≫ b.appLE ⊤ V (by simp)
  let e := Scheme.ΓSpecIso (CommRingCat.of ℤ)
  let φ := (j ≫ g).appTop
  have hf := flat_of_injection (e.inv ≫ φ).hom i.hom hi ρ.hom
  have hb : Function.Bijective e.hom.hom := ConcreteCategory.bijective_of_isIso e.hom
  have H := (RingHom.Flat.of_bijective hb).comp hf
  change RingHom.Flat (e.hom ≫ e.inv ≫ φ).hom at H
  rw [Iso.hom_inv_id_assoc] at H
  exact H

-- A finite fiber of a proper map has a neighborhood over which the map is finite.
private lemma spread {X S : Scheme.{0}} (f : X ⟶ S) [IsProper f] {x y : S}
    (h : x ⤳ y) (hx : (f ⁻¹' {x}).Infinite) : (f ⁻¹' {y}).Infinite := by
  intro hy
  obtain ⟨U, hyU, hfin⟩ := exists_isFinite_morphismRestrict_of_finite_preimage_singleton f y hy
  have hxU : x ∈ U := h.mem_open U.isOpen hyU
  let z : U := ⟨x, hxU⟩
  have H := (f ∣_ U).finite_preimage_singleton z
  apply hx
  apply (H.image (f ⁻¹ᵁ U).ι).subset
  intro a ha
  change f a = x at ha
  let w : f ⁻¹ᵁ U := ⟨a, (f.mem_preimage).mpr (ha.symm ▸ hxU)⟩
  refine ⟨w, ?_, rfl⟩
  change (f ∣_ U) w = z
  apply U.ι.isOpenEmbedding.injective
  have eq := congrArg (fun i : (f ⁻¹ᵁ U).toScheme ⟶ S ↦ i w) (morphismRestrict_ι f U)
  exact eq.trans ha

private lemma genericSpec (y : Spec (CommRingCat.of ℤ)) :
    (⊥ : PrimeSpectrum ℤ) ⤳ (y : PrimeSpectrum ℤ) :=
  (PrimeSpectrum.le_iff_specializes _ _).mp bot_le

private lemma bottom_in_range : (⊥ : PrimeSpectrum ℤ) ∈
    Set.range (Spec.map (CommRingCat.ofHom (Int.castRingHom ℚ))) := by
  refine ⟨(⊥ : PrimeSpectrum ℚ), ?_⟩
  apply PrimeSpectrum.ext
  change Ideal.comap (Int.castRingHom ℚ) ⊥ = ⊥
  ext n
  simp

-- A chain of length one inside a proper closed subset would extend to length two.
private lemma smallClosed {X C : Scheme.{0}} (j : X ⟶ C) [IsClosedImmersion j]
    [IrreducibleSpace C] (d : topologicalKrullDim C = 1) (h : ¬Function.Surjective j) :
    topologicalKrullDim X ≤ 0 := by
  by_contra! H
  obtain ⟨A, B, hAB⟩ := Order.krullDim_pos_iff.mp H
  let L : IrreducibleCloseds X → IrreducibleCloseds C :=
    fun a ↦ ⟨j '' (a : Set X), a.isIrreducible.image j j.continuous.continuousOn,
      j.isClosedEmbedding.isClosedMap _ a.isClosed⟩
  have hlt : L A < L B :=
    ⟨Set.image_mono hAB.le, fun h' ↦ hAB.not_ge
      ((Set.image_subset_image_iff j.isClosedEmbedding.injective).mp h')⟩
  let D : IrreducibleCloseds C :=
    ⟨Set.univ, IrreducibleSpace.isIrreducible_univ C, isClosed_univ⟩
  have hlt' : L B < D := by
    refine ⟨Set.subset_univ _, fun hd ↦ h ?_⟩
    intro c
    obtain ⟨x, _, hx⟩ := hd (show c ∈ (D : Set C) from Set.mem_univ c)
    exact ⟨x, hx⟩
  have h2 : (2 : ℕ∞) ≤ Order.height D := by
    calc
      (2 : ℕ∞) = 0 + 1 + 1 := by norm_num
      _ ≤ Order.height (L A) + 1 + 1 := by gcongr; exact bot_le
      _ ≤ Order.height (L B) + 1 := add_le_add_left (Order.height_add_one_le hlt) _
      _ ≤ Order.height D := Order.height_add_one_le hlt'
  have h1 : Order.height D ≤ (1 : ℕ∞) := WithBot.coe_le_coe.mp
    ((Order.height_le_krullDim D).trans d.le)
  exact (by norm_num : ¬(2 : ℕ∞) ≤ 1) (h2.trans h1)

private lemma curveCover {X C : Scheme.{0}} (j : X ⟶ C) [IsClosedImmersion j]
    [IsLocallyNoetherian C] [IsIntegral C] [CompactSpace X] [Infinite X]
    (d : topologicalKrullDim C = 1) : IsIso j := by
  have hs : Function.Surjective j := by
    by_contra h
    have hd := smallClosed j d h
    have := LocallyOfFiniteType.isLocallyNoetherian j
    have ha := IsLocallyArtinian.of_topologicalKrullDim_le_zero hd
    have := (IsLocallyArtinian.iff_isLocallyNoetherian_and_discreteTopology.mp ha).2
    exact Infinite.not_finite (α := X) finite_of_compact_of_discrete
  have : Surjective j := ⟨hs⟩
  exact isIso_of_isClosedImmersion_of_surjective j

private lemma liftClosed {X W S K : Scheme.{0}} (j : X ⟶ W) [IsClosedImmersion j]
    (g : W ⟶ S) (s : K ⟶ S) :
    ∃ i : pullback (j ≫ g) s ⟶ pullback g s, IsClosedImmersion i ∧
      i ≫ pullback.snd g s = pullback.snd (j ≫ g) s := by
  let i : pullback (j ≫ g) s ⟶ pullback g s :=
    pullback.lift (pullback.fst _ _ ≫ j) (pullback.snd _ _)
      (by simp [Category.assoc, pullback.condition])
  have hi : i ≫ pullback.snd g s = pullback.snd (j ≫ g) s := pullback.lift_snd _ _ _
  have hf : i ≫ pullback.fst g s = pullback.fst (j ≫ g) s ≫ j := pullback.lift_fst _ _ _
  have hsq : IsPullback i (pullback.fst (j ≫ g) s) (pullback.fst g s) j := by
    apply IsPullback.of_right _ hf (IsPullback.of_hasPullback g s).flip
    rw [hi]
    exact (IsPullback.of_hasPullback (j ≫ g) s).flip
  exact ⟨i, MorphismProperty.of_isPullback (P := @IsClosedImmersion) hsq.flip inferInstance, hi⟩

-- Keep exactly the scheme-theoretic image of the fiber over Spec ℚ.
private lemma horizontal {W : Scheme.{0}} (f : W ⟶ Spec (CommRingCat.of ℤ)) [IsProper f]
    (hinf : (f ⁻¹' {(⊥ : PrimeSpectrum ℤ)}).Infinite) :
    ∃ (X : Scheme.{0}) (j : X ⟶ W), IsClosedImmersion j ∧ IsProper (j ≫ f) ∧
      Flat (j ≫ f) ∧ ∀ y, ((j ≫ f) ⁻¹' {y}).Infinite := by
  let s := Spec.map (CommRingCat.ofHom (Int.castRingHom ℚ))
  let u := pullback.fst f s
  let j := u.imageι
  have hp : IsProper (j ≫ f) := by unfold j; infer_instance
  refine ⟨u.image, j, inferInstance, hp, flatImage u (pullback.snd f s) _, fun y ↦ ?_⟩
  apply spread (j ≫ f) (genericSpec y)
  apply Set.Infinite.of_image j
  apply Set.Infinite.mono _ hinf
  intro w hw
  have hw' : w ∈ Set.range u := by
    rw [show u = pullback.fst f s from rfl, Scheme.Pullback.range_fst]
    change f w = (⊥ : PrimeSpectrum ℤ) at hw
    exact (show f w ∈ Set.range s by rw [hw]; exact bottom_in_range)
  obtain ⟨a, ha⟩ := hw'
  have he : j (u.toImage a) = w := by
    change (u.toImage ≫ u.imageι) a = w
    rw [u.toImage_imageι]
    exact ha
  refine ⟨u.toImage a, ?_, he⟩
  change f (j (u.toImage a)) = (⊥ : PrimeSpectrum ℤ)
  rw [he]
  exact hw

-- An infinite closed subscheme of a reduced irreducible curve fills it.
private lemma recover {X W C S K : Scheme.{0}} (j : X ⟶ W) [IsClosedImmersion j]
    (g : W ⟶ S) (s : K ⟶ S) [Nonempty K] [CompactSpace K] [IsProper (j ≫ g)]
    (h : ∀ y, ((j ≫ g) ⁻¹' {y}).Infinite)
    (c : C ⟶ K) [IsLocallyNoetherian C] [IsIntegral C] (d : topologicalKrullDim C = 1)
    (e : pullback g s ⟶ C) [IsClosedImmersion e] (he : e ≫ c = pullback.snd g s) :
    Nonempty (Over.mk (pullback.snd (j ≫ g) s) ≅ Over.mk c) := by
  obtain ⟨i, hi, hs⟩ := liftClosed j g s
  obtain ⟨k⟩ := (inferInstance : Nonempty K)
  have hr : (Set.range (pullback.fst (j ≫ g) s)).Infinite := by
    rw [Scheme.Pullback.range_fst]
    exact Set.Infinite.mono (Set.preimage_mono (Set.singleton_subset_iff.mpr ⟨k, rfl⟩)) (h (s k))
  have : Infinite ↥(pullback (j ≫ g) s : Scheme.{0}) := by
    by_contra! hf
    exact hr (Set.finite_range _)
  have := QuasiCompact.compactSpace_of_compactSpace (pullback.snd (j ≫ g) s)
  have := curveCover (i ≫ e) d
  refine ⟨Over.isoMk (asIso (i ≫ e)) ?_⟩
  change (i ≫ e) ≫ c = pullback.snd (j ≫ g) s
  rw [Category.assoc, he, hs]

private lemma paired {W : Scheme.{0}} (g : W ⟶ Spec (CommRingCat.of ℤ)) [IsProper g]
    (h : (g ⁻¹' {(⊥ : PrimeSpectrum ℤ)}).Infinite)
    {q : ℕ} (hq : q.Prime)
    {A : Scheme.{0}} (a : A ⟶ Spec (CommRingCat.of (ZMod 2)))
    {D : Scheme.{0}} (b : D ⟶ Spec (CommRingCat.of (ZMod q)))
    [IsProper a] [IsProper b] [IsIntegral A] [IsIntegral D]
    (da : topologicalKrullDim A = 1) (db : topologicalKrullDim D = 1)
    (v : (fiberOverPrime g 2).left ⟶ A) [hv : IsClosedImmersion v]
    (w : (fiberOverPrime g q).left ⟶ D) [hw : IsClosedImmersion w] :
    ∃ (Y : Scheme.{0}) (f : Y ⟶ Spec (CommRingCat.of ℤ)), IsProper f ∧ Flat f ∧
      Nonempty (fiberOverPrime f 2 ≅ Over.mk a) ∧ Nonempty (fiberOverPrime f q ≅ Over.mk b) := by
  obtain ⟨Y, j, hj, hp, hf, hinf⟩ := horizontal g h
  have : Fact q.Prime := ⟨hq⟩
  have := LocallyOfFiniteType.isLocallyNoetherian a
  have := LocallyOfFiniteType.isLocallyNoetherian b
  refine ⟨Y, j ≫ g, hp, hf, ?_, ?_⟩
  · exact @recover _ _ _ _ _ j hj g (Spec.map (CommRingCat.ofHom (Int.castRingHom (ZMod 2))))
      inferInstance inferInstance hp hinf a inferInstance inferInstance da v hv (overPrimeUnique _ _)
  · exact @recover _ _ _ _ _ j hj g (Spec.map (CommRingCat.ofHom (Int.castRingHom (ZMod q))))
      inferInstance inferInstance hp hinf b inferInstance inferInstance db w hw (overPrimeUnique _ _)

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → OMA.R_mo_363904_R1.H1 := by
  intro residual projective p q hp hq hn g hg A a sa pa ca da ga D b sb pb cb db gb he
  obtain rfl := normalize_even p hp he
  let model := fun (r : ℕ) (Y : Scheme.{0}) (n m : ℕ) (F : Fin m → MvPolynomial (Fin n) ℤ) ↦
    let G := homogeneousSubmodule (Fin n) (ZMod r)
    letI : GradedRing G := MvPolynomial.gradedAlgebra
    let V := Set.range (fun l ↦ MvPolynomial.map (Int.castRingHom (ZMod r)) (F l))
    let Z := (vanishingIdeal (X := Proj G) ⟨ProjectiveSpectrum.zeroLocus G V,
      ProjectiveSpectrum.isClosed_zeroLocus G V⟩).subscheme
    (Ideal.span V).IsPrime ∧ Nonempty (Z ≅ Y)
  have key : ∃ (n m : ℕ) (F : Fin m → MvPolynomial (Fin n) ℤ) (i k : Fin n),
      (∀ l, ∃ d, 0 < d ∧ (F l).IsHomogeneous d) ∧
      model 2 A n m F ∧ model q D n m F ∧
      Ideal.span (insert (X i - 1 : MvPolynomial (Fin n) (RatFunc ℚ)) (insert (X k - C RatFunc.X)
      (Set.range (fun l ↦ MvPolynomial.map (algebraMap ℤ (RatFunc ℚ)) (F l))))) ≠ ⊤ := by
    by_cases same : ∃ (n m : ℕ) (F G : Fin m → MvPolynomial (Fin n) ℤ), m + 2 ≤ n ∧
        (∀ l, ∃ d, 0 < d ∧ (F l).IsHomogeneous d ∧ (G l).IsHomogeneous d) ∧
        model 2 A n m F ∧ model q D n m G
    · obtain ⟨n, m, F, G, hm, hd, hF, hG⟩ := same
      obtain ⟨L, hL, hpL, hqL⟩ := splice q hq hn F G hd
      obtain ⟨i, k, hik⟩ := chart_proper L hm hL
      refine ⟨n, m, L, i, k, hL, ?_, ?_, hik⟩
      · simpa only [model, hpL] using hF
      · simpa only [model, hqL] using hG
    · exact residual q hq hn g hg A a sa pa ca da ga D b sb pb cb db gb same
  obtain ⟨n, m, F, i, k, hF, hA, hD, hik⟩ := key
  have ha := primeIntegral n m F hF 2 A da hA.1 hA.2
  have hb := primeIntegral n m F hF q D db hD.1 hD.2
  obtain ⟨W, f, hf, hs, u, hu⟩ := projective n m F i hF
  have := chart_infinite F i k hik
  have hi := infiniteGeneric f u hu
  obtain ⟨v, hv⟩ := hs 2 hp hA.1
  obtain ⟨w, hw⟩ := hs q hq hD.1
  obtain ⟨ea⟩ := hA.2
  obtain ⟨eb⟩ := hD.2
  exact paired f hi hq a b da db (v ≫ ea.hom) (w ≫ eb.hom)

end OMA.R_mo_363904_R1_H1_R1
