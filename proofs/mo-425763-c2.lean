import OMAStatements.S_mo_425763_c2
import Mathlib

namespace Pf425763
open OMA.S_mo_425763_c2 MvPolynomial

private lemma mem_inv {G : Type} [Group G] {n : ℕ} (ρ : G →* GL (Fin n) ℂ)
    (φ : MvPolynomial (Fin n) ℂ) : φ ∈ invariants ρ ↔ ∀ g, subst (ρ g).1 φ = φ := by
  simp [invariants, Algebra.mem_iInf, AlgHom.mem_equalizer]

private lemma subst_X {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) (h : A = c • 1) (i : Fin n) :
    subst A (X i) = C c * X i := by
  rw [subst, aeval_X, Finset.sum_eq_single i]
  · simp [h]
  · intro j _ hj; simp [h, Matrix.one_apply_ne hj.symm]
  · simp

private lemma coeff_one (A : Matrix (Fin 1) (Fin 1) ℂ) (φ : MvPolynomial (Fin 1) ℂ)
    (d : Fin 1 →₀ ℕ) : coeff d (subst A φ) = A 0 0 ^ d 0 * coeff d φ := by
  have hA : A = A 0 0 • 1 := by
    ext i j; fin_cases i; fin_cases j; simp
  induction φ using MvPolynomial.induction_on' with
  | monomial e r =>
    have hm : (monomial e r : MvPolynomial (Fin 1) ℂ) = C r * X 0 ^ e 0 := by
      rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp)]; simp
    have : subst A (monomial e r) = C (A 0 0 ^ e 0) * monomial e r := by
      rw [hm, map_mul, map_pow, subst_X A _ hA, algHom_C, mul_pow, C_pow]
      simp only [algebraMap_eq]
      ring
    rw [this, coeff_C_mul, coeff_monomial]
    split_ifs with h
    · rw [h]
    · simp
  | add p q hp hq => rw [map_add, coeff_add, coeff_add, hp, hq]; ring

private lemma one_dim (G : Type) [Group G] [Finite G] (ρ : G →* GL (Fin 1) ℂ) :
    Nonempty (MvPolynomial (Fin 1) ℂ ≃ₐ[ℂ] invariants ρ) := by
  let χ : G →* ℂˣ := Matrix.GeneralLinearGroup.det.comp ρ
  have hχ : ∀ g, (ρ g).1 0 0 = (χ g : ℂ) := by
    intro g; simp [χ, Matrix.det_fin_one]
  haveI : Finite χ.range := Set.finite_range χ |>.to_subtype
  obtain ⟨z, hz⟩ := IsCyclic.exists_generator (α := χ.range)
  set m := orderOf z
  have hm : 0 < m := orderOf_pos z
  have hpow : ∀ g, (χ g : ℂ) ^ m = 1 := by
    intro g
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hz ⟨χ g, g, rfl⟩)
    have h1 : (⟨χ g, g, rfl⟩ : χ.range) ^ m = 1 := by
      rw [← hk, ← zpow_natCast, zpow_comm, zpow_natCast, pow_orderOf_eq_one, one_zpow]
    have h2 := congrArg (fun u : χ.range => ((u : ℂˣ) : ℂ)) h1
    simpa using h2
  have hmem : ∀ p, expand m p ∈ invariants ρ := by
    intro p
    rw [mem_inv]
    intro g
    ext d
    rw [coeff_one, hχ]
    by_cases hd : m ∣ d 0
    · obtain ⟨k, hk⟩ := hd
      rw [hk, pow_mul, hpow, one_pow, one_mul]
    · rw [coeff_expand_of_not_dvd _ hd, mul_zero]
  refine ⟨AlgEquiv.ofBijective ((expand m).codRestrict _ hmem) ⟨?_, ?_⟩⟩
  · intro a b h
    exact expand_injective hm (congrArg Subtype.val h)
  · rintro ⟨φ, hφ⟩
    suffices h : φ ∈ (expand m : MvPolynomial (Fin 1) ℂ →ₐ[ℂ] _).range by
      obtain ⟨p, hp⟩ := h
      exact ⟨p, Subtype.ext hp⟩
    rw [φ.as_sum]
    refine Subalgebra.sum_mem _ fun d hd => ?_
    obtain ⟨g, hg⟩ := z.2
    have h1 := congrArg (coeff d) ((mem_inv ρ φ).1 hφ g)
    rw [coeff_one, hχ, hg] at h1
    have h2 : ((z : ℂˣ) : ℂ) ^ d 0 = 1 :=
      mul_right_cancel₀ (mem_support_iff.1 hd) (by rw [h1, one_mul])
    have h3 : z ^ d 0 = 1 := by
      apply Subtype.ext; apply Units.ext; simpa using h2
    obtain ⟨k, hk⟩ := orderOf_dvd_of_pow_eq_one h3
    refine ⟨monomial (Finsupp.single 0 k) (coeff d φ), ?_⟩
    have : m • (Finsupp.single (0 : Fin 1) k) = d := by
      refine Finsupp.ext fun a => ?_
      fin_cases a; simp [hk, m]
    change expand m _ = _
    rw [expand_monomial, this]

private noncomputable def sgn (n : ℕ) : ℤˣ →* GL (Fin n) ℂ :=
  Units.map ((algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ)).comp (Int.castRingHom ℂ) : ℤ →* _)

private lemma sgn_val (n : ℕ) (g : ℤˣ) :
    (sgn n g).1 = ((g : ℤ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  change algebraMap ℂ _ ((g : ℤ) : ℂ) = _
  rw [Algebra.algebraMap_eq_smul_one]

private lemma mem_sgn {n : ℕ} (φ : MvPolynomial (Fin n) ℂ) :
    φ ∈ invariants (sgn n) ↔ subst (sgn n (-1)).1 φ = φ := by
  rw [mem_inv]
  refine ⟨fun h => h _, fun h g => ?_⟩
  rcases Int.units_eq_one_or g with rfl | rfl
  · have : subst (sgn n 1).1 = AlgHom.id ℂ (MvPolynomial (Fin n) ℂ) := by
      apply algHom_ext
      intro i
      rw [subst_X _ 1 (by simp [sgn_val])]; simp
    rw [this]; rfl
  · exact h

private lemma sX {n : ℕ} (i : Fin n) : subst (sgn n (-1)).1 (X i) = -X i := by
  rw [subst_X _ (-1) (by simp [sgn_val])]; simp

private lemma two_dim (n : ℕ) (hn : 2 ≤ n) :
    IsEmpty (MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] invariants (sgn n)) := by
  refine ⟨fun e => ?_⟩
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
  set σ := subst (sgn n (-1)).1
  have hx : (X i * X i : MvPolynomial (Fin n) ℂ) ∈ invariants (sgn n) := by
    rw [mem_sgn]; simp only [map_mul, sX]; ring
  have hy : (X j * X j : MvPolynomial (Fin n) ℂ) ∈ invariants (sgn n) := by
    rw [mem_sgn]; simp only [map_mul, sX]; ring
  have hxy : (X i * X j : MvPolynomial (Fin n) ℂ) ∈ invariants (sgn n) := by
    rw [mem_sgn]; simp only [map_mul, sX]; ring
  have hp : Prime (X i : MvPolynomial (Fin n) ℂ) := X_prime
  -- units of the polynomial ring lying in the invariants are units there
  have hunit : ∀ a : invariants (sgn n), IsUnit a.1 → IsUnit a := by
    intro a ha
    obtain ⟨b, hb⟩ := ha.exists_right_inv
    have ha' := (mem_sgn a.1).1 a.2
    have h1 : a.1 * σ b = 1 := by
      have := congrArg σ hb
      rwa [map_mul, ha', map_one] at this
    have h2 : σ b = b := ha.mul_left_cancel (h1.trans hb.symm)
    exact IsUnit.of_mul_eq_one ⟨b, (mem_sgn b).2 h2⟩ (Subtype.ext hb)
  have hirr : Irreducible (⟨X i * X i, hx⟩ : invariants (sgn n)) := by
    constructor
    · intro hu
      have : IsUnit (X i * X i : MvPolynomial (Fin n) ℂ) := hu.map (invariants (sgn n)).val
      exact hp.not_isUnit (isUnit_of_mul_isUnit_left this)
    · intro a b hab
      have hab' : (X i * X i : MvPolynomial (Fin n) ℂ) = a.1 * b.1 := congrArg Subtype.val hab
      have hd : a.1 ∣ X i ^ 2 := ⟨b.1, by rw [← hab', sq]⟩
      obtain ⟨k, hk, u, hu⟩ := (dvd_prime_pow hp 2).1 hd
      interval_cases k
      · left
        apply hunit
        exact IsUnit.of_mul_eq_one u.1 (by simpa using hu)
      · exfalso
        have hs : σ (X i) = X i := by
          obtain ⟨c, hc, hc'⟩ := isUnit_iff_eq_C_of_isReduced.1 u.isUnit
          rw [hc', pow_one] at hu
          rw [← hu, map_mul, (mem_sgn a.1).1 a.2]
          congr 1
          exact σ.commutes c
        rw [sX] at hs
        have h2 : (2 : MvPolynomial (Fin n) ℂ) * X i = 0 := by linear_combination -hs
        exact (mul_ne_zero two_ne_zero hp.ne_zero) h2
      · right
        apply hunit
        have ha0 : a.1 ≠ 0 := by
          intro h0; rw [h0, zero_mul] at hab'; exact mul_ne_zero hp.ne_zero hp.ne_zero hab'
        have : b.1 = u.1 := by
          apply mul_left_cancel₀ ha0
          rw [← hab', hu, sq]
        rw [this]; exact u.isUnit
  have hprime : Prime (⟨X i * X i, hx⟩ : invariants (sgn n)) := by
    rw [← MulEquiv.prime_iff e.symm]
    exact ((MulEquiv.irreducible_iff e.symm).2 hirr).prime
  have hdvd : (⟨X i * X i, hx⟩ : invariants (sgn n)) ∣ ⟨X i * X j, hxy⟩ * ⟨X i * X j, hxy⟩ :=
    ⟨⟨X j * X j, hy⟩, Subtype.ext (by simp only [MulMemClass.mk_mul_mk]; ring)⟩
  have hd : (⟨X i * X i, hx⟩ : invariants (sgn n)) ∣ ⟨X i * X j, hxy⟩ := by
    rcases hprime.dvd_or_dvd hdvd with h | h <;> exact h
  obtain ⟨q, hq⟩ := hd
  have hq' : (X i * X j : MvPolynomial (Fin n) ℂ) = X i * X i * q.1 := congrArg Subtype.val hq
  have h3 : (X j : MvPolynomial (Fin n) ℂ) = X i * q.1 :=
    mul_left_cancel₀ hp.ne_zero (by rw [hq', mul_assoc])
  have h4 := congrArg (eval fun k => if k = i then (0 : ℂ) else 1) h3
  simp [hij.symm] at h4

end Pf425763

theorem OMA.solution : type_of% @OMA.S_mo_425763_c2.main := by
  refine ⟨fun G _ _ ρ => Pf425763.one_dim G ρ, fun n hn => ⟨Pf425763.sgn n, ?_,
    Pf425763.sgn_val n, Pf425763.two_dim n hn⟩⟩
  intro a b h
  have h1 := congrArg (fun M => M.1 ⟨0, by omega⟩ ⟨0, by omega⟩) h
  simp only [Pf425763.sgn_val] at h1
  apply Units.ext
  simpa using h1
