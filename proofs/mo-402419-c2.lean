import OMAStatements.S_mo_402419_c2

open NumberField OMA.S_mo_402419_c2
open scoped Pointwise nonZeroDivisors

private theorem quadratic_card (K : Type) [Field K] [NumberField K]
    [Algebra.IsQuadraticExtension ℚ K] : Nat.card (K ≃ₐ[ℚ] K) = 2 := by
  rw [IsGalois.card_aut_eq_finrank, Algebra.IsQuadraticExtension.finrank_eq_two]

private theorem quadratic_ideal (K : Type) [Field K] [NumberField K]
    [Algebra.IsQuadraticExtension ℚ K] (σ : K ≃ₐ[ℚ] K) (hσ : σ ≠ 1)
    (I : Ideal (𝓞 K)) :
    (σ • I * I).IsPrincipal := by
  classical
  open Ideal in
  have prime_case (P : Ideal (𝓞 K)) (hP : Prime P) : (σ • P * P).IsPrincipal := by
    haveI : P.IsPrime := Ideal.isPrime_of_prime hP
    let p := P.under ℤ
    haveI : P.LiesOver p := Ideal.over_under P
    haveI : p.IsPrime := ‹P.IsPrime›.under ℤ
    have hp : p ≠ ⊥ := fun h => hP.ne_zero (Ideal.eq_bot_of_comap_eq_bot h)
    haveI : p.IsMaximal := ‹p.IsPrime›.isMaximal hp
    let G := K ≃ₐ[ℚ] K
    have all (τ : G) : τ = 1 ∨ τ = σ := by
      by_cases ht : τ = 1
      · exact Or.inl ht
      · obtain ⟨a, _, ha⟩ := (Nat.card_eq_two_iff' (1 : G)).mp (quadratic_card K)
        exact Or.inr ((ha τ ht).trans (ha σ hσ).symm)
    let S := (p.primesOver (𝓞 K)).toFinset
    have hS : S = {P, σ • P} := by
      ext Q
      simp only [S, Set.mem_toFinset, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hQ, hQp⟩
        obtain ⟨τ, rfl⟩ := Ideal.exists_smul_eq_of_isGaloisGroup p P Q G
        rcases all τ with rfl | rfl
        · exact Or.inl (one_smul _ _)
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨inferInstance, inferInstance⟩
        · exact ⟨inferInstance, inferInstance⟩
    let e := p.ramificationIdxIn (𝓞 K)
    let f := p.inertiaDegIn (𝓞 K)
    have heq : (S.card * (e * f)) = 2 := by
      dsimp only [S]
      rw [← Set.ncard_eq_toFinset_card', Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn p _ G,
        quadratic_card K]
    have hmap : p.map (algebraMap ℤ (𝓞 K)) = ∏ Q ∈ S, Q ^ e := by
      rw [Ideal.map_algebraMap_eq_finsetProd_pow hp]
      apply Finset.prod_congr rfl
      intro Q hQ
      have hQ' := Set.mem_toFinset.mp hQ
      haveI := hQ'.1
      haveI := hQ'.2
      exact congrArg (Q ^ ·) (Ideal.ramificationIdxIn_eq_ramificationIdx p Q G).symm
    have hext : ((p ^ f).map (algebraMap ℤ (𝓞 K))).IsPrincipal :=
      (show (p ^ f).IsPrincipal from inferInstance).map_ringHom _
    rw [Ideal.map_pow, hmap, hS] at hext
    rw [hS] at heq
    by_cases h : σ • P = P
    · simp [h] at heq hext ⊢
      simpa [← pow_mul, heq, pow_two] using hext
    · have hef : e * f = 1 := by
        rw [Finset.card_insert_of_notMem (by simpa using Ne.symm h), Finset.card_singleton] at heq
        omega
      have hones : e = 1 ∧ f = 1 := by simpa using hef
      simpa [Finset.prod_insert, Ne.symm h, hones.1, hones.2, mul_comm] using hext
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => simp [Ideal.zero_eq_bot, bot_isPrincipal]
  | h₂ J hJ =>
    rw [Ideal.isUnit_iff.mp hJ, ← Ideal.one_eq_top, smul_one, mul_one, Ideal.one_eq_top]
    exact top_isPrincipal
  | h₃ J P hJ hP ih =>
    rw [smul_mul', mul_mul_mul_comm]
    obtain ⟨a, ha⟩ := (prime_case P hP).principal
    obtain ⟨b, hb⟩ := ih.principal
    rw [Ideal.submodule_span_eq] at ha hb
    rw [ha, hb, Ideal.span_singleton_mul_span_singleton]
    exact ⟨⟨a * b, Ideal.submodule_span_eq⟩⟩

private theorem class_map_mk (K : Type) [Field K] [NumberField K]
    (σ : K ≃ₐ[ℚ] K) (I : (Ideal (𝓞 K))⁰) :
    classAct σ (ClassGroup.mk0 I) =
      ClassGroup.mk0 ⟨I.1.map (RingOfIntegers.mapRingEquiv σ.toRingEquiv),
        mem_nonZeroDivisors_iff_ne_zero.mpr (by
          simpa [Ideal.map_eq_bot_iff_of_injective (RingOfIntegers.mapRingEquiv σ.toRingEquiv).injective]
            using nonZeroDivisors.coe_ne_zero I)⟩ := by
  let R := 𝓞 K
  let F := FractionRing R
  let g := RingOfIntegers.mapRingEquiv σ.toRingEquiv
  letI : RingHomInvPair (g : R →+* R) g.symm := RingHomInvPair.of_ringEquiv g
  letI : RingHomInvPair (g.symm : R →+* R) g := RingHomInvPair.of_ringEquiv g.symm
  apply (ClassGroup.equiv (FractionRing (𝓞 K))).injective
  rw [classAct, ClassGroup.mulEquiv, MulEquiv.trans_apply, MulEquiv.trans_apply,
    MulEquiv.apply_symm_apply, ClassGroup.equiv_mk0, ClassGroup.equiv_mk0]
  change QuotientGroup.mk' _ (Units.mapEquiv
    (FractionalIdeal.ringEquivOfRingEquiv F F g).toMulEquiv (FractionalIdeal.mk0 F I)) = _
  apply congrArg (QuotientGroup.mk' _)
  apply Units.ext
  change FractionalIdeal.ringEquivOfRingEquiv F F g (I.1 : FractionalIdeal R⁰ F) =
    ((I.1.map g : Ideal R) : FractionalIdeal R⁰ F)
  apply FractionalIdeal.ext
  intro x
  change x ∈ Submodule.map (IsFractionRing.semilinearEquivOfRingEquiv F F g).toLinearMap
    (I.1 : FractionalIdeal R⁰ F).val ↔ _
  simp only [Submodule.mem_map, FractionalIdeal.mem_coe, FractionalIdeal.mem_coeIdeal,
    LinearEquiv.coe_toLinearMap, Ideal.mem_map_iff_of_surjective g g.surjective]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨g a, ⟨a, ha, rfl⟩, (IsFractionRing.semilinearEquivOfRingEquiv_algebraMap F F g a).symm⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨algebraMap R F a, ⟨a, ha, rfl⟩, IsFractionRing.semilinearEquivOfRingEquiv_algebraMap F F g a⟩

private theorem quadratic_class_inverse (K : Type) [Field K] [NumberField K]
    [Algebra.IsQuadraticExtension ℚ K] (σ : K ≃ₐ[ℚ] K) (hσ : σ ≠ 1)
    (c : ClassGroup (𝓞 K)) : classAct σ c = c⁻¹ := by
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective c
  apply eq_inv_of_mul_eq_one_left
  rw [class_map_mk, ← map_mul]
  apply (ClassGroup.mk0_eq_one_iff _).2
  exact quadratic_ideal K σ hσ I.1

theorem OMA.solution : type_of% @OMA.S_mo_402419_c2.main := by
  intro K _ _ _
  refine ⟨quadratic_class_inverse K, ?_, ?_⟩
  · intro L _ _ _ _ art equiv
    letI : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq fun x => by simp
    let r : (L ≃ₐ[ℚ] L) →* (K ≃ₐ[ℚ] K) := AlgEquiv.restrictNormalHom K
    let j : (L ≃ₐ[K] L) →* (L ≃ₐ[ℚ] L) := AlgEquiv.restrictScalarsHom ℚ
    have hr : ∀ (t : L ≃ₐ[ℚ] L) (x : K),
        t (algebraMap K L x) = algebraMap K L (r t x) := by
      intro t x
      exact (AlgEquiv.restrictNormal_commutes t K x).symm
    have hk : ∀ t, r t = 1 → ∃ s, j s = t := by
      intro t ht
      refine ⟨{ t.toRingEquiv with commutes' := ?_ }, rfl⟩
      intro x
      simpa [ht] using hr t x
    obtain ⟨σ, hσ, onlyσ⟩ := (Nat.card_eq_two_iff' (1 : K ≃ₐ[ℚ] K)).mp (quadratic_card K)
    constructor
    · intro ab c
      obtain ⟨t, ht⟩ := AlgEquiv.restrictNormalHom_surjective (E := L) (K₁ := K) σ
      have e : classAct σ c = c := by
        apply art.injective
        apply AlgEquiv.ext
        intro y
        obtain ⟨z, rfl⟩ := t.surjective y
        have comm := DFunLike.congr_fun (ab t (j (art c))) z
        exact (equiv t σ (by simpa [← ht] using hr t) c z).trans comm
      rw [quadratic_class_inverse K σ hσ] at e
      rw [pow_two]
      exact (congrArg (· * c) e.symm).trans (inv_mul_cancel c)
    · intro squares
      have central (s : L ≃ₐ[K] L) (t : L ≃ₐ[ℚ] L) : j s * t = t * j s := by
        obtain ⟨c, rfl⟩ := art.surjective s
        have hc : classAct (r t) c = c := by
          by_cases h : r t = 1
          · rw [h]
            obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective c
            rw [class_map_mk]
            congr 1
            apply Subtype.ext
            exact Ideal.map_id _
          · rw [quadratic_class_inverse K _ h]
            exact (eq_inv_of_mul_eq_one_left (by simpa [pow_two] using squares c)).symm
        apply AlgEquiv.ext
        intro y
        change art c (t y) = t (art c y)
        simpa only [hc] using equiv t (r t) (hr t) c y
      intro x y
      by_cases hx : r x = 1
      · obtain ⟨s, rfl⟩ := hk x hx
        exact central s y
      by_cases hy : r y = 1
      · obtain ⟨s, rfl⟩ := hk y hy
        exact (central s x).symm
      have hxy : r x = r y := (onlyσ _ hx).trans (onlyσ _ hy).symm
      obtain ⟨s, hs⟩ := hk (x⁻¹ * y) (by simp [hxy])
      have hy' : y = x * j s := by simp [hs, mul_assoc]
      rw [hy']
      calc
        x * (x * j s) = x * (j s * x) := by rw [central s x]
        _ = (x * j s) * x := (mul_assoc _ _ _).symm
  · intro trivial
    have h (c : ClassGroup (𝓞 K)) : c = 1 := trivial c
    let art : ClassGroup (𝓞 K) ≃* (K ≃ₐ[K] K) :=
      { toFun := fun _ => 1
        invFun := fun _ => 1
        left_inv := fun c => (h c).symm
        right_inv := fun f => Subsingleton.elim _ _
        map_mul' := by simp }
    exact ⟨art, fun _ _ _ _ _ => rfl⟩
