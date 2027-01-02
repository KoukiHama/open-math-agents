import OMAStatements.S_mo_444674_c2

namespace OMA.P444674c2

open Matrix Complex OMA.S_mo_444674_c2

noncomputable def pt {n : ℕ} (ev y₀ : Fin n → ℂ) (t : ℂ) : Fin n → ℂ :=
  fun i => exp (t * ev i) * y₀ i

def TY {n : ℕ} (a : Fin n → ℤ) (y₀ : Fin n → ℂ) : Set (Fin n → ℂ) :=
  {y | (∀ i, y i ≠ 0) ∧ ∏ i, y i ^ a i = ∏ i, y₀ i ^ a i}

def PY {n : ℕ} (a : Fin n → ℤ) (y₀ : Fin n → ℂ) : Set (Fin n → ℂ) :=
  {y | (∏ i, y i ^ (a i).toNat) * (∏ i, y₀ i ^ (-a i).toNat) =
    (∏ i, y₀ i ^ (a i).toNat) * ∏ i, y i ^ (-a i).toNat}

theorem memT_iff {n : ℕ} (a : Fin n → ℤ) (s y₀ : Fin n → ℂ) (h₀ : ∀ i, y₀ i ≠ 0) :
    (fun i => exp (s i) * y₀ i) ∈ TY a y₀ ↔ exp (∑ i, (a i : ℂ) * s i) = 1 := by
  have hp : ∏ i, y₀ i ^ a i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (h₀ i)
  simp only [TY, Set.mem_ofPred_eq, mul_zpow, Finset.prod_mul_distrib, ← exp_int_mul, ← exp_sum,
    mul_eq_right₀ hp]
  exact and_iff_right fun i => mul_ne_zero (exp_ne_zero _) (h₀ i)

theorem orb_sub {n : ℕ} (ev y₀ : Fin n → ℂ) (a : Fin n → ℤ) (h₀ : ∀ i, y₀ i ≠ 0)
    (hrel : ∑ i, (a i : ℂ) * ev i = 0) : Set.range (pt ev y₀) ⊆ TY a y₀ := by
  rintro _ ⟨t, rfl⟩
  exact (memT_iff a _ y₀ h₀).mpr
    (by simp only [mul_left_comm _ t, ← Finset.mul_sum, hrel, mul_zero, exp_zero])

theorem T_iff_P {n : ℕ} (a : Fin n → ℤ) (y₀ y : Fin n → ℂ) (h₀ : ∀ i, y₀ i ≠ 0)
    (hy : ∀ i, y i ≠ 0) : y ∈ TY a y₀ ↔ y ∈ PY a y₀ := by
  have split : ∀ z : Fin n → ℂ, (∀ i, z i ≠ 0) →
      ∏ i, z i ^ a i = (∏ i, z i ^ (a i).toNat) / ∏ i, z i ^ (-a i).toNat := fun z hz => by
    rw [← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun i _ => by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (hz i), Int.toNat_sub_toNat_neg]
  have ne : ∀ z : Fin n → ℂ, (∀ i, z i ≠ 0) → ∏ i, z i ^ (-a i).toNat ≠ 0 := fun z hz =>
    Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hz i)
  simp only [TY, PY, Set.mem_ofPred_eq, split y hy, split y₀ h₀,
    div_eq_div_iff (ne y hy) (ne y₀ h₀), and_iff_right hy]

theorem P_to_T {n : ℕ} (ev y₀ : Fin n → ℂ) (a : Fin n → ℤ) (h₀ : ∀ i, y₀ i ≠ 0)
    (hrel : ∑ i, (a i : ℂ) * ev i = 0) (h : Set.range (pt ev y₀) = PY a y₀) :
    Set.range (pt ev y₀) = TY a y₀ :=
  (orb_sub ev y₀ a h₀ hrel).antisymm (h ▸ fun y hy => (T_iff_P a y₀ y h₀ hy.1).mp hy)

/-- An injective real family in the torus level set moving only coordinates `k` and `l`. -/
theorem uncountable_slice {n : ℕ} (a : Fin n → ℤ) (y₀ : Fin n → ℂ) (h₀ : ∀ i, y₀ i ≠ 0)
    (k l : Fin n) (hkl : k ≠ l) :
    ¬ {y | y ∈ TY a y₀ ∧ ∀ i, i ≠ k → i ≠ l → y i = y₀ i}.Countable := by
  obtain ⟨c, hc, hsupp, m, hm⟩ : ∃ c : Fin n → ℤ, ∑ i, a i * c i = 0 ∧
      (∀ i, i ≠ k → i ≠ l → c i = 0) ∧ ∃ m, c m ≠ 0 := by
    by_cases hl : a l = 0
    · exact ⟨Pi.single l 1, by simp [Pi.single_apply, hl], fun i _ hil => by simp [hil], l, by simp⟩
    · refine ⟨Pi.single k (a l) - Pi.single l (a k), ?_, fun i hik hil => by simp [hik, hil],
        k, by simp [hkl, hl]⟩
      change a ⬝ᵥ _ = 0
      simp [mul_comm]
  intro hcount
  let g : ℝ → Fin n → ℂ := fun σ i => exp ((σ * c i : ℝ)) * y₀ i
  have hinj : Function.Injective g := fun σ₁ σ₂ h => by
    have e := mul_right_cancel₀ (h₀ m) (congrFun h m)
    rw [← ofReal_exp, ← ofReal_exp, ofReal_inj, Real.exp_eq_exp] at e
    exact mul_right_cancel₀ (Int.cast_ne_zero.mpr hm) e
  refine Cardinal.not_countable_real ((hcount.preimage hinj).mono fun σ _ => ?_)
  refine ⟨(memT_iff a _ y₀ h₀).mpr ?_, fun i hik hil => by simp [g, hsupp i hik hil]⟩
  have h' : ∑ i, (a i : ℂ) * c i = 0 := by exact_mod_cast hc
  simp only [ofReal_mul, ofReal_intCast, mul_left_comm _ (σ : ℂ), ← Finset.mul_sum, h', mul_zero,
    exp_zero]

theorem orb_zero {n : ℕ} (ev y₀ : Fin n → ℂ) (hev : ev = 0) : Set.range (pt ev y₀) ⊆ {y₀} := by
  rintro _ ⟨t, rfl⟩
  exact funext fun i => by simp [pt, hev]

theorem three_ne {n : ℕ} (hn : 3 ≤ n) (ev y₀ : Fin n → ℂ) (a : Fin n → ℤ)
    (h₀ : ∀ i, y₀ i ≠ 0) : Set.range (pt ev y₀) ≠ TY a y₀ := by
  intro hEq
  obtain ⟨j, hC⟩ : ∃ j, {y | y ∈ Set.range (pt ev y₀) ∧ y j = y₀ j}.Countable := by
    by_cases h : ev = 0
    · exact ⟨⟨0, by omega⟩,
        (Set.countable_singleton y₀).mono fun y hy => orb_zero ev y₀ h hy.1⟩
    · obtain ⟨j, hj⟩ := Function.ne_iff.mp h
      refine ⟨j, (Set.countable_range fun m : ℤ =>
        pt ev y₀ (m * (2 * Real.pi * I) / ev j)).mono ?_⟩
      rintro _ ⟨⟨t, rfl⟩, h⟩
      obtain ⟨m, hm⟩ := exp_eq_one_iff.mp ((mul_eq_right₀ (h₀ j)).mp h)
      exact ⟨m, by simp only [← hm, mul_div_cancel_right₀ _ hj]⟩
  obtain ⟨k, hk, l, hl, hkl⟩ :=
    Finset.one_lt_card.mp (show 1 < (Finset.univ.erase j).card by simp; omega)
  refine uncountable_slice a y₀ h₀ k l hkl (hC.mono ?_)
  rintro y ⟨hyT, hy⟩
  exact ⟨hEq ▸ hyT, hy j (Finset.ne_of_mem_erase hk).symm (Finset.ne_of_mem_erase hl).symm⟩

theorem two_T_iff (ev y₀ : Fin 2 → ℂ) (a : Fin 2 → ℤ) (h₀ : ∀ i, y₀ i ≠ 0) (ha : a ≠ 0)
    (hrel : ∑ i, (a i : ℂ) * ev i = 0) :
    Set.range (pt ev y₀) = TY a y₀ ↔ ev ≠ 0 ∧ Int.gcd (a 0) (a 1) = 1 := by
  refine ⟨fun h => ⟨fun hev => uncountable_slice a y₀ h₀ 0 1 (by decide)
      ((Set.countable_singleton y₀).mono fun y hy => orb_zero ev y₀ hev (h ▸ hy.1)), ?_⟩,
    fun ⟨hev, hg⟩ => (orb_sub ev y₀ a h₀ hrel).antisymm fun y ⟨hy, hyT⟩ => ?_⟩
  · obtain ⟨k, hk⟩ := Function.ne_iff.mp ha
    let s : Fin 2 → ℂ := Pi.single k (2 * Real.pi * I / a k)
    have hs : ∑ i, (a i : ℂ) * s i = 2 * Real.pi * I :=
      (dotProduct_single _ _ _).trans (mul_div_cancel₀ _ (Int.cast_ne_zero.mpr hk))
    obtain ⟨t, ht⟩ : (fun i => exp (s i) * y₀ i) ∈ Set.range (pt ev y₀) := by
      rw [h, memT_iff a s y₀ h₀, hs, exp_two_pi_mul_I]
    choose m hm using fun i =>
      exp_eq_exp_iff_exists_int.mp (mul_right_cancel₀ (h₀ i) (congrFun ht i))
    refine Int.isCoprime_iff_gcd_eq_one.mp ⟨-m 0, -m 1, ?_⟩
    rw [Fin.sum_univ_two] at hs hrel
    apply Int.cast_injective (α := ℂ)
    apply mul_right_cancel₀ two_pi_I_ne_zero
    push_cast
    linear_combination (a 0 : ℂ) * hm 0 + (a 1 : ℂ) * hm 1 - t * hrel + hs
  · obtain ⟨S, rfl⟩ : ∃ S : Fin 2 → ℂ, y = fun i => exp (S i) * y₀ i :=
      ⟨fun i => log (y i / y₀ i), funext fun i => by simp [exp_log, hy i, h₀ i]⟩
    obtain ⟨m, hm⟩ := exp_eq_one_iff.mp ((memT_iff a S y₀ h₀).mp ⟨hy, hyT⟩)
    obtain ⟨g0, g1, hB⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hg
    replace hB : (g0 : ℂ) * a 0 + g1 * a 1 = 1 := by exact_mod_cast hB
    rw [Fin.sum_univ_two] at hm hrel
    set μ : ℂ := ev 1 * g0 - ev 0 * g1
    have e0 : ev 0 = -(a 1 : ℂ) * μ := by linear_combination -ev 0 * hB + g0 * hrel
    have e1 : ev 1 = (a 0 : ℂ) * μ := by linear_combination -ev 1 * hB + g1 * hrel
    have hμ : μ ≠ 0 := fun h0 => hev (funext fun i => by fin_cases i <;> simp [e0, e1, h0])
    obtain ⟨t, ht⟩ : ∃ t, t * μ = g0 * S 1 - g1 * S 0 := ⟨_, div_mul_cancel₀ _ hμ⟩
    refine ⟨t, funext fun i => congrArg (· * y₀ i) (exp_eq_exp_iff_exists_int.mpr ?_)⟩
    revert i
    exact Fin.forall_fin_two.mpr
      ⟨⟨-(g0 * m), by push_cast; linear_combination t * e0 - (a 1 : ℂ) * ht - g0 * hm + S 0 * hB⟩,
        -(g1 * m), by push_cast; linear_combination t * e1 + (a 0 : ℂ) * ht - g1 * hm + S 1 * hB⟩

theorem two_P_iff (ev y₀ : Fin 2 → ℂ) (a : Fin 2 → ℤ) (h₀ : ∀ i, y₀ i ≠ 0) (ha : a ≠ 0)
    (hrel : ∑ i, (a i : ℂ) * ev i = 0) :
    Set.range (pt ev y₀) = PY a y₀ ↔
      ev ≠ 0 ∧ Int.gcd (a 0) (a 1) = 1 ∧ 0 < a 0 * a 1 := by
  refine ⟨fun h => ?_, fun ⟨hev, hg, hs⟩ => ?_⟩
  · obtain ⟨hev, hg⟩ := (two_T_iff ev y₀ a h₀ ha hrel).mp (P_to_T ev y₀ a h₀ hrel h)
    refine ⟨hev, hg, not_le.mp fun hs => ?_⟩
    obtain ⟨y, hy, i, hi⟩ : ∃ y ∈ PY a y₀, ∃ i, y i = 0 := by
      by_cases h0 : a 0 = 0
      · exact ⟨![0, y₀ 1], by simp [PY, h0], 0, rfl⟩
      by_cases h1 : a 1 = 0
      · exact ⟨![y₀ 0, 0], by simp [PY, h1], 1, rfl⟩
      refine ⟨0, ?_, 0, rfl⟩
      rcases mul_neg_iff.mp (hs.lt_of_ne (mul_ne_zero h0 h1)) with ⟨p, q⟩ | ⟨p, q⟩ <;>
        simp [PY, zero_pow_eq, p.le, q.le, p.not_ge, q.not_ge]
    obtain ⟨t, rfl⟩ := h ▸ hy
    exact mul_ne_zero (exp_ne_zero _) (h₀ i) hi
  · rw [(two_T_iff ev y₀ a h₀ ha hrel).mpr ⟨hev, hg⟩]
    ext y
    refine ⟨fun hy => (T_iff_P a y₀ y h₀ hy.1).mp hy,
      fun hy => (T_iff_P a y₀ y h₀ fun i hi => ?_).mpr hy⟩
    have := congrArg (· = 0) hy
    rcases mul_pos_iff.mp hs with ⟨p, q⟩ | ⟨p, q⟩ <;> fin_cases i <;>
      simp_all [p.le, q.le, p.not_ge, q.not_ge]

theorem transfer {n : ℕ} (V : Matrix (Fin n) (Fin n) ℂ) (hV : IsUnit V) (ev x₀ : Fin n → ℂ) :
    orbit (V * diagonal ev * V⁻¹) x₀ = (V⁻¹ *ᵥ ·) ⁻¹' Set.range (pt ev (V⁻¹ *ᵥ x₀)) :=
  Set.ext fun x => exists_congr fun t => by
    dsimp only
    rw [← (mulVec_injective_iff_isUnit.mpr (isUnit_nonsing_inv_iff.mpr hV)).eq_iff,
      ← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul, Matrix.exp_conj _ _ hV,
      Matrix.exp_diagonal, mulVec_mulVec, mul_assoc V,
      nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det V).mp hV), ← mulVec_mulVec]
    exact Eq.congr_left (funext fun i => by simp [pt, mulVec_diagonal, Pi.exp_def, ← exp_eq_exp_ℂ])

end OMA.P444674c2

open OMA.P444674c2 in
theorem OMA.solution : type_of% @OMA.S_mo_444674_c2.main := by
  refine ⟨fun n hn V ev a x₀ hV h₀ ha hrel => ?_, fun V ev a x₀ hV h₀ ha hrel => ?_⟩
  all_goals
    rw [transfer V hV ev x₀]
    have hinj := Set.preimage_injective.mpr
      (Matrix.mulVec_surjective_iff_isUnit.mpr (Matrix.isUnit_nonsing_inv_iff.mpr hV))
  · exact ⟨fun h => three_ne hn ev _ a h₀ (hinj h),
      fun h => three_ne hn ev _ a h₀ (P_to_T ev _ a h₀ hrel (hinj h))⟩
  · exact ⟨hinj.eq_iff.trans (two_T_iff ev _ a h₀ ha hrel),
      hinj.eq_iff.trans (two_P_iff ev _ a h₀ ha hrel)⟩
