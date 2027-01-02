import OMAStatements.S_mo_89446

namespace OMA.S_mo_89446

open Filter Topology Finset Complex
open scoped Real

/-- The curves: `γ_n(t) = (1/n) ∑_{k < n²} 2^{-k} e^{2π i 4^k t}`. -/
noncomputable def curve (n : ℕ) (t : ℝ) : ℂ :=
  ∑ k ∈ range (n ^ 2), circleMap 0 ((2 ^ k)⁻¹ / n) (2 * π * 4 ^ k * t)

/-- A `1/2`-Hölder bound, proved by telescoping `14π a / (n (1 + 2^k a))`. -/
theorem curve_incr (n : ℕ) (s a : ℝ) (ha : 0 ≤ a) :
    ‖curve n (s + a ^ 2) - curve n s‖ ≤ 14 * π / n * a := by
  let f : ℕ → ℝ := fun k => 14 * π / n * a / (1 + 2 ^ k * a)
  simp only [curve, ← sum_sub_distrib]
  refine (norm_sum_le_of_le (n := fun k => f k - f (k + 1)) _ fun k _ => ?_).trans
    ((sum_range_sub' f _).trans_le <| (sub_le_self _ <| by dsimp only [f]; positivity).trans <|
      div_le_self (by positivity) <| le_add_of_nonneg_right <| by positivity)
  have hr : (0 : ℝ) ≤ (2 ^ k)⁻¹ / n := by positivity
  have h1 := (lipschitzWith_circleMap 0 ((2 ^ k)⁻¹ / n)).norm_sub_le
    (2 * π * 4 ^ k * (s + a ^ 2)) (2 * π * 4 ^ k * s)
  have h2 := fun u => ((norm_circleMap_zero ((2 ^ k)⁻¹ / n) u).trans (abs_of_nonneg hr)).le
  rw [Real.coe_nnabs, abs_of_nonneg hr, show 2 * π * 4 ^ k * (s + a ^ 2) - 2 * π * 4 ^ k * s =
    2 * π * (2 ^ k * a) ^ 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]; ring,
    Real.norm_of_nonneg (by positivity)] at h1
  rw [show f k - f (k + 1) = (2 ^ k)⁻¹ / n * (2 * π) * (7 * (2 ^ k * a) ^ 2 /
    ((1 + 2 ^ k * a) * (1 + 2 * (2 ^ k * a)))) by simp only [f, pow_succ']; field_simp; ring]
  have hy : 0 ≤ 2 ^ k * a := by positivity
  generalize 2 ^ k * a = y at *
  rw [mul_div_assoc', le_div_iff₀ (by positivity)]
  rcases le_total y 1 with h | h
  · exact (mul_le_mul h1 (show (1 + y) * (1 + 2 * y) ≤ 7 by nlinarith) (by positivity)
      (by positivity)).trans_eq (by ring)
  · exact (mul_le_mul (norm_sub_le_of_le (h2 _) (h2 _)) (show (1 + y) * (1 + 2 * y) ≤ 7 * y ^ 2 by nlinarith) (by positivity)
      (by positivity)).trans (by nlinarith [mul_nonneg hr (sq_nonneg y), Real.pi_gt_three])

theorem pVar_tendsto : Tendsto (fun n => pVariation 2 (curve n)) atTop (𝓝 0) := by
  have h := ENNReal.tendsto_ofReal (tendsto_const_div_atTop_nhds_zero_nat (14 * π))
  rw [ENNReal.ofReal_zero] at h
  refine tendsto_nhds_bot_mono' h fun n => ?_
  simp only [pVariation, iSup_le_iff]
  intro m t hm h0 hl
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by positivity)]
  refine (sum_le_sum (g := fun i => (14 * π / n) ^ 2 * (t i.succ - t i.castSucc))
    fun i _ => ?_).trans_eq ?_
  · have hd := sub_nonneg.2 (hm i.castSucc_le_succ)
    have := curve_incr n (t i.castSucc) _ (Real.sqrt_nonneg (t i.succ - t i.castSucc))
    rw [Real.sq_sqrt hd, add_sub_cancel] at this
    refine (Real.rpow_two _).trans_le ((pow_le_pow_left₀ (norm_nonneg _) this 2).trans_eq ?_)
    rw [mul_pow, Real.sq_sqrt hd]
  · rw [← mul_sum, sum_sub_distrib, show ∑ i : Fin m, t i.succ - ∑ i : Fin m, t i.castSucc = 1 by
      linarith [Fin.sum_univ_succ t, Fin.sum_univ_castSucc t], mul_one]

theorem integral_cos_orth (j k : ℕ) :
    ∫ t in (0 : ℝ)..1, Real.cos (2 * π * 4 ^ k * t - 2 * π * 4 ^ j * t) =
      if j = k then 1 else 0 := by
  split_ifs with h
  · simp [h]
  simp_rw [← sub_mul, ← mul_sub]
  have := Real.sin_int_mul_pi (2 * (4 ^ k - 4 ^ j))
  push_cast at this
  rw [intervalIntegral.integral_comp_mul_left _ (mul_ne_zero Real.two_pi_pos.ne'
      (sub_ne_zero.2 fun e => h (pow_right_injective₀ four_pos (by norm_num) e).symm)),
    integral_cos, mul_one, mul_zero, Real.sin_zero, sub_zero, mul_right_comm, this, smul_zero]

theorem area_curve (n : ℕ) (hn : 1 ≤ n) : enclosedArea (curve n) = π := by
  have hint : ∀ t, (curve n t).re * deriv (fun s => (curve n s).im) t -
      (curve n t).im * deriv (fun s => (curve n s).re) t =
      ∑ j ∈ range (n ^ 2), ∑ k ∈ range (n ^ 2),
        (2 ^ j)⁻¹ / n * ((2 ^ k)⁻¹ / n) * (2 * π * 4 ^ k) *
          Real.cos (2 * π * 4 ^ k * t - 2 * π * 4 ^ j * t) := by
    intro t
    have hd := HasDerivAt.fun_sum (u := range (n ^ 2)) fun k _ =>
      (hasDerivAt_circleMap 0 ((2 ^ k)⁻¹ / n) _).scomp t (hasDerivAt_const_mul (2 * π * 4 ^ k))
    rw [show deriv (fun s => (curve n s).re) t = _ from
        (reCLM.hasFDerivAt.comp_hasDerivAt t hd).deriv,
      show deriv (fun s => (curve n s).im) t = _ from
        (imCLM.hasFDerivAt.comp_hasDerivAt t hd).deriv]
    simp only [curve, reCLM_apply, imCLM_apply, re_sum, im_sum, sum_mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    simp only [real_smul, re_ofReal_mul, im_ofReal_mul, mul_I_re, mul_I_im, circleMap_zero_re,
      circleMap_zero_im, Real.cos_sub]
    ring
  simp only [enclosedArea, hint]
  simp (disch := exact fun _ _ => Continuous.intervalIntegrable (by fun_prop) _ _) only
    [intervalIntegral.integral_finsetSum]
  simp only [intervalIntegral.integral_const_mul, integral_cos_orth, mul_ite, mul_one, mul_zero,
    sum_ite_eq, sum_ite_mem, inter_self]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  rw [sum_eq_card_nsmul (b := 2 * π / n ^ 2) fun j _ => ?_, card_range, nsmul_eq_mul]
  · push_cast
    field_simp
  · rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
    field_simp
    ring

end OMA.S_mo_89446

theorem OMA.solution : type_of% @OMA.S_mo_89446.main := by
  refine ⟨S_mo_89446.curve, fun n => ⟨⟨1, _, Nat.strictMono_cast.comp Fin.val_strictMono, by simp,
    by simp, fun i => ?_⟩, Finset.sum_congr rfl fun k _ => ?_⟩, S_mo_89446.pVar_tendsto, Real.pi,
    Real.pi_pos, (Filter.eventually_ge_atTop 1).mono fun n hn => (S_mo_89446.area_curve n hn).ge⟩
  · exact (ContDiff.sum fun _ _ => (contDiff_circleMap _ _).comp
      (contDiff_const.mul contDiff_id)).contDiffOn
  · simpa [mul_comm] using ((periodic_circleMap 0 _).nat_mul (4 ^ k) 0).symm
