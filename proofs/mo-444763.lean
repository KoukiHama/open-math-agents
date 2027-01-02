import OMAStatements.S_mo_444763

/-!
Proof for MathOverflow 444763.

Use the branch `W z = exp(-i π/4) (4 z + i)^(1/2)` of `√(1 - 4 i z)`. It is holomorphic on the
open right half-plane, continuous up to the imaginary axis away from `z = -i/4`, agrees with the
principal root on `[0, ∞)`, and equals `√(1 - 4y)` at `z = -i y` (`0 ≤ y ≤ 1/4`) and
`-i √(4y - 1)` at `z = -i y` (`y ≥ 1/4`). From `-z / W = (i/4)(1/W - W)` and `Im W ≤ 0` we get
`|g z| ≤ exp(Im z + Im W / 4) ≤ exp(Im z)` for `g z = exp(-i z - z / W z)`. In the fourth
quadrant also `Im W ≤ 1 - √(Re z)`, so `g` is integrable on `(0, ∞)`.
Cauchy's theorem on the rectangle `[1/R, R] × [-R, 0]` and `R → ∞` (dominated convergence on the
left edge) give `∫_0^∞ g = -i ∫_{-∞}^0 g(i y) dy`. On `y ≤ -1/4` the integrand is real, and on
`[-1/4, 0]` it is the right-hand integrand after `y ↦ -y`, so taking real parts gives the identity.
-/

namespace OMA.P_mo_444763

open OMA.S_mo_444763 Complex MeasureTheory Set Filter Topology

/-- A branch of `√(1 - 4 i z)` that is continuous on the closed right half-plane. -/
noncomputable def W (z : ℂ) : ℂ := cexp (-(↑Real.pi / 4 * I)) * (4 * z + I) ^ (1 / 2 : ℂ)

/-- The holomorphic extension of the left integrand. -/
noncomputable def g (z : ℂ) : ℂ := cexp (-(I * z) - z / W z)

lemma half_cpow_sq (u : ℂ) : (u ^ (1 / 2 : ℂ)) ^ 2 = u := by
  rw [one_div]; exact cpow_ofNat_inv_pow u 2

lemma W_sq (z : ℂ) : W z ^ 2 = 1 - 4 * I * z := by
  unfold W
  rw [mul_pow, half_cpow_sq, ← Complex.exp_nat_mul,
    show ((2 : ℕ) : ℂ) * (-(↑Real.pi / 4 * I)) = -(↑Real.pi / 2 * I) by push_cast; ring,
    Complex.exp_neg, exp_pi_div_two_mul_I, inv_I]
  linear_combination (-1 : ℂ) * I_sq

lemma W_re_im {z : ℂ} (hz : 0 ≤ z.re) : 0 ≤ (W z).re ∧ (W z).im ≤ 0 := by
  by_cases hu : 4 * z + I = 0
  · simp [W, hu]
  have harg := abs_le.1 (abs_arg_le_pi_div_two_iff.2 (show 0 ≤ (4 * z + I).re by simp; linarith))
  unfold W
  rw [cpow_def_of_ne_zero hu, ← Complex.exp_add, exp_re, exp_im,
    show (-(↑Real.pi / 4 * I) + log (4 * z + I) * (1 / 2)).im = (4 * z + I).arg / 2 - Real.pi / 4 by
      simp [log_im]; ring]
  refine ⟨mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩),
    mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (Real.sin_nonpos_of_nonpos_of_neg_pi_le ?_ ?_)⟩ <;> linarith [Real.pi_pos]

lemma sqrt_unique {w s u : ℂ} (hw : w ^ 2 = u) (hs : s ^ 2 = u) (hwr : 0 ≤ w.re)
    (hsr : 0 ≤ s.re) (hu : 0 < u.re) : w = s := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hw.trans hs.symm) with h | h
  · exact h
  · have h2 : s.re = 0 := by rw [h, neg_re] at hwr; linarith
    rw [← hs, sq, mul_re, h2] at hu
    nlinarith [mul_self_nonneg s.im]

lemma W_ofReal {k : ℝ} (hk : 0 ≤ k) : W k = (1 - 4 * I * k) ^ (1 / 2 : ℂ) :=
  sqrt_unique (W_sq k) (half_cpow_sq _) (W_re_im (by simpa using hk)).1
    (by rw [one_div, cpow_inv_two_re]; positivity) (by simp)

lemma g_ofReal {k : ℝ} (hk : 0 ≤ k) : g k = lhsIntegrand k := by
  unfold g lhsIntegrand; rw [W_ofReal hk]

lemma W_negI {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ 1 / 4) :
    W (↑(-y) * I) = (Real.sqrt (1 - 4 * y) : ℂ) := by
  rcases eq_or_lt_of_le hy with h | h
  · subst h
    simp [W]
  · refine sqrt_unique (W_sq _) ?_ (W_re_im (by simp)).1 (by simp [Real.sqrt_nonneg])
      (by simp; linarith)
    rw [← ofReal_pow, Real.sq_sqrt (by linarith)]
    push_cast
    linear_combination (-4 * (y : ℂ)) * I_sq

lemma g_negI {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ 1 / 4) : g (↑(-y) * I) = rhsIntegrand y := by
  unfold g rhsIntegrand
  rw [W_negI hy0 hy]
  congr 1
  push_cast
  linear_combination (y : ℂ) * I_sq

lemma g_posI {y : ℝ} (hy : y ≤ -1 / 4) :
    g (↑y * I) = ((Real.exp (y + y / Real.sqrt (-4 * y - 1)) : ℝ) : ℂ) := by
  set s := Real.sqrt (-4 * y - 1)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = -4 * y - 1 := Real.sq_sqrt (by linarith)
  have e2 : ((s : ℂ)) ^ 2 = -4 * y - 1 := by exact_mod_cast hs2
  have hWv : W (↑y * I) = -I * s := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show W (↑y * I) ^ 2 = (-I * s) ^ 2 by
      linear_combination W_sq (↑y * I) + (-I ^ 2) * e2 + I_sq) with h | h
    · exact h
    · have him := (W_re_im (z := ↑y * I) (by simp)).2
      rw [h] at him
      simp at him
      simp [h, le_antisymm him hs0]
  unfold g
  rw [hWv, show (y : ℂ) * I = I * y from mul_comm _ _, neg_mul, div_neg,
    mul_div_mul_left _ _ I_ne_zero]
  push_cast
  congr 1
  linear_combination (-(y : ℂ)) * I_sq

lemma g_bound {z : ℂ} (hz : 0 ≤ z.re) : ‖g z‖ ≤ Real.exp (z.im + (W z).im / 4) := by
  have hwi := (W_re_im hz).2
  have hzw : z = I / 4 * (W z ^ 2 - 1) := by
    rw [W_sq]; linear_combination z * I_sq
  set w := W z with hw
  have key : z / w = I / 4 * (w - w⁻¹) := by
    by_cases h0 : w = 0
    · rw [h0] at hzw ⊢; simp
    · rw [hzw]; field_simp
  unfold g
  rw [← hw, Complex.norm_exp, key]
  apply Real.exp_le_exp.2
  have hre : (-(I * z) - I / 4 * (w - w⁻¹)).re = z.im + (w.im - w⁻¹.im) / 4 := by
    simp [mul_re]; ring
  rw [hre, inv_im]
  have : -w.im / normSq w ≥ 0 := div_nonneg (by linarith) (normSq_nonneg w)
  linarith

lemma W_im_le {z : ℂ} (hz : 0 ≤ z.re) (hzi : z.im ≤ 0) : (W z).im ≤ 1 - Real.sqrt z.re := by
  have e1 := congrArg Complex.re (W_sq z)
  have e2 := congrArg Complex.im (W_sq z)
  simp [sq, mul_re, mul_im] at e1 e2
  have hb := (W_re_im hz).2
  have : Real.sqrt z.re ≤ 1 - (W z).im :=
    Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith [sq_nonneg ((W z).re + (W z).im)]⟩
  linarith

lemma g_diff {z : ℂ} (hu : 4 * z + I ∈ slitPlane) : DifferentiableAt ℂ g z := by
  have hW : DifferentiableAt ℂ W z :=
    (differentiableAt_const _).mul
      (((differentiableAt_const (4 : ℂ)).mul differentiableAt_id).add_const I |>.cpow_const hu)
  have hW0 : W z ≠ 0 := by
    refine mul_ne_zero (Complex.exp_ne_zero _) ?_
    rw [Ne, cpow_eq_zero_iff]
    exact fun h => slitPlane_ne_zero hu h.1
  exact ((differentiableAt_id.const_mul I).neg.sub (differentiableAt_id.div hW hW0)).cexp

lemma g_measurable : Measurable g := by
  unfold g W; fun_prop

lemma g_norm_le_exp {z : ℂ} (hz : 0 ≤ z.re) : ‖g z‖ ≤ Real.exp z.im :=
  (g_bound hz).trans (Real.exp_le_exp.2 (by linarith [(W_re_im hz).2]))

lemma g_real_integrable : IntegrableOn (fun k : ℝ => g k) (Ioi 0) := by
  refine ((integrableOn_rpow_mul_exp_neg_mul_rpow (s := 0) (p := 1 / 2) (b := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num)).const_mul (Real.exp (1 / 4))).mono'
    (g_measurable.comp measurable_ofReal).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun k (hk : 0 < k) => ?_))
  have hw := W_im_le (z := k) (by simpa using hk.le) (by simp)
  rw [ofReal_re] at hw
  rw [Real.rpow_zero, one_mul, ← Real.exp_add, ← Real.sqrt_eq_rpow]
  exact (g_bound (by simpa using hk.le)).trans (Real.exp_le_exp.2 (by simp; linarith))

lemma g_imag_integrable : IntegrableOn (fun y : ℝ => g (↑y * I)) (Iic 0) :=
  (integrableOn_exp_Iic 0).mono'
    (g_measurable.comp (measurable_ofReal.mul_const I)).aestronglyMeasurable
    (ae_of_all _ fun y => by simpa using g_norm_le_exp (z := ↑y * I) (by simp))

end OMA.P_mo_444763

open OMA.P_mo_444763 OMA.S_mo_444763 Complex MeasureTheory Set Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_444763.main := by
  have hint_l : IntegrableOn lhsIntegrand (Ioi 0) :=
    g_real_integrable.congr_fun (fun k hk => g_ofReal (le_of_lt hk)) measurableSet_Ioi
  have hint_r : IntervalIntegrable rhsIntegrand volume 0 (1 / 4) := by
    refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun
      (by unfold rhsIntegrand; fun_prop : Measurable rhsIntegrand).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_uIoc).2 (ae_of_all _ fun k hk => ?_))
    rw [uIoc_of_le (by norm_num)] at hk
    simp [rhsIntegrand, Complex.norm_exp, div_ofReal_re, hk.1.le]
  refine ⟨hint_l, hint_r, ?_⟩
  set L := ∫ k in Ioi (0 : ℝ), g k
  set V := ∫ y in Iic (0 : ℝ), g (↑y * I)
  have hrect : ∀ R : ℝ, 0 < R → (∫ x in R⁻¹..R, g ↑x) =
      (∫ x in R⁻¹..R, g (↑x + ↑(-R) * I)) + I * (∫ y in (-R)..0, g (↑R + ↑y * I)) -
        I * (∫ y in (-R)..0, g (↑R⁻¹ + ↑y * I)) := by
    intro R hR
    have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g ⟨R⁻¹, -R⟩ ⟨R, 0⟩
      (fun p hp => (g_diff (mem_slitPlane_iff.2 (Or.inl (by
        have : 0 < p.re := (lt_min (inv_pos.2 hR) hR).trans_le hp.1.1
        simp; linarith)))).differentiableWithinAt)
    dsimp only at h
    simp only [ofReal_zero, zero_mul, add_zero, smul_eq_mul] at h
    linear_combination -h
  have hA : Tendsto (fun R : ℝ => ∫ x in R⁻¹..R, g ↑x) atTop (𝓝 L) := by
    have hc : AECover (volume.restrict (Ioi (0 : ℝ))) atTop (fun R : ℝ => Ioi R⁻¹ ∩ Iic R) :=
      (aecover_Ioi_of_Ioi tendsto_inv_atTop_zero).inter (aecover_Iic tendsto_id)
    refine (hc.integral_tendsto_of_countably_generated g_real_integrable).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with R hR
    rw [Measure.restrict_restrict (measurableSet_Ioi.inter measurableSet_Iic),
      intervalIntegral.integral_of_le ((inv_le_one_of_one_le₀ hR).trans hR),
      inter_eq_left.2 (inter_subset_left.trans (Ioi_subset_Ioi (by positivity))), Ioi_inter_Iic]
  have hB : Tendsto (fun R : ℝ => ∫ x in R⁻¹..R, g (↑x + ↑(-R) * I)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)
    filter_upwards [eventually_ge_atTop 1] with R hR
    have h1R : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR
    have h0R : 0 < R⁻¹ := by positivity
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := Real.exp (-R))
      (fun x hx => ?_)).trans ?_
    · rw [uIoc_of_le (by linarith)] at hx
      simpa using g_norm_le_exp (z := ↑x + ↑(-R) * I) (by simp; linarith [hx.1])
    · rw [abs_of_nonneg (by linarith), pow_one, mul_comm]
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  have hRt : Tendsto (fun R : ℝ => ∫ y in (-R)..0, g (↑R + ↑y * I)) atTop (𝓝 0) := by
    have hC : Tendsto (fun R : ℝ => Real.exp ((1 - Real.sqrt R) / 4)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp ((tendsto_atBot_add_const_left _ 1
        (tendsto_neg_atTop_atBot.comp Real.tendsto_sqrt_atTop)).atBot_div_const four_pos)
    refine squeeze_zero_norm' ?_ hC
    filter_upwards [eventually_ge_atTop 0] with R hR
    set C := Real.exp ((1 - Real.sqrt R) / 4)
    calc ‖∫ y in (-R)..0, g (↑R + ↑y * I)‖ ≤ ∫ y in (-R)..0, Real.exp y * C := by
          refine intervalIntegral.norm_integral_le_of_norm_le (by linarith)
            (ae_of_all _ fun y hy => ?_)
            ((Real.continuous_exp.mul continuous_const).intervalIntegrable _ _)
          have hb := g_bound (z := ↑R + ↑y * I) (by simpa using hR)
          have hw := W_im_le (z := ↑R + ↑y * I) (by simpa using hR) (by simpa using hy.2)
          simp at hb hw
          refine hb.trans ?_
          rw [← Real.exp_add]
          exact Real.exp_le_exp.2 (by linarith)
      _ ≤ C := by
          rw [intervalIntegral.integral_mul_const, integral_exp, Real.exp_zero]
          exact mul_le_of_le_one_left (Real.exp_pos _).le (by linarith [Real.exp_pos (-R)])
  have hVt : Tendsto (fun R : ℝ => ∫ y in (-R)..0, g (↑R⁻¹ + ↑y * I)) atTop (𝓝 V) := by
    have key : Tendsto (fun R : ℝ => ∫ y in Iic (0 : ℝ), (Ioi (-R)).indicator
        (fun y : ℝ => g (↑R⁻¹ + ↑y * I)) y) atTop (𝓝 V) := by
      refine tendsto_integral_filter_of_dominated_convergence Real.exp
        (Eventually.of_forall fun R => ((g_measurable.comp
          (measurable_const.add (measurable_ofReal.mul_const I))).indicator
            measurableSet_Ioi).aestronglyMeasurable) ?_ (integrableOn_exp_Iic 0) ?_
      · filter_upwards [eventually_gt_atTop 0] with R hR
        refine ae_of_all _ fun y => (norm_indicator_le_norm_self _ _).trans ?_
        simpa using g_norm_le_exp (z := ↑R⁻¹ + ↑y * I) (by simp [-ofReal_inv, hR.le])
      · have h : ∀ᵐ y : ℝ, y ≠ -1 / 4 := by simp [ae_iff, measure_singleton]
        filter_upwards [ae_restrict_of_ae h] with y hy4
        have hslit : 4 * (↑y * I) + I ∈ slitPlane := by
          refine mem_slitPlane_iff.2 (Or.inr ?_)
          simp
          intro h
          apply hy4
          linarith
        have hlim : Tendsto (fun R : ℝ => (↑R⁻¹ + ↑y * I : ℂ)) atTop (𝓝 (↑y * I)) := by
          simpa [-ofReal_inv] using
            ((continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero).add_const (↑y * I)
        refine ((g_diff hslit).continuousAt.tendsto.comp hlim).congr' ?_
        filter_upwards [eventually_gt_atTop (-y)] with R hR
        exact (indicator_of_mem (show y ∈ Ioi (-R) by simp; linarith)
          (fun y : ℝ => g (↑R⁻¹ + ↑y * I))).symm
    refine key.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with R hR
    rw [setIntegral_indicator measurableSet_Ioi, inter_comm, Ioi_inter_Iic,
      intervalIntegral.integral_of_le (by linarith)]
  have hLV : L = -(I * V) := by
    have := tendsto_nhds_unique (hA.congr' ((eventually_gt_atTop 0).mono hrect))
      ((hB.add (hRt.const_mul I)).sub (hVt.const_mul I))
    rw [this]; ring
  have hsplit : V = (∫ y in Iic (-1 / 4 : ℝ), g (↑y * I)) + ∫ y in (-1 / 4 : ℝ)..0, g (↑y * I) := by
    rw [← intervalIntegral.integral_Iic_sub_Iic
      (g_imag_integrable.mono_set (Iic_subset_Iic.2 (by norm_num))) g_imag_integrable]
    ring
  have hreal : (∫ y in Iic (-1 / 4 : ℝ), g (↑y * I)).im = 0 := by
    rw [setIntegral_congr_fun measurableSet_Iic fun _ => g_posI, integral_complex_ofReal, ofReal_im]
  have hseg : (∫ y in (-1 / 4 : ℝ)..0, g (↑y * I)) = ∫ k in (0 : ℝ)..(1 / 4), rhsIntegrand k := by
    have h := intervalIntegral.integral_comp_neg (a := 0) (b := 1 / 4) (fun y : ℝ => g (↑y * I))
    rw [neg_zero, ← neg_div] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le (by norm_num)] at hy
    exact g_negI hy.1 hy.2
  rw [show (∫ k in Ioi (0 : ℝ), lhsIntegrand k) = L from
    setIntegral_congr_fun measurableSet_Ioi fun k (hk : 0 < k) => (g_ofReal hk.le).symm, hLV, ← hseg]
  simp [hsplit, hreal]
