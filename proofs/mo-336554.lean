import OMAStatements.S_mo_336554

namespace OMA.X_mo_336554

open OMA.S_mo_336554 Filter MeasureTheory Set Real Asymptotics
open scoped Topology

theorem inv_log_int {x : ℝ} (hx : 1 < x) :
    IntervalIntegrable (fun t : ℝ => (log t)⁻¹) volume 2 x :=
  (differentiableOn_inv_log.continuousOn.mono fun _ ht =>
    (lt_min one_lt_two hx).trans_le ht.1).intervalIntegrable

theorem li_derivative {x : ℝ} (hx : 1 < x) : HasDerivAt li (log x)⁻¹ x :=
  (intervalIntegral.integral_hasDerivAt_right (inv_log_int hx)
    measurable_log.inv.stronglyMeasurable.stronglyMeasurableAtFilter
    (differentiableOn_inv_log.continuousOn.continuousAt (Ioi_mem_nhds hx))).const_add _

theorem li_continuous : ContinuousOn li (Ioi 1) := fun _ hx =>
  (li_derivative hx).continuousAt.continuousWithinAt

theorem li_increasing : StrictMonoOn li (Ioi 1) :=
  strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioi _) li_continuous
    (fun _ hx => (li_derivative (interior_subset hx)).hasDerivWithinAt)
    fun _ hx => inv_pos.2 (log_pos (interior_subset (s := Ioi (1 : ℝ)) hx))

theorem g_tendsto : Tendsto (fun t : ℝ => t / log t) atTop atTop :=
  ((tendsto_exp_div_pow_atTop 1).comp tendsto_log_atTop).congr' <| by
    filter_upwards [eventually_gt_atTop 0] with t ht
    simp [exp_log ht]

theorem li_equiv : li ~[atTop] fun x => x / log x := by
  have hlo : (fun x : ℝ => x / log x ^ 2) =o[atTop] fun x => x / log x := by
    simpa only [mul_one, sq, Pi.inv_apply, ← div_eq_mul_inv, div_div] using
      (isBigO_refl (fun x : ℝ => x / log x) atTop).mul_isLittleO
        ((isLittleO_one_iff ℝ).2 tendsto_log_atTop.inv_tendsto_atTop)
  refine (((isLittleO_const_id_atTop (li 2 - 2 / log 2)).comp_tendsto g_tendsto).add
    (Chebyshev.integral_one_div_log_sq_isBigO.trans_isLittleO hlo)).congr' ?_ .rfl
  filter_upwards [eventually_gt_atTop 2] with x hx
  have hi := inv_log_int (one_lt_two.trans hx)
  have hj := Chebyshev.intervalIntegrable_one_div_log_sq one_lt_two (one_lt_two.trans hx)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => t / log t)
    (fun t ht => by
      have h1 : 1 < t := (lt_min one_lt_two (one_lt_two.trans hx)).trans_le ht.1
      exact ((hasDerivAt_id' t).div (hasDerivAt_log (zero_lt_one.trans h1).ne')
        (log_pos h1).ne').congr_deriv (by field_simp)) (hi.sub hj)
  rw [intervalIntegral.integral_sub hi hj] at h
  simp only [Function.comp_apply, Pi.sub_apply, li, intervalIntegral.integral_same]
  linarith

theorem li_surj (b : ℝ) : ∃ a ∈ Ioi (1 : ℝ), li a = b := by
  have h1 (u : ℝ) : 1 < 1 + exp u := lt_add_of_pos_right _ (exp_pos u)
  have hd (u : ℝ) := ((li_derivative (h1 u)).comp u
    ((hasDerivAt_exp u).const_add 1)).sub (hasDerivAt_id' u)
  have hm := monotone_of_hasDerivAt_nonneg hd fun u => by
    rw [Pi.zero_apply, sub_nonneg, inv_mul_eq_div, one_le_div (log_pos (h1 u))]
    linarith [log_le_sub_one_of_pos (zero_lt_one.trans (h1 u))]
  obtain ⟨u, hu⟩ : ∃ u, li (1 + exp u) = b := by
    refine Continuous.surjective (li_continuous.comp_continuous (by fun_prop) h1)
      ((li_equiv.symm.tendsto_atTop g_tendsto).comp
        (tendsto_atTop_add_const_left _ _ tendsto_exp_atTop))
      (tendsto_atBot_mono' _ ?_ (tendsto_atBot_add_const_left _ (li 2) tendsto_id)) b
    filter_upwards [eventually_le_atBot 0] with u hu
    have := hm hu
    norm_num at this ⊢
    linarith
  exact ⟨_, h1 u, hu⟩

theorem ali_inverse (x : ℝ) : ali x ∈ Ioi (1 : ℝ) ∧ li (ali x) = x :=
  Function.invFunOn_pos (li_surj x)

theorem ali_mono : Monotone ali := fun x y h =>
  (li_increasing.le_iff_le (ali_inverse x).1 (ali_inverse y).1).1
    (by rwa [(ali_inverse x).2, (ali_inverse y).2])

theorem ali_continuous : Continuous ali :=
  continuous_subtype_val.comp <| Monotone.continuous_of_surjective
    (f := fun x => (⟨ali x, (ali_inverse x).1⟩ : Ioi (1 : ℝ))) (fun _ _ h => ali_mono h)
    fun t => ⟨li t, Subtype.ext (li_increasing.injOn.leftInvOn_invFunOn t.2)⟩

theorem ali_tendsto : Tendsto ali atTop atTop :=
  ali_mono.tendsto_atTop_atTop fun b => ⟨li (max 2 b), (le_max_right 2 b).trans_eq
    (li_increasing.injOn.leftInvOn_invFunOn (one_lt_two.trans_le (le_max_left 2 b))).symm⟩

theorem ali_equiv : ali ~[atTop] fun t => t * log t := by
  have e1 : (fun t => t) ~[atTop] fun t => ali t / log (ali t) :=
    (li_equiv.comp_tendsto ali_tendsto).congr_left (.of_forall fun t => (ali_inverse t).2)
  have e3 : (fun y => log (y / log y)) ~[atTop] log :=
    (IsEquivalent.refl.sub_isLittleO
      (isLittleO_log_id_atTop.comp_tendsto tendsto_log_atTop)).congr_left (by
        filter_upwards [eventually_gt_atTop 1] with y hy using
          (log_div (zero_lt_one.trans hy).ne' (log_pos hy).ne').symm)
  refine (e1.mul ((e1.log (g_tendsto.comp ali_tendsto)).trans
    (e3.comp_tendsto ali_tendsto))).symm.congr_left ?_
  filter_upwards [ali_tendsto.eventually_gt_atTop 1] with t ht
  exact div_mul_cancel₀ _ (log_pos ht).ne'

theorem integrand_cont : ContinuousOn integrand (Ioi (0 : ℝ)) :=
  ali_continuous.continuousOn.div (continuousOn_pow 3) fun _ ht => pow_ne_zero 3 ht.ne'

theorem integrand_integrable : IntegrableOn integrand (Ioi 1) := by
  have h : integrand =O[atTop] fun x : ℝ => x ^ (-(3 / 2) : ℝ) := by
    refine ((ali_equiv.isBigO.trans ((isBigO_refl (fun x : ℝ => x) _).mul
      (isLittleO_log_rpow_atTop (one_half_pos (α := ℝ))).isBigO)).mul
      (isBigO_refl (fun x : ℝ => (x ^ 3)⁻¹) _)).congr' .rfl ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [show (-(3 / 2) : ℝ) = 1 + 1 / 2 - (3 : ℕ) by norm_num, rpow_sub hx, rpow_add hx,
      rpow_one, rpow_natCast, ← div_eq_mul_inv]
  exact (((integrand_cont.mono (Ici_subset_Ioi.2 one_pos)).locallyIntegrableOn
    measurableSet_Ici).integrableOn_of_isBigO_atTop h ⟨_, Ioi_mem_atTop 1,
      integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos⟩).mono_set Ioi_subset_Ici_self

end OMA.X_mo_336554

open OMA.S_mo_336554 OMA.X_mo_336554 Filter MeasureTheory Set Real Asymptotics in
open scoped Topology in
theorem OMA.solution : type_of% @OMA.S_mo_336554.main := by
  refine ⟨integrand_integrable, ?_⟩
  refine HasDerivAt.lhopital_zero_atTop (f' := fun x => -integrand x)
    (g' := fun x => (1 - log x) / x ^ 2) ?_ ?_ ?_ ?_
    isLittleO_log_id_atTop.tendsto_div_nhds_zero ?_
  · filter_upwards [eventually_gt_atTop 1] with x hx
    have h0 : 0 < x := zero_lt_one.trans hx
    exact (intervalIntegral.integral_hasDerivAt_right
      (integrand_cont.mono fun _ ht => (lt_min one_pos h0).trans_le ht.1).intervalIntegrable
      (integrand_cont.stronglyMeasurableAtFilter isOpen_Ioi x h0)
      (integrand_cont.continuousAt (Ioi_mem_nhds h0))).const_sub _
  · filter_upwards [eventually_gt_atTop 0] with x hx
    exact ((hasDerivAt_log hx.ne').div (hasDerivAt_id' x) hx.ne').congr_deriv (by field_simp)
  · filter_upwards [tendsto_log_atTop.eventually_gt_atTop 1, eventually_gt_atTop 0] with x hx h0
    exact div_ne_zero (by linarith) (pow_ne_zero 2 h0.ne')
  · simpa only [sub_self, id] using
      (intervalIntegral_tendsto_integral_Ioi 1 integrand_integrable tendsto_id).const_sub
        (∫ x in Ioi 1, integrand x)
  · have h := ((isEquivalent_iff_tendsto_one (by
      filter_upwards [eventually_gt_atTop 1] with x hx using
        mul_ne_zero (zero_lt_one.trans hx).ne' (log_pos hx).ne')).1 ali_equiv).div
      (tendsto_log_atTop.inv_tendsto_atTop.const_sub 1) (by norm_num : (1 : ℝ) - 0 ≠ 0)
    rw [sub_zero, div_one] at h
    refine h.congr' ?_
    filter_upwards [tendsto_log_atTop.eventually_gt_atTop 1, eventually_gt_atTop 0] with x hx h0
    have : 1 - log x ≠ 0 := by linarith
    have : log x - 1 ≠ 0 := by linarith
    simp only [integrand, Pi.div_apply, Pi.inv_apply]
    field_simp
    ring
