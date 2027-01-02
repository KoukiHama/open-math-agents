import OMAReductions.R_mo_252839_R1

section

open MeasureTheory Metric Set OMA.S_mo_252839
open scoped ENNReal NNReal

private noncomputable def kernel (K : Set ℝ) (x y : ℝ) : ℝ :=
  (32 / infDist y K) * max 0 (1 - 32 * |x - y| / infDist y K)

private theorem kernel_nonneg (K : Set ℝ) (x y : ℝ) : 0 ≤ kernel K x y :=
  mul_nonneg (div_nonneg (by norm_num) infDist_nonneg) (le_max_left _ _)

private theorem kernel_measurable (K : Set ℝ) :
    Measurable (fun p : ℝ × ℝ => kernel K p.1 p.2) := by
  unfold kernel
  fun_prop

private theorem support_comparison {K : Set ℝ} {x y : ℝ} (h : kernel K x y ≠ 0) :
    32 * dist x y < infDist y K ∧ 31 * dist x y < infDist x K := by
  have hy : 0 < infDist y K := infDist_nonneg.lt_of_ne' fun hz => h (by simp [kernel, hz])
  have hc : 32 * dist x y < infDist y K := by
    by_contra! hn
    rw [Real.dist_eq, ← one_le_div hy, ← sub_nonpos] at hn
    exact h (by rw [kernel, max_eq_left hn, mul_zero])
  have := infDist_le_infDist_add_dist (s := K) (x := y) (y := x)
  exact ⟨hc, by linarith [dist_comm x y]⟩

private theorem kernel_le_at {K : Set ℝ} {x y : ℝ} (h : kernel K x y ≠ 0) :
    kernel K x y ≤ 33 / infDist x K := by
  obtain ⟨_, _⟩ := support_comparison h
  have := dist_nonneg (x := x) (y := y)
  have hy : 0 < infDist y K := by linarith
  refine (mul_le_of_le_one_right (by positivity)
    (max_le zero_le_one (sub_le_self _ (by positivity)))).trans
    ((div_le_div_iff₀ hy (by linarith)).2 ?_)
  linarith [infDist_le_infDist_add_dist (s := K) (x := x) (y := y)]

private noncomputable def weight (ν : Measure ℝ) (K : Set ℝ) (x : ℝ) : ℝ≥0 :=
  (∫ y, kernel K x y ∂ν).toNNReal

private theorem ballBound_integrable (ν : Measure ℝ) [IsLocallyFiniteMeasure ν]
    (z r B : ℝ) : Integrable ((closedBall z r).indicator (fun _ => B)) ν :=
  (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator measurableSet_closedBall

private theorem kernel_integrable (ν : Measure ℝ) [IsLocallyFiniteMeasure ν]
    (K : Set ℝ) (x : ℝ) : Integrable (kernel K x) ν := by
  refine (ballBound_integrable ν x (infDist x K) (33 / infDist x K)).mono'
    ((kernel_measurable K).comp measurable_prodMk_left).aestronglyMeasurable
    (.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (kernel_nonneg K x y)]
  by_cases h : kernel K x y = 0
  · rw [h]
    exact indicator_nonneg (fun _ _ => div_nonneg (by norm_num) infDist_nonneg) _
  · have := (support_comparison h).2
    have := dist_nonneg (x := x) (y := y)
    rw [indicator_of_mem (mem_closedBall'.2 (by linarith))]
    exact kernel_le_at h

private theorem lintegral_norm {K : Set ℝ} {y : ℝ} (hd : 0 < infDist y K) :
    ∫⁻ x, ENNReal.ofReal (kernel K x y) = 1 := by
  have ht : ∫ t in Ioi (0:ℝ), max 0 (1 - t) = 1/2 := by
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := Ioc 0 1) measurableSet_Ioi
        Ioc_subset_Ioi_self
        fun t ht => max_eq_left (sub_nonpos.2 (le_of_not_ge fun h => ht.2 ⟨ht.1, h⟩)),
      ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_congr (g := fun t => 1 - t) fun t ht => max_eq_right
        (sub_nonneg.2 (by rw [uIcc_of_le zero_le_one] at ht; exact ht.2)),
      intervalIntegral.integral_comp_sub_left (fun t => t)]
    norm_num
  have hc : 0 < 32 / infDist y K := by positivity
  have h1 : ∫ x, kernel K x y = 1 := calc
    _ = ∫ x, 32 / infDist y K * max 0 (1 - |32 / infDist y K * (x - y)|) := by
      simp only [kernel, abs_mul, abs_of_pos hc, mul_div_right_comm]
    _ = 1 := by
      rw [integral_const_mul,
        integral_sub_right_eq_self fun x => max 0 (1 - |32 / infDist y K * x|),
        Measure.integral_comp_mul_left fun x => max 0 (1 - |x|),
        integral_comp_abs (f := fun t => max 0 (1 - t)), ht, abs_of_pos (inv_pos.2 hc),
        smul_eq_mul]
      field_simp
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_of_integral_eq_one h1)
    (.of_forall fun x => kernel_nonneg K x y), h1, ENNReal.ofReal_one]

private theorem kernel_mass (ν : Measure ℝ) [IsLocallyFiniteMeasure ν] (K s : Set ℝ) :
    weightedVolume (weight ν K) s = ∫⁻ y, (∫⁻ z in s, ENNReal.ofReal (kernel K z y)) ∂ν := by
  rw [weightedVolume, withDensity_apply' _ s]
  exact (lintegral_congr fun z => ofReal_integral_eq_lintegral_ofReal (kernel_integrable ν K z)
    (.of_forall (kernel_nonneg K z))).trans
    (lintegral_lintegral_swap (kernel_measurable K).ennreal_ofReal.aemeasurable)

private theorem near (ν : Measure ℝ) [IsLocallyFiniteMeasure ν] {K : Set ℝ}
    (hK : IsClosed K) (hne : K.Nonempty) (hnull : ν K = 0)
    (x r : ℝ) (hr : 0 < r) (hd : infDist x K ≤ 8 * r) :
    ν (closedBall x (r / 2)) ≤ weightedVolume (weight ν K) (closedBall x r) ∧
      weightedVolume (weight ν K) (closedBall x (2 * r)) ≤ ν (closedBall x (3 * r)) := by
  simp only [kernel_mass]
  constructor
  · rw [← lintegral_indicator_one measurableSet_closedBall]
    refine lintegral_mono_ae ((measure_eq_zero_iff_ae_notMem.1 hnull).mono fun y hyK =>
      indicator_apply_le' (fun hy => ?_) fun _ => zero_le)
    refine ((setLIntegral_eq_of_support_subset fun z hz => ?_).trans
      (lintegral_norm ((hK.notMem_iff_infDist_pos hne).1 hyK))).ge
    have h : kernel K z y ≠ 0 := fun h => hz (by simp [h])
    refine mem_closedBall.2 ?_
    linarith [(support_comparison h).1, dist_triangle z y x, mem_closedBall.1 hy,
      infDist_le_infDist_add_dist (s := K) (x := y) (y := x)]
  · rw [← lintegral_indicator_one measurableSet_closedBall]
    refine lintegral_mono fun y => ?_
    by_cases hy : y ∈ closedBall x (3 * r)
    · rw [indicator_of_mem hy]
      refine (setLIntegral_le_lintegral _ _).trans ?_
      obtain h | h := (infDist_nonneg (x := y) (s := K)).eq_or_lt
      · simp [kernel, ← h]
      · exact (lintegral_norm h).le
    · refine (setLIntegral_eq_zero measurableSet_closedBall fun z hz => ?_).trans_le zero_le
      refine ENNReal.ofReal_of_nonpos (not_lt.1 fun h => hy (mem_closedBall.2 ?_))
      linarith [(support_comparison h.ne').2, dist_triangle y z x, dist_comm y z,
        mem_closedBall.1 hz, infDist_le_infDist_add_dist (s := K) (x := z) (y := x)]

private theorem far (ν : Measure ℝ) [IsLocallyFiniteMeasure ν] (K : Set ℝ) (D : ℝ≥0)
    (hD : ∀ z r : ℝ, 0 < r → ν (closedBall z (2 * r)) ≤ (D : ℝ≥0∞) * ν (closedBall z r))
    (x r : ℝ) (hr : 0 < r) (hd : 8 * r < infDist x K) :
    ∃ m : ℝ≥0, (∀ z ∈ closedBall x r, m ≤ weight ν K z) ∧
      ∀ z ∈ closedBall x (2 * r), weight ν K z ≤ (6 * (D + 1)^7) * m := by
  set d := infDist x K
  have hd0 : 0 < d := by linarith
  have hc : (0:ℝ) < D + 1 := by positivity
  have hM (z s : ℝ) (hs : 0 < s) :
      ν.real (closedBall z (2 * s)) ≤ (D + 1) * ν.real (closedBall z s) := by
    have := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.coe_ne_top measure_closedBall_lt_top.ne) (hD z s hs)
    rw [ENNReal.toReal_mul] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      ENNReal.toReal_nonneg)
  refine ⟨(8 / d * ν.real (closedBall x (d / 2)) / (D + 1)^7).toNNReal,
    fun z hz => Real.toNNReal_mono ?_, fun z hz => Real.toNNReal_le_iff_le_coe.2 ?_⟩
  · have hzx := mem_closedBall'.1 hz
    have h7 := le_geom (u := fun n => ν.real (closedBall z (2^n * (d / 128)))) hc.le 7
      fun k _ => by
        rw [pow_succ', mul_assoc]
        exact hM z _ (by positivity)
    rw [show (2:ℝ)^7 * (d / 128) = d by ring, pow_zero, one_mul] at h7
    have hsub : ν.real (closedBall x (d / 2)) ≤ ν.real (closedBall z d) :=
      measureReal_mono (closedBall_subset_closedBall' (by linarith)) measure_closedBall_lt_top.ne
    have h8 : 8 / d * ν.real (closedBall z (d / 128)) ≤ ∫ y, kernel K z y ∂ν := by
      rw [mul_comm, ← smul_eq_mul, ← integral_indicator_const _ measurableSet_closedBall]
      refine integral_mono (ballBound_integrable ν _ _ _) (kernel_integrable ν K z) fun y =>
        indicator_apply_le' (fun hy => ?_) fun _ => kernel_nonneg _ _ _
      have h1 : d ≤ infDist y K + dist x y := infDist_le_infDist_add_dist
      have h2 : infDist y K ≤ d + dist y x := infDist_le_infDist_add_dist
      rw [dist_comm y x] at h2
      have h3 := dist_triangle x z y
      have hzy := mem_closedBall'.1 hy
      have hyp : 0 < infDist y K := by linarith
      rw [kernel, show 8 / d = 16 / d * (1 / 2) by ring]
      refine mul_le_mul ((div_le_div_iff₀ hd0 hyp).2 (by linarith))
        (le_max_of_le_right ?_) (by norm_num) (by positivity)
      rw [le_sub_comm, div_le_iff₀ hyp, ← Real.dist_eq]
      linarith
    rw [div_le_iff₀ (pow_pos hc 7)]
    linarith [mul_le_mul_of_nonneg_left (hsub.trans h7) (show 0 ≤ 8 / d by positivity),
      mul_le_mul_of_nonneg_right h8 (pow_pos hc 7).le]
  · have hzx := mem_closedBall'.1 hz
    have h1 : d ≤ infDist z K + dist x z := infDist_le_infDist_add_dist
    have h2 : infDist z K ≤ d + dist z x := infDist_le_infDist_add_dist
    have hzp : 0 < infDist z K := by linarith
    have hu : ∫ y, kernel K z y ∂ν ≤ 44 / d * ν.real (closedBall x (d / 2)) := by
      rw [mul_comm, ← smul_eq_mul, ← integral_indicator_const _ measurableSet_closedBall]
      refine integral_mono (kernel_integrable ν K z) (ballBound_integrable ν _ _ _) fun y => ?_
      by_cases h : kernel K z y = 0
      · rw [h]
        exact indicator_nonneg (fun _ _ => by positivity) _
      · have := (support_comparison h).2
        have hy : y ∈ closedBall x (d / 2) :=
          mem_closedBall'.2 (by linarith [dist_triangle x z y, dist_comm x z])
        rw [indicator_of_mem hy]
        exact (kernel_le_at h).trans ((div_le_div_iff₀ hzp hd0).2 (by linarith))
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (by positivity)]
    push_cast
    rw [mul_assoc, mul_div_cancel₀ _ (pow_pos hc 7).ne']
    refine hu.trans ?_
    ring_nf
    gcongr
    norm_num

theorem OMA.solution : OMA.R_mo_252839_R1.H3 := by
  intro ν K D hK hne _ hnull hD
  exact ⟨_, near ν hK.isClosed hne hnull, far ν K D hD⟩

end
