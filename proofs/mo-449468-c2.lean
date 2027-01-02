import OMAStatements.S_mo_449468_c2

open MeasureTheory Filter Set Topology Metric OMA.S_mo_449468_c2

noncomputable section
namespace EnergyShell

variable {n : ℕ} [NeZero n]

private abbrev S (n : ℕ) := sphere (0 : V n) 1
private abbrev σ (n : ℕ) := (volume : Measure (V n)).toSphere

private lemma polar {g : V n → ℝ} (hg : Integrable g) :
    (∫ p, g p) = ∫ r in Ioi (0 : ℝ), r ^ (n - 1) *
        ∫ w : S n, g (r • (w : V n)) ∂σ n := by
  let μ : Measure (V n) := volume
  let T := homeomorphUnitSphereProd (V n)
  let G := fun z : S n × Ioi (0 : ℝ) => g (T.symm z).val
  have hp := μ.measurePreserving_homeomorphUnitSphereProd
  have hi : Integrable G ((σ n).prod (Measure.volumeIoiPow (Module.finrank ℝ (V n) - 1))) := by
    apply (hp.integrable_comp_emb (Homeomorph.measurableEmbedding _)).mp
    simpa only [G, T, μ, Function.comp_def, Homeomorph.symm_apply_apply] using
      (integrableOn_iff_comap_subtypeVal (measurableSet_singleton (0 : V n)).compl).mp hg.integrableOn
  have he : (∫ p, g p) = ∫ z, G z ∂(σ n).prod
      (Measure.volumeIoiPow (Module.finrank ℝ (V n) - 1)) := by
    refine Eq.trans ?_ (hp.integral_comp (Homeomorph.measurableEmbedding _) G)
    simp only [G, T, Homeomorph.symm_apply_apply]
    rw [integral_subtype_comap (measurableSet_singleton _).compl g, restrict_compl_singleton]
  rw [he, integral_prod_symm G hi]
  have hd : Module.finrank ℝ (V n) = n := by simp [V]
  simp only [hd, Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul]
  · change (∫ r : Ioi (0 : ℝ), Real.toNNReal (r.val ^ (n - 1)) •
        (∫ w : S n, g (r.val • (w : V n)) ∂σ n) ∂(volume.comap Subtype.val)) = _
    rw [integral_subtype_comap measurableSet_Ioi (fun r : ℝ => Real.toNNReal (r ^ (n - 1)) •
      ∫ w : S n, g (r • (w : V n)) ∂σ n)]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hr.out.le _), smul_eq_mul]
  · fun_prop

private lemma radialLimit (g : ℝ → ℝ) (hg : Continuous g) {E : ℝ} (hE : 0 < E) :
    Tendsto (fun δ : ℝ => (1 / δ) * ∫ r in √(2*E)..√(2*(E+δ)), g r)
      (𝓝[>] 0) (𝓝 (g (√(2*E)) / √(2*E))) := by
  have hi := (hg.integral_hasStrictDerivAt (√(2*E)) (√(2*E))).hasDerivAt
  have hr := ((hasDerivAt_id' E).const_mul (2:ℝ)).sqrt (by dsimp; positivity)
  rw [mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)] at hr
  simpa [Function.comp_def, smul_eq_mul, div_eq_mul_inv] using
    (hi.comp E hr).tendsto_slope_zero_right

omit [NeZero n] in
private lemma grad (p : V n) : gradient kin p = p := by
  suffices HasGradientAt kin p p from this.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  convert! ((hasStrictFDerivAt_norm_sq p).hasFDerivAt.const_smul ((2:ℝ)⁻¹)) using 1
  · ext x
    simp [kin, div_eq_mul_inv, mul_comm]
  · ext x
    simp [two_smul]
    ring

private def ann (n : ℕ) (a b : ℝ) := {p : V n | ‖p‖ ∈ Icc a b}

omit [NeZero n] in
private lemma compactAnn (a b : ℝ) : IsCompact (ann n a b) := by
  apply (isCompact_closedBall (0 : V n) b).of_isClosed_subset
  · exact isClosed_Icc.preimage continuous_norm
  · exact fun p hp => mem_closedBall_zero_iff.mpr hp.2

private lemma annIntegral {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {f : V n → ℝ} (hf : Continuous f) :
    (∫ p in ann n a b, f p) =
      ∫ r in a..b, r ^ (n-1) * ∫ w : S n, f (r • (w : V n)) ∂σ n := by
  have hc : IsCompact (ann n a b) := compactAnn a b
  rw [← integral_indicator hc.measurableSet,
    polar ((hf.continuousOn.integrableOn_compact hc).integrable_indicator hc.measurableSet),
    intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  have hsub : Icc a b ⊆ Ioi (0:ℝ) := fun r hr => ha.trans_le hr.1
  conv_rhs => rw [← inter_eq_self_of_subset_right hsub, ← setIntegral_indicator measurableSet_Icc]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hw (w : S n) : r • (w : V n) ∈ ann n a b ↔ r ∈ Icc a b := by
    simp [ann, norm_smul, Real.norm_eq_abs, abs_of_pos hr.out]
  by_cases h : r ∈ Icc a b
  · simp only [indicator_of_mem h, indicator_of_mem ((hw _).mpr h)]
  · simp only [indicator_of_notMem h, indicator_of_notMem (mt (hw _).mp h), integral_zero, mul_zero]

private def avg (f : V n × V n → ℝ) (r : ℝ) (q : V n) :=
  ∫ w : S n, f (q, r • (w : V n)) ∂σ n

omit [NeZero n] in
private lemma contAvg {f : V n × V n → ℝ} (hf : Continuous f) :
    Continuous (Function.uncurry (avg f)) := by
  have h := continuous_parametric_integral_of_continuous (μ := σ n)
    (f := fun z : ℝ × V n => fun w : S n => f (z.2, z.1 • (w : V n)))
    (by unfold Function.uncurry; fun_prop) isCompact_univ
  simp only [setIntegral_univ] at h
  exact h

private lemma shellIntegral {K : Set (V n)} (hK : IsCompact K) {E δ : ℝ}
    (hE : 0 < E) (hδ : 0 < δ) {f : V n × V n → ℝ} (hf : Continuous f) :
    (∫ z in shell K E δ, f z) =
      ∫ r in √(2*E)..√(2*(E+δ)), r ^ (n-1) * ∫ q in K, avg f r q := by
  let a := √(2*E)
  let b := √(2*(E+δ))
  have ha : 0 < a := by unfold a; positivity
  have hab : a ≤ b := Real.sqrt_le_sqrt (by linarith)
  have hs : shell K E δ = K ×ˢ ann n a b := by
    ext z
    change (_ ∧ E ≤ ‖z.2‖ ^ 2 / 2 ∧ ‖z.2‖ ^ 2 / 2 ≤ E + δ) ↔
      (_ ∧ a ≤ ‖z.2‖ ∧ ‖z.2‖ ≤ b)
    unfold a b
    rw [Real.sqrt_le_left (norm_nonneg _), Real.le_sqrt (norm_nonneg _) (by positivity)]
    exact and_congr_right fun _ => and_congr (by constructor <;> intro <;> linarith)
      (by constructor <;> intro <;> linarith)
  have hi : Integrable f ((volume.restrict K).prod (volume.restrict (ann n a b))) := by
    rw [Measure.prod_restrict]
    exact hf.continuousOn.integrableOn_compact (hK.prod (compactAnn a b))
  rw [hs, Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod f hi]
  let F := fun (r : ℝ) (q : V n) => r ^ (n-1) * avg f r q
  have hF : Continuous (Function.uncurry F) :=
    (continuous_fst.pow _).mul (contAvg hf)
  have hI : Integrable (Function.uncurry F)
      ((volume.restrict (Icc a b)).prod (volume.restrict K)) := by
    rw [Measure.prod_restrict]
    exact hF.continuousOn.integrableOn_compact (isCompact_Icc.prod hK)
  calc
    _ = ∫ q in K, ∫ r in Icc a b, F r q := by
      apply setIntegral_congr_fun hK.measurableSet
      intro q _
      dsimp only
      rw [annIntegral ha hab (f := fun p => f (q,p)) (by fun_prop),
        intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]
      rfl
    _ = ∫ r in Icc a b, ∫ q in K, F r q := (integral_integral_swap hI).symm
    _ = _ := by
      rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
      simp only [F, integral_const_mul]

private lemma shellLimit {K : Set (V n)} (hK : IsCompact K) {E : ℝ} (hE : 0 < E)
    {f : V n × V n → ℝ} (hf : Continuous f) :
    Tendsto (fun δ : ℝ => (1 / δ) * ∫ z in shell K E δ, f z)
      (𝓝[>] 0) (𝓝 (surf K E f / √(2*E))) := by
  let g := fun r : ℝ => r ^ (n-1) * ∫ q in K, avg f r q
  have hg : Continuous g := (continuous_id.pow _).mul
    (continuous_parametric_integral_of_continuous (μ := volume) (contAvg hf) hK)
  refine (radialLimit g hg hE).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  simp only [shellIntegral hK hE (mem_Ioi.mp hδ) hf, g]

private lemma surfPos {K : Set (V n)} (hK : IsCompact K) (hk : 0 < volume K)
    {E : ℝ} (hE : 0 < E) : 0 < surf K E (fun _ => 1) := by
  have h1 : 0 < volume.real K := ENNReal.toReal_pos hk.ne' hK.measure_ne_top
  have h2 : 0 < (σ n).real univ := by
    let : NeZero (σ n) := ⟨Measure.toSphere_ne_zero volume⟩
    exact measureReal_univ_pos
  simp only [surf, integral_const, measureReal_restrict_apply_univ, smul_eq_mul, mul_one]
  exact mul_pos (pow_pos (by positivity) _) (mul_pos h1 h2)

end EnergyShell

open EnergyShell

theorem OMA.solution : type_of% @OMA.S_mo_449468_c2.main := by
  intro n hn K hK E hE
  let : NeZero n := ⟨by omega⟩
  constructor
  · intro p hp
    rw [grad, ← hp, kin, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0),
      Real.sqrt_sq (norm_nonneg _)]
  intro f hf
  have hl := shellLimit hK hE hf
  refine ⟨hl, fun hk => ?_⟩
  have hs := surfPos hK hk hE
  refine ⟨hs, ?_⟩
  have hr : 0 < √(2*E) := by positivity
  have hc := shellLimit hK hE (continuous_const (y := (1 : ℝ)))
  have ht := hl.div hc (div_pos hs hr).ne'
  rw [div_div_div_cancel_right₀ hr.ne'] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hd : 0 < δ := hδ
  simp only [setIntegral_const, smul_eq_mul, mul_one, Measure.real]
  exact mul_div_mul_left _ _ (one_div_ne_zero hd.ne')

end
