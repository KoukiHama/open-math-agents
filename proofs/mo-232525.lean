import OMAStatements.S_mo_232525

section
open MeasureTheory ProbabilityTheory

private lemma gaussian_pdf_mul_quad_exp {u t : ℝ} (hu : 0 ≤ u) (ht : 0 < t) (x : ℝ) :
    gaussianPDFReal 0 1 x * Real.exp (u * (x + t * (1 - x ^ 2))) =
      (√(2 * Real.pi))⁻¹ * Real.exp (u * t + u ^ 2 / (2 * (1 + 2 * u * t))) *
        Real.exp (-((1 + 2 * u * t) / 2) * (x - u / (1 + 2 * u * t)) ^ 2) := by
  have : 1 + 2 * u * t ≠ 0 := by positivity
  simp only [gaussianPDFReal_def, NNReal.coe_one, sub_zero, mul_one, mul_assoc, ← Real.exp_add]
  congr 2
  field_simp
  ring

private lemma gaussian_quad_integrable {u t : ℝ} (hu : 0 ≤ u) (ht : 0 < t) :
    Integrable (fun x : ℝ => Real.exp (u * (x + t * (1 - x ^ 2)))) (gaussianReal 0 1) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, integrable_withDensity_iff_integrable_smul'
    (measurable_gaussianPDF 0 1) (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  simp only [toReal_gaussianPDF, smul_eq_mul, gaussian_pdf_mul_quad_exp hu ht]
  have hb : 0 < (1 + 2 * u * t) / 2 := by positivity
  exact ((integrable_exp_neg_mul_sq hb).comp_sub_right (u / (1 + 2 * u * t))).const_mul _

private lemma gaussian_quad_integral_le {u t : ℝ} (hu : 0 ≤ u) (ht : 0 < t) :
    ∫ x : ℝ, Real.exp (u * (x + t * (1 - x ^ 2))) ∂gaussianReal 0 1 ≤
      Real.exp (u ^ 2 * (1 + 2 * t ^ 2) / 2) := by
  have h1ut : 0 < 1 + 2 * u * t := by positivity
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul, gaussian_pdf_mul_quad_exp hu ht]
  rw [integral_const_mul,
    integral_sub_right_eq_self (fun x => Real.exp (-((1 + 2 * u * t) / 2) * x ^ 2)),
    integral_gaussian, mul_right_comm _ (Real.exp _)]
  have hsqrt : (√(2 * Real.pi))⁻¹ * √(Real.pi / ((1 + 2 * u * t) / 2)) =
      Real.exp (-(Real.log (1 + 2 * u * t) / 2)) := by
    rw [Real.exp_neg, Real.exp_half, Real.exp_log h1ut, div_div_eq_mul_div, mul_comm Real.pi,
      Real.sqrt_div (by positivity)]
    field_simp
  rw [hsqrt, ← Real.exp_add, Real.exp_le_exp]
  have hlog : 2 * u * t - (2 * u * t) ^ 2 / 2 ≤ Real.log (1 + 2 * u * t) := by
    refine le_trans ?_ (Real.le_log_one_add_of_nonneg (by positivity))
    rw [le_div_iff₀ (by positivity)]
    nlinarith [pow_nonneg (show 0 ≤ 2 * u * t by positivity) 3]
  have hfrac : u ^ 2 / (2 * (1 + 2 * u * t)) ≤ u ^ 2 / 2 :=
    div_le_div_of_nonneg_left (sq_nonneg u) two_pos (by nlinarith)
  linarith

private lemma one_sided_quotient_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {n : ℕ} (hn : 1 ≤ n) (X : Fin n → Ω → ℝ)
    (hIndep : iIndepFun X P)
    (hLaw : ∀ i, HasLaw (X i) (gaussianReal 0 1) P)
    (α : Fin n → ℝ) (hα : ∀ i, 0 < α i)
    {t : ℝ} (ht : 0 < t) :
    P.real {ω | t ≤ (∑ i, α i * X i ω) / (∑ i, α i * (X i ω) ^ 2)} ≤
      Real.exp (-(t ^ 2 / (2 * (1 + 2 * t ^ 2))) *
        (∑ i, α i) ^ 2 / (∑ i, α i ^ 2)) := by
  let i0 : Fin n := ⟨0, hn⟩
  have hS2 : 0 < ∑ i, α i ^ 2 :=
    Finset.sum_pos (fun i _ => pow_pos (hα i) 2) ⟨i0, Finset.mem_univ _⟩
  let θ : ℝ := t * (∑ i, α i) / ((1 + 2 * t ^ 2) * ∑ i, α i ^ 2)
  have hθ : 0 ≤ θ := by
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => (hα i).le
    positivity
  let f : Fin n → ℝ → ℝ := fun i x => Real.exp (θ * α i * (x + t * (1 - x ^ 2)))
  have hθα i : 0 ≤ θ * α i := mul_nonneg hθ (hα i).le
  have hf i : Measurable (f i) := by fun_prop
  have hI i : ∫ ω, f i (X i ω) ∂P = ∫ x, f i x ∂gaussianReal 0 1 :=
    (hLaw i).integral_comp (hf i).aestronglyMeasurable
  have hprod_eq : ∫ ω, ∏ i, f i (X i ω) ∂P = ∏ i, ∫ ω, f i (X i ω) ∂P :=
    hIndep.integral_fun_prod_comp (fun i => (hLaw i).aemeasurable)
      (fun i => (hf i).aestronglyMeasurable)
  have hpos i : 0 < ∫ ω, f i (X i ω) ∂P := by
    rw [hI i]
    exact integral_exp_pos (gaussian_quad_integrable (hθα i) ht)
  have hprod_int : Integrable (fun ω => ∏ i, f i (X i ω)) P :=
    .of_integral_ne_zero (hprod_eq.trans_ne (Finset.prod_pos fun i _ => hpos i).ne')
  have hprod_le : ∫ ω, ∏ i, f i (X i ω) ∂P ≤
      Real.exp (θ ^ 2 * (1 + 2 * t ^ 2) / 2 * ∑ i, α i ^ 2) := by
    rw [hprod_eq, Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_le_prod (fun i _ => (hpos i).le) fun i _ => ?_
    rw [hI i]
    exact (gaussian_quad_integral_le (hθα i) ht).trans_eq (by ring_nf)
  have hAB : {ω | t ≤ (∑ i, α i * X i ω) / (∑ i, α i * (X i ω) ^ 2)} ⊆
      {ω | Real.exp (θ * t * ∑ i, α i) ≤ ∏ i, f i (X i ω)} ∪ X i0 ⁻¹' {0} := by
    intro ω hω
    refine or_iff_not_imp_right.mpr fun h0 => ?_
    have hden : 0 < ∑ i, α i * (X i ω) ^ 2 :=
      Finset.sum_pos' (fun i _ => mul_nonneg (hα i).le (sq_nonneg _))
        ⟨i0, Finset.mem_univ _, mul_pos (hα _) (sq_pos_of_ne_zero h0)⟩
    have hnum := (le_div_iff₀ hden).mp hω
    change Real.exp _ ≤ ∏ i, Real.exp _
    have hexp : ∑ i, θ * α i * (X i ω + t * (1 - (X i ω) ^ 2)) =
        θ * ((∑ i, α i * X i ω) + t * (∑ i, α i) - t * ∑ i, α i * (X i ω) ^ 2) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [← Real.exp_sum, Real.exp_le_exp, hexp, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) hθ
  have h0 : P (X i0 ⁻¹' {0}) = 0 := by
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    rw [← Measure.map_apply_of_aemeasurable (hLaw i0).aemeasurable (measurableSet_singleton _),
      (hLaw i0).map_eq, measure_singleton]
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all P fun ω => Finset.prod_nonneg fun i _ => (Real.exp_pos _).le)
    hprod_int (Real.exp (θ * t * ∑ i, α i))
  refine (measureReal_mono hAB).trans ((measureReal_union_le _ _).trans ?_)
  rw [measureReal_def _ (X i0 ⁻¹' _), h0, ENNReal.toReal_zero, add_zero]
  refine le_of_mul_le_mul_left (hmarkov.trans (hprod_le.trans_eq ?_))
    (Real.exp_pos (θ * t * ∑ i, α i))
  rw [← Real.exp_add]
  congr 1
  simp only [θ]
  field_simp
  ring

theorem OMA.solution : type_of% @OMA.S_mo_232525.main := by
  intro Ω _ P _ n hn X hIndep hLaw α hα t ht
  have hb1 := one_sided_quotient_bound hn X hIndep hLaw α hα ht
  have hb2 := one_sided_quotient_bound hn (fun i ω => -X i ω)
    (hIndep.comp (fun _ x => -x) fun _ => measurable_neg)
    (fun i => by simpa only [neg_zero, Pi.neg_def] using gaussianReal_neg (hLaw i)) α hα ht
  simp only [mul_neg, Finset.sum_neg_distrib, neg_sq, neg_div] at hb2
  simp only [le_abs, Set.ofPred_or]
  rw [two_mul (Real.exp _)]
  exact (measureReal_union_le _ _).trans (add_le_add hb1 hb2)

end
