import OMAStatements.S_mo_504412

/-! Proof sketch. Put `w(x) = exp(-(β/2)‖x‖²)`, so that `Δu - β x·∇u = w⁻¹ div(w ∇u)` and the
equation reads `div(w ∇u) = α w u`. Test it against `ψ² u` for a compactly supported cutoff
`ψ(x) = χ(εx)`: the divergence of `ψ² w u ∇u` integrates to zero, and completing the square gives
`α ∫ ψ² w u² ≤ ∫ w u² |∇ψ|² ≤ n (εC)² ∫ u²`.
Dominated convergence as `ε → 0` gives `α ∫ w u² ≤ 0`, so `u = 0`. -/

open MeasureTheory InnerProductSpace Filter Topology in
theorem OMA.Sol504412.main' (n : ℕ) (α β : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (hu : ContDiff ℝ 2 u) (hL2 : MemLp u 2)
    (hpde : ∀ x, -(Laplacian.laplacian u x) + α * u x + β * fderiv ℝ u x x = 0) :
    u = 0 := by
  set b := EuclideanSpace.basisFun (Fin n) ℝ
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := default
  obtain ⟨C, hC⟩ := ((χ.contDiff (n := 1)).continuous_fderiv
    one_ne_zero).bounded_above_of_compact_support (χ.hasCompactSupport.fderiv ℝ)
  let w : EuclideanSpace ℝ (Fin n) → ℝ := fun x => Real.exp (-(β / 2) * ‖x‖ ^ 2)
  have hw : ContDiff ℝ 1 w := (contDiff_const.mul (contDiff_norm_sq ℝ)).exp
  have hw0 : ∀ x, 0 < w x := fun x => Real.exp_pos _
  have hw1 : ∀ x, w x ≤ 1 := fun x =>
    Real.exp_le_one_iff.2 (by nlinarith [mul_nonneg hβ.le (sq_nonneg ‖x‖)])
  have hu1 : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right le_rfl
  have hu2 := hL2.integrable_sq
  have huc := hu.continuous
  have hwc := hw.continuous
  have hstep : ∀ ε : ℝ, 0 < ε → α * ∫ x, χ (ε • x) * χ (ε • x) * w x * u x ^ 2
      ≤ n * (ε * C) ^ 2 * ∫ x, u x ^ 2 := by
    intro ε hε
    have hψ : ContDiff ℝ 1 fun y => χ (ε • y) := χ.contDiff.comp (contDiff_const_smul _)
    have hψc : HasCompactSupport fun y => χ (ε • y) := χ.hasCompactSupport.comp_smul hε.ne'
    let F i x := χ (ε • x) * χ (ε • x) * w x * u x * fderiv ℝ u x (b i)
    have hF : ∀ i, ContDiff ℝ 1 (F i) := fun i =>
      (((hψ.mul hψ).mul hw).mul (hu.of_le one_le_two)).mul (hu1.clm_apply contDiff_const)
    have hFc : ∀ i, HasCompactSupport (F i) := fun i => hψc.mul_right.mul_right.mul_right.mul_right
    have hI : ∀ i, Integrable fun x => fderiv ℝ (F i) x (b i) := fun i =>
      (((hF i).continuous_fderiv one_ne_zero).clm_apply
        continuous_const).integrable_of_hasCompactSupport ((hFc i).fderiv_apply ℝ _)
    have h0 : ∀ i, ∫ x, fderiv ℝ (F i) x (b i) = 0 := fun i => by
      simpa using integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := 1)
        (g := F i) (v := b i) (by simp) (by simpa using hI i)
        (by simpa using (hF i).continuous.integrable_of_hasCompactSupport (hFc i))
        (fun _ _ => differentiableAt_const _) fun x _ => (hF i).differentiable one_ne_zero x
    have hS : Integrable fun x => ∑ i, fderiv ℝ (F i) x (b i) :=
      integrable_finsetSum _ fun i _ => hI i
    have hL := (((hψ.continuous.mul hψ.continuous).mul hwc).mul
      (huc.pow 2)).integrable_of_hasCompactSupport (μ := volume) hψc.mul_right.mul_right.mul_right
    calc α * ∫ x, χ (ε • x) * χ (ε • x) * w x * u x ^ 2
        ≤ ∫ x, ((∑ i, fderiv ℝ (F i) x (b i)) + n * (ε * C) ^ 2 * u x ^ 2) := by
          rw [← integral_const_mul]
          refine integral_mono (hL.const_mul α) (hS.add (hu2.const_mul _)) fun x => ?_
          have hlap : Laplacian.laplacian u x = ∑ i, fderiv ℝ (fderiv ℝ u) x (b i) (b i) := by
            simp [laplacian_eq_iteratedFDeriv_orthonormalBasis u b, iteratedFDeriv_two_apply]
          have hdir : ∑ i, ⟪b i, x⟫_ℝ * fderiv ℝ u x (b i) = fderiv ℝ u x x := by
            simp_rw [← smul_eq_mul, ← map_smul, ← map_sum, b.sum_repr']
          have hn : n * (ε * C) ^ 2 * u x ^ 2 = ∑ i : Fin n, (ε * C) ^ 2 * u x ^ 2 := by
            simp [mul_assoc]
          dsimp only
          rw [hn, ← Finset.sum_add_distrib]
          calc α * (χ (ε • x) * χ (ε • x) * w x * u x ^ 2)
              = ∑ i, χ (ε • x) * χ (ε • x) * w x * u x * (fderiv ℝ (fderiv ℝ u) x (b i) (b i)
                  - β * (⟪b i, x⟫_ℝ * fderiv ℝ u x (b i))) := by
                rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← hlap, hdir]
                linear_combination χ (ε • x) * χ (ε • x) * w x * u x * hpde x
            _ ≤ _ := Finset.sum_le_sum fun i _ => by
              have hψd := (hψ.differentiable one_ne_zero x).hasFDerivAt
              have hwd : HasFDerivAt w (w x • -(β / 2) • 2 • innerSL ℝ x) x :=
                ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (-(β / 2))).exp
              have h : HasFDerivAt (F i) _ x := (((hψd.mul hψd).mul hwd).mul
                (hu.differentiable two_ne_zero x).hasFDerivAt).mul
                ((hu1.differentiable one_ne_zero x).hasFDerivAt.clm_apply
                  (hasFDerivAt_const (b i) x))
              have hd : (fderiv ℝ (fun y => χ (ε • y)) x (b i)) ^ 2 ≤ (ε * C) ^ 2 := by
                have h := (fderiv ℝ χ (ε • x)).le_opNorm (b i)
                rw [b.orthonormal.1 i, mul_one] at h
                rw [sq_le_sq, fderiv_comp_smul, smul_apply, smul_eq_mul, abs_mul, abs_mul]
                exact mul_le_mul_of_nonneg_left ((h.trans (hC _)).trans (le_abs_self C))
                  (abs_nonneg _)
              rw [h.fderiv]
              simp [real_inner_comm x]
              nlinarith [mul_nonneg (hw0 x).le (sq_nonneg (χ (ε • x) * fderiv ℝ u x (b i)
                  + u x * fderiv ℝ (fun y => χ (ε • y)) x (b i))),
                mul_le_mul_of_nonneg_left (mul_le_mul (hw1 x) hd (sq_nonneg _) zero_le_one)
                  (sq_nonneg (u x))]
      _ = n * (ε * C) ^ 2 * ∫ x, u x ^ 2 := by
          rw [integral_add hS (hu2.const_mul _), integral_finsetSum _ fun i _ => hI i,
            integral_const_mul]
          simp [h0]
  have h0 : ∀ x, 0 ≤ w x * u x ^ 2 := fun x => mul_nonneg (hw0 x).le (sq_nonneg _)
  have hwu : Integrable fun x => w x * u x ^ 2 :=
    hu2.mono' (hwc.mul (huc.pow 2)).aestronglyMeasurable <| .of_forall fun x => by
      rw [Real.norm_of_nonneg (h0 x)]
      exact mul_le_of_le_one_left (sq_nonneg _) (hw1 x)
  have hlim : Tendsto (fun ε : ℝ => ∫ x, χ (ε • x) * χ (ε • x) * w x * u x ^ 2) (𝓝[>] 0)
      (𝓝 (∫ x, w x * u x ^ 2)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ (.of_forall fun ε => ?_)
      (.of_forall fun ε => .of_forall fun x => ?_) hwu (.of_forall fun x => ?_)
    · have := χ.continuous
      exact (by fun_prop : Continuous _).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg χ.nonneg χ.nonneg) (hw0 x).le)
        (sq_nonneg _)), mul_assoc (_ * _)]
      exact mul_le_of_le_one_left (h0 x) (mul_le_one₀ χ.le_one χ.nonneg χ.le_one)
    · have h1 : Tendsto (fun ε : ℝ => χ (ε • x)) (𝓝[>] 0) (𝓝 1) :=
        ((χ.continuous.comp (continuous_id.smul continuous_const)).tendsto' 0 1
          (by simpa using χ.eventuallyEq_one.eq_of_nhds)).mono_left nhdsWithin_le_nhds
      simpa using ((h1.mul h1).mul_const (w x)).mul_const (u x ^ 2)
  have hle : α * ∫ x, w x * u x ^ 2 ≤ 0 := by
    refine le_of_tendsto_of_tendsto (hlim.const_mul α) ?_ (eventually_mem_nhdsWithin.mono hstep)
    exact (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  have heq := (Continuous.ae_eq_iff_eq volume (hwc.mul (huc.pow 2)) continuous_zero).1
    ((integral_eq_zero_iff_of_nonneg h0 hwu).1
      (le_antisymm (by nlinarith) (integral_nonneg h0)))
  funext x
  simpa [(hw0 x).ne'] using congr_fun heq x

theorem OMA.solution : type_of% @OMA.S_mo_504412.main := OMA.Sol504412.main'
