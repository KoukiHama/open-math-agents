import OMAStatements.S_mo_408084_c2

open OMA.S_mo_408084_c2 MeasureTheory Set Metric
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_408084_c2.main := by
  classical
  intro m V L hV hL
  let E := EuclideanSpace ℝ (Fin m)
  let A := E →L[ℝ] E
  let I : A := ContinuousLinearMap.id ℝ E
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  let D : A → ℝ := fun a => (I + a).det
  let B : Module.Basis (Fin m) ℝ E := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
  have hD : ContDiff ℝ 1 D := by
    simp only [D, ContinuousLinearMap.det, ← LinearMap.det_toMatrix B,
      Matrix.det_apply', LinearMap.toMatrix_apply]
    apply ContDiff.sum
    intro σ _
    apply contDiff_const.mul
    apply contDiff_prod
    intro i _
    let coord : E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (B.coord (σ i))
    change ContDiff ℝ 1 (fun a : A => coord ((I + a) (B i)))
    have hmap : ContDiff ℝ 1 (fun a : A => I + a) := contDiff_const.add contDiff_id
    exact coord.contDiff.comp ((contDiff_clm_apply_iff.mp hmap) (B i))
  have hDc : Continuous (fderiv ℝ D) := hD.continuous_fderiv (by simp)
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : A) 1).exists_bound_of_continuousOn
    (f := fderiv ℝ D) hDc.continuousOn
  refine ⟨K * L, ?_⟩
  intro ε hε hsmall
  have hstep (x : E) :
      HasFDerivAt (step V ε) (I + ε • fderiv ℝ V x) x :=
    (hasFDerivAt_id x).add
      (((hV.differentiable (by simp)) x).hasFDerivAt.const_smul ε)
  have hdiff (x : E) : DifferentiableAt ℝ V x := hV.differentiable (by simp) x
  have hlip : LipschitzWith ⟨ε * L, mul_nonneg hε.le hL0⟩ (fun x : E => ε • V x) := by
    apply lipschitzWith_of_nnnorm_fderiv_le
      (fun x => ((hdiff x).hasFDerivAt.const_smul ε).differentiableAt)
    intro x
    change ‖fderiv ℝ (ε • V) x‖ ≤ ε * L
    rw [((hdiff x).hasFDerivAt.const_smul ε).fderiv, norm_smul, Real.norm_eq_abs,
      abs_of_pos hε]
    exact mul_le_mul_of_nonneg_left (hL x) hε.le
  have hbij : Function.Bijective (step V ε) := by
    constructor
    · intro x y hxy
      have h : dist (ε • V y) (ε • V x) ≤ ε * L * dist x y := by
        rw [dist_comm]
        exact hlip.dist_le_mul x y
      change x + ε • V x = y + ε • V y at hxy
      have he : x - y = ε • V y - ε • V x := by
        calc
          x - y = (x + ε • V x) - y - ε • V x := by abel
          _ = ε • V y - ε • V x := by rw [hxy]; abel
      have hd : dist x y = dist (ε • V y) (ε • V x) := by
        simpa only [dist_eq_norm_sub] using congrArg norm he
      rw [← hd] at h
      apply dist_eq_zero.mp
      apply le_antisymm _ dist_nonneg
      exact le_of_not_gt fun hne =>
        (not_lt_of_ge h) (mul_lt_of_lt_one_left hne hsmall)
    · intro y
      let F : E → E := fun x => y - ε • V x
      have hF : ContractingWith ⟨ε * L, mul_nonneg hε.le hL0⟩ F := by
        refine ⟨hsmall, LipschitzWith.of_dist_le_mul fun x z => ?_⟩
        change dist (y - ε • V x) (y - ε • V z) ≤ ε * L * dist x z
        rw [dist_eq_norm_sub, show y - ε • V x - (y - ε • V z) =
          ε • V z - ε • V x by abel, ← dist_eq_norm_sub, dist_comm (ε • V z)]
        exact hlip.dist_le_mul x z
      let x := hF.fixedPoint F
      have hx : y - ε • V x = x := hF.fixedPoint_isFixedPt
      exact ⟨x, by simpa [step, add_comm] using ((sub_eq_iff_eq_add).mp hx).symm⟩
  refine ⟨hbij, ?_, ?_⟩
  · intro x
    let a : A := ε • fderiv ℝ V x
    have ha : ‖a‖ ≤ ε * L := by
      dsimp [a]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
      exact mul_le_mul_of_nonneg_left (hL x) hε.le
    have hz : (0 : A) ∈ closedBall (0 : A) 1 := mem_closedBall_self (by norm_num)
    have hab : a ∈ closedBall (0 : A) 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using ha.trans hsmall.le
    have hbound := (convex_closedBall (0 : A) 1).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hD.differentiable (by simp) z) hK hz hab
    rw [← Real.norm_eq_abs, (hstep x).fderiv]
    change ‖D a - 1‖ ≤ K * L * ε
    have h0 : D 0 = 1 := by simp [D, I, ContinuousLinearMap.det]
    rw [← h0, mul_assoc, mul_comm L ε]
    have hKn : 0 ≤ K := (norm_nonneg _).trans (hK 0 hz)
    rw [sub_zero] at hbound
    exact hbound.trans (mul_le_mul_of_nonneg_left ha hKn)
  · intro g
    have hi := integral_image_eq_integral_abs_det_fderiv_smul
      (volume : Measure E) (s := univ) (f := step V ε)
      (f' := fun x => fderiv ℝ (step V ε) x)
      MeasurableSet.univ (fun x _ => (hstep x).differentiableAt.hasFDerivAt.hasFDerivWithinAt)
      hbij.injective.injOn g
    simpa only [image_univ, hbij.surjective.range_eq, setIntegral_univ, smul_eq_mul] using hi
