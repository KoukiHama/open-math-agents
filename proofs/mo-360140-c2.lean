import OMAStatements.S_mo_360140_c2

open OMA.S_mo_360140_c2
open MeasureTheory Metric Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_360140_c2.main := by
  intro d hd
  let E := EuclideanSpace ℝ (Fin d)
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hdim : Module.finrank ℝ E = d := finrank_euclideanSpace_fin
  letI : Nontrivial E := Module.nontrivial_of_finrank_pos (hdim.symm ▸ hd)
  have hball (x : E) (r : ℝ) (hr : 0 ≤ r) :
      volume (closedBall x r) = ENNReal.ofReal (r ^ d) * ENNReal.ofReal (vol d) := by
    rw [EuclideanSpace.volume_closedBall, Fintype.card_fin, ENNReal.ofReal_pow hr]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · intro A hA
    rcases A.eq_empty_or_nonempty with h | ⟨x, hx⟩
    · simp [h]
    · rw [← hball x (diam A) diam_nonneg]
      exact measure_mono fun y hy => mem_closedBall.mpr (dist_le_diam_of_mem hA hy hx)
  · intro x r hr
    exact ⟨diam_closedBall_eq x hr.le, hball x r hr.le⟩
  · intro A s y hs hA
    constructor
    · rw [diam_smul₀, Real.norm_eq_abs, abs_of_pos hs, mul_pow,
        Measure.addHaar_smul_of_nonneg volume hs.le, hdim, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (pow_nonneg hs.le _)]
      exact mul_div_mul_left _ _ (pow_ne_zero _ hs.ne')
    · have hi : Isometry (fun z : E => y + z) := by
        apply Isometry.of_dist_eq
        intro a b
        rw [dist_eq_norm (y + a), dist_eq_norm a]
        simp
      rw [hi.diam_image, Set.image_add_left, measure_preimage_add]
