import OMAStatements.S_mo_438422_c2
import Mathlib

open MeasureTheory OMA.S_mo_438422_c2

namespace W16HeatHalf

lemma G_pos {t : ℝ} (ht : 0 < t) (z : ℝ) : 0 < G t z := by
  unfold G
  have : 0 < Real.sqrt (4 * Real.pi * t) := Real.sqrt_pos.mpr (by positivity)
  positivity

lemma G_le {t : ℝ} (ht : 0 < t) (z : ℝ) : ‖G t z‖ ≤ (Real.sqrt (4 * Real.pi * t))⁻¹ := by
  rw [Real.norm_eq_abs, abs_of_pos (G_pos ht z)]
  unfold G
  have h1 : Real.exp (-(z ^ 2) / (4 * t)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    apply div_nonpos_of_nonpos_of_nonneg
    · nlinarith [sq_nonneg z]
    · positivity
  have h2 : 0 ≤ (Real.sqrt (4 * Real.pi * t))⁻¹ := by positivity
  calc (Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-(z ^ 2) / (4 * t))
      ≤ (Real.sqrt (4 * Real.pi * t))⁻¹ * 1 := mul_le_mul_of_nonneg_left h1 h2
    _ = _ := mul_one _

lemma G_cont (t : ℝ) : Continuous (fun z => G t z) := by
  unfold G
  fun_prop

lemma integ {t : ℝ} (ht : 0 < t) {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Ioi 0)) (h : ℝ → ℝ)
    (hh : Continuous h) : IntegrableOn (fun y => G t (h y) * f y) (Set.Ioi 0) := by
  refine Integrable.bdd_mul (c := (Real.sqrt (4 * Real.pi * t))⁻¹) hf ?_ ?_
  · exact ((G_cont t).comp hh).aestronglyMeasurable
  · exact Filter.Eventually.of_forall (fun y => G_le ht (h y))

end W16HeatHalf

open W16HeatHalf in
theorem OMA.solution : type_of% @OMA.S_mo_438422_c2.main := by
  intro t f ht hf hfnn hfpos x hx
  have hR : heatR t ((Set.Ioi (0 : ℝ)).indicator f) x = ∫ y in Set.Ioi (0 : ℝ), G t (x - y) * f y := by
    unfold heatR
    have : (fun y => G t (x - y) * (Set.Ioi (0 : ℝ)).indicator f y)
        = (Set.Ioi (0 : ℝ)).indicator (fun y => G t (x - y) * f y) := by
      funext y
      by_cases hy : y ∈ Set.Ioi (0 : ℝ)
      · simp [Set.indicator_of_mem hy]
      · simp [Set.indicator_of_notMem hy]
    rw [this, integral_indicator measurableSet_Ioi]
  have i1 := integ ht hf (fun y => x - y) (by fun_prop)
  have i2 := integ ht hf (fun y => x + y) (by fun_prop)
  have hH : heatHalf t f x = (∫ y in Set.Ioi (0 : ℝ), G t (x - y) * f y)
      - ∫ y in Set.Ioi (0 : ℝ), G t (x + y) * f y := by
    unfold heatHalf
    rw [← integral_sub i1 i2]
    congr 1
    funext y
    ring
  rw [hR, hH]
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact hfnn y hy
  have hnn2 : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] (fun y => G t (x + y) * f y) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact mul_nonneg (G_pos ht _).le (hfnn y hy)
  have hsupp : Function.support (fun y => G t (x + y) * f y) = Function.support f := by
    ext y
    simp [Function.mem_support, (G_pos ht (x + y)).ne']
  have hpos : 0 < ∫ y in Set.Ioi (0 : ℝ), G t (x + y) * f y := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae hnn2 i2, hsupp]
    exact (setIntegral_pos_iff_support_of_nonneg_ae hnn hf).mp hfpos
  linarith
