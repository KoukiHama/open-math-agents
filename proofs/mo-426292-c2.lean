import OMAStatements.S_mo_426292_c2
import Mathlib

/-!
Proof: Mathlib's Schur-complement determinant formula `det_fromBlocks₁₁` with
`0 - A E⁻¹ (-C) = A E⁻¹ C`; the ranks from `1 = rank (R Rᵀ) ≤ rank R ≤ 1`.
-/

namespace W8MO426292

open Matrix

lemma rank_row (R : Matrix (Fin 1) (Fin 2) ℝ) (h : R * Rᵀ = 1) : R.rank = 1 := by
  apply le_antisymm (rank_le_height R)
  have := rank_mul_le_left R Rᵀ
  rw [h, rank_one, Fintype.card_fin] at this
  exact this

end W8MO426292

open Matrix W8MO426292 in
theorem OMA.solution : type_of% @OMA.S_mo_426292_c2.main := by
  refine ⟨fun m n A E C hE => ?_, rank_row _ ?_, rank_row _ ?_, ?_⟩
  · let _ := E.invertibleOfIsUnitDet hE
    have h : (fromBlocks E (-C) A 0).det = E.det * (A * E⁻¹ * C).det := by
      rw [det_fromBlocks₁₁, invOf_eq_nonsing_inv]
      congr 2
      simp [Matrix.mul_neg]
    refine ⟨h, ?_⟩
    rw [h]
    exact ⟨fun h1 h2 => h1 (by rw [h2, mul_zero]), fun h1 => mul_ne_zero hE.ne_zero h1⟩
  · ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, Fin.sum_univ_two]
