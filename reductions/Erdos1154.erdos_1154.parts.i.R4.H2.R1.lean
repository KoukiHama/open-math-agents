import OMAReductions.R_Erdos1154_erdos_1154_parts_i_R4

-- Reduction Erdos1154.erdos_1154.parts.i.R4.H2.R1 of step Erdos1154.erdos_1154.parts.i.R4.H2
-- Splits interior Hausdorff dimensions a in (0, 1) into lower half (0, 1/2] and upper half (1/2, 1).

namespace OMA.R_Erdos1154_erdos_1154_parts_i_R4_H2_R1

open scoped ENNReal

/-- Lower half: Hausdorff dimensions in (0, 1/2]. -/
def H1 : Prop :=
  ∀ a ∈ Set.Ioo (0 : ℝ≥0∞) 1, a ≤ 1 / 2 → ∃ R : Subring ℝ, dimH (R : Set ℝ) = a

/-- Upper half: Hausdorff dimensions in (1/2, 1). -/
def H2 : Prop :=
  ∀ a ∈ Set.Ioo (0 : ℝ≥0∞) 1, 1 / 2 < a → ∃ R : Subring ℝ, dimH (R : Set ℝ) = a

theorem main : H1 → H2 → OMA.R_Erdos1154_erdos_1154_parts_i_R4.H2 := by
  intro h1 h2 a ha
  by_cases h : a ≤ 1 / 2
  · exact h1 a ha h
  · exact h2 a ha (lt_of_not_ge h)

end OMA.R_Erdos1154_erdos_1154_parts_i_R4_H2_R1
