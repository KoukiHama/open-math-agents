import OMAReductions.R_Erdos30_erdos_30_R2_H2_R3_H2_R1_H2_R1

/-! Split the sub-linear error exponent eta > 0 into 0 < eta < 1 and 1 <= eta. -/

namespace OMA.R_Erdos30_erdos_30_R2_H2_R3_H2_R1_H2_R1_H2_R1

open Filter
open OMA.R_Erdos30_erdos_30_R2_H2_R3

/-- Sub-linear regime 0 < eta < 1. -/
def H1 : Prop :=
  ∀ (η : ℝ), 0 < η → η < 1 → ∃ K : ℕ, ∀ s t : ℕ, K ≤ s → s ≤ t → t ≤ 2 * s →
    2 * (Erdos30.h ((s + t) ^ 2) : ℝ) ≤
      Erdos30.h (s ^ 2) + (Erdos30.h ((s + 2 * t) ^ 2) : ℝ) + (s : ℝ) ^ η

/-- Super-linear regime 1 <= eta. -/
def H2 : Prop :=
  ∀ (η : ℝ), 1 ≤ η → ∃ K : ℕ, ∀ s t : ℕ, K ≤ s → s ≤ t → t ≤ 2 * s →
    2 * (Erdos30.h ((s + t) ^ 2) : ℝ) ≤
      Erdos30.h (s ^ 2) + (Erdos30.h ((s + 2 * t) ^ 2) : ℝ) + (s : ℝ) ^ η

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R2_H2_R3_H2_R1_H2_R1.H2 := by
  intro h1 h2 η _ _ hpos
  by_cases hc : η < 1
  · exact h1 η hpos hc
  · exact h2 η (le_of_not_gt hc)

end OMA.R_Erdos30_erdos_30_R2_H2_R3_H2_R1_H2_R1_H2_R1
