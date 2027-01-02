import OMAReductions.R_Erdos30_erdos_30_R2_H1_R3_H1_R1_H2_R1

/-! Split the doubling error exponent range (0, 21/40] at delta = 1/2. -/

namespace OMA.R_Erdos30_erdos_30_R2_H1_R3_H1_R1_H2_R1_H2_R1

open Filter Erdos30
open OMA.R_Erdos30_erdos_30_R2_H1_R3_H1_R1

/-- Lower exponent regime 0 < delta < 1/2. -/
def H1 : Prop :=
  ∀ (δ : ℝ), 0 < δ → δ < (1 : ℝ) / 2 → ∃ K : ℕ, ∀ n : ℕ, K ≤ n →
    2 * (h (n ^ 2) : ℝ) ≤ h ((2 * n) ^ 2) + (n : ℝ) ^ δ

/-- Upper exponent regime 1/2 <= delta <= 21/40. -/
def H2 : Prop :=
  ∀ (δ : ℝ), (1 : ℝ) / 2 ≤ δ → δ ≤ (21 : ℝ) / 40 → ∃ K : ℕ, ∀ n : ℕ, K ≤ n →
    2 * (h (n ^ 2) : ℝ) ≤ h ((2 * n) ^ 2) + (n : ℝ) ^ δ

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R2_H1_R3_H1_R1_H2_R1.H2 := by
  intro h1 h2 δ _ h0 hhi
  by_cases hc : δ < (1 : ℝ) / 2
  · exact h1 δ h0 hc
  · exact h2 δ (le_of_not_gt hc) hhi

end OMA.R_Erdos30_erdos_30_R2_H1_R3_H1_R1_H2_R1_H2_R1
