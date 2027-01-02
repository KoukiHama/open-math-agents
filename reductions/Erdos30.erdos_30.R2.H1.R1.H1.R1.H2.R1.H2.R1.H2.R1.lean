import OMAReductions.R_Erdos30_erdos_30_R2_H1_R1_H1_R1_H2_R1_H2_R1

/-! Split the square-case error exponent range (0, 1/2) at delta = 1/4. -/

namespace OMA.R_Erdos30_erdos_30_R2_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

open Filter
open OMA.R_Erdos30_erdos_30_R2_H1_R1_H1_R1

/-- Sub-quarter exponent regime 0 < delta <= 1/4. -/
def H1 : Prop :=
  ∀ (δ : ℝ), 0 < δ → δ ≤ (1 : ℝ) / 4 → ∃ K : ℕ, ∀ m : ℕ, K ≤ m →
    (Erdos30.h (m ^ 2) : ℝ) ≤ (m : ℝ) + (m : ℝ) ^ δ

/-- Upper exponent regime 1/4 < delta < 1/2. -/
def H2 : Prop :=
  ∀ (δ : ℝ), (1 : ℝ) / 4 < δ → δ < (1 : ℝ) / 2 → ∃ K : ℕ, ∀ m : ℕ, K ≤ m →
    (Erdos30.h (m ^ 2) : ℝ) ≤ (m : ℝ) + (m : ℝ) ^ δ

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R2_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 δ _ _ h0 hhalf
  by_cases hc : δ ≤ (1 : ℝ) / 4
  · exact h1 δ h0 hc
  · exact h2 δ (lt_of_not_ge hc) hhalf

end OMA.R_Erdos30_erdos_30_R2_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
