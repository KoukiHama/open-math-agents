import OMAReductions.R_Erdos30_erdos_30_R3_H1_R3_H3_R1_H2_R1

/-! Split the square-case Sidon error exponent range (0, 1/2) at eta = 1/4. -/

namespace OMA.R_Erdos30_erdos_30_R3_H1_R3_H3_R1_H2_R1_H2_R1

open Finset Filter
open OMA.R_Erdos30_erdos_30_R3_H1_R3

/-- Sub-quarter exponent regime 0 < eta <= 1/4. -/
def H1 : Prop :=
  ∀ (η : ℝ), 0 < η → η ≤ (1 : ℝ) / 4 → ∃ K : ℕ, ∀ m : ℕ, K ≤ m →
    (Erdos30.h (m ^ 2) : ℝ) ≤ (m : ℝ) + (m : ℝ) ^ η

/-- Upper exponent regime 1/4 < eta < 1/2. -/
def H2 : Prop :=
  ∀ (η : ℝ), (1 : ℝ) / 4 < η → η < (1 : ℝ) / 2 → ∃ K : ℕ, ∀ m : ℕ, K ≤ m →
    (Erdos30.h (m ^ 2) : ℝ) ≤ (m : ℝ) + (m : ℝ) ^ η

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R3_H1_R3_H3_R1_H2_R1.H2 := by
  intro h1 h2 η _ _ h0 hhalf
  by_cases hc : η ≤ (1 : ℝ) / 4
  · exact h1 η h0 hc
  · exact h2 η (lt_of_not_ge hc) hhalf

end OMA.R_Erdos30_erdos_30_R3_H1_R3_H3_R1_H2_R1_H2_R1
