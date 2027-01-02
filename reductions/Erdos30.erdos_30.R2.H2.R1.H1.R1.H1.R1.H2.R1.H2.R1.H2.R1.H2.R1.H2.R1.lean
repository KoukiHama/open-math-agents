import OMAReductions.R_Erdos30_erdos_30_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Split the sub-Legendre prime gap range (0, 1/2) at eta = 1/4. -/

namespace OMA.R_Erdos30_erdos_30_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Filter

/-- Lower regime 0 < eta <= 1/4. -/
def H1 : Prop :=
  ∀ (η : ℝ), 0 < η → η ≤ (1 : ℝ) / 4 → ∀ᶠ n : ℕ in Filter.atTop,
    Chebyshev.theta ((n : ℝ) - (n : ℝ) ^ η) < Chebyshev.theta (n : ℝ)

/-- Upper regime 1/4 < eta < 1/2. -/
def H2 : Prop :=
  ∀ (η : ℝ), (1 : ℝ) / 4 < η → η < (1 : ℝ) / 2 → ∀ᶠ n : ℕ in Filter.atTop,
    Chebyshev.theta ((n : ℝ) - (n : ℝ) ^ η) < Chebyshev.theta (n : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 η _ _ _ h0 _ hhalf
  by_cases hc : η ≤ (1 : ℝ) / 4
  · exact h1 η h0 hc
  · exact h2 η (lt_of_not_ge hc) hhalf

end OMA.R_Erdos30_erdos_30_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
