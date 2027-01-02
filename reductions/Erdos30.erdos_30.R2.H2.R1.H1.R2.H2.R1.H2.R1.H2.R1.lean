import OMAReductions.R_Erdos30_erdos_30_R2_H2_R1_H1_R2_H2_R1_H2_R1

/-! Split the Baker-Harman-Pintz short-interval range (1/2, 21/40) at eta = 13/25. -/

namespace OMA.R_Erdos30_erdos_30_R2_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1

open Filter

/-- Lower subinterval 1/2 < eta <= 13/25. -/
def H1 : Prop :=
  ∀ (η : ℝ), (1 : ℝ) / 2 < η → η ≤ (13 : ℝ) / 25 → ∀ᶠ n : ℕ in Filter.atTop,
    (n : ℝ) ^ η / 2 ≤ Chebyshev.psi (n : ℝ) - Chebyshev.psi ((n : ℝ) - (n : ℝ) ^ η)

/-- Upper subinterval 13/25 < eta < 21/40. -/
def H2 : Prop :=
  ∀ (η : ℝ), (13 : ℝ) / 25 < η → η < (21 : ℝ) / 40 → ∀ᶠ n : ℕ in Filter.atTop,
    (n : ℝ) ^ η / 2 ≤ Chebyshev.psi (n : ℝ) - Chebyshev.psi ((n : ℝ) - (n : ℝ) ^ η)

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R2_H2_R1_H1_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 η _ _ hhalf hhi
  by_cases hc : η ≤ (13 : ℝ) / 25
  · exact h1 η hhalf hc
  · exact h2 η (lt_of_not_ge hc) hhi

end OMA.R_Erdos30_erdos_30_R2_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1
