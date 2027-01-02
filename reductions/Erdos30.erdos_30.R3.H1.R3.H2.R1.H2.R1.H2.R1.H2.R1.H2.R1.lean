import OMAReductions.R_Erdos30_erdos_30_R3_H1_R3_H2_R1_H2_R1_H2_R1_H2_R1

/-! Separate the sub-Legendre range (0, 1/2) from the Baker-Harman-Pintz range [1/2, 21/40]. -/

namespace OMA.R_Erdos30_erdos_30_R3_H1_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Finset Filter

/-- Sub-Legendre regime 0 < eta < 1/2. -/
def H1 : Prop :=
  ∀ (η : ℝ), 0 < η → η < (1 : ℝ) / 2 → ∀ᶠ n : ℕ in Filter.atTop,
    Chebyshev.psi ((n : ℝ) - (n : ℝ) ^ η) < Chebyshev.psi (n : ℝ)

/-- Range 1/2 <= eta <= 21/40. -/
def H2 : Prop :=
  ∀ (η : ℝ), (1 : ℝ) / 2 ≤ η → η ≤ (21 : ℝ) / 40 → ∀ᶠ n : ℕ in Filter.atTop,
    Chebyshev.psi ((n : ℝ) - (n : ℝ) ^ η) < Chebyshev.psi (n : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R3_H1_R3_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 η _ _ _ h0 _ hhi
  by_cases hc : η < (1 : ℝ) / 2
  · exact h1 η h0 hc
  · exact h2 η (le_of_not_gt hc) hhi

end OMA.R_Erdos30_erdos_30_R3_H1_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
