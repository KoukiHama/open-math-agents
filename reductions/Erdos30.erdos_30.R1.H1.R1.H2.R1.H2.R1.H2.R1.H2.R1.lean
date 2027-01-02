import OMAReductions.R_Erdos30_erdos_30_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-! Split the sub-Legendre prime-power gap range (0, 1/2) at eps = 1/4. -/

namespace OMA.R_Erdos30_erdos_30_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Filter
open OMA.R_Erdos30_erdos_30_R1_H1_R1_H2_R1

/-- Lower regime 0 < eps <= 1/4. -/
def H1 : Prop :=
  ∀ (ε : ℝ), 0 < ε → ε ≤ (1 : ℝ) / 4 → ∀ᶠ n : ℕ in Filter.atTop,
    Chebyshev.psi ((n : ℝ) - (n : ℝ) ^ ε) < Chebyshev.psi (n : ℝ)

/-- Upper regime 1/4 < eps < 1/2. -/
def H2 : Prop :=
  ∀ (ε : ℝ), (1 : ℝ) / 4 < ε → ε < (1 : ℝ) / 2 → ∀ᶠ n : ℕ in Filter.atTop,
    Chebyshev.psi ((n : ℝ) - (n : ℝ) ^ ε) < Chebyshev.psi (n : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 ε _ _ h0 hhalf
  by_cases hc : ε ≤ (1 : ℝ) / 4
  · exact h1 ε h0 hc
  · exact h2 ε (lt_of_not_ge hc) hhalf

end OMA.R_Erdos30_erdos_30_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
