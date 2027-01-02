import OMAReductions.R_Erdos30_erdos_30_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-! Split the short-interval exponent range (1/2, 21/40] at delta = 13/25. -/

namespace OMA.R_Erdos30_erdos_30_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Filter
open OMA.R_Erdos30_erdos_30_R2_H2_R1_H1_R1_H2_R1

/-- Lower subinterval 1/2 < delta <= 13/25. -/
def H1 : Prop :=
  ∀ (δ : ℝ), (1 : ℝ) / 2 < δ → δ ≤ (13 : ℝ) / 25 → ∃ K : ℕ, ∀ n : ℕ, K ≤ n →
    (n : ℝ) ^ δ / 16 ≤ Chebyshev.psi (n : ℝ) - Chebyshev.psi ((n : ℝ) - (n : ℝ) ^ δ / 8)

/-- Upper subinterval 13/25 < delta <= 21/40. -/
def H2 : Prop :=
  ∀ (δ : ℝ), (13 : ℝ) / 25 < δ → δ ≤ (21 : ℝ) / 40 → ∃ K : ℕ, ∀ n : ℕ, K ≤ n →
    (n : ℝ) ^ δ / 16 ≤ Chebyshev.psi (n : ℝ) - Chebyshev.psi ((n : ℝ) - (n : ℝ) ^ δ / 8)

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 δ _ _ hlo hhi
  by_cases hc : δ ≤ (13 : ℝ) / 25
  · exact h1 δ hlo hc
  · exact h2 δ (lt_of_not_ge hc) hhi

end OMA.R_Erdos30_erdos_30_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
