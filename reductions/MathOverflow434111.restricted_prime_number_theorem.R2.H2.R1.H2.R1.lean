import OMAReductions.R_MathOverflow434111_restricted_prime_number_theorem_R2_H2_R1

/-! Split epsilon > 0 into the tight asymptotic regime (0 < eps < 1) and the Chebyshev-type regime (1 <= eps). -/

namespace OMA.R_MathOverflow434111_restricted_prime_number_theorem_R2_H2_R1_H2_R1

open MathOverflow434111 Filter Topology Asymptotics
open OMA.R_MathOverflow434111_restricted_prime_number_theorem_R2

/-- Tight asymptotic regime 0 < eps < 1. -/
def H1 : Prop :=
  ∀ (ε : ℝ), 0 < ε → ε < 1 → ∀ᶠ k : ℕ in atTop, ∃ n : ℕ, k ≤ piRestricted n ∧
    (n : ℝ) ≤ (1 + ε) * (2 * (k : ℝ) * Real.log (k : ℝ))

/-- Chebyshev-type regime 1 <= eps. -/
def H2 : Prop :=
  ∀ (ε : ℝ), 1 ≤ ε → ∀ᶠ k : ℕ in atTop, ∃ n : ℕ, k ≤ piRestricted n ∧
    (n : ℝ) ≤ (1 + ε) * (2 * (k : ℝ) * Real.log (k : ℝ))

theorem main : H1 → H2 → OMA.R_MathOverflow434111_restricted_prime_number_theorem_R2_H2_R1.H2 := by
  intro h1 h2 ε _ hpos
  by_cases hlt : ε < 1
  · exact h1 ε hpos hlt
  · exact h2 ε (le_of_not_gt hlt)

end OMA.R_MathOverflow434111_restricted_prime_number_theorem_R2_H2_R1_H2_R1
