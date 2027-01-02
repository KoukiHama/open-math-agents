import OMAReductions.R_MathOverflow434111_restricted_prime_number_theorem_R3_H1_R1_H2_R1_H2_R1

/-! Split epsilon into the tight asymptotic regime (0 < epsilon < 1) and the Chebyshev-type regime (1 <= epsilon). -/

namespace OMA.R_MathOverflow434111_restricted_prime_number_theorem_R3_H1_R1_H2_R1_H2_R1_H2_R1

open Filter Asymptotics MathOverflow434111 Nat
open OMA.R_MathOverflow434111_restricted_prime_number_theorem_R3_H1_R1

/-- Tight asymptotic upper bound for 0 < eps < 1. -/
def H1 : Prop :=
  ∀ (ε : ℝ), ¬ (ε < 0) → ¬ (ε < 0) → 0 < ε → ε < 1 → ∀ᶠ m : ℕ in atTop,
    (((Finset.Icc 1 m).filter (fun k => Nat.Prime (S (2 * k)))).card : ℝ) ≤
      (1 + ε) * ((m : ℝ) / Real.log (m : ℝ))

/-- Chebyshev-type upper bound for 1 <= eps. -/
def H2 : Prop :=
  ∀ (ε : ℝ), ¬ (ε < 0) → ¬ (ε < 0) → 1 ≤ ε → ∀ᶠ m : ℕ in atTop,
    (((Finset.Icc 1 m).filter (fun k => Nat.Prime (S (2 * k)))).card : ℝ) ≤
      (1 + ε) * ((m : ℝ) / Real.log (m : ℝ))

theorem main : H1 → H2 → OMA.R_MathOverflow434111_restricted_prime_number_theorem_R3_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 ε hne1 hne2 hpos
  by_cases hlt : ε < 1
  · exact h1 ε hne1 hne2 hpos hlt
  · exact h2 ε hne1 hne2 (le_of_not_gt hlt)

end OMA.R_MathOverflow434111_restricted_prime_number_theorem_R3_H1_R1_H2_R1_H2_R1_H2_R1
