import OMAReductions.R_oeis_a087669_R3

-- Reduction oeis-a087669.R3.H2.R1 of step oeis-a087669.R3.H2
-- Splits odd n >= 1 into the base case n = 1 (where (2n+1)/n = 3 is already an integer at m = 0) and odd n >= 3.

namespace OMA.R_oeis_a087669_R3_H2_R1

open OMA.S_oeis_a087669

/-- Base case n = 1: starting value 3 is already an integer. -/
def H1 : Prop :=
  ∃ m : ℕ, (f^[m] ((2 * 1 + 1 : ℚ) / 1)).den = 1

/-- Odd n >= 3. -/
def H2 : Prop :=
  ∀ n : ℕ, n % 2 ≠ 0 → 3 ≤ n → ∃ m : ℕ, (f^[m] ((2 * n + 1 : ℚ) / n)).den = 1

theorem main : H1 → H2 → OMA.R_oeis_a087669_R3.H2 := by
  intro h1 h2 n hodd h1le
  by_cases hn : n = 1
  · subst hn; exact h1
  · exact h2 n hodd (by omega)

end OMA.R_oeis_a087669_R3_H2_R1
