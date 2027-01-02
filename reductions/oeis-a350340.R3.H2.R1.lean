import OMAReductions.R_oeis_a350340_R3

/-! Separate the base case n = 1 from odd indices n >= 3. -/

namespace OMA.R_oeis_a350340_R3_H2_R1

open OMA.S_oeis_a350340

/-- Base case n = 1. -/
def H1 : Prop :=
  Nat.minFac (a 1) ≤ Nat.minFac (a 2)

/-- Higher odd indices n >= 3. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 3 ≤ n → Nat.minFac (a n) ≤ Nat.minFac (a (n + 1))

theorem main : H1 → H2 → OMA.R_oeis_a350340_R3.H2 := by
  intro h1 h2 n hodd
  by_cases h1n : n = 1
  · subst h1n; exact h1
  · exact h2 n hodd (by omega)

end OMA.R_oeis_a350340_R3_H2_R1
