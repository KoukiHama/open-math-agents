import OMAReductions.R_oeis_a350340_R3

/-! Separate the base case n = 0 from positive even indices n >= 2. -/

namespace OMA.R_oeis_a350340_R3_H1_R1

open OMA.S_oeis_a350340

/-- Base case n = 0. -/
def H1 : Prop :=
  Nat.minFac (a 0) ≤ Nat.minFac (a 1)

/-- Positive even indices n >= 2. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 2 ≤ n → Nat.minFac (a n) ≤ Nat.minFac (a (n + 1))

theorem main : H1 → H2 → OMA.R_oeis_a350340_R3.H1 := by
  intro h1 h2 n hev
  by_cases h0 : n = 0
  · subst h0; exact h1
  · exact h2 n hev (by omega)

end OMA.R_oeis_a350340_R3_H1_R1
