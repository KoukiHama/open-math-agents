import OMAReductions.R_oeis_a140357_R3

/-! Separate the base case n = 1 from odd n >= 3. -/

namespace OMA.R_oeis_a140357_R3_H2_R1

open OMA.S_oeis_a140357

/-- Base case n = 1 (x = 1, immediate collision at j = 0). -/
def H1 : Prop :=
  ∀ (x : ℕ), 1 ≤ x → x ≤ 1 → ∃ j : ℕ, orbit 1 x j = orbit 1 1 (1 - 1 + j)

/-- Odd n >= 3. -/
def H2 : Prop :=
  ∀ (n x : ℕ), n % 2 ≠ 0 → 3 ≤ n → 1 ≤ x → x ≤ n → ∃ j : ℕ, orbit n x j = orbit 1 1 (n - 1 + j)

theorem main : H1 → H2 → OMA.R_oeis_a140357_R3.H2 := by
  intro h1 h2 n x hodd h1n hx1 hxn
  by_cases hn1 : n = 1
  · subst hn1
    exact h1 x hx1 hxn
  · exact h2 n x hodd (by omega) hx1 hxn

end OMA.R_oeis_a140357_R3_H2_R1
