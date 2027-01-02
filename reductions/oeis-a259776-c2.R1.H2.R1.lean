import OMAReductions.R_oeis_a259776_c2_R1

/-! Separate the base case k = 1 from odd k >= 3. -/

namespace OMA.R_oeis_a259776_c2_R1_H2_R1

open OMA.S_oeis_a259776_c2

/-- Base case k = 1 (Fibonacci recurrence order 2). -/
def H1 : Prop :=
  HasRecurrence 1 ((2 ^ 1 + (2 * 1).choose 1) / 2) 0 ∧
    ∀ r N : ℕ, HasRecurrence 1 r N → (2 ^ 1 + (2 * 1).choose 1) / 2 ≤ r

/-- Odd k >= 3. -/
def H2 : Prop :=
  ∀ (k : ℕ), k % 2 ≠ 0 → 3 ≤ k →
    HasRecurrence k ((2 ^ k + (2 * k).choose k) / 2) 0 ∧
      ∀ r N : ℕ, HasRecurrence k r N → (2 ^ k + (2 * k).choose k) / 2 ≤ r

theorem main : H1 → H2 → OMA.R_oeis_a259776_c2_R1.H2 := by
  intro h1 h2 k hodd hk
  by_cases hk1 : k = 1
  · subst hk1
    exact h1
  · exact h2 k hodd (by omega)

end OMA.R_oeis_a259776_c2_R1_H2_R1
