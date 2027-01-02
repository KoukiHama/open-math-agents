import OMAReductions.R_oeis_a259776_c2_R1

/-! Separate the base case k = 2 from even k >= 4. -/

namespace OMA.R_oeis_a259776_c2_R1_H1_R1

open OMA.S_oeis_a259776_c2

/-- Base case k = 2 (recurrence order 5). -/
def H1 : Prop :=
  HasRecurrence 2 ((2 ^ 2 + (2 * 2).choose 2) / 2) 0 ∧
    ∀ r N : ℕ, HasRecurrence 2 r N → (2 ^ 2 + (2 * 2).choose 2) / 2 ≤ r

/-- Even k >= 4. -/
def H2 : Prop :=
  ∀ (k : ℕ), k % 2 = 0 → 4 ≤ k →
    HasRecurrence k ((2 ^ k + (2 * k).choose k) / 2) 0 ∧
      ∀ r N : ℕ, HasRecurrence k r N → (2 ^ k + (2 * k).choose k) / 2 ≤ r

theorem main : H1 → H2 → OMA.R_oeis_a259776_c2_R1.H1 := by
  intro h1 h2 k hev hk
  by_cases hk2 : k = 2
  · subst hk2
    exact h1
  · exact h2 k hev (by omega)

end OMA.R_oeis_a259776_c2_R1_H1_R1
