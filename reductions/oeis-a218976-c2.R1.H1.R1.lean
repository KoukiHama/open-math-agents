import OMAReductions.R_oeis_a218976_c2_R1

/-! Split even n >= 1 (n != 5) into small cases (n < 10) and general n >= 10. -/

namespace OMA.R_oeis_a218976_c2_R1_H1_R1

open OMA.S_oeis_a218976_c2

/-- Small even cases 1 <= n < 10, n != 5. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 1 ≤ n → n < 10 → n ≠ 5 → a n % 5 = 1

/-- General even regime 10 <= n. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 10 ≤ n → a n % 5 = 1

theorem main : H1 → H2 → OMA.R_oeis_a218976_c2_R1.H1 := by
  intro h1 h2 n hpar h1n hn5
  by_cases hlt : n < 10
  · exact h1 n hpar h1n hlt hn5
  · exact h2 n hpar (by omega)

end OMA.R_oeis_a218976_c2_R1_H1_R1
