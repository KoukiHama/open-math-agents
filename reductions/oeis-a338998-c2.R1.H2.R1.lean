import OMAReductions.R_oeis_a338998_c2_R1

/-! Separate odd prime n (where totient n = n - 1) from odd composite n. -/

namespace OMA.R_oeis_a338998_c2_R1_H2_R1

open OMA.S_oeis_a338998_c2

/-- Odd prime case: totient n = n - 1. -/
def H1 : Prop :=
  ∀ (n y : ℕ), n.Prime → n % 2 ≠ 0 → 2 ≤ n → 1 < y → y * Nat.totient n ≠ n - 1

/-- Odd composite case. -/
def H2 : Prop :=
  ∀ (n y : ℕ), ¬ n.Prime → n % 2 ≠ 0 → 2 ≤ n → 1 < y → y * Nat.totient n ≠ n - 1

theorem main : H1 → H2 → OMA.R_oeis_a338998_c2_R1.H2 := by
  intro h1 h2 n y hodd h2n h1y
  by_cases hp : n.Prime
  · exact h1 n y hp hodd h2n h1y
  · exact h2 n y hp hodd h2n h1y

end OMA.R_oeis_a338998_c2_R1_H2_R1
