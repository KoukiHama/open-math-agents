import OMAReductions.R_wp_lucas_wieferich_prime_c2_R1

/-! Separate the Fibonacci case (a = 1) from higher positive parameters (a >= 2). -/

namespace OMA.R_wp_lucas_wieferich_prime_c2_R1_H2_R1

open OMA.S_wp_lucas_wieferich_prime_c2

/-- Classical Fibonacci/Wall-Sun-Sun case a = 1. -/
def H1 : Prop :=
  {p : ℕ | IsLucasWieferichPrime 1 p}.Infinite

/-- Higher positive parameters a >= 2. -/
def H2 : Prop :=
  ∀ (a : ℤ), 2 ≤ a → {p : ℕ | IsLucasWieferichPrime a p}.Infinite

theorem main : H1 → H2 → OMA.R_wp_lucas_wieferich_prime_c2_R1.H2 := by
  intro h1 h2 a _ hpos
  by_cases ha1 : a = 1
  · subst ha1; exact h1
  · exact h2 a (by omega)

end OMA.R_wp_lucas_wieferich_prime_c2_R1_H2_R1
