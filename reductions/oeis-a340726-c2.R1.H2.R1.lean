import OMAReductions.R_oeis_a340726_c2_R1

/-! Separate the single-resistor case (n = 1) from odd networks with n >= 3 resistors. -/

namespace OMA.R_oeis_a340726_c2_R1_H2_R1

open OMA.S_oeis_a340726_c2

/-- Odd case n = 1. -/
def H1 : Prop :=
  ∀ (m : ℕ) (e : Fin 1 → Fin m × Fin m) (s t : Fin m) (V A : ℕ), IsSpecific e s t V A →
    ∃ (m' : ℕ) (e' : Fin 1 → Fin m' × Fin m') (s' t' : Fin m') (V' A' : ℕ),
      IsSpecific e' s' t' V' A' ∧ Nat.Coprime V' A' ∧
        (V / Nat.gcd V A) * (A / Nat.gcd V A) ≤ V' * A'

/-- Higher odd cases n >= 3. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 3 ≤ n →
    ∀ (m : ℕ) (e : Fin n → Fin m × Fin m) (s t : Fin m) (V A : ℕ), IsSpecific e s t V A →
      ∃ (m' : ℕ) (e' : Fin n → Fin m' × Fin m') (s' t' : Fin m') (V' A' : ℕ),
        IsSpecific e' s' t' V' A' ∧ Nat.Coprime V' A' ∧
          (V / Nat.gcd V A) * (A / Nat.gcd V A) ≤ V' * A'

theorem main : H1 → H2 → OMA.R_oeis_a340726_c2_R1.H2 := by
  intro h1 h2 n hodd h1n m e s t V A hs
  by_cases hn1 : n = 1
  · subst hn1; exact h1 m e s t V A hs
  · exact h2 n hodd (by omega) m e s t V A hs

end OMA.R_oeis_a340726_c2_R1_H2_R1
