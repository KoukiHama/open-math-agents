import OMAReductions.R_oeis_a324794_c2_R1

/-! Bisect the six Jensen polynomial cases n : Fin 6 into n < 3 and 3 <= n. -/

namespace OMA.R_oeis_a324794_c2_R1_H1_R1

open OMA.S_oeis_a324794_c2
open Polynomial

/-- First three cases n = 0, 1, 2. -/
def H1 : Prop :=
  ∀ (n : Fin 6), n.val < 3 →
    IsLeast {N : ℕ | 1 ≤ N ∧ ∀ m, N ≤ m → IsHyperbolic (jensen (2 ^ (n : ℕ)) m)} (listed n)

/-- Remaining three cases n = 3, 4, 5. -/
def H2 : Prop :=
  ∀ (n : Fin 6), 3 ≤ n.val →
    IsLeast {N : ℕ | 1 ≤ N ∧ ∀ m, N ≤ m → IsHyperbolic (jensen (2 ^ (n : ℕ)) m)} (listed n)

theorem main : H1 → H2 → OMA.R_oeis_a324794_c2_R1.H1 := by
  intro h1 h2 n _
  by_cases hlt : n.val < 3
  · exact h1 n hlt
  · exact h2 n (by omega)

end OMA.R_oeis_a324794_c2_R1_H1_R1
