import OMAReductions.R_oeis_a343883_c2_R1

/-! Separate the finite odd range k <= 3 (containing k = 3) from odd k >= 5. -/

namespace OMA.R_oeis_a343883_c2_R1_H2_R1

open OMA.S_oeis_a343883_c2

/-- Finite odd range k <= 3. -/
def H1 : Prop :=
  ∀ (k : ℕ), k % 2 ≠ 0 → 1 ≤ k → k ≤ 3 →
    (remainderSum k ∣ totativeSum k ↔
      k ∈ ({3, 4, 6, 8, 10, 16, 30, 54} : Finset ℕ))

/-- Tail odd range k >= 5 where divisibility should fail. -/
def H2 : Prop :=
  ∀ (k : ℕ), k % 2 ≠ 0 → 5 ≤ k →
    (remainderSum k ∣ totativeSum k ↔
      k ∈ ({3, 4, 6, 8, 10, 16, 30, 54} : Finset ℕ))

theorem main : H1 → H2 → OMA.R_oeis_a343883_c2_R1.H2 := by
  intro h1 h2 k hodd h1k
  by_cases hle : k ≤ 3
  · exact h1 k hodd h1k hle
  · exact h2 k hodd (by omega)

end OMA.R_oeis_a343883_c2_R1_H2_R1
