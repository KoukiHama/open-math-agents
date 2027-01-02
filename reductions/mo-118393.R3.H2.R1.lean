import OMAReductions.R_mo_118393_R3

/-! Separate the triangular case (n = 3) from odd polygons with n >= 5 sides. -/

namespace OMA.R_mo_118393_R3_H2_R1

open OMA.S_mo_118393
open scoped RealInnerProductSpace

/-- Triangular case n = 3. -/
def H1 : Prop :=
  ∀ (m : ℕ), 3 < m → NGonalBilliardsConjecture m → NGonalBilliardsConjecture 3

/-- Higher odd polygons n >= 5. -/
def H2 : Prop :=
  ∀ (n m : ℕ), n % 2 ≠ 0 → 5 ≤ n → n < m →
    NGonalBilliardsConjecture m → NGonalBilliardsConjecture n

theorem main : H1 → H2 → OMA.R_mo_118393_R3.H2 := by
  intro h1 h2 n m hodd h3 hnm hconj
  by_cases hn3 : n = 3
  · subst hn3; exact h1 m hnm hconj
  · exact h2 n m hodd (by omega) hnm hconj

end OMA.R_mo_118393_R3_H2_R1
