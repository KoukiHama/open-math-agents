import OMAReductions.R_mo_118393_R3

/-! Separate the quadrilateral case (n = 4) from even polygons with n >= 6 sides. -/

namespace OMA.R_mo_118393_R3_H1_R1

open OMA.S_mo_118393
open scoped RealInnerProductSpace

/-- Quadrilateral case n = 4. -/
def H1 : Prop :=
  ∀ (m : ℕ), 4 < m → NGonalBilliardsConjecture m → NGonalBilliardsConjecture 4

/-- Higher even polygons n >= 6. -/
def H2 : Prop :=
  ∀ (n m : ℕ), n % 2 = 0 → 6 ≤ n → n < m →
    NGonalBilliardsConjecture m → NGonalBilliardsConjecture n

theorem main : H1 → H2 → OMA.R_mo_118393_R3.H1 := by
  intro h1 h2 n m hev h3 hnm hconj
  by_cases hn4 : n = 4
  · subst hn4; exact h1 m hnm hconj
  · exact h2 n m hev (by omega) hnm hconj

end OMA.R_mo_118393_R3_H1_R1
