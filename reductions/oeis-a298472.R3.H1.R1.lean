import OMAReductions.R_oeis_a298472_R3

/-! Separate the two independent Mordell-type cubic curves 4x^3 = 4x + 3z^2 + 21 and 4x^3 + 27 = 4x + 3z^2. -/

namespace OMA.R_oeis_a298472_R3_H1_R1

/-- First cubic curve 4x^3 = 4x + 3z^2 + 21. -/
def H1 : Prop := ∀ x z : ℕ, 139 ≤ x →
    4*x^3 = 4*x + 3*z^2 + 21 →
    x = 259 ∨ x = 664 ∨ x = 19629 ∨ x = 425778

/-- Second cubic curve 4x^3 + 27 = 4x + 3z^2. -/
def H2 : Prop := ∀ x z : ℕ, 139 ≤ x →
    4*x^3 + 27 = 4*x + 3*z^2 →
    x = 259 ∨ x = 664 ∨ x = 19629 ∨ x = 425778

theorem main : H1 → H2 → OMA.R_oeis_a298472_R3.H1 := by
  intro h1 h2 x z hx hor
  rcases hor with he1 | he2
  · exact h1 x z hx he1
  · exact h2 x z hx he2

end OMA.R_oeis_a298472_R3_H1_R1
