import FormalConjectures.Wikipedia.Hall
import Mathlib

-- Reduction Hall.hall_conjecture.R2 of Hall.hall_conjecture
-- Credit: @Zauberio

/-!
# Unit-Fraction Square-Root Form of Hall's Conjecture
-/

namespace OMA.R_Hall_hall_conjecture_R2

open Hall Real

/-- Existence of a unit-fraction constant `1 / (k + 1)` with `|y^2 - x^3| > (1 / (k + 1)) * √|x|`. -/
def H1 : Prop :=
  ∃ k : ℕ, ∀ x y : ℤ, y ^ 2 ≠ x ^ 3 →
    ((|y ^ 2 - x ^ 3| : ℤ) : ℝ) > (1 / ((k : ℝ) + 1)) * Real.sqrt (|(x : ℝ)|)

/-- Bridge from unit-fraction `Real.sqrt` form to `HallConjectureExp 2⁻¹`. -/
def H2 : Prop :=
  ∀ k : ℕ,
    (∀ x y : ℤ, y ^ 2 ≠ x ^ 3 →
      ((|y ^ 2 - x ^ 3| : ℤ) : ℝ) > (1 / ((k : ℝ) + 1)) * Real.sqrt (|(x : ℝ)|)) →
    HallConjectureExp 2⁻¹

theorem main : H1 → H2 → type_of% @Hall.hall_conjecture := by
  rintro ⟨k, hk⟩ h2
  exact h2 k hk

end OMA.R_Hall_hall_conjecture_R2
