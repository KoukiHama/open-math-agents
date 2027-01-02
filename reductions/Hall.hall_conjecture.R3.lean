import FormalConjectures.Wikipedia.Hall
import Mathlib

-- Reduction Hall.hall_conjecture.R3 of Hall.hall_conjecture
-- Credit: @Zauberio

/-!
# Pure Integer Quadratic Diophantine Form of Hall's Conjecture (`M^2 * (y^2 - x^3)^2 > |x|`)
-/

namespace OMA.R_Hall_hall_conjecture_R3

open Hall

/-- Pure `ℤ` quadratic form of Hall's conjecture: `∃ M > 0, ∀ x y, y^2 ≠ x^3 → M^2 * (y^2 - x^3)^2 > |x|`. -/
def H1 : Prop :=
  ∃ M : ℕ, 0 < M ∧ ∀ x y : ℤ, y ^ 2 ≠ x ^ 3 →
    (M : ℤ) ^ 2 * (y ^ 2 - x ^ 3) ^ 2 > |x|

/-- Bridge from pure `ℤ` quadratic inequality `M^2 * (y^2 - x^3)^2 > |x|` to `HallConjectureExp 2⁻¹`. -/
def H2 : Prop :=
  ∀ M : ℕ, 0 < M →
    (∀ x y : ℤ, y ^ 2 ≠ x ^ 3 → (M : ℤ) ^ 2 * (y ^ 2 - x ^ 3) ^ 2 > |x|) →
    HallConjectureExp 2⁻¹

theorem main : H1 → H2 → type_of% @Hall.hall_conjecture := by
  rintro ⟨M, hM, hIneq⟩ h2
  exact h2 M hM hIneq

end OMA.R_Hall_hall_conjecture_R3
