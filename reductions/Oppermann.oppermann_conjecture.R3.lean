import FormalConjectures.Wikipedia.Oppermann
import Mathlib

-- Reduction Oppermann.oppermann_conjecture.R3 of Oppermann.oppermann_conjecture
-- Credit: @Zauberio

/-!
# Unified Half-Integer-Square Formulation (`m^2 - 1 < 4p < (m + 1)^2`) of Oppermann's Conjecture
-/

namespace OMA.R_Oppermann_oppermann_conjecture_R3

open Oppermann Finset

/-- Single-quantifier Oppermann: for every `m ≥ 3`, some prime `p` satisfies `m^2 - 1 < 4 * p < (m + 1)^2`. -/
def H1 : Prop :=
  ∀ m : ℕ, 3 ≤ m → ∃ p : ℕ, p.Prime ∧ m ^ 2 - 1 < 4 * p ∧ 4 * p < (m + 1) ^ 2

/-- Parity bridge: `m = 2x - 1` yields `(x(x-1), x^2)` and `m = 2x` (excluding composite `x^2, x(x+1)`) yields `(x^2, x(x+1))`. -/
def H2 : Prop :=
  ∀ x : ℕ, 2 ≤ x →
    (∀ p : ℕ, p.Prime → (2 * x - 1) ^ 2 - 1 < 4 * p → 4 * p < (2 * x - 1 + 1) ^ 2 →
      p ∈ Ioo (x * (x - 1)) (x ^ 2)) ∧
    (∀ p : ℕ, p.Prime → (2 * x) ^ 2 - 1 < 4 * p → 4 * p < (2 * x + 1) ^ 2 →
      p ∈ Ioo (x ^ 2) (x * (x + 1)))

theorem main : H1 → H2 → type_of% @Oppermann.oppermann_conjecture := by
  intro h1 h2 x hx
  obtain ⟨hL, hR⟩ := h2 x hx
  constructor
  · obtain ⟨p, hp, hlo, hhi⟩ := h1 (2 * x - 1) (by omega)
    exact ⟨p, hL p hp hlo hhi, hp⟩
  · obtain ⟨p, hp, hlo, hhi⟩ := h1 (2 * x) (by omega)
    exact ⟨p, hR p hp hlo hhi, hp⟩

end OMA.R_Oppermann_oppermann_conjecture_R3
