import FormalConjectures.Wikipedia.AgohGiuga
import Mathlib

-- Reduction AgohGiuga.agoh_giuga.R3 of AgohGiuga.agoh_giuga
-- Credit: @Zauberio

/-!
# Divisibility Formulation (`p^2 ∣ p * B.num + B.den`) of Agoh's Conjecture
-/

namespace OMA.R_AgohGiuga_agoh_giuga_R3

open AgohGiuga

/-- Divisibility form of Agoh's conjecture: `p.Prime ↔ p^2 ∣ p * B.num + B.den`. -/
def H1 : Prop :=
  ∀ p ≥ 2, p.Prime ↔
    let B := bernoulli' (p - 1)
    ((p : ℤ) ^ 2 ∣ (p : ℤ) * B.num + B.den)

/-- Equivalence between `d ∣ a` and `∃ k : ℤ, a = k * d`. -/
def H2 : Prop :=
  ∀ a d : ℤ, (d ∣ a) ↔ ∃ k : ℤ, a = k * d

theorem main : H1 → H2 → type_of% @AgohGiuga.agoh_giuga := by
  intro h1 h2 p hp
  exact (h1 p hp).trans (h2 _ _)

end OMA.R_AgohGiuga_agoh_giuga_R3
