import FormalConjectures.Wikipedia.AgohGiuga
import Mathlib

-- Reduction AgohGiuga.agoh_giuga.R2 of AgohGiuga.agoh_giuga
-- Credit: @Zauberio

/-!
# Base Case `p = 2` Split for Agoh's Bernoulli Congruence (`p ≥ 3`)
-/

namespace OMA.R_AgohGiuga_agoh_giuga_R2

open AgohGiuga

/-- Agoh's Bernoulli congruence for all integers `p ≥ 3`. -/
def H1 : Prop :=
  ∀ p ≥ 3, p.Prime ↔ ∃ k : ℤ,
    let B := bernoulli' (p - 1)
    p * B.num + B.den = k * p ^ 2

/-- Explicit verification of Agoh's Bernoulli congruence at `p = 2` (`bernoulli' 1 = 1/2`). -/
def H2 : Prop :=
  (2 : ℕ).Prime ↔ ∃ k : ℤ,
    let B := bernoulli' (2 - 1)
    (2 : ℤ) * B.num + B.den = k * (2 : ℤ) ^ 2

theorem main : H1 → H2 → type_of% @AgohGiuga.agoh_giuga := by
  intro h1 h2 p hp
  rcases eq_or_lt_of_le hp with rfl | hgt
  · exact h2
  · exact h1 p hgt

end OMA.R_AgohGiuga_agoh_giuga_R2
