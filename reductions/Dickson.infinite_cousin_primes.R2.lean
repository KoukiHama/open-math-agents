import FormalConjectures.Wikipedia.Dickson
import Mathlib

-- Reduction Dickson.infinite_cousin_primes.R2 of Dickson.infinite_cousin_primes
-- Credit: @Zauberio

/-!
# Admissible Prime Triplets `(p, p + 4, p + 6)` Imply Infinitely Many Cousin Primes
-/

namespace OMA.R_Dickson_infinite_cousin_primes_R2

/-- Unbounded admissible prime triplets `(p, p + 4, p + 6)`. -/
def H1 : Prop :=
  ∀ N : ℕ, ∃ p : ℕ, N < p ∧ p.Prime ∧ (p + 4).Prime ∧ (p + 6).Prime

/-- Unbounded prime pairs in `Nat.Prime` form yield `Set.Infinite` in `_root_.Prime` form. -/
def H2 : Prop :=
  (∀ N : ℕ, ∃ p : ℕ, N < p ∧ p.Prime ∧ (p + 4).Prime) →
    Set.Infinite {p : ℕ | Prime p ∧ Prime (p + 4)}

theorem main : H1 → H2 → type_of% @Dickson.infinite_cousin_primes := by
  intro hTrip hBridge
  refine (hBridge fun N => ?_).to_subtype
  obtain ⟨p, hgt, hp, hp4, _⟩ := hTrip N
  exact ⟨p, hgt, hp, hp4⟩

end OMA.R_Dickson_infinite_cousin_primes_R2
