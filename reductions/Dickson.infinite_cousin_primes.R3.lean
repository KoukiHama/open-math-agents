import FormalConjectures.Wikipedia.Dickson
import Mathlib

-- Reduction Dickson.infinite_cousin_primes.R3 of Dickson.infinite_cousin_primes
-- Credit: @Zauberio

/-!
# Admissible Prime Triplets `(p, p + 2, p + 6)` Imply Infinitely Many Cousin Primes via Shift `p + 2`
-/

namespace OMA.R_Dickson_infinite_cousin_primes_R3

/-- Infinitely many admissible prime triplets `(p, p + 2, p + 6)`. -/
def H1 : Prop :=
  Set.Infinite {p : ℕ | p.Prime ∧ (p + 2).Prime ∧ (p + 6).Prime}

/-- The injective shift `p ↦ p + 2` maps `{p | p, p+2, p+6 prime}` into cousin prime pairs. -/
def H2 : Prop :=
  Set.Infinite {p : ℕ | p.Prime ∧ (p + 2).Prime ∧ (p + 6).Prime} →
    Set.Infinite {q : ℕ | Prime q ∧ Prime (q + 4)}

theorem main : H1 → H2 → type_of% @Dickson.infinite_cousin_primes :=
  fun h1 h2 => (h2 h1).to_subtype

end OMA.R_Dickson_infinite_cousin_primes_R3
