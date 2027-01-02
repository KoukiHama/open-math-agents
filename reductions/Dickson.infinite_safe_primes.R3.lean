import FormalConjectures.Wikipedia.Dickson
import Mathlib

-- Reduction Dickson.infinite_safe_primes.R3 of Dickson.infinite_safe_primes
-- Credit: @Zauberio

/-!
# Admissible Length-4 Cunningham Chains `(p, 2p + 1, 4p + 3, 8p + 7)` Imply Infinitely Many Safe Primes
-/

namespace OMA.R_Dickson_infinite_safe_primes_R3

/-- Unbounded admissible length-4 Cunningham chains of the first kind. -/
def H1 : Prop :=
  ∀ N : ℕ, ∃ p : ℕ, N < p ∧ p.Prime ∧ (2 * p + 1).Prime ∧ (4 * p + 3).Prime ∧ (8 * p + 7).Prime

/-- Bridge from unbounded `Nat.Prime` safe-prime pairs to `Set.Infinite` in `_root_.Prime` form. -/
def H2 : Prop :=
  (∀ N : ℕ, ∃ p : ℕ, N < p ∧ p.Prime ∧ (2 * p + 1).Prime) →
    Set.Infinite {p : ℕ | Prime p ∧ Prime (2 * p + 1)}

theorem main : H1 → H2 → type_of% @Dickson.infinite_safe_primes := by
  intro hCun hBridge
  refine (hBridge fun N => ?_).to_subtype
  obtain ⟨p, hgt, hp, h2p, _, _⟩ := hCun N
  exact ⟨p, hgt, hp, h2p⟩

end OMA.R_Dickson_infinite_safe_primes_R3
