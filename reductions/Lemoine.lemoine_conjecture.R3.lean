import FormalConjectures.Wikipedia.Lemoine
import Mathlib

-- Reduction Lemoine.lemoine_conjecture.R3 of Lemoine.lemoine_conjecture
-- Credit: @Zauberio

/-!
# Odd-Prime Lemoine (`n ≥ 9`) Plus Base Case `7 = 3 + 2 * 2`
-/

namespace OMA.R_Lemoine_lemoine_conjecture_R3

open Lemoine

/-- Every odd integer `n > 8` is expressible as `p + 2 * q` with both `p` and `q` odd primes. -/
def H1 : Prop :=
  ∀ n : ℕ, 8 < n → Odd n → ∃ p q : ℕ, OddPrime p ∧ OddPrime q ∧ p + 2 * q = n

/-- Base case `n = 7` (`3 + 2 * 2 = 7`) and odd parity case split `6 < n → n = 7 ∨ 8 < n`. -/
def H2 : Prop :=
  (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 2 * q = 7) ∧
  (∀ n : ℕ, 6 < n → Odd n → n = 7 ∨ 8 < n)

theorem main : H1 → H2 → type_of% @Lemoine.lemoine_conjecture := by
  rintro h1 ⟨h7, hsplit⟩ n hn hodd
  rcases hsplit n hn hodd with rfl | h8
  · exact h7
  · obtain ⟨p, q, hp, hq, heq⟩ := h1 n h8 hodd
    exact ⟨p, q, hp.2, hq.2, heq⟩

end OMA.R_Lemoine_lemoine_conjecture_R3
