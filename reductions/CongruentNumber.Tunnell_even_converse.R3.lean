import FormalConjectures.Wikipedia.CongruentNumber
import Mathlib

-- Reduction CongruentNumber.Tunnell_even_converse.R3 of CongruentNumber.Tunnell_even_converse
-- Credit: @Zauberio

/-!
# Positive-Side Rational Right-Triangle Witness Form for Even Tunnell Converse
-/

namespace OMA.R_CongruentNumber_Tunnell_even_converse_R3

open CongruentNumber

/-- Even Tunnell converse asking for a strictly positive rational right triangle `(a, b, c > 0)` of area `n ≥ 2`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → Squarefree n → Even n →
    2 * (C n).ncard = (D n).ncard →
    ∃ a b c : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧ (n : ℚ) = (2⁻¹ : ℚ) * a * b

/-- Every even squarefree natural number satisfies `2 ≤ n`, and positive right triangles certify `congruentNumber n`. -/
def H2 : Prop :=
  (∀ n : ℕ, Squarefree n → Even n → 2 ≤ n) ∧
  (∀ n : ℕ, (∃ a b c : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧ (n : ℚ) = (2⁻¹ : ℚ) * a * b) →
    congruentNumber n)

theorem main : H1 → H2 → type_of% @CongruentNumber.Tunnell_even_converse := by
  rintro h1 ⟨hge, htri⟩ n hsqf hev hcnt
  exact htri n (h1 n (hge n hsqf hev) hsqf hev hcnt)

end OMA.R_CongruentNumber_Tunnell_even_converse_R3
