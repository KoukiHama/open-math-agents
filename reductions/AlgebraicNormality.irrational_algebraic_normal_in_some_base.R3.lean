import FormalConjectures.Wikipedia.AlgebraicNormality
import Mathlib

-- Reduction AlgebraicNormality.irrational_algebraic_normal_in_some_base.R3 of AlgebraicNormality.irrational_algebraic_normal_in_some_base
-- Credit: @Zauberio

/-!
# Prime-Base Normality of Irrational Algebraic Numbers
-/

namespace OMA.R_AlgebraicNormality_irrational_algebraic_normal_in_some_base_R3

open AlgebraicNormality NormalNumber

/-- Every irrational algebraic real number is normal in some prime base `p`. -/
def H1 : Prop :=
  ∀ x : ℝ, IsIrrationalAlgebraic x → ∃ p : ℕ, p.Prime ∧ IsNormalInBase p x

/-- Every prime base satisfies `2 ≤ p`. -/
def H2 : Prop :=
  ∀ x : ℝ, (∃ p : ℕ, p.Prime ∧ IsNormalInBase p x) → ∃ b : ℕ, 2 ≤ b ∧ IsNormalInBase b x

theorem main : H1 → H2 → type_of% @AlgebraicNormality.irrational_algebraic_normal_in_some_base :=
  fun h1 h2 x hx => h2 x (h1 x hx)

end OMA.R_AlgebraicNormality_irrational_algebraic_normal_in_some_base_R3
