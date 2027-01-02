import FormalConjectures.Wikipedia.AlgebraicNormality
import Mathlib

-- Reduction AlgebraicNormality.irrational_algebraic_normal_in_some_base.R2 of AlgebraicNormality.irrational_algebraic_normal_in_some_base
-- Credit: @Zauberio

/-!
# Decimal (Base-10) Normality of Irrational Algebraic Numbers
-/

namespace OMA.R_AlgebraicNormality_irrational_algebraic_normal_in_some_base_R2

open AlgebraicNormality NormalNumber

/-- Borel's decimal normality conjecture: every irrational algebraic real number is normal in base `10`. -/
def H1 : Prop :=
  ∀ x : ℝ, IsIrrationalAlgebraic x → IsNormalInBase 10 x

/-- Base-10 normality implies normality in some base `b ≥ 2`. -/
def H2 : Prop :=
  ∀ x : ℝ, IsNormalInBase 10 x → ∃ b : ℕ, 2 ≤ b ∧ IsNormalInBase b x

theorem main : H1 → H2 → type_of% @AlgebraicNormality.irrational_algebraic_normal_in_some_base :=
  fun h1 h2 x hx => h2 x (h1 x hx)

end OMA.R_AlgebraicNormality_irrational_algebraic_normal_in_some_base_R2
