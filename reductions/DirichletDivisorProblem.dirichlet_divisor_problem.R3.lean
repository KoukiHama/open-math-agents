import FormalConjectures.Wikipedia.DirichletDivisorProblem
import Mathlib

-- Reduction DirichletDivisorProblem.dirichlet_divisor_problem.R3 of DirichletDivisorProblem.dirichlet_divisor_problem
-- Credit: @Zauberio

/-!
# Countable Unit-Fraction Exponent Reduction (`1/4 + 1/(k + 1)`) for Dirichlet's Divisor Problem
-/

namespace OMA.R_DirichletDivisorProblem_dirichlet_divisor_problem_R3

open DirichletDivisorProblem Filter Asymptotics

/-- Dirichlet divisor bound along the countable unit-fraction sequence `ε_k = 1 / (k + 1)`. -/
def H1 : Prop :=
  ∀ k : ℕ, divisorError =O[atTop] fun x : ℝ => x ^ ((1 : ℝ) / 4 + 1 / ((k : ℝ) + 1))

/-- Archimedean exponent selection and `IsBigO` monotonicity of real powers at `atTop`. -/
def H2 : Prop :=
  ∀ ε > (0 : ℝ), ∃ k : ℕ,
    (fun x : ℝ => x ^ ((1 : ℝ) / 4 + 1 / ((k : ℝ) + 1))) =O[atTop]
      fun x : ℝ => x ^ ((1 : ℝ) / 4 + ε)

theorem main : H1 → H2 → type_of% @DirichletDivisorProblem.dirichlet_divisor_problem := by
  intro h1 h2 ε hε
  obtain ⟨k, hmono⟩ := h2 ε hε
  exact (h1 k).trans hmono

end OMA.R_DirichletDivisorProblem_dirichlet_divisor_problem_R3
