-- corrects: arxiv-2611.23279
import Mathlib

/-!
# The equilibria of the Rössler flow at a = b = 0.2, c = 5.7

Source: https://arxiv.org/abs/2611.23279 (Theophile Caby, Existence of SRB measures for some
Rössler systems); the flow (1) at the classical parameters.
Credit: @pankajarm

Background result. Whether the flow `ẋ = -(y+z)`, `ẏ = x + a y`, `ż = b + z (x - c)` has an SRB
measure at exactly `a = b = 0.2`, `c = 5.7` is not decided here. This edition proves facts about
its equilibria at those parameters: the vector field has exactly two zeros, `(a z, -z, z)` with
`z = (c ∓ √(c² - 4ab)) / (2a)`; `jac p` is its derivative at every point; and at the inner
equilibrium (the minus sign) the characteristic polynomial of the derivative is
`(X - λ₀) ((X - α)² + ω²)` with `λ₀ < 0 < α, ω`: its roots are `λ₀ < 0` and `α ± iω` (the
saddle-focus type of that equilibrium). Invariant manifolds, the outer equilibrium's type and the
Poincaré map are not treated. Points are modelled as `Fin 3 → ℝ` with coordinates `(x, y, z)`.
-/

namespace OMA.S_arxiv_2611_23279_c2

open Polynomial

/-- The Rössler vector field at `a = b = 1/5`, `c = 57/10`. -/
noncomputable def field (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-(p 1 + p 2), p 0 + (1/5) * p 1, 1/5 + p 2 * (p 0 - 57/10)]

/-- The matrix of partial derivatives of `field` at `p`. -/
noncomputable def jac (p : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, -1, -1; 1, 1/5, 0; p 2, 0, p 0 - 57/10]

/-- The point `(a z, -z, z)`. -/
noncomputable def eqPt (z : ℝ) : Fin 3 → ℝ := ![(1/5) * z, -z, z]

/-- `z` of the inner equilibrium, `(c - √(c² - 4ab)) / (2a)`. -/
noncomputable def zIn : ℝ := (57/10 - Real.sqrt ((57/10) ^ 2 - 4 * (1/5) * (1/5))) / (2 * (1/5))

/-- `z` of the outer equilibrium, `(c + √(c² - 4ab)) / (2a)`. -/
noncomputable def zOut : ℝ := (57/10 + Real.sqrt ((57/10) ^ 2 - 4 * (1/5) * (1/5))) / (2 * (1/5))

theorem main :
    (∀ p : Fin 3 → ℝ, field p = 0 ↔ p = eqPt zIn ∨ p = eqPt zOut) ∧ eqPt zIn ≠ eqPt zOut ∧
    (∀ p : Fin 3 → ℝ, HasFDerivAt field (Matrix.toLin' (jac p)).toContinuousLinearMap p) ∧
    ∃ l α ω : ℝ, l < 0 ∧ 0 < α ∧ 0 < ω ∧
      (jac (eqPt zIn)).charpoly = (X - C l) * ((X - C α) ^ 2 + C (ω ^ 2)) := by
  sorry

end OMA.S_arxiv_2611_23279_c2
