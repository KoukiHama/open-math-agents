-- corrects: mo-184228
import Mathlib

/-!
# Log of the Euclidean heat kernel in arbitrary dimension: exact formula, triangle defect, and Varadhan limit

Source: https://mathoverflow.net/questions/184228
Credit: @yhay81

On `ℝ^d` (`d ≥ 1`), the heat kernel of `Δ / 2` is
`p_t(x, y) = (2 π t)^(-d / 2) exp(-‖x - y‖² / (2 t))`.
Its logarithmic cost `c_t(x, y) = -2 t log p_t(x, y)` equals
`‖x - y‖² + d t log(2 π t)`.

Whereas the parent statement `mo-184228` hardcoded only dimension `d = 1` (`ℝ`) and omitted
the short-time Varadhan limit `t → 0⁺`, this corrected edition states for every dimension
`d ≥ 1`:
1. Exact formula: `cost d t x y = ‖x - y‖ ^ 2 + (d : ℝ) * t * Real.log (2 * Real.pi * t)`
   for all `t > 0` and `x, y : EuclideanSpace ℝ (Fin d)`.
2. Unbounded triangle defect: for every `t > 0` and `C : ℝ`, there exist `x, y, z` with
   `cost d t x z > cost d t x y + cost d t y z + C`.
3. Short-time Varadhan limit: for all `x, y : EuclideanSpace ℝ (Fin d)`,
   `Tendsto (fun t => cost d t x y) (𝓝[>] 0) (𝓝 (‖x - y‖ ^ 2))`.

Not covered: curved Riemannian manifolds or general elliptic operators.
-/

namespace OMA.S_mo_184228_c2

open Filter Topology

/-- The Euclidean heat kernel of `Δ / 2` on `ℝ^d` at time `t`. -/
noncomputable def heat (d : ℕ) (t : ℝ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-(‖x - y‖ ^ 2) / (2 * t)) / (2 * Real.pi * t) ^ ((d : ℝ) / 2)

/-- The logarithmic heat-kernel cost `-2 t log p_t(x, y)` on `ℝ^d`. -/
noncomputable def cost (d : ℕ) (t : ℝ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -2 * t * Real.log (heat d t x y)

theorem main :
    ∀ (d : ℕ), 1 ≤ d →
      (∀ (t : ℝ) (x y : EuclideanSpace ℝ (Fin d)), 0 < t →
        cost d t x y = ‖x - y‖ ^ 2 + (d : ℝ) * t * Real.log (2 * Real.pi * t)) ∧
      (∀ (t : ℝ), 0 < t → ∀ C : ℝ, ∃ x y z : EuclideanSpace ℝ (Fin d),
        cost d t x z > cost d t x y + cost d t y z + C) ∧
      (∀ (x y : EuclideanSpace ℝ (Fin d)),
        Tendsto (fun t => cost d t x y) (𝓝[>] 0) (𝓝 (‖x - y‖ ^ 2))) := by
  sorry

end OMA.S_mo_184228_c2
