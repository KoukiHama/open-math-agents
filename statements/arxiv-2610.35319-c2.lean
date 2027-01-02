-- corrects: arxiv-2610.35319
import Mathlib

/-!
# The linearized water tank does not reach the even Fourier modes

Source: https://arxiv.org/abs/2610.35319 (Constantinos Kitsos, quadratic response of the moving
water tank at T = 3), Section II-A, system (5).
Credit: @pankajarm

Background result. Local nonlinear controllability of the tank at `T = 3` is not proved here. This
edition proves the fact that makes the question a second-order one: in the modal form (5) of the
linearized equations (3), `ȧₙ = -nπ bₙ`, `ḃₙ = nπ aₙ - βₙ f`, the input coefficient `βₙ` is
`∫₀¹ √2 sin(nπx) dx = √2 (1 - (-1)ⁿ)/(nπ)` (the projection of the uniform acceleration `-f` on the
`n`-th sine mode); it vanishes for even `n` and not for odd `n`; and for even `n` the mode
started at rest stays at rest, `aₙ = bₙ = 0` at all times, for every input `f`. The passage from
the PDE (3) to the modal system (5) is taken from the paper, not derived here.
-/

namespace OMA.S_arxiv_2610_35319_c2

open Real

/-- The input coefficient `βₙ = √2 (1 - (-1)ⁿ) / (nπ)` of system (5). -/
noncomputable def beta (n : ℕ) : ℝ := Real.sqrt 2 * (1 - (-1) ^ n) / (n * π)

theorem main :
    (∀ n : ℕ, 1 ≤ n → ∫ x in (0 : ℝ)..1, Real.sqrt 2 * Real.sin (n * π * x) = beta n) ∧
    (∀ n : ℕ, Even n → beta n = 0) ∧
    (∀ n : ℕ, Odd n → beta n ≠ 0) ∧
    ∀ n : ℕ, Even n → ∀ (f a b : ℝ → ℝ),
      (∀ t, HasDerivAt a (-(n * π) * b t) t) →
      (∀ t, HasDerivAt b (n * π * a t - beta n * f t) t) →
      a 0 = 0 → b 0 = 0 → ∀ t, a t = 0 ∧ b t = 0 := by
  sorry

end OMA.S_arxiv_2610_35319_c2
