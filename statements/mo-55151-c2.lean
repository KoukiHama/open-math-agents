-- corrects: mo-55151
import Mathlib

/-!
# Stable distributions for the Lindeberg exchange strategy

Source: https://mathoverflow.net/questions/55151
Credit: @yhay81

MathOverflow 55151 asks whether Terence Tao's Lindeberg exchange strategy applies to
general stable distributions (not just Gaussians).

The parent statement `mo-55151` restricts to the single special case of the standard
Cauchy distribution (`α = 1`, `σ = 1`) with quadratic Fourier discrepancy (`β = 2`).

This corrected edition states the Lindeberg exchange convergence theorem for every
symmetric `α`-stable reference law (`0 < α ≤ 2`, arbitrary scale `σ > 0`, characteristic
function `t ↦ exp (-σ * |t| ^ α)`) and every Fourier-discrepancy exponent `β > α`:
for `n`-fold convolutions normalized by `n ^ (-1 / α)`,
1. the characteristic function error satisfies the explicit Lindeberg bound
   `‖charFun (A n) t - charFun S t‖ ≤ C * |t| ^ β * (n : ℝ) ^ (1 - β / α)` for all `n ≥ 1`
   and all `t : ℝ`, and
2. `A n` converges weakly to `S` as `n → ∞`.

Not covered: non-symmetric `α`-stable laws (skewness `β_skew ≠ 0`) and nonlinear
multivariate test functions `F(X_1, ..., X_n)`.
-/

namespace OMA.S_mo_55151_c2

open MeasureTheory Filter Topology
open scoped MeasureTheory

/-- The `n`-fold convolution power of a measure on `ℝ`. -/
noncomputable def sums (μ : Measure ℝ) : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | n + 1 => (sums μ n).conv μ

/-- The `n`-fold convolution normalized by `n ^ (-1 / α)` for an `α`-stable law. -/
noncomputable def normalizedSums (α : ℝ) (μ : Measure ℝ) (n : ℕ) : Measure ℝ :=
  (sums μ n).map (fun x => (n : ℝ) ^ (-(1 / α)) * x)

theorem main :
    ∀ (α σ β : ℝ), 0 < α → α ≤ 2 → 0 < σ → α < β →
    ∀ (S D : ProbabilityMeasure ℝ),
      (∀ t : ℝ, charFun (S : Measure ℝ) t = (Real.exp (-σ * |t| ^ α) : ℂ)) →
      (∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ,
        ‖charFun (D : Measure ℝ) t - charFun (S : Measure ℝ) t‖ ≤ C * |t| ^ β) →
      ∀ A : ℕ → ProbabilityMeasure ℝ,
        (∀ n, (A n : Measure ℝ) = normalizedSums α D n) →
        (∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n → ∀ t : ℝ,
          ‖charFun (A n : Measure ℝ) t - charFun (S : Measure ℝ) t‖ ≤
            C * |t| ^ β * (n : ℝ) ^ (1 - β / α)) ∧
        Tendsto A atTop (𝓝 S) := by
  sorry

end OMA.S_mo_55151_c2
