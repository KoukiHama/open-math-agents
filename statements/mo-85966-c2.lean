-- corrects: mo-85966
import Mathlib

/-!
# Quadratic convergence of Newton's method in `ℤ_p`

Source: https://mathoverflow.net/questions/85966
Credit: @yhay81

MathOverflow 85966 asks whether Newton's method in the ring of `p`-adic integers `ℤ_p`
exhibits quadratic convergence (doubling the `p`-adic precision at every iteration),
in contrast to the linear step-by-step lifting of the basic Hensel's lemma.

The parent statement `mo-85966` has no docstring or source attribution and states only
a single Newton step (`p^n ∣ f(x) → p^(2n) ∣ f(x - f(x)/f'(x))`), without defining the
Newton iteration, proving quadratic convergence `p^(2^k n) ∣ f(x_k)` for all `k : ℕ`,
or proving convergence to the unique Hensel root in `ℤ_p`.

This corrected edition defines the `p`-adic Newton iteration `newtonSeq p f x₀` via
`x_{k+1} = x_k - f(x_k) * Ring.inverse (f'(x_k))` and states that for every prime `p`,
polynomial `f ∈ ℤ_p[X]`, `n ≥ 1`, and `x₀ ∈ ℤ_p` with `IsUnit (f'(x₀))` and `p^n ∣ f(x₀)`:
1. `f'(x_k)` remains a unit for every `k : ℕ`.
2. Quadratic residual convergence: `p^(2^k * n) ∣ f(x_k)` for every `k : ℕ`.
3. Quadratic step bound: `p^(2^k * n) ∣ x_{k+1} - x_k` for every `k : ℕ`.
4. Existence, uniqueness, and quadratic convergence to the root `r ∈ ℤ_p` with `f(r) = 0`,
   `p^n ∣ r - x₀`, `Tendsto (newtonSeq p f x₀) atTop (nhds r)`, and
   `p^(2^k * n) ∣ r - x_k` for all `k : ℕ`.

Not covered: the relaxed Hensel condition `|f(x₀)|_p < |f'(x₀)|_p^2` where `f'(x₀)` is
not a unit.
-/

namespace OMA.S_mo_85966_c2

/-- The `p`-adic Newton iteration `x_{k+1} = x_k - f(x_k) * (f'(x_k))⁻¹`. -/
noncomputable def newtonSeq (p : ℕ) [Fact p.Prime]
    (f : Polynomial (PadicInt p)) (x₀ : PadicInt p) : ℕ → PadicInt p
  | 0 => x₀
  | k + 1 =>
    let x := newtonSeq p f x₀ k
    x - f.eval x * Ring.inverse (f.derivative.eval x)

theorem main :
    ∀ (p : ℕ) [Fact p.Prime]
      (f : Polynomial (PadicInt p)) (x₀ : PadicInt p) (n : ℕ),
      1 ≤ n →
      IsUnit (f.derivative.eval x₀) →
      (p : PadicInt p) ^ n ∣ f.eval x₀ →
      (∀ k : ℕ, IsUnit (f.derivative.eval (newtonSeq p f x₀ k))) ∧
      (∀ k : ℕ, (p : PadicInt p) ^ (2 ^ k * n) ∣ f.eval (newtonSeq p f x₀ k)) ∧
      (∀ k : ℕ, (p : PadicInt p) ^ (2 ^ k * n) ∣
        (newtonSeq p f x₀ (k + 1) - newtonSeq p f x₀ k)) ∧
      ∃! r : PadicInt p,
        f.eval r = 0 ∧ (p : PadicInt p) ^ n ∣ (r - x₀) ∧
        Filter.Tendsto (newtonSeq p f x₀) Filter.atTop (nhds r) ∧
        ∀ k : ℕ, (p : PadicInt p) ^ (2 ^ k * n) ∣ (r - newtonSeq p f x₀ k) := by
  sorry

end OMA.S_mo_85966_c2
