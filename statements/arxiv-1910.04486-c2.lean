-- corrects: arxiv-1910.04486
import Mathlib

/-!
# Stationary viscous Hamilton-Jacobi equation: exact solvability threshold in one dimension for q = 2

Source: https://arxiv.org/abs/1910.04486 (Minh-Phuong Tran, Thanh-Nhan Nguyen, October 2019)
Credit: @pankajarm

## The question

From the abstract: for the quasilinear Riccati type equation, the stationary version of the viscous
Hamilton-Jacobi (Kardar-Parisi-Zhang) equation, schematically `-div A(x, ∇u) = |∇u|^q + μ`,
"the existence of solutions to this type of equation under some assumptions and requirements, still
remains an interesting open problem at the moment". The site asks under which assumptions on the
data a solution exists. The paper gives a sufficient condition (data small in Lorentz-Morrey norms).

## What is stated

This is a PARTIAL result: the exact answer in the simplest case. Dimension one, `A(x, ξ) = ξ` (the
Laplacian), `q = 2`, the interval `(0, 1)` with zero Dirichlet data, and a constant datum `μ = λ` (written `lam` in the Lean code).

`IsClassicalSolution q λ u u1 u2` says: `u` and `u1` are continuous on `[0, 1]`, at every interior
point `u' = u1` and `u1' = u2`, the equation `-u2 = |u1|^q + λ` holds there, and `u(0) = u(1) = 0`.

`main`: for every real `λ`, a classical solution with `q = 2` exists if and only if `λ < π²`, the
first Dirichlet eigenvalue of `-d²/dx²` on `(0, 1)`.

So even for a smooth bounded datum a smallness condition is necessary, and here it is sharp.

Not covered: higher dimensions, exponents `q ≠ 2`, degenerate or nonlinear `A`, measure data and
renormalized solutions, and the Lorentz-Morrey conditions of the paper.

## How it is settled

The substitution `w = e^u` (Cole-Hopf) turns the equation into `w'' = -λ w` with `w(0) = w(1) = 1`.
For `0 ≤ λ < π²` the solution is `u = log(cos(√λ (x - 1/2)) / cos(√λ / 2))`. For `λ < 0` it is the
same with `cosh` and `√(-λ)`. For `λ ≥ π²` we test against `sin(πx)`: the function
`w' sin(πx) - π w cos(πx)` has derivative `(π² - λ) w sin(πx) ≤ 0`, yet it rises by `2π` from `0`
to `1`. This is classical.

## Earlier work

- The `q = 2` case is classical: the Cole-Hopf substitution reduces it to a linear eigenvalue
  problem, and this threshold is well known. Only the Lean proof is new.
- The parent `statements/arxiv-1910.04486.lean` states a one-variable calculus fact from the proof
  of the paper's main theorem (the properties of `g(y) = (cy + ca)^(θ/(θ-1)) - y`), without the
  equation. It was flagged in content/community_review.json on 2026-12-13.
-/

open Set Real

namespace OMA.S_arxiv_1910_04486_c2

/-- A classical solution of the one-dimensional quasilinear Riccati-type problem
`-u'' = |u'|^q + lam` on `(0, 1)` with `u(0) = u(1) = 0`: `u` and `u1 = u'` are continuous on
`[0, 1]`, twice differentiable inside with `u'' = u2`, and the equation holds inside. -/
def IsClassicalSolution (q lam : ℝ) (u u1 u2 : ℝ → ℝ) : Prop :=
  ContinuousOn u (Icc 0 1) ∧ ContinuousOn u1 (Icc 0 1) ∧
  (∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt u (u1 x) x ∧ HasDerivAt u1 (u2 x) x ∧
    -u2 x = |u1 x| ^ q + lam) ∧
  u 0 = 0 ∧ u 1 = 0

theorem main :
    ∀ lam : ℝ, (∃ u u1 u2 : ℝ → ℝ, IsClassicalSolution 2 lam u u1 u2) ↔ lam < π ^ 2 := by
  sorry

end OMA.S_arxiv_1910_04486_c2
