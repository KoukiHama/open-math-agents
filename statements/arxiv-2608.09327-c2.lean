-- corrects: arxiv-2608.09327
import Mathlib

/-!
Fully discrete multi-entropy-stable bound-preserving high-order schemes for relativistic Euler
equations, https://arxiv.org/abs/2608.09327 (Linfeng Xu, Kailiang Wu)

Question: extend the paper's construction (Lax-Friedrichs flux, "weak entropy budgets" for the cell
averages of a high-order scheme, one cellwise projection) from the special relativistic Euler
equations to other hyperbolic conservation laws.

Partial answer: the construction works for every scalar conservation law `u_t + f(u)_x = 0` in one space
dimension, for one forward Euler step on a periodic mesh. Let `|f'| ≤ α` on `[m, M]`, let the
quadrature weights be positive with sum `1`, and let `lam * α ≤` the two end weights
(`lam = Δt/Δx`). Then `main` says, for nodal data in `[m, M]`, differentiable `f`, and a finite family of
differentiable convex entropy pairs:
(1) the new cell averages lie in `[m, M]` and satisfy the cell entropy inequality for every entropy of
the family; (2) for any candidate nodal values `V` with these averages, the scaling parameters
`θ ∈ [0, 1]` for which the limited values stay in `[m, M]` and satisfy all the entropy inequalities
form an interval `[0, θ*]`, with `θ* > 0` when (1) holds strictly; the scaling keeps the averages;
(3) the total mass is conserved and, after limiting, each total entropy does not increase.
Not covered: systems with more than one component (magnetohydrodynamics, general relativistic
hydrodynamics), several space dimensions, several-stage time stepping, and the design order of accuracy
of the limited scheme. The two-point inequality behind (1) is standard for scalar monotone schemes
(Crandall and Majda); the route is the one of the paper. We did not check whether this
fully discrete scalar statement is in the literature.
The parent stated only that the relativistic admissible set is open and convex.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2608_09327_c2

/-- Lax-Friedrichs flux between the states `a` and `b`, for the density `u` with flux `g`. -/
noncomputable def lfFlux (α : ℝ) (g u : ℝ → ℝ) (a b : ℝ) : ℝ :=
  (g a + g b) / 2 - α * (u b - u a) / 2

/-- One forward Euler step for the cell mean of the density `u` with flux `g`. The cell `j` of the
periodic mesh `ZMod N` has nodal values `U j 0, ..., U j (last)` and quadrature weights `w`. -/
noncomputable def step {N n : ℕ} (α lam : ℝ) (w : Fin (n + 2) → ℝ) (g u : ℝ → ℝ)
    (U : ZMod N → Fin (n + 2) → ℝ) (j : ZMod N) : ℝ :=
  ∑ ν, w ν * u (U j ν) - lam * (lfFlux α g u (U j (Fin.last _)) (U (j + 1) 0)
    - lfFlux α g u (U (j - 1) (Fin.last _)) (U j 0))

/-- `(η, q)` is a convex entropy pair on `[m, M]` for the flux `f`. -/
def EntropyPair (m M : ℝ) (f η q : ℝ → ℝ) : Prop :=
  ConvexOn ℝ (Set.Icc m M) η ∧
    ∀ x ∈ Set.Icc m M, DifferentiableAt ℝ η x ∧ HasDerivAt q (deriv η x * deriv f x) x

/-- Scaling of the nodal values `v` towards the mean `c`. -/
def scaled {n : ℕ} (c : ℝ) (v : Fin (n + 2) → ℝ) (θ : ℝ) (ν : Fin (n + 2)) : ℝ :=
  c + θ * (v ν - c)

/-- The parameters for which the scaled values are in `[m, M]` and meet all entropy budgets `B i`. -/
def goodTheta {n k : ℕ} (m M : ℝ) (w : Fin (n + 2) → ℝ) (η : Fin k → ℝ → ℝ) (B : Fin k → ℝ)
    (c : ℝ) (v : Fin (n + 2) → ℝ) : Set ℝ :=
  {θ | θ ∈ Set.Icc 0 1 ∧ (∀ ν, scaled c v θ ν ∈ Set.Icc m M) ∧
    ∀ i, ∑ ν, w ν * η i (scaled c v θ ν) ≤ B i}

theorem main : ∀ (N n k : ℕ) [NeZero N] (m M α lam : ℝ) (f : ℝ → ℝ) (η q : Fin k → ℝ → ℝ)
    (w : Fin (n + 2) → ℝ) (U V : ZMod N → Fin (n + 2) → ℝ),
    0 < α → 0 < lam → (∀ x ∈ Set.Icc m M, DifferentiableAt ℝ f x ∧ |deriv f x| ≤ α) →
    (∀ i, EntropyPair m M f (η i) (q i)) →
    (∀ ν, 0 < w ν) → ∑ ν, w ν = 1 → lam * α ≤ w 0 → lam * α ≤ w (Fin.last _) →
    (∀ j ν, U j ν ∈ Set.Icc m M) →
    (∀ j, ∑ ν, w ν * V j ν = step α lam w f id U j) →
    (∀ j, step α lam w f id U j ∈ Set.Icc m M ∧
      ∀ i, η i (step α lam w f id U j) ≤ step α lam w (q i) (η i) U j) ∧
    (∀ j θ, ∑ ν, w ν * scaled (step α lam w f id U j) (V j) θ ν = step α lam w f id U j) ∧
    (∑ j, step α lam w f id U j = ∑ j, ∑ ν, w ν * U j ν) ∧
    ∃ θs : ZMod N → ℝ,
      (∀ j, θs j ∈ Set.Icc 0 1 ∧
        goodTheta m M w η (fun i => step α lam w (q i) (η i) U j) (step α lam w f id U j) (V j)
          = Set.Icc 0 (θs j) ∧
        (step α lam w f id U j ∈ Set.Ioo m M →
          (∀ i, η i (step α lam w f id U j) < step α lam w (q i) (η i) U j) → 0 < θs j)) ∧
      ∀ i, ∑ j, ∑ ν, w ν * η i (scaled (step α lam w f id U j) (V j) (θs j) ν) ≤
        ∑ j, ∑ ν, w ν * η i (U j ν) := by sorry

end OMA.S_arxiv_2608_09327_c2
