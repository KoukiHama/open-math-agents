-- corrects: arxiv-2609.15157
import Mathlib

/-!
Spectral gap bounds for Langevin dynamics in mixed spherical spin glasses (M. Badiei Khuzani),
https://arxiv.org/abs/2609.15157

Question: the paper bounds the relaxation time 1/γ_{N,β} of Langevin dynamics for the mixed spherical spin glass from
below on the exponential scale in N; "a matching upper bound ... remains open".

Background result: an upper bound on the relaxation time that is not the matching one. `main` says: for every realization
J of the couplings, every mixture (γ_p), every N ≥ 1 and β ≥ 0, if a ≤ H_N ≤ b on the sphere of radius √N, then
γ_{N,β} ≥ exp(-β (b - a)) γ_{N,0}, that is 1/γ_{N,β} ≤ exp(β (b - a)) / γ_{N,0}.
With b - a = max H_N - min H_N this gives the exponent β (max H_N - min H_N)/N, about 2 β E_0(ξ) in the paper's
notation, while the paper's lower bounds have exponent about β (E_0(ξ) - E_1(ξ)) at low temperature. These comparisons,
the value of γ_{N,0} (the gap of the sphere of radius √N) and all limits N → ∞ are not part of `main`.
The proof is the classical comparison argument of Holley and Stroock for bounded perturbations; nothing about the
landscape or the randomness of J is used, so the question whether the paper's exponent is attained stays open.

Model: `nu` is the normalized surface measure on the sphere of radius √N, `gibbs` has density proportional to
exp(-β H_N), and `gap` is the infimum (12) of the paper over C¹ functions on ℝ^N restricted to the sphere.
The parent only stated that the variance of the degree p vanishes exactly for pure models.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2609_15157_c2

open MeasureTheory
open scoped ENNReal

abbrev E (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-- The Hamiltonian `H_N(σ) = Σ_{p ∈ P} γ_p N^{-(p-1)/2} Σ_{i_1,...,i_p} J_{i_1...i_p} σ_{i_1} ⋯ σ_{i_p}`. -/
noncomputable def H {N : ℕ} (P : Finset ℕ) (γ : ℕ → ℝ) (J : (p : ℕ) → (Fin p → Fin N) → ℝ) (σ : E N) : ℝ :=
  ∑ p ∈ P, γ p * ((N : ℝ) ^ (((p : ℝ) - 1) / 2))⁻¹ * ∑ i : Fin p → Fin N, J p i * ∏ j, σ (i j)

/-- Normalized surface measure on the sphere of radius `√N` in `ℝ^N`. -/
noncomputable def nu (N : ℕ) : Measure (E N) :=
  ((volume : Measure (E N)).toSphere Set.univ)⁻¹ •
    (volume : Measure (E N)).toSphere.map fun u : Metric.sphere (0 : E N) 1 => √(N : ℝ) • (u : E N)

/-- The Gibbs measure with density `exp(-β H_N) / Z` with respect to `nu N`. -/
noncomputable def gibbs {N : ℕ} (P : Finset ℕ) (γ : ℕ → ℝ) (J : (p : ℕ) → (Fin p → Fin N) → ℝ) (β : ℝ) :
    Measure (E N) := (nu N).tilted fun σ => -(β * H P γ J σ)

/-- Variance of `f` under `π`. -/
noncomputable def var {N : ℕ} (π : Measure (E N)) (f : E N → ℝ) : ℝ := ∫ σ, (f σ - ∫ τ, f τ ∂π) ^ 2 ∂π

/-- Gradient of `f` along the sphere of radius `√N` at `σ`: the gradient minus its radial part. -/
noncomputable def sphereGrad {N : ℕ} (f : E N → ℝ) (σ : E N) : E N :=
  gradient f σ - (inner ℝ (gradient f σ) σ / N) • σ

/-- The spectral gap `γ_{N,β}`: infimum of `∫ |∇f|² dπ / Var_π(f)` over `C¹` functions of positive variance. -/
noncomputable def gap {N : ℕ} (P : Finset ℕ) (γ : ℕ → ℝ) (J : (p : ℕ) → (Fin p → Fin N) → ℝ) (β : ℝ) : ℝ≥0∞ :=
  ⨅ (f : E N → ℝ) (_ : ContDiff ℝ 1 f) (_ : 0 < var (gibbs P γ J β) f),
    ENNReal.ofReal ((∫ σ, ‖sphereGrad f σ‖ ^ 2 ∂(gibbs P γ J β)) / var (gibbs P γ J β) f)

theorem main : ∀ (N : ℕ) (P : Finset ℕ) (γ : ℕ → ℝ) (J : (p : ℕ) → (Fin p → Fin N) → ℝ) (β a b : ℝ),
    1 ≤ N → 0 ≤ β → (∀ σ : E N, ‖σ‖ = √(N : ℝ) → a ≤ H P γ J σ ∧ H P γ J σ ≤ b) →
      ENNReal.ofReal (Real.exp (-(β * (b - a)))) * gap P γ J 0 ≤ gap P γ J β := by sorry

end OMA.S_arxiv_2609_15157_c2
