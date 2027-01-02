-- corrects: arxiv-2606.21997
import Mathlib

/-!
Failure of local equi-Lipschitzness for families of Lorentz distances to Cauchy surface foliations
(G. J. Galloway, R. J. McCann, A. Ohanyan), https://arxiv.org/abs/2606.21997

Conjecture 4.1 (equivalent to Bartnik's splitting conjecture): a globally hyperbolic, timelike geodesically complete
spacetime with compact Cauchy surfaces and the strong energy condition has a Cauchy temporal function τ such that one of
the families of Lorentz distances ℓ(·, Σ_s) (s > 0) or ℓ(Σ_{-s}, ·) (s > 0), Σ_s = {τ = s}, is locally equi-Lipschitz.

Partial answer: the conclusion of the conjecture, for an explicit class of spacetimes and without using its curvature and
compactness hypotheses. The spacetime is ℝ × ℝⁿ with metric dt² - h, where h = h_{(t,x)} is any continuous field of
positive definite forms on ℝⁿ, depending on time and space, with h_{(t,x)}(v,v) ≥ c(t)|v|² for a continuous c > 0.
For the time function t, `main` says:
1. a C¹ curve t ↦ (t, x(t)) that is causal for a < t < b has limits at both ends (so an inextendible causal curve
   runs through all values of t; this is the property behind "the level sets {t = s} are Cauchy surfaces");
2. ℓ((t,x), Σ_s) = max(s - t, 0) and ℓ(Σ_s, (t,x)) = max(t - s, 0);
3. hence both families, over all real s, are 1-Lipschitz for the product distance on ℝ × ℝⁿ.
For product spacetimes (h independent of t) the paper calls this direction elementary. What makes the conjecture hard,
producing such a time function from curvature and completeness, is not covered; neither are compact spatial sections.
We did not check whether the case of time-dependent h is in the literature.

Model: ℓ is the supremum (0 if there is none) of the lengths of C¹ future directed causal curves on [0,1].
The parent only stated one-variable calculus facts about the paper's counterexample.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2606_21997_c2

open Filter Topology
open scoped ENNReal

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- A continuous field `h` of positive definite symmetric forms on `ℝⁿ`, indexed by `ℝ × ℝⁿ`; the spacetime metric is
`dt² - h`. -/
structure SpatialMetric (n : ℕ) where
  h : ℝ × E n → E n →L[ℝ] E n →L[ℝ] ℝ
  cont : Continuous h
  symm : ∀ p v w, h p v w = h p w v
  c : ℝ → ℝ
  c_cont : Continuous c
  c_pos : ∀ t, 0 < c t
  lower : ∀ t x v, c t * ‖v‖ ^ 2 ≤ h (t, x) v v

/-- `u ↦ (τ u, x u)`, `0 ≤ u ≤ 1`, is a `C¹` future directed causal curve for `dt² - h`. -/
def IsCausal {n : ℕ} (g : SpatialMetric n) (τ : ℝ → ℝ) (x : ℝ → E n) : Prop :=
  ContDiff ℝ 1 τ ∧ ContDiff ℝ 1 x ∧ ∀ u ∈ Set.Icc (0 : ℝ) 1,
    0 < deriv τ u ∧ g.h (τ u, x u) (deriv x u) (deriv x u) ≤ deriv τ u ^ 2

/-- Lorentzian length of a causal curve. -/
noncomputable def len {n : ℕ} (g : SpatialMetric n) (τ : ℝ → ℝ) (x : ℝ → E n) : ℝ :=
  ∫ u in (0 : ℝ)..1, √(deriv τ u ^ 2 - g.h (τ u, x u) (deriv x u) (deriv x u))

/-- Lorentz distance from the point `p` to the level set `{t = s}`. -/
noncomputable def distTo {n : ℕ} (g : SpatialMetric n) (p : ℝ × E n) (s : ℝ) : ℝ≥0∞ :=
  ⨆ (τ : ℝ → ℝ) (x : ℝ → E n) (_ : IsCausal g τ x) (_ : (τ 0, x 0) = p) (_ : τ 1 = s), ENNReal.ofReal (len g τ x)

/-- Lorentz distance from the level set `{t = s}` to the point `p`. -/
noncomputable def distFrom {n : ℕ} (g : SpatialMetric n) (s : ℝ) (p : ℝ × E n) : ℝ≥0∞ :=
  ⨆ (τ : ℝ → ℝ) (x : ℝ → E n) (_ : IsCausal g τ x) (_ : τ 0 = s) (_ : (τ 1, x 1) = p), ENNReal.ofReal (len g τ x)

theorem main : ∀ (n : ℕ) (g : SpatialMetric n),
    (∀ (a b : ℝ) (x x' : ℝ → E n), a < b →
      (∀ t ∈ Set.Ioo a b, HasDerivAt x (x' t) t ∧ g.h (t, x t) (x' t) (x' t) ≤ 1) →
      (∃ y, Tendsto x (𝓝[>] a) (𝓝 y)) ∧ ∃ y, Tendsto x (𝓝[<] b) (𝓝 y)) ∧
    (∀ (p : ℝ × E n) (s : ℝ),
      distTo g p s = ENNReal.ofReal (s - p.1) ∧ distFrom g s p = ENNReal.ofReal (p.1 - s)) ∧
    (∀ s : ℝ, LipschitzWith 1 (fun p => (distTo g p s).toReal) ∧
      LipschitzWith 1 (fun p => (distFrom g s p).toReal)) := by sorry

end OMA.S_arxiv_2606_21997_c2
