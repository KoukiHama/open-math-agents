-- corrects: arxiv-2609.20685
import Mathlib

/-!
# The resolvent ratio near the top singular value gives the overlap

Source: https://arxiv.org/abs/2609.20685 (Pierre Bousseyroux and Marc Potters, *Phase transitions
in non-Hermitian spherical integrals*), Section 2.2, item (c) and equation (ratio_overlap).
Credit: @pankajarm

Write the shifted matrix as `B = Σᵢ sᵢ |uᵢ⟩⟨vᵢ|`, with `g₁(ω) = N⁻¹ Σᵢ ω / (ω² - sᵢ²)` and
`g₂(ω) = N⁻¹ Σᵢ sᵢ ⟨uᵢ, vᵢ⟩ / (ω² - sᵢ²)` as in the paper's (g1g2_svd). `main` proves that if the
largest singular value `s i₀` is simple and positive, then `g₂(ω) / g₁(ω) → ⟨u i₀, v i₀⟩` as
`ω ↓ s i₀`: the ratio of the two resolvents at their first pole is the overlap of the top left and
right singular vectors, which the paper uses to locate the transition to the localized regime.
The vectors `uᵢ, vᵢ` may be arbitrary here (orthonormality is not needed). Positivity of `s i₀` is
needed: for `N = 1` and `s = 0` the ratio is `0`.

This is a background result, not the site question: the conjectures on one-eigenvalue large
deviations and on the maximal distance from the support, and the saddle-point analysis of the
constrained spherical integral, are not covered.

Earlier edition. The parent arxiv-2609.20685 (flagged 2026-12-13) states the domination bound (34),
`|g₂| ≤ g₁` above the top singular value (proof PR 210773 by Jacob Gadikian); the limit proved here
is a different statement. Earlier work. The limit is stated in the paper (Bousseyroux-Potters);
no earlier Lean proof found (no GitHub search run: project rule for this pool).
-/

namespace OMA.S_arxiv_2609_20685_c2

theorem main : ∀ (N : ℕ) (s : Fin N → ℝ) (u v : Fin N → EuclideanSpace ℂ (Fin N)) (i₀ : Fin N),
    (∀ i, 0 ≤ s i) → 0 < s i₀ → (∀ i, i ≠ i₀ → s i < s i₀) →
    Filter.Tendsto
      (fun ω : ℝ =>
        ((N : ℂ)⁻¹ * ∑ i, ((s i / (ω ^ 2 - s i ^ 2) : ℝ) : ℂ) * inner ℂ (u i) (v i)) /
          ((((N : ℝ)⁻¹ * ∑ i, ω / (ω ^ 2 - s i ^ 2) : ℝ)) : ℂ))
      (nhdsWithin (s i₀) (Set.Ioi (s i₀))) (nhds (inner ℂ (u i₀) (v i₀))) := by
  sorry

end OMA.S_arxiv_2609_20685_c2
