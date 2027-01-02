import OMAStatements.S_finance_convex_body_complete_mixability

-- Reduction finance-convex-body-complete-mixability.R4 of Is the uniform law on every convex body in dimension d completely mixable with d+1 or more copies?
-- Credit: @adavidzh

namespace OMA.R_finance_convex_body_complete_mixability_R4
open OMA.S_finance_convex_body_complete_mixability
open MeasureTheory

/-- First half. -/
def H1 : Prop :=
  ∀ (d : ℕ) (K : Set (EuclideanSpace ℝ (Fin d))) (n : ℕ), d % 2 = 0 → 2 ≤ d → IsConvexBody K →
      d + 1 ≤ n → CompletelyMixable n (uniformOn K)

/-- Second half. -/
def H2 : Prop :=
  ∀ (d : ℕ) (K : Set (EuclideanSpace ℝ (Fin d))) (n : ℕ), d % 2 ≠ 0 → 2 ≤ d → IsConvexBody K →
      d + 1 ≤ n → CompletelyMixable n (uniformOn K)

theorem main : H1 → H2 →
    type_of% @OMA.S_finance_convex_body_complete_mixability.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro d K n
  by_cases hc : d % 2 = 0
  · exact @h1 d K n hc
  · exact @h2 d K n hc

end OMA.R_finance_convex_body_complete_mixability_R4
