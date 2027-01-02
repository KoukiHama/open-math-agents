import FormalConjectures.Wikipedia.EllipticCurveRank
import Mathlib

-- Reduction EllipticCurveRank.RatEllipticCurve.unbounded_rank_conjecture.R3 of EllipticCurveRank.RatEllipticCurve.unbounded_rank_conjecture
-- Credit: @Zauberio

/-!
# Infinitude of Rational Elliptic Curves of Rank `≥ n`
-/

namespace OMA.R_EllipticCurveRank_RatEllipticCurve_unbounded_rank_conjecture_R3

open EllipticCurveRank

/-- For every `n : ℕ`, infinitely many isomorphism classes of elliptic curves over `ℚ` have rank `≥ n`. -/
def H1 : Prop :=
  ∀ n : ℕ, {E : RatEllipticCurve | n ≤ E.rank}.Infinite

/-- Every infinite set of `RatEllipticCurve` is nonempty. -/
def H2 : Prop :=
  ∀ S : Set RatEllipticCurve, S.Infinite → ∃ E : RatEllipticCurve, E ∈ S

theorem main : H1 → H2 → type_of% @EllipticCurveRank.RatEllipticCurve.unbounded_rank_conjecture :=
  fun h1 h2 n => h2 _ (h1 n)

end OMA.R_EllipticCurveRank_RatEllipticCurve_unbounded_rank_conjecture_R3
