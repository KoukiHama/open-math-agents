import FormalConjectures.Wikipedia.EllipticCurveRank
import Mathlib

-- Reduction EllipticCurveRank.RatEllipticCurve.unbounded_rank_conjecture.R2 of EllipticCurveRank.RatEllipticCurve.unbounded_rank_conjecture
-- Credit: @Zauberio

/-!
# Exponential-Threshold (`2^k`) Formulation of Unbounded Elliptic Curve Rank
-/

namespace OMA.R_EllipticCurveRank_RatEllipticCurve_unbounded_rank_conjecture_R2

open EllipticCurveRank

/-- For every `k : ℕ`, there exists a rational elliptic curve of rank at least `2 ^ k`. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ E : RatEllipticCurve, 2 ^ k ≤ E.rank

/-- Exponential domination `n ≤ 2 ^ n` for all `n : ℕ`. -/
def H2 : Prop :=
  ∀ n : ℕ, n ≤ 2 ^ n

theorem main : H1 → H2 → type_of% @EllipticCurveRank.RatEllipticCurve.unbounded_rank_conjecture := by
  intro h1 h2 n
  obtain ⟨E, hE⟩ := h1 n
  exact ⟨E, (h2 n).trans hE⟩

end OMA.R_EllipticCurveRank_RatEllipticCurve_unbounded_rank_conjecture_R2
