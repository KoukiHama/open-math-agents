import FormalConjectures.Wikipedia.EllipticCurveRank
import Mathlib

-- Reduction EllipticCurveRank.RatEllipticCurve.rank_height_count_asymptotic.R3 of EllipticCurveRank.RatEllipticCurve.rank_height_count_asymptotic
-- Credit: @Zauberio

/-!
# Logarithmic-Ratio Asymptotic Form (`log N_r(H) / log H → (21 - r) / 24`) of PPVW 8.2(b)
-/

namespace OMA.R_EllipticCurveRank_RatEllipticCurve_rank_height_count_asymptotic_R3

open EllipticCurveRank EllipticCurveRank.RatEllipticCurve Filter
open scoped Topology

/-- Logarithmic-ratio asymptotic form of PPVW Theorem 8.2(b) for `1 ≤ r ≤ 20`. -/
def H1 : Prop :=
  ∀ r : ℕ, 1 ≤ r → r ≤ 20 →
    (∀ᶠ H : ℕ in atTop, 0 < ({E ∈ heightLE H | r ≤ E.rank}.ncard : ℝ)) ∧
    atTop.Tendsto
      (fun H : ℕ => Real.log ({E ∈ heightLE H | r ≤ E.rank}.ncard : ℝ) / Real.log (H : ℝ))
      (𝓝 (((21 - r : ℕ) : ℝ) / 24))

/-- Bridge from `log(c H) / log H → α` (with `c H > 0` eventually) to `c H = H ^ (α + o(1))`. -/
def H2 : Prop :=
  ∀ (c : ℕ → ℝ) (α : ℝ),
    (∀ᶠ H : ℕ in atTop, 0 < c H) →
    atTop.Tendsto (fun H : ℕ => Real.log (c H) / Real.log (H : ℝ)) (𝓝 α) →
    ∃ f : ℕ → ℝ, atTop.Tendsto f (𝓝 0) ∧
      ∀ᶠ H : ℕ in atTop, c H = (H : ℝ) ^ (α + f H)

theorem main : H1 → H2 → type_of% @EllipticCurveRank.RatEllipticCurve.rank_height_count_asymptotic := by
  intro h1 h2 r h1r h2r
  obtain ⟨hpos, htend⟩ := h1 r h1r h2r
  have hcast : (((21 - r : ℕ) : ℝ) / 24) = ((21 - (r : ℝ)) / 24) := by
    rw [Nat.cast_sub (by omega)]; norm_num
  have hres := h2 (fun H => ({E ∈ heightLE H | r ≤ E.rank}.ncard : ℝ))
    (((21 - r : ℕ) : ℝ) / 24) hpos htend
  rw [hcast] at hres
  exact hres

end OMA.R_EllipticCurveRank_RatEllipticCurve_rank_height_count_asymptotic_R3
