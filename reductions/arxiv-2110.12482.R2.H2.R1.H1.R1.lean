import OMAReductions.R_arxiv_2110_12482_R2_H2_R1

/-! Separate the bilinear restriction case (k = 2) from higher-order multilinear restriction (3 <= k <= d + 1). -/

namespace OMA.R_arxiv_2110_12482_R2_H2_R1_H1_R1

open OMA.S_arxiv_2110_12482 MeasureTheory
open scoped BigOperators ENNReal

/-- Bilinear case k = 2. -/
def H1 : Prop :=
  ∀ (d : ℕ), d % 2 ≠ 0 → 2 ≤ d + 1 →
    ∀ (U : Fin 2 → Set (Point d)),
      (∀ j, IsCompact (U j) ∧ IsConnected (U j)) → Transversal U →
      ∀ (p q : ℝ≥0∞), 1 ≤ p → 1 ≤ q → InConjecturedRange d 2 p q →
        ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (n : ℕ) (g : Fin 2 → Point d → ℂ),
          (∀ j, MemLp (g j) p (volume.restrict (U j))) →
          (∀ j ξ, ‖g j ξ‖ ≤ (n : ℝ)) →
          eLpNorm (fun x => ∏ j, extendCap (U j) (g j) x) (q / 2)
            (volume.restrict (Metric.closedBall (0 : Point d × ℝ) (n : ℝ))) ≤
          C * ∏ j, eLpNorm (g j) p (volume.restrict (U j))

/-- Higher-order multilinear case 3 <= k <= d + 1. -/
def H2 : Prop :=
  ∀ (d k : ℕ), d % 2 ≠ 0 → 3 ≤ k → k ≤ d + 1 →
    ∀ (U : Fin k → Set (Point d)),
      (∀ j, IsCompact (U j) ∧ IsConnected (U j)) → Transversal U →
      ∀ (p q : ℝ≥0∞), 1 ≤ p → 1 ≤ q → InConjecturedRange d k p q →
        ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (n : ℕ) (g : Fin k → Point d → ℂ),
          (∀ j, MemLp (g j) p (volume.restrict (U j))) →
          (∀ j ξ, ‖g j ξ‖ ≤ (n : ℝ)) →
          eLpNorm (fun x => ∏ j, extendCap (U j) (g j) x) (q / k)
            (volume.restrict (Metric.closedBall (0 : Point d × ℝ) (n : ℝ))) ≤
          C * ∏ j, eLpNorm (g j) p (volume.restrict (U j))

theorem main : H1 → H2 → OMA.R_arxiv_2110_12482_R2_H2_R1.H1 := by
  intro h1 h2 d k hodd h2k hkd U hU htr p q hp hq hr
  by_cases hk2 : k = 2
  · subst hk2
    exact h1 d hodd hkd U hU htr p q hp hq hr
  · exact h2 d k hodd (by omega) hkd U hU htr p q hp hq hr

end OMA.R_arxiv_2110_12482_R2_H2_R1_H1_R1
