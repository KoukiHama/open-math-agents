import OMAReductions.R_Erdos247_erdos_247_R1_H3_R1_H3_R1_H2_R1_H2_R1

/-! Separate quadratic algebraic irrationals (degree <= 2) from higher-degree algebraic irrationals (degree >= 3). -/

namespace OMA.R_Erdos247_erdos_247_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1

open Filter Finset Real
open OMA.R_Erdos247_erdos_247_R1
open OMA.R_Erdos247_erdos_247_R1_H3_R1

/-- Quadratic algebraic irrational case (minpoly degree <= 2). -/
def H1 : Prop :=
  ∀ (x : ℝ), 0 ≤ x → Irrational x → IsAlgebraic ℚ x → (minpoly ℚ x).natDegree ≤ 2 →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      c * N ≤ ∑ j ∈ range N, (1 - cos (2 * π * Int.fract (2 ^ j * x)))

/-- Higher-degree algebraic irrational case (minpoly degree >= 3). -/
def H2 : Prop :=
  ∀ (x : ℝ), 0 ≤ x → Irrational x → IsAlgebraic ℚ x → 3 ≤ (minpoly ℚ x).natDegree →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      c * N ≤ ∑ j ∈ range N, (1 - cos (2 * π * Int.fract (2 ^ j * x)))

theorem main : H1 → H2 → OMA.R_Erdos247_erdos_247_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 x hnn _ _ hirr halg
  by_cases hd : (minpoly ℚ x).natDegree ≤ 2
  · exact h1 x (le_of_not_gt hnn) hirr halg hd
  · exact h2 x (le_of_not_gt hnn) hirr halg (by omega)

end OMA.R_Erdos247_erdos_247_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
