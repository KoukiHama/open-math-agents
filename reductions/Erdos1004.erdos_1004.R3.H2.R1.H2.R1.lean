import OMAReductions.R_Erdos1004_erdos_1004_R3_H2_R1

/-! Split exponent c > 1 into the range (1, 2) and the range c >= 2. -/

namespace OMA.R_Erdos1004_erdos_1004_R3_H2_R1_H2_R1

open Filter Real Nat

/-- Range 1 < c < 2. -/
def H1 : Prop :=
  ∀ (c : ℝ), 1 < c → c < 2 → ∀ᶠ x in atTop, ∃ n ≤ x,
    Erdos1004.IsDistinctTotientRun n ⌊(Real.log (x : ℝ)) ^ c⌋₊

/-- Range 2 <= c. -/
def H2 : Prop :=
  ∀ (c : ℝ), 2 ≤ c → ∀ᶠ x in atTop, ∃ n ≤ x,
    Erdos1004.IsDistinctTotientRun n ⌊(Real.log (x : ℝ)) ^ c⌋₊

theorem main : H1 → H2 → OMA.R_Erdos1004_erdos_1004_R3_H2_R1.H2 := by
  intro h1 h2 c _ _ hgt
  by_cases hlt : c < 2
  · exact h1 c (lt_of_not_ge hgt) hlt
  · exact h2 c (le_of_not_gt hlt)

end OMA.R_Erdos1004_erdos_1004_R3_H2_R1_H2_R1
