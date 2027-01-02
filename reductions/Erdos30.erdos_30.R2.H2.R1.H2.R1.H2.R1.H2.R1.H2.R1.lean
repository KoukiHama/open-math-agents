import OMAReductions.R_Erdos30_erdos_30_R2_H2_R1_H2_R1_H2_R1_H2_R1

/-! Split the Sidon error exponent range (0, 1/4) at delta = 1/8. -/

namespace OMA.R_Erdos30_erdos_30_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Filter

/-- Lower regime 0 < delta <= 1/8. -/
def H1 : Prop :=
  ∀ (δ : ℝ), 0 < δ → δ ≤ (1 : ℝ) / 8 → ∃ M : ℕ, ∀ N : ℕ, M ≤ N →
    (Erdos30.h N : ℝ) ≤ Real.sqrt (N : ℝ) + (N : ℝ) ^ δ

/-- Upper regime 1/8 < delta < 1/4. -/
def H2 : Prop :=
  ∀ (δ : ℝ), (1 : ℝ) / 8 < δ → δ < (1 : ℝ) / 4 → ∃ M : ℕ, ∀ N : ℕ, M ≤ N →
    (Erdos30.h N : ℝ) ≤ Real.sqrt (N : ℝ) + (N : ℝ) ^ δ

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R2_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 δ _ _ h0 hhi
  by_cases hc : δ ≤ (1 : ℝ) / 8
  · exact h1 δ h0 hc
  · exact h2 δ (lt_of_not_ge hc) hhi

end OMA.R_Erdos30_erdos_30_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
