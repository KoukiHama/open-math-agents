import OMAReductions.R_Erdos162_erdos_162_R1_H2_R2_H2_R1_H2_R1

/-! Separate the boundary exponent alpha = 0 from the interior regime 0 < alpha < 1/2. -/

namespace OMA.R_Erdos162_erdos_162_R1_H2_R2_H2_R1_H2_R1_H2_R1

open Filter Topology Erdos162
open OMA.R_Erdos162_erdos_162_R1_H2_R2

/-- Boundary exponent alpha = 0. -/
def H1 : Prop :=
  ∀ (ε : ℝ), 0 < ε →
    ∀ᶠ m : ℕ in atTop, ∃ C : ℝ, ∀ k : ℕ,
      (F (m ^ k) 0 : ℝ) ≤ k * ((F m 0 : ℝ) + ε * Real.log m) + C

/-- Interior regime 0 < alpha < 1/2. -/
def H2 : Prop :=
  ∀ (α : ℝ), 0 < α → α < 1 / 2 → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ m : ℕ in atTop, ∃ C : ℝ, ∀ k : ℕ,
      (F (m ^ k) α : ℝ) ≤ k * ((F m α : ℝ) + ε * Real.log m) + C

theorem main : H1 → H2 → OMA.R_Erdos162_erdos_162_R1_H2_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 α _ _ h0 hhalf ε hε
  rcases eq_or_lt_of_le h0 with rfl | hpos
  · exact h1 ε hε
  · exact h2 α hpos hhalf ε hε

end OMA.R_Erdos162_erdos_162_R1_H2_R2_H2_R1_H2_R1_H2_R1
