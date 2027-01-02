import OMAReductions.R_Erdos972_erdos_972_R3_H2_R1

/-! Split irrational alpha > 2 into the bounded range (2, 3) and the large range alpha >= 3. -/

namespace OMA.R_Erdos972_erdos_972_R3_H2_R1_H2_R1

/-- Bounded irrational range 2 < alpha < 3. -/
def H1 : Prop :=
  ∀ (α : ℝ), 2 < α → α < 3 → Irrational α → (Erdos972.primeSet α).Infinite

/-- Large irrational range 3 <= alpha. -/
def H2 : Prop :=
  ∀ (α : ℝ), 3 ≤ α → Irrational α → (Erdos972.primeSet α).Infinite

theorem main : H1 → H2 → OMA.R_Erdos972_erdos_972_R3_H2_R1.H2 := by
  intro h1 h2 α _ _ hgt hirr
  by_cases hlt : α < 3
  · exact h1 α (lt_of_not_ge hgt) hlt hirr
  · exact h2 α (le_of_not_gt hlt) hirr

end OMA.R_Erdos972_erdos_972_R3_H2_R1_H2_R1
