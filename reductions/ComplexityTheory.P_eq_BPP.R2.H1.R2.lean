import OMAReductions.R_ComplexityTheory_P_eq_BPP_R2
import Mathlib

-- Reduction ComplexityTheory.P_eq_BPP.R2.H1.R2 of step ComplexityTheory.P_eq_BPP.R2.H1
-- Credit: @Zauberio

/-!
# `BPP ⊆ NP ∩ coNP` Implies `BPP ⊆ NP`
-/

namespace OMA.R_ComplexityTheory_P_eq_BPP_R2_H1_R2

open ComplexityTheory

/-- Every bounded-error language lies in `NP ∩ coNP`. -/
def H1 : Prop :=
  BPP ⊆ NP ∩ coNP

/-- Set-intersection inclusion monotonicity `A ⊆ B ∩ C → A ⊆ B`. -/
def H2 : Prop :=
  ∀ A B C : DecisionComplexityClass, A ⊆ B ∩ C → A ⊆ B

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_eq_BPP_R2.H1 :=
  fun h1 h2 => h2 BPP NP coNP h1

end OMA.R_ComplexityTheory_P_eq_BPP_R2_H1_R2
