import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1_H2_R3
import Mathlib

-- Step ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R1.H2.R3.H2
-- Credit: @Zauberio

namespace R4H1R2H1R1H2R3H2Proof

theorem h2_main : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1_H2_R3.H2 := by
  intro α _ P Q _ _ D B hD hPQ hle
  have hsub : (@Finset.filter α P _ Finset.univ) ⊆ (@Finset.filter α Q _ Finset.univ) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hPQ x hx
  have hcard : ((@Finset.filter α P _ Finset.univ).card : ℚ) ≤
      ((@Finset.filter α Q _ Finset.univ).card : ℚ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact le_trans hle (div_le_div_of_nonneg_right hcard (le_of_lt hD))

end R4H1R2H1R1H2R3H2Proof

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1_H2_R3.H2 :=
  R4H1R2H1R1H2R3H2Proof.h2_main
