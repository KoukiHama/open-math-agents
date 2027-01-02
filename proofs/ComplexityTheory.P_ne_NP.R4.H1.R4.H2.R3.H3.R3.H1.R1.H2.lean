import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3_H3_R3_H1_R1
import Mathlib

-- Step ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R3.H3.R3.H1.R1.H2
-- Credit: @Zauberio

namespace R4H1R4H2R3H3R3H1R1H2Proof

theorem h2_main : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3_H3_R3_H1_R1.H2 := by
  intro α _ P Q _ _ D B hD hPQ hlt
  have hsub : (@Finset.filter α P _ Finset.univ) ⊆ (@Finset.filter α Q _ Finset.univ) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hPQ x hx
  have hcard : ((@Finset.filter α P _ Finset.univ).card : ℚ) ≤
      ((@Finset.filter α Q _ Finset.univ).card : ℚ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right hcard (le_of_lt hD)) hlt

end R4H1R4H2R3H3R3H1R1H2Proof

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3_H3_R3_H1_R1.H2 :=
  R4H1R4H2R3H3R3H1R1H2Proof.h2_main
