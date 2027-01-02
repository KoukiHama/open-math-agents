import OMAReductions.R_Erdos402_erdos_402_variants_equality_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/- No natural number satisfies both bounds on x in this branch. -/

theorem OMA.solution : OMA.R_Erdos402_erdos_402_variants_equality_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H2 := by
  intro x lower upper
  exact (not_lt_of_ge (upper.trans (show 18460728000 ≤ 29187633042 by decide)) lower).elim
