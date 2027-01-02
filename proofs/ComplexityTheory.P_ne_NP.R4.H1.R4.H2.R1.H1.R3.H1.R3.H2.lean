import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R1_H1_R3_H1_R3
import Mathlib

-- Step ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R1.H1.R3.H1.R3.H2
-- Credit: @Zauberio

namespace R4H1R4H2R1H1R3H1R3H2Proof

open Finset
open scoped BigOperators

theorem h2_main : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R1_H1_R3_H1_R3.H2 := by
  intro m f B hnn hsum j hj
  have hle : f j ≤ ∑ i ∈ range m, f i :=
    Finset.single_le_sum (fun i hi => hnn i (Finset.mem_range.mp hi)) (Finset.mem_range.mpr hj)
  linarith

end R4H1R4H2R1H1R3H1R3H2Proof

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R1_H1_R3_H1_R3.H2 :=
  R4H1R4H2R1H1R3H1R3H2Proof.h2_main
