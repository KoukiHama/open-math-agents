import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R1_H1_R2_H1_R2
import Mathlib

-- Step ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R1.H1.R2.H1.R2.H2
-- Credit: @Zauberio

namespace R4H1R4H2R1H1R2H1R2H2Proof

open Turing

theorem h2_main : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R1_H1_R2_H1_R2.H2 := by
  intro D ⟨cD⟩
  let notEquiv : Bool ≃ Bool := ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩
  refine ⟨{ tm := cD.tm
            inputAlphabet := cD.inputAlphabet
            outputAlphabet := cD.outputAlphabet.trans notEquiv
            time := cD.time
            outputsFun := fun p => by
              have hmap : List.map (cD.outputAlphabet.trans notEquiv).invFun [!D p] =
                  List.map cD.outputAlphabet.invFun [D p] := by
                simp [notEquiv]
              rw [hmap]
              exact cD.outputsFun p }⟩

end R4H1R4H2R1H1R2H1R2H2Proof

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R1_H1_R2_H1_R2.H2 :=
  R4H1R4H2R1H1R2H1R2H2Proof.h2_main
