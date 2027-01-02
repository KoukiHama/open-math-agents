import OMAReductions.R_ComplexityTheory_P_eq_BPP_R2
import Mathlib

-- Reduction ComplexityTheory.P_eq_BPP.R2.H2.R3 of step ComplexityTheory.P_eq_BPP.R2.H2
-- Credit: @Zauberio

/-!
# Exact-Agreement `P` Separators on `A ∪ B` for `BPP`-Separable `NP` Pairs
-/

namespace OMA.R_ComplexityTheory_P_eq_BPP_R2_H2_R3

open ComplexityTheory

/-- Every `BPP` separator `S` of two `NP` languages `A, B` admits a `P` language agreeing with `S` on `A ∪ B`. -/
def H1 : Prop :=
  ∀ A B S : DecisionProblem,
    A ∈ NP → B ∈ NP → S ∈ BPP →
    (∀ x, A x = true → S x = true) → (∀ x, B x = true → S x = false) →
    ∃ D ∈ P, ∀ x, (A x = true ∨ B x = true) → D x = S x

/-- Pointwise agreement on `A ∪ B` transfers separation properties from `S` to `D`. -/
def H2 : Prop :=
  ∀ A B S D : DecisionProblem,
    (∀ x, (A x = true ∨ B x = true) → D x = S x) →
    (∀ x, A x = true → S x = true) →
    (∀ x, B x = true → S x = false) →
    (∀ x, A x = true → D x = true) ∧ (∀ x, B x = true → D x = false)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_eq_BPP_R2.H2 := by
  rintro hAgr hTrans A B hA hB ⟨S, hS, hSA, hSB⟩
  obtain ⟨D, hD, hEq⟩ := hAgr A B S hA hB hS hSA hSB
  exact ⟨D, hD, hTrans A B S D hEq hSA hSB⟩

end OMA.R_ComplexityTheory_P_eq_BPP_R2_H2_R3
