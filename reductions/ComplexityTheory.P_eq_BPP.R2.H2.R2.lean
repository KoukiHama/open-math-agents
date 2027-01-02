import OMAReductions.R_ComplexityTheory_P_eq_BPP_R2
import Mathlib

-- Reduction ComplexityTheory.P_eq_BPP.R2.H2.R2 of step ComplexityTheory.P_eq_BPP.R2.H2
-- Credit: @Zauberio

/-!
# Weak-Threshold (`5/8`) `BPP`-Separable `NP` Pairs Admit `P` Separators
-/

namespace OMA.R_ComplexityTheory_P_eq_BPP_R2_H2_R2

open ComplexityTheory

/-- Two `NP` languages separated by a `5/8`-threshold bounded-error language have a `P` separator. -/
def H1 : Prop :=
  ∀ A B : DecisionProblem,
    A ∈ NP → B ∈ NP →
    (∃ S : DecisionProblem,
      (∃ (p : Polynomial ℕ) (R : (List Bool × List Bool) → Bool),
        IsPolyTime R ∧
        ∀ x, (5 : ℚ) / 8 ≤
          ((Finset.univ.filter fun r : Fin (p.eval x.length) → Bool =>
            R (x, List.ofFn r) = S x).card : ℚ) / 2 ^ p.eval x.length) ∧
      (∀ x, A x = true → S x = true) ∧ ∀ x, B x = true → S x = false) →
    ∃ D ∈ P,
      (∀ x, A x = true → D x = true) ∧ ∀ x, B x = true → D x = false

/-- Every `BPP` (`2/3`-threshold) language satisfies the `5/8`-threshold bound. -/
def H2 : Prop :=
  ∀ L : DecisionProblem, L ∈ BPP →
    ∃ (p : Polynomial ℕ) (R : (List Bool × List Bool) → Bool),
      IsPolyTime R ∧
      ∀ x, (5 : ℚ) / 8 ≤
        ((Finset.univ.filter fun r : Fin (p.eval x.length) → Bool =>
          R (x, List.ofFn r) = L x).card : ℚ) / 2 ^ p.eval x.length

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_eq_BPP_R2.H2 := by
  rintro hWeak hLift A B hA hB ⟨S, hS, hSepA, hSepB⟩
  exact hWeak A B hA hB ⟨S, hLift S hS, hSepA, hSepB⟩

end OMA.R_ComplexityTheory_P_eq_BPP_R2_H2_R2
