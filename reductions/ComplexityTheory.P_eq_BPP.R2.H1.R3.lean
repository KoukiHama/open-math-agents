import OMAReductions.R_ComplexityTheory_P_eq_BPP_R2
import Mathlib

-- Reduction ComplexityTheory.P_eq_BPP.R2.H1.R3 of step ComplexityTheory.P_eq_BPP.R2.H1
-- Credit: @Zauberio

/-!
# Weak-Threshold `5/8`-Bounded-Error Inclusion in `NP`
-/

namespace OMA.R_ComplexityTheory_P_eq_BPP_R2_H1_R3

open ComplexityTheory

/-- Every language decidable with `5/8`-bounded probabilistic error lies in `NP`. -/
def H1 : Prop :=
  ∀ L : DecisionProblem,
    (∃ (p : Polynomial ℕ) (R : (List Bool × List Bool) → Bool),
      IsPolyTime R ∧
      ∀ x, (5 : ℚ) / 8 ≤
        ((Finset.univ.filter fun r : Fin (p.eval x.length) → Bool =>
          R (x, List.ofFn r) = L x).card : ℚ) / 2 ^ p.eval x.length) →
    L ∈ NP

/-- Every `BPP` (`2/3`-threshold) language satisfies the `5/8`-threshold bound. -/
def H2 : Prop :=
  ∀ L : DecisionProblem, L ∈ BPP →
    ∃ (p : Polynomial ℕ) (R : (List Bool × List Bool) → Bool),
      IsPolyTime R ∧
      ∀ x, (5 : ℚ) / 8 ≤
        ((Finset.univ.filter fun r : Fin (p.eval x.length) → Bool =>
          R (x, List.ofFn r) = L x).card : ℚ) / 2 ^ p.eval x.length

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_eq_BPP_R2.H1 :=
  fun hWeak hLift L hL => hWeak L (hLift L hL)

end OMA.R_ComplexityTheory_P_eq_BPP_R2_H1_R3
