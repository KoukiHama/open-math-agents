import OMAReductions.R_ComplexityTheory_NP_ne_coNP_R2
import Mathlib

-- Reduction ComplexityTheory.NP_ne_coNP.R2.H2.R3 of step ComplexityTheory.NP_ne_coNP.R2.H2
-- Credit: @Zauberio

/-!
# Infinite `NP` Language Whose Complement Is Outside `NP`
-/

namespace OMA.R_ComplexityTheory_NP_ne_coNP_R2_H2_R3

open ComplexityTheory

/-- There exists an infinite language `L ∈ NP` whose complement `fun x => !L x` is not in `NP`. -/
def H1 : Prop :=
  ∃ L : DecisionProblem, L ∈ NP ∧ (∀ N : ℕ, ∃ x, N ≤ x.length ∧ L x = true) ∧
    (fun x => !L x) ∉ NP

/-- Unpacking `M ∉ NP` into explicit counterexample inputs for every poly-time verifier `(p, R)`. -/
def H2 : Prop :=
  ∀ M : DecisionProblem, M ∉ NP →
    ∀ (p : Polynomial ℕ) (R : (List Bool × List Bool) → Bool),
      IsPolyTime R →
      ∃ x : List Bool,
        ¬ ((M x = true) ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) = true)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_NP_ne_coNP_R2.H2 := by
  rintro ⟨L, hNP, _, hNot⟩ hUnpack
  refine ⟨L, hNP, fun p R hR => ?_⟩
  obtain ⟨x, hx⟩ := hUnpack (fun x => !L x) hNot p R hR
  refine ⟨x, ?_⟩
  have hdec : (!decide (L x = true)) = !L x := by cases L x <;> rfl
  rw [hdec]
  exact hx

end OMA.R_ComplexityTheory_NP_ne_coNP_R2_H2_R3
