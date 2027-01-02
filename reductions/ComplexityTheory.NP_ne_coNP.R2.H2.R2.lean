import OMAReductions.R_ComplexityTheory_NP_ne_coNP_R2
import Mathlib

-- Reduction ComplexityTheory.NP_ne_coNP.R2.H2.R2 of step ComplexityTheory.NP_ne_coNP.R2.H2
-- Credit: @Zauberio

/-!
# Infinitely-Often Hard `coNP` Language Outside `NP`
-/

namespace OMA.R_ComplexityTheory_NP_ne_coNP_R2_H2_R2

open ComplexityTheory

/-- Some `M ∈ coNP` fools every poly-time verifier `(p, R)` on arbitrarily long inputs `|x| ≥ N`. -/
def H1 : Prop :=
  ∃ M : DecisionProblem, M ∈ coNP ∧
    ∀ (p : Polynomial ℕ) (R : (List Bool × List Bool) → Bool),
      IsPolyTime R → ∀ N : ℕ,
      ∃ x : List Bool, N ≤ x.length ∧
        ¬ ((M x = true) ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) = true)

/-- Complement-duality from `coNP` to `NP` and double-negation cancellation. -/
def H2 : Prop :=
  ∀ M : DecisionProblem, M ∈ coNP →
    (fun x => !M x) ∈ NP ∧ ∀ x, (!(fun y => !M y) x) = M x

theorem main : H1 → H2 → OMA.R_ComplexityTheory_NP_ne_coNP_R2.H2 := by
  rintro ⟨M, hM, hHard⟩ hDual
  obtain ⟨hNP, hInv⟩ := hDual M hM
  refine ⟨fun x => !M x, hNP, fun p R hR => ?_⟩
  obtain ⟨x, _, hx⟩ := hHard p R hR 0
  refine ⟨x, ?_⟩
  have hdec : (!decide ((!M x) = true)) = !(fun y => !M y) x := by dsimp only; cases M x <;> rfl
  rw [hdec, hInv x]
  exact hx

end OMA.R_ComplexityTheory_NP_ne_coNP_R2_H2_R2
