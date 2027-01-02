import OMAReductions.R_ComplexityTheory_NP_ne_coNP_R1
import Mathlib

-- Reduction ComplexityTheory.NP_ne_coNP.R1.H2.R3 of step ComplexityTheory.NP_ne_coNP.R1.H2
-- Credit: @Zauberio

/-!
# Empty-Word `coNP` Language with No `(|w| + 1)`-Optimal Proof System
-/

namespace OMA.R_ComplexityTheory_NP_ne_coNP_R1_H2_R3

open ComplexityTheory

/-- Some `coNP` language containing `[]` has no proof system simulating every `G` within `s(|w|+1)`. -/
def H1 : Prop :=
  ∃ L : DecisionProblem, L ∈ coNP ∧ L [] = true ∧
    let system := fun F : List Bool → List Bool =>
      IsPolyTime F ∧ ∀ x, L x = true ↔ ∃ v, F v = x
    ¬ ∃ F, system F ∧ ∀ G, system G →
      ∃ s : Polynomial ℕ, ∀ w, ∃ v, F v = G w ∧ v.length ≤ s.eval (w.length + 1)

/-- Monotonicity of `Polynomial ℕ` evaluation: `s.eval n ≤ s.eval (n + 1)`. -/
def H2 : Prop :=
  ∀ (s : Polynomial ℕ) (n : ℕ), s.eval n ≤ s.eval (n + 1)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_NP_ne_coNP_R1.H2 := by
  rintro ⟨L, hL, hNil, hNoOpt⟩ hMono
  refine ⟨L, hL, ⟨[], hNil⟩, ?_⟩
  dsimp only at hNoOpt ⊢
  rintro ⟨F, hF, hOpt⟩
  apply hNoOpt
  refine ⟨F, hF, fun G hG => ?_⟩
  obtain ⟨s, hs⟩ := hOpt G hG
  refine ⟨s, fun w => ?_⟩
  obtain ⟨v, hFv, hv⟩ := hs w
  exact ⟨v, hFv, le_trans hv (hMono s w.length)⟩

end OMA.R_ComplexityTheory_NP_ne_coNP_R1_H2_R3
