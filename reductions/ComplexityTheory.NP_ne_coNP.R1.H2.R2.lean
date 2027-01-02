import OMAReductions.R_ComplexityTheory_NP_ne_coNP_R1
import Mathlib

-- Reduction ComplexityTheory.NP_ne_coNP.R1.H2.R2 of step ComplexityTheory.NP_ne_coNP.R1.H2
-- Credit: @Zauberio

/-!
# Infinite `coNP` Language with No Optimal Proof System (`c * |w|^k + c < |v|`)
-/

namespace OMA.R_ComplexityTheory_NP_ne_coNP_R1_H2_R2

open ComplexityTheory

/-- Some infinite `coNP` language has no proof system simulating every competitor within `c*|w|^k + c`. -/
def H1 : Prop :=
  ∃ L : DecisionProblem, L ∈ coNP ∧ (∀ N : ℕ, ∃ a, N ≤ a.length ∧ L a = true) ∧
    let system := fun F : List Bool → List Bool =>
      IsPolyTime F ∧ ∀ x, L x = true ↔ ∃ v, F v = x
    ∀ F, system F → ∃ G, system G ∧
      ∀ c k : ℕ, ∃ w, ∀ v, F v = G w → c * w.length ^ k + c < v.length

/-- Every `Polynomial ℕ` is bounded by `c * n^k + c` for all `n : ℕ`. -/
def H2 : Prop :=
  ∀ s : Polynomial ℕ, ∃ c k : ℕ, ∀ n : ℕ, s.eval n ≤ c * n ^ k + c

theorem main : H1 → H2 → OMA.R_ComplexityTheory_NP_ne_coNP_R1.H2 := by
  rintro ⟨L, hL, hInf, hSep⟩ hPoly
  obtain ⟨a, _, ha⟩ := hInf 0
  refine ⟨L, hL, ⟨a, ha⟩, ?_⟩
  dsimp only at hSep ⊢
  rintro ⟨F, hF, hOpt⟩
  obtain ⟨G, hG, hFail⟩ := hSep F hF
  obtain ⟨s, hs⟩ := hOpt G hG
  obtain ⟨c, k, hck⟩ := hPoly s
  obtain ⟨w, hw⟩ := hFail c k
  obtain ⟨v, hFv, hvlen⟩ := hs w
  have hlt := hw v hFv
  have hle := hck w.length
  omega

end OMA.R_ComplexityTheory_NP_ne_coNP_R1_H2_R2
