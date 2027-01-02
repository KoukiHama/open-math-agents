import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R2_H1_R2
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H1.R2.H1.R2.H1.R2 of step ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H1.R2.H1.R2.H1
-- Credit: @Zauberio

/-!
# Search True-Normalized (`w.headD true = true`) NAE-3-SAT via Complement Symmetry
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2

open ComplexityTheory

private lemma nae_comp
    (F : List ((Bool × List Bool) × (Bool × List Bool) × (Bool × List Bool)))
    (w : List Bool)
    (hw : ∀ c ∈ F,
      c.1.2.length < w.length ∧ c.2.1.2.length < w.length ∧ c.2.2.2.length < w.length ∧
      let v1 := w[c.1.2.length]?.getD false == c.1.1
      let v2 := w[c.2.1.2.length]?.getD false == c.2.1.1
      let v3 := w[c.2.2.2.length]?.getD false == c.2.2.1
      (v1 || v2 || v3) = true ∧ (!v1 || !v2 || !v3) = true) :
    ∀ c ∈ F,
      c.1.2.length < (w.map (!·)).length ∧ c.2.1.2.length < (w.map (!·)).length ∧
      c.2.2.2.length < (w.map (!·)).length ∧
      let v1 := (w.map (!·))[c.1.2.length]?.getD false == c.1.1
      let v2 := (w.map (!·))[c.2.1.2.length]?.getD false == c.2.1.1
      let v3 := (w.map (!·))[c.2.2.2.length]?.getD false == c.2.2.1
      (v1 || v2 || v3) = true ∧ (!v1 || !v2 || !v3) = true := by
  have hget : ∀ k < w.length, (w.map (!·))[k]?.getD false = !(w[k]?.getD false) := by
    intro k hk
    simp [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem (by simpa using hk : k < (w.map (!·)).length)]
  have hbeq : ∀ a b : Bool, ((!a) == b) = !(a == b) := by decide
  intro c hc
  obtain ⟨h1, h2, h3, ha, hb⟩ := hw c hc
  refine ⟨by simpa using h1, by simpa using h2, by simpa using h3, ?_⟩
  dsimp only
  rw [hget _ h1, hget _ h2, hget _ h3, hbeq, hbeq, hbeq]
  simp only [Bool.not_not]
  exact ⟨hb, ha⟩

/-- Search True-Normalized NAE-3-SAT (`w.headD true = true`) is not in P. -/
def H1 : Prop :=
  let okT := fun (F : List ((Bool × List Bool) × (Bool × List Bool) × (Bool × List Bool)))
      (w : List Bool) =>
    w.headD true = true ∧
    ∀ c ∈ F,
      c.1.2.length < w.length ∧ c.2.1.2.length < w.length ∧ c.2.2.2.length < w.length ∧
      let v1 := w[c.1.2.length]?.getD false == c.1.1
      let v2 := w[c.2.1.2.length]?.getD false == c.2.1.1
      let v3 := w[c.2.2.2.length]?.getD false == c.2.2.1
      (v1 || v2 || v3) = true ∧ (!v1 || !v2 || !v3) = true
  ¬ ∃ A : List ((Bool × List Bool) × (Bool × List Bool) × (Bool × List Bool)) → List Bool,
    IsPolyTime A ∧ ∀ F, (∃ w : List Bool, okT F w) → okT F (A F)

/-- Polynomial-time closure of complementing solver outputs. -/
def H2 : Prop :=
  ∀ A : List ((Bool × List Bool) × (Bool × List Bool) × (Bool × List Bool)) → List Bool,
    IsPolyTime A → IsPolyTime (fun F => (A F).map (!·))

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R2_H1_R2.H1 := by
  intro hT hComp ⟨A, hA, hSol⟩
  apply hT
  refine ⟨fun F => (A F).map (!·), hComp A hA, fun F ⟨w, hhd, hw⟩ => ?_⟩
  have hEx : ∃ w' : List Bool, w'.headD false = false ∧ ∀ c ∈ F,
      c.1.2.length < w'.length ∧ c.2.1.2.length < w'.length ∧ c.2.2.2.length < w'.length ∧
      let v1 := w'[c.1.2.length]?.getD false == c.1.1
      let v2 := w'[c.2.1.2.length]?.getD false == c.2.1.1
      let v3 := w'[c.2.2.2.length]?.getD false == c.2.2.1
      (v1 || v2 || v3) = true ∧ (!v1 || !v2 || !v3) = true := by
    refine ⟨w.map (!·), ?_, nae_comp F w hw⟩
    cases w with | nil => rfl | cons b tl => simp at hhd; subst hhd; rfl
  obtain ⟨hhd', hOut⟩ := hSol F hEx
  refine ⟨?_, nae_comp F (A F) hOut⟩
  cases hAF : A F with
  | nil => dsimp only; rw [hAF]; rfl
  | cons b tl => simp [hAF] at hhd'; subst hhd'; dsimp only; rw [hAF]; rfl

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2
