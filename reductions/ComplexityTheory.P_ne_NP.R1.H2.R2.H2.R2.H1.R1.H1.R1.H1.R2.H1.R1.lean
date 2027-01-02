import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R1_H1_R1_H1_R2
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H1.R1.H1.R1.H1.R2.H1.R1 of step ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H1.R1.H1.R1.H1.R2.H1
-- Credit: @Zauberio

/-!
# Search True-Normalized (`a.headD true = true`) 3-Uniform Hypergraph 2-Colorability
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R1_H1_R1_H1_R2_H1_R1

open ComplexityTheory

/-- Search True-Normalized 3-Uniform Hypergraph 2-Colorability (`a.headD true = true`). -/
def H1 : Prop :=
  let validHypT := fun (n : ℕ) (E : List (ℕ × ℕ × ℕ)) (a : List Bool) =>
    a.headD true = true ∧ a.length = n ∧
    ∀ e ∈ E, e.1 < n → e.2.1 < n → e.2.2 < n →
      ¬ (a[e.1]?.getD false = a[e.2.1]?.getD false ∧
         a[e.2.1]?.getD false = a[e.2.2]?.getD false)
  ¬ ∃ A : List Bool × List (ℕ × ℕ × ℕ) → List Bool, IsPolyTime A ∧
    ∀ p : List Bool × List (ℕ × ℕ × ℕ),
      (∃ a : List Bool, validHypT p.1.length p.2 a) → validHypT p.1.length p.2 (A p)

/-- Polynomial-time closure of complementing solver outputs. -/
def H2 : Prop :=
  ∀ A : List Bool × List (ℕ × ℕ × ℕ) → List Bool, IsPolyTime A →
    IsPolyTime (fun p => (A p).map (!·))

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R1_H1_R1_H1_R2.H1 := by
  intro hT hComp ⟨A, hA, hSol⟩
  apply hT
  have hget : ∀ (w : List Bool) (k : ℕ), k < w.length →
      (w.map (!·))[k]?.getD false = !(w[k]?.getD false) := by
    intro w k hk
    simp [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem (by simpa using hk : k < (w.map (!·)).length)]
  refine ⟨fun p => (A p).map (!·), hComp A hA, fun p ⟨a, hhd, hlen, hedge⟩ => ?_⟩
  have hEx : ∃ a' : List Bool, a'.headD false = false ∧ a'.length = p.1.length ∧
      ∀ e ∈ p.2, e.1 < p.1.length → e.2.1 < p.1.length → e.2.2 < p.1.length →
        ¬ (a'[e.1]?.getD false = a'[e.2.1]?.getD false ∧
           a'[e.2.1]?.getD false = a'[e.2.2]?.getD false) := by
    refine ⟨a.map (!·), ?_, by simpa using hlen, fun e he h1 h2 h3 ⟨he1, he2⟩ => ?_⟩
    · cases a with | nil => rfl | cons b tl => simp at hhd; subst hhd; rfl
    · rw [hget a e.1 (by omega), hget a e.2.1 (by omega)] at he1
      rw [hget a e.2.1 (by omega), hget a e.2.2 (by omega)] at he2
      exact hedge e he h1 h2 h3 ⟨Bool.not_inj he1, Bool.not_inj he2⟩
  obtain ⟨hhd', hlen', hedge'⟩ := hSol p hEx
  refine ⟨?_, by simpa using hlen', fun e he h1 h2 h3 ⟨he1, he2⟩ => ?_⟩
  · cases hAp : A p with
    | nil => dsimp only; rw [hAp]; rfl
    | cons b tl => simp [hAp] at hhd'; subst hhd'; dsimp only; rw [hAp]; rfl
  · rw [hget (A p) e.1 (by omega), hget (A p) e.2.1 (by omega)] at he1
    rw [hget (A p) e.2.1 (by omega), hget (A p) e.2.2 (by omega)] at he2
    exact hedge' e he h1 h2 h3 ⟨Bool.not_inj he1, Bool.not_inj he2⟩

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R1_H1_R1_H1_R2_H1_R1
