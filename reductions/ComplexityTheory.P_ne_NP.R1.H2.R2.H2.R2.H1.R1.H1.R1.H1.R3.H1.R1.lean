import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R1_H1_R1_H1_R3
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H1.R1.H1.R1.H1.R3.H1.R1 of step ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H1.R1.H1.R1.H1.R3.H1
-- Credit: @Zauberio

/-!
# Search Vertex-0-Normalized (`a.headD false = false`) Mixed 2-Edge & 3-Edge Hypergraph 2-Colorability
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R1_H1_R1_H1_R3_H1_R1

open ComplexityTheory

private lemma mix_comp (n : ℕ) (E2 : List (ℕ × ℕ)) (E3 : List (ℕ × ℕ × ℕ)) (a : List Bool)
    (hlen : a.length = n)
    (h2 : ∀ e ∈ E2, e.1 < n → e.2 < n → a[e.1]?.getD false ≠ a[e.2]?.getD false)
    (h3 : ∀ e ∈ E3, e.1 < n → e.2.1 < n → e.2.2 < n →
      ¬ (a[e.1]?.getD false = a[e.2.1]?.getD false ∧ a[e.2.1]?.getD false = a[e.2.2]?.getD false)) :
    (a.map (!·)).length = n ∧
    (∀ e ∈ E2, e.1 < n → e.2 < n → (a.map (!·))[e.1]?.getD false ≠ (a.map (!·))[e.2]?.getD false) ∧
    (∀ e ∈ E3, e.1 < n → e.2.1 < n → e.2.2 < n →
      ¬ ((a.map (!·))[e.1]?.getD false = (a.map (!·))[e.2.1]?.getD false ∧
         (a.map (!·))[e.2.1]?.getD false = (a.map (!·))[e.2.2]?.getD false)) := by
  have hget : ∀ k < n, (a.map (!·))[k]?.getD false = !(a[k]?.getD false) := by
    intro k hk
    have hk' : k < a.length := by omega
    simp [List.getElem?_eq_getElem hk', List.getElem?_eq_getElem (by simpa using hk' : k < (a.map (!·)).length)]
  refine ⟨by simpa using hlen, ?_, ?_⟩
  · intro e he h1 h2' heq
    rw [hget e.1 h1, hget e.2 h2'] at heq
    exact h2 e he h1 h2' (Bool.not_inj heq)
  · intro e he h1 h2' h3' ⟨he1, he2⟩
    rw [hget e.1 h1, hget e.2.1 h2'] at he1
    rw [hget e.2.1 h2', hget e.2.2 h3'] at he2
    exact h3 e he h1 h2' h3' ⟨Bool.not_inj he1, Bool.not_inj he2⟩

/-- Search Vertex-0-Normalized (`a.headD false = false`) Mixed 2-Edge & 3-Edge Hypergraph 2-Colorability. -/
def H1 : Prop :=
  let validMix0 := fun (n : ℕ) (E2 : List (ℕ × ℕ)) (E3 : List (ℕ × ℕ × ℕ)) (a : List Bool) =>
    a.headD false = false ∧ a.length = n ∧
    (∀ e ∈ E2, e.1 < n → e.2 < n → a[e.1]?.getD false ≠ a[e.2]?.getD false) ∧
    (∀ e ∈ E3, e.1 < n → e.2.1 < n → e.2.2 < n →
      ¬ (a[e.1]?.getD false = a[e.2.1]?.getD false ∧
         a[e.2.1]?.getD false = a[e.2.2]?.getD false))
  ¬ ∃ A : List Bool × List (ℕ × ℕ) × List (ℕ × ℕ × ℕ) → List Bool, IsPolyTime A ∧
    ∀ p : List Bool × List (ℕ × ℕ) × List (ℕ × ℕ × ℕ),
      (∃ a : List Bool, validMix0 p.1.length p.2.1 p.2.2 a) →
      validMix0 p.1.length p.2.1 p.2.2 (A p)

/-- Polynomial-time closure of normalizing Mixed Hypergraph 2-Colorability outputs to `headD false = false`. -/
def H2 : Prop :=
  ∀ A : List Bool × List (ℕ × ℕ) × List (ℕ × ℕ × ℕ) → List Bool, IsPolyTime A →
    IsPolyTime (fun p => if (A p).headD false then (A p).map (!·) else A p)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R1_H1_R1_H1_R3.H1 := by
  intro hSB hComp ⟨A, hA, hSol⟩
  apply hSB
  refine ⟨fun p => if (A p).headD false then (A p).map (!·) else A p, hComp A hA, fun p ⟨a, _, hlen, h2, h3⟩ => ?_⟩
  obtain ⟨hlen', h2', h3'⟩ := hSol p ⟨a, hlen, h2, h3⟩
  by_cases hh : (A p).headD false = true
  · simp only [hh, ↓reduceIte]
    refine ⟨?_, mix_comp p.1.length p.2.1 p.2.2 (A p) hlen' h2' h3'⟩
    cases hAp : A p with
    | nil => simp [hAp] at hh
    | cons b tl => simp [hAp] at hh; subst hh; rfl
  · simp only [hh, ↓reduceIte]
    exact ⟨Bool.eq_false_iff.mpr hh, hlen', h2', h3'⟩

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R1_H1_R1_H1_R3_H1_R1
