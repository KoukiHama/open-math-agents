import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R1_H1_R1_H1_R2
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H1.R1.H1.R1.H1.R2.H1.R2 of step ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H1.R1.H1.R1.H1.R2.H1
-- Credit: @Zauberio

/-!
# Search Symmetry-Broken Mixed 2-Edge & 3-Edge Hypergraph 2-Colorability
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R1_H1_R1_H1_R2_H1_R2

open ComplexityTheory

/-- Search Symmetry-Broken Mixed 2-Edge & 3-Edge Hypergraph 2-Colorability (`a.headD false = false`). -/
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

/-- Polynomial-time closure of embedding 2-edges `(u, v)` as degenerate 3-edges `(u, u, v)`. -/
def H2 : Prop :=
  ∀ A : List Bool × List (ℕ × ℕ × ℕ) → List Bool, IsPolyTime A →
    IsPolyTime (fun p : List Bool × List (ℕ × ℕ) × List (ℕ × ℕ × ℕ) =>
      A (p.1, p.2.2 ++ p.2.1.map fun e => (e.1, e.1, e.2)))

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R1_H1_R1_H1_R2.H1 := by
  intro hMix hComp ⟨A, hA, hSol⟩
  apply hMix
  let enc : List Bool × List (ℕ × ℕ) × List (ℕ × ℕ × ℕ) → List Bool × List (ℕ × ℕ × ℕ) :=
    fun p => (p.1, p.2.2 ++ p.2.1.map fun e => (e.1, e.1, e.2))
  refine ⟨fun p => A (enc p), hComp A hA, fun p ⟨a, hhd, hlen, h2, h3⟩ => ?_⟩
  have hEx : ∃ a' : List Bool, a'.headD false = false ∧ a'.length = p.1.length ∧
      ∀ e ∈ (enc p).2, e.1 < p.1.length → e.2.1 < p.1.length → e.2.2 < p.1.length →
        ¬ (a'[e.1]?.getD false = a'[e.2.1]?.getD false ∧
           a'[e.2.1]?.getD false = a'[e.2.2]?.getD false) := by
    refine ⟨a, hhd, hlen, fun e he h1 h2' h3' => ?_⟩
    rcases List.mem_append.mp he with he3 | he2
    · exact h3 e he3 h1 h2' h3'
    · rcases List.mem_map.mp he2 with ⟨e0, he0, rfl⟩
      intro ⟨_, heq⟩; exact h2 e0 he0 h1 h3' heq
  obtain ⟨hhd', hlen', hedge'⟩ := hSol (enc p) hEx
  refine ⟨hhd', hlen', ?_, ?_⟩
  · intro e he h1 h2' heq
    exact hedge' (e.1, e.1, e.2)
      (List.mem_append_right _ (List.mem_map.mpr ⟨e, he, rfl⟩)) h1 h1 h2' ⟨rfl, heq⟩
  · intro e he h1 h2' h3'
    exact hedge' e (List.mem_append_left _ he) h1 h2' h3'

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R1_H1_R1_H1_R2_H1_R2
