import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R2_H1_R2
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H1.R2.H1.R2.H1.R1 of step ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H1.R2.H1.R2.H1
-- Credit: @Zauberio

/-!
# Search Symmetry-Broken Monotone (Positive) NAE-3-SAT
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R2_H1_R2_H1_R1

open ComplexityTheory

/-- Search Symmetry-Broken Monotone NAE-3-SAT (`w.headD false = false`) is not in P. -/
def H1 : Prop :=
  let okPos0 := fun (F : List (List Bool × List Bool × List Bool)) (w : List Bool) =>
    w.headD false = false ∧
    ∀ c ∈ F,
      c.1.length < w.length ∧ c.2.1.length < w.length ∧ c.2.2.length < w.length ∧
      let v1 := w[c.1.length]?.getD false
      let v2 := w[c.2.1.length]?.getD false
      let v3 := w[c.2.2.length]?.getD false
      (v1 || v2 || v3) = true ∧ (!v1 || !v2 || !v3) = true
  ¬ ∃ A : List (List Bool × List Bool × List Bool) → List Bool,
    IsPolyTime A ∧ ∀ F, (∃ w : List Bool, okPos0 F w) → okPos0 F (A F)

/-- Polynomial-time closure of positive-literal tagging for symmetry-broken NAE-3-SAT. -/
def H2 : Prop :=
  ∀ A : List ((Bool × List Bool) × (Bool × List Bool) × (Bool × List Bool)) → List Bool,
    IsPolyTime A →
    IsPolyTime (fun F : List (List Bool × List Bool × List Bool) =>
      A (F.map fun c => ((true, c.1), (true, c.2.1), (true, c.2.2))))

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R2_H1_R2.H1 := by
  intro hPos hComp ⟨A, hA, hSol⟩
  apply hPos
  let enc : List (List Bool × List Bool × List Bool) →
      List ((Bool × List Bool) × (Bool × List Bool) × (Bool × List Bool)) :=
    List.map fun c => ((true, c.1), (true, c.2.1), (true, c.2.2))
  refine ⟨fun F => A (enc F), hComp A hA, fun F ⟨w, hhd, hw⟩ => ?_⟩
  have hEx : ∃ w' : List Bool, w'.headD false = false ∧ ∀ c ∈ enc F,
      c.1.2.length < w'.length ∧ c.2.1.2.length < w'.length ∧ c.2.2.2.length < w'.length ∧
      let v1 := w'[c.1.2.length]?.getD false == c.1.1
      let v2 := w'[c.2.1.2.length]?.getD false == c.2.1.1
      let v3 := w'[c.2.2.2.length]?.getD false == c.2.2.1
      (v1 || v2 || v3) = true ∧ (!v1 || !v2 || !v3) = true := by
    refine ⟨w, hhd, fun c hc => ?_⟩
    rcases List.mem_map.mp hc with ⟨c0, hc0, rfl⟩
    simpa [beq_true] using hw c0 hc0
  obtain ⟨hhd', hOut⟩ := hSol (enc F) hEx
  refine ⟨hhd', fun c hc => ?_⟩
  have hmc := hOut ((true, c.1), (true, c.2.1), (true, c.2.2))
    (List.mem_map.mpr ⟨c, hc, rfl⟩)
  simpa [beq_true] using hmc

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R2_H1_R2_H1_R1
