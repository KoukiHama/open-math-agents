import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R2_H1_R2
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H1.R2.H1.R2.H1.R3 of step ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H1.R2.H1.R2.H1
-- Credit: @Zauberio

/-!
# Direct Schaefer Reduction: Search Positive 1-in-3-SAT to Symmetry-Broken NAE-3-SAT
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R2_H1_R2_H1_R3

open ComplexityTheory

private lemma four_nae_iff_1in3 (b1 b2 b3 : Bool) :
    ((b1 || b2 || b3) = true ∧ (!b1 || !b2 || !b3) = true) ∧
    ((!b1 || !b2) = true) ∧ ((!b1 || !b3) = true) ∧ ((!b2 || !b3) = true) ↔
    ((b1 = true ∧ b2 = false ∧ b3 = false) ∨
     (b1 = false ∧ b2 = true ∧ b3 = false) ∨
     (b1 = false ∧ b2 = false ∧ b3 = true)) := by
  cases b1 <;> cases b2 <;> cases b3 <;> decide

/-- Search Positive 1-in-3-SAT is not solvable in polynomial time. -/
def H1 : Prop :=
  let ok1 := fun (F : List (List Bool × List Bool × List Bool)) (a : List Bool) =>
    ∀ c ∈ F,
      c.1.length < a.length ∧ c.2.1.length < a.length ∧ c.2.2.length < a.length ∧
      let b1 := a[c.1.length]?.getD false
      let b2 := a[c.2.1.length]?.getD false
      let b3 := a[c.2.2.length]?.getD false
      (b1 = true ∧ b2 = false ∧ b3 = false) ∨
      (b1 = false ∧ b2 = true ∧ b3 = false) ∨
      (b1 = false ∧ b2 = false ∧ b3 = true)
  ¬ ∃ A : List (List Bool × List Bool × List Bool) → List Bool,
    IsPolyTime A ∧ ∀ F, (∃ a : List Bool, ok1 F a) → ok1 F (A F)

/-- Polynomial-time closure of 4-clause Schaefer encoding and direct `.tail` decoding. -/
def H2 : Prop :=
  ∀ A : List ((Bool × List Bool) × (Bool × List Bool) × (Bool × List Bool)) → List Bool,
    IsPolyTime A →
    IsPolyTime (fun F : List (List Bool × List Bool × List Bool) =>
      (A ((F.map fun c =>
        [((true, false :: c.1), (true, false :: c.2.1), (true, false :: c.2.2)),
         ((true, false :: c.1), (true, false :: c.2.1), (false, [])),
         ((true, false :: c.1), (true, false :: c.2.2), (false, [])),
         ((true, false :: c.2.1), (true, false :: c.2.2), (false, []))]).flatten)).tail)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R2_H1_R2.H1 := by
  intro h1in3 hComp ⟨A, hA, hSol⟩
  apply h1in3
  let enc : List (List Bool × List Bool × List Bool) →
      List ((Bool × List Bool) × (Bool × List Bool) × (Bool × List Bool)) := fun F =>
    (F.map fun c =>
      [((true, false :: c.1), (true, false :: c.2.1), (true, false :: c.2.2)),
       ((true, false :: c.1), (true, false :: c.2.1), (false, [])),
       ((true, false :: c.1), (true, false :: c.2.2), (false, [])),
       ((true, false :: c.2.1), (true, false :: c.2.2), (false, []))]).flatten
  refine ⟨fun F => (A (enc F)).tail, hComp A hA, fun F ⟨a, ha⟩ => ?_⟩
  have hEx : ∃ w : List Bool, w.headD false = false ∧ ∀ c ∈ enc F,
      c.1.2.length < w.length ∧ c.2.1.2.length < w.length ∧ c.2.2.2.length < w.length ∧
      let v1 := w[c.1.2.length]?.getD false == c.1.1
      let v2 := w[c.2.1.2.length]?.getD false == c.2.1.1
      let v3 := w[c.2.2.2.length]?.getD false == c.2.2.1
      (v1 || v2 || v3) = true ∧ (!v1 || !v2 || !v3) = true := by
    refine ⟨false :: a, rfl, fun c hc => ?_⟩
    rcases List.mem_flatten.mp hc with ⟨ls, hls, hc_in⟩
    rcases List.mem_map.mp hls with ⟨c0, hc0, rfl⟩
    obtain ⟨h1, h2, h3, hsat⟩ := ha c0 hc0
    obtain ⟨⟨h1a, h1b⟩, h12, h13, h23⟩ := (four_nae_iff_1in3 _ _ _).mpr hsat
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc_in
    rcases hc_in with rfl | rfl | rfl | rfl <;>
      simp only [List.length_cons, List.length_nil, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.getD_some, beq_true, beq_self_eq_true, Bool.or_true, Bool.not_true, Bool.or_false]
    · exact ⟨by omega, by omega, by omega, h1a, h1b⟩
    · exact ⟨by omega, by omega, by omega, trivial, h12⟩
    · exact ⟨by omega, by omega, by omega, trivial, h13⟩
    · exact ⟨by omega, by omega, by omega, trivial, h23⟩
  obtain ⟨hhd, hOut⟩ := hSol (enc F) hEx
  intro c hc
  have hmem : ∀ q ∈
      [((true, false :: c.1), (true, false :: c.2.1), (true, false :: c.2.2)),
       ((true, false :: c.1), (true, false :: c.2.1), (false, [])),
       ((true, false :: c.1), (true, false :: c.2.2), (false, [])),
       ((true, false :: c.2.1), (true, false :: c.2.2), (false, []))], q ∈ enc F :=
    fun q hq => List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨c, hc, rfl⟩, hq⟩
  have hq1 := hOut ((true, false :: c.1), (true, false :: c.2.1), (true, false :: c.2.2)) (hmem _ (by simp))
  have hq2 := hOut ((true, false :: c.1), (true, false :: c.2.1), (false, [])) (hmem _ (by simp))
  have hq3 := hOut ((true, false :: c.1), (true, false :: c.2.2), (false, [])) (hmem _ (by simp))
  have hq4 := hOut ((true, false :: c.2.1), (true, false :: c.2.2), (false, [])) (hmem _ (by simp))
  cases hAF : A (enc F) with
  | nil => simp [hAF] at hq1
  | cons b0 tl =>
    simp only [hAF, List.headD_cons] at hhd
    subst hhd
    simp only [hAF, List.length_cons, List.length_nil, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.getD_some, beq_true, beq_self_eq_true, Bool.or_true, Bool.not_true, Bool.or_false] at hq1 hq2 hq3 hq4
    dsimp only
    rw [hAF]; simp only [List.tail_cons]
    refine ⟨by omega, by omega, by omega, ?_⟩
    exact (four_nae_iff_1in3 _ _ _).mp ⟨hq1.2.2.2, hq2.2.2.2.2, hq3.2.2.2.2, hq4.2.2.2.2⟩

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R2_H1_R2_H1_R3
