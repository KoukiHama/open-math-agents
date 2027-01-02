import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R2
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H1.R2.H1.R3 of step ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H1.R2.H1
-- Credit: @Zauberio

/-!
# Schaefer Reduction: Search Positive 1-in-3-SAT to Search Signed NAE-3-SAT

Reduces Search Signed NAE-3-SAT (`ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H1.R2.H1`) to Search Positive 1-in-3-SAT (`H1`) via Schaefer's
anchor-variable encoding: shift every variable index `u ↦ false :: u` (index `i ↦ i + 1`), reserve
variable `0` (`[]`) as a global `false` anchor (enforced via NAE complement symmetry), and replace
each positive 1-in-3 clause `(u, v, t)` by the four NAE-3-SAT clauses
`((T, u+1), (T, v+1), (T, t+1))` and `((T, x+1), (T, y+1), (F, 0))` for all pairs in `{u, v, t}`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R2_H1_R3

open ComplexityTheory

private lemma nae_comp_inv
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

private lemma four_nae_iff_one_in_three (b1 b2 b3 : Bool) :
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

/-- Polynomial-time closure of the 4-clause Schaefer encoding and anchor-normalized decoding. -/
def H2 : Prop :=
  ∀ A : List ((Bool × List Bool) × (Bool × List Bool) × (Bool × List Bool)) → List Bool,
    IsPolyTime A →
    IsPolyTime (fun F : List (List Bool × List Bool × List Bool) =>
      let enc := (F.map fun c =>
        [((true, false :: c.1), (true, false :: c.2.1), (true, false :: c.2.2)),
         ((true, false :: c.1), (true, false :: c.2.1), (false, [])),
         ((true, false :: c.1), (true, false :: c.2.2), (false, [])),
         ((true, false :: c.2.1), (true, false :: c.2.2), (false, []))]).flatten
      let w := A enc
      (if w.headD false then w.map (!·) else w).tail)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R2.H1 := by
  intro h1in3 hComp ⟨A, hA, hSol⟩
  apply h1in3
  let enc : List (List Bool × List Bool × List Bool) →
      List ((Bool × List Bool) × (Bool × List Bool) × (Bool × List Bool)) := fun F =>
    (F.map fun c =>
      [((true, false :: c.1), (true, false :: c.2.1), (true, false :: c.2.2)),
       ((true, false :: c.1), (true, false :: c.2.1), (false, [])),
       ((true, false :: c.1), (true, false :: c.2.2), (false, [])),
       ((true, false :: c.2.1), (true, false :: c.2.2), (false, []))]).flatten
  refine ⟨fun F => let w := A (enc F); (if w.headD false then w.map (!·) else w).tail,
    hComp A hA, fun F ⟨a, ha⟩ => ?_⟩
  have hEx : ∃ w : List Bool, ∀ c ∈ enc F,
      c.1.2.length < w.length ∧ c.2.1.2.length < w.length ∧ c.2.2.2.length < w.length ∧
      let v1 := w[c.1.2.length]?.getD false == c.1.1
      let v2 := w[c.2.1.2.length]?.getD false == c.2.1.1
      let v3 := w[c.2.2.2.length]?.getD false == c.2.2.1
      (v1 || v2 || v3) = true ∧ (!v1 || !v2 || !v3) = true := by
    refine ⟨false :: a, fun c hc => ?_⟩
    rcases List.mem_flatten.mp hc with ⟨ls, hls, hc_in⟩
    rcases List.mem_map.mp hls with ⟨c0, hc0, rfl⟩
    obtain ⟨h1, h2, h3, hsat⟩ := ha c0 hc0
    obtain ⟨⟨h1a, h1b⟩, h12, h13, h23⟩ := (four_nae_iff_one_in_three _ _ _).mpr hsat
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc_in
    rcases hc_in with rfl | rfl | rfl | rfl <;>
      simp only [List.length_cons, List.length_nil, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.getD_some, beq_true, beq_self_eq_true, Bool.or_true, Bool.not_true, Bool.or_false]
    · exact ⟨by omega, by omega, by omega, h1a, h1b⟩
    · exact ⟨by omega, by omega, by omega, trivial, h12⟩
    · exact ⟨by omega, by omega, by omega, trivial, h13⟩
    · exact ⟨by omega, by omega, by omega, trivial, h23⟩
  have hOut := hSol (enc F) hEx
  set w := A (enc F)
  set w' := if w.headD false then w.map (!·) else w
  have hw'_ok : ∀ c ∈ enc F,
      c.1.2.length < w'.length ∧ c.2.1.2.length < w'.length ∧ c.2.2.2.length < w'.length ∧
      let v1 := w'[c.1.2.length]?.getD false == c.1.1
      let v2 := w'[c.2.1.2.length]?.getD false == c.2.1.1
      let v3 := w'[c.2.2.2.length]?.getD false == c.2.2.1
      (v1 || v2 || v3) = true ∧ (!v1 || !v2 || !v3) = true := by
    dsimp only [w']
    by_cases hh : w.headD false = true
    · rw [if_pos hh]; exact nae_comp_inv (enc F) w hOut
    · rw [if_neg hh]; exact hOut
  have hw'_head : w'.headD false = false := by
    dsimp only [w']
    by_cases hh : w.headD false = true
    · rw [if_pos hh]
      cases hw_eq : w with
      | nil => simp [hw_eq] at hh
      | cons b tl => simp [hw_eq] at hh; subst hh; rfl
    · rw [if_neg hh]; exact Bool.eq_false_iff.mpr hh
  intro c hc
  have hmem : ∀ q ∈
      [((true, false :: c.1), (true, false :: c.2.1), (true, false :: c.2.2)),
       ((true, false :: c.1), (true, false :: c.2.1), (false, [])),
       ((true, false :: c.1), (true, false :: c.2.2), (false, [])),
       ((true, false :: c.2.1), (true, false :: c.2.2), (false, []))], q ∈ enc F :=
    fun q hq => List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨c, hc, rfl⟩, hq⟩
  have hq1 := hw'_ok ((true, false :: c.1), (true, false :: c.2.1), (true, false :: c.2.2)) (hmem _ (by simp))
  have hq2 := hw'_ok ((true, false :: c.1), (true, false :: c.2.1), (false, [])) (hmem _ (by simp))
  have hq3 := hw'_ok ((true, false :: c.1), (true, false :: c.2.2), (false, [])) (hmem _ (by simp))
  have hq4 := hw'_ok ((true, false :: c.2.1), (true, false :: c.2.2), (false, [])) (hmem _ (by simp))
  cases hw'_eq : w' with
  | nil => simp [hw'_eq] at hq1
  | cons b0 tl =>
    simp only [hw'_eq, List.headD_cons] at hw'_head
    subst hw'_head
    simp only [hw'_eq, List.length_cons, List.length_nil,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
      beq_true, beq_self_eq_true, Bool.or_true, Bool.not_true, Bool.or_false] at hq1 hq2 hq3 hq4
    have htail_eq : (if (A (enc F)).headD false then (A (enc F)).map (!·) else A (enc F)).tail = tl := by
      change w'.tail = tl; rw [hw'_eq]; rfl
    dsimp only
    rw [htail_eq]
    refine ⟨by omega, by omega, by omega, ?_⟩
    exact (four_nae_iff_one_in_three _ _ _).mp ⟨hq1.2.2.2, hq2.2.2.2.2, hq3.2.2.2.2, hq4.2.2.2.2⟩

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R2_H1_R3
