import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R1_H1_R1_H1_R2
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H1.R1.H1.R1.H1.R2.H1.R3 of step ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H1.R1.H1.R1.H1.R2.H1
-- Credit: @Zauberio

/-!
# Direct Schaefer Reduction: Search Positive 2-in-3-SAT to Symmetry-Broken Hypergraph 2-Colorability

With vertex `0` fixed to `a[0] = false` by symmetry breaking, shifting every variable `u ↦ u + 1`
and replacing each triple `(u, v, w)` by the four hyperedges `(u+1, v+1, w+1)`, `(u+1, v+1, 0)`,
`(u+1, w+1, 0)`, `(v+1, w+1, 0)` enforces exact Positive 2-in-3-SAT on `a.tail`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R1_H1_R1_H1_R2_H1_R3

open ComplexityTheory

private lemma four_hyp_iff_2in3 (b1 b2 b3 : Bool) :
    ¬ (b1 = b2 ∧ b2 = b3) ∧ ¬ (b1 = b2 ∧ b2 = false) ∧
    ¬ (b1 = b3 ∧ b3 = false) ∧ ¬ (b2 = b3 ∧ b3 = false) ↔
    ((b1 = false ∧ b2 = true ∧ b3 = true) ∨
     (b1 = true ∧ b2 = false ∧ b3 = true) ∨
     (b1 = true ∧ b2 = true ∧ b3 = false)) := by
  cases b1 <;> cases b2 <;> cases b3 <;> decide

/-- Search Positive 2-in-3-SAT (in-bounds triples) is not solvable in polynomial time. -/
def H1 : Prop :=
  let ok2 := fun (n : ℕ) (E : List (ℕ × ℕ × ℕ)) (a : List Bool) =>
    a.length = n ∧
    ∀ e ∈ E, e.1 < n ∧ e.2.1 < n ∧ e.2.2 < n ∧
      let b1 := a[e.1]?.getD false
      let b2 := a[e.2.1]?.getD false
      let b3 := a[e.2.2]?.getD false
      (b1 = false ∧ b2 = true ∧ b3 = true) ∨
      (b1 = true ∧ b2 = false ∧ b3 = true) ∨
      (b1 = true ∧ b2 = true ∧ b3 = false)
  ¬ ∃ A : List Bool × List (ℕ × ℕ × ℕ) → List Bool, IsPolyTime A ∧
    ∀ p : List Bool × List (ℕ × ℕ × ℕ),
      (∃ a : List Bool, ok2 p.1.length p.2 a) → ok2 p.1.length p.2 (A p)

/-- Polynomial-time closure of Schaefer 4-hyperedge encoding and `.tail` decoding. -/
def H2 : Prop :=
  ∀ A : List Bool × List (ℕ × ℕ × ℕ) → List Bool, IsPolyTime A →
    IsPolyTime (fun p : List Bool × List (ℕ × ℕ × ℕ) =>
      (A (false :: p.1, (p.2.map fun e =>
        [(e.1 + 1, e.2.1 + 1, e.2.2 + 1),
         (e.1 + 1, e.2.1 + 1, 0),
         (e.1 + 1, e.2.2 + 1, 0),
         (e.2.1 + 1, e.2.2 + 1, 0)]).flatten)).tail)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R1_H1_R1_H1_R2.H1 := by
  intro h2in3 hComp ⟨A, hA, hSol⟩
  apply h2in3
  let encE : List (ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ) := fun E =>
    (E.map fun e =>
      [(e.1 + 1, e.2.1 + 1, e.2.2 + 1),
       (e.1 + 1, e.2.1 + 1, 0),
       (e.1 + 1, e.2.2 + 1, 0),
       (e.2.1 + 1, e.2.2 + 1, 0)]).flatten
  refine ⟨fun p => (A (false :: p.1, encE p.2)).tail, hComp A hA, fun p ⟨a, hlen, ha⟩ => ?_⟩
  have hEx : ∃ a' : List Bool, a'.headD false = false ∧ a'.length = (false :: p.1).length ∧
      ∀ e ∈ encE p.2, e.1 < (false :: p.1).length → e.2.1 < (false :: p.1).length → e.2.2 < (false :: p.1).length →
        ¬ (a'[e.1]?.getD false = a'[e.2.1]?.getD false ∧
           a'[e.2.1]?.getD false = a'[e.2.2]?.getD false) := by
    refine ⟨false :: a, rfl, by simp [hlen], fun e he _ _ _ => ?_⟩
    rcases List.mem_flatten.mp he with ⟨ls, hls, he_in⟩
    rcases List.mem_map.mp hls with ⟨e0, he0, rfl⟩
    obtain ⟨_, _, _, hsat⟩ := ha e0 he0
    have hs := (four_hyp_iff_2in3 _ _ _).mpr hsat
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he_in
    rcases he_in with rfl | rfl | rfl | rfl
    · simpa only [List.getElem?_cons_succ] using hs.1
    · simpa only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some] using hs.2.1
    · simpa only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some] using hs.2.2.1
    · simpa only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some] using hs.2.2.2
  obtain ⟨hhd, hlen', hedge⟩ := hSol (false :: p.1, encE p.2) hEx
  cases hAp : A (false :: p.1, encE p.2) with
  | nil => simp [hAp] at hlen'
  | cons b0 tl =>
    simp only [hAp, List.headD_cons] at hhd
    subst hhd
    simp only [hAp, List.length_cons, Nat.add_right_cancel_iff] at hlen'
    dsimp only
    rw [hAp]; simp only [List.tail_cons]
    refine ⟨hlen', fun e0 he0 => ?_⟩
    obtain ⟨h1, h2, h3, _⟩ := ha e0 he0
    have hmem : ∀ q ∈
        [(e0.1 + 1, e0.2.1 + 1, e0.2.2 + 1),
         (e0.1 + 1, e0.2.1 + 1, 0),
         (e0.1 + 1, e0.2.2 + 1, 0),
         (e0.2.1 + 1, e0.2.2 + 1, 0)], q ∈ encE p.2 :=
      fun q hq => List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨e0, he0, rfl⟩, hq⟩
    have hq1 := hedge (e0.1 + 1, e0.2.1 + 1, e0.2.2 + 1) (hmem _ (by simp))
      (by simp; omega) (by simp; omega) (by simp; omega)
    have hq2 := hedge (e0.1 + 1, e0.2.1 + 1, 0) (hmem _ (by simp))
      (by simp; omega) (by simp; omega) (by simp)
    have hq3 := hedge (e0.1 + 1, e0.2.2 + 1, 0) (hmem _ (by simp))
      (by simp; omega) (by simp; omega) (by simp)
    have hq4 := hedge (e0.2.1 + 1, e0.2.2 + 1, 0) (hmem _ (by simp))
      (by simp; omega) (by simp; omega) (by simp)
    simp only [hAp, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some] at hq1 hq2 hq3 hq4
    exact ⟨h1, h2, h3, (four_hyp_iff_2in3 _ _ _).mp ⟨hq1, hq2, hq3, hq4⟩⟩

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R1_H1_R1_H1_R2_H1_R3
