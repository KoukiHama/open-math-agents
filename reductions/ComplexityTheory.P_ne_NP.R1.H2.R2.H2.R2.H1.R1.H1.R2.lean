import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R1
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H1.R1.H1.R2 of step ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H1.R1.H1
-- Credit: @Zauberio

/-!
# Search Vertex-0-Normalized Graph 3-Colorability to Search Graph 3-Colorability

Reduces Search Graph 3-Colorability (`ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H1.R1.H1`) to vertex-0-normalized Search Graph 3-Colorability
(`H1`: the returned proper 3-coloring must assign color `0` to vertex `0`, i.e., `col.headD 0 = 0`),
by swapping color `0` with `c₀ = col.headD 0` across all vertices and proving polytime closure (`H2`).
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R1_H1_R2

open ComplexityTheory

private lemma swap0_lt3 (c0 x : ℕ) (hc0 : c0 < 3) (hx : x < 3) :
    (if x = 0 then c0 else if x = c0 then 0 else x) < 3 := by
  split_ifs <;> omega

private lemma swap0_inj (c0 x y : ℕ) (hne : x ≠ y) :
    (if x = 0 then c0 else if x = c0 then 0 else x) ≠
    (if y = 0 then c0 else if y = c0 then 0 else y) := by
  split_ifs <;> omega

/-- Search Vertex-0-Normalized Graph 3-Colorability (`col.headD 0 = 0`) is not in P. -/
def H1 : Prop :=
  let valid0 := fun (G : List (List Bool)) (col : List ℕ) =>
    col.headD 0 = 0 ∧
    col.length = G.length ∧
    (∀ u < G.length, col[u]?.getD 3 < 3) ∧
    (∀ u v, u < v → v < G.length →
      ((G[u]?.getD [])[v]?.getD false || (G[v]?.getD [])[u]?.getD false) = true →
      col[u]?.getD 3 ≠ col[v]?.getD 3)
  ¬ ∃ C : List (List Bool) → List ℕ, IsPolyTime C ∧
    ∀ G : List (List Bool), (∃ col : List ℕ, valid0 G col) → valid0 G (C G)

/-- Polynomial-time closure of swapping color `0` with `col.headD 0` across a coloring list. -/
def H2 : Prop :=
  ∀ C : List (List Bool) → List ℕ, IsPolyTime C →
    IsPolyTime (fun G =>
      let col := C G
      let c0 := col.headD 0
      col.map fun x => if x = 0 then c0 else if x = c0 then 0 else x)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R1.H1 := by
  intro hNorm0 hComp ⟨C, hC, hSol⟩
  apply hNorm0
  let norm : List ℕ → List ℕ := fun col =>
    let c0 := col.headD 0
    col.map fun x => if x = 0 then c0 else if x = c0 then 0 else x
  refine ⟨fun G => norm (C G), hComp C hC, fun G ⟨col, _, hcol⟩ => ?_⟩
  obtain ⟨hlen, hlt3, hadj⟩ := hSol G ⟨col, hcol⟩
  set col0 := C G
  have hget : ∀ u < col0.length,
      (norm col0)[u]?.getD 3 =
        (if col0[u]?.getD 3 = 0 then col0.headD 0
         else if col0[u]?.getD 3 = col0.headD 0 then 0 else col0[u]?.getD 3) := by
    intro u hu
    have hu' : u < (norm col0).length := by simp [norm, hu]
    simp [norm, List.getElem?_eq_getElem hu, List.getElem?_eq_getElem hu']
  have hc0 : col0.headD 0 < 3 := by
    cases hc : col0 with
    | nil => simp
    | cons a tl =>
      have h0 : 0 < G.length := by rw [← hlen, hc]; simp
      have ha := hlt3 0 h0
      simpa [hc] using ha
  refine ⟨?_, by simpa [norm] using hlen, ?_, ?_⟩
  · change (norm col0).headD 0 = 0
    cases hc : col0 with
    | nil => rfl
    | cons a tl => simp [norm]
  · intro u hu
    rw [hget u (by omega)]
    exact swap0_lt3 _ _ hc0 (hlt3 u hu)
  · intro u v huv hv hedge
    rw [hget u (by omega), hget v (by omega)]
    exact swap0_inj _ _ _ (hadj u v huv hv hedge)

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R1_H1_R2
