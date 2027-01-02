import OMAReductions.R_arxiv_2610_27814_c2_R1

/-! Separate the single-triangle base case (T.card = 1) from multi-triangle disks (T.card >= 2). -/

namespace OMA.R_arxiv_2610_27814_c2_R1_H1_R1

open OMA.S_arxiv_2610_27814_c2
open MvPolynomial

/-- Single triangle base case T.card = 1. -/
def H1 : Prop :=
  ∀ (T : Finset (Finset Pt)), T.card = 1 → IsTriangulatedDisk T →
    (Module.finrank ℝ (Submodule.span ℝ (splines T)) : ℤ) =
      28 + 8 * ((interiorVertices T).ncard : ℤ) + 10 * (((boundaryVertices T).ncard : ℤ) - 3) +
        (N T 3 : ℤ) + 3 * (N T 2 : ℤ)

/-- Multi-triangle disks T.card >= 2. -/
def H2 : Prop :=
  ∀ (T : Finset (Finset Pt)), 2 ≤ T.card → IsTriangulatedDisk T →
    (Module.finrank ℝ (Submodule.span ℝ (splines T)) : ℤ) =
      28 + 8 * ((interiorVertices T).ncard : ℤ) + 10 * (((boundaryVertices T).ncard : ℤ) - 3) +
        (N T 3 : ℤ) + 3 * (N T 2 : ℤ)

theorem main : H1 → H2 → OMA.R_arxiv_2610_27814_c2_R1.H1 := by
  intro h1 h2 T hne hdisk
  have hpos : 1 ≤ T.card := Finset.card_pos.mpr hne
  by_cases hc1 : T.card = 1
  · exact h1 T hc1 hdisk
  · exact h2 T (by omega) hdisk

end OMA.R_arxiv_2610_27814_c2_R1_H1_R1
