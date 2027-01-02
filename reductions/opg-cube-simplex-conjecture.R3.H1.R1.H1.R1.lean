import OMAReductions.R_opg_cube_simplex_conjecture_R3_H1_R1

/-! Separate the polygonal case r = 2 from higher dimensions r >= 3. -/

namespace OMA.R_opg_cube_simplex_conjecture_R3_H1_R1_H1_R1

open OMA.S_opg_cube_simplex_conjecture

/-- Case r = 2. -/
def H1 : Prop :=
  ∃ q c : ℕ, 2 ≤ q ∧
    ∀ (n : ℕ) (S : Finset (EuclideanSpace ℝ (Fin n))),
    let P := (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n))))
    let L := {z : ℕ → Set (EuclideanSpace ℝ (Fin n)) | Monotone z ∧
      ∀ i, (z i).Nonempty ∧ IsExposed ℝ P (z i) ∧ dim (z i) = min (i+1) (dim P)}
    dim P = q → (∀ R : Set (EuclideanSpace ℝ (Fin n)), R.Nonempty → IsExposed ℝ P R → dim R = 2 →
      ∃ A : Set (EuclideanSpace ℝ (Fin n)), A.Nonempty ∧ IsExposed ℝ R A ∧ dim A = 2 ∧
        (Set.extremePoints ℝ A).ncard = 3) →
    L.ncard ≤ c * {f ∈ L | (Set.extremePoints ℝ (f 1)).ncard = 3}.ncard

/-- Higher dimensions r >= 3. -/
def H2 : Prop :=
  ∀ r : ℕ, 3 ≤ r → ∃ q c : ℕ, r ≤ q ∧
    ∀ (n : ℕ) (S : Finset (EuclideanSpace ℝ (Fin n))),
    let P := (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n))))
    let L := {z : ℕ → Set (EuclideanSpace ℝ (Fin n)) | Monotone z ∧
      ∀ i, (z i).Nonempty ∧ IsExposed ℝ P (z i) ∧ dim (z i) = min (i+1) (dim P)}
    dim P = q → (∀ R : Set (EuclideanSpace ℝ (Fin n)), R.Nonempty → IsExposed ℝ P R → dim R = r →
      ∃ A : Set (EuclideanSpace ℝ (Fin n)), A.Nonempty ∧ IsExposed ℝ R A ∧ dim A = 2 ∧
        (Set.extremePoints ℝ A).ncard = 3) →
    L.ncard ≤ c * {f ∈ L | (Set.extremePoints ℝ (f 1)).ncard = 3}.ncard

theorem main : H1 → H2 → OMA.R_opg_cube_simplex_conjecture_R3_H1_R1.H1 := by
  intro h1 h2 r hr
  by_cases hr2 : r = 2
  · subst hr2; exact h1
  · exact h2 r (by omega)

end OMA.R_opg_cube_simplex_conjecture_R3_H1_R1_H1_R1
