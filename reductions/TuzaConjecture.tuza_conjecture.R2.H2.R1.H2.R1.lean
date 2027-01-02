import OMAReductions.R_TuzaConjecture_tuza_conjecture_R2_H2_R1

-- Reduction TuzaConjecture.tuza_conjecture.R2.H2.R1.H2.R1 of step TuzaConjecture.tuza_conjecture.R2.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_TuzaConjecture_tuza_conjecture_R2_H2_R1_H2_R1

open TuzaConjecture
open OMA.R_TuzaConjecture_tuza_conjecture_R2_H2_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (J : SimpleGraph V) (a b : V), Nonempty V → a ≠ b → ¬ J.Adj a b →
    triangleCoverNumber J = 2 * trianglePackingNumber J →
    (∀ x, J.Adj a x → J.Adj b x →
      let K := J.deleteEdges {s(a, x), s(b, x)}
      trianglePackingNumber K + 1 = trianglePackingNumber J ∧
      triangleCoverNumber K + 2 = triangleCoverNumber J ∧
      ∃ C, IsTriangleCover J C ∧ C.ncard = triangleCoverNumber J ∧
        s(a, x) ∈ C ∧ s(b, x) ∈ C) →
    (∃ x y, J.Adj a x ∧ J.Adj b x ∧ J.Adj a y ∧ J.Adj b y ∧ J.Adj x y) →
    ∃ C, IsTriangleCover J C ∧ C.ncard = triangleCoverNumber J ∧
      ∀ x, J.Adj a x → J.Adj b x → s(a, x) ∈ C ∨ s(b, x) ∈ C

/-- Second half. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (J : SimpleGraph V) (a b : V), ¬ Nonempty V → a ≠ b → ¬ J.Adj a b →
    triangleCoverNumber J = 2 * trianglePackingNumber J →
    (∀ x, J.Adj a x → J.Adj b x →
      let K := J.deleteEdges {s(a, x), s(b, x)}
      trianglePackingNumber K + 1 = trianglePackingNumber J ∧
      triangleCoverNumber K + 2 = triangleCoverNumber J ∧
      ∃ C, IsTriangleCover J C ∧ C.ncard = triangleCoverNumber J ∧
        s(a, x) ∈ C ∧ s(b, x) ∈ C) →
    (∃ x y, J.Adj a x ∧ J.Adj b x ∧ J.Adj a y ∧ J.Adj b y ∧ J.Adj x y) →
    ∃ C, IsTriangleCover J C ∧ C.ncard = triangleCoverNumber J ∧
      ∀ x, J.Adj a x → J.Adj b x → s(a, x) ∈ C ∨ s(b, x) ∈ C

theorem main : H1 → H2 →
    OMA.R_TuzaConjecture_tuza_conjecture_R2_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro V _inst1 J a b
  by_cases hc : Nonempty V
  · exact @h1 V _inst1 J a b hc
  · exact @h2 V _inst1 J a b hc

end OMA.R_TuzaConjecture_tuza_conjecture_R2_H2_R1_H2_R1
