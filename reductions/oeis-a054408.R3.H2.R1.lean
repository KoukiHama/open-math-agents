import OMAReductions.R_oeis_a054408_R3

/-! Split j > 20 into bounded indices (20 < j <= 40) and asymptotic indices (41 <= j). -/

namespace OMA.R_oeis_a054408_R3_H2_R1

open OMA.S_oeis_a054408
open Finset

/-- Bounded range 20 < j <= 40. -/
def H1 : Prop := ∀ a : ℕ → ℕ, IsGreedy a → ∀ j : ℕ, 20 < j → j ≤ 40 →
  let M := max j ((partialSum a (j+1) - (1 + j*(j+1))) / 2)
  let Z := (Finset.Icc (j+1) (8*M)).filter fun n =>
    let x := partialSum a n + 2*j
    x < x.minFac ^ 4
  let C := Z.filter fun n =>
    let x := partialSum a n + 2*j
    x.minFac ^ 3 ≤ x
  3 * C.card ≤ Z.card

/-- Asymptotic range 41 <= j. -/
def H2 : Prop := ∀ a : ℕ → ℕ, IsGreedy a → ∀ j : ℕ, 41 ≤ j →
  let M := max j ((partialSum a (j+1) - (1 + j*(j+1))) / 2)
  let Z := (Finset.Icc (j+1) (8*M)).filter fun n =>
    let x := partialSum a n + 2*j
    x < x.minFac ^ 4
  let C := Z.filter fun n =>
    let x := partialSum a n + 2*j
    x.minFac ^ 3 ≤ x
  3 * C.card ≤ Z.card

theorem main : H1 → H2 → OMA.R_oeis_a054408_R3.H2 := by
  intro h1 h2 a ha j hj
  by_cases hle : j ≤ 40
  · exact h1 a ha j hj hle
  · exact h2 a ha j (by omega)

end OMA.R_oeis_a054408_R3_H2_R1
