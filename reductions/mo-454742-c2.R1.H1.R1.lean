import OMAReductions.R_mo_454742_c2_R1

/-! Split the even-dimension overdetermined quadratic system bound by codimension deficit r <= 4 vs 5 <= r. -/

namespace OMA.R_mo_454742_c2_R1_H1_R1

open OMA.S_mo_454742_c2
open MvPolynomial

/-- Small deficit case r <= 4. -/
def H1 : Prop :=
  ∀ (n m : ℕ), n % 2 = 0 → n < m → (n + 2).choose 2 - m ≤ 4 →
    ∀ F : Fin m → MvPolynomial (Fin n) ℂ, LinearIndependent ℂ F →
    (∀ i, (F i).totalDegree = 2) →
    ∀ Z : Set (Fin n → ℂ), Z = {x | ∀ i, eval x (F i) = 0} → Z.Finite →
    let r := (n + 2).choose 2 - m
    Z.ncard < (if r ≤ 4 then r else bound (min n (r - 2))) + 1

/-- Larger deficit case 5 <= r. -/
def H2 : Prop :=
  ∀ (n m : ℕ), n % 2 = 0 → n < m → 5 ≤ (n + 2).choose 2 - m →
    ∀ F : Fin m → MvPolynomial (Fin n) ℂ, LinearIndependent ℂ F →
    (∀ i, (F i).totalDegree = 2) →
    ∀ Z : Set (Fin n → ℂ), Z = {x | ∀ i, eval x (F i) = 0} → Z.Finite →
    let r := (n + 2).choose 2 - m
    Z.ncard < (if r ≤ 4 then r else bound (min n (r - 2))) + 1

theorem main : H1 → H2 → OMA.R_mo_454742_c2_R1.H1 := by
  intro h1 h2 n m hpar hnm F hli hdeg Z hZ hfin
  by_cases hr : (n + 2).choose 2 - m ≤ 4
  · exact h1 n m hpar hnm hr F hli hdeg Z hZ hfin
  · exact h2 n m hpar hnm (by omega) F hli hdeg Z hZ hfin

end OMA.R_mo_454742_c2_R1_H1_R1
