import FormalConjectures.Wikipedia.LittlewoodConjecture
import Mathlib

-- Reduction LittlewoodConjecture.padic_littlewood_conjecture.R3 of LittlewoodConjecture.padic_littlewood_conjecture
-- Credit: @Zauberio

/-!
# Quantitative Subsequence Formulation of the `p`-adic Littlewood Conjecture
-/

namespace OMA.R_LittlewoodConjecture_padic_littlewood_conjecture_R3

open LittlewoodConjecture Filter

/-- Quantitative subsequence form: for every `ε > 0` and `N`, some `n ≥ N` gives `n * |n|_p * ‖nα‖ < ε`. -/
def H1 : Prop :=
  ∀ (α : ℝ) (p : ℕ), p.Prime → ∀ ε > (0 : ℝ), ∀ N : ℕ,
    ∃ n : ℕ, N ≤ n ∧ (n : ℝ) * padicNorm p n * distToNearestInt (n * α) < ε

/-- Nonnegativity of `n * |n|_p * ‖nα‖` and quantitative-subsequence-to-`liminf = 0` bridge. -/
def H2 : Prop :=
  (∀ (α : ℝ) (p : ℕ) (n : ℕ), 0 ≤ (n : ℝ) * padicNorm p n * distToNearestInt (n * α)) ∧
  (∀ f : ℕ → ℝ, (∀ n, 0 ≤ f n) →
    (∀ ε > (0 : ℝ), ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ f n < ε) → atTop.liminf f = 0)

theorem main : H1 → H2 → type_of% @LittlewoodConjecture.padic_littlewood_conjecture := by
  rintro h1 ⟨hnn, hlim⟩ α p hp
  exact hlim _ (hnn α p) (h1 α p hp)

end OMA.R_LittlewoodConjecture_padic_littlewood_conjecture_R3
