import FormalConjectures.Paper.CatchUpConjecture

namespace OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R6

/-- The triangular number `N * (N + 1) / 2` is even only when `N = 0` or `N ≥ 3` with
`N % 4 = 0` or `N % 4 = 3`, and the empty Catch-Up game `N = 0` ends in a draw. -/
def H1 : Prop :=
  (∀ N : ℕ, Even (N * (N + 1) / 2) → N = 0 ∨ (3 ≤ N ∧ (N % 4 = 0 ∨ N % 4 = 3))) ∧
  CatchUp.value (Finset.Icc 1 0) = CatchUp.Outcome.draw

/-- For every `N ≥ 3` with `N ≡ 0` or `3 (mod 4)`, optimal play in Catch-Up on `{1, ..., N}`
results in a draw. -/
def H2 : Prop :=
  ∀ N : ℕ, 3 ≤ N → (N % 4 = 0 ∨ N % 4 = 3) → CatchUp.value (Finset.Icc 1 N) = CatchUp.Outcome.draw

theorem main : H1 → H2 → type_of% @CatchUp.value_of_even_mul_succ_self_div_two := by
  intro h1 h2 N hEven
  rcases h1.1 N hEven with rfl | ⟨h3, hmod⟩
  · exact h1.2
  · exact h2 N h3 hmod

end OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R6
