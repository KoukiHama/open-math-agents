-- corrects: arxiv-2008.02761
import Mathlib

/-!
# Down-up chains built from a time-reversed pair are stationary and reversible

Source: https://arxiv.org/abs/2008.02761
Credit: @pankajarm; Frederik Sørensen (down-up chains for the alpha-gamma model), following the down-up
chains of Aldous and of Forman, Pal, Rizzolo and Winkel.

Background result on finite state spaces. `D x y` is a down kernel from trees `X` with `n + 1` leaves to
trees `Y` with `n` leaves, `U y x` an up kernel back, both stochastic, and the laws `μ` on `X`, `ν` on `Y`
satisfy `μ x * D x y = ν y * U y x` (the up step is the time reversal of the down step, as when `μ` and
`ν` are the alpha-gamma laws, which are consistent under removal of a uniform leaf). We prove that the
down-up kernel `∑ y, D x y * U y x'` is stochastic, has `μ` as stationary law and is reversible for `μ`.
The tree model itself and the conjectured diffusive scaling limits are not covered.
-/

namespace OMA.S_arxiv_2008_02761_c2

/-- The down-up kernel: one down step followed by one up step. -/
def downUp {X Y : Type} [Fintype Y] (D : X → Y → ℝ) (U : Y → X → ℝ) (x x' : X) : ℝ :=
  ∑ y, D x y * U y x'

theorem main :
    ∀ {X Y : Type} [Fintype X] [Fintype Y] (D : X → Y → ℝ) (U : Y → X → ℝ) (μ : X → ℝ) (ν : Y → ℝ),
      (∀ x, ∑ y, D x y = 1) → (∀ y, ∑ x, U y x = 1) →
      (∀ x y, μ x * D x y = ν y * U y x) →
      (∀ x, ∑ x', downUp D U x x' = 1) ∧
      (∀ y, ∑ x, μ x * D x y = ν y) ∧
      (∀ x', ∑ x, μ x * downUp D U x x' = μ x') ∧
      (∀ x x', μ x * downUp D U x x' = μ x' * downUp D U x' x) := by
  sorry

end OMA.S_arxiv_2008_02761_c2
