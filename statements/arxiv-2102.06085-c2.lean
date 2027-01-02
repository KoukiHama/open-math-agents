-- corrects: arxiv-2102.06085
import Mathlib

/-!
# Lemma 2.1 of De Rosa-Haffter for a countable exceptional set

Source: https://arxiv.org/abs/2102.06085
Credit: @pankajarm; Luigi De Rosa and Silja Haffter, Lemma 2.1 of the paper (a tool for their lower bound).

Background result, a special case of the paper's Lemma 2.1. For `0 < θ < 1`, a `θ`-Hölder function
`e` on `[0, T]` whose derivative (within `[0, T]`) vanishes off a countable set `B ⊆ [0, T]` is constant
on `[0, T]`, and such a `B` is indeed `μH[θ]`-null, so it falls under Lemma 2.1. General closed
`μH[θ]`-null sets `B` are not covered, and neither is the conjectured sharpness of the dimension bound
for wild Euler solutions.
-/

namespace OMA.S_arxiv_2102_06085_c2

open MeasureTheory

theorem main : ∀ (T : ℝ) (θ : NNReal) (e : ℝ → ℝ) (B : Set ℝ),
    0 < θ → θ < 1 → (∃ C : NNReal, HolderOnWith C θ e (Set.Icc 0 T)) →
    B.Countable → B ⊆ Set.Icc 0 T →
    (∀ t ∈ Set.Icc 0 T \ B, HasDerivWithinAt e 0 (Set.Icc 0 T) t) →
    μH[(θ : ℝ)] B = 0 ∧ ∀ t ∈ Set.Icc 0 T, e t = e 0 := by
  sorry

end OMA.S_arxiv_2102_06085_c2
