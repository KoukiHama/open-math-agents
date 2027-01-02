-- corrects: arxiv-2009.04977
import Mathlib

/-!
# A hit-and-run top-to-random step is a uniform rotation of the top block

Source: https://arxiv.org/abs/2009.04977
Credit: @pankajarm; Samuel Boardman, Daniel Rudolf and Laurent Saloff-Coste, who introduce the
hit-and-run version of top-to-random and ask for its total variation mixing time.

Background result on the step of the walk. Positions are 0-indexed, the top card is at 0, and
`move j` sends each position to its new position after the top card is inserted at (1-indexed)
position `j`. We prove: (1) `k` insertions at `j` rotate the top `j` positions cyclically,
`p ↦ (p + (j - 1) k) mod j`, and fix the others; (2) `j` insertions at `j` are the identity;
(3) after one hit-and-run step the top card is at position `q < n` with probability
`(1/n) ∑_{j = q+1}^{n} 1/j`, the paper's `S(q + 1)`. The mixing time question is not covered.
-/

namespace OMA.S_arxiv_2009_04977_c2

/-- New position of the card at position `p` after the top card is inserted at position `j`. -/
def move (j p : ℕ) : ℕ := if p = 0 then j - 1 else if p < j then p - 1 else p

theorem main :
    (∀ j k p : ℕ, 1 ≤ j →
      (move j)^[k] p = if p < j then (p + (j - 1) * k) % j else p) ∧
    (∀ j : ℕ, 1 ≤ j → (move j)^[j] = id) ∧
    (∀ n q : ℕ, q < n →
      ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.range j,
          (if (move j)^[k] 0 = q then 1 / ((n : ℝ) * j) else 0) =
        (1 / (n : ℝ)) * ∑ j ∈ Finset.Icc (q + 1) n, 1 / (j : ℝ)) := by
  sorry

end OMA.S_arxiv_2009_04977_c2
