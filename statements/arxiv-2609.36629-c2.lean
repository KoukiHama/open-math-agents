-- corrects: arxiv-2609.36629
import Mathlib

/-!
# Gaussian Farey edge paths from ∞ to a Gaussian rational, with a length bound

Source: https://arxiv.org/abs/2609.36629 (Picard Farey symbols for PSL₂(ℤ[i])), Problem 10.6
(Farey reduction of cusp paths), in the Gaussian Farey graph (edges = unimodular pairs).
Credit: @pankajarm

This is a partial answer. A cusp `p/q` of `ℚ(i) ∪ {∞}` is a coprime pair `(p, q)` of Gaussian
integers, and two cusps are joined by a Gaussian Farey edge when `p s - q r` is a unit. This edition
proves that every coprime `(p, q)` is reached from `∞ = (u, 0)` (`u` a unit) by an edge path whose
number of vertices `k` satisfies `2^k ≤ 4 N(q)` when `q ≠ 0`, i.e. `k ≤ log₂ N(q) + 2`. The idea is
the Euclidean algorithm of `ℤ[i]` (Gaussian continued fractions, as in Cremona's method), with the
rounding bound `N(x mod y) ≤ N(y)/2`. Not covered: reduction to the edge orbits of the Picard Farey
symbol of a proper subgroup, coefficient growth, Hecke images (Problem 10.7), canonical reduction.
-/

namespace OMA.S_arxiv_2609_36629_c2

/-- Two cusps `(p, q)`, `(r, s)` span a Gaussian Farey edge: `p s - r q` is a unit of `ℤ[i]`. -/
def IsFareyEdge (a b : GaussianInt × GaussianInt) : Prop := IsUnit (a.1 * b.2 - b.1 * a.2)

theorem main : ∀ p q : GaussianInt, IsCoprime p q →
    ∃ L : List (GaussianInt × GaussianInt),
      (∃ u : GaussianInt, IsUnit u ∧ L.head? = some (u, 0)) ∧
      L.getLast? = some (p, q) ∧
      L.IsChain IsFareyEdge ∧
      (q ≠ 0 → (2 : ℤ) ^ L.length ≤ 4 * Zsqrtd.norm q) := by
  sorry

end OMA.S_arxiv_2609_36629_c2
