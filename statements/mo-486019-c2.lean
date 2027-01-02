-- corrects: mo-486019
import Mathlib

/-!
# Counterexample to finding lower-degree h with Var(f) = Var(g) ∩ Var(h) in R^2

Source: https://mathoverflow.net/questions/486019

The question asks: given real polynomials `f, g ∈ R[x, y]` with `deg(f) > deg(g)` and
`V(f) ⊆ V(g)` in `R^2`, must there exist `h ∈ R[x, y]` with `deg(h) < deg(f)` such that
`V(f) = V(g) ∩ V(h)`?

What was wrong: the original statement `mo-486019` did not exclude `g = 0`, allowing a
trivial disproof with `f = x`, `g = 0` (since `h` cannot cut out the line `x = 0` with
degree `< 1`).

What changed: this edition adds the non-degeneracy hypothesis `0 < g.totalDegree`
(so `g` is non-constant and in particular nonzero). The theorem remains false by the
degree-6/degree-5 counterexample `f = x^2 (x^2 - 4)^2 + y^2`,
`g = y (y - 1 - x) (y - 1 + x) (y - 3 - x) (y - 3 + x)` from the MathOverflow answer.
-/

namespace OMA.S_mo_486019_c2

/-- The real zero set of a two-variable polynomial. -/
def zeroSet (p : MvPolynomial (Fin 2) ℝ) : Set (Fin 2 → ℝ) :=
  {v | MvPolynomial.eval v p = 0}

/-- Strengthened (non-degenerate) version of the MO 486019 question, requiring `deg(g) > 0`. -/
theorem main : ∀ f g : MvPolynomial (Fin 2) ℝ,
    0 < g.totalDegree → g.totalDegree < f.totalDegree → zeroSet f ⊆ zeroSet g →
      ∃ h : MvPolynomial (Fin 2) ℝ, h.totalDegree < f.totalDegree ∧
        zeroSet f = zeroSet g ∩ zeroSet h := by
  sorry

end OMA.S_mo_486019_c2
