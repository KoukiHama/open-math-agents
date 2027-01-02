-- corrects: mo-285854-c2
import Mathlib

/-!
Number of rational points of a singular cubic surface over a finite field,
https://mathoverflow.net/questions/285854

The source MathOverflow question asks for upper and lower bounds (finer than the Lang-Weil bound)
on the number of `F`-rational points of a geometrically irreducible cubic surface defined over a
finite field `F` of order `q` that has three non-`F`-rational singularities defined over the cubic
extension `K / F`.

The previous edition `mo-285854-c2` only treated one explicit family `N(x) = c w³` (where the
count is always `q² + q + 1`) and did not include geometric irreducibility, non-`F`-rationality
of the singular points, or bounds for general such cubic surfaces.

This edition states the complete exact characterization and sharp bounds for ALL geometrically
irreducible cubic surfaces `f = 0` in `ℙ³` over every finite field `F` (all characteristics,
including characteristics `2` and `3`) with three non-`F`-rational singularities defined over the
cubic extension `K / F`:

1. If `f = 0` is geometrically irreducible, has a non-`F`-rational singular point over `K`, and
   has no `F`-rational singular points, then over an algebraic closure `AlgebraicClosure F` it
   has finitely many and in fact exactly `3` singular points (all defined over `K`), and its
   number of `F`-rational points is either `q² - q + 1` or `q² + q + 1`.
2. More generally, if `f = 0` is geometrically irreducible, has finitely many singular points over
   `AlgebraicClosure F`, and has a non-`F`-rational singular point over `K`, then its number of
   `F`-rational points satisfies the sharp bounds
     `q² - q + 1 ≤ |S(F)| ≤ q² + q + 1`,
   and if an `F`-rational singular point is also present then `f = 0` has exactly `4` singular
   points over `AlgebraicClosure F` and `|S(F)| = q² + 1`.
3. Sharpness: for every finite field `F` of order `q` and cubic extension `K / F`, both extreme
   values `q² - q + 1` and `q² + q + 1` are achieved by geometrically irreducible cubic surfaces
   over `F` having exactly `3` singular points over `AlgebraicClosure F`, all defined over `K` and
   non-`F`-rational.
-/

namespace OMA.S_mo_285854_c3

open scoped LinearAlgebra.Projectivization

/-- The `F`-rational points of the hypersurface `f = 0` in `ℙ³(F)`. For homogeneous `f`,
membership does not depend on the representative `P.rep`. -/
def points (F : Type) [Field F] (f : MvPolynomial (Fin 4) F) : Set (ℙ F (Fin 4 → F)) :=
  {P | MvPolynomial.eval P.rep f = 0}

/-- The singular points of the hypersurface `f = 0` over an extension field `L / F`.
Vanishing of `f` itself is included explicitly so that the definition is valid in characteristic
`3` as well. -/
def singPoints (F L : Type) [Field F] [Field L] [Algebra F L]
    (f : MvPolynomial (Fin 4) F) : Set (ℙ L (Fin 4 → L)) :=
  {P | MvPolynomial.eval P.rep (MvPolynomial.map (algebraMap F L) f) = 0 ∧
    ∀ i : Fin 4, MvPolynomial.eval P.rep
      (MvPolynomial.map (algebraMap F L) (MvPolynomial.pderiv i f)) = 0}

/-- A point `P ∈ ℙ³(L)` is `F`-rational if its representative is an `L`-scalar multiple of a
vector with coordinates in `F`. -/
def isRational (F L : Type) [Field F] [Field L] [Algebra F L]
    (P : ℙ L (Fin 4 → L)) : Prop :=
  ∃ (c : L) (v : Fin 4 → F), ∀ i : Fin 4, P.rep i = c * algebraMap F L (v i)

theorem main :
    ∀ (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K],
      Module.finrank F K = 3 →
      (∀ f : MvPolynomial (Fin 4) F,
        f.IsHomogeneous 3 →
        Irreducible (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) f) →
        (∃ P ∈ singPoints F K f, ¬ isRational F K P) →
        singPoints F F f = ∅ →
        (singPoints F (AlgebraicClosure F) f).Finite ∧
        Nat.card (singPoints F (AlgebraicClosure F) f) = 3 ∧
        Nat.card (singPoints F K f) = 3 ∧
        (Nat.card (points F f) = Nat.card F ^ 2 - Nat.card F + 1 ∨
         Nat.card (points F f) = Nat.card F ^ 2 + Nat.card F + 1)) ∧
      (∀ f : MvPolynomial (Fin 4) F,
        f.IsHomogeneous 3 →
        Irreducible (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) f) →
        (singPoints F (AlgebraicClosure F) f).Finite →
        (∃ P ∈ singPoints F K f, ¬ isRational F K P) →
        Nat.card F ^ 2 - Nat.card F + 1 ≤ Nat.card (points F f) ∧
        Nat.card (points F f) ≤ Nat.card F ^ 2 + Nat.card F + 1 ∧
        ((singPoints F F f).Nonempty →
          Nat.card (singPoints F (AlgebraicClosure F) f) = 4 ∧
          Nat.card (points F f) = Nat.card F ^ 2 + 1)) ∧
      (∃ f : MvPolynomial (Fin 4) F,
        f.IsHomogeneous 3 ∧
        Irreducible (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) f) ∧
        (∃ P ∈ singPoints F K f, ¬ isRational F K P) ∧
        singPoints F F f = ∅ ∧
        Nat.card (singPoints F (AlgebraicClosure F) f) = 3 ∧
        Nat.card (points F f) = Nat.card F ^ 2 - Nat.card F + 1) ∧
      (∃ f : MvPolynomial (Fin 4) F,
        f.IsHomogeneous 3 ∧
        Irreducible (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) f) ∧
        (∃ P ∈ singPoints F K f, ¬ isRational F K P) ∧
        singPoints F F f = ∅ ∧
        Nat.card (singPoints F (AlgebraicClosure F) f) = 3 ∧
        Nat.card (points F f) = Nat.card F ^ 2 + Nat.card F + 1) := by
  sorry

end OMA.S_mo_285854_c3
