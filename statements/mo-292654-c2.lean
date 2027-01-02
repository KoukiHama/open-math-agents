-- corrects: mo-292654
import Mathlib

/-!
The definition of Drinfeld modules, https://mathoverflow.net/questions/292654
Credit: @pankajarm
The question asks why a Drinfeld module over S is built on a line bundle and not on a G_a-torsor. The earlier version
contained no Drinfeld module at all; here they are defined on a trivial chart: `A` is an F_q-algebra, `R` is a domain
over `A` (so in characteristic p), and a `DrinfeldStructure` is a family of additive polynomials phi_a in R[X], which
add and compose as the elements of A do, with derivative a at zero, one of them of degree above 1 with unit leading
coefficient. `main` determines the allowed changes of coordinate. A polynomial automorphism sigma of the affine line
over R carries a given Drinfeld structure to a Drinfeld structure iff sigma = uX with u a unit, the transition law of a
line bundle. It commutes with all translations (the transition law of a G_a-torsor) iff sigma = X + b. Hence
translations with b ≠ 0 never respect a Drinfeld structure.
Partial answer: only the gluing law on charts that are domains is treated; schemes, torsors and descent are not
formalized.
-/

namespace OMA.S_mo_292654_c2

open Polynomial

/-- `f (X + Y) = f X + f Y` as polynomials in two variables. -/
def IsAdditive {R : Type} [CommRing R] (f : R[X]) : Prop :=
  (f.map C).comp (X + C X) = f.map C + C f

/-- A Drinfeld `A`-module structure on the additive group over `R`, in a fixed coordinate. -/
structure DrinfeldStructure (A R : Type) [CommRing A] [CommRing R] [Algebra A R]
    (φ : A → R[X]) : Prop where
  additive : ∀ a, IsAdditive (φ a)
  map_add : ∀ a b, φ (a + b) = φ a + φ b
  map_mul : ∀ a b, φ (a * b) = (φ a).comp (φ b)
  map_one : φ 1 = X
  tangent : ∀ a, (φ a).coeff 1 = algebraMap A R a
  nontrivial : ∃ a, 1 < (φ a).natDegree ∧ IsUnit (φ a).leadingCoeff

theorem main : ∀ (A R : Type) [CommRing A] [CommRing R] [IsDomain R] [Algebra A R]
    (p : ℕ) [Fact p.Prime] [CharP R p]
    (φ : A → R[X]), DrinfeldStructure A R φ →
    ∀ σ τ : R[X], σ.comp τ = X → τ.comp σ = X →
      (DrinfeldStructure A R (fun a => (σ.comp (φ a)).comp τ) ↔
        ∃ u : Rˣ, σ = C (u : R) * X) ∧
      ((σ.map C).comp (X + C X) = σ.map C + C X ↔ ∃ b : R, σ = X + C b) ∧
      (∀ b : R, σ = X + C b → b ≠ 0 →
        ¬ DrinfeldStructure A R (fun a => (σ.comp (φ a)).comp τ)) := by sorry

end OMA.S_mo_292654_c2
