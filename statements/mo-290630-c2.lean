-- corrects: mo-290630
import Mathlib

/-!
"Rings" with partially defined addition, https://mathoverflow.net/questions/290630
Credit: @pankajarm
The parent edition only checked one example, the unit interval; here partial rings are treated in general.
A partial ring is a semigroup with the graph `Add x y z` ("x + y is defined and equals z") of a partial addition.
Proved: (1) every partial ring has a universal map to a ring, and it lies inside some ring exactly when that map is
injective; (2) not every partial ring does (S. Landsburg's comment asks for such an example): for some two-element one
every map to a ring is zero; (3) if a ring R is a union of partial subrings P i, so that any x, y lie with x + y in a
common P i, then compatible partial maps P i → T glue to a unique additive and multiplicative map R → T, which is
injective exactly when each partial map is. So (3) explains what the property in the question gives.
This is a partial answer: the request for literature, and R that is a union in a weaker sense, are not covered.
-/

namespace OMA.S_mo_290630_c2

structure PartialRing (P : Type) [Semigroup P] where
  Add : P → P → P → Prop
  unique : ∀ x y z z', Add x y z → Add x y z' → z = z'
  comm : ∀ x y z, Add x y z → Add y x z
  assoc : ∀ a b c d, (∃ t, Add a b t ∧ Add t c d) ↔ ∃ u, Add b c u ∧ Add a u d
  mul_add : ∀ x y z w, Add y z w → Add (x * y) (x * z) (x * w)
  add_mul : ∀ x y z w, Add y z w → Add (y * x) (z * x) (w * x)

/-- Maps from a partial ring to a ring that respect products and all defined sums. -/
structure IsHom {P : Type} [Semigroup P] (S : PartialRing P) {R : Type} [Ring R] (f : P → R) :
    Prop where
  map_mul : ∀ x y, f (x * y) = f x * f y
  map_add : ∀ x y z, S.Add x y z → f x + f y = f z

theorem main :
    (∀ (P : Type) [Semigroup P] (S : PartialRing P), ∃ (R : Type) (_ : Ring R) (i : P → R),
      IsHom S i ∧
      (∀ (T : Type) [Ring T] (f : P → T), IsHom S f → ∃! F : R →+* T, ∀ x, F (i x) = f x) ∧
      (Function.Injective i ↔
        ∃ (T : Type) (_ : Ring T) (f : P → T), IsHom S f ∧ Function.Injective f)) ∧
    (∃ (P : Type) (_ : Semigroup P) (S : PartialRing P), Nat.card P = 2 ∧
      ∀ (T : Type) [Ring T] (f : P → T), IsHom S f → ∀ x, f x = 0) ∧
    (∀ (R T ι : Type) [Ring R] [Ring T] (P : ι → Set R) (φ : ∀ i, P i → T),
      (∀ i, ∀ x ∈ P i, ∀ y ∈ P i, x * y ∈ P i) →
      (∀ x y, ∃ i, x ∈ P i ∧ y ∈ P i ∧ x + y ∈ P i) →
      (∀ i (x y z : P i), (x : R) * y = z → φ i x * φ i y = φ i z) →
      (∀ i (x y z : P i), (x : R) + y = z → φ i x + φ i y = φ i z) →
      (∀ i j (x : P i) (y : P j), (x : R) = y → φ i x = φ j y) →
      ∃! F : R →ₙ+* T, (∀ i (x : P i), F x = φ i x) ∧
        (Function.Injective F ↔ ∀ i, Function.Injective (φ i))) := by sorry

end OMA.S_mo_290630_c2
