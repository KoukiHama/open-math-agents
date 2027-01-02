-- corrects: mo-313441
import Mathlib

/-!
Categorifying Hyperoperations, https://mathoverflow.net/questions/313441
Credit: @pankajarm
The question hopes that tetration by a fixed object A is given by a right adjoint ᴬ(-) to the exponential functor (-)ᴬ,
continuing the chain (- × A) ⊣ (-)ᴬ ⊣ ᴬ(-). In the category of sets this is decided here: the functor X ↦ (A → X) has a
right adjoint if and only if A has exactly one element, and then any right adjoint sends X to a set in bijection with X
(the tetrate of height one). So in sets this adjunction defines no tetrate of height other than one. The earlier
statement only hardcoded iterated exponentials at natural heights, functorial for bijections; this one concerns all maps.
This is a partial answer: it rules out the proposed adjunction in sets; other universal properties, other categories and
higher hyperoperations are not covered.
-/

namespace OMA.S_mo_313441_c2

open CategoryTheory

/-- The exponential functor `X ↦ (A → X)` on sets, acting on every map by composition. -/
def expFunctor (A : Type) : Type ⥤ Type where
  obj X := A → X
  map f := TypeCat.ofHom fun φ a => f (φ a)

theorem main : ∀ A : Type,
    ((expFunctor A).IsLeftAdjoint ↔ Nonempty (Unique A)) ∧
    ∀ R : Type ⥤ Type, Nonempty (expFunctor A ⊣ R) → ∀ X : Type, Nonempty (R.obj X ≃ X) := by sorry

end OMA.S_mo_313441_c2
