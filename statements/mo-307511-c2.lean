-- corrects: mo-307511
import Mathlib

/-!
When is the Chern class of a principal G-bundle the same as that of an associated complex vector bundle?
https://mathoverflow.net/questions/307511
Credit: @pankajarm
The parent edition asserted equality for every character, which the question itself already refutes; here the
"when" is answered for G = U(1) over the two-sphere. A circle bundle is given by its C¹ clutching function g on
the equator, and the representation is z ↦ diag(z^k₁, ..., z^kₙ). The first Chern number of a bundle is the winding
number of (the determinant of) its clutching function. Then c₁(E) = (k₁ + ... + kₙ) c₁(P), so c₁(E) = c₁(P) exactly
when the weights sum to 1 or c₁(P) = 0, and equality for all P holds exactly when the weights sum to 1.
The Hopf bundle (g = id) has number 1. This is a partial answer: it settles the first Chern number for circle
bundles over the sphere and diagonal representations; other groups, bases and higher classes are not covered.
-/

namespace OMA.S_mo_307511_c2

/-- Winding number of a nonvanishing loop parametrized by `[0, 2π]`. -/
noncomputable def winding (f : ℝ → ℂ) : ℂ :=
  (∫ t in (0 : ℝ)..(2 * Real.pi), deriv f t / f t) / (2 * (Real.pi : ℂ) * Complex.I)

/-- First Chern number of the circle bundle over the sphere with clutching function `g`. -/
noncomputable def principalChern (g : Circle → Circle) : ℂ :=
  winding fun t => (g (Circle.exp t) : ℂ)

/-- Clutching function of the vector bundle associated to `z ↦ diag(z^k₁, ..., z^kₙ)`. -/
noncomputable def associated {n : ℕ} (k : Fin n → ℤ) (g : Circle → Circle) (z : Circle) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal fun j => ((g z ^ k j : Circle) : ℂ)

/-- First Chern number of the vector bundle over the sphere with clutching function `M`. -/
noncomputable def vectorChern {n : ℕ} (M : Circle → Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  winding fun t => (M (Circle.exp t)).det

/-- The clutching function is continuously differentiable along the equator. -/
def Smooth (g : Circle → Circle) : Prop := ContDiff ℝ 1 fun t : ℝ => (g (Circle.exp t) : ℂ)

theorem main : ∀ (n : ℕ) (k : Fin n → ℤ),
    (∀ g, Smooth g → vectorChern (associated k g) = (∑ j, k j : ℤ) * principalChern g) ∧
    (∀ g, Smooth g →
      (vectorChern (associated k g) = principalChern g ↔ ∑ j, k j = 1 ∨ principalChern g = 0)) ∧
    ((∀ g, Smooth g → vectorChern (associated k g) = principalChern g) ↔ ∑ j, k j = 1) ∧
    Smooth id ∧ principalChern id = 1 := by sorry

end OMA.S_mo_307511_c2
