-- corrects: mo-404174
import Mathlib

/-!
# Invariant metrics on homogeneous spaces: not all come from bi-invariant ones

Source: https://mathoverflow.net/questions/404174
Credit: @yhay81

MO 404174 asks whether every `K`-invariant Riemannian metric on a homogeneous space `K/N`
(for a compact Lie group `K = (G × T^m)/H` and closed subgroup `N`) is induced by a
bi-invariant metric on `K`.

The parent statement `mo-404174` hardcoded the single group `K = SU(2)` (`Matrix (Fin 2)`).
This corrected edition generalizes the Lie algebra `su(n)`, inner products, and `Ad(SU(n))`-
invariance to all `n ≥ 2` (`Matrix (Fin n) (Fin n) ℂ`), stating:
1. For every `n ≥ 2`, there exists an inner product on `su(n)` that is not `Ad(SU(n))`-invariant
   (so not every left-invariant metric on `SU(n)` is bi-invariant).
2. For every `n ≥ 2`, there exists an `Ad(SU(n))`-invariant inner product on `su(n)` (the
   negative trace form).
3. (Preserving parent's uniqueness conjunct for `n = 2`) Every `Ad(SU(2))`-invariant inner
   product on `su(2)` is a positive scalar multiple of the negative trace form.

Not covered: non-trivial isotropy subgroups `N`, non-`SU(n)` compact Lie groups `K`, and
uniqueness of the `Ad(SU(n))`-invariant inner product for `n ≥ 3`.
-/

namespace OMA.S_mo_404174_c2

/-- Lie algebra `su(n)`: skew-Hermitian traceless complex `n × n` matrices. -/
def IsSu (n : ℕ) (X : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  X.conjTranspose = -X ∧ X.trace = 0

/-- Symmetric and positive definite real bilinear form on `su(n)`. -/
def IsInner (n : ℕ) (B : LinearMap.BilinForm ℝ (Matrix (Fin n) (Fin n) ℂ)) : Prop :=
  (∀ X Y, B X Y = B Y X) ∧ ∀ X, IsSu n X → X ≠ 0 → 0 < B X X

/-- Invariance under the adjoint action of `SU(n)`. -/
def AdInv (n : ℕ) (B : LinearMap.BilinForm ℝ (Matrix (Fin n) (Fin n) ℂ)) : Prop :=
  ∀ g ∈ Matrix.specialUnitaryGroup (Fin n) ℂ, ∀ X Y, IsSu n X → IsSu n Y →
    B (g * X * star g) (g * Y * star g) = B X Y

theorem main :
    (∀ n : ℕ, 2 ≤ n → ∃ B, IsInner n B ∧ ¬ AdInv n B) ∧
    (∀ n : ℕ, 2 ≤ n → ∃ B, IsInner n B ∧ AdInv n B) ∧
    (∀ B, IsInner 2 B → AdInv 2 B →
      ∃ c : ℝ, 0 < c ∧ ∀ X Y, IsSu 2 X → IsSu 2 Y → B X Y = c * (-(X * Y).trace.re)) := by
  sorry

end OMA.S_mo_404174_c2
