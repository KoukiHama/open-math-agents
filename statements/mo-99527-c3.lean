-- corrects: mo-99527-c2
import Mathlib

/-!
# Minors of the Jacobian matrix of complete homogeneous symmetric polynomials

Source: https://mathoverflow.net/questions/99527

The source recalls the classical Vandermonde formula for the full Jacobian determinant of the
elementary symmetric polynomials `e_1, ..., e_n` and asks, for `n >= 4`, for an explicit closed
formula for the minors of the Jacobian matrix `(d h_j / d x_i)` of the complete homogeneous
symmetric polynomials `h_1, ..., h_n`.

What was wrong: `mo-99527` formalized only the `n = 2` and `n = 3` cases of the background
elementary-symmetric Jacobian determinant, and `mo-99527-c2` extended only that background
elementary-symmetric full Jacobian determinant to all `n`, leaving the actual question about
minors of the Jacobian of complete homogeneous symmetric polynomials completely unaddressed.

What changed: this edition gives the exact closed formula for every `m x m` minor of the
Jacobian matrix of complete homogeneous symmetric polynomials, for every commutative ring `R`,
every `n` (including all `n >= 4`), every choice of row variables `rows : Fin m -> Fin n`, and
every strictly increasing tuple of positive degrees `deg : Fin m -> Nat` (in particular every
subset of columns of `(h_1, ..., h_n)`). The minor equals the Vandermonde product
`prod_{r < s} (x_{rows s} - x_{rows r})` times the Schur polynomial `s_lambda` evaluated on the
combined alphabet `(x_{rows 0}, ..., x_{rows (m - 1)}, x_0, ..., x_{n - 1})`, where
`lambda_r = deg (m - 1 - r) - (m - r)`. The theorem simultaneously establishes the classical
bialternant identity for `schurPoly`, confirming that `schurPoly` is the standard Schur
polynomial (uniquely determined over integral domains such as `Int` and `Complex`).
-/

namespace OMA.S_mo_99527_c3

open MvPolynomial

/-- The complete homogeneous symmetric polynomial `h_k` extended to integer degrees by `0` for
`k < 0`. -/
noncomputable def hsymmInt (σ R : Type*) [Fintype σ] [DecidableEq σ] [CommRing R] (k : ℤ) :
    MvPolynomial σ R :=
  if 0 ≤ k then hsymm σ R k.toNat else 0

/-- The Schur polynomial `s_lambda` in variables `σ` via the Jacobi-Trudi formula:
`s_lambda = det (h_{lambda_r - r + c})_{0 <= r, c < m}`. -/
noncomputable def schurPoly (σ R : Type*) [Fintype σ] [DecidableEq σ] [CommRing R]
    {m : ℕ} (lam : Fin m → ℕ) : MvPolynomial σ R :=
  (Matrix.of fun r c : Fin m => hsymmInt σ R ((lam r : ℤ) - r.val + c.val)).det

/-- Exact closed formula for every `m x m` minor of the Jacobian matrix of complete homogeneous
symmetric polynomials `h_{deg c}(x_0, ..., x_{n-1})`, together with the bialternant identity
characterizing `schurPoly`. -/
theorem main :
    (∀ (R : Type) [CommRing R] (n m : ℕ) (rows : Fin m → Fin n) (deg : Fin m → ℕ),
      StrictMono deg → (∀ c, 1 ≤ deg c) →
      (Matrix.of fun r c : Fin m =>
          pderiv (rows r) (hsymm (Fin n) R (deg c))).det
        = (∏ r : Fin m, ∏ s ∈ Finset.Ioi r, (X (rows s) - X (rows r))) *
          aeval (Sum.elim (fun r => X (rows r)) X)
            (schurPoly (Fin m ⊕ Fin n) R (fun r => deg r.rev - (r.rev.val + 1)))) ∧
    (∀ (R : Type) [CommRing R] (N m : ℕ) (_hm : m ≤ N) (lam : Fin m → ℕ),
      (∏ a : Fin N, ∏ b ∈ Finset.Ioi a, (X a - X b : MvPolynomial (Fin N) R)) *
        schurPoly (Fin N) R lam
        = (Matrix.of fun a b : Fin N =>
            (X a : MvPolynomial (Fin N) R) ^
              ((if h : b.val < m then lam ⟨b.val, h⟩ else 0) + (N - 1 - b.val))).det) := by
  sorry

end OMA.S_mo_99527_c3
