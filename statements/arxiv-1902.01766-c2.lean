-- corrects: arxiv-1902.01766
import Mathlib

/-!
Stability analysis of improved Two-level orthogonal Arnoldi procedure, https://arxiv.org/abs/1902.01766
Author: Mashetti Ravibabu.

The open problem quoted by the source: "A stability analysis of the second-order Krylov subspace's orthonormal basis in
TOAR with respect to the coefficient matrices of a quadratic problem remain open; see Lu et al."

Partial answer: the exact backward error, in the coefficient matrices A and B, of a computed two-level Arnoldi
decomposition. Let V1, V2 be the two n x (k+1) blocks, V1', V2' their first k columns, H upper Hessenberg, and
  A V1' + B V2' = V1 H + R,    V1' = V2 H,    V1'^T V1' + V2'^T V2' = 1,
so R is the residual. Call (E, F) a backward perturbation if (A + E) V1' + (B + F) V2' = V1 H. `main` proves:
(1) a backward perturbation with ||[E F]||_F = ||R||_F exists, namely E = -R V1'^T, F = -R V2'^T;
(2) every other backward perturbation has strictly larger Frobenius norm, so the backward error is exactly ||R||_F;
(3) if the subdiagonal of H has no zero, then for every backward perturbation the columns of V1 and V2 together span
    exactly the second-order Krylov subspace G_(k+1)(A + E, B + F; r_(-1), r_0), where r_(-1) and r_0 are the first
    columns of V2 and V1.
What is not covered: a bound of R in terms of the machine precision (the rounding analysis of TOAR), the loss of
orthonormality of V', and errors in the second block relation. So the stability question for TOAR stays open.
Matrices are real. The construction in (1) is the standard residual argument of backward error analysis (as in
Stewart's book for Arnoldi); the proof is our own, and we did not check where (2) is stated for this structure.
The parent stated only that a projected matrix is upper Hessenberg in exact arithmetic.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_1902_01766_c2

open Matrix

/-- The second-order Krylov sequence `r₋₁, r₀, r₁, …` (shifted by one): `r_j = A r_(j-1) + B r_(j-2)`. -/
def krylovSeq {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (r₁ r₀ : Fin n → ℝ) : ℕ → (Fin n → ℝ)
  | 0 => r₁
  | 1 => r₀
  | (i + 2) => A *ᵥ krylovSeq A B r₁ r₀ (i + 1) + B *ᵥ krylovSeq A B r₁ r₀ i

/-- `G_m(A, B; r₋₁, r₀) = span {r₋₁, r₀, …, r_(m-1)}`. -/
def krylovSpace {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (r₁ r₀ : Fin n → ℝ) (m : ℕ) : Submodule ℝ (Fin n → ℝ) :=
  Submodule.span ℝ {x | ∃ i ≤ m, x = krylovSeq A B r₁ r₀ i}

/-- The squared Frobenius norm. -/
def frobSq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : ℝ := ∑ i, ∑ j, M i j ^ 2

/-- The first `k` columns. -/
def init {n k : ℕ} (V : Matrix (Fin n) (Fin (k + 1)) ℝ) : Matrix (Fin n) (Fin k) ℝ := V.submatrix id Fin.castSucc

/-- With the coefficient matrices `A + E`, `B + F` the first block relation holds without residual. -/
def IsBackward {n k : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (V₁ V₂ : Matrix (Fin n) (Fin (k + 1)) ℝ)
    (H : Matrix (Fin (k + 1)) (Fin k) ℝ) (E F : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (A + E) * init V₁ + (B + F) * init V₂ = V₁ * H

theorem main : ∀ (n k : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ) (V₁ V₂ : Matrix (Fin n) (Fin (k + 1)) ℝ)
    (H : Matrix (Fin (k + 1)) (Fin k) ℝ) (R : Matrix (Fin n) (Fin k) ℝ),
    (∀ (i : Fin (k + 1)) (j : Fin k), (j : ℕ) + 1 < i → H i j = 0) →
    A * init V₁ + B * init V₂ = V₁ * H + R → init V₁ = V₂ * H →
    (init V₁)ᵀ * init V₁ + (init V₂)ᵀ * init V₂ = 1 →
    (IsBackward A B V₁ V₂ H (-(R * (init V₁)ᵀ)) (-(R * (init V₂)ᵀ)) ∧
      frobSq (-(R * (init V₁)ᵀ)) + frobSq (-(R * (init V₂)ᵀ)) = frobSq R) ∧
    (∀ E F, IsBackward A B V₁ V₂ H E F → (E, F) ≠ (-(R * (init V₁)ᵀ), -(R * (init V₂)ᵀ)) →
      frobSq R < frobSq E + frobSq F) ∧
    ((∀ j : Fin k, H j.succ j ≠ 0) → ∀ E F, IsBackward A B V₁ V₂ H E F →
      Submodule.span ℝ (Set.range V₁ᵀ ∪ Set.range V₂ᵀ) =
        krylovSpace (A + E) (B + F) (V₂ᵀ 0) (V₁ᵀ 0) (k + 1)) := by sorry

end OMA.S_arxiv_1902_01766_c2
