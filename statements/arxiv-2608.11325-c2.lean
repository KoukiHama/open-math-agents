-- corrects: arxiv-2608.11325
import Mathlib

/-!
# Bivector face inventories: the scalar and chain-level part of the compatibility question

Source: https://arxiv.org/abs/2608.11325 (Baruch Schneider, Diana Schneiderová, Yifan Zhang,
*A Chain- and Diagram-Level Semantics for Morphological Calculus*), Theorem 3.1, Theorem 17.2
(orbit-stratum bill for `n = 5`), Proposition 18.2 (Bruhat face inventory for `n = 6`) and Remark 18.3.
Credit: @pankajarm

The site asks whether the face attachments of the bivector orbit decomposition are compatible.
In the source that question is open for `S(Λ²ℝ⁶) = S¹⁴` (Remark 18.3); for `S(Λ²ℝ⁵) = S⁹`, the case
the site text names, Theorem 17.2 builds the double mapping cylinder. This is a background result:
it proves only the scalar and chain-level facts the source states around the question, for chain
complexes over an arbitrary field. (1) The `n = 6` inventory `I₆ = t²F + 3tE + 2Q + R` (the
source's Bruhat polynomials, with `q = t²`, taken as given) has coefficients `cells6` and equals
`1 + t¹⁴ + (1+t)B₆`. (2) In every chain complex over a field with `dim C_k = [t^k] I₆` and the
homology of `S¹⁴`, the boundary ranks are forced: `rank ∂_{k+1} = [t^k] B₆`. (3) Such a chain
complex exists over every field, so the scalar data alone cannot rule out a compatible model.
(4) The `n = 5` inventory `2Q + tF` equals `1 + t⁹ + (1+t)(1 + 2t² + 2t⁴ + 2t⁶)`, and in every
chain complex over a field with these cell dimensions and the homology of `S⁹` the boundary ranks
are forced to be `1, 0, 2, 0, 2, 0, 2` (seven pairs in all). Not covered: the geometry (Bruhat
cells, the face projections, cellular approximation, the bar realization), the Weyl group
derivation of the Bruhat polynomials, integral Smith labels, and the compatibility question itself.

Earlier edition. The edition arxiv-2608.11325 states the source's Theorem 3.1 and Corollary 3.5
for finite-dimensional complexes over a field (flag of 2026-12-13, citing PR 209370, a proof pull
request whose commit author is Jacob Gadikian). This edition keeps its definitions `Z`, `H`, `r`
word for word; its per-degree identity is used here only as a helper and is not claimed.
Earlier work. The identities in (1) and (4) and the rank bookkeeping are the source's. No earlier
Lean proof of (2) to (4) found (no GitHub search run: project rule for this pool).
-/

namespace OMA.S_arxiv_2608_11325_c2

open Polynomial

variable {K : Type} [Field K]

/-- Cycles in degree `k`: everything in degree `0`, the kernel of `d (k-1)` in degree `k ≥ 1`. -/
def Z (C : ℕ → Type) [∀ k, AddCommGroup (C k)] [∀ k, Module K (C k)]
    (d : ∀ k, C (k + 1) →ₗ[K] C k) : ∀ k, Submodule K (C k)
  | 0 => ⊤
  | k + 1 => LinearMap.ker (d k)

/-- Homology in degree `k`: cycles modulo boundaries. -/
abbrev H (C : ℕ → Type) [∀ k, AddCommGroup (C k)] [∀ k, Module K (C k)]
    (d : ∀ k, C (k + 1) →ₗ[K] C k) (k : ℕ) : Type :=
  Z C d k ⧸ (LinearMap.range (d k)).comap (Z C d k).subtype

/-- The rank `r_k` of the boundary map `∂_k : C_k → C_{k-1}`, with `r_0 = 0`. -/
noncomputable def r (C : ℕ → Type) [∀ k, AddCommGroup (C k)] [∀ k, Module K (C k)]
    (d : ∀ k, C (k + 1) →ₗ[K] C k) : ℕ → ℕ
  | 0 => 0
  | k + 1 => Module.finrank K (LinearMap.range (d k))

/-- Bruhat polynomial of `SO(6)/T³` (source, Proposition 18.2), in `t` with `q = t²`. -/
noncomputable def F6 : ℤ[X] := (1 + X ^ 2) * (1 + X ^ 2 + X ^ 4) * (1 + X ^ 2 + X ^ 4 + X ^ 6)
/-- Bruhat polynomial of `SO(6)/(U(2) × SO(2))`. -/
noncomputable def E6 : ℤ[X] := (1 + X ^ 2 + X ^ 4) * (1 + X ^ 2 + X ^ 4 + X ^ 6)
/-- Bruhat polynomial of `SO(6)/U(3) ≅ ℂP³`. -/
noncomputable def Q6 : ℤ[X] := 1 + X ^ 2 + X ^ 4 + X ^ 6
/-- Bruhat polynomial of the oriented Grassmannian `G̃₂(ℝ⁶)`. -/
noncomputable def R6 : ℤ[X] := 1 + X ^ 2 + 2 * X ^ 4 + X ^ 6 + X ^ 8

/-- Coefficients of the `n = 6` face inventory `I₆`, degrees `0` to `14`. -/
def cells6 (k : ℕ) : ℕ := [3, 3, 4, 6, 7, 9, 8, 9, 7, 6, 5, 3, 3, 0, 1].getD k 0
/-- Coefficients of the `n = 6` correction polynomial `B₆`, degrees `0` to `11`. -/
def corr6 (k : ℕ) : ℕ := [2, 1, 3, 3, 4, 5, 3, 6, 1, 5, 0, 3].getD k 0
/-- Betti numbers of `S¹⁴`. -/
def sphere14 (k : ℕ) : ℕ := if k = 0 ∨ k = 14 then 1 else 0

/-- Bruhat polynomial of `G̃₂(ℝ⁵)` and of `ℂP³` (source, Theorem 17.2). -/
noncomputable def Q5 : ℤ[X] := 1 + X ^ 2 + X ^ 4 + X ^ 6
/-- Bruhat polynomial of `SO(5)/T²`. -/
noncomputable def F5 : ℤ[X] := 1 + 2 * X ^ 2 + 2 * X ^ 4 + 2 * X ^ 6 + X ^ 8
/-- Coefficients of the `n = 5` inventory `2Q + tF`, degrees `0` to `9`. -/
def cells5 (k : ℕ) : ℕ := [2, 1, 2, 2, 2, 2, 2, 2, 0, 1].getD k 0
/-- Coefficients of the `n = 5` correction polynomial `1 + 2t² + 2t⁴ + 2t⁶`. -/
def corr5 (k : ℕ) : ℕ := [1, 0, 2, 0, 2, 0, 2].getD k 0
/-- Betti numbers of `S⁹`. -/
def sphere9 (k : ℕ) : ℕ := if k = 0 ∨ k = 9 then 1 else 0

theorem main :
    (X ^ 2 * F6 + 3 * X * E6 + 2 * Q6 + R6 = ∑ k ∈ Finset.range 15, (cells6 k : ℤ[X]) * X ^ k) ∧
    (∑ k ∈ Finset.range 15, (cells6 k : ℤ[X]) * X ^ k =
      1 + X ^ 14 + (1 + X) * ∑ k ∈ Finset.range 12, (corr6 k : ℤ[X]) * X ^ k) ∧
    (∀ (K : Type) [Field K] (C : ℕ → Type) [∀ k, AddCommGroup (C k)] [∀ k, Module K (C k)]
      [∀ k, Module.Finite K (C k)] (d : ∀ k, C (k + 1) →ₗ[K] C k),
      (∀ k, d k ∘ₗ d (k + 1) = 0) → (∀ k, Module.finrank K (C k) = cells6 k) →
      (∀ k, Module.finrank K (H C d k) = sphere14 k) → ∀ k, r C d (k + 1) = corr6 k) ∧
    (∀ (K : Type) [Field K], ∃ (C : ℕ → Type) (_ : ∀ k, AddCommGroup (C k))
      (_ : ∀ k, Module K (C k)) (_ : ∀ k, Module.Finite K (C k)) (d : ∀ k, C (k + 1) →ₗ[K] C k),
      (∀ k, d k ∘ₗ d (k + 1) = 0) ∧ (∀ k, Module.finrank K (C k) = cells6 k) ∧
      (∀ k, Module.finrank K (H C d k) = sphere14 k)) ∧
    (2 * Q5 + X * F5 = ∑ k ∈ Finset.range 10, (cells5 k : ℤ[X]) * X ^ k) ∧
    (∑ k ∈ Finset.range 10, (cells5 k : ℤ[X]) * X ^ k =
      1 + X ^ 9 + (1 + X) * ∑ k ∈ Finset.range 7, (corr5 k : ℤ[X]) * X ^ k) ∧
    (∀ (K : Type) [Field K] (C : ℕ → Type) [∀ k, AddCommGroup (C k)] [∀ k, Module K (C k)]
      [∀ k, Module.Finite K (C k)] (d : ∀ k, C (k + 1) →ₗ[K] C k),
      (∀ k, d k ∘ₗ d (k + 1) = 0) → (∀ k, Module.finrank K (C k) = cells5 k) →
      (∀ k, Module.finrank K (H C d k) = sphere9 k) → ∀ k, r C d (k + 1) = corr5 k) := by
  sorry

end OMA.S_arxiv_2608_11325_c2
