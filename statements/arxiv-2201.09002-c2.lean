-- corrects: arxiv-2201.09002
import Mathlib

/-!
# Isolated Points on X_1(l^n) with rational j-invariant: nonsplit Cartan subgroup and its normalizer

Source: https://arxiv.org/abs/2201.09002 (Section 2, "Some Subgroups of GL_2(Z/lZ)")
Credit: @pankajarm, @yhay81

The parent statement `arxiv-2201.09002` only stated the properties of the nonsplit Cartan
subgroup `C_ns(ℓ)` (invertibility, closure under multiplication, order `ℓ^2 - 1`, cyclicity)
and explicitly left out its normalizer `C_ns^+(ℓ)` and its order `2 * (ℓ^2 - 1)`.

This corrected edition states both for every prime `ℓ` and quadratic non-residue `ε : ZMod ℓ`:
1. `Cns ℓ ε = {!![a, ε * b; b, a] | (a, b) ≠ (0, 0)}` consists of units, is closed under
   multiplication, has cardinality `ℓ^2 - 1`, and is cyclic.
2. Its normalizer `CnsPlus ℓ ε = {N | IsUnit N ∧ ∀ M ∈ Cns ℓ ε, N * M * N⁻¹ ∈ Cns ℓ ε}`
   equals `Cns ℓ ε ∪ (!![1, 0; 0, -1] * ·) '' Cns ℓ ε` (a disjoint union of two cosets),
   is closed under multiplication, and has cardinality `2 * (ℓ^2 - 1)`.

Not covered: isolated points on `X_1(ℓ^n)` or supersingular elliptic curves (main arithmetic
geometry results of the paper).
-/

namespace OMA.S_arxiv_2201_09002_c2

/-- The nonsplit Cartan subgroup `C_ns(ℓ)` in `GL_2(Z/ℓZ)`. -/
def Cns (ℓ : ℕ) (ε : ZMod ℓ) : Set (Matrix (Fin 2) (Fin 2) (ZMod ℓ)) :=
  {M | ∃ a b : ZMod ℓ, (a, b) ≠ (0, 0) ∧ M = !![a, ε * b; b, a]}

/-- The normalizer `C_ns^+(ℓ)` of `C_ns(ℓ)` in `GL_2(Z/ℓZ)`. -/
def CnsPlus (ℓ : ℕ) (ε : ZMod ℓ) : Set (Matrix (Fin 2) (Fin 2) (ZMod ℓ)) :=
  {N | IsUnit N ∧ ∀ M ∈ Cns ℓ ε, N * M * N⁻¹ ∈ Cns ℓ ε}

theorem main : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ε : ZMod ℓ), ¬ IsSquare ε →
    (∀ M ∈ Cns ℓ ε, IsUnit M) ∧
    (∀ M ∈ Cns ℓ ε, ∀ N ∈ Cns ℓ ε, M * N ∈ Cns ℓ ε) ∧
    (Cns ℓ ε).ncard = ℓ ^ 2 - 1 ∧
    (∃ g ∈ Cns ℓ ε, ∀ M ∈ Cns ℓ ε, ∃ k : ℕ, M = g ^ k) ∧
    (CnsPlus ℓ ε = Cns ℓ ε ∪ (fun M => !![(1 : ZMod ℓ), 0; 0, -1] * M) '' Cns ℓ ε) ∧
    (∀ M ∈ CnsPlus ℓ ε, ∀ N ∈ CnsPlus ℓ ε, M * N ∈ CnsPlus ℓ ε) ∧
    (CnsPlus ℓ ε).ncard = 2 * (ℓ ^ 2 - 1) := by
  sorry

end OMA.S_arxiv_2201_09002_c2
