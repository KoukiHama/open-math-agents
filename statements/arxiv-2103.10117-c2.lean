-- corrects: arxiv-2103.10117
import Mathlib

/-!
# Corner invertibility of the multiplicative moment map factors in a fission algebra

Source: https://arxiv.org/abs/2103.10117
Credit: @pankajarm; Daniel Fernandez and Estanislao Herscovich (Section 4.1), building on Van den
Bergh and Crawley-Boevey and Shaw.

Background result. Let `e₁, e₂` be idempotents and `v₁₂ ∈ e₁ R e₂`, `v₂₁ ∈ e₂ R e₁` arrows. We prove
that `e₁ + v₁₂ v₂₁` is invertible in the corner `e₁ R e₁` if and only if `e₂ + v₂₁ v₁₂` is invertible
in `e₂ R e₂`, and that when `g₂⁻¹` is the corner inverse of `g₂ = e₂ + v₂₁ v₁₂` the element
`g₁ = e₁ - v₁₂ g₂⁻¹ v₂₁` of Section 4.1 is exactly the corner inverse of `e₁ + v₁₂ v₂₁`. So the
localization defining the fission algebra inverts both factors of the moment map. The conjecture on
`H₀`-Poisson structures is not covered.
-/

namespace OMA.S_arxiv_2103_10117_c2

/-- `h` is a two-sided inverse of `x` in the corner ring `e R e`. -/
def CornerInv {R : Type} [Ring R] (e x h : R) : Prop :=
  e * h = h ∧ h * e = h ∧ x * h = e ∧ h * x = e

theorem main : ∀ (R : Type) [Ring R] (e₁ e₂ v₁₂ v₂₁ : R),
    e₁ * e₁ = e₁ → e₂ * e₂ = e₂ →
    e₁ * v₁₂ = v₁₂ → v₁₂ * e₂ = v₁₂ → e₂ * v₂₁ = v₂₁ → v₂₁ * e₁ = v₂₁ →
    ((∃ h, CornerInv e₁ (e₁ + v₁₂ * v₂₁) h) ↔ (∃ h, CornerInv e₂ (e₂ + v₂₁ * v₁₂) h)) ∧
    (∀ g₂inv : R, CornerInv e₂ (e₂ + v₂₁ * v₁₂) g₂inv →
      CornerInv e₁ (e₁ + v₁₂ * v₂₁) (e₁ - v₁₂ * g₂inv * v₂₁)) := by sorry

end OMA.S_arxiv_2103_10117_c2
