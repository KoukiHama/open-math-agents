-- corrects: mo-419453
import Mathlib

/-!
# Classification of ranks admitting rigid expected-dimension sheaves on `ℙ²`

Source: https://mathoverflow.net/questions/419453
Credit: @Kay0k1, @yhay81

By Riemann–Roch on `ℙ²`, the expected dimension of the moduli space `M_{ℙ²}(r; c₁, c₂)`
of rank-`r` sheaves with Chern classes `(c₁, c₂) ∈ ℤ²` is
`expDim r c₁ c₂ = 2 * r * c₂ - (r - 1) * c₁^2 - (r^2 - 1)`.

Whereas the parent statement `mo-419453` hardcoded only rank `r = 3`
(`∀ a b : ℤ, 6 * b - 2 * a^2 - 8 ≠ 0`), this corrected edition states the exact
arithmetic classification for every positive rank `r : ℕ`:
1. `expDim r c₁ c₂ = 0` has an integral solution `(c₁, c₂) ∈ ℤ²` if and only if `-1` is
   a square modulo `r` (`∃ c₁ : ℤ, (r : ℤ) ∣ c₁ ^ 2 + 1`).
2. Consequently, `∀ c₁ c₂ : ℤ, expDim r c₁ c₂ ≠ 0` whenever `4 ∣ r` or some prime
   `p ≡ 3 [MOD 4]` divides `r` (in particular for `r = 3`).

Not covered: stability, nonemptiness, or fine moduli space constructions for `M_{ℙ²}(r; c₁, c₂)`.
-/

namespace OMA.S_mo_419453_c2

/-- Expected dimension `2 r c₂ - (r - 1) c₁² - (r² - 1)` of `M_{ℙ²}(r; c₁, c₂)`. -/
def expDim (r : ℕ) (c₁ c₂ : ℤ) : ℤ :=
  2 * (r : ℤ) * c₂ - ((r : ℤ) - 1) * c₁ ^ 2 - ((r : ℤ) ^ 2 - 1)

theorem main :
    (∀ r : ℕ, 0 < r →
      ((∃ c₁ c₂ : ℤ, expDim r c₁ c₂ = 0) ↔ ∃ c₁ : ℤ, (r : ℤ) ∣ c₁ ^ 2 + 1)) ∧
    (∀ r : ℕ, 4 ∣ r → ∀ c₁ c₂ : ℤ, expDim r c₁ c₂ ≠ 0) ∧
    (∀ r p : ℕ, Nat.Prime p → p % 4 = 3 → p ∣ r → ∀ c₁ c₂ : ℤ, expDim r c₁ c₂ ≠ 0) := by
  sorry

end OMA.S_mo_419453_c2
