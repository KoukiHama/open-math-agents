-- corrects: mo-73260
import Mathlib

/-!
# Invertibility of arbitrary `n × n` generalized Vandermonde matrices at distinct positive reals

Source: https://mathoverflow.net/questions/73260
Credit: @t1c1, @yhay81

The MathOverflow question considers generalized Vandermonde matrices with entries `x_j^{m_i}`
for strictly increasing exponents `m_0 < m_1 < ... < m_{n-1}` and distinct positive reals
`x_0, ..., x_{n-1} > 0`, noting that such matrices are always invertible over `ℝ`.

Whereas the parent statement `mo-73260` hardcoded only the `3 × 3` case (`Fin 3`,
exponents `![0, m₁, m₂]`), this corrected edition states invertibility for every size
`n : ℕ`, every strictly increasing exponent tuple (both for real exponents `m : Fin n → ℝ`
via `Real.rpow` and for natural-number exponents `m : Fin n → ℕ`), and every injective
`x : Fin n → ℝ` with `∀ i, 0 < x i`.

Not covered: explicit Schur-polynomial factorization of the determinant or complex-root
counterexamples.
-/

namespace OMA.S_mo_73260_c2

theorem main :
    (∀ (n : ℕ) (m : Fin n → ℝ), StrictMono m →
      ∀ (x : Fin n → ℝ), (∀ i, 0 < x i) → Function.Injective x →
        (Matrix.of fun i j : Fin n => (x j) ^ (m i)).det ≠ 0) ∧
    (∀ (n : ℕ) (m : Fin n → ℕ), StrictMono m →
      ∀ (x : Fin n → ℝ), (∀ i, 0 < x i) → Function.Injective x →
        (Matrix.of fun i j : Fin n => (x j) ^ (m i)).det ≠ 0) := by
  sorry

end OMA.S_mo_73260_c2
