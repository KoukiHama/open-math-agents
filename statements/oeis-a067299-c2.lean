-- corrects: oeis-a067299
import Mathlib

/-!
# A067299: Second column of triangle A067298

Source: https://oeis.org/A067299, https://oeis.org/A067298, and https://oeis.org/A064340
Credit: @ivillar, @yhay81

Correction over `oeis-a067299`: the parent statement defined the sequence directly
as the coefficients of the normalized algebraic generating function instead of the
OEIS entry's definition as the second column `A067298(n + 1, 1)` of the generalized
Catalan triangle A067298 built from `C(2, 2; n) = A064340(n)`.

This file defines:
- `C22 n`, the generalized Catalan number `C(2, 2; n) = A064340(n)` by its explicit
  binomial sum formula `C22 0 = C22 1 = 1` and, for `n ≥ 2`,
  `C22 n = (4^(n-1) / (n-1)) * ∑_{m=0}^{n-2} (m+1)*(m+2)*binomial(2*(n-2)-m, n-2-m) / 2^(m+1)`;
- `T n m = A067298(n, m) = ∑_{i=0}^{m} C22 i * C22 (n - i)` for `m ≤ n` (and `0` otherwise);
- `a n = T (n + 1) 1 = A067298(n + 1, 1)` (data: `2, 5, 32, 284, 2960, ...`);
and states R. J. Mathar's conjectured recurrence (Jul 21 2016) for `n ≥ 2`:
`n*(17*n-7)*a(n) + 2*(-119*n^2+270*n-96)*a(n-1) - 16*(17*n+10)*(2*n-3)*a(n-2) = 0`.

Not covered: the generating function formulas of Wolfdieter Lang and the entry's
header are not stated separately.
-/

namespace OMA.S_oeis_a067299_c2

/-- Generalized Catalan numbers `C(2, 2; n) = A064340(n)`. -/
def C22 : ℕ → ℚ
  | 0 => 1
  | 1 => 1
  | n + 2 =>
    (4 ^ (n + 1) : ℚ) / (n + 1 : ℚ) *
      ∑ m ∈ Finset.range (n + 1),
        ((m : ℚ) + 1) * ((m : ℚ) + 2) * (((2 * n - m).choose (n - m) : ℕ) : ℚ) / 2 ^ (m + 1)

/-- Generalized Catalan triangle `A067298(n, m)`. -/
def T (n m : ℕ) : ℚ :=
  if m ≤ n then ∑ i ∈ Finset.range (m + 1), C22 i * C22 (n - i) else 0

/-- Second column of triangle A067298: `A067299(n) = A067298(n + 1, 1)`. -/
def a (n : ℕ) : ℚ := T (n + 1) 1

/-- R. J. Mathar's recurrence for A067299, for `n ≥ 2`. -/
theorem main : ∀ n : ℕ, 2 ≤ n →
    (17 * (n : ℚ) ^ 2 - 7 * (n : ℚ)) * a n
      + (-238 * (n : ℚ) ^ 2 + 540 * (n : ℚ) - 192) * a (n - 1)
      + (-544 * (n : ℚ) ^ 2 + 496 * (n : ℚ) + 480) * a (n - 2) = 0 := by
  sorry

end OMA.S_oeis_a067299_c2
