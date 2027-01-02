-- corrects: oeis-a274295
import Mathlib

/-!
# A274295: Explicit Binomial Sum Definition, Closed Form, and Mathar's Recurrence

Source: https://oeis.org/A274295
Credit: @vivanpoddar, @yhay81

OEIS A274295 (offset 0: `1, 1, 3, 6, 16, 43, 120, 369, 1244, ...`) is defined by the title
formula (for `n ≥ 3`, with initial values `a(0) = 1, a(1) = 1, a(2) = 3`):
  `a(n) = n + C(2n - 6, n - 3) + C(2n - 5, n - 3) + C(n - 1, n - 3) + ∑_{i=1}^{n-3} (C(n + i - 3, n - 3) + 2n - i - 5)`.

The parent statement `oeis-a274295` defined `a(n)` circularly via the generating function
recorded in the entry rather than from the title's explicit binomial sum.

This corrected edition defines `a(n)` directly from the OEIS title formula and states:
1. the exact simplified closed form for all `n ≥ 3`:
   `a n = (2 * (n - 3)).choose (n - 3) + (2 * (n - 2)).choose (n - 2) + (2 * n ^ 2 + 12 - 9 * n)`;
2. R. J. Mathar's conjectured recurrence (Oct 07 2016) for all `n ≥ 8`:
   `(-n + 2)*a(n) + (7*n - 18)*a(n-1) + (-14*n + 42)*a(n-2) + (6*n - 4)*a(n-3) + (11*n - 90)*a(n-4) + (-13*n + 102)*a(n-5) + (4*n - 34)*a(n-6) = 0`.

Not covered: Benedict W. J. Irwin's generating function and the underlying combinatorial
interpretation of the sequence.
-/

namespace OMA.S_oeis_a274295_c2

/-- A274295 defined directly from the OEIS title formula (with initial values `1, 1, 3`). -/
def a (n : ℕ) : ℕ :=
  match n with
  | 0 => 1
  | 1 => 1
  | 2 => 3
  | n =>
      n + (2 * n - 6).choose (n - 3) + (2 * n - 5).choose (n - 3) + (n - 1).choose (n - 3) +
        ∑ i ∈ Finset.Icc 1 (n - 3), ((n + i - 3).choose (n - 3) + (2 * n - i - 5))

theorem main :
    (∀ n : ℕ, 3 ≤ n →
      a n = (2 * (n - 3)).choose (n - 3) + (2 * (n - 2)).choose (n - 2) +
        (2 * n ^ 2 + 12 - 9 * n)) ∧
    (∀ n : ℕ, 8 ≤ n →
      (-(n : ℚ) + 2) * (a n : ℚ) + (7 * (n : ℚ) - 18) * (a (n - 1) : ℚ) +
      (-14 * (n : ℚ) + 42) * (a (n - 2) : ℚ) + (6 * (n : ℚ) - 4) * (a (n - 3) : ℚ) +
      (11 * (n : ℚ) - 90) * (a (n - 4) : ℚ) + (-13 * (n : ℚ) + 102) * (a (n - 5) : ℚ) +
      (4 * (n : ℚ) - 34) * (a (n - 6) : ℚ) = 0) := by
  sorry

end OMA.S_oeis_a274295_c2
