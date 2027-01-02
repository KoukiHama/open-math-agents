-- corrects: oeis-a041042
import Mathlib

/-!
# OEIS A041042: Numerators of continued fraction convergents to sqrt(27)

Sources: https://oeis.org/A041042 and https://oeis.org/A002316
Credit: @etaubman, @yhay81

The parent statement `oeis-a041042` bypassed the continued fraction of `sqrt(27)` by
hardcoding the period-4 block recurrence `block`/`weights`/`part` directly instead of
computing the convergents from `GenContFract.of (Real.sqrt 27)`.

This corrected edition defines `numerator n` directly from Mathlib's
`GenContFract.of (Real.sqrt 27)` as `⌊(GenContFract.of (Real.sqrt 27)).nums n⌋`
(offset 0: `5, 26, 265, 1351, 13775, 70226, ...`), and defines Lehmer's sequence
`beta` (OEIS A002316, offset 0) via its twelve initial terms and order-12 recurrence
`beta (n + 12) = -2702 * beta (n + 6) - beta n`.

`main` states the conjecture from OEIS A041042 that every term `numerator n` belongs
to `|A002316|`: for all `n : ℕ`, there exists `m : ℕ` such that `numerator n = |beta m|`.

Not covered: the denominators of the convergents to `sqrt(27)` (A041043) and the
Gerry Martens interspersion formulas.
-/

namespace OMA.S_oeis_a041042_c2

/-- The numerator `p_n` of the `n`-th convergent of `√27`. -/
noncomputable def numerator (n : ℕ) : ℤ :=
  ⌊(GenContFract.of (Real.sqrt 27)).nums n⌋

/-- Lehmer's sequence A002316 (offset 0). -/
def beta : ℕ → ℤ
  | 0 => 1
  | 1 => 5
  | 2 => 26
  | 3 => 97
  | 4 => 265
  | 5 => 362
  | 6 => -1351
  | 7 => -13775
  | 8 => -70226
  | 9 => -262087
  | 10 => -716035
  | 11 => -978122
  | n + 12 => -2702 * beta (n + 6) - beta n

theorem main : ∀ n : ℕ, ∃ m : ℕ, numerator n = |beta m| := by
  sorry

end OMA.S_oeis_a041042_c2
