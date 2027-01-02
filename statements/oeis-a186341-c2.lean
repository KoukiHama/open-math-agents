-- corrects: oeis-a186341
import Mathlib

/-!
# A186341: Mathar's recurrence from the defining binomial transform of A186338

Source: https://oeis.org/A186341
Credit: @vivanpoddar, @yhay81

The parent formalization `oeis-a186341` defined `a(n)` directly as the coefficients of the
algebraic generating function listed in the OEIS Formula section rather than from the entry's
actual defining formula `a(n) = sum_{k=0..floor(n/2)} binomial(n-k, k) * A186338(k)`.

This statement defines `a G n` directly by that binomial sum, where `G : ℚ⟦X⟧` is the
generating function of OEIS A186338 determined by its periodic continued-fraction functional
equation `X * (2 * X - 1) * G ^ 2 + (1 - 3 * X) * G = 1 - 2 * X`, and states R. J. Mathar's
conjectured recurrence (Oct 08 2016) for all `n ≥ 9`:
`(n+2)*a(n) + 5*(-n-1)*a(n-1) + 2*(-n+3)*a(n-2) + (38*n-59)*a(n-3) + (-22*n+41)*a(n-4)
  + 4*(-22*n+81)*a(n-5) + 3*(19*n-79)*a(n-6) + 3*(29*n-164)*a(n-7) + 2*(-17*n+98)*a(n-8)
  + 16*(-2*n+15)*a(n-9) = 0`.

Not covered: the continued-fraction expansion of A186341 itself as a separate theorem.
-/

namespace OMA.S_oeis_a186341_c2

open PowerSeries

/-- A186341(n) defined from A186338 (given by its generating function `G`) via
`a(n) = ∑_{k=0}^{⌊n/2⌋} C(n - k, k) * A186338(k)`. -/
noncomputable def a (G : ℚ⟦X⟧) (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (n / 2 + 1), ((n - k).choose k : ℚ) * coeff k G

/-- R. J. Mathar's conjectured recurrence for A186341 (for `n ≥ 9`). -/
theorem main : ∀ G : ℚ⟦X⟧,
    X * (2 * X - 1) * G ^ 2 + (1 - 3 * X) * G = 1 - 2 * X →
    ∀ n : ℕ, 9 ≤ n →
      ((n : ℚ) + 2) * a G n + (-5 * (n : ℚ) - 5) * a G (n - 1) + (-2 * (n : ℚ) + 6) * a G (n - 2)
        + (38 * (n : ℚ) - 59) * a G (n - 3) + (-22 * (n : ℚ) + 41) * a G (n - 4)
        + (-88 * (n : ℚ) + 324) * a G (n - 5) + (57 * (n : ℚ) - 237) * a G (n - 6)
        + (87 * (n : ℚ) - 492) * a G (n - 7) + (-34 * (n : ℚ) + 196) * a G (n - 8)
        + (-32 * (n : ℚ) + 240) * a G (n - 9) = 0 := by
  sorry

end OMA.S_oeis_a186341_c2
