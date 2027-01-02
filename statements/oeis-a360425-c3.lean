-- corrects: oeis-a360425-c2
import Mathlib

/-!
# OEIS A360425: Indices of records in A018804 (Pillai's function)

Source: https://oeis.org/A360425 (and entry history, revisions #59-#65)

In OEIS A360425, `a(n)` (offset 1) is the `n`-th positive integer `m` at which Pillai's
arithmetical function `P(m) = ∑_{k=1..m} gcd(k, m)` (A018804) attains a strict record,
meaning `P(j) < P(m)` for all `1 ≤ j < m`.

What was missing in prior editions:
- `oeis-a360425` formalized the rewritten FORMULA line `a(n) ~ exp(4 * (n - 1) / 21)`,
  which arose from an algebraic misreading of the original July 2023 conjectured law
  `n ~ 6 * (log (sqrt (a(n)))) ^ (7 / 4) + 1` (interpreting `log(sqrt(a(n)))^(7/4)` as
  `log(sqrt(a(n))^(7/4)) = (7/8) * log(a(n))`).
- `oeis-a360425-c2` only proved the elementary doubling bound `2 * P(m) + m ≤ P(2 * m)`
  and existence of a next record at most `2 * m`, without defining the sequence `a(n)`
  or stating the conjectured asymptotic.

This statement formalizes the original conjectured asymptotic law from the entry history:
`n ~ 6 * (log (sqrt (a(n)))) ^ (7 / 4) + 1` as `n → ∞`, where `log` is the natural
logarithm.
-/

namespace OMA.S_oeis_a360425_c3

/-- Pillai's arithmetical function: the sum of `gcd(k, n)` for `k = 1..n`. -/
def pillai (n : ℕ) : ℕ := ∑ k ∈ Finset.Icc 1 n, Nat.gcd k n

/-- `m` is an index of a strict record of Pillai's function. -/
def IsRecord (m : ℕ) : Prop :=
  1 ≤ m ∧ ∀ j, 1 ≤ j → j < m → pillai j < pillai m

/-- A360425 with offset 1: the `n`-th record index (`a 1 = 1, a 2 = 2, ...`). -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth IsRecord (n - 1)

theorem main :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (n : ℝ))
      (fun n : ℕ => 6 * (Real.log (Real.sqrt (a n : ℝ))) ^ ((7 : ℝ) / 4) + 1) := by
  sorry

end OMA.S_oeis_a360425_c3
