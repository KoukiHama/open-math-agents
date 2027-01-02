import OMAReductions.R_oeis_a262766_R2

/-! Split positivity of the Jacobi two-square divisor sum into small cases (1 <= n < 10) and general n >= 10. -/

namespace OMA.R_oeis_a262766_R2_H2_R1

open OMA.S_oeis_a262766
open scoped BigOperators

/-- Small cases 1 <= n < 10. -/
def H1 : Prop := by
  classical
  exact ∀ n : ℕ, 1 ≤ n → n < 10 →
    0 < ∑ z ∈ Finset.range (n + 1),
      let t := Nat.totient (z ^ 2)
      let r := n - t
      if 0 < z ∧ (∀ k : ℕ, 0 < k → k < z → Nat.totient (k ^ 2) < n) ∧
          t ≤ n ∧ (Even z ∨ r % 4 ≠ 2) then
        if r = 0 then (1 : ℤ) else
          ∑ d ∈ r.divisors, if d % 4 = 1 then 1 else if d % 4 = 3 then -1 else 0
      else 0

/-- General regime n >= 10. -/
def H2 : Prop := by
  classical
  exact ∀ n : ℕ, 10 ≤ n →
    0 < ∑ z ∈ Finset.range (n + 1),
      let t := Nat.totient (z ^ 2)
      let r := n - t
      if 0 < z ∧ (∀ k : ℕ, 0 < k → k < z → Nat.totient (k ^ 2) < n) ∧
          t ≤ n ∧ (Even z ∨ r % 4 ≠ 2) then
        if r = 0 then (1 : ℤ) else
          ∑ d ∈ r.divisors, if d % 4 = 1 then 1 else if d % 4 = 3 then -1 else 0
      else 0

theorem main : H1 → H2 → OMA.R_oeis_a262766_R2.H2 := by
  classical
  intro h1 h2 n hn
  by_cases hlt : n < 10
  · exact h1 n hn hlt
  · exact h2 n (by omega)

end OMA.R_oeis_a262766_R2_H2_R1
