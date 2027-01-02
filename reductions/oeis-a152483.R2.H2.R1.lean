import OMAReductions.R_oeis_a152483_R2
import Mathlib

/-! Split the exponential-sum lower bound for even n into bounded cases (n < 100) and asymptotic cases (100 <= n). -/

namespace OMA.R_oeis_a152483_R2_H2_R1

open OMA.S_oeis_a152483

/-- Bounded even cases n < 100. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n < 100 → Even n →
    n ∉ ({2, 4, 6, 8, 10, 12, 14, 16, 20, 22, 26, 28, 32, 38, 52, 62} : Set ℕ) →
    ∀ A : Finset ℕ, (∀ a, a ∈ A ↔ 0 < a ∧ a < n ∧ IsOddSemiprime a) →
    -(3/2 : ℝ) * (A.card : ℝ)^2 <
      ∑ t ∈ ((Finset.range n).erase 0).erase (n / 2),
        ∑ a ∈ A, ∑ b ∈ A, Real.cos (2 * Real.pi * (t : ℝ) * (a + (b : ℝ)) / n)

/-- Asymptotic even regime 100 <= n. -/
def H2 : Prop :=
  ∀ n : ℕ, 100 ≤ n → Even n →
    ∀ A : Finset ℕ, (∀ a, a ∈ A ↔ 0 < a ∧ a < n ∧ IsOddSemiprime a) →
    -(3/2 : ℝ) * (A.card : ℝ)^2 <
      ∑ t ∈ ((Finset.range n).erase 0).erase (n / 2),
        ∑ a ∈ A, ∑ b ∈ A, Real.cos (2 * Real.pi * (t : ℝ) * (a + (b : ℝ)) / n)

theorem main : H1 → H2 → OMA.R_oeis_a152483_R2.H2 := by
  intro h1 h2 n hpos hev hnot A hA
  by_cases hlt : n < 100
  · exact h1 n hpos hlt hev hnot A hA
  · exact h2 n (by omega) hev A hA

end OMA.R_oeis_a152483_R2_H2_R1
