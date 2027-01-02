import OMAReductions.R_oeis_a261309_R3

-- Credit: @vavo

open OMA.S_oeis_a261309
theorem OMA.solution : OMA.R_oeis_a261309_R3.H1 := by
  have parity : ∀ n : ℕ, 3 ≤ n → (a n + n) % 2 = 1 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      have odd : ¬ 2 ∣ Nat.gcd (a n) (9 * n + 8) := by
        intro h
        have h₁ := Nat.dvd_trans h (Nat.gcd_dvd_left (a n) (9 * n + 8))
        have h₂ := Nat.dvd_trans h (Nat.gcd_dvd_right (a n) (9 * n + 8))
        omega
      rw [a, if_neg (by omega)]
      omega
  intro n he hn hz
  have hp := parity n hn
  omega
