import OMAReductions.R_oeis_a175424_R1_H2_R1_H2_R1_H1_R1

-- Step oeis-a175424.R1.H2.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a175424.R1.H2.R1.H2.R1.H1.R1
-- Credit: @mikkolaaks0

-- Source: https://oeis.org/A175424 and https://oeis.org/A175420
-- Credit: the fold identity is from @William7743 in reduction oeis-a175424.R1.H2.R1.

open OMA.S_oeis_a175424

private lemma evalDigits (digits : List ℕ) (u : ℕ) :
    digits.foldl (· ^ ·) u = u ^ digits.prod := by
  induction digits generalizing u with
  | nil => simp
  | cons d ds ih => rw [List.foldl_cons, ih, List.prod_cons, pow_mul]

theorem OMA.solution : OMA.R_oeis_a175424_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro n
  have formula : step n = (n % 10) ^ (Nat.digits 10 (n / 10)).prod := by
    by_cases hn : n = 0
    · simp [hn, step]
    unfold step
    rw [Nat.digits_def' (by decide : 1 < 10) (Nat.pos_of_ne_zero hn)]
    exact evalDigits _ _
  refine ⟨formula, ?_, ?_⟩
  · intro hz
    by_cases hn : n = 0
    · simp [hn] at hz
    rw [Nat.digits_def' (by decide : 1 < 10) (Nat.pos_of_ne_zero hn),
        List.mem_cons] at hz
    rw [formula]
    rcases hz with h | h
    · rw [← h]
      by_cases he : (Nat.digits 10 (n / 10)).prod = 0
      · simp [he]
      · simp [zero_pow he]
    · simp [List.prod_eq_zero h]
  · intro he
    rw [formula]
    by_cases h : (Nat.digits 10 (n / 10)).prod = 0
    · exact Or.inr (by rw [h, pow_zero])
    · exact Or.inl (dvd_pow (by omega : 2 ∣ n % 10) h)
