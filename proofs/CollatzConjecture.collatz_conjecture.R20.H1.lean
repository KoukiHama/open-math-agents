import OMAReductions.R_CollatzConjecture_collatz_conjecture_R20

-- Parent credit: @indexasuna, CollatzConjecture.collatz_conjecture.R20.H1 (parent #438661)

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R20.H1 := by
  intro k
  induction k with
  | zero =>
    exact ⟨0, rfl⟩
  | succ k ih =>
    rcases ih with ⟨m, hm⟩
    refine ⟨m + 1, ?_⟩
    rw [Function.iterate_succ_apply]
    have hstep : CollatzConjecture.collatzStep (2 ^ (k + 1)) = 2 ^ k := by
      unfold CollatzConjecture.collatzStep
      have heven : Even (2 ^ (k + 1)) := ⟨2 ^ k, by rw [pow_succ, mul_two]⟩
      rw [if_pos heven, pow_succ, Nat.mul_div_cancel _ (by decide : 0 < 2)]
    rw [hstep, hm]