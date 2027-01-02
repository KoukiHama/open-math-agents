import OMAReductions.R_arxiv_2301_09804_R2

-- Step arxiv-2301.09804.R2.H1
-- Reduction by @Qwert-ly. Proof written by Claude Code (Claude Opus) agents for @GusEllerm.
-- Fekete's lemma applied to u n = -log (f n), which is subadditive because f is
-- supermultiplicative (f n ≥ 1 for n ≥ 1 and f 0 ≤ 1) and bounded below by -log M per step.
-- Then f(n)^(1/n) = exp (-(u n / n)) tends to L = exp (-lim), so L > 0, and
-- lim ≤ u n / n gives f n ≤ L ^ n.

open Filter in
theorem OMA.solution : OMA.R_arxiv_2301_09804_R2.H1 := by
  intro f M hf1 hmul hM L
  have hpos : ∀ n, 1 ≤ n → (0 : ℝ) < f n := fun n hn => Nat.cast_pos.2 <|
    Nat.le_induction hf1 (fun k _ ih => (Nat.mul_pos ih hf1).trans_le (hmul k 1)) n hn
  have h0 : Real.log (f 0) = 0 := by
    have : f 0 ≤ 1 := by simpa using hM 0
    interval_cases h : f 0 <;> simp
  have hsub : Subadditive fun n => -Real.log (f n) := by
    intro m n
    rcases m.eq_zero_or_pos with rfl | hm
    · simp [h0]
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [h0]
    dsimp only
    rw [← neg_add, neg_le_neg_iff, ← Real.log_mul (hpos m hm).ne' (hpos n hn).ne']
    exact Real.log_le_log (mul_pos (hpos m hm) (hpos n hn)) (mod_cast hmul m n)
  have hbdd : BddBelow (Set.range fun n : ℕ => -Real.log (f n) / n) := by
    refine (isBoundedUnder_of_eventually_ge (a := -Real.log M) <|
      (eventually_gt_atTop 0).mono fun n hn => ?_).bddBelow_range
    rw [neg_div, neg_le_neg_iff, div_le_iff₀' (Nat.cast_pos.2 hn), ← Real.log_pow]
    exact Real.log_le_log (hpos n hn) (mod_cast hM n)
  rw [show L = Real.exp (-hsub.lim) from Tendsto.limUnder_eq ?_]
  · refine ⟨Real.exp_pos _, fun n => ?_⟩
    rcases n.eq_zero_or_pos with rfl | hn
    · simpa using hM 0
    have := (le_div_iff₀' (Nat.cast_pos.2 hn)).1 (hsub.lim_le_div hbdd hn.ne')
    rw [← Real.exp_nat_mul]
    exact Real.le_exp_of_log_le (by linarith)
  refine (hsub.tendsto_lim hbdd).neg.rexp.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Real.rpow_def_of_pos (hpos n hn)]
  congr 1
  ring
