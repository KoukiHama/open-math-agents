import OMAReductions.R_FlintCooksonHills_cookson_hills_series_converges_R4

theorem OMA.solution : OMA.R_FlintCooksonHills_cookson_hills_series_converges_R4.H1 := by
  have hdom : Summable (fun n : ℕ => (2 : ℝ) * (1 / ((n + 1 : ℕ) : ℝ) ^ 2)) := by
    have hp : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
      (Real.summable_one_div_nat_pow (p := 2)).2 (by norm_num)
    exact (hp.comp_injective (fun _ _ h => Nat.succ.inj h)).mul_left 2
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hdom
  · split_ifs
    · positivity
    · exact le_rfl
  · split_ifs with hc
    · have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hmul : ((n + 1 : ℕ) : ℝ) ^ 2 / 2 ≤
          ((n + 1 : ℕ) : ℝ) ^ 3 * Real.cos ((n + 1 : ℕ) : ℝ) ^ 2 := by
        have h1 : ((n + 1 : ℕ) : ℝ) ^ 3 * ((1 : ℝ) / (2 * ((n + 1 : ℕ) : ℝ))) ≤
            ((n + 1 : ℕ) : ℝ) ^ 3 * Real.cos ((n + 1 : ℕ) : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hc (by positivity)
        have h2 : ((n + 1 : ℕ) : ℝ) ^ 3 * ((1 : ℝ) / (2 * ((n + 1 : ℕ) : ℝ))) =
            ((n + 1 : ℕ) : ℝ) ^ 2 / 2 := by
          field_simp
        linarith
      have hdiv : 1 / (((n + 1 : ℕ) : ℝ) ^ 3 * Real.cos ((n + 1 : ℕ) : ℝ) ^ 2) ≤
          1 / (((n + 1 : ℕ) : ℝ) ^ 2 / 2) :=
        one_div_le_one_div_of_le (by positivity) hmul
      have hrhs : 1 / (((n + 1 : ℕ) : ℝ) ^ 2 / 2) = 2 * (1 / ((n + 1 : ℕ) : ℝ) ^ 2) := by
        field_simp
      linarith
    · positivity
