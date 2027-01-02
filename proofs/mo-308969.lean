import OMAStatements.S_mo_308969

-- Problem: mo-308969 (statement written in this run, statements/mo-308969.lean)
-- Credit: @julianibarz

section

open Finset Filter Topology OMA.S_mo_308969

private lemma log_choose_upper (m t : ℕ) :
    Real.log (m.choose t : ℝ) ≤ (m : ℝ) * Real.log 2 := by
  rcases (m.choose t).eq_zero_or_pos with h | h
  · rw [h, Nat.cast_zero, Real.log_zero]
    positivity
  · rw [← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast Nat.choose_le_two_pow m t)

-- Compare with the middle coefficient of the row of length twice the smaller index.
private lemma log_choose_lower (m t l : ℕ) (ht : t ≤ m) (hl : m + 1 ≤ 2 ^ l) :
    ((m : ℝ) - |(m : ℝ) - 2 * (t : ℝ)| - (l : ℝ)) * Real.log 2 ≤
      Real.log (m.choose t : ℝ) := by
  wlog h : 2 * t ≤ m generalizing t
  · convert this (m - t) (by omega) (by omega) using 1
    · rw [Nat.cast_sub ht, ← abs_neg]
      ring_nf
    · rw [Nat.choose_symm ht]
  have hprod : (4 : ℝ) ^ t ≤ 2 ^ l * m.choose t := by
    exact_mod_cast (Nat.four_pow_le_two_mul_add_one_mul_central_binom t).trans
      (Nat.mul_le_mul (by omega : 2 * t + 1 ≤ 2 ^ l) (Nat.choose_le_choose t h))
  have hlog := Real.log_le_log (by positivity) hprod
  rw [Real.log_mul (by positivity) (by exact_mod_cast (Nat.choose_pos ht).ne'), Real.log_pow,
    Real.log_pow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at hlog
  rw [abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast h))]
  push_cast at hlog
  linarith

-- The mean absolute deviation of a binomial variable, controlled by Bernstein approximation.
private noncomputable def meanDev (n : ℕ) : ℝ :=
  (∑ i ∈ range (n + 1), (n.choose i : ℝ) * |2 * (i : ℝ) / n - 1|) / 2 ^ n

private lemma meanDev_nonneg (n : ℕ) : 0 ≤ meanDev n := by
  unfold meanDev
  positivity

private lemma meanDev_tendsto : Tendsto meanDev atTop (𝓝 0) := by
  have h := ((continuous_eval_const (⟨1 / 2, by norm_num⟩ : unitInterval)).tendsto _).comp
    (bernsteinApproximation_uniform ⟨fun x : unitInterval => |2 * (x : ℝ) - 1|, by fun_prop⟩)
  norm_num [Function.comp_def, bernsteinApproximation.apply, bernstein_apply, bernstein.z] at h
  refine h.congr fun n => ?_
  rw [meanDev, sum_range, sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_assoc (n.choose i : ℝ), pow_mul_pow_sub _ i.is_le, div_pow, one_pow]
  ring_nf

private lemma shift_variation (n N s : ℕ) :
    ∑ i ∈ range N, |(shiftedChoose n i s : ℝ) - shiftedChoose n i (s + 1)|
      ≤ 2 ^ (n + 1) * meanDev (n + 1) := by
  induction s generalizing N with
  | zero =>
    have h (i : ℕ) : |(shiftedChoose n i 0 : ℝ) - shiftedChoose n i 1| =
        (n + 1).choose i * |2 * (i : ℝ) / (n + 1 : ℕ) - 1| := by
      have h₁ : (shiftedChoose n i 1 : ℝ) * (n + 1) = (n + 1).choose i * i := by
        cases i with
        | zero => simp [shiftedChoose]
        | succ i =>
          simp only [shiftedChoose, if_pos (Nat.le_add_left 1 i), Nat.add_sub_cancel]
          exact_mod_cast (mul_comm _ _).trans (Nat.add_one_mul_choose_eq n i)
      have h₂ : ((n + 1).choose i : ℝ) = shiftedChoose n i 0 + shiftedChoose n i 1 := by
        cases i <;> simp [shiftedChoose, Nat.choose_succ_succ', add_comm]
      rw [abs_sub_comm, ← Nat.abs_cast ((n + 1).choose i), ← abs_mul]
      congr 1
      push_cast
      field_simp
      linear_combination 2 * h₁ + (n + 1 : ℝ) * h₂
    simp only [h, meanDev]
    rw [mul_div_cancel₀ _ (by positivity)]
    calc
      _ ≤ ∑ i ∈ range (n + 2 + N), ((n + 1).choose i : ℝ) * |2 * (i : ℝ) / (n + 1 : ℕ) - 1| :=
        sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ => by positivity
      _ = _ := eventually_constant_sum
        (fun i hi => by simp [Nat.choose_eq_zero_of_lt (show n + 1 < i by omega)]) (by omega)
  | succ s ih =>
    refine le_trans (sum_le_sum_of_subset_of_nonneg (range_mono N.le_succ)
      fun _ _ _ => abs_nonneg _) ?_
    rw [sum_range_succ']
    simpa [shiftedChoose] using ih N

private lemma shifted_choose_le (n k i : ℕ) (hk : k ≤ n) (hi : i ≤ n) :
    shiftedChoose (n - k) i k ≤ n.choose i := by
  unfold shiftedChoose
  split
  · rw [← Nat.choose_symm hi, ← Nat.choose_symm (show i - k ≤ n - k by omega),
      show n - k - (i - k) = n - i by omega]
    exact Nat.choose_le_choose _ (Nat.sub_le _ _)
  · exact Nat.zero_le _

private lemma pascal_shift (n i : ℕ) :
    (n + 1).choose i = n.choose i + shiftedChoose n i 1 := by
  cases i <;> simp [shiftedChoose, Nat.choose_succ_succ', add_comm]

private lemma inner_bound (n k i : ℕ) : innerIndex n k i ≤ (n + 1).choose i := by
  rw [pascal_shift]
  refine Nat.add_le_add (Nat.sub_le _ _) ?_
  unfold shiftedChoose
  split
  exacts [Nat.choose_le_choose _ (Nat.sub_le _ _), le_rfl]

-- Pascal’s identity writes the imbalance as differences of shifted rows.
private lemma imbalance_sum (n k : ℕ) (hk : 0 < k) (hkn : k ≤ n) :
    ∑ i ∈ range (n + 1), |((n + 1).choose i : ℝ) - 2 * innerIndex n k i| ≤
      (meanDev (n + 1) + 2 * k * meanDev (n - k + 1)) * 2 ^ (n + 1) := by
  calc
    _ ≤ ∑ i ∈ range (n + 1), (|(shiftedChoose n i 0 : ℝ) - shiftedChoose n i 1| +
        2 * ∑ s ∈ Ico 1 k,
          |(shiftedChoose (n - k) i s : ℝ) - shiftedChoose (n - k) i (s + 1)|) := by
      refine sum_le_sum fun i hi => ?_
      have h := dist_le_Ico_sum_dist (fun s => (shiftedChoose (n - k) i s : ℝ))
        (show 1 ≤ k by omega)
      simp only [Real.dist_eq] at h
      rw [pascal_shift, innerIndex, Nat.cast_add, Nat.cast_add,
        Nat.cast_sub (shifted_choose_le n k i hkn (mem_range_succ_iff.1 hi)),
        show shiftedChoose n i 0 = n.choose i by simp [shiftedChoose],
        show ∀ a b c d : ℝ, a + b - 2 * (a - c + d) = -(a - b) - 2 * (d - c) by intros; ring]
      refine (abs_sub _ _).trans ?_
      rw [abs_neg, abs_mul, abs_two]
      gcongr
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, sum_comm]
      have := (sum_le_card_nsmul (Ico 1 k) _ _ fun s _ =>
          shift_variation (n - k) (n + 1) s).trans
        (show _ ≤ (k : ℝ) * (2 ^ (n + 1) * meanDev (n - k + 1)) by
          rw [Nat.card_Ico, nsmul_eq_mul]
          have := meanDev_nonneg (n - k + 1)
          gcongr <;> first | omega | norm_num)
      linarith [shift_variation n (n + 1) 0]

private lemma sum_outer_choose (n : ℕ) :
    (∑ i ∈ range (n + 1), ((n + 1).choose i : ℝ)) = 2 ^ (n + 1) - 1 := by
  have h := Nat.sum_range_choose (n + 1)
  rw [sum_range_succ, Nat.choose_self] at h
  rw [eq_sub_iff_add_eq]
  exact_mod_cast h

private lemma log_sum_lower (n k : ℕ) (hk : 0 < k) (hkn : k ≤ n) :
    (((2 : ℝ) ^ (n + 1) - ((n : ℝ) + 2) ^ 2) -
        (meanDev (n + 1) + 2 * k * meanDev (n - k + 1)) * 2 ^ (n + 1)) * Real.log 2 ≤
      logSum n k := by
  refine le_trans ?_ (sum_le_sum fun i _ => log_choose_lower ((n + 1).choose i)
    (innerIndex n k i) (n + 2) (inner_bound n k i)
    ((Nat.choose_le_two_pow _ _).trans_lt (Nat.pow_lt_pow_succ one_lt_two)))
  rw [← sum_mul, sum_sub_distrib, sum_sub_distrib, sum_outer_choose, sum_const,
    card_range, nsmul_eq_mul]
  gcongr ?_ * _
  push_cast
  nlinarith [imbalance_sum n k hk hkn, show 0 ≤ (n : ℝ) by positivity]

private lemma polynomial_error_tendsto :
    Tendsto (fun n : ℕ => ((n : ℝ) + 2) ^ 2 / (2 : ℝ) ^ (n + 1)) atTop (𝓝 0) := by
  have h := ((tendsto_pow_const_div_const_pow_of_one_lt 2 (one_lt_two (α := ℝ))).comp
    (tendsto_add_atTop_nat 2)).const_mul 2
  rw [mul_zero] at h
  refine h.congr fun n => ?_
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_ofNat, pow_succ _ (n + 1)]
  field_simp

theorem OMA.solution : type_of% @OMA.S_mo_308969.main := by
  intro k hk
  have hl := (polynomial_error_tendsto.add
    ((meanDev_tendsto.comp (tendsto_add_atTop_nat 1)).add
      ((meanDev_tendsto.comp ((tendsto_add_atTop_nat 1).comp
        (tendsto_sub_atTop_nat k))).const_mul (2 * (k : ℝ))))).const_sub 1
  simp only [mul_zero, add_zero, sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop k] with n hn
    rw [le_div_iff₀ (by positivity)]
    refine le_of_eq_of_le ?_ (log_sum_lower n k hk hn)
    simp only [Function.comp_apply]
    field_simp
    ring
  · refine Eventually.of_forall fun n => (div_le_one (by positivity)).2 ?_
    refine (sum_le_sum fun i _ => log_choose_upper _ _).trans ?_
    rw [← sum_mul, sum_outer_choose]
    gcongr
    linarith

end
