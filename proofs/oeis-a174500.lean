import OMAStatements.S_oeis_a174500

namespace OMA.S_oeis_a174500

open Filter Topology Finset

/-- `q = 2 - sqrt 3`. -/
noncomputable def q : ℝ := 2 - Real.sqrt 3

lemma q_sq : q ^ 2 = 4 * q - 1 := by
  unfold q; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

lemma q_pos : 0 < q := by nlinarith [q_sq]

lemma q_lt : q < 1 / 3 := by nlinarith [q_sq, show q ≤ 2 from sub_le_self _ (Real.sqrt_nonneg _)]

lemma q_le : q ≤ 1 := by linarith [q_lt]

lemma qpow (k : ℕ) : 0 < q ^ k := pow_pos q_pos k

lemma pq (k : ℕ) : 0 < 1 - q ^ (k + 1) :=
  sub_pos.2 (pow_lt_one₀ q_pos.le (by linarith [q_lt]) k.succ_ne_zero)

lemma A_formula (n : ℕ) : (A003500 n : ℝ) = q ^ n + (q ^ n)⁻¹ := by
  rw [← inv_pow, inv_eq_of_mul_eq_one_right (show q * (4 - q) = 1 by linear_combination -q_sq)]
  induction n using Nat.twoStepInduction with
  | zero => norm_num [A003500]
  | one => simp [A003500]
  | more n l r =>
    rw [A003500]; push_cast
    linear_combination 4 * r - l - (q ^ n + (4 - q) ^ n) * q_sq

noncomputable def c (i : ℕ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => c i j * q ^ (2 * j) * (1 - q ^ (i + 2 * j + 1)) / (1 - q ^ (2 * j + 2))

/-- `H i m` is the series at `a = q ^ i`, `z = q ^ (m + 2)`. -/
noncomputable def H (i m : ℕ) : ℝ := ∑' j : ℕ, c i j * q ^ ((m + 2) * j)

lemma c_nonneg (i j : ℕ) : 0 ≤ c i j := by
  induction j with
  | zero => simp [c]
  | succ j ih => exact div_nonneg (mul_nonneg (mul_nonneg ih (qpow _).le) (pq _).le) (pq _).le

lemma c_le (i j : ℕ) : c i j ≤ 2 ^ j := by
  induction j with
  | zero => simp [c]
  | succ j ih =>
    have h := c_nonneg i j
    have : q ^ (2 * j + 2) ≤ 1 / 2 :=
      (pow_le_of_le_one q_pos.le q_le (by omega)).trans (by linarith [q_lt])
    have : c i j * q ^ (2 * j) * (1 - q ^ (i + 2 * j + 1)) ≤ c i j :=
      (mul_le_of_le_one_right (mul_nonneg h (qpow _).le) (sub_le_self _ (qpow _).le)).trans
        (mul_le_of_le_one_right h (pow_le_one₀ q_pos.le q_le))
    rw [c, div_le_iff₀ (pq _), pow_succ (2 : ℝ)]
    nlinarith [pow_pos (two_pos (α := ℝ)) j]

lemma summable_term (i m : ℕ) : Summable (fun j => c i j * q ^ ((m + 2) * j)) :=
  .of_nonneg_of_le (fun j => mul_nonneg (c_nonneg i j) (qpow _).le)
    (fun j => (mul_le_mul (c_le i j) (pow_le_pow_of_le_one q_pos.le q_le
      (Nat.le_mul_of_pos_left j (by omega : 0 < m + 2))) (qpow _).le (by positivity)).trans_eq
        (mul_pow _ _ _).symm)
    (summable_geometric_of_lt_one (by linarith [q_pos]) (show 2 * q < 1 by linarith [q_lt]))

lemma one_le_H (i m : ℕ) : 1 ≤ H i m := by
  simpa [H, c] using (summable_term i m).le_tsum 0 fun j _ => mul_nonneg (c_nonneg i j) (qpow _).le

lemma H_mono (i m : ℕ) : H i (m + 2) ≤ H i m :=
  (summable_term i _).tsum_le_tsum (fun j => mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one q_pos.le q_le (Nat.mul_le_mul_right j (by omega))) (c_nonneg i j))
    (summable_term i m)

lemma cX (i j : ℕ) : c i j * (1 - q ^ (i + 2 * j + 1)) = (1 - q ^ (i + 1)) * c (i + 2) j := by
  induction j with
  | zero => simp [c]
  | succ j ih =>
    simp only [c]
    linear_combination q ^ (2 * j) * (1 - q ^ (i + 2 * j + 3)) / (1 - q ^ (2 * j + 2)) * ih

lemma cR1 (i j : ℕ) : c i (j + 1) = c (i + 2) (j + 1) - q ^ (i + 2 * j + 1) * c (i + 2) j := by
  have : 1 - q ^ (2 * j + 2) ≠ 0 := (pq (2 * j + 1)).ne'
  simp only [c]
  rw [mul_right_comm (c i j), cX]
  field_simp
  ring

lemma HR1 (i m : ℕ) : H i m = H (i + 2) m - q ^ (i + m + 3) * H (i + 2) (m + 2) := by
  have S := summable_term (i + 2) m
  rw [H, H, H, (summable_term i m).tsum_eq_zero_add, S.tsum_eq_zero_add, add_sub_assoc,
    ← tsum_mul_left, ← ((summable_nat_add_iff 1).2 S).tsum_sub
      ((summable_term (i + 2) (m + 2)).mul_left _)]
  exact congr_arg₂ _ rfl (tsum_congr fun j => by rw [cR1]; ring)

lemma HR2 (i m : ℕ) : H i m - q ^ (i + 1) * H i (m + 2) = (1 - q ^ (i + 1)) * H (i + 2) m := by
  rw [H, H, H, ← tsum_mul_left, ← tsum_mul_left,
    ← (summable_term i m).tsum_sub ((summable_term i (m + 2)).mul_left _)]
  exact tsum_congr fun j => by linear_combination q ^ ((m + 2) * j) * cX i j

lemma HR3 (m : ℕ) : H 0 m = (1 + q ^ (m + 2)) * H 0 (m + 2) - q ^ (m + 3) * H 0 (m + 4) := by
  apply mul_left_cancel₀ q_pos.ne'
  linear_combination (q - 1) * HR1 0 m + HR2 0 m - q ^ (m + 3) * HR2 0 (m + 2)

lemma K_step (i : ℕ) : H i 0 = (1 - q ^ (i + 3)) * H (i + 4) 0 :=
  (HR1 i 0).trans (HR2 (i + 2) 0)

noncomputable def M (i : ℕ) : ℝ := H i 0 - q ^ (i + 1) * H i 2

lemma M_step (i : ℕ) : M i = (1 - q ^ (i + 1)) * M (i + 4) :=
  (HR2 i 0).trans (congr_arg _ (HR1 (i + 2) 0))

lemma M_pos (i : ℕ) : 0 < M i :=
  (mul_pos (pq i) (one_pos.trans_le (one_le_H _ _))).trans_eq (HR2 i 0).symm

lemma prod_step (f : ℕ → ℝ) (j : ℕ) (h : ∀ i, f i = (1 - q ^ (i + j)) * f (i + 4)) (N : ℕ) :
    f 0 = (∏ m ∈ range N, (1 - q ^ (4 * m + j))) * f (4 * N) := by
  induction N with
  | zero => simp
  | succ N ih => rw [ih, h (4 * N), prod_range_succ, mul_assoc, mul_add_one]

/-- The double series. -/
noncomputable def F (p : ℕ × ℕ) : ℝ :=
  (-1) ^ p.2 * ((q ^ (2 * p.2 + 1)) ^ (p.1 + 1) / ((p.1 : ℝ) + 1))

lemma summable_F : Summable F := by
  have hg := summable_geometric_of_lt_one q_pos.le (show q < 1 by linarith [q_lt])
  refine (hg.mul_of_nonneg hg (fun n => (qpow n).le) fun n => (qpow n).le).of_norm_bounded
    fun p => ?_
  have := q_pos
  rw [F, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Real.norm_of_nonneg (by positivity), ← pow_mul, ← pow_add]
  exact (div_le_self (qpow _).le (by simp)).trans
    (pow_le_pow_of_le_one q_pos.le q_le (by nlinarith))

lemma fiber_n (n : ℕ) :
    HasSum (fun k => F (n, k)) (1 / (((n : ℝ) + 1) * (A003500 (n + 1) : ℝ))) := by
  have h := qpow (n + 1)
  have : (q ^ (n + 1)) ^ 2 < 1 := pow_lt_one₀ h.le (by linarith [pq n]) two_ne_zero
  rw [show 1 / (((n : ℝ) + 1) * (A003500 (n + 1) : ℝ)) =
      q ^ (n + 1) / (n + 1) * (1 - -(q ^ (n + 1)) ^ 2)⁻¹ by
    rw [A_formula, sub_neg_eq_add]; field_simp; ring]
  exact ((hasSum_geometric_of_abs_lt_one (r := -(q ^ (n + 1)) ^ 2)
    (by rwa [abs_neg, abs_sq])).mul_left _).congr_fun fun k => by
      rw [F, neg_pow (_ ^ 2)]; ring

noncomputable def g (k : ℕ) : ℝ := (-1) ^ k * (-Real.log (1 - q ^ (2 * k + 1)))

lemma fiber_k (k : ℕ) : HasSum (fun n => F (n, k)) (g k) :=
  (Real.hasSum_pow_div_log_of_abs_lt_one
    (by rw [abs_of_pos (qpow _)]; linarith [pq (2 * k)])).mul_left _

lemma exp_partial (N : ℕ) : Real.exp (∑ k ∈ range (2 * N), g k) =
    (∏ m ∈ range N, (1 - q ^ (4 * m + 3))) / (∏ m ∈ range N, (1 - q ^ (4 * m + 1))) := by
  rw [← prod_div_distrib]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [mul_add_one, sum_range_succ, sum_range_succ, Real.exp_add, Real.exp_add, ih,
      prod_range_succ]
    rw [g, g, (even_two_mul N).neg_one_pow, (odd_two_mul_add_one N).neg_one_pow, one_mul,
      neg_one_mul, neg_neg, Real.exp_neg, Real.exp_log (pq _), Real.exp_log (pq _)]
    ring

noncomputable def u (n : ℕ) : ℝ := H 0 (2 * n) / (q ^ (n + 1) * H 0 (2 * n + 2))

noncomputable def v (n : ℕ) : ℝ := 1 + 1 / (u n - 1)

lemma u_gt (n : ℕ) : 2 < u n := by
  have := one_le_H 0 (2 * n + 2)
  have := H_mono 0 (2 * n)
  have : q ^ (n + 1) ≤ q := pow_le_of_le_one q_pos.le q_le n.succ_ne_zero
  have := qpow (n + 1)
  rw [u, lt_div_iff₀ (by positivity)]
  nlinarith [q_lt]

lemma x_eq : x = v 0 := by
  have F0 := summable_F.hasSum
  have hk := ((Equiv.prodComm ℕ ℕ).hasSum_iff.2 F0).prod_fiberwise fiber_k
  rw [← (F0.prod_fiberwise fiber_n).tsum_eq] at hk
  have h1 := (hk.tendsto_sum_nat.comp (tendsto_id.const_mul_atTop' two_pos)).rexp.congr exp_partial
  refine (tendsto_nhds_unique (b := H 0 0 / M 0) h1 ?_).trans ?_
  · have h : Tendsto (fun N => M (4 * N) / H (4 * N) 0) atTop (𝓝 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun N => 1 - q ^ N) ?_
        tendsto_const_nhds (fun N => ?_) (fun N => ?_)
      · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one q_pos.le
          (show q < 1 by linarith [q_lt])).const_sub 1
      all_goals
        have := one_le_H (4 * N) 0
        have := mul_le_mul (pow_le_pow_of_le_one q_pos.le q_le (show N ≤ 4 * N + 1 by omega))
          (H_mono (4 * N) 0) (one_pos.le.trans (one_le_H _ _)) (qpow _).le
        dsimp only [M]
      · rw [le_div_iff₀ (by positivity)]; linarith
      · rw [div_le_one (by positivity)]; nlinarith [qpow (4 * N + 1), one_le_H (4 * N) 2]
    have h2 := h.const_mul (H 0 0 / M 0)
    rw [mul_one] at h2
    refine h2.congr fun N => ?_
    have a := prod_step (H · 0) 3 K_step N
    have b := prod_step M 1 M_step N
    have := (M_pos (4 * N)).ne'
    have := (one_pos.trans_le (one_le_H (4 * N) 0)).ne'
    have := left_ne_zero_of_mul (b.symm.trans_ne (M_pos 0).ne')
    rw [a, b]; field_simp
  · have h := u_gt 0
    have := one_le_H 0 2
    have := q_pos
    have e : H 0 0 = u 0 * (q * H 0 2) := by rw [u]; field_simp; ring
    have : u 0 - 1 ≠ 0 := by linarith
    rw [v, M, e, zero_add, pow_one, ← sub_one_mul,
      mul_div_mul_right _ _ (mul_pos q_pos (one_pos.trans_le (one_le_H 0 2))).ne']
    field_simp
    ring

lemma u_rec (n : ℕ) : u n = (A003500 (n + 1) : ℝ) - 1 / u (n + 1) := by
  have := one_le_H 0 (2 * n + 2)
  have := one_le_H 0 (2 * n + 4)
  have := q_pos
  simp only [u, mul_add_one, add_assoc, Nat.reduceAdd]
  rw [A_formula, HR3 (2 * n)]
  field_simp
  ring

lemma shift {w : ℝ} (hw : 1 < w) (b : ℤ) :
    oeisTerm (b + 1 / w) 1 = some (b : ℝ) ∧ ∀ n, oeisTerm (b + 1 / w) (n + 2) = oeisTerm w (n + 1) := by
  have h : Int.fract (b + 1 / w) = w⁻¹ := by
    rw [Int.fract_intCast_add, one_div, Int.fract_eq_self]
    exact ⟨inv_nonneg.2 (by linarith), inv_lt_one_of_one_lt₀ hw⟩
  have f : (⌊(b : ℝ) + 1 / w⌋ : ℝ) = b := by
    rw [← Int.self_sub_fract, h, one_div, add_sub_cancel_right]
  refine ⟨congr_arg some (GenContFract.of_h_eq_floor.trans f), ?_⟩
  rintro (_|n)
  · have := GenContFract.of_s_head (v := b + 1 / w) (h ▸ inv_ne_zero (by positivity))
    rw [h, inv_inv] at this
    exact congr_arg (Option.map GenContFract.Pair.b) this
  · have := GenContFract.of_s_succ (v := b + 1 / w) n
    rw [h, inv_inv] at this
    exact congr_arg (Option.map GenContFract.Pair.b) this

lemma pair (k n : ℕ) : oeisTerm (v n) (2 * k + 1) = some 1 ∧
    oeisTerm (v n) (2 * k + 2) = some ((A003500 (k + n + 1) : ℝ) - 2) := by
  have steps (n : ℕ) : oeisTerm (v n) 1 = some 1 ∧
      oeisTerm (v n) 2 = some ((A003500 (n + 1) : ℝ) - 2) ∧
      ∀ j, oeisTerm (v n) (j + 3) = oeisTerm (v (n + 1)) (j + 1) := by
    have h1 := u_gt n
    have h2 := u_gt (n + 1)
    have s := shift (show 1 < u n - 1 by linarith) 1
    have hv : 1 < v (n + 1) := lt_add_of_pos_right _ (one_div_pos.2 (by linarith))
    have t := shift hv (A003500 (n + 1) - 2)
    have e : (A003500 (n + 1) : ℝ) - 2 + 1 / v (n + 1) = u n - 1 := by
      have p : u (n + 1) - 1 ≠ 0 := by linarith
      have r : u (n + 1) ≠ 0 := by linarith
      rw [u_rec n, v, one_add_div p, sub_add_cancel, one_div_div, sub_div, div_self r]; ring
    push_cast at s t
    rw [e] at t
    exact ⟨s.1, (s.2 0).trans t.1, fun j => (s.2 _).trans (t.2 _)⟩
  induction k generalizing n with
  | zero => rw [zero_add]; exact ⟨(steps n).1, (steps n).2.1⟩
  | succ k ih =>
    rw [add_right_comm k, mul_add_one, (steps n).2.2, (steps n).2.2]
    exact ih (n + 1)

theorem main_proved : type_of% @OMA.S_oeis_a174500.main := by
  rintro (_|n) h
  · omega
  rw [x_eq]
  exact pair n 0

end OMA.S_oeis_a174500

theorem OMA.solution : type_of% @OMA.S_oeis_a174500.main := OMA.S_oeis_a174500.main_proved
