import OMAStatements.S_oeis_a174501

namespace OMA.S_oeis_a174501

open Filter Topology Finset

/-- `q = 3 - sqrt 8`. -/
noncomputable def q : ℝ := 3 - Real.sqrt 8

lemma s8 : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)

lemma q_pos : 0 < q := by unfold q; nlinarith [s8]

lemma q_lt : q < 1 / 5 := by unfold q; nlinarith [s8, Real.sqrt_nonneg 8]

lemma q_sq : q ^ 2 = 6 * q - 1 := by unfold q; nlinarith [s8]

lemma qp (k : ℕ) : 0 < q ^ k := pow_pos q_pos k

lemma qlt {k : ℕ} (hk : k ≠ 0) : q ^ k < 1 / 5 :=
  (pow_le_of_le_one q_pos.le (by linarith [q_lt]) hk).trans_lt q_lt

lemma qanti {j k : ℕ} (h : j ≤ k) : q ^ k ≤ q ^ j :=
  pow_le_pow_of_le_one q_pos.le (by linarith [q_lt]) h

lemma q1 {k : ℕ} (hk : k ≠ 0) : 0 < 1 - q ^ k := by linarith [qlt hk]

lemma A_formula (n : ℕ) : (A003499 n : ℝ) = q ^ n + (q ^ n)⁻¹ := by
  rw [← inv_pow, inv_eq_of_mul_eq_one_right (show q * (6 - q) = 1 by linear_combination -q_sq)]
  induction n using Nat.twoStepInduction with
  | zero => norm_num [A003499]
  | one => norm_num [A003499]
  | more n l r => rw [A003499]; push_cast [l, r]; linear_combination -(q ^ n + (6 - q) ^ n) * q_sq

-- H n m is the basic hypergeometric series H(a, z) at a = q ^ n, z = q ^ m.
noncomputable def c (n : ℕ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => c n j * q ^ (2 * j) * (1 - q ^ (n + 2 * j + 1)) / (1 - q ^ (2 * j + 2))

noncomputable def H (n m : ℕ) : ℝ := ∑' j : ℕ, c n j * q ^ (m * j)

lemma c_bd (n j : ℕ) : 0 ≤ c n j ∧ c n j ≤ 2 ^ j := by
  induction j with
  | zero => norm_num [c]
  | succ j ih =>
    have h1 := qlt (show 2 * j + 2 ≠ 0 by omega)
    have h2 := q1 (show n + 2 * j + 1 ≠ 0 by omega)
    have h3 : q ^ (2 * j) * (1 - q ^ (n + 2 * j + 1)) ≤ 1 :=
      mul_le_one₀ (pow_le_one₀ q_pos.le (by linarith [q_lt])) h2.le (by linarith [qp (n + 2 * j + 1)])
    rw [c, pow_succ (2 : ℝ), mul_assoc]
    refine ⟨div_nonneg (mul_nonneg ih.1 (mul_nonneg (qp _).le h2.le)) (by linarith),
      (div_le_iff₀ (by linarith)).2 ((mul_le_mul_of_nonneg_left h3 ih.1).trans ?_)⟩
    nlinarith [mul_pos (pow_pos (two_pos (α := ℝ)) j) (sub_pos.2 h1), ih.2]

lemma sm (n : ℕ) {m : ℕ} (hm : m ≠ 0) : Summable (fun j => c n j * q ^ (m * j)) := by
  refine summable_geometric_two.of_nonneg_of_le (fun j => mul_nonneg (c_bd n j).1 (qp _).le) fun j => ?_
  rw [pow_mul, show (1 : ℝ) / 2 = 2 * (1 / 4) by norm_num, mul_pow]
  exact mul_le_mul (c_bd n j).2 (pow_le_pow_left₀ (qp _).le (by linarith [qlt hm]) j)
    (pow_nonneg (qp _).le _) (by positivity)

lemma H1 (n : ℕ) {m : ℕ} (hm : m ≠ 0) : 1 ≤ H n m := by
  simpa [H, c] using (sm n hm).le_tsum 0 fun j _ => mul_nonneg (c_bd n j).1 (qp _).le

lemma Hp (n : ℕ) {m : ℕ} (hm : m ≠ 0) : 0 < H n m := one_pos.trans_le (H1 n hm)

lemma H_anti (n : ℕ) {m k : ℕ} (hm : m ≠ 0) (h : m ≤ k) : H n k ≤ H n m :=
  (sm n (by omega)).tsum_le_tsum (fun j =>
    mul_le_mul_of_nonneg_left (qanti (Nat.mul_le_mul_right j h)) (c_bd n j).1) (sm n hm)

lemma cX (n j : ℕ) : c n j * (1 - q ^ (n + 2 * j + 1)) = (1 - q ^ (n + 1)) * c (n + 2) j := by
  induction j with
  | zero => simp [c]
  | succ j ih =>
    simp only [c]
    linear_combination q ^ (2 * j) * (1 - q ^ (n + 2 * j + 3)) / (1 - q ^ (2 * j + 2)) * ih

-- Two contiguous relations.
lemma HR1 (n : ℕ) {m : ℕ} (hm : m ≠ 0) :
    H n m = H (n + 2) m - q ^ (n + m + 1) * H (n + 2) (m + 2) := by
  have hm2 : m + 2 ≠ 0 := by omega
  have e (j : ℕ) : c n (j + 1) * q ^ (m * (j + 1)) = c (n + 2) (j + 1) * q ^ (m * (j + 1)) -
      q ^ (n + m + 1) * (c (n + 2) j * q ^ ((m + 2) * j)) := by
    have := (q1 (show 2 * j + 2 ≠ 0 by omega)).ne'
    simp only [c]
    rw [mul_right_comm (c n j), cX]
    field_simp
    ring
  unfold H
  rw [(sm n hm).tsum_eq_zero_add, (sm (n + 2) hm).tsum_eq_zero_add]
  simp_rw [e]
  rw [((summable_nat_add_iff 1).2 (sm (n + 2) hm)).tsum_sub ((sm (n + 2) hm2).mul_left _), tsum_mul_left]
  simp [c]; ring

lemma HR2 (n : ℕ) {m : ℕ} (hm : m ≠ 0) :
    H n m - q ^ (n + 1) * H n (m + 2) = (1 - q ^ (n + 1)) * H (n + 2) m := by
  unfold H
  rw [← tsum_mul_left, ← tsum_mul_left,
    ← (sm n hm).tsum_sub ((sm n (show m + 2 ≠ 0 by omega)).mul_left _)]
  exact tsum_congr fun j => by linear_combination q ^ (m * j) * cX n j

lemma K (n : ℕ) : H n 2 = (1 - q ^ (n + 2 + 1)) * H (n + 2 + 2) 2 :=
  (HR1 n two_ne_zero).trans (HR2 _ two_ne_zero)

-- R (4N) tends to 1 and obeys a first order recurrence, which gives the product for exp L.
noncomputable def R (n : ℕ) : ℝ := (1 - q ^ (n + 1)) * H (n + 2) 2 / H n 2

lemma R_eq (n : ℕ) : R n = 1 - q ^ (n + 1) * (H n (2 + 2) / H n 2) := by
  rw [R, ← HR2 n two_ne_zero, sub_div, div_self (Hp n two_ne_zero).ne', mul_div_assoc]

lemma R_step (n : ℕ) : R n * (1 - q ^ (n + 2 + 1)) = R (n + 2 + 2) * (1 - q ^ (n + 1)) := by
  have := (q1 (show n + 2 + 1 ≠ 0 by omega)).ne'
  have := (Hp (n + 2 + 2) two_ne_zero).ne'
  unfold R
  rw [K n, K (n + 2)]
  field_simp

lemma sm2 {r : ℕ} (hr : r ≠ 0) :
    Summable (fun p : ℕ × ℕ => (q ^ (4 * p.2 + r)) ^ (p.1 + 1) / ((p.1 : ℝ) + 1)) := by
  have hg := summable_geometric_of_lt_one q_pos.le (show q < 1 by linarith [q_lt])
  refine (hg.mul_of_nonneg hg (fun n => (qp n).le) fun n => (qp n).le).of_nonneg_of_le
    (fun p => div_nonneg (pow_nonneg (qp _).le _) (by positivity)) fun p => ?_
  rw [← pow_mul, ← pow_add]
  exact (div_le_self (qp _).le (by simp)).trans (qanti (by nlinarith [Nat.pos_of_ne_zero hr]))

lemma fiber_n (n : ℕ) : HasSum (fun m => (q ^ (4 * m + 1)) ^ (n + 1) / ((n : ℝ) + 1) -
    (q ^ (4 * m + 3)) ^ (n + 1) / ((n : ℝ) + 1)) (1 / (((n : ℝ) + 1) * (A003499 (n + 1) : ℝ))) := by
  have h : (q ^ (n + 1)) ^ 4 < 1 :=
    pow_lt_one₀ (qp _).le (by linarith [qlt (show n + 1 ≠ 0 by omega)]) four_ne_zero
  convert (hasSum_geometric_of_lt_one (pow_nonneg (qp (n + 1)).le 4) h).mul_left
    ((q ^ (n + 1) - (q ^ (n + 1)) ^ 3) / ((n : ℝ) + 1)) using 1
  · rfl
  · ext m; ring
  · have := (sub_pos.2 h).ne'
    have := (qp (n + 1)).ne'
    rw [A_formula]
    field_simp
    ring

lemma fiber_m (m : ℕ) : HasSum (fun n : ℕ => (q ^ (4 * m + 1)) ^ (n + 1) / ((n : ℝ) + 1) -
    (q ^ (4 * m + 3)) ^ (n + 1) / ((n : ℝ) + 1))
    (Real.log ((1 - q ^ (4 * m + 3)) / (1 - q ^ (4 * m + 1)))) := by
  have h {k : ℕ} (hk : k ≠ 0) : |q ^ k| < 1 := by
    rw [abs_of_pos (qp k)]; linarith [qlt hk]
  have h1 : 4 * m + 1 ≠ 0 := by omega
  have h3 : 4 * m + 3 ≠ 0 := by omega
  rw [Real.log_div (q1 h3).ne' (q1 h1).ne', ← neg_sub_neg]
  exact (Real.hasSum_pow_div_log_of_abs_lt_one (h h1)).sub (Real.hasSum_pow_div_log_of_abs_lt_one (h h3))

lemma x_eq : x = 1 / R 0 := by
  have h1 (m : ℕ) := q1 (show 4 * m + 1 ≠ 0 by omega)
  have h3 (m : ℕ) := q1 (show 4 * m + 3 ≠ 0 by omega)
  have hR : R 0 ≠ 0 :=
    (div_pos (mul_pos (q1 one_ne_zero) (Hp 2 two_ne_zero)) (Hp 0 two_ne_zero)).ne'
  have hP (N : ℕ) : (∏ m ∈ range N, (1 - q ^ (4 * m + 3)) / (1 - q ^ (4 * m + 1))) * R 0 = R (4 * N) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [prod_range_succ, mul_right_comm, ih, show 4 * (N + 1) = 4 * N + 2 + 2 by ring,
        mul_div_assoc', div_eq_iff (h1 N).ne']
      exact R_step (4 * N)
  have hlim : Tendsto (fun N => R (4 * N)) atTop (𝓝 1) := by
    simp only [R_eq]
    have := (squeeze_zero (fun N => mul_nonneg (qp (4 * N + 1)).le
        (div_nonneg (Hp (4 * N) (show 2 + 2 ≠ 0 by omega)).le (Hp (4 * N) two_ne_zero).le))
      (fun N => (mul_le_of_le_one_right (qp _).le ((div_le_one (Hp _ two_ne_zero)).2
        (H_anti _ two_ne_zero (by omega)))).trans (qanti (show N ≤ 4 * N + 1 by omega)))
      (tendsto_pow_atTop_nhds_zero_of_lt_one q_pos.le (by linarith [q_lt]))).const_sub 1
    rwa [sub_zero] at this
  have hF := ((sm2 one_ne_zero).sub (sm2 three_ne_zero)).hasSum
  have hg := ((Equiv.prodComm ℕ ℕ).hasSum_iff.2 hF).prod_fiberwise fiber_m
  rw [← (hF.prod_fiberwise fiber_n).tsum_eq] at hg
  refine tendsto_nhds_unique
    (Real.hasProd_of_hasSum_log (fun m => div_pos (h3 m) (h1 m)) hg).tendsto_prod_nat
    ((hlim.div_const (R 0)).congr fun N => ?_)
  rw [← hP, mul_div_cancel_right₀ _ hR]

-- Tails of the negative continued fraction A(1) - 1/(A(2) - 1/(A(3) - ...)).
noncomputable def u (n : ℕ) : ℝ := H 0 (2 * n + 2) / (q ^ (n + 1) * H 0 (2 * n + 2 + 2))

lemma u_gt (n : ℕ) : 2 < u n := by
  have h1 := Hp 0 (show 2 * n + 2 + 2 ≠ 0 by omega)
  have h2 := H_anti 0 (m := 2 * n + 2) (k := 2 * n + 2 + 2) (by omega) (by omega)
  have h3 := qlt (show n + 1 ≠ 0 by omega)
  rw [u, lt_div_iff₀ (mul_pos (qp _) h1)]
  nlinarith [mul_pos (sub_pos.2 h3) h1]

lemma HR3 {m : ℕ} (hm : m ≠ 0) :
    H 0 m = (1 + q ^ m) * H 0 (m + 2) - q ^ (m + 1) * H 0 (m + 2 + 2) := by
  refine mul_left_cancel₀ q_pos.ne' ?_
  linear_combination (q - 1) * HR1 0 hm + HR2 0 hm - q ^ (m + 1) * HR2 0 (show m + 2 ≠ 0 by omega)

lemma u_rec (n : ℕ) : u n = (A003499 (n + 1) : ℝ) - 1 / u (n + 1) := by
  have e : u (n + 1) = H 0 (2 * n + 2 + 2) / (q ^ (n + 2) * H 0 (2 * n + 2 + 2 + 2)) := rfl
  have := (Hp 0 (show 2 * n + 2 + 2 ≠ 0 by omega)).ne'
  have := (Hp 0 (show 2 * n + 2 + 2 + 2 ≠ 0 by omega)).ne'
  have := q_pos.ne'
  rw [e, u, A_formula, HR3 (show 2 * n + 2 ≠ 0 by omega), one_div_div]
  field_simp
  ring

noncomputable def v (n : ℕ) := u n / (u n - 1)

lemma x_dec : x = v 0 := by
  have := u_gt 0
  have e : R 0 = 1 - (u 0)⁻¹ := by rw [R_eq, u, inv_div]; ring_nf
  have : u 0 - 1 ≠ 0 := by linarith
  have : u 0 ≠ 0 := by linarith
  rw [x_eq, e, v]; field_simp

lemma shift {v w : ℝ} {b : ℤ} (hw : 1 < w) (hv : v = b + 1 / w) :
    oeisTerm v 1 = some (b : ℝ) ∧ ∀ n, oeisTerm v (n + 2) = oeisTerm w (n + 1) := by
  have pw : 0 < w := by linarith
  have hf : ⌊v⌋ = b := by
    rw [Int.floor_eq_iff, hv]; constructor <;> linarith [(div_lt_one pw).2 hw, one_div_pos.2 pw]
  have he : Int.fract v = w⁻¹ := by rw [Int.fract, hf, hv]; ring
  refine ⟨by rw [← hf, ← GenContFract.of_h_eq_floor]; rfl, ?_⟩
  rintro (_|n)
  · change (GenContFract.of v).partDens.get? 0 = some (GenContFract.of w).h
    have hs := GenContFract.of_s_head (v := v) (by rw [he]; positivity)
    change (GenContFract.of v).s.get? 0 = _ at hs
    rw [GenContFract.partDens, Stream'.Seq.map_get?, hs, he, inv_inv, GenContFract.of_h_eq_floor]; rfl
  change (GenContFract.of v).partDens.get? (n + 1) = (GenContFract.of w).partDens.get? n
  simp only [GenContFract.partDens, Stream'.Seq.map_get?, GenContFract.of_s_succ, he, inv_inv]

lemma pair (k : ℕ) : oeisTerm (v 0) (2 * k + 1) = some 1 ∧
    oeisTerm (v 0) (2 * k + 2) = some ((A003499 (k + 1) : ℝ) - 2) := by
  have steps (n : ℕ) : oeisTerm (v n) 1 = some 1 ∧
      oeisTerm (v n) 2 = some ((A003499 (n + 1) : ℝ) - 2) ∧
      ∀ j, oeisTerm (v n) (j + 3) = oeisTerm (v (n + 1)) (j + 1) := by
    have := u_gt n
    have s := shift (v := v n) (w := u n - 1) (b := 1) (by linarith) (by
      have : u n - 1 ≠ 0 := by linarith
      rw [v]; push_cast; field_simp; ring)
    have := u_gt (n + 1)
    have t := shift (v := u n - 1) (w := v (n + 1)) (b := A003499 (n + 1) - 2)
      ((one_lt_div (by linarith)).2 (by linarith)) (by
        have : u (n + 1) ≠ 0 := by linarith
        rw [u_rec n, v, one_div_div]; push_cast; field_simp; ring)
    exact ⟨by simpa using s.1, by rw [s.2, t.1]; push_cast; rfl, fun j => (s.2 _).trans (t.2 j)⟩
  have h (k j : ℕ) : oeisTerm (v 0) (2 * k + j + 1) = oeisTerm (v k) (j + 1) := by
    induction k generalizing j with
    | zero => simp
    | succ k ih => rw [show 2 * (k + 1) + j + 1 = 2 * k + (j + 2) + 1 by ring, ih, (steps k).2.2]
  exact ⟨(h k 0).trans (steps k).1, (h k 1).trans (steps k).2.1⟩

theorem main_proved : type_of% @OMA.S_oeis_a174501.main := by
  rintro (_|n) h
  · omega
  exact x_dec ▸ pair n

end OMA.S_oeis_a174501

theorem OMA.solution : type_of% @OMA.S_oeis_a174501.main := OMA.S_oeis_a174501.main_proved
