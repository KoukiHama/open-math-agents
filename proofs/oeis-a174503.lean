import OMAStatements.S_oeis_a174503

namespace OMA.S_oeis_a174503

open Filter Topology Finset

/-- `q = 5 - sqrt 24`. -/
noncomputable def q : ℝ := 5 - Real.sqrt 24

lemma q_sq : q ^ 2 = 10 * q - 1 := by
  unfold q; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 24 by norm_num)]

lemma q_pos : 0 < q := by nlinarith [q_sq, sq_nonneg q]

lemma q_lt : q < 1 / 5 := by
  nlinarith [q_sq, q_pos, show q ≤ 5 from sub_le_self _ (Real.sqrt_nonneg _)]

lemma q1 : q < 1 := by linarith [q_lt]

lemma qp (k : ℕ) : 0 < q ^ k := pow_pos q_pos k

lemma qa {m n : ℕ} (h : m ≤ n) : q ^ n ≤ q ^ m := pow_le_pow_of_le_one q_pos.le q1.le h

lemma lt1 (k : ℕ) : |q ^ (k + 1)| < 1 := by
  rw [abs_of_pos (qp _)]; exact pow_lt_one₀ q_pos.le q1 k.succ_ne_zero

lemma pos1 (k : ℕ) : 0 < 1 - q ^ (k + 1) := sub_pos.2 (lt_of_abs_lt (lt1 k))

lemma geo : Summable (q ^ · : ℕ → ℝ) := summable_geometric_of_lt_one q_pos.le q1

lemma A_formula (n : ℕ) : (A087799 n : ℝ) = q ^ n + (q ^ n)⁻¹ := by
  rw [← inv_pow, inv_eq_of_mul_eq_one_right (show q * (10 - q) = 1 by linear_combination -q_sq)]
  induction n using Nat.twoStepInduction with
  | zero => norm_num [A087799]
  | one => norm_num [A087799]
  | more n l r =>
    rw [A087799]; push_cast [l, r]
    linear_combination -(q ^ n + (10 - q) ^ n) * q_sq

noncomputable def c (a : ℝ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => c a j * q ^ (2 * j + 2) * (1 - a * q ^ (2 * j + 1)) / (1 - q ^ (2 * j + 2))

/-- The series with `a = q ^ m` and `z = q ^ n`. -/
noncomputable def H (m n : ℕ) : ℝ := ∑' j : ℕ, c (q ^ m) j * q ^ (n * j)

lemma c_bd (m j : ℕ) : 0 ≤ c (q ^ m) j ∧ c (q ^ m) j ≤ q ^ j := by
  induction j with
  | zero => simp [c]
  | succ j ih =>
    have h := pos1 (m + 2 * j)
    rw [add_assoc, pow_add] at h
    have hd : 0 < 1 - q ^ (2 * j + 2) := pos1 (2 * j + 1)
    have := ih.1
    have := q_pos
    refine ⟨by rw [c]; positivity, ?_⟩
    rw [c, div_le_iff₀ hd, pow_succ q j, mul_assoc (q ^ j)]
    refine (mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))).trans
      (mul_le_mul ih.2 ?_ (by positivity) (by positivity))
    have : q ^ (2 * j + 2) ≤ q ^ 2 := qa (by omega)
    nlinarith [q_lt, qp (2 * j + 2)]

lemma tm (m n j : ℕ) : 0 ≤ c (q ^ m) j * q ^ (n * j) ∧ c (q ^ m) j * q ^ (n * j) ≤ q ^ j :=
  ⟨mul_nonneg (c_bd m j).1 (qp _).le,
    (mul_le_of_le_one_right (c_bd m j).1 (pow_le_one₀ q_pos.le q1.le)).trans (c_bd m j).2⟩

lemma summ (m n : ℕ) : Summable (fun j => c (q ^ m) j * q ^ (n * j)) :=
  .of_nonneg_of_le (fun j => (tm m n j).1) (fun j => (tm m n j).2) geo

lemma one_le_H (m n : ℕ) : 1 ≤ H m n := by
  simpa [H, c] using (summ m n).le_tsum 0 (fun j _ => (tm m n j).1)

lemma cX (a : ℝ) (j : ℕ) : c a j * (1 - a * q ^ (2 * j + 1)) = (1 - a * q) * c (a * q ^ 2) j := by
  induction j with
  | zero => simp [c]
  | succ j ih =>
    simp only [c]
    linear_combination q ^ (2 * j + 2) * (1 - a * q ^ (2 * j + 3)) / (1 - q ^ (2 * j + 2)) * ih

lemma cR1 (a : ℝ) (j : ℕ) :
    c a (j + 1) = c (a * q ^ 2) (j + 1) - a * q * q ^ (2 * j + 2) * c (a * q ^ 2) j := by
  have hd := (pos1 (2 * j + 1)).ne'
  simp only [c]
  rw [mul_right_comm, cX]
  field_simp
  ring

lemma HR1 (m n : ℕ) : H m n = H (m + 2) n - q ^ (m + n + 3) * H (m + 2) (n + 2) := by
  have S := summ (m + 2) n
  unfold H
  rw [(summ m n).tsum_eq_zero_add, S.tsum_eq_zero_add]
  have e : ∀ j, c (q ^ m) (j + 1) * q ^ (n * (j + 1)) = c (q ^ (m + 2)) (j + 1) * q ^ (n * (j + 1))
      - q ^ (m + n + 3) * (c (q ^ (m + 2)) j * q ^ ((n + 2) * j)) := by
    intro j; rw [pow_add q m 2, cR1]; ring
  simp_rw [e]
  rw [((summable_nat_add_iff 1).2 S).tsum_sub ((summ (m + 2) (n + 2)).mul_left _), tsum_mul_left]
  simp [c]; ring

lemma HR2 (m n : ℕ) : H m n - q ^ (m + 1) * H m (n + 2) = (1 - q ^ (m + 1)) * H (m + 2) n := by
  unfold H
  rw [← tsum_mul_left, ← tsum_mul_left, ← (summ m n).tsum_sub ((summ m (n + 2)).mul_left _)]
  congr 1; ext j
  rw [pow_add q m 2]
  linear_combination q ^ (n * j) * cX (q ^ m) j

lemma HR3 (n : ℕ) : H 0 n = (1 + q ^ (n + 2)) * H 0 (n + 2) - q ^ (n + 3) * H 0 (n + 4) :=
  mul_left_cancel₀ q_pos.ne' (by
    linear_combination (q - 1) * HR1 0 n + HR2 0 n - q ^ (n + 3) * HR2 0 (n + 2))

noncomputable def M (m : ℕ) : ℝ := H m 0 - q ^ (m + 1) * H m 2

lemma K_step (m : ℕ) : H m 0 = (1 - q ^ (m + 3)) * H (m + 4) 0 := (HR1 m 0).trans (HR2 (m + 2) 0)

lemma M_step (m : ℕ) : M m = (1 - q ^ (m + 1)) * M (m + 4) := by
  rw [M, HR2, HR1]; rfl

lemma continuous_c (j : ℕ) : Continuous (c · j) := by
  induction j <;> simp only [c] <;> fun_prop

lemma tendsto_a4 : Tendsto (fun N : ℕ => q ^ (4 * N)) atTop (𝓝 0) := by
  simpa only [pow_mul] using tendsto_pow_atTop_nhds_zero_of_lt_one (qp 4).le (lt_of_abs_lt (lt1 3))

lemma tH (n : ℕ) : Tendsto (fun N => H (4 * N) n) atTop (𝓝 (∑' j, c 0 j * q ^ (n * j))) :=
  tendsto_tsum_of_dominated_convergence geo
    (fun j => (((continuous_c j).tendsto 0).comp tendsto_a4).mul_const _)
    (.of_forall fun N j => by rw [Real.norm_of_nonneg (tm _ _ _).1]; exact (tm _ _ _).2)

/-- The double series. -/
noncomputable def F (p : ℕ × ℕ) : ℝ :=
  (-1) ^ p.2 * ((q ^ (2 * p.2 + 1)) ^ (p.1 + 1) / ((p.1 : ℝ) + 1))

noncomputable def g (k : ℕ) : ℝ := (-1) ^ k * (-Real.log (1 - q ^ (2 * k + 1)))

lemma summable_F : Summable F := by
  refine (geo.mul_of_nonneg geo (fun n => (qp n).le) (fun n => (qp n).le)).of_norm_bounded
    fun ⟨n, k⟩ => ?_
  have := q_pos
  rw [F, Real.norm_eq_abs, abs_mul, abs_neg_one_pow, one_mul, abs_of_nonneg (by positivity)]
  refine (div_le_self (by positivity) (le_add_of_nonneg_left n.cast_nonneg)).trans ?_
  rw [← pow_mul, ← pow_add]
  exact qa (by nlinarith)

lemma fiber_n (n : ℕ) :
    HasSum (fun k => F (n, k)) (1 / (((n : ℝ) + 1) * (A087799 (n + 1) : ℝ))) := by
  have h := (hasSum_geometric_of_abs_lt_one (show |-(q ^ (n + 1)) ^ 2| < 1 by
    rw [abs_neg, abs_pow]; exact pow_lt_one₀ (abs_nonneg _) (lt1 n) two_ne_zero)).mul_left
    (q ^ (n + 1) / ((n : ℝ) + 1))
  convert h.congr_fun (fun k => (?_ : F (n, k) = _)) using 1
  · rfl
  · rw [A_formula]; have := qp (n + 1); generalize q ^ (n + 1) = y at *
    have : 1 + y ^ 2 ≠ 0 := by positivity
    field_simp; linear_combination -mul_inv_cancel₀ this
  · rw [F, neg_pow (_ ^ 2), ← pow_mul, ← pow_mul, ← pow_mul]; ring

lemma fiber_k (k : ℕ) : HasSum (fun n => F (n, k)) (g k) :=
  (Real.hasSum_pow_div_log_of_abs_lt_one (lt1 (2 * k))).mul_left _

lemma key (N : ℕ) :
    Real.exp (∑ k ∈ range (2 * N), g k) * M 0 * H (4 * N) 0 = H 0 0 * M (4 * N) := by
  induction N with
  | zero => simp [mul_comm]
  | succ N ih =>
    have e : g (2 * N) + g (2 * N + 1) =
        Real.log (1 - q ^ (4 * N + 3)) - Real.log (1 - q ^ (4 * N + 1)) := by
      simp [g, pow_succ, pow_mul]; ring_nf
    have := (pos1 (4 * N)).ne'
    rw [K_step (4 * N), M_step (4 * N)] at ih
    rw [mul_add_one, mul_add_one, sum_range_succ, sum_range_succ, add_assoc, Real.exp_add, e,
      Real.exp_sub, Real.exp_log (pos1 (4 * N + 2)), Real.exp_log (pos1 (4 * N))]
    field_simp
    linear_combination ih

lemma x_eq : x * M 0 = H 0 0 := by
  have h := summable_F.hasSum
  have hk := ((Equiv.prodComm ℕ ℕ).hasSum_iff.2 h).prod_fiberwise fiber_k
  rw [← (h.prod_fiberwise fiber_n).tsum_eq] at hk
  have hE : Tendsto (fun N => Real.exp (∑ k ∈ range (2 * N), g k)) atTop (𝓝 x) :=
    (Real.continuous_exp.tendsto _).comp (hk.tendsto_sum_nat.comp
      (tendsto_atTop_mono (fun n => show n ≤ 2 * n by omega) tendsto_id))
  have hl : 1 ≤ ∑' j, c 0 j * q ^ (0 * j) := ge_of_tendsto' (tH 0) fun N => one_le_H _ _
  refine mul_right_cancel₀ (one_pos.trans_le hl).ne'
    (tendsto_nhds_unique ((hE.mul_const _).mul (tH 0)) ?_)
  simp only [key]
  have := (tH 0).sub ((tendsto_a4.mul_const q).mul (tH 2))
  rw [zero_mul, zero_mul, sub_zero] at this
  exact (this.congr fun N => by rw [M, pow_succ]).const_mul _

lemma shift {v w : ℝ} {b : ℤ} (hw : 1 < w) (hv : v = b + w⁻¹) :
    oeisTerm v 0 = some (b : ℝ) ∧ ∀ n, oeisTerm v (n + 1) = oeisTerm w n := by
  have h : w⁻¹ ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨(inv_pos.2 (one_pos.trans hw)).le, inv_lt_one_of_one_lt₀ hw⟩
  have hf : ⌊v⌋ = b := by rw [hv, Int.floor_intCast_add, Int.floor_eq_zero_iff.2 h, add_zero]
  have he : Int.fract v = w⁻¹ := by rw [hv, Int.fract_intCast_add, Int.fract_eq_self.2 h]
  refine ⟨by simp [oeisTerm, hf], ?_⟩
  rintro (_|n)
  · have hs := GenContFract.of_s_head (v := v) (by rw [he]; exact inv_ne_zero (by linarith))
    change (GenContFract.of v).s.get? 0 = _ at hs
    simp [oeisTerm, GenContFract.partDens, hs, he]
  · simp [oeisTerm, GenContFract.partDens, GenContFract.of_s_succ, he]

/-- Tails of the negative continued fraction `A(1) - 1/(A(2) - 1/(A(3) - ...))`. -/
noncomputable def u (n : ℕ) : ℝ := H 0 (2 * n) / (q ^ (n + 1) * H 0 (2 * n + 2))

lemma u_gt (n : ℕ) : 2 < u n := by
  have h1 := one_le_H 0 (2 * n + 2)
  have h2 : H 0 (2 * n + 2) ≤ H 0 (2 * n) :=
    (summ 0 _).tsum_le_tsum (fun j => mul_le_mul_of_nonneg_left
      (qa (Nat.mul_le_mul_right j (by omega))) (c_bd 0 j).1) (summ 0 _)
  have h3 : q ^ (n + 1) ≤ q := pow_le_of_le_one q_pos.le q1.le n.succ_ne_zero
  have := qp (n + 1)
  rw [u, lt_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_right (h3.trans q_lt.le) (zero_le_one.trans h1)]

lemma u_rec (n : ℕ) : u n = (A087799 (n + 1) : ℝ) - 1 / u (n + 1) := by
  have := one_le_H 0 (2 * n + 2)
  have := one_le_H 0 (2 * n + 4)
  have := q_pos
  rw [u, u, A_formula, HR3 (2 * n), mul_add_one]
  field_simp
  ring

noncomputable def v (n : ℕ) := 1 + 1 / (u n - 1)

lemma x_dec : x = v 0 := by
  have h := x_eq
  have := u_gt 0
  have := one_le_H 0 2
  have := q_pos
  have e : H 0 0 = u 0 * (q * H 0 2) := by norm_num [u]; field_simp
  rw [M, e] at h
  have : u 0 - 1 ≠ 0 := by linarith
  rw [v]; field_simp
  exact mul_right_cancel₀ (show q * H 0 2 ≠ 0 by positivity) (by linear_combination h)

lemma pair (k n : ℕ) : oeisTerm (v n) (2 * k) = some 1 ∧
    oeisTerm (v n) (2 * k + 1) = some ((A087799 (k + n + 1) : ℝ) - 2) := by
  have h0 := u_gt n
  have h1 := u_gt (n + 1)
  have : 0 < u (n + 1) - 1 := by linarith
  have s := shift (v := v n) (b := 1) (show 1 < u n - 1 by linarith) (by simp [v])
  have t := shift (v := u n - 1) (b := A087799 (n + 1) - 2)
    (show 1 < v (n + 1) from lt_add_of_pos_right _ (by positivity))
    (by rw [u_rec n, v]; push_cast; field_simp; ring)
  cases k with
  | zero => exact ⟨by simpa using s.1, by rw [s.2, t.1]; simp⟩
  | succ k =>
    rw [Nat.mul_succ, s.2, t.2, s.2, t.2, Nat.add_right_comm k]
    exact pair k (n + 1)

theorem main_proved : type_of% @OMA.S_oeis_a174503.main := by
  rintro (_|n) h
  · omega
  rw [x_dec]
  exact pair n 0

end OMA.S_oeis_a174503

theorem OMA.solution : type_of% @OMA.S_oeis_a174503.main := OMA.S_oeis_a174503.main_proved
