import OMAStatements.S_mo_317717_c2

namespace OMA.S_mo_317717_c2
open MeasureTheory Set
noncomputable section

variable {n : ℕ}

def val (x : Sample n) : Poly n →ₐ[ℚ] ℝ := MvPolynomial.aeval x

def err (k : ℕ) : ℝ := 2 / ((k : ℝ) + 2)

/- 两种递推共用同一误差估计。若当前误差为 d，另一因子 e ≥ d，则下一步至少消去 d²/2。
   对平方根取 e = r + z；对最小值取 e 为较大的那个差。两者都从 0 开始且不会越过目标。 -/
lemma err_step (k : ℕ) {d e : ℝ} (hd : d ≤ err k) (h0 : 0 ≤ d) (h : d ≤ e) :
    d - d * e / 2 ≤ err (k+1) := by
  have he : err k ≤ 1 := (div_le_one (by positivity)).2 (by simp)
  have : err k - (err k)^2 / 2 ≤ err (k+1) := by
    unfold err
    push_cast
    field_simp
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h h0,
    mul_nonneg (sub_nonneg.2 hd) (show 0 ≤ 2 - err k - d by linarith)]

lemma root_bounds (x : Sample n) (s : Poly n) (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1)
    (hs : val x s = r^2) (k : ℕ) :
    let z := val x (rootPoly s k)
    0 ≤ z ∧ z ≤ r ∧ r - z ≤ err k ∧ z ≤ val x (rootPoly s (k+1)) := by
  have step (j : ℕ) : val x (rootPoly s (j+1)) =
      val x (rootPoly s j) + (r^2 - (val x (rootPoly s j))^2) / 2 := by
    simp [rootPoly, ← hs, val]; ring
  have key (k) : 0 ≤ val x (rootPoly s k) ∧ val x (rootPoly s k) ≤ r ∧
      r - val x (rootPoly s k) ≤ err k := by
    induction k with
    | zero => simp [rootPoly, err, hr.1, hr.2]
    | succ k ih =>
      obtain ⟨h0, hu, he⟩ := ih
      have := err_step k he (sub_nonneg.2 hu)
        (show r - val x (rootPoly s k) ≤ r + val x (rootPoly s k) by linarith)
      have := mul_nonneg (sub_nonneg.2 hu)
        (show 0 ≤ 2 - r - val x (rootPoly s k) by linarith [hr.2])
      rw [step]
      exact ⟨by nlinarith, by linarith, by linarith⟩
  obtain ⟨h0, hu, he⟩ := key k
  refine ⟨h0, hu, he, ?_⟩
  rw [step]
  linarith [pow_le_pow_left₀ h0 hu 2]

lemma min_step (x : Sample n) (a b : Poly n) (k : ℕ) :
    val x (minPoly a b (k+1)) = val x (minPoly a b k) +
      (val x a - val x (minPoly a b k)) * (val x b - val x (minPoly a b k)) / 2 := by
  simp [minPoly, val]; ring

lemma min_bounds (x : Sample n) (a b : Poly n)
    (ha : val x a ∈ Icc (0 : ℝ) 1) (hb : val x b ∈ Icc (0 : ℝ) 1) (k : ℕ) :
    let z := val x (minPoly a b k)
    0 ≤ z ∧ z ≤ val x a ∧ z ≤ val x b ∧ (val x a - z ≤ err k ∨ val x b - z ≤ err k) := by
  induction k with
  | zero => simp [minPoly, err, ha.1, hb.1, ha.2]
  | succ k ih =>
    obtain ⟨h0, h1, h2, he⟩ := ih
    rw [min_step]
    have h1' := sub_nonneg.2 h1
    have h2' := sub_nonneg.2 h2
    have := mul_nonneg h1' h2'
    refine ⟨by linarith, by nlinarith [hb.2], by nlinarith [ha.2], ?_⟩
    rcases le_total (val x a) (val x b) with h | h
    · have := err_step k (by rcases he with he | he <;> linarith) h1' (sub_le_sub_right h _)
      exact .inl (by linarith)
    · have := err_step k (by rcases he with he | he <;> linarith) h2' (sub_le_sub_right h _)
      exact .inr (by linarith)

/- 随着 k 增加，两个输入多项式本身也在变大，因此还需比较不同输入的迭代。 -/
lemma min_inc (x : Sample n) (a b A B : Poly n)
    (ha : val x a ∈ Icc (0 : ℝ) 1) (hb : val x b ∈ Icc (0 : ℝ) 1)
    (hA : val x A ∈ Icc (0 : ℝ) 1) (hB : val x B ∈ Icc (0 : ℝ) 1)
    (h : val x a ≤ val x A) (g : val x b ≤ val x B) (k : ℕ) :
    val x (minPoly a b k) ≤ val x (minPoly A B (k+1)) := by
  induction k with
  | zero =>
    rw [minPoly, map_zero]
    exact (min_bounds x A B hA hB 1).1
  | succ k ih =>
    rw [min_step, min_step]
    obtain ⟨-, h1, h2, -⟩ := min_bounds x a b ha hb k
    have := mul_le_mul (sub_le_sub_right h _) (sub_le_sub_right g _) (sub_nonneg.2 h2)
      (sub_nonneg.2 (h1.trans h))
    have := mul_nonneg (sub_nonneg.2 ih)
      (show 0 ≤ 2 - val x A - val x B + val x (minPoly A B (k+1)) + val x (minPoly a b k) by
        linarith [hA.2, hB.2, (min_bounds x a b ha hb k).1, (min_bounds x A B hA hB (k+1)).1])
    linarith

lemma edge_bounds {x : Sample n} (hx : x ∈ cube n) (j i : Fin n) (k : ℕ) :
    let z := val x (rootPoly (edgeSq j i) k)
    0 ≤ z ∧ z ≤ 1 ∧ 2 * z ≤ √(sqDist x j i) ∧ √(sqDist x j i) ≤ 2 * (z + err k) ∧
      z ≤ val x (rootPoly (edgeSq j i) (k+1)) := by
  have bound (u v : I n) : (x u - x v)^2 ≤ 1 := by
    nlinarith [(hx u trivial).1, (hx u trivial).2, (hx v trivial).1, (hx v trivial).2]
  have hr : √(sqDist x j i) / 2 ≤ 1 := by
    have : √(sqDist x j i) ≤ 2 := Real.sqrt_le_iff.2
      ⟨zero_le_two, (add_le_add (bound _ _) (bound _ _)).trans (by norm_num)⟩
    linarith
  have he : val x (edgeSq j i) = (√(sqDist x j i) / 2)^2 := by
    have hs : 0 ≤ sqDist x j i := by unfold sqDist; positivity
    rw [div_pow, Real.sq_sqrt hs]
    simp [val, edgeSq, sqDist]
    ring
  obtain ⟨h1, h2, h3, h4⟩ := root_bounds x _ _ ⟨by positivity, hr⟩ he k
  exact ⟨h1, h2.trans hr, by linarith, by linarith, h4⟩

lemma mean_bounds (hn : 0 < n) {x : Sample n} (hx : x ∈ cube n) (p : Match n) (k : ℕ) :
    let z := val x (meanPoly k p)
    z ∈ Icc (0 : ℝ) 1 ∧ 2 * n * z ≤ cost x p ∧ cost x p ≤ 2 * n * (z + err k) ∧
      z ≤ val x (meanPoly (k+1) p) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have H (i) := edge_bounds hx (p i) i
  have hv (m : ℕ) : val x (meanPoly m p) = (∑ i, val x (rootPoly (edgeSq (p i) i) m)) / n := by
    simp [meanPoly, val, div_eq_inv_mul]
  rw [hv, hv]
  refine ⟨⟨div_nonneg (Finset.sum_nonneg fun i _ => (H i k).1) hn'.le, ?_⟩, ?_, ?_, ?_⟩
  · rw [div_le_one hn']
    simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => (H i k).2.1
  · rw [mul_assoc, mul_div_cancel₀ _ hn'.ne', Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (H i k).2.2.1
  · rw [mul_assoc, mul_add (n : ℝ), mul_div_cancel₀ _ hn'.ne']
    refine (Finset.sum_le_sum fun i _ => (H i k).2.2.2.1).trans_eq ?_
    simp [← Finset.mul_sum, Finset.sum_add_distrib]
  · gcongr
    exact (H _ k).2.2.2.2

/- 除以 2n 后，任一匹配的费用都在 [0,1] 中。对排列列表归纳，
   每做一次二元比较最多再损失 err k。列表含全部排列时即可夹住全局最优值。 -/
lemma all_bounds (hn : 0 < n) {x : Sample n} (hx : x ∈ cube n)
    (ps : List (Match n)) (k : ℕ) :
    let z := val x (tournament k ps)
    z ∈ Icc (0 : ℝ) 1 ∧
    (∀ p ∈ ps, 2 * n * z ≤ cost x p) ∧
    best x ≤ 2 * n * (z + ((ps.length : ℝ) + 1) * err k) ∧
    z ≤ val x (tournament (k+1) ps) := by
  have hn' : 0 ≤ 2 * (n : ℝ) := by positivity
  have opt (p : Match n) : best x ≤ cost x p :=
    Finset.inf'_le (cost x) (Finset.mem_univ p)
  induction ps generalizing k with
  | nil =>
    have H := mean_bounds hn hx 1 k
    simp [tournament]
    exact (opt 1).trans (H.2.2.1.trans (by gcongr; exact H.1.2))
  | cons p ps ih =>
    have H := mean_bounds hn hx p k
    have G := ih k
    have M := min_bounds x _ _ H.1 G.1 k
    simp only [tournament, List.length_cons, Nat.cast_add, Nat.cast_one, List.forall_mem_cons]
    refine ⟨⟨M.1, M.2.1.trans H.1.2⟩, ⟨(mul_le_mul_of_nonneg_left M.2.1 hn').trans H.2.1,
      fun q hq => (mul_le_mul_of_nonneg_left M.2.2.1 hn').trans (G.2.1 q hq)⟩, ?_,
      min_inc x _ _ _ _ H.1 G.1 (mean_bounds hn hx p (k+1)).1 (ih (k+1)).1 H.2.2.2 G.2.2.2 k⟩
    have e : 0 ≤ err k := by unfold err; positivity
    rcases M.2.2.2 with h | h
    · refine ((opt p).trans H.2.2.1).trans (mul_le_mul_of_nonneg_left ?_ hn')
      nlinarith [mul_nonneg ps.length.cast_nonneg e]
    · exact G.2.2.1.trans (mul_le_mul_of_nonneg_left (by linarith) hn')

lemma cube_compact (n : ℕ) : IsCompact (cube n) := isCompact_univ_pi fun _ => isCompact_Icc

lemma cint {f : Sample n → ℝ} (h : Continuous f) : IntegrableOn f (cube n) :=
  h.continuousOn.integrableOn_compact (cube_compact n)

lemma expansion (P : Poly n) (x : Sample n) :
    val x P = ∑ d ∈ P.support, (↑(P.coeff d) : ℝ) * ∏ i, x i ^ d i :=
  MvPolynomial.eval₂_eq' _ _ _

lemma val_cont (P : Poly n) : Continuous fun x => val x P := by
  simp only [expansion]; fun_prop

/- 独立性使联合矩分解成一维矩。每个坐标的 d 次矩为 1/(d+1)，
   所以展开后的有限和可以完全在有理数域内计算。 -/
lemma poly_integral (P : Poly n) :
    (∫ x in cube n, val x P) = (moment P : ℝ) := by
  simp_rw [expansion]
  rw [integral_finsetSum _ fun _ _ => cint (by fun_prop), moment, Rat.cast_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [integral_const_mul, cube, volume_pi, Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod (fun i (y : ℝ) => y ^ d i)]
  simp [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le]

def estimate (k : ℕ) (x : Sample n) : ℝ := 2 * n * val x (tournament k (perms n))

lemma estimate_integral (n k : ℕ) :
    (∫ x in cube n, estimate k x) = (partialMean n k : ℝ) := by
  simp [estimate, partialMean, integral_const_mul, poly_integral]

lemma est_cont (k : ℕ) : Continuous (estimate (n := n) k) := (val_cont _).const_mul _

lemma best_cont : Continuous (best (n := n)) :=
  Continuous.finset_inf'_apply _ fun p _ => by unfold cost sqDist; fun_prop

lemma imono {f g : Sample n → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x ∈ cube n, f x ≤ g x) : ∫ x in cube n, f x ≤ ∫ x in cube n, g x :=
  setIntegral_mono_on (cint hf) (cint hg) (cube_compact n).measurableSet h

lemma perms_mem (p : Match n) : p ∈ perms n := by simp [perms]

lemma perms_length (n : ℕ) : (perms n).length = Nat.factorial n := by
  simp [perms, Fintype.card_perm]

lemma init (n : ℕ) : partialMean n 0 = 0 := by
  obtain ⟨p, ps, h⟩ := List.exists_cons_of_ne_nil
    (List.ne_nil_of_mem (perms_mem (1 : Match n)))
  simp [partialMean, h, tournament, minPoly, moment]

lemma lower (hn : 0 < n) (k : ℕ) :
    (partialMean n k : ℝ) ≤ ∫ x in cube n, best x := by
  rw [← estimate_integral]
  exact imono (est_cont k) best_cont fun x hx => Finset.le_inf' _ _ fun p _ =>
    (all_bounds hn hx (perms n) k).2.1 p (perms_mem p)

lemma increasing (hn : 0 < n) (k : ℕ) : 0 ≤ term n k := by
  rw [term, sub_nonneg, ← Rat.cast_le (K := ℝ), ← estimate_integral, ← estimate_integral]
  exact imono (est_cont k) (est_cont (k+1)) fun x hx =>
    mul_le_mul_of_nonneg_left (all_bounds hn hx (perms n) k).2.2.2 (by positivity)

lemma upper (hn : 0 < n) (k : ℕ) :
    (∫ x in cube n, best x) - (partialMean n k : ℝ) ≤
      4 * n * ((Nat.factorial n : ℝ) + 1) / ((k : ℝ) + 2) := by
  have h := imono best_cont ((est_cont k).add continuous_const) fun x hx =>
    show best x ≤ estimate k x + 4 * n * ((Nat.factorial n : ℝ) + 1) / ((k : ℝ) + 2) by
      have h := (all_bounds hn hx (perms n) k).2.2.1
      rw [perms_length] at h
      exact h.trans_eq (by unfold estimate err; ring)
  rw [integral_add' (cint (est_cont k)) (cint continuous_const), estimate_integral,
    setIntegral_const] at h
  simp [measureReal_def, cube, Real.volume_Icc_pi] at h ⊢
  linarith

end
end OMA.S_mo_317717_c2

/- 相邻两次期望的差非负，前 m 项相加恰好得到 partialMean n m。 -/
open OMA.S_mo_317717_c2 Filter MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_317717_c2.main := by
  intro n hn
  refine ⟨?_, increasing hn, upper hn⟩
  rw [hasSum_iff_tendsto_nat_of_nonneg fun k => Rat.cast_nonneg.2 (increasing hn k)]
  simp_rw [term, Rat.cast_sub, Finset.sum_range_sub (fun k => (partialMean n k : ℝ)), init,
    Rat.cast_zero, sub_zero]
  have hl := (tendsto_const_nhds (x := ∫ x in cube n, best x)).sub
    ((tendsto_const_nhds (x := 4 * n * ((n.factorial : ℝ) + 1))).div_atTop
      (tendsto_atTop_add_const_right _ (2 : ℝ) tendsto_natCast_atTop_atTop))
  rw [sub_zero] at hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
    (fun k => sub_le_comm.1 (upper hn k)) (lower hn)
