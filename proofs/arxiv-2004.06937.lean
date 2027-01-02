import OMAStatements.S_arxiv_2004_06937

open Set MeasureTheory Complex Filter Topology

namespace OMAAux

theorem core (c m ε : ℝ) (hc : 1 < c) (hε : ε = 1 ∨ ε = -1) (v : ℕ → ℂ) (v0 : v 0 = 0)
    (htend : Tendsto (fun n => ‖v n‖) atTop (𝓝 0))
    (heq : ∀ N : ℕ, (c*(N+1)^2 + (N+1)*m - ε*I) * v (N+1) =
      (N+1)*N/2 * v N + (N+1)*(N+2)/2 * v (N+2)) :
    ∀ k, v k = 0 := by
  intro k
  by_contra hk
  have hk0 : k ≠ 0 := fun h => hk (h ▸ v0)
  have hvk : 0 < ‖v k‖ := norm_pos_iff.mpr hk
  have Lid : ∀ N : ℕ, ((N:ℝ)*(N+1)/2) * (starRingEnd ℂ (v N) * v (N+1)).im
      = -ε * ∑ n ∈ Finset.range N, ‖v (n+1)‖^2 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, mul_add (-ε), ← ih]
      have h := congrArg (fun z => (starRingEnd ℂ (v (N+1)) * z).im) (heq N)
      simp [Complex.mul_im, Complex.mul_re, pow_two, Complex.norm_mul_self_eq_normSq, Complex.normSq_apply] at h ⊢
      linear_combination (-1:ℝ) * h
  set x : ℕ → ℝ := fun n => n * ‖v n‖ with hx
  have xnn : ∀ n, 0 ≤ x n := fun n => by positivity
  have hs : ∀ N, k ≤ N → ‖v k‖ ≤ x N + x (N+1) := by
    intro N hN
    have hS : ‖v k‖^2 ≤ ∑ n ∈ Finset.range N, ‖v (n+1)‖^2 := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      exact Finset.single_le_sum (f := fun n => ‖v (n+1)‖^2) (fun _ _ => sq_nonneg _)
        (Finset.mem_range.mpr hN)
    have him := abs_le.mp (Complex.abs_im_le_norm (starRingEnd ℂ (v N) * v (N+1)))
    rw [norm_mul, Complex.norm_conj] at him
    have hN0 : (0:ℝ) ≤ N*(N+1)/2 := by positivity
    have hB : 2 * ‖v k‖^2 ≤ x N * x (N+1) := by
      have hL := Lid N
      simp only [hx]; push_cast
      rcases hε with rfl | rfl
      · nlinarith [mul_le_mul_of_nonneg_left him.1 hN0]
      · nlinarith [mul_le_mul_of_nonneg_left him.2 hN0]
    nlinarith [xnn N, xnn (N+1), sq_nonneg (x N - x (N+1))]
  obtain ⟨N0, hN0⟩ := exists_nat_gt (2*|m|/(c-1))
  rw [div_lt_iff₀ (sub_pos.mpr hc)] at hN0
  have hA : ∀ N, N0 ≤ N → (c+1) * x (N+1) ≤ x N + x (N+2) := by
    intro N hN
    have hNr : (N0:ℝ) ≤ N := by exact_mod_cast hN
    have hm : (c+1)*((N:ℝ)+1) ≤ 2*(c*(N+1)+m) := by nlinarith [neg_abs_le m]
    have h := norm_add_le (((N:ℂ)+1)*N/2 * v N) ((N+1)*(N+2)/2 * v (N+2))
    rw [← heq N, norm_mul] at h
    have hle := mul_le_mul_of_nonneg_right
      (Complex.re_le_norm (c*((N:ℂ)+1)^2 + (N+1)*m - ε*I)) (norm_nonneg (v (N+1)))
    have n1 : ‖(N:ℂ)+1‖ = N+1 := by norm_cast
    have n2 : ‖(N:ℂ)+2‖ = N+2 := by norm_cast
    simp [n1, n2, pow_two] at h hle
    simp only [hx]; push_cast
    refine le_of_mul_le_mul_left ?_ (by positivity : (0:ℝ) < N+1)
    nlinarith [mul_le_mul_of_nonneg_right hm (by positivity : (0:ℝ) ≤ (N+1)*‖v (N+1)‖)]
  set β := (c-1) * ‖v k‖ with hβ
  have hβp : 0 < β := mul_pos (sub_pos.mpr hc) hvk
  obtain ⟨K1, hK1⟩ := eventually_atTop.mp
    (htend.eventually_le_const (by positivity : (0:ℝ) < β/4))
  set K := k + N0 + K1 with hK
  set s : ℕ → ℝ := fun j => x (K+j) + x (K+j+1) with hD
  have hDj : ∀ j:ℕ, s 1 - s 0 + j * β ≤ s (j+1) - s j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have a1 := hA (K+j) (by omega)
      have a2 := hA (K+j+1) (by omega)
      have s1 := mul_le_mul_of_nonneg_left (hs (K+j+1) (by omega)) (sub_pos.mpr hc).le
      simp only [hD, add_assoc, Nat.reduceAdd] at a1 a2 s1 ih ⊢
      push_cast
      linarith
  obtain ⟨j, hj⟩ := Archimedean.arch (2*|s 1 - s 0| + β*(K+2)) hβp
  rw [nsmul_eq_mul] at hj
  have h1 := hDj j
  have hb : x (K+j+2) ≤ β/4 * (K+j+2) := by
    simp only [hx]; push_cast
    rw [mul_comm (β/4)]
    exact mul_le_mul_of_nonneg_left (hK1 _ (by omega)) (by positivity)
  simp only [hD, add_assoc, Nat.reduceAdd] at h1 hj
  simp only [add_assoc] at hb
  nlinarith [neg_abs_le (s 1 - s 0), abs_nonneg (s 1 - s 0), xnn (K+j), xnn (K+(j+1))]

theorem cl {t : ℝ} (h : 0 < t) (h' : t < 2 * Real.pi) : Real.cos t < 1 :=
  (Real.cos_le_one t).lt_of_ne (mt (Real.cos_eq_one_iff_of_lt_of_lt (by linarith) h').mp h.ne')

open OMA.S_arxiv_2004_06937 in
theorem not_classical : ¬ ClassicalComplete := by
  intro hC
  let p : Path := ⟨fun t => t, fun _ => 0, fun t => -(Real.sin t / (1 - Real.cos t)),
    fun t => 1 / (1 - Real.cos t), fun _ => 0, fun _ => -1⟩
  have hc : ∀ t ∈ Ioo (0:ℝ) 1, 1 - Real.cos t ≠ 0 := fun t ht =>
    (sub_pos.mpr (cl ht.1 (by linarith [ht.2, Real.pi_gt_three]))).ne'
  have hp : Integrates p (Ioo 0 1) := by
    intro t ht
    have hc := hc t ht
    have h1 : HasDerivAt (fun t => 1 - Real.cos t) (Real.sin t) t := by
      simpa using (Real.hasDerivAt_cos t).const_sub 1
    refine ⟨(hasDerivAt_id t).congr_deriv ?_, hasDerivAt_const t 0,
      ((Real.hasDerivAt_sin t).div h1 hc).neg.congr_deriv ?_,
      ((hasDerivAt_const t 1).div h1 hc).congr_deriv ?_,
      (hasDerivAt_const t 0).congr_deriv ?_, hasDerivAt_const t _⟩
    all_goals simp [p, coefficient]
    all_goals field_simp
    · ring
    · linear_combination Real.sin_sq_add_cos_sq t
  obtain ⟨q, hq, -, -, -, hξ, -, -⟩ := hC 0 1 p one_pos hp
  have hcont : ContinuousAt q.ξ 0 := (hq 0 trivial).2.2.2.1.continuousAt
  have hT := (hcont.mul (by fun_prop : ContinuousAt (fun t => 1 - Real.cos t) 0)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))
  have hev : (fun t => q.ξ t * (1 - Real.cos t)) =ᶠ[𝓝[>] 0] fun _ => 1 := by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    rw [← hξ ht]
    exact one_div_mul_cancel (hc t ht)
  simpa using tendsto_nhds_unique (hT.congr' hev) tendsto_const_nhds

open OMA.S_arxiv_2004_06937 in
theorem quantum : QuantumComplete := by
  intro ε u hε hsq heq
  filter_upwards [hsq.2.1, heq, ae_restrict_mem measurableSet_Ioo] with y hs he hy
  have hc : 1 < 2 - Real.cos y := by linarith [cl hy.1 hy.2]
  funext m
  have h0 : u y m 0 = 0 := by
    rcases hε with rfl | rfl <;> simpa [FourierEquation] using he m 0
  have side : ∀ (w : ℤ → ℂ) (m : ℤ), (∀ n, FourierEquation ε y w m n) → w 0 = 0 →
      Tendsto (fun N : ℕ => ‖w N‖) atTop (𝓝 0) → ∀ N : ℕ, w N = 0 := fun w m he h0 ht =>
    core (2 - Real.cos y) m ε hc hε (fun N => w N) h0 ht fun N => by
      have := he (N+1)
      simp only [FourierEquation] at this
      push_cast at this ⊢
      ring_nf at this ⊢
      linear_combination this
  have tend : ∀ f : ℕ → ℤ, f.Injective → Tendsto (fun N => ‖u y m (f N)‖) atTop (𝓝 0) :=
    fun f hf => by
    simpa using (hs.comp_injective ((Prod.mk_right_injective m).comp hf)).tendsto_atTop_zero.sqrt
  have pos := side (u y m) m (he m) h0 (tend _ Nat.cast_injective)
  have neg := side (fun n => u y m (-n)) (-m) (fun n => by
    have := he m (-n)
    simp only [FourierEquation] at this ⊢
    push_cast at this ⊢
    ring_nf at this ⊢
    linear_combination this) (by simpa using h0) (tend _ (neg_injective.comp Nat.cast_injective))
  funext n
  obtain ⟨N, rfl | rfl⟩ := n.eq_nat_or_neg
  exacts [pos N, neg N]

end OMAAux

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2004_06937.main) := by
  intro h
  exact OMAAux.not_classical (h.mp OMAAux.quantum)
