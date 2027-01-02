import OMAStatements.S_mo_511779

-- The theta identities and large-parameter estimate are adapted from @xor2k, PR #177870.
-- The small-parameter estimate compares the transformed series term by term.

namespace OMA.P_mo_511779

open OMA.S_mo_511779
open Real

noncomputable def hr_S (j : ℕ) (s : ℝ) : ℝ :=
  ∑' m : ℕ, ((m:ℝ) + 1) ^ (2 * j) * exp (-((m:ℝ) + 1) ^ 2 * s)

lemma hr_summ (k : ℕ) {s : ℝ} (hs : 0 < s) :
    Summable (fun m : ℕ => ((m:ℝ) + 1) ^ k * exp (-((m:ℝ) + 1) ^ 2 * s)) := by
  refine ((summable_nat_add_iff 1).mpr (summable_pow_mul_exp_neg_nat_mul k hs)).of_nonneg_of_le
    (fun m => by positivity) fun m => ?_
  push_cast
  gcongr _ * exp ?_
  nlinarith [mul_nonneg hs.le (mul_nonneg m.cast_nonneg (by positivity : (0:ℝ) ≤ m + 1))]

lemma hr_hasDerivAt_S (j : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (hr_S j) (-hr_S (j+1) t) t := by
  unfold hr_S
  rw [← tsum_neg]
  have h2 : t/2 < t := by linarith
  refine hasDerivAt_tsum_of_isPreconnected (hr_summ (2*(j+1)) (half_pos ht)) isOpen_Ioi
    isPreconnected_Ioi
    (fun m y _ => (((hasDerivAt_id' y).const_mul (-((m:ℝ) + 1) ^ 2)).exp.const_mul
      (((m:ℝ) + 1) ^ (2 * j))).congr_deriv
      (show _ = -(((m:ℝ) + 1) ^ (2 * (j+1)) * exp (-((m:ℝ) + 1) ^ 2 * y)) by ring))
    (fun m y (hy : t/2 < y) => ?_) h2 (hr_summ _ ht) h2
  rw [norm_neg, norm_of_nonneg (by positivity)]
  gcongr _ * exp ?_
  nlinarith [sq_nonneg ((m:ℝ)+1)]

lemma hr_int_conv {c : ℝ} (hc : 0 < c) :
    ∑' n : ℤ, exp (-c * (n:ℝ) ^ 2) = 1 + 2 * hr_S 0 c := by
  have h : HasSum (fun n : ℕ => exp (-c * ((n:ℝ) + 1) ^ 2)) (hr_S 0 c) :=
    (hr_summ 0 hc).hasSum.congr_fun fun m => by ring_nf
  have h0 : HasSum (fun n : ℕ => exp (-c * (n:ℝ) ^ 2)) (hr_S 0 c + 1) :=
    (hasSum_nat_add_iff' 1).mp (by simpa using h)
  rw [(HasSum.of_nat_of_neg_add_one (f := fun n : ℤ => exp (-c * (n:ℝ) ^ 2))
    (by exact_mod_cast h0) (h.congr_fun fun n => by push_cast; ring_nf)).tsum_eq]
  ring

noncomputable def hr_F (s : ℝ) : ℝ := √π * (√s)⁻¹ * (1 + 2 * hr_S 0 (π ^ 2 * s⁻¹))

lemma hr_theta {s : ℝ} (hs : 0 < s) : 1 + 2 * hr_S 0 s = hr_F s := by
  have h := tsum_exp_neg_mul_int_sq (div_pos hs pi_pos)
  rw [show -π * (s / π) = -s by field_simp, show -π / (s / π) = -(π ^ 2 * s⁻¹) by field_simp,
    hr_int_conv hs, hr_int_conv (by positivity), ← sqrt_eq_rpow, sqrt_div hs.le, one_div_div] at h
  exact h

noncomputable def hr_Fd (s : ℝ) : ℝ := √π * (√s)⁻¹ * s⁻¹ *
  (-(1/2) - hr_S 0 (π ^ 2 * s⁻¹) + 2 * (π ^ 2 * s⁻¹) * hr_S 1 (π ^ 2 * s⁻¹))

noncomputable def hr_Fdd (s : ℝ) : ℝ := √π * (√s)⁻¹ * (s ^ 2)⁻¹ *
  (3/4 + 3/2 * hr_S 0 (π ^ 2 * s⁻¹) - 6 * (π ^ 2 * s⁻¹) * hr_S 1 (π ^ 2 * s⁻¹) +
    2 * (π ^ 2 * s⁻¹) ^ 2 * hr_S 2 (π ^ 2 * s⁻¹))

lemma hr_F_deriv {s : ℝ} (hs : 0 < s) : HasDerivAt hr_F (hr_Fd s) s := by
  have h0 := (hr_hasDerivAt_S 0 (by positivity : 0 < π ^ 2 * s⁻¹)).comp s
    ((hasDerivAt_inv hs.ne').const_mul (π ^ 2))
  have hq := (hasDerivAt_sqrt hs.ne').inv (sqrt_ne_zero'.mpr hs)
  refine ((hq.const_mul √π).mul ((h0.const_mul 2).const_add 1)).congr_deriv ?_
  simp only [hr_Fd, Pi.inv_apply, Function.comp_apply, zero_add, sq_sqrt hs.le]
  field_simp
  ring

lemma hr_Fd_deriv {s : ℝ} (hs : 0 < s) : HasDerivAt hr_Fd (hr_Fdd s) s := by
  have hpa : 0 < π ^ 2 * s⁻¹ := by positivity
  have hi := hasDerivAt_inv hs.ne'
  have ha := hi.const_mul (π ^ 2)
  have h0 := (hr_hasDerivAt_S 0 hpa).comp s ha
  have h1 := (hr_hasDerivAt_S 1 hpa).comp s ha
  have hq := (hasDerivAt_sqrt hs.ne').inv (sqrt_ne_zero'.mpr hs)
  refine (((hq.const_mul √π).mul hi).mul
    ((h0.const_sub (-(1/2))).add ((ha.const_mul 2).mul h1))).congr_deriv ?_
  simp only [hr_Fdd, Pi.inv_apply, Pi.mul_apply, Pi.add_apply, Function.comp_apply, zero_add,
    Nat.reduceAdd, sq_sqrt hs.le]
  field_simp
  ring

lemma hr_S1_eq {s : ℝ} (hs : 0 < s) : hr_S 1 s = -hr_Fd s / 2 := by
  have h := (((hr_hasDerivAt_S 0 hs).const_mul 2).const_add 1).congr_of_eventuallyEq
    (f₁ := hr_F) (by filter_upwards [Ioi_mem_nhds hs] with y hy using (hr_theta hy).symm)
  have := h.unique (hr_F_deriv hs)
  simp only [zero_add] at this
  linarith

lemma hr_S2_eq {s : ℝ} (hs : 0 < s) : hr_S 2 s = hr_Fdd s / 2 := by
  have := (hr_hasDerivAt_S 1 hs).unique (((hr_Fd_deriv hs).neg.div_const 2).congr_of_eventuallyEq
    (by filter_upwards [Ioi_mem_nhds hs] with y hy using hr_S1_eq hy))
  simp only [Nat.reduceAdd] at this
  linarith

lemma hr_S_ge (j : ℕ) {s : ℝ} (hs : 0 < s) : exp (-s) ≤ hr_S j s := by
  simpa [hr_S] using (hr_summ (2 * j) hs).le_tsum 0 fun m _ => by positivity

lemma hr_K_large {t : ℝ} (ht : 6/5 ≤ t) :
    hr_S 1 (4 * t) * hr_S 2 t < 4 * hr_S 2 (4 * t) * hr_S 1 t := by
  have ht0 : 0 < t := by linarith
  have h4t : 0 < 4 * t := by linarith
  have h3 : exp (-3*t) ≤ (1/2)^5 := by
    rw [← le_log_iff_exp_le (by positivity), log_pow, one_div, log_inv]
    push_cast
    linarith [log_two_lt_d9]
  have h2 : hr_S 2 t ≤ exp (-t) * 2 := by
    rw [← tsum_geometric_two, ← tsum_mul_left]
    refine (hr_summ 4 ht0).tsum_le_tsum (fun m => ?_) (summable_geometric_two.mul_left _)
    have hm : (m:ℝ) + 1 ≤ 2^m := by exact_mod_cast m.lt_two_pow_self
    have hm' : (m:ℝ) ≤ (m:ℝ)^2 := by exact_mod_cast Nat.le_self_pow two_ne_zero m
    calc ((m:ℝ)+1)^4 * exp (-((m:ℝ)+1)^2 * t) ≤ (2^m)^4 * (exp (-t) * exp (-3*t)^m) := by
          gcongr
          rw [← exp_nat_mul, ← exp_add, exp_le_exp]
          nlinarith [mul_nonneg (sub_nonneg.mpr hm') ht0.le]
      _ = exp (-t) * (16 * exp (-3*t))^m := by rw [pow_right_comm, mul_pow]; ring
      _ ≤ exp (-t) * (1/2)^m := by gcongr; linarith
  have h12 : hr_S 1 (4*t) ≤ hr_S 2 (4*t) :=
    (hr_summ 2 h4t).tsum_le_tsum (fun m => by gcongr <;> simp) (hr_summ 4 h4t)
  have hp := (exp_pos (-(4*t))).trans_le (hr_S_ge 2 h4t)
  have h1 := hr_S_ge 1 ht0
  calc hr_S 1 (4*t) * hr_S 2 t ≤ hr_S 2 (4*t) * (exp (-t) * 2) :=
        mul_le_mul h12 h2 (tsum_nonneg fun m => by positivity) hp.le
    _ < 4 * hr_S 2 (4*t) * hr_S 1 t := by
        linarith [mul_le_mul_of_nonneg_left h1 hp.le, mul_pos hp (exp_pos (-t))]

lemma hr_K_small {t : ℝ} (ht0 : 0 < t) (ht : t ≤ 6/5) :
    hr_S 1 (4 * t) * hr_S 2 t < 4 * hr_S 2 (4 * t) * hr_S 1 t := by
  have h4 : 0 < 4 * t := by linarith
  have eA4 := hr_S1_eq h4
  have eA1 := hr_S1_eq ht0
  have eB4 := hr_S2_eq h4
  have eB1 := hr_S2_eq ht0
  simp only [hr_Fd, hr_Fdd] at eA4 eA1 eB4 eB1
  rw [show π ^ 2 * t⁻¹ = 4 * (π ^ 2 * (4 * t)⁻¹) by field_simp] at eA1 eB1
  have hx : 2 ≤ π ^ 2 * (4 * t)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ h4]
    nlinarith [pi_gt_d2]
  generalize π ^ 2 * (4 * t)⁻¹ = x at *
  have hA : 0 < 1/4 + hr_S 0 x / 2 - x * hr_S 1 x := by
    have hpos := (exp_pos (-(4*t))).trans_le (hr_S_ge 1 h4)
    rw [eA4] at hpos
    have hp : 0 < √π * (√(4*t))⁻¹ * (4*t)⁻¹ := by positivity
    apply pos_of_mul_pos_right _ hp.le
    nlinarith
  let f (z : ℝ) := (2*z-1) * exp (-z)
  let g (z : ℝ) := z * (z-3/2) * exp (-z)
  have h (m : ℕ) : f (4*x*((m:ℝ)+1)^2) < f (x*((m:ℝ)+1)^2) ∧ 0 < g (4*x*((m:ℝ)+1)^2) ∧
      g (4*x*((m:ℝ)+1)^2) < g (x*((m:ℝ)+1)^2) := by
    have hz : 2 ≤ x*((m:ℝ)+1)^2 :=
      hx.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by simp)))
    rw [mul_assoc]
    generalize x*((m:ℝ)+1)^2 = z at hz ⊢
    dsimp only [f, g]
    have he : 64 * exp (-(4*z)) < exp (-z) := by
      have h : (64:ℝ) < exp (3*z) := lt_of_lt_of_le (by norm_num [Nat.factorial])
        ((pow_div_factorial_le_exp 6 (by norm_num) 5).trans (exp_le_exp.mpr (by linarith)))
      have hh := mul_lt_mul_of_pos_right h (exp_pos (-(4*z)))
      rwa [← exp_add, show 3*z + -(4*z) = -z by ring] at hh
    have h₁ : 0 < 2*z-1 := by linarith
    have h₂ : 0 < z*(z-3/2) := mul_pos (by linarith) (by linarith)
    have h₃ : (4*z)*(4*z-3/2) ≤ 64*(z*(z-3/2)) := by
      nlinarith [mul_nonneg (show 0 ≤ z by linarith) (show 0 ≤ z-2 by linarith)]
    refine ⟨?_, mul_pos (mul_pos (by linarith) (by linarith)) (exp_pos _), ?_⟩
    · have := mul_lt_mul_of_pos_left he h₁
      have := mul_le_mul_of_nonneg_right
        (show 2*(4*z)-1 ≤ 64*(2*z-1) by linarith) (exp_pos (-(4*z))).le
      linarith
    · have := mul_lt_mul_of_pos_left he h₂
      have := mul_le_mul_of_nonneg_right h₃ (exp_pos (-(4*z))).le
      linarith
  have hf (y : ℝ) (hy : 0 < y) :
      HasSum (fun m : ℕ => f (y*((m:ℝ)+1)^2)) (2*y*hr_S 1 y - hr_S 0 y) :=
    (((hr_summ 2 hy).hasSum.mul_left (2*y)).sub (hr_summ 0 hy).hasSum).congr_fun fun m => by
      dsimp only [f]; ring_nf
  have hg (y : ℝ) (hy : 0 < y) :
      HasSum (fun m : ℕ => g (y*((m:ℝ)+1)^2)) (y^2*hr_S 2 y - 3/2*y*hr_S 1 y) :=
    (((hr_summ 4 hy).hasSum.mul_left (y^2)).sub ((hr_summ 2 hy).hasSum.mul_left (3/2*y))).congr_fun
      fun m => by dsimp only [g]; ring_nf
  have x0 : 0 < x := by linarith
  have x4 : 0 < 4*x := by linarith
  have h₃ := hasSum_lt (fun m => (h m).2.2.le) (h 0).2.2 (hg _ x4) (hg _ x0)
  have key := mul_lt_mul h₃ (show 1/4 + hr_S 0 x / 2 - x * hr_S 1 x ≤
      1/4 + hr_S 0 (4*x) / 2 - (4*x)*hr_S 1 (4*x) by
      linarith [hasSum_le (fun m => (h m).1.le) (hf _ x4) (hf _ x0)]) hA
    (((hg _ x4).nonneg fun m => (h m).2.1.le).trans h₃.le)
  have hK : 0 < 16 * √π^2 * (√(4*t))⁻¹ * (√t)⁻¹ * ((4*t)⁻¹)^3 := by positivity
  rw [eA4, eA1, eB4, eB1, ← sub_pos]
  refine lt_of_lt_of_eq (mul_pos hK (sub_pos.mpr key)) ?_
  ring

/-- The derivative of R is negative on (0, ∞): Jacobi inversion for t ≤ 6/5,
a geometric tail bound for t ≥ 6/5. -/
lemma hr_deriv (t : ℝ) (ht0 : t ∈ Set.Ioi (0 : ℝ)) : deriv R t < 0 := by
  replace ht0 : 0 < t := ht0
  have h4t : 0 < 4 * t := by linarith
  have hR (c : ℝ) (hc : 0 < c) :
      ∑' n : ℕ, (n:ℝ) ^ 2 * exp (-(n:ℝ) ^ 2 * c) = hr_S 1 c := by
    rw [tsum_eq_zero_add' ((hr_summ 2 hc).congr fun m => by push_cast; rfl)]
    simp [hr_S]
  have hpos : 0 < hr_S 1 t := (exp_pos _).trans_le (hr_S_ge 1 ht0)
  have hq := ((hr_hasDerivAt_S 1 h4t).comp t ((hasDerivAt_id' t).const_mul 4)).div
    (hr_hasDerivAt_S 1 ht0) hpos.ne'
  rw [(hq.congr_of_eventuallyEq (f₁ := R) ?_).deriv]
  · apply div_neg_of_neg_of_pos _ (by positivity)
    have := (le_or_gt t (6/5)).elim (hr_K_small ht0) fun h => hr_K_large h.le
    simp only [Function.comp_apply, Nat.reduceAdd, mul_one]
    linarith
  · filter_upwards [Ioi_mem_nhds ht0] with y (hy : 0 < y)
    show R y = hr_S 1 (4 * y) / hr_S 1 y
    rw [R, ← hR _ (mul_pos four_pos hy), ← hR y hy]
    exact congrArg (· / _) (tsum_congr fun n => by ring_nf)

end OMA.P_mo_511779

open OMA.P_mo_511779 in
theorem OMA.solution : type_of% @OMA.S_mo_511779.main := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) (fun t ht => ?_) fun t ht =>
    hr_deriv t (interior_subset ht)
  exact (differentiableAt_of_deriv_ne_zero (hr_deriv t ht).ne).continuousAt.continuousWithinAt
