-- Credit: @zhibuzhibu
import OMAStatements.S_mo_468782

section

open MeasureTheory Set Finset intervalIntegral OMA.S_mo_468782

lemma affine_left (f : ℝ → ℝ) (u v : ℝ) : affine f u v u = f u := by
  simp [affine]

lemma affine_right (f : ℝ → ℝ) {u v : ℝ} (huv : u < v) : affine f u v v = f v := by
  simp [affine, slopeOf, sub_ne_zero.2 huv.ne']

lemma affine_hasDerivAt (f : ℝ → ℝ) (u v x : ℝ) : HasDerivAt (affine f u v) (slopeOf f u v) x :=
  ((((hasDerivAt_id x).sub_const u).const_mul _).const_add _).congr_deriv (mul_one _)

lemma interpolation_bound {f : ℝ → ℝ} {M L R u v x : ℝ} (hf : ContDiff ℝ 2 f) (huv : u < v)
    (hu : u ∈ Icc L R) (hv : v ∈ Icc L R) (hx : x ∈ Icc L R) (hxv : x ≤ v)
    (hb : ∀ t ∈ Icc L R, |deriv (deriv f) t| ≤ M) :
    |f x - affine f u v x| ≤ M / 2 * |(x-u)*(x-v)| := by
  obtain rfl | hxu := eq_or_ne x u
  · simp [affine_left]
  have key (s : ℝ) (hs : |s| ≤ 1) : s*((f x - affine f u v x)/(x-u)) ≤ M/2*(v-x) := by
    have h1 (t : ℝ) := ((((hasDerivAt_id t).sub_const u).mul
      ((hasDerivAt_id t).sub_const v)).const_mul (M/2)).add
      (((hf.differentiable two_ne_zero t).hasDerivAt.sub (affine_hasDerivAt f u v t)).const_mul s)
    have h2 (t : ℝ) := ((((hasDerivAt_id t).sub_const v).const_mul 1).add
      (((hasDerivAt_id t).sub_const u).mul_const 1)).const_mul (M/2) |>.add
      (((hf.differentiable_deriv_two t).hasDerivAt.sub_const (slopeOf f u v)).const_mul s)
    have h := (convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc L R)
      (HasDerivAt.continuousOn fun t _ => h1 t) (fun t _ => (h1 t).hasDerivWithinAt)
      (fun t _ => (h2 t).hasDerivWithinAt) fun t ht => by
        have := abs_le.1 ((abs_mul s _).trans_le
          (mul_le_mul hs (hb t (interior_subset ht)) (abs_nonneg _) zero_le_one))
        linarith [this.1]).secant_mono hu hx hv hxu huv.ne' hxv
    simp [affine_left, affine_right f huv] at h
    rw [add_div, mul_div_assoc, mul_div_cancel_left₀ _ (sub_ne_zero.2 hxu), mul_div_assoc] at h
    linarith
  have h : |(f x - affine f u v x)/(x-u)| ≤ M/2*(v-x) :=
    abs_le.2 ⟨by linarith [key (-1) (by simp)], by linarith [key 1 (by simp)]⟩
  rw [abs_div, div_le_iff₀ (abs_pos.2 (sub_ne_zero.2 hxu))] at h
  rw [abs_mul, abs_of_nonpos (sub_nonpos.2 hxv)]
  linarith

lemma slope_error_bound {f : ℝ → ℝ} {M L R l u v x : ℝ} (hf : ContDiff ℝ 2 f) (hM : 0 ≤ M)
    (huv : u < v) (hlu : l ≤ u) (hl : l ∈ Icc L R) (hv : v ∈ Icc L R) (hx : x ∈ Icc l v)
    (hb : ∀ t ∈ Icc L R, |deriv (deriv f) t| ≤ M) : |deriv f x - slopeOf f u v| ≤ M*(v-l) := by
  obtain ⟨c, hc, he⟩ := exists_deriv_eq_slope f huv hf.continuous.continuousOn
    (hf.differentiable two_ne_zero).differentiableOn
  have h := hlu.trans hc.1.le
  rw [slopeOf, ← he]
  exact ((convex_Icc L R).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => hf.differentiable_deriv_two t) hb ⟨hl.1.trans h, hc.2.le.trans hv.2⟩
    ⟨hl.1.trans hx.1, hx.2.trans hv.2⟩).trans
    (mul_le_mul_of_nonneg_left (Real.dist_le_of_mem_Icc hx ⟨h, hc.2.le⟩) hM)

lemma cancellation_cell {f g G : ℝ → ℝ} {l r u v C : ℝ} (hf : ContDiff ℝ 2 f) (hg : Continuous g)
    (hG : ∀ x, HasDerivAt G (g x) x) (hlr : l ≤ r) (hr : affine f u v r = f r)
    (hb : ∀ x ∈ Icc l r, |deriv f x - slopeOf f u v| ≤ C) :
    |∫ x in l..r, g x * (f x - affine f u v x)| ≤ C * ∫ x in l..r, |G x - G l| := by
  have : Continuous G := continuous_iff_continuousAt.2 fun x => (hG x).continuousAt
  have hD := hf.continuous_deriv one_le_two
  have h := integral_mul_deriv_eq_deriv_mul
    (fun x _ => (hG x).sub_const (G l))
    (fun x _ => (hf.differentiable two_ne_zero x).hasDerivAt.sub (affine_hasDerivAt f u v x))
    (hg.intervalIntegrable l r) (Continuous.intervalIntegrable (by fun_prop) _ _)
  simp [hr] at h
  rw [← abs_neg, ← h, ← intervalIntegral.integral_const_mul]
  refine norm_integral_le_of_norm_le (E := ℝ) hlr (.of_forall fun x hx => ?_)
    (Continuous.intervalIntegrable ?_ _ _)
  rw [norm_mul, mul_comm C]
  exact mul_le_mul_of_nonneg_left (hb x (Ioc_subset_Icc_self hx)) (norm_nonneg _)
  fun_prop

 theorem OMA.solution : type_of% @OMA.S_mo_468782.main := by
  intro f g a M N ha hN hM hf hg hb
  have hs : StrictMono (grid a) := Nat.strictMono_cast.mul_const ha
  have hbase (i : ℕ) (hi : i ≤ N) : grid a i ∈ Icc 0 (grid a N) :=
    ⟨mul_nonneg i.cast_nonneg ha.le, hs.monotone hi⟩
  have hgap (j : ℕ) : firstNode a j < secondNode a j := hs (Nat.lt_succ_self _)
  have hright (j : ℕ) : grid a (j+1) ≤ secondNode a j :=
    hs.monotone (by omega)
  have hsplit : (∫ x in (0:ℝ)..grid a N, g x*f x) - rule f g a N =
      ∑ j ∈ range N, ∫ x in grid a j..grid a (j+1),
        g x*(f x-affine f (firstNode a j) (secondNode a j) x) := by
    rw [← show grid a 0 = 0 by simp [grid], ← sum_integral_adjacent_intervals (a := grid a)
      (f := fun x => g x*f x) fun _ _ => Continuous.intervalIntegrable (by fun_prop) _ _, rule,
      ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    simp only [mul_sub, affine]
    rw [intervalIntegral.integral_sub] <;> exact Continuous.intervalIntegrable (by fun_prop) _ _
  refine ⟨fun f' h => sum_congr rfl fun j hj => ?_, ?_, fun G hG => ?_⟩
  · have := mem_range.1 hj
    simp only [affine, slopeOf, firstNode, secondNode]
    rw [h, h] <;> omega
  · rw [hsplit, errorWeight, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
    have hj := mem_range.1 hj
    rw [← intervalIntegral.integral_const_mul]
    refine norm_integral_le_of_norm_le (E := ℝ) (hs.monotone j.le_succ) (.of_forall fun x hx => ?_)
      (Continuous.intervalIntegrable ?_ _ _)
    rw [norm_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (interpolation_bound hf (hgap j) (hbase _ (by omega))
      (hbase _ (by omega)) ⟨(hbase j hj.le).1.trans hx.1.le, hx.2.trans (hs.monotone hj)⟩
      (hx.2.trans (hright j)) hb) (norm_nonneg _)
    fun_prop
  · rw [hsplit, cancellationWeight, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
    have hj := mem_range.1 hj
    refine (cancellation_cell hf hg hG (hs.monotone j.le_succ)
      (by cases j; exacts [affine_left .., affine_right f (hgap _)])
      fun x hx => slope_error_bound hf hM (hgap j) (hs.monotone (by omega)) (hbase j hj.le)
        (hbase _ (by omega)) ⟨hx.1, hx.2.trans (hright j)⟩ hb).trans_eq ?_
    cases j <;> simp [secondNode, grid, add_mul]; ring

end
