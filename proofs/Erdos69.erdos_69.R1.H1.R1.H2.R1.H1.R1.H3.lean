import OMAReductions.R_Erdos69_erdos_69_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-! The cutoff argument with an explicit order follows the proof by @marcusbuffett (PR 3727),
which used the Mertens estimate of @senamakel (commit d757b84). Here a weaker bound suffices:
the reciprocal prime mass is bounded block by block over dyadic ranges with the primorial bound. -/

section
open Filter Real Finset

private lemma recip_le (P : Finset ℕ) (J : ℕ) (h : ∀ p ∈ P, p.Prime ∧ Nat.log 2 p < J) :
    ∑ p ∈ P, (1:ℝ)/p ≤ 8 * harmonic J := by
  rw [← sum_fiberwise_of_maps_to (t := range J) (g := Nat.log 2)
    (fun p hp => mem_range.mpr (h p hp).2), harmonic, Rat.cast_sum, mul_sum]
  refine sum_le_sum fun j _ => ?_
  set F := P.filter fun p => Nat.log 2 p = j
  have hF : ∀ p ∈ F, p.Prime ∧ 2^j ≤ p ∧ p < 2^(j+1) := by
    intro p hp
    obtain ⟨h1, h2⟩ := mem_filter.mp hp
    have hpr := (h p h1).1
    rw [← h2]
    exact ⟨hpr, Nat.pow_log_le_self 2 hpr.ne_zero, Nat.lt_pow_succ_log_self one_lt_two p⟩
  have hc : (j+1) * F.card ≤ 8 * 2^j := by
    rcases F.eq_empty_or_nonempty with h0 | ⟨q, hq⟩
    · simp [h0]
    have hj : 1 ≤ j := by
      rw [← (mem_filter.mp hq).2]
      exact Nat.log_pos one_lt_two (hF q hq).1.two_le
    have : j * F.card ≤ 2^(j+2) := by
      apply (Nat.pow_le_pow_iff_right one_lt_two).mp
      calc 2^(j*F.card) = ∏ _p ∈ F, 2^j := by rw [prod_const, pow_mul]
        _ ≤ ∏ p ∈ F, p := prod_le_prod' fun p hp => (hF p hp).2.1
        _ ≤ primorial (2^(j+1)) := prod_le_prod_of_subset_of_one_le'
            (fun p hp => Nat.mem_primesLE.mpr ⟨(hF p hp).2.2.le, (hF p hp).1⟩)
            fun p hp _ => (Nat.mem_primesLE.mp hp).2.one_lt.le
        _ ≤ 4^(2^(j+1)) := primorial_le_four_pow _
        _ = 2^(2^(j+2)) := by rw [pow_succ' 2 (j+1), pow_mul]; rfl
    rw [pow_add] at this
    nlinarith
  calc ∑ p ∈ F, (1:ℝ)/p ≤ ∑ _p ∈ F, (1:ℝ)/2^j := sum_le_sum fun p hp =>
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (hF p hp).2.1)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, mul_one_div]
      push_cast
      rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity), mul_comm]
      exact_mod_cast hc

theorem OMA.solution : OMA.R_Erdos69_erdos_69_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro C hC
  have hlog : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hyTop := tendsto_log_atTop.comp hlog
  filter_upwards [hyTop.eventually_ge_atTop (8*(3072*C+1)+3),
    ((tendsto_exp_div_pow_atTop 2).comp hyTop).eventually_ge_atTop (log (2*(1+C))),
    hlog.eventually_ge_atTop (4*log 256+1), eventually_gt_atTop 0] with x hy hz hx hx0
  intro P hp
  have hL1 : 1 ≤ log x := by linarith [log_pos (show (1:ℝ)<256 by norm_num)]
  have hL : 0 < log x := by linarith
  have hx' : (0:ℝ) < x := Nat.cast_pos.mpr hx0
  dsimp only [Function.comp] at hy hz
  rw [exp_log hL] at hz
  set y := log (log x) with hyd
  set z := log x / y^2 with hzd
  have hy3 : 3 ≤ y := by linarith
  have hy2 : 0 < y^2 := pow_pos (by linarith) 2
  have hpow : (x:ℝ)^(1/y^2) = exp z := by rw [rpow_def_of_pos hx', mul_one_div]
  have hpx : ∀ p ∈ P, p ≤ x := fun p h => by
    have := (hp p h).2.trans (rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hx0)
      ((div_le_one hy2).mpr (one_le_pow₀ (by linarith : 1 ≤ y))))
    rw [rpow_one] at this
    exact_mod_cast this
  have hm : ∑ p ∈ P, (1:ℝ)/p ≤ 16*y := by
    refine (recip_le P (Nat.log 2 x + 1) fun p h =>
      ⟨(hp p h).1, Nat.lt_succ_of_le (Nat.log_mono_right (hpx p h))⟩).trans ?_
    have hJ : ((Nat.log 2 x + 1 : ℕ):ℝ) ≤ 3 * log x := by
      have h := natLog_le_logb x 2
      rw [logb, Nat.cast_ofNat, le_div_iff₀ (log_pos one_lt_two)] at h
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left log_two_gt_d9.le
        (Nat.cast_nonneg (α := ℝ) (Nat.log 2 x))]
    have h := log_le_log (by positivity) hJ
    rw [log_mul (by norm_num) hL.ne', ← hyd] at h
    linarith [harmonic_le_one_add_log (Nat.log 2 x + 1),
      log_le_sub_one_of_pos (show (0:ℝ)<3 by norm_num)]
  let k := ⌊y^2/8⌋₊
  have hk : (k:ℝ) ≤ y^2/8 := Nat.floor_le (by positivity)
  have hk0 : k ≠ 0 := (Nat.floor_pos.mpr (show 1 ≤ y^2/8 by nlinarith)).ne'
  have hv : 192*(C*∑ p ∈ P, (1:ℝ)/p) ≤ k := by
    have : y^2/8 < k+1 := Nat.lt_floor_add_one _
    nlinarith [mul_le_mul_of_nonneg_right hy (show 0 ≤ y by linarith),
      mul_le_mul_of_nonneg_left hm (show 0 ≤ 192*C by positivity)]
  refine ⟨k, Nat.pos_of_ne_zero hk0, ?_, ?_⟩
  · have h3 : (k:ℝ)^k/k.factorial ≤ 3^k :=
      (pow_div_factorial_le_exp _ (Nat.cast_nonneg k) k).trans (by
        rw [← exp_one_pow]
        exact pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le k)
    have h0 : 0 ≤ C*∑ p ∈ P, (1:ℝ)/p := by positivity
    generalize C*∑ p ∈ P, (1:ℝ)/p = v at hv h0 ⊢
    have : v^k/k.factorial ≤ (1/64)^k := calc
      _ ≤ ((k:ℝ)/192)^k/k.factorial := by gcongr; linarith
      _ = (1/192)^k * ((k:ℝ)^k/k.factorial) := by rw [← mul_div_assoc, ← mul_pow]; ring
      _ ≤ (1/192)^k * 3^k := by gcongr
      _ = _ := by rw [← mul_pow]; norm_num
    rw [mul_div_assoc]
    linarith [this.trans (pow_le_of_le_one (by norm_num) (by norm_num) hk0)]
  · have hcard : (P.card:ℝ) ≤ exp z := by
      have h := card_le_card (show P ⊆ Ioc 0 ⌊exp z⌋₊ from fun p h =>
        mem_Ioc.mpr ⟨(hp p h).1.pos, Nat.le_floor (hpow ▸ (hp p h).2)⟩)
      rw [Nat.card_Ioc, Nat.sub_zero] at h
      exact (Nat.cast_le.mpr h).trans (Nat.floor_le (exp_pos _).le)
    have hz1 : 2*(1+C) ≤ exp z := (log_le_iff_le_exp (by positivity)).mp hz
    have hB : (1+C)*(1+(P.card:ℝ)) ≤ exp (z+z) := by
      rw [exp_add]
      nlinarith [mul_le_mul_of_nonneg_right hz1 (exp_pos z).le,
        mul_le_mul_of_nonneg_left (show 1+(P.card:ℝ) ≤ 2*exp z by linarith)
          (show 0 ≤ 1+C by linarith)]
    have h : 256 * ((1+C)*(1+(P.card:ℝ)))^k < sqrt x := by
      rw [← log_lt_log_iff (by positivity) (by positivity), log_mul (by norm_num) (by positivity),
        log_pow, log_sqrt hx'.le]
      have h1 := (log_le_iff_le_exp (by positivity)).mpr hB
      have h2 : z * y^2 = log x := div_mul_cancel₀ _ hy2.ne'
      nlinarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) k),
        mul_le_mul_of_nonneg_right hk (show 0 ≤ z from div_nonneg hL.le hy2.le)]
    linarith
end
