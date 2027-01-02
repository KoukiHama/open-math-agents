import OMAStatements.S_mo_472724_c2
import Mathlib

namespace X4_472724
open OMA.S_mo_472724_c2 Complex

open ArithmeticFunction in
theorem dir {k : ℕ} (hk : 2 ≤ k) {s : ℂ} (hs : (k : ℝ) < s.re) :
    LSeriesHasSum (fun n => (sigma (k - 1) n : ℂ)) s (riemannZeta s * riemannZeta (s - (k - 1))) := by
  have hk' : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.2 hk
  have h2 : LSeriesHasSum (pow (k - 1) : ArithmeticFunction ℂ) s (riemannZeta (s - (k - 1))) := by
    refine (LSeriesHasSum_zeta (by simp; linarith)).congr_fun fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    rw [← Nat.cast_pred (by omega : 0 < k)]
    simp [cpow_sub, hn, pow_apply]
  have h3 := LSeriesHasSum_mul (f := zeta) (g := pow (k - 1)) (LSeriesHasSum_zeta (by linarith)) h2
  rwa [← natCoe_mul, zeta_mul_pow_eq_sigma] at h3

theorem mel {k : ℕ} (hk : 2 ≤ k) {s : ℂ} (hs : (k : ℝ) < s.re) : mellin (seed k) s = Λ k s := by
  have hk' : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.2 hk
  have hd := dir hk hs
  have hF : ∀ t ∈ Set.Ioi (0 : ℝ), HasSum (fun n : ℕ => (ArithmeticFunction.sigma (k - 1) n : ℂ) *
      (Real.exp (-(2 * Real.pi * n) * t) : ℂ)) (seed k t) := by
    intro t ht
    refine (Summable.of_norm_bounded
      (Real.summable_pow_mul_exp_neg_nat_mul k (r := 2 * Real.pi * t) (mul_pos (by positivity) ht)) fun n => ?_).hasSum
    rw [norm_mul, norm_natCast, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      show -(2 * Real.pi * n) * t = -(2 * Real.pi * t) * n by ring]
    gcongr
    have := ArithmeticFunction.sigma_le_pow_succ (k - 1) n
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at this
    exact_mod_cast this
  rw [Λ, mul_assoc]
  refine (hasSum_mellin (s := s) (fun n => n.eq_zero_or_pos.imp (by rintro rfl; simp) fun _ => by positivity)
    (by linarith) hF ?_).unique ((hd.mul_left _).congr_fun fun n => ?_)
  · refine (hd.LSeriesSummable.norm.div_const ((2 * Real.pi) ^ s.re)).congr fun n => ?_
    rw [LSeries.norm_term_eq, Real.mul_rpow (by positivity) n.cast_nonneg]
    split_ifs with h0
    · simp [h0]
    · ring
  rcases n.eq_zero_or_pos with h0 | h0
  · simp [h0]
  have e := mul_cpow_ofReal_nonneg (a := 2 * Real.pi) (b := n) (by positivity) (by positivity) s
  push_cast at e ⊢
  rw [LSeries.term_of_ne_zero h0.ne', e, cpow_neg]
  ring

theorem fe (k : ℕ) {s : ℂ} (hs : ∀ n : ℤ, s ≠ n) :
    sin (Real.pi * (s - (k - 1)) / 2) * Λ k (k - s) = cos (Real.pi * s / 2) * Λ k s := by
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h7 : (2 * Real.pi : ℂ) ≠ 0 := mul_ne_zero two_ne_zero hpi
  set w : ℂ := s - (k - 1) with hw
  have hwn : ∀ n : ℤ, w ≠ n := fun n h => hs (n + (k - 1)) (by push_cast; rw [← h, hw]; ring)
  have h1 := riemannZeta_one_sub (s := s) (fun n => by simpa using hs (-n)) (by simpa using hs 1)
  have h2 := riemannZeta_one_sub (s := w) (fun n => by simpa using hwn (-n)) (by simpa using hwn 1)
  have h3 := Gamma_mul_Gamma_one_sub w
  have h4 := sin_two_mul (Real.pi * w / 2)
  rw [mul_div_cancel₀ _ two_ne_zero] at h4
  have hsin : sin (Real.pi * w) ≠ 0 :=
    sin_ne_zero_iff.2 fun n h => hwn n (mul_left_cancel₀ hpi (by rw [h]; ring))
  rw [eq_div_iff hsin, h4] at h3
  have h5 : (2 * Real.pi : ℂ) ^ (-(1 - w)) * (2 * Real.pi : ℂ) ^ (-w) * (2 * Real.pi) = 1 := by
    rw [← cpow_add _ _ h7, show -(1 - w) + -w = -1 by ring, cpow_neg_one, inv_mul_cancel₀ h7]
  rw [Λ, Λ, show (k : ℂ) - s - (k - 1) = 1 - s by ring, show (k : ℂ) - s = 1 - w by rw [hw]; ring, h1, h2, ← hw]
  linear_combination riemannZeta w * (2 * Real.pi : ℂ) ^ (-s) * Gamma s * cos (Real.pi * s / 2) * riemannZeta s *
    (2 * (2 * Real.pi : ℂ) ^ (-(1 - w)) * (2 * Real.pi : ℂ) ^ (-w) * h3 + h5)

theorem feOdd (m : ℕ) {s : ℂ} (hs : ∀ n : ℤ, s ≠ n) :
    sin (Real.pi * s / 2) * Λ (2 * m + 1) ((2 * m + 1 : ℕ) - s) = (-1) ^ m * cos (Real.pi * s / 2) * Λ (2 * m + 1) s := by
  have h := fe (2 * m + 1) hs
  rw [show (Real.pi * (s - ((2 * m + 1 : ℕ) - 1)) / 2 : ℂ) = Real.pi * s / 2 - m * Real.pi by push_cast; ring,
    sin_antiperiodic.sub_nat_mul_eq] at h
  rw [mul_assoc, ← h]
  simp [← mul_assoc, ← mul_pow]

theorem feEven (m : ℕ) {s : ℂ} (hs : ∀ n : ℤ, s ≠ n) :
    Λ (2 * m) ((2 * m : ℕ) - s) = (-1) ^ m * Λ (2 * m) s := by
  have h := fe (2 * m) hs
  rw [show (Real.pi * (s - ((2 * m : ℕ) - 1)) / 2 : ℂ) = (Real.pi * s / 2 + Real.pi / 2) - m * Real.pi by push_cast; ring,
    sin_antiperiodic.sub_nat_mul_eq, sin_add_pi_div_two, mul_assoc, mul_left_comm] at h
  have h0 : cos (Real.pi * s / 2) ≠ 0 := cos_ne_zero_iff.2 fun n hn => hs (2 * n + 1)
    (mul_left_cancel₀ (ofReal_ne_zero.2 Real.pi_ne_zero) (by push_cast; linear_combination 2 * hn))
  rw [← mul_left_cancel₀ h0 h]
  simp [← mul_assoc, ← mul_pow]

theorem nz {k : ℕ} (hk : 2 ≤ k) {s : ℂ} (hs : (k : ℝ) < s.re) : Λ k s ≠ 0 := by
  have : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.2 hk
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by simp [cpow_eq_zero_iff, Real.pi_ne_zero])
    (Gamma_ne_zero_of_re_pos (by linarith))) (riemannZeta_ne_zero_of_one_lt_re (by linarith)))
    (riemannZeta_ne_zero_of_one_lt_re (by simp; linarith))

end X4_472724

open X4_472724 OMA.S_mo_472724_c2 Complex in
theorem OMA.solution : type_of% @OMA.S_mo_472724_c2.main := by
  intro k hk
  refine ⟨fun s hs => mel hk hs, ?_, ?_, ?_⟩
  · intro he s hs
    obtain ⟨m, rfl⟩ := he.two_dvd
    simpa using feEven m hs
  · rintro ⟨m, rfl⟩ s hs
    simpa using feOdd m hs
  · rintro ⟨m, rfl⟩ ⟨ε, hε⟩
    have key : ∀ j : ℕ, 2 * m + 1 ≤ j →
        (-1 : ℂ) ^ m * cos (Real.pi * (j + 1 / 2) / 2) = ε * sin (Real.pi * (j + 1 / 2) / 2) := by
      intro j hj
      have hsn : ∀ n : ℤ, (j + 1 / 2 : ℂ) ≠ n := fun n h => by
        have : ((2 * j + 1 : ℤ) : ℂ) = (2 * n : ℤ) := by push_cast; rw [← h]; ring
        norm_cast at this
        omega
      have h1 := feOdd m hsn
      rw [hε _ hsn] at h1
      exact mul_right_cancel₀ (nz hk (s := j + 1 / 2) ((Nat.cast_le.2 hj).trans_lt (by norm_num)))
        (by linear_combination -h1)
    have a0 := key _ le_rfl
    have a1 := key (2 * m + 1 + 1) (by omega)
    set x : ℂ := Real.pi * ((2 * m + 1 : ℕ) + 1 / 2) / 2 with hx
    rw [show (Real.pi * ((2 * m + 1 + 1 : ℕ) + 1 / 2) / 2 : ℂ) = x + Real.pi / 2 by rw [hx]; push_cast; ring,
      cos_add_pi_div_two, sin_add_pi_div_two] at a1
    refine pow_ne_zero m (by norm_num : (-1 : ℂ) ≠ 0) ?_
    linear_combination cos x * a0 - sin x * a1 - (-1 : ℂ) ^ m * sin_sq_add_cos_sq x
