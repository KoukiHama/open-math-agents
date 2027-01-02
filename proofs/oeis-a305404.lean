import OMAStatements.S_oeis_a305404
import Mathlib

namespace A305404

open Nat

open PowerSeries in
theorem coeff_H (n k : ℕ) :
    coeff n ((X : PowerSeries ℚ) ^ k * (∏ j ∈ Finset.Icc 1 k, (1 - (j : ℚ) • X))⁻¹) =
      (stirlingSecond n k : ℚ) := by
  have h : ∀ k, (mk fun n => (stirlingSecond n k : ℚ)) *
      ∏ j ∈ Finset.Icc 1 k, (1 - (j : ℚ) • X) = X ^ k := by
    intro k
    induction k with
    | zero => ext (_|_) <;> simp
    | succ k ih =>
      have e : (mk fun n => (stirlingSecond n (k + 1) : ℚ)) * (1 - ((k + 1 : ℕ) : ℚ) • X) =
          X * mk fun n => (stirlingSecond n k : ℚ) := by
        ext (_|_) <;> simp [mul_sub, stirlingSecond_succ_succ]
      rw [Finset.prod_Icc_succ_top (by omega), mul_left_comm, e, mul_left_comm,
        mul_comm (∏ j ∈ _, _), ih]
      ring
  rw [← h, mul_assoc, PowerSeries.mul_inv_cancel _ (by simp [map_prod]), mul_one, coeff_mk]

theorem pow_eq (k n : ℕ) :
    k ^ n = ∑ j ∈ Finset.range (n + 1), stirlingSecond n j * k.descFactorial j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := Finset.sum_range_succ' (fun j => j * stirlingSecond n j * k.descFactorial j) (n + 1)
    rw [Finset.sum_range_succ, stirlingSecond_eq_zero_of_lt n.lt_succ_self] at h
    simp only [mul_zero, zero_mul, add_zero] at h
    rw [pow_succ, ih, Finset.sum_mul, Finset.sum_range_succ' _ (n + 1)]
    simp only [stirlingSecond_succ_succ, add_mul _ (stirlingSecond n _), Finset.sum_add_distrib,
      stirlingSecond_succ_zero, zero_mul, add_zero]
    rw [← h, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [descFactorial_succ]
    rcases le_or_gt j k with h | h
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [Nat.add_sub_cancel_left]
      ring
    · simp [descFactorial_of_lt h]

theorem fact_cb (n : ℕ) : (n ! : ℝ) * n.centralBinom = 2 ^ n * (2 * n - 1)‼ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : ((n : ℝ) + 1) * (n + 1).centralBinom = 2 * (2 * n + 1) * n.centralBinom :=
      mod_cast n.succ_mul_centralBinom_succ
    rw [factorial_succ, show 2 * (n + 1) - 1 = 2 * n + 1 by omega, doubleFactorial_add_one, pow_succ]
    push_cast
    linear_combination (n ! : ℝ) * h + (4 * (n : ℝ) + 2) * ih

theorem asc (m k : ℕ) : (ascPochhammer ℝ k).eval ((m : ℝ) + 1 / 2) * 2 ^ k * (2 * m - 1)‼ =
    (2 * (m + k) - 1)‼ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, pow_succ, show 2 * (m + (k + 1)) - 1 = 2 * (m + k) + 1 by omega,
      doubleFactorial_add_one]
    push_cast
    linear_combination (2 * ((m : ℝ) + k) + 1) * ih

theorem Dm (m : ℕ) : HasSum (fun k : ℕ => (k.descFactorial m : ℝ) * k.centralBinom / 6 ^ k)
    ((2 * m - 1)‼ * Real.sqrt 3) := by
  have h := ((Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (m + 1 / 2)).hasSum
    (y := 2 / 3) (by norm_num [edist_dist, ENNReal.ofReal_lt_one])).mul_left
    (((2 * m - 1)‼ : ℝ) / 3 ^ m)
  rw [← hasSum_nat_add_iff' m, Finset.sum_eq_zero fun i hi => by
    rw [descFactorial_of_lt (Finset.mem_range.1 hi)]; simp, sub_zero]
  convert h using 1
  · rfl
  · ext k
    simp only [FormalMultilinearSeries.ofScalars_apply_eq, ← Ring.multichoose_eq]
    have h1 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer ((m : ℝ) + 1 / 2) k
    rw [Polynomial.ascPochhammer_smeval_eq_eval, nsmul_eq_mul] at h1
    have h2 : (k ! : ℝ) * (k + m).descFactorial m = (k + m)! := mod_cast by
      simpa using factorial_mul_descFactorial (Nat.le_add_left m k)
    apply mul_left_cancel₀ (show (k ! : ℝ) ≠ 0 by positivity)
    rw [show (6 : ℝ) ^ (k + m) = 2 ^ (k + m) * 3 ^ (k + m) by rw [← mul_pow]; norm_num,
      ← mul_div_assoc, ← mul_assoc, h2, fact_cb, mul_div_mul_left _ _ (by positivity), add_comm k,
      ← asc, ← h1, smul_eq_mul, pow_add, div_pow]
    ring
  · norm_num [Real.inv_rpow, Real.rpow_add, ← Real.sqrt_eq_rpow]
    field_simp
    simp

end A305404

theorem OMA.solution : type_of% @OMA.S_oeis_a305404.main := by
  intro n
  have h := (hasSum_sum (s := Finset.range (n + 1)) fun j _ =>
    (A305404.Dm j).mul_left (Nat.stirlingSecond n j : ℝ)).div_const (Real.sqrt 3)
  convert h using 1
  · rfl
  · ext k
    simp only [← mul_div_assoc, ← mul_assoc, ← Finset.sum_div, ← Finset.sum_mul]
    rw [Real.rpow_add (by norm_num), Real.rpow_natCast, ← Real.sqrt_eq_rpow, ← mul_assoc, ← mul_pow,
      div_div, show (2 : ℝ) * 3 = 6 by norm_num]
    congr 2
    exact_mod_cast A305404.pow_eq k n
  · rw [eq_div_iff (by positivity)]
    simp [OMA.S_oeis_a305404.a, OMA.S_oeis_a305404.summand, A305404.coeff_H, Finset.sum_mul, mul_assoc, mul_left_comm]
