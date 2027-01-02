import OMAReductions.R_wp_piltz_divisor_problem_on_bounding_delta_k_x_d_k_x_xp_k_log_x_R1

section
open Finset Real Polynomial
-- Proof of wp-piltz-divisor-problem-on-bounding-delta-k-x-d-k-x-xp-k-log-x.R1.H1
-- Credit: @Oceanswave

/-!
Proves `wp-piltz-divisor-problem-on-bounding-delta-k-x-d-k-x-xp-k-log-x.R1.H1`: lifts the integer-grid
and unit-fraction `ε = 1 / (m + 1)` asymptotic bound on `Dk k` to real `x` via explicit polynomial
and logarithmic Lipschitz estimates absorbed by `isLittleO_log_rpow_rpow_atTop`.
-/

open OMA.S_wp_piltz_divisor_problem_on_bounding_delta_k_x_d_k_x_xp_k_log_x (Dk)
open Filter Asymptotics

theorem OMA.solution :
    OMA.R_wp_piltz_divisor_problem_on_bounding_delta_k_x_d_k_x_xp_k_log_x_R1.H1 := by
  intro hdisc k hk
  obtain ⟨P, hdeg, hP⟩ := hdisc k hk
  refine ⟨P, hdeg, fun ε hε => ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  obtain ⟨C, N₀, hC⟩ := hP m
  have hk2 : (2 : ℝ) ≤ k := mod_cast hk
  set α : ℝ := ((k : ℝ) - 1) / (2 * k)
  have hα : 0 < α := div_pos (by linarith) (by linarith)
  have h0 : 0 < α + ε := by linarith
  have hmain : (fun x : ℝ => Dk k ⌊x⌋₊ - ⌊x⌋₊ * P.eval (log ⌊x⌋₊)) =O[atTop] (· ^ (α + ε)) := by
    refine .of_bound (max C 0) ?_
    filter_upwards [eventually_ge_atTop (N₀ : ℝ), eventually_ge_atTop 1] with x hx hx1
    have hN : (1 : ℝ) ≤ ⌊x⌋₊ := mod_cast (Nat.one_le_floor_iff x).2 hx1
    refine (hC _ (Nat.le_floor hx)).trans ?_
    rw [norm_of_nonneg (rpow_nonneg (by linarith) _)]
    exact mul_le_mul (le_max_left _ _) ((rpow_le_rpow_of_exponent_le hN (by linarith)).trans
      (rpow_le_rpow (by positivity) (Nat.floor_le (by linarith)) h0.le)) (by positivity) (le_max_right _ _)
  have hterm (i : ℕ) :
      (fun x : ℝ => ⌊x⌋₊ * log ⌊x⌋₊ ^ i - x * log x ^ i) =O[atTop] (· ^ (α + ε)) := by
    have h := (isLittleO_log_rpow_rpow_atTop i h0).isBigO
    simp only [rpow_natCast] at h
    refine (IsBigO.of_bound (i + 1) ?_).trans h
    filter_upwards [eventually_ge_atTop (exp 1 + 1)] with x hx
    have he := exp_pos 1
    have hx0 : 0 < x := by linarith
    have h1 := Nat.lt_floor_add_one x
    have h2 := Nat.floor_le hx0.le
    have hN : exp 1 ≤ ⌊x⌋₊ := by linarith
    have hN0 := he.trans_le hN
    have hu := (le_log_iff_exp_le hN0).2 hN
    have huv := log_le_log hN0 h2
    have hv := hu.trans huv
    have h3 : ⌊x⌋₊ * (log x - log ⌊x⌋₊) ≤ x - ⌊x⌋₊ := by
      rw [← le_div_iff₀' hN0, ← log_div hx0.ne' hN0.ne', sub_div, div_self hN0.ne']
      exact log_le_sub_one_of_pos (div_pos hx0 hN0)
    have h4 := (le_abs_self _).trans (abs_pow_sub_pow_le (log x) (log ⌊x⌋₊) (n := i))
    rw [abs_of_nonneg (sub_nonneg.2 huv), abs_of_nonneg (by linarith : 0 ≤ log x),
      abs_of_nonneg (by linarith : 0 ≤ log ⌊x⌋₊), max_eq_left huv] at h4
    have h5 : ⌊x⌋₊ * (log x ^ i - log ⌊x⌋₊ ^ i) ≤ 1 * (i * log x ^ i) :=
      calc _ ≤ ⌊x⌋₊ * ((log x - log ⌊x⌋₊) * i * log x ^ (i - 1)) :=
            mul_le_mul_of_nonneg_left h4 hN0.le
        _ = (⌊x⌋₊ * (log x - log ⌊x⌋₊)) * (i * log x ^ (i - 1)) := by ring
        _ ≤ _ := mul_le_mul (by linarith) (by gcongr; omega) (by positivity) zero_le_one
    have h6 : (x - ⌊x⌋₊) * log x ^ i ≤ 1 * log x ^ i := by gcongr; linarith
    rw [norm_of_nonpos (sub_nonpos.2 (by gcongr)), norm_of_nonneg (by positivity)]
    linarith
  refine (hmain.add (IsBigO.fun_sum fun i (_ : i ∈ range (P.natDegree + 1)) =>
    (hterm i).const_mul_left (P.coeff i))).congr_left fun x => ?_
  have h : Dk k x = Dk k ⌊x⌋₊ := by simp [Dk]
  simp only [h, eval_eq_sum_range, mul_sub, sum_sub_distrib, mul_sum, mul_left_comm (P.coeff _)]
  ring

end
