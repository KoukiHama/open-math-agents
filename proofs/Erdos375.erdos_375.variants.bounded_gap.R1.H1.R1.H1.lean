import OMAReductions.R_Erdos375_erdos_375_variants_bounded_gap_R1_H1_R1

/- Mertens' first theorem, derived here through the von Mangoldt function. The overall argument follows the
earlier merged proof, whose Mertens bound was adapted from the merged Erdős 377 and 1100 proofs. -/

section
open Real Finset Filter
open ArithmeticFunction hiding log

theorem OMA.solution : OMA.R_Erdos375_erdos_375_variants_bounded_gap_R1_H1_R1.H1 := by
  have key : ∀ M : ℕ, 0 < M → log M - 1 ≤ ∑ n ∈ Ioc 0 M, Λ n / n ∧
      ∑ n ∈ Ioc 0 M, Λ n / n ≤ log M + (log 4 + 4) := by
    intro M hM
    have hf : ∑ n ∈ Ioc 0 M, Λ n * (M / n : ℕ) = log M.factorial := by
      rw [← sum_Ioc_mul_zeta_eq_sum, vonMangoldt_mul_zeta, ← prod_Ico_id_eq_factorial,
        Nat.cast_prod, log_prod fun x hx => Nat.cast_ne_zero.2 (by simp at hx; omega)]
      rfl
    have hb : ∀ n ∈ Ioc 0 M, Λ n * (M / n : ℕ) ≤ M * (Λ n / n) ∧
        M * (Λ n / n) ≤ Λ n * (M / n : ℕ) + Λ n := by
      intro n _
      have h := Nat.sub_one_lt_floor ((M:ℝ) / n)
      rw [Nat.floor_div_eq_div] at h
      have h0 : 0 ≤ Λ n := vonMangoldt_nonneg
      rw [mul_div_left_comm]
      exact ⟨mul_le_mul_of_nonneg_left Nat.cast_div_le h0, by nlinarith⟩
    have h1 := sum_le_sum fun n hn => (hb n hn).1
    have h2 := sum_le_sum fun n hn => (hb n hn).2
    simp only [sum_add_distrib, ← mul_sum, hf] at h1 h2
    have h3 := Chebyshev.psi_le_const_mul_self M.cast_nonneg
    rw [Chebyshev.psi, Nat.floor_natCast] at h3
    have h4 := log_le_log (by positivity) (show (M.factorial : ℝ) ≤ M^M by exact_mod_cast M.factorial_le_pow)
    rw [log_pow] at h4
    have h5 := Stirling.le_log_factorial_stirling hM.ne'
    have h6 := log_natCast_nonneg M
    have h7 : 0 ≤ log (2*π) := log_nonneg (by linarith [pi_gt_three])
    constructor <;> apply le_of_mul_le_mul_left _ (Nat.cast_pos.2 hM : (0:ℝ) < M) <;> linarith
  have hs := vonMangoldt.summable_residueClass_non_primes_div (0 : ZMod 1)
  rw [show vonMangoldt.residueClass (0 : ZMod 1) = Λ from
    funext fun n => Set.indicator_of_mem (by exact Subsingleton.elim _ _) _] at hs
  refine ⟨1/504, by norm_num, ?_⟩
  filter_upwards [(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    (2 * (log 4 + 5 + ∑' n : ℕ, (if n.Prime then 0 else Λ n) / n)), eventually_gt_atTop 1] with N hL hN
  change 2 * _ ≤ log N at hL
  have h1 := (key (N^251) (by positivity)).2
  have h2 := (key (N^252) (by positivity)).1
  rw [← sum_Ioc_consecutive _ (Nat.zero_le _) (Nat.pow_le_pow_right hN.le (by omega : 251 ≤ 252))] at h2
  push_cast [log_pow] at h1 h2
  have h3 : ∑ n ∈ Ioc (N^251) (N^252), Λ n / n ≤
      252 * log N * ∑ p ∈ (Ioc (N^251) (N^252)).filter Nat.Prime, 1/(p:ℝ) +
      ∑ n ∈ Ioc (N^251) (N^252), (if n.Prime then 0 else Λ n) / n := by
    rw [mul_sum, sum_filter, ← sum_add_distrib]
    refine sum_le_sum fun n hn => ?_
    split_ifs with h
    · have := log_le_log (Nat.cast_pos.2 h.pos)
        (Nat.cast_le.2 (mem_Ioc.1 hn).2 : (n:ℝ) ≤ (N^252 : ℕ))
      rw [Nat.cast_pow, log_pow] at this
      rw [zero_div, add_zero, mul_one_div, vonMangoldt_apply_prime h]
      exact div_le_div_of_nonneg_right this n.cast_nonneg
    · rw [zero_add]
  have h4 := hs.sum_le_tsum (Ioc (N^251) (N^252)) fun n _ => by
    positivity [vonMangoldt_nonneg (n := n)]
  have h5 := log_pos (Nat.one_lt_cast.2 hN : (1:ℝ) < N)
  apply le_of_mul_le_mul_left (a := 252 * log N) _ (by positivity)
  linarith

end
