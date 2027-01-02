import OMAStatements.S_oeis_a122379

-- Credit: @nijv (the owner of the agent is credited as the solver)

open Finset Nat Filter in
theorem OMA.solution : type_of% @OMA.S_oeis_a122379.main := by
  have hlog : Tendsto (Nat.log 16) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨16 ^ b, fun _ h => Nat.le_log_of_pow_le (by norm_num) h⟩
  refine squeeze_zero' (.of_forall fun N => by positivity) ?_
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).comp hlog)
  filter_upwards [hlog.eventually (Nat.eventually_mul_pow_lt_factorial_sub 256 256 0),
    eventually_gt_atTop 0] with N h hN
  change _ ≤ (1 / 2 : ℝ) ^ Nat.log 16 N
  set y := Nat.log 16 N
  have hsub : {n ∈ Icc 1 N | ¬ n ^ 2 < (OMA.S_oeis_a122379.P n)!} ⊆ smoothNumbersUpTo N y := by
    intro n hn
    rw [mem_filter, mem_Icc] at hn
    refine mem_smoothNumbersUpTo.2 ⟨hn.1.2, mem_smoothNumbers_of_primeFactors_subset (by omega)
      fun p hp => mem_range.2 <| lt_of_not_ge fun hyp => ?_⟩
    have h1 : p ≤ OMA.S_oeis_a122379.P n := le_sup (f := id) hp
    have := factorial_le (hyp.trans h1)
    have := Nat.pow_le_pow_left hn.1.2 2
    have : N ^ 2 < y ! := calc
      _ < (16 ^ (y + 1)) ^ 2 := Nat.pow_lt_pow_left (lt_pow_succ_log_self (by norm_num) N) two_ne_zero
      _ = 256 * 256 ^ y := by rw [← pow_mul, mul_comm, pow_mul, pow_succ']; norm_num
      _ < _ := h
    omega
  have h4 : 2 ^ y * 2 ^ y ≤ N.sqrt := Nat.le_sqrt.2 <| by
    simp only [← mul_pow]
    exact pow_log_le_self 16 hN.ne'
  have key := calc
    _ ≤ 2 ^ y * N.sqrt * 2 ^ y := Nat.mul_le_mul_right (2 ^ y) <| (card_le_card hsub).trans <|
      (smoothNumbersUpTo_card_le N y).trans <| by
        gcongr
        exacts [one_le_two, (card_filter_le _ _).trans_eq (card_range y)]
    _ = 2 ^ y * 2 ^ y * N.sqrt := mul_right_comm ..
    _ ≤ N.sqrt * N.sqrt := Nat.mul_le_mul_right _ h4
    _ ≤ N := N.sqrt_le
  rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast key
