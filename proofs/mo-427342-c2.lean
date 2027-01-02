import OMAStatements.S_mo_427342_c2

open OMA.S_mo_427342_c2

theorem OMA.solution : type_of% @OMA.S_mo_427342_c2.main := by
  intro k hk
  have hk0 : k ≠ 0 := by omega
  constructor
  · have hodd : Odd (2 * k - 1) := ⟨k - 1, by omega⟩
    have hs : (2 * k - 1).succ = 2 * k := by omega
    have hc : ((2 * k - 1 : ℕ) : ℂ) = 2 * (k : ℂ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    have h := riemannZeta_neg_nat_eq_bernoulli (2 * k - 1)
    rw [hodd.neg_one_pow, neg_one_mul, ← Nat.cast_succ, hs, hc] at h
    push_cast at h
    rw [show 2 * k - 1 + 1 = 2 * k by omega] at h
    convert h using 2 <;> ring
  · have h := hasSum_zeta_nat hk0
    have hp := h.summable.tsum_pos (fun n => by positivity) 1 (by norm_num)
    rw [h.tsum_eq] at hp
    have hd : 0 < (Nat.factorial (2 * k) : ℝ) := by positivity
    have hp' := (lt_div_iff₀ hd).mp hp
    rw [zero_mul] at hp'
    have he : 0 ≤ (2 : ℝ) ^ (2 * k - 1) * Real.pi ^ (2 * k) := by positivity
    apply pos_of_mul_pos_left _ he
    convert hp' using 1 <;> ring
