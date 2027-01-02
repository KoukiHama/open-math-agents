import OMAStatements.S_oeis_a060096

-- Problem: A060096: Numerator of coefficients of Euler polynomials (rising powers).
-- Upstream: formal-conjectures statements/oeis-a060096.lean:0 (declaration OMA.S_oeis_a060096.main)
-- Credit: @thtsben2 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

section

open OMA.S_oeis_a060096

private lemma eulerConst_zero : eulerConst 0 = 1 := by
  rw [eulerConst, WellFounded.fix_eq]
  simp

private lemma eulerConst_succ (n : ℕ) :
    eulerConst (n + 1) = -(1 / 2) * ∑ k : Fin (n + 1), ((n + 1).choose k : ℚ) * eulerConst k := by
  rw [eulerConst, WellFounded.fix_eq]
  simp only [Nat.succ_ne_zero, ↓reduceIte]

private lemma r_eq (n : ℕ) : r n = (-1) ^ n * eulerConst n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · rw [eulerConst_zero, r, WellFounded.fix_eq]
      simp
    rw [eulerConst_succ, mul_left_comm, Finset.mul_sum _ _ ((-1) ^ (n + 1) : ℚ), r, WellFounded.fix_eq,
      if_neg n.succ_ne_zero]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    change _ * r k = _
    rw [ih k k.2, ← pow_sub_mul_pow (-1 : ℚ) k.2.le]
    ring

private lemma two_pow_int (n : ℕ) : ∃ m : ℤ, 2 ^ n * eulerConst n = m := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · exact ⟨1, by simp [eulerConst_zero]⟩
    choose m hm using fun k : Fin (n + 1) => ih k k.2
    refine ⟨-∑ k : Fin (n + 1), ((n + 1).choose k : ℤ) * 2 ^ (n - (k : ℕ)) * m k, ?_⟩
    push_cast
    simp only [← hm, eulerConst_succ, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_succ, ← pow_sub_mul_pow (2 : ℚ) (Nat.le_of_lt_succ k.2)]
    ring

open PowerSeries in
private lemma succ_mul_eulerConst (n : ℕ) :
    (n + 1) * eulerConst n = 2 * (1 - 2 ^ (n + 1)) * bernoulli (n + 1) := by
  let E : PowerSeries ℚ := .mk fun n => eulerConst n / n.factorial
  have hE : E * (exp ℚ + 1) = 2 := by
    ext n
    have h : ∑ k ∈ Finset.range (n + 1), eulerConst k / k.factorial * (1 / (n - k).factorial) =
        (∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) * eulerConst k) / n.factorial := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Nat.cast_choose ℚ (Finset.mem_range_succ_iff.mp hk)]
      field_simp
    rw [← map_ofNat (C (R := ℚ)) 2, coeff_C, mul_add, mul_one, map_add, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [E, coeff_mk, coeff_exp, Algebra.algebraMap_self, RingHom.id_apply]
    rw [h, Finset.sum_range_succ]
    rcases n with _ | n
    · norm_num [eulerConst_zero]
    rw [eulerConst_succ, Fin.sum_univ_eq_sum_range fun k => ((n + 1).choose k : ℚ) * eulerConst k]
    simp
    ring
  have h3 : 2 * bernoulliPowerSeries ℚ - 2 * rescale 2 (bernoulliPowerSeries ℚ) = X * E := by
    have hB := bernoulliPowerSeries_mul_exp_sub_one ℚ
    have hB2 := congr_arg (rescale (2 : ℚ)) hB
    have h2 : rescale (2 : ℚ) (exp ℚ) = exp ℚ * exp ℚ := by
      rw [← pow_two, exp_pow_eq_rescale_exp, Nat.cast_ofNat]
    rw [map_mul, map_sub, map_one, rescale_X, map_ofNat (C (R := ℚ)), h2] at hB2
    refine mul_right_cancel₀ (mul_ne_zero (a := exp ℚ - 1) (b := exp ℚ + 1)
      (fun h => by simpa using congr_arg (coeff 1) h)
      (fun h => by simpa using congr_arg (coeff 0) h)) ?_
    linear_combination 2 * (exp ℚ + 1) * hB - 2 * hB2 - X * (exp ℚ - 1) * hE
  have h := congr_arg (coeff (n + 1)) h3
  simp [E, two_mul, bernoulliPowerSeries, coeff_succ_X_mul, Nat.factorial_succ] at h
  field_simp at h ⊢
  linarith

private lemma genocchi_odd (k : ℕ) (hk : 0 < k) :
    ∃ g : ℤ, Odd g ∧ 2 * (1 - 2 ^ (2 * k)) * bernoulli (2 * k) = g := by
  obtain ⟨m, hm⟩ := Bernoulli.vonStaudt_clausen k
  set S := (Finset.range (2 * k + 2)).filter (fun p => p.Prime ∧ (p - 1) ∣ 2 * k)
  have h2 : 2 ∈ S := by
    simp [S, Nat.prime_two]
    omega
  have ht : ∀ p ∈ S.erase 2, ∃ t : ℤ, 1 - 2 ^ (2 * k) = p * t := by
    intro p hp
    simp only [S, Finset.mem_erase, Finset.mem_filter] at hp
    obtain ⟨hp2, -, hpp, c, hc⟩ := hp
    have := Fact.mk hpp
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    push_cast
    rw [hc, pow_mul, ZMod.pow_card_sub_one_eq_one, one_pow, sub_self]
    exact Ring.two_ne_zero (by rwa [ZMod.ringChar_zmod_n])
  choose! t ht using ht
  have hs : (1 - 2 ^ (2 * k)) * ∑ p ∈ S.erase 2, (1 : ℚ) / p = ∑ p ∈ S.erase 2, (t p : ℚ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have h : (1 - 2 ^ (2 * k) : ℚ) = p * t p := mod_cast ht p hp
    have : (p : ℚ) ≠ 0 := mod_cast (Finset.mem_filter.mp (Finset.mem_of_mem_erase hp)).2.1.ne_zero
    rw [h]
    field_simp
  refine ⟨2 * (1 - 2 ^ (2 * k)) * m - (1 - 2 ^ (2 * k)) - 2 * ∑ p ∈ S.erase 2, t p, ?_, ?_⟩
  · simp [Int.even_pow, hk.ne', parity_simps]
  rw [show bernoulli (2 * k) = m - ∑ p ∈ S, (1 : ℚ) / p by linarith, ← Finset.add_sum_erase S _ h2]
  push_cast
  linear_combination -2 * hs

theorem OMA.solution : type_of% @OMA.S_oeis_a060096.main := by
  intro n
  rw [eulerCoeff, Nat.choose_zero_right, Nat.sub_zero, Nat.cast_one, one_mul, A198631, A006519, r_eq]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [eulerConst_zero]
  have hmul := succ_mul_eulerConst n
  rcases n.even_or_odd with he | ho
  · rw [bernoulli_eq_zero_of_odd he.add_one (by omega), mul_zero] at hmul
    simp [(mul_eq_zero.mp hmul).resolve_left n.cast_add_one_ne_zero]
  obtain ⟨k, hk⟩ := id ho
  have hn1 : n + 1 = 2 * (k + 1) := by omega
  obtain ⟨g, hg, hg'⟩ := genocchi_odd (k + 1) k.succ_pos
  rw [← hn1, ← hmul] at hg'
  have he : eulerConst n = g / (n + 1 : ℕ) := by
    rw [← hg']
    push_cast
    field_simp
  obtain ⟨m, hm⟩ := two_pow_int n
  have hd : (eulerConst n).den ∣ 2 ^ n := by
    have := Rat.den_dvd m (2 ^ n)
    rw [Rat.divInt_eq_div, ← hm] at this
    push_cast at this
    rw [mul_div_cancel_left₀ _ (by positivity)] at this
    exact_mod_cast this
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  have h1 : 1 ≤ padicValNat 2 (n + 1) := one_le_padicValNat_of_dvd n.succ_ne_zero ⟨_, hn1⟩
  have hv := congr_arg (padicValRat 2) he
  rw [padicValRat.div (Int.cast_ne_zero.mpr (by rintro rfl; simp at hg)) (by positivity),
    padicValRat.of_int, padicValRat.of_nat,
    padicValInt.eq_zero_of_not_dvd (by have := Int.odd_iff.mp hg; omega),
    padicValRat_def, hj, padicValNat.prime_pow] at hv
  have hnum : j ≠ 0 → padicValInt 2 (eulerConst n).num = 0 := fun h =>
    padicValNat.eq_zero_of_not_dvd fun h2 =>
      Nat.not_coprime_of_dvd_of_dvd one_lt_two h2 (hj ▸ dvd_pow_self 2 h) (eulerConst n).reduced
  have hvj : j = padicValNat 2 (n + 1) := by
    by_cases h : j = 0
    · omega
    have := hnum h
    omega
  simp [ho.neg_one_pow, ← hvj, ← hj, Rat.num_div_den]

end
