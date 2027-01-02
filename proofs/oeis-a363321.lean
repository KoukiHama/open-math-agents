import OMAStatements.S_oeis_a363321

namespace A363321Aux
open OMA.S_oeis_a363321 Finset

lemma tau {m : ℕ} (hm : m ≠ 0) : #m.divisors ^ 3 ≤ 48 ^ 8 * m := by
  have h : ∏ p ∈ m.primeFactors, (if p < 8 then 48 else 1) ≤ 48 ^ 8 := by
    rw [prod_ite, prod_const, prod_const_one, mul_one]
    exact Nat.pow_le_pow_right (by norm_num) ((card_le_card (t := range 8)
      fun x hx => mem_range.2 (mem_filter.1 hx).2).trans_eq (card_range 8))
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hm, Finsupp.prod, Nat.support_factorization]
  refine le_trans ?_ (Nat.mul_le_mul_right _ h)
  rw [Nat.card_divisors hm, ← prod_pow, ← prod_mul_distrib]
  refine prod_le_prod' fun p hp => ?_
  have h2 := (Nat.prime_of_mem_primeFactors hp).two_le
  split_ifs
  · refine (Nat.pow_succ_le_ascFactorial _ 3).trans (le_trans ?_
      (Nat.mul_le_mul_left 48 (Nat.pow_le_pow_left h2 _)))
    rw [Nat.ascFactorial_eq_factorial_mul_choose]
    have := Nat.choose_le_two_pow (m.factorization p + 3) 3
    rw [pow_add] at this
    exact (Nat.mul_le_mul_left 6 this).trans (by omega)
  · rw [one_mul]
    refine (Nat.pow_le_pow_left Nat.lt_two_pow_self 3).trans ?_
    rw [← pow_mul, mul_comm, pow_mul]
    exact Nat.pow_le_pow_left (by omega) _

lemma lower (n : ℕ) : n * n ≤ 16 * A005728 n := by
  have h1 : n * n ≤ 2 * ∑ m ∈ Ioc 0 n, m := by
    induction n with
    | zero => simp
    | succ k ih => rw [sum_Ioc_succ_top k.zero_le]; linarith
  have h : ∑ m ∈ Ioc 0 n, m = ∑ d ∈ Ioc 0 n, d.totient * (n / d) :=
    (sum_congr rfl fun m _ => (ArithmeticFunction.coe_mul_zeta_apply.trans m.sum_totient).symm).trans
      (ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum ⟨Nat.totient, Nat.totient_zero⟩ n)
  have h2 : ∑ d ∈ Ioc 0 n, d.totient * (n / d) ≤
      ∑ d ∈ Ioc 0 n, (4 * d.totient + if d ∈ Ioc 0 (n / 4) then n else 0) :=
    sum_le_sum fun d hd => by
      split_ifs with h
      · exact le_add_left ((Nat.mul_le_mul_right _ d.totient_le).trans (Nat.mul_div_le n d))
      · have : n / d ≤ 4 := Nat.div_le_of_le_mul (by simp at h hd; omega)
        exact (Nat.mul_le_mul_left _ this).trans (by omega)
  rw [sum_add_distrib, ← mul_sum, sum_ite_mem, sum_const, smul_eq_mul] at h2
  have h3 : ∑ d ∈ Ioc 0 n, d.totient ≤ A005728 n := by
    refine (sum_le_sum (g := fun d => #{x ∈ fareySet n | x.den = d}) fun d hd => ?_).trans
      (((sum_card_fiberwise_eq_card_filter _ _ _).trans_le (card_filter_le _ _)).trans_eq
        (length_sort _).symm)
    rw [mem_Ioc] at hd
    refine card_le_card_of_injOn (fun p : ℕ => (p : ℚ) / d) (fun p hp => ?_) fun p _ q _ h => ?_
    · rw [mem_coe, mem_filter, mem_range] at hp
      refine mem_filter.2 ⟨mem_biUnion.2 ⟨d, mem_Icc.2 ⟨hd.1, hd.2⟩,
        mem_image_of_mem _ (mem_range.2 (by omega))⟩, ?_⟩
      have := Rat.den_div_eq_of_coprime (a := p) (b := d) (by omega) (by simpa using hp.2.symm)
      push_cast at this
      exact_mod_cast this
    · rw [div_left_inj' (Nat.cast_ne_zero.2 (by omega))] at h
      exact_mod_cast h
  have := (card_le_card (inter_subset_right (s₁ := Ioc 0 n) (s₂ := Ioc 0 (n / 4)))).trans_eq
    (Nat.card_Ioc _ _)
  have := Nat.mul_le_mul_right n this
  have := Nat.mul_le_mul_right n (Nat.div_mul_le_self n 4)
  rw [Nat.sub_zero] at *
  linarith

lemma den_dvd (p q : ℕ) : ((p : ℚ) / q).den ∣ q := by
  have := Rat.den_dvd p q
  rw [← Rat.intCast_div_eq_divInt] at this
  push_cast at this
  exact_mod_cast this

lemma upper (n : ℕ) (hM : A005728 n - 1 ≠ 0) :
    a n ≤ #(A005728 n - 1).divisors * (n + 1) := by
  have hc : ((farey n).length : ℚ) - 1 = (A005728 n - 1 : ℕ) := by
    rw [Nat.cast_pred (show 0 < A005728 n by omega)]; rfl
  refine (card_le_card_of_injOn (t := image₂ (fun (d : ℕ) (p : ℤ) => (p : ℚ) / d)
      (A005728 n - 1).divisors (Icc 0 (n : ℤ))) (fun i : ℕ => (i : ℚ) / (A005728 n - 1 : ℕ))
    (fun i hi => ?_) fun i _ j _ h => ?_).trans ((card_image₂_le _ _ _).trans_eq (by simp))
  · rw [mem_coe, mem_filter, hc] at hi
    obtain ⟨q, hq, hx⟩ := mem_biUnion.1 ((mem_sort _).1 (List.mem_of_getElem? hi.2))
    obtain ⟨p, hp, hpq⟩ := mem_image.1 hx
    rw [mem_Icc] at hq
    rw [mem_range] at hp
    have h1 := den_dvd i (A005728 n - 1)
    have h2 := hpq ▸ den_dvd p q
    have h3 : (p : ℚ) / q ≤ 1 :=
      div_le_one_of_le₀ (Nat.cast_le.2 (by omega)) q.cast_nonneg
    rw [hpq] at h3
    have h4 := Rat.num_le_denom_iff.2 h3
    have h5 := Nat.le_of_dvd (by omega) h2
    exact mem_image₂.2 ⟨_, Nat.mem_divisors.2 ⟨h1, hM⟩, _,
      mem_Icc.2 ⟨Rat.num_nonneg.2 (by positivity), by omega⟩, Rat.num_div_den _⟩
  · rw [div_left_inj' (Nat.cast_ne_zero.2 hM)] at h
    exact_mod_cast h

end A363321Aux

open OMA.S_oeis_a363321 in
theorem OMA.solution : type_of% @OMA.S_oeis_a363321.main := by
  have h : Filter.Tendsto (fun n => ((a n : ℝ) / A005728 n) ^ 3) Filter.atTop (nhds 0) := by
    refine squeeze_zero' (Filter.Eventually.of_forall fun n => by positivity)
      ((Filter.eventually_ge_atTop 8).mono fun n hn => ?_)
      (tendsto_const_div_atTop_nhds_zero_nat (48 ^ 8 * 2048))
    have hl := A363321Aux.lower n
    have := Nat.mul_le_mul hn hn
    have hM : A005728 n - 1 ≠ 0 := by omega
    have hu := A363321Aux.upper n hM
    have ht := (A363321Aux.tau hM).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    generalize (A005728 n - 1).divisors.card = t at hu ht
    have hL : (0 : ℝ) < A005728 n := Nat.cast_pos.2 (by omega)
    rw [div_pow, div_le_div_iff₀ (pow_pos hL 3) (Nat.cast_pos.2 (by omega))]
    have key : a n ^ 3 * n ≤ 48 ^ 8 * 2048 * A005728 n ^ 3 := calc
      _ ≤ (t * (n + 1)) ^ 3 * n := by gcongr
      _ = t ^ 3 * ((n + 1) ^ 3 * n) := by ring
      _ ≤ 48 ^ 8 * A005728 n * ((2 * n) ^ 3 * n) := by gcongr; omega
      _ = 48 ^ 8 * 8 * A005728 n * (n * n) ^ 2 := by ring
      _ ≤ 48 ^ 8 * 8 * A005728 n * (16 * A005728 n) ^ 2 := by gcongr
      _ = _ := by ring
    exact_mod_cast key
  have := h.rpow_const (p := (3 : ℕ)⁻¹) (Or.inr (by positivity))
  rw [Real.zero_rpow (by positivity)] at this
  exact this.congr fun n => Real.pow_rpow_inv_natCast (by positivity) three_ne_zero
