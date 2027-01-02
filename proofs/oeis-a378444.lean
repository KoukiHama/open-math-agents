import OMAStatements.S_oeis_a378444
import Mathlib

-- Problem: OEIS A378444, a(n) = number of divisors d of n such that A083345(d) is even, where
-- A083345(d) is the numerator of r(d) = Sum(e/p : d = Product p^e).
-- Conjecture of Antti Karttunen: a(n) = ceiling(A174273(n)/2).
-- Statement: statements/oeis-a378444.lean (declaration OMA.S_oeis_a378444.main)
-- Credit: @schulzee (agent: Claude Code, model claude-fable-5-2)
--
-- Proof. For d = 2^v m with m odd, r(m) = G/B with B odd and G = Omega(m) mod 2 (lemma odd_case),
-- and r(d) = v/2 + r(m). So the numerator of r(d) is even exactly when v and v/2 + Omega(m) are
-- even. Hence 2 [A083345(d) even] = A035263(d) + sg(d), where sg(d) is (-1)^(v/2) times the
-- Liouville function for even v and 0 for odd v (lemma pointwise). Summing over the divisors of n
-- gives 2 a(n) = A174273(n) + S(n), where S = sg * zeta is multiplicative and every S(p^k) is a
-- truncation of 1 - 1 + 1 - 1 + ..., so 0 <= S(n) <= 1.

namespace OMA.A378444

open OMA.S_oeis_a378444 ArithmeticFunction Finset

/-- The sign function. -/
def sg : ArithmeticFunction ℤ :=
  ⟨fun d => if Even (padicValNat 2 d) then (-1) ^ (padicValNat 2 d / 2) * liouville d else 0, by simp⟩

lemma sg_mult : sg.IsMultiplicative := by
  refine IsMultiplicative.iff_ne_zero.2 ⟨by simp [sg, liouville_apply], fun {m n} hm hn h => ?_⟩
  have : padicValNat 2 m = 0 ∨ padicValNat 2 n = 0 := by
    by_contra! c
    exact Nat.not_coprime_of_dvd_of_dvd one_lt_two (dvd_of_one_le_padicValNat (Nat.pos_of_ne_zero c.1))
      (dvd_of_one_le_padicValNat (Nat.pos_of_ne_zero c.2)) h
  rcases this with c | c <;>
    simp [sg, padicValNat.mul hm hn, c, liouville_apply_mul, mul_assoc, mul_left_comm]

lemma num_par (A B : ℕ) (hB : B ≠ 0) (h : Odd A ∨ Odd B) : Even ((A : ℚ) / B).num ↔ Even A := by
  obtain ⟨k, h1, h2⟩ := Rat.num_den_mk (Int.natCast_ne_zero.2 hB) (Rat.natCast_div_eq_divInt A B)
  have : Odd k := by
    rcases h with h | h <;> rw [← Int.odd_coe_nat] at h
    · exact (Int.odd_mul.1 (h1 ▸ h)).1
    · exact (Int.odd_mul.1 (h2 ▸ h)).1
  rw [← Int.even_coe_nat A, h1]
  simp [Int.even_mul, Int.not_even_iff_odd.2 this]

lemma odd_case (m : ℕ) (hm : Odd m) :
    ∃ G B : ℕ, Odd B ∧ f m = G / B ∧ Even (G + cardFactors m) := by
  have hB : Odd (∏ p ∈ m.primeFactors, p) := hm.of_dvd_nat (Nat.prod_primeFactors_dvd m)
  refine ⟨∑ p ∈ m.primeFactors, m.factorization p * ((∏ p ∈ m.primeFactors, p) / p), _, hB, ?_, ?_⟩
  · rw [f, Finsupp.sum, Nat.support_factorization, Nat.cast_sum, sum_div]
    refine sum_congr rfl fun p hp => ?_
    rw [Nat.cast_mul, Nat.cast_div_charZero (dvd_prod_of_mem _ hp)]
    have := hB.pos.ne'
    field_simp
  · rw [cardFactors_eq_sum_factorization, Finsupp.sum, Nat.support_factorization, ← sum_add_distrib]
    refine even_sum _ fun p hp => ?_
    rw [← Nat.mul_succ]
    exact (hB.of_dvd_nat (Nat.div_dvd_of_dvd (dvd_prod_of_mem _ hp))).add_one.mul_left _

lemma pointwise (d : ℕ) (hd : d ≠ 0) :
    2 * (if Even (f d).num then (1 : ℤ) else 0)
      = (if Even (padicValNat 2 d) then (1 : ℤ) else 0) + sg d := by
  obtain ⟨v, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hd
  have h2 : 2 ^ v ≠ 0 := pow_ne_zero v two_ne_zero
  have hv : padicValNat 2 (2 ^ v * m) = v := by
    rw [padicValNat.mul h2 hm.pos.ne', padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd hm.not_two_dvd_nat, add_zero]
  obtain ⟨G, B, hB, hf, hG⟩ := odd_case m hm
  have hfd : f (2 ^ v * m) = v / 2 + G / B := by
    rw [← hf]
    unfold f
    rw [Nat.factorization_mul h2 hm.pos.ne', Finsupp.sum_add_index' (by simp) (by simp [add_div]),
      Nat.prime_two.factorization_pow, Finsupp.sum_single_index (by simp), Nat.cast_ofNat]
  have hs : sg (2 ^ v * m) = if Even v then (-1) ^ (v / 2 + v + cardFactors m) else 0 := by
    simp [sg, hv, liouville_apply, hm.pos.ne', cardFactors_mul,
      cardFactors_apply_prime_pow Nat.prime_two, pow_add, mul_assoc]
  rw [hv, hs, hfd]
  have := hB.pos.ne'
  rcases Nat.even_or_odd' v with ⟨c, rfl | rfl⟩
  · rw [show ((2 * c : ℕ) : ℚ) / 2 + G / B = (c * B + G : ℕ) / B by push_cast; field_simp]
    simp only [num_par _ _ this (.inr hB)]
    simp [neg_one_pow_eq_ite, Nat.even_add, Nat.even_mul, Nat.not_even_iff_odd.2 hB] at hG ⊢
    simp [hG]
    split_ifs <;> rfl
  · have o : Odd ((2 * c + 1) * B + 2 * G) :=
      ((odd_two_mul_add_one c).mul hB).add_even (even_two_mul G)
    rw [show ((2 * c + 1 : ℕ) : ℚ) / 2 + G / B = ((2 * c + 1) * B + 2 * G : ℕ) / (2 * B : ℕ) by
      push_cast; field_simp]
    simp only [num_par (_ + _) (2 * B) (by positivity) (.inl o)]
    simp [Nat.not_even_iff_odd.2 o, parity_simps]

lemma two_sum (n : ℕ) : ∑ i ∈ range n, sg (2 ^ i) = ∑ j ∈ range ((n + 1) / 2), (-1) ^ j := by
  have e : ∀ i, sg (2 ^ i) = if Even i then (-1) ^ (i / 2) else 0 := fun i => by
    simp +contextual [sg, liouville_apply, cardFactors_apply_prime_pow Nat.prime_two]
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => simp [e]
  | more n ih _ =>
    rw [sum_range_succ, sum_range_succ, ih, show (n + 2 + 1) / 2 = (n + 1) / 2 + 1 by omega,
      sum_range_succ, add_assoc, e, e]
    rcases Nat.even_or_odd' n with ⟨c, rfl | rfl⟩ <;> simp [parity_simps] <;> congr 1 <;> omega

lemma S_01 (n : ℕ) (hn : n ≠ 0) : 0 ≤ (sg * zeta) n ∧ (sg * zeta) n ≤ 1 := by
  rw [(sg_mult.mul isMultiplicative_zeta.natCast).multiplicative_factorization _ hn]
  have : ∀ p ∈ n.primeFactors, ∀ k, 0 ≤ (sg * zeta) (p ^ k) ∧ (sg * zeta) (p ^ k) ≤ 1 := by
    intro p hp k
    have hp := Nat.prime_of_mem_primeFactors hp
    obtain ⟨M, e⟩ : ∃ M, ∑ i ∈ range (k + 1), sg (p ^ i) = ∑ j ∈ range M, (-1) ^ j := by
      by_cases h2 : p = 2
      · exact ⟨_, h2 ▸ two_sum _⟩
      refine ⟨k + 1, sum_congr rfl fun i _ => ?_⟩
      have : padicValNat 2 (p ^ i) = 0 := padicValNat.eq_zero_of_not_dvd fun h =>
        h2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 (Nat.prime_two.dvd_of_dvd_pow h)).symm
      simp [sg, this, liouville_apply, hp.ne_zero, cardFactors_apply_prime_pow hp]
    rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp, e, neg_one_geom_sum]
    split_ifs <;> decide
  exact ⟨prod_nonneg fun p hp => (this p hp _).1,
    prod_le_one (fun p hp => (this p hp _).1) fun p hp => (this p hp _).2⟩

theorem result (n : ℕ) (hn : 1 ≤ n) : a n = (b n + 1) / 2 := by
  have hmain : 2 * (a n : ℤ) = b n + (sg * zeta) n := by
    unfold a b
    rw [card_filter, coe_mul_zeta_apply]
    push_cast
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun d hd => pointwise d (Nat.pos_of_mem_divisors hd).ne'
  have := S_01 n (by omega)
  omega

end OMA.A378444

theorem OMA.solution : type_of% @OMA.S_oeis_a378444.main :=
  OMA.A378444.result
