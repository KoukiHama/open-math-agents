import OMAStatements.S_oeis_a302333_c2

/-
Copyright (c) 2020 Aaron Anderson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aaron Anderson
-/
namespace CenteredNineEuclidEuler

namespace Nat

open ArithmeticFunction Finset

open scoped sigma

theorem sigma_two_pow_eq_mersenne_succ (k : ℕ) : σ 1 (2 ^ k) = mersenne (k + 1) := by
  simp_rw [sigma_one_apply, mersenne, ← one_add_one_eq_two, ← geom_sum_mul_add 1 (k + 1)]
  norm_num

/-- Euclid's theorem that Mersenne primes induce perfect numbers -/
theorem perfect_two_pow_mul_mersenne_of_prime (k : ℕ) (pr : (mersenne (k + 1)).Prime) :
    Nat.Perfect (2 ^ k * mersenne (k + 1)) := by
  rw [Nat.perfect_iff_sum_divisors_eq_two_mul, ← mul_assoc, ← pow_succ', ← sigma_one_apply,
    mul_comm,
    isMultiplicative_sigma.map_mul_of_coprime ((Odd.coprime_two_right (by simp)).pow_right _),
    sigma_two_pow_eq_mersenne_succ]
  · simp [pr, sigma_one_apply]
  · positivity

theorem ne_zero_of_prime_mersenne (k : ℕ) (pr : (mersenne (k + 1)).Prime) : k ≠ 0 := by
  intro H
  simp [H, mersenne, Nat.not_prime_one] at pr

theorem even_two_pow_mul_mersenne_of_prime (k : ℕ) (pr : (mersenne (k + 1)).Prime) :
    Even (2 ^ k * mersenne (k + 1)) := by simp [ne_zero_of_prime_mersenne k pr, parity_simps]

theorem eq_two_pow_mul_odd {n : ℕ} (hpos : 0 < n) : ∃ k m : ℕ, n = 2 ^ k * m ∧ ¬Even m := by
  have h := Nat.finiteMultiplicity_iff.2 ⟨Nat.prime_two.ne_one, hpos⟩
  obtain ⟨m, hm⟩ := pow_multiplicity_dvd 2 n
  use multiplicity 2 n, m
  refine ⟨hm, ?_⟩
  rw [even_iff_two_dvd]
  have hg := h.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _)
  contrapose hg
  rcases hg with ⟨k, rfl⟩
  apply Dvd.intro k
  rw [pow_succ, mul_assoc, ← hm]

/-- **Perfect Number Theorem**: Euler's theorem that even perfect numbers can be factored as a
  power of two times a Mersenne prime. -/
theorem eq_two_pow_mul_prime_mersenne_of_even_perfect {n : ℕ} (ev : Even n) (perf : Nat.Perfect n) :
    ∃ k : ℕ, Nat.Prime (mersenne (k + 1)) ∧ n = 2 ^ k * mersenne (k + 1) := by
  have hpos := perf.2
  rcases eq_two_pow_mul_odd hpos with ⟨k, m, rfl, hm⟩
  use k
  rw [even_iff_two_dvd] at hm
  rw [Nat.perfect_iff_sum_divisors_eq_two_mul hpos, ← sigma_one_apply,
    isMultiplicative_sigma.map_mul_of_coprime (Nat.prime_two.coprime_pow_of_not_dvd hm).symm,
    sigma_two_pow_eq_mersenne_succ, ← mul_assoc, ← pow_succ'] at perf
  obtain ⟨j, rfl⟩ := ((Odd.coprime_two_right (by simp)).pow_right _).dvd_of_dvd_mul_left
    (Dvd.intro _ perf)
  rw [← mul_assoc, mul_comm _ (mersenne _), mul_assoc] at perf
  have h := mul_left_cancel₀ (by positivity) perf
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self, ← succ_mersenne, add_mul,
    one_mul, add_comm] at h
  have hj := add_left_cancel h
  cases Nat.sum_properDivisors_dvd (by rw [hj]; apply Dvd.intro_left (mersenne (k + 1)) rfl) with
  | inl h_1 =>
    have j1 : j = 1 := Eq.trans hj.symm h_1
    rw [j1, mul_one, Nat.sum_properDivisors_eq_one_iff_prime] at h_1
    simp [h_1, j1]
  | inr h_1 =>
    have jcon := Eq.trans hj.symm h_1
    rw [← one_mul j, ← mul_assoc, mul_one] at jcon
    have jcon2 := mul_right_cancel₀ ?_ jcon
    · exfalso
      match k with
      | 0 =>
        apply hm
        rw [← jcon2, pow_zero, one_mul, one_mul] at ev
        rw [← jcon2, one_mul]
        exact even_iff_two_dvd.mp ev
      | .succ k =>
        apply ne_of_lt _ jcon2
        rw [mersenne, ← Nat.pred_eq_sub_one, Nat.lt_pred_iff, ← pow_one (Nat.succ 1)]
        apply pow_lt_pow_right₀ (Nat.lt_succ_self 1) (Nat.succ_lt_succ k.succ_pos)
    contrapose hm
    simp [hm]

/-- The Euclid-Euler theorem characterizing even perfect numbers -/
theorem even_and_perfect_iff {n : ℕ} :
    Even n ∧ Nat.Perfect n ↔ ∃ k : ℕ, Nat.Prime (mersenne (k + 1)) ∧
      n = 2 ^ k * mersenne (k + 1) := by
  constructor
  · rintro ⟨ev, perf⟩
    exact Nat.eq_two_pow_mul_prime_mersenne_of_even_perfect ev perf
  · rintro ⟨k, pr, rfl⟩
    exact ⟨even_two_pow_mul_mersenne_of_prime k pr, perfect_two_pow_mul_mersenne_of_prime k pr⟩

end Nat

end CenteredNineEuclidEuler

open OMA.S_oeis_a302333_c2

private theorem twice_c9 (n : ℕ) (hn : 1 ≤ n) :
    2 * c9 n = (3 * n - 2) * (3 * n - 1) := by
  have hs : 3 * n - 1 = (3 * n - 2) + 1 := by omega
  have hd : 2 ∣ (3 * n - 1) * (3 * n - 2) := by
    by_cases h : 2 ∣ 3 * n - 2
    · exact dvd_mul_of_dvd_right h _
    · exact dvd_mul_of_dvd_left (by omega) _
  unfold c9
  rw [Nat.mul_comm 2, Nat.div_mul_cancel hd, Nat.mul_comm]

private theorem consecutive_injective {a b : ℕ}
    (h : a * (a + 1) = b * (b + 1)) : a = b := by
  rcases lt_trichotomy a b with hlt | heq | hgt
  · have h₁ : a * (a + 1) ≤ a * (b + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have h₂ : a * (b + 1) < b * (b + 1) :=
      Nat.mul_lt_mul_of_pos_right hlt (by omega)
    omega
  · exact heq
  · have h₁ : b * (b + 1) ≤ b * (a + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have h₂ : b * (a + 1) < a * (a + 1) :=
      Nat.mul_lt_mul_of_pos_right hgt (by omega)
    omega

private theorem pow_four_mod (k : ℕ) : 4 ^ k % 3 = 1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih]

private theorem odd_of_index {q n : ℕ} (h : 3 * n = 2 ^ q + 1) : Odd q := by
  refine ⟨q / 2, ?_⟩
  by_contra hne
  have he : q = 2 * (q / 2) := by omega
  have hpow : 2 ^ q = 4 ^ (q / 2) := by
    conv_lhs => rw [he, pow_mul]
    rfl
  have hm := pow_four_mod (q / 2)
  rw [hpow] at h
  omega

private theorem index_of_odd {q : ℕ} (h : Odd q) : ∃ n : ℕ, 1 ≤ n ∧ 3 * n = 2 ^ q + 1 := by
  obtain ⟨k, rfl⟩ := h
  have hp : 2 ^ (2 * k + 1) = 4 ^ k * 2 := by
    rw [pow_succ, pow_mul]
    rfl
  have hm := pow_four_mod k
  rw [hp]
  refine ⟨(4 ^ k * 2 + 1) / 3, ?_, ?_⟩ <;> omega

private theorem double_euclid {q : ℕ} (hq : 0 < q) :
    2 * (2 ^ (q - 1) * (2 ^ q - 1)) = (2 ^ q - 1) * (2 ^ q - 1 + 1) := by
  have hp : 2 * 2 ^ (q - 1) = 2 ^ q := by
    conv_rhs => rw [show q = (q - 1) + 1 by omega, pow_succ']
  have hz : 0 < (2 : ℕ) ^ q := by positivity
  rw [← Nat.mul_assoc, hp, Nat.mul_comm]
  congr 1
  omega

private theorem c9_euclid {n q : ℕ} (hn : 1 ≤ n) (hq : 0 < q) :
    c9 n = 2 ^ (q - 1) * (2 ^ q - 1) ↔ 3 * n = 2 ^ q + 1 := by
  have hc := twice_c9 n hn
  have he := double_euclid hq
  have hs : 3 * n - 1 = (3 * n - 2) + 1 := by omega
  rw [hs] at hc
  have hz : 0 < (2 : ℕ) ^ q := by positivity
  constructor
  · intro h
    rw [h, he] at hc
    have hi := consecutive_injective hc.symm
    omega
  · intro h
    have hi : 3 * n - 2 = 2 ^ q - 1 := by omega
    rw [hi, ← he] at hc
    omega

private theorem perfect_form (N : ℕ) :
    (Even N ∧ Nat.Perfect N) ↔
      ∃ q : ℕ, Nat.Prime (2 ^ q - 1) ∧ N = 2 ^ (q - 1) * (2 ^ q - 1) := by
  rw [CenteredNineEuclidEuler.Nat.even_and_perfect_iff]
  constructor
  · rintro ⟨k, hp, he⟩
    exact ⟨k + 1, hp, by simpa [mersenne] using he⟩
  · rintro ⟨q, hp, he⟩
    have hq : q - 1 + 1 = q := by have := (Nat.Prime.of_mersenne hp).pos; omega
    refine ⟨q - 1, ?_, ?_⟩
    · rwa [hq]
    · rwa [hq]

private theorem exponent_prime {q : ℕ} (hp : Nat.Prime (2 ^ q - 1)) :
    Nat.Prime q := by
  exact Nat.Prime.of_mersenne hp

theorem OMA.solution : type_of% @OMA.S_oeis_a302333_c2.main := by
  change (∀ n : ℕ, 1 ≤ n →
      ((Even (c9 n) ∧ Nat.Perfect (c9 n)) ↔ ∃ q : ℕ, Nat.Prime (2 ^ q - 1) ∧ 3 * n = 2 ^ q + 1) ∧
      (∀ q : ℕ, Nat.Prime (2 ^ q - 1) → 3 * n = 2 ^ q + 1 → Nat.Prime q ∧ Odd q)) ∧ _
  constructor
  · intro n hn
    constructor
    · rw [perfect_form]
      constructor
      · rintro ⟨q, hp, he⟩
        exact ⟨q, hp, (c9_euclid hn (exponent_prime hp).pos).mp he⟩
      · rintro ⟨q, hp, he⟩
        exact ⟨q, hp, (c9_euclid hn (exponent_prime hp).pos).mpr he⟩
    · intro q hp he
      exact ⟨exponent_prime hp, odd_of_index he⟩
  · intro N hEven hPerfect
    obtain ⟨q, hp, hN⟩ := (perfect_form N).mp ⟨hEven, hPerfect⟩
    have hq := (exponent_prime hp).pos
    constructor
    · constructor
      · rintro ⟨n, hn, he⟩ rfl
        have hc := twice_c9 n hn
        rw [he] at hc
        by_cases h : n = 1
        · subst n
          omega
        · have ha : 4 ≤ 3 * n - 2 := by omega
          have hb : 5 ≤ 3 * n - 1 := by omega
          have hh := Nat.mul_le_mul ha hb
          omega
      · intro hne
        have hodd : Odd q := by
          rcases (exponent_prime hp).eq_two_or_odd with h | h
          · subst q
            exact (hne hN).elim
          · exact ⟨q / 2, by omega⟩
        obtain ⟨n, hn, he⟩ := index_of_odd hodd
        exact ⟨n, hn, ((c9_euclid hn hq).mpr he).trans hN.symm⟩
    · intro n m hn hm hcn hcm
      have hc := twice_c9 n hn
      have hd := twice_c9 m hm
      rw [hcn, show 3 * n - 1 = 3 * n - 2 + 1 by omega] at hc
      rw [hcm, show 3 * m - 1 = 3 * m - 2 + 1 by omega] at hd
      have he := consecutive_injective (hc.symm.trans hd)
      omega
