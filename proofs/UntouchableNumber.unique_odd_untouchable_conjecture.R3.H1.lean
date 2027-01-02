import OMAReductions.R_UntouchableNumber_unique_odd_untouchable_conjecture_R3

/-
Proof of H1 of UntouchableNumber.unique_odd_untouchable_conjecture.R3:
Proves three genuinely infinite multi-parameter algebraic families of odd integers are never
untouchable, using multiplicativity of `σ 1` and `Nat.sigma_one_sub_self`:
1. Odd-exponent prime-power geometric sums `∑ i ∈ range (2 * k + 1), p ^ i` (`p.Prime`, `1 ≤ k`),
   realized as `s(p ^ (2 * k + 1))`.
2. Two-parameter `(2 ^ a - 1) * p ^ 2 + (2 ^ (a + 1) - 1) * (p + 1)` (`1 ≤ a`, `p.Prime`, `3 ≤ p`),
   realized as `s(2 ^ a * p ^ 2)`.
3. Two-prime `p ^ 2 + (q + 1) * (p + 1)` (`p.Prime`, `q.Prime`, `p ≠ q`), realized as `s(q * p ^ 2)`
   (including `(p + 2) ^ 2` at `q = 3` and `p ^ 2 + 6 * p + 6` at `q = 5`).
-/

open scoped ArithmeticFunction.sigma

private lemma sum_two_pow_range (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), 2 ^ i = 2 ^ (n + 1) - 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have hpos : 1 ≤ 2 ^ (n + 1) := Nat.one_le_pow _ 2 (by decide)
    have hpow : 2 ^ (n + 2) = 2 ^ (n + 1) + 2 ^ (n + 1) := by ring
    omega

private lemma sigma_one_prime_sq {p : ℕ} (hp : p.Prime) :
    σ 1 (p ^ 2) = 1 + p + p ^ 2 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]

private lemma sigma_one_prime {p : ℕ} (hp : p.Prime) :
    σ 1 p = 1 + p := by
  have := ArithmeticFunction.sigma_one_apply_prime_pow hp (i := 1)
  simp only [pow_one, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero] at this
  exact this

private lemma not_isUntouchable_prime_pow_sum {p k : ℕ} (hp : p.Prime) :
    ¬ (∑ i ∈ Finset.range (2 * k + 1), p ^ i).IsUntouchable := by
  intro hunt
  apply hunt
  refine ⟨p ^ (2 * k + 1), ?_⟩
  rw [← Nat.sigma_one_sub_self, ArithmeticFunction.sigma_one_apply_prime_pow hp,
      Finset.sum_range_succ, Nat.add_sub_cancel]

private lemma not_isUntouchable_two_pow_mul_prime_sq {a p : ℕ} (ha : 1 ≤ a) (hp : p.Prime)
    (hp3 : 3 ≤ p) :
    ¬ ((2 ^ a - 1) * p ^ 2 + (2 ^ (a + 1) - 1) * (p + 1)).IsUntouchable := by
  intro hunt
  apply hunt
  refine ⟨2 ^ a * p ^ 2, ?_⟩
  rw [← Nat.sigma_one_sub_self]
  have hcop2p : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
  have hcop : Nat.Coprime (2 ^ a) (p ^ 2) := (hcop2p.pow_left a).pow_right 2
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
      ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two,
      sum_two_pow_range a, sigma_one_prime_sq hp]
  have h2a_ge2 : 2 ≤ 2 ^ a := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) ha)
  have h2a1 : 2 ^ (a + 1) = 2 * 2 ^ a := by ring
  set t := 2 ^ a
  have hsub1 : (2 * t - 1) * (1 + p + p ^ 2) = t * p ^ 2 + ((t - 1) * p ^ 2 + (2 * t - 1) * (p + 1)) := by
    zify [show 1 ≤ t by omega, show 1 ≤ 2 * t by omega]
    ring
  rw [h2a1, hsub1, Nat.add_sub_cancel_left]

private lemma not_isUntouchable_prime_mul_prime_sq {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) :
    ¬ (p ^ 2 + (q + 1) * (p + 1)).IsUntouchable := by
  intro hunt
  apply hunt
  refine ⟨q * p ^ 2, ?_⟩
  rw [← Nat.sigma_one_sub_self]
  have hcop : Nat.Coprime q (p ^ 2) := ((Nat.coprime_primes hq hp).mpr hne.symm).pow_right 2
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
      sigma_one_prime hq, sigma_one_prime_sq hp]
  have heq : (1 + q) * (1 + p + p ^ 2) = q * p ^ 2 + (p ^ 2 + (q + 1) * (p + 1)) := by ring
  rw [heq, Nat.add_sub_cancel_left]

theorem OMA.solution : OMA.R_UntouchableNumber_unique_odd_untouchable_conjecture_R3.H1 := by
  intro m _hodd hfam
  rcases hfam with ⟨p, k, hp, _hk, rfl⟩ | ⟨a, p, ha, hp, hp3, rfl⟩ | ⟨p, q, hp, hq, hne, rfl⟩
  · exact not_isUntouchable_prime_pow_sum hp
  · exact not_isUntouchable_two_pow_mul_prime_sq ha hp hp3
  · exact not_isUntouchable_prime_mul_prime_sq hp hq hne
