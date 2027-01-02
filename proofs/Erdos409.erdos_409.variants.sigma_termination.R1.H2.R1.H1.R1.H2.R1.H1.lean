-- Credit: @CainMinami
import OMAReductions.R_Erdos409_erdos_409_variants_sigma_termination_R1_H2_R1_H1_R1_H2_R1

namespace Erdos409SigmaR1H2R1H1R1H2R1H1Proof

open Finset Function

private def step (m : ℕ) : ℕ :=
  (∑ d ∈ m.divisors, d) - 1

private lemma sum_div_prime {p : ℕ} (hp : p.Prime) :
    ∑ d ∈ p.divisors, d = p + 1 := by
  rw [hp.divisors, Finset.sum_pair hp.ne_one.symm]
  omega

private lemma sum_div_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ∑ d ∈ (p ^ k).divisors, d = ∑ i ∈ Finset.range (k + 1), p ^ i := by
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  rfl

private lemma sum_div_mul {a b : ℕ} (h : a.Coprime b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have hm := (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_apply] using hm

private lemma sum_div_mul_prime {a p : ℕ} (hp : p.Prime) (h : a.Coprime p) :
    ∑ d ∈ (a * p).divisors, d = (∑ d ∈ a.divisors, d) * (p + 1) := by
  rw [sum_div_mul h, sum_div_prime hp]

private lemma step_prime {p : ℕ} (hp : p.Prime) : step p = p := by
  rw [step, sum_div_prime hp]
  omega

private lemma iterate_le_of_fixed {f : ℕ → ℕ} {p : ℕ} (hp : f p = p) :
    ∀ i, f^[i] p ≤ p := by
  intro i
  rw [Function.iterate_fixed hp]

private lemma iterate_le_of_step {f : ℕ → ℕ} {a b B : ℕ}
    (hf : f a = b) (ha : a ≤ B) (hb : ∀ i, f^[i] b ≤ B) :
    ∀ i, f^[i] a ≤ B
  | 0 => ha
  | i + 1 => by
      rw [Function.iterate_succ_apply, hf]
      exact hb i

private lemma step_529 : step 529 = 552 := by
  rw [step, show (529 : ℕ) = 23 ^ 2 by norm_num,
    sum_div_prime_pow (by norm_num : Nat.Prime 23) 2]
  norm_num [Finset.sum_range_succ]

private lemma step_552 : step 552 = 1439 := by
  rw [step, show (552 : ℕ) = 2 ^ 3 * 3 * 23 by norm_num,
    sum_div_mul_prime (by norm_num : Nat.Prime 23) (by decide),
    sum_div_mul_prime (by norm_num : Nat.Prime 3) (by decide),
    sum_div_prime_pow (by norm_num : Nat.Prime 2) 3]
  norm_num [Finset.sum_range_succ]

private lemma step_1439 : step 1439 = 1439 :=
  step_prime (by norm_num : Nat.Prime 1439)

private lemma step_625 : step 625 = 780 := by
  rw [step, show (625 : ℕ) = 5 ^ 4 by norm_num,
    sum_div_prime_pow (by norm_num : Nat.Prime 5) 4]
  norm_num [Finset.sum_range_succ]

private lemma step_780 : step 780 = 2351 := by
  rw [step, show (780 : ℕ) = 2 ^ 2 * 3 * 5 * 13 by norm_num,
    sum_div_mul_prime (by norm_num : Nat.Prime 13) (by decide),
    sum_div_mul_prime (by norm_num : Nat.Prime 5) (by decide),
    sum_div_mul_prime (by norm_num : Nat.Prime 3) (by decide),
    sum_div_prime_pow (by norm_num : Nat.Prime 2) 2]
  norm_num [Finset.sum_range_succ]

private lemma step_2351 : step 2351 = 2351 :=
  step_prime (by norm_num : Nat.Prime 2351)

private lemma step_729 : step 729 = 1092 := by
  rw [step, show (729 : ℕ) = 3 ^ 6 by norm_num,
    sum_div_prime_pow (by norm_num : Nat.Prime 3) 6]
  norm_num [Finset.sum_range_succ]

private lemma step_1092 : step 1092 = 3135 := by
  rw [step, show (1092 : ℕ) = 2 ^ 2 * 3 * 7 * 13 by norm_num,
    sum_div_mul_prime (by norm_num : Nat.Prime 13) (by decide),
    sum_div_mul_prime (by norm_num : Nat.Prime 7) (by decide),
    sum_div_mul_prime (by norm_num : Nat.Prime 3) (by decide),
    sum_div_prime_pow (by norm_num : Nat.Prime 2) 2]
  norm_num [Finset.sum_range_succ]

private lemma step_3135 : step 3135 = 5759 := by
  rw [step, show (3135 : ℕ) = 3 * 5 * 11 * 19 by norm_num,
    sum_div_mul_prime (by norm_num : Nat.Prime 19) (by decide),
    sum_div_mul_prime (by norm_num : Nat.Prime 11) (by decide),
    sum_div_mul_prime (by norm_num : Nat.Prime 5) (by decide),
    sum_div_prime (by norm_num : Nat.Prime 3)]

private lemma step_5759 : step 5759 = 6215 := by
  rw [step, show (5759 : ℕ) = 13 * 443 by norm_num,
    sum_div_mul_prime (by norm_num : Nat.Prime 443) (by decide),
    sum_div_prime (by norm_num : Nat.Prime 13)]

private lemma step_6215 : step 6215 = 8207 := by
  rw [step, show (6215 : ℕ) = 5 * 11 * 113 by norm_num,
    sum_div_mul_prime (by norm_num : Nat.Prime 113) (by decide),
    sum_div_mul_prime (by norm_num : Nat.Prime 11) (by decide),
    sum_div_prime (by norm_num : Nat.Prime 5)]

private lemma step_8207 : step 8207 = 8519 := by
  rw [step, show (8207 : ℕ) = 29 * 283 by norm_num,
    sum_div_mul_prime (by norm_num : Nat.Prime 283) (by decide),
    sum_div_prime (by norm_num : Nat.Prime 29)]

private lemma step_8519 : step 8519 = 9743 := by
  rw [step, show (8519 : ℕ) = 7 * 1217 by norm_num,
    sum_div_mul_prime (by norm_num : Nat.Prime 1217) (by decide),
    sum_div_prime (by norm_num : Nat.Prime 7)]

private lemma step_9743 : step 9743 = 9743 :=
  step_prime (by norm_num : Nat.Prime 9743)

end Erdos409SigmaR1H2R1H1R1H2R1H1Proof

open Erdos409SigmaR1H2R1H1R1H2R1H1Proof in
theorem OMA.solution :
    OMA.R_Erdos409_erdos_409_variants_sigma_termination_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n h1 h2 hodd hsq
  change ∃ B : ℕ, ∀ i : ℕ, step^[i] n ≤ B
  rcases hsq with ⟨k, rfl⟩
  have hk1 : 23 ≤ k := by nlinarith
  have hk2 : k ≤ 28 := by nlinarith
  interval_cases k
  · rw [show 23 * 23 = 529 by rfl]
    exact ⟨1439, iterate_le_of_step (f := step) step_529 (by omega) <|
      iterate_le_of_step (f := step) step_552 (by omega) <|
      iterate_le_of_fixed (f := step) step_1439⟩
  · rcases hodd with ⟨m, hm⟩; omega
  · rw [show 25 * 25 = 625 by rfl]
    exact ⟨2351, iterate_le_of_step (f := step) step_625 (by omega) <|
      iterate_le_of_step (f := step) step_780 (by omega) <|
      iterate_le_of_fixed (f := step) step_2351⟩
  · rcases hodd with ⟨m, hm⟩; omega
  · rw [show 27 * 27 = 729 by rfl]
    exact ⟨9743, iterate_le_of_step (f := step) step_729 (by omega) <|
      iterate_le_of_step (f := step) step_1092 (by omega) <|
      iterate_le_of_step (f := step) step_3135 (by omega) <|
      iterate_le_of_step (f := step) step_5759 (by omega) <|
      iterate_le_of_step (f := step) step_6215 (by omega) <|
      iterate_le_of_step (f := step) step_8207 (by omega) <|
      iterate_le_of_step (f := step) step_8519 (by omega) <|
      iterate_le_of_fixed (f := step) step_9743⟩
  · rcases hodd with ⟨m, hm⟩; omega
