import OMAReductions.R_oeis_a261628_R1_H2_R1_H2_R1

-- Credit: @vavo
-- The real bound follows the proof of oeis-a261628.R1.H2.R1.H1.
-- Primality uses the primorial of the primes at most 85: every certified
-- value is strictly between 1 and 86^2.

open OMA.S_oeis_a261628

namespace OMA.Helpers.A261628R1H2R1H2R1H1

private def wheel : ℕ := 267064515689275851355624017992790

private theorem wheel_covers {p : ℕ} (hp : p ≤ 85) (hprime : p.Prime) : p ∣ wheel := by
  interval_cases p <;> first | decide | exact absurd hprime (by decide)

private def primeCheck (v : ℕ) : Bool :=
  decide (2 ≤ v ∧ v < 86 ^ 2 ∧ Nat.gcd v wheel = 1)

private theorem sound {v : ℕ} (h : primeCheck v = true) : v.Prime := by
  unfold primeCheck at h
  obtain ⟨hl, hu, hg⟩ := of_decide_eq_true h
  by_contra bad
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < v) bad
  have hb : v.minFac ≤ 85 := by
    by_contra hgt
    have := Nat.pow_le_pow_left (show 86 ≤ v.minFac by omega) 2
    omega
  have hp := Nat.minFac_prime (show v ≠ 1 by omega)
  have hd := Nat.dvd_gcd (Nat.minFac_dvd v) (wheel_covers hb hp)
  rw [hg, Nat.dvd_one] at hd
  exact hp.ne_one hd

private theorem bound (n p : ℕ) (hlo : 3300 < n)
    (hp : p ≤ if n ≤ 5792 then 701 else 827) :
    (p : ℝ) < Real.sqrt (2 * n) * Real.log (5 * n) := by
  by_cases hn : n ≤ 5792
  · have hpN : p ≤ 701 := by simpa [hn] using hp
    have hs : (78 : ℝ) ≤ Real.sqrt (2 * n) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      have hn1 : (3301 : ℝ) ≤ n := by exact_mod_cast (show 3301 ≤ n by omega)
      calc
        (78 : ℝ) ^ 2 = 6084 := by norm_num
        _ ≤ 2 * (3301 : ℝ) := by norm_num
        _ ≤ 2 * n := by linarith
    have hl : (9 : ℝ) < Real.log (5 * n) := by
      rw [Real.lt_log_iff_exp_lt (by positivity)]
      have hn1 : (3301 : ℝ) ≤ n := by exact_mod_cast (show 3301 ≤ n by omega)
      calc
        Real.exp 9 = Real.exp 1 ^ 9 := by simp
        _ ≤ (2.8 : ℝ) ^ 9 := by
          apply pow_le_pow_left₀ (Real.exp_pos _).le
          linarith [Real.exp_one_lt_d9]
        _ < 5 * n := by norm_num; linarith
    have hp' : (p : ℝ) < 702 := by exact_mod_cast (show p < 702 by omega)
    have hmul : (702 : ℝ) ≤ 78 * 9 := by norm_num
    exact lt_of_lt_of_le (lt_of_lt_of_le hp' hmul)
      (mul_le_mul hs hl.le (by norm_num) (Real.sqrt_nonneg _))
  · have hpN : p ≤ 827 := by simpa [hn] using hp
    have hn1 : (5793 : ℝ) ≤ n := by exact_mod_cast (show 5793 ≤ n by omega)
    have hs : (107 : ℝ) ≤ Real.sqrt (2 * n) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      calc
        (107 : ℝ) ^ 2 = 11449 := by norm_num
        _ ≤ 2 * (5793 : ℝ) := by norm_num
        _ ≤ 2 * n := by linarith
    have hl : (10 : ℝ) < Real.log (5 * n) := by
      rw [Real.lt_log_iff_exp_lt (by positivity)]
      calc
        Real.exp 10 = Real.exp 1 ^ 10 := by simp
        _ ≤ (2.72 : ℝ) ^ 10 := by
          apply pow_le_pow_left₀ (Real.exp_pos _).le
          linarith [Real.exp_one_lt_d9]
        _ < 5 * n := by norm_num; linarith
    have hp' : (p : ℝ) < 828 := by exact_mod_cast (show p < 828 by omega)
    have hmul : (828 : ℝ) ≤ 107 * 10 := by norm_num
    exact lt_of_lt_of_le (lt_of_lt_of_le hp' hmul)
      (mul_le_mul hs hl.le (by norm_num) (Real.sqrt_nonneg _))

private def chunkValid (n p : ℕ) : Bool :=
  decide (p.Prime ∧ p ≤ (if n ≤ 5792 then 701 else 827)) &&
    primeCheck (n - (p * np n - 1)) &&
    primeCheck (n + (p * np n - 1))


set_option maxRecDepth 4000 in
private def W0 : List ℕ := [31, 23, 5, 2, 103, 43, 7, 53, 11, 2, 13, 31, 7, 29, 17, 2, 97, 3, 13, 149, 3, 5, 67, 3, 7, 2, 5, 71, 31, 181, 13, 41, 11, 83, 13, 19, 7, 5, 131, 11, 19, 61, 31, 23, 3, 23, 181, 13, 43, 11, 23, 5, 7, 73, 37, 17, 101, 53, 13, 7, 31, 53, 107, 47, 7, 3, 7, 11, 23, 71, 43, 181, 61, 59, 17, 29, 31, 61, 79, 5, 11, 5, 421, 43, 73, 239, 131, 23, 19, 127, 73, 11, 71, 83, 67, 19, 37, 5, 71, 29, 13, 73, 31, 23, 59, 47, 61, 31, 103, 2, 23, 11, 211, 43, 43, 23, 47, 23, 31, 7, 79, 101, 11, 17, 37, 19, 37, 11, 41, 59, 19, 13, 127, 53, 23, 47, 31, 13, 79, 47, 29, 71, 97, 37, 13, 113, 101, 131, 43, 31]

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem c0 :
    (List.range 150).all (fun i => chunkValid (3301 + i) (W0.getD i 0)) = true := by
  decide +kernel

private theorem use0 (n : ℕ) (hlo : 3300 < n) (hhi : n ≤ 3450) :
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) < Real.sqrt (2 * n) * Real.log (5 * n) ∧
      (n - (p * np n - 1)).Prime ∧ (n + (p * np n - 1)).Prime := by
  have hiI : n - 3301 < 150 := by omega
  have h := List.all_eq_true.mp c0 (n - 3301) (List.mem_range.mpr hiI)
  simp only [chunkValid, Bool.and_eq_true, decide_eq_true_eq] at h
  have heq : 3301 + (n - 3301) = n := by omega
  rw [heq] at h
  refine ⟨W0.getD (n - 3301) 0, h.1.1.1, ?_, sound h.1.2, sound h.2⟩
  exact bound n (W0.getD (n - 3301) 0) (by omega) h.1.1.2


set_option maxRecDepth 4000 in
private def W1 : List ℕ := [19, 41, 5, 47, 7, 43, 127, 5, 3, 2, 73, 3, 7, 2, 3, 2, 61, 31, 79, 11, 59, 71, 61, 13, 43, 53, 71, 11, 13, 67, 19, 263, 17, 107, 73, 13, 31, 263, 23, 11, 43, 13, 37, 17, 5, 17, 31, 43, 31, 17, 11, 23, 37, 7, 7, 59, 41, 5, 19, 31, 181, 11, 47, 2, 67, 13, 127, 53, 29, 5, 61, 3, 7, 17, 59, 29, 67, 103, 13, 2, 3, 71, 7, 3, 7, 2, 5, 5, 79, 37, 31, 41, 5, 2, 13, 7, 37, 5, 11, 5, 229, 3, 7, 53, 17, 29, 67, 13, 13, 11, 23, 11, 31, 37, 7, 53, 41, 53, 13, 7, 13, 23, 41, 17, 19, 3, 7, 23, 53, 17, 43, 13, 127, 47, 29, 23, 7, 3, 19, 17, 53, 11, 67, 7, 13, 53, 17, 71, 19, 37]

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem c1 :
    (List.range 150).all (fun i => chunkValid (3451 + i) (W1.getD i 0)) = true := by
  decide +kernel

private theorem use1 (n : ℕ) (hlo : 3450 < n) (hhi : n ≤ 3600) :
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) < Real.sqrt (2 * n) * Real.log (5 * n) ∧
      (n - (p * np n - 1)).Prime ∧ (n + (p * np n - 1)).Prime := by
  have hiI : n - 3451 < 150 := by omega
  have h := List.all_eq_true.mp c1 (n - 3451) (List.mem_range.mpr hiI)
  simp only [chunkValid, Bool.and_eq_true, decide_eq_true_eq] at h
  have heq : 3451 + (n - 3451) = n := by omega
  rw [heq] at h
  refine ⟨W1.getD (n - 3451) 0, h.1.1.1, ?_, sound h.1.2, sound h.2⟩
  exact bound n (W1.getD (n - 3451) 0) (by omega) h.1.1.2


set_option maxRecDepth 4000 in
private def W2 : List ℕ := [31, 11, 11, 17, 13, 13, 37, 263, 29, 2, 151, 3, 31, 29, 3, 29, 61, 3, 13, 2, 89, 5, 97, 43, 13, 17, 5, 23, 73, 7, 61, 83, 11, 2, 43, 193, 7, 11, 59, 2, 19, 43, 31, 59, 29, 89, 31, 13, 43, 59, 59, 11, 127, 19, 19, 83, 41, 173, 43, 19, 31, 53, 47, 17, 7, 37, 31, 5, 179, 29, 181, 103, 37, 2, 3, 17, 271, 31, 211, 11, 11, 5, 151, 7, 13, 47, 11, 23, 13, 67, 19, 113, 17, 2, 73, 3, 127, 11, 3, 5, 79, 13, 7, 89, 5, 17, 127, 43, 19, 5, 179, 11, 307, 3, 19, 23, 17, 5, 43, 277, 13, 23, 5, 83, 109, 97, 97, 53, 11, 2, 31, 31, 7, 17, 59, 2, 61, 103, 31, 11, 83, 53, 277, 13, 103, 83, 47, 11, 31, 37]

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem c2 :
    (List.range 150).all (fun i => chunkValid (3601 + i) (W2.getD i 0)) = true := by
  decide +kernel

private theorem use2 (n : ℕ) (hlo : 3600 < n) (hhi : n ≤ 3750) :
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) < Real.sqrt (2 * n) * Real.log (5 * n) ∧
      (n - (p * np n - 1)).Prime ∧ (n + (p * np n - 1)).Prime := by
  have hiI : n - 3601 < 150 := by omega
  have h := List.all_eq_true.mp c2 (n - 3601) (List.mem_range.mpr hiI)
  simp only [chunkValid, Bool.and_eq_true, decide_eq_true_eq] at h
  have heq : 3601 + (n - 3601) = n := by omega
  rw [heq] at h
  refine ⟨W2.getD (n - 3601) 0, h.1.1.1, ?_, sound h.1.2, sound h.2⟩
  exact bound n (W2.getD (n - 3601) 0) (by omega) h.1.1.2


set_option maxRecDepth 4000 in
private def W3 : List ℕ := [19, 41, 137, 107, 79, 19, 67, 83, 89, 17, 43, 31, 31, 2, 5, 29, 67, 181, 79, 5, 53, 41, 7, 3, 79, 29, 17, 23, 19, 7, 13, 11, 107, 47, 19, 163, 61, 5, 89, 29, 13, 151, 61, 59, 3, 29, 37, 3, 109, 2, 23, 53, 127, 43, 73, 23, 41, 41, 13, 7, 43, 5, 11, 53, 19, 19, 127, 101, 59, 137, 43, 13, 31, 29, 23, 47, 7, 3, 61, 17, 113, 113, 31, 7, 13, 83, 17, 53, 43, 19, 103, 5, 11, 107, 67, 43, 157, 41, 3, 2, 31, 163, 241, 29, 23, 17, 7, 3, 163, 29, 29, 83, 61, 7, 13, 23, 101, 11, 151, 19, 19, 5, 71, 89, 43, 7, 31, 23, 3, 71, 31, 31, 7, 17, 5, 17, 37, 463, 43, 29, 29, 83, 31, 7, 73, 17, 47, 5, 19, 61]

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem c3 :
    (List.range 150).all (fun i => chunkValid (3751 + i) (W3.getD i 0)) = true := by
  decide +kernel

private theorem use3 (n : ℕ) (hlo : 3750 < n) (hhi : n ≤ 3900) :
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) < Real.sqrt (2 * n) * Real.log (5 * n) ∧
      (n - (p * np n - 1)).Prime ∧ (n + (p * np n - 1)).Prime := by
  have hiI : n - 3751 < 150 := by omega
  have h := List.all_eq_true.mp c3 (n - 3751) (List.mem_range.mpr hiI)
  simp only [chunkValid, Bool.and_eq_true, decide_eq_true_eq] at h
  have heq : 3751 + (n - 3751) = n := by omega
  rw [heq] at h
  refine ⟨W3.getD (n - 3751) 0, h.1.1.1, ?_, sound h.1.2, sound h.2⟩
  exact bound n (W3.getD (n - 3751) 0) (by omega) h.1.1.2


set_option maxRecDepth 4000 in
private def W4 : List ℕ := [193, 11, 41, 137, 43, 13, 61, 53, 3, 11, 79, 3, 7, 2, 5, 89, 7, 43, 13, 2, 3, 23, 7, 3, 7, 2, 5, 101, 19, 7, 13, 41, 11, 83, 13, 43, 7, 5, 29, 59, 61, 13, 151, 137, 3, 29, 67, 73, 19, 167, 71, 53, 37, 37, 13, 17, 11, 131, 31, 97, 43, 23, 41, 29, 37, 19, 37, 11, 53, 41, 43, 61, 31, 23, 29, 23, 31, 181, 73, 17, 71, 173, 37, 19, 19, 53, 41, 71, 61, 31, 61, 41, 227, 53, 7, 67, 31, 5, 53, 29, 13, 163, 97, 2, 3, 107, 7, 3, 43, 2, 11, 5, 7, 7, 13, 2, 5, 71, 31, 37, 79, 53, 5, 2, 103, 13, 151, 11, 23, 149, 19, 13, 67, 23, 17, 47, 37, 61, 13, 17, 53, 263, 31, 67, 157, 17, 47, 23, 31, 31]

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem c4 :
    (List.range 150).all (fun i => chunkValid (3901 + i) (W4.getD i 0)) = true := by
  decide +kernel

private theorem use4 (n : ℕ) (hlo : 3900 < n) (hhi : n ≤ 4050) :
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) < Real.sqrt (2 * n) * Real.log (5 * n) ∧
      (n - (p * np n - 1)).Prime ∧ (n + (p * np n - 1)).Prime := by
  have hiI : n - 3901 < 150 := by omega
  have h := List.all_eq_true.mp c4 (n - 3901) (List.mem_range.mpr hiI)
  simp only [chunkValid, Bool.and_eq_true, decide_eq_true_eq] at h
  have heq : 3901 + (n - 3901) = n := by omega
  rw [heq] at h
  refine ⟨W4.getD (n - 3901) 0, h.1.1.1, ?_, sound h.1.2, sound h.2⟩
  exact bound n (W4.getD (n - 3901) 0) (by omega) h.1.1.2


set_option maxRecDepth 4000 in
private def W5 : List ℕ := [109, 53, 5, 2, 37, 19, 37, 113, 41, 17, 13, 151, 37, 173, 47, 23, 61, 31, 43, 11, 23, 11, 61, 13, 19, 2, 167, 11, 61, 37, 31, 5, 11, 59, 7, 7, 67, 71, 11, 179, 43, 43, 37, 23, 5, 2, 277, 211, 79, 149, 11, 5, 31, 13, 7, 17, 191, 83, 19, 61, 19, 11, 41, 113, 43, 19, 61, 263, 41, 5, 109, 61, 31, 17, 53, 17, 127, 331, 31, 2, 3, 11, 7, 3, 43, 2, 137, 41, 151, 7, 13, 71, 11, 17, 13, 7, 97, 5, 11, 47, 61, 13, 211, 53, 3, 2, 241, 43, 61, 41, 71, 311, 331, 19, 13, 47, 11, 5, 43, 79, 61, 23, 47, 23, 37, 43, 67, 53, 23, 11, 103, 151, 157, 23, 47, 17, 31, 163, 13, 101, 53, 41, 37, 19, 37, 29, 251, 11, 43, 31]

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem c5 :
    (List.range 150).all (fun i => chunkValid (4051 + i) (W5.getD i 0)) = true := by
  decide +kernel

private theorem use5 (n : ℕ) (hlo : 4050 < n) (hhi : n ≤ 4200) :
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) < Real.sqrt (2 * n) * Real.log (5 * n) ∧
      (n - (p * np n - 1)).Prime ∧ (n + (p * np n - 1)).Prime := by
  have hiI : n - 4051 < 150 := by omega
  have h := List.all_eq_true.mp c5 (n - 4051) (List.mem_range.mpr hiI)
  simp only [chunkValid, Bool.and_eq_true, decide_eq_true_eq] at h
  have heq : 4051 + (n - 4051) = n := by omega
  rw [heq] at h
  refine ⟨W5.getD (n - 4051) 0, h.1.1.1, ?_, sound h.1.2, sound h.2⟩
  exact bound n (W5.getD (n - 4051) 0) (by omega) h.1.1.2


set_option maxRecDepth 4000 in
private def W6 : List ℕ := [43, 191, 71, 47, 67, 3, 151, 41, 53, 5, 73, 43, 61, 2, 5, 29, 307, 73, 43, 5, 11, 11, 7, 3, 7, 113, 17, 251, 13, 7, 13, 11, 107, 53, 7, 3, 7, 11, 23, 11, 13, 43, 241, 53, 17, 47, 7, 3, 193, 5, 11, 5, 37, 127, 103, 2, 5, 41, 31, 127, 103, 5, 11, 17, 7, 3, 7, 71, 29, 47, 13, 163, 331, 59, 23, 83, 7, 3, 19, 5, 233, 41, 67, 7, 13, 2, 71, 131, 61, 19, 73, 41, 5, 17, 43, 109, 67, 83, 29, 29, 73, 31, 61, 17, 23, 17, 67, 571, 199, 41, 29, 101, 61, 13, 43, 17, 47, 11, 31, 19, 103, 311, 41, 113, 67, 19, 31, 23, 113, 17, 43, 3, 7, 59, 107, 53, 127, 43, 109, 29, 83, 41, 7, 3, 19, 53, 11, 5, 61, 7]

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem c6 :
    (List.range 150).all (fun i => chunkValid (4201 + i) (W6.getD i 0)) = true := by
  decide +kernel

private theorem use6 (n : ℕ) (hlo : 4200 < n) (hhi : n ≤ 4350) :
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) < Real.sqrt (2 * n) * Real.log (5 * n) ∧
      (n - (p * np n - 1)).Prime ∧ (n + (p * np n - 1)).Prime := by
  have hiI : n - 4201 < 150 := by omega
  have h := List.all_eq_true.mp c6 (n - 4201) (List.mem_range.mpr hiI)
  simp only [chunkValid, Bool.and_eq_true, decide_eq_true_eq] at h
  have heq : 4201 + (n - 4201) = n := by omega
  rw [heq] at h
  refine ⟨W6.getD (n - 4201) 0, h.1.1.1, ?_, sound h.1.2, sound h.2⟩
  exact bound n (W6.getD (n - 4201) 0) (by omega) h.1.1.2


set_option maxRecDepth 4000 in
private def W7 : List ℕ := [13, 71, 5, 47, 19, 43, 127, 53, 89, 2, 13, 61, 397, 47, 83, 137, 31, 3, 73, 11, 113, 71, 37, 67, 223, 53, 107, 53, 31, 307, 43, 5, 101, 29, 13, 19, 61, 53, 53, 17, 19, 61, 31, 2, 47, 83, 61, 13, 43, 5, 113, 23, 7, 73, 43, 29, 17, 191, 13, 7, 73, 233, 401, 269, 7, 13, 241, 23, 23, 47, 31, 13, 61, 17, 17, 83, 31, 151, 211, 11, 11, 5, 61, 7, 13, 23, 47, 41, 19, 79, 79, 11, 71, 2, 37, 3, 151, 263, 3, 137, 31, 3, 31, 2, 59, 47, 7, 31, 103, 2, 53, 11, 181, 97, 19, 29, 17, 23, 13, 7, 313, 5, 11, 17, 19, 43, 31, 53, 29, 17, 193, 13, 37, 17, 23, 233, 7, 3, 151, 17, 29, 83, 31, 7, 13, 113, 17, 71, 19, 181]

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem c7 :
    (List.range 150).all (fun i => chunkValid (4351 + i) (W7.getD i 0)) = true := by
  decide +kernel

private theorem use7 (n : ℕ) (hlo : 4350 < n) (hhi : n ≤ 4500) :
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) < Real.sqrt (2 * n) * Real.log (5 * n) ∧
      (n - (p * np n - 1)).Prime ∧ (n + (p * np n - 1)).Prime := by
  have hiI : n - 4351 < 150 := by omega
  have h := List.all_eq_true.mp c7 (n - 4351) (List.mem_range.mpr hiI)
  simp only [chunkValid, Bool.and_eq_true, decide_eq_true_eq] at h
  have heq : 4351 + (n - 4351) = n := by omega
  rw [heq] at h
  refine ⟨W7.getD (n - 4351) 0, h.1.1.1, ?_, sound h.1.2, sound h.2⟩
  exact bound n (W7.getD (n - 4351) 0) (by omega) h.1.1.2


set_option maxRecDepth 4000 in
private def W8 : List ℕ := [19, 11, 11, 29, 13, 7, 61, 113, 53, 2, 139, 3, 7, 17, 3, 2, 67, 3, 73, 2, 3, 41, 61, 37, 43, 59, 71, 11, 109, 19, 19, 71, 17, 239, 13, 7, 31, 23, 23, 11, 151, 13, 61, 47, 23, 53, 97, 211, 43, 17, 71, 23, 31, 19, 7, 47, 11, 5, 79, 19, 43, 41, 41, 2, 19, 37, 337, 53, 23, 11, 79, 13, 67, 59, 29, 107, 61, 31, 13, 29, 59, 11, 61, 19, 19, 47, 5, 71, 199, 37, 31, 23, 11, 2, 79, 67, 7, 41, 53, 2, 79, 61, 37, 107, 59, 23, 127, 163, 13, 47, 29, 5, 31, 109, 109, 17, 167, 11, 73, 19, 19, 83, 41, 17, 79, 67, 31, 23, 173, 5, 241, 181, 31, 59, 89, 137, 157, 61, 19, 2, 3, 11, 7, 3, 7, 2, 5, 5, 103, 7]

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem c8 :
    (List.range 150).all (fun i => chunkValid (4501 + i) (W8.getD i 0)) = true := by
  decide +kernel

private theorem use8 (n : ℕ) (hlo : 4500 < n) (hhi : n ≤ 4650) :
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) < Real.sqrt (2 * n) * Real.log (5 * n) ∧
      (n - (p * np n - 1)).Prime ∧ (n + (p * np n - 1)).Prime := by
  have hiI : n - 4501 < 150 := by omega
  have h := List.all_eq_true.mp c8 (n - 4501) (List.mem_range.mpr hiI)
  simp only [chunkValid, Bool.and_eq_true, decide_eq_true_eq] at h
  have heq : 4501 + (n - 4501) = n := by omega
  rw [heq] at h
  refine ⟨W8.getD (n - 4501) 0, h.1.1.1, ?_, sound h.1.2, sound h.2⟩
  exact bound n (W8.getD (n - 4501) 0) (by omega) h.1.1.2


set_option maxRecDepth 4000 in
private def W9 : List ℕ := [13, 701, 5, 2, 19, 37, 7, 11, 251, 2, 13, 163, 61, 107, 149, 59, 151, 3, 163, 11, 89, 281, 31, 79, 109, 2, 227, 41, 43, 67, 43, 5, 41, 23, 7, 19, 37, 23, 41, 17, 13, 151, 31, 29, 239, 17, 7, 13, 61, 11, 23, 41, 31, 13, 109, 107, 17, 53, 163, 37, 73, 5, 11, 59, 37, 7, 67, 41, 41, 41, 31, 151, 61, 233, 5, 2, 7, 3, 73, 29, 3, 41, 61, 109, 79, 29, 47, 191, 61, 31, 19, 5, 41, 113, 43, 7, 157, 23, 113, 101, 271, 31, 31, 17, 5, 17, 37, 13, 31, 29, 29, 71, 31, 157, 37, 17, 17, 23, 19, 67, 13, 11, 41, 89, 43, 13, 127, 71, 131, 11, 109, 163, 127, 17, 3, 2, 151, 3, 199, 2, 3, 5, 7, 3, 7, 2, 5, 101, 79, 7]

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem c9 :
    (List.range 150).all (fun i => chunkValid (4651 + i) (W9.getD i 0)) = true := by
  decide +kernel

private theorem use9 (n : ℕ) (hlo : 4650 < n) (hhi : n ≤ 4800) :
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) < Real.sqrt (2 * n) * Real.log (5 * n) ∧
      (n - (p * np n - 1)).Prime ∧ (n + (p * np n - 1)).Prime := by
  have hiI : n - 4651 < 150 := by omega
  have h := List.all_eq_true.mp c9 (n - 4651) (List.mem_range.mpr hiI)
  simp only [chunkValid, Bool.and_eq_true, decide_eq_true_eq] at h
  have heq : 4651 + (n - 4651) = n := by omega
  rw [heq] at h
  refine ⟨W9.getD (n - 4651) 0, h.1.1.1, ?_, sound h.1.2, sound h.2⟩
  exact bound n (W9.getD (n - 4651) 0) (by omega) h.1.1.2


set_option maxRecDepth 4000 in
private def W10 : List ℕ := [13, 83, 11, 83, 13, 157, 7, 5, 23, 11, 61, 61, 157, 167, 3, 47, 127, 43, 181, 59, 89, 5, 151, 19, 37, 47, 107, 53, 43, 79, 31, 23, 101, 89, 37, 67, 241, 53, 23, 59, 163, 163, 61, 23, 59, 29, 31, 31, 61, 59, 53, 131, 37, 67, 97, 83, 137, 23, 61, 37, 73, 71, 47, 53, 67, 3, 37, 701, 83, 41, 73, 43, 61, 2, 59, 47, 61, 73, 79, 5, 89, 11, 7, 43, 73, 83, 17, 53, 199, 7, 61, 173, 17, 47, 79, 103, 37, 11, 11, 89, 31, 43, 307, 17, 29, 2, 31, 103, 79, 11, 23, 41, 97, 3, 193, 83, 41, 53, 103, 139, 13, 23, 47, 137, 7, 67, 67, 5, 41, 11, 13, 31, 277, 2, 3, 17, 7, 3, 31, 2, 11, 5, 67, 7, 13, 29, 5, 23, 19, 31]

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem c10 :
    (List.range 150).all (fun i => chunkValid (4801 + i) (W10.getD i 0)) = true := by
  decide +kernel

private theorem use10 (n : ℕ) (hlo : 4800 < n) (hhi : n ≤ 4950) :
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) < Real.sqrt (2 * n) * Real.log (5 * n) ∧
      (n - (p * np n - 1)).Prime ∧ (n + (p * np n - 1)).Prime := by
  have hiI : n - 4801 < 150 := by omega
  have h := List.all_eq_true.mp c10 (n - 4801) (List.mem_range.mpr hiI)
  simp only [chunkValid, Bool.and_eq_true, decide_eq_true_eq] at h
  have heq : 4801 + (n - 4801) = n := by omega
  rw [heq] at h
  refine ⟨W10.getD (n - 4801) 0, h.1.1.1, ?_, sound h.1.2, sound h.2⟩
  exact bound n (W10.getD (n - 4801) 0) (by omega) h.1.1.2


set_option maxRecDepth 4000 in
private def W11 : List ℕ := [19, 11, 17, 2, 13, 7, 157, 41, 29, 5, 43, 3, 7, 23, 23, 17, 37, 13, 19, 2, 3, 11, 31, 19, 19, 17, 11, 5, 43, 7, 13, 53, 11, 113, 19, 7, 37, 11, 23, 2, 19, 61, 7, 29, 29, 2, 277, 3, 13, 41, 3, 5, 37, 3, 7, 2, 5, 53, 43, 109, 13, 5, 11, 23, 7, 3, 7, 41, 83, 131, 19, 43, 37, 29, 53, 17, 61, 43, 31, 5, 29, 23, 67, 13, 43, 59, 71, 41, 109, 19, 19, 53, 71, 17, 7, 37, 61, 53, 11, 29, 31, 181, 61, 17, 5, 23, 181, 61, 61, 11, 41, 53, 127, 7, 43, 167, 47, 5, 19, 127, 139, 101, 107, 53, 73, 13, 487, 101, 3, 11, 73, 3, 97, 2, 83, 47, 67, 61, 13, 5, 11, 53, 7, 7, 19, 29, 11, 11, 163, 7]

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem c11 :
    (List.range 150).all (fun i => chunkValid (4951 + i) (W11.getD i 0)) = true := by
  decide +kernel

private theorem use11 (n : ℕ) (hlo : 4950 < n) (hhi : n ≤ 5100) :
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) < Real.sqrt (2 * n) * Real.log (5 * n) ∧
      (n - (p * np n - 1)).Prime ∧ (n + (p * np n - 1)).Prime := by
  have hiI : n - 4951 < 150 := by omega
  have h := List.all_eq_true.mp c11 (n - 4951) (List.mem_range.mpr hiI)
  simp only [chunkValid, Bool.and_eq_true, decide_eq_true_eq] at h
  have heq : 4951 + (n - 4951) = n := by omega
  rw [heq] at h
  refine ⟨W11.getD (n - 4951) 0, h.1.1.1, ?_, sound h.1.2, sound h.2⟩
  exact bound n (W11.getD (n - 4951) 0) (by omega) h.1.1.2


set_option maxRecDepth 4000 in
private def W12 : List ℕ := [79, 191, 5, 2, 67, 109, 7, 83, 11, 2, 61, 163, 7, 17, 113, 2, 31, 151, 61, 17, 113, 23, 151, 37, 103, 23, 41, 53, 43, 97, 349, 83, 47, 17, 37, 193, 31, 83, 41, 71, 139, 103, 37, 23, 137, 17, 127, 31, 31, 2, 131, 23, 151, 37, 43, 53, 11, 83, 13, 37, 163, 5, 17, 23, 67, 7, 61, 11, 3, 29, 19, 13, 7, 149, 5, 29, 97, 151, 103, 5, 29, 113, 97, 3, 163, 83, 41, 5, 43, 19, 223, 23, 5, 113, 43, 127, 31, 353, 11, 17, 31, 61, 7, 17, 233, 107, 127, 103, 199, 11, 23, 101, 61, 67, 19, 23, 131, 5, 181, 109, 13, 293, 257, 29, 37, 103, 277, 41, 3, 2, 43, 3, 211, 2, 3, 89, 67, 43, 43, 47, 191, 83, 157, 97, 37, 29, 101, 443, 13, 139]

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem c12 :
    (List.range 150).all (fun i => chunkValid (5101 + i) (W12.getD i 0)) = true := by
  decide +kernel

private theorem use12 (n : ℕ) (hlo : 5100 < n) (hhi : n ≤ 5250) :
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) < Real.sqrt (2 * n) * Real.log (5 * n) ∧
      (n - (p * np n - 1)).Prime ∧ (n + (p * np n - 1)).Prime := by
  have hiI : n - 5101 < 150 := by omega
  have h := List.all_eq_true.mp c12 (n - 5101) (List.mem_range.mpr hiI)
  simp only [chunkValid, Bool.and_eq_true, decide_eq_true_eq] at h
  have heq : 5101 + (n - 5101) = n := by omega
  rw [heq] at h
  refine ⟨W12.getD (n - 5101) 0, h.1.1.1, ?_, sound h.1.2, sound h.2⟩
  exact bound n (W12.getD (n - 5101) 0) (by omega) h.1.1.2


set_option maxRecDepth 4000 in
private def W13 : List ℕ := [73, 11, 167, 89, 19, 13, 151, 11, 23, 131, 73, 193, 151, 17, 167, 29, 7, 151, 151, 5, 11, 83, 37, 127, 157, 2, 5, 23, 19, 67, 163, 11, 131, 83, 13, 67, 61, 5, 59, 29, 13, 61, 127, 29, 149, 59, 37, 13, 181, 2, 23, 11, 7, 67, 109, 2, 137, 71, 73, 7, 103, 41, 11, 17, 19, 193, 211, 41, 89, 47, 13, 13, 97, 47, 23, 47, 67, 3, 103, 11, 101, 53, 61, 37, 13, 29, 101, 53, 43, 151, 109, 5, 71, 89, 37, 37, 67, 23, 3, 137, 43, 103, 127, 23, 53, 149, 61, 31, 79, 29, 53, 41, 31, 43, 43, 17, 71, 23, 19, 19, 193, 11, 41, 137, 43, 37, 31, 53, 29, 17, 103, 61, 37, 2, 53, 89, 7, 151, 43, 2, 41, 23, 7, 7, 163, 2, 11, 83, 19, 7]

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem c13 :
    (List.range 150).all (fun i => chunkValid (5251 + i) (W13.getD i 0)) = true := by
  decide +kernel

private theorem use13 (n : ℕ) (hlo : 5250 < n) (hhi : n ≤ 5400) :
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) < Real.sqrt (2 * n) * Real.log (5 * n) ∧
      (n - (p * np n - 1)).Prime ∧ (n + (p * np n - 1)).Prime := by
  have hiI : n - 5251 < 150 := by omega
  have h := List.all_eq_true.mp c13 (n - 5251) (List.mem_range.mpr hiI)
  simp only [chunkValid, Bool.and_eq_true, decide_eq_true_eq] at h
  have heq : 5251 + (n - 5251) = n := by omega
  rw [heq] at h
  refine ⟨W13.getD (n - 5251) 0, h.1.1.1, ?_, sound h.1.2, sound h.2⟩
  exact bound n (W13.getD (n - 5251) 0) (by omega) h.1.1.2


set_option maxRecDepth 4000 in
private def W14 : List ℕ := [79, 53, 5, 89, 13, 7, 241, 5, 11, 2, 31, 3, 7, 53, 3, 2, 67, 13, 13, 11, 23, 5, 151, 13, 7, 23, 11, 5, 13, 7, 13, 23, 17, 2, 37, 3, 7, 23, 3, 2, 43, 31, 7, 29, 5, 2, 31, 151, 31, 17, 53, 53, 67, 37, 109, 179, 71, 11, 19, 31, 19, 11, 191, 29, 67, 79, 37, 191, 53, 17, 31, 43, 31, 2, 5, 23, 7, 43, 43, 2, 3, 23, 211, 43, 37, 23, 17, 41, 13, 7, 13, 5, 11, 149, 13, 13, 61, 11, 23, 11, 19, 13, 61, 2, 3, 29, 67, 181, 61, 5, 11, 5, 7, 7, 13, 173, 11, 53, 13, 19, 43, 131, 5, 2, 7, 3, 97, 23, 3, 47, 61, 13, 31, 29, 29, 17, 37, 61, 19, 17, 23, 11, 127, 7, 19, 23, 17, 11, 43, 37]

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem c14 :
    (List.range 150).all (fun i => chunkValid (5401 + i) (W14.getD i 0)) = true := by
  decide +kernel

private theorem use14 (n : ℕ) (hlo : 5400 < n) (hhi : n ≤ 5550) :
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) < Real.sqrt (2 * n) * Real.log (5 * n) ∧
      (n - (p * np n - 1)).Prime ∧ (n + (p * np n - 1)).Prime := by
  have hiI : n - 5401 < 150 := by omega
  have h := List.all_eq_true.mp c14 (n - 5401) (List.mem_range.mpr hiI)
  simp only [chunkValid, Bool.and_eq_true, decide_eq_true_eq] at h
  have heq : 5401 + (n - 5401) = n := by omega
  rw [heq] at h
  refine ⟨W14.getD (n - 5401) 0, h.1.1.1, ?_, sound h.1.2, sound h.2⟩
  exact bound n (W14.getD (n - 5401) 0) (by omega) h.1.1.2


set_option maxRecDepth 4000 in
private def W15 : List ℕ := [31, 11, 71, 53, 37, 13, 127, 41, 83, 2, 31, 31, 7, 47, 59, 2, 127, 3, 13, 137, 3, 5, 67, 37, 7, 47, 5, 83, 61, 31, 61, 5, 101, 29, 67, 3, 61, 41, 59, 17, 61, 31, 31, 59, 89, 47, 97, 13, 43, 47, 83, 11, 211, 43, 37, 17, 17, 23, 103, 19, 31, 41, 41, 17, 43, 13, 37, 113, 29, 59, 31, 61, 61, 17, 227, 29, 157, 61, 61, 107, 59, 5, 61, 79, 13, 53, 47, 101, 163, 349, 19, 71, 5, 2, 7, 3, 7, 5, 3, 2, 61, 3, 7, 2, 3, 2, 127, 43, 79, 5, 23, 11, 7, 3, 19, 137, 17, 11, 139, 7, 13, 11, 17, 53, 19, 13, 151, 53, 11, 11, 13, 193, 61, 17, 17, 2, 31, 3, 163, 11, 3, 5, 211, 157, 7, 23, 5, 23, 43, 211]

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem c15 :
    (List.range 150).all (fun i => chunkValid (5551 + i) (W15.getD i 0)) = true := by
  decide +kernel

private theorem use15 (n : ℕ) (hlo : 5550 < n) (hhi : n ≤ 5700) :
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) < Real.sqrt (2 * n) * Real.log (5 * n) ∧
      (n - (p * np n - 1)).Prime ∧ (n + (p * np n - 1)).Prime := by
  have hiI : n - 5551 < 150 := by omega
  have h := List.all_eq_true.mp c15 (n - 5551) (List.mem_range.mpr hiI)
  simp only [chunkValid, Bool.and_eq_true, decide_eq_true_eq] at h
  have heq : 5551 + (n - 5551) = n := by omega
  rw [heq] at h
  refine ⟨W15.getD (n - 5551) 0, h.1.1.1, ?_, sound h.1.2, sound h.2⟩
  exact bound n (W15.getD (n - 5551) 0) (by omega) h.1.1.2


set_option maxRecDepth 4000 in
private def W16 : List ℕ := [43, 5, 47, 23, 13, 3, 151, 281, 41, 71, 73, 163, 31, 2, 23, 17, 67, 13, 19, 41, 29, 11, 307, 7, 67, 29, 11, 113, 13, 7, 109, 41, 17, 23, 67, 43, 307, 23, 3, 2, 73, 43, 7, 53, 5, 2, 37, 523, 103, 17, 41, 53, 61, 19, 67, 23, 101, 11, 43, 61, 19, 11, 107, 53, 97, 13, 241, 131, 53, 11, 31, 151, 151, 17, 83, 47, 37, 31, 43, 137, 3, 23, 67, 37, 7, 47, 5, 83, 73, 67, 373, 5, 827, 23, 13, 3, 61, 41, 59, 11, 61, 181, 67, 2, 23, 59, 7, 163, 19, 2, 11, 233, 31, 7, 37, 17, 5, 131, 79, 19, 31, 11, 17, 2, 19, 7, 127, 11, 23, 5, 19, 13, 7, 17, 23, 23, 31, 181, 13, 29, 3, 101, 37, 3, 7, 2, 5, 5, 139, 79]

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem c16 :
    (List.range 150).all (fun i => chunkValid (5701 + i) (W16.getD i 0)) = true := by
  decide +kernel

private theorem use16 (n : ℕ) (hlo : 5700 < n) (hhi : n ≤ 5850) :
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) < Real.sqrt (2 * n) * Real.log (5 * n) ∧
      (n - (p * np n - 1)).Prime ∧ (n + (p * np n - 1)).Prime := by
  have hiI : n - 5701 < 150 := by omega
  have h := List.all_eq_true.mp c16 (n - 5701) (List.mem_range.mpr hiI)
  simp only [chunkValid, Bool.and_eq_true, decide_eq_true_eq] at h
  have heq : 5701 + (n - 5701) = n := by omega
  rw [heq] at h
  refine ⟨W16.getD (n - 5701) 0, h.1.1.1, ?_, sound h.1.2, sound h.2⟩
  exact bound n (W16.getD (n - 5701) 0) (by omega) h.1.1.2


set_option maxRecDepth 4000 in
private def W17 : List ℕ := [31, 5, 5, 2, 7, 3, 67, 5, 3, 5, 19, 3, 7, 2, 5, 89, 61, 43, 13, 5, 11, 41, 7, 3, 7, 113, 167, 233, 19, 37, 43, 11, 41, 227, 19, 19, 37, 5, 149, 17, 13, 193, 151, 17, 29, 29, 31, 241, 109, 2, 23, 11, 37, 157, 163, 53, 47, 83, 31, 7, 43, 101, 11, 47, 13, 19, 37, 11, 281, 149, 19, 61, 241, 29, 3, 113, 61, 13, 79, 41, 149, 53, 7, 37, 109, 47, 71, 641, 43, 7, 103, 23, 101, 47, 43, 67, 97, 41, 89, 47, 103, 43, 127, 29, 53, 59, 31, 193, 79, 11, 83, 41, 67, 79, 43, 83, 41, 281, 43, 37, 103, 191, 71, 47, 37, 163, 97, 83, 101, 29, 241, 43, 61, 2, 59, 53, 61, 43, 163, 71, 53, 71, 97, 7, 43, 29, 11, 23, 13, 37]

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem c17 :
    (List.range 150).all (fun i => chunkValid (5851 + i) (W17.getD i 0)) = true := by
  decide +kernel

private theorem use17 (n : ℕ) (hlo : 5850 < n) (hhi : n ≤ 6000) :
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) < Real.sqrt (2 * n) * Real.log (5 * n) ∧
      (n - (p * np n - 1)).Prime ∧ (n + (p * np n - 1)).Prime := by
  have hiI : n - 5851 < 150 := by omega
  have h := List.all_eq_true.mp c17 (n - 5851) (List.mem_range.mpr hiI)
  simp only [chunkValid, Bool.and_eq_true, decide_eq_true_eq] at h
  have heq : 5851 + (n - 5851) = n := by omega
  rw [heq] at h
  refine ⟨W17.getD (n - 5851) 0, h.1.1.1, ?_, sound h.1.2, sound h.2⟩
  exact bound n (W17.getD (n - 5851) 0) (by omega) h.1.1.2


set_option maxRecDepth 4000 in
private def W18 : List ℕ := [79, 71, 197, 107, 109, 73, 127, 11, 3, 29, 163, 13, 61, 17, 29, 179, 31, 163, 181, 5, 179, 71, 181, 7, 19, 89, 17, 53, 19, 67, 181, 11, 5, 83, 97, 97, 31, 5, 29, 2, 13, 3, 37, 29, 3, 83, 67, 3, 43, 2, 23, 113, 151, 13, 13, 23, 11, 11, 31, 7, 19, 41, 11, 29, 37, 7, 211, 11, 23, 2, 19, 31, 7, 107, 47, 2, 67, 373, 13, 17, 53, 5, 31, 3, 7, 29, 191, 23, 43, 31, 139, 41, 41, 29, 7, 3, 241, 23, 53, 11, 13, 223, 31, 47, 17, 233, 7, 61, 43, 11, 11, 11, 61, 43, 37, 53, 5, 23, 139, 109, 31, 5, 11, 137, 73, 3, 7, 71, 83, 239, 43, 43, 67, 233, 83, 47, 7, 3, 61, 107, 11, 5, 31, 67, 67, 29, 5, 41, 139, 31]

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem c18 :
    (List.range 150).all (fun i => chunkValid (6001 + i) (W18.getD i 0)) = true := by
  decide +kernel

private theorem use18 (n : ℕ) (hlo : 6000 < n) (hhi : n ≤ 6150) :
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) < Real.sqrt (2 * n) * Real.log (5 * n) ∧
      (n - (p * np n - 1)).Prime ∧ (n + (p * np n - 1)).Prime := by
  have hiI : n - 6001 < 150 := by omega
  have h := List.all_eq_true.mp c18 (n - 6001) (List.mem_range.mpr hiI)
  simp only [chunkValid, Bool.and_eq_true, decide_eq_true_eq] at h
  have heq : 6001 + (n - 6001) = n := by omega
  rw [heq] at h
  refine ⟨W18.getD (n - 6001) 0, h.1.1.1, ?_, sound h.1.2, sound h.2⟩
  exact bound n (W18.getD (n - 6001) 0) (by omega) h.1.1.2


set_option maxRecDepth 4000 in
private def W19 : List ℕ := [61, 11, 11, 59, 43, 73, 7, 23, 59, 59, 61, 223, 211, 17, 53, 17, 37, 3, 79, 59, 29, 53, 31, 37, 43, 23, 167, 263, 79, 19, 19, 41, 197, 17, 13, 7, 151, 71, 59, 29, 79, 73, 151, 47, 23, 17, 67, 73, 79, 2, 3, 83, 61, 37, 7, 47, 5, 5, 13, 19, 61, 5, 17, 2, 43, 3, 127, 23, 3, 5, 79, 13, 7, 47, 5, 173, 31, 151, 19, 17, 131, 71, 31, 7, 37, 17, 41, 5, 19, 19, 31, 11, 101, 17, 43, 13, 31, 53, 29, 11, 79, 3, 571, 17, 83, 23, 61, 43, 13, 2, 41, 281, 7, 67, 37, 2, 5, 53, 181, 37, 73, 233, 5, 2, 13, 73, 61, 5, 23, 41, 19, 3, 541, 149, 17, 29, 31, 43, 13, 11, 71, 23, 7, 37, 67, 17, 41, 41, 13, 19]

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem c19 :
    (List.range 150).all (fun i => chunkValid (6151 + i) (W19.getD i 0)) = true := by
  decide +kernel

private theorem use19 (n : ℕ) (hlo : 6150 < n) (hhi : n ≤ 6300) :
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) < Real.sqrt (2 * n) * Real.log (5 * n) ∧
      (n - (p * np n - 1)).Prime ∧ (n + (p * np n - 1)).Prime := by
  have hiI : n - 6151 < 150 := by omega
  have h := List.all_eq_true.mp c19 (n - 6151) (List.mem_range.mpr hiI)
  simp only [chunkValid, Bool.and_eq_true, decide_eq_true_eq] at h
  have heq : 6151 + (n - 6151) = n := by omega
  rw [heq] at h
  refine ⟨W19.getD (n - 6151) 0, h.1.1.1, ?_, sound h.1.2, sound h.2⟩
  exact bound n (W19.getD (n - 6151) 0) (by omega) h.1.1.2


set_option maxRecDepth 4000 in
private def W20 : List ℕ := [73, 251, 41, 17, 7, 3, 31, 5, 53, 17, 13, 13, 67, 2, 29, 23, 7, 31, 19, 2, 23, 11, 7, 7, 97, 2, 11, 251, 31, 7, 31, 11, 5, 17, 19, 13, 37, 11, 23, 2, 13, 13, 127, 23, 17, 113, 127, 3, 13, 227, 23, 5, 37, 13, 13, 2, 5, 11, 31, 19, 19, 233, 5, 2, 109, 7, 7, 41, 11, 2, 19, 181, 7, 59, 23, 2, 277, 163, 19, 47, 71, 23, 67, 3, 13, 83, 167, 5, 61, 19, 31, 41, 5, 17, 79, 37, 31, 101, 71, 11, 73, 73, 67, 23, 17, 23, 397, 61, 13, 41, 59, 71, 61, 79, 37, 29, 131, 101, 31, 31, 61, 263, 107, 2, 67, 127, 127, 71, 41, 197, 43, 61, 37, 59, 47, 47, 127, 163, 13, 41, 89, 53, 127, 43, 103, 59, 131, 11, 151, 61]

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem c20 :
    (List.range 150).all (fun i => chunkValid (6301 + i) (W20.getD i 0)) = true := by
  decide +kernel

private theorem use20 (n : ℕ) (hlo : 6300 < n) (hhi : n ≤ 6450) :
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) < Real.sqrt (2 * n) * Real.log (5 * n) ∧
      (n - (p * np n - 1)).Prime ∧ (n + (p * np n - 1)).Prime := by
  have hiI : n - 6301 < 150 := by omega
  have h := List.all_eq_true.mp c20 (n - 6301) (List.mem_range.mpr hiI)
  simp only [chunkValid, Bool.and_eq_true, decide_eq_true_eq] at h
  have heq : 6301 + (n - 6301) = n := by omega
  rw [heq] at h
  refine ⟨W20.getD (n - 6301) 0, h.1.1.1, ?_, sound h.1.2, sound h.2⟩
  exact bound n (W20.getD (n - 6301) 0) (by omega) h.1.1.2


set_option maxRecDepth 4000 in
private def W21 : List ℕ := [31, 233, 101, 47, 67, 127, 97, 53, 11, 5, 13, 73, 67, 53, 17, 53, 271, 103, 103, 11, 3, 53, 331, 73, 7, 89, 5, 71, 181, 79, 139, 5, 197, 239, 37, 3, 61, 83, 41, 59, 163, 283, 127, 53, 167, 149, 241, 163, 31, 101, 29, 53, 151, 103, 229, 29, 197, 83, 61, 19, 43, 113, 41, 17, 67, 79, 37, 23, 29, 71, 31, 151, 97, 83, 5, 23, 37, 103, 79, 131, 41, 53, 271, 7, 139, 23, 17, 5, 151, 127, 13, 11, 191, 47, 157, 13, 127, 281, 3, 2, 31, 313, 127, 53, 83, 53, 7, 3, 13, 5, 11, 5, 241, 7, 13, 2, 5, 71, 211, 61, 103, 5, 5, 2, 7, 3, 31, 113, 3, 101, 19, 163, 37, 137, 23, 17, 67, 271, 19, 5, 29, 23, 241, 7, 43, 53, 107, 11, 271, 19]

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem c21 :
    (List.range 150).all (fun i => chunkValid (6451 + i) (W21.getD i 0)) = true := by
  decide +kernel

private theorem use21 (n : ℕ) (hlo : 6450 < n) (hhi : n ≤ 6600) :
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) < Real.sqrt (2 * n) * Real.log (5 * n) ∧
      (n - (p * np n - 1)).Prime ∧ (n + (p * np n - 1)).Prime := by
  have hiI : n - 6451 < 150 := by omega
  have h := List.all_eq_true.mp c21 (n - 6451) (List.mem_range.mpr hiI)
  simp only [chunkValid, Bool.and_eq_true, decide_eq_true_eq] at h
  have heq : 6451 + (n - 6451) = n := by omega
  rw [heq] at h
  refine ⟨W21.getD (n - 6451) 0, h.1.1.1, ?_, sound h.1.2, sound h.2⟩
  exact bound n (W21.getD (n - 6451) 0) (by omega) h.1.1.2

end OMA.Helpers.A261628R1H2R1H2R1H1

open OMA.Helpers.A261628R1H2R1H2R1H1
open OMA.S_oeis_a261628

theorem OMA.solution : OMA.R_oeis_a261628_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi
  by_cases h : n ≤ 3450
  · exact use0 n hlo h
  by_cases h : n ≤ 3600
  · exact use1 n (by omega) h
  by_cases h : n ≤ 3750
  · exact use2 n (by omega) h
  by_cases h : n ≤ 3900
  · exact use3 n (by omega) h
  by_cases h : n ≤ 4050
  · exact use4 n (by omega) h
  by_cases h : n ≤ 4200
  · exact use5 n (by omega) h
  by_cases h : n ≤ 4350
  · exact use6 n (by omega) h
  by_cases h : n ≤ 4500
  · exact use7 n (by omega) h
  by_cases h : n ≤ 4650
  · exact use8 n (by omega) h
  by_cases h : n ≤ 4800
  · exact use9 n (by omega) h
  by_cases h : n ≤ 4950
  · exact use10 n (by omega) h
  by_cases h : n ≤ 5100
  · exact use11 n (by omega) h
  by_cases h : n ≤ 5250
  · exact use12 n (by omega) h
  by_cases h : n ≤ 5400
  · exact use13 n (by omega) h
  by_cases h : n ≤ 5550
  · exact use14 n (by omega) h
  by_cases h : n ≤ 5700
  · exact use15 n (by omega) h
  by_cases h : n ≤ 5850
  · exact use16 n (by omega) h
  by_cases h : n ≤ 6000
  · exact use17 n (by omega) h
  by_cases h : n ≤ 6150
  · exact use18 n (by omega) h
  by_cases h : n ≤ 6300
  · exact use19 n (by omega) h
  by_cases h : n ≤ 6450
  · exact use20 n (by omega) h
  exact use21 n (by omega) hhi

