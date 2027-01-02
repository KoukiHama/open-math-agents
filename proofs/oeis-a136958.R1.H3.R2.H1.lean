-- Credit: @CainMinami
import OMAReductions.R_oeis_a136958_R1_H3_R2

open OMA.S_oeis_a136958
open OMA.R_oeis_a136958_R1_H3_R2

private def goodDigit (d : ℕ) : Bool :=
  d == 0 || d == 4 || d == 7 || d == 8

private def goodMod100 (m : ℕ) : Bool :=
  goodDigit (m % 10) && goodDigit (m / 10)

private lemma goodMod100_of_uses {n : ℕ} (h : UsesDigits0478 n) :
    goodMod100 (n % 100) = true := by
  have hm : UsesDigits0478 (n % 100) := by
    simpa only [show (10 : ℕ) ^ 2 = 100 by norm_num] using (parts h 2).1
  set m := n % 100
  have hlt : m < 100 := Nat.mod_lt n (by decide)
  have h1 : goodDigit (m % 10) = true := by
    by_cases hm0 : m = 0
    · simp [hm0, goodDigit]
    · rcases OMA.R_oeis_a136958_R1.uses_last m (Nat.pos_of_ne_zero hm0) hm with
        h' | h' | h' | h' <;> simp [goodDigit, h']
  have h2 : goodDigit (m / 10) = true := by
    by_cases hm10 : m < 10
    · have : m / 10 = 0 := Nat.div_eq_of_lt hm10
      simp [this, goodDigit]
    · have hsec := OMA.R_oeis_a136958_R1.uses_second m (by omega) hm
      have hdiv : m / 10 % 10 = m / 10 := Nat.mod_eq_of_lt (by omega)
      rw [hdiv] at hsec
      rcases hsec with h' | h' | h' | h' <;> simp [goodDigit, h']
  simp [goodMod100, h1, h2]

private lemma mod100_sieve :
    ∀ c ∈ ([1, 11, 17, 21, 31, 33, 41, 42, 45, 49, 51, 61, 71, 81, 91] : List ℕ),
    ∀ x : Fin 100,
      goodMod100 x.val = true → goodMod100 ((c + 96 * x.val) % 100) = true → False := by
  decide

theorem OMA.solution : OMA.R_oeis_a136958_R1_H3_R2.H1 := by
  intro k t hk h48 ht hmem
  set M := (10 : ℕ) ^ t
  set r := k % M
  set q := k / M
  have hMpos : 0 < M := by positivity
  have hdvd : 100 ∣ M := pow_dvd_pow 10 ht
  have hM100 : M % 100 = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have hr48 : r % 100 = 48 := (Nat.mod_mod_of_dvd k hdvd).trans h48
  have hk_eq : k = r + M * q := (Nat.mod_add_div k M).symm
  have hsq_eq : k ^ 2 = r ^ 2 + M * (2 * r * q + M * q ^ 2) := by
    rw [hk_eq]
    ring
  have hdiv_eq : k ^ 2 / M = r ^ 2 / M + (2 * r * q + M * q ^ 2) := by
    rw [hsq_eq, Nat.add_mul_div_left _ _ hMpos]
  have hmod_eq : k ^ 2 / M % 100 = (r ^ 2 / M % 100 + 96 * (q % 100)) % 100 := by
    rw [hdiv_eq]
    have h1 : (2 * r * q + M * q ^ 2) % 100 = 96 * (q % 100) % 100 := by
      rw [Nat.add_mod, Nat.mul_mod M, hM100, zero_mul, Nat.zero_mod, add_zero, Nat.mod_mod,
          Nat.mul_mod (2 * r), Nat.mul_mod 2, hr48]
    rw [Nat.add_mod, h1]
    omega
  have hqx : goodMod100 (q % 100) = true := goodMod100_of_uses (parts hk.1 t).2
  have hky : goodMod100 (k ^ 2 / M % 100) = true := goodMod100_of_uses (parts hk.2 t).2
  rw [hmod_eq] at hky
  exact mod100_sieve (r ^ 2 / M % 100) hmem ⟨q % 100, Nat.mod_lt q (by decide)⟩ hqx hky
