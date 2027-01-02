import OMAReductions.R_oeis_a088983_R1_H1_R1_H1_R1_H2_R1

open OMA.R_oeis_a088983_R1_H1_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a088983_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro e hl he hpow
  obtain ⟨p, k, hp0, hk, hpk⟩ := hpow
  have hp : p.Prime := hp0.nat_prime
  have h2d : 2 ∣ 3 ^ e - 1 := by
    refine Nat.dvd_of_mod_eq_zero ?_
    have hmod : 3 ^ e % 2 = 1 := by
      rw [Nat.pow_mod]
      simp
    omega
  have hmul : 2 * ((3 ^ e - 1) / 2) = 3 ^ e - 1 := Nat.mul_div_cancel' h2d
  have heq : 3 ^ e = 2 * p ^ k + 1 := by
    have hmulk : 3 ^ e - 1 = 2 * p ^ k := by
      symm
      rw [hpk]
      exact hmul
    exact (Nat.sub_eq_iff_eq_add (Nat.one_le_pow e 3 (by decide))).mp hmulk
  have h8 : 3 ^ e % 8 = 3 := threeMod hl he
  have hsub : (3 ^ e - 1) % 8 = 2 := by omega
  have hnot2 : ¬ 2 ∣ (3 ^ e - 1) / 2 := by
    intro hd
    obtain ⟨t, ht⟩ := hd
    have h4 : 3 ^ e - 1 = 4 * t := by
      calc
        3 ^ e - 1 = 2 * ((3 ^ e - 1) / 2) := hmul.symm
        _ = 2 * (2 * t) := by rw [ht]
        _ = 4 * t := by ring
    have hmod4 : (3 ^ e - 1) % 4 = 0 := by
      rw [h4]
      simp
    omega
  have hpne : p ≠ 2 := by
    intro h
    have hd : 2 ∣ (3 ^ e - 1) / 2 := by
      rw [← hpk, h]
      exact dvd_pow_self 2 hk.ne'
    exact hnot2 hd
  have ho : Odd p := hp.odd_of_ne_two hpne
  have hpd : p ∣ 3 ^ e - 1 := by
    have : 3 ^ e - 1 = 2 * p ^ k := by omega
    rw [this]
    exact dvd_mul_of_dvd_right (dvd_pow_self p hk.ne') 2
  have hed : e ∣ p - 1 := orderNine hp he ho (Or.inl hpd)
  have h2 : 2 ∣ p - 1 := by
    have hmod : p % 2 = 1 := Nat.odd_iff.mp ho
    refine Nat.dvd_of_mod_eq_zero ?_
    omega
  have hcop : e.Coprime 2 := Nat.coprime_two_right.mpr (he.odd_of_ne_two (by omega))
  have hprod : e * 2 ∣ p - 1 := hcop.mul_dvd_of_dvd_of_dvd hed h2
  have htwice : 2 * e ∣ p - 1 := by rwa [mul_comm] at hprod
  refine ⟨p, k, hp, htwice, ?_, heq⟩
  intro h3
  obtain ⟨t, ht⟩ := h3
  refine noCube (p ^ t) e (by omega) (Or.inl ?_)
  rw [heq, ht, mul_comm 3 t, pow_mul]
