import OMAReductions.R_oeis_a088983_R1_H1_R1_H1_R1_H2_R1

open OMA.R_oeis_a088983_R1_H1_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a088983_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro e hl he hpow
  obtain ⟨q, l, hq0, hlpos, hql⟩ := hpow
  have hq : q.Prime := hq0.nat_prime
  have h8 : 3 ^ e % 8 = 3 := threeMod hl he
  have h8s : (3 ^ e + 1) % 8 = 4 := by omega
  have h4d : 4 ∣ 3 ^ e + 1 := by
    refine Nat.dvd_of_mod_eq_zero ?_
    omega
  have hmul : 4 * ((3 ^ e + 1) / 4) = 3 ^ e + 1 := Nat.mul_div_cancel' h4d
  have heq : 3 ^ e + 1 = 4 * q ^ l := by
    have hmulk : 4 * q ^ l = 3 ^ e + 1 := by
      rw [hql]
      exact hmul
    exact hmulk.symm
  have hnot2 : ¬ 2 ∣ (3 ^ e + 1) / 4 := by
    intro hd
    obtain ⟨t, ht⟩ := hd
    have h8t : 3 ^ e + 1 = 8 * t := by
      calc
        3 ^ e + 1 = 4 * ((3 ^ e + 1) / 4) := hmul.symm
        _ = 4 * (2 * t) := by rw [ht]
        _ = 8 * t := by ring
    have : (3 ^ e + 1) % 8 = 0 := by
      rw [h8t]
      simp
    omega
  have hqne : q ≠ 2 := by
    intro h
    have hd : 2 ∣ (3 ^ e + 1) / 4 := by
      rw [← hql, h]
      exact dvd_pow_self 2 hlpos.ne'
    exact hnot2 hd
  have ho : Odd q := hq.odd_of_ne_two hqne
  have hqd : q ∣ 3 ^ e + 1 := by
    rw [heq]
    exact dvd_mul_of_dvd_right (dvd_pow_self q hlpos.ne') 4
  have hed : e ∣ q - 1 := orderNine hq he ho (Or.inr hqd)
  have h2 : 2 ∣ q - 1 := by
    have hmod : q % 2 = 1 := Nat.odd_iff.mp ho
    refine Nat.dvd_of_mod_eq_zero ?_
    omega
  have hlodd : Odd l := by
    rw [Nat.odd_iff]
    by_contra hev
    have heven : Even l := by
      rw [Nat.even_iff]
      omega
    obtain ⟨s, hs⟩ := even_iff_two_dvd.mp heven
    let n : ℕ := 2 * q ^ s
    have hn : 1 ≤ n := by
      have : 1 ≤ q ^ s := Nat.one_le_pow s q hq.pos
      omega
    have hm : n ^ 2 = 3 ^ e + 1 := by
      calc
        n ^ 2 = (2 * q ^ s) ^ 2 := rfl
        _ = 4 * (q ^ s) ^ 2 := by ring
        _ = 4 * q ^ (2 * s) := by rw [← pow_mul, mul_comm s 2]
        _ = 4 * q ^ l := by rw [← hs]
        _ = 3 ^ e + 1 := by rw [← heq]
    have hprod : (n - 1) * (n + 1) = 3 ^ e := by
      have hcancel : (n - 1) * (n + 1) + 1 = n * n := by
        have hback : n - 1 + 1 = n := Nat.sub_add_cancel hn
        calc
          (n - 1) * (n + 1) + 1 = (n - 1) * n + (n - 1) + 1 := by
            rw [mul_add, mul_one]
          _ = (n - 1) * n + n := by omega
          _ = (n - 1) * n + 1 * n := by rw [one_mul]
          _ = ((n - 1) + 1) * n := by rw [← add_mul]
          _ = n * n := by rw [hback]
      have : n * n = n ^ 2 := by ring
      omega
    have hg1 : (n - 1).gcd (n + 1) = 1 := by
      have hd := Nat.dvd_sub (gcd_dvd_right (n - 1) (n + 1)) (gcd_dvd_left (n - 1) (n + 1))
      have hdiff : (n + 1) - (n - 1) = 2 := by omega
      rw [hdiff] at hd
      rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h2
      · exact h1
      · exfalso
        have : 2 ∣ n - 1 := by
          rw [← h2]
          exact gcd_dvd_left _ _
        have : (n - 1) % 2 = 0 := Nat.mod_eq_zero_of_dvd this
        have : (n - 1) % 2 = 1 := by omega
        omega
    have hunit : IsUnit ((n - 1).gcd (n + 1)) := by
      rw [hg1]
      exact isUnit_one
    obtain ⟨d, hd⟩ := exists_eq_pow_of_mul_eq_pow hunit hprod
    have hdvd : d ^ e ∣ 3 ^ e := by
      rw [← hd, ← hprod]
      exact dvd_mul_right (n - 1) (n + 1)
    have hde : d ∣ 3 := (Nat.pow_dvd_pow_iff (by omega : e ≠ 0)).mp hdvd
    rcases (Nat.dvd_prime Nat.prime_three).mp hde with rfl | rfl
    · have hn1 : n - 1 = 1 := by rw [hd, one_pow]
      have : n + 1 = 3 := by omega
      have : 3 = 3 ^ e := by simpa [hn1, this] using hprod
      have : e = 1 := (Nat.pow_right_injective (by decide : 1 < 3)) (by simpa using this.symm)
      omega
    · have hn1 : n - 1 = 3 ^ e := by rw [hd]
      have : 3 ^ e * (n + 1) = 3 ^ e := by simpa [hn1] using hprod
      have hpos : 0 < 3 ^ e := Nat.pos_of_ne_zero (pow_ne_zero _ (by decide))
      have : n + 1 = 1 := Nat.mul_left_cancel hpos (by simpa using this)
      omega
  have hqne3 : q ≠ 3 := by
    intro h
    rw [h] at hqd
    have : (3 ^ e + 1) % 3 = 0 := Nat.mod_eq_zero_of_dvd hqd
    have : (3 ^ e + 1) % 3 = 1 := by
      have : 3 ^ e % 3 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 3 he.ne_zero)
      omega
    omega
  have h3d : 3 ∣ q - 1 := by
    have hres : q % 3 = 1 := by
      have hcases : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
      rcases hcases with h0 | h1 | h2
      · exfalso
        have : q = 3 :=
          ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp (Nat.dvd_of_mod_eq_zero h0)).symm
        exact hqne3 this
      · exact h1
      · exfalso
        have hqz : (q : ZMod 3) = 2 := by
          rw [← ZMod.natCast_mod q 3, h2]
          rfl
        have hpow2 : (2 : ZMod 3) ^ l = 2 := by
          obtain ⟨j, hj⟩ := hlodd
          rw [hj, pow_succ, pow_mul]
          have : (2 : ZMod 3) ^ 2 = 1 := by decide
          rw [this, one_pow, one_mul]
        have hleft : ((3 : ℕ) : ZMod 3) ^ e + 1 = 1 := by
          have : ((3 : ℕ) : ZMod 3) = 0 := by decide
          rw [this, zero_pow (by omega : e ≠ 0), zero_add]
        have hright : (4 : ZMod 3) * (q : ZMod 3) ^ l = 2 := by
          rw [hqz, hpow2]
          decide
        have heqz : ((3 ^ e + 1 : ℕ) : ZMod 3) = ((4 * q ^ l : ℕ) : ZMod 3) :=
          congrArg Nat.cast heq
        have heqz' : ((3 : ℕ) : ZMod 3) ^ e + 1 = (4 : ZMod 3) * (q : ZMod 3) ^ l := by
          simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using heqz
        rw [hleft, hright] at heqz'
        exact absurd heqz' (by decide : (1 : ZMod 3) ≠ 2)
    refine Nat.dvd_of_mod_eq_zero ?_
    omega
  have h6 : 6 ∣ q - 1 := by
    have hcop : Nat.Coprime 2 3 := by decide
    simpa using hcop.mul_dvd_of_dvd_of_dvd h2 h3d
  have hcope : e.Coprime 6 := (he.coprime_iff_not_dvd).mpr (by
    intro hd
    have : e ≤ 6 := Nat.le_of_dvd (by decide) hd
    omega)
  have hprod6 : e * 6 ∣ q - 1 := hcope.mul_dvd_of_dvd_of_dvd hed h6
  have hsix : 6 * e ∣ q - 1 := by rwa [mul_comm] at hprod6
  refine ⟨q, l, hq, hsix, hlodd, ?_, heq⟩
  intro h3
  obtain ⟨t, ht⟩ := h3
  refine noCube (q ^ t) e (by omega) (Or.inr ?_)
  rw [heq, ht, mul_comm 3 t, pow_mul]
