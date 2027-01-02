import OMAReductions.R_oeis_a256775_R1_H2_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a256775_R1_H2_R1_H2_R1.H2 := by
  intro n p q hn hp hq hpq hprod hlt
  have hppos : 0 < p := hp.pos
  have hqpos : 0 < q := hq.pos
  have hdiv : (n ^ 2 + 81) / q = p := by
    rw [hprod]
    exact Nat.mul_div_left p hqpos
  have hqbig : 42 ≤ q := by
    by_contra h
    have hqle : q ≤ 41 := by omega
    have hple : p ≤ 41 := le_trans hpq hqle
    have hprodle : p * q ≤ 41 * 41 := Nat.mul_le_mul hple hqle
    have hn42 : 42 ≤ n := by omega
    have hlow : 42 ^ 2 + 81 ≤ n ^ 2 + 81 :=
      Nat.add_le_add_right (Nat.pow_le_pow_left hn42 2) 81
    have hup : n ^ 2 + 81 ≤ 41 * 41 := by
      rw [hprod]
      exact hprodle
    have : 42 ^ 2 + 81 ≤ 41 * 41 := le_trans hlow hup
    norm_num at this
  have hnq : n < q := by
    have hsq : n ^ 2 < q ^ 2 := by
      have hle : p * q ≤ q * q := Nat.mul_le_mul_right q hpq
      have : n ^ 2 + 81 ≤ q ^ 2 := by
        rw [hprod]
        simpa [pow_two] using hle
      omega
    exact (Nat.pow_lt_pow_iff_left (n := 2) (by decide)).1 hsq
  have heven : n % 2 = 0 := by
    by_contra hodd
    have ho : Odd n := Nat.not_even_iff_odd.mp (by simpa [Nat.even_iff] using hodd)
    have hsqodd : Odd (n ^ 2) := ho.pow
    have h81 : Odd 81 := by decide
    have he : Even (n ^ 2 + 81) := hsqodd.add_odd h81
    rw [hprod] at he
    rcases Nat.even_mul.mp he with hpe | hqe
    · have hp2 : p = 2 := (Nat.Prime.even_iff hp).1 hpe
      have : p * q < 8 := by
        simpa [hp2, show (2 : ℕ) ^ 3 = 8 by decide] using hlt
      have : q < 4 := by omega
      omega
    · have hq2 : q = 2 := (Nat.Prime.even_iff hq).1 hqe
      omega
  haveI : Fact q.Prime := ⟨hq⟩
  have hmod : q % 4 = 1 := by
    have hsq : (n : ZMod q) ^ 2 = -81 := by
      have h0 : ((n ^ 2 + 81 : ℕ) : ZMod q) = 0 :=
        (ZMod.natCast_eq_zero_iff (n ^ 2 + 81) q).2 (by
          rw [hprod]
          exact Nat.dvd_mul_left q p)
      have : (n : ZMod q) ^ 2 + 81 = 0 := by
        simpa [Nat.cast_add, Nat.cast_pow] using h0
      exact (eq_neg_iff_add_eq_zero).2 this
    have h9 : (9 : ZMod q) ≠ 0 := by
      intro h
      have hdvd : q ∣ 9 := (ZMod.natCast_eq_zero_iff 9 q).1 h
      have : q ≤ 9 := Nat.le_of_dvd (by decide) hdvd
      omega
    let i : ZMod q := (n : ZMod q) * (9 : ZMod q)⁻¹
    have hi : i ^ 2 = -1 := by
      have h81 : (81 : ZMod q) = 9 ^ 2 := by norm_num
      have hne : (9 : ZMod q) ^ 2 ≠ 0 := by
        intro h
        exact h9 (sq_eq_zero_iff.mp h)
      have hc : ((9 : ZMod q) ^ 2) * ((9 : ZMod q) ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hne
      calc
        i ^ 2 = (n : ZMod q) ^ 2 * ((9 : ZMod q) ^ 2)⁻¹ := by
          simp [i, mul_pow, inv_pow]
        _ = -81 * ((9 : ZMod q) ^ 2)⁻¹ := by rw [hsq]
        _ = -((9 : ZMod q) ^ 2) * ((9 : ZMod q) ^ 2)⁻¹ := by rw [h81]
        _ = -1 := by linear_combination -hc
    have hsquare : IsSquare (-1 : ZMod q) := ⟨i, by rw [pow_two] at hi; exact hi.symm⟩
    have hne3 : q % 4 ≠ 3 := (ZMod.exists_sq_eq_neg_one_iff (p := q)).1 hsquare
    have h2 : q % 2 = 1 := by
      have : q ≠ 2 := by omega
      exact (Nat.Prime.mod_two_eq_one_iff_ne_two hq).2 this
    omega
  have hcube : q ^ 3 < (n ^ 2 + 81) ^ 2 := by
    rw [hprod]
    have hqlt : q < p ^ 2 := by
      have : p * q < p * p ^ 2 := by
        simpa [pow_succ, pow_two, mul_assoc] using hlt
      exact (Nat.mul_lt_mul_left hppos).1 this
    have hpos2 : 0 < q ^ 2 := Nat.pow_pos hqpos
    have : q * q ^ 2 < p ^ 2 * q ^ 2 := Nat.mul_lt_mul_of_pos_right hqlt hpos2
    simpa [pow_succ, pow_two, mul_pow, mul_comm, mul_left_comm, mul_assoc] using this
  exact ⟨hnq, heven, hmod, hcube, hdiv⟩
