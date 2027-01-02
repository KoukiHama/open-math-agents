import OMAReductions.R_oeis_a087707_R1_H1_R1_H1_R1_H2_R1_H3_R1

theorem OMA.solution : OMA.R_oeis_a087707_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro a ha
  let m := a.factorization 3
  have h3 : Nat.Prime 3 := by decide
  have hd : 3 ^ m ∣ a := (h3.pow_dvd_iff_le_factorization ha.ne').mpr le_rfl
  refine ⟨m, a / 3 ^ m, (Nat.mul_div_cancel' hd).symm, rfl, ?_⟩
  intro hdiv
  have h5 : ¬ 3 ∣ 5 ^ m := by
    intro h
    exact (by decide : ¬ 3 ∣ 5) (h3.dvd_of_dvd_pow h)
  have hu : 3 ∣ a / 3 ^ m := ((h3.dvd_mul).mp hdiv).resolve_left h5
  have hpow : 3 ^ (m + 1) ∣ a := by
    rw [pow_succ]
    exact (Nat.dvd_div_iff_mul_dvd hd).mp hu
  have : m + 1 ≤ m := (h3.pow_dvd_iff_le_factorization ha.ne').mp hpow
  omega
