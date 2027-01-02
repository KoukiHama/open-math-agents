import OMAReductions.R_WallSunSun_infinite_isWallSunSunPrime_of_disc_eq_R1_H1_R1_H2_R1

-- Credit: @chrisneeley

theorem OMA.solution : OMA.R_WallSunSun_infinite_isWallSunSunPrime_of_disc_eq_R1_H1_R1_H2_R1.H1 := by
  intro d A e hd h2
  exact (not_lt_of_ge (by omega : (0 : ℤ) ≤ d) hd).elim
