import OMAReductions.R_WallSunSun_infinite_isWallSunSunPrime_of_disc_eq_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step WallSunSun.infinite_isWallSunSunPrime_of_disc_eq.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1: contradictory hypotheses (linear_bounds)
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_WallSunSun_infinite_isWallSunSunPrime_of_disc_eq_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro v0
  intro hh0
  intro hh1
  intro hh2
  intro hh3
  exfalso
  try clear hh1
  try clear hh2
  try clear v0
  omega
