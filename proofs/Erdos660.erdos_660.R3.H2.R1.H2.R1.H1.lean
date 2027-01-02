import OMAReductions.R_Erdos660_erdos_660_R3_H2_R1_H2_R1

-- Step Erdos660.erdos_660.R3.H2.R1.H2.R1.H1: contradictory hypotheses (linear_bounds)
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_Erdos660_erdos_660_R3_H2_R1_H2_R1.H1 := by
  intro v0
  intro hh0
  intro hh1
  intro hh2
  intro hh3
  exfalso
  try clear hh1
  try clear hh2
  try clear v0
  linarith
