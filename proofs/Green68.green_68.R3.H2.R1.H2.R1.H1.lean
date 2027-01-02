import OMAReductions.R_Green68_green_68_R3_H2_R1_H2_R1

-- Step Green68.green_68.R3.H2.R1.H2.R1.H1: contradictory hypotheses (linear_bounds)
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_Green68_green_68_R3_H2_R1_H2_R1.H1 := by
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
