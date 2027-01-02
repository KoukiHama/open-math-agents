import OMAReductions.R_Erdos30_erdos_30_R2_H2_R3_H2_R1_H2_R1

-- Credit: @chrisneeley

theorem OMA.solution : OMA.R_Erdos30_erdos_30_R2_H2_R3_H2_R1_H2_R1.H1 := by
  intro η hη hn
  exact (hn hη).elim
