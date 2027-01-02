import OMAReductions.R_Erdos247_erdos_247_R1_H3_R1_H3_R1_H2_R1_H2_R1

-- Credit: @chrisneeley

theorem OMA.solution : OMA.R_Erdos247_erdos_247_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro x hx hn
  exact (hn hx).elim
