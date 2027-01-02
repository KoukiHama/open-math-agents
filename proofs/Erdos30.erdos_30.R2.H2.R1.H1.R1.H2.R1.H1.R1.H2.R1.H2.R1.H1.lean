import OMAReductions.R_Erdos30_erdos_30_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-! Discharges the vacuous branch Erdos30.erdos_30.R2.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1 from contradictory hypotheses. -/

theorem OMA.solution : OMA.R_Erdos30_erdos_30_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro δ hδ hnδ; exact absurd hδ hnδ
