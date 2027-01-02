import OMAReductions.R_oeis_a007374_R1_H1_R2_H1_R1_H1_R1_H2_R1

-- Credit: @vavo


theorem OMA.solution : OMA.R_oeis_a007374_R1_H1_R2_H1_R1_H1_R1_H2_R1.H1 := by
  intro x hlo hhi hd
  have h := Nat.le_of_dvd (show 0 < x by omega) hd
  omega
