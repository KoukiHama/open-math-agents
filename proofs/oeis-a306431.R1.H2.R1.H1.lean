import OMAReductions.R_oeis_a306431_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a306431_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a306431_R1_H2_R1.H1
  intro x h1 h2 h3 h4
  rw [h4]
  exact Nat.prime_two
