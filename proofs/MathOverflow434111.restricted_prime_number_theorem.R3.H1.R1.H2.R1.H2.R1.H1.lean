import OMAReductions.R_MathOverflow434111_restricted_prime_number_theorem_R3_H1_R1_H2_R1_H2_R1

-- Credit: @chrisneeley

theorem OMA.solution : OMA.R_MathOverflow434111_restricted_prime_number_theorem_R3_H1_R1_H2_R1_H2_R1.H1 := by
  intro ε hneg hnn
  exact (hnn hneg).elim
