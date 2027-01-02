import OMAReductions.R_oeis_a204844_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
theorem OMA.solution : OMA.R_oeis_a204844_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro p _ hi length
  have small : p < 10 ^ 3 := lt_of_le_of_lt hi (by decide)
  have bound : (Nat.digits 10 p).length ≤ 3 :=
    (Nat.digits_length_le_iff (by decide : 1 < 10) p).mpr small
  omega
