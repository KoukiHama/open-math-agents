import OMAReductions.R_oeis_a134143_c2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a134143_c2_R1.H1 := by
  intro p heven hp _ h11
  have he : Even p := Nat.even_iff.mpr heven
  have hp2 : p = 2 := hp.even_iff.mp he
  subst p
  norm_num at h11
