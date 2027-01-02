-- Credit: @CainMinami
import OMAReductions.R_oeis_a002385_R2_H2_R1_H3_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a002385_R2_H2_R1_H3_R1_H2_R1.H1 := by
  intro p hp_gt hp_le _ _ hlen _ _
  have h0 : p / 10 / 10 / 10 = 0 := by omega
  rw [Nat.digits_def' (by decide) (by omega),
      Nat.digits_def' (by decide) (by omega),
      Nat.digits_def' (by decide) (by omega),
      h0, Nat.digits_zero] at hlen
  simp at hlen
