import OMAReductions.R_oeis_a000215_R2_H4_R1_H3_R1_H1_R1_H2_R1

-- Credit: @vavo

theorem OMA.solution : OMA.R_oeis_a000215_R2_H4_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro x lo hi hx _ _ _ _ _ _
  obtain ⟨k, rfl⟩ := hx
  have lower : 20 ≤ k := by omega
  have upper : k ≤ 38 := by omega
  interval_cases k <;> decide +kernel
