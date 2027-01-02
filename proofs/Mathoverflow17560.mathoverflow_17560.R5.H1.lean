import OMAReductions.R_Mathoverflow17560_mathoverflow_17560_R5

-- Credit: @indexasuna (parent #438749), Formal Conjectures authors, Gemini Neon (proof strategy).
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/438749

theorem OMA.solution : OMA.R_Mathoverflow17560_mathoverflow_17560_R5.H1 := by
  intro x hx h2 _
  rcases h2 with ⟨m, hm⟩
  by_cases hz : x = 0
  · exact ⟨0, by simpa using hz⟩
  have hneg : x < 0 := lt_of_le_of_ne hx hz
  have hpos : (0 : ℝ) < (2 : ℝ) ^ x := Real.rpow_pos_of_pos (by norm_num) _
  have hlt : (2 : ℝ) ^ x < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hneg
  rw [hm] at hpos hlt
  have hm0 : 0 < m := by exact_mod_cast hpos
  have hm1 : m < 1 := by exact_mod_cast hlt
  omega
