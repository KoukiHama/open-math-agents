import OMAReductions.R_oeis_a299794_R1_H2_R1

-- Credit: @vavo

theorem OMA.solution : OMA.R_oeis_a299794_R1_H2_R1.H1 := by
  intro n _ _ hn
  subst n
  unfold OMA.S_oeis_a299794.a
  refine (Set.ncard_pos ?_).2 ⟨(4, 4, 13, 100), by decide, by decide, by decide,
    Or.inl ⟨1, by decide⟩, ⟨3, by decide⟩⟩
  apply (Set.finite_Iic ((101, 101, 101, 101) : ℕ × ℕ × ℕ × ℕ)).subset
  rintro ⟨x, y, z, w⟩ ⟨h, _⟩
  change x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 101 ^ 2 at h
  refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp <;> nlinarith
