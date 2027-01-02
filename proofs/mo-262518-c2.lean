import OMAStatements.S_mo_262518_c2

open OMA.S_mo_262518_c2 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_262518_c2.main := by
  intro A B C hA hB hC ⟨ε, hε, hdet⟩ hli
  have h1 : |ε / 2| < ε := by simp [abs_of_pos, hε]
  have hu := hdet ![ε / 2, 0] h1 (by simpa)
  have hv := hdet ![0, ε / 2] (by simpa) h1
  have huv := hdet ![ε / 2, ε / 2] h1 h1
  simp [M, det_fin_three, mulVec, dotProduct, hA.apply 0 1, hB.apply 0 1, hC.apply 0 1] at hu hv huv
  obtain ⟨g, hg, hg0⟩ := exists_vecMul_eq_zero_iff.2
    (show !![A 0 0, A 0 1, A 1 1; B 0 0, B 0 1, B 1 1; C 0 0, C 0 1, C 1 1].det = 0 by
    simp [det_fin_three]
    apply mul_left_cancel₀ (pow_ne_zero 2 (half_pos hε).ne')
    linear_combination A 0 0 * hv - A 0 1 * (huv - hu - hv) + A 1 1 * hu)
  refine hg (funext (Fintype.linearIndependent_iff.1 hli g ?_))
  simp [funext_iff, Fin.forall_fin_succ, vecHead, vecTail] at hg0
  obtain ⟨_, _, _⟩ := hg0
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three, hA.apply 0 1, hB.apply 0 1, hC.apply 0 1] <;> linarith
