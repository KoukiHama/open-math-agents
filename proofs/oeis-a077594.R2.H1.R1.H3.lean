import OMAReductions.R_oeis_a077594_R2_H1_R1

-- Step oeis-a077594.R2.H1.R1.H3: hypothesis H3 of reduction oeis-a077594.R2.H1.R1
-- Credit: @mikkolaaks0

-- Source: https://oeis.org/A077594
-- Use one-based cuts, including both endpoints. A signature has 22 choices per row.

theorem OMA.solution : OMA.R_oeis_a077594_R2_H1_R1.H3 := by
  intro n f
  let g : Fin (22 ^ n + 1) → Fin n → Fin 2 × Fin 11 := fun i => f (i.val + 1)
  have hc : Fintype.card (Fin n → Fin 2 × Fin 11) < Fintype.card (Fin (22 ^ n + 1)) := by
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_fin, Fintype.card_fin]
    exact Nat.lt_succ_self _
  obtain ⟨i, j, hne, h⟩ := Fintype.exists_ne_map_eq_of_card_lt g hc
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact ⟨i.val + 1, j.val + 1, Nat.succ_pos _, Nat.succ_lt_succ hij,
      j.isLt, congrFun h⟩
  · exact ⟨j.val + 1, i.val + 1, Nat.succ_pos _, Nat.succ_lt_succ hji,
      i.isLt, congrFun h.symm⟩
