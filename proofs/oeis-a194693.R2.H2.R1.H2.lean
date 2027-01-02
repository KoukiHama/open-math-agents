import OMAReductions.R_oeis_a194693_R2_H2_R1

-- Step oeis-a194693.R2.H2.R1.H2: hypothesis H2 of reduction oeis-a194693.R2.H2.R1
-- Credit: @mikkolaaks0

-- Source: https://oeis.org/A194693 and https://oeis.org/A194440
-- Work after the seed stage so that each transition is a union with addedEdges.

open OMA.S_oeis_a194693 Finset

theorem OMA.solution : OMA.R_oeis_a194693_R2_H2_R1.H2 := by
  intro m t hm hmt v hv hno
  induction t with
  | zero => omega
  | succ n ih =>
    by_cases hmn : m ≤ n
    · by_cases old : v ∈ vertices (structureAt n)
      · obtain ⟨r, hr, hlt, hw⟩ := ih hmn old
        exact ⟨r, hr, by omega, hw⟩
      · refine ⟨n, hmn, Nat.lt_succ_self n, ?_, old⟩
        cases n with
        | zero => omega
        | succ k =>
          rw [structureAt, step] at hv
          obtain ⟨e, he, hv'⟩ := mem_biUnion.mp hv
          rcases mem_union.mp he with he | he
          · exact (old (mem_biUnion.mpr ⟨e, he, hv'⟩)).elim
          · exact mem_biUnion.mpr ⟨e, he, hv'⟩
    · have h : m = n + 1 := by omega
      exact (hno (h.symm ▸ hv)).elim
