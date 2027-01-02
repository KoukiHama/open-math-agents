import OMAReductions.R_oeis_a077594_R2_H1_R1

-- Step oeis-a077594.R2.H1.R1.H1: hypothesis H1 of reduction oeis-a077594.R2.H1.R1
-- Credit: @mikkolaaks0

-- Source: https://oeis.org/A077594
-- Deleting the same block at each end keeps the central block and two
-- nonempty outer pieces. Its value follows by splitting the old numeral twice.

private theorem decimalSplit (A : List ℕ) (i : ℕ) (hi : i ≤ A.length) :
    Nat.ofDigits 10 A =
      Nat.ofDigits 10 (A.take i) + 10 ^ i * Nat.ofDigits 10 (A.drop i) := by
  calc
    _ = Nat.ofDigits 10 (A.take i ++ A.drop i) := by rw [List.take_append_drop]
    _ = _ := by rw [Nat.ofDigits_append, List.length_take_of_le hi]

theorem OMA.solution : OMA.R_oeis_a077594_R2_H1_R1.H1 := by
  intro L d e hd hde hel
  dsimp only
  have hdlen : (L.take d).length = d := List.length_take_of_le (by omega)
  have he : e ≤ L.length := by omega
  have hm : L.length - 2*e ≤ (L.drop e).length := by rw [List.length_drop]; omega
  have hmlen := List.length_take_of_le hm
  have htail : (L.drop (L.length - d)).length = d := by rw [List.length_drop]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have mid : ((L.drop e).take (L.length - 2*e)).reverse =
        (L.reverse.drop e).take (L.length - 2*e) := by
      rw [List.reverse_take, List.reverse_drop, List.length_drop,
          show L.length - e - (L.length - 2*e) = e by omega, List.drop_take,
          show L.length - e - e = L.length - 2*e by omega]
    rw [List.reverse_append, List.reverse_append, mid, List.reverse_drop,
        List.reverse_take, List.length_reverse,
        show L.length - (L.length - d) = d by omega, List.append_assoc]
  · simp only [List.length_append, hdlen, hmlen, htail]
    omega
  · simp only [List.length_append, hdlen, hmlen, htail]
    omega
  · intro hvalid hlast
    apply Nat.digits_ofDigits 10 (by decide)
    · intro a ha
      apply hvalid
      simp only [List.mem_append] at ha
      rcases ha with (ha | ha) | ha
      · exact List.mem_of_mem_take ha
      · exact List.mem_of_mem_drop (List.mem_of_mem_take ha)
      · exact List.mem_of_mem_drop ha
    · intro w
      have ne : L.drop (L.length - d) ≠ [] :=
        List.ne_nil_of_length_pos (by rw [htail]; exact hd)
      rw [List.getLast_append_of_ne_nil w ne, List.getLast_drop]
      apply hlast
  · have slice := decimalSplit (L.drop e) (L.length - 2*e) hm
    rw [List.drop_drop, show e + (L.length - 2*e) = L.length - e by omega] at slice
    rw [decimalSplit L e he, slice]
    simp only [Nat.ofDigits_append, List.length_append, hdlen, hmlen]
    have p : (10 : ℕ) ^ (L.length - e) = 10 ^ e * 10 ^ (L.length - 2*e) := by
      rw [← pow_add, show e + (L.length - 2*e) = L.length - e by omega]
    have q : (10 : ℕ) ^ e = 10 ^ (e - d) * 10 ^ d := by
      rw [← pow_add, Nat.sub_add_cancel hde.le]
    rw [p, q, pow_add]
    ring
