import OMAStatements.S_mo_369639_c2

open OMA.S_mo_369639_c2
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_369639_c2.main := by
  classical
  intro v b B hB hpair
  let P (p : Fin v) : Finset (Fin b) := Finset.univ.filter fun i => p ∈ B i
  have memP (p : Fin v) (i : Fin b) : i ∈ P p ↔ p ∈ B i := by simp [P]
  have unique (p q : Fin v) (hpq : p ≠ q) (i j : Fin b)
      (hi : p ∈ B i ∧ q ∈ B i) (hj : p ∈ B j ∧ q ∈ B j) : i = j := by
    obtain ⟨k, _, hk⟩ := hpair p q hpq
    exact (hk i hi).trans (hk j hj).symm
  have point (p : Fin v) : 2 * (P p).card = v - 1 := by
    have cover : (P p).biUnion (fun i => (B i).erase p) = Finset.univ.erase p := by
      ext q
      simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ, and_true, memP]
      constructor
      · rintro ⟨i, hi, hq, _⟩
        exact hq
      · intro hq
        obtain ⟨i, hi, _⟩ := hpair p q (Ne.symm hq)
        exact ⟨i, hi.1, hq, hi.2⟩
    have disj : (P p : Set (Fin b)).PairwiseDisjoint (fun i => (B i).erase p) := by
      intro i hi j hj hij
      apply Finset.disjoint_left.mpr
      intro q hqi hqj
      have qi := Finset.mem_erase.mp hqi
      have qj := Finset.mem_erase.mp hqj
      exact hij (unique p q (Ne.symm qi.1) i j
        ⟨(memP p i).mp hi, qi.2⟩ ⟨(memP p j).mp hj, qj.2⟩)
    have sizes : ∀ i ∈ P p, ((B i).erase p).card = 2 := by
      intro i hi
      rw [Finset.card_erase_of_mem ((memP p i).mp hi), hB i]
    have count := Finset.card_biUnion disj
    rw [cover, Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ,
      Fintype.card_fin, Finset.sum_congr rfl sizes, Finset.sum_const, smul_eq_mul] at count
    omega
  let N (i : Fin b) : Finset (Fin b) := (B i).biUnion fun p => (P p).erase i
  have memN (i j : Fin b) : j ∈ N i ↔ (blockGraph B).Adj i j := by
    change j ∈ N i ↔ i ≠ j ∧ (B i ∩ B j).Nonempty
    simp only [N, Finset.mem_biUnion, Finset.mem_erase, memP, Finset.Nonempty,
      Finset.mem_inter]
    constructor
    · rintro ⟨p, hi, hne, hj⟩
      exact ⟨Ne.symm hne, p, hi, hj⟩
    · rintro ⟨hne, p, hi, hj⟩
      exact ⟨p, hi, Ne.symm hne, hj⟩
  have degree (i : Fin b) : 2 * (N i).card = 3 * (v - 3) := by
    have hv : 3 ≤ v := by
      have h := Finset.card_le_card (Finset.subset_univ (B i))
      simpa [hB i] using h
    have disj : (B i : Set (Fin v)).PairwiseDisjoint (fun p => (P p).erase i) := by
      intro p hp q hq hpq
      apply Finset.disjoint_left.mpr
      intro j hjp hjq
      have jp := Finset.mem_erase.mp hjp
      have jq := Finset.mem_erase.mp hjq
      exact jp.1 (unique p q hpq j i ⟨(memP p j).mp jp.2, (memP q j).mp jq.2⟩ ⟨hp, hq⟩)
    have sizes : ∀ p ∈ B i, 2 * ((P p).erase i).card = v - 3 := by
      intro p hp
      have hpos : 0 < (P p).card := Finset.card_pos.mpr ⟨i, (memP p i).mpr hp⟩
      rw [Finset.card_erase_of_mem ((memP p i).mpr hp)]
      have h := point p
      omega
    change 2 * ((B i).biUnion fun p => (P p).erase i).card = _
    rw [Finset.card_biUnion disj, Finset.mul_sum, Finset.sum_congr rfl sizes,
      Finset.sum_const, smul_eq_mul, hB i]
  refine ⟨fun i => ?_, fun p => ⟨?_, ?_⟩, ?_⟩
  · have eq : (blockGraph B).neighborSet i = (N i : Set (Fin b)) := by
      ext j
      exact (memN i j).symm
    rw [eq, Set.ncard_coe_finset]
    exact degree i
  · intro i hi j hj hij
    exact ⟨hij, p, Finset.mem_inter.mpr ⟨hi, hj⟩⟩
  · have eq : {i | p ∈ B i} = (P p : Set (Fin b)) := by
      ext i
      exact (memP p i).symm
    rw [eq, Set.ncard_coe_finset]
    exact point p
  · intro hv
    have hp (p : Fin v) : (P p).card = 3 := by
      have h := point p
      omega
    have total :
        (∑ p : Fin v, (P p).card) = ∑ i : Fin b, (B i).card := by
      calc
        _ = ∑ p : Fin v, ∑ i : Fin b, if p ∈ B i then 1 else 0 := by
          apply Finset.sum_congr rfl
          intro p _
          rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
        _ = ∑ i : Fin b, ∑ p : Fin v, if p ∈ B i then 1 else 0 := Finset.sum_comm
        _ = _ := by
          apply Finset.sum_congr rfl
          intro i _
          rw [← Finset.sum_filter]
          have eq : Finset.univ.filter (fun p => p ∈ B i) = B i := by ext p; simp
          rw [eq, ← Finset.card_eq_sum_ones]
    have hb : b = 7 := by
      simp [hp, hB, hv] at total
      omega
    refine ⟨hb, ?_⟩
    have allN (i : Fin b) : N i = Finset.univ.erase i := by
      apply Finset.eq_of_subset_of_card_le
      · intro j hj
        exact Finset.mem_erase.mpr ⟨Ne.symm ((memN i j).mp hj).1, Finset.mem_univ j⟩
      · rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        have h := degree i
        omega
    ext i j
    change (blockGraph B).Adj i j ↔ i ≠ j
    rw [← memN, allN]
    simp [ne_comm]
