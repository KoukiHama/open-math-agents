import OMAReductions.R_oeis_a281505_R1_H4_R1

-- Step oeis-a281505.R1.H4.R1.H2: hypothesis H2 of reduction oeis-a281505.R1.H4.R1
-- Credit: @mikkolaaks0

-- Source: https://oeis.org/A281505
-- Count all ordered pairs in each fiber square. Removing the diagonal
-- leaves exactly the ordered pairs of distinct representations.

open Finset

theorem OMA.solution : OMA.R_oeis_a281505_R1_H4_R1.H2 := by
  intro R x hp
  let f : ℕ × ℕ → ℕ := fun z => z.1 * z.2
  let B := fun i => R.filter (fun z => f z = i)
  let D := (R ×ˢ R).filter (fun z => f z.1 = f z.2)
  let C := (R ×ˢ R).filter (fun z => f z.1 = f z.2 ∧ z.1 ≠ z.2)
  have hits : (R : Set (ℕ × ℕ)).MapsTo f (range x) :=
    fun z hz => mem_range.mpr (hp z hz)
  have hitsD : (D : Set ((ℕ × ℕ) × (ℕ × ℕ))).MapsTo (fun z => f z.1) (range x) :=
    fun z hz => hits (mem_product.mp (mem_filter.mp hz).1).1
  have splitD : D.card = R.card + C.card := by
    have diagD : D.filter (fun z => z.1 = z.2) = R.diag := by
      ext z
      simp only [D, mem_filter, mem_product, mem_diag]
      exact ⟨fun h => ⟨h.1.1.1, h.2⟩, fun h =>
        ⟨⟨⟨h.1, h.2 ▸ h.1⟩, congrArg f h.2⟩, h.2⟩⟩
    have rest : D.filter (fun z => ¬ z.1 = z.2) = C := by
      ext z
      simp only [C, D, mem_filter, and_assoc, ne_eq]
    have h := Finset.card_filter_add_card_filter_not (s := D) (fun z => z.1 = z.2)
    rw [diagD, rest, diag_card] at h
    exact h.symm
  have count : (∑ i ∈ range x, (B i).card ^ 2) = R.card + C.card := by
    rw [← splitD, card_eq_sum_card_fiberwise hitsD]
    refine sum_congr rfl fun i _ => ?_
    have fiber : D.filter (fun z => f z.1 = i) = B i ×ˢ B i := by
      ext z
      simp only [D, B, mem_filter, mem_product]
      exact ⟨fun h => ⟨⟨h.1.1.1, h.2⟩, h.1.1.2, h.1.2.symm.trans h.2⟩,
        fun h => ⟨⟨⟨h.1.1, h.2.1⟩, h.1.2.trans h.2.2.symm⟩, h.1.2⟩⟩
    rw [fiber, card_product, pow_two]
  constructor
  · have first : (∑ i ∈ range x, (B i).card) = R.card :=
      (card_eq_sum_card_fiberwise hits).symm
    simpa only [Nat.cast_sum] using congrArg (fun z : ℕ => (z : ℝ)) first
  · simpa only [Nat.cast_sum, Nat.cast_add, Nat.cast_pow] using
      congrArg (fun z : ℕ => (z : ℝ)) count
