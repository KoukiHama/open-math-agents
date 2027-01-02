import OMAStatements.S_oeis_a345370_c2
import Mathlib

/-!
The four corners are pairwise distinct by the row, column and diagonal
conditions. For order four we verify an explicit array.
-/

open OMA.S_oeis_a345370_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a345370_c2.main := by
  have corners {n : ℕ} (f : Square n) (h : diagonal f)
      (i j : Fin n) (hne : i ≠ j) (hi : Fin.rev i = j) (hj : Fin.rev j = i) :
      4 ≤ n := by
    have hab : f i i ≠ f i j := fun e => hne (h.1 i i j e)
    have hac : f i i ≠ f j i := fun e => hne (h.2.1 i i j e)
    have had : f i i ≠ f j j := fun e => hne (h.2.2.1 i j e)
    have hbc : f i j ≠ f j i := by
      intro e
      apply hne
      apply h.2.2.2
      rwa [hi, hj]
    have hbd : f i j ≠ f j j := fun e => hne (h.2.1 j i j e)
    have hcd : f j i ≠ f j j := fun e => hne (h.1 j i j e)
    have hc : ({f i i, f i j, f j i, f j j} : Finset (Fin n)).card = 4 := by
      simp [hab, hac, had, hbc, hbd, hcd]
    simpa [hc] using (Finset.card_le_univ ({f i i, f i j, f j i, f j j} : Finset (Fin n)))
  refine ⟨⟨fun _ _ => 0, ?_⟩, ⟨![![0,1,2,3], ![2,3,0,1], ![3,2,1,0], ![1,0,3,2]], ?_⟩, ?_, ?_⟩
  · unfold diagonal
    decide
  · unfold diagonal
    decide
  · rintro _ _ ⟨f, h, _⟩
    have := corners f h 0 1 (by decide) (by decide) (by decide)
    omega
  · rintro _ _ ⟨f, h, _⟩
    have := corners f h 0 2 (by decide) (by decide) (by decide)
    omega
