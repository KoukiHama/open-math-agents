import OMAStatements.S_mo_93164_c2
import Mathlib.Init

open OMA.S_mo_93164_c2

private theorem optimal (c : Int) (w : List Bool) (hw : w ≠ []) :
    chooseBox c w < w.length ∧
    ∀ j : Nat, j < w.length → score c w j ≤ score c w (chooseBox c w) := by
  induction w generalizing c with
  | nil => contradiction
  | cons b t ih =>
    by_cases ht : t = []
    · subst t
      rw [chooseBox, if_pos rfl]
      simp only [List.length_cons, List.length_nil]
      refine ⟨by omega, ?_⟩
      intro j hj
      rw [show j = 0 by omega]
      exact Int.le_refl _
    obtain ⟨hi, hm⟩ := ih (c+1) ht
    rw [chooseBox, if_neg ht]
    dsimp only
    simp only [List.length_cons]
    split <;> refine ⟨by omega, ?_⟩ <;> intro j hj
    · cases j with
      | zero => omega
      | succ j =>
        rw [score, score]
        exact Int.add_le_add_left (hm j (by omega)) _
    · cases j with
      | zero => exact Int.le_refl _
      | succ j =>
        have h : score c (b::t) (j+1) ≤ score c (b::t) (chooseBox (c+1) t + 1) := by
          rw [score, score]
          exact Int.add_le_add_left (hm j (by omega)) _
        omega

theorem OMA.solution : type_of% @OMA.S_mo_93164_c2.main := by
  intro w hw
  exact optimal 1 w hw
