import OMAStatements.S_oeis_a378625_c2
import Mathlib

open OMA.S_oeis_a378625_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a378625_c2.main := by
  constructor
  · intro d n k
    induction k with
    | zero =>
      change ∀ j, 0 < j → j ≤ 0 → value d j % n ≠ 0
      intro j hj hle
      omega
    | succ k ih =>
      cases h : scan d n k with
      | none =>
        rw [h] at ih
        simp only [scan, h]
        by_cases hit : value d (k + 1) % n = 0
        · simp only [if_pos hit]
          refine ⟨by omega, Nat.le_refl _, hit, ?_⟩
          intro j hj hlt
          exact ih j hj (by omega)
        · simp only [if_neg hit]
          intro j hj hle
          by_cases he : j = k + 1
          · simpa only [he] using hit
          · exact ih j hj (by omega)
      | some i =>
        rw [h] at ih
        simp only [scan, h]
        exact ⟨ih.1, Nat.le_trans ih.2.1 (Nat.le_succ k), ih.2.2⟩
  · exact ⟨by decide, by decide⟩
