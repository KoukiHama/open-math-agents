import OMAStatements.S_oeis_a234016
import Mathlib

namespace OMA.A234016Proof

open OMA.S_oeis_a234016

private lemma half (n : ℕ) : a005187 n = a005187 (n / 2) + n := by
  cases n <;> simp [a005187]

private lemma mono (a b : ℕ) (hab : a < b) : a005187 a < a005187 b := by
  rw [half a, half b]
  obtain e | e := (Nat.div_le_div_right hab.le : a / 2 ≤ b / 2).eq_or_lt
  · rw [e]; omega
  · have := mono _ _ e; omega
termination_by b

/-- The word with zeros exactly at `a005187 0, ..., a005187 (n - 1)` and ones elsewhere. -/
private def w (n : ℕ) : List ℕ :=
  (List.range n).flatMap fun m => 0 :: List.replicate (a005187 (m + 1) - a005187 m - 1) 1

private lemma w_succ (n : ℕ) :
    w (n + 1) = w n ++ 0 :: List.replicate (a005187 (n + 1) - a005187 n - 1) 1 := by
  simp [w, List.range_succ]

private lemma w_length (n : ℕ) : (w n).length = a005187 n := by
  induction n with
  | zero => simp [w, a005187]
  | succ n ih =>
    have := mono n (n + 1) (by omega)
    simp [w_succ, ih]; omega

private lemma w_flatMap (n : ℕ) : (w n).flatMap morphStep = w (2 * n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h0 := half (2 * n)
    have h1 := half (2 * n + 1)
    have h2 := half (2 * n + 1 + 1)
    rw [show 2 * n / 2 = n by omega] at h0
    rw [show (2 * n + 1) / 2 = n by omega] at h1
    rw [show (2 * n + 1 + 1) / 2 = n + 1 by omega] at h2
    have := mono n (n + 1) (by omega)
    rw [Nat.mul_succ, w_succ, w_succ (2 * n + 1), w_succ,
      show a005187 (2 * n + 1) - a005187 (2 * n) - 1 = 0 by omega,
      show a005187 (2 * n + 1 + 1) - a005187 (2 * n + 1) - 1 =
        a005187 (n + 1) - a005187 n - 1 + 1 by omega]
    simp [ih, morphStep, List.replicate_succ, List.flatMap_replicate]

private lemma morph (k : ℕ) : morphWord k = w (2 ^ k) := by
  induction k with
  | zero => simp [morphWord, w, a005187]
  | succ k ih => rw [pow_succ', ← w_flatMap, ← ih]; rfl

private lemma w_getD (n i : ℕ) (hi : i < a005187 n) : (w n).getD i 0 = charA055938 i := by
  induction n with
  | zero => simp [a005187] at hi
  | succ n ih =>
    rw [w_succ]
    obtain h | h := lt_or_ge i (a005187 n)
    · rw [List.getD_append _ _ _ _ (by rwa [w_length]), ih h]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [List.getD_append_right _ _ _ _ (by rwa [w_length]), w_length, Nat.add_sub_cancel_left,
      charA055938]
    cases j with
    | zero => simp
    | succ j =>
      rw [if_neg fun ⟨m, e⟩ =>
        Monotone.ne_of_lt_of_lt_nat (StrictMono.monotone mono) n (by omega) hi m e]
      exact List.getD_replicate _ (by omega)

private theorem pointwise (k : ℕ) : a308187 k = charA055938 k := by
  rw [a308187, morph]
  exact w_getD _ _ ((k.lt_succ_self.trans Nat.lt_two_pow_self).trans_le (StrictMono.le_apply mono))

end OMA.A234016Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a234016.main :=
  ⟨fun _ => Finset.sum_congr rfl fun k _ => (OMA.A234016Proof.pointwise k).symm,
    OMA.A234016Proof.pointwise⟩
