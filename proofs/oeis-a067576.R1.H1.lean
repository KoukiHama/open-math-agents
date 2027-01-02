import OMAReductions.R_oeis_a067576_R1
import Mathlib

/-!
# Geometric recurrence for rows `i ≥ max 1 j` of OEIS A067576

We prove `OMA.R_oeis_a067576_R1.H1`: for every `j : ℕ`, `max 1 j` is positive and for every
`i ≥ max 1 j`, `entry (i + 1) (j + 1) + 1 = 2 * (entry i (j + 1) + 1)`.

Let `w i m` be the sum of `2 ^ x` over `x ∈ range (i + 1)` with `x ≠ m`, so that
`w i m + 2 ^ m + 1 = 2 ^ (i + 1)`. Reading the bit indices of a number as a finset, the integers
`< 2 ^ (i + 1)` with exactly `i` set bits are precisely the `w i m` with `m ≤ i`. The recursive
description `Nat.nth_eq_sInf` then gives `entry i (j + 1) = w i (i - j)` for all `j ≤ i`, and the
recurrence follows.
-/

namespace A067576H1Proof

open OMA.S_oeis_a067576 Finset

private def w (i m : ℕ) : ℕ := ∑ x ∈ (range (i+1)).erase m, 2 ^ x

private lemma w_add {i m : ℕ} (hm : m ≤ i) : w i m + 2 ^ m + 1 = 2 ^ (i+1) := by
  rw [w, sum_erase_add _ _ (mem_range.2 (by omega))]
  simpa using geom_sum_mul_add (1 : ℕ) (i+1)

private lemma w_len {i m : ℕ} (hm : m ≤ i) : (w i m).bitIndices.length = i := by
  rw [← List.toFinset_card_of_nodup Nat.bitIndices_nodup, w, toFinset_bitIndices_sum_two_pow]
  simp [hm]

private lemma eq_w {i a : ℕ} (ha : a < 2 ^ (i+1)) (h : a.bitIndices.length = i) :
    ∃ m ≤ i, a = w i m := by
  have hsub : a.bitIndices.toFinset ⊆ range (i+1) := fun x hx => by
    rw [mem_range, ← Nat.pow_lt_pow_iff_right one_lt_two]
    exact (Nat.two_pow_le_of_mem_bitIndices (List.mem_toFinset.1 hx)).trans_lt ha
  obtain ⟨m, hm, e⟩ := exists_eq_insert_iff.2 ⟨hsub, by
    rw [List.toFinset_card_of_nodup Nat.bitIndices_nodup, h, card_range]⟩
  refine ⟨m, Nat.lt_succ_iff.1 (mem_range.1 (e ▸ mem_insert_self _ _)), ?_⟩
  rw [w, ← e, erase_insert hm, sum_toFinset_bitIndices_two_pow]

private lemma nth_w (i j : ℕ) (hj : j ≤ i) :
    Nat.nth (fun a : ℕ => a.bitIndices.length = i) j = w i (i - j) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rw [Nat.nth_eq_sInf]
    have h1 := w_add (Nat.sub_le i j)
    refine IsLeast.csInf_eq ⟨⟨w_len (Nat.sub_le i j), fun k hk => ?_⟩, fun x ⟨hx, h⟩ => ?_⟩
    · have h2 := w_add (Nat.sub_le i k)
      have : 2 ^ (i - j) < 2 ^ (i - k) := Nat.pow_lt_pow_right one_lt_two (by omega)
      rw [ih k hk (by omega)]
      omega
    · by_contra hlt
      have := Nat.two_pow_pos (i - j)
      obtain ⟨m, hm, rfl⟩ := eq_w (by omega : x < 2 ^ (i+1)) hx
      have h2 := w_add hm
      have : i - j < m := (Nat.pow_lt_pow_iff_right one_lt_two).1 (by omega)
      have := h (i - m) (by omega)
      rw [ih _ (by omega) (by omega), Nat.sub_sub_self hm] at this
      exact lt_irrefl _ this

private lemma entry_add {i j : ℕ} (hj : j ≤ i) : entry i (j+1) + 2 ^ (i - j) + 1 = 2 ^ (i+1) := by
  rw [entry, Nat.add_sub_cancel, nth_w i j hj, w_add (Nat.sub_le i j)]

end A067576H1Proof

theorem OMA.solution : OMA.R_oeis_a067576_R1.H1 := by
  intro j
  refine ⟨by omega, fun i hi => ?_⟩
  have h1 := A067576H1Proof.entry_add (by omega : j ≤ i)
  have h2 := A067576H1Proof.entry_add (by omega : j ≤ i+1)
  rw [Nat.sub_add_comm (by omega : j ≤ i)] at h2
  simp only [pow_succ] at h1 h2
  omega
