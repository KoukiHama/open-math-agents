import OMAStatements.S_mo_467642_c2
import Mathlib

namespace W12Egypt467642
open OMA.S_mo_467642_c2

lemma base9 : IsCompositeEUSS 9 {4, 6, 8, 9, 10, 12, 15, 18, 24} := by
  refine ⟨by decide, ?_, ?_⟩
  · intro c hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · simp [Finset.sum_insert]
    norm_num

lemma base10 : IsCompositeEUSS 10 {4, 6, 8, 9, 10, 12, 14, 18, 28, 840} := by
  refine ⟨by decide, ?_, ?_⟩
  · intro c hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · simp [Finset.sum_insert]
    norm_num

lemma notPrime_mul (k m : ℕ) (hk : 1 < k) (hm : 1 < m) : 1 < k * m ∧ ¬ (k * m).Prime := by
  refine ⟨by nlinarith, ?_⟩
  exact Nat.not_prime_mul (by omega) (by omega)

lemma step (n : ℕ) (S : Finset ℕ) (h : IsCompositeEUSS n S) (hne : S.Nonempty) :
    IsCompositeEUSS (n + 2) (insert (2 * S.max' hne) (insert (3 * S.max' hne)
      (insert (6 * S.max' hne) (S.erase (S.max' hne))))) := by
  obtain ⟨hcard, hcomp, hsum⟩ := h
  set m := S.max' hne with hm
  have hmS : m ∈ S := S.max'_mem hne
  have hm1 : 1 < m := (hcomp m hmS).1
  have hle : ∀ c ∈ S, c ≤ m := fun c hc => S.le_max' c hc
  have n6 : 6 * m ∉ S.erase m := by
    intro h6; have := hle _ (Finset.mem_of_mem_erase h6); omega
  have n3 : 3 * m ∉ insert (6 * m) (S.erase m) := by
    rw [Finset.mem_insert]; rintro (h3 | h3)
    · omega
    · have := hle _ (Finset.mem_of_mem_erase h3); omega
  have n2 : 2 * m ∉ insert (3 * m) (insert (6 * m) (S.erase m)) := by
    simp only [Finset.mem_insert]; rintro (h2 | h2 | h2)
    · omega
    · omega
    · have := hle _ (Finset.mem_of_mem_erase h2); omega
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem n2, Finset.card_insert_of_notMem n3,
      Finset.card_insert_of_notMem n6, Finset.card_erase_of_mem hmS]
    have : 0 < S.card := Finset.card_pos.mpr hne
    omega
  · intro c hc
    simp only [Finset.mem_insert] at hc
    rcases hc with rfl | rfl | rfl | hc
    · exact notPrime_mul 2 m (by norm_num) hm1
    · exact notPrime_mul 3 m (by norm_num) hm1
    · exact notPrime_mul 6 m (by norm_num) hm1
    · exact hcomp c (Finset.mem_of_mem_erase hc)
  · rw [Finset.sum_insert n2, Finset.sum_insert n3, Finset.sum_insert n6]
    have he := Finset.add_sum_erase S (fun c : ℕ => (1 : ℚ) / c) hmS
    rw [hsum] at he
    have hm0 : (m : ℚ) ≠ 0 := by
      have : (0 : ℚ) < m := by exact_mod_cast (by omega : 0 < m)
      exact this.ne'
    have : (1 : ℚ) / ((2 * m : ℕ) : ℚ) + (1 / ((3 * m : ℕ) : ℚ) + (1 / ((6 * m : ℕ) : ℚ))) =
        1 / (m : ℚ) := by
      push_cast
      field_simp
      ring
    linear_combination he + this

lemma allk : ∀ k : ℕ, ∃ S : Finset ℕ, IsCompositeEUSS (9 + k) S := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => exact ⟨_, base9⟩
    | 1, _ => exact ⟨_, base10⟩
    | j + 2, ih =>
      obtain ⟨S, hS⟩ := ih j (by omega)
      have hne : S.Nonempty := by
        rw [← Finset.card_pos, hS.1]; omega
      exact ⟨_, step (9 + j) S hS hne⟩

end W12Egypt467642

theorem OMA.solution : type_of% @OMA.S_mo_467642_c2.main := by
  intro n hn
  obtain ⟨S, hS⟩ := W12Egypt467642.allk (n - 9)
  rw [show 9 + (n - 9) = n by omega] at hS
  exact ⟨S, hS⟩
