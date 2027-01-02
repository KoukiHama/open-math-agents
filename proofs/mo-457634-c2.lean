import OMAStatements.S_mo_457634_c2
import Mathlib

namespace X4_457634
open OMA.S_mo_457634_c2

theorem mem_iff {x : Fin 8 → ℝ} (h : Integral x ∨ HalfIntegral x) (N : ℤ) (hN : ∑ i, x i = N) : x ∈ E8 ↔ 2 ∣ N := by
  refine (and_iff_right h).trans ?_
  rw [hN, dvd_def]; norm_cast

def cnt (s : Fin 8 → Bool) : ℤ := ∑ i, if s i then 1 else 0

theorem half_iff {a : Fin 8 → ℝ} {k : Fin 8 → ℤ} (hk : ∀ i, a i = k i + 1 / 2) (s : Fin 8 → Bool) :
    signed s a ∈ E8 ↔ cnt s ≡ ∑ i, k i + 4 [ZMOD 2] := by
  have hg : ∀ i, signed s a i = ((if s i then -k i - 1 else k i : ℤ) : ℝ) + 1 / 2 := fun i => by
    simp only [signed, hk]; split_ifs <;> push_cast <;> ring
  have h2 : (2 : ℤ) ∣ ∑ i, ((if s i then -k i - 1 else k i) + (if s i then 1 else 0) - k i) :=
    Finset.dvd_sum fun i _ => by split_ifs <;> omega
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib] at h2
  rw [mem_iff (Or.inr fun i => ⟨_, hg i⟩) (∑ i, (if s i then -k i - 1 else k i) + 4)
    (by simp [hg, Finset.sum_add_distrib]; norm_num)]
  unfold cnt Int.ModEq; omega

end X4_457634

open X4_457634 OMA.S_mo_457634_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_457634_c2.main := by
  refine ⟨⟨?_, ?_⟩, ?_, fun a ha s => ?_⟩
  · have hi : Integral ![-1, 1, 0, 0, 0, 0, 0, 0] := fun i =>
      ⟨![-1, 1, 0, 0, 0, 0, 0, 0] i, by fin_cases i <;> simp⟩
    refine ⟨_, ⟨Or.inl hi, 0, ?_⟩, hi, ?_, ?_⟩ <;>
      norm_num [negCount, Fin.card_filter_univ_succ, Fin.sum_univ_succ]
  · have hi : HalfIntegral ![-1/2, 3/2, 1/2, 1/2, 1/2, 1/2, 1/2, 1/2] := fun i =>
      ⟨![-1, 1, 0, 0, 0, 0, 0, 0] i, by fin_cases i <;> norm_num⟩
    refine ⟨_, ⟨Or.inr hi, 2, ?_⟩, hi, ?_, ?_⟩ <;>
      norm_num [negCount, Fin.card_filter_univ_succ, Fin.sum_univ_succ]
  · intro a ha hh
    choose k hk using hh
    have hpos : ∀ i, 0 < a i := fun i => (ha i).lt_of_ne fun h => by
      have : 2 * k i + 1 = 0 := by exact_mod_cast (by linarith [hk i] : (2 * k i + 1 : ℝ) = 0)
      omega
    refine ⟨∑ i, k i + 4, by simp [hk, Finset.sum_add_distrib]; norm_num, fun s => ?_, fun t => ?_⟩
    · rw [half_iff hk, negCount, cnt, Finset.card_filter]
      push_cast
      congr! 2 with i
      cases h : s i <;> simp [signed, h, hpos i, (hpos i).le]
    · simp [ExistsUnique, half_iff hk, cnt, Fin.sum_univ_castSucc (n := 7), Int.ModEq, -Finset.sum_boole, -Fin.reduceLast]
      omega
  · choose k hk using ha
    have hg : ∀ i, signed s a i = ((if s i then -k i else k i : ℤ) : ℝ) := fun i => by
      simp only [signed, hk]; split_ifs <;> simp
    have h2 : (2 : ℤ) ∣ ∑ i, ((if s i then -k i else k i) - k i) :=
      Finset.dvd_sum fun i _ => by split_ifs <;> omega
    rw [Finset.sum_sub_distrib] at h2
    rw [mem_iff (Or.inl fun i => ⟨_, hg i⟩) (∑ i, (if s i then -k i else k i)) (by simp [hg]),
      mem_iff (Or.inl fun i => ⟨_, hk i⟩) (∑ i, k i) (by simp [hk])]
    omega
