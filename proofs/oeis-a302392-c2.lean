import OMAStatements.S_oeis_a302392_c2
import Mathlib

/-!
The partitions (x, y, z) of 3n correspond to the pairs (k, i) = (x, y) of the double sum.
Written over ranges, each row of the double sum is a sum of parities. The rows k = 1 and k = 2
for n+2 are computed explicitly, and the rows k+2 reproduce the double sum for n
after the shift of i by 2. So a (n+2) = a n + h n with h explicit, and four instances give the
recurrence, whose characteristic polynomial is (1-x) (1-x^2) (1-x^4).
-/

open OMA.S_oeis_a302392_c2 Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a302392_c2.main := by
  have h1 : ∀ n : ℕ, a n = ∑ k ∈ Icc 1 n, ∑ i ∈ Icc k ((3 * n - k) / 2),
      (k % 2 + i % 2 + (3 * n - i - k) % 2) := by
    intro n
    rw [a, sum_sigma']
    refine sum_nbij' (fun t => ⟨t.1, t.2.1⟩)
      (fun p => (p.1, p.2, 3 * n - p.1 - p.2)) ?_ ?_ ?_ (fun _ _ => rfl) ?_
    all_goals
      intros
      simp [parts3, oddParts, List.countP_cons, Prod.ext_iff] at * <;> (try split_ifs) <;> omega
  let J := fun n k : ℕ => ∑ i ∈ range ((3 * n - k) / 2 + 1 - k),
    (k % 2 + ((k + i) % 2 + (n + i) % 2))
  have h2 : ∀ n, a n = ∑ k ∈ range n, J n (1 + k) := fun n => by
    simp only [h1, ← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    exact sum_congr rfl fun k _ => sum_congr rfl fun i hi => by
      simp at hi
      omega
  have hpar : ∀ c M : ℕ, ∑ i ∈ range M, (c + i) % 2 = (M + c % 2) / 2 := fun c M => by
    induction M <;> simp [sum_range_succ, *] <;> omega
  have hT : ∀ n : ℕ, a (n + 2) = a n + J (n + 2) (1 + (0 + 1)) + J (n + 2) (1 + 0) := fun n => by
    have e : ∀ k ∈ range n, J (n + 2) (1 + (k + 1 + 1)) = J n (1 + k) := fun k hk => by
      rw [mem_range] at hk
      exact sum_congr (congrArg range (by omega)) fun i _ => by omega
    simp only [h2, sum_range_succ', sum_congr rfl e]
  refine ⟨h1, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
  simp only [Nat.reduceSubDiff]
  have g1 : a (m + 3) = _ := hT (m + 1)
  have g2 : a (m + 4) = _ := hT (m + 2)
  have g5 : a (m + 7) = _ := hT (m + 5)
  have g6 : a (m + 8) = _ := hT (m + 6)
  simp [J, mul_add, sum_add_distrib, hpar, -Nat.add_mod_left] at g1 g2 g5 g6
  have := Nat.mod_lt m four_pos
  interval_cases h : m % 4 <;> omega
