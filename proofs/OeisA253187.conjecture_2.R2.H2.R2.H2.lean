import OMAReductions.R_OeisA253187_conjecture_2_R2_H2_R2
import Mathlib

/-
For each of the three admissible indices the sum of squares forces the first
coordinate into a single residue class, and that class is exactly the range
of the linear form in the conclusion.
-/

private lemma lift (m : ℕ) (u r : ℤ) (h : (u : ZMod m) = r) :
    ∃ t : ℤ, u = (m : ℤ) * t + r := by
  have hd : (m : ℤ) ∣ u - r :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (u - r) m).mp (by
      push_cast
      rw [h]
      simp)
  obtain ⟨t, ht⟩ := hd
  exact ⟨t, by linear_combination ht⟩

private lemma square_sum_five (u v N : ℤ) (h : u ^ 2 + v ^ 2 = 12 * N + 2) :
    ∃ x : ℤ, (6 * x - 1) ^ 2 = u ^ 2 := by
  have hmod : (u : ZMod 12) ^ 2 + (v : ZMod 12) ^ 2 = 2 := by
    have hc := congrArg (fun z : ℤ => (z : ZMod 12)) h
    have h12 : (12 : ZMod 12) = 0 := by decide
    simpa [h12, Int.cast_add, Int.cast_mul, Int.cast_pow] using hc
  have hu : (u : ZMod 12) ^ 2 = 1 := by
    have hs : ∀ a b : ZMod 12, a ^ 2 + b ^ 2 = 2 → a ^ 2 = 1 := by decide
    exact hs _ _ hmod
  have hroot : (u : ZMod 12) = 1 ∨ (u : ZMod 12) = 5 ∨
      (u : ZMod 12) = 7 ∨ (u : ZMod 12) = 11 := by
    have hr : ∀ a : ZMod 12, a ^ 2 = 1 → a = 1 ∨ a = 5 ∨ a = 7 ∨ a = 11 := by decide
    exact hr _ hu
  rcases hroot with h1 | h5 | h7 | h11
  · obtain ⟨t, ht⟩ := lift 12 u 1 h1
    refine ⟨-(2 * t), ?_⟩
    rw [ht]; ring
  · obtain ⟨t, ht⟩ := lift 12 u 5 h5
    refine ⟨2 * t + 1, ?_⟩
    rw [ht]; ring
  · obtain ⟨t, ht⟩ := lift 12 u 7 h7
    refine ⟨-(2 * t + 1), ?_⟩
    rw [ht]; ring
  · obtain ⟨t, ht⟩ := lift 12 u 11 h11
    refine ⟨2 * t + 2, ?_⟩
    rw [ht]; ring

private lemma square_sum_six (u v N : ℤ) (h : u ^ 2 + v ^ 2 = 16 * N + 8) :
    ∃ x : ℤ, (8 * x - 2) ^ 2 = u ^ 2 := by
  have hmod : (u : ZMod 16) ^ 2 + (v : ZMod 16) ^ 2 = 8 := by
    have hc := congrArg (fun z : ℤ => (z : ZMod 16)) h
    have h16 : (16 : ZMod 16) = 0 := by decide
    simpa [h16, Int.cast_add, Int.cast_mul, Int.cast_pow] using hc
  have hu : (u : ZMod 16) ^ 2 = 4 := by
    have hs : ∀ a b : ZMod 16, a ^ 2 + b ^ 2 = 8 → a ^ 2 = 4 ∧ b ^ 2 = 4 := by decide
    exact (hs _ _ hmod).1
  have hroot : (u : ZMod 16) = 2 ∨ (u : ZMod 16) = 6 ∨
      (u : ZMod 16) = 10 ∨ (u : ZMod 16) = 14 := by
    have hr : ∀ a : ZMod 16, a ^ 2 = 4 → a = 2 ∨ a = 6 ∨ a = 10 ∨ a = 14 := by decide
    exact hr _ hu
  rcases hroot with h2 | h6 | h10 | h14
  · obtain ⟨t, ht⟩ := lift 16 u 2 h2
    refine ⟨-(2 * t), ?_⟩
    rw [ht]; ring
  · obtain ⟨t, ht⟩ := lift 16 u 6 h6
    refine ⟨2 * t + 1, ?_⟩
    rw [ht]; ring
  · obtain ⟨t, ht⟩ := lift 16 u 10 h10
    refine ⟨-(2 * t + 1), ?_⟩
    rw [ht]; ring
  · obtain ⟨t, ht⟩ := lift 16 u 14 h14
    refine ⟨2 * t + 2, ?_⟩
    rw [ht]; ring

private lemma square_sum_seven (u v N : ℤ) (h : u ^ 2 + v ^ 2 = 20 * N + 18) :
    ∃ x : ℤ, (10 * x - 3) ^ 2 = u ^ 2 := by
  have hmod : (u : ZMod 20) ^ 2 + (v : ZMod 20) ^ 2 = 18 := by
    have hc := congrArg (fun z : ℤ => (z : ZMod 20)) h
    have h20 : (20 : ZMod 20) = 0 := by decide
    simpa [h20, Int.cast_add, Int.cast_mul, Int.cast_pow] using hc
  have hu : (u : ZMod 20) ^ 2 = 9 := by
    have hs : ∀ a b : ZMod 20, a ^ 2 + b ^ 2 = 18 → a ^ 2 = 9 ∧ b ^ 2 = 9 := by decide
    exact (hs _ _ hmod).1
  have hroot : (u : ZMod 20) = 3 ∨ (u : ZMod 20) = 7 ∨
      (u : ZMod 20) = 13 ∨ (u : ZMod 20) = 17 := by
    have hr : ∀ a : ZMod 20, a ^ 2 = 9 → a = 3 ∨ a = 7 ∨ a = 13 ∨ a = 17 := by decide
    exact hr _ hu
  rcases hroot with h3 | h7 | h13 | h17
  · obtain ⟨t, ht⟩ := lift 20 u 3 h3
    refine ⟨-(2 * t), ?_⟩
    rw [ht]; ring
  · obtain ⟨t, ht⟩ := lift 20 u 7 h7
    refine ⟨2 * t + 1, ?_⟩
    rw [ht]; ring
  · obtain ⟨t, ht⟩ := lift 20 u 13 h13
    refine ⟨-(2 * t + 1), ?_⟩
    rw [ht]; ring
  · obtain ⟨t, ht⟩ := lift 20 u 17 h17
    refine ⟨2 * t + 2, ?_⟩
    rw [ht]; ring

theorem OMA.solution : OMA.R_OeisA253187_conjecture_2_R2_H2_R2.H2 := by
  intro k hk1 hk2 u v N hsum
  have hk : k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases hk with rfl | rfl | rfl
  · simpa using square_sum_five u v N (by simpa using hsum)
  · simpa using square_sum_six u v N (by simpa using hsum)
  · simpa using square_sum_seven u v N (by simpa using hsum)
