import OMAReductions.R_oeis_a177768_R1_H1_R1_H1_R1_H2_R1_H1_R1

/-!
`x = 2 ^ N - 1 - 2 ^ j` has all `N` binary digits equal to one except the one at position `j`.
Induction on `N`, using that the digit sum of `2 y + b` (`b < 2`) is `b` plus that of `y`.
-/

theorem OMA.solution : OMA.R_oeis_a177768_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a177768_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1
  have dbl : ∀ y b : ℕ, b < 2 → (Nat.digits 2 (2 * y + b)).sum = b + (Nat.digits 2 y).sum := by
    intro y b hb
    rcases Nat.eq_zero_or_pos (2 * y + b) with h | h
    · have hy : y = 0 := by omega
      have hb0 : b = 0 := by omega
      subst hy; subst hb0; simp
    · rw [Nat.digits_def' (by norm_num) h, List.sum_cons,
        show (2 * y + b) % 2 = b by omega, show (2 * y + b) / 2 = y by omega]
  have ones : ∀ M : ℕ, ∃ y : ℕ, y + 1 = 2 ^ M ∧ (Nat.digits 2 y).sum = M := by
    intro M
    induction M with
    | zero => exact ⟨0, by norm_num, by simp⟩
    | succ M ih =>
      obtain ⟨y, h1, h2⟩ := ih
      refine ⟨2 * y + 1, ?_, ?_⟩
      · rw [pow_succ, ← h1]; ring
      · rw [dbl y 1 (by norm_num), h2]; ring
  intro N
  induction N with
  | zero => intro j hj; omega
  | succ N ih =>
    intro j hj
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · obtain ⟨y, h1, h2⟩ := ones N
      refine ⟨2 * y + 0, ?_, ?_⟩
      · rw [h0, pow_succ, ← h1]; ring
      · rw [dbl y 0 (by norm_num), h2]; omega
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      obtain ⟨x, h1, h2⟩ := ih i (by omega)
      refine ⟨2 * x + 1, ?_, ?_⟩
      · rw [pow_succ, pow_succ, ← h1]; ring
      · rw [dbl x 1 (by norm_num), h2]; omega
