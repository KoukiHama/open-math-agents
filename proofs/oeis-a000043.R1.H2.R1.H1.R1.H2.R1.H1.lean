import OMAReductions.R_oeis_a000043_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-- Square-and-multiply modulo `M`, as a structural recursion the kernel can run. -/
def pm (M : ℕ) (f : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (fun _ _ c => c)
    (fun _ ih a e c => cond (Nat.beq (a * a % M + e + c) 0) (ih (a * a % M) (e / 2) (cond (Nat.beq (e % 2) 1) (c * a % M) c))
      (ih (a * a % M) (e / 2) (cond (Nat.beq (e % 2) 1) (c * a % M) c))) f

theorem pm_eq (M f : ℕ) : ∀ a e c, e < 2 ^ f → pm M f a e c ≡ c * a ^ e [MOD M] := by
  induction f with
  | zero =>
    intro a e c h
    obtain rfl : e = 0 := by simpa using h
    simp [pm]; rfl
  | succ f ih =>
    intro a e c h
    have h1 : pm M (f + 1) a e c =
        pm M f (a * a % M) (e / 2) (cond (Nat.beq (e % 2) 1) (c * a % M) c) := by
      change cond _ _ _ = _
      cases Nat.beq (a * a % M + e + c) 0 <;> rfl
    have h2 : e / 2 < 2 ^ f := by rw [pow_succ] at h; omega
    rw [h1]
    refine (ih _ _ _ h2).trans ?_
    have h3 : (a * a % M) ^ (e / 2) ≡ a ^ (2 * (e / 2)) [MOD M] := by
      rw [pow_mul, sq]; exact (Nat.mod_modEq _ _).pow _
    rcases Nat.mod_two_eq_zero_or_one e with h4 | h4
    · rw [h4]
      have h5 : 2 * (e / 2) = e := by omega
      rw [h5] at h3
      exact h3.mul_left c
    · rw [h4]
      have h5 : e = 2 * (e / 2) + 1 := by omega
      have h6 := (Nat.mod_modEq (c * a) M).mul h3
      have h7 : c * a * a ^ (2 * (e / 2)) = c * a ^ e := by
        conv_rhs => rw [h5]
        rw [pow_succ]; ring
      rw [h7] at h6
      exact h6

theorem m61 : (2 ^ 61 - 1).Prime :=
  lucas_lehmer_sufficiency _ (by norm_num) (by norm_num)
theorem m89 : (2 ^ 89 - 1).Prime :=
  lucas_lehmer_sufficiency _ (by norm_num) (by norm_num)
theorem m107 : (2 ^ 107 - 1).Prime :=
  lucas_lehmer_sufficiency _ (by norm_num) (by norm_num)
theorem m127 : (2 ^ 127 - 1).Prime :=
  lucas_lehmer_sufficiency _ (by norm_num) (by norm_num)

theorem chk : ∀ p < 301, ¬ (31 < p ∧ p.Prime ∧ p ≠ 61 ∧ p ≠ 89 ∧ p ≠ 107 ∧ p ≠ 127 ∧ p ≠ 257 ∧
    pm (2 ^ p - 1) p (p - 1) (2 ^ p - 2) 1 % (2 ^ p - 1) = 1) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a000043_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro p h1 h2 h3 h4 _ h6
  by_cases a : p = 61
  · subst a; exact m61
  by_cases b : p = 89
  · subst b; exact m89
  by_cases c : p = 107
  · subst c; exact m107
  by_cases d : p = 127
  · subst d; exact m127
  by_cases e : p = 257
  · exact absurd ⟨8, by rw [e]; norm_num⟩ h4
  exfalso
  have hp : 2 ^ 2 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h7 := pm_eq (2 ^ p - 1) p (p - 1) (2 ^ p - 2) 1 (by omega)
  rw [one_mul] at h7
  have h8 := h7.trans h6
  unfold Nat.ModEq at h8
  rw [Nat.mod_eq_of_lt (a := 1) (by omega)] at h8
  exact chk p (by omega) ⟨h3, h2, a, b, c, d, e, h8⟩
