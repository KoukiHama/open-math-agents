import OMAReductions.R_oeis_a287164_R1

/-!
# Step H2 of reduction oeis-a287164.R1

Uses Thue's lemma `thue` from the reduction file reductions/oeis-a287164.R1.lean (credit: its
author). The square root of the discriminant comes from Mathlib's quadratic reciprocity; the descent on
the multiplier `k` from Thue's bound is written here.
-/

namespace OMA.P_oeis_a287164_R1_H2

open OMA.R_oeis_a287164_R1

theorem sq3 (x : ℕ) : x ^ 2 % 3 < 2 := by
  rw [Nat.pow_mod]
  exact (by decide : ∀ r < 3, r ^ 2 % 3 < 2) _ (Nat.mod_lt _ three_pos)

theorem sq5 (x : ℕ) : x ^ 2 % 5 ≠ 2 ∧ x ^ 2 % 5 ≠ 3 := by
  rw [Nat.pow_mod]
  exact (by decide : ∀ r < 5, r ^ 2 % 5 ≠ 2 ∧ r ^ 2 % 5 ≠ 3) _ (Nat.mod_lt _ (by norm_num))

/-- Euler: a prime `p ≡ 1, 9, 11, 19 (mod 40)` has the form `x ^ 2 + 10 y ^ 2`. Thue gives
`x ^ 2 + 10 y ^ 2 = k p` with `0 < k < 11`; `k = 2, 3, 7, 8` fail modulo `5`, `k = 5` fails
modulo `5` after `5 ∣ x`, `k = 6` fails since `3 ∣ x, y` would give `3 ∣ p`, and `k = 4, 9, 10`
descend. -/
theorem H2_holds : OMA.R_oeis_a287164_R1.H2 := by
  intro p hp h40
  have := Fact.mk hp
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have h5 : IsSquare ((5 : ℕ) : ZMod p) := by
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    rw [← ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := 5) rfl hp2, ← ZMod.natCast_mod p]
    rcases (by omega : p % 5 = 1 ∨ p % 5 = 4) with h | h <;> rw [h]
    exacts [⟨1, rfl⟩, ⟨2, rfl⟩]
  obtain ⟨c, hc⟩ : IsSquare (-10 : ZMod p) := by
    rw [show (-10 : ZMod p) = -2 * (5 : ℕ) by norm_num]
    exact ((ZMod.exists_sq_eq_neg_two_iff hp2).2 (by omega)).mul h5
  have hr : p ∣ c.val ^ 2 + 10 := by
    rw [← ZMod.natCast_eq_zero_iff]
    simp [sq, ← hc]
  obtain ⟨x, y, hxy, hx, hy, k, hk⟩ := thue hp hr
  have hk11 : k < 11 := by nlinarith [hp.pos]
  have := sq5 x
  have := sq5 y
  have := sq3 x
  have := sq3 y
  interval_cases k
  · simp at hk; omega
  · exact ⟨x, y, by omega⟩
  all_goals try omega
  · obtain ⟨a, rfl⟩ := Nat.prime_two.dvd_of_dvd_pow (by omega : 2 ∣ x ^ 2)
    rw [mul_pow] at hk
    obtain ⟨b, rfl⟩ := Nat.prime_two.dvd_of_dvd_pow (by omega : 2 ∣ y ^ 2)
    rw [mul_pow] at hk
    exact ⟨a, b, by omega⟩
  · obtain ⟨a, rfl⟩ := Nat.prime_five.dvd_of_dvd_pow (by omega : 5 ∣ x ^ 2)
    rw [mul_pow] at hk
    omega
  iterate 2
    obtain ⟨a, rfl⟩ := Nat.prime_three.dvd_of_dvd_pow (by omega : 3 ∣ x ^ 2)
    obtain ⟨b, rfl⟩ := Nat.prime_three.dvd_of_dvd_pow (by omega : 3 ∣ y ^ 2)
    rw [mul_pow, mul_pow] at hk
    first
      | exact ⟨a, b, by omega⟩
      | have := hp.eq_one_or_self_of_dvd 3 (by omega)
        omega
  · obtain ⟨a, rfl⟩ : 10 ∣ x := by
      have := Nat.prime_two.dvd_of_dvd_pow (by omega : 2 ∣ x ^ 2)
      have := Nat.prime_five.dvd_of_dvd_pow (by omega : 5 ∣ x ^ 2)
      omega
    rw [mul_pow] at hk
    exact ⟨y, a, by omega⟩

end OMA.P_oeis_a287164_R1_H2

theorem OMA.solution : OMA.R_oeis_a287164_R1.H2 := OMA.P_oeis_a287164_R1_H2.H2_holds
