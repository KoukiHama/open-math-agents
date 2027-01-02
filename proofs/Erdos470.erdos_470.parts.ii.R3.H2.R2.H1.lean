import OMAReductions.R_Erdos470_erdos_470_parts_ii_R3_H2_R2
import Mathlib

/-!
# Arithmetic obstruction for the complementary dyadic prime-pair families

Prepared for Maurizio Parton (@parton69), ChatGPT (GPT-6 Astra Pro).
Apache-2.0.

Both families satisfy `x^3 = t*D+r+2`, `p = (t+1)*D+1`, `q = t*(p+1)+1`, and then the
excess equals `r*(p+q)+x^3`. This proves neither primality nor the remaining prime-pair
infinitude hypothesis H2.
-/

theorem OMA.solution : OMA.R_Erdos470_erdos_470_parts_ii_R3_H2_R2.H1 := by
  intro x c p q h
  obtain ⟨t, r, D, hB, hp, hq, hr, hrt, hg⟩ : ∃ t r D, x^3 = t*D+r+2 ∧ p = (t+1)*D+1 ∧
      q = t*(p+1)+1 ∧ 1 ≤ r ∧ r < t ∧ (t+2)*r+1 < D := by
    obtain ⟨hc, hw, hp, hq⟩ | ⟨hc, hw, hp, hq⟩ := h
    · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (show c^3+2 ≤ x+c by omega)
      obtain ⟨D, hD⟩ := Nat.exists_eq_add_of_le (show c*x+1 ≤ x^2+c^2 by nlinarith)
      have hB : x^3 = (x+c)*D+r+2 := by nlinarith [congrArg ((x+c)*·) hD]
      have := Nat.mul_le_mul_right x (show 3*c ≤ c^3 by nlinarith)
      exact ⟨x+c, r, D, hB, by linarith, hq, by omega, by omega,
        by nlinarith [congrArg ((x+c+2)*·) hr]⟩
    · have : 2^3 ≤ c^3 := Nat.pow_le_pow_left hc 3
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (show 2 ≤ c^3 by omega)
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (show c ≤ x by omega)
      rw [Nat.add_sub_cancel_left] at hq
      exact ⟨t, r, (c+t)^2+c*(c+t)+c^2, by linarith, by linarith, hq, by omega, by omega,
        by nlinarith [Nat.mul_le_mul_left (t+2) (show r+1 ≤ t by omega)]⟩
  intro B S
  change B = _ at hB
  rw [show S = B*p*q+(r*(p+q)+B) by
    simp only [S]
    rw [show B-1 = t*D+r+1 by omega, hB, hq, hp]
    ring, Nat.add_sub_cancel_left]
  refine ⟨by nlinarith, by nlinarith, by omega, by nlinarith, fun a b _ _ ⟨h1, h2⟩ => ?_⟩
  have hbr : b ≤ r := by
    by_contra h
    have := Nat.mul_le_mul_right q (show r+1 ≤ b by omega)
    have := Nat.mul_le_mul_right p (show r+1 ≤ t by omega)
    nlinarith
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hbr
  rw [hq] at h1 h2
  have := Nat.lt_of_mul_lt_mul_right (show (b+k+k*t)*p < a*p by nlinarith)
  have := Nat.mul_le_mul_left (t+1) (Nat.le_add_left k b)
  have := Nat.lt_of_mul_lt_mul_right (show a*p < (b+k+k*t+1)*p by nlinarith)
  omega
