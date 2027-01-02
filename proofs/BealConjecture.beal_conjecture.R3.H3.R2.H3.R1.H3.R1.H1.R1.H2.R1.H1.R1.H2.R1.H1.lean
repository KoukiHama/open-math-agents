import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R2_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1

theorem OMA_modkill_aux (p : ℕ) {u y x : ℤ}
    (h : y ^ 5 = u ^ 4 - 33750 * u ^ 3 * x ^ 5 + 4805419921875 * u * x ^ 15 -
      16218292236328125 * x ^ 20)
    (hall : ∀ z : ZMod p, (y : ZMod p) ^ 5 ≠ z ^ 4 - 33750 * z ^ 3 * (x : ZMod p) ^ 5 +
      4805419921875 * z * (x : ZMod p) ^ 15 - 16218292236328125 * (x : ZMod p) ^ 20) :
    False := by
  apply hall (u : ZMod p)
  have h2 : ((y ^ 5 : ℤ) : ZMod p) = ((u ^ 4 - 33750 * u ^ 3 * x ^ 5 + 4805419921875 * u * x ^ 15 -
      16218292236328125 * x ^ 20 : ℤ) : ZMod p) := by rw [h]
  first
    | (push_cast at h2; exact h2)
    | exact_mod_cast h2

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro a b t hlo hhi _hhi' u x y ha hb7 ht hab h3b hq6 hax hxy hux hcxy h3u h5u h5y h11y hx2 hy30 hy8 hm1 hm2 hm3 hu25 hb25 hb11 hb11a hb11b h2187 h625 hbx hyb hyu
  have hA1 : (150:ℤ) < (a:ℤ) := by exact_mod_cast hlo
  have hA2 : (a:ℤ) ≤ 300 := by exact_mod_cast hhi
  have hax' : (a:ℤ) = 5 * (x * y) := by rw [hax]; ring
  have hP1 : 30 < x * y := by first | omega | nlinarith
  have hP2 : x * y ≤ 60 := by first | omega | nlinarith
  rcases lt_trichotomy y 0 with hyn | hy0 | hyp
  · have hxn : x < 0 := by
      by_contra hc
      have hc' : 0 ≤ x := not_lt.mp hc
      nlinarith [mul_nonneg hc' (show (0:ℤ) ≤ -y by omega)]
    have hyl : -60 ≤ y := by
      nlinarith [mul_nonneg (show (0:ℤ) ≤ -x-1 by omega) (show (0:ℤ) ≤ -y by omega)]
    have hy' : y = -29 ∨ y = -59 := by omega
    rcases hy' with rfl | rfl
    · omega
    · have hx : x = -1 := by omega
      subst hx
      first
        | exact OMA_modkill_aux 7 hyu (by decide +kernel)
        | exact OMA_modkill_aux 13 hyu (by decide +kernel)
        | exact OMA_modkill_aux 11 hyu (by decide +kernel)
  · subst hy0
    omega
  · have hxp : 0 < x := by
      by_contra hc
      have hc' : x ≤ 0 := not_lt.mp hc
      nlinarith [mul_nonneg (show (0:ℤ) ≤ -x by omega) hyp.le]
    have hyl : y ≤ 60 := by
      nlinarith [mul_nonneg (show (0:ℤ) ≤ x-1 by omega) hyp.le]
    have hy' : y = 1 ∨ y = 31 := by omega
    rcases hy' with rfl | rfl
    · have hx : x = 31 ∨ x = 33 ∨ x = 35 ∨ x = 37 ∨ x = 39 ∨ x = 41 ∨ x = 43 ∨ x = 45 ∨
          x = 47 ∨ x = 49 ∨ x = 51 ∨ x = 53 ∨ x = 55 ∨ x = 57 ∨ x = 59 := by omega
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
        | exact OMA_modkill_aux 11 hyu (by decide +kernel)
        | exact OMA_modkill_aux 7 hyu (by decide +kernel)
        | exact OMA_modkill_aux 13 hyu (by decide +kernel)
    · have hx : x = 1 := by omega
      subst hx
      first
        | exact OMA_modkill_aux 11 hyu (by decide +kernel)
        | exact OMA_modkill_aux 7 hyu (by decide +kernel)
        | exact OMA_modkill_aux 13 hyu (by decide +kernel)
