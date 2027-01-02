import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R2_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1

theorem OMA_b12_modcheck (p : ℕ) (x y u : ℤ)
    (h : y ^ 5 = u ^ 4 - 33750 * u ^ 3 * x ^ 5 + 4805419921875 * u * x ^ 15 -
      16218292236328125 * x ^ 20)
    (hp : ∀ z : ZMod p, (y : ZMod p) ^ 5 ≠ z ^ 4 - 33750 * z ^ 3 * (x : ZMod p) ^ 5 +
      4805419921875 * z * (x : ZMod p) ^ 15 - 16218292236328125 * (x : ZMod p) ^ 20) :
    False := by
  apply hp (u : ZMod p)
  have h2 := congrArg (fun w : ℤ => (w : ZMod p)) h
  push_cast at h2
  first | exact h2 | linear_combination h2

set_option maxHeartbeats 0 in
theorem OMA_b12_pairs (x y : ℤ) (h1 : 120 < x * y) (h2 : x * y ≤ 240) (hx2 : x % 2 = 1)
    (hy30 : y % 30 = 1) (h11 : ¬ (11 : ℤ) ∣ y) :
    (y = 1 ∧ 121 ≤ x ∧ x ≤ 239) ∨ (x = 1 ∧ y = 151) ∨ (x = 1 ∧ y = 181) ∨
      (x = 1 ∧ y = 211) ∨ (x = 3 ∧ y = 61) ∨ (x = 5 ∧ y = 31) ∨ (x = 7 ∧ y = 31) ∨
      (x = -5 ∧ y = -29) ∨ (x = -7 ∧ y = -29) ∨ (x = -3 ∧ y = -59) ∨ (x = -1 ∧ y = -149) ∨
      (x = -1 ∧ y = -179) ∨ (x = -1 ∧ y = -239) := by
  rcases lt_trichotomy y 0 with hy | hy | hy
  · have hx : x < 0 := by
      by_contra hx
      push_neg at hx
      nlinarith
    have hm : 0 ≤ (-x - 1) * (-y) := mul_nonneg (by omega) (by omega)
    have hyl : -240 ≤ y := by nlinarith
    clear hm
    interval_cases y <;> (try norm_num) <;> omega
  · subst hy; simp at h1
  · have hx : 0 < x := by
      by_contra hx
      push_neg at hx
      nlinarith
    have hm : 0 ≤ (x - 1) * y := mul_nonneg (by omega) (by omega)
    have hyu : y ≤ 240 := by nlinarith
    clear hm
    interval_cases y <;> (try norm_num) <;> omega

set_option maxHeartbeats 0 in
theorem OMA_b12_case (x y u : ℤ)
    (hpair : (y = 1 ∧ 121 ≤ x ∧ x ≤ 239) ∨ (x = 1 ∧ y = 151) ∨ (x = 1 ∧ y = 181) ∨
      (x = 1 ∧ y = 211) ∨ (x = 3 ∧ y = 61) ∨ (x = 5 ∧ y = 31) ∨ (x = 7 ∧ y = 31) ∨
      (x = -5 ∧ y = -29) ∨ (x = -7 ∧ y = -29) ∨ (x = -3 ∧ y = -59) ∨ (x = -1 ∧ y = -149) ∨
      (x = -1 ∧ y = -179) ∨ (x = -1 ∧ y = -239))
    (hx2 : x % 2 = 1)
    (heq : y ^ 5 = u ^ 4 - 33750 * u ^ 3 * x ^ 5 + 4805419921875 * u * x ^ 15 -
      16218292236328125 * x ^ 20) : False := by
  rcases hpair with ⟨rfl, hxl, hxu⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨k, rfl⟩ : ∃ k : ℤ, x = 2 * k + 1 := ⟨x / 2, by omega⟩
    have hk1 : 60 ≤ k := by omega
    have hk2 : k ≤ 119 := by omega
    clear hxl hxu hx2
    interval_cases k
    all_goals
      first
        | exact OMA_b12_modcheck 7 _ _ _ heq (by decide +kernel)
        | exact OMA_b12_modcheck 11 _ _ _ heq (by decide +kernel)
        | exact OMA_b12_modcheck 13 _ _ _ heq (by decide +kernel)
        | exact OMA_b12_modcheck 17 _ _ _ heq (by decide +kernel)
        | exact OMA_b12_modcheck 19 _ _ _ heq (by decide +kernel)
        | exact OMA_b12_modcheck 23 _ _ _ heq (by decide +kernel)
        | exact OMA_b12_modcheck 29 _ _ _ heq (by decide +kernel)
        | exact OMA_b12_modcheck 31 _ _ _ heq (by decide +kernel)
        | exact OMA_b12_modcheck 37 _ _ _ heq (by decide +kernel)
        | exact OMA_b12_modcheck 41 _ _ _ heq (by decide +kernel)
        | exact OMA_b12_modcheck 43 _ _ _ heq (by decide +kernel)
        | exact OMA_b12_modcheck 47 _ _ _ heq (by decide +kernel)
        | exact OMA_b12_modcheck 53 _ _ _ heq (by decide +kernel)
        | exact OMA_b12_modcheck 59 _ _ _ heq (by decide +kernel)
        | exact OMA_b12_modcheck 61 _ _ _ heq (by decide +kernel)
        | exact OMA_b12_modcheck 67 _ _ _ heq (by decide +kernel)
        | exact OMA_b12_modcheck 71 _ _ _ heq (by decide +kernel)
        | exact OMA_b12_modcheck 73 _ _ _ heq (by decide +kernel)
        | exact OMA_b12_modcheck 79 _ _ _ heq (by decide +kernel)
        | exact OMA_b12_modcheck 83 _ _ _ heq (by decide +kernel)
        | exact OMA_b12_modcheck 89 _ _ _ heq (by decide +kernel)
        | exact OMA_b12_modcheck 97 _ _ _ heq (by decide +kernel)
        | exact OMA_b12_modcheck 101 _ _ _ heq (by decide +kernel)
        | exact OMA_b12_modcheck 103 _ _ _ heq (by decide +kernel)
        | exact OMA_b12_modcheck 107 _ _ _ heq (by decide +kernel)
        | exact OMA_b12_modcheck 109 _ _ _ heq (by decide +kernel)
        | exact OMA_b12_modcheck 113 _ _ _ heq (by decide +kernel)
        | exact OMA_b12_modcheck 127 _ _ _ heq (by decide +kernel)
        | exact OMA_b12_modcheck 131 _ _ _ heq (by decide +kernel)
        | exact OMA_b12_modcheck 137 _ _ _ heq (by decide +kernel)
        | exact OMA_b12_modcheck 139 _ _ _ heq (by decide +kernel)
        | exact OMA_b12_modcheck 149 _ _ _ heq (by decide +kernel)
  all_goals
    first
      | exact OMA_b12_modcheck 7 _ _ _ heq (by decide +kernel)
      | exact OMA_b12_modcheck 11 _ _ _ heq (by decide +kernel)
      | exact OMA_b12_modcheck 13 _ _ _ heq (by decide +kernel)
      | exact OMA_b12_modcheck 17 _ _ _ heq (by decide +kernel)
      | exact OMA_b12_modcheck 19 _ _ _ heq (by decide +kernel)
      | exact OMA_b12_modcheck 23 _ _ _ heq (by decide +kernel)
      | exact OMA_b12_modcheck 29 _ _ _ heq (by decide +kernel)
      | exact OMA_b12_modcheck 31 _ _ _ heq (by decide +kernel)
      | exact OMA_b12_modcheck 37 _ _ _ heq (by decide +kernel)
      | exact OMA_b12_modcheck 41 _ _ _ heq (by decide +kernel)
      | exact OMA_b12_modcheck 43 _ _ _ heq (by decide +kernel)
      | exact OMA_b12_modcheck 47 _ _ _ heq (by decide +kernel)
      | exact OMA_b12_modcheck 53 _ _ _ heq (by decide +kernel)
      | exact OMA_b12_modcheck 59 _ _ _ heq (by decide +kernel)
      | exact OMA_b12_modcheck 61 _ _ _ heq (by decide +kernel)
      | exact OMA_b12_modcheck 67 _ _ _ heq (by decide +kernel)
      | exact OMA_b12_modcheck 71 _ _ _ heq (by decide +kernel)
      | exact OMA_b12_modcheck 73 _ _ _ heq (by decide +kernel)
      | exact OMA_b12_modcheck 79 _ _ _ heq (by decide +kernel)
      | exact OMA_b12_modcheck 83 _ _ _ heq (by decide +kernel)
      | exact OMA_b12_modcheck 89 _ _ _ heq (by decide +kernel)
      | exact OMA_b12_modcheck 97 _ _ _ heq (by decide +kernel)
      | exact OMA_b12_modcheck 101 _ _ _ heq (by decide +kernel)
      | exact OMA_b12_modcheck 103 _ _ _ heq (by decide +kernel)
      | exact OMA_b12_modcheck 107 _ _ _ heq (by decide +kernel)
      | exact OMA_b12_modcheck 109 _ _ _ heq (by decide +kernel)
      | exact OMA_b12_modcheck 113 _ _ _ heq (by decide +kernel)
      | exact OMA_b12_modcheck 127 _ _ _ heq (by decide +kernel)
      | exact OMA_b12_modcheck 131 _ _ _ heq (by decide +kernel)
      | exact OMA_b12_modcheck 137 _ _ _ heq (by decide +kernel)
      | exact OMA_b12_modcheck 139 _ _ _ heq (by decide +kernel)
      | exact OMA_b12_modcheck 149 _ _ _ heq (by decide +kernel)

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro a b t hlo hhi u x y ha hb ht hab h3b hq6 hax hxy hux hcxy h3u h5u h5y h11y hx2 hy30 hy8 hm1 hm2 hm3 hu25 hb25 hb11 hb11a hb11b h2187 h625 hbx hyb heq
  have hlo' : (600 : ℤ) < (a : ℤ) := by exact_mod_cast hlo
  have hhi' : (a : ℤ) ≤ 1200 := by exact_mod_cast hhi
  have hP1 : 120 < x * y := by nlinarith
  have hP2 : x * y ≤ 240 := by nlinarith
  exact OMA_b12_case x y u (OMA_b12_pairs x y hP1 hP2 hx2 hy30 h11y) hx2 heq
