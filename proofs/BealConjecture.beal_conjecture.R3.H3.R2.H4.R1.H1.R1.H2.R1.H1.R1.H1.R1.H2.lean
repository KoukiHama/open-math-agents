import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R2_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro u v s t hu1 hu2 hv hvu huv h7 h7s h7t hS hs3 ht337 ht14 ht2 hus hvs hst hq hts hcheb hgauss h2s h3s hQ
  have hs : s = 3 := by
    rcases Nat.lt_or_ge s 4 with h | h
    · omega
    · have h45 := Nat.pow_le_pow_left h 5
      rw [← hS] at h45
      norm_num at h45
      omega
  subst hs
  have h42 : t % 42 = 1 := h3s (by norm_num)
  clear hgauss hus hvs huv hcheb hts hq hst h2s h3s h7 h7s h7t ht14 ht2
  norm_num at hS
  obtain rfl : v = 243 - u := by omega
  have hsum : u + (243 - u) = 243 := by omega
  rw [hsum] at hQ
  have hu3 : 122 ≤ u := by omega
  clear hS hsum hv hu1
  have ht : t < 401 := by
    by_contra h
    have h5 : 401 ^ 5 ≤ t ^ 5 := Nat.pow_le_pow_left (by omega) 5
    rw [← hQ] at h5
    clear hQ
    interval_cases u <;> first | (norm_num at h5) | exact absurd h5 (by decide)
  have hcases : t = 337 ∨ t = 379 := by omega
  rcases hcases with rfl | rfl
  · interval_cases u <;> first | (norm_num at hQ) | exact absurd hQ (by decide)
  · interval_cases u <;> first | (norm_num at hQ) | exact absurd hQ (by decide)
