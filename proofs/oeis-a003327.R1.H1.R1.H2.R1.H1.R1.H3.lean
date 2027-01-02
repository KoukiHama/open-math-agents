import OMAReductions.R_oeis_a003327_R1_H1_R1_H2_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a003327_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro s t w d hst hwd ha hb hc hd
  have hst2 : 2 ∣ s - t := by
    obtain ⟨c, hc⟩ := hst
    refine ⟨c - t, ?_⟩
    linear_combination hc
  have hwd2 : 2 ∣ w - d := by
    obtain ⟨c, hc⟩ := hwd
    refine ⟨c - d, ?_⟩
    linear_combination hc
  obtain ⟨m, hm⟩ := hst
  obtain ⟨k, hk⟩ := hst2
  obtain ⟨u, hu⟩ := hwd
  obtain ⟨v, hv⟩ := hwd2
  have hm0 : 0 < m := by
    have hpos : 0 < s + t := by omega
    omega
  have hk0 : 0 < k := by
    have hpos : 0 < s - t := by omega
    omega
  have hu0 : 0 ≤ u := by omega
  have hv0 : 0 ≤ v := by omega
  have hum : u < m := by omega
  have hvk : v < k := by omega
  have hs : s = m + k := by omega
  have ht : t = m - k := by omega
  have hw : w = u + v := by omega
  have hdi : d = u - v := by omega
  refine ⟨m.toNat, k.toNat, u.toNat, v.toNat, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : (u.toNat : ℤ) < (m.toNat : ℤ) := by
      rw [Int.toNat_of_nonneg hu0, Int.toNat_of_nonneg (le_of_lt hm0)]
      exact hum
    exact_mod_cast this
  · have : (v.toNat : ℤ) < (k.toNat : ℤ) := by
      rw [Int.toNat_of_nonneg hv0, Int.toNat_of_nonneg (le_of_lt hk0)]
      exact hvk
    exact_mod_cast this
  · rw [Int.toNat_of_nonneg (le_of_lt hm0), Int.toNat_of_nonneg (le_of_lt hk0)]
    exact hs
  · rw [Int.toNat_of_nonneg (le_of_lt hm0), Int.toNat_of_nonneg (le_of_lt hk0)]
    exact ht
  · rw [Int.toNat_of_nonneg hu0, Int.toNat_of_nonneg hv0]
    exact hw
  · rw [Int.toNat_of_nonneg hu0, Int.toNat_of_nonneg hv0]
    exact hdi
