import OMAReductions.R_oeis_a280520_c2_R1

/-! Split even n > 3 into small cases (n < 10) and general n >= 10. -/

namespace OMA.R_oeis_a280520_c2_R1_H1_R1

open OMA.S_oeis_a280520_c2

/-- Small even cases 3 < n < 10. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 3 < n → n < 10 → ⌊harmonic (n + 1)⌋ = ⌊harmonic n⌋ + 1 →
      ∀ S : Finset ℕ, 0 ∉ S → S.card = n →
        ∑ x ∈ S, (1 : ℚ) / (x : ℚ) = (⌊harmonic n⌋ : ℚ) → 1 ∈ S

/-- General even regime 10 <= n. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 10 ≤ n → ⌊harmonic (n + 1)⌋ = ⌊harmonic n⌋ + 1 →
      ∀ S : Finset ℕ, 0 ∉ S → S.card = n →
        ∑ x ∈ S, (1 : ℚ) / (x : ℚ) = (⌊harmonic n⌋ : ℚ) → 1 ∈ S

theorem main : H1 → H2 → OMA.R_oeis_a280520_c2_R1.H1 := by
  intro h1 h2 n hpar h3 hfl S h0 hc hsum
  by_cases hlt : n < 10
  · exact h1 n hpar h3 hlt hfl S h0 hc hsum
  · exact h2 n hpar (by omega) hfl S h0 hc hsum

end OMA.R_oeis_a280520_c2_R1_H1_R1
