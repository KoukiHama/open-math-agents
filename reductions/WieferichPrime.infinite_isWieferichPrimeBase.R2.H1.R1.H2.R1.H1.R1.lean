import OMAReductions.R_WieferichPrime_infinite_isWieferichPrimeBase_R2_H1_R1_H2_R1

/-! Separate the base case N = 0 from positive even bounds N >= 2. -/

namespace OMA.R_WieferichPrime_infinite_isWieferichPrimeBase_R2_H1_R1_H2_R1_H1_R1

open Filter Topology
open OMA.R_WieferichPrime_infinite_isWieferichPrimeBase_R2_H1_R1

/-- Base case N = 0. -/
def H1 : Prop :=
  ∀ (ε δ : ℝ), 0 < ε → 0 < δ →
    ∃ s : ℝ, 1 < s ∧ s ≤ 1 + δ ∧
      ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 0 < p) →
        ∃ T : Finset ℕ, S ⊆ T ∧ (∀ p ∈ T, p.Prime ∧ 0 < p) ∧
          ∀ c : ℝ, Tendsto (fun t : ℝ => (t-1) *
            ∑' q : ℕ, if q.Prime ∧ (∀ p ∈ T, ¬ IsWieferichPrimeBase q p)
              then Real.log q / (q : ℝ)^t else 0)
            (𝓝[>] 1) (𝓝 c) →
            (∑' q : ℕ, if q.Prime ∧ (∀ p ∈ T, ¬ IsWieferichPrimeBase q p)
              then Real.log q / (q : ℝ)^s else 0) ≤ ε + c/(s-1)

/-- Positive even bounds N >= 2. -/
def H2 : Prop :=
  ∀ (N : ℕ) (ε δ : ℝ), N % 2 = 0 → 2 ≤ N → 0 < ε → 0 < δ →
    ∃ s : ℝ, 1 < s ∧ s ≤ 1 + δ ∧
      ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ N < p) →
        ∃ T : Finset ℕ, S ⊆ T ∧ (∀ p ∈ T, p.Prime ∧ N < p) ∧
          ∀ c : ℝ, Tendsto (fun t : ℝ => (t-1) *
            ∑' q : ℕ, if q.Prime ∧ (∀ p ∈ T, ¬ IsWieferichPrimeBase q p)
              then Real.log q / (q : ℝ)^t else 0)
            (𝓝[>] 1) (𝓝 c) →
            (∑' q : ℕ, if q.Prime ∧ (∀ p ∈ T, ¬ IsWieferichPrimeBase q p)
              then Real.log q / (q : ℝ)^s else 0) ≤ ε + c/(s-1)

theorem main : H1 → H2 → OMA.R_WieferichPrime_infinite_isWieferichPrimeBase_R2_H1_R1_H2_R1.H1 := by
  intro h1 h2 N ε δ hev hε hδ
  by_cases h0 : N = 0
  · subst h0; exact h1 ε δ hε hδ
  · exact h2 N ε δ hev (by omega) hε hδ

end OMA.R_WieferichPrime_infinite_isWieferichPrimeBase_R2_H1_R1_H2_R1_H1_R1
