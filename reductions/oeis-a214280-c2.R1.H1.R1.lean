import OMAReductions.R_oeis_a214280_c2_R1

/-! Split even bound M into small bounds (M < 10) and large bounds (10 <= M). -/

namespace OMA.R_oeis_a214280_c2_R1_H1_R1

open OMA.S_oeis_a214280_c2

/-- Small even bounds M < 10. -/
def H1 : Prop :=
  ∀ (M : ℕ), M % 2 = 0 → M < 10 → ∃ p : ℕ, p.Prime ∧ ∃ s : Finset ℕ,
    M < s.card ∧ ∀ q ∈ s, Descendant p q

/-- Large even bounds 10 <= M. -/
def H2 : Prop :=
  ∀ (M : ℕ), M % 2 = 0 → 10 ≤ M → ∃ p : ℕ, p.Prime ∧ ∃ s : Finset ℕ,
    M < s.card ∧ ∀ q ∈ s, Descendant p q

theorem main : H1 → H2 → OMA.R_oeis_a214280_c2_R1.H1 := by
  intro h1 h2 M hpar
  by_cases hlt : M < 10
  · exact h1 M hpar hlt
  · exact h2 M hpar (by omega)

end OMA.R_oeis_a214280_c2_R1_H1_R1
