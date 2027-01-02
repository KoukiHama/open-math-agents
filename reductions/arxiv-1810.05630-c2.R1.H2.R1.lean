import OMAReductions.R_arxiv_1810_05630_c2_R1

/-! Separate the 1D circle case (d = 1) from higher odd dimensions (d >= 3). -/

namespace OMA.R_arxiv_1810_05630_c2_R1_H2_R1

open OMA.S_arxiv_1810_05630_c2
open MeasureTheory

/-- One-dimensional case d = 1. -/
def H1 : Prop :=
  ∀ᵐ a : Upper 1 → ℝ ∂volume, InRegion a → (symMatrix a).PosDef →
    ∀ p ε : ℝ, 2 ≤ p → 0 < ε →
      ∃ K : ℝ, 0 < K ∧
        ∀ N T : ℝ, 1 ≤ N → 1 ≤ T →
          ∀ f : (Fin 1 → ℤ) →₀ ℂ,
            (∀ k ∈ f.support, ∑ i, (k i : ℝ) ^ 2 ≤ N ^ 2) →
            (∫ t in Set.Icc 0 T, ∫ x in Set.Icc (0 : Fin 1 → ℝ) 1,
                ‖evolution a f t x‖ ^ p) ^ (1 / p) ≤
              K * N ^ ε *
                (N ^ (((1 : ℕ) : ℝ) / 2 - (((1 : ℕ) : ℝ) + 2) / p) +
                  T ^ (1 / p) * ∑ n ∈ Finset.range 2,
                    N ^ ((n : ℝ) / 2 - ((n : ℝ) ^ 2 + 2 * n) / p)) *
                Real.sqrt (∑ k ∈ f.support, ‖f k‖ ^ 2)

/-- Higher odd dimensions d >= 3. -/
def H2 : Prop :=
  ∀ (d : ℕ), d % 2 ≠ 0 → 3 ≤ d →
    ∀ᵐ a : Upper d → ℝ ∂volume, InRegion a → (symMatrix a).PosDef →
      ∀ p ε : ℝ, 2 ≤ p → 0 < ε →
        ∃ K : ℝ, 0 < K ∧
          ∀ N T : ℝ, 1 ≤ N → 1 ≤ T →
            ∀ f : (Fin d → ℤ) →₀ ℂ,
              (∀ k ∈ f.support, ∑ i, (k i : ℝ) ^ 2 ≤ N ^ 2) →
              (∫ t in Set.Icc 0 T, ∫ x in Set.Icc (0 : Fin d → ℝ) 1,
                  ‖evolution a f t x‖ ^ p) ^ (1 / p) ≤
                K * N ^ ε *
                  (N ^ ((d : ℝ) / 2 - ((d : ℝ) + 2) / p) +
                    T ^ (1 / p) * ∑ n ∈ Finset.range (d + 1),
                      N ^ ((n : ℝ) / 2 - ((n : ℝ) ^ 2 + 2 * n) / p)) *
                  Real.sqrt (∑ k ∈ f.support, ‖f k‖ ^ 2)

theorem main : H1 → H2 → OMA.R_arxiv_1810_05630_c2_R1.H2 := by
  intro h1 h2 d hodd hpos
  by_cases hd1 : d = 1
  · subst hd1; exact h1
  · exact h2 d hodd (by omega)

end OMA.R_arxiv_1810_05630_c2_R1_H2_R1
