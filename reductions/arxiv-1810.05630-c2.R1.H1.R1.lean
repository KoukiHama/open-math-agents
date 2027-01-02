import OMAReductions.R_arxiv_1810_05630_c2_R1

/-! Separate the 2D torus case (d = 2) from higher even dimensions (d >= 4). -/

namespace OMA.R_arxiv_1810_05630_c2_R1_H1_R1

open OMA.S_arxiv_1810_05630_c2
open MeasureTheory

/-- Two-dimensional tori d = 2. -/
def H1 : Prop :=
  ∀ᵐ a : Upper 2 → ℝ ∂volume, InRegion a → (symMatrix a).PosDef →
    ∀ p ε : ℝ, 2 ≤ p → 0 < ε →
      ∃ K : ℝ, 0 < K ∧
        ∀ N T : ℝ, 1 ≤ N → 1 ≤ T →
          ∀ f : (Fin 2 → ℤ) →₀ ℂ,
            (∀ k ∈ f.support, ∑ i, (k i : ℝ) ^ 2 ≤ N ^ 2) →
            (∫ t in Set.Icc 0 T, ∫ x in Set.Icc (0 : Fin 2 → ℝ) 1,
                ‖evolution a f t x‖ ^ p) ^ (1 / p) ≤
              K * N ^ ε *
                (N ^ (((2 : ℕ) : ℝ) / 2 - (((2 : ℕ) : ℝ) + 2) / p) +
                  T ^ (1 / p) * ∑ n ∈ Finset.range 3,
                    N ^ ((n : ℝ) / 2 - ((n : ℝ) ^ 2 + 2 * n) / p)) *
                Real.sqrt (∑ k ∈ f.support, ‖f k‖ ^ 2)

/-- Higher even dimensions d >= 4. -/
def H2 : Prop :=
  ∀ (d : ℕ), d % 2 = 0 → 4 ≤ d →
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

theorem main : H1 → H2 → OMA.R_arxiv_1810_05630_c2_R1.H1 := by
  intro h1 h2 d hev hpos
  by_cases hd2 : d = 2
  · subst hd2; exact h1
  · exact h2 d hev (by omega)

end OMA.R_arxiv_1810_05630_c2_R1_H1_R1
