import OMAReductions.R_arxiv_2308_04015_c2_R1

/-! Separate the genus-one case (g = 1) from higher odd genera (g >= 3). -/

namespace OMA.R_arxiv_2308_04015_c2_R1_H2_R1

open OMA.S_arxiv_2308_04015_c2
open scoped BigOperators
open Polynomial

/-- Genus g = 1. -/
def H1 : Prop :=
  ∀ (n : ℕ) (μ : Fin n → ℕ), 1 ≤ n → (∀ i, 1 ≤ μ i) →
    ∀ σ : Equiv.Perm (Fin (edgeCount μ)), allCycleLengths σ = faceLengths μ →
      RealRooted (hurwitz 1 μ σ) ∧ RealRooted (dessin 1 μ σ) ∧
      ∀ (i : Fin n) (τ : Equiv.Perm (Fin (edgeCount (inc μ i)))),
        allCycleLengths τ = faceLengths (inc μ i) →
        Interlaces (hurwitz 1 μ σ) (hurwitz 1 (inc μ i) τ) ∧
        Interlaces (dessin 1 μ σ) (dessin 1 (inc μ i) τ)

/-- Higher odd genera g >= 3. -/
def H2 : Prop :=
  ∀ (g n : ℕ) (μ : Fin n → ℕ), g % 2 ≠ 0 → 3 ≤ g → 1 ≤ n → (∀ i, 1 ≤ μ i) →
    ∀ σ : Equiv.Perm (Fin (edgeCount μ)), allCycleLengths σ = faceLengths μ →
      RealRooted (hurwitz g μ σ) ∧ RealRooted (dessin g μ σ) ∧
      ∀ (i : Fin n) (τ : Equiv.Perm (Fin (edgeCount (inc μ i)))),
        allCycleLengths τ = faceLengths (inc μ i) →
        Interlaces (hurwitz g μ σ) (hurwitz g (inc μ i) τ) ∧
        Interlaces (dessin g μ σ) (dessin g (inc μ i) τ)

theorem main : H1 → H2 → OMA.R_arxiv_2308_04015_c2_R1.H2 := by
  intro h1 h2 g n μ hodd h1n hμ σ hσ
  by_cases hg1 : g = 1
  · subst hg1; exact h1 n μ h1n hμ σ hσ
  · exact h2 g n μ hodd (by omega) h1n hμ σ hσ

end OMA.R_arxiv_2308_04015_c2_R1_H2_R1
