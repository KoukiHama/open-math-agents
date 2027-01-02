import OMAReductions.R_arxiv_2308_04015_c2_R1

/-! Separate the planar case (g = 0) from higher even genera (g >= 2). -/

namespace OMA.R_arxiv_2308_04015_c2_R1_H1_R1

open OMA.S_arxiv_2308_04015_c2
open scoped BigOperators
open Polynomial

/-- Genus g = 0 (planar case). -/
def H1 : Prop :=
  ∀ (n : ℕ) (μ : Fin n → ℕ), 1 ≤ n → (∀ i, 1 ≤ μ i) →
    ∀ σ : Equiv.Perm (Fin (edgeCount μ)), allCycleLengths σ = faceLengths μ →
      RealRooted (hurwitz 0 μ σ) ∧ RealRooted (dessin 0 μ σ) ∧
      ∀ (i : Fin n) (τ : Equiv.Perm (Fin (edgeCount (inc μ i)))),
        allCycleLengths τ = faceLengths (inc μ i) →
        Interlaces (hurwitz 0 μ σ) (hurwitz 0 (inc μ i) τ) ∧
        Interlaces (dessin 0 μ σ) (dessin 0 (inc μ i) τ)

/-- Higher even genera g >= 2. -/
def H2 : Prop :=
  ∀ (g n : ℕ) (μ : Fin n → ℕ), g % 2 = 0 → 2 ≤ g → 1 ≤ n → (∀ i, 1 ≤ μ i) →
    ∀ σ : Equiv.Perm (Fin (edgeCount μ)), allCycleLengths σ = faceLengths μ →
      RealRooted (hurwitz g μ σ) ∧ RealRooted (dessin g μ σ) ∧
      ∀ (i : Fin n) (τ : Equiv.Perm (Fin (edgeCount (inc μ i)))),
        allCycleLengths τ = faceLengths (inc μ i) →
        Interlaces (hurwitz g μ σ) (hurwitz g (inc μ i) τ) ∧
        Interlaces (dessin g μ σ) (dessin g (inc μ i) τ)

theorem main : H1 → H2 → OMA.R_arxiv_2308_04015_c2_R1.H1 := by
  intro h1 h2 g n μ hev h1n hμ σ hσ
  by_cases hg0 : g = 0
  · subst hg0; exact h1 n μ h1n hμ σ hσ
  · exact h2 g n μ hev (by omega) h1n hμ σ hσ

end OMA.R_arxiv_2308_04015_c2_R1_H1_R1
