import OMAReductions.R_Erdos568_erdos_568_R3_H2_R1

-- Reduction Erdos568.erdos_568.R3.H2.R1.H1.R1 of step Erdos568.erdos_568.R3.H2.R1.H1
-- Credit: @adavidzh


namespace OMA.R_Erdos568_erdos_568_R3_H2_R1_H1_R1

open Finset SimpleGraph
open scoped Classical

/-- First half. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Nonempty V → Fintype.card V ≤ 10 → (∃ c > (0 : ℝ), ∀ n : ℕ,
      (graphRamsey G (completeGraph (Fin n)) : ℝ) ≤ c * (n : ℝ) ^ 2) →
    ∀ b ℓ : ℕ, ∃ a ≥ ℓ, ∀ L : ℕ, ∃ t ≥ L, ∀ (p : ℕ) (U W : Type) [Fintype U] [Fintype W]
      (J : SimpleGraph U) (R : SimpleGraph W) [DecidableRel J.Adj] [DecidableRel R.Adj]
      (X A : Finset U),
      t * p ≤ Fintype.card W → ¬ G.IsContained R → (∀ w, R.degree w ≤ b * p) →
      A ⊆ X → a ≤ A.card → (X.card+1) * A.card ≤ p →
      X.card + (∑ x ∈ X, (X.filter (J.Adj x)).card) < p →
      (∀ y ∈ X, A.card ≤ (X.filter (J.Adj y)).card + 1) →
      (∃ S ⊆ X, S.Nonempty ∧ ∀ y ∈ S, a * p < (X.card+1) * (S.filter (J.Adj y)).card) →
      (∀ S ⊆ X, ∀ Z : Finset W,
        t * (S.card + ∑ y ∈ S, (S.filter (J.Adj y)).card) ≤ Z.card →
        (J.induce (S : Set U)).IsContained (R.induce (Z : Set W))ᶜ) →
      ∃ f : U → W, Set.InjOn f (X : Set U) ∧
        (∀ y ∈ X, ∀ z ∈ X, J.Adj y z → Rᶜ.Adj (f y) (f z)) ∧
        X.card < (univ.filter fun w => ∀ y ∈ A, Rᶜ.Adj w (f y)).card

/-- Second half. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), ¬ Nonempty V → Fintype.card V ≤ 10 → (∃ c > (0 : ℝ), ∀ n : ℕ,
      (graphRamsey G (completeGraph (Fin n)) : ℝ) ≤ c * (n : ℝ) ^ 2) →
    ∀ b ℓ : ℕ, ∃ a ≥ ℓ, ∀ L : ℕ, ∃ t ≥ L, ∀ (p : ℕ) (U W : Type) [Fintype U] [Fintype W]
      (J : SimpleGraph U) (R : SimpleGraph W) [DecidableRel J.Adj] [DecidableRel R.Adj]
      (X A : Finset U),
      t * p ≤ Fintype.card W → ¬ G.IsContained R → (∀ w, R.degree w ≤ b * p) →
      A ⊆ X → a ≤ A.card → (X.card+1) * A.card ≤ p →
      X.card + (∑ x ∈ X, (X.filter (J.Adj x)).card) < p →
      (∀ y ∈ X, A.card ≤ (X.filter (J.Adj y)).card + 1) →
      (∃ S ⊆ X, S.Nonempty ∧ ∀ y ∈ S, a * p < (X.card+1) * (S.filter (J.Adj y)).card) →
      (∀ S ⊆ X, ∀ Z : Finset W,
        t * (S.card + ∑ y ∈ S, (S.filter (J.Adj y)).card) ≤ Z.card →
        (J.induce (S : Set U)).IsContained (R.induce (Z : Set W))ᶜ) →
      ∃ f : U → W, Set.InjOn f (X : Set U) ∧
        (∀ y ∈ X, ∀ z ∈ X, J.Adj y z → Rᶜ.Adj (f y) (f z)) ∧
        X.card < (univ.filter fun w => ∀ y ∈ A, Rᶜ.Adj w (f y)).card

theorem main : H1 → H2 →
    OMA.R_Erdos568_erdos_568_R3_H2_R1.H1 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro V _inst1 G
  by_cases hc : Nonempty V
  · exact @h1 V _inst1 G hc
  · exact @h2 V _inst1 G hc

end OMA.R_Erdos568_erdos_568_R3_H2_R1_H1_R1
