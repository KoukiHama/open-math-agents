import OMAReductions.R_GapConjecture_gap_conjecture_R2_H2_R1

-- Reduction GapConjecture.gap_conjecture.R2.H2.R1.H4.R1 of step GapConjecture.gap_conjecture.R2.H2.R1.H4
-- Credit: @adavidzh

open Filter GromovPolynomialGrowth Subgroup

namespace OMA.R_GapConjecture_gap_conjecture_R2_H2_R1_H4_R1

open OMA.R_GapConjecture_gap_conjecture_R2_H2_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] (S T : Set G), Nonempty G → S.Finite → closure S = ⊤ →
    T.Finite → closure T = ⊤ →
    (∀ N : Subgroup G, ∀ [N.Normal], N ≠ ⊥ →
      N.IsFinitelyNormallyGenerated ∧ HasPolynomialGrowth (G ⧸ N) ∧
      ∀ A d : ℕ, ∃ n, A*(n+1)^d < (CayleyBall T n ∩ (N : Set G)).ncard) →
    ∀ (M : Subgroup G) [M.Normal], M ≠ ⊥ →
    (∀ N : Subgroup G, ∀ [N.Normal], N ≠ ⊥ → M ≤ N) →
    (∀ (F : Type) [Group F] [Finite F] (f : G →* F), M ≤ f.ker) →
    ∃ D : ℕ, 0 < D ∧ ∀ᶠ m : ℕ in atTop,
      3^m ≤ (CayleyBall S (D*m^2) ∩ (M : Set G)).ncard

/-- Second half. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] (S T : Set G), ¬ Nonempty G → S.Finite → closure S = ⊤ →
    T.Finite → closure T = ⊤ →
    (∀ N : Subgroup G, ∀ [N.Normal], N ≠ ⊥ →
      N.IsFinitelyNormallyGenerated ∧ HasPolynomialGrowth (G ⧸ N) ∧
      ∀ A d : ℕ, ∃ n, A*(n+1)^d < (CayleyBall T n ∩ (N : Set G)).ncard) →
    ∀ (M : Subgroup G) [M.Normal], M ≠ ⊥ →
    (∀ N : Subgroup G, ∀ [N.Normal], N ≠ ⊥ → M ≤ N) →
    (∀ (F : Type) [Group F] [Finite F] (f : G →* F), M ≤ f.ker) →
    ∃ D : ℕ, 0 < D ∧ ∀ᶠ m : ℕ in atTop,
      3^m ≤ (CayleyBall S (D*m^2) ∩ (M : Set G)).ncard

theorem main : H1 → H2 →
    OMA.R_GapConjecture_gap_conjecture_R2_H2_R1.H4 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro G _inst1 S T
  by_cases hc : Nonempty G
  · exact @h1 G _inst1 S T hc
  · exact @h2 G _inst1 S T hc

end OMA.R_GapConjecture_gap_conjecture_R2_H2_R1_H4_R1
