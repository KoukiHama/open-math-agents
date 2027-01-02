import OMAStatements.S_initial_sidon_differences

-- Reduction initial-sidon-differences.R3 of Is the initial run of Sidon differences bounded by O(n^(3/2))?
-- Credit: @adavidzh

namespace OMA.R_initial_sidon_differences_R3
open OMA.S_initial_sidon_differences
open scoped Pointwise

/-- First half. -/
def H1 : Prop :=
  ∃ (C : ℝ), C ≤ 1 ∧ 0 < C ∧
      ∀ n : ℕ, 2 ≤ n → ∀ A : Finset ℤ, A.card = n → IsSidon A →
        (L A : ℝ) ≤ C * (n : ℝ) ^ ((3 : ℝ) / 2)

/-- Second half. -/
def H2 : Prop :=
  ∃ (C : ℝ), ¬ C ≤ 1 ∧ 0 < C ∧
      ∀ n : ℕ, 2 ≤ n → ∀ A : Finset ℤ, A.card = n → IsSidon A →
        (L A : ℝ) ≤ C * (n : ℝ) ^ ((3 : ℝ) / 2)

theorem main : H1 → H2 →
    type_of% @OMA.S_initial_sidon_differences.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨C, _hc, hrest⟩
  exact ⟨C, hrest⟩

end OMA.R_initial_sidon_differences_R3
