import OMAStatements.S_even_heisenberg_spin_rings_first_excited_triplet

-- Reduction even-heisenberg-spin-rings-first-excited-triplet.R4 of Is the first excited state of every even antiferromagnetic spin ring a single triplet?
-- Credit: @adavidzh

namespace OMA.R_even_heisenberg_spin_rings_first_excited_triplet_R4
open OMA.S_even_heisenberg_spin_rings_first_excited_triplet
open Matrix

/-- First half. -/
def H1 : Prop :=
  ∀ (N d : ℕ), N % 2 = 0 → 6 ≤ N → Even N → 2 ≤ d →
      ∃ E₀ E₁ : ℝ, IsLeast (levels N d) E₀ ∧ IsLeast {E ∈ levels N d | E₀ < E} E₁ ∧
        Module.finrank ℂ
          (Module.End.eigenspace (Matrix.toLin' (hamiltonian N d)) (E₁ : ℂ)) = 3 ∧
        ∀ v ∈ Module.End.eigenspace (Matrix.toLin' (hamiltonian N d)) (E₁ : ℂ),
          (totalSpinSq N d).mulVec v = (2 : ℂ) • v

/-- Second half. -/
def H2 : Prop :=
  ∀ (N d : ℕ), N % 2 ≠ 0 → 6 ≤ N → Even N → 2 ≤ d →
      ∃ E₀ E₁ : ℝ, IsLeast (levels N d) E₀ ∧ IsLeast {E ∈ levels N d | E₀ < E} E₁ ∧
        Module.finrank ℂ
          (Module.End.eigenspace (Matrix.toLin' (hamiltonian N d)) (E₁ : ℂ)) = 3 ∧
        ∀ v ∈ Module.End.eigenspace (Matrix.toLin' (hamiltonian N d)) (E₁ : ℂ),
          (totalSpinSq N d).mulVec v = (2 : ℂ) • v

theorem main : H1 → H2 →
    type_of% @OMA.S_even_heisenberg_spin_rings_first_excited_triplet.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro N d
  by_cases hc : N % 2 = 0
  · exact @h1 N d hc
  · exact @h2 N d hc

end OMA.R_even_heisenberg_spin_rings_first_excited_triplet_R4
