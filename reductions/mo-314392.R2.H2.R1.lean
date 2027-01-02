import OMAReductions.R_mo_314392_R2

-- Reduction mo-314392.R2.H2.R1 of step mo-314392.R2.H2
-- Splits the one-sided prime-weight discrepancy into the single-progression case k = 0 and k >= 1.

open Filter Finset

namespace OMA.R_mo_314392_R2_H2_R1

/-- Single-progression case k = 0 (no auxiliary slopes). -/
def H1 : Prop :=
  ∀ (i : Fin 1) (c m : ℕ), 0 < m →
    ∀ᶠ t : ℕ in atTop,
      let N : ℕ := 2 ^ (t ^ 10)
      let E : ℝ := (N : ℝ) ^ 2 / (t : ℝ) ^ 12
      ∃ f : ℕ → ℝ, (∀ n, f n ∈ Set.Icc 0 1 ∧ (f n ≠ 0 → (c + m * n).Prime)) ∧
        ∀ g : Fin 1 → ℕ → ℝ, (∀ j n, g j n ∈ Set.Icc 0 1) →
          ∑ z ∈ range N ×ˢ range N,
            ((if Nat.Coprime (c + m * (z.1 + i.val * z.2)) (Nat.factorial (2 ^ t))
                then (1 : ℝ) / (t : ℝ) ^ 10 else 0) - f (z.1 + i.val * z.2)) *
              (∏ j ∈ univ.erase i, g j (z.1 + j.val * z.2)) ≤ E

/-- Multi-slope case k >= 1. -/
def H2 : Prop :=
  ∀ (k : ℕ), 1 ≤ k → ∀ (i : Fin (k + 1)) (c m : ℕ), 0 < m →
    ∀ᶠ t : ℕ in atTop,
      let N : ℕ := 2 ^ (t ^ 10)
      let E : ℝ := (N : ℝ) ^ 2 / (t : ℝ) ^ (12 * (k + 1))
      ∃ f : ℕ → ℝ, (∀ n, f n ∈ Set.Icc 0 1 ∧ (f n ≠ 0 → (c + m * n).Prime)) ∧
        ∀ g : Fin (k + 1) → ℕ → ℝ, (∀ j n, g j n ∈ Set.Icc 0 1) →
          ∑ z ∈ range N ×ˢ range N,
            ((if Nat.Coprime (c + m * (z.1 + i.val * z.2)) (Nat.factorial (2 ^ t))
                then (1 : ℝ) / (t : ℝ) ^ 10 else 0) - f (z.1 + i.val * z.2)) *
              (∏ j ∈ univ.erase i, g j (z.1 + j.val * z.2)) ≤ E

theorem main : H1 → H2 → OMA.R_mo_314392_R2.H2 := by
  intro h1 h2 k i c m hm
  by_cases hk : k = 0
  · subst hk
    exact h1 i c m hm
  · exact h2 k (by omega) i c m hm

end OMA.R_mo_314392_R2_H2_R1
