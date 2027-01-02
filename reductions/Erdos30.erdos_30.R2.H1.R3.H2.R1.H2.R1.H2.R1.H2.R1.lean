import OMAReductions.R_Erdos30_erdos_30_R2_H1_R3_H2_R1_H2_R1_H2_R1

/-! Split sufficiently large n by parity into even and odd decomposition cases. -/

namespace OMA.R_Erdos30_erdos_30_R2_H1_R3_H2_R1_H2_R1_H2_R1_H2_R1

open Filter Erdos30
open OMA.R_Erdos30_erdos_30_R2_H1_R3

/-- Even n case. -/
def H1 : Prop :=
  ∀ (δ : ℝ), 0 < δ → ∃ K : ℕ, ∀ n ≥ K, Even n →
  ∃ p r : ℕ, n = p+r ∧ p.Prime ∧ n ≤ 3*p ∧ 3*p ≤ 2*n ∧
    (h (p^2) : ℝ) + h (r^2) ≤ h (n^2) + (n : ℝ)^δ

/-- Odd n case. -/
def H2 : Prop :=
  ∀ (δ : ℝ), 0 < δ → ∃ K : ℕ, ∀ n ≥ K, Odd n →
  ∃ p r : ℕ, n = p+r ∧ p.Prime ∧ n ≤ 3*p ∧ 3*p ≤ 2*n ∧
    (h (p^2) : ℝ) + h (r^2) ≤ h (n^2) + (n : ℝ)^δ

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R2_H1_R3_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 δ _ _ _ hδ
  obtain ⟨K1, hK1⟩ := h1 δ hδ
  obtain ⟨K2, hK2⟩ := h2 δ hδ
  refine ⟨max K1 K2, fun n hn => ?_⟩
  rcases Nat.even_or_odd n with he | ho
  · exact hK1 n (le_trans (le_max_left K1 K2) hn) he
  · exact hK2 n (le_trans (le_max_right K1 K2) hn) ho

end OMA.R_Erdos30_erdos_30_R2_H1_R3_H2_R1_H2_R1_H2_R1_H2_R1
