import OMAReductions.R_Erdos890_erdos_890_parts_b_R2

/-! Separate the base lifting step k = 1 -> 2 from the general inductive step k >= 2. -/

namespace OMA.R_Erdos890_erdos_890_parts_b_R2_H2_R1

open Filter Finset Real
open scoped Nat.Prime ArithmeticFunction.omega

/-- Base lifting step from block length 1 to block length 2. -/
def H1 : Prop :=
  (limsup (fun n ↦ (∑ i ∈ range 1, (ω (n + i) : EReal)) *
    (log (log n) / log n)) atTop = 1) →
  limsup (fun n ↦ (∑ i ∈ range 2, (ω (n + i) : EReal)) *
    (log (log n) / log n)) atTop = 1

/-- General lifting step for block length k >= 2. -/
def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    (limsup (fun n ↦ (∑ i ∈ range k, (ω (n + i) : EReal)) *
      (log (log n) / log n)) atTop = 1) →
    limsup (fun n ↦ (∑ i ∈ range (k + 1), (ω (n + i) : EReal)) *
      (log (log n) / log n)) atTop = 1

theorem main : H1 → H2 → OMA.R_Erdos890_erdos_890_parts_b_R2.H2 := by
  intro h1 h2 k hk hlim
  by_cases hk1 : k = 1
  · subst hk1
    exact h1 hlim
  · exact h2 k (by omega) hlim

end OMA.R_Erdos890_erdos_890_parts_b_R2_H2_R1
