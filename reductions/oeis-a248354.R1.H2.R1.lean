import OMAReductions.R_oeis_a248354_R1

/-! Separate the base block scale k = 2 (L = 4) from larger scales k >= 3. -/

namespace OMA.R_oeis_a248354_R1_H2_R1

/-- Base scale k = 2 (L = 4). -/
def H1 : Prop :=
  ∀ b : ℕ, 4 ≤ b → b < 8 →
    let L := 2^2
    let A := b*L
    8 * (∑ i ∈ Finset.Ico A (A+L), ((Finset.Icc 1 L).filter
      (fun m => m + i ∣ Nat.nth Nat.Prime (m^2-1) + Nat.nth Nat.Prime (i^2-1))).card)
      + 8 ≤ 7*L

/-- Larger scales k >= 3. -/
def H2 : Prop :=
  ∀ k b : ℕ, 3 ≤ k → 4 ≤ b → b < 8 →
    let L := 2^k
    let A := b*L
    8 * (∑ i ∈ Finset.Ico A (A+L), ((Finset.Icc 1 L).filter
      (fun m => m + i ∣ Nat.nth Nat.Prime (m^2-1) + Nat.nth Nat.Prime (i^2-1))).card)
      + 8 ≤ 7*L

theorem main : H1 → H2 → OMA.R_oeis_a248354_R1.H2 := by
  intro h1 h2 k b hk h4 h8
  by_cases hk2 : k = 2
  · subst hk2; exact h1 b h4 h8
  · exact h2 k b (by omega) h4 h8

end OMA.R_oeis_a248354_R1_H2_R1
