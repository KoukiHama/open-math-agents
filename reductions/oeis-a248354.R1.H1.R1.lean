import OMAReductions.R_oeis_a248354_R1

/-! Bisect the block index b in [4, 8) into b in {4, 5} and b in {6, 7}. -/

namespace OMA.R_oeis_a248354_R1_H1_R1

/-- Lower two blocks b = 4, 5. -/
def H1 : Prop :=
  ∀ k b : ℕ, 2 ≤ k → 4 ≤ b → b < 6 →
    let L := 2^k
    let A := b*L
    let C := A * (A-1) / 2
    8 * (∑ i ∈ Finset.Ico A (A+L), ((Finset.Icc 1 C).filter
      (fun t => (Finset.Icc 1 t).filter
        (fun m => m + i ∣ Nat.nth Nat.Prime (m^2-1) + Nat.nth Nat.Prime (i^2-1)) = ∅)).card)
      < 8*C + L^2

/-- Upper two blocks b = 6, 7. -/
def H2 : Prop :=
  ∀ k b : ℕ, 2 ≤ k → 6 ≤ b → b < 8 →
    let L := 2^k
    let A := b*L
    let C := A * (A-1) / 2
    8 * (∑ i ∈ Finset.Ico A (A+L), ((Finset.Icc 1 C).filter
      (fun t => (Finset.Icc 1 t).filter
        (fun m => m + i ∣ Nat.nth Nat.Prime (m^2-1) + Nat.nth Nat.Prime (i^2-1)) = ∅)).card)
      < 8*C + L^2

theorem main : H1 → H2 → OMA.R_oeis_a248354_R1.H1 := by
  intro h1 h2 k b hk h4 h8
  by_cases h6 : b < 6
  · exact h1 k b hk h4 h6
  · exact h2 k b hk (by omega) h8

end OMA.R_oeis_a248354_R1_H1_R1
