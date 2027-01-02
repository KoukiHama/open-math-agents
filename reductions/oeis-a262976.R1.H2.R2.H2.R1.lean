import OMAReductions.R_oeis_a262976_R1_H2_R2
import Mathlib

/-! Split n > 3000 into the bounded range (3000, 4000) and the asymptotic range n >= 4000. -/

namespace OMA.R_oeis_a262976_R1_H2_R2_H2_R1

/-- Bounded range 3000 < n < 4000. -/
def H1 : Prop :=
  ∀ n : ℕ, 3000 < n → n < 4000 →
    let R := fun k : ℕ => Real.sqrt (↑(Nat.nth Nat.Prime k - 1) : ℝ)
    let L := (n.log2 : ℝ)
    let S := ((Finset.range n) ×ˢ (Finset.range n)).filter
      (fun t => 2^t.1 + t.2^2 < n)
    (∑ t ∈ S, let k := n - (2^t.1 + t.2^2) - 1
              Int.fract (R (k+1)) - Int.fract (R k)) ≤
      (3/5 : ℝ) * L * Real.sqrt L

/-- Asymptotic range 4000 <= n. -/
def H2 : Prop :=
  ∀ n : ℕ, 4000 ≤ n →
    let R := fun k : ℕ => Real.sqrt (↑(Nat.nth Nat.Prime k - 1) : ℝ)
    let L := (n.log2 : ℝ)
    let S := ((Finset.range n) ×ˢ (Finset.range n)).filter
      (fun t => 2^t.1 + t.2^2 < n)
    (∑ t ∈ S, let k := n - (2^t.1 + t.2^2) - 1
              Int.fract (R (k+1)) - Int.fract (R k)) ≤
      (3/5 : ℝ) * L * Real.sqrt L

theorem main : H1 → H2 → OMA.R_oeis_a262976_R1_H2_R2.H2 := by
  intro h1 h2 n hn
  by_cases hlt : n < 4000
  · exact h1 n hn hlt
  · exact h2 n (by omega)

end OMA.R_oeis_a262976_R1_H2_R2_H2_R1
