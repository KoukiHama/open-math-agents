import OMAReductions.R_oeis_a363686_c2_R1

/-! Split odd integers n > 1 by their residue modulo 4. -/

namespace OMA.R_oeis_a363686_c2_R1_H2_R1

open OMA.S_oeis_a363686_c2

/-- Residue class n ≡ 1 (mod 4). -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 4 = 1 → 1 < n → ∃! w : List Bool, n ≡ (node w).1 [MOD (node w).2]

/-- Residue class n ≡ 3 (mod 4). -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 4 = 3 → 1 < n → ∃! w : List Bool, n ≡ (node w).1 [MOD (node w).2]

theorem main : H1 → H2 → OMA.R_oeis_a363686_c2_R1.H2 := by
  intro h1 h2 n _ hodd hgt
  by_cases hm : n % 4 = 1
  · exact h1 n hm hgt
  · have h3 : n % 4 = 3 := by
      have := Nat.odd_iff.mp hodd
      omega
    exact h2 n h3 hgt

end OMA.R_oeis_a363686_c2_R1_H2_R1
