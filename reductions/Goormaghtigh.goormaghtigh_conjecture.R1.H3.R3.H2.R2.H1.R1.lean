import OMAReductions.R_Goormaghtigh_goormaghtigh_conjecture_R1_H3_R3_H2_R2

-- Reduction Goormaghtigh.goormaghtigh_conjecture.R1.H3.R3.H2.R2.H1.R1
-- Splits the coprime even-exponent Goormaghtigh case into the three parity combinations (even,even), (even,odd), (odd,even).

namespace OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1_H3_R3_H2_R2_H1_R1

open Goormaghtigh

/-- Both exponents m and n are even. -/
def H1 : Prop :=
  ∀ x y m n : ℕ, 2 ≤ y → y < x → 4 ≤ m → m < n → Even m → Even n →
    ¬ (y = 2 ∧ n = 5) → ¬ (y = 2 ∧ n = 13) → Nat.Coprime x y →
    repunit x m = repunit y n → repunit x m = 31 ∨ repunit x m = 8191

/-- m is even and n is odd. -/
def H2 : Prop :=
  ∀ x y m n : ℕ, 2 ≤ y → y < x → 4 ≤ m → m < n → Even m → ¬ Even n →
    ¬ (y = 2 ∧ n = 5) → ¬ (y = 2 ∧ n = 13) → Nat.Coprime x y →
    repunit x m = repunit y n → repunit x m = 31 ∨ repunit x m = 8191

/-- m is odd and n is even. -/
def H3 : Prop :=
  ∀ x y m n : ℕ, 2 ≤ y → y < x → 4 ≤ m → m < n → ¬ Even m → Even n →
    ¬ (y = 2 ∧ n = 5) → ¬ (y = 2 ∧ n = 13) → Nat.Coprime x y →
    repunit x m = repunit y n → repunit x m = 31 ∨ repunit x m = 8191

theorem main : H1 → H2 → H3 →
    OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1_H3_R3_H2_R2.H1 := by
  intro h1 h2 h3 x y m n hy hx hm hn hpar h5 h13 hcop hrep
  by_cases hem : Even m
  · by_cases hen : Even n
    · exact h1 x y m n hy hx hm hn hem hen h5 h13 hcop hrep
    · exact h2 x y m n hy hx hm hn hem hen h5 h13 hcop hrep
  · rcases hpar with hm' | hn'
    · exact absurd hm' hem
    · exact h3 x y m n hy hx hm hn hem hn' h5 h13 hcop hrep

end OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1_H3_R3_H2_R2_H1_R1
