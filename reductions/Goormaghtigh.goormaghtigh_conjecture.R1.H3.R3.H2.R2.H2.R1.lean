import OMAReductions.R_Goormaghtigh_goormaghtigh_conjecture_R1_H3_R3_H2_R2

-- Reduction Goormaghtigh.goormaghtigh_conjecture.R1.H3.R3.H2.R2.H2.R1
-- Splits the non-coprime Goormaghtigh case into gcd(x, y) = 2 and gcd(x, y) >= 3.

namespace OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1_H3_R3_H2_R2_H2_R1

open Goormaghtigh

/-- Non-coprime case with gcd(x, y) = 2. -/
def H1 : Prop :=
  ∀ x y m n h : ℕ, 2 ≤ y → y < x → 4 ≤ m → m < n → (Even m ∨ Even n) →
    ¬ (y = 2 ∧ n = 5) → ¬ (y = 2 ∧ n = 13) →
    Nat.gcd x y = 2 → 0 < h → x = y + (Nat.gcd x y) ^ m * h →
    repunit x m = repunit y n → repunit x m = 31 ∨ repunit x m = 8191

/-- Non-coprime case with gcd(x, y) >= 3. -/
def H2 : Prop :=
  ∀ x y m n h : ℕ, 2 ≤ y → y < x → 4 ≤ m → m < n → (Even m ∨ Even n) →
    ¬ (y = 2 ∧ n = 5) → ¬ (y = 2 ∧ n = 13) →
    3 ≤ Nat.gcd x y → 0 < h → x = y + (Nat.gcd x y) ^ m * h →
    repunit x m = repunit y n → repunit x m = 31 ∨ repunit x m = 8191

theorem main : H1 → H2 →
    OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1_H3_R3_H2_R2.H2 := by
  intro h1 h2 x y m n h hy hx hm hn hpar h5 h13 hgcd hh hxh hrep
  by_cases hg : Nat.gcd x y = 2
  · exact h1 x y m n h hy hx hm hn hpar h5 h13 hg hh hxh hrep
  · exact h2 x y m n h hy hx hm hn hpar h5 h13 (by omega) hh hxh hrep

end OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1_H3_R3_H2_R2_H2_R1
