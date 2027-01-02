import OMAReductions.R_bb33_probable_champion_R1

/-! Split odd step indices by residue modulo 4. -/

namespace OMA.R_bb33_probable_champion_R1_H2_R1

open OMA.S_bb33_probable_champion

/-- Odd indices n ≡ 1 (mod 4). -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 4 = 1 → run n ≠ none

/-- Odd indices n ≡ 3 (mod 4). -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 4 = 3 → run n ≠ none

theorem main : H1 → H2 → OMA.R_bb33_probable_champion_R1.H2 := by
  intro h1 h2 n hodd
  by_cases hm : n % 4 = 1
  · exact h1 n hm
  · exact h2 n (by omega)

end OMA.R_bb33_probable_champion_R1_H2_R1
