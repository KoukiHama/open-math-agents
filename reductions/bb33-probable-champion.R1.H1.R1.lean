import OMAReductions.R_bb33_probable_champion_R1

/-! Split even step indices by residue modulo 4. -/

namespace OMA.R_bb33_probable_champion_R1_H1_R1

open OMA.S_bb33_probable_champion

/-- Even indices n ≡ 0 (mod 4). -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 4 = 0 → run n ≠ none

/-- Even indices n ≡ 2 (mod 4). -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 4 = 2 → run n ≠ none

theorem main : H1 → H2 → OMA.R_bb33_probable_champion_R1.H1 := by
  intro h1 h2 n hev
  by_cases hm : n % 4 = 0
  · exact h1 n hm
  · exact h2 n (by omega)

end OMA.R_bb33_probable_champion_R1_H1_R1
