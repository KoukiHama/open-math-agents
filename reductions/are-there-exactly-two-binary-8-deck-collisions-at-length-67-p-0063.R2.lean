import OMAStatements.S_are_there_exactly_two_binary_8_deck_collisions_at_length_67_p_0063

/-! Partition by the minority count in the smallest interval containing
all differing positions. Common leading and trailing bits are excluded
from this statistic. Only the middle range can contain the two stated
collisions. This is a finite numerical partition of the original problem. -/
open OMA.S_are_there_exactly_two_binary_8_deck_collisions_at_length_67_p_0063
open scoped Classical

namespace OMA.R_are_there_exactly_two_binary_8_deck_collisions_at_length_67_p_0063_R2

/-- Exclude minority counts at most 21. -/
def H1 : Prop :=
  ∀ x y : Fin 67 → Bool, x ≠ y →
    (∀ p : Fin 8 → Bool, deck x p = deck y p) →
    let I : Finset (Fin 67) := Finset.univ.filter (fun i =>
      (∃ j, j ≤ i ∧ x j ≠ y j) ∧ (∃ j, i ≤ j ∧ x j ≠ y j))
    let k := (I.filter (fun i => x i = true)).card
    let m := min k (I.card-k)
    m ≤ 21 → False

/-- Exclude minority counts from 22 through 26. -/
def H2 : Prop :=
  ∀ x y : Fin 67 → Bool, x ≠ y →
    (∀ p : Fin 8 → Bool, deck x p = deck y p) →
    let I : Finset (Fin 67) := Finset.univ.filter (fun i =>
      (∃ j, j ≤ i ∧ x j ≠ y j) ∧ (∃ j, i ≤ j ∧ x j ≠ y j))
    let k := (I.filter (fun i => x i = true)).card
    let m := min k (I.card-k)
    22 ≤ m → m ≤ 26 → False

/-- Classify minority counts from 27 through 30. -/
def H3 : Prop :=
  ∀ x y : Fin 67 → Bool, x ≠ y →
    (∀ p : Fin 8 → Bool, deck x p = deck y p) →
    let I : Finset (Fin 67) := Finset.univ.filter (fun i =>
      (∃ j, j ≤ i ∧ x j ≠ y j) ∧ (∃ j, i ≤ j ∧ x j ≠ y j))
    let k := (I.filter (fun i => x i = true)).card
    let m := min k (I.card-k)
    27 ≤ m → m ≤ 30 →
      (x = u ∧ y = v) ∨ (x = v ∧ y = u) ∨
      (x = c u ∧ y = c v) ∨ (x = c v ∧ y = c u)

/-- Exclude minority counts from 31 through 33. -/
def H4 : Prop :=
  ∀ x y : Fin 67 → Bool, x ≠ y →
    (∀ p : Fin 8 → Bool, deck x p = deck y p) →
    let I : Finset (Fin 67) := Finset.univ.filter (fun i =>
      (∃ j, j ≤ i ∧ x j ≠ y j) ∧ (∃ j, i ≤ j ∧ x j ≠ y j))
    let k := (I.filter (fun i => x i = true)).card
    let m := min k (I.card-k)
    31 ≤ m → m ≤ 33 → False

theorem main : H1 → H2 → H3 → H4 →
    type_of% @OMA.S_are_there_exactly_two_binary_8_deck_collisions_at_length_67_p_0063.main := by
  intro h1 h2 h3 h4 x y hxy hd
  let I : Finset (Fin 67) := Finset.univ.filter (fun i =>
    (∃ j, j ≤ i ∧ x j ≠ y j) ∧ (∃ j, i ≤ j ∧ x j ≠ y j))
  let k := (I.filter (fun i => x i = true)).card
  let m := min k (I.card-k)
  have hk : k ≤ I.card := Finset.card_filter_le I _
  have hI : I.card ≤ 67 := by
    simpa using Finset.card_le_univ I
  have hm : m ≤ 33 := by
    change min k (I.card-k) ≤ 33
    by_cases he : k ≤ I.card-k
    · rw [min_eq_left he]
      omega
    · rw [min_eq_right (show I.card-k ≤ k by omega)]
      omega
  by_cases hlow : m ≤ 21
  · exact False.elim (h1 x y hxy hd hlow)
  have h22 : 22 ≤ m := Nat.succ_le_of_lt (show 21 < m from lt_of_not_ge hlow)
  by_cases hmid : m ≤ 26
  · exact False.elim (h2 x y hxy hd h22 hmid)
  have h27 : 27 ≤ m := Nat.succ_le_of_lt (show 26 < m from lt_of_not_ge hmid)
  by_cases hknown : m ≤ 30
  · exact h3 x y hxy hd h27 hknown
  · have h31 : 31 ≤ m := Nat.succ_le_of_lt (show 30 < m from lt_of_not_ge hknown)
    exact False.elim (h4 x y hxy hd h31 hm)

end OMA.R_are_there_exactly_two_binary_8_deck_collisions_at_length_67_p_0063_R2
