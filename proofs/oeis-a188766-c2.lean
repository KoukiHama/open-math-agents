import OMAStatements.S_oeis_a188766_c2
import Mathlib.Tactic

open OMA.S_oeis_a188766_c2

private theorem count_pos (n : Nat) : 0 < count n ↔
    ∃ p, p ≤ n ∧ allowed p ∧ allowed (2*n-p) := by
  let l := (List.range (n+1)).filter fun p => decide (allowed p ∧ allowed (2*n-p))
  change 0 < l.length ↔ _
  have hmem (p : Nat) : p ∈ l ↔ p ≤ n ∧ allowed p ∧ allowed (2*n-p) := by
    simp [l, Nat.lt_succ_iff]
  constructor
  · intro h
    cases hl : l with
    | nil => simp [hl] at h
    | cons p ps =>
      exact ⟨p, (hmem p).mp (by simp [hl])⟩
  · rintro ⟨p, hp⟩
    have hm := (hmem p).mpr hp
    cases hl : l with
    | nil => simp [hl] at hm
    | cons a as => simp [hl]

private theorem partitions (n : Nat) (hn : 2 ≤ n) :
    (∃ p, p ≤ n ∧ allowed p ∧ allowed (2*n-p)) ↔
    prime (2*n-1) ∨ ∃ p q, prime p ∧ prime q ∧ p+q = 2*n := by
  constructor
  · rintro ⟨p, hp, hpa, hqa⟩
    rcases hpa with rfl | hpp
    · rcases hqa with h | h
      · omega
      · exact Or.inl h
    · rcases hqa with h | h
      · omega
      · exact Or.inr ⟨p, 2*n-p, hpp, h, by omega⟩
  · rintro (h | ⟨p, q, hp, hq, he⟩)
    · exact ⟨1, by omega, Or.inl rfl, Or.inr h⟩
    · by_cases hpq : p ≤ q
      · have he' : 2*n-p = q := by omega
        exact ⟨p, by omega, Or.inr hp, Or.inr (he' ▸ hq)⟩
      · have he' : 2*n-q = p := by omega
        exact ⟨q, by omega, Or.inr hq, Or.inr (he' ▸ hp)⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a188766_c2.main := by
  refine ⟨by decide, by decide, ?_⟩
  intro n hn
  rw [← partitions n hn, ← count_pos n]
  have hn' : 0 < n := by omega
  constructor
  · intro h
    by_contra hc
    have hz : count n = 0 := by omega
    have hp : ¬ prime (count n) := by simp [hz]
    have hm := h.mpr hp
    simp [member, hz] at hm
  · intro hc
    constructor
    · rintro ⟨_, h | ⟨_, hp⟩⟩
      · simp [h]
      · exact hp
    · intro hp
      by_cases he : count n = 1
      · exact ⟨hn', Or.inl he⟩
      · exact ⟨hn', Or.inr ⟨by omega, hp⟩⟩
