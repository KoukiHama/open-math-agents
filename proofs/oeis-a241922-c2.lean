import OMAStatements.S_oeis_a241922_c2

open OMA.S_oeis_a241922_c2

private theorem square_difference (m k : ℕ) (h : k ≤ m) :
    m ^ 2 - k ^ 2 = (m - k) * (m + k) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  simp only [Nat.add_sub_cancel_left]
  have he : (k + d) ^ 2 = k ^ 2 + d * (k + d + k) := by ring
  rw [he, Nat.add_sub_cancel_left]

private theorem per_square (m : ℕ) (hm : 2 ≤ m) :
    (GoldbachAt m ↔ (a (m ^ 2) ≠ 2 ∧ a (m ^ 2) ≠ (m - 1) ^ 2)) ∧
    (a (m ^ 2) = (m - 1) ^ 2 ↔ (¬ GoldbachAt m ∧ Nat.IsSemiprime (2 * m - 1))) := by
  have hsq : m < m ^ 2 := by nlinarith
  let P := fun k : ℕ => k < m ^ 2 ∧ ArithmeticFunction.cardFactors (m ^ 2 - k ^ 2) = 2
  have bound (k : ℕ) (hk : P k) : k < m := by
    by_contra! h
    have hz : m ^ 2 - k ^ 2 = 0 := by
      apply Nat.sub_eq_zero_of_le
      exact Nat.pow_le_pow_left h 2
    have he := hk.2
    rw [hz] at he
    simp at he
  have gold : GoldbachAt m ↔ ∃ k, P k ∧ k < m - 1 := by
    constructor
    · rintro ⟨p, q, hp, hq, hs⟩
      wlog hpq : p ≤ q generalizing p q
      · exact this q p hq hp (by omega) (by omega)
      have hp2 := hp.two_le
      have hk : m - p < m - 1 := by omega
      have he : m ^ 2 - (m - p) ^ 2 = p * q := by
        rw [square_difference _ _ (by omega)]
        congr 1 <;> omega
      refine ⟨m - p, ⟨by omega, ?_⟩, hk⟩
      rw [he, ArithmeticFunction.cardFactors_mul hp.ne_zero hq.ne_zero]
      rw [ArithmeticFunction.cardFactors_apply_prime hp, ArithmeticFunction.cardFactors_apply_prime hq]
    · rintro ⟨k, hk, hkm⟩
      have h₁ : 2 ≤ m - k := by omega
      have h₂ : 2 ≤ m + k := by omega
      have he := hk.2
      rw [square_difference _ _ (by omega),
        ArithmeticFunction.cardFactors_mul (by omega) (by omega)] at he
      have positive (n : ℕ) (hn : 2 ≤ n) : 0 < ArithmeticFunction.cardFactors n := by
        exact ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr (by omega)
      have ha := positive (m - k) h₁
      have hb := positive (m + k) h₂
      refine ⟨m - k, m + k, ?_, ?_, by omega⟩
      · exact ArithmeticFunction.cardFactors_eq_one_iff_prime.mp (by omega)
      · exact ArithmeticFunction.cardFactors_eq_one_iff_prime.mp (by omega)
  have edge : P (m - 1) ↔ Nat.IsSemiprime (2 * m - 1) := by
    have he : m ^ 2 - (m - 1) ^ 2 = 2 * m - 1 := by
      rw [square_difference _ _ (by omega)]
      have h : m - (m - 1) = 1 := by omega
      rw [h, one_mul]
      omega
    have hb : m - 1 < m ^ 2 := by omega
    have hn : 2 * m - 1 ≠ 0 := by omega
    simp [P, he, hb, Nat.IsAlmostPrime, hn]
  have square_ne_two (k : ℕ) : k ^ 2 ≠ 2 := by
    intro he
    by_cases hk : k ≤ 1
    · interval_cases k <;> simp at he
    · nlinarith
  by_cases hex : ∃ k, P k
  · have hk := Nat.find_spec hex
    have hkm := bound _ hk
    have hmin (j : ℕ) (hj : P j) := Nat.find_min' hex hj
    have hv : a (m ^ 2) = (Nat.find hex) ^ 2 := dif_pos hex
    have he : (Nat.find hex) ^ 2 = (m - 1) ^ 2 ↔ Nat.find hex = m - 1 := by
      constructor
      · intro h
        by_contra hn
        have hh : Nat.find hex < m - 1 := by omega
        exact (ne_of_lt (Nat.pow_lt_pow_left hh (by decide : 2 ≠ 0))) h
      · intro h
        rw [h]
    have hg : GoldbachAt m ↔ Nat.find hex < m - 1 := by
      rw [gold]
      exact ⟨fun ⟨j, hj, h⟩ => lt_of_le_of_lt (hmin j hj) h, fun h => ⟨_, hk, h⟩⟩
    rw [hv, he, hg]
    constructor
    · exact ⟨fun h => ⟨square_ne_two _, by omega⟩, fun h => by have := h.2; omega⟩
    · constructor
      · intro h
        exact ⟨by omega, edge.mp (h ▸ hk)⟩
      · intro h
        omega
  · have hv : a (m ^ 2) = 2 := dif_neg hex
    have hg : ¬ GoldbachAt m := fun h => hex (let ⟨k, hk, _⟩ := gold.mp h; ⟨k, hk⟩)
    have hs : ¬ Nat.IsSemiprime (2 * m - 1) := fun h => hex ⟨_, edge.mpr h⟩
    simp [hv, hg, hs, Ne.symm (square_ne_two (m - 1))]

theorem OMA.solution : type_of% @OMA.S_oeis_a241922_c2.main := by
  refine ⟨per_square, ?_⟩
  exact ⟨fun h m hm => (per_square m hm).1.mp (h m hm),
    fun h m hm => (per_square m hm).1.mpr (h m hm)⟩
