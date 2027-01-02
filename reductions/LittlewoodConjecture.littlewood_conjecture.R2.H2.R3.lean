import OMAReductions.R_LittlewoodConjecture_littlewood_conjecture_R2

/-
Reduction LittlewoodConjecture.littlewood_conjecture.R2.H2.R3 of step
LittlewoodConjecture.littlewood_conjecture.R2.H2 (the frequent-bound core of the 2D Littlewood
conjecture).

This reduction proves unconditionally inside `main`:
1. Complete `distToNearestInt` toolkit (`distToNearestInt_le_abs_sub`, `distToNearestInt_le_half`,
   integer shift invariance, negation invariance, integer-multiple sublinearity
   `distToNearestInt (k * x) ≤ |k| * distToNearestInt x`, and positivity on nonzero multiples
   of irrational numbers).
2. Unconditional closure whenever `α` or `β` is rational (via multiples of the denominator).
3. Coordinate-wise translation and reflection symmetry (`x ↦ Int.fract x` and `x ↦ 1 - Int.fract x`),
   reducing unconditionally to irrational pairs `(α, β) ∈ (0, 1 / 2) × (0, 1 / 2)`.

It then splits the remaining irrational pairs `(α, β) ∈ (0, 1 / 2)²` into three
zero-over-strengthening subgoals using only public Core/Mathlib/`FormalConjectures` symbols:
- `H1` (proved in `R2.H2.R3.H1`): full-measure non-badly-approximable pairs (either `α` or `β`
  is not badly approximable).
- `H2` (proved in `R2.H2.R3.H2`): all `ℚ`-affinely dependent pairs (`∃ a b c : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧
  a * α + b * β + c = 0`, including every pair in the same real quadratic field `ℚ(√d)` and every
  rational linear relation `β = r * α + s`), via Dirichlet's approximation theorem.
- `H3` (open core): pairs of badly approximable irrationals `(α, β) ∈ (0, 1 / 2)²` with
  `1, α, β` linearly independent over `ℚ`.
-/

namespace OMA.R_LittlewoodConjecture_littlewood_conjecture_R2_H2_R3

/-- The distance to the nearest integer is at most `1 / 2`. -/
lemma distToNearestInt_le_half (x : ℝ) : distToNearestInt x ≤ 1 / 2 :=
  abs_sub_round x

/-- The distance to the nearest integer is at most `|x - z|` for every integer `z`. -/
lemma distToNearestInt_le_abs_sub (x : ℝ) (z : ℤ) :
    distToNearestInt x ≤ |x - (z : ℝ)| := by
  change |x - (round x : ℝ)| ≤ |x - (z : ℝ)|
  by_cases hz : z = round x
  · rw [hz]
  · have hhalf : |x - (round x : ℝ)| ≤ 1 / 2 := abs_sub_round x
    have hge1 : (1 : ℝ) ≤ |(z : ℝ) - (round x : ℝ)| := by
      have hne : (z - round x : ℤ) ≠ 0 := sub_ne_zero.mpr hz
      have h1 : (1 : ℤ) ≤ |z - round x| := Int.one_le_abs hne
      have h1' : (1 : ℝ) ≤ ((|z - round x| : ℤ) : ℝ) := by exact_mod_cast h1
      simpa [Int.cast_abs, Int.cast_sub] using h1'
    have htri : |(z : ℝ) - (round x : ℝ)| ≤ |x - (z : ℝ)| + |x - (round x : ℝ)| := by
      have heq : (z : ℝ) - (round x : ℝ) = -(x - (z : ℝ)) + (x - (round x : ℝ)) := by ring
      rw [heq]
      calc |-(x - (z : ℝ)) + (x - (round x : ℝ))|
          ≤ |-(x - (z : ℝ))| + |x - (round x : ℝ)| := abs_add_le _ _
        _ = |x - (z : ℝ)| + |x - (round x : ℝ)| := by rw [abs_neg]
    linarith

/-- Integer translation invariance of `distToNearestInt`. -/
lemma distToNearestInt_add_int (x : ℝ) (k : ℤ) :
    distToNearestInt (x + (k : ℝ)) = distToNearestInt x := by
  apply le_antisymm
  · calc distToNearestInt (x + (k : ℝ))
        ≤ |(x + (k : ℝ)) - ((round x + k : ℤ) : ℝ)| := distToNearestInt_le_abs_sub _ _
      _ = |x - (round x : ℝ)| := by push_cast; ring_nf
      _ = distToNearestInt x := rfl
  · calc distToNearestInt x
        ≤ |x - ((round (x + (k : ℝ)) - k : ℤ) : ℝ)| := distToNearestInt_le_abs_sub _ _
      _ = |(x + (k : ℝ)) - (round (x + (k : ℝ)) : ℝ)| := by push_cast; ring_nf
      _ = distToNearestInt (x + (k : ℝ)) := rfl

/-- Negation invariance of `distToNearestInt`. -/
lemma distToNearestInt_neg (x : ℝ) :
    distToNearestInt (-x) = distToNearestInt x := by
  apply le_antisymm
  · calc distToNearestInt (-x)
        ≤ |-x - ((-round x : ℤ) : ℝ)| := distToNearestInt_le_abs_sub _ _
      _ = |-(x - (round x : ℝ))| := by push_cast; ring_nf
      _ = distToNearestInt x := by rw [abs_neg]; rfl
  · calc distToNearestInt x
        ≤ |x - ((-round (-x) : ℤ) : ℝ)| := distToNearestInt_le_abs_sub _ _
      _ = |-(-x - (round (-x) : ℝ))| := by push_cast; ring_nf
      _ = distToNearestInt (-x) := by rw [abs_neg]; rfl

/-- Every integer has `distToNearestInt = 0`. -/
lemma distToNearestInt_int (k : ℤ) : distToNearestInt (k : ℝ) = 0 := by
  apply le_antisymm
  · simpa using distToNearestInt_le_abs_sub (k : ℝ) k
  · exact distToNearestInt_nonneg _

/-- Sublinearity under integer scaling: `‖k * x‖ ≤ |k| * ‖x‖`. -/
lemma distToNearestInt_int_mul_le (k : ℤ) (x : ℝ) :
    distToNearestInt ((k : ℝ) * x) ≤ (k.natAbs : ℝ) * distToNearestInt x := by
  have hle := distToNearestInt_le_abs_sub ((k : ℝ) * x) (k * round x)
  have heq : |(k : ℝ) * x - ((k * round x : ℤ) : ℝ)| =
      |(k : ℝ)| * |x - (round x : ℝ)| := by
    push_cast
    rw [← mul_sub, abs_mul]
  have habs : |(k : ℝ)| = (k.natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  calc distToNearestInt ((k : ℝ) * x)
      ≤ |(k : ℝ) * x - ((k * round x : ℤ) : ℝ)| := hle
    _ = |(k : ℝ)| * |x - (round x : ℝ)| := heq
    _ = (k.natAbs : ℝ) * distToNearestInt x := by rw [habs]; rfl

/-- Nonzero natural multiples of an irrational number have strictly positive `distToNearestInt`. -/
lemma distToNearestInt_pos_of_irrational {α : ℝ} (hα : Irrational α) {n : ℕ} (hn : 1 ≤ n) :
    0 < distToNearestInt ((n : ℝ) * α) := by
  by_contra hle
  have h0 : distToNearestInt ((n : ℝ) * α) = 0 :=
    le_antisymm (not_lt.mp hle) (distToNearestInt_nonneg _)
  have hsub : (n : ℝ) * α - (round ((n : ℝ) * α) : ℝ) = 0 := abs_eq_zero.mp h0
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  refine hα ⟨(round ((n : ℝ) * α) : ℚ) / (n : ℚ), ?_⟩
  push_cast
  field_simp [hn_ne]
  linarith

/-- Symmetry helper: fold an irrational real number into `(0, 1 / 2)` preserving `‖n * x‖`. -/
private lemma fold_irrational {x : ℝ} (hx : Irrational x) :
    ∃ x' : ℝ, Irrational x' ∧ 0 < x' ∧ x' < 1 / 2 ∧
      ∀ n : ℕ, distToNearestInt ((n : ℝ) * x') = distToNearestInt ((n : ℝ) * x) := by
  let x₁ : ℝ := Int.fract x
  have hx₁_nn : 0 ≤ x₁ := Int.fract_nonneg x
  have hx₁_lt : x₁ < 1 := Int.fract_lt_one x
  have hx₁_ne0 : x₁ ≠ 0 := by
    intro h0
    have hEq : x = ((⌊x⌋ : ℤ) : ℝ) := by
      have hf : x - (⌊x⌋ : ℝ) = 0 := h0
      linarith
    exact hx ⟨(⌊x⌋ : ℚ), by simpa using hEq.symm⟩
  have hx₁_pos : 0 < x₁ := lt_of_le_of_ne hx₁_nn hx₁_ne0.symm
  have hx₁_ne_half : x₁ ≠ 1 / 2 := by
    intro hh
    have hEq : x = (((2 * ⌊x⌋ + 1 : ℤ) : ℚ) / 2 : ℚ) := by
      have hf : x - (⌊x⌋ : ℝ) = 1 / 2 := hh
      push_cast
      linarith
    exact hx ⟨((2 * ⌊x⌋ + 1 : ℤ) : ℚ) / 2, hEq.symm⟩
  let x' : ℝ := if x₁ < 1 / 2 then x₁ else 1 - x₁
  have hx'_pos : 0 < x' := by
    dsimp only [x']
    split_ifs <;> linarith
  have hx'_lt : x' < 1 / 2 := by
    dsimp only [x']
    split_ifs with hlt
    · exact hlt
    · have hgt : 1 / 2 < x₁ := lt_of_le_of_ne (not_lt.mp hlt) hx₁_ne_half.symm
      linarith
  have hx'_irr : Irrational x' := by
    intro ⟨q, hq⟩
    dsimp only [x'] at hq
    split_ifs at hq
    · have hEq : x = ((q + (⌊x⌋ : ℚ) : ℚ) : ℝ) := by
        have hf : (q : ℝ) = x - (⌊x⌋ : ℝ) := hq
        push_cast; linarith
      exact hx ⟨q + (⌊x⌋ : ℚ), hEq.symm⟩
    · have hEq : x = (((⌊x⌋ + 1 : ℤ) : ℚ) - q : ℚ) := by
        have hf : (q : ℝ) = 1 - (x - (⌊x⌋ : ℝ)) := hq
        push_cast; linarith
      exact hx ⟨((⌊x⌋ + 1 : ℤ) : ℚ) - q, hEq.symm⟩
  have hdist : ∀ n : ℕ, distToNearestInt ((n : ℝ) * x') = distToNearestInt ((n : ℝ) * x) := by
    intro n
    dsimp only [x']
    split_ifs
    · have heq : (n : ℝ) * x₁ = (n : ℝ) * x + (((-(n : ℤ) * ⌊x⌋ : ℤ)) : ℝ) := by
        change (n : ℝ) * (x - (⌊x⌋ : ℝ)) = _
        push_cast; ring
      rw [heq, distToNearestInt_add_int]
    · have heq : (n : ℝ) * (1 - x₁) =
          -((n : ℝ) * x) + ((((n : ℤ) * (⌊x⌋ + 1) : ℤ)) : ℝ) := by
        change (n : ℝ) * (1 - (x - (⌊x⌋ : ℝ))) = _
        push_cast; ring
      rw [heq, distToNearestInt_add_int, distToNearestInt_neg]
  exact ⟨x', hx'_irr, hx'_pos, hx'_lt, hdist⟩

/-- Full-measure non-badly-approximable case: either `α` or `β` is not badly approximable. -/
def H1 : Prop :=
  ∀ α β : ℝ, Irrational α → Irrational β → 0 < α → α < 1 / 2 → 0 < β → β < 1 / 2 →
    ((¬ ∃ ε : ℝ, 0 < ε ∧ ∀ n : ℕ, 1 ≤ n → ε ≤ (n : ℝ) * distToNearestInt ((n : ℝ) * α)) ∨
     (¬ ∃ ε : ℝ, 0 < ε ∧ ∀ n : ℕ, 1 ≤ n → ε ≤ (n : ℝ) * distToNearestInt ((n : ℝ) * β))) →
    ∀ m N₀ : ℕ, ∃ n : ℕ, N₀ ≤ n ∧
      ((m : ℝ) + 1) * ((n : ℝ) * distToNearestInt ((n : ℝ) * α) * distToNearestInt ((n : ℝ) * β)) ≤ 1

/-- Rational affine dependence / same-real-quadratic-field case: `1, α, β` are linearly
    dependent over `ℚ`. -/
def H2 : Prop :=
  ∀ α β : ℝ, Irrational α → Irrational β → 0 < α → α < 1 / 2 → 0 < β → β < 1 / 2 →
    (∃ a b c : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ (a : ℝ) * α + (b : ℝ) * β + (c : ℝ) = 0) →
    ∀ m N₀ : ℕ, ∃ n : ℕ, N₀ ≤ n ∧
      ((m : ℝ) + 1) * ((n : ℝ) * distToNearestInt ((n : ℝ) * α) * distToNearestInt ((n : ℝ) * β)) ≤ 1

/-- Open core: badly approximable irrational pairs `(α, β) ∈ (0, 1 / 2)²` with `1, α, β`
    linearly independent over `ℚ`. -/
def H3 : Prop :=
  ∀ α β : ℝ, Irrational α → Irrational β → 0 < α → α < 1 / 2 → 0 < β → β < 1 / 2 →
    (∃ ε : ℝ, 0 < ε ∧ ∀ n : ℕ, 1 ≤ n → ε ≤ (n : ℝ) * distToNearestInt ((n : ℝ) * α)) →
    (∃ ε : ℝ, 0 < ε ∧ ∀ n : ℕ, 1 ≤ n → ε ≤ (n : ℝ) * distToNearestInt ((n : ℝ) * β)) →
    (¬ ∃ a b c : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ (a : ℝ) * α + (b : ℝ) * β + (c : ℝ) = 0) →
    ∀ m N₀ : ℕ, ∃ n : ℕ, N₀ ≤ n ∧
      ((m : ℝ) + 1) * ((n : ℝ) * distToNearestInt ((n : ℝ) * α) * distToNearestInt ((n : ℝ) * β)) ≤ 1

theorem main : H1 → H2 → H3 →
    OMA.R_LittlewoodConjecture_littlewood_conjecture_R2.H2 := by
  intro h1 h2 h3 α β m N₀
  by_cases hα : Irrational α
  · by_cases hβ : Irrational β
    · obtain ⟨α', hα'_irr, hα'0, hα'1, hα'_eq⟩ := fold_irrational hα
      obtain ⟨β', hβ'_irr, hβ'0, hβ'1, hβ'_eq⟩ := fold_irrational hβ
      suffices hgoal : ∃ n : ℕ, N₀ ≤ n ∧
          ((m : ℝ) + 1) * ((n : ℝ) * distToNearestInt ((n : ℝ) * α') *
            distToNearestInt ((n : ℝ) * β')) ≤ 1 by
        obtain ⟨n, hn, hle⟩ := hgoal
        refine ⟨n, hn, ?_⟩
        rwa [← hα'_eq n, ← hβ'_eq n]
      by_cases hba_α : ∃ ε : ℝ, 0 < ε ∧ ∀ n : ℕ, 1 ≤ n →
          ε ≤ (n : ℝ) * distToNearestInt ((n : ℝ) * α')
      · by_cases hba_β : ∃ ε : ℝ, 0 < ε ∧ ∀ n : ℕ, 1 ≤ n →
            ε ≤ (n : ℝ) * distToNearestInt ((n : ℝ) * β')
        · by_cases hdep : ∃ a b c : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧
              (a : ℝ) * α' + (b : ℝ) * β' + (c : ℝ) = 0
          · exact h2 α' β' hα'_irr hβ'_irr hα'0 hα'1 hβ'0 hβ'1 hdep m N₀
          · exact h3 α' β' hα'_irr hβ'_irr hα'0 hα'1 hβ'0 hβ'1 hba_α hba_β hdep m N₀
        · exact h1 α' β' hα'_irr hβ'_irr hα'0 hα'1 hβ'0 hβ'1 (Or.inr hba_β) m N₀
      · exact h1 α' β' hα'_irr hβ'_irr hα'0 hα'1 hβ'0 hβ'1 (Or.inl hba_α) m N₀
    · -- Rational `β`: pick `n = max N₀ 1 * q.den`.
      rw [Irrational, not_not] at hβ
      obtain ⟨q, hq⟩ := hβ
      let n : ℕ := max N₀ 1 * q.den
      have hn_ge : N₀ ≤ n := by
        have hden : 1 ≤ q.den := q.pos
        have h1 : N₀ ≤ max N₀ 1 := le_max_left N₀ 1
        calc N₀ ≤ max N₀ 1 := h1
          _ = max N₀ 1 * 1 := (mul_one _).symm
          _ ≤ max N₀ 1 * q.den := Nat.mul_le_mul_left _ hden
      have hval : (n : ℝ) * β = (((max N₀ 1 : ℤ) * q.num : ℤ) : ℝ) := by
        rw [← hq, Rat.cast_def]
        have hden_ne : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.pos.ne'
        dsimp [n]; push_cast; field_simp [hden_ne]
      refine ⟨n, hn_ge, ?_⟩
      rw [hval, distToNearestInt_int]
      norm_num
  · -- Rational `α`: pick `n = max N₀ 1 * q.den`.
    rw [Irrational, not_not] at hα
    obtain ⟨q, hq⟩ := hα
    let n : ℕ := max N₀ 1 * q.den
    have hn_ge : N₀ ≤ n := by
      have hden : 1 ≤ q.den := q.pos
      have h1 : N₀ ≤ max N₀ 1 := le_max_left N₀ 1
      calc N₀ ≤ max N₀ 1 := h1
        _ = max N₀ 1 * 1 := (mul_one _).symm
        _ ≤ max N₀ 1 * q.den := Nat.mul_le_mul_left _ hden
    have hval : (n : ℝ) * α = (((max N₀ 1 : ℤ) * q.num : ℤ) : ℝ) := by
      rw [← hq, Rat.cast_def]
      have hden_ne : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.pos.ne'
      dsimp [n]; push_cast; field_simp [hden_ne]
    refine ⟨n, hn_ge, ?_⟩
    rw [hval, distToNearestInt_int]
    norm_num

end OMA.R_LittlewoodConjecture_littlewood_conjecture_R2_H2_R3
