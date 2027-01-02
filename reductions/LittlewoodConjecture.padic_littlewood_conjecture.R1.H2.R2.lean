import OMAReductions.R_LittlewoodConjecture_padic_littlewood_conjecture_R1
import Mathlib.NumberTheory.Padics.PadicNorm

/-
Reduction LittlewoodConjecture.padic_littlewood_conjecture.R1.H2.R2 of step
LittlewoodConjecture.padic_littlewood_conjecture.R1.H2 (the badly approximable core of the
p-adic Littlewood conjecture, de Mathan-Teulie 2004).

This reduction proves unconditionally inside `main`:
1. Complete `distToNearestInt` and `padicNorm` toolkit (`distToNearestInt_le_abs_sub`,
   integer shift invariance, negation invariance, `padicNorm_mul_nat_le`, and the exact
   `liminf = 0` frequent-bound criterion for nonnegative sequences).
2. Unconditional irrationality of every badly approximable real number `α`.
3. Translation and reflection symmetry (`α ↦ Int.fract α` and `α ↦ 1 - Int.fract α`),
   reducing unconditionally to badly approximable irrational `α ∈ (0, 1 / 2)`.

It then splits the remaining badly approximable `α ∈ (0, 1 / 2)` into three zero-over-strengthening
subgoals using only public Core/Mathlib/`FormalConjectures` symbols:
- `H1` (proved in `R1.H2.R2.H1`): de Mathan-Teulie (2004, Theorem 1.1) for all quadratic
  irrationals `∃ a b c : ℤ, a ≠ 0 ∧ a * α ^ 2 + b * α + c = 0`.
- `H2` (proved in `R1.H2.R2.H2`): de Mathan-Teulie `×p`-orbit rational-accumulation criterion
  (`∃ q ≥ 1, ∀ δ > 0, ∀ K, ∃ k ≥ K, distToNearestInt ((p ^ k * q) * α) < δ`).
- `H3` (open core): non-quadratic badly approximable `α ∈ (0, 1 / 2)` whose `×p`-orbit stays
  bounded away from every rational `a / q` in `ℝ/ℤ`.
-/

namespace OMA.R_LittlewoodConjecture_padic_littlewood_conjecture_R1_H2_R2

open Filter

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

/-- Upper bound `|p ^ m * k|_p ≤ (p ^ m)⁻¹` in `ℝ` for prime `p`. -/
lemma padicNorm_mul_nat_le (p : ℕ) (hp : p.Prime) (m k : ℕ) :
    (padicNorm p ((p ^ m * k : ℕ) : ℚ) : ℝ) ≤ ((p : ℝ) ^ m)⁻¹ := by
  have : Fact p.Prime := ⟨hp⟩
  have hpow : ∀ j : ℕ, padicNorm p ((p ^ j : ℕ) : ℚ) = ((p : ℚ) ^ j)⁻¹ := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, Nat.cast_mul, padicNorm.mul, ih, padicNorm.padicNorm_p_of_prime,
        pow_succ, mul_inv_rev]
      ring
  have hmul : padicNorm p ((p ^ m * k : ℕ) : ℚ) =
      ((p : ℚ) ^ m)⁻¹ * padicNorm p (k : ℚ) := by
    rw [Nat.cast_mul, padicNorm.mul, hpow m]
  have hk_le : padicNorm p (k : ℚ) ≤ 1 := by
    simpa using padicNorm.of_int (k : ℤ)
  have hp_inv_nn : (0 : ℚ) ≤ ((p : ℚ) ^ m)⁻¹ := by positivity
  have hle_q : padicNorm p ((p ^ m * k : ℕ) : ℚ) ≤ ((p : ℚ) ^ m)⁻¹ := by
    rw [hmul]
    calc ((p : ℚ) ^ m)⁻¹ * padicNorm p (k : ℚ)
        ≤ ((p : ℚ) ^ m)⁻¹ * 1 := mul_le_mul_of_nonneg_left hk_le hp_inv_nn
      _ = ((p : ℚ) ^ m)⁻¹ := mul_one _
  have hle_r : (padicNorm p ((p ^ m * k : ℕ) : ℚ) : ℝ) ≤ ((((p : ℚ) ^ m)⁻¹ : ℚ) : ℝ) := by
    exact_mod_cast hle_q
  simpa using hle_r

/-- Nonnegative sequences with arbitrarily small values at arbitrarily large indices have
    `atTop.liminf = 0`. -/
lemma liminf_eq_zero_of_frequently_lt (f : ℕ → ℝ) (hf : ∀ n : ℕ, 0 ≤ f n)
    (hfreq : ∀ δ : ℝ, 0 < δ → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ f n < δ) :
    atTop.liminf f = 0 := by
  have hle_zero : ∀ b : ℝ, (∀ᶠ n in atTop, b ≤ f n) → b ≤ 0 := by
    intro b hb
    by_contra hpos
    push Not at hpos
    obtain ⟨N, hN⟩ := eventually_atTop.mp hb
    obtain ⟨n, hn, hlt⟩ := hfreq b hpos N
    linarith [hN n hn]
  have hbdd : atTop.IsBoundedUnder (· ≥ ·) f :=
    ⟨0, eventually_map.mpr (Eventually.of_forall hf)⟩
  have hcobdd : atTop.IsCoboundedUnder (· ≥ ·) f := ⟨0, fun b hb => hle_zero b hb⟩
  exact le_antisymm (liminf_le_of_le hbdd hle_zero)
    (le_liminf_of_le hcobdd (Eventually.of_forall hf))

/-- Every badly approximable real number is irrational. -/
lemma irrational_of_badly_approx {α : ℝ}
    (hba : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, ε ≤ (n : ℝ) * distToNearestInt ((n : ℝ) * α)) :
    Irrational α := by
  intro ⟨q, hq⟩
  obtain ⟨ε, hε, hev⟩ := hba
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  let n : ℕ := max N 1 * q.den
  have hn_ge : N ≤ n := by
    have hden : 1 ≤ q.den := q.pos
    have h1 : N ≤ max N 1 := le_max_left N 1
    calc N ≤ max N 1 := h1
      _ = max N 1 * 1 := (mul_one _).symm
      _ ≤ max N 1 * q.den := Nat.mul_le_mul_left _ hden
  have hval : (n : ℝ) * α = (((max N 1 : ℤ) * q.num : ℤ) : ℝ) := by
    rw [← hq, Rat.cast_def]
    have hden_ne : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.pos.ne'
    dsimp [n]
    push_cast
    field_simp [hden_ne]
  have hzero : distToNearestInt ((n : ℝ) * α) = 0 := by
    rw [hval]
    exact distToNearestInt_int _
  have hle := hN n hn_ge
  rw [hzero, mul_zero] at hle
  linarith

/-- De Mathan-Teulie (2004, Theorem 1.1): every quadratic irrational `α ∈ (0, 1 / 2)` satisfies
    the `p`-adic Littlewood conjecture. -/
def H1 : Prop :=
  ∀ (α : ℝ) (p : ℕ), p.Prime →
    0 < α → α < 1 / 2 →
    (∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, ε ≤ (n : ℝ) * distToNearestInt ((n : ℝ) * α)) →
    (∃ a b c : ℤ, a ≠ 0 ∧ (a : ℝ) * α ^ 2 + (b : ℝ) * α + (c : ℝ) = 0) →
    atTop.liminf (fun (n : ℕ) ↦ (n : ℝ) * padicNorm p n * distToNearestInt ((n : ℝ) * α)) = 0

/-- De Mathan-Teulie `×p`-orbit rational-accumulation criterion: every badly approximable
    `α ∈ (0, 1 / 2)` whose `×p`-orbit closure in `ℝ/ℤ` meets `ℚ/ℤ` satisfies the `p`-adic
    Littlewood conjecture. -/
def H2 : Prop :=
  ∀ (α : ℝ) (p : ℕ), p.Prime →
    0 < α → α < 1 / 2 →
    (∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, ε ≤ (n : ℝ) * distToNearestInt ((n : ℝ) * α)) →
    (∃ q : ℕ, 1 ≤ q ∧ ∀ δ : ℝ, 0 < δ → ∀ K : ℕ,
      ∃ k : ℕ, K ≤ k ∧ distToNearestInt (((p ^ k * q : ℕ) : ℝ) * α) < δ) →
    atTop.liminf (fun (n : ℕ) ↦ (n : ℝ) * padicNorm p n * distToNearestInt ((n : ℝ) * α)) = 0

/-- Open core: non-quadratic badly approximable `α ∈ (0, 1 / 2)` whose `×p`-orbit stays
    bounded away from every rational `a / q` in `ℝ/ℤ`. -/
def H3 : Prop :=
  ∀ (α : ℝ) (p : ℕ), p.Prime →
    0 < α → α < 1 / 2 →
    (∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, ε ≤ (n : ℝ) * distToNearestInt ((n : ℝ) * α)) →
    (¬ ∃ a b c : ℤ, a ≠ 0 ∧ (a : ℝ) * α ^ 2 + (b : ℝ) * α + (c : ℝ) = 0) →
    (¬ ∃ q : ℕ, 1 ≤ q ∧ ∀ δ : ℝ, 0 < δ → ∀ K : ℕ,
      ∃ k : ℕ, K ≤ k ∧ distToNearestInt (((p ^ k * q : ℕ) : ℝ) * α) < δ) →
    atTop.liminf (fun (n : ℕ) ↦ (n : ℝ) * padicNorm p n * distToNearestInt ((n : ℝ) * α)) = 0

theorem main : H1 → H2 → H3 →
    OMA.R_LittlewoodConjecture_padic_littlewood_conjecture_R1.H2 := by
  intro h1 h2 h3 α p hp hba
  have hα_irr : Irrational α := irrational_of_badly_approx hba
  let α₁ : ℝ := Int.fract α
  have hα₁_nn : 0 ≤ α₁ := Int.fract_nonneg α
  have hα₁_lt : α₁ < 1 := Int.fract_lt_one α
  have hα₁_ne0 : α₁ ≠ 0 := by
    intro h0
    have hEq : α = ((⌊α⌋ : ℤ) : ℝ) := by
      have hf : α - (⌊α⌋ : ℝ) = 0 := h0
      linarith
    exact hα_irr ⟨(⌊α⌋ : ℚ), by simpa using hEq.symm⟩
  have hα₁_pos : 0 < α₁ := lt_of_le_of_ne hα₁_nn hα₁_ne0.symm
  have hα₁_ne_half : α₁ ≠ 1 / 2 := by
    intro hh
    have hEq : α = (((2 * ⌊α⌋ + 1 : ℤ) : ℚ) / 2 : ℚ) := by
      have hf : α - (⌊α⌋ : ℝ) = 1 / 2 := hh
      push_cast
      linarith
    exact hα_irr ⟨((2 * ⌊α⌋ + 1 : ℤ) : ℚ) / 2, hEq.symm⟩
  let α' : ℝ := if α₁ < 1 / 2 then α₁ else 1 - α₁
  have hα'_pos : 0 < α' := by
    dsimp [α']
    split_ifs <;> linarith
  have hα'_lt : α' < 1 / 2 := by
    dsimp [α']
    split_ifs with hlt
    · exact hlt
    · have hgt : 1 / 2 < α₁ := lt_of_le_of_ne (not_lt.mp hlt) hα₁_ne_half.symm
      linarith
  have hdist_eq : ∀ n : ℕ, distToNearestInt ((n : ℝ) * α') = distToNearestInt ((n : ℝ) * α) := by
    intro n
    dsimp only [α']
    split_ifs
    · have heq : (n : ℝ) * α₁ = (n : ℝ) * α + (((-(n : ℤ) * ⌊α⌋ : ℤ)) : ℝ) := by
        change (n : ℝ) * (α - (⌊α⌋ : ℝ)) = _
        push_cast; ring
      rw [heq, distToNearestInt_add_int]
    · have heq : (n : ℝ) * (1 - α₁) =
          -((n : ℝ) * α) + ((((n : ℤ) * (⌊α⌋ + 1) : ℤ)) : ℝ) := by
        change (n : ℝ) * (1 - (α - (⌊α⌋ : ℝ))) = _
        push_cast; ring
      rw [heq, distToNearestInt_add_int, distToNearestInt_neg]
  have hba' : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, ε ≤ (n : ℝ) * distToNearestInt ((n : ℝ) * α') := by
    obtain ⟨ε, hε, hev⟩ := hba
    refine ⟨ε, hε, hev.mono fun n hn => ?_⟩
    rwa [hdist_eq n]
  have hfun_eq : (fun (n : ℕ) ↦ (n : ℝ) * padicNorm p n * distToNearestInt ((n : ℝ) * α)) =
      (fun (n : ℕ) ↦ (n : ℝ) * padicNorm p n * distToNearestInt ((n : ℝ) * α')) := by
    funext n
    rw [hdist_eq n]
  rw [hfun_eq]
  by_cases hquad : ∃ a b c : ℤ, a ≠ 0 ∧ (a : ℝ) * α' ^ 2 + (b : ℝ) * α' + (c : ℝ) = 0
  · exact h1 α' p hp hα'_pos hα'_lt hba' hquad
  · by_cases horb : ∃ q : ℕ, 1 ≤ q ∧ ∀ δ : ℝ, 0 < δ → ∀ K : ℕ,
        ∃ k : ℕ, K ≤ k ∧ distToNearestInt (((p ^ k * q : ℕ) : ℝ) * α') < δ
    · exact h2 α' p hp hα'_pos hα'_lt hba' horb
    · exact h3 α' p hp hα'_pos hα'_lt hba' hquad horb

end OMA.R_LittlewoodConjecture_padic_littlewood_conjecture_R1_H2_R2
