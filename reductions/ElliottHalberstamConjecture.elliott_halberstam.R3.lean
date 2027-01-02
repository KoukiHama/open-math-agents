import FormalConjectures.Wikipedia.ElliottHalberstamConjecture
import Mathlib

-- Reduction ElliottHalberstamConjecture.elliott_halberstam.R3 of ElliottHalberstamConjecture.elliott_halberstam
-- Credit: @Zauberio

/-!
# Positive-Level (`1/2 ≤ θ < 1`) and Natural-Exponent (`k : ℕ`) Reduction for Elliott–Halberstam
-/

namespace OMA.R_ElliottHalberstamConjecture_elliott_halberstam_R3

open ElliottHalberstamConjecture

/-- Elliott–Halberstam restricted to levels `1/2 ≤ θ < 1` and natural log-power exponents `k : ℕ` (`1 ≤ k`). -/
def H1 : Prop :=
  ∀ (θ : ℝ), 1 / 2 ≤ θ → θ < 1 → ∀ k : ℕ, 1 ≤ k →
    ∃ C > (0 : ℝ), ∀ x : ℕ, 2 < x →
      ∑ q ∈ Finset.Icc 1 ⌊(x : ℝ) ^ θ⌋₊, E x q ≤ C * (x : ℝ) / Real.log (x : ℝ) ^ (k : ℝ)

/-- Monotonicity of level sums (`0 ≤ E x q`) and log-power denominators (`1 < Real.log x` for `x > 2`). -/
def H2 : Prop :=
  (∀ x q : ℕ, 1 ≤ q → 0 ≤ E x q) ∧
  (∀ (θ : ℝ), θ < 1 → ∃ θ' : ℝ, 1 / 2 ≤ θ' ∧ θ' < 1 ∧ θ ≤ θ') ∧
  (∀ (A : ℝ), 0 < A → ∃ k : ℕ, 1 ≤ k ∧ A ≤ (k : ℝ) ∧
    ∀ x : ℕ, 2 < x → Real.log (x : ℝ) ^ A ≤ Real.log (x : ℝ) ^ (k : ℝ) ∧ 0 < Real.log (x : ℝ) ^ A)

theorem main : H1 → H2 → type_of% @ElliottHalberstamConjecture.elliott_halberstam := by
  rintro h1 ⟨hEpos, hTh, hLog⟩ θ hθ A hA
  obtain ⟨θ', hθ'lo, hθ'hi, hθle⟩ := hTh θ hθ
  obtain ⟨k, hk1, _, hlogle⟩ := hLog A hA
  obtain ⟨C, hC, hbd⟩ := h1 θ' hθ'lo hθ'hi k hk1
  refine ⟨C, hC, fun x hx => ?_⟩
  have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (by omega : 1 ≤ x)
  have hpow : (x : ℝ) ^ θ ≤ (x : ℝ) ^ θ' := Real.rpow_le_rpow_of_exponent_le hx1 hθle
  have hfl : ⌊(x : ℝ) ^ θ⌋₊ ≤ ⌊(x : ℝ) ^ θ'⌋₊ := Nat.floor_mono hpow
  have hsub : Finset.Icc 1 ⌊(x : ℝ) ^ θ⌋₊ ⊆ Finset.Icc 1 ⌊(x : ℝ) ^ θ'⌋₊ :=
    Finset.Icc_subset_Icc_right hfl
  have hsum : ∑ q ∈ Finset.Icc 1 ⌊(x : ℝ) ^ θ⌋₊, E x q ≤
      ∑ q ∈ Finset.Icc 1 ⌊(x : ℝ) ^ θ'⌋₊, E x q :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun q hq _ => hEpos x q (Finset.mem_Icc.mp hq).1
  obtain ⟨hll, hlpos⟩ := hlogle x hx
  have hnum : 0 ≤ C * (x : ℝ) := by positivity
  have hdiv : C * (x : ℝ) / Real.log (x : ℝ) ^ (k : ℝ) ≤ C * (x : ℝ) / Real.log (x : ℝ) ^ A :=
    div_le_div_of_nonneg_left hnum hlpos hll
  exact (hsum.trans (hbd x hx)).trans hdiv

end OMA.R_ElliottHalberstamConjecture_elliott_halberstam_R3
