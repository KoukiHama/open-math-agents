import FormalConjectures.Wikipedia.HardyLittlewood
import Mathlib

-- Reduction HardyLittlewood.first_hardy_littlewood_conjecture.R3 of HardyLittlewood.first_hardy_littlewood_conjecture
-- Credit: @Zauberio

/-!
# Quantitative `ε`-Asymptotic Form of the First Hardy–Littlewood Conjecture
-/

namespace OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R3

open HardyLittlewood Asymptotics Filter

/-- Quantitative `∀ ε > 0` error-bound formulation of First Hardy–Littlewood for offsets `m i ≥ 2` (`i ≠ 0`). -/
def H1 : Prop :=
  ∀ {k : ℕ} (m : Fin k.succ → ℕ),
    m 0 = 0 → (∀ i ≠ 0, 2 ≤ m i ∧ Even (m i)) → Function.Injective m →
    let C : ℝ :=
      2 ^ k * ∏' (q : { q : ℕ // q.Prime ∧ 3 ≤ q}),
        (1 - (Nat.numResidues q m : ℝ) / q) / (1 - 1 / q) ^ k.succ
    let π_P : ℕ → ℝ := fun n => (Nat.primeTupleCounting m n : ℝ)
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      |π_P n - C * ∫ t in (2)..n, 1 / t.log ^ k.succ| ≤
        ε * |C * ∫ t in (2)..n, 1 / t.log ^ k.succ|

/-- Nonzero even offset bound (`m i ≥ 2` for `i ≠ 0`) and `∀ ε > 0` error-to-`IsEquivalent` bridge. -/
def H2 : Prop :=
  (∀ {k : ℕ} (m : Fin k.succ → ℕ), m 0 = 0 → (∀ i ≠ 0, Even (m i)) → Function.Injective m →
    ∀ i ≠ 0, 2 ≤ m i) ∧
  (∀ (f g : ℕ → ℝ),
    (∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, |f n - g n| ≤ ε * |g n|) → f ~[atTop] g)

theorem main : H1 → H2 → type_of% @HardyLittlewood.first_hardy_littlewood_conjecture := by
  rintro h1 ⟨hOff, hEq⟩ k m hm0 hev hinj
  refine hEq _ _ (h1 m hm0 (fun i hi => ⟨hOff m hm0 hev hinj i hi, hev i hi⟩) hinj)

end OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R3
