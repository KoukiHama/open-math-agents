import OMAReductions.R_oeis_a350755_R1_H1_R2
import Mathlib

/-! Separate the smallest prime length m = 5 from m >= 7. -/

namespace OMA.R_oeis_a350755_R1_H1_R2_H2_R1

/-- Base case m = 5. -/
def H1 : Prop :=
  ∀ p t k : ℕ, p.Prime → 1 < t →
    t % 10 = 1 → t % 9 = 5 → ¬ 3 ∣ t → 0 < k →
    p = 1 + 9 * t * k → 10 ^ 5 = 1 + 9 * p * t → False

/-- Prime lengths m >= 7. -/
def H2 : Prop :=
  ∀ m p t k : ℕ, m.Prime → 7 ≤ m → p.Prime → 1 < t →
    t % (2 * m) = 1 → t % 9 = m % 9 → ¬ 3 ∣ t → 0 < k →
    p = 1 + 9 * t * k → 10 ^ m = 1 + 9 * p * t → False

theorem main : H1 → H2 → OMA.R_oeis_a350755_R1_H1_R2.H2 := by
  intro h1 h2 m p t k hm h5 hp ht hmod1 hmod9 hnd3 hk hp_eq hpow
  by_cases hm5 : m = 5
  · subst hm5
    exact h1 p t k hp ht hmod1 hmod9 hnd3 hk hp_eq hpow
  · exact h2 m p t k hm (by omega) hp ht hmod1 hmod9 hnd3 hk hp_eq hpow

end OMA.R_oeis_a350755_R1_H1_R2_H2_R1
