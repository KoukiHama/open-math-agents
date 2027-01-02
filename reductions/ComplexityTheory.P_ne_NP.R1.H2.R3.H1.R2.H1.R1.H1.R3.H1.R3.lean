import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R2_H1_R1_H1_R3
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R2.H1.R1.H1.R3.H1.R3 of step ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R2.H1.R1.H1.R3.H1
-- Credit: @Zauberio

/-!
# Super-Polynomial OWP Hard-Core Predicate (`∀ k, < 1/2 + 1 / (2 * (n + 1))^k`)
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R2_H1_R1_H1_R3_H1_R3

open ComplexityTheory Finset

/-- Super-polynomial OWP hard-core predicate: advantage `< 1 / (2*(n+1))^k` for every `k : ℕ`. -/
def H1 : Prop :=
  ∃ (f : List Bool → List Bool) (bit : List Bool → Bool),
    IsPolyTime f ∧ IsPolyTime bit ∧ Function.Injective f ∧
    (∀ x, (f x).length = x.length) ∧
    ∀ P : List Bool × List Bool → Bool, IsPolyTime P → ∀ k : ℕ, ∃ n : ℕ,
      ∀ r : List Bool, r.length ≤ n + 2 →
        ((univ.filter fun x : Fin n → Bool =>
          P (f (List.ofFn x), r) = bit (List.ofFn x)).card : ℚ) / 2 ^ n <
            1/2 + 1 / (2 * ((n : ℚ) + 1)) ^ k

/-- Polynomial degree dominance: `∃ k, ∀ n, 1 / (2*(n+1))^k ≤ 1 / (4*(n+1))`. -/
def H2 : Prop :=
  ∃ k : ℕ, ∀ n : ℕ, (1 : ℚ) / (2 * ((n : ℚ) + 1)) ^ k ≤ 1 / (4 * ((n : ℚ) + 1))

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R2_H1_R1_H1_R3.H1 := by
  rintro ⟨f, bit, hf, hbit, hinj, hlen, hsec⟩ ⟨k, hk⟩
  refine ⟨f, bit, hf, hbit, hinj, hlen, fun P hP => ?_⟩
  obtain ⟨n, hn⟩ := hsec P hP k
  exact ⟨n, fun r hr => lt_of_lt_of_le (hn r hr) (add_le_add (le_refl (1/2)) (hk n))⟩

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R2_H1_R1_H1_R3_H1_R3
