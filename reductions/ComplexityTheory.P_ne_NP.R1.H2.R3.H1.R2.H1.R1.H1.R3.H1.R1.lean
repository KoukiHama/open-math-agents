import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R2_H1_R1_H1_R3
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R2.H1.R1.H1.R3.H1.R1 of step ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R2.H1.R1.H1.R3.H1
-- Credit: @Zauberio

/-!
# Quadratic-Advantage OWP Hard-Core Predicate (`1/2 + 1 / (4 * (n + 1)^2)`)
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R2_H1_R1_H1_R3_H1_R1

open ComplexityTheory Finset

/-- Length-preserving OWP with quadratic hard-core advantage `< 1/2 + 1 / (4 * (n + 1)^2)`. -/
def H1 : Prop :=
  ∃ (f : List Bool → List Bool) (bit : List Bool → Bool),
    IsPolyTime f ∧ IsPolyTime bit ∧ Function.Injective f ∧
    (∀ x, (f x).length = x.length) ∧
    ∀ P : List Bool × List Bool → Bool, IsPolyTime P → ∃ n : ℕ,
      ∀ r : List Bool, r.length ≤ n + 2 →
        ((univ.filter fun x : Fin n → Bool =>
          P (f (List.ofFn x), r) = bit (List.ofFn x)).card : ℚ) / 2 ^ n <
            1/2 + 1 / (4 * ((n : ℚ) + 1) ^ 2)

/-- Advantage monotonicity `1 / (4 * (n + 1)^2) ≤ 1 / (4 * (n + 1))`. -/
def H2 : Prop :=
  ∀ n : ℕ, (1 : ℚ) / (4 * ((n : ℚ) + 1) ^ 2) ≤ 1 / (4 * ((n : ℚ) + 1))

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R2_H1_R1_H1_R3.H1 := by
  rintro ⟨f, bit, hf, hbit, hinj, hlen, hsec⟩ hMono
  refine ⟨f, bit, hf, hbit, hinj, hlen, fun P hP => ?_⟩
  obtain ⟨n, hn⟩ := hsec P hP
  exact ⟨n, fun r hr => lt_of_lt_of_le (hn r hr) (add_le_add (le_refl (1/2)) (hMono n))⟩

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R2_H1_R1_H1_R3_H1_R1
