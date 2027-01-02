import OMAReductions.R_ComplexityTheory_P_eq_BPP_R1
import Mathlib

-- Reduction ComplexityTheory.P_eq_BPP.R1.H1.R3 of step ComplexityTheory.P_eq_BPP.R1.H1
-- Credit: @Zauberio

/-!
# Arbitrary Inverse-Polynomial `∀ k, < 1 / (|x| + 2)^k`-Fooling PRGs (`P_eq_BPP.R1.H1`)
-/

namespace OMA.R_ComplexityTheory_P_eq_BPP_R1_H1_R3

/-- Existence of polynomial-time `< 1 / (|x| + 2)^k`-fooling PRGs for every degree `k : ℕ`. -/
def H1 : Prop :=
  ∀ (p : Polynomial ℕ) (R : (List Bool × List Bool) → Bool),
    ComplexityTheory.IsPolyTime R →
    ∀ k : ℕ, ∃ (q : Polynomial ℕ) (G : (List Bool × ℕ) → List Bool),
      ComplexityTheory.IsPolyTime G ∧
      ∀ x : List Bool,
        0 < q.eval x.length ∧
        (∀ i < q.eval x.length,
          (G (List.replicate x.length false, i)).length = p.eval x.length) ∧
        |(((Finset.range (q.eval x.length)).filter
            fun i => R (x, G (List.replicate x.length false, i)) = true).card : ℚ) /
            ((q.eval x.length : ℕ) : ℚ) -
         ((Finset.univ.filter
            fun r : Fin (p.eval x.length) → Bool => R (x, List.ofFn r) = true).card : ℚ) /
            (2 : ℚ) ^ (p.eval x.length)| < (1 : ℚ) / ((x.length : ℚ) + 2) ^ k

/-- Degree dominance: `∃ k, ∀ n : ℕ, 1 / (n + 2)^k ≤ 1 / 6`. -/
def H2 : Prop :=
  ∃ k : ℕ, ∀ n : ℕ, (1 : ℚ) / ((n : ℚ) + 2) ^ k ≤ (1 : ℚ) / 6

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_eq_BPP_R1.H1 := by
  rintro hPRG ⟨k, hk⟩ p R hR
  obtain ⟨q, G, hG, hx⟩ := hPRG p R hR k
  refine ⟨q, G, hG, fun x => ?_⟩
  obtain ⟨hpos, hlen, herr⟩ := hx x
  exact ⟨hpos, hlen, lt_of_lt_of_le herr (hk x.length)⟩

end OMA.R_ComplexityTheory_P_eq_BPP_R1_H1_R3
