import OMAReductions.R_ComplexityTheory_P_eq_BPP_R3
import Mathlib

-- Reduction ComplexityTheory.P_eq_BPP.R3.H2.R3 of step ComplexityTheory.P_eq_BPP.R3.H2
-- Credit: @Zauberio

/-!
# Arbitrary Inverse-Polynomial `∀ k, (|x| + 2)^k`-Fooling Nisan–Wigderson PRGs
-/

namespace OMA.R_ComplexityTheory_P_eq_BPP_R3_H2_R3

/-- Existence of `< 1 / (|x| + 2)^k`-fooling polynomial-time PRGs for every degree `k : ℕ`. -/
def H1 : Prop :=
  ∀ (p : Polynomial ℕ) (V : (List Bool × List Bool) → Bool),
    ComplexityTheory.IsPolyTime V →
    ∀ k : ℕ, ∃ (q : Polynomial ℕ) (G : (List Bool × ℕ) → List Bool),
      ComplexityTheory.IsPolyTime G ∧
      ∀ x : List Bool,
        0 < q.eval x.length ∧
        (∀ i < q.eval x.length,
          (G (List.replicate x.length true, i)).length = p.eval x.length) ∧
        ((x.length : ℤ) + 2) ^ k * |((2 ^ p.eval x.length : ℤ) *
            (((Finset.range (q.eval x.length)).filter
              fun i => V (x, G (List.replicate x.length true, i)) = true).card : ℤ) -
          ((q.eval x.length : ℕ) : ℤ) *
            ((Finset.univ.filter
              fun r : Fin (p.eval x.length) → Bool => V (x, List.ofFn r) = true).card : ℤ))| <
          ((q.eval x.length : ℕ) : ℤ) * (2 ^ p.eval x.length : ℤ)

/-- Integer degree dominance: `∃ k, ∀ n a b, 0 ≤ a → (n + 2)^k * a < b → 6 * a < b`. -/
def H2 : Prop :=
  ∃ k : ℕ, ∀ (n : ℕ) (a b : ℤ), 0 ≤ a → ((n : ℤ) + 2) ^ k * a < b → 6 * a < b

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_eq_BPP_R3.H2 := by
  rintro hPRG ⟨k, hk⟩ p V hV
  obtain ⟨q, G, hG, hx⟩ := hPRG p V hV k
  refine ⟨q, G, hG, fun x => ?_⟩
  obtain ⟨hpos, hlen, herr⟩ := hx x
  exact ⟨hpos, hlen, hk x.length _ _ (abs_nonneg _) herr⟩

end OMA.R_ComplexityTheory_P_eq_BPP_R3_H2_R3
