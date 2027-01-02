import OMAReductions.R_oeis_a368749_c2_R1

-- Reduction oeis-a368749-c2.R1.H2.R1 of step oeis-a368749-c2.R1.H2
-- Splits odd n into small odd cases n < 17 and odd n >= 17.

namespace OMA.R_oeis_a368749_c2_R1_H2_R1

/-- Small odd n < 17. -/
def H1 : Prop :=
  ∀ n : ℕ, n % 2 ≠ 0 → n < 17 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧
    (∀ r : ℕ, p < r → r < q → ¬ r.Prime) ∧
    ((Finset.Ioo p q).filter (fun m : ℕ => ¬ IsPrimePow m)).card = n

/-- Odd n >= 17. -/
def H2 : Prop :=
  ∀ n : ℕ, n % 2 ≠ 0 → 17 ≤ n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧
    (∀ r : ℕ, p < r → r < q → ¬ r.Prime) ∧
    ((Finset.Ioo p q).filter (fun m : ℕ => ¬ IsPrimePow m)).card = n

theorem main : H1 → H2 → OMA.R_oeis_a368749_c2_R1.H2 := by
  intro h1 h2 n hodd
  by_cases h : n < 17
  · exact h1 n hodd h
  · exact h2 n hodd (by omega)

end OMA.R_oeis_a368749_c2_R1_H2_R1
