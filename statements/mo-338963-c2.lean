-- corrects: mo-338963
import Mathlib

/-!
Are these two combinatorially-defined sets of integers disjoint?, https://mathoverflow.net/questions/338963
Credit: @pankajarm
`degreeSet n i` is the set X_i of the question. This is a partial answer: it treats the n for which n or n - 1
is a prime power; other n are not covered. If n = p^m, then X_1 is disjoint from every X_i with 2 ≤ i and p not
dividing i - 1 (so always from X_2, and from X_3 for odd p). If n = p^m + 1 ≥ 8, then X_1 and X_2 are disjoint,
and X_2 is disjoint from every X_i with 3 ≤ i and p not dividing i - 2 (so always from X_3). The case n = p^m, i = 2
is the congruence argument of T. Amdeberhan's answer. The earlier statement clipped the indices to j ≤ 3;
here i runs over the whole range i ≤ n/2 apart from the divisibility condition.
-/

namespace OMA.S_mo_338963_c2

/-- The set X_i of the question, as a set of rational numbers. -/
def degreeSet (n i : ℕ) : Set ℚ :=
  {x | ∃ k : ℕ, i ≤ k ∧ k ≤ n - i ∧
    x = ((n : ℚ) - i + 1 - k) / ((n : ℚ) - i + 1) * n.choose k * (k - 1).choose (i - 1)}

theorem main :
    (∀ p m : ℕ, p.Prime → 0 < m → ∀ i : ℕ, 2 ≤ i → 2 * i ≤ p ^ m → ¬ p ∣ i - 1 →
      Disjoint (degreeSet (p ^ m) 1) (degreeSet (p ^ m) i)) ∧
    (∀ p m : ℕ, p.Prime → 0 < m → 8 ≤ p ^ m + 1 →
      Disjoint (degreeSet (p ^ m + 1) 1) (degreeSet (p ^ m + 1) 2) ∧
      ∀ i : ℕ, 3 ≤ i → 2 * i ≤ p ^ m + 1 → ¬ p ∣ i - 2 →
        Disjoint (degreeSet (p ^ m + 1) 2) (degreeSet (p ^ m + 1) i)) := by
  sorry

end OMA.S_mo_338963_c2
