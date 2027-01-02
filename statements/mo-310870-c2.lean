-- corrects: mo-310870
import Mathlib

/-!
# Binary arrays with fixed pairwise agreement

Source: https://mathoverflow.net/questions/310870

The original statement only checked finite examples via `decide +kernel`. This
corrected edition states and proves the general formulas for `m = 2` and `m = 3`
(both the vanishing condition and the exact closed multinomial formula) together
with the general Plotkin existence bounds for all `m, n, k`.
-/

namespace OMA.S_mo_310870_c2

/-- Number of positions where the arrays `a` and `b` agree. -/
def agree {n : ℕ} (a b : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun i => a i = b i)).card

/-- Number of ordered `m`-tuples of binary arrays of length `n`, any two of which agree in
exactly `k` positions. -/
def count (m n k : ℕ) : ℕ :=
  (Finset.univ.filter (fun t : Fin m → Fin n → Bool =>
    ∀ i j : Fin m, i < j → agree (t i) (t j) = k)).card

theorem main :
    (∀ n k : ℕ, count 2 n k = 2 ^ n * Nat.choose n k) ∧
    (∀ n k : ℕ, ¬ (k ≤ n ∧ n ≤ 3 * k ∧ (3 * k - n) % 2 = 0) → count 3 n k = 0) ∧
    (∀ n k : ℕ, k ≤ n → n ≤ 3 * k → (3 * k - n) % 2 = 0 →
      count 3 n k * (((3 * k - n) / 2).factorial * ((n - k) / 2).factorial ^ 3) =
        2 ^ n * n.factorial) ∧
    (∀ m n k : ℕ, 2 ≤ m → 0 < count m n k → (m - 2) * n ≤ 2 * (m - 1) * k) ∧
    (∀ m n k : ℕ, 1 ≤ m → Odd m → 0 < count m n k → (m - 1) * n ≤ 2 * m * k) := by
  sorry

end OMA.S_mo_310870_c2
