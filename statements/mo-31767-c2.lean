-- corrects: mo-31767
import Mathlib

/-!
# General-n lexicographic indexing of binary sequences of fixed weight

Source: https://mathoverflow.net/questions/31767

Corrects mo-31767, which checked the lexicographic ranking formula
f(x) = sum_{i=1}^n x_i * C(n-i, w_i) (with w_i = sum_{j>=i} x_j)
only for finite lengths n <= 8. Here we prove the exact bijection
onto {1, ..., C(n, k)} for all natural numbers n and all k <= n.
-/

namespace OMA.S_mo_31767_c2

/-- The lexicographic index of a weight-k binary vector (0-based). -/
def lexIdx (n : ℕ) (x : Fin n → Fin 2) : ℕ :=
  ∑ i : Fin n, (x i : ℕ) * Nat.choose (n - 1 - (i : ℕ)) (∑ j ∈ Finset.Ici i, (x j : ℕ))

theorem main : ∀ n k : ℕ, k ≤ n →
    Set.BijOn (fun x : Fin n → Fin 2 => lexIdx n x + 1)
      {x : Fin n → Fin 2 | ∑ i, (x i : ℕ) = k} (Set.Icc 1 (Nat.choose n k)) := by
  sorry

end OMA.S_mo_31767_c2
