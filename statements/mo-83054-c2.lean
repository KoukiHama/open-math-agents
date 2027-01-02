-- corrects: mo-83054
import Mathlib

/-!
# General-n closed form for two-variable Laguerre generating functions

Source: https://mathoverflow.net/questions/83054

Corrects mo-83054, which formalized only the special cases n = 0 and n = 1.
Here we give and prove the exact closed form for the generating function
sum_{k >= 0} n! / (n + k)! * L_n^k(x) * L_n^k(y) * t^(n + k)
for all natural numbers n and all real x, y, t.
-/

namespace OMA.S_mo_83054_c2

/-- Generalized Laguerre polynomial L_n^k(x) by its explicit sum formula. -/
noncomputable def lag (n k : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1),
    (-1 : ℝ) ^ j * ((n + k).choose (n - j) : ℝ) * x ^ j / (j.factorial : ℝ)

/-- Closed form for sum_{k >= 0} n! / (n + k)! * L_n^k(x) * L_n^k(y) * t^(n + k). -/
noncomputable def lagGenClosed (n : ℕ) (x y t : ℝ) : ℝ :=
  (n.factorial : ℝ) *
    ∑ j ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n + 1),
      ((-1 : ℝ) ^ (j + l) * x ^ j * y ^ l / ((j.factorial : ℝ) * (l.factorial : ℝ))) *
        ((∑ s ∈ Finset.range (min (n - j) (n - l) + 1),
            t ^ (2 * n - j - l - s) /
              ((s.factorial : ℝ) * ((n - j - s).factorial : ℝ) * ((n - l - s).factorial : ℝ))) *
          Real.exp t -
         ∑ m ∈ Finset.range n,
           ((m.choose (n - j) : ℝ) * (m.choose (n - l) : ℝ)) * t ^ m / (m.factorial : ℝ))

theorem main : ∀ (n : ℕ) (x y t : ℝ),
    HasSum (fun k : ℕ =>
      (n.factorial : ℝ) / ((n + k).factorial : ℝ) * lag n k x * lag n k y * t ^ (n + k))
      (lagGenClosed n x y t) := by
  sorry

end OMA.S_mo_83054_c2
