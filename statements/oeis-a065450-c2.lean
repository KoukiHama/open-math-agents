-- corrects: oeis-a065450
import Mathlib

namespace OMA.S_oeis_a065450_c2

/-- One legal knight move on the first quadrant `ℕ × ℕ`. -/
def KnightMove (p q : ℕ × ℕ) : Prop :=
  ((p.1 + 1 = q.1 ∨ q.1 + 1 = p.1) ∧ (p.2 + 2 = q.2 ∨ q.2 + 2 = p.2)) ∨
  ((p.1 + 2 = q.1 ∨ q.1 + 2 = p.1) ∧ (p.2 + 1 = q.2 ∨ q.2 + 1 = p.2))

instance (p q : ℕ × ℕ) : Decidable (KnightMove p q) := by
  unfold KnightMove; infer_instance

/-- Reachability of `(x, y) ∈ ℕ × ℕ` from `(0, 0)` in exactly `n` knight moves. -/
def ReachableIn : ℕ → ℕ × ℕ → Prop
  | 0, p => p = (0, 0)
  | n + 1, q => ∃ p : ℕ × ℕ, ReachableIn n p ∧ KnightMove p q

/-- The finite set of squares in `ℕ × ℕ` reachable from `(0, 0)` in exactly `n` knight moves. -/
def reachableSet : ℕ → Finset (ℕ × ℕ)
  | 0 => {(0, 0)}
  | n + 1 =>
    (reachableSet n).biUnion fun p =>
      (((Finset.range (2 * (n + 1) + 1)) ×ˢ (Finset.range (2 * (n + 1) + 1))).filter
        fun q => KnightMove p q)

/-- OEIS A065450: number of squares on the first quadrant `ℕ × ℕ` reachable from `(0, 0)` in
exactly `n` knight moves. -/
def reachable (n : ℕ) : ℕ := (reachableSet n).card

/-- OEIS A047356: numbers congruent to `1` or `3` mod `7` (`1, 3, 8, 10, 15, 17, ...`). -/
def residue (i : ℕ) : ℕ := 7 * (i / 2) + if i % 2 = 0 then 1 else 3

/-- Partial sum of the first `n + 1` terms of A047356. -/
def partialSum (n : ℕ) : ℕ := ∑ i ∈ Finset.range (n + 1), residue i

/--
OEIS A065450 (`https://oeis.org/A065450`) counts the squares on the infinite quarter-chessboard
`ℕ × ℕ` reachable by a knight from `(0, 0)` in `n` moves, and records Ralf Stephan's conjecture
that for `n ≥ 4`, `a(n)` equals the partial sum of A047356 (`https://oeis.org/A047356`).
The parent statement `oeis-a065450` never defined knight moves on `ℕ × ℕ`; it hardcoded the
shell-size formula `newSquares (n + 5) = 7 * (n + 5) - 3` and proved the sum by `omega`.
This corrected edition defines knight moves on `ℕ × ℕ` directly via `KnightMove` and
`reachableSet`, and states:
1. `q ∈ reachableSet n ↔ ReachableIn n q` for all `n` and `q`.
2. Exact characterization of the reachable set for `n ≥ 3`:
   `ReachableIn n (x, y) ↔ x ≤ 2 * n ∧ y ≤ 2 * n ∧ x + y ≤ 3 * n ∧ (x + y) % 2 = n % 2`.
3. Ralf Stephan's formula `reachable n = partialSum n` for all `n ≥ 3` (in particular `n > 3`).

Not covered: the shortest-distance shell sequence A047883 separately.
Credit: Ralf Stephan (conjecture), Clark Kimberling (distance shells), @yhay81
-/
theorem main :
    (∀ n : ℕ, ∀ q : ℕ × ℕ, q ∈ reachableSet n ↔ ReachableIn n q) ∧
    (∀ n : ℕ, 3 ≤ n → ∀ x y : ℕ,
      ReachableIn n (x, y) ↔ x ≤ 2 * n ∧ y ≤ 2 * n ∧ x + y ≤ 3 * n ∧ (x + y) % 2 = n % 2) ∧
    (∀ n : ℕ, 3 ≤ n → reachable n = partialSum n) := by
  sorry

end OMA.S_oeis_a065450_c2
