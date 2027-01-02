-- corrects: oeis-a187430-c2
import Mathlib

/-!
OEIS A187430, https://oeis.org/A187430 (offset 0: `1, 0, 2, 2, 11, 24, 93, 272, 971, ...`):
Number of nonnegative walks of `n` steps with step sizes `1` and `2`, starting and ending at `0`.

The OEIS conjecture states:
`1 + Sum_{n>=0} a(n) * (-1)^n * x^(n+1) / (1 - x)^(2*n+2) = C(x)`,
where `C(x)` is the generating function of the Catalan numbers (OEIS A000108).

This edition corrects `oeis-a187430-c2`, which only asserted support and top-diagonal properties
of the walk table together with a finite check of the transformed coefficients through degree 8
(`m : Fin 9`), omitting the conjectured identity for all higher degrees. Here `a n` is defined
directly as the number of nonnegative walks of `n` steps with step sizes `1` and `2` starting and
ending at `0` (represented by their height sequences `p : Fin (n + 1) → ℕ`), and `main` states
the full formal power series identity in `ℚ⟦X⟧` for all degrees:
`1 + (X / (1 - X)^2) * A(-X / (1 - X)^2) = C(X)`,
where `A(X) = ∑_{n≥0} a(n) X^n` and `C(X) = ∑_{n≥0} catalan(n) X^n`. Since the `n`-th term of
`(X / (1 - X)^2) * A(-X / (1 - X)^2)` is `a(n) * (-1)^n * X^(n+1) / (1 - X)^(2n+2)`, this
matches the conjectured identity term-for-term.
-/

namespace OMA.S_oeis_a187430_c3

open PowerSeries

/-- A nonnegative walk of `n` steps with step sizes `1` and `2`, starting and ending at `0`,
represented by its sequence of heights `p : Fin (n + 1) → ℕ`. -/
def IsNonnegWalk (n : ℕ) (p : Fin (n + 1) → ℕ) : Prop :=
  p 0 = 0 ∧ p (Fin.last n) = 0 ∧
  ∀ i : Fin n,
    p i.succ = p i.castSucc + 1 ∨
    p i.succ = p i.castSucc + 2 ∨
    p i.castSucc = p i.succ + 1 ∨
    p i.castSucc = p i.succ + 2

/-- OEIS A187430: the number of nonnegative walks of `n` steps with step sizes `1` and `2`,
starting and ending at `0`. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card { p : Fin (n + 1) → ℕ // IsNonnegWalk n p }

/-- Full formal power series conjecture for OEIS A187430:
`1 + ∑_{n ≥ 0} a(n) (-1)^n X^(n+1) / (1 - X)^(2n+2) = C(X)` in `ℚ⟦X⟧`,
where `C(X) = ∑_{n ≥ 0} catalan(n) X^n` is the Catalan generating function (A000108). -/
theorem main :
    1 + (X * ((1 - X : ℚ⟦X⟧)⁻¹) ^ 2) *
      PowerSeries.subst (-(X * ((1 - X : ℚ⟦X⟧)⁻¹) ^ 2))
        (PowerSeries.mk fun n => (a n : ℚ)) =
    PowerSeries.mk fun n => (catalan n : ℚ) := by
  sorry

end OMA.S_oeis_a187430_c3
