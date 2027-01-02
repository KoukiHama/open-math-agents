-- corrects: arxiv-1911.03190
import Mathlib

/-!
# Gram's law: a lower bound for the number of Gram intervals with exactly one zero

Source: https://arxiv.org/abs/1911.03190 (Cătălin Hanga and Christopher Hughes, November 2019)
Credit: @pankajarm

## The question
How often does Gram's law hold? The paper says: "Given two consecutive Gram points g_M and g_{M+1}, we say that Gram's Law
holds true for [g_M, g_{M+1}) if this Gram interval contains exactly one zero of ζ(1/2 + it)", and "it has not yet been
proven whether it is also true infinitely many times, much less for a positive proportion of the time." It gives a
probabilistic model for the limiting proportion. The proportion is not determined here.

## What is stated
This is a PARTIAL result about the zeta function itself, with no random matrix assumption: the basic facts on which Gram's law
rests, and an inequality for the number of intervals that obey it. The clauses are
1. theta is the Riemann-Siegel theta function: it is continuous, vanishes at 0, and π^(-s/2) Γ(s/2) at s = 1/2 + it is its
   absolute value times e^{iθ(t)};
2. e^{iθ(t)} ζ(1/2 + it) is the real number Z(t) for every real t;
3. at a point with θ(t) = nπ, n an integer, ζ(1/2 + it) = (-1)^n Z(t);
4. if θ(a) = nπ, θ(b) = (n+1)π, a < b, and the real numbers ζ(1/2 + ia) and ζ(1/2 + ib) have the same strict sign, then
   ζ(1/2 + it) has a zero with a < t < b;
5. for Gram points g_0 < ... < g_M with consecutive indices, 2M ≤ A + 2B + C, where A is the number of the M intervals that
   contain exactly one zero (Gram's law), B is the number of intervals at whose two end points ζ(1/2 + ig) fails to have
   the same strict sign, and C is the number of zeros in [g_0, g_M).
In words, the number of intervals that obey Gram's law is at least 2M - 2B - C. It is a statement for finite M and for every
block of consecutive Gram points.

Conventions: zeros on the critical line are counted without multiplicity. A Gram point is any t with θ(t) a multiple of π;
the paper takes the one with t > 7, which is a special case. The function theta is defined by an integral, and clause 1
identifies it. That Gram points of every index exist is classical and is not proved here.
Not covered: the limiting proportion, whether it is positive, any bound for B or C, and the random matrix model of the
paper. The inequality alone does not show that Gram's law holds even once.

## How it is settled
Clauses 1 to 4 are the classical argument recalled in the first section of the paper: the functional equation and the
symmetry under complex conjugation make Z real, and the sign of Z changes between the two points. For clause 5, every
interval satisfies 2 ≤ [exactly one zero] + 2 [signs differ or vanish] + (number of zeros), since by clause 4 an interval
without a zero is counted in B; then one sums over the intervals. The inequality is elementary bookkeeping.

## Earlier work
The facts on Z and Gram points go back to Gram, Hutchinson and Titchmarsh; only the Lean proof is new. The parent
statement for this id is a finite trigonometric identity from Section 3.3 of the paper, which does not mention the zeta
function. This was reported in review issue 198797 by CydeWeys and confirmed by mradon1337 and eltociear.
-/

namespace OMA.S_arxiv_1911_03190_c2

open Complex in
/-- The Riemann-Siegel theta function, as the integral from `0` to `t` of the derivative of the
argument of `π^(-s/2) Γ(s/2)` along `s = 1/2 + i u`. The first clause of `main` says that it is the
continuous argument of `π^(-s/2) Γ(s/2)` at `s = 1/2 + i t` that vanishes at `t = 0`. -/
noncomputable def theta (t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, (logDeriv Gammaℝ (1 / 2 + u * I)).re

/-- The values of the Riemann zeta function on the critical line. -/
noncomputable def zetaLine (t : ℝ) : ℂ := riemannZeta (1 / 2 + t * Complex.I)

/-- The Hardy function `Z(t) = e^{iθ(t)} ζ(1/2 + it)`; the real part is taken only to get a real
number, and the second clause of `main` says that nothing is lost. -/
noncomputable def hardyZ (t : ℝ) : ℝ := (Complex.exp (theta t * Complex.I) * zetaLine t).re

/-- The number of different zeros of `ζ(1/2 + it)` with `a ≤ t < b`. -/
noncomputable def zeroCount (a b : ℝ) : ℕ := Set.ncard {t : ℝ | t ∈ Set.Ico a b ∧ zetaLine t = 0}

/-- `g 0 < g 1 < ... < g M` are Gram points with the consecutive indices `L, L+1, ..., L+M`. -/
def GramPoints (L : ℤ) (M : ℕ) (g : ℕ → ℝ) : Prop :=
  (∀ n < M, g n < g (n + 1)) ∧ ∀ n ≤ M, theta (g n) = (L + n) * Real.pi

theorem main :
    (Continuous theta ∧ theta 0 = 0 ∧ ∀ t : ℝ, Complex.Gammaℝ (1 / 2 + t * Complex.I) =
      ‖Complex.Gammaℝ (1 / 2 + t * Complex.I)‖ * Complex.exp (theta t * Complex.I)) ∧
    (∀ t : ℝ, Complex.exp (theta t * Complex.I) * zetaLine t = hardyZ t) ∧
    (∀ (t : ℝ) (n : ℤ), theta t = n * Real.pi →
      zetaLine t = (((-1 : ℝ) ^ n * hardyZ t : ℝ) : ℂ)) ∧
    (∀ (a b : ℝ) (n : ℤ), a < b → theta a = n * Real.pi → theta b = (n + 1) * Real.pi →
      0 < (zetaLine a).re * (zetaLine b).re → ∃ t ∈ Set.Ioo a b, zetaLine t = 0) ∧
    (∀ (L : ℤ) (M : ℕ) (g : ℕ → ℝ), GramPoints L M g →
      2 * M ≤ ((Finset.range M).filter fun n => zeroCount (g n) (g (n + 1)) = 1).card +
        2 * ((Finset.range M).filter fun n =>
          (zetaLine (g n)).re * (zetaLine (g (n + 1))).re ≤ 0).card +
        zeroCount (g 0) (g M)) := by
  sorry

end OMA.S_arxiv_1911_03190_c2
