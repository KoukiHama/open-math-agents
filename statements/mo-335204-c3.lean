-- corrects: mo-335204-c2
import Mathlib

/-!
# Exact asymptotics of the Gaussian PDF/CDF ratio in MathOverflow 335204

Original source: https://mathoverflow.net/questions/335204

This edition corrects `mo-335204-c2` in two ways:
1. It uses the symmetric index set `K_N = { k - N / 2 | k ∈ {1, ..., N - 1} }`
   (`k ∈ Finset.Ico 1 n`), matching the positive-integer convention used in the
   source post's even-N stationary-point equation and numerical regression
   (whereas `mo-335204-c2` summed over `range n`, adding an asymmetric `k = 0` endpoint).
2. Rather than only two-sided Θ bounds without constants, it proves that for every
   `N ≥ 3` a global maximizer `d_N > 0` exists, gives the exact leading asymptotics
   `d_N ~ 4 √(log N) / N` and `1 - m_N ~ 4 log N / (3 N^2)` for every sequence of
   maximizers, rules out any pure power law `c (N + 1)^(-α)` asymptotically, and
   shows that the ratios against the post's empirical regression laws
   `exp(1.4) (N + 1)^(-0.88)` and `exp(0.71) (N + 1)^(-1.81)` tend to `0`.

The proof builds on the uniform-quantizer distortion reduction formalized in `mo-335204`.
-/

namespace OMA.S_mo_335204_c3
open Finset MeasureTheory ProbabilityTheory Set Filter Real
noncomputable section

def density : ℝ → ℝ := gaussianPDFReal 0 1
def cdf (t : ℝ) : ℝ := (gaussianReal 0 1).real (Iic t)
def offset (n k : ℕ) : ℝ := (k : ℝ) - (n : ℝ) / 2
def numerator (n : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Ico 1 n, ∑ j ∈ Ico 1 n,
    density (offset n i * x) * density (offset n j * x)
def denominator (n : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Ico 1 n, ∑ j ∈ Ico 1 n,
    cdf (-(max (offset n i) (offset n j) * x)) * cdf (min (offset n i) (offset n j) * x)
def chi (n : ℕ) (x : ℝ) : ℝ := numerator n x / denominator n x

theorem main :
    (∀ n : ℕ, 3 ≤ n → ∃ d : ℝ, 0 < d ∧ ∀ x : ℝ, 0 < x → chi n x ≤ chi n d) ∧
    ∀ d : ℕ → ℝ,
      (∀ n : ℕ, 3 ≤ n → 0 < d n ∧ ∀ x : ℝ, 0 < x → chi n x ≤ chi n (d n)) →
      Tendsto (fun n : ℕ => d n / (4 * √(log n) / (n : ℝ))) atTop (nhds 1) ∧
      Tendsto (fun n : ℕ => (1 - chi n (d n)) / (4 * log n / (3 * (n : ℝ) ^ 2)))
        atTop (nhds 1) ∧
      (∀ c α : ℝ, 0 < c →
        ¬ Tendsto (fun n : ℕ => d n / (c * ((n : ℝ) + 1) ^ (-α))) atTop (nhds 1) ∧
        ¬ Tendsto (fun n : ℕ => (1 - chi n (d n)) / (c * ((n : ℝ) + 1) ^ (-α)))
          atTop (nhds 1)) ∧
      Tendsto (fun n : ℕ => d n / (exp (1.4 : ℝ) * ((n : ℝ) + 1) ^ (-(0.88 : ℝ))))
        atTop (nhds 0) ∧
      Tendsto (fun n : ℕ =>
        (1 - chi n (d n)) / (exp (0.71 : ℝ) * ((n : ℝ) + 1) ^ (-(1.81 : ℝ))))
        atTop (nhds 0) := by
  sorry

end
end OMA.S_mo_335204_c3
