-- corrects: mo-441037-c2
import Mathlib

/-!
# Existence of linear stochastic differential equation given solution

Source: https://mathoverflow.net/questions/441037

This correction completes the formalization of MathOverflow 441037, building on
the real mild-solution framework (`flow`, `innovation`, `Realizes`) introduced
in `mo-441037-c2`.

What was missing in previous editions:
- `mo-441037` only disproved strict positivity `v'(t) - 2 A(t) v(t) > 0` at a
  zero-diffusion point.
- `mo-441037-c2` gave a faithful mild-solution encoding for real linear SDEs
  `dX_t = (A(t) X_t + a(t)) dt + σ(t) dW_t` and disproved universal real
  realizability for fixed `(A, a)`, but did not characterize exact realizability
  (`v' - 2 A v ≥ 0` versus `> 0`), did not address choosing the drift `(A, a)`
  when only `(m, v)` are prescribed (such as a decreasing variance profile), and
  omitted the complex square-root question.

Full answer formalized in `main`:
1. Fixed real drift `(A, a)`, real diffusion `σ`: a continuous real diffusion
   and a continuous-path mild solution realizing `(A, a, m, v, σ)` exist on
   `[0, ∞)` if and only if `m'(t) = A(t) m(t) + a(t)` and
   `v'(t) - 2 A(t) v(t) ≥ 0` for all `t ≥ 0`.
2. Nonvanishing real diffusion (`σ(t) ≠ 0` on `[0, ∞)`): realizability holds
   if and only if `m'(t) = A(t) m(t) + a(t)` and `v'(t) - 2 A(t) v(t) > 0` for
   all `t ≥ 0`, separating `≥ 0` from `> 0`.
3. Free real drift: for every `C¹` mean `m` and strictly positive `C¹` variance
   `v` on `[0, ∞)` (including decreasing variance profiles), there exist
   continuous real `A, a, σ` with `σ > 0` realizing `(A, a, m, v, σ)`.
4. Complex square root (what succeeds): for any continuous real `(A, a)` and
   `C¹` `(m, v)` with `m' = A m + a` and `v ≥ 0` on `[0, ∞)` (even where
   `v' - 2 A v < 0`), there exist a continuous complex diffusion `σ : ℝ → ℂ`
   satisfying `σ(t)^2 = v'(t) - 2 A(t) v(t)` on `[0, ∞)` and a continuous-path
   complex Gaussian mild solution `X` driven by a real Brownian motion whose
   initial law is real `N(m(0), v(0))`, whose mean is `m(t)`, and whose
   algebraic pseudo-variance `E[(X_t - m(t))^2]` equals `v(t)` for all `t ≥ 0`.
5. Complex square root (why it fails as a real SDE or for true variance):
   (a) If a continuous-path complex mild solution with continuous `σ : ℝ → ℂ`
       and mean `m(t)` matches the true (Hermitian) variance
       `E[‖X_t - m(t)‖^2] = v(t)` for all `t ≥ 0`, then `m' = A m + a` and
       `v'(t) - 2 A(t) v(t) ≥ 0` must still hold for all `t ≥ 0`.
   (b) If it matches the algebraic pseudo-variance `E[(X_t - m(t))^2] = v(t)`
       for all `t ≥ 0` and `v'(t₀) - 2 A(t₀) v(t₀) < 0` at some `t₀ ≥ 0`, then
       there exists `t > t₀` where `Var[Im(X_t)] > 0` (so `X_t` is not a.s.
       real-valued) and the true variance strictly exceeds `v(t)`.
-/
namespace OMA.S_mo_441037_c3

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- Fundamental solution `Φ(s, t) = exp(∫_s^t A(r) dr)` of the homogeneous
linear ODE `y' = A y` (reused from `mo-441037-c2`). -/
noncomputable def flow (A : ℝ → ℝ) (s t : ℝ) : ℝ :=
  Real.exp (∫ r in s..t, A r)

/-- Real mild-solution innovation `X_t - (Φ(s, t) X_s + ∫_s^t Φ(r, t) a(r) dr)`
(reused from `mo-441037-c2`). -/
noncomputable def innovation (A a : ℝ → ℝ) {Ω : Type} (X : ℝ → Ω → ℝ)
    (s t : ℝ) (ω : Ω) : ℝ :=
  X t ω - (flow A s t * X s ω + ∫ r in s..t, flow A r t * a r)

/-- Realization of a real linear SDE `dX_t = (A(t) X_t + a(t)) dt + σ(t) dW_t`
with prescribed Gaussian marginals `N(m(t), v(t))` on `[0, ∞)` (reused from
`mo-441037-c2`). -/
def Realizes (A a m v σ : ℝ → ℝ) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℝ → Ω → ℝ) : Prop :=
  (∀ᵐ ω ∂P, ContinuousOn (fun t => X t ω) (Set.Ici 0)) ∧
  (∀ t : ℝ, 0 ≤ t → Measurable (X t) ∧ MemLp (X t) 2 P ∧
    P.map (X t) = gaussianReal (m t) (v t).toNNReal ∧
    (∫ ω, X t ω ∂P) = m t ∧ Var[X t; P] = v t) ∧
  ∀ s t : ℝ, 0 ≤ s → s ≤ t →
    P.map (innovation A a X s t) =
      gaussianReal 0 (∫ r in s..t, (flow A r t * σ r)^2).toNNReal ∧
    IndepFun (fun ω (r : Set.Icc (0 : ℝ) s) => X r.val ω)
      (innovation A a X s t) P

/-- Complex mild-solution innovation
`X_t - (Φ(s, t) X_s + ∫_s^t Φ(r, t) a(r) dr)` for real drift `(A, a)` and a
complex-valued process `X`. -/
noncomputable def innovationC (A a : ℝ → ℝ) {Ω : Type} (X : ℝ → Ω → ℂ)
    (s t : ℝ) (ω : Ω) : ℂ :=
  X t ω - ((flow A s t : ℂ) * X s ω + ((∫ r in s..t, flow A r t * a r : ℝ) : ℂ))

/-- Continuous-path complex mild solution of
`dX_t = (A(t) X_t + a(t)) dt + σ(t) dW_t` driven by a real 1D Brownian motion
`W` with real drift `(A, a)` and complex diffusion `σ : ℝ → ℂ`. Every real
linear functional `c₁ Re + c₂ Im` of the innovation `∫_s^t Φ(r, t) σ(r) dW_r`
has the exact centered Gaussian law determined by `c₁ Re σ + c₂ Im σ`, and the
innovation is independent of the joint past up to `s`. -/
def IsComplexMildSolution (A a : ℝ → ℝ) (σ : ℝ → ℂ) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℝ → Ω → ℂ) : Prop :=
  (∀ᵐ ω ∂P, ContinuousOn (fun t => X t ω) (Set.Ici 0)) ∧
  (∀ t : ℝ, 0 ≤ t → Measurable (X t) ∧ MemLp (X t) 2 P) ∧
  ∀ s t : ℝ, 0 ≤ s → s ≤ t →
    (∀ c₁ c₂ : ℝ,
      P.map (fun ω => c₁ * (innovationC A a X s t ω).re + c₂ * (innovationC A a X s t ω).im) =
        gaussianReal 0
          (∫ r in s..t, (flow A r t * (c₁ * (σ r).re + c₂ * (σ r).im))^2).toNNReal) ∧
    IndepFun (fun ω (r : Set.Icc (0 : ℝ) s) => X r.val ω)
      (innovationC A a X s t) P

theorem main :
    (∀ A a m v : ℝ → ℝ, Continuous A → Continuous a →
      ContDiff ℝ 1 m → ContDiff ℝ 1 v →
      (∀ t : ℝ, 0 ≤ t → 0 ≤ v t) →
      ((∃ σ : ℝ → ℝ, Continuous σ ∧
          ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω),
            IsProbabilityMeasure P ∧ ∃ X : ℝ → Ω → ℝ, Realizes A a m v σ P X) ↔
        (∀ t : ℝ, 0 ≤ t → deriv m t = A t * m t + a t) ∧
        (∀ t : ℝ, 0 ≤ t → 0 ≤ deriv v t - 2 * A t * v t))) ∧
    (∀ A a m v : ℝ → ℝ, Continuous A → Continuous a →
      ContDiff ℝ 1 m → ContDiff ℝ 1 v →
      (∀ t : ℝ, 0 ≤ t → 0 ≤ v t) →
      ((∃ σ : ℝ → ℝ, Continuous σ ∧ (∀ t : ℝ, 0 ≤ t → σ t ≠ 0) ∧
          ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω),
            IsProbabilityMeasure P ∧ ∃ X : ℝ → Ω → ℝ, Realizes A a m v σ P X) ↔
        (∀ t : ℝ, 0 ≤ t → deriv m t = A t * m t + a t) ∧
        (∀ t : ℝ, 0 ≤ t → 0 < deriv v t - 2 * A t * v t))) ∧
    (∀ m v : ℝ → ℝ, ContDiff ℝ 1 m → ContDiff ℝ 1 v →
      (∀ t : ℝ, 0 ≤ t → 0 < v t) →
      ∃ A a σ : ℝ → ℝ, Continuous A ∧ Continuous a ∧ Continuous σ ∧
        (∀ t : ℝ, 0 < σ t) ∧
        ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω),
          IsProbabilityMeasure P ∧ ∃ X : ℝ → Ω → ℝ, Realizes A a m v σ P X) ∧
    (∀ A a m v : ℝ → ℝ, Continuous A → Continuous a →
      ContDiff ℝ 1 m → ContDiff ℝ 1 v →
      (∀ t : ℝ, 0 ≤ t → deriv m t = A t * m t + a t) →
      (∀ t : ℝ, 0 ≤ t → 0 ≤ v t) →
      ∃ σ : ℝ → ℂ, Continuous σ ∧
        (∀ t : ℝ, 0 ≤ t → σ t ^ 2 = ((deriv v t - 2 * A t * v t : ℝ) : ℂ)) ∧
        ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω),
          IsProbabilityMeasure P ∧ ∃ X : ℝ → Ω → ℂ,
            IsComplexMildSolution A a σ P X ∧
            P.map (fun ω => (X 0 ω).re) = gaussianReal (m 0) (v 0).toNNReal ∧
            (∀ᵐ ω ∂P, (X 0 ω).im = 0) ∧
            (∀ t : ℝ, 0 ≤ t →
              HasGaussianLaw (X t) P ∧
              (∫ ω, X t ω ∂P) = (m t : ℂ) ∧
              (∫ ω, (X t ω - (m t : ℂ)) ^ 2 ∂P) = (v t : ℂ))) ∧
    (∀ A a m v : ℝ → ℝ, Continuous A → Continuous a →
      ContDiff ℝ 1 m → ContDiff ℝ 1 v →
      ∀ σ : ℝ → ℂ, Continuous σ →
      ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω),
        IsProbabilityMeasure P →
      ∀ X : ℝ → Ω → ℂ, IsComplexMildSolution A a σ P X →
      (∀ t : ℝ, 0 ≤ t → (∫ ω, X t ω ∂P) = (m t : ℂ)) →
      ((∀ t : ℝ, 0 ≤ t → (∫ ω, ‖X t ω - (m t : ℂ)‖ ^ 2 ∂P) = v t) →
        (∀ t : ℝ, 0 ≤ t → deriv m t = A t * m t + a t) ∧
        (∀ t : ℝ, 0 ≤ t → 0 ≤ deriv v t - 2 * A t * v t)) ∧
      ((∀ t : ℝ, 0 ≤ t → (∫ ω, (X t ω - (m t : ℂ)) ^ 2 ∂P) = (v t : ℂ)) →
        ∀ t₀ : ℝ, 0 ≤ t₀ → deriv v t₀ - 2 * A t₀ * v t₀ < 0 →
        ∃ t : ℝ, t₀ < t ∧
          0 < Var[fun ω => (X t ω).im; P] ∧
          ¬ (∀ᵐ ω ∂P, (X t ω).im = 0) ∧
          v t < ∫ ω, ‖X t ω - (m t : ℂ)‖ ^ 2 ∂P)) := by
  sorry

end OMA.S_mo_441037_c3
