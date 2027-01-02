-- corrects: arxiv-1909.08360
import Mathlib

/-!
# Damped and inviscid Boussinesq equations: an explicit smooth solution of infinite energy that blows up, with a threshold

Source: https://arxiv.org/abs/1909.08360 (Jinlu Li, Xing Wu and Weipeng Zhu, September 2019)
Credit: @pankajarm

## The question
Abstract: 'The global regularity problem concerning the inviscid Boussinesq equations remains an open problem. In an attempt to
understand this problem, we examine the damped Boussinesq equations and study how damping affects the regularity of solutions.'
The system is u_t + u·∇u + ν u + ∇p = θ e_2, θ_t + u·∇θ + λ θ = 0, div u = 0; the inviscid case is ν = λ = 0. The introduction asks
'whether or nor' the damped system 'possesses a global solution without the smallness assumption'.

## What is stated
This is a PARTIAL result, for data of INFINITE energy on the plane. For a > 0 take the smooth initial data
  u(0) = (2 a sin x, -2 a y cos x), θ(0) = -2 a^2 y (1 + cos x),
which are 2π-periodic in x and grow linearly in y.
1. Inviscid case ν = λ = 0: for every a > 0 there is a smooth solution on 0 ≤ t < 1/a with these data, and the derivative of u_1 in
   x at the origin tends to +∞ as t tends to 1/a. So blow-up happens for every amplitude a > 0, however small.
2. Damped case ν > 0, λ = 2ν, with a > ν: the same with the blow-up time log(a / (a - ν)) / ν.
3. Damped case ν > 0, λ = 2ν, with 0 < a ≤ ν: there is a smooth solution for all t ≥ 0 with these data, and for all t ≥ 0 one has
   |u_1| ≤ 2a, |u_2| ≤ 2a |y| and |θ| ≤ 4a^2 |y|.
The solutions are also 2π-periodic in x, and u_2 and θ vanish on the line y = 0. Here λ is the damping rate of θ.
Not covered: data of finite energy or data that decay or are bounded, which is the usual and still open form of the global
regularity problem; damping rates with λ ≠ 2ν; uniqueness of the solutions, which is not claimed (no condition at infinity is imposed, and the
pressure of these solutions grows quadratically in y).

## How it is settled
The solution is u = (2A sin x, -2A y cos x), θ = -2A^2 y (1 + cos x), p = A^2 (2 cos x - 2 sin^2 x - 3y^2) where A(t) solves
A' = A^2 - ν A with A(0) = a. This equation has an explicit solution; it blows up exactly when a > ν.

## Earlier work
Blow-up for infinite energy solutions in stagnation point form is known for these equations (Sarria and Wu studied it for the
inviscid 2D Boussinesq system); no priority is claimed here. The parent statement is the solution of a scalar linear
differential equation from Section 3 of the paper. Review issue 267010 by CydeWeys.
-/

namespace OMA.S_arxiv_1909_08360_c2

open Set Filter Topology

/-- `(u₁, u₂)`, `p`, `θ`, as functions of `t`, `x`, `y`, are smooth on `I × ℝ²` and solve the two-dimensional Boussinesq system with
damping rates `ν` for the velocity and `lam` for the temperature, for all times in `I`. -/
def IsSolution (ν lam : ℝ) (I : Set ℝ) (u₁ u₂ p θ : ℝ → ℝ → ℝ → ℝ) : Prop :=
  (∀ g ∈ ({u₁, u₂, p, θ} : Set (ℝ → ℝ → ℝ → ℝ)),
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ × ℝ => g z.1 z.2.1 z.2.2) (I ×ˢ univ)) ∧
  ∀ t ∈ I, ∀ x y : ℝ,
    derivWithin (fun s => u₁ s x y) I t + u₁ t x y * deriv (fun s => u₁ t s y) x + u₂ t x y * deriv (fun s => u₁ t x s) y
      + ν * u₁ t x y + deriv (fun s => p t s y) x = 0 ∧
    derivWithin (fun s => u₂ s x y) I t + u₁ t x y * deriv (fun s => u₂ t s y) x + u₂ t x y * deriv (fun s => u₂ t x s) y
      + ν * u₂ t x y + deriv (fun s => p t x s) y = θ t x y ∧
    derivWithin (fun s => θ s x y) I t + u₁ t x y * deriv (fun s => θ t s y) x + u₂ t x y * deriv (fun s => θ t x s) y
      + lam * θ t x y = 0 ∧
    deriv (fun s => u₁ t s y) x + deriv (fun s => u₂ t x s) y = 0

/-- The initial data of amplitude `a`. -/
def HasData (a : ℝ) (u₁ u₂ θ : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, u₁ 0 x y = 2 * a * Real.sin x ∧ u₂ 0 x y = -2 * a * y * Real.cos x ∧
    θ 0 x y = -2 * a ^ 2 * y * (1 + Real.cos x)

/-- Periodicity in `x`, and no flow through the line `y = 0`, on which also the temperature is `0`. -/
def Strip (I : Set ℝ) (u₁ u₂ p θ : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ t ∈ I, ∀ x y : ℝ, u₁ t (x + 2 * Real.pi) y = u₁ t x y ∧ u₂ t (x + 2 * Real.pi) y = u₂ t x y ∧
    p t (x + 2 * Real.pi) y = p t x y ∧ θ t (x + 2 * Real.pi) y = θ t x y ∧ u₂ t x 0 = 0 ∧ θ t x 0 = 0

theorem main :
    (∀ a : ℝ, 0 < a → ∃ u₁ u₂ p θ : ℝ → ℝ → ℝ → ℝ,
      IsSolution 0 0 (Ico 0 (1 / a)) u₁ u₂ p θ ∧ HasData a u₁ u₂ θ ∧ Strip (Ico 0 (1 / a)) u₁ u₂ p θ ∧
      Tendsto (fun t => deriv (fun s => u₁ t s 0) 0) (𝓝[<] (1 / a)) atTop) ∧
    (∀ ν a : ℝ, 0 < ν → ν < a → 0 < Real.log (a / (a - ν)) / ν ∧ ∃ u₁ u₂ p θ : ℝ → ℝ → ℝ → ℝ,
      IsSolution ν (2 * ν) (Ico 0 (Real.log (a / (a - ν)) / ν)) u₁ u₂ p θ ∧ HasData a u₁ u₂ θ ∧
      Strip (Ico 0 (Real.log (a / (a - ν)) / ν)) u₁ u₂ p θ ∧
      Tendsto (fun t => deriv (fun s => u₁ t s 0) 0) (𝓝[<] (Real.log (a / (a - ν)) / ν)) atTop) ∧
    (∀ ν a : ℝ, 0 < a → a ≤ ν → ∃ u₁ u₂ p θ : ℝ → ℝ → ℝ → ℝ,
      IsSolution ν (2 * ν) (Ici 0) u₁ u₂ p θ ∧ HasData a u₁ u₂ θ ∧ Strip (Ici 0) u₁ u₂ p θ ∧
      ∀ t : ℝ, 0 ≤ t → ∀ x y : ℝ, |u₁ t x y| ≤ 2 * a ∧ |u₂ t x y| ≤ 2 * a * |y| ∧ |θ t x y| ≤ 4 * a ^ 2 * |y|) := by
  sorry

end OMA.S_arxiv_1909_08360_c2
