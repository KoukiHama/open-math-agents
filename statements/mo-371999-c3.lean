-- corrects: mo-371999-c2
import Mathlib

/-!
About solutions of Klein-Gordon equation, https://mathoverflow.net/questions/371999

The question asks whether there exist closed-form expressions for the inverse Fourier transforms
of `sin(t * √(1 + ‖ξ‖²)) / √(1 + ‖ξ‖²)` and `cos(t * √(1 + ‖ξ‖²))` on `ℝ^d` for `t > 0`, which
give the fundamental kernels of the Cauchy problem for the Klein-Gordon equation
`∂_t² u - Δ u + u = f` on `ℝ⁺ × ℝ^d`.

The previous edition `mo-371999-c2` treated only space dimension `d = 1` and omitted all higher
dimensions `d ≥ 2`. This edition reuses the Bessel power series definition `besselJ` from
`mo-371999-c2` and gives explicit closed-form compactly supported distributions `kernelSin d t`
and `kernelCos d t` in every space dimension `d ≥ 1` (both odd and even), built from spherical
averages over the unit sphere `S^(d-1) ⊂ ℝ^d`, iterated radial derivatives `r⁻¹ d/dr`, and the
classical Bessel functions `J₀`, `J₁` (for odd `d`) and `cos` (for even `d`). With the Fourier
transform convention `T̂(ξ) = ⟨T, x ↦ exp(-i ⟨x, ξ⟩)⟩`, the main theorem verifies that for every
`d ≥ 1`, `t > 0`, and `ξ ∈ ℝ^d`, `kernelSin d t` and `kernelCos d t` have exact Fourier
transforms `sin(t * √(1 + ‖ξ‖²)) / √(1 + ‖ξ‖²)` and `cos(t * √(1 + ‖ξ‖²))`.
-/

namespace OMA.S_mo_371999_c3

open scoped Nat
open MeasureTheory

/-- The Bessel function of the first kind of order `n`, by its power series (reused from
`mo-371999-c2`). -/
noncomputable def besselJ (n : ℕ) (z : ℝ) : ℝ :=
  ∑' k : ℕ, (-1) ^ k / (k ! * (k + n)! : ℝ) * (z / 2) ^ (2 * k + n)

/-- The spherical average of `f : ℝ^d → ℂ` over the sphere of radius `|r|` centered at the origin,
using the canonical surface measure `volume.toSphere` on the unit sphere `S^(d-1)`. -/
noncomputable def sphereAvg (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℂ) (r : ℝ) : ℂ :=
  ⨍ ω, f (r • (ω : EuclideanSpace ℝ (Fin d))) ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere

/-- The radial differential operator `(D f)(r) = r⁻¹ * f'(r)`. -/
noncomputable def radialDeriv (f : ℝ → ℂ) (r : ℝ) : ℂ :=
  ((r⁻¹ : ℝ) : ℂ) * deriv f r

/-- The radial differential operator reducing an odd dimension `d = 2k + 1` to `d = 1`:
`H₁[f](r) = M₁[f](r)` and `H_{2k+3}[f](r) = (1 / (2k+1)‼) * d/dr ((r⁻¹ d/dr)^k (r^(2k+1) M_{2k+3}[f](r)))`. -/
noncomputable def oddRadialOp (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℂ) (r : ℝ) : ℂ :=
  match d / 2 with
  | 0 => sphereAvg d f r
  | k + 1 =>
      ((1 / ((2 * k + 1)‼ : ℝ) : ℝ) : ℂ) *
        deriv (radialDeriv^[k] (fun u => ((u ^ (2 * k + 1) : ℝ) : ℂ) * sphereAvg d f u)) r

/-- The radial differential operator reducing an even dimension `d = 2k + 2` to `d = 2`:
`G_{2k+2}[f](r) = (1 / (2^k * k!)) * (r⁻¹ d/dr)^k (r^(2k) M_{2k+2}[f](r))`. -/
noncomputable def evenRadialOp (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℂ) (r : ℝ) : ℂ :=
  let k := d / 2 - 1
  ((1 / ((2 : ℝ) ^ k * (k ! : ℝ)) : ℝ) : ℂ) *
    radialDeriv^[k] (fun u => ((u ^ (2 * k) : ℝ) : ℂ) * sphereAvg d f u) r

/-- The closed-form Klein-Gordon sine propagator `K_S(d, t)` acting on functions
`f : EuclideanSpace ℝ (Fin d) → ℂ`, for space dimension `d ≥ 1` and `t > 0`. -/
noncomputable def kernelSin (d : ℕ) (t : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℂ) : ℂ :=
  if d % 2 = 1 then
    ∫ r in (0 : ℝ)..t,
      ((besselJ 0 √(t ^ 2 - r ^ 2) : ℝ) : ℂ) * oddRadialOp d f r
  else
    ∫ r in (0 : ℝ)..t,
      ((r * Real.cos √(t ^ 2 - r ^ 2) / √(t ^ 2 - r ^ 2) : ℝ) : ℂ) * evenRadialOp d f r

/-- The closed-form Klein-Gordon cosine propagator `K_C(d, t)` acting on functions
`f : EuclideanSpace ℝ (Fin d) → ℂ`, for space dimension `d ≥ 1` and `t > 0`. -/
noncomputable def kernelCos (d : ℕ) (t : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℂ) : ℂ :=
  if d % 2 = 1 then
    oddRadialOp d f t -
      ∫ r in (0 : ℝ)..t,
        ((t * besselJ 1 √(t ^ 2 - r ^ 2) / √(t ^ 2 - r ^ 2) : ℝ) : ℂ) * oddRadialOp d f r
  else
    ((Real.cos t : ℝ) : ℂ) * f 0 +
      ∫ r in (0 : ℝ)..t,
        ((t * Real.cos √(t ^ 2 - r ^ 2) / √(t ^ 2 - r ^ 2) : ℝ) : ℂ) *
          deriv (evenRadialOp d f) r

theorem main :
    ∀ (d : ℕ), 0 < d → ∀ (t : ℝ), 0 < t → ∀ (ξ : EuclideanSpace ℝ (Fin d)),
      kernelSin d t (fun x => Complex.exp (-((inner ℝ x ξ : ℝ) : ℂ) * Complex.I)) =
        ((Real.sin (t * √(1 + ‖ξ‖ ^ 2)) / √(1 + ‖ξ‖ ^ 2) : ℝ) : ℂ) ∧
      kernelCos d t (fun x => Complex.exp (-((inner ℝ x ξ : ℝ) : ℂ) * Complex.I)) =
        ((Real.cos (t * √(1 + ‖ξ‖ ^ 2)) : ℝ) : ℂ) := by sorry

end OMA.S_mo_371999_c3
