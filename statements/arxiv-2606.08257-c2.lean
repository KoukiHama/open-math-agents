-- corrects: arxiv-2606.08257
import Mathlib

/-!
Infinity-harmonic functions in the plane: Regularity by injectivity, https://arxiv.org/abs/2606.08257 (Karl K. Brustad)
Credit: @pankajarm

Question: "a long standing conjecture that the ∞-harmonic functions in the plane have a 1/3-Hölder continuous gradient",
where `u` is ∞-harmonic if `u_x² u_xx + 2 u_x u_y u_xy + u_y² u_yy = 0` in the viscosity sense.

Partial answer: the conjecture holds for functions with separated variables. `main` says: let `I`, `J` be nonempty open
intervals (possibly unbounded) and let `f`, `g` be differentiable on `I`, `J`. If `u(x, y) = f(x) + g(y)` is a viscosity solution on
`I × J`, then there are constants `c, d, e` with `(u_x)³ = 3cx + d` and `(u_y)³ = -3cy + e` on `I × J`, and both components
of the gradient are 1/3-Hölder on all of `I × J` with one constant. No injectivity or non-vanishing of the gradient is
assumed (the theorem of the paper needs a non-vanishing gradient and a quantitative form of injectivity, but no
separation of variables).
The conjecture for solutions that do not separate is not covered. Differentiability is a hypothesis
here; it costs nothing in principle, since planar solutions are known to be `C¹`. Aronsson's `x^{4/3} - y^{4/3}` has the separated form; that it is a
solution is not proved here. We did not check whether this case is in the literature.

Modelling: functions of the plane are curried, `u x y`; `dx`, `dy` are partial derivatives. Test functions are `C²` at the
point of contact and touch from above (local maximum of `u - φ`) or from below (local minimum). Distances in the Hölder
estimate are in the sup norm of `ℝ × ℝ`.
The parent stated Lemma 2.1 of the paper, on inverses of gradients, without the equation or the conjecture.
-/

namespace OMA.S_arxiv_2606_08257_c2

/-- Partial derivatives of a function of the plane. -/
noncomputable def dx (u : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ := deriv (fun s => u s y) x
noncomputable def dy (u : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ := deriv (fun s => u x s) y

/-- The ∞-Laplace operator `φ_x² φ_xx + 2 φ_x φ_y φ_xy + φ_y² φ_yy`. -/
noncomputable def infLaplace (φ : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  dx φ x y ^ 2 * dx (dx φ) x y + 2 * dx φ x y * dy φ x y * dy (dx φ) x y +
    dy φ x y ^ 2 * dy (dy φ) x y

/-- `u` is ∞-harmonic in `Ω`: a continuous viscosity solution of `Δ_∞ u = 0`. -/
def InfHarmonicOn (u : ℝ → ℝ → ℝ) (Ω : Set (ℝ × ℝ)) : Prop :=
  ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) Ω ∧
  ∀ x y, (x, y) ∈ Ω → ∀ φ : ℝ → ℝ → ℝ, ContDiffAt ℝ 2 (fun p : ℝ × ℝ => φ p.1 p.2) (x, y) →
    (IsLocalMax (fun p : ℝ × ℝ => u p.1 p.2 - φ p.1 p.2) (x, y) → 0 ≤ infLaplace φ x y) ∧
    (IsLocalMin (fun p : ℝ × ℝ => u p.1 p.2 - φ p.1 p.2) (x, y) → infLaplace φ x y ≤ 0)

theorem main :
    ∀ (I J : Set ℝ), IsOpen I → I.OrdConnected → I.Nonempty →
      IsOpen J → J.OrdConnected → J.Nonempty →
    ∀ f g : ℝ → ℝ, DifferentiableOn ℝ f I → DifferentiableOn ℝ g J →
    let u : ℝ → ℝ → ℝ := fun x y => f x + g y
    InfHarmonicOn u (I ×ˢ J) →
      (∃ c d e : ℝ, ∀ p ∈ I ×ˢ J,
        dx u p.1 p.2 ^ 3 = 3 * c * p.1 + d ∧ dy u p.1 p.2 ^ 3 = -3 * c * p.2 + e) ∧
      (∃ C : ℝ, ∀ p ∈ I ×ˢ J, ∀ q ∈ I ×ˢ J,
        |dx u p.1 p.2 - dx u q.1 q.2| ≤ C * ‖p - q‖ ^ (1 / 3 : ℝ) ∧
        |dy u p.1 p.2 - dy u q.1 q.2| ≤ C * ‖p - q‖ ^ (1 / 3 : ℝ)) := by sorry

end OMA.S_arxiv_2606_08257_c2
