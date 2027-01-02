-- corrects: mo-194922
import Mathlib

/-!
Analysing functions on zero-length intervals and super-small values, https://mathoverflow.net/questions/194922
Credit: @pankajarm
The question sets f*(x) = lim Re f(x h² + i h) as h → 0 and asks whether there is a more universal method.
This is a partial answer: it determines how far this method reaches for functions meromorphic at 0. Finite limits
at x = 0 and at one single x ≠ 0 exist exactly when f is a/z plus an analytic function with a real, and then
f*(x) = a x + Re g(0) for every x. So a pole of order two or more, or a nonreal residue, never has a finite profile.
For Gamma this gives x - γ, the value in the question. Whether such limits occur in the literature, essential
singularities and other magnifications than x h² + i h are not covered. The earlier statement had only the two
Gamma limits and not the question about the method.
-/

namespace OMA.S_mo_194922_c2

open Filter Topology

/-- `L` is the value f*(x) of the question: the limit of Re f(x h² + i h) as the real h ≠ 0 tends to 0. -/
def Profile (f : ℂ → ℂ) (x L : ℝ) : Prop :=
  Tendsto (fun h : ℝ => (f ((x : ℂ) * (h : ℂ) ^ 2 + Complex.I * h)).re) (𝓝[≠] 0) (𝓝 L)

/-- Near 0 and away from 0, `f` is a/z + g(z). -/
def SimplePart (f : ℂ → ℂ) (a : ℝ) (g : ℂ → ℂ) : Prop :=
  ∀ᶠ z in 𝓝[≠] (0 : ℂ), f z = (a : ℂ) / z + g z

theorem main :
    (∀ f : ℂ → ℂ, MeromorphicAt f 0 →
      (((∃ L, Profile f 0 L) ∧ ∃ x : ℝ, x ≠ 0 ∧ ∃ L, Profile f x L) ↔
        ∃ (a : ℝ) (g : ℂ → ℂ), AnalyticAt ℂ g 0 ∧ SimplePart f a g)) ∧
    (∀ (f g : ℂ → ℂ) (a : ℝ), ContinuousAt g 0 → SimplePart f a g →
      ∀ x : ℝ, Profile f x (a * x + (g 0).re)) ∧
    (∀ x : ℝ, Profile Complex.Gamma x (x - Real.eulerMascheroniConstant)) := by
  sorry

end OMA.S_mo_194922_c2
