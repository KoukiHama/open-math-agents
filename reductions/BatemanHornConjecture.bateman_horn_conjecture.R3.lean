import FormalConjectures.Wikipedia.BatemanHornConjecture
import Mathlib

-- Reduction BatemanHornConjecture.bateman_horn_conjecture.R3 of BatemanHornConjecture.bateman_horn_conjecture
-- Credit: @Zauberio

/-!
# Quantitative `ε`-Asymptotic Form of the Bateman–Horn Conjecture
-/

namespace OMA.R_BatemanHornConjecture_bateman_horn_conjecture_R3

open BatemanHornConjecture Polynomial Asymptotics Filter Topology

/-- Quantitative `∀ ε > 0` error-bound formulation of Bateman–Horn. -/
def H1 : Prop :=
  ∀ (polys : Finset ℤ[X]),
    polys.Nonempty →
    (∀ f ∈ polys, BunyakovskyCondition f) →
    SchinzelCondition polys →
    ∃ C : ℝ, 0 < C ∧ Tendsto (BatemanHornPartialProduct polys) atTop (𝓝 C) ∧
      ∀ ε > (0 : ℝ), ∀ᶠ x : ℝ in atTop,
        |(CountSimultaneousPrimes polys x : ℝ) -
          C / DegreesProduct polys * x / (Real.log x) ^ polys.card| ≤
          ε * |C / DegreesProduct polys * x / (Real.log x) ^ polys.card|

/-- Bridge from quantitative `∀ ε > 0` relative error bounds to `Asymptotics.IsEquivalent` over `ℝ`. -/
def H2 : Prop :=
  ∀ (f g : ℝ → ℝ),
    (∀ ε > (0 : ℝ), ∀ᶠ x : ℝ in atTop, |f x - g x| ≤ ε * |g x|) → f ~[atTop] g

theorem main : H1 → H2 → type_of% @BatemanHornConjecture.bateman_horn_conjecture := by
  intro h1 h2 polys hne hirr hsch
  obtain ⟨C, hC, hT, hErr⟩ := h1 polys hne hirr hsch
  exact ⟨C, hC, hT, h2 _ _ hErr⟩

end OMA.R_BatemanHornConjecture_bateman_horn_conjecture_R3
