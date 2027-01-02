import FormalConjectures.Wikipedia.CohenLenstraHeuristics
import Mathlib.Algebra.Group.Shrink
import Mathlib

-- Reduction CohenLenstraHeuristics.cohen_lenstra_real_quadratic_p_sylow_conjecture.R3 of CohenLenstraHeuristics.cohen_lenstra_real_quadratic_p_sylow_conjecture
-- Credit: @Zauberio

/-!
# Quantitative `ε-X₀` Metric Convergence Form of Real Quadratic Cohen–Lenstra (`3 ≤ p`)
-/

namespace OMA.R_CohenLenstraHeuristics_cohen_lenstra_real_quadratic_p_sylow_conjecture_R3

open CohenLenstraHeuristics
open scoped Classical

private lemma transIso {p : ℕ} {A B : Type*} [CommGroup A] [CommGroup B] (e : A ≃* B) (d : ℤ) :
    HasQuadPSylowIso p A d → HasQuadPSylowIso p B d := by
  rintro ⟨hsf, hne, P, ⟨eP⟩⟩
  exact ⟨hsf, hne, P, ⟨eP.trans e⟩⟩

/-- Quantitative `ε-X₀` convergence of real quadratic `p`-Sylow densities for odd primes `3 ≤ p`. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p →
    ∀ (G : Type) [CommGroup G] [Fintype G], IsPGroup p G →
    ∀ ε > (0 : ℝ), ∃ X₀ : ℕ, ∀ X ≥ X₀,
      |(((realQuadRadicandsUpTo X).filter (HasQuadPSylowIso p G)).card : ℝ) /
        ((realQuadRadicandsUpTo X).card : ℝ) - cohenLenstraWeight p 1 G| < ε

/-- Odd-prime threshold `p ≠ 2 → 3 ≤ p` and `ε-X₀` bridge to `Filter.Tendsto`. -/
def H2 : Prop :=
  (∀ p : ℕ, p.Prime → p ≠ 2 → 3 ≤ p) ∧
  (∀ (f : ℕ → ℝ) (L : ℝ), (∀ ε > (0 : ℝ), ∃ X₀ : ℕ, ∀ X ≥ X₀, |f X - L| < ε) →
    Filter.Tendsto f Filter.atTop (nhds L))

theorem main : H1 → H2 → type_of% @CohenLenstraHeuristics.cohen_lenstra_real_quadratic_p_sylow_conjecture := by
  rintro h1 ⟨hOdd, hTend⟩ p hpF hp2 G _ _ hG
  let T := Shrink.{0} G
  let e : T ≃* G := Shrink.mulEquiv
  let _ : Fintype T := Fintype.ofEquiv G e.symm.toEquiv
  have hT : IsPGroup p T := hG.of_equiv e.symm
  have hm := hTend _ _ (h1 p (hOdd p hpF.out hp2) T hT)
  have he : HasQuadPSylowIso p T = HasQuadPSylowIso p G := by
    funext d
    exact propext ⟨transIso e d, transIso e.symm d⟩
  let ae : (T ≃* T) ≃ (G ≃* G) :=
    { toFun := fun f => (e.symm.trans f).trans e
      invFun := fun f => (e.trans f).trans e.symm
      left_inv := by intro f; ext x; simp
      right_inv := by intro f; ext x; simp }
  simpa only [he, cohenLenstraWeight, Nat.card_congr e.toEquiv, Nat.card_congr ae] using hm

end OMA.R_CohenLenstraHeuristics_cohen_lenstra_real_quadratic_p_sylow_conjecture_R3
