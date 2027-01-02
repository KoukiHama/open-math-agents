import OMAReductions.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R2_H2_R1

-- Reduction ReedOmegaDeltaChi.reed_omega_delta_chi_conjecture.R2.H2.R1.H4.R1 of step ReedOmegaDeltaChi.reed_omega_delta_chi_conjecture.R2.H2.R1.H4
-- Credit: @adavidzh

open SimpleGraph
open scoped ENat

namespace OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R2_H2_R1_H4_R1

open OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R2_H2_R1

/-- First half. -/
def H1 : Prop :=
  ∀ {V : Type} [Finite V] [Nonempty V] (G : SimpleGraph V) (w d k : ℕ), Nonempty V → G.ecliqueNum = w → G.emaxDegree = d → w + d + 1 = 2 * k →
    2 ≤ w → w + 3 ≤ d → (∀ S : Set V, Maximal G.IsIndepSet S →
      (G.induce Sᶜ).ecliqueNum = w ∧ (G.induce Sᶜ).emaxDegree + 1 = d ∧
      (G.induce Sᶜ).chromaticNumber = k) →
    (∀ v, k ≤ (G.neighborSet v).ncard ∧
      (∃ c : V → Fin k, (∀ a b, a ≠ v → b ≠ v → G.Adj a b → c a ≠ c b)) ∧
      ∀ c : V → Fin k, (∀ a b, a ≠ v → b ≠ v → G.Adj a b → c a ≠ c b) →
        ∃ U : Finset V, 2 * k - (G.neighborSet v).ncard ≤ U.card ∧
          (∀ x ∈ U, G.Adj v x ∧ ∀ y, G.Adj v y → c y = c x → y = x) ∧
          ∀ x ∈ U, ∀ y ∈ U,
            let T := {z | z ≠ v ∧ (c z = c x ∨ c z = c y)}
            ∃ hx : x ∈ T, ∃ hy : y ∈ T, (G.induce T).Reachable ⟨x,hx⟩ ⟨y,hy⟩) →
    G.Colorable k

/-- Second half. -/
def H2 : Prop :=
  ∀ {V : Type} [Finite V] [Nonempty V] (G : SimpleGraph V) (w d k : ℕ), ¬ Nonempty V → G.ecliqueNum = w → G.emaxDegree = d → w + d + 1 = 2 * k →
    2 ≤ w → w + 3 ≤ d → (∀ S : Set V, Maximal G.IsIndepSet S →
      (G.induce Sᶜ).ecliqueNum = w ∧ (G.induce Sᶜ).emaxDegree + 1 = d ∧
      (G.induce Sᶜ).chromaticNumber = k) →
    (∀ v, k ≤ (G.neighborSet v).ncard ∧
      (∃ c : V → Fin k, (∀ a b, a ≠ v → b ≠ v → G.Adj a b → c a ≠ c b)) ∧
      ∀ c : V → Fin k, (∀ a b, a ≠ v → b ≠ v → G.Adj a b → c a ≠ c b) →
        ∃ U : Finset V, 2 * k - (G.neighborSet v).ncard ≤ U.card ∧
          (∀ x ∈ U, G.Adj v x ∧ ∀ y, G.Adj v y → c y = c x → y = x) ∧
          ∀ x ∈ U, ∀ y ∈ U,
            let T := {z | z ≠ v ∧ (c z = c x ∨ c z = c y)}
            ∃ hx : x ∈ T, ∃ hy : y ∈ T, (G.induce T).Reachable ⟨x,hx⟩ ⟨y,hy⟩) →
    G.Colorable k

theorem main : H1 → H2 →
    OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R2_H2_R1.H4 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro V _inst1 _inst2 G w d k
  by_cases hc : Nonempty V
  · exact @h1 V _inst1 _inst2 G w d k hc
  · exact @h2 V _inst1 _inst2 G w d k hc

end OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R2_H2_R1_H4_R1
