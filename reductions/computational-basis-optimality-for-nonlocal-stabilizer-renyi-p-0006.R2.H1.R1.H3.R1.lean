import OMAReductions.R_computational_basis_optimality_for_nonlocal_stabilizer_renyi_p_0006_R2_H1_R1

/-! Split conjugate-paired stabilizer purity optimality into product states (Schmidt rank r = 1) and entangled states (r >= 2). -/

namespace OMA.R_computational_basis_optimality_for_nonlocal_stabilizer_renyi_p_0006_R2_H1_R1_H3_R1

open OMA.S_computational_basis_optimality_for_nonlocal_stabilizer_renyi_p_0006
open BigOperators
open scoped ComplexConjugate

/-- Product-state case r = 1 (Schmidt rank 1). -/
def H1 : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
    ∀ (μ : Fin 1 → ℝ), (∀ i, 0 < μ i) → (∑ i, (μ i) ^ 2) = 1 →
    ∀ (W : LocalMatrix n), IsLocalUnitary W →
    stabilizerPurity (localAction W (fun a b => conj (W a b)) (cbState (nA := n) (nB := n) μ)) ≤
      stabilizerPurity (cbState (nA := n) (nB := n) μ)

/-- Entangled case r >= 2. -/
def H2 : Prop :=
  ∀ (n r : ℕ), 1 ≤ n → 2 ≤ r → r ≤ 2 ^ n →
    ∀ (μ : Fin r → ℝ), (∀ i, 0 < μ i) → Antitone μ →
    (∑ i, (μ i) ^ 2) = 1 →
    ∀ (W : LocalMatrix n), IsLocalUnitary W →
    stabilizerPurity (localAction W (fun a b => conj (W a b)) (cbState (nA := n) (nB := n) μ)) ≤
      stabilizerPurity (cbState (nA := n) (nB := n) μ)

theorem main : H1 → H2 → OMA.R_computational_basis_optimality_for_nonlocal_stabilizer_renyi_p_0006_R2_H1_R1.H3 := by
  intro h1 h2 n r hn hr0 hr2 μ hμ hanti hsum W hW
  by_cases hr1 : r = 1
  · subst hr1
    exact h1 n hn μ hμ hsum W hW
  · have hrge : 2 ≤ r := by omega
    exact h2 n r hn hrge hr2 μ hμ hanti hsum W hW

end OMA.R_computational_basis_optimality_for_nonlocal_stabilizer_renyi_p_0006_R2_H1_R1_H3_R1
