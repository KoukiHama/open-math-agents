import OMAReductions.R_wp_hodge_conjecture_R2_H3_R3_H1_R2_H2_R1
import Mathlib

-- Reduction wp-hodge-conjecture.R2.H3.R3.H1.R2.H2.R1.H1.R1 of step
-- wp-hodge-conjecture.R2.H3.R3.H1.R2.H2.R1.H1

/-!
Codimension-2 vs. Higher-Codimension Split of Hypersurface Cutting

Splits OMA.R_wp_hodge_conjecture_R2_H3_R3_H1_R2_H2_R1.H1 along the exact
codimension gap j + 1 - k:
1. H1: Exact codimension-2 case (j = k + 1), cutting a smooth connected
   projective (k + 2)-fold W (including smooth fourfolds k = 2, dim W = 4).
2. H2: Higher-codimension case (k + 2 <= j, so 3 <= k and codim >= 3),
   cutting a smooth connected projective (j + 1)-fold W.

Both branches preserve the exact homogeneous degree-e cutting polynomial P,
the (j + 1)-hyperplane avoidance tuple LZ, and the nonvanishing 2k-cycle v.
-/

namespace OMA.R_wp_hodge_conjecture_R2_H3_R3_H1_R2_H2_R1_H1_R1

open OMA.S_wp_hodge_conjecture Set
open scoped Classical BigOperators

/-- Exact codimension-2 homogeneous hypersurface cutting on smooth (k + 2)-folds. -/
def H1 : Prop :=
  ∀ (m k : ℕ) (W : Set (HSpace m)), SmoothProj m (k + 2) W →
    2 ≤ k →
    ∀ u : Chain (2 * k) (HSpace m), ChainIn W u → IsSmoothChain u → IsCycle u →
    (∀ ω, OffDiagonalTest W (k + 2) k ω → period ω u = 0) →
    ∀ L : Chain (2 * k) (HSpace m) →ₗ[ℚ] ℚ,
      (∀ b, ChainIn W b → L (boundary (2 * k) b) = 0) → L u ≠ 0 →
    ∃ (e : ℕ) (P : MvPolynomial (Fin (m + 1)) ℂ) (LZ : Fin (k + 2) → Fin (m + 1) → ℂ),
      P.IsHomogeneous e ∧
      (∀ z : Fin (m + 1) → ℂ, z ≠ 0 → projPt z ∈ W → MvPolynomial.eval z P = 0 →
        ∃ r : Fin (k + 2), (∑ i : Fin (m + 1), LZ r i * z i) ≠ 0) ∧
      ∃ v : Chain (2 * k) (HSpace m),
        ChainIn {x ∈ W | ∀ z : Fin (m + 1) → ℂ, z ≠ 0 → projPt z = x →
          MvPolynomial.eval z P = 0} v ∧
        IsCycle v ∧ L v ≠ 0

/-- Higher-codimension (codim >= 3) homogeneous hypersurface cutting on smooth (j + 1)-folds. -/
def H2 : Prop :=
  ∀ (m k j : ℕ) (W : Set (HSpace m)), SmoothProj m (j + 1) W →
    3 ≤ k → k + 2 ≤ j → j + 1 ≤ 2 * k →
    ∀ u : Chain (2 * k) (HSpace m), ChainIn W u → IsSmoothChain u → IsCycle u →
    (∀ ω, OffDiagonalTest W (j + 1) k ω → period ω u = 0) →
    ∀ L : Chain (2 * k) (HSpace m) →ₗ[ℚ] ℚ,
      (∀ b, ChainIn W b → L (boundary (2 * k) b) = 0) → L u ≠ 0 →
    ∃ (e : ℕ) (P : MvPolynomial (Fin (m + 1)) ℂ) (LZ : Fin (j + 1) → Fin (m + 1) → ℂ),
      P.IsHomogeneous e ∧
      (∀ z : Fin (m + 1) → ℂ, z ≠ 0 → projPt z ∈ W → MvPolynomial.eval z P = 0 →
        ∃ r : Fin (j + 1), (∑ i : Fin (m + 1), LZ r i * z i) ≠ 0) ∧
      ∃ v : Chain (2 * k) (HSpace m),
        ChainIn {x ∈ W | ∀ z : Fin (m + 1) → ℂ, z ≠ 0 → projPt z = x →
          MvPolynomial.eval z P = 0} v ∧
        IsCycle v ∧ L v ≠ 0

theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R2_H3_R3_H1_R2_H2_R1.H1 := by
  intro hCodim2 hHighCodim m k j W hW hk2 hkj hj2k u huW huS huCy huPer L hLb hLu
  rcases eq_or_lt_of_le hkj with rfl | hlt
  · exact hCodim2 m k W hW hk2 u huW huS huCy huPer L hLb hLu
  · have hk3 : 3 ≤ k := by omega
    have hkj2 : k + 2 ≤ j := by omega
    exact hHighCodim m k j W hW hk3 hkj2 hj2k u huW huS huCy huPer L hLb hLu

end OMA.R_wp_hodge_conjecture_R2_H3_R3_H1_R2_H2_R1_H1_R1
