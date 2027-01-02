import FormalConjectures.Paper.SerreUniformity

namespace OMA.R_SerreUniformity_serre_uniformity_R2

/-- Odd-prime reduction: establishing a uniform bound `C` for all odd primes `p > C`
implies Serre's uniformity conjecture for all primes `p > C'` (with `C' = max C 2`). -/
def H1 : Prop :=
  (∃ C : ℕ, ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.j ∉ SerreUniformity.cmJInvariants →
      ∀ p : ℕ, p.Prime → Odd p → C < p → SerreUniformity.HasFullTorsionAction E p) →
    ∃ C : ℕ, ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.j ∉ SerreUniformity.cmJInvariants →
      ∀ p : ℕ, p.Prime → C < p → SerreUniformity.HasFullTorsionAction E p

/-- Serre's uniformity conjecture restricted to odd primes `p`. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.j ∉ SerreUniformity.cmJInvariants →
    ∀ p : ℕ, p.Prime → Odd p → C < p → SerreUniformity.HasFullTorsionAction E p

theorem main : H1 → H2 → type_of% @SerreUniformity.serre_uniformity := by
  intro h1 h2
  exact h1 h2

end OMA.R_SerreUniformity_serre_uniformity_R2
