-- corrects: mo-330654
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Data.Complex.Basic
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RepresentationTheory.Character

/-!
# Schur Index of a Representation and Its Divisors

Source: https://mathoverflow.net/questions/330654

This corrects `mo-330654`. The previous statement `mo-330654` did not formalize the
actual MathOverflow question; instead it stated two abstract auxiliary lemmas (character
multiplicity transfer under field extension/restriction and divisor realization for an
abstract index function on an abelian Galois extension).

Here we formalize the exact question from MathOverflow 330654: given a finite group `G`,
a complex irreducible representation `V` of `G` with character `χ = V.character`, and
its Schur index `m = m_ℚ(χ)` over `ℚ`, every divisor `m' ∣ m` occurs as the Schur index
`m_E(χ)` over some intermediate field extension `ℚ ⊆ E ⊆ ℂ`.

For any intermediate field `E : IntermediateField ℚ ℂ`, the Schur index `schurIndex E V`
is defined via the standard character-theoretic characterization (Isaacs, Corollary 10.2)
as the smallest positive integer `k` realized as the multiplicity of `χ` in some
finite-dimensional `E`-representation `ρ : G →* Matrix (Fin d) (Fin d) E` of `G`, where
the multiplicity is given by the character inner product
`(1 / |G|) * ∑ g : G, (ρ g).trace * χ g⁻¹`. This agrees with both the minimal degree
`[F : E(χ)]` of a splitting field `F ⊆ ℂ` of `χ` over `E(χ)` and the Schur index of the
simple component of `E[G]` corresponding to `χ`.
-/

namespace OMA.S_mo_330654_c2

/-- The set of positive integers `k` realized as the multiplicity of `V.character` in
some finite-dimensional matrix representation of `G` over the intermediate field
`E ⊆ ℂ`. -/
def RealizableMult (E : IntermediateField ℚ ℂ) {G : Type} [Group G] [Fintype G]
    (V : FDRep ℂ G) : Set ℕ :=
  { k : ℕ | 0 < k ∧ ∃ (d : ℕ) (ρ : G →* Matrix (Fin d) (Fin d) E),
      ∑ g : G, ((ρ g).trace : ℂ) * V.character g⁻¹ = ((k * Fintype.card G : ℕ) : ℂ) }

/-- The Schur index `m_E(χ)` of a complex irreducible representation `V` of a finite
group `G` over an intermediate field `E` between `ℚ` and `ℂ`, defined as the least
positive multiplicity of `V.character` in a finite-dimensional `E`-representation of `G`. -/
noncomputable def schurIndex (E : IntermediateField ℚ ℂ) {G : Type} [Group G] [Fintype G]
    (V : FDRep ℂ G) : ℕ :=
  sInf (RealizableMult E V)

/-- Every divisor of the rational Schur index `m_ℚ(χ)` of a complex irreducible character
`χ` of a finite group `G` occurs as the Schur index `m_E(χ)` over some intermediate field
extension `ℚ ⊆ E ⊆ ℂ`. -/
theorem main :
    ∀ (G : Type) [Group G] [Fintype G]
      (V : FDRep ℂ G) [CategoryTheory.Simple V]
      (m' : ℕ),
      m' ∣ schurIndex ⊥ V →
      ∃ E : IntermediateField ℚ ℂ, schurIndex E V = m' := by
  sorry

end OMA.S_mo_330654_c2
