-- corrects: arxiv-1806.05168
import Mathlib

/-!
Second pages of the Bockstein and Turner spectral sequences, https://arxiv.org/abs/1806.05168
(Alexander N. Shumakovitch, *Torsion in Khovanov homology of homologically thin knots*)
Credit: @pankajarm

Partial answer, for the passage from the first to the second page. Input is the relation `T = β ν + ν β` proved in the
paper between the Bockstein differential `β`, the Turner differential `T` and the acyclic differential `ν` on a finite dimensional
`𝔽₂` space `V` (Khovanov homology mod 2), taken here as a hypothesis. `E₂ f` is the homology of `f`. `main` proves: `T` acts as
zero on `E₂ β`; `β` and `ν` descend to `E₂ T`; and `2 dim E₂ β ≤ dim V + dim E₂ T`. If `V` is thin (two diagonals `A`, `B`
with `β : A → B`, `ν : B → A`) this is an equality and `β` is zero on `E₂ T`. Open: the relation for the higher pages.
-/

namespace OMA.S_arxiv_1806_05168_c2

open LinearMap Module

/-- The homology `ker f / im f` of a differential, that is, the next page of the spectral sequence. -/
abbrev E₂ {V : Type} [AddCommGroup V] [Module (ZMod 2) V] (f : V →ₗ[ZMod 2] V) : Type :=
  ker f ⧸ (range f).submoduleOf (ker f)

/-- `V` lies on two diagonals `A` and `B`; `β` goes from `A` to `B` and `ν` from `B` to `A`. -/
structure Thin {V : Type} [AddCommGroup V] [Module (ZMod 2) V] (β ν : V →ₗ[ZMod 2] V) (A B : Submodule (ZMod 2) V) :
    Prop where
  compl : IsCompl A B
  βA : ∀ a ∈ A, β a ∈ B
  βB : ∀ b ∈ B, β b = 0
  νA : ∀ a ∈ A, ν a = 0
  νB : ∀ b ∈ B, ν b ∈ A

theorem main : ∀ (V : Type) [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    (β ν T : V →ₗ[ZMod 2] V), β ∘ₗ β = 0 → T ∘ₗ T = 0 → range ν = ker ν → T = β ∘ₗ ν + ν ∘ₗ β →
    (∀ v ∈ ker β, T v ∈ range β) ∧
    (∀ f ∈ ({β, ν} : Set (V →ₗ[ZMod 2] V)), (∀ v ∈ ker T, f v ∈ ker T) ∧ ∀ v ∈ range T, f v ∈ range T) ∧
    2 * finrank (ZMod 2) (E₂ β) ≤ finrank (ZMod 2) V + finrank (ZMod 2) (E₂ T) ∧
    (∀ A B : Submodule (ZMod 2) V, Thin β ν A B →
      2 * finrank (ZMod 2) (E₂ β) = finrank (ZMod 2) V + finrank (ZMod 2) (E₂ T) ∧
        ∀ v ∈ ker T, β v = 0) := by sorry

end OMA.S_arxiv_1806_05168_c2
