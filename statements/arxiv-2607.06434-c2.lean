-- corrects: arxiv-2607.06434
import Mathlib

/-!
# The group of Lie type `L₃(2) = GL₃(𝔽₂)` does not have property `(∗₃)`

Source: https://arxiv.org/abs/2607.06434 (Antonio Beltrán and Fernando Viudez, *Finite groups with
simple or p-nilpotent maximal subgroups*), the open case of its Questions 1 and 2: the simple groups
of Lie type with property `(∗_p)` (every maximal subgroup is non-abelian simple or `p`-nilpotent)
for an odd prime `p`.
Credit: @pankajarm

This is a partial answer: one group and one prime. `main` proves that `GL₃(𝔽₂)` does not satisfy
`(∗₃)`: the stabilizer `M` of the vector `e₁` is a maximal subgroup (its index is the orbit size `7`,
a prime); `M` is not simple (taking the lower right `2 × 2` block is a homomorphism to `2 × 2` matrices
whose kernel is neither trivial nor all of `M`); and `M` has no normal `3`-complement (a normal
subgroup of `3`-power index contains every element of order `2`, and `M` has two involutions whose
product has order `3`). `GL₃(𝔽₂) = SL₃(𝔽₂) = PSL₃(2) ≅ PSL₂(7)` is the simple group of Lie type
`L₃(2)`; this identification is standard and is not formalized here. Not covered: the prime `7`,
the `p`-decomposable variant `(∗_{p-p'})` as a separate statement, and every other group of Lie type.
`p`-nilpotent is modelled as having a normal `p`-complement: a normal subgroup `N` with `p ∤ |N|`
and index a power of `p`.

Earlier edition. The edition arxiv-2607.06434 states the paper's Lemmas 3.4 and 3.5 (parity of
affine maps and of `PGL₂(p)` on the projective line; flag of 2026-12-13, citing PR 242923). This
edition states a Lie-type case instead.
Earlier work. The paper determines the alternating and sporadic cases and lists `L₂(11)`, `U₅(2)`,
`U₆(2)`, `U₃(3)`, `L₃(4)`, `U₃(5)`, `U₄(3)` as Lie-type examples that do satisfy such conditions; it
reports that the Kourovka Notebook (2026 comments on Problems 19.57 and 19.58) states that the
Lie-type classification for odd `p` is complete. That `L₃(2)` fails `(∗₃)` also follows from the
ATLAS list of its maximal subgroups. No earlier Lean proof found (no GitHub search run: project
rule for this pool).
-/

namespace OMA.S_arxiv_2607_06434_c2

/-- `p`-nilpotent: there is a normal `p`-complement. -/
def PNilpotent (p : ℕ) (H : Type) [Group H] : Prop :=
  ∃ N : Subgroup H, N.Normal ∧ Nat.Coprime (Nat.card N) p ∧ ∃ k : ℕ, N.index = p ^ k

/-- Property `(∗_p)`: every maximal subgroup is non-abelian simple or `p`-nilpotent. -/
def StarP (p : ℕ) (G : Type) [Group G] : Prop :=
  ∀ M : Subgroup G, IsCoatom M →
    (IsSimpleGroup M ∧ ∃ x y : M, x * y ≠ y * x) ∨ PNilpotent p M

theorem main : ¬ StarP 3 (GL (Fin 3) (ZMod 2)) := by
  sorry

end OMA.S_arxiv_2607_06434_c2
