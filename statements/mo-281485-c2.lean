-- corrects: mo-281485
import Mathlib

/-!
# Lifting schemes from characteristic p to the p-adic integers

Source: https://mathoverflow.net/questions/281485

The question: let `X` be a scheme defined over a finite extension of `𝔽_p`. Is it, in general,
possible to find a `ℤ_p`-scheme `Y` with `X ≃ Y ×_{Spec ℤ_p} Spec 𝔽_p`, without any previous
knowledge of the structure of `X`? It adds: can this be done functorially?

What was wrong: the earlier statement did not ask that `Y` is flat over `ℤ_p`. Without flatness
`Y = X` works, as a scheme on which `p = 0`, and the accepted proof was exactly this. Nothing is
lifted to characteristic zero in that case.

The correction: `Y` has to be flat over `ℤ_p`. That is the usual meaning of a lift of `X`, and it is
what makes the question more than a tautology.

What is stated: for every prime `p`, every scheme `X` over `𝔽_p` is the special fiber of a scheme `Y`
that is flat over `ℤ_p`. The "in general" of the question is read as "for every `p` and every `X`".

A scheme over a finite extension of `𝔽_p` is covered: it is a scheme over `𝔽_p` by composition, and the
question compares it with the fiber over `𝔽_p`.

Scope: this is the existence question. The functorial version is not stated separately: it would give
a lift of every `X`, so it fails whenever this statement fails. Additional hypotheses on `X` (smooth,
proper, group scheme) are not covered. That some schemes do not lift to characteristic zero is a
classical fact (Serre, 1961), so a disproof formalizes a known answer; it is not a new theorem.
-/

namespace OMA.S_mo_281485_c2

open CategoryTheory AlgebraicGeometry

/-- The closed point `Spec 𝔽_p ⟶ Spec ℤ_p`. -/
noncomputable abbrev residue (p : ℕ) [Fact p.Prime] :
    Spec (.of (ZMod p)) ⟶ Spec (.of ℤ_[p]) :=
  Spec.map (CommRingCat.ofHom (PadicInt.toZMod (p := p)))

/-- Every scheme over `𝔽_p` is the special fiber of a flat scheme over `ℤ_p`. -/
theorem main : ∀ (p : ℕ) [Fact p.Prime] (X : Scheme.{0}) (s : X ⟶ Spec (.of (ZMod p))),
    ∃ (Y : Scheme.{0}) (f : Y ⟶ Spec (.of ℤ_[p])) (g : X ⟶ Y),
      Flat f ∧ IsPullback g s f (residue p) := by
  sorry

end OMA.S_mo_281485_c2
