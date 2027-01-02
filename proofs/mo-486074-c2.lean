import OMAStatements.S_mo_486074_c2
-- Problem: mo-486074-c2
-- Upstream: open-math-agents statements/mo-486074-c2.lean (declaration OMA.S_mo_486074_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Injectivity is `MonoidHom.ext`. If `M` is a subsingleton, every unital `g : M → ℕ` is multiplicative (all arguments equal 1). If some `z ≠ 1`, the unital map `g w = if w = 1 then 1 else 2` is not the underlying map of a monoid hom, since `g (z*z) ∈ {1, 2}` but `g z * g z = 4`. A monoid isomorphic to a commutative one is commutative (transport `mul_comm` along the equivalence); conversely a commutative `M` is the image of itself with the `CommMonoid` structure and the identity equivalence. Finally `Function.End Bool` is not commutative: `(const true) ∘ not ≠ not ∘ (const true)` at `true`.
-/

namespace OMA.P4860
open OMA.S_mo_486074_c2

theorem sol_aux :
    (∀ (M N : Type) [Monoid M] [Monoid N], Function.Injective (forget M N)) ∧
    (∀ (M : Type) [Monoid M], Function.Surjective (forget M ℕ) ↔ Subsingleton M) ∧
    (∀ (M : Type) [Monoid M], inImage M ↔ ∀ x y : M, x * y = y * x) ∧
    ¬ inImage (Function.End Bool) := by
  have h3 : ∀ (M : Type) [Monoid M], inImage M ↔ ∀ x y : M, x * y = y * x := by
    intro M _
    constructor
    · rintro ⟨C, _, ⟨e⟩⟩ x y
      have := mul_comm (e.symm x) (e.symm y)
      have h := congrArg e this
      simp only [map_mul, MulEquiv.apply_symm_apply] at h
      exact h
    · intro h
      let _ : CommMonoid M := { (inferInstance : Monoid M) with mul_comm := h }
      exact ⟨M, ‹CommMonoid M›, ⟨⟨Equiv.refl M, fun _ _ => rfl⟩⟩⟩
  refine ⟨fun M N _ _ f g h => ?_, fun M _ => ⟨fun hs => ?_, fun hs g => ?_⟩, h3, ?_⟩
  · apply MonoidHom.ext
    intro x
    have := congrArg (fun k => k.val x) h
    exact this
  · classical
    refine ⟨fun x y => ?_⟩
    refine Classical.byContradiction fun hne => ?_
    have : ∃ z : M, z ≠ 1 := by
      by_cases hx : x = 1
      · exact ⟨y, fun hy => hne (hx.trans hy.symm)⟩
      · exact ⟨x, hx⟩
    obtain ⟨z, hz⟩ := this
    let g : M → ℕ := fun w => if w = 1 then 1 else 2
    obtain ⟨f, hf⟩ := hs ⟨g, by simp [g]⟩
    have hfg : ∀ w, f w = g w := fun w => congrArg (fun k => k.val w) hf
    have h1 : f (z * z) = f z * f z := map_mul f z z
    rw [hfg, hfg] at h1
    simp only [g, hz, if_false] at h1
    split_ifs at h1 <;> simp_all
  · refine ⟨⟨⟨g.val, g.property⟩, fun x y => ?_⟩, rfl⟩
    have hx : x = 1 := Subsingleton.elim _ _
    have hy : y = 1 := Subsingleton.elim _ _
    subst hx; subst hy
    simp [g.property]
  · rw [h3]
    intro h
    have := congrFun (h (fun _ => true) (fun b => !b)) true
    simp [Function.End] at this
    exact absurd this (by decide)

end OMA.P4860

theorem OMA.solution : type_of% @OMA.S_mo_486074_c2.main := OMA.P4860.sol_aux
