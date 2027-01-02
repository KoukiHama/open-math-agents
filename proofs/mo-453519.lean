import OMAStatements.S_mo_453519

/-!
# Disproof of Stone-topological/profinite equivalence for quandles

Disproves `OMA.S_mo_453519.main` using `OnePoint ℤ ⊕ PUnit`, where right action by the
isolated point translates `ℤ` (`n ↦ n + 1`) and fixes `OnePoint.infty`. This space is
compact, Hausdorff, and totally disconnected with continuous quandle operations, yet every
continuous homomorphism into a discrete quandle must identify the integer `0` with
`OnePoint.infty`, so no inverse system of discrete quandles can separate points.
-/

namespace OMA.P453519

open OMA.S_mo_453519 Filter

universe u

private abbrev X : Type u := OnePoint ℤ ⊕ PUnit.{u + 1}

private def shift : X.{u} ≃ₜ X.{u} :=
  (Homeomorph.addRight (1 : ℤ)).onePointCongr.sumCongr (Homeomorph.refl _)

private def quandle : QuandleOps X.{u} where
  act x y := y.elim (fun _ => x) fun _ => shift x
  inv x y := y.elim (fun _ => x) fun _ => shift.symm x
  idem x := by cases x <;> rfl
  right_inv x y := by cases y <;> simp
  left_inv x y := by cases y <;> simp
  distrib x y z := by cases y <;> cases z <;> rfl

private lemma continuous_op (f : X.{u} ≃ₜ X.{u}) :
    Continuous fun p : X.{u} × X.{u} => p.2.elim (fun _ => p.1) fun _ => f p.1 :=
  ((continuous_fst.sumElim (f.continuous.comp continuous_fst)).comp
    Homeomorph.prodSumDistrib.continuous).congr fun ⟨_, y⟩ => by cases y <;> rfl

theorem disproof_aux : ¬ (type_of% @OMA.S_mo_453519.main.{u}) := by
  intro h
  obtain ⟨_, -, _, -, F, -, B, _, -, -, -, e, he⟩ :=
    (h X.{u} _ quandle (continuous_op shift) (continuous_op shift.symm)).1
      ⟨inferInstance, inferInstance, inferInstance⟩
  let := fun i => (⊥ : TopologicalSpace (F i))
  refine OnePoint.coe_ne_infty (0 : ℤ)
    (Sum.inl.inj (e.injective (Subtype.ext (funext fun i => ?_))))
  let g : OnePoint ℤ → F i := fun a => (e (.inl a)).1 i
  have step : ∀ a, g (a.map (· + -1)) = (B i).inv (g a) ((e (.inr ⟨⟩)).1 i) :=
    fun a => (he i).2 (.inl a) (.inr ⟨⟩)
  have hg : Continuous g :=
    (continuous_apply i).comp (continuous_subtype_val.comp (e.continuous.comp continuous_inl))
  have : DiscreteTopology (F i) := ⟨rfl⟩
  have := ((OnePoint.continuous_iff_from_discrete _).1 hg).comp
    (Nat.cast_injective (R := ℤ)).tendsto_cofinite
  rw [nhds_discrete, tendsto_pure] at this
  obtain ⟨n, hn⟩ := this.exists
  change g (0 : ℤ) = g .infty
  induction n with
  | zero => exact hn
  | succ n ih =>
    exact ih (by simpa using
      (step _).trans ((congrArg ((B i).inv · _) hn).trans (step .infty).symm))

end OMA.P453519

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_453519.main) :=
  OMA.P453519.disproof_aux
