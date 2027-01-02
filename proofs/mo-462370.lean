import OMAStatements.S_mo_462370

section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory OMA.S_mo_462370

namespace OMA_mo_462370_Proof

universe u v

section SemisimpleSplitting

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- In a semisimple abelian category, every monomorphism has a retraction: adjoin to `f`,
one at a time, the simple summands of `B` not yet in its image. -/
private lemma exists_retraction_of_mono (hss : IsSemisimple C) {A B : C} (f : A ⟶ B) [Mono f] :
    ∃ r : B ⟶ A, f ≫ r = 𝟙 A := by
  have := Abelian.hasFiniteBiproducts (C := C)
  obtain ⟨n, S, hS, ⟨e⟩⟩ := hss B
  suffices ∀ (l : List (Fin n)) {A : C} (f : A ⟶ B) [Mono f],
      (∀ i ∉ l, biproduct.ι S i ≫ e.inv ≫ cokernel.π f = 0) → ∃ r : B ⟶ A, f ≫ r = 𝟙 A from
    this (List.finRange n) f (by simp)
  intro l
  induction l with
  | nil =>
    intro A f _ h
    have h0 : e.inv ≫ cokernel.π f = 0 := biproduct.hom_ext' _ _ (by simpa using h)
    rw [Preadditive.IsIso.comp_left_eq_zero] at h0
    have := Preadditive.epi_of_cokernel_zero h0
    have := isIso_of_mono_of_epi f
    exact ⟨inv f, IsIso.hom_inv_id f⟩
  | cons a l ih =>
    intro A f _ h
    let g := biproduct.ι S a ≫ e.inv
    by_cases ha : g ≫ cokernel.π f = 0
    · refine ih f fun i hi => ?_
      by_cases hia : i = a
      · subst hia; simpa [g] using ha
      · exact h i (by simp [hia, hi])
    have := hS a
    have : Mono (biprod.desc f g) := by
      have := mono_of_nonzero_from_simple ha
      refine Preadditive.mono_of_cancel_zero _ fun x hx => ?_
      rw [biprod.desc_eq, Preadditive.comp_add] at hx
      have h2 : x ≫ biprod.snd = 0 := by
        rw [← cancel_mono (g ≫ cokernel.π f)]
        simpa using hx =≫ cokernel.π f
      ext
      · exact (cancel_mono f).1 (by simpa [reassoc_of% h2] using hx)
      · simpa
    obtain ⟨r, hr⟩ := ih (biprod.desc f g) fun i hi => by
      by_cases hia : i = a
      · subst hia
        simpa only [g, biprod.inr_desc_assoc, comp_zero, Category.assoc] using
          biprod.inr ≫= cokernel.condition (biprod.desc f g)
      have hf : f ≫ cokernel.π (biprod.desc f g) = 0 := by
        simpa only [biprod.inl_desc_assoc, comp_zero] using
          biprod.inl ≫= cokernel.condition (biprod.desc f g)
      rw [← cokernel.π_desc f _ hf, reassoc_of% (h i (by simp [hia, hi])), zero_comp]
    exact ⟨r ≫ biprod.fst, by simpa using biprod.inl ≫= hr =≫ biprod.fst⟩

private lemma exists_section_of_epi (hss : IsSemisimple C) {A B : C} (f : A ⟶ B) [Epi f] :
    ∃ t : B ⟶ A, t ≫ f = 𝟙 B := by
  obtain ⟨u, hu⟩ := exists_retraction_of_mono hss (kernel.ι f)
  exact ⟨_, (ShortComplex.Splitting.ofExactOfRetraction (.mk _ _ (kernel.condition f))
    (ShortComplex.exact_kernel f) u hu ‹_›).s_g⟩

/-- A contravariant additive functor with an inverse on objects preserves simplicity. -/
private lemma simple_dual (hss : IsSemisimple C) (F G : C ⥤ Cᵒᵖ) [F.Additive] [G.Additive]
    (eF : ∀ Y, (F.obj (G.obj Y).unop).unop ≅ Y) (eG : ∀ Y, (G.obj (F.obj Y).unop).unop ≅ Y)
    (X : C) [Simple X] : Simple (F.obj X).unop := by
  have hF {Y : C} (h : IsZero Y) : IsZero (F.obj Y).unop := (F.map_isZero h).unop
  refine ⟨fun {A} f _ => ⟨fun _ h0 => ?_, fun h0 => ?_⟩⟩
  · exact Simple.not_isZero X
      ((G.map_isZero (IsZero.of_epi_eq_zero f h0)).unop.of_iso (eG X).symm)
  · obtain ⟨s, hs⟩ := exists_retraction_of_mono hss f
    obtain ⟨t, ht⟩ := exists_section_of_epi hss (cokernel.π f)
    have : Simple (G.obj (F.obj X).unop).unop := Simple.of_iso (eG X)
    have := (SplitMono.map ⟨s, hs⟩ G).mono
    have := (SplitEpi.map ⟨t, ht⟩ G).epi
    by_cases h : (G.map f).unop = 0
    · exact (h0 (((hF (IsZero.of_epi_eq_zero _ h)).of_iso (eF A).symm).eq_of_src f 0)).elim
    have := isIso_of_epi_of_nonzero h
    have hq : (G.map (cokernel.π f)).unop = 0 := by
      rw [← cancel_mono (G.map f).unop]
      simp [← unop_comp, ← G.map_comp]
    have hc := (hF (IsZero.of_mono_eq_zero _ hq)).of_iso (eF _).symm
    have := Preadditive.epi_of_cokernel_zero (hc.eq_of_tgt (cokernel.π f) 0)
    exact isIso_of_mono_of_epi f

end SemisimpleSplitting

section Duals

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Abelian C]
  [MonoidalPreadditive C] [RigidCategory C]

instance : (leftDualFunctor C ⋙ unmopFunctor Cᵒᵖ).Additive where
  map_add {_ _ f g} := congrArg Quiver.Hom.op
    (show (ᘁ(f + g)) = (ᘁf) + (ᘁg) by simp [leftAdjointMate])

instance : (rightDualFunctor C ⋙ unmopFunctor Cᵒᵖ).Additive where
  map_add {_ _ f g} := congrArg Quiver.Hom.op
    (show (f + g)ᘁ = fᘁ + gᘁ by simp [rightAdjointMate])

/-- For a simple object `X`, the left dual `ᘁX` is isomorphic to the right dual `Xᘁ`. -/
private lemma simple_leftDual_iso_rightDual (hss : IsSemisimple C) (X : C) [Simple X] :
    Nonempty ((ᘁX) ≅ (Xᘁ)) := by
  let L := leftDualFunctor C ⋙ unmopFunctor Cᵒᵖ
  let R := rightDualFunctor C ⋙ unmopFunctor Cᵒᵖ
  have eL : ∀ Y, (L.obj (R.obj Y).unop).unop ≅ Y := fun _ =>
    leftDualIso HasLeftDual.exact HasRightDual.exact
  have eR : ∀ Y, (R.obj (L.obj Y).unop).unop ≅ Y := fun _ =>
    rightDualIso HasRightDual.exact HasLeftDual.exact
  have : Simple (ᘁX) := simple_dual hss L R eL eR X
  have : Simple (Xᘁ) := simple_dual hss R L eR eL X
  have hη : η_ (ᘁX) X ≠ 0 := fun h => by
    obtain ⟨g, hg⟩ := (tensorLeftHomEquiv (ᘁX) (ᘁX) X (𝟙_ C)).surjective (ρ_ (ᘁX)).inv
    refine Simple.not_isZero (ᘁX) (IsZero.of_mono_eq_zero (ρ_ (ᘁX)).inv ?_)
    rw [← hg]
    simp [tensorLeftHomEquiv, h]
  obtain ⟨s, hs⟩ := exists_retraction_of_mono hss (image.ι (η_ (ᘁX) X))
  obtain ⟨t, ht⟩ := exists_section_of_epi hss (factorThruImage (η_ (ᘁX) X))
  have hr : s ≫ t ≠ 0 := fun h => hη <| by
    have h1 : 𝟙 (image (η_ (ᘁX : C) X)) = 0 := by
      simpa [hs, ht] using image.ι (η_ (ᘁX) X) ≫= h =≫ factorThruImage (η_ (ᘁX) X)
    rw [← image.fac (η_ (ᘁX) X), ← Category.id_comp (image.ι _), h1, zero_comp, comp_zero]
  have hφ : tensorRightHomEquiv (ᘁX) X (Xᘁ) (𝟙_ C) (s ≫ t) ≫ (λ_ _).hom ≠ 0 := fun h => hr <| by
    rw [Preadditive.IsIso.comp_right_eq_zero] at h
    rw [← (tensorRightHomEquiv (ᘁX) X (Xᘁ) (𝟙_ C)).symm_apply_apply (s ≫ t), h]
    simp [tensorRightHomEquiv]
  have := isIso_of_hom_simple hφ
  exact ⟨asIso (tensorRightHomEquiv (ᘁX) X (Xᘁ) (𝟙_ C) (s ≫ t) ≫ (λ_ _).hom)⟩

end Duals

end OMA_mo_462370_Proof

theorem OMA.solution : type_of% @OMA.S_mo_462370.main := by
  intro C _ _ _ _ _ hss X
  have := Abelian.hasFiniteBiproducts (C := C)
  have := Abelian.hasFiniteBiproducts (C := Cᵒᵖ)
  obtain ⟨n, S, hS, ⟨e⟩⟩ := hss X
  let L := leftDualFunctor C ⋙ unmopFunctor Cᵒᵖ
  let R := rightDualFunctor C ⋙ unmopFunctor Cᵒᵖ
  have d (i) : R.obj (S i) ≅ L.obj (S i) :=
    have := hS i
    (Classical.choice (OMA_mo_462370_Proof.simple_leftDual_iso_rightDual hss (S i))).op
  have iso : (ᘁX) ≅ (Xᘁ) := (R.mapIso e ≪≫ R.mapBiproduct S ≪≫ biproduct.mapIso d ≪≫
    (L.mapBiproduct S).symm ≪≫ L.mapIso e.symm).unop
  exact ⟨⟨iso⟩, ⟨exactPairingCongrRight iso⟩⟩

end
