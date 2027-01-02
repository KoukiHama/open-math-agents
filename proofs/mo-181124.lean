import OMAStatements.S_mo_181124

namespace MO181124

open CategoryTheory Category Limits Pretriangulated ZeroObject
open CochainComplex

universe u

open OMA.S_mo_181124

variable {k : Type u} [CommRing k]

private abbrev FinProj (M : ModuleCat.{u} k) : Prop := Projective M ∧ Module.Finite k M

private theorem finite_of_retract {M N : ModuleCat.{u} k}
    (r : Retract M N) (h : FinProj N) : FinProj M :=
  have := h.2
  ⟨r.projective (p := h.1), .of_surjective r.r.hom fun m =>
    ⟨r.i m, ConcreteCategory.congr_hom r.retract m⟩⟩

private theorem finProj_zero {M : ModuleCat.{u} k} (h : IsZero M) : FinProj M :=
  have := ModuleCat.subsingleton_of_isZero h
  ⟨h.projective, inferInstance⟩

private theorem finProj_biprod {M N : ModuleCat.{u} k} (hM : FinProj M) (hN : FinProj N) :
    FinProj (M ⊞ N) := by
  cases hM
  cases hN
  exact ⟨inferInstance, .equiv (ModuleCat.biprodIsoProd M N).toLinearEquiv.symm⟩

private theorem finProj_single (M : ModuleCat.{u} k) (n : ℤ) (hM : FinProj M) (i : ℤ) :
    FinProj (((HomologicalComplex.single _ (.up ℤ) n).obj M).X i) := by
  obtain rfl | h := eq_or_ne i n
  exacts [finite_of_retract (HomologicalComplex.singleObjXSelf _ _ _).retract hM,
    finProj_zero (HomologicalComplex.isZero_single_obj_X _ _ _ _ h)]

variable [HasDerivedCategory (ModuleCat.{u} k)]

private theorem perfect_Q {P : CochainComplex (ModuleCat.{u} k) ℤ} {a b : ℤ}
    {X : DerivedCategory (ModuleCat.{u} k)} (ha : P.IsStrictlyGE a) (hb : P.IsStrictlyLE b)
    (hp : ∀ i, FinProj (P.X i)) (e : DerivedCategory.Q.obj P ≅ X) : Perfect X :=
  ⟨P, ⟨a, b, ha, hb⟩, hp, ⟨e⟩⟩

private theorem perfect_single (M : ModuleCat.{u} k) (n : ℤ) (hM : FinProj M) :
    Perfect ((DerivedCategory.singleFunctor _ n).obj M) :=
  perfect_Q (a := n) (b := n) (P := (HomologicalComplex.single _ (.up ℤ) n).obj M)
    inferInstance inferInstance (finProj_single M n hM) (.refl _)

private theorem perfect_iso {X Y : DerivedCategory (ModuleCat.{u} k)}
    (e : X ≅ Y) (hX : Perfect X) : Perfect Y := by
  obtain ⟨K, hK, hp, ⟨i⟩⟩ := hX
  exact ⟨K, hK, hp, ⟨i ≪≫ e⟩⟩

private theorem perfect_shift {X : DerivedCategory (ModuleCat.{u} k)} (hX : Perfect X) (n : ℤ) :
    Perfect (X⟦n⟧) := by
  obtain ⟨P, ⟨a, b, _, _⟩, hP, ⟨e⟩⟩ := hX
  exact perfect_Q (P := P⟦n⟧) (P.isStrictlyGE_shift a n (a - n) (by omega))
    (P.isStrictlyLE_shift b n (b - n) (by omega))
    (fun i => finite_of_retract (P.shiftFunctorObjXIso n i _ rfl).retract (hP _))
    ((DerivedCategory.Q.commShiftIso n).app P ≪≫ (CategoryTheory.shiftFunctor _ n).mapIso e)

/-- Every derived morphism out of a bounded-above complex of projectives lifts to a cochain map. -/
private theorem lift_from_bounded_projective {P L : CochainComplex (ModuleCat.{u} k) ℤ}
    (b : ℤ) [P.IsStrictlyLE b] (hP : ∀ i, FinProj (P.X i))
    (f : DerivedCategory.Q.obj P ⟶ DerivedCategory.Q.obj L) :
    ∃ g : P ⟶ L, DerivedCategory.Q.map g = f := by
  have := fun i => (hP i).1
  have := P.isKProjective_of_projective b
  let e := DerivedCategory.quotientCompQhIso (ModuleCat.{u} k)
  obtain ⟨h, hh⟩ := (IsKProjective.Qh_map_bijective P _).2 (e.hom.app P ≫ f ≫ e.inv.app L)
  obtain ⟨g, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective h
  exact ⟨g, by simpa [hh] using (NatIso.naturality_1 e g).symm⟩

private theorem perfect_cocone (T : Triangle (DerivedCategory (ModuleCat.{u} k)))
    (hT : T ∈ distTriang _) (h₁ : Perfect T.obj₁) (h₂ : Perfect T.obj₂) :
    Perfect T.obj₃ := by
  obtain ⟨P, ⟨a, b, _, _⟩, hP, ⟨e₁⟩⟩ := h₁
  obtain ⟨L, ⟨c, d, _, _⟩, hL, ⟨e₂⟩⟩ := h₂
  obtain ⟨f, hf⟩ := lift_from_bounded_projective b hP (e₁.hom ≫ T.mor₁ ≫ e₂.inv)
  exact perfect_Q (P := mappingCone f) (a := min (a - 1) c) (b := max (b - 1) d)
    ((isStrictlyGE_iff _ _).2 fun i hi => (mappingCone.isZero_X_iff _ _).2
      ⟨P.isZero_of_isStrictlyGE a _ (by omega), L.isZero_of_isStrictlyGE c _ (by omega)⟩)
    ((isStrictlyLE_iff _ _).2 fun i hi => (mappingCone.isZero_X_iff _ _).2
      ⟨P.isZero_of_isStrictlyLE b _ (by omega), L.isZero_of_isStrictlyLE d _ (by omega)⟩)
    (fun n => finite_of_retract (HomologicalComplex.homotopyCofiber.XIsoBiprod f n _ rfl).retract
      (finProj_biprod (hP _) (hL _)))
    (Triangle.π₃.mapIso (isoTriangleOfIso₁₂ _ T
      (DerivedCategory.mappingCone_triangle_distinguished f) hT e₁ e₂
      (show DerivedCategory.Q.map f ≫ e₂.hom = e₁.hom ≫ T.mor₁ by simp [hf])))

private theorem perfect_retract_single (M : ModuleCat.{u} k) (b : ℤ) (hM : FinProj M)
    {X : DerivedCategory (ModuleCat.{u} k)}
    (r : Retract X ((DerivedCategory.singleFunctor _ b).obj M)) : Perfect X := by
  let F := DerivedCategory.singleFunctor (ModuleCat.{u} k) b
  obtain ⟨p, hp⟩ := F.map_surjective (r.r ≫ r.i)
  have hpp : p ≫ p = p := F.map_injective (by simp [hp])
  obtain ⟨N, j, q, hjq, hqj⟩ := IsIdempotentComplete.idempotents_split M p hpp
  have h₁ : F.map q ≫ F.map j = r.r ≫ r.i := by rw [← F.map_comp, hqj, hp]
  have h₂ : F.map j ≫ F.map q = 𝟙 _ := by rw [← F.map_comp, hjq, F.map_id]
  exact perfect_iso (⟨F.map j ≫ r.r, r.i ≫ F.map q,
      by simp [← reassoc_of% h₁, h₂], by simp [reassoc_of% h₁]⟩ : F.obj N ≅ X)
    (perfect_single N b (finite_of_retract ⟨j, q, hjq⟩ hM))

/-- A retract of a perfect complex is perfect, by induction on the width of its support. -/
private theorem perfect_retract_interval (a : ℤ) (n : ℕ) :
    ∀ (P : CochainComplex (ModuleCat.{u} k) ℤ)
      (_ : P.IsStrictlyGE a) (_ : P.IsStrictlyLE (a + n))
      (_ : ∀ i, FinProj (P.X i)) (X : DerivedCategory (ModuleCat.{u} k)),
      Retract X (DerivedCategory.Q.obj P) → Perfect X := by
  induction n with
  | zero =>
    intro P _ hb hP X r
    have : P.IsStrictlyLE a := by simpa using hb
    obtain ⟨M, ⟨e⟩⟩ := P.exists_iso_single a
    exact perfect_retract_single M a
      (finite_of_retract ((HomologicalComplex.singleObjXSelf (.up ℤ) a M).symm ≪≫
        (HomologicalComplex.eval _ _ a).mapIso e.symm).retract (hP a))
      (r.trans (DerivedCategory.Q.mapIso e).retract)
  | succ n ih =>
    intro P _ _ hP X r
    generalize hb : a + ((n + 1 : ℕ) : ℤ) = b at *
    let A := (HomologicalComplex.single (ModuleCat.{u} k) (.up ℤ) b).obj (P.X b)
    let ι : A ⟶ P := HomologicalComplex.mkHomFromSingle (𝟙 _) fun j hj =>
      (P.isZero_of_isStrictlyLE b j (by simp at hj; omega)).eq_of_tgt _ _
    have hι : IsIso (ι.f b) := by
      simp [ι]
      infer_instance
    have : Mono ι := HomologicalComplex.mono_of_mono_f _ fun i => by
      obtain rfl | h := eq_or_ne i b
      exacts [inferInstance, (HomologicalComplex.isZero_single_obj_X _ _ _ _ h).mono _]
    have hE : (ShortComplex.mk _ _ (cokernel.condition ι)).ShortExact :=
      ⟨ShortComplex.exact_cokernel _⟩
    have hS := DerivedCategory.triangleOfSES_distinguished hE
    obtain ⟨Y, f, δ, hT⟩ := distinguished_cocone_triangle (DerivedCategory.Q.map ι ≫ r.r)
    obtain ⟨p, hp⟩ := lift_from_bounded_projective b hP (r.r ≫ r.i)
    have hE' := (HomologicalComplex.shortExact_iff_degreewise_shortExact _).1 hE
    have hz : IsZero ((cokernel ι).X b) := (hE' b).isIso_f_iff.1 hι
    have h : ι ≫ p ≫ cokernel.π ι = 0 :=
      HomologicalComplex.from_single_hom_ext (hz.eq_of_tgt _ _)
    obtain ⟨φ, hφ⟩ : ∃ φ : Y ⟶ DerivedCategory.Q.obj (cokernel ι),
        r.i ≫ DerivedCategory.Q.map (cokernel.π ι) = f ≫ φ :=
      Triangle.yoneda_exact₂ _ hT _ (show (DerivedCategory.Q.map ι ≫ r.r) ≫ r.i ≫
          DerivedCategory.Q.map (cokernel.π ι) = 0 by
        rw [assoc, ← assoc r.r, ← hp, ← Functor.map_comp, ← Functor.map_comp, h, Functor.map_zero])
    obtain ⟨ψ, hψ⟩ : ∃ ψ : DerivedCategory.Q.obj (cokernel ι) ⟶ Y,
        r.r ≫ f = DerivedCategory.Q.map (cokernel.π ι) ≫ ψ :=
      Triangle.yoneda_exact₂ _ hS _ ((assoc _ _ _).symm.trans (comp_distTriang_mor_zero₁₂ _ hT))
    obtain ⟨χ, hχ⟩ : ∃ χ : (DerivedCategory.Q.obj A)⟦(1 : ℤ)⟧ ⟶ Y, 𝟙 Y - φ ≫ ψ = δ ≫ χ :=
      Triangle.yoneda_exact₃ _ hT _ (show f ≫ (𝟙 Y - φ ≫ ψ) = 0 by
        rw [Preadditive.comp_sub, comp_id, ← reassoc_of% hφ, ← hψ, r.retract_assoc, sub_self])
    have s : Retract Y (DerivedCategory.Q.obj (cokernel ι) ⊞ (DerivedCategory.Q.obj A)⟦(1 : ℤ)⟧) :=
      ⟨biprod.lift φ δ, biprod.desc ψ χ, by rw [biprod.lift_desc, ← hχ, add_sub_cancel]⟩
    have t (i) : Nonempty (Retract ((cokernel ι).X i) (P.X i)) := by
      by_cases h : i = b
      · subst h
        exact ⟨⟨0, 0, hz.eq_of_src _ _⟩⟩
      · have : IsIso ((cokernel.π ι).f i) := (hE' i).isIso_g_iff.2
          (HomologicalComplex.isZero_single_obj_X (.up ℤ) b (P.X b) i h)
        exact ⟨(asIso ((cokernel.π ι).f i)).symm.retract⟩
    have z (i : ℤ) (h₁ : IsZero ((cokernel ι).X i)) (h₂ : i + 1 ≠ b) :
        IsZero ((cokernel ι ⊞ A⟦(1 : ℤ)⟧).X i) :=
      ((biprod_isZero_iff _ _).2 ⟨h₁, HomologicalComplex.isZero_single_obj_X (.up ℤ) b (P.X b) _ h₂⟩).of_iso
        (HomologicalComplex.biprodXIso _ _ _)
    have := preservesBinaryBiproducts_of_preservesBiproducts
      (DerivedCategory.Q (C := ModuleCat.{u} k))
    have hY := ih (cokernel ι ⊞ A⟦(1 : ℤ)⟧)
      ((isStrictlyGE_iff _ _).2 fun i hi =>
        z i ((P.isZero_of_isStrictlyGE a i hi).of_mono (t i).some.i) (by omega))
      ((isStrictlyLE_iff _ _).2 fun i hi => z i (by
        obtain rfl | h := eq_or_ne i b
        exacts [hz, (P.isZero_of_isStrictlyLE b i (by omega)).of_mono (t i).some.i]) (by omega))
      (fun i => finite_of_retract (HomologicalComplex.biprodXIso _ _ _).retract
        (finProj_biprod (finite_of_retract (t i).some (hP i)) (finProj_single _ _ (hP b) _))) Y
      (s.trans (DerivedCategory.Q.mapBiprod _ _ ≪≫ biprod.mapIso (.refl _)
        ((DerivedCategory.Q.commShiftIso (1 : ℤ)).app A)).symm.retract)
    exact perfect_cocone _ (inv_rot_of_distTriang _ hT) (perfect_shift hY (-1))
      (perfect_single _ b (hP b))

private theorem perfect_retract {X Y : DerivedCategory (ModuleCat.{u} k)} (r : Retract X Y)
    (hY : Perfect Y) : Perfect X := by
  obtain ⟨P, ⟨a, b, _, _⟩, hP, ⟨e⟩⟩ := hY
  exact perfect_retract_interval a (b - a).toNat P ‹_› (P.isStrictlyLE_of_le b _ (by omega)) hP X
    (r.trans e.symm.retract)

private theorem perfect_triangulated :
    (Perfect (k := k)).IsTriangulated where
  exists_zero := ⟨_, (DerivedCategory.singleFunctor (ModuleCat.{u} k) 0).map_isZero (isZero_zero _),
    perfect_single 0 0 (finProj_zero (isZero_zero _))⟩
  isStableUnderShiftBy n := ⟨fun _ h => perfect_shift h n⟩
  ext₂' _ hT h₁ h₃ := ObjectProperty.le_isoClosure _ _
    (perfect_cocone _ (inv_rot_of_distTriang _ hT) (perfect_shift h₃ (-1)) h₁)

private theorem main_proof : type_of% @OMA.S_mo_181124.main.{u} := by
  intro k _ X hX
  let := HasDerivedCategory.standard (ModuleCat.{u} k)
  exact hX Perfect perfect_triangulated ⟨perfect_iso⟩ ⟨perfect_retract⟩
    (perfect_single _ 0 ⟨inferInstance, inferInstance⟩)

end MO181124

theorem OMA.solution : type_of% @OMA.S_mo_181124.main := MO181124.main_proof
