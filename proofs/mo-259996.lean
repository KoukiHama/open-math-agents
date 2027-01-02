import OMAStatements.S_mo_259996

section
open OMA.S_mo_259996 CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open scoped MonObj

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [HasPullbacks C] {G : C} [GrpObj G] {U B : C}

private lemma pts (F : GBundle G U) {Z : C} (t : Z ⟶ pullback F.obj.hom F.obj.hom) :
    (∃! k : Z ⟶ G ⊗ F.obj.left, k ≫ F.canonicalMap = t) ↔
      ∃! g : Z ⟶ G, lift g (t ≫ pullback.snd _ _) ≫ F.mod.smul = t ≫ pullback.fst _ _ := by
  have c1 : F.canonicalMap ≫ pullback.fst _ _ = F.mod.smul := pullback.lift_fst _ _ _
  have c2 : F.canonicalMap ≫ pullback.snd _ _ = snd _ _ := pullback.lift_snd _ _ _
  constructor
  · rintro ⟨k, rfl, hu⟩
    refine ⟨k ≫ fst _ _, by simp [c1, c2], fun g hg => ?_⟩
    rw [← hu (lift g (k ≫ snd _ _)) (by apply pullback.hom_ext <;> simp_all), lift_fst]
  · rintro ⟨g, hg, hu⟩
    refine ⟨lift g (t ≫ pullback.snd _ _), by apply pullback.hom_ext <;> simp [c1, c2, hg], ?_⟩
    rintro k rfl
    rw [← hu (k ≫ fst _ _) (by simp [c1, c2])]
    simp [c2]

private lemma crit (F : GBundle G U) : IsIso F.canonicalMap ↔
    ∀ {Z : C} {x y : Z ⟶ F.obj.left}, x ≫ F.obj.hom = y ≫ F.obj.hom →
      ∃! g : Z ⟶ G, lift g x ≫ F.mod.smul = y := by
  simp only [isIso_iff_yoneda_map_bijective, Function.bijective_iff_existsUnique, pts]
  refine ⟨fun h Z x y e => ?_, fun h _ _ => h (by simp [pullback.condition])⟩
  obtain ⟨t, rfl, rfl⟩ : ∃ t : Z ⟶ pullback F.obj.hom F.obj.hom, t ≫ pullback.fst _ _ = y ∧ t ≫ pullback.snd _ _ = x :=
    ⟨_, pullback.lift_fst _ _ e.symm, pullback.lift_snd _ _ e.symm⟩
  exact h Z t

private lemma act (E : GBundle G B) (p : U ⟶ B) {Z : C} (g : Z ⟶ G) {x y : Z ⟶ pullback E.obj.hom p}
    (h : x ≫ pullback.snd E.obj.hom p = y ≫ pullback.snd E.obj.hom p) :
    lift g x ≫ (E.pullback p).mod.smul = y ↔
      lift g (x ≫ pullback.fst E.obj.hom p) ≫ E.mod.smul = y ≫ pullback.fst E.obj.hom p := by
  have h1 : (lift g x ≫ (E.pullback p).mod.smul) ≫ pullback.fst E.obj.hom p =
      lift g (x ≫ pullback.fst E.obj.hom p) ≫ E.mod.smul := by
    erw [Category.assoc, pullback.lift_fst, lift_whiskerLeft_assoc]
  have h2 : (lift g x ≫ (E.pullback p).mod.smul) ≫ pullback.snd E.obj.hom p = x ≫ pullback.snd E.obj.hom p := by
    erw [Category.assoc, pullback.lift_snd, lift_snd_assoc]
  exact ⟨fun e => h1.symm.trans (congrArg (· ≫ _) e), fun e => pullback.hom_ext (h1.trans e) (h2.trans h)⟩

private lemma desc {p : U ⟶ B} (hp : MonadicRightAdjoint (Over.pullback p)) (E : GBundle G B)
    [IsIso (E.pullback p).canonicalMap] : IsIso E.canonicalMap := by
  have := hp.eqv
  have := reflectsIsomorphisms_of_iso (Monad.comparisonForget hp.adj)
  let q : pullback E.obj.hom E.obj.hom ⟶ B := pullback.fst _ _ ≫ E.obj.hom
  let f : Over.mk (E.canonicalMap ≫ q) ⟶ Over.mk q := Over.homMk E.canonicalMap
  have : IsIso ((Over.pullback p).map f) := by
    refine (isIso_iff_yoneda_map_bijective _).2 fun V => ?_
    let e := (Over.mapPullbackAdj p).homEquiv V
    refine (Function.Bijective.of_comp_iff _ (e _).bijective).1 ?_
    rw [show (· ≫ (Over.pullback p).map f) ∘ e _ = e _ ∘ (· ≫ f) from
      funext fun k => ((Over.mapPullbackAdj p).homEquiv_naturality_right k f).symm]
    refine (e _).bijective.comp ((Function.bijective_iff_existsUnique _).2 fun w => ?_)
    have hw : w.left ≫ q = V.hom ≫ p := Over.w w
    obtain ⟨k, hk, hu⟩ : ∃! k, k ≫ E.canonicalMap = w.left := by
      have hx : (w.left ≫ pullback.snd _ _) ≫ E.obj.hom = V.hom ≫ p := by
        rw [Category.assoc, ← pullback.condition, hw]
      have hy : (w.left ≫ pullback.fst _ _) ≫ E.obj.hom = V.hom ≫ p := by rw [Category.assoc, hw]
      refine (pts E w.left).2 ((existsUnique_congr fun g => ?_).1 ((crit (E.pullback p)).1 ‹_›
        (x := pullback.lift _ V.hom hx) (y := pullback.lift _ V.hom hy) (by erw [pullback.lift_snd, pullback.lift_snd])))
      exact (act E p g (by erw [pullback.lift_snd, pullback.lift_snd])).trans (by erw [pullback.lift_fst, pullback.lift_fst])
    exact ⟨Over.homMk k (((reassoc_of% hk) q).trans hw), Over.OverMorphism.ext hk,
      fun k' hk' => Over.OverMorphism.ext (hu _ congr($(hk').left))⟩
  have := isIso_of_reflects_iso f (Over.pullback p)
  exact (Over.forget B).map_isIso f

private lemma triv (F : GBundle G U) (hF : F.IsTrivial) :
    (∃ s : U ⟶ F.obj.left, s ≫ F.obj.hom = 𝟙 U) ∧ IsIso F.canonicalMap := by
  obtain ⟨e, he⟩ := hF
  have hw : e.hom.left ≫ snd G U = F.obj.hom := Over.w e.hom
  refine ⟨⟨lift 1 (𝟙 U) ≫ e.inv.left, by simp [Over.w e.inv]⟩, (crit F).2 fun {_ x y} h =>
    (existsUnique_congr fun g => ?_).2 (existsUnique_eq (a' :=
      (y ≫ e.hom.left ≫ fst G U) / (x ≫ e.hom.left ≫ fst G U)))⟩
  rw [eq_div_iff_mul_eq', ← cancel_mono e.hom.left, Category.assoc, ← he, lift_whiskerLeft_assoc,
    ← lift_comp_fst_snd (x ≫ e.hom.left), lift_lift_associator_inv_assoc, lift_whiskerRight,
    CartesianMonoidalCategory.hom_ext_iff]
  simp [Hom.mul_def, hw, h]

private lemma isTriv (F : GBundle G U) (hs : ∃ s : U ⟶ F.obj.left, s ≫ F.obj.hom = 𝟙 U)
    [IsIso F.canonicalMap] : F.IsTrivial := by
  obtain ⟨s, hs⟩ := hs
  let := F.mod
  have H : ∀ {Z : C} {x y : Z ⟶ F.obj.left}, x ≫ F.obj.hom = y ≫ F.obj.hom → ∃! g : Z ⟶ G, g • x = y :=
    (crit F).1 ‹_›
  obtain ⟨d, hd, -⟩ : ∃! d : F.obj.left ⟶ G, d • (F.obj.hom ≫ s) = 𝟙 _ := H (by simp [hs])
  have hπ : ∀ {Z : C} (g : Z ⟶ G) (x : Z ⟶ F.obj.left), (g • x) ≫ F.obj.hom = x ≫ F.obj.hom :=
    fun g x => by simp [Hom.smul_def, F.smul_hom]
  have free : ∀ {Z : C} {g g' : Z ⟶ G} (x : Z ⟶ F.obj.left), g • x = g' • x → g = g' :=
    fun x h => (H (hπ _ x).symm).unique h rfl
  have key : ∀ {Z : C} (y : Z ⟶ F.obj.left), (y ≫ d) • (y ≫ F.obj.hom ≫ s) = y :=
    fun y => by rw [← ModObj.comp_smul, hd, Category.comp_id]
  have eqv : ∀ {Z : C} (g : Z ⟶ G) (x : Z ⟶ F.obj.left), (g • x) ≫ d = g * (x ≫ d) :=
    fun g x => free (x ≫ F.obj.hom ≫ s) (by rw [mul_smul, key, ← reassoc_of% (hπ g x), key])
  have h1 : s ≫ d = 1 := free s (by simpa [reassoc_of% hs] using key s)
  refine ⟨Over.isoMk ⟨lift d F.obj.hom, fst G U • (snd G U ≫ s), ?_, ?_⟩ (by simp), ?_⟩
  · rw [ModObj.comp_smul, lift_fst, lift_snd_assoc, hd]
  · apply CartesianMonoidalCategory.hom_ext <;> simp [eqv, hπ, h1, hs]
  · show (G ◁ lift d F.obj.hom) ≫ (α_ G G U).inv ≫ (μ[G] ▷ U) = F.mod.smul ≫ lift d F.obj.hom
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, whiskerRight_fst, lift_fst]
      rw [show F.mod.smul = fst G F.obj.left • snd G F.obj.left by simp [Hom.smul_def], eqv, Hom.mul_def,
        ← Category.assoc, ← Category.assoc]
      congr 1; apply CartesianMonoidalCategory.hom_ext <;> simp
    · simp [F.smul_hom]

theorem OMA.solution : type_of% @OMA.S_mo_259996.main := by
  intro C _ _ _ G _ B E
  refine exists_congr fun U => exists_congr fun p => and_congr_right fun ⟨hp⟩ =>
    ⟨fun h => ?_, fun ⟨hs, _⟩ => ?_⟩
  · have := (triv _ h).2
    exact ⟨(triv _ h).1, desc hp E⟩
  · have : IsIso (E.pullback p).canonicalMap := (crit _).2 fun {_ x y} h =>
      (existsUnique_congr fun g => act E p g h).2 ((crit E).1 ‹_›
        (by erw [Category.assoc, Category.assoc, pullback.condition]; exact (reassoc_of% h) p))
    exact isTriv _ hs

end
