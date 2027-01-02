import OMAStatements.S_mo_379129_c2

open CategoryTheory OMA.S_mo_379129_c2

theorem OMA.solution : type_of% @OMA.S_mo_379129_c2.main := by
  classical
  intro X Y _ _ F es full
  letI := es
  letI := full
  let r (y : Y) : X := F.objPreimage y
  let i (y : Y) : F.obj (r y) ≅ y := F.objObjPreimageIso y
  let L {y z : Y} (f : y ⟶ z) : r y ⟶ r z :=
    F.preimage ((i y).hom ≫ f ≫ (i z).inv)
  have mapL {y z : Y} (f : y ⟶ z) :
      F.map (L f) = (i y).hom ≫ f ≫ (i z).inv := by
    apply F.map_preimage
  have square {y z : Y} (f : y ⟶ z) :
      (i y).hom ≫ f = F.map (L f) ≫ (i z).hom := by
    rw [mapL]
    simp
  let extend {U W : Y ⥤ FintypeCat.{0}} (a : F ⋙ U ⟶ F ⋙ W) : U ⟶ W :=
    { app := fun y => U.map (i y).inv ≫ a.app (r y) ≫ W.map (i y).hom
      naturality := by
        intro y z f
        have eq₁ : f ≫ (i z).inv = (i y).inv ≫ F.map (L f) := by
          rw [mapL]
          simp
        have h := a.naturality (L f)
        change U.map (F.map (L f)) ≫ a.app (r z) =
          a.app (r y) ≫ W.map (F.map (L f)) at h
        simp only [Category.assoc]
        rw [← Functor.map_comp_assoc, eq₁, Functor.map_comp, Category.assoc, ← Category.assoc
          (U.map (F.map (L f))), h]
        simp only [Category.assoc, ← Functor.map_comp, ← square] }
  refine ⟨⟨⟨?_⟩, ⟨?_⟩⟩, ?_, ?_⟩
  · intro U W a
    refine ⟨extend a, ?_⟩
    apply NatTrans.ext
    funext x
    let g : r (F.obj x) ⟶ x := F.preimage (i (F.obj x)).hom
    have hg : F.map g = (i (F.obj x)).hom := F.map_preimage _
    have h := a.naturality g
    change U.map (F.map g) ≫ a.app x =
      a.app (r (F.obj x)) ≫ W.map (F.map g) at h
    change U.map (i (F.obj x)).inv ≫ a.app (r (F.obj x)) ≫
      W.map (i (F.obj x)).hom = a.app x
    rw [hg] at h
    rw [← h, ← Functor.map_comp_assoc]
    simp
  · intro U W a b h
    apply NatTrans.ext
    funext y
    have eq := congrArg (fun t : F ⋙ U ⟶ F ⋙ W => t.app (r y)) h
    change a.app (F.obj (r y)) = b.app (F.obj (r y)) at eq
    have ha := a.naturality (i y).hom
    have hb := b.naturality (i y).hom
    apply (cancel_epi (U.map (i y).hom)).mp
    rw [ha, hb, eq]
  · intro W
    constructor
    · rintro ⟨⟨x, hx⟩, h⟩
      refine ⟨⟨F.obj x, hx⟩, ?_⟩
      intro y z a b
      obtain ⟨g, hg⟩ := h (r y) (r z) (W.map (i y).inv a) (W.map (i z).inv b)
      change W.map (F.map g) (W.map (i y).inv a) = W.map (i z).inv b at hg
      refine ⟨(i y).inv ≫ F.map g ≫ (i z).hom, ?_⟩
      simp only [Functor.map_comp, FintypeCat.comp_apply, hg]
      rw [← FintypeCat.comp_apply, ← W.map_comp]
      simp
    · rintro ⟨⟨y, ⟨a⟩⟩, h⟩
      refine ⟨⟨r y, ⟨W.map (i y).inv a⟩⟩, ?_⟩
      intro x z a b
      obtain ⟨f, hf⟩ := h (F.obj x) (F.obj z) a b
      refine ⟨F.preimage f, ?_⟩
      change W.map (F.map (F.preimage f)) a = b
      simpa using hf
  · intro V
    constructor
    · rintro ⟨W, ⟨e⟩⟩ x k hk
      have h := e.hom.naturality k
      change W.map (F.map k) ≫ e.hom.app x = e.hom.app x ≫ V.map k at h
      rw [hk, W.map_id, Category.id_comp] at h
      apply (cancel_epi (e.hom.app x)).mp
      simpa only [Category.comp_id] using h.symm
    · intro h
      have same {x z : X} (a b : x ⟶ z) (hab : F.map a = F.map b) :
          V.map a = V.map b := by
        have e : F.map (a ≫ inv b) = 𝟙 (F.obj x) := by
          rw [F.map_comp, hab]
          simp
        have he := h x (a ≫ inv b) e
        calc
          V.map a = V.map ((a ≫ inv b) ≫ b) := by simp
          _ = V.map b := by rw [V.map_comp, he, Category.id_comp]
      let W : Y ⥤ FintypeCat.{0} :=
        { obj := fun y => V.obj (r y)
          map := fun f => V.map (L f)
          map_id := by
            intro y
            rw [← V.map_id]
            apply same
            rw [mapL, F.map_id]
            simp
          map_comp := by
            intro y z t f g
            rw [← V.map_comp]
            apply same
            rw [F.map_comp, mapL, mapL, mapL]
            simp }
      let g (x : X) : r (F.obj x) ⟶ x := F.preimage (i (F.obj x)).hom
      have hg (x : X) : F.map (g x) = (i (F.obj x)).hom := F.map_preimage _
      refine ⟨W, ⟨NatIso.ofComponents (fun x => V.mapIso (asIso (g x))) ?_⟩⟩
      intro x z f
      change V.map (L (F.map f)) ≫ V.map (g z) =
        V.map (g x) ≫ V.map f
      rw [← V.map_comp, ← V.map_comp]
      apply same
      rw [F.map_comp, F.map_comp, hg, hg, ← square]
