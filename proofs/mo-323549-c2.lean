import OMAStatements.S_mo_323549_c2

open OMA.S_mo_323549_c2

theorem OMA.solution : type_of% @OMA.S_mo_323549_c2.main := by
  intro X BG BH EG EH G H _ _ _ _ θ π ρ Bθ F f ontoπ orbitG invρ orbitH freeH compF equivF
  let r := rel θ f π
  let pack (a : PB f π × H) : PB (fun x => Bθ (f x)) ρ :=
    ⟨(a.1.val.1, a.2 • F a.1.val.2), by
      change Bθ (f a.1.val.1) = ρ (a.2 • F a.1.val.2)
      rw [invρ, compF, a.1.property]⟩
  let A : Quot r → PB (fun x => Bθ (f x)) ρ := Quot.lift pack (by
    intro a b hab
    obtain ⟨g, hx, he, hh⟩ := hab
    apply Subtype.ext
    change (a.1.val.1, a.2 • F a.1.val.2) = (b.1.val.1, b.2 • F b.1.val.2)
    rw [hx, he, equivF, ← mul_smul, hh])
  have injA : Function.Injective A := by
    intro z w
    refine Quot.inductionOn z (fun a => ?_)
    refine Quot.inductionOn w (fun b hab => ?_)
    have hx : a.1.val.1 = b.1.val.1 := congrArg (fun u => u.val.1) hab
    have he : a.2 • F a.1.val.2 = b.2 • F b.1.val.2 := congrArg (fun u => u.val.2) hab
    have hp : π a.1.val.2 = π b.1.val.2 := by
      rw [← a.1.property, ← b.1.property, hx]
    obtain ⟨g, hg⟩ := orbitG _ _ hp
    have hh : b.2 * θ g = a.2 := by
      apply freeH _ _ (F a.1.val.2)
      simpa only [hg, equivF, mul_smul] using he.symm
    exact Quot.sound ⟨g, hx.symm, hg, hh⟩
  have surjA : Function.Surjective A := by
    intro b
    obtain ⟨e, he⟩ := ontoπ (f b.val.1)
    have hr : ρ (F e) = ρ b.val.2 := by
      rw [compF, he]
      exact b.property
    obtain ⟨h, hh⟩ := orbitH _ _ hr
    refine ⟨Quot.mk r (⟨(b.val.1, e), he.symm⟩, h), Subtype.ext ?_⟩
    exact Prod.ext rfl hh.symm
  let act (h : H) : Quot r → Quot r :=
    Quot.map (fun a : PB f π × H => (a.1, h * a.2)) (by
      intro a b hab
      obtain ⟨g, hx, he, hh⟩ := hab
      exact ⟨g, hx, he, by change (h * b.2) * θ g = h * a.2; rw [mul_assoc, hh]⟩)
  letI inst : MulAction H (Quot r) :=
    { smul := act
      one_smul := fun z => Quot.inductionOn z (fun a => by
        change Quot.mk r (a.1, 1 * a.2) = Quot.mk r a
        rw [one_mul])
      mul_smul := fun h k z => Quot.inductionOn z (fun a => by
        change Quot.mk r (a.1, (h * k) * a.2) = Quot.mk r (a.1, h * (k * a.2))
        rw [mul_assoc]) }
  have act_mk (h : H) (a : PB f π × H) :
      h • Quot.mk r a = Quot.mk r (a.1, h * a.2) := rfl
  have base_act (h : H) (z : Quot r) : (A (h • z)).val.1 = (A z).val.1 :=
    Quot.inductionOn z (fun _ => rfl)
  have fiber_act (h : H) (z : Quot r) : (A (h • z)).val.2 = h • (A z).val.2 := by
    refine Quot.inductionOn z (fun a => ?_)
    change (h * a.2) • F a.1.val.2 = h • (a.2 • F a.1.val.2)
    rw [mul_smul]
  let q (z : Quot r) := (A z).val.1
  refine ⟨inst, q, fun h p k => act_mk h (p, k), fun _ _ => rfl, ?_, ?_, ?_, A, ⟨injA, surjA⟩, ?_⟩
  · intro x
    obtain ⟨e, he⟩ := ontoπ (f x)
    exact ⟨Quot.mk r (⟨(x, e), he.symm⟩, 1), rfl⟩
  · intro h z hz
    have he := (fiber_act h z).symm.trans (congrArg (fun u => (A u).val.2) hz)
    exact freeH _ _ (A z).val.2 (he.trans (one_smul H _).symm)
  · intro z w
    constructor
    · intro hq
      have hr : ρ (A z).val.2 = ρ (A w).val.2 :=
        (A z).property.symm.trans ((congrArg (fun x => Bθ (f x)) hq).trans (A w).property)
      obtain ⟨h, hh⟩ := orbitH _ _ hr
      refine ⟨h, injA (Subtype.ext (Prod.ext ?_ ?_))⟩
      · exact hq.symm.trans (base_act h z).symm
      · exact hh.trans (fiber_act h z).symm
    · rintro ⟨h, rfl⟩
      exact (base_act h z).symm
  · intro A'
    constructor
    · rintro ⟨hb, hf, hunit⟩
      funext z
      refine Quot.inductionOn z (fun a => Subtype.ext (Prod.ext (hb _) ?_))
      have hmk : a.2 • Quot.mk r (a.1, 1) = Quot.mk r a := by
        rw [act_mk, mul_one]
      change (A' (Quot.mk r a)).val.2 = a.2 • F a.1.val.2
      rw [← hmk, hf, hunit]
    · rintro rfl
      exact ⟨fun _ => rfl, fiber_act, fun p => one_smul H (F p.val.2)⟩
