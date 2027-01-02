import OMAStatements.S_mo_386554

namespace OMA.P_mo_386554

open CategoryTheory Opposite OMA.S_mo_386554

universe u

variable (D : Finset (ULift.{u} ℚ) → Subring (ULift.{u} ℚ))

/-- the fiber functor: ring maps to `ℚ` landing in some `D s` -/
def fib : CommRingCat.{u}ᵒᵖ ⥤ Type u where
  obj X := {φ : X.unop →+* ULift.{u} ℚ // ∃ s, ∀ a, φ a ∈ D s}
  map f := TypeCat.ofHom fun φ => ⟨φ.1.comp f.unop.hom, φ.2.imp fun _ h _ => h _⟩

/-- the inclusion of `D s`, as an element of the fiber functor -/
def gen (s : Finset (ULift.{u} ℚ)) : (fib D).Elements := ⟨op (.of (D s)), (D s).subtype, s, Subtype.prop⟩

/-- every element of the fiber functor receives a map from some `gen D s` -/
def arr (x : (fib D).Elements) (s) (h : ∀ a, x.2.1 a ∈ D s) : gen D s ⟶ x :=
  ⟨(CommRingCat.ofHom (x.2.1.codRestrict _ h)).op, rfl⟩

/-- the point of the big Zariski site attached to the directed family `D` -/
def mkPoint (hD : Monotone D) (hI : ∀ s x, ∃ t, s ≤ t ∧ x⁻¹ ∈ D t) :
    GrothendieckTopology.Point.{u} zariski.{u} := by
  have : IsCofiltered (fib D).Elements :=
    { nonempty := ⟨gen D ∅⟩
      cone_objs := fun x y => by
        obtain ⟨s, hs⟩ := x.2.2
        obtain ⟨t, ht⟩ := y.2.2
        exact ⟨_, arr D x (s ⊔ t) fun a => hD le_sup_left (hs a),
          arr D y _ fun a => hD le_sup_right (ht a), trivial⟩
      cone_maps := fun x y f g => by
        obtain ⟨s, hs⟩ := x.2.2
        refine ⟨_, arr D x s hs, Subtype.ext <| Quiver.Hom.unop_inj <| CommRingCat.hom_ext <|
          RingHom.ext fun a => Subtype.ext ?_⟩
        exact (congrArg (·.1 a) (arr D x s hs ≫ f).2).trans
          (congrArg (·.1 a) (arr D x s hs ≫ g).2).symm }
  refine ⟨fib D, this, initiallySmall_of_small_weakly_initial_set (Set.range (gen D)) fun x =>
    let ⟨s, hs⟩ := x.2.2
    ⟨_, ⟨s, rfl⟩, ⟨arr D x s hs⟩⟩, fun {X} R hR x => ?_⟩
  let K : GrothendieckTopology CommRingCat.{u}ᵒᵖ :=
    { sieves := fun X => {R | ∀ x, ∃ (Y : _) (f : Y ⟶ X) (_ : R f) (y : _), (fib D).map f y = x}
      top_mem' := fun X x => ⟨X, 𝟙 X, trivial, x, by simp⟩
      pullback_stable' := fun X Y S h hS y => by
        obtain ⟨Z, g, hg, z, hz⟩ := hS ((fib D).map h y)
        obtain ⟨w, a, b, e⟩ := IsCofiltered.cospan (C := (fib D).Elements)
          (CategoryOfElements.homMk ⟨Y, y⟩ ⟨X, _⟩ h rfl) (CategoryOfElements.homMk ⟨Z, z⟩ ⟨X, _⟩ g hz)
        refine ⟨_, a.1, ?_, _, a.2⟩
        show S (a.1 ≫ h)
        rw [show a.1 ≫ h = b.1 ≫ g from congrArg Subtype.val e]
        exact S.downward_closed hg _
      transitive' := fun X S hS R hR x => by
        obtain ⟨Y, g, hg, y, rfl⟩ := hS x
        obtain ⟨Z, k, hk, z, rfl⟩ := hR hg y
        exact ⟨Z, k ≫ g, hk, z, by simp⟩ }
  have hK : zariski ≤ K := by
    refine sInf_le fun A ι f hf ⟨φ, s, hs⟩ => ?_
    obtain ⟨i, hi⟩ : ∃ i, φ (f i) ≠ 0 := by
      by_contra! h
      exact RingHom.ker_ne_top φ <| top_le_iff.1 <|
        hf ▸ Ideal.span_le.2 (Set.range_subset_iff.2 h)
    obtain ⟨t, hst, hinv⟩ := hI s (φ (f i))
    have hu : IsUnit (φ.codRestrict (D t) (fun a => hD hst (hs a)) (f i)) :=
      .of_mul_eq_one ⟨_, hinv⟩ (Subtype.ext (mul_inv_cancel₀ hi))
    exact ⟨_, (CommRingCat.ofHom (algebraMap A (Localization.Away (f i)))).op, Sieve.ofArrows_mk _ _ i,
      ⟨(D t).subtype.comp (IsLocalization.Away.lift (f i) hu), t, fun _ => Subtype.prop _⟩,
      Subtype.ext (congrArg ((D t).subtype.comp) (IsLocalization.Away.lift_comp (f i) hu))⟩
  exact hK X hR x

end OMA.P_mo_386554

open CategoryTheory Opposite OMA.P_mo_386554 in
theorem OMA.solution : type_of% @OMA.S_mo_386554.main := by
  refine ⟨mkPoint (fun _ => ⊤) (fun _ _ _ => le_rfl) fun s _ => ⟨s, le_rfl, trivial⟩,
    mkPoint (fun s => .closure s) (fun _ _ h => Subring.closure_mono h) fun s x =>
      ⟨insert x⁻¹ s, Finset.subset_insert _ _, Subring.subset_closure (Finset.mem_insert_self _ _)⟩,
    ⟨NatIso.ofComponents (fun X => (Equiv.subtypeEquivRight fun φ =>
      ⟨fun _ => ?_, fun _ => ⟨∅, fun _ => trivial⟩⟩).toIso) fun _ => rfl⟩, ⟨fun e => ?_⟩⟩
  · have : Algebra.FinitePresentation ℤ X.obj.unop := X.property
    obtain ⟨S, hS⟩ := Algebra.FiniteType.out (R := ℤ) (A := X.obj.unop)
    exact ⟨S.image φ, fun a => Algebra.adjoin_le
      (S := subalgebraOfSubring (.comap φ (.closure (S.image φ))))
      (fun x hx => Subring.subset_closure (Finset.mem_image_of_mem φ hx)) (hS.ge trivial)⟩
  · obtain ⟨y, s, hs⟩ := e.inv.hom.app (op (.of (ULift ℚ))) ⟨.id _, ∅, fun _ => trivial⟩
    obtain ⟨p, hp, h⟩ := Nat.exists_infinite_primes (s.sup (·.down.den) + 1)
    have := Fact.mk h
    have hle : Subring.closure s ≤
        (Rat.padicValuation p).integer.comap ULift.ringEquiv.toRingHom :=
      Subring.closure_le.2 fun x hx => Rat.padicValuation_le_one_iff.2 <|
        Nat.not_dvd_of_pos_of_lt x.down.den_pos <| (Finset.le_sup (f := (·.down.den)) hx).trans_lt hp
    have := Rat.padicValuation_le_one_iff.1 (hle (map_ratCast y (p : ℚ)⁻¹ ▸ hs _))
    simp [h.ne_zero] at this
