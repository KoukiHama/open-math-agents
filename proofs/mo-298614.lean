import OMAStatements.S_mo_298614

section

open CategoryTheory AlgebraicGeometry Opposite
open scoped MonObj
open OMA.S_mo_298614

namespace OMA_Helpers

noncomputable section

universe u

structure Plane (A : Type u) where
  x : A
  y : A

theorem Plane.ext {A : Type u} {a b : Plane A} (hx : a.x = b.x) (hy : a.y = b.y) : a = b :=
  congrArg₂ mk hx hy

variable {A B : Type u} [CommRing A] [CommRing B]

-- A symmetric cocycle over the integers, equal to x*y + (x*y)^2 in characteristic two.
-- It gives a commutative group law on the affine plane over every commutative ring.
def cocycle (x y : A) : A := x*y*(1+2*x^2+3*x*y+2*y^2)

instance : Zero (Plane A) := ⟨⟨0, 0⟩⟩
instance : Add (Plane A) := ⟨fun a b => ⟨a.x+b.x, a.y+b.y+cocycle a.x b.x⟩⟩
instance : Neg (Plane A) := ⟨fun a => ⟨-a.x, -(a.y+cocycle (-a.x) a.x)⟩⟩

@[simp] theorem add_def (a b : Plane A) : a+b = ⟨a.x+b.x, a.y+b.y+cocycle a.x b.x⟩ := rfl

instance : AddCommGroup (Plane A) :=
  { AddGroup.ofLeftAxioms
      (fun a b c : Plane A => Plane.ext (add_assoc a.x b.x c.x) (by simp only [add_def, cocycle]; ring))
      (fun a => Plane.ext (zero_add _) (show 0+a.y+cocycle 0 a.x = a.y by simp [cocycle]))
      (fun a => Plane.ext (neg_add_cancel _) ((add_assoc _ _ _).trans (neg_add_cancel _))) with
    add_comm := fun a b => Plane.ext (add_comm _ _) (by simp only [add_def, cocycle]; ring) }

def planeMap (f : A →+* B) : Plane A →+ Plane B :=
  AddMonoidHom.mk' (fun a => ⟨f a.x, f a.y⟩) fun _ _ => by simp [cocycle, map_ofNat]

def shearPlane (s : A) : Plane A →+ Plane A :=
  AddMonoidHom.mk' (fun a => ⟨0, s*a.x⟩) fun _ _ => by simp [cocycle, mul_add]

variable {K : Type u} [Field K]

abbrev Base (K : Type u) [Field K] := Over (Spec (.of K))

def scalars (T : Base K) : K →+* Γ(T.left, ⊤) :=
  ((Scheme.ΓSpecIso (.of K)).inv ≫ T.hom.appTop).hom

def points (K : Type u) [Field K] : (Base K)ᵒᵖ ⥤ CommGrpCat.{u} where
  obj T := .of (Multiplicative (Plane Γ(T.unop.left, ⊤)))
  map f := CommGrpCat.ofHom (planeMap f.unop.left.appTop.hom).toMultiplicative
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev aff (K : Type u) [Field K] : Base K :=
  Over.mk (𝔸(ULift (Fin 2); Spec (.of K)) ↘ Spec (.of K))

def pointsRepresentable (K : Type u) [Field K] :
    (points K ⋙ forget CommGrpCat).RepresentableBy (aff K) where
  homEquiv {T} :=
    letI : T.left.Over (Spec (.of K)) := ⟨T.hom⟩
    (⟨fun f => ⟨f.left, ⟨Over.w f⟩⟩, fun f => Over.homMk f.1 f.2.1, fun _ => rfl, fun _ => rfl⟩ :
      (T ⟶ aff K) ≃ {f : T.left ⟶ (aff K).left // f.IsOver (Spec (.of K))}).trans <|
      (AffineSpace.homOverEquiv _).trans
      (⟨fun v => ⟨v ⟨0⟩, v ⟨1⟩⟩, fun a i => ![a.x, a.y] i.down,
        fun v => funext fun ⟨i⟩ => by fin_cases i <;> rfl, fun _ => rfl⟩ : _ ≃ Plane Γ(T.left, ⊤))
  homEquiv_comp _ _ := rfl

instance : CommGrpObj (aff K) :=
  CommGrpObj.ofRepresentableBy (aff K) (points K) (pointsRepresentable K)

def group (K : Type u) [Field K] : CommGrp (Base K) := ⟨aff K⟩

abbrev iso (K : Type u) [Field K] :=
  yonedaGrpObjIsoOfRepresentableBy (aff K) (points K ⋙ forget₂ _ GrpCat) (pointsRepresentable K)

abbrev basePt (K : Type u) [Field K] : Base K := Over.mk (𝟙 _)

-- The rational points of the group over the base field form the plane over that field.
def fieldCoords : Additive (basePt K ⟶ aff K) ≃+ Plane K :=
  (MulEquiv.toAdditiveLeft ((iso K).app (op (basePt K))).groupIsoToMulEquiv).trans
    { planeMap (Scheme.ΓSpecIso (.of K)).hom.hom with
      invFun := planeMap (Scheme.ΓSpecIso (.of K)).inv.hom
      left_inv := fun _ => Plane.ext (Iso.hom_inv_id_apply _ _) (Iso.hom_inv_id_apply _ _)
      right_inv := fun _ => Plane.ext (Iso.inv_hom_id_apply _ _) (Iso.inv_hom_id_apply _ _) }

abbrev EndRing (K : Type u) [Field K] := EndAdd (group K)

def act (f : EndRing K) : Plane K →+ Plane K :=
  fieldCoords.toAddMonoidHom.comp <| (MonoidHom.toAdditive
    ((yonedaGrp.map f.toMul).app (op (basePt K))).hom).comp fieldCoords.symm.toAddMonoidHom

theorem act_add (f g : EndRing K) (q : Plane K) : act (f+g) q = act f q + act g q :=
  (congrArg fieldCoords (MonObj.comp_mul _ _ _)).trans (map_add fieldCoords _ _)

theorem act_zero (q : Plane K) : act (0 : EndRing K) q = 0 :=
  (congrArg fieldCoords (MonObj.comp_one _)).trans (map_zero fieldCoords)

theorem act_mul (f g : EndRing K) (q : Plane K) : act (f*g) q = act f (act g q) := by
  change _ = fieldCoords (.ofMul ((fieldCoords.symm (fieldCoords (.ofMul (_ ≫ g.toMul.hom.hom)))).toMul ≫ _))
  rw [fieldCoords.symm_apply_apply]
  exact congrArg fieldCoords
    (Category.assoc (fieldCoords.symm q).toMul g.toMul.hom.hom f.toMul.hom.hom).symm

def shearNat (c : K) : points K ⋙ forget₂ _ GrpCat ⟶ points K ⋙ forget₂ _ GrpCat where
  app T := GrpCat.ofHom (shearPlane (scalars T.unop c)).toMultiplicative
  naturality T _ f := GrpCat.ext fun a : Plane Γ(T.unop.left, ⊤) =>
    Plane.ext (map_zero f.unop.left.appTop.hom).symm
      ((congrArg (fun g => ((Scheme.ΓSpecIso (.of K)).inv ≫ g.appTop) c * f.unop.left.appTop a.x)
        (Over.w f.unop)).symm.trans (map_mul f.unop.left.appTop.hom _ _).symm)

-- The endomorphism (x, y) to (0, c x), defined on the functor of points.
def shear (c : K) : EndRing K :=
  .ofMul (yonedaGrp.preimage (X := (group K).toGrp) (Y := (group K).toGrp)
    ((iso K).hom ≫ shearNat c ≫ (iso K).inv))

theorem act_shear (c : K) (q : Plane K) : act (shear c) q = ⟨0, c*q.x⟩ := by
  simp only [act, shear, toMul_ofMul, Functor.map_preimage]
  let e := (pointsRepresentable K).homEquiv (X := basePt K)
  change planeMap (Scheme.ΓSpecIso (.of K)).hom.hom (e (e.symm (shearPlane (scalars (basePt K) c)
    (e (e.symm (planeMap (Scheme.ΓSpecIso (.of K)).inv.hom q)))))) = _
  erw [e.apply_symm_apply, e.apply_symm_apply]
  exact Plane.ext (map_zero (Scheme.ΓSpecIso (.of K)).hom.hom) (show (Scheme.ΓSpecIso (.of K)).hom
    ((Scheme.ΓSpecIso (.of K)).inv c * (Scheme.ΓSpecIso (.of K)).inv q.x) = c * q.x by simp)

theorem affSmooth : Smooth (𝔸(ULift (Fin 2); Spec (.of K)) ↘ Spec (.of K)) := by
  have : Smooth (Spec.map (CommRingCat.ofHom (MvPolynomial.C (R := K) (σ := ULift.{u} (Fin 2))))) :=
    (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr (RingHom.smooth_algebraMap.mpr ⟨inferInstance, inferInstance⟩)
  rw [(Iso.inv_comp_eq _).mp (AffineSpace.SpecIso_inv_over _)]
  infer_instance

variable [CharP K 2]

theorem double_plane (q : Plane K) : q+q = ⟨0, cocycle q.x q.x⟩ := by
  simp [CharTwo.add_self_eq_zero]

theorem torsion_x {q : Plane K} (h : q+q = 0) : q.x = 0 ∨ q.x = 1 := by
  have he : cocycle q.x q.x = 0 := congrArg Plane.y ((double_plane q).symm.trans h)
  unfold cocycle at he
  refine (mul_eq_zero.mp (eq_zero_of_pow_eq_zero (n := 2) (?_ : (q.x * (q.x+1))^2 = 0))).imp_right
    CharTwo.add_eq_zero.mp
  linear_combination he + (q.x^3-3*q.x^4) * (CharTwo.two_eq_zero : (2:K) = 0)

theorem vertical_double [IsAlgClosed K] (y : K) : ∃ q : Plane K, q+q = ⟨0,y⟩ := by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (Polynomial.X^4 + Polynomial.X^2 - Polynomial.C y)
    (ne_of_eq_of_ne (b := (4 : WithBot ℕ)) (by compute_degree!) (by decide))
  refine ⟨⟨x,0⟩, (double_plane _).trans (congrArg (Plane.mk 0) ?_)⟩
  simp [cocycle] at hx ⊢
  linear_combination hx + 3*x^4 * (CharTwo.two_eq_zero : (2:K) = 0)

-- Modulo doubled points, the points killed by doubling have two classes.
theorem act_torsion_cases [IsAlgClosed K] (f : EndRing K) (q : Plane K)
    (hf : ∀ r : Plane K, act f (r+r) = 0) (hq : q+q = 0) :
    act f q = 0 ∨ act f q = act f ⟨1,0⟩ := by
  obtain ⟨r, hr⟩ := vertical_double q.y
  rcases torsion_x hq with h | h
  · left
    rw [show q = r+r by rw [hr]; exact Plane.ext h rfl, hf]
  · right
    rw [show q = ⟨1,0⟩ + (r+r) by rw [hr]; exact Plane.ext (by simp [h]) (by simp [cocycle]),
      map_add, hf, add_zero]

local instance : Algebra (ZMod 2) K := ZMod.algebra K 2

def evalIdeal [IsAlgClosed K] (W : Submodule (ZMod 2) K) : Ideal (EndRing K)ᵐᵒᵖ where
  carrier := {f | (∀ q : Plane K, act f.unop (q+q) = 0) ∧ ∃ w ∈ W, act f.unop ⟨1,0⟩ = ⟨0,w⟩}
  zero_mem' := ⟨fun _ => act_zero _, 0, W.zero_mem, act_zero _⟩
  add_mem' := fun ⟨hf, a, ha, h⟩ ⟨hg, b, hb, h'⟩ =>
    ⟨fun q => (act_add _ _ _).trans (by rw [hf, hg, add_zero]), a+b, W.add_mem ha hb,
      (act_add _ _ _).trans (by rw [h, h']; simp [cocycle])⟩
  smul_mem' g f := fun ⟨hf, w, hw, h⟩ =>
    ⟨fun q => (act_mul _ _ _).trans (by rw [map_add, hf]), by
      rcases act_torsion_cases f.unop (act g.unop ⟨1,0⟩) hf (by
        rw [← map_add, show (⟨1,0⟩ + ⟨1,0⟩ : Plane K) = 0 from
          (double_plane _).trans (congrArg (Plane.mk 0) (by
            simp only [cocycle]
            linear_combination 4 * (CharTwo.two_eq_zero : (2:K) = 0))), map_zero]) with h' | h'
      · exact ⟨0, W.zero_mem, (act_mul _ _ _).trans h'⟩
      · exact ⟨w, hw, (act_mul _ _ _).trans (h'.trans h)⟩⟩

-- The evaluation of any finite generating set spans a finite subspace over ZMod 2.
theorem end_not_noetherian [IsAlgClosed K] : ¬ IsNoetherianRing (EndRing K)ᵐᵒᵖ := by
  intro _
  obtain ⟨S, hS⟩ := IsNoetherian.noetherian (evalIdeal (⊤ : Submodule (ZMod 2) K))
  let value := fun f : (EndRing K)ᵐᵒᵖ => (act f.unop ⟨1,0⟩).y
  let W := Submodule.span (ZMod 2) (value '' S)
  have hle : evalIdeal ⊤ ≤ evalIdeal W := by
    conv_lhs => rw [← hS]
    refine Submodule.span_le.mpr fun f hf => ?_
    have h : f ∈ evalIdeal ⊤ := hS ▸ Submodule.subset_span hf
    obtain ⟨h1, w, -, h2⟩ := h
    exact ⟨h1, _, Submodule.subset_span ⟨f, hf, rfl⟩, h2.trans (by simp [value, h2])⟩
  have : W = ⊤ := eq_top_iff.2 fun c _ => by
    obtain ⟨-, w, hw, h⟩ := hle (show MulOpposite.op (shear c) ∈ evalIdeal ⊤ from
      ⟨fun q => by rw [double_plane, MulOpposite.unop_op, act_shear]; exact congrArg (Plane.mk 0) (mul_zero c),
        c, trivial, by simp [act_shear]⟩)
    simp [act_shear] at h
    exact h ▸ hw
  have : Module.Finite (ZMod 2) K := ⟨this ▸ Submodule.fg_span (S.finite_toSet.image value)⟩
  have : Finite K := Module.finite_of_finite (ZMod 2)
  exact not_finite K

end
end OMA_Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_298614.main) := by
  intro h
  let K := AlgebraicClosure (ULift (ZMod 2))
  exact OMA_Helpers.end_not_noetherian (h K (OMA_Helpers.group K)
    (inferInstanceAs (LocallyOfFiniteType (𝔸(ULift (Fin 2); Spec (.of K)) ↘ _)))
    (inferInstanceAs (QuasiCompact (𝔸(ULift (Fin 2); Spec (.of K)) ↘ _)))
    OMA_Helpers.affSmooth (inferInstanceAs (ConnectedSpace 𝔸(ULift (Fin 2); Spec (.of K))))).2

end
