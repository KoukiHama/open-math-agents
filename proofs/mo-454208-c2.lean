import OMAStatements.S_mo_454208_c2

import Mathlib.Algebra.TrivSqZeroExt.Ideal
open OMA.S_mo_454208_c2
open AlgebraicGeometry CategoryTheory


open Limits

set_option maxHeartbeats 1200000 in
private theorem liftRoot {p : ℕ} (hp : p.Prime) (T : Scheme.{0}) (a : Gm T) :
    ∃ (U : Scheme.{0}) (f : U ⟶ T), Flat f ∧ Surjective f ∧
      ∃ g : Gm U, g ^ p = pull f a := by
  classical
  let A := Γ(T, ⊤)
  let P : Polynomial A := Polynomial.X ^ p - Polynomial.C (a : A)
  let B := AdjoinRoot P
  let m : A ⟶ CommRingCat.of B := CommRingCat.ofHom (algebraMap A B)
  let q := Spec.map m
  let t := T.toSpecΓ
  have hff : Module.FaithfullyFlat A B := by
    by_cases hA : Nontrivial A
    · letI := hA
      have hn : P.natDegree = p := Polynomial.natDegree_X_pow_sub_C
      haveI : Nonempty (Fin P.natDegree) := ⟨⟨0, hn ▸ hp.pos⟩⟩
      exact Module.FaithfullyFlat.of_linearEquiv A (Fin P.natDegree →₀ A)
        (AdjoinRoot.powerBasisAux' (Polynomial.monic_X_pow_sub_C (a : A) hp.ne_zero)).repr
    · haveI : Subsingleton A := not_nontrivial_iff_subsingleton.mp hA
      have hsub : Subsingleton B := Function.Surjective.subsingleton (AdjoinRoot.mk_surjective (g := P))
      letI := hsub
      exact Module.FaithfullyFlat.of_linearEquiv A A (LinearEquiv.ofSubsingleton B A)
  obtain ⟨hqf, hqs⟩ := (flat_and_surjective_SpecMap_iff m).mpr
    ((RingHom.faithfullyFlat_algebraMap_iff).mpr hff)
  let u := pullback.fst t q
  let v := pullback.snd t q
  refine ⟨_, u, inferInstance, inferInstance, ?_⟩
  let z := AdjoinRoot.root P
  have hz : z ^ p = algebraMap A B (a : A) := by
    have he := AdjoinRoot.eval₂_root P
    unfold P at he
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
      sub_eq_zero] at he
    exact he
  have hu : IsUnit z := (isUnit_pow_iff hp.ne_zero).mp
    (hz.symm ▸ a.isUnit.map (algebraMap A B))
  let b := Units.map (Scheme.ΓSpecIso (.of B)).inv.hom.toMonoidHom hu.unit
  refine ⟨pull v b, Units.ext ?_⟩
  change v.appTop.hom ((Scheme.ΓSpecIso (.of B)).inv.hom z) ^ p = u.appTop.hom ↑a
  rw [← map_pow, ← map_pow, hz]
  have hc : (Scheme.ΓSpecIso A).inv ≫ t.appTop ≫ u.appTop =
      m ≫ (Scheme.ΓSpecIso (.of B)).inv ≫ v.appTop := by
    rw [← Scheme.Hom.comp_appTop, show u ≫ t = v ≫ q from pullback.condition,
      Scheme.Hom.comp_appTop, Scheme.ΓSpecIso_inv_naturality_assoc]
  rw [Scheme.toSpecΓ_appTop, Iso.inv_hom_id_assoc] at hc
  exact (congrArg (fun f : A ⟶ Γ(pullback t q, ⊤) => f.hom (a : A)) hc).symm

set_option maxHeartbeats 1200000 in
private theorem noRoot {p : ℕ} (k B : Type) [Field k] [CharP k p] [CommRing B]
    [Nontrivial B] (f : LaurentPolynomial k →+* B) (hf : f.FormallySmooth)
    (z : B) (hz : z ^ p = f (LaurentPolynomial.T 1)) : False := by
  let A := LaurentPolynomial k
  let D := TrivSqZeroExt B B
  let π : D →+* B := (TrivSqZeroExt.fstHom B B B).toRingHom
  let b : D := ⟨f (LaurentPolynomial.T 1), 1⟩
  have hb : IsUnit b := TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
    ((LaurentPolynomial.isUnit_T 1).map f)
  let c := f.comp LaurentPolynomial.C
  let F : A →+* D := LaurentPolynomial.eval₂ ((TrivSqZeroExt.inlHom B B).comp c) hb.unit
  have hFb : F (LaurentPolynomial.T 1) = b := by
    unfold F
    rw [LaurentPolynomial.eval₂_T, zpow_one, IsUnit.unit_spec]
  have hF : π.comp F = f := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial k))
    apply Polynomial.ringHom_ext
    · intro a
      change π (F (Polynomial.toLaurent (Polynomial.C a))) =
        f (Polynomial.toLaurent (Polynomial.C a))
      rw [Polynomial.toLaurent_C]
      rw [show F (LaurentPolynomial.C a) = TrivSqZeroExt.inl (c a) from LaurentPolynomial.eval₂_C ..]
      rfl
    · change π (F (Polynomial.toLaurent Polynomial.X)) =
        f (Polynomial.toLaurent Polynomial.X)
      rw [Polynomial.toLaurent_X, hFb]
      rfl
  letI : Algebra A B := f.toAlgebra
  letI : Algebra A D := F.toAlgebra
  letI : Algebra.FormallySmooth A B := hf.toAlgebra
  let πa : D →ₐ[A] B := ⟨π, RingHom.congr_fun hF⟩
  have hn : IsNilpotent (RingHom.ker πa.toRingHom) :=
    ⟨2, TrivSqZeroExt.kerIdeal_sq B B⟩
  let L := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id A B) πa
    TrivSqZeroExt.fst_surjective hn
  have he : L z ^ p = b := by
    rw [← map_pow, hz]
    change L (algebraMap A B (LaurentPolynomial.T 1)) = b
    rw [L.commutes]
    change F (LaurentPolynomial.T 1) = b
    exact hFb
  have hpB : (p : B) = 0 := by
    rw [← map_natCast c, CharP.cast_eq_zero k p, map_zero]
  have hs := congrArg TrivSqZeroExt.snd he
  change TrivSqZeroExt.snd (L z ^ p) = (1 : B) at hs
  rw [TrivSqZeroExt.snd_pow, ← Nat.cast_smul_eq_nsmul B, hpB, zero_smul] at hs
  exact zero_ne_one hs

set_option maxHeartbeats 1200000 in
theorem OMA.solution : type_of% @OMA.S_mo_454208_c2.main := by
  intro p hp
  refine ⟨?_, ?_, ?_⟩
  · intro K _ _ x y
    let e := Units.mapEquiv (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv.toMulEquiv
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (e (x / y) : K) hp.pos
    have hn : z ≠ 0 := by
      intro h
      rw [h, zero_pow hp.ne_zero] at hz
      exact (e (x / y)).ne_zero hz.symm
    refine ⟨e.symm (Units.mk0 z hn), ?_⟩
    rw [act, ← eq_div_iff_mul_eq']
    apply e.injective
    rw [map_pow, MulEquiv.apply_symm_apply]
    exact Units.ext hz
  · intro T x y
    obtain ⟨U, f, hf, hs, g, hg⟩ := liftRoot hp T (x / y)
    exact ⟨U, f, hf, hs, g, eq_div_iff_mul_eq'.mp (by rwa [map_div] at hg)⟩
  · intro k _ _ U _ f hf
    rintro ⟨g, hg⟩
    rw [map_one, act, mul_one] at hg
    obtain ⟨u⟩ := ‹Nonempty U›
    let i := U.affineCover.idx u
    let V := U.affineCover.X i
    let h : V ⟶ U := U.affineCover.f i
    obtain ⟨v, hv⟩ := U.affineCover.covers u
    letI : Nonempty V := ⟨v⟩
    letI : Nonempty (⊤ : V.Opens) := ⟨⟨v, trivial⟩⟩
    have hs : (h ≫ f).appTop.hom.Smooth :=
      HasRingHomProperty.appTop (P := @Smooth) _ 
        (HasRingHomProperty.comp_of_isOpenImmersion (P := @Smooth) h f hf)
    let c := (Scheme.ΓSpecIso (.of (LaurentPolynomial k))).inv.hom
    let φ := (h ≫ f).appTop.hom.comp c
    have hφ : φ.FormallySmooth := (RingHom.FormallySmooth.of_bijective
      (Scheme.ΓSpecIso (.of (LaurentPolynomial k))).symm.commRingCatIsoToRingEquiv.bijective).comp
      hs.formallySmooth
    have he := congrArg (fun a : Gm U => h.appTop.hom (a : Γ(U, ⊤))) hg
    change h.appTop.hom ((g : Γ(U, ⊤)) ^ p) =
      h.appTop.hom (f.appTop.hom (c (LaurentPolynomial.T 1))) at he
    rw [map_pow] at he
    exact noRoot k Γ(V, ⊤) φ hφ _ he
