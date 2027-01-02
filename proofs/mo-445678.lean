import OMAStatements.S_mo_445678

/-!
# A relatively flat sheaf without nonzero coherent flat subobjects

Over a finite field, let A and B be successive rings of dual numbers.
The second infinitesimal generator acts on the polynomial module A[X]
by multiplication by the product of X and the first generator.
Flatness forces a finite subobject to contain arbitrarily high shifts
of every nonzero element in its image under the first generator.
-/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry Polynomial Scheme.Modules OMA.S_mo_445678
open scoped DualNumber

namespace FlatShift

instance {R : Type u} [Finite R] : Finite R[ε] := inferInstanceAs (Finite (R × R))

instance {R : Type u} [CommRing R] [IsLocalRing R] : IsLocalRing R[ε] :=
  .of_is_unit_or_is_unit_of_add_one fun h => by
    simp only [TrivSqZeroExt.isUnit_iff_isUnit_fst]
    exact IsLocalRing.isUnit_or_isUnit_of_add_one (congrArg TrivSqZeroExt.fst h)

instance {R : Type u} [CommRing R] [IsLocalRing R] [Finite R] : Subsingleton (Spec (.of R)) :=
  have : IsArtinianRing R := isArtinian_of_finite
  inferInstanceAs (Subsingleton (PrimeSpectrum R))

/-- Flatness transfers along a bijective ring map compatible with the two actions. -/
theorem flat_of_bij {R S N : Type u} [CommRing R] [CommRing S] [AddCommGroup N] [Module R N]
    [Module S N] (e : R →+* S) (he : Function.Bijective e) (h : ∀ (r : R) (n : N), e r • n = r • n)
    [Module.Flat S N] : Module.Flat R N := by
  let := e.toAlgebra
  have : IsScalarTower R S N := .of_algebraMap_smul h
  have : Module.Flat R S := RingHom.Flat.of_bijective he
  exact .trans R S N

/-- The global sections of a coherent module on a finite one-point spectrum are finite. -/
theorem finiteSections {R : CommRingCat.{u}} [Finite R] [Subsingleton (Spec R)] [Nonempty (Spec R)]
    (M : (Spec R).Modules) [M.IsQuasicoherent] [SheafOfModules.IsFiniteType.{u} M] :
    Finite (moduleSpecΓFunctor.obj M) := by
  obtain ⟨p, hp⟩ := SheafOfModules.IsFiniteType.exists_localGeneratorsData M
  obtain ⟨x⟩ := ‹Nonempty (Spec R)›
  obtain ⟨i, hi⟩ := ((Opens.coversTop_iff _ _).1 p.coversTop).exists_mem x
  obtain ⟨g, _⟩ : ∃ s : (M.over (⊤ : (Spec R).Opens)).GeneratingSections, s.IsFiniteType := by
    rw [← (p.X i).eq_bot_or_top.resolve_left fun h => by simp [h] at hi]
    exact ⟨_, hp.isFiniteType i⟩
  let F := (overEquiv (⊤ : (Spec R).Opens)).functor ⋙ restrictFunctor (Spec R).topIso.inv
  have P : Limits.PreservesColimitsOfSize.{u, u} F := by dsimp [F]; infer_instance
  let e : F.obj (M.over ⊤) ≅ M :=
    (restrictFunctor _).mapIso ((overFunctorEquiv _).app M) ≪≫
      ((restrictFunctorComp _ _).app M).symm ≪≫
      (restrictFunctorCongr (Spec R).topIso.inv_hom_id).app M ≪≫ restrictFunctorId.app M
  let g' := @SheafOfModules.GeneratingSections.map _ _ _ _ _ _ _ _ _ _ _ _ _ g F P
    (restrictUnitIso _).symm
  have : Finite (g.I →₀ R) := .of_injective _ DFunLike.coe_injective
  obtain ⟨q, _⟩ : ∃ q : (SheafOfModules.free g.I : (Spec R).Modules) ⟶ M, Epi q :=
    ⟨g'.π ≫ e.hom, epi_comp' g'.epi (IsIso.epi_of_iso e.hom)⟩
  obtain ⟨h, hh⟩ := (tilde.functor R).map_surjective
    ((tildeFinsupp g.I).hom ≫ q ≫ (asIso M.fromTildeΓ).inv)
  have : Epi h := (tilde.functor R).epi_of_epi_map (by
    rw [hh]; exact epi_comp' (@IsIso.epi_of_iso _ _ _ _ _ (tildeFinsupp g.I).isIso_hom)
      (epi_comp' ‹_› (@IsIso.epi_of_iso _ _ _ _ _ (asIso M.fromTildeΓ).isIso_inv)))
  exact .of_surjective h ((ModuleCat.epi_iff_surjective h).1 this)

variable (k : Type u) [Field k]

theorem CC : (C ε * C ε : k[ε][X]) = 0 := by simp [← C_mul]

/-- The second dual generator acts on polynomials by multiplication by εX. -/
def actionHom : k[ε][ε] →ₐ[k[ε]] k[ε][X] :=
  DualNumber.lift ⟨(Algebra.ofId _ _, C ε * X), by change C ε * X * (C ε * X) = 0; linear_combination X ^ 2 * CC k,
    fun _ => mul_comm (C ε * X : k[ε][X]) _⟩

def shiftModule : ModuleCat.{u} (CommRingCat.of k[ε][ε]) :=
  let _ := Module.compHom k[ε][X] (actionHom k).toRingHom
  .of _ k[ε][X]

/-- The one-term equational criterion for flatness lifts the same exact sequence. -/
theorem eps_exact {N : Type u} [AddCommGroup N] [Module k[ε] N] [Module.Flat k[ε] N] {x : N}
    (h : (ε : k[ε]) • x = 0) : ∃ y : N, x = (ε : k[ε]) • y := by
  obtain ⟨l, a, b, h1, h2⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero
    (f := fun _ : Fin 1 => (ε : k[ε])) (x := fun _ => x) (by simpa)
  choose c hc using fun j : Fin l => DualNumber.fst_eq_zero_iff_eps_dvd.1
    (show (a 0 j).fst = 0 by simpa using congrArg TrivSqZeroExt.snd (h2 j))
  exact ⟨∑ j, c j • b j, by simp [h1 0, Finset.smul_sum, hc, mul_smul]⟩

/-- A finite flat subobject of the shift vanishes. -/
theorem zero_mono {N : ModuleCat.{u} (CommRingCat.of k[ε][ε])} [Finite N]
    (hf : Module.Flat k[ε] ((ModuleCat.restrictScalars (algebraMap k[ε] k[ε][ε])).obj N))
    (g : N ⟶ shiftModule k) (_ : Mono g) : g = 0 := by
  let j (v : N) : k[ε][X] := g.hom v
  have act (b : k[ε][ε]) (v : N) : j (b • v) = actionHom k b * j v := g.hom.map_smul b v
  have first (v : N) : j (algebraMap k[ε] k[ε][ε] ε • v) = C ε * j v := by
    rw [act, AlgHom.commutes]; rfl
  have div (v : N) (h : C ε * j v = 0) : ∃ w : N, v = algebraMap k[ε] k[ε][ε] ε • w := by
    have hv : algebraMap k[ε] k[ε][ε] ε • v = 0 :=
      (ModuleCat.mono_iff_injective g).1 ‹_› ((first v).trans (h.trans g.hom.map_zero.symm))
    exact eps_exact k (N := (ModuleCat.restrictScalars (algebraMap k[ε] k[ε][ε])).obj N) (x := v) hv
  have zero (v : N) : C ε * j v = 0 := by
    by_contra h
    have hit (n : ℕ) : ∃ w : N, C ε * j w = C ε * j v * X ^ n := by
      induction n with
      | zero => exact ⟨v, by simp⟩
      | succ n ih =>
        obtain ⟨w, hw⟩ := ih
        have hz : j ((ε : k[ε][ε]) • w) = C ε * X * j w := by
          simp [act, actionHom]
        obtain ⟨y, hy⟩ := div ((ε : k[ε][ε]) • w) (by rw [hz]; linear_combination X * j w * CC k)
        exact ⟨y, by rw [← first, ← hy, hz, pow_succ, ← mul_assoc, ← hw]; ring⟩
    exact Set.infinite_of_injective_forall_mem (f := fun n => C ε * j v * X ^ n)
      (s := Set.range fun w => C ε * j w)
      (fun a b H => by simpa [h] using congrArg natDegree H) hit (Set.finite_range _)
  refine ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
  obtain ⟨w, rfl⟩ := div v (zero v)
  exact (first w).trans (zero w)

theorem mono_of_tilde {R : CommRingCat.{u}} {M N : ModuleCat.{u} R} (g : M ⟶ N)
    (h : Mono (tilde.map (R := R) g)) : Mono g :=
  (tilde.functor R).mono_of_mono_map h

end FlatShift

open FlatShift

set_option maxHeartbeats 1000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_445678.main) :=
  fun H => by
  suffices ∀ (k : Type u_1) [Field k] [Finite k], False from this (ULift (ZMod 2))
  intro k _ _
  let S := shiftModule k
  let φ : CommRingCat.of k[ε] ⟶ .of k[ε][ε] := CommRingCat.ofHom (algebraMap k[ε] k[ε][ε])
  let f := Spec.map φ
  let N (M : (Spec (.of k[ε][ε])).Modules) :=
    (ModuleCat.restrictScalars φ.hom).obj ((moduleSpecΓFunctor (R := .of k[ε][ε])).obj M)
  let iso := Scheme.ΓSpecIso (.of k[ε])
  let I (M) : Module Γ(Spec (.of k[ε]), ⊤) (N M) :=
    Module.compHom Γ(M, ⊤) (f.appLE ⊤ ⊤ le_rfl).hom
  have key (M) (a : k[ε]) (x : N M) : iso.inv a • x = a • x :=
    congrArg (fun r : Γ(Spec (.of k[ε][ε]), ⊤) => r • (show Γ(M, ⊤) from x))
      (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality φ) a).symm
  have flat : IsFlatOver f (tilde S) := by
    intro U V huv _ _
    obtain rfl | rfl := U.eq_bot_or_top
    · have := Module.subsingleton Γ(Spec (.of k[ε][ε]), ⊥) Γ(tilde S, ⊥)
      infer_instance
    obtain rfl | rfl := V.eq_bot_or_top
    · simp at huv
    have : Module.Flat k[ε] ((ModuleCat.restrictScalars φ.hom).obj S) :=
      .of_linearEquiv (M := k[ε][X]) { AddEquiv.refl _ with
        map_smul' := fun r (x : k[ε][X]) => show actionHom k (algebraMap _ _ r) * x = r • x by
          rw [AlgHom.commutes]; exact C_mul' _ _ }
    have : Module.Flat k[ε] (N (tilde S)) := .of_linearEquiv
      ((ModuleCat.restrictScalars φ.hom).mapIso (tilde.isoTop S)).toLinearEquiv.symm
    exact flat_of_bij (S := k[ε]) (N := N (tilde S)) iso.hom.hom
      (ConcreteCategory.bijective_of_isIso iso.hom) fun r x =>
        (key _ _ x).symm.trans (congrArg (· • x) (iso.hom_inv_id_apply r))
  obtain ⟨I, _, _, D, τ, hD, ⟨c⟩⟩ := H.1 f (tilde S) inferInstance flat
  have z i : τ.app i = 0 := by
    obtain ⟨_, ⟨_, _⟩, hf⟩ := hD i
    have := finiteSections (D.obj i)
    let a : tilde (R := .of k[ε][ε]) ((moduleSpecΓFunctor (R := .of k[ε][ε])).obj (D.obj i)) ⟶
        tilde (R := .of k[ε][ε]) S := fromTildeΓ (R := .of k[ε][ε]) (D.obj i) ≫ τ.app i
    let j : (moduleSpecΓFunctor (R := .of k[ε][ε])).obj (D.obj i) ⟶ S :=
      (tilde.fullyFaithfulFunctor (R := .of k[ε][ε])).preimage a
    have hj : (tilde.functor (.of k[ε][ε])).map j = a :=
      (tilde.fullyFaithfulFunctor (R := .of k[ε][ε])).map_preimage a
    have hi := isIso_fromTildeΓ_of_isQuasicoherent (R := .of k[ε][ε]) (D.obj i)
    have m : Mono a := @mono_comp _ _ _ _ _ _ (@IsIso.mono_of_iso _ _ _ _ _ hi) (τ.app i) ‹_›
    have : Mono j := mono_of_tilde (R := .of k[ε][ε]) j (by
      change Mono ((tilde.functor (.of k[ε][ε])).map j)
      rw [hj]
      exact m)
    have : Module.Flat Γ(Spec (.of k[ε]), ⊤) (N (D.obj i)) :=
      hf ⊤ ⊤ le_rfl (isAffineOpen_top _) (isAffineOpen_top _)
    have : Module.Flat k[ε] (N (D.obj i)) :=
      flat_of_bij (S := Γ(Spec (.of k[ε]), ⊤)) iso.inv.hom
        (ConcreteCategory.bijective_of_isIso iso.inv) (key _)
    apply (cancel_epi (fromTildeΓ (R := .of k[ε][ε]) (D.obj i))).mp
    change a = _ ≫ 0
    have ha : a = 0 := hj.symm.trans (by
      rw [zero_mono k this j ‹_›]
      exact tilde.map_zero (R := .of k[ε][ε]))
    exact ha.trans (Limits.comp_zero (f := fromTildeΓ (R := .of k[ε][ε]) (D.obj i))).symm
  have : 𝟙 (tilde S) = 0 := c.hom_ext fun i => by simp [z]
  have : 𝟙 S = 0 := (tilde.fullyFaithfulFunctor (R := .of k[ε][ε])).map_injective
    (((tilde.functor _).map_id S).trans (this.trans (tilde.map_zero (R := .of k[ε][ε])).symm))
  exact one_ne_zero (α := k[ε][X]) (ConcreteCategory.congr_hom this (1 : k[ε][X]))

end
