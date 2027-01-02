import OMAStatements.S_mo_323012
import Mathlib

namespace W226

open CategoryTheory Metric Set

universe u

abbrev I : Type u := ULift.{u} (Icc (-1 : ℝ) 1)

noncomputable def toI (t : ℝ) : I.{u} := ⟨projIcc (-1) 1 (by norm_num) t⟩

lemma val_toI {t : ℝ} (ht : |t| ≤ 1) : ((toI.{u} t).down : ℝ) = t :=
  by rw [toI, projIcc_of_mem _ (abs_le.1 ht)]

lemma toI_val (y : I.{u}) : toI y.down = y := congrArg ULift.up (projIcc_val _ _)

lemma nv (v : Fin 1 → ℝ) : ‖v‖ = |v 0| := by simp [Pi.norm_def]

noncomputable def edge : PartialEquiv (Fin 1 → ℝ) I.{u} where
  toFun v := toI (v 0)
  invFun y _ := y.down
  source := ball 0 1
  target := {y | |(y.down : ℝ)| < 1}
  map_source' v hv := by
    rw [mem_ball_zero_iff, nv] at hv
    show |((toI.{u} (v 0)).down : ℝ)| < 1
    rwa [val_toI hv.le]
  map_target' y hy := by rwa [mem_ball_zero_iff, nv]
  left_inv' v hv := funext fun i => by
    rw [mem_ball_zero_iff, nv] at hv
    rw [val_toI hv.le, Subsingleton.elim i 0]
  right_inv' y _ := toI_val y

noncomputable def cmap : ∀ n, ULift.{u} (Fin (2 - n)) → PartialEquiv (Fin n → ℝ) I.{u}
  | 0, i => PartialEquiv.single ![] (toI (![1, -1] i.down))
  | 1, _ => edge
  | _ + 2, i => absurd i.down.isLt (by omega)

noncomputable def cw : Topology.CWComplex (univ : Set I.{u}) :=
  have a1 : ∀ k : Fin 2, |![(1 : ℝ), -1] k| = 1 := by simp [Fin.forall_fin_two]
  have inj : ∀ {s t : ℝ}, |s| ≤ 1 → |t| ≤ 1 → toI.{u} s = toI t → s = t := fun hs ht h => by
    rw [← val_toI.{u} hs, ← val_toI.{u} ht, h]
  Topology.CWComplex.mkFinite univ _ cmap
    (Filter.eventually_atTop.2 ⟨2, fun n _ => ⟨fun i => by have := i.down.isLt; omega⟩⟩)
    (fun _ => inferInstance)
    (fun n i => match n, i with
      | 0, _ => by simp [cmap, ball, Matrix.empty_eq, eq_univ_iff_forall]
      | 1, _ => rfl
      | _ + 2, i => absurd i.down.isLt (by omega))
    (fun n i => match n, i with
      | 0, _ => continuousOn_const
      | 1, _ => (continuous_uliftUp.comp (continuous_projIcc.comp (continuous_apply 0))).continuousOn
      | _ + 2, i => absurd i.down.isLt (by omega))
    (fun n i => match n, i with
      | 0, _ => continuousOn_const
      | 1, _ => (continuous_pi fun _ => continuous_subtype_val.comp continuous_uliftDown).continuousOn
      | _ + 2, i => absurd i.down.isLt (by omega))
    (by
      rintro ⟨n, i⟩ - ⟨m, j⟩ - hne
      refine disjoint_left.2 ?_
      rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, h⟩
      rw [mem_ball_zero_iff] at hv hw
      apply hne
      match n, i, m, j with
      | 0, ⟨i⟩, 0, ⟨j⟩ =>
        have := inj (a1 j).le (a1 i).le h
        fin_cases i <;> fin_cases j <;> first | rfl | norm_num at this
      | 0, ⟨i⟩, 1, _ =>
        rw [nv] at hw
        exact (hw.ne (inj hw.le (a1 i).le h ▸ a1 i)).elim
      | 1, _, 0, ⟨j⟩ =>
        rw [nv] at hv
        exact (hv.ne (inj (a1 j).le hv.le h ▸ a1 j)).elim
      | 1, i, 1, j => exact congrArg _ (Subsingleton.elim (α := ULift (Fin 1)) i j)
      | _ + 2, i, _, _ => exact absurd i.down.isLt (by omega)
      | _, _, _ + 2, j => exact absurd j.down.isLt (by omega))
    (fun n i => match n, i with
      | 0, _ => by simp [Matrix.zero_empty, sphere_eq_empty_of_subsingleton]
      | 1, _ => fun v hv => by
        rw [mem_sphere_zero_iff_norm, nv] at hv
        obtain ⟨k, hk⟩ : ∃ k, ![(1 : ℝ), -1] k = v 0 := by
          rcases eq_or_eq_neg_of_abs_eq hv with h | h
          exacts [⟨0, h.symm⟩, ⟨1, h.symm⟩]
        exact mem_iUnion₂.2 ⟨0, zero_lt_one,
          mem_iUnion.2 ⟨⟨k⟩, 0, mem_closedBall_self zero_le_one, congrArg toI hk⟩⟩
      | _ + 2, i => absurd i.down.isLt (by omega))
    (eq_univ_of_forall fun y => mem_iUnion₂.2 ⟨1, ⟨0⟩, fun _ => y.down,
      mem_closedBall_zero_iff.2 (by rw [nv]; exact abs_le.2 y.down.2), toI_val y⟩)

abbrev R : TopCat.{u} := TopCat.of (ULift.{u} (stdSimplex ℝ (Fin 2)))

noncomputable def Θ (Z : TopCat.{u}) (φ : Z → Fin 2) : TopCat.toSSet.obj Z ⟶ TopCat.toSSet.obj R.{u} where
  app n := TypeCat.ofHom fun σ => (R.toSSetObjEquiv n).symm
    ⟨fun s => ⟨stdSimplex.map (fun i => φ (Z.toSSetObjEquiv n σ (stdSimplex.vertex i))) s⟩,
      continuous_uliftUp.comp (stdSimplex.continuous_map _)⟩
  naturality n m f := by
    ext σ
    simp only [TypeCat.Fun.toFun_apply, types_comp_apply, TypeCat.ofHom_apply]
    refine (congrArg (R.toSSetObjEquiv m).symm (ContinuousMap.ext fun s => congrArg ULift.up ?_)).trans
      (TopCat.toSSetObjEquiv_symm_naturality f.unop _).symm
    refine Eq.trans ?_ (stdSimplex.map_comp_apply _ _ _).symm
    refine congrArg (stdSimplex.map · s) (funext fun i => ?_)
    exact congrArg (fun z => φ (Z.toSSetObjEquiv n σ z)) (stdSimplex.map_vertex _ _)

end W226

open CategoryTheory OMA.S_mo_323012 W226 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_323012.main) := by
  rintro ⟨η, -⟩
  let XC : CWSpaces := ⟨TopCat.of I, inferInstance, ⟨cw⟩⟩
  let PC : CWSpaces := ⟨TopCat.of (ULift Unit), inferInstance, ⟨inferInstance⟩⟩
  let φ : XC.obj → Fin 2 := fun y => if (y.down : ℝ) = 0 then 0 else 1
  let Ψ := SSet.toTop.map (Θ XC.obj φ) ≫ sSetTopAdj.counit.app R
  have key : ∀ x, (η.app XC ≫ Ψ) x = ⟨stdSimplex.vertex (φ x)⟩ := fun x => by
    let fx : PC ⟶ XC := ObjectProperty.homMk (TopCat.const x)
    have e : TopCat.toSSet.map fx.hom ≫ Θ XC.obj φ =
        TopCat.toSSet.map (TopCat.const (X := PC.obj) (Y := R) ⟨stdSimplex.vertex (φ x)⟩) := by
      ext n σ
      refine (R.toSSetObjEquiv n).injective (ContinuousMap.ext fun s => congrArg ULift.up ?_)
      refine (stdSimplex.map_comp_apply (fun _ => (0 : Fin 1)) (fun _ => φ x) s).symm.trans ?_
      rw [Subsingleton.elim (stdSimplex.map _ s) (stdSimplex.vertex 0), stdSimplex.map_vertex]
    refine (congrArg (fun g => (g ≫ Ψ) (ULift.up ())) (η.naturality fx)).trans ?_
    have h : realizedSingular.map fx ≫ Ψ = sSetTopAdj.counit.app PC.obj ≫
        TopCat.const (Y := R) ⟨stdSimplex.vertex (φ x)⟩ :=
      (SSet.toTop.map_comp_assoc _ _ _).symm.trans (e ▸ sSetTopAdj.counit_naturality _)
    rw [Category.assoc, h]
    rfl
  have hc : Continuous fun t => ((η.app XC ≫ Ψ) (toI t)).down 0 :=
    (continuous_apply 0).comp (continuous_subtype_val.comp (continuous_uliftDown.comp
      ((η.app XC ≫ Ψ).hom.continuous.comp (continuous_uliftUp.comp continuous_projIcc))))
  have hg : ∀ t : ℝ, ((η.app XC ≫ Ψ) (toI t)).down 0 = Pi.single (M := fun _ => ℝ) (φ (toI t)) 1 0 :=
    fun t => by rw [key]; rfl
  obtain ⟨t, ht⟩ := intermediate_value_univ 1 0 hc (show (1/2 : ℝ) ∈ Set.Icc _ _ by
    simp only [hg]; norm_num [φ, val_toI])
  simp only [hg, Pi.single_apply] at ht
  split_ifs at ht <;> norm_num at ht
