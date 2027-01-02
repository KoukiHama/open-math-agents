import OMAStatements.S_mo_126897
import Mathlib

/-! The union of the coordinate axes in real ℓ² is a complete metric hedgehog.
Stretching its nth axis by n+1 preserves connected subsets in both directions.
The stretched metric detects a different convergence behavior at the common origin. -/

namespace OMA.HedgehogProof

open Set Filter Topology
private def axes : Set (lp (fun _ : ℕ => ℝ) 2) :=
  {x | ∀ i j : ℕ, i ≠ j → x i = 0 ∨ x j = 0}
private abbrev H := ↥axes

private instance : IsClosed axes := by
  simp only [axes, ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    (isClosed_eq (lp.lipschitzWith_one_eval 2 i).continuous continuous_const).union
      (isClosed_eq (lp.lipschitzWith_one_eval 2 j).continuous continuous_const)

private noncomputable def arm (i : ℕ) (t : ℝ) : H :=
  ⟨lp.single 2 i t, fun _ _ _ => by grind [lp.single_apply_ne]⟩
private noncomputable def origin : H := ⟨0, fun _ _ _ => Or.inl rfl⟩
private def coord (i : ℕ) (x : H) : ℝ := x.val i
private lemma lip_coord (i : ℕ) : LipschitzWith 1 (coord i) :=
  fun x y => lp.lipschitzWith_one_eval 2 i x.1 y.1
private lemma iso_arm (i : ℕ) : Isometry (arm i) :=
  lp.isometry_single (E := fun _ : ℕ => ℝ) (p := 2) i
@[simp] private lemma coord_arm (i : ℕ) (t : ℝ) : coord i (arm i t) = t :=
  lp.single_apply_self ..
@[simp] private lemma arm_zero (i : ℕ) : arm i 0 = origin := Subtype.ext (lp.single_zero ..)
private lemma recover {i : ℕ} {x : H} (hx : coord i x ≠ 0) : arm i (coord i x) = x := by
  refine Subtype.ext (lp.ext (funext fun j => ?_))
  obtain rfl | hj := eq_or_ne j i
  · exact lp.single_apply_self ..
  · exact (lp.single_apply_ne _ _ _ hj).trans ((x.2 i j hj.symm).resolve_left hx).symm
private lemma exists_arm (x : H) : ∃ i t, x = arm i t := by
  by_cases he : ∀ i, coord i x = 0
  · exact ⟨0, 0, by rw [arm_zero]; exact Subtype.ext (lp.ext (funext he))⟩
  · obtain ⟨i, hi⟩ := not_forall.1 he
    exact ⟨i, _, (recover hi).symm⟩

/-- Continuity along each individual axis suffices to preserve connected sets. -/
private lemma preserves {Y : Type*} [TopologicalSpace Y] (f : H → Y)
    (hf : ∀ i, Continuous (fun t => f (arm i t))) {S : Set H} (hs : IsConnected S) :
    IsConnected (f '' S) := by
  by_cases h0 : origin ∈ S
  · refine ⟨hs.nonempty.image f, isPreconnected_of_forall (f origin) ?_⟩
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨i,t,rfl⟩ := exists_arm x
    refine ⟨f '' (arm i '' uIcc 0 t), image_mono ?_, ⟨_, ⟨0, left_mem_uIcc, arm_zero i⟩, rfl⟩,
      mem_image_of_mem _ (mem_image_of_mem _ right_mem_uIcc), by
        rw [image_image]; exact isPreconnected_uIcc.image _ (hf i).continuousOn⟩
    rintro _ ⟨s, hs', rfl⟩
    by_cases hz : s = 0
    · simpa [hz] using h0
    obtain ⟨y,hy,rfl⟩ := (hs.isPreconnected.image _ (lip_coord i).continuous.continuousOn).ordConnected.uIcc_subset
      ⟨_, h0, rfl⟩ ⟨_, hx, coord_arm ..⟩ hs'
    rwa [recover hz]
  · refine hs.image _ fun x hx => ?_
    obtain ⟨i,t,rfl⟩ := exists_arm x
    have hn : coord i (arm i t) ≠ 0 := fun h => h0 (by simp_all)
    exact (((hf i).comp (lip_coord i).continuous).continuousAt.congr
      (((lip_coord i).continuous.continuousAt.eventually_ne hn).mono
        fun y hy => congrArg f (recover hy))).continuousWithinAt

private lemma origin_ball {r : ℝ} (hr : 0 < r) : IsConnected (Metric.ball origin r) := by
  refine ⟨⟨origin, Metric.mem_ball_self hr⟩, isPreconnected_of_forall origin fun x hx => ?_⟩
  obtain ⟨i,t,rfl⟩ := exists_arm x
  rw [← arm_zero i] at hx ⊢
  exact ⟨arm i '' Metric.ball 0 r, ((iso_arm i).mapsTo_ball 0 r).image_subset,
    ⟨0, Metric.mem_ball_self hr, rfl⟩, ⟨t, ((iso_arm i).dist_eq t 0).ge.trans_lt hx, rfl⟩,
    Metric.isPreconnected_ball.image _ (iso_arm i).continuous.continuousOn⟩

private lemma connected_axes : ConnectedSpace H := by
  refine connectedSpace_iff_univ.mpr ⟨⟨origin, trivial⟩, isPreconnected_of_forall origin fun x _ => ?_⟩
  have h : 0 < dist x origin + 1 := by positivity
  exact ⟨_, subset_univ _, Metric.mem_ball_self h, lt_add_one (dist x origin), (origin_ball h).isPreconnected⟩

private instance : LocallyConnectedSpace H := by
  refine locallyConnectedSpace_iff_subsets_isOpen_isConnected.mpr fun x U hU => ?_
  obtain ⟨r,hr,hrU⟩ := Metric.mem_nhds_iff.mp hU
  by_cases h : x = origin
  · subst x; exact ⟨_,hrU, Metric.isOpen_ball, Metric.mem_ball_self hr, origin_ball hr⟩
  obtain ⟨i,t,rfl⟩ := exists_arm x
  have hδ : 0 < min r (dist t 0) := lt_min hr (dist_pos.mpr (by rintro rfl; exact h (arm_zero i)))
  refine ⟨_, (Metric.ball_subset_ball (min_le_left ..)).trans hrU, Metric.isOpen_ball, Metric.mem_ball_self hδ, ?_⟩
  rw [← image_preimage_eq_of_subset (f := arm i) (s := Metric.ball (arm i t) (min r (dist t 0))),
    (iso_arm i).preimage_ball]
  · exact (Metric.isConnected_ball hδ).image _ (iso_arm i).continuous.continuousOn
  intro y hy
  refine ⟨_, recover fun h0 => ?_⟩
  have := (lip_coord i).mapsTo_ball one_ne_zero _ _ hy
  simp [h0] at this

open Classical in
private noncomputable def scale (w : ℕ → ℝ) (x : H) : H :=
  if h : ∃ i, coord i x ≠ 0 then arm h.choose (w h.choose * coord h.choose x) else origin

private lemma scale_arm (w : ℕ → ℝ) (i : ℕ) (t : ℝ) : scale w (arm i t) = arm i (w i * t) := by
  unfold scale
  split_ifs with h
  · have : h.choose = i := not_not.1 fun hn => h.choose_spec (lp.single_apply_ne _ _ _ hn)
    simp [this]
  · have : t = 0 := not_not.1 fun ht => h ⟨i, by simpa⟩
    simp [this]

private lemma scale_scale {v w : ℕ → ℝ} (h : ∀ i, v i * w i = 1) (x : H) : scale v (scale w x) = x := by
  obtain ⟨i,t,rfl⟩ := exists_arm x
  simp [scale_arm, ← mul_assoc, h]

private noncomputable def stretch : H ≃ H :=
  ⟨scale fun i => i+1, scale fun i => (i+1 : ℝ)⁻¹, scale_scale fun _ => inv_mul_cancel₀ (by positivity),
    scale_scale fun _ => mul_inv_cancel₀ (by positivity)⟩

private lemma scale_preserves (w : ℕ → ℝ) (s : Set H) (hs : IsConnected s) :
    IsConnected (scale w '' s) :=
  preserves _ (fun i => by simp only [scale_arm]; exact (iso_arm i).continuous.comp (by fun_prop)) hs

private lemma discontinuous : ¬ Continuous stretch := by
  intro h
  have dist0 (i : ℕ) (t : ℝ) : dist (arm i t) origin = ‖t‖ := by
    rw [← arm_zero i,(iso_arm i).dist_eq, dist_zero_right]
  have hx : Tendsto (fun n : ℕ => arm n ((n:ℝ)+1)⁻¹) atTop (𝓝 origin) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simpa [dist0] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).norm
  have h1 := tendsto_iff_dist_tendsto_zero.1 ((h.tendsto _).comp hx)
  have hz : stretch origin = origin := by simpa [stretch] using scale_arm (fun i => i+1) 0 0
  have ht (n : ℕ) : stretch (arm n ((n:ℝ)+1)⁻¹) = arm n 1 :=
    (scale_arm (fun i => i+1) ..).trans (by congr 1; field_simp)
  simp [hz, ht, dist0] at h1

/-- A type synonym keeps the two metric instances separate while transporting them. -/
private def Scaled := H
private noncomputable instance : MetricSpace Scaled :=
  MetricSpace.induced (stretch : Scaled → H) stretch.injective inferInstance

private noncomputable def rescaling : Scaled ≃ᵢ H :=
  ⟨(stretch : Scaled ≃ H), fun _ _ => rfl⟩

end OMA.HedgehogProof

open OMA.HedgehogProof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_126897.main) := by
  intro claim
  have htop := claim H inferInstance (inferInstance : MetricSpace Scaled) inferInstance connected_axes inferInstance
    (rescaling.completeSpace_iff.mpr inferInstance)
    (rescaling.toHomeomorph.connectedSpace_iff.mpr connected_axes)
    rescaling.toHomeomorph.locallyConnectedSpace
    fun s => (rescaling.toHomeomorph.isConnected_image.symm.trans
      ⟨fun hs => stretch.symm_image_image s ▸ scale_preserves (fun i => (i+1 : ℝ)⁻¹) _ hs,
        scale_preserves (fun i => i+1) s⟩).symm
  exact discontinuous (continuous_le_dom htop.le rescaling.continuous)
