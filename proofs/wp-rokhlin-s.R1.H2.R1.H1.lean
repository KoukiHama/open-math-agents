import OMAReductions.R_wp_rokhlin_s_R1_H2_R1
import Mathlib
/- Adapted from OpenAI, openai/math@3344da59991ed94f9ba711217b29c1d760badfa6, Apache-2.0
(OAI.Dynamics.MultipleMixing: Entropy, HilbertCodes): backward martingale convergence in L2
for the completed tail of an antitone filtration. -/
open MeasureTheory Filter Topology in
theorem OMA.solution : OMA.R_wp_rokhlin_s_R1_H2_R1.H1 := by
  intro X m₀ μ _ m hm hanti f hf w hw hwb mt hmt
  let : MeasurableSpace X := m₀
  have ht : mt ≤ m₀ := fun s hs => ((hmt s).1 hs).1
  have : ∀ n, Fact (m n ≤ m₀) := fun n => ⟨hm n⟩
  let K n := lpMeas ℝ ℝ (m n) 2 μ
  have : ∀ n, CompleteSpace (K n) := fun n => by dsimp only [K]; infer_instance
  have hK : Antitone K := fun a b h g hg => mem_lpMeas_iff_aestronglyMeasurable.2
    ((mem_lpMeas_iff_aestronglyMeasurable.1 hg).mono (hanti h))
  let F := hf.toLp f
  have key (s t : Set X) : μ.real (symmDiff s t) = 0 ↔ s =ᵐ[μ] t := by
    rw [measureReal_eq_zero_iff, measure_symmDiff_eq_zero_iff]
  -- the projections onto an antitone family converge, via the orthogonal complements
  obtain ⟨P, hP⟩ : ∃ P, Tendsto (fun n => (K n).starProjection F) atTop (𝓝 P) := ⟨_, by
    simpa only [Submodule.starProjection_orthogonal_val, sub_sub_cancel] using
      (tendsto_const_nhds (x := F)).sub (Submodule.starProjection_tendsto_closure_iSup (fun n => (K n)ᗮ)
        (fun a b h => Submodule.orthogonal_le (hK h)) F)⟩
  have hPm n : AEStronglyMeasurable[m n] P μ := (isClosed_aestronglyMeasurable (hm n)).mem_of_tendsto hP
    (eventually_atTop.2 ⟨n, fun j hj => mem_lpMeas_iff_aestronglyMeasurable.1
      (hK hj ((K j).starProjection_apply_mem F))⟩)
  -- the limit is measurable for the completed tail
  have hPt : Measurable[mt] P := fun B hB => (hmt _).2 ⟨(Lp.stronglyMeasurable P).measurable hB, fun n =>
    ⟨_, (hPm n).stronglyMeasurable_mk.measurable hB,
      (key _ _).2 ((hPm n).ae_eq_mk.preimage B)⟩⟩
  have hPc : P =ᵐ[μ] μ[f | mt] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq ht (hf.integrable one_le_two)
      (fun s _ _ => ((Lp.memLp P).integrable one_le_two).integrableOn) (fun s hs _ => ?_)
      hPt.stronglyMeasurable.aestronglyMeasurable
    have h0 : inner ℝ (indicatorConstLp 2 (ht s hs) (measure_ne_top μ s) (1:ℝ)) (F - P) = 0 := by
      refine tendsto_nhds_unique (tendsto_const_nhds.inner (tendsto_const_nhds.sub hP))
        (tendsto_const_nhds.congr fun n => (Submodule.inner_right_of_mem_orthogonal ?_
          ((K n).sub_starProjection_mem_orthogonal F)).symm)
      obtain ⟨t, htm, he⟩ := ((hmt s).1 hs).2 n
      exact mem_lpMeas_iff_aestronglyMeasurable.2 ⟨_, stronglyMeasurable_const.indicator htm,
        indicatorConstLp_coeFn.trans (indicator_ae_eq_of_ae_eq_set ((key _ _).1 he))⟩
    rw [inner_sub_right, L2.inner_indicatorConstLp_one, L2.inner_indicatorConstLp_one, sub_eq_zero] at h0
    rw [← h0]
    exact setIntegral_congr_ae (ht s hs) (hf.coeFn_toLp.mono fun x hx _ => hx)
  have hG n : MemLp (w n) 2 μ :=
    MemLp.of_bound ((hw n).mono (hm n) le_rfl).aestronglyMeasurable 1 (.of_forall (hwb n))
  have hWm n : (hG n).toLp (w n) ∈ K n := mem_lpMeas_iff_aestronglyMeasurable.2
    ⟨_, (hw n).stronglyMeasurable, (hG n).coeFn_toLp⟩
  have hWb n : ‖(hG n).toLp (w n)‖ ≤ 1 :=
    (Lp.norm_le_of_ae_bound zero_le_one ((hG n).coeFn_toLp.mono fun x hx => by
      rw [hx]; exact hwb n x)).trans (by simp [measureUnivNNReal])
  have h0 : Tendsto (fun n => inner ℝ ((hG n).toLp (w n)) ((K n).starProjection F - P)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => (norm_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hWb n)))
      (tendsto_iff_norm_sub_tendsto_zero.1 hP)
  refine h0.congr fun n => ?_
  rw [inner_sub_right, ← (K n).inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.2 (hWm n), ← inner_sub_right, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(hG n).coeFn_toLp, Lp.coeFn_sub F P, hf.coeFn_toLp, hPc] with x h1 h2 h3 h4
  rw [h1, h2, Pi.sub_apply, h3, h4, Real.inner_apply, mul_comm]
