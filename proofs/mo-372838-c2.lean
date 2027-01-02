import OMAStatements.S_mo_372838_c2

open OMA.S_mo_372838_c2
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_372838_c2.main := by
  intro a b Δ _ _ P _
  let A := boundedMoves a b Δ
  have hc (M : ℝ) : IsClosed (A M) := by
    change IsClosed {ω : C(Set.Icc a b, ℝ) | ∀ s t : Set.Icc a b, |(s : ℝ) - t| ≤ Δ → |ω s - ω t| ≤ M}
    simp only [Set.setOf_forall]
    refine isClosed_iInter fun s => isClosed_iInter fun t => isClosed_iInter fun _ => ?_
    exact isClosed_le (((continuous_eval_const s).sub
      (continuous_eval_const t)).abs) continuous_const
  have hm : Monotone A := fun _ _ h _ hw s t ht => (hw s t ht).trans h
  have he (ω : C(Set.Icc a b, ℝ)) : ∀ᶠ M in atTop, ω ∈ A M := by
    filter_upwards [eventually_ge_atTop (2 * ‖ω‖)] with M hM
    intro s t _
    calc
      |ω s - ω t| ≤ |ω s| + |ω t| := abs_sub _ _
      _ ≤ 2 * ‖ω‖ := by
        rw [two_mul]
        exact add_le_add (ContinuousMap.norm_coe_le_norm ω s) (ContinuousMap.norm_coe_le_norm ω t)
      _ ≤ M := hM
  have hs (M : ℝ) : MeasurableSet (A M) := (hc M).measurableSet
  have hu : (⋃ n : ℕ, A n) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro ω
    obtain ⟨r, hr⟩ := eventually_atTop.1 (he ω)
    obtain ⟨n, hn⟩ := exists_nat_ge r
    exact Set.mem_iUnion.mpr ⟨n, hr _ hn⟩
  have hp : Tendsto (fun M => P.real (A M)) atTop (𝓝 1) := by
    have hn := tendsto_measure_iUnion_atTop (μ := P) (s := fun n : ℕ => A n)
      (fun i j hij => hm (by exact_mod_cast hij))
    rw [hu, measure_univ] at hn
    have hr := (ENNReal.continuousAt_toReal (by simp : (1 : ℝ≥0∞) ≠ ∞)).tendsto.comp hn
    apply tendsto_order.2
    refine ⟨fun x hx => ?_, fun x hx => Eventually.of_forall fun M => ?_⟩
    · obtain ⟨n, hn⟩ := (hr.eventually (Ioi_mem_nhds hx)).exists
      filter_upwards [eventually_ge_atTop (n : ℝ)] with M hM
      exact lt_of_lt_of_le hn (measureReal_mono (hm hM))
    · exact lt_of_le_of_lt (by simpa using measureReal_mono (μ := P) (Set.subset_univ (A M))) hx
  have hcond (M : ℝ) (E : Set C(Set.Icc a b, ℝ)) (hE : MeasurableSet E) :
      (cond P (A M)).real E = P.real (E ∩ A M) / P.real (A M) := by
    simp [Measure.real, ProbabilityTheory.cond, Measure.smul_apply, Measure.restrict_apply hE,
      ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_mul_inv, mul_comm]
  refine ⟨hc, hp, ?_, ?_⟩
  · intro M hM
    have hcomp : P.real (A M)ᶜ = 1 - P.real (A M) := by
      simp [measureReal_compl (hs M)]
    have htv (E : Set C(Set.Icc a b, ℝ)) (hE : MeasurableSet E) :
        |(cond P (A M)).real E - P.real E| ≤ P.real (A M)ᶜ := by
      rw [hcond M E hE]
      have hadd : P.real (E ∩ A M) + P.real (E ∩ (A M)ᶜ) = P.real E := by
        rw [← measureReal_union (by exact Set.disjoint_left.2 fun x hx hy => hy.2 hx.2)
          (hE.inter ((hs M).compl)), ← Set.inter_union_distrib_left, Set.union_compl_self, Set.inter_univ]
      have hx := measureReal_mono (μ := P) (Set.inter_subset_right (s := E) (t := A M))
      have hy := measureReal_mono (μ := P) (Set.inter_subset_right (s := E) (t := (A M)ᶜ))
      have hz : P.real (E ∩ (A M)ᶜ) ≥ 0 := ENNReal.toReal_nonneg
      have hw : P.real (E ∩ A M) ≥ 0 := ENNReal.toReal_nonneg
      have hq : P.real (A M) ≤ 1 := by linarith [show 0 ≤ P.real (A M)ᶜ from ENNReal.toReal_nonneg]
      rw [abs_le]
      constructor
      · apply le_sub_iff_add_le.mpr
        apply (le_div_iff₀ hM).2
        nlinarith [mul_nonneg hw (sub_nonneg.mpr hq), mul_nonneg (le_of_lt hM) (sub_nonneg.mpr hy)]
      · apply sub_le_iff_le_add.mpr
        apply (div_le_iff₀ hM).2
        nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hq), mul_nonneg (le_of_lt hM) hz]
    refine ⟨?_, htv, ?_⟩
    · exact cond_absolutelyContinuous
    · rw [hcond M _ (hs M), Set.inter_self, div_self (ne_of_gt hM), ← hcomp,
        abs_of_nonneg (show 0 ≤ P.real (A M)ᶜ from ENNReal.toReal_nonneg)]
  · intro g
    have hg : Integrable (fun ω => g ω) P := g.integrable (μ := P)
    have hlim : Tendsto (fun M => ∫ ω, (A M).indicator (fun ω => g ω) ω ∂P)
        atTop (𝓝 (∫ ω, g ω ∂P)) := by
      apply tendsto_integral_filter_of_dominated_convergence (fun ω => ‖g ω‖)
      · exact Eventually.of_forall fun M => (hg.aestronglyMeasurable.indicator (hs M))
      · exact Eventually.of_forall fun M => ae_of_all _ fun ω => by
          by_cases h : ω ∈ A M <;> simp [Set.indicator, h]
      · exact hg.norm
      · exact ae_of_all _ fun ω => tendsto_const_nhds.congr' ((he ω).mono fun M h => by simp [h])
    have hscalar : Tendsto (fun M => (P.real (A M))⁻¹) atTop (𝓝 1) := by
      simpa using hp.inv₀ one_ne_zero
    convert hscalar.mul hlim using 1
    · ext M
      change (∫ ω, g ω ∂(ProbabilityTheory.cond P (A M))) = _
      simp [ProbabilityTheory.cond, integral_smul_measure, ← integral_indicator (hs M), Measure.real,
        ENNReal.toReal_inv]
    · simp
