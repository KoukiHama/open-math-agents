import OMAReductions.R_arxiv_2603_15098_R1
import Mathlib

/- Adapted from OpenAI, openai/math, Apache-2.0, commit
3344da59991ed94f9ba711217b29c1d760badfa6. Ported to the OMA sphere charts. -/
noncomputable section
open Set Filter Topology Classical
open scoped OnePoint
namespace OMA.S_arxiv_2603_15098

lemma inv_inv_sphere : Function.Involutive sphereInv := fun p => by
  cases p using OnePoint.rec with
  | infty => simp [sphereInv]
  | coe z => by_cases hz : z = 0 <;> simp [sphereInv, hz]

lemma continuous_sphereInv : Continuous sphereInv := by
  have h : coclosedCompact ℂ = Bornology.cobounded ℂ := by
    rw [coclosedCompact_eq_cocompact, Metric.cobounded_eq_cocompact]
  refine (OnePoint.continuous_iff _).2 ⟨?_, continuous_iff_continuousAt.2 fun z => ?_⟩
  · exact ((OnePoint.continuous_coe.tendsto 0).comp (tendsto_inv₀_cobounded.mono_left h.le)).congr'
      (h ▸ (Bornology.eventually_ne_cobounded 0).mono fun z hz => by simp [sphereInv, hz])
  by_cases hz : z = 0
  · subst z
    rw [continuousAt_iff_punctured_nhds, show sphereInv (0:ℂ) = ∞ by simp [sphereInv]]
    refine (OnePoint.tendsto_coe_infty.comp (tendsto_inv₀_nhdsNE_zero.mono_right h.ge)).congr' ?_
    exact eventually_mem_nhdsWithin.mono fun z (hz : z ≠ 0) => by simp [sphereInv, hz]
  · exact (OnePoint.continuous_coe.continuousAt.comp (continuousAt_inv₀ hz)).congr
      ((eventually_ne_nhds hz).mono fun w hw => by simp [sphereInv, hw])

lemma continuous_chartSymm (p : Sphere) : Continuous (chartSymm p) :=
  (continuous_sphereInv.comp OnePoint.continuous_coe).if_const _ OnePoint.continuous_coe

lemma chart_chartSymm (p : Sphere) (z : ℂ) : chart p (chartSymm p z) = z := by
  by_cases hp : p = ∞ <;> simp [chart, chartSymm, hp, finiteCoord, inv_inv_sphere _]

lemma eventually_chartSymm_chart (p : Sphere) : ∀ᶠ q in 𝓝 p, chartSymm p (chart p q) = q := by
  have hf : ∀ q : Sphere, q ≠ ∞ → (finiteCoord q : Sphere) = q := fun q hq => by
    obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hq
    rfl
  by_cases hp : p = ∞
  · subst p
    filter_upwards [(continuous_sphereInv.tendsto ∞).eventually_ne (OnePoint.coe_ne_infty 0)]
      with q hq
    simp [chart, chartSymm, hf _ hq, inv_inv_sphere q]
  · filter_upwards [eventually_ne_nhds hp] with q hq
    simp [chart, chartSymm, hp, hf q hq]

lemma conf_comp {f g : Sphere → Sphere} {p : Sphere}
    (hg : IsConformalAt g (f p)) (hf : IsConformalAt f p) : IsConformalAt (g ∘ f) p := by
  obtain ⟨hfc, df, hdf, hfder⟩ := hf
  obtain ⟨hgc, dg, hdg, hgder⟩ := hg
  have hs := (eventually_chartSymm_chart p).self_of_nhds
  exact ⟨hgc.comp hfc, dg * df, mul_ne_zero hdg hdf,
    (hgder.comp_of_eq (chart p p) hfder (by simp only [hs])).congr_of_eventuallyEq
      (((hfc.tendsto.comp ((continuous_chartSymm p).tendsto' _ _ hs)).eventually
        (eventually_chartSymm_chart (f p))).mono fun z hz =>
          congr_arg (chart (g (f p)) ∘ g) hz.symm)⟩

lemma conf {f : Sphere → Sphere} {p : Sphere} {h : ℂ → ℂ} {d : ℂ} (hf : Continuous f)
    (hd : d ≠ 0) (hh : HasDerivAt h d (chart p p))
    (he : ∀ᶠ z in 𝓝 (chart p p), f (chartSymm p z) = chartSymm (f p) (h z)) :
    IsConformalAt f p :=
  ⟨hf.continuousAt, d, hd,
    hh.congr_of_eventuallyEq (he.mono fun z hz => by simp [hz, chart_chartSymm])⟩

lemma conf_add (b : ℂ) (p : Sphere) : IsConformalAt (Homeomorph.addRight b).onePointCongr p := by
  have hc := (Homeomorph.addRight b).onePointCongr.continuous
  cases p using OnePoint.rec with
  | coe a =>
    exact conf hc one_ne_zero ((hasDerivAt_id' _).add_const b)
      (.of_forall fun z => by simp [chartSymm])
  | infty =>
    have h0 : chart ∞ ∞ = 0 := by simp [chart, finiteCoord, sphereInv]
    refine conf hc one_ne_zero (h := fun z => z / (1 + b * z)) ?_ ?_ <;> rw [h0]
    · simpa using (hasDerivAt_id' (0:ℂ)).fun_div
        (((hasDerivAt_id' (0:ℂ)).const_mul b).const_add 1) (by simp)
    have : ∀ᶠ z in 𝓝 (0:ℂ), 1 + b * z ≠ 0 :=
      ((by fun_prop : Continuous fun z => 1 + b * z).tendsto 0).eventually_ne (by simp)
    filter_upwards [this] with z hz
    by_cases hz0 : z = 0
    · simp [hz0, chartSymm, sphereInv]
    · simp [chartSymm, sphereInv, hz0, hz]
      field_simp

lemma conf_inv (p : Sphere) : IsConformalAt sphereInv p := by
  have hc := continuous_sphereInv
  cases p using OnePoint.rec with
  | infty =>
    exact conf hc one_ne_zero (hasDerivAt_id _) (.of_forall fun z => by
      simp [chartSymm, inv_inv_sphere _, show sphereInv ∞ = ((0:ℂ) : Sphere) from rfl])
  | coe a =>
    by_cases ha : a = 0
    · exact conf hc one_ne_zero (hasDerivAt_id _)
        (.of_forall fun z => by simp [ha, chartSymm, sphereInv])
    have h0 : chart a a = a := by simp [chart, finiteCoord]
    refine conf hc (h := Inv.inv) (neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 ha))) ?_ ?_ <;> rw [h0]
    · exact hasDerivAt_inv ha
    filter_upwards [eventually_ne_nhds ha] with z hz
    simp [chartSymm, sphereInv, hz, ha]

end OMA.S_arxiv_2603_15098
open OMA.S_arxiv_2603_15098

theorem OMA.solution : OMA.R_arxiv_2603_15098_R1.H2 := by
  intro U ho hc
  obtain ⟨a, ha⟩ := OnePoint.denseRange_coe.exists_mem_open ho hc.nonempty
  let g : Sphere ≃ₜ Sphere := (Homeomorph.addRight a).onePointCongr.symm.trans
    ⟨⟨sphereInv, sphereInv, inv_inv_sphere, inv_inv_sphere⟩, continuous_sphereInv,
      continuous_sphereInv⟩
  refine ⟨g, g.isOpenMap U ho, hc.image g g.continuous.continuousOn, ⟨_, ha, ?_⟩, ?_⟩
  · show sphereInv (a + -a : ℂ) = ∞
    simp [sphereInv]
  rintro V f ⟨hf, hfV, fi, hfi, hfiV, hl, hr⟩
  refine ⟨fun q hq => conf_comp (hf _ (mem_image_of_mem g hq))
      (conf_comp (conf_inv _) (conf_add (-a) q) :), hfV.comp (mapsTo_image g U), g.symm ∘ fi,
    fun w hw => conf_comp (conf_comp (conf_add a _) (conf_inv _) :) (hfi w hw),
    hfiV.mono_right (g.image_eq_preimage_symm U).le, fun z hz => ?_, fun w hw => ?_⟩
  · simp [hl _ (mem_image_of_mem g hz)]
  · simp [hr w hw]

end
