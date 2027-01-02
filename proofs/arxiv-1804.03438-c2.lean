import OMAStatements.S_arxiv_1804_03438_c2
import Mathlib

namespace GW1804

open MeasureTheory Filter Topology
open OMA.S_arxiv_1804_03438_c2

/-- weighted composition with an isometric weight preserves norms of finite sums -/
theorem norm_comp (u v : ℤ → L2) (w : ℝ → ℂ) (φ : ℝ → ℝ)
    (hφ : Measure.QuasiMeasurePreserving φ volume volume) (h : ∀ i, ∀ᵐ x, u i x = w x * v i (φ x))
    (hw : ∀ G : ℝ → ℂ, AEStronglyMeasurable G volume →
      eLpNorm (fun x => w x * G (φ x)) 2 volume = eLpNorm G 2 volume) (c : ℤ → ℂ) (t : Finset ℤ) :
    ‖∑ i ∈ t, c i • u i‖ = ‖∑ i ∈ t, c i • v i‖ := by
  rw [Lp.norm_def, Lp.norm_def, ← hw _ (Lp.aestronglyMeasurable (∑ i ∈ t, c i • v i))]
  refine congrArg _ (eLpNorm_congr_ae ?_)
  filter_upwards [Lp.coeFn_fun_finsetSum t fun i => c i • u i,
    hφ.ae (Lp.coeFn_fun_finsetSum t fun i => c i • v i), ae_all_iff.2 fun i => Lp.coeFn_smul (c i) (u i),
    hφ.ae (ae_all_iff.2 fun i => Lp.coeFn_smul (c i) (v i)), ae_all_iff.2 h] with x h1 h2 h3 h4 h5
  simp only [h1, h2, h3, h4, h5, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]

end GW1804

open GW1804 MeasureTheory Filter Topology OMA.S_arxiv_1804_03438_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1804_03438_c2.main := by
  intro a b g F ha hb hsys hfr hrel hind σ hσ ⟨T, f, hT⟩
  obtain ⟨A, B, -, hB, hAB⟩ := hfr
  have hiso : ∀ (m n s : ℤ) (c : ℤ → ℂ) (t : Finset ℤ),
      ‖∑ i ∈ t, c i • F (m, n + s * i)‖ = ‖∑ i ∈ t, c i • F (0, s * i)‖ := by
    intro m n s c t
    rcases hsys with hF | hF
    · have hφ : MeasurePreserving (fun x : ℝ => x - n * a) volume volume :=
        measurePreserving_sub_right volume _
      refine norm_comp _ _ (fun x => Complex.exp (2 * Real.pi * Complex.I * (m * b * x : ℝ))) _
        hφ.quasiMeasurePreserving (fun i => ?_) (fun G hG => (eLpNorm_congr_norm_ae
          (.of_forall fun x => by simp [Complex.norm_exp])).trans
          (eLpNorm_comp_measurePreserving hG hφ)) c t
      filter_upwards [hF m (n + s * i), hφ.quasiMeasurePreserving.ae (hF 0 (s * i))] with x h1 h2
      simp [h1, h2, add_mul, sub_sub]
    · have hr := zpow_pos ha m
      have hφ : MeasurePreserving (fun x : ℝ => a ^ m * x - n * b) volume
          (ENNReal.ofReal (a ^ m)⁻¹ • volume) :=
        ((measurePreserving_sub_right volume _).smul_measure _).comp
          ⟨measurable_const_mul _, by rw [Real.map_volume_mul_left hr.ne', abs_of_pos (inv_pos.2 hr)]⟩
      have hq := hφ.quasiMeasurePreserving.mono_right Measure.smul_absolutelyContinuous
      refine norm_comp _ _ (fun _ => (Real.sqrt (a ^ m) : ℂ)) _ hq (fun i => ?_) (fun G hG => ?_) c t
      · filter_upwards [hF m (n + s * i), hq.ae (hF 0 (s * i))] with x h1 h2
        simp [h1, h2, add_mul, sub_sub]
      · refine (eLpNorm_const_smul (Real.sqrt (a ^ m) : ℂ) (G ∘ fun x => a ^ m * x - n * b) 2
          volume).trans ?_
        have : ‖(Real.sqrt (a ^ m) : ℂ)‖ₑ = ENNReal.ofReal (a ^ m) ^ (2⁻¹ : ℝ) := by
          rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
            ENNReal.ofReal_rpow_of_pos hr, Real.sqrt_eq_rpow, one_div]
        rw [eLpNorm_comp_measurePreserving (hG.smul_measure _) hφ,
          eLpNorm_smul_measure_of_ne_top (by simp)]
        simp [this, ← mul_assoc, ← ENNReal.mul_rpow_of_nonneg, ← ENNReal.ofReal_mul hr.le, hr.ne']
  obtain ⟨d, hd0, hds, hdF⟩ := hrel
  -- the relation along the enumeration
  set c := d ∘ σ with hc
  have hcs : Summable (fun i => ‖c i‖ ^ 2) := hds.comp_injective σ.injective
  have hc0 : c ≠ 0 := fun h => hd0 (funext fun p => by simpa [hc] using congrFun h (σ.symm p))
  have hshift : ∀ q : ℤ, HasSum (fun i => c i • F (σ (q + i))) 0 := by
    intro q
    have h := (σ.hasSum_iff.2 hdF).mapL ((T ^ q : L2 ≃L[ℂ] L2) : L2 →L[ℂ] L2)
    rw [map_zero] at h
    convert h using 2 with i
    rw [Function.comp, map_smul, hT, hT, zpow_add]; rfl
  -- finite Bessel bounds along injective reindexings
  have hbound : ∀ e : ℤ → ℤ × ℤ, Function.Injective e → ∀ t : Finset ℤ,
      ‖∑ i ∈ t, c i • F (e i)‖ ^ 2 ≤ B * ∑ i ∈ t, ‖c i‖ ^ 2 := by
    intro e he t
    obtain ⟨w, hw⟩ : ∃ w, w = ∑ i ∈ t, c i • F (e i) := ⟨_, rfl⟩
    rw [← hw]
    have h1 : ‖w‖ ^ 2 ≤ ∑ i ∈ t, ‖c i‖ * ‖inner ℂ (F (e i)) w‖ := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
      nth_rw 1 [hw]
      rw [sum_inner]
      refine (RCLike.re_le_norm _).trans ((norm_sum_le _ _).trans_eq
        (Finset.sum_congr rfl fun i _ => ?_))
      rw [inner_smul_left, norm_mul, RCLike.norm_conj]
    have h4 : ∑ i ∈ t, ‖inner ℂ (F (e i)) w‖ ^ 2 ≤ B * ‖w‖ ^ 2 := by
      rw [← Finset.sum_image (f := fun p => ‖inner ℂ (F p) w‖ ^ 2) he.injOn]
      exact ((hAB w).1.sum_le_tsum _ fun _ _ => by positivity).trans (hAB w).2.2
    have h6 : (‖w‖ ^ 2) ^ 2 ≤ (∑ i ∈ t, ‖c i‖ ^ 2) * (B * ‖w‖ ^ 2) :=
      (pow_le_pow_left₀ (by positivity) h1 2).trans
        ((Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans (by gcongr))
    rcases (sq_nonneg ‖w‖).eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    · exact le_of_mul_le_mul_right (by linarith) h0
  have hsmall : ∀ ε > 0, ∃ s : Finset ℤ, ∀ e : ℤ → ℤ × ℤ, Function.Injective e → ∀ t,
      Disjoint t s → ‖∑ i ∈ t, c i • F (e i)‖ < ε := by
    intro ε hε
    obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.1 hcs (ε ^ 2 / B) (by positivity)
    refine ⟨s, fun e he t ht => lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
    have h1 := (le_abs_self _).trans_lt (hs t ht)
    rw [lt_div_iff₀ hB] at h1
    linarith [hbound e he t]
  have hS : ∀ e : ℤ ≃ ℤ, HasSum (fun i => c i • F (0, e i)) (∑' i, c i • F (0, e i)) :=
    fun e => (summable_iff_vanishing_norm.2 fun ε hε => (hsmall ε hε).imp fun _ h =>
      h _ ((Prod.mk_right_injective 0).comp e.injective)).hasSum
  have hpos : ∀ e : ℤ ≃ ℤ, 0 < ‖∑' i, c i • F (0, e i)‖ := fun e =>
    norm_pos_iff.2 fun h0 => hind ⟨fun j => c (e.symm j),
      fun h => hc0 (funext fun i => by simpa using congrFun h (e i)),
      (e.symm.summable_iff (f := fun i => ‖c i‖ ^ 2)).2 hcs,
      by simpa [Function.comp_def, h0] using e.symm.hasSum_iff.2 (hS e)⟩
  have hlim : ∀ e : ℤ ≃ ℤ, Tendsto (fun L : ℕ => ‖∑ i ∈ Finset.Icc (-(L : ℤ)) L, c i • F (0, e i)‖)
      atTop (𝓝 ‖∑' i, c i • F (0, e i)‖) := fun e => ((hS e).comp Finset.tendsto_Icc_neg).norm
  obtain ⟨δ, hδ, hm⟩ := exists_between (lt_min (hpos (.refl ℤ)) (hpos (.neg ℤ)))
  obtain ⟨s0, hs0⟩ := hsmall δ hδ
  obtain ⟨L, hL0, hL⟩ := ((Finset.tendsto_Icc_neg.eventually (eventually_ge_atTop s0)).and
    (((hlim (.refl ℤ)).min (hlim (.neg ℤ))).eventually (lt_mem_nhds hm))).exists
  rw [lt_min_iff] at hL
  obtain ⟨q, m, n, s, hs, hrun⟩ := hσ L
  have hbig : δ < ‖∑ i ∈ Finset.Icc (-(L : ℤ)) L, c i • F (σ (q + i))‖ := by
    have h1 : ∀ i ∈ Finset.Icc (-(L : ℤ)) L, c i • F (σ (q + i)) = c i • F (m, n + s * i) :=
      fun i hi => by rw [hrun i (abs_le.2 (Finset.mem_Icc.1 hi))]
    rw [Finset.sum_congr rfl h1, hiso]
    rcases hs with rfl | rfl
    · simpa using hL.1
    · simpa using hL.2
  -- but the sums over larger finite sets differ from the window by at most `δ`
  have hle : ∀ t : Finset ℤ, Finset.Icc (-(L : ℤ)) L ⊆ t →
      ‖∑ i ∈ Finset.Icc (-(L : ℤ)) L, c i • F (σ (q + i))‖ ≤
        ‖∑ i ∈ t, c i • F (σ (q + i))‖ + δ := by
    intro t ht
    have h4 := hs0 _ (σ.injective.comp (add_right_injective q)) (t \ Finset.Icc (-(L : ℤ)) L)
      (Finset.disjoint_of_subset_right hL0 Finset.sdiff_disjoint)
    have h5 := norm_le_add_norm_add'
      (∑ i ∈ t \ Finset.Icc (-(L : ℤ)) L, c i • F (σ (q + i)))
      (∑ i ∈ Finset.Icc (-(L : ℤ)) L, c i • F (σ (q + i)))
    rw [Finset.sum_sdiff ht] at h5
    simp only [Function.comp_apply] at h4
    linarith
  have hfin := ge_of_tendsto ((hshift q).norm.add_const δ) ((eventually_ge_atTop _).mono hle)
  rw [norm_zero, zero_add] at hfin
  exact hbig.not_ge hfin
