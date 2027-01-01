import OMAStatements.S_mo_432233_c2
import Mathlib

namespace Pf432233
open OMA.S_mo_432233_c2 Set

private lemma bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : ℝ → E → E) (c : ℝ → E → ℝ) (u : ℝ × E → ℝ)
    (hb : HasCharacteristics b) (hu : IsClassicalSolution b c u)
    (A : ℝ) (M : ℝ → ℝ) (t : ℝ) (ht : 0 ≤ t) (hA : ∀ x, |u (0, x)| ≤ A)
    (hM : ∀ s ∈ Icc 0 t, ∀ x, |c s x * u (s, x)| ≤ M s)
    (hi : IntervalIntegrable M MeasureTheory.volume 0 t) (x : E) :
    |u (t, x)| ≤ A + ∫ s in (0 : ℝ)..t, M s := by
  obtain ⟨γ, hγ, hd⟩ := hb t ht x
  obtain ⟨hdiff, heq⟩ := hu
  have key : ∀ s ∈ Icc 0 t,
      HasDerivWithinAt (fun r => u (r, γ r)) (-(c s (γ s) * u (s, γ s))) (Icc 0 t) s := by
    intro s hs
    have h1 : HasDerivWithinAt (fun r => (r, γ r)) ((1 : ℝ), -b s (γ s)) (Icc 0 t) s :=
      (hasDerivWithinAt_id s _).prodMk (hd s hs)
    have h2 := (hdiff (s, γ s)).hasFDerivAt.comp_hasDerivWithinAt s h1
    have h3 : fderiv ℝ u (s, γ s) ((1 : ℝ), -b s (γ s)) = -(c s (γ s) * u (s, γ s)) := by
      have e : ((1 : ℝ), -b s (γ s)) = ((1 : ℝ), (0 : E)) - ((0 : ℝ), b s (γ s)) := by
        ext <;> simp
      rw [e, map_sub]
      linarith [heq s hs.1 (γ s)]
    rw [h3] at h2
    exact h2
  have hc : ContinuousOn (fun r => u (r, γ r)) (Icc 0 t) := fun s hs => (key s hs).continuousWithinAt
  have key' : ∀ s ∈ Ioo 0 t,
      HasDerivWithinAt (fun r => u (r, γ r)) (-(c s (γ s) * u (s, γ s))) (Ioi s) s := by
    intro s hs
    exact ((key s ⟨hs.1.le, hs.2.le⟩).hasDerivAt (Icc_mem_nhds hs.1 hs.2)).hasDerivWithinAt
  have hi' : MeasureTheory.IntegrableOn M (Icc 0 t) := by
    rwa [integrableOn_Icc_iff_integrableOn_Ioc, ← intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  have up := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le ht hc key' hi'
    (fun s hs => by
      have := abs_le.1 (hM s ⟨hs.1.le, hs.2.le⟩ (γ s)); linarith)
  have lo := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le ht hc.neg
    (fun s hs => (key' s hs).neg) hi'
    (fun s hs => by
      have := abs_le.1 (hM s ⟨hs.1.le, hs.2.le⟩ (γ s)); linarith)
  have h0 := abs_le.1 (hA (γ 0))
  simp only [hγ, Pi.neg_apply] at up lo
  rw [abs_le]
  constructor <;> linarith

private lemma weakNorm {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (I : Set ℝ)
    (u : ℝ → H) : ContinuousOn u I ↔
      (∀ h : H, ContinuousOn (fun t => inner ℝ (u t) h) I) ∧ ContinuousOn (fun t => ‖u t‖) I := by
  constructor
  · intro h
    exact ⟨fun v => h.inner continuousOn_const, h.norm⟩
  · rintro ⟨hw, hn⟩ t ht
    have h1 : Filter.Tendsto (fun s => ‖u s‖ ^ 2 - 2 * inner ℝ (u s) (u t) + ‖u t‖ ^ 2)
        (nhdsWithin t I) (nhds (‖u t‖ ^ 2 - 2 * inner ℝ (u t) (u t) + ‖u t‖ ^ 2)) :=
      (((hn t ht).tendsto.pow 2).sub ((hw (u t) t ht).tendsto.const_mul 2)).add_const _
    have h2 : ‖u t‖ ^ 2 - 2 * inner ℝ (u t) (u t) + ‖u t‖ ^ 2 = 0 := by
      rw [real_inner_self_eq_norm_sq]; ring
    rw [h2] at h1
    have h3 : Filter.Tendsto (fun s => ‖u s - u t‖ ^ 2) (nhdsWithin t I) (nhds 0) :=
      h1.congr fun s => (norm_sub_sq_real (u s) (u t)).symm
    have h4 := h3.sqrt
    simp only [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] at h4
    exact tendsto_iff_norm_sub_tendsto_zero.2 h4

end Pf432233

theorem OMA.solution : type_of% @OMA.S_mo_432233_c2.main :=
  ⟨fun _ _ _ b c u hb hu A M t ht hA hM hi x =>
      Pf432233.bound b c u hb hu A M t ht hA hM hi x,
    fun _ _ _ I u => Pf432233.weakNorm I u⟩
