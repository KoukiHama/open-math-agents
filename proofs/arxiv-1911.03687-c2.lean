import OMAStatements.S_arxiv_1911_03687_c2
import Mathlib

namespace LyapAux
open OMA.S_arxiv_1911_03687_c2 Filter Topology Set

variable {r : ℕ} (net : Network r) (m : ℕ)

/-- total rate of the reactions producing / consuming the species -/
def up (x : ℝ) : ℝ := ∑ i with net.output i = net.input i + m, flux net i x
def dn (x : ℝ) : ℝ := ∑ i with ¬net.output i = net.input i + m, flux net i x

lemma flux_pos (i : Fin r) {x : ℝ} (hx : 0 < x) : 0 < flux net i x :=
  mul_pos (net.rate_pos i) (pow_pos hx _)

lemma smooth (s : Finset (Fin r)) : ContDiff ℝ 2 fun x => ∑ i ∈ s, flux net i x :=
  ContDiff.sum fun _ _ => contDiff_const.mul (contDiff_id.pow _)

variable (h : ∀ i, net.output i = net.input i + m ∨ net.input i = net.output i + m)

include h in
lemma sum_eq (F : ℝ → ℝ) (x : ℝ) : ∑ i, flux net i x * F (jump net i) =
    up net m x * F m + dn net m x * F (-m) := by
  rw [up, dn, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    fun i => net.output i = net.input i + m]
  congr 1 <;> refine Finset.sum_congr rfl fun i hi => ?_ <;> rw [Finset.mem_filter] at hi
  · simp [jump, hi.2]
  · simp [jump, (h i).resolve_left hi.2]

include h in
lemma field_eq (x : ℝ) : field net x = m * (up net m x - dn net m x) :=
  (sum_eq net m h id x).trans (by simp only [id]; ring)

/-- In a neighbourhood the field points towards an attracting equilibrium. -/
lemma field_sign {a : ℝ} (hs : AsympStable net a) :
    ∃ δ > 0, ∀ x > 0, |x - a| < δ → (a < x → field net x < 0) ∧ (x < a → 0 < field net x) := by
  obtain ⟨-, -, δ, hδ, H⟩ := hs
  refine ⟨δ, hδ, fun x hx hxa => ?_⟩
  obtain ⟨⟨u, hu⟩, hall⟩ := H x hx hxa
  have hne : x ≠ a → field net x ≠ 0 := fun hxne h0 => hxne <|
    tendsto_nhds_unique tendsto_const_nhds <| hall (fun _ => x)
      ⟨rfl, fun _ _ => ⟨hx, (hasDerivWithinAt_const ..).congr_deriv h0.symm⟩⟩
  have hc (T) : ContinuousOn u (Icc 0 T) := fun t ht =>
    (hu.2 t ht.1).2.continuousWithinAt.mono Icc_subset_Ici_self
  have hd (t) (ht : 0 ≤ t) : HasDerivWithinAt u (field net (u t)) (Ici t) t :=
    (hu.2 t ht).2.mono (Ici_subset_Ici.2 ht)
  refine ⟨fun hax => (hne hax.ne').lt_or_gt.resolve_right fun hp => hax.not_ge <|
      ge_of_tendsto (hall u hu) <| (eventually_ge_atTop 0).mono fun T hT => ?_,
    fun hax => (hne hax.ne).lt_or_gt.resolve_left fun hp => hax.not_ge <|
      le_of_tendsto (hall u hu) <| (eventually_ge_atTop 0).mono fun T hT => ?_⟩
  · exact image_le_of_deriv_right_lt_deriv_boundary' continuousOn_const
      (fun _ _ => hasDerivWithinAt_const ..) hu.1.ge (hc T) (fun t ht => hd t ht.1)
      (fun t _ e => e ▸ hp) ⟨hT, le_rfl⟩
  · exact image_le_of_deriv_right_lt_deriv_boundary' (hc T) (fun t ht => hd t ht.1) hu.1.le
      continuousOn_const (fun _ _ => hasDerivWithinAt_const ..) (fun t _ e => e ▸ hp) ⟨hT, le_rfl⟩

end LyapAux

open OMA.S_arxiv_1911_03687_c2 Filter Topology Set LyapAux intervalIntegral in
theorem OMA.solution : type_of% @OMA.S_arxiv_1911_03687_c2.main := by
  intro r net m hm h a ha hs
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hbal : up net m a = dn net m a := sub_eq_zero.1 <|
    (mul_eq_zero.1 ((field_eq net m h a).symm.trans hs.1)).resolve_left hm'.ne'
  obtain ⟨δ, hδ, hsign⟩ := field_sign net hs
  have h0 : 0 < up net m a + dn net m a := by
    rw [up, dn, Finset.sum_filter_add_sum_filter_not]
    exact Finset.sum_pos (fun i _ => flux_pos net i ha) <| Finset.nonempty_of_sum_ne_zero
      ((hsign (a + δ / 2) (by positivity) (by rw [add_sub_cancel_left, abs_of_pos] <;> linarith)).1
        (by linarith)).ne
  have h1 : 0 < up net m a := by linarith
  have h2 : 0 < dn net m a := hbal ▸ h1
  have hP : ∀ x > 0, 0 < up net m x := fun x hx =>
    Finset.sum_pos (fun i _ => flux_pos net i hx) (Finset.nonempty_of_sum_ne_zero h1.ne')
  have hQ : ∀ x > 0, 0 < dn net m x := fun x hx =>
    Finset.sum_pos (fun i _ => flux_pos net i hx) (Finset.nonempty_of_sum_ne_zero h2.ne')
  let g : ℝ → ℝ := fun x => (Real.log (dn net m x) - Real.log (up net m x)) / m
  have hg : ContDiffOn ℝ 2 g (Ioi 0) :=
    (((smooth net _ : ContDiff ℝ 2 (dn net m)).contDiffOn.log fun x hx => (hQ x hx).ne').sub
      ((smooth net _ : ContDiff ℝ 2 (up net m)).contDiffOn.log fun x hx => (hP x hx).ne')).div_const _
  let f : ℝ → ℝ := fun x => ∫ t in a..x, g t
  have hint : ∀ x > 0, IntervalIntegrable g MeasureTheory.volume a x := fun x hx =>
    (hg.continuousOn.mono (ordConnected_Ioi.uIcc_subset ha hx)).intervalIntegrable
  have hder : ∀ x > 0, HasDerivAt f (g x) x := fun x hx =>
    integral_hasDerivAt_right (hint x hx) (hg.continuousOn.stronglyMeasurableAtFilter isOpen_Ioi x hx)
      (hg.continuousOn.continuousAt (Ioi_mem_nhds hx))
  have hmg : ∀ x > 0, Real.exp (m * g x) = dn net m x / up net m x := fun x hx => by
    rw [mul_div_cancel₀ _ hm'.ne', Real.exp_sub, Real.exp_log (hQ x hx), Real.exp_log (hP x hx)]
  have hmg' : ∀ x > 0, Real.exp (-(m * g x)) = up net m x / dn net m x := fun x hx => by
    rw [Real.exp_neg, hmg x hx, inv_div]
  refine ⟨f, ?_, fun x hx => ?_, fun hcase => ?_, integral_same, ?_⟩
  · rw [← one_add_one_eq_two, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    exact ⟨fun x hx => (hder x hx).differentiableAt.differentiableWithinAt, by simp,
      (hg.of_le one_le_two).congr fun x hx => (hder x hx).deriv⟩
  · rw [pde, (hder x hx).deriv, sum_eq net m h fun j => 1 - Real.exp (j * g x), neg_mul, hmg x hx,
      hmg' x hx]
    have := (hP x hx).ne'; have := (hQ x hx).ne'
    field_simp; ring
  · -- down rate divided by `x ^ m`
    let R : ℝ → ℝ := fun x =>
      ∑ i with ¬net.output i = net.input i + m, net.rate i * x ^ net.output i
    have hR : ∀ x, dn net m x = x ^ m * R x := fun x => by
      simp only [dn, R, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [flux, (h i).resolve_left (Finset.mem_filter.1 hi).2, pow_add]; ring
    have hbd : EqOn (boundary net f) (fun x => up net m 0 - R 0 * (up net m x / R x)) (Ioi 0) := by
      intro x (hx : 0 < x)
      unfold boundary
      rw [(hder x hx).deriv]
      congr 1
      · rw [up, Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : net.input i = 0
        · have : net.output i = net.input i + m := by have := h i; omega
          simp [this, hi, flux]
        · simp [hi, flux]
      · rw [show R 0 = _ from Finset.sum_filter _ _, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : net.output i = 0
        · have hin : net.input i = m := by have := h i; omega
          have hj : jump net i = -m := by simp [jump, hi, hin]
          rw [if_pos hi, if_pos (by omega), hj, neg_mul, hmg' x hx, hR, flux, hin, hi]
          have := (pow_pos hx m).ne'
          field_simp
        · simp [hi]
    refine Tendsto.congr' hbd.eventuallyEq_nhdsWithin.symm ?_
    have hupc : ContinuousWithinAt (up net m) (Ioi 0) 0 :=
      (smooth net _ : ContDiff ℝ 2 (up net m)).continuous.continuousWithinAt
    have hRc : ContinuousWithinAt R (Ioi 0) 0 :=
      (continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_pow _)).continuousWithinAt
    by_cases hq : R 0 = 0
    · have : up net m 0 = 0 := by
        rcases hcase with ⟨i, hi⟩ | hin
        · refine absurd hq (Finset.sum_pos' (fun j _ => mul_nonneg (net.rate_pos j).le
            (pow_nonneg le_rfl _)) ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, by omega⟩, ?_⟩).ne'
          simp [hi, net.rate_pos]
        · exact Finset.sum_eq_zero fun i _ => by simp [flux, hin i]
      simp [hq, this]
    · simpa [mul_div_cancel₀ _ hq] using ((hupc.div hRc hq).const_mul (R 0)).const_sub (up net m 0)
  · have hgs : ∀ x > 0, |x - a| < δ → (a < x → 0 < g x) ∧ (x < a → g x < 0) := fun x hx hxa => by
      have h1 := hsign x hx hxa
      rw [field_eq net m h] at h1
      exact ⟨fun hh => div_pos (sub_pos.2 <| Real.log_lt_log (hP x hx) <| sub_neg.1 <|
          neg_of_mul_neg_right (h1.1 hh) hm'.le) hm',
        fun hh => div_neg_of_neg_of_pos (sub_neg.2 <| Real.log_lt_log (hQ x hx) <| sub_pos.1 <|
          pos_of_mul_pos_right (h1.2 hh) hm'.le) hm'⟩
    refine ⟨δ, hδ, fun x hx hxa hne => ?_⟩
    rw [(hder x hx).deriv]
    have := abs_lt.1 hxa
    rcases hne.lt_or_gt with hlt | hlt
    · refine ⟨?_, mul_neg_of_neg_of_pos ((hgs x hx hxa).2 hlt) ((hsign x hx hxa).2 hlt)⟩
      show 0 < ∫ t in a..x, g t
      rw [integral_symm, ← integral_neg]
      exact intervalIntegral_pos_of_pos_on (hint x hx).symm.neg (fun t ht => neg_pos.2 <|
        (hgs t (hx.trans ht.1) <| abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩).2 ht.2) hlt
    · exact ⟨intervalIntegral_pos_of_pos_on (hint x hx) (fun t ht =>
        (hgs t (ha.trans ht.1) <| abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩).1 ht.1) hlt,
        mul_neg_of_pos_of_neg ((hgs x hx hxa).1 hlt) ((hsign x hx hxa).1 hlt)⟩
