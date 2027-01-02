import OMAStatements.S_mo_344907
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

section

open Set Filter MeasureTheory OMA.S_mo_344907
open scoped Topology

private structure HeatSol (s T c : ℝ) (u : ℝ → ℝ → ℝ) : Prop where
  cont : ContinuousOn u.uncurry (Icc s T ×ˢ Icc (-1) 1)
  pde : ∀ t ∈ Ioo s T, ∀ x ∈ Ioo (-1 : ℝ) 1, DifferentiableAt ℝ (u · x) t ∧
    DifferentiableAt ℝ (u t) x ∧ DifferentiableAt ℝ (deriv (u t)) x ∧
    deriv (u · x) t - deriv (deriv (u t)) x + c * u t x = 0

private lemma dexp (a b x : ℝ) :
    HasDerivAt (fun x => Real.exp (a*x+b)) (Real.exp (a*x+b) * a) x := by
  simpa using (((hasDerivAt_id x).const_mul a).add_const b).exp

private lemma barrier (s T k p q : ℝ) : HeatSol s T (k^2) fun t x =>
    p * Real.exp (k*x + -k) - q * (Real.exp (-k*x + -3*k) + Real.exp (-k^2*t + k^2*s)) := by
  have e (t : ℝ) := deriv_eq fun x => ((dexp k (-k) x).const_mul p).fun_sub
    (((dexp (-k) (-3*k) x).add_const (Real.exp (-k^2*t + k^2*s))).const_mul q)
  refine ⟨by unfold Function.uncurry; fun_prop, fun t _ x _ => ⟨by fun_prop, by fun_prop, ?_, ?_⟩⟩
  · rw [e]; fun_prop
  · rw [e, ((((dexp (-k^2) (k^2*s) t).const_add _).const_mul q).const_sub _).deriv,
      ((((dexp k (-k) x).mul_const k).const_mul p).fun_sub
        (((dexp (-k) (-3*k) x).mul_const (-k)).const_mul q)).deriv]
    ring

/-- A positive maximum off the parabolic boundary contradicts the heat equation. -/
private lemma cmpHeat {s T c : ℝ} {u v : ℝ → ℝ → ℝ} (hc : 0 < c) (hu : HeatSol s T c u)
    (hv : HeatSol s T c v) (hi : ∀ x ∈ Icc (-1 : ℝ) 1, u s x ≤ v s x)
    (hl : ∀ t ∈ Icc s T, u t (-1) ≤ v t (-1)) (hr : ∀ t ∈ Icc s T, u t 1 ≤ v t 1)
    (t : ℝ) (ht : t ∈ Ioo s T) (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) : u t x ≤ v t x := by
  by_contra! hp
  obtain ⟨⟨r,y⟩, ⟨hrI,hyI⟩, hmax⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    (s := Icc s t ×ˢ Icc (-1 : ℝ) 1) ⟨(t,x), ⟨ht.1.le, le_rfl⟩, hx⟩
    ((hu.cont.sub hv.cont).mono (prod_mono_left (Icc_subset_Icc_right ht.2.le)))
  have hpy : v r y < u r y := sub_pos.1 <| (sub_pos.2 hp).trans_le <|
    hmax (mk_mem_prod (right_mem_Icc.2 ht.1.le) hx)
  have hrT : r ∈ Icc s T := ⟨hrI.1, hrI.2.trans ht.2.le⟩
  have hsr : s < r := hrI.1.lt_of_ne fun he : s = r => (he ▸ hpy).not_ge (hi y hyI)
  have hyr : y ∈ Ioo (-1 : ℝ) 1 := ⟨hyI.1.lt_of_ne fun he : -1 = y => (he ▸ hpy).not_ge (hl r hrT),
    hyI.2.lt_of_ne fun he : y = 1 => (he ▸ hpy).not_ge (hr r hrT)⟩
  have hrt : r ∈ Ioo s T := ⟨hsr, hrI.2.trans_lt ht.2⟩
  have hy := Ioo_mem_nhds hyr.1 hyr.2
  obtain ⟨d, e, f, g⟩ := hu.pde r hrt y hyr
  obtain ⟨d', e', f', g'⟩ := hv.pde r hrt y hyr
  have hxx : deriv (deriv (u r - v r)) y ≤ 0 := by
    by_contra! hp
    have hm : IsLocalMax (u r - v r) y := by
      filter_upwards [hy] with z hz using hmax (mk_mem_prod hrI (Ioo_subset_Icc_self hz))
    have heq : u r - v r =ᶠ[𝓝 y] fun _ => (u r - v r) y := by
      filter_upwards [hm, isLocalMin_of_deriv_deriv_pos hp hm.deriv_eq_zero
        (e.sub e').continuousAt] with z h1 h2
      exact le_antisymm h1 h2
    exact hp.ne' (by simpa using heq.deriv.deriv_eq)
  have hd : deriv (u r - v r) =ᶠ[𝓝 y] deriv (u r) - deriv (v r) := by
    filter_upwards [hy] with z hz
    exact deriv_sub (hu.pde r hrt z hz).2.1 (hv.pde r hrt z hz).2.1
  rw [hd.deriv_eq, deriv_sub f f'] at hxx
  have htime := (show IsMaxOn (fun z => u z y - v z y) (Icc s r) r from
    fun z hz => hmax (mk_mem_prod (Icc_subset_Icc_right hrI.2 hz) hyI)).localize.hasFDerivWithinAt_nonpos
    (d.hasDerivAt.sub d'.hasDerivAt).hasFDerivAt.hasFDerivWithinAt
    (sub_mem_posTangentConeAt_of_segment_subset (y := s)
      (by rw [segment_symm, segment_eq_Icc hsr.le]))
  simp at htime
  linarith [nonneg_of_mul_nonpos_right htime (sub_neg.2 hsr), mul_lt_mul_of_pos_left hpy hc]

theorem OMA.solution : type_of% @OMA.S_mo_344907.main := by
  intro T a b hT ha hab hb u hu
  let m := (a+b)/2
  let s := T/4
  have ham : a < m := by dsimp [m]; linarith
  have hmb : m < b := by dsimp [m]; linarith
  have hm : 0 < m + 1 := by linarith
  have hs : 0 < s := by dsimp [s]; linarith
  have hsT : s < T := by dsimp [s]; linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (max (2 / (m+1)) (8 / T))
  refine ⟨T*(b-a), 2, T/2*(b-m), 0, N, by positivity, two_pos, by positivity, fun n hn => ?_⟩
  have hk := hN.trans_le ((Nat.cast_le.2 hn).trans_eq ((Nat.cast_natAbs n).trans Int.cast_abs))
  set k := |(n:ℝ)|
  obtain ⟨h1, h2⟩ := max_lt_iff.1 hk
  rw [div_lt_iff₀ hm] at h1
  rw [div_lt_iff₀ hT] at h2
  have hk0 : 0 < k := pos_of_mul_pos_left (two_pos.trans h1) hm.le
  have hc : 0 < k^2 := by positivity
  obtain ⟨huint, -, v, -, hv, -, -, -, -, hlim⟩ := hu n
  have reg (j s) (hs : 0 ≤ s) : HeatSol s T (k^2) (v j) :=
    ⟨(hv j).continuous.mono (prod_mono_left (Icc_subset_Icc_left hs)), fun t ht x hx => by
      have ht' := Ioo_subset_Ioo_left hs ht
      exact ⟨(hv j).timeDifferentiable t ht' x hx, (hv j).spaceDifferentiable t ht' x hx,
        (hv j).spaceTwiceDifferentiable t ht' x hx, sq_abs (n:ℝ) ▸ (hv j).equation t ht' x hx⟩⟩
  have h0 (j t) (ht : t ∈ Ioo 0 T) (x) (hx : x ∈ Icc (-1:ℝ) 1) : 0 ≤ v j t x := by
    simpa using cmpHeat hc (barrier 0 T k 0 0) (reg j 0 le_rfl)
      (fun y hy => by simp [(hv j).initial y hy]) (fun r hr => by simp [(hv j).left r hr])
      (fun r hr => by simpa using ((hv j).right r hr).1) t ht x hx
  have hfull : cylinder 0 T a b ⊆ cylinder 0 T (-1) 1 :=
    prod_mono_right (Ioo_subset_Ioo ha (hb.trans zero_le_one))
  have hbox : cylinder (T/2) T m b ⊆ cylinder 0 T a b :=
    prod_mono (Ioo_subset_Ioo_left (by positivity)) (Ioo_subset_Ioo_left ham.le)
  have hi : IntegrableOn (fun z => u n z.1 z.2 ^ 2) (cylinder 0 T a b) := by
    refine Integrable.mono_measure ?_ (Measure.restrict_mono_set _ hfull)
    simpa [Function.uncurry] using huint.integrable_norm_pow (p := 2) (by decide)
  have vol (s a : ℝ) (hs : s ≤ T) (ha : a ≤ b) :
      volume.real (cylinder s T a b) = (T-s)*(b-a) := by
    rw [cylinder, Measure.volume_eq_prod, measureReal_prod_prod, Real.volume_real_Ioo_of_le hs,
      Real.volume_real_Ioo_of_le ha]
  have fin (s a : ℝ) : volume (cylinder s T a b) ≠ ⊤ :=
    ((Metric.isBounded_Ioo _ _).prod (Metric.isBounded_Ioo _ _)).measure_lt_top.ne
  constructor
  · have hal : ∀ᵐ z ∂volume.restrict (cylinder (T/2) T m b),
        Real.exp (-2*k) ^ 2 ≤ u n z.1 z.2 ^ 2 := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (hbox.trans hfull) hlim,
        ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with z hz hm
      refine pow_le_pow_left₀ (Real.exp_nonneg _) (ge_of_tendsto hz ?_) 2
      filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const hs] with j hj
      have hsz : s < z.1 := by dsimp [s]; linarith [hm.1.1]
      refine le_trans ?_ (cmpHeat hc (barrier s T k 1 1) (reg j s hs.le) ?_ ?_ ?_ z.1
        ⟨hsz, hm.1.2⟩ z.2 (Ioo_subset_Icc_self (hfull (hbox hm)).2))
      · have h1 : Real.exp (-2*k) * 3 ≤ Real.exp (k*z.2 + -k) := by
          rw [show k*z.2 + -k = -2*k + k*(z.2+1) by ring, Real.exp_add]
          gcongr
          nlinarith [Real.add_one_le_exp (k*(z.2+1)), mul_lt_mul_of_pos_left hm.2.1 hk0]
        have h2 : Real.exp (-k*z.2 + -3*k) ≤ Real.exp (-2*k) :=
          Real.exp_le_exp.2 (by nlinarith [mul_lt_mul_of_pos_left hm.2.1 hk0])
        have h3 : Real.exp (-k^2*z.1 + k^2*s) ≤ Real.exp (-2*k) := Real.exp_le_exp.2 (by
          nlinarith [mul_le_mul_of_nonneg_left (show 2 ≤ k*(z.1 - s) by
            dsimp [s]; nlinarith [mul_lt_mul_of_pos_left hm.1.1 hk0]) hk0.le])
        linarith
      · intro y hy
        have := h0 j s ⟨hs, hsT⟩ y hy
        have : Real.exp (k*y + -k) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hy.2])
        simp
        linarith [Real.exp_pos (-(k*y) + -(3*k))]
      · intro r hr
        rw [(hv j).left r ⟨hs.le.trans hr.1, hr.2⟩]
        linarith [Real.exp_pos (-k^2*r + k^2*s),
          congrArg Real.exp (show k * -1 + -k = -k * -1 + -3*k by ring)]
      · intro r hr
        rw [(hv j).rightAfterDelay r ⟨hs.le.trans hr.1, hr.2⟩ (hj.trans hr.1)]
        have : Real.exp (k*1 + -k) = 1 := by simp
        linarith [Real.exp_pos (-k*1 + -3*k), Real.exp_pos (-k^2*r + k^2*s)]
    refine le_trans (le_of_eq ?_) ((setIntegral_mono_ae_restrict (integrableOn_const (fin _ _))
      (hi.mono_set hbox) hal).trans
      (setIntegral_mono_set hi (.of_forall fun _ => sq_nonneg _) hbox.eventuallyLE))
    rw [setIntegral_const, vol _ _ (by linarith) hmb.le, smul_eq_mul, ← Real.exp_nat_mul]
    ring_nf
  · have hau : ∀ᵐ z ∂volume.restrict (cylinder 0 T a b), u n z.1 z.2 ^ 2 ≤ Real.exp (-2*k) := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hfull hlim,
        ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with z hz hm
      have hx := Ioo_subset_Icc_self (hfull hm).2
      have hn : 0 ≤ u n z.1 z.2 := ge_of_tendsto' hz fun j => h0 j _ hm.1 _ hx
      have h1 : u n z.1 z.2 ≤ Real.exp (-k) := le_of_tendsto' hz fun j => by
        refine (cmpHeat hc (reg j 0 le_rfl) (barrier 0 T k 1 0)
          (fun y hy => by simp [(hv j).initial y hy, Real.exp_nonneg])
          (fun r hr => by simp [(hv j).left r hr, Real.exp_nonneg])
          (fun r hr => by simpa using ((hv j).right r hr).2) _ hm.1 _ hx).trans ?_
        simpa using mul_nonpos_of_nonneg_of_nonpos hk0.le (hm.2.2.le.trans hb)
      exact (pow_le_pow_left₀ hn h1 2).trans_eq (by rw [← Real.exp_nat_mul]; ring_nf)
    rw [Real.rpow_zero, div_one]
    refine (setIntegral_mono_ae_restrict hi (integrableOn_const (fin _ _)) hau).trans_eq ?_
    rw [setIntegral_const, vol 0 a hT.le hab.le, sub_zero, smul_eq_mul]

end
