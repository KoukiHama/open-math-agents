import OMAStatements.S_mse_2084716_c2

noncomputable section
open OMA.S_mse_2084716_c2 Filter Set MeasureTheory Polynomial
open scoped Topology
namespace Correction

private def q (m : ℕ) (t : ℝ) := t^(m+2) * (1-t)
private def wa (m : ℕ) (t : ℝ) := ((m+2:ℝ) - (m+3)*t) * t^m
private def wb (m : ℕ) (t : ℝ) := t^(m+2)
private def G (m : ℕ) (w : ℝ → ℝ) (t : ℝ) := w t / (1 - q m t)

private lemma qbound (m : ℕ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    0 ≤ q m t ∧ q m t ≤ 1/2 := by
  obtain ⟨h0,h1⟩ := ht
  have h := mul_le_mul_of_nonneg_right (pow_le_of_le_one h0 h1 (n := m+2) (by omega)) (sub_nonneg.2 h1)
  exact ⟨mul_nonneg (pow_nonneg h0 _) (by linarith), h.trans (by nlinarith [sq_nonneg (t - 1/2)])⟩

private lemma contG (m : ℕ) {w : ℝ → ℝ} (hw : Continuous w) :
    ContinuousOn (G m w) (Icc 0 1) :=
  hw.continuousOn.div (by unfold q; fun_prop) fun t ht => by
    linarith [(qbound m ht).2]

/- 在 [0,1] 上用几何级数展开 1/(1-q)，由 q ≤ 1/2 得到可求和的控制。 -/
private lemma series (m : ℕ) {w : ℝ → ℝ} (hw : Continuous w) :
    HasSum (fun n : ℕ => ∫ t in (0:ℝ)..1, w t * q m t ^ n)
      (∫ t in (0:ℝ)..1, G m w t) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hw.continuousOn (s := Icc (0:ℝ) 1))
  have hI : ∀ t ∈ uIoc (0:ℝ) 1, t ∈ Icc (0:ℝ) 1 := fun t ht => by simpa using uIoc_subset_uIcc ht
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun n _ => C * (1/2)^n) (fun n => Continuous.aestronglyMeasurable
      (by unfold q; fun_prop)) (fun n => .of_forall fun t ht => ?_)
    (.of_forall fun _ _ => summable_geometric_two.mul_left C) intervalIntegrable_const (.of_forall fun t ht => ?_)
  all_goals obtain ⟨hp,hl⟩ := qbound m (hI t ht)
  · rw [norm_mul, norm_pow, Real.norm_of_nonneg hp]
    have := hC t (hI t ht)
    exact mul_le_mul this (pow_le_pow_left₀ hp hl n) (by positivity) ((norm_nonneg _).trans this)
  · exact (hasSum_geometric_of_lt_one hp (by linarith)).mul_left (w t)

private lemma moment (m d n : ℕ) :
    (∫ t in (0:ℝ)..1, t^d * q m t ^ n) =
      (n.factorial : ℝ) * (d+(m+2)*n).factorial / (d+(m+2)*n+n+1).factorial := by
  simp_rw [q, mul_pow, ← mul_assoc, ← pow_mul, ← pow_add]
  generalize d+(m+2)*n = p
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  have H := Complex.betaIntegral_eq_Gamma_mul_div (p+1) (n+1) (by simp; positivity) (by simp; positivity)
  rw [show (p:ℂ)+1+(n+1) = ((p+n+1:ℕ):ℂ)+1 by push_cast; ring] at H
  simp only [Complex.betaIntegral, add_sub_cancel_right, Complex.cpow_natCast, Complex.Gamma_nat_eq_factorial] at H
  push_cast
  rw [H, mul_comm]

private lemma sumB (m : ℕ) : HasSum (b m) (∫ t in (0:ℝ)..1, G m (wb m) t) :=
  (series m (by unfold wb; fun_prop)).congr_fun fun n => by
    unfold wb b
    rw [moment, show m+2+(m+2)*n+n+1 = (m+3)*n+m+3 by ring]

private lemma sumA (m : ℕ) : HasSum (a m) (∫ t in (0:ℝ)..1, G m (wa m) t) := by
  refine (series m (by unfold wa; fun_prop)).congr_fun fun n => ?_
  simp_rw [show ∀ t, wa m t * q m t ^ n =
    (m+2:ℝ) * (t^m * q m t ^ n) - (m+3:ℝ) * (t^(m+1) * q m t ^ n) from fun t => by unfold wa; ring]
  have hi (c : ℝ) (k : ℕ) : IntervalIntegrable (fun t => c * (t^k * q m t ^ n)) volume 0 1 :=
    Continuous.intervalIntegrable (by unfold q; fun_prop) _ _
  rw [intervalIntegral.integral_sub (hi _ _) (hi _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, moment, moment]
  unfold a
  rw [show (m+3)*n+m+2 = m+(m+2)*n+n+1+1 by ring,
    show m+1+(m+2)*n = m+(m+2)*n+1 by ring,
    show m+(m+2)*n+1+n+1 = m+(m+2)*n+n+1+1 by ring,
    Nat.factorial_succ (m+(m+2)*n+n+1), Nat.factorial_succ (m+(m+2)*n)]
  push_cast
  field_simp
  ring

private lemma posP (m : ℕ) {x : ℝ} (hx : 1 ≤ x) : 0 < x^(m+3) - x + 1 := by
  linarith [le_self_pow₀ hx (show m+3 ≠ 0 by omega)]

private lemma subs (m : ℕ) (x : ℝ) (hx : 1 ≤ x) :
    G m (wa m) x⁻¹ = x^2 * fa m x ∧ G m (wb m) x⁻¹ = x^2 * fb m x := by
  have hx0 : x ≠ 0 := by linarith
  have hp := (posP m hx).ne'
  have h : 1 - q m x⁻¹ = (x^(m+3) - x + 1) / x^(m+3) := by
    unfold q; rw [inv_pow]; field_simp; ring
  unfold G wa wb fa fb
  simp only [h, inv_pow]
  constructor <;> field_simp <;> ring

/- 在有限区间作 t = 1/x 的代换，再用原函数在 0 处的连续性取极限。 -/
private lemma improper {f g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1))
    (he : ∀ x : ℝ, 1 ≤ x → g x⁻¹ = x^2 * f x) :
    Tendsto (fun R : ℝ => ∫ x in (1:ℝ)..R, f x) atTop (𝓝 (∫ t in (0:ℝ)..1, g t)) := by
  have hc := intervalIntegral.continuousOn_primitive_interval_left (μ := volume) (f := g) (a := 0) (b := 1)
    (by simpa using hg.integrableOn_Icc) 0 left_mem_uIcc
  have ht : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝[uIcc 0 1] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero, ?_⟩
    filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    rw [uIcc_of_le zero_le_one]
    exact ⟨inv_nonneg.mpr (by linarith), inv_le_one_of_one_le₀ hx⟩
  refine (hc.tendsto.comp ht).congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with R hR
  have hx : ∀ x ∈ uIcc (1:ℝ) R, 1 ≤ x := by
    rw [uIcc_of_le hR]; exact fun _ h => h.1
  have h0 : ∀ x ∈ uIcc (1:ℝ) R, x ≠ 0 := fun x h => (zero_lt_one.trans_le (hx x h)).ne'
  have hh := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos (a := 1) (b := R) (g := g)
    (f := fun x : ℝ => x⁻¹) (f' := fun x => -(x^2)⁻¹) (continuousOn_id.inv₀ h0)
    (fun x h => hasDerivAt_inv (h0 x (Ioo_subset_Icc_self h))) (fun x _ => neg_nonpos.2 (by positivity))
  simp only [inv_one] at hh
  change (∫ t in R⁻¹..1, g t) = _
  rw [intervalIntegral.integral_symm, ← hh, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun x h => ?_
  simp only [Function.comp_apply, he x (hx x h)]
  have := h0 x h
  field_simp

private lemma degP (m : ℕ) : (poly m).natDegree = m+3 := by
  unfold poly; compute_degree!

private lemma sumZero (m : ℕ) : (poly m).roots.sum = 0 := by
  have hm : (poly m).Monic := by unfold poly; monicity!
  have h := (IsAlgClosed.splits (poly m)).nextCoeff_eq_neg_sum_roots_of_monic hm
  rw [nextCoeff, degP] at h
  simpa [poly, coeff_X, coeff_one] using h

private lemma evalP (m : ℕ) (z : ℂ) :
    (poly m).eval z = z^(m+3) - z + 1 := by
  simp [poly]; ring

private lemma noRoot (m : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    (poly m).eval (x:ℂ) ≠ 0 := by
  rw [evalP]; exact_mod_cast (posP m hx).ne'

/- 若根是实数，则它严格小于 1。因此线段 1-tz 避开主值对数的割线。 -/
private lemma safe (m : ℕ) {z : ℂ} (hz : z ∈ (poly m).roots)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : 1 - (t:ℂ)*z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_contra! h
  simp at h
  obtain ⟨h1, rfl | h2⟩ := h
  · norm_num at h1
  · have hr : 0 < z.re := pos_of_mul_pos_right (zero_lt_one.trans_le h1) ht.1
    have e : (z.re:ℂ) = z := Complex.ext rfl h2.symm
    exact noRoot m (h1.trans (mul_le_of_le_one_left hr.le ht.2)) (e.symm ▸ isRoot_of_mem_roots hz)

private def D (m : ℕ) (x : ℂ) : ℂ := (m+2:ℂ)*x - (m+3)
private def W (m : ℕ) (w : ℂ → ℂ) (x : ℂ) : ℂ :=
  ((poly m).roots.map fun z => w z * z / (x-z)).sum

private lemma diffne {m : ℕ} {x z : ℂ} (hx : (poly m).eval x ≠ 0)
    (hz : z ∈ (poly m).roots) : x-z ≠ 0 :=
  sub_ne_zero.2 fun h => hx (h ▸ isRoot_of_mem_roots hz)

/- 将 x P′(x)/P(x) 减去根的总数 k，得到 D(x)/P(x)。 -/
private lemma basic (m : ℕ) (x : ℂ) (hx : (poly m).eval x ≠ 0) :
    ((poly m).roots.map fun z => z / (x-z)).sum = D m x / (poly m).eval x := by
  have e : ∀ z ∈ (poly m).roots, z / (x-z) = x * (1 / (x-z)) - 1 := fun z hz => by
    have := diffne hx hz; field_simp; ring
  rw [Multiset.map_congr rfl e, Multiset.sum_map_sub, Multiset.sum_map_mul_left,
    ← (IsAlgClosed.splits (poly m)).eval_derivative_div_eval_of_ne_zero hx]
  simp [← (IsAlgClosed.splits (poly m)).natDegree_eq_card_roots, degP]
  field_simp
  simp [poly, D]
  ring

private def c (m : ℕ) : ℝ := (m+3:ℝ)/(m+2)

private lemma cge (m : ℕ) : 1 ≤ c m :=
  (one_le_div (by positivity)).2 (by linarith)

private lemma Dfactor (m : ℕ) (z : ℂ) :
    D m z = -((m:ℂ)+2) * ((c m : ℂ)-z) := by
  have hn : (m:ℂ)+2 ≠ 0 := by exact_mod_cast (m+1).succ_ne_zero
  unfold D c; push_cast; field_simp; ring

private lemma partA (m : ℕ) (x : ℂ) (hx : (poly m).eval x ≠ 0) :
    W m id x = x * (D m x / (poly m).eval x) := by
  have e : ∀ z ∈ (poly m).roots, id z * z / (x-z) = x * (z / (x-z)) - z := fun z hz => by
    have := diffne hx hz; simp only [id]; field_simp; ring
  rw [W, Multiset.map_congr rfl e, Multiset.sum_map_sub, Multiset.sum_map_mul_left, basic m x hx,
    Multiset.map_id', sumZero, sub_zero]

/- 在 c = k/(k-1) 处上式为零。将两处的等式相减并约去 D(x)。 -/
private lemma partB (m : ℕ) (x : ℂ) (hx : (poly m).eval x ≠ 0)
    (hne : x ≠ (c m : ℂ)) :
    W m (fun z => (D m z)⁻¹) x = 1 / (poly m).eval x := by
  have hc := noRoot m (cge m)
  have hn : (m:ℂ)+2 ≠ 0 := by exact_mod_cast (m+1).succ_ne_zero
  have hd : D m x ≠ 0 := by
    rw [Dfactor]
    exact mul_ne_zero (neg_ne_zero.mpr hn) (sub_ne_zero.mpr hne.symm)
  apply mul_left_cancel₀ hd
  have e : ∀ z ∈ (poly m).roots, D m x * ((D m z)⁻¹ * z / (x-z)) = z / (x-z) - z / ((c m:ℂ)-z) :=
    fun z hz => by
      have hu := diffne hx hz
      have hv := diffne hc hz
      rw [Dfactor, Dfactor]; field_simp; ring
  rw [W, ← Multiset.sum_map_mul_left, Multiset.map_congr rfl e, Multiset.sum_map_sub, basic m x hx,
    basic m _ hc, show D m (c m) = 0 by rw [Dfactor]; simp]
  ring

/- 求积分时可以忽略单点 t = 1/c，这使第二式中的约分合法。 -/
private lemma closedForm (m : ℕ) (w : ℂ → ℂ) (g : ℝ → ℝ)
    (h : ∀ x : ℝ, 1 ≤ x → x ≠ c m → (g x⁻¹ : ℂ) = (x:ℂ) * W m w x) :
    (↑(∫ t in (0:ℝ)..1, g t) : ℂ) =
      -((poly m).roots.map fun z => w z * Complex.log (1-z)).sum := by
  have key (z : (poly m).roots) :
      IntervalIntegrable (fun t : ℝ => w z * z / (1 - (t:ℂ)*z)) volume 0 1 ∧
      (∫ t in (0:ℝ)..1, w z * z / (1 - (t:ℂ)*z)) = -(w z * Complex.log (1-z)) := by
    have hs : ∀ t ∈ uIcc (0:ℝ) 1, 1 - (t:ℂ)*z ∈ Complex.slitPlane :=
      fun t ht => safe m Multiset.coe_mem (by simpa using ht)
    have hK : IntervalIntegrable (fun t : ℝ => w z * z / (1 - (t:ℂ)*z)) volume 0 1 :=
      (continuousOn_const.div (by fun_prop) fun t ht =>
        Complex.slitPlane_ne_zero (hs t ht)).intervalIntegrable
    have hd : ∀ t ∈ uIcc (0:ℝ) 1, HasDerivAt (fun y : ℝ => -(w z * Complex.log (1-(y:ℂ)*z)))
        (w z * z / (1 - (t:ℂ)*z)) t := fun t ht => by
      have h := (((hasDerivAt_id' (t:ℂ)).mul_const (z:ℂ)).const_sub 1).clog (hs t ht)
      convert (h.comp_ofReal.const_mul (w z)).neg using 1
      all_goals first | rfl | ring
    exact ⟨hK, by simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hd hK⟩
  simp only [← Multiset.map_univ (poly m).roots, ← Finset.sum_eq_multiset_sum,
    ← Finset.sum_neg_distrib, ← (key _).2]
  rw [← intervalIntegral.integral_finsetSum fun z _ => (key z).1, ← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [volume.ae_ne (c m)⁻¹] with t ht ht'
  rw [uIoc_of_le zero_le_one] at ht'
  have hh := h t⁻¹ ((one_le_inv₀ ht'.1).2 ht'.2) (mt inv_eq_iff_eq_inv.1 ht)
  rw [inv_inv] at hh
  have h0 : (t:ℂ) ≠ 0 := by exact_mod_cast ht'.1.ne'
  rw [hh, W, ← Multiset.sum_map_mul_left, ← Multiset.map_univ (poly m).roots]
  refine Finset.sum_congr rfl fun z _ => ?_
  push_cast
  field_simp

end Correction

open Correction

theorem OMA.solution : type_of% @OMA.S_mse_2084716_c2.main := by
  intro m
  refine ⟨_, _, sumA m, sumB m, improper (contG m (by unfold wa; fun_prop)) (fun x hx => (subs m x hx).1),
    improper (contG m (by unfold wb; fun_prop)) (fun x hx => (subs m x hx).2), ?_, ?_⟩
  · apply closedForm m id
    intro x hx _
    rw [(subs m x hx).1, partA m _ (noRoot m hx), evalP]
    unfold fa D
    push_cast
    ring
  · have hb : ∀ x : ℝ, 1 ≤ x → x ≠ c m →
        (G m (wb m) x⁻¹ : ℂ) = (x:ℂ) * W m (fun z => (D m z)⁻¹) x := by
      intro x hx hne
      rw [(subs m x hx).2, partB m _ (noRoot m hx) (by exact_mod_cast hne), evalP]
      unfold fb
      push_cast
      have h0 : (x:ℂ) ≠ 0 := by exact_mod_cast (show x ≠ 0 by linarith)
      field_simp
    simpa only [D, div_eq_mul_inv, mul_comm] using closedForm m _ _ hb

end
