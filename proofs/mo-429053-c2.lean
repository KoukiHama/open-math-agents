import OMAStatements.S_mo_429053_c2
import Mathlib

namespace MO429053Proof

open Filter Topology Set Gradient OMA.S_mo_429053_c2

/-- The stable set of `0` for a scalar field `V`. -/
def stab (V : ℝ → ℝ) : Set ℝ :=
  {z | ∃ u : ℝ → ℝ, u 0 = z ∧ (∀ t, 0 ≤ t → HasDerivAt u (V (u t)) t) ∧ Tendsto u atTop (𝓝 0)}

theorem grad_eq {f V : ℝ → ℝ} (h : ∀ x, HasDerivAt f (V x) x) : ∇ f = V := by
  funext x
  rw [gradient_eq_deriv', (h x).deriv]

theorem stable_eq {f V : ℝ → ℝ} (h : ∀ x, HasDerivAt f (V x) x) : stableSet f 0 = stab V := by
  simp only [stableSet, stab, grad_eq h]


/-- A forward trajectory of a field with nonnegative values is monotone on `[0, ∞)`. -/
theorem mono_traj {g g' : ℝ → ℝ} (hg : ∀ t, 0 ≤ t → HasDerivAt g (g' t) t)
    (hpos : ∀ t, 0 ≤ t → 0 ≤ g' t) : MonotoneOn g (Ici 0) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := g') (convex_Ici 0) ?_ ?_ ?_
  · intro t ht
    exact (hg t ht).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    exact (hg t (le_of_lt ht)).hasDerivWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    exact hpos t (le_of_lt ht)

/-- If `g ≥ c > 0` on `[0, ∞)` then `g` does not tend to `0`. -/
theorem not_tendsto {g : ℝ → ℝ} {c : ℝ} (hc : 0 < c) (hg : ∀ t, 0 ≤ t → c ≤ g t) :
    ¬ Tendsto g atTop (𝓝 0) := by
  intro h
  have h1 : ∀ᶠ t in atTop, g t < c := (tendsto_order.1 h).2 c hc
  obtain ⟨t, ht1, ht2⟩ := (h1.and (eventually_ge_atTop 0)).exists
  exact absurd (hg t ht2) (not_le.mpr ht1)

theorem stable_neg_cube : stab (fun x => -x ^ 3) = univ := by
  ext z
  simp only [mem_univ, iff_true]
  refine ⟨fun t => z * (√(1 + 2 * z ^ 2 * t))⁻¹, by simp, ?_, ?_⟩
  · intro t ht
    have hw : 0 < 1 + 2 * z ^ 2 * t := by positivity
    have hs : 0 < √(1 + 2 * z ^ 2 * t) := Real.sqrt_pos.mpr hw
    have h1 : HasDerivAt (fun t => 1 + 2 * z ^ 2 * t) (2 * z ^ 2) t := by
      simpa using ((hasDerivAt_id t).const_mul (2 * z ^ 2)).const_add 1
    have h2 := (h1.sqrt hw.ne').inv hs.ne'
    have h3 := h2.const_mul z
    refine h3.congr_deriv ?_
    show z * (-(2 * z ^ 2 / (2 * √(1 + 2 * z ^ 2 * t))) / √(1 + 2 * z ^ 2 * t) ^ 2) =
      -(z * (√(1 + 2 * z ^ 2 * t))⁻¹) ^ 3
    have hsq : √(1 + 2 * z ^ 2 * t) ^ 2 = 1 + 2 * z ^ 2 * t := Real.sq_sqrt hw.le
    field_simp
  · rcases eq_or_ne z 0 with rfl | hz
    · simp
    · have hz2 : 0 < 2 * z ^ 2 := by positivity
      have hlin : Tendsto (fun t : ℝ => 1 + 2 * z ^ 2 * t) atTop atTop :=
        tendsto_atTop_add_const_left _ 1 (tendsto_id.const_mul_atTop hz2)
      have hsq := Real.tendsto_sqrt_atTop.comp hlin
      have hinv := tendsto_inv_atTop_zero.comp hsq
      simpa using hinv.const_mul z

theorem stable_cube : stab (fun x => x ^ 3) = {0} := by
  ext z
  simp only [mem_singleton_iff]
  constructor
  · rintro ⟨u, hu0, hu, hT⟩
    by_contra hz
    have hd : ∀ t, 0 ≤ t → HasDerivAt (fun t => u t ^ 2) (2 * u t ^ 4) t := by
      intro t ht
      have := (hu t ht).pow 2
      refine this.congr_deriv ?_
      show (2 : ℕ) * u t ^ (2 - 1) * u t ^ 3 = 2 * u t ^ 4
      push_cast
      ring
    have hm := mono_traj hd (fun t _ => by positivity)
    have hge : ∀ t, 0 ≤ t → z ^ 2 ≤ u t ^ 2 := by
      intro t ht
      have := hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
      simpa [hu0] using this
    have hT2 : Tendsto (fun t => u t ^ 2) atTop (𝓝 0) := by simpa using hT.pow 2
    exact not_tendsto (by positivity) hge hT2
  · rintro rfl
    refine ⟨fun _ => 0, rfl, fun t _ => ?_, tendsto_const_nhds⟩
    simpa using hasDerivAt_const t (0 : ℝ)

theorem stable_sq : stab (fun x => x ^ 2) = Iic 0 := by
  ext z
  simp only [mem_Iic]
  constructor
  · rintro ⟨u, hu0, hu, hT⟩
    by_contra hz
    push Not at hz
    have hm := mono_traj hu (fun t _ => sq_nonneg _)
    have hge : ∀ t, 0 ≤ t → z ≤ u t := by
      intro t ht
      have := hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
      simpa [hu0] using this
    exact not_tendsto hz hge hT
  · intro hz
    refine ⟨fun t => z * (1 - z * t)⁻¹, by simp, ?_, ?_⟩
    · intro t ht
      have hw : 0 < 1 - z * t := by nlinarith
      have h1 : HasDerivAt (fun t => 1 - z * t) (-z) t := by
        simpa using ((hasDerivAt_id t).const_mul z).const_sub 1
      have h3 := (h1.inv hw.ne').const_mul z
      refine h3.congr_deriv ?_
      show z * (- -z / (1 - z * t) ^ 2) = (z * (1 - z * t)⁻¹) ^ 2
      field_simp
    · rcases eq_or_lt_of_le hz with h | h
      · subst h; simp
      · have hlin : Tendsto (fun t : ℝ => 1 - z * t) atTop atTop := by
          have : Tendsto (fun t : ℝ => (-z) * t) atTop atTop :=
            tendsto_id.const_mul_atTop (by linarith)
          exact (tendsto_atTop_add_const_left _ 1 this).congr fun t => by ring
        simpa using (tendsto_inv_atTop_zero.comp hlin).const_mul z


section lyapunov
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem lyap {f : E → ℝ} (hf : Differentiable ℝ f) {u : ℝ → E} {t : ℝ}
    (hu : HasDerivAt u (∇ f (u t)) t) : HasDerivAt (fun s => f (u s)) (‖∇ f (u t)‖ ^ 2) t := by
  have h1 := (hf (u t)).hasGradientAt.hasFDerivAt.comp_hasDerivAt t hu
  refine h1.congr_deriv ?_
  rw [InnerProductSpace.toDual_apply_apply, real_inner_self_eq_norm_sq]

theorem stable_sub {f : E → ℝ} (hf : Differentiable ℝ f) {p z : E} (hz : z ∈ stableSet f p) :
    z = p ∨ f z < f p := by
  obtain ⟨u, hu0, hu, hT⟩ := hz
  have hd := fun t (ht : 0 ≤ t) => lyap hf (hu t ht)
  have hm := mono_traj hd (fun t _ => sq_nonneg _)
  have hlim : Tendsto (fun t => f (u t)) atTop (𝓝 (f p)) := (hf p).continuousAt.tendsto.comp hT
  have hle : ∀ t, 0 ≤ t → f (u t) ≤ f p := by
    intro t ht
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop t] with s hs
    exact hm (mem_Ici.2 ht) (mem_Ici.2 (ht.trans hs)) hs
  rcases (hle 0 le_rfl).eq_or_lt with h | h
  · left
    have hconst : ∀ t, 0 ≤ t → f (u t) = f p := fun t ht =>
      le_antisymm (hle t ht) (h ▸ hm (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht)
    have hg : ∀ t, 0 ≤ t → ∇ f (u t) = 0 := by
      intro t ht
      have h1 := (hd t ht).hasDerivWithinAt (s := Ici t)
      have h2 : HasDerivWithinAt (fun s => f (u s)) 0 (Ici t) t :=
        (hasDerivWithinAt_const t (Ici t) (f p)).congr
          (fun s hs => hconst s (ht.trans hs)) (hconst t ht)
      have h3 := (uniqueDiffWithinAt_Ici t).eq_deriv _ h1 h2
      simpa using h3
    have hcu : ∀ t, 0 ≤ t → u t = u 0 := by
      intro t ht
      refine constant_of_has_deriv_right_zero (a := 0) (b := t) ?_ ?_ t ⟨ht, le_rfl⟩
      · intro s hs
        exact (hu s hs.1).continuousAt.continuousWithinAt
      · intro s hs
        have := (hu s hs.1).hasDerivWithinAt (s := Ici s)
        rwa [hg s hs.1] at this
    have hT' : Tendsto u atTop (𝓝 z) := by
      refine (tendsto_const_nhds (x := z)).congr' ?_
      filter_upwards [eventually_ge_atTop 0] with t ht
      rw [hcu t ht, hu0]
    exact tendsto_nhds_unique hT' hT
  · right
    rwa [hu0] at h

end lyapunov

/-- Separation of variables: a field that is negative on `(0, r)` and `O(x)` carries `x₀ ∈ (0, r)` to `0`. -/
theorem flow {V : ℝ → ℝ} {r L x₀ : ℝ} (hc : ContinuousOn V (Ioo 0 r)) (hneg : ∀ x ∈ Ioo 0 r, V x < 0)
    (hL : ∀ x ∈ Ioo 0 r, -V x ≤ L * x) (hx : x₀ ∈ Ioo 0 r) :
    ∃ u : ℝ → ℝ, u 0 = x₀ ∧ (∀ t, 0 ≤ t → HasDerivAt u (V (u t)) t) ∧ Tendsto u atTop (𝓝 0) := by
  obtain ⟨r', hr1, hr2⟩ := exists_between hx.2
  have hr0 : 0 < r' := hx.1.trans hr1
  set y₁ := -Real.log r' with hy1
  set y₀ := -Real.log x₀ with hy0
  have hy : y₁ ≤ y₀ := by
    have := Real.log_le_log hx.1 hr1.le
    linarith
  set E : ℝ → ℝ := fun y => Real.exp (-max y y₁) with hE
  have hEm : ∀ y, E y ∈ Ioo 0 r := by
    intro y
    refine ⟨Real.exp_pos _, lt_of_le_of_lt ?_ hr2⟩
    have : -max y y₁ ≤ Real.log r' := by
      have := le_max_right y y₁
      linarith
    calc Real.exp (-max y y₁) ≤ Real.exp (Real.log r') := Real.exp_le_exp.2 this
      _ = r' := Real.exp_log hr0
  have hEc : Continuous E := by fun_prop
  set G : ℝ → ℝ := fun y => -V (E y) / E y with hG
  have hGc : Continuous G := (hc.comp_continuous hEc hEm).neg.div hEc fun y => (hEm y).1.ne'
  have hGpos : ∀ y, 0 < G y := fun y => div_pos (neg_pos.2 (hneg _ (hEm y))) (hEm y).1
  have hGL : ∀ y, G y ≤ L := fun y => (div_le_iff₀ (hEm y).1).2 (hL _ (hEm y))
  have hLpos : 0 < L := (hGpos 0).trans_le (hGL 0)
  have hGi : Continuous fun y => (G y)⁻¹ := hGc.inv₀ fun y => (hGpos y).ne'
  set T : ℝ → ℝ := fun y => ∫ s in y₀..y, (G s)⁻¹ with hT
  have hTd : ∀ y, HasDerivAt T (G y)⁻¹ y := fun y =>
    intervalIntegral.integral_hasDerivAt_right (hGi.intervalIntegrable _ _)
      (hGi.stronglyMeasurableAtFilter _ _) hGi.continuousAt
  have hTm : StrictMono T := strictMono_of_deriv_pos fun y => by
    rw [(hTd y).deriv]; exact inv_pos.2 (hGpos y)
  have hTc : Continuous T := continuous_iff_continuousAt.2 fun y => (hTd y).continuousAt
  have hT0 : T y₀ = 0 := by simp [hT]
  have hDd : ∀ y, HasDerivAt (fun y => T y - L⁻¹ * y) ((G y)⁻¹ - L⁻¹) y := fun y =>
    ((hTd y).sub ((hasDerivAt_id y).const_mul L⁻¹)).congr_deriv (by rw [mul_one])
  have hDm : Monotone fun y => T y - L⁻¹ * y :=
    monotone_of_deriv_nonneg (fun y => (hDd y).differentiableAt) fun y => by
      rw [(hDd y).deriv]
      exact sub_nonneg.2 (inv_anti₀ (hGpos y) (hGL y))
  have hLi : 0 < L⁻¹ := inv_pos.2 hLpos
  have htop : Tendsto T atTop atTop := by
    have h1 : Tendsto (fun y : ℝ => -(L⁻¹ * y₀) + L⁻¹ * y) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop hLi)
    refine tendsto_atTop_mono' _ ?_ h1
    filter_upwards [eventually_ge_atTop y₀] with y hyy
    have := hDm hyy
    simp only [hT0] at this
    linarith
  have hbot : Tendsto T atBot atBot := by
    have h1 : Tendsto (fun y : ℝ => -(L⁻¹ * y₀) + L⁻¹ * y) atBot atBot :=
      tendsto_atBot_add_const_left _ _ (tendsto_id.const_mul_atBot hLi)
    refine tendsto_atBot_mono' _ ?_ h1
    filter_upwards [eventually_le_atBot y₀] with y hyy
    have := hDm hyy
    simp only [hT0] at this
    linarith
  set e := hTm.orderIsoOfSurjective T (hTc.surjective htop hbot) with he
  have heT : ∀ t, T (e.symm t) = t := fun t => e.apply_symm_apply t
  have hYd : ∀ t, HasDerivAt e.symm (G (e.symm t)) t := fun t => by
    have := HasDerivAt.of_local_left_inverse (g := e.symm) (a := t) e.symm.continuous.continuousAt
      (hTd (e.symm t)) (inv_pos.2 (hGpos _)).ne' (Eventually.of_forall heT)
    simpa using this
  have hY0 : e.symm 0 = y₀ := by
    rw [OrderIso.symm_apply_eq]; exact hT0.symm
  refine ⟨fun t => Real.exp (-e.symm t), ?_, ?_, ?_⟩
  · show Real.exp (-e.symm 0) = x₀
    rw [hY0, hy0, neg_neg, Real.exp_log hx.1]
  · intro t ht
    have h1 : y₁ ≤ e.symm t := by
      have := e.symm.monotone ht
      rw [hY0] at this
      exact hy.trans this
    have h2 : E (e.symm t) = Real.exp (-e.symm t) := by simp only [hE, max_eq_left h1]
    refine (hYd t).neg.exp.congr_deriv ?_
    show Real.exp (-e.symm t) * -(-V (E (e.symm t)) / E (e.symm t)) = V (Real.exp (-e.symm t))
    rw [h2]
    have := (Real.exp_pos (-e.symm t)).ne'
    field_simp
  · exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp e.symm.tendsto_atTop)

theorem right {f : ℝ → ℝ} (hf : ∀ x, AnalyticAt ℝ f x) {p : ℝ} (hp : deriv f p = 0) :
    ∃ r > 0, (∀ x ∈ Ioo p (p + r), x ∈ stableSet f p ∧ f x < f p) ∨
      (∀ x ∈ Ioo p (p + r), x ∉ stableSet f p ∧ ¬ f x < f p) := by
  have hdf : Differentiable ℝ f := fun x => (hf x).differentiableAt
  have ha : ∀ x, AnalyticAt ℝ (deriv f) x := fun x => (hf x).deriv
  have hcont : Continuous (deriv f) := continuous_iff_continuousAt.2 fun x => (ha x).continuousAt
  have hsign : ∃ r > 0, (∀ x ∈ Ioo p (p + r), deriv f x < 0) ∨ (∀ x ∈ Ioo p (p + r), 0 ≤ deriv f x) := by
    rcases (ha p).eventually_eq_zero_or_eventually_ne_zero with h | h
    · obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.1 h
      refine ⟨r, hr, Or.inr fun x hx => (hb ?_).ge⟩
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2]
    · rw [eventually_nhdsWithin_iff] at h
      obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.1 h
      have hne : ∀ x ∈ Ioo p (p + r), deriv f x ≠ 0 := fun x hx => by
        refine hb ?_ hx.1.ne'
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2]
      refine ⟨r, hr, ?_⟩
      by_contra hcon
      push Not at hcon
      obtain ⟨⟨x, hx, hx0⟩, y, hy, hy0⟩ := hcon
      obtain ⟨z, hz, hz0⟩ := isPreconnected_Ioo.intermediate_value hy hx hcont.continuousOn ⟨hy0.le, hx0⟩
      exact hne z hz hz0
  obtain ⟨r, hr, hs⟩ := hsign
  rcases hs with hs | hs
  · obtain ⟨L, hL⟩ := (ha p).differentiableAt.isBigO_sub.bound
    obtain ⟨r2, hr2, hb⟩ := Metric.eventually_nhds_iff.1 hL
    refine ⟨min r r2, lt_min hr hr2, Or.inl fun x hx => ?_⟩
    have hx1 : x < p + r := hx.2.trans_le (by linarith [min_le_left r r2])
    constructor
    · obtain ⟨u, hu0, hu, hT⟩ := flow (V := fun s => deriv f (p + s)) (r := min r r2) (L := L)
        (x₀ := x - p) (hcont.comp (continuous_const.add continuous_id)).continuousOn
        (fun s hs' => hs _ ⟨by linarith [hs'.1], by linarith [hs'.2, min_le_left r r2]⟩)
        (fun s hs' => by
          have h1 := hb (y := p + s) (by
            rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs'.1, hs'.2, min_le_right r r2])
          rw [hp, sub_zero, add_sub_cancel_left, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos hs'.1] at h1
          exact (neg_le_abs _).trans h1)
        ⟨by linarith [hx.1], by linarith [hx.2]⟩
      refine ⟨fun t => p + u t, by simp [hu0], fun t ht => ?_, by simpa using hT.const_add p⟩
      rw [gradient_eq_deriv']
      exact (hu t ht).const_add p
    · have : StrictAntiOn f (Ico p (p + r)) := by
        refine strictAntiOn_of_deriv_neg (convex_Ico _ _) hdf.continuous.continuousOn ?_
        rw [interior_Ico]; exact hs
      exact this ⟨le_rfl, by linarith⟩ ⟨hx.1.le, hx1⟩ hx.1
  · refine ⟨r, hr, Or.inr fun x hx => ?_⟩
    have hm : MonotoneOn f (Ico p (p + r)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ico _ _) hdf.continuous.continuousOn
        hdf.differentiableOn ?_
      rw [interior_Ico]; exact hs
    have h1 : ¬ f x < f p := not_lt.2 (hm ⟨le_rfl, by linarith⟩ ⟨hx.1.le, hx.2⟩ hx.1.le)
    exact ⟨fun h => (stable_sub hdf h).elim (fun h => hx.1.ne' h) h1, h1⟩

theorem reflect {f : ℝ → ℝ} {p x : ℝ} (h : x ∈ stableSet f p) :
    -x ∈ stableSet (fun y => f (-y)) (-p) := by
  obtain ⟨u, hu0, hu, hT⟩ := h
  refine ⟨fun t => -u t, by simp [hu0], fun t ht => ?_, hT.neg⟩
  rw [gradient_eq_deriv', deriv_comp_neg, neg_neg, ← gradient_eq_deriv']
  exact (hu t ht).neg

theorem left {f : ℝ → ℝ} (hf : ∀ x, AnalyticAt ℝ f x) {p : ℝ} (hp : deriv f p = 0) :
    ∃ r > 0, (∀ x ∈ Ioo (p - r) p, x ∈ stableSet f p ∧ f x < f p) ∨
      (∀ x ∈ Ioo (p - r) p, x ∉ stableSet f p ∧ ¬ f x < f p) := by
  obtain ⟨r, hr, h⟩ := right (f := fun y => f (-y)) (p := -p)
    (fun x => (hf (-x)).fun_comp analyticAt_id.neg) (by rw [deriv_comp_neg, neg_neg, hp, neg_zero])
  have hmem : ∀ x ∈ Ioo (p - r) p, -x ∈ Ioo (-p) (-p + r) := fun x hx =>
    ⟨by linarith [hx.2], by linarith [hx.1]⟩
  refine ⟨r, hr, h.imp (fun h x hx => ?_) (fun h x hx => ?_)⟩
  · have := h _ (hmem x hx)
    simp only [neg_neg] at this
    exact ⟨by simpa using reflect this.1, this.2⟩
  · have := h _ (hmem x hx)
    simp only [neg_neg] at this
    exact ⟨fun h' => this.1 (reflect h'), this.2⟩

open Classical in
theorem germ {f : ℝ → ℝ} (hf : ∀ x, AnalyticAt ℝ f x) {p : ℝ} (hp : deriv f p = 0) :
    ∃ r > 0,
      stableSet f p ∩ Ioo (p - r) (p + r) = ({p} ∪ {x | f x < f p}) ∩ Ioo (p - r) (p + r) ∧
      (stableSet f p ∩ Ioo (p - r) (p + r) = {p} ∨
        stableSet f p ∩ Ioo (p - r) (p + r) = Ico p (p + r) ∨
        stableSet f p ∩ Ioo (p - r) (p + r) = Ioc (p - r) p ∨
        stableSet f p ∩ Ioo (p - r) (p + r) = Ioo (p - r) (p + r)) ∧
      dimH (stableSet f p ∩ Ioo (p - r) (p + r)) = if IsLocalMin f p then 0 else 1 := by
  obtain ⟨r1, hr1, h1⟩ := right hf hp
  obtain ⟨r2, hr2, h2⟩ := left hf hp
  have hpp : p ∈ stableSet f p := by
    refine ⟨fun _ => p, rfl, fun t _ => ?_, tendsto_const_nhds⟩
    rw [gradient_eq_deriv', hp]
    exact hasDerivAt_const t p
  set r := min r1 r2 with hr
  have hr0 : 0 < r := lt_min hr1 hr2
  have hrl : r ≤ r1 := min_le_left _ _
  have hrr : r ≤ r2 := min_le_right _ _
  have hdim : ∀ {A : Set ℝ} {a b : ℝ}, a < b → Ioo a b ⊆ A → dimH A = 1 := by
    intro A a b hab hA
    have h := Real.dimH_of_nonempty_interior (s := A)
      ((nonempty_Ioo.2 hab).mono (interior_maximal hA isOpen_Ioo))
    simpa using h
  have hnR : (∀ x ∈ Ioo p (p + r1), x ∈ stableSet f p ∧ f x < f p) → ¬ IsLocalMin f p := by
    intro h hmin
    have h3 : ∀ᶠ x in 𝓝[>] p, f p ≤ f x := hmin.filter_mono nhdsWithin_le_nhds
    obtain ⟨x, hx1, hx2⟩ := (h3.and (Ioo_mem_nhdsGT (show p < p + r1 by linarith))).exists
    exact absurd (h x hx2).2 (not_lt.2 hx1)
  have hnL : (∀ x ∈ Ioo (p - r2) p, x ∈ stableSet f p ∧ f x < f p) → ¬ IsLocalMin f p := by
    intro h hmin
    have h3 : ∀ᶠ x in 𝓝[<] p, f p ≤ f x := hmin.filter_mono nhdsWithin_le_nhds
    obtain ⟨x, hx1, hx2⟩ := (h3.and (Ioo_mem_nhdsLT (show p - r2 < p by linarith))).exists
    exact absurd (h x hx2).2 (not_lt.2 hx1)
  have hR : ∀ x, p < x → x < p + r → x ∈ Ioo p (p + r1) := fun x h h' => ⟨h, by linarith⟩
  have hL : ∀ x, x < p → p - r < x → x ∈ Ioo (p - r2) p := fun x h h' => ⟨by linarith, h⟩
  refine ⟨r, hr0, ?_, ?_⟩
  · ext x
    simp only [mem_inter_iff, mem_union, mem_singleton_iff, mem_ofPred_eq]
    refine and_congr_left fun hx => ?_
    rcases lt_trichotomy x p with h | h | h
    · rcases h2 with h2 | h2 <;> have := h2 x (hL x h hx.1) <;> simp [this.1, this.2, h.ne]
    · simp [h, hpp]
    · rcases h1 with h1 | h1 <;> have := h1 x (hR x h hx.2) <;> simp [this.1, this.2, h.ne']
  · rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · have hs : stableSet f p ∩ Ioo (p - r) (p + r) = Ioo (p - r) (p + r) := by
        refine inter_eq_right.2 fun x hx => ?_
        rcases lt_trichotomy x p with h | h | h
        · exact (h2 x (hL x h hx.1)).1
        · exact h ▸ hpp
        · exact (h1 x (hR x h hx.2)).1
      refine ⟨Or.inr (Or.inr (Or.inr hs)), ?_⟩
      rw [hs, if_neg (hnR h1)]
      exact hdim (by linarith) subset_rfl
    · have hs : stableSet f p ∩ Ioo (p - r) (p + r) = Ico p (p + r) := by
        ext x
        constructor
        · rintro ⟨hx, hx'⟩
          exact ⟨not_lt.1 fun h => (h2 x (hL x h hx'.1)).1 hx, hx'.2⟩
        · rintro ⟨hx, hx'⟩
          refine ⟨?_, by linarith, hx'⟩
          rcases hx.eq_or_lt with h | h
          · exact h ▸ hpp
          · exact (h1 x (hR x h hx')).1
      refine ⟨Or.inr (Or.inl hs), ?_⟩
      rw [hs, if_neg (hnR h1)]
      exact hdim (by linarith) Ioo_subset_Ico_self
    · have hs : stableSet f p ∩ Ioo (p - r) (p + r) = Ioc (p - r) p := by
        ext x
        constructor
        · rintro ⟨hx, hx'⟩
          exact ⟨hx'.1, not_lt.1 fun h => (h1 x (hR x h hx'.2)).1 hx⟩
        · rintro ⟨hx, hx'⟩
          refine ⟨?_, hx, by linarith⟩
          rcases hx'.eq_or_lt with h | h
          · exact h ▸ hpp
          · exact (h2 x (hL x h hx)).1
      refine ⟨Or.inr (Or.inr (Or.inl hs)), ?_⟩
      rw [hs, if_neg (hnL h2)]
      exact hdim (by linarith) Ioo_subset_Ioc_self
    · have hs : stableSet f p ∩ Ioo (p - r) (p + r) = {p} := by
        ext x
        constructor
        · rintro ⟨hx, hx'⟩
          rcases lt_trichotomy x p with h | h | h
          · exact absurd hx (h2 x (hL x h hx'.1)).1
          · exact h
          · exact absurd hx (h1 x (hR x h hx'.2)).1
        · rintro rfl
          exact ⟨hpp, by linarith, by linarith⟩
      refine ⟨Or.inl hs, ?_⟩
      have hmin : IsLocalMin f p := by
        filter_upwards [Ioo_mem_nhds (show p - r < p by linarith) (show p < p + r by linarith)] with x hx
        rcases lt_trichotomy x p with h | h | h
        · exact not_lt.1 (h2 x (hL x h hx.1)).2
        · rw [h]
        · exact not_lt.1 (h1 x (hR x h hx.2)).2
      rw [hs, if_pos hmin, dimH_singleton]

theorem d1 (x : ℝ) : HasDerivAt (fun x : ℝ => -x ^ 4 / 4) (-x ^ 3) x :=
  ((hasDerivAt_pow 4 x).neg.div_const 4).congr_deriv (by push_cast; ring)

theorem d2 (x : ℝ) : HasDerivAt (fun x : ℝ => x ^ 4 / 4) (x ^ 3) x :=
  ((hasDerivAt_pow 4 x).div_const 4).congr_deriv (by push_cast; ring)

theorem d3 (x : ℝ) : HasDerivAt (fun x : ℝ => x ^ 3 / 3) (x ^ 2) x :=
  ((hasDerivAt_pow 3 x).div_const 3).congr_deriv (by push_cast; ring)

end MO429053Proof

theorem OMA.solution : type_of% @OMA.S_mo_429053_c2.main := by
  refine ⟨fun m f hf p z hz => MO429053Proof.stable_sub hf hz, fun f hf p hp => MO429053Proof.germ hf hp,
    ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [funext fun x => (MO429053Proof.d1 x).deriv]
    exact ((hasDerivAt_pow 3 (0 : ℝ)).neg.congr_deriv (by simp)).deriv
  · rw [MO429053Proof.stable_eq MO429053Proof.d1, MO429053Proof.stable_neg_cube]
  · rw [funext fun x => (MO429053Proof.d2 x).deriv]
    exact ((hasDerivAt_pow 3 (0 : ℝ)).congr_deriv (by simp)).deriv
  · rw [MO429053Proof.stable_eq MO429053Proof.d2, MO429053Proof.stable_cube]
  · rw [funext fun x => (MO429053Proof.d3 x).deriv]
    exact ((hasDerivAt_pow 2 (0 : ℝ)).congr_deriv (by simp)).deriv
  · rw [MO429053Proof.stable_eq MO429053Proof.d3, MO429053Proof.stable_sq]
