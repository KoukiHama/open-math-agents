import OMAStatements.S_mo_413328_c2

open Filter Set Function Manifold Bundle
open scoped Topology ContDiff

namespace OMA.S_mo_413328_c2

noncomputable section

/-- 在全局坐标中记录向量场、轨道及时间一映射。 -/
private structure LineFlow (v : ℝ → ℝ) (F : ℝ → ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 1 v
  compact : HasCompactSupport v
  start : ∀ x, F 0 x = x
  ode : ∀ x t, HasDerivAt (fun s => F s x) (v (F t x)) t

variable {v w : ℝ → ℝ} {F G : ℝ → ℝ → ℝ}

private lemma LineFlow.unique (h : LineFlow v F) {f g : ℝ → ℝ} {a : ℝ}
    (hf : ∀ t, HasDerivAt f (v (f t)) t) (hg : ∀ t, HasDerivAt g (v (g t)) t)
    (ha : f a = g a) : f = g := by
  obtain ⟨K, hK⟩ := h.smooth.lipschitzWith_of_hasCompactSupport h.compact one_ne_zero
  exact ODE_solution_unique_univ (v := fun _ => v) (s := fun _ => univ) (K := K)
    (fun _ => hK.lipschitzOnWith) (fun t => ⟨hf t, mem_univ _⟩)
    (fun t => ⟨hg t, mem_univ _⟩) ha

private lemma LineFlow.stationary (h : LineFlow v F) {x t : ℝ} (hz : v (F t x) = 0) :
    ∀ s, F s x = F t x := by
  have he := h.unique (g := fun _ => F t x) (a := t) (h.ode x)
    (fun s => by rw [hz]; exact hasDerivAt_const s _) rfl
  exact fun s => congrFun he s

private lemma LineFlow.moving (h : LineFlow v F) {x : ℝ} (hx : v x ≠ 0) (t : ℝ) :
    v (F t x) ≠ 0 := by
  intro hz
  have e := h.stationary hz 0
  rw [h.start] at e
  exact hx (e ▸ hz)

private lemma LineFlow.monotonicity (h : LineFlow v F) {x : ℝ} (hx : v x ≠ 0) :
    StrictMono (fun t => F t x) ∨ StrictAnti (fun t => F t x) := by
  have hc : Continuous (fun t => F t x) := continuous_iff_continuousAt.mpr
    fun t => (h.ode x t).continuousAt
  by_cases hp : ∀ t, 0 < v (F t x)
  · left
    exact strictMono_of_deriv_pos fun t => by rw [(h.ode x t).deriv]; exact hp t
  right
  push Not at hp
  obtain ⟨a, ha⟩ := hp
  apply strictAnti_of_deriv_neg
  intro t
  rw [(h.ode x t).deriv]
  by_contra! ht
  obtain ⟨b, hb⟩ := intermediate_value_univ a t (h.smooth.continuous.comp hc)
    (show 0 ∈ Icc (v (F a x)) (v (F t x)) from ⟨ha, ht⟩)
  exact h.moving hx b hb

private lemma LineFlow.limit (h : LineFlow v F) {x : ℝ} (hx : v x ≠ 0) :
    ∃ l, Tendsto (fun t => F t x) atTop (𝓝 l) := by
  have hs : range (fun t => F t x) ⊆ tsupport v := by
    rintro _ ⟨t, rfl⟩
    exact subset_closure (show F t x ∈ support v from h.moving hx t)
  rcases h.monotonicity hx with hm | hm
  · exact ⟨_, tendsto_atTop_ciSup hm.monotone (h.compact.isCompact.bddAbove.mono hs)⟩
  · exact ⟨_, tendsto_atTop_ciInf hm.antitone (h.compact.isCompact.bddBelow.mono hs)⟩

private lemma LineFlow.fixed (h : LineFlow v F) (x : ℝ) : F 1 x = x ↔ v x = 0 := by
  constructor
  · intro he
    by_contra hn
    have hh : Injective (fun t => F t x) :=
      (h.monotonicity hn).elim StrictMono.injective StrictAnti.injective
    exact one_ne_zero (hh (show F 1 x = F 0 x by rw [he, h.start]))
  · intro hz
    have hz' : v (F 0 x) = 0 := by rw [h.start, hz]
    exact (h.stationary hz' 1).trans (h.start x)

private lemma LineFlow.shift (h : LineFlow v F) (t x : ℝ) :
    F (t + 1) x = F 1 (F t x) := by
  have hd (u : ℝ) : HasDerivAt (fun s => F (t + s) x) (v (F (t + u) x)) u := by
    simpa only [Function.comp_def, mul_one] using
      (h.ode x (t + u)).comp u ((hasDerivAt_id' u).const_add t)
  exact congrFun (h.unique (a := 0) hd (h.ode (F t x)) (by rw [add_zero, h.start])) 1

private lemma LineFlow.diff (h : LineFlow v F) {x : ℝ} (hx : v x ≠ 0) :
    DifferentiableAt ℝ (F 1) x := by
  let f := fun t : ℝ => F t x
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun t => (h.ode x t).continuousAt
  have hs : HasStrictDerivAt f (v (f 0)) 0 :=
    hasStrictDerivAt_of_hasDerivAt_of_continuousAt (f' := fun t => v (f t))
      (Eventually.of_forall (h.ode x)) (h.smooth.continuous.comp hc).continuousAt
  have hn : v (f 0) ≠ 0 := h.moving hx 0
  let g := hs.localInverse f (v (f 0)) 0 hn
  have hg : DifferentiableAt ℝ g (f 0) := (hs.to_localInverse hn).hasDerivAt.differentiableAt
  have hr : ∀ᶠ y in 𝓝 (f 0), f (g y) = y := hs.eventually_right_inverse hn
  have hf : Differentiable ℝ f := fun s => (h.ode x s).differentiableAt
  have hd : DifferentiableAt ℝ (fun y => f (g y + 1)) (f 0) := by
    change DifferentiableAt ℝ (f ∘ (fun y => g y + 1)) (f 0)
    exact (hf _).comp (f 0) (hg.add_const 1)
  have he : F 1 =ᶠ[𝓝 (f 0)] (fun y => f (g y + 1)) := by
    filter_upwards [hr] with y hy
    change F 1 y = F (g y + 1) x
    rw [h.shift, show F (g y) x = y from hy]
  have hd' := hd.congr_of_eventuallyEq he
  rwa [show f 0 = x from h.start x] at hd'

private lemma LineFlow.transport (h : LineFlow v F) (x : ℝ) :
    v (F 1 x) = deriv (F 1) x * v x := by
  by_cases hx : v x = 0
  · rw [(h.fixed x).mpr hx, hx, mul_zero]
  have hc := (h.diff (h.moving hx 0)).hasDerivAt.comp 0 (h.ode x 0)
  have he : F 1 ∘ (fun t => F t x) = (fun t => F (t + 1) x) :=
    funext fun t => (h.shift t x).symm
  have hd := hc.deriv
  rw [he, deriv_comp_add_const (fun t => F t x) 1 0, zero_add, (h.ode x 1).deriv,
    h.start] at hd
  exact hd

/-- 周期解在任意相位加上整数后取值和导数都不变。
沿这些时刻取极限，得到常系数方程。 -/
private lemma limiting_equation {r a b : ℝ → ℝ} {A B : ℝ}
    (hp : Periodic r 1) (hd : ∀ t, HasDerivAt r (a t - b t * r t) t)
    (ha : Tendsto a atTop (𝓝 A)) (hb : Tendsto b atTop (𝓝 B)) (t : ℝ) :
    HasDerivAt r (A - B * r t) t := by
  have hp' : Periodic (deriv r) 1 := by
    intro s
    rw [← deriv_comp_add_const, show (fun u => r (u + 1)) = r from funext hp]
  have ht : Tendsto (fun n : ℕ => t + (n : ℝ)) atTop atTop := by
    apply tendsto_atTop.2
    intro c
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (c - t))] with n hn
    change c - t ≤ (n : ℝ) at hn
    linarith
  have hl : Tendsto (fun _ : ℕ => deriv r t) atTop (𝓝 (A - B * r t)) := by
    apply ((ha.comp ht).sub ((hb.comp ht).mul
      (tendsto_const_nhds (x := r t)))).congr
    intro n
    have h₁ : r (t + (n : ℝ)) = r t := by simpa using hp.nat_mul n t
    have h₂ : deriv r (t + (n : ℝ)) = deriv r t := by simpa using hp'.nat_mul n t
    change a (t + (n : ℝ)) - b (t + (n : ℝ)) * r t = deriv r t
    rw [← h₁, ← (hd _).deriv, h₂]
  rw [← tendsto_nhds_unique tendsto_const_nhds hl]
  exact (hd t).differentiableAt.hasDerivAt

private lemma constant_ratio {r : ℝ → ℝ} {A B : ℝ} (hp : Periodic r 1)
    (hd : ∀ t, HasDerivAt r (A - B * r t) t) : ∀ t, r t = r 0 := by
  have hc : Continuous r := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  obtain ⟨c, _, hz⟩ := exists_hasDerivAt_eq_zero (f' := fun t => A - B * r t)
    zero_lt_one hc.continuousOn (by simpa using (hp 0).symm) (fun t _ => hd t)
  let q := fun t => (r t - r c) * Real.exp (B * t)
  have hq (t : ℝ) : HasDerivAt q 0 t := by
    have he := ((hasDerivAt_id' t).const_mul B).exp
    have hm := ((hd t).sub_const (r c)).mul he
    rw [sub_eq_zero.mp hz] at hm
    convert! hm using 1
    ring
  have hrc (t : ℝ) : r t = r c := by
    have eq := is_const_of_deriv_eq_zero (f := q)
      (fun s => (hq s).differentiableAt) (fun s => (hq s).deriv) t c
    simpa [q, Real.exp_ne_zero, sub_eq_zero] using eq
  exact fun t => (hrc t).trans (hrc 0).symm

/-- 在非静止轨道上，两个生成元的比值为常数。 -/
private lemma proportional (h : LineFlow v F) (g : LineFlow w G) (he : F 1 = G 1)
    {x : ℝ} (hx : v x ≠ 0) : ∃ c : ℝ, ∀ t, w (F t x) = c * v (F t x) := by
  let r := fun t => w (F t x) / v (F t x)
  have hp : Periodic r 1 := by
    intro t
    have hw := g.transport (F t x)
    rw [← he] at hw
    have hn := h.moving hx (t + 1)
    rw [h.shift, h.transport] at hn
    have hn' := left_ne_zero_of_mul hn
    dsimp only [r]
    rw [h.shift, hw, h.transport, mul_div_mul_left _ _ hn']
  have hd (t : ℝ) : HasDerivAt r (deriv w (F t x) - deriv v (F t x) * r t) t := by
    have hw := (g.smooth.differentiable one_ne_zero (F t x)).hasDerivAt.comp t (h.ode x t)
    have hv := (h.smooth.differentiable one_ne_zero (F t x)).hasDerivAt.comp t (h.ode x t)
    have hn := h.moving hx t
    convert! hw.div hv hn using 1
    dsimp [r]
    field_simp
  obtain ⟨l, hl⟩ := h.limit hx
  have hr := constant_ratio hp (limiting_equation (a := fun t => deriv w (F t x))
    (b := fun t => deriv v (F t x)) hp hd
    (((g.smooth.continuous_deriv le_rfl).tendsto l).comp hl)
    (((h.smooth.continuous_deriv le_rfl).tendsto l).comp hl))
  exact ⟨r 0, fun t => (div_eq_iff (h.moving hx t)).mp (hr t)⟩

private lemma line_injective (h : LineFlow v F) (g : LineFlow w G)
    (he : F 1 = G 1) : v = w := by
  funext x
  by_cases hx : v x = 0
  · have hf := (h.fixed x).mpr hx
    rw [he] at hf
    exact hx.trans ((g.fixed x).mp hf).symm
  obtain ⟨c, hc⟩ := proportional h g he hx
  have hd (t : ℝ) : HasDerivAt (fun s => F (c * s) x) (w (F (c * t) x)) t := by
    rw [hc, mul_comm c (v _)]
    simpa [Function.comp_def] using
      (h.ode x (c * t)).comp t ((hasDerivAt_id' t).const_mul c)
  have heq := g.unique (a := 0) hd (g.ode x) (by simp only [mul_zero, h.start, g.start])
  have hc1 := congrFun heq 1
  change F (c * 1) x = G 1 x at hc1
  rw [mul_one, ← he] at hc1
  have hi : Injective (fun t => F t x) :=
    (h.monotonicity hx).elim StrictMono.injective StrictAnti.injective
  have h1 : c = 1 := hi hc1
  simpa only [h.start, h1, one_mul] using (hc 0).symm

lemma line_part :
    ∀ V W : ℝ → ℝ, ContDiff ℝ 1 V → ContDiff ℝ 1 W → HasCompactSupport V → HasCompactSupport W →
      ∀ phi psi : ℝ → ℝ → ℝ, IsFlow V phi → IsFlow W psi → phi 1 = psi 1 → V = W := by
  intro V W hV hW cV cW phi psi hp hq he
  exact line_injective (v := V) (w := W) (F := phi) (G := psi)
    ⟨hV, cV, fun x => (hp x).1, fun x => (hp x).2⟩
    ⟨hW, cW, fun x => (hq x).1, fun x => (hq x).2⟩ he

end
end OMA.S_mo_413328_c2

namespace OMA.S_mo_413328_c2
noncomputable section
private def bigB : ContDiffBump (0 : ℝ) :=
  ⟨16, 25, by norm_num, by norm_num⟩

private def rotRate (z : ℂ) : ℝ := 2 * Real.pi * bigB (‖z‖ ^ 2)

private def rotV (z : ℂ) : ℂ := (rotRate z : ℂ) * Complex.I * z

private def rotF (t : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (((t * rotRate z : ℝ) : ℂ) * Complex.I) * z

private lemma rotSmooth : ContDiff ℝ ∞ rotV := by
  have hr : ContDiff ℝ ∞ rotRate :=
    contDiff_const.mul (bigB.contDiff.comp (contDiff_norm_sq ℝ))
  exact ((Complex.ofRealCLM.contDiff.comp hr).mul contDiff_const).mul contDiff_id

private lemma rotCompact : HasCompactSupport rotV := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 5)
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
  have hb : bigB (‖x‖ ^ 2) = 0 := by
    apply bigB.zero_of_le_dist
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    change 25 ≤ ‖x‖ ^ 2
    nlinarith
  simp [rotV, rotRate, hb]

private lemma rotNorm (t : ℝ) (z : ℂ) : ‖rotF t z‖ = ‖z‖ := by
  rw [rotF, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma rotFlow : IsFlow rotV rotF := by
  intro z
  constructor
  · simp [rotF]
  intro t
  have hr : rotRate (rotF t z) = rotRate z := by unfold rotRate; rw [rotNorm]
  rw [rotV, hr]
  have h := ((((hasDerivAt_id' t).mul_const (rotRate z)).ofReal_comp.mul_const
    Complex.I).cexp.mul_const z)
  rw [one_mul] at h
  convert! h using 1
  unfold rotF
  ring

private lemma rotRateEq {z : ℂ} (hz : ‖z‖ ≤ 4) : rotRate z = 2 * Real.pi := by
  have hb : bigB (‖z‖ ^ 2) = 1 := by
    apply bigB.one_of_mem_closedBall
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    change ‖z‖ ^ 2 ≤ 16
    nlinarith [norm_nonneg z]
  rw [rotRate, hb, mul_one]

private lemma rotOne {z : ℂ} (hz : ‖z‖ ≤ 4) : rotF 1 z = z := by
  rw [rotF, rotRateEq hz, one_mul, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.exp_two_pi_mul_I, one_mul]

private lemma rotZero : rotV 0 = 0 := mul_zero _

private lemma rotTwo : rotV 2 ≠ 0 := by
  rw [rotV, rotRateEq (z := 2) (by norm_num)]
  exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr
    (mul_ne_zero two_ne_zero Real.pi_pos.ne')) Complex.I_ne_zero) two_ne_zero


/-- 绕 1 旋转，角度在半径 1 内恒定，半径 2 外为零。 -/
private def smallB : ContDiffBump (0 : ℝ) := ⟨1, 4, by norm_num, by norm_num⟩

private def twist (a : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (↑(a * smallB (‖z - 1‖ ^ 2)) * Complex.I) * (z - 1) + 1

private lemma twistSmooth (a : ℝ) : ContDiff ℝ ∞ (twist a) := by
  have hd : ContDiff ℝ ∞ (fun z : ℂ => z - 1) := contDiff_id.sub contDiff_const
  have ha : ContDiff ℝ ∞ (fun z : ℂ => a * smallB (‖z - 1‖ ^ 2)) :=
    contDiff_const.mul (smallB.contDiff.comp (hd.norm_sq ℝ))
  have hc : ContDiff ℝ ∞ (fun z : ℂ => (↑(a * smallB (‖z - 1‖ ^ 2)) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ha
  exact (((hc.mul contDiff_const).cexp).mul hd).add contDiff_const

private lemma twistNorm (a : ℝ) (z : ℂ) : ‖twist a z - 1‖ = ‖z - 1‖ := by
  rw [twist, add_sub_cancel_right, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma twistInv (a : ℝ) (z : ℂ) : twist (-a) (twist a z) = z := by
  rw [twist, twistNorm, twist, add_sub_cancel_right, neg_mul, Complex.ofReal_neg,
    neg_mul, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero,
    one_mul, sub_add_cancel]

private lemma twistOutside (a : ℝ) {z : ℂ} (hz : 2 ≤ ‖z - 1‖) : twist a z = z := by
  have h : smallB (‖z - 1‖ ^ 2) = 0 := by
    apply smallB.zero_of_le_dist
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    change 4 ≤ ‖z - 1‖ ^ 2
    nlinarith
  simp [twist, h]

private lemma twistOrigin : twist Real.pi 0 = 2 := by
  have h : smallB 1 = 1 := by
    apply smallB.one_of_mem_closedBall
    rw [Metric.mem_closedBall, dist_zero_right, norm_one]
    exact le_rfl
  simp [twist, h, Complex.exp_pi_mul_I]
  ring

private lemma normBound (z : ℂ) : ‖z‖ ≤ ‖z - 1‖ + 1 := by
  simpa using norm_add_le (z - 1) 1

/-- 共轭只改变时间一映射为恒等的区域，且保持这一区域。 -/
private lemma twistComm (a : ℝ) (z : ℂ) :
    twist a (rotF 1 z) = rotF 1 (twist a z) := by
  by_cases hz : ‖z‖ ≤ 4
  · have ht : ‖twist a z‖ ≤ 4 := by
      by_cases hr : 2 ≤ ‖z - 1‖
      · rwa [twistOutside a hr]
      have hb := normBound (twist a z)
      rw [twistNorm] at hb
      linarith
    rw [rotOne hz, rotOne ht]
  have hb := normBound (rotF 1 z)
  rw [rotNorm] at hb
  rw [twistOutside a (show 2 ≤ ‖rotF 1 z - 1‖ by linarith),
      twistOutside a (show 2 ≤ ‖z - 1‖ by linarith [normBound z])]

private lemma twistRight (a : ℝ) (z : ℂ) : twist a (twist (-a) z) = z := by
  simpa only [neg_neg] using twistInv (-a) z

private def pushed (z : ℂ) : ℂ :=
  fderiv ℝ (twist Real.pi) (twist (-Real.pi) z) (rotV (twist (-Real.pi) z))

private def shifted (t : ℝ) (z : ℂ) : ℂ :=
  twist Real.pi (rotF t (twist (-Real.pi) z))

private lemma pushedSmooth : ContDiff ℝ ∞ pushed := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ (twist Real.pi)) :=
    (twistSmooth Real.pi).fderiv_right (by simp)
  exact (hd.comp (twistSmooth (-Real.pi))).clm_apply (rotSmooth.comp (twistSmooth (-Real.pi)))

private lemma pushedCompact : HasCompactSupport pushed := by
  apply HasCompactSupport.intro (rotCompact.isCompact.image (twistSmooth Real.pi).continuous)
  intro z hz
  have hv : rotV (twist (-Real.pi) z) = 0 := by
    by_contra hn
    exact hz ⟨_, subset_closure (show twist (-Real.pi) z ∈ support rotV from hn), twistRight _ _⟩
  rw [pushed, hv, map_zero]

private lemma shiftedFlow : IsFlow pushed shifted := by
  intro z
  constructor
  · rw [shifted, (rotFlow _).1, twistRight]
  intro t
  have hd := ((twistSmooth Real.pi).differentiable (by simp)
    (rotF t (twist (-Real.pi) z))).hasFDerivAt
  unfold pushed shifted
  rw [twistInv]
  exact hd.comp_hasDerivAt t ((rotFlow _).2 t)

private lemma plane_part :
    ∃ V W : ℂ → ℂ, ContDiff ℝ ∞ V ∧ ContDiff ℝ ∞ W ∧ HasCompactSupport V ∧ HasCompactSupport W ∧
      ∃ phi psi : ℝ → ℂ → ℂ, IsFlow V phi ∧ IsFlow W psi ∧ phi 1 = psi 1 ∧ V ≠ W := by
  refine ⟨rotV, pushed, rotSmooth, pushedSmooth, rotCompact, pushedCompact,
    rotF, shifted, rotFlow, shiftedFlow, ?_, ?_⟩
  · funext z
    rw [shifted, twistComm, twistRight]
  · intro he
    have h := congrFun he (twist Real.pi 0)
    rw [pushed, twistInv, rotZero, map_zero, twistOrigin] at h
    exact rotTwo h

end
end OMA.S_mo_413328_c2

open OMA.S_mo_413328_c2

theorem OMA.solution : type_of% @OMA.S_mo_413328_c2.main :=
  ⟨line_part, plane_part⟩
