import OMAStatements.S_mo_212246

-- Problem: mo-212246
-- Credit: @apullin

/- A standard Gaussian gives a vector lift of scalar functions on the sign cube.
   The lift preserves the first correlations and contracts both the supremum norm
   and the sum of squares. Applying it to the clipped scalar sum proves the
   squared hinge comparison proposed by Iosif Pinelis in MathOverflow 212246.
   An integral of these hinge functions yields every exponent above two. -/

noncomputable section

open scoped RealInnerProductSpace
open MeasureTheory ProbabilityTheory

namespace MomentLift212246

def sgn (b : Bool) : ℝ := if b then 1 else -1

def gaussAbs : ℝ := ∫ z : ℝ, |z| ∂(gaussianReal 0 1)

theorem gaussAbs_pos : 0 < gaussAbs := by
  have := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
  refine (integral_pos_iff_support_of_nonneg (fun _ => abs_nonneg _)
    IsGaussian.integrable_id.abs).2 ?_
  simp [Function.support, ← Set.compl_ofPred, measure_compl]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem stdGaussian_abs_inner (v : E) :
    (∫ z : E, |⟪v, z⟫| ∂(stdGaussian E)) = ‖v‖ * gaussAbs := by
  have h : (stdGaussian E).map (innerSL ℝ v) = (gaussianReal 0 1).map (‖v‖ * ·) := by
    rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian, variance_dual_stdGaussian,
      innerSL_apply_norm, gaussianReal_map_const_mul]
    simp [Real.toNNReal_of_nonneg (sq_nonneg _)]
  have := integral_map (μ := stdGaussian E) (f := fun x : ℝ => |x|)
    (innerSL ℝ v).continuous.aemeasurable (by fun_prop)
  rw [h, integral_map (by fun_prop) (by fun_prop)] at this
  simpa [abs_mul, integral_const_mul, gaussAbs] using this.symm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The cell integrals of the Gaussian give a contraction on bounded scalar
    functions of the sign pattern, with the indicated first correlations. -/
theorem gaussian_sign_kernel (x : ι → E) :
    ∃ k : (ι → Bool) → E,
      (∀ (f : (ι → Bool) → ℝ) (C : ℝ), (∀ s, |f s| ≤ C) → ‖∑ s, f s • k s‖ ≤ C) ∧
      (∀ i, ⟪x i, ∑ s : ι → Bool, sgn (s i) • k s⟫ = ‖x i‖) := by
  classical
  let μ := stdGaussian E
  let polar (z : E) (i : ι) : Bool := decide (0 ≤ ⟪x i, z⟫)
  have hp : Measurable polar := measurable_pi_lambda _ fun i => measurable_to_bool <| by
    simp only [polar, Set.preimage, Set.mem_singleton_iff, decide_eq_true_eq]
    exact measurableSet_le measurable_const (by fun_prop)
  let cell (s : ι → Bool) := (polar ⁻¹' {s}).indicator id
  let k (s : ι → Bool) : E := gaussAbs⁻¹ • ∫ z, cell s z ∂μ
  have hId : Integrable id μ := IsGaussian.integrable_id
  have hI (f : (ι → Bool) → ℝ) (s : ι → Bool) : Integrable (fun z => f s • cell s z) μ :=
    (hId.indicator (hp (measurableSet_singleton s))).smul (f s)
  have hsum (f : (ι → Bool) → ℝ) : (fun z => ∑ s, f s • cell s z) = fun z => f (polar z) • z :=
    funext fun z => by simp [cell, Set.indicator_apply]
  have hInt (f : (ι → Bool) → ℝ) : Integrable (fun z => f (polar z) • z) μ :=
    hsum f ▸ integrable_finsetSum _ fun s _ => hI f s
  have hinner (f : (ι → Bool) → ℝ) (v : E) :
      ⟪v, ∑ s, f s • k s⟫ = gaussAbs⁻¹ * ∫ z, f (polar z) * ⟪v, z⟫ ∂μ := by
    simp_rw [k, smul_comm (f _) gaussAbs⁻¹, ← Finset.smul_sum, real_inner_smul_right,
      ← integral_smul]
    rw [← integral_finsetSum _ fun s _ => hI f s, hsum, ← integral_inner (hInt f)]
    simp_rw [real_inner_smul_right]
  refine ⟨k, fun f C hC => ?_, fun i => ?_⟩
  · set v := ∑ s, f s • k s with hv
    have h := mul_le_mul_of_nonneg_left (integral_mono ((hInt f).const_inner v)
      ((hId.const_inner v).abs.const_mul C) fun z => (le_abs_self _).trans (by
        rw [real_inner_smul_right, abs_mul]
        exact mul_le_mul_of_nonneg_right (hC _) (abs_nonneg _))) (inv_nonneg.2 gaussAbs_pos.le)
    simp only [real_inner_smul_right, id] at h
    rw [← hinner, ← hv, real_inner_self_eq_norm_sq, integral_const_mul] at h
    simp only [μ, stdGaussian_abs_inner] at h
    field_simp [gaussAbs_pos.ne'] at h
    nlinarith [norm_nonneg v, (abs_nonneg _).trans (hC fun _ => true)]
  · have h (z : E) : sgn (polar z i) * ⟪x i, z⟫ = |⟪x i, z⟫| := by
      unfold sgn polar
      split_ifs <;> simp_all [abs_of_nonneg, abs_of_neg]
    rw [hinner fun s => sgn (s i)]
    simp only [h, μ, stdGaussian_abs_inner]
    field_simp [gaussAbs_pos.ne']

abbrev Cube (ι : Type*) := ι → Bool

def walsh (e a : Cube ι) : ℝ := ∏ i, if a i then 1 else sgn (e i)

def twist (e s : Cube ι) : Cube ι := fun i => !(e i ^^ s i)

def singleMask (i : ι) : Cube ι := fun j => decide (j ≠ i)

def cubeCard (ι : Type*) [Fintype ι] [DecidableEq ι] : ℝ := Fintype.card (Cube ι)

theorem cubeCard_pos : 0 < cubeCard ι := Nat.cast_pos.2 Fintype.card_pos

theorem abs_walsh (e a : Cube ι) : |walsh e a| = 1 := by
  rw [walsh, Finset.abs_prod]
  exact Finset.prod_eq_one fun i _ => by unfold sgn; split_ifs <;> simp

theorem walsh_symm (e a : Cube ι) : walsh e a = walsh a e :=
  Finset.prod_congr rfl fun i _ => by cases e i <;> cases a i <;> rfl

theorem walsh_single (e : Cube ι) (i : ι) : walsh e (singleMask i) = sgn (e i) := by
  simp [walsh, singleMask, ite_not]

/-- Unnormalized orthogonality of the Walsh characters on the finite cube. -/
theorem walsh_orthogonal (a b : Cube ι) :
    (∑ e : Cube ι, walsh e a * walsh e b) = if a = b then cubeCard ι else 0 := by
  classical
  simp only [walsh, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : ι => Bool) (fun i z =>
    (if a i then 1 else sgn z) * (if b i then 1 else sgn z))]
  have h (i : ι) : (∑ z : Bool, (if a i then 1 else sgn z) * (if b i then 1 else sgn z)) =
        if a i = b i then (2 : ℝ) else 0 := by
    cases a i <;> cases b i <;> norm_num [sgn]
  simp_rw [h]
  split_ifs with hab
  · simp [hab, cubeCard, Cube]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hab
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

def coeff (f : Cube ι → ℝ) (a : Cube ι) : ℝ :=
  (cubeCard ι)⁻¹ * ∑ e, walsh e a * f e

theorem walsh_inv (f : Cube ι → ℝ) (e : Cube ι) :
    (∑ a, walsh e a * coeff f a) = f e := by
  have h (q : Cube ι) : (∑ a, walsh e a * walsh q a) = if e = q then cubeCard ι else 0 := by
    simpa only [walsh_symm e, walsh_symm q] using walsh_orthogonal e q
  simp only [coeff, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [mul_left_comm _ (cubeCard ι)⁻¹, ← mul_assoc (walsh e _), ← Finset.mul_sum,
    ← Finset.sum_mul, h]
  simp [cubeCard_pos.ne']

/-- Parseval for vector-valued functions expanded in the Walsh characters. -/
theorem ortho_norm_sq {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (χ : B → A → ℝ) (d : ℝ) (hχ : ∀ a b, (∑ e, χ e a * χ e b) = if a = b then d else 0)
    (v : A → E) : (∑ e, ‖∑ a, χ e a • v a‖ ^ 2) = d * ∑ a, ‖v a‖ ^ 2 := by
  simp_rw [← real_inner_self_eq_norm_sq, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset B)), ← mul_assoc,
    ← Finset.sum_mul, hχ, ite_mul, zero_mul]
  simp [Finset.mul_sum]

theorem walsh_sum_norm_sq (v : Cube ι → E) :
    (∑ e : Cube ι, ‖∑ a, walsh e a • v a‖ ^ 2) = cubeCard ι * ∑ a, ‖v a‖ ^ 2 :=
  ortho_norm_sq walsh _ walsh_orthogonal v

theorem signed_sum_norm_sq (x : ι → E) :
    (∑ e : Cube ι, ‖∑ i, sgn (e i) • x i‖ ^ 2) = cubeCard ι * ∑ i, ‖x i‖ ^ 2 := by
  refine ortho_norm_sq (fun (e : Cube ι) i => sgn (e i)) _ (fun i j => ?_) x
  have hinj : Function.Injective (singleMask : ι → Cube ι) := fun a b h => by
    simpa [singleMask] using congrFun h a
  simpa [walsh_single, hinj.eq_iff] using walsh_orthogonal (singleMask i) (singleMask j)

def lift (k : Cube ι → E) (f : Cube ι → ℝ) (e : Cube ι) : E :=
  ∑ s, f (twist e s) • k s

def multVec (k : Cube ι → E) (a : Cube ι) : E := ∑ s, walsh s a • k s

theorem lift_walsh (k : Cube ι → E) (f : Cube ι → ℝ) (e : Cube ι) :
    lift k f e = ∑ a, walsh e a • (coeff f a • multVec k a) := by
  have h (s a : Cube ι) : walsh (twist e s) a = walsh e a * walsh s a := by
    simp only [walsh, twist, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by cases e i <;> cases s i <;> cases a i <;> simp [sgn]
  simp_rw [lift, multVec, ← walsh_inv f (twist e _), Finset.sum_smul, Finset.smul_sum, h, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun s _ => by ring_nf

theorem lift_sq_le (k : Cube ι → E) (f : Cube ι → ℝ) (h : ∀ a, ‖multVec k a‖ ≤ 1) :
    (∑ e, ‖lift k f e‖ ^ 2) ≤ ∑ e, (f e) ^ 2 := by
  have hf := walsh_sum_norm_sq (coeff f)
  simp only [smul_eq_mul, walsh_inv, Real.norm_eq_abs, sq_abs] at hf
  simp_rw [lift_walsh, walsh_sum_norm_sq, hf]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_) cubeCard_pos.le
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (h a))

theorem lift_pairing (k : Cube ι → E) (x : ι → E) (f : Cube ι → ℝ)
    (h : ∀ i, ⟪x i, ∑ s : Cube ι, sgn (s i) • k s⟫ = ‖x i‖) :
    (∑ e : Cube ι, ⟪∑ i, sgn (e i) • x i, lift k f e⟫) =
      ∑ e : Cube ι, (∑ i, sgn (e i) * ‖x i‖) * f e := by
  simp_rw [lift_walsh, sum_inner, real_inner_smul_left, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset (Cube ι)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [← walsh_single (i := i), inner_sum, real_inner_smul_right, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, walsh_orthogonal, ite_mul, zero_mul]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, multVec, walsh_single, h, coeff,
    mul_inv_cancel_left₀ cubeCard_pos.ne', Finset.sum_mul, mul_right_comm]

def hinge (c r : ℝ) : ℝ := max 0 (r - c) ^ (2 : ℕ)

def clip (c t : ℝ) : ℝ := max (-c) (min c t)

theorem abs_clip_le {c : ℝ} (hc : 0 ≤ c) (t : ℝ) : |clip c t| ≤ c :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem scalar_clip_identity {c : ℝ} (hc : 0 ≤ c) (t : ℝ) :
    2 * t * clip c t - (clip c t)^2 = t^2 - hinge c |t| := by
  unfold clip hinge
  rcases abs_cases t with ⟨h, _⟩ | ⟨h, _⟩ <;> simp only [h, max_def, min_def] <;>
    split_ifs <;> nlinarith

theorem vector_clip_bound (x v : E) {c : ℝ} (hv : ‖v‖ ≤ c) :
    2 * ⟪x, v⟫ - ‖v‖ ^ 2 ≤ ‖x‖ ^ 2 - hinge c ‖x‖ := by
  have h := pow_le_pow_left₀ (le_max_left 0 (‖x‖ - c))
    (max_le (norm_nonneg (x - v)) (by linarith [norm_le_norm_sub_add x v])) 2
  rw [norm_sub_sq_real] at h
  unfold hinge
  linarith

theorem hinge_weight_integrable {p : ℝ} (hp : 2 < p) (a b r : ℝ) :
    IntervalIntegrable (fun c => hinge c r * c ^ (p - 3)) volume a b :=
  (intervalIntegral.intervalIntegrable_rpow' (by linarith)).continuousOn_mul
    (by unfold hinge; fun_prop)

/-- By scaling, the weighted integral of a squared hinge is a multiple of a power. -/
theorem integral_hinge_eq {p r B : ℝ} (hp : 2 < p) (hr : 0 ≤ r) (hB : r ≤ B) :
    (∫ c in 0..B, hinge c r * c ^ (p - 3)) = (∫ c in 0..1, hinge c 1 * c ^ (p - 3)) * r ^ p := by
  have htail : (∫ c in r..B, hinge c r * c ^ (p - 3)) = 0 :=
    intervalIntegral.integral_zero_ae (.of_forall fun c hc => by
      rw [Set.uIoc_of_le hB] at hc
      simp [hinge, max_eq_left (sub_nonpos.2 hc.1.le)])
  have h := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
    (fun c => hinge c r * c ^ (p - 3)) r
  simp only [mul_zero, mul_one, smul_eq_mul, ← intervalIntegral.integral_const_mul] at h
  rw [← intervalIntegral.integral_add_adjacent_intervals (hinge_weight_integrable hp 0 r r)
    (hinge_weight_integrable hp r B r), htail, add_zero, ← h, ← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_congr fun c hc => ?_
  rw [Set.uIcc_of_le zero_le_one] at hc
  have h₁ : hinge (r * c) r = r ^ 2 * hinge c 1 := by
    rw [hinge, hinge, ← mul_pow, mul_max_of_nonneg _ _ hr, mul_zero, mul_one_sub]
  have h₂ : r ^ p = r ^ (p - 3) * r ^ 3 := by
    rw [← Real.rpow_add_natCast' hr] <;> norm_num
    exact (zero_lt_two.trans hp).ne'
  simp only [h₁, h₂, Real.mul_rpow hr hc.1]
  ring

/-- The Gaussian lift of the clipped scalar test proves the squared hinge comparison. -/
theorem sum_hinge_le (x : ι → E) (c : ℝ) (hc : 0 ≤ c) :
    (∑ e : Cube ι, hinge c ‖∑ i, sgn (e i) • x i‖) ≤
      ∑ e : Cube ι, hinge c |∑ i, sgn (e i) * ‖x i‖| := by
  obtain ⟨k, hk, hcorr⟩ := gaussian_sign_kernel x
  let T (e : Cube ι) : ℝ := ∑ i, sgn (e i) * ‖x i‖
  let f (e : Cube ι) : ℝ := clip c (T e)
  have h1 := lift_sq_le k f fun a => hk (walsh · a) 1 fun s => (abs_walsh s a).le
  have h2 := Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) =>
    vector_clip_bound (∑ i, sgn (e i) • x i) (lift k f e)
      (hk (fun s => f (twist e s)) c fun _ => abs_clip_le hc _)
  have h3 : ∑ e, (2 * (T e * f e) - f e ^ 2) = ∑ e, (T e ^ 2 - hinge c |T e|) :=
    Finset.sum_congr rfl fun e _ => by rw [← mul_assoc]; exact scalar_clip_identity hc _
  have h4 : cubeCard ι * ∑ i, ‖x i‖ ^ 2 = ∑ e, T e ^ 2 := by
    simpa [sq_abs, T] using (signed_sum_norm_sq fun i => ‖x i‖).symm
  have h5 : ∑ e, ⟪∑ i, sgn (e i) • x i, lift k f e⟫ = ∑ e, T e * f e := lift_pairing k x f hcorr
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, h5, signed_sum_norm_sq x, h4] at h2 h3
  change _ ≤ ∑ e, hinge c |T e|
  linarith

theorem sum_moment_le (x : ι → E) {p : ℝ} (hp : 2 < p) :
    (∑ e : Cube ι, ‖∑ i, sgn (e i) • x i‖ ^ p) ≤
      ∑ e : Cube ι, |∑ i, sgn (e i) * ‖x i‖| ^ p := by
  let S (e : Cube ι) : ℝ := ‖∑ i, sgn (e i) • x i‖
  let T (e : Cube ι) : ℝ := |∑ i, sgn (e i) * ‖x i‖|
  let B : ℝ := ∑ e, (S e + T e)
  have hS (e : Cube ι) : 0 ≤ S e := norm_nonneg _
  have hT (e : Cube ι) : 0 ≤ T e := abs_nonneg _
  have ht (e : Cube ι) : S e + T e ≤ B :=
    Finset.single_le_sum (fun e _ => add_nonneg (hS e) (hT e)) (Finset.mem_univ e)
  have hI (g : Cube ι → ℝ) :
      IntervalIntegrable (fun c => (∑ e, hinge c (g e)) * c ^ (p - 3)) volume 0 B :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).continuousOn_mul
      (by unfold hinge; fun_prop)
  have hsum (g : Cube ι → ℝ) (hg₀ : ∀ e, 0 ≤ g e) (hg : ∀ e, g e ≤ B) :
      (∫ c in 0..B, (∑ e, hinge c (g e)) * c ^ (p - 3)) =
        (∫ c in 0..1, hinge c 1 * c ^ (p - 3)) * ∑ e, g e ^ p := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [intervalIntegral.integral_finsetSum fun e _ => hinge_weight_integrable hp _ _ _]
    exact Finset.sum_congr rfl fun e _ => integral_hinge_eq hp (hg₀ e) (hg e)
  have h := intervalIntegral.integral_mono_on
    (Finset.sum_nonneg fun e _ => add_nonneg (hS e) (hT e)) (hI S) (hI T) fun c hc =>
      mul_le_mul_of_nonneg_right (sum_hinge_le x c hc.1) (Real.rpow_nonneg hc.1 _)
  rw [hsum S hS fun e => by linarith [ht e, hT e], hsum T hT fun e => by linarith [ht e, hS e]] at h
  exact le_of_mul_le_mul_left h (intervalIntegral.intervalIntegral_pos_of_pos_on
    (hinge_weight_integrable hp _ _ _) (fun c hc =>
      mul_pos (pow_pos (lt_max_of_lt_right (sub_pos.2 hc.2)) _) (Real.rpow_pos_of_pos hc.1 _))
    one_pos)

end MomentLift212246

end

theorem OMA.solution : type_of% @OMA.S_mo_212246.main := by
  intro p n m x hp _
  exact MomentLift212246.sum_moment_le x hp
