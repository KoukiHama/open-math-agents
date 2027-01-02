import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_counterexample_R1

/-!
# Three edge equilibria in the Maxwell counterexample

On the negative x-axis the gradient has just one possibly nonzero component.
For every axial separation parameter between 0 and 1/100 this component changes
sign on the interval from -1/3 to -1/4. Throughout the interval the Hessian is
diagonal with entries of signs -, +, -. Two symmetries of the five charges
carry the resulting equilibrium to distinct points at the same radius.

The distance derivative uses the squared-norm calculation from the project's
proof for the two-charge case.
-/

namespace OMA.Edge
open Arxiv.«2607.27197» InnerProductSpace Filter
open scoped RealInnerProductSpace Gradient Topology

abbrev E := EuclideanSpace ℝ (Fin 3)

lemma inv_derivative (a x : E) (h : x ≠ a) :
    HasFDerivAt (fun y => (dist y a)⁻¹) (-(dist x a)⁻¹ ^ 3 • innerSL ℝ (x-a)) x := by
  have hs := ((hasFDerivAt_id x).sub_const a).norm_sq.sqrt
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)))
  simp only [id, ← dist_eq_norm, Real.sqrt_sq dist_nonneg] at hs
  convert! (hasDerivAt_inv (dist_ne_zero.mpr h)).comp_hasFDerivAt x hs using 1
  ext v
  simp
  field_simp

lemma potential_derivative {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (x : E) (hx : ∀ j, x ≠ a j) :
    fderiv ℝ (potential q a) x = ∑ j, q j • -(dist x (a j))⁻¹ ^ 3 • innerSL ℝ (x - a j) :=
  (HasFDerivAt.fun_sum fun j _ => (inv_derivative (a j) x (hx j)).const_mul (q j)).fderiv

lemma potential_hessian {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (x v w : E) (hx : ∀ j, x ≠ a j) :
    iteratedFDeriv ℝ 2 (potential q a) x ![v,w] = ∑ j, q j * (3 * (dist x (a j))⁻¹ ^ 5 *
      ⟪x - a j, v⟫ * ⟪x - a j, w⟫ - (dist x (a j))⁻¹ ^ 3 * ⟪v, w⟫) := by
  have h : fderiv ℝ (potential q a) =ᶠ[𝓝 x] _ :=
    (eventually_all.2 fun j => isOpen_compl_singleton.mem_nhds (hx j)).mono
      fun y => potential_derivative q a y
  rw [iteratedFDeriv_two_apply, h.fderiv_eq]
  refine (congr($((HasFDerivAt.fun_sum fun j _ => ((((inv_derivative (a j) x (hx j)).pow 3).neg.smul
    ((innerSL ℝ).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const (a j)))).const_smul
    (q j))).fderiv) v w)).trans ?_
  have hI (y z : E) : (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) y z = ⟪y, z⟫_ℝ := rfl
  simp [hI, inner_sub_left]
  exact Finset.sum_congr rfl fun j _ => by ring

noncomputable def weight (e : ℝ) := 3 / 4 * e ^ 3 - 5 / 32 * e ^ 5
noncomputable def baseDist (t : ℝ) := Real.sqrt ((t + 1/2)^2 + 3/4)
noncomputable def poleDist (e t : ℝ) := Real.sqrt (t^2 + e^2)
noncomputable def force (e t : ℝ) := (1-t) * (1-t)⁻¹ ^ 3 - (2*t+1) * (baseDist t)⁻¹ ^ 3 +
  2 * weight e * -t * (poleDist e t)⁻¹ ^ 3

lemma weight_bounds {e : ℝ} (he : e ∈ Set.Ioo 0 (1/100 : ℝ)) :
    0 < weight e ∧ weight e < 1/1000000 := by
  have h3 := pow_lt_pow_left₀ he.2 he.1.le three_ne_zero
  have h5 := pow_pos he.1 5
  have h := mul_pos (pow_pos he.1 3) (show 0 < 1 - e^2 by nlinarith [he.1, he.2])
  unfold weight
  constructor <;> linarith [pow_pos he.1 3]

lemma base_bounds {t : ℝ} (ht : t ∈ Set.Icc (-1/3 : ℝ) (-1/4)) :
    7/8 < baseDist t ∧ baseDist t < 91/100 :=
  ⟨(Real.lt_sqrt (by norm_num)).2 (by nlinarith [ht.1, ht.2]),
    (Real.sqrt_lt' (by norm_num)).2 (by nlinarith [ht.1, ht.2])⟩

lemma pole_lower {t e : ℝ} (ht : t ≤ -1/4) : 1/4 ≤ poleDist e t :=
  Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg e])

lemma force_root {e : ℝ} (he : e ∈ Set.Ioo 0 (1/100 : ℝ)) :
    ∃ t ∈ Set.Icc (-1/3 : ℝ) (-1/4), force e t = 0 := by
  have hw := weight_bounds he
  have hI : (-1/3 : ℝ) ≤ -1/4 := by norm_num
  have hL := base_bounds (Set.left_mem_Icc.mpr hI)
  have hR := base_bounds (Set.right_mem_Icc.mpr hI)
  have : 0 < baseDist (-1/3) := by linarith [hL.1]
  have : 0 < baseDist (-1/4) := by linarith [hR.1]
  have pL := pole_lower (e := e) hI
  have pR := pole_lower (e := e) (le_refl (-1/4 : ℝ))
  have : 0 < poleDist e (-1/3) := by linarith
  have : 0 < poleDist e (-1/4) := by linarith
  have := he.1
  have := hw.1
  refine intermediate_value_Icc' hI (fun x hx => ?_) ⟨?_, ?_⟩
  · have : 0 < 1-x := by linarith [hx.2]
    apply ContinuousAt.continuousWithinAt
    unfold force baseDist poleDist
    fun_prop (disch := positivity)
  · have h1 : (91/100 : ℝ)⁻¹ ^ 3 ≤ (baseDist (-1/4))⁻¹ ^ 3 := by gcongr; exact hR.2.le
    have h2 : weight e * (poleDist e (-1/4))⁻¹ ^ 3 ≤ 1/1000000 * (1/4)⁻¹ ^ 3 := by
      gcongr; exact hw.2.le
    norm_num [force] at h1 h2 ⊢
    linarith
  · have h1 : (baseDist (-1/3))⁻¹ ^ 3 ≤ (7/8)⁻¹ ^ 3 := by gcongr; exact hL.1.le
    have h2 : 0 ≤ weight e * (poleDist e (-1/3))⁻¹ ^ 3 := by positivity
    norm_num [force] at h1 h2 ⊢
    linarith

lemma hessian_diag {e t : ℝ} (he : e ∈ Set.Ioo 0 (1/100 : ℝ)) (ht : t ∈ Set.Icc (-1/3 : ℝ) (-1/4)) :
    ∃ X < 0, ∃ Y > 0, ∃ Z < 0, ∀ u w : E,
    X * u 0 * w 0 + Y * u 1 * w 1 + Z * u 2 * w 2 =
    3 * (1-t)⁻¹ ^ 5 * ((t-1) * u 0) * ((t-1) * w 0) +
    3 * (baseDist t)⁻¹ ^ 5 * ((t+1/2) * u 0 - Real.sqrt 3 / 2 * u 1) *
      ((t+1/2) * w 0 - Real.sqrt 3 / 2 * w 1) +
    3 * (baseDist t)⁻¹ ^ 5 * ((t+1/2) * u 0 + Real.sqrt 3 / 2 * u 1) *
      ((t+1/2) * w 0 + Real.sqrt 3 / 2 * w 1) +
    3 * weight e * (poleDist e t)⁻¹ ^ 5 * ((t * u 0 - e * u 2) * (t * w 0 - e * w 2) +
      (t * u 0 + e * u 2) * (t * w 0 + e * w 2)) -
    ((1-t)⁻¹ ^ 3 + 2 * (baseDist t)⁻¹ ^ 3 + 2 * weight e * (poleDist e t)⁻¹ ^ 3) *
      (u 0 * w 0 + u 1 * w 1 + u 2 * w 2) := by
  obtain ⟨w0, w1⟩ := weight_bounds he
  obtain ⟨b0, b1⟩ := base_bounds ht
  have p := pole_lower (e := e) ht.2
  have : 0 < baseDist t := by linarith
  have : 0 < poleDist e t := by linarith
  have : 0 ≤ e := he.1.le
  have : e ≤ 1/100 := he.2.le
  have : 5/4 ≤ 1-t := by linarith [ht.2]
  have : 1-t ≤ 4/3 := by linarith [ht.1]
  have : 0 < 1-t := by linarith
  have : 0 ≤ -t := by linarith [ht.2]
  have : -t ≤ 1/3 := by linarith [ht.1]
  have : 0 ≤ t+1/2 := by linarith [ht.1]
  have : t+1/2 ≤ 1/4 := by linarith [ht.2]
  refine ⟨3 * (1-t)^2 * (1-t)⁻¹ ^ 5 - (1-t)⁻¹ ^ 3 + 6 * (t+1/2)^2 * (baseDist t)⁻¹ ^ 5 -
      2 * (baseDist t)⁻¹ ^ 3 + 6 * weight e * (-t)^2 * (poleDist e t)⁻¹ ^ 5 -
      2 * weight e * (poleDist e t)⁻¹ ^ 3, ?_,
    9/2 * (baseDist t)⁻¹ ^ 5 - (1-t)⁻¹ ^ 3 - 2 * (baseDist t)⁻¹ ^ 3 -
      2 * weight e * (poleDist e t)⁻¹ ^ 3, ?_,
    6 * weight e * e^2 * (poleDist e t)⁻¹ ^ 5 - (1-t)⁻¹ ^ 3 - 2 * (baseDist t)⁻¹ ^ 3 -
      2 * weight e * (poleDist e t)⁻¹ ^ 3, ?_, fun u w => ?_⟩
  · refine (?_ : _ ≤ 3 * (4/3 : ℝ)^2 * (5/4)⁻¹ ^ 5 - (4/3)⁻¹ ^ 3 + 6 * (1/4)^2 * (7/8)⁻¹ ^ 5 -
      2 * (91/100)⁻¹ ^ 3 + 6 * (1/1000000) * (1/3)^2 * (1/4)⁻¹ ^ 5 - 0).trans_lt (by norm_num)
    gcongr; positivity
  · refine lt_of_lt_of_le ?_ (?_ : 9/2 * (91/100 : ℝ)⁻¹ ^ 5 - (5/4)⁻¹ ^ 3 - 2 * (7/8)⁻¹ ^ 3 -
      2 * (1/1000000) * (1/4)⁻¹ ^ 3 ≤ _)
    · norm_num
    · gcongr
  · refine (?_ : _ ≤ 6 * (1/1000000) * (1/100 : ℝ)^2 * (1/4)⁻¹ ^ 5 - 0 - 2 * (91/100)⁻¹ ^ 3 -
      0).trans_lt (by norm_num)
    gcongr <;> positivity
  · linear_combination (-(3/2) * (baseDist t)⁻¹ ^ 5 * u 1 * w 1) *
      Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)

noncomputable def axis (t : ℝ) : E := t • !₂[1,0,0]

lemma distances {e t : ℝ} (ht : t ∈ Set.Icc (-1/3 : ℝ) (-1/4)) (j : Fin 5) :
    dist (axis t) (counterexamplePositions e j) =
    ![1-t, baseDist t, baseDist t, poleDist e t, poleDist e t] j := by
  have h : t - 1 ≤ 0 := by linarith [ht.2]
  fin_cases j <;> simp [axis, counterexamplePositions, EuclideanSpace.dist_eq, Fin.sum_univ_three,
    Real.dist_eq, baseDist, poleDist, div_pow, Real.sqrt_sq_eq_abs, abs_of_nonpos h] <;> ring_nf

lemma equilibrium {e t : ℝ} (he : e ∈ Set.Ioo 0 (1/100 : ℝ)) (ht : t ∈ Set.Icc (-1/3 : ℝ) (-1/4))
    (hf : force e t = 0) (g : E ≃ₗᵢ[ℝ] E) (σ : Equiv.Perm (Fin 5))
    (ha : ∀ j, counterexamplePositions e (σ j) = g (counterexamplePositions e j))
    (hq : ∀ j, counterexampleCharges e (σ j) = counterexampleCharges e j) :
    g (axis t) ∈ nondegenerateEquilibria (counterexampleCharges e) (counterexamplePositions e) := by
  have h : ∀ j, g (axis t) ≠ counterexamplePositions e j := fun j h => by
    obtain ⟨k, rfl⟩ := σ.surjective j
    refine dist_pos.1 ?_ (g.injective (h.trans (ha k)))
    have : 0 < 1-t := by linarith [ht.2]
    have : 0 < baseDist t := by linarith [(base_bounds ht).1]
    have : 0 < poleDist e t := by linarith [pole_lower (e := e) ht.2]
    rw [distances ht]
    fin_cases k <;> assumption
  refine ⟨⟨fun ⟨j, hj⟩ => h j hj.symm, ?_⟩, fun v hv => ?_⟩
  · suffices fderiv ℝ (potential (counterexampleCharges e) (counterexamplePositions e))
        (g (axis t)) = 0 by simp [gradient, this]
    ext v
    obtain ⟨u, rfl⟩ := g.surjective v
    rw [potential_derivative _ _ _ h, ← Equiv.sum_comp σ]
    simp [ha, hq, ← map_sub, distances ht, Fin.sum_univ_five, -inv_pow]
    simp [axis, counterexampleCharges, counterexamplePositions, PiLp.inner_apply,
      Fin.sum_univ_three, -inv_pow]
    unfold force weight at hf
    linear_combination u 0 * hf
  · obtain ⟨u, rfl⟩ := g.surjective v
    obtain ⟨X, hX, Y, hY, Z, hZ, H⟩ := hessian_diag he ht
    by_contra! K
    apply hv
    suffices u = 0 by simp [this]
    ext i
    have key (w : E) : X * u 0 * w 0 + Y * u 1 * w 1 + Z * u 2 * w 2 = 0 := by
      rw [H, ← K (g w), potential_hessian _ _ _ _ _ h, ← Equiv.sum_comp σ]
      simp only [ha, hq, ← map_sub, g.inner_map_map, g.dist_map, distances ht, Fin.sum_univ_five]
      simp [axis, counterexampleCharges, counterexamplePositions, PiLp.inner_apply,
        Fin.sum_univ_three, weight]
      ring
    have := key (EuclideanSpace.single i 1)
    fin_cases i <;> simpa [hX.ne, hY.ne', hZ.ne] using this

noncomputable def edgeMirror (e : ℝ) (k : Fin 5) :=
  (Submodule.span ℝ {counterexamplePositions e k}).reflection

def edgeSwaps (k : Fin 5) := (Equiv.swap (0 : Fin 5) k).trans (Equiv.swap 3 4)

lemma edgeMirror_positions (e : ℝ) {k l : Fin 5}
    (hkl : (k = 1 ∧ l = 2) ∨ (k = 2 ∧ l = 1)) (j : Fin 5) :
    counterexamplePositions e (edgeSwaps k j) = edgeMirror e l (counterexamplePositions e j) := by
  have h3 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  rw [edgeMirror, Submodule.reflection_singleton_apply]
  rcases hkl with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> fin_cases j <;> ext i <;> fin_cases i <;>
    simp [edgeSwaps, Equiv.swap_apply_def, counterexamplePositions, EuclideanSpace.real_norm_sq_eq,
      PiLp.inner_apply, Fin.sum_univ_three, div_pow, h3] <;>
    ring_nf <;> norm_num [pow_succ, ← mul_assoc, h3] <;>
    nlinarith only [congrArg (fun x : ℝ => x * Real.sqrt 3) h3]

lemma three_points {e t : ℝ} (he : e ∈ Set.Ioo 0 (1/100 : ℝ))
    (ht : t ∈ Set.Icc (-1/3 : ℝ) (-1/4)) (hf : force e t = 0) :
    3 ≤ ((nondegenerateEquilibria (counterexampleCharges e) (counterexamplePositions e)) \
      Metric.ball 0 (1/4 : ℝ)).encard := by
  have mem (g : E ≃ₗᵢ[ℝ] E) (σ : Equiv.Perm (Fin 5))
      (ha : ∀ j, counterexamplePositions e (σ j) = g (counterexamplePositions e j))
      (hq : ∀ j, counterexampleCharges e (σ j) = counterexampleCharges e j)
      {k} (hk : σ 0 = k) : t • counterexamplePositions e k ∈ nondegenerateEquilibria
        (counterexampleCharges e) (counterexamplePositions e) \ Metric.ball 0 (1/4 : ℝ) := by
    rw [← hk, ha, ← map_smul]
    refine ⟨equilibrium he ht hf g σ ha hq, ?_⟩
    simp [counterexamplePositions, norm_smul, EuclideanSpace.norm_eq, Fin.sum_univ_three,
      abs_of_nonpos (by linarith [ht.2] : t ≤ 0)]
    linarith [ht.2]
  have mir (k l : Fin 5) (hkl : (k = 1 ∧ l = 2) ∨ (k = 2 ∧ l = 1)) :
      t • counterexamplePositions e k ∈ nondegenerateEquilibria
        (counterexampleCharges e) (counterexamplePositions e) \ Metric.ball 0 (1/4 : ℝ) := by
    refine mem (edgeMirror e l) (edgeSwaps k) (edgeMirror_positions e hkl) (fun j => ?_) ?_ <;>
      rcases hkl with ⟨rfl,-⟩ | ⟨rfl,-⟩ <;> (try fin_cases j) <;> rfl
  obtain ⟨d01,d12,d02⟩ := counterexamplePositions_dist_vertices e
  have split {i j : Fin 5} (h : dist (counterexamplePositions e i) (counterexamplePositions e j) =
      Real.sqrt 3) : t • counterexamplePositions e i ≠ t • counterexamplePositions e j :=
    (smul_right_injective E (by linarith [ht.2] : t ≠ 0)).ne (dist_pos.mp (h.symm ▸ by positivity))
  refine (Set.encard_eq_three.2 ⟨_, _, _, split d01, split d02, split d12, rfl⟩).symm.trans_le
    (Set.encard_le_encard ?_)
  rintro _ (rfl|rfl|rfl)
  exacts [mem (.refl ℝ E) 1 (fun _ => rfl) (fun _ => rfl) rfl, mir 1 2 (.inl ⟨rfl,rfl⟩),
    mir 2 1 (.inr ⟨rfl,rfl⟩)]

end OMA.Edge

theorem OMA.solution : OMA.R_Arxiv_2607_27197_maxwell_conjecture_counterexample_R1.H3 := by
  refine ⟨1/4, by norm_num, 1/100, by norm_num, ?_⟩
  intro e he
  obtain ⟨t, ht, hf⟩ := OMA.Edge.force_root he
  exact OMA.Edge.three_points he ht hf
