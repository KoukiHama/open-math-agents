import OMAStatements.S_arxiv_2504_01151_c2
import Mathlib

namespace KuraSync

open Topology Filter
open OMA.S_arxiv_2504_01151_c2

/-! ### Complete graphs -/

lemma max_trig (A B θ : ℝ)
    (h : ∀ᶠ t in 𝓝 θ, A * Real.cos t + B * Real.sin t ≤ A * Real.cos θ + B * Real.sin θ) :
    ∃ P, 0 ≤ P ∧ A = P * Real.cos θ ∧ B = P * Real.sin θ := by
  have h0 := IsLocalMax.hasDerivAt_eq_zero h <|
    ((Real.hasDerivAt_cos θ).const_mul A).add ((Real.hasDerivAt_sin θ).const_mul B)
  have hA : A = (A * Real.cos θ + B * Real.sin θ) * Real.cos θ := by
    linear_combination -Real.sin θ * h0 - A * Real.cos_sq_add_sin_sq θ
  have hB : B = (A * Real.cos θ + B * Real.sin θ) * Real.sin θ := by
    linear_combination Real.cos θ * h0 - B * Real.cos_sq_add_sin_sq θ
  refine ⟨_, ?_, hA, hB⟩
  obtain ⟨t, h1, h2⟩ := ((h.filter_mono nhdsWithin_le_nhds).and
    (Ioo_mem_nhdsGT (lt_add_of_pos_right θ Real.pi_pos))).exists
  have h3 := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (sub_le_iff_le_add'.2 h2.2.le) (sub_pos.2 h2.1)
  rw [Real.cos_zero, Real.cos_sub] at h3
  generalize A * Real.cos θ + B * Real.sin θ = P at hA hB h1 ⊢
  subst hA hB
  nlinarith

lemma energy_complete {M : Type} [MetricSpace M] (m : ℕ) (x : Fin m → M) (r : ℝ)
    (h : ∀ i j, dist (x i) (x j) < r) (u : Fin m → ℝ) :
    energy (weight x r) u =
      (1 / 2) * ((m : ℝ) ^ 2 - ((∑ j, Real.cos (u j)) ^ 2 + (∑ j, Real.sin (u j)) ^ 2)) := by
  have h1 : ∀ i j, weight x r i j * (1 - Real.cos (u j - u i)) = 1 - Real.cos (u j - u i) :=
    fun i j => by by_cases hij : i = j <;> simp [weight, hij, h i j]
  simp only [energy, h1]
  simp only [Real.cos_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul]
  simp; ring

lemma complete_sync {M : Type} [MetricSpace M] (m : ℕ) (x : Fin m → M) (r : ℝ)
    (h : ∀ i j, dist (x i) (x j) < r) (u : Fin m → ℝ)
    (hu : IsLocalMin (energy (weight x r)) u) : Synchronized u := by
  set C := ∑ j, Real.cos (u j) with hC
  set S := ∑ j, Real.sin (u j) with hS
  have key : ∀ i, (u i : Real.Angle) = (Complex.arg ⟨C, S⟩ : ℝ) := by
    intro i
    have hsum : ∀ (g : ℝ → ℝ) t,
        ∑ j, g (Function.update u i t j) = ∑ j, g (u j) + (g t - g (u i)) := fun g t => by
      rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib]
      exact (Fintype.sum_eq_single i fun j hj => by simp [hj]).trans (by simp)
    obtain ⟨P, hP, h1, h2⟩ := max_trig (C - Real.cos (u i)) (S - Real.sin (u i)) (u i) <|
      (((by fun_prop : Continuous (Function.update u i)).tendsto' _ _
        (Function.update_eq_self i u)).eventually hu).mono fun t ht => by
          rw [energy_complete m x r h, energy_complete m x r h, hsum, hsum, ← hC, ← hS] at ht
          linarith [Real.cos_sq_add_sin_sq t, Real.cos_sq_add_sin_sq (u i)]
    rw [← Complex.arg_mul_cos_add_sin_mul_I_coe_angle (by linarith : 0 < P + 1) (u i)]
    congr 2
    apply Complex.ext <;> simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re] <;> linarith
  exact fun i j => (key i).trans (key j).symm

/-! ### The ring -/

lemma taylor (θ w : ℝ) (hθ : |w| ≤ Real.cos θ) (hw : w ≠ 0) :
    0 < Real.cos θ - Real.cos (θ + w) - w * Real.sin θ := by
  have h1 : |w| < Real.pi / 2 := by linarith [Real.cos_le_one θ, Real.pi_gt_three]
  have h2 := Real.lt_tan (abs_pos.2 hw) h1
  rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ (Real.cos_pos_of_mem_Ioo
    ⟨by linarith [abs_nonneg w, Real.pi_pos], h1⟩), Real.cos_abs] at h2
  have h3 := mul_le_mul_of_nonneg_right hθ (sub_nonneg.2 (Real.cos_le_one w))
  rw [Real.cos_add]
  rcases abs_cases w with ⟨e, h⟩ | ⟨e, h⟩ <;> rw [e] at h2 h3
  · linarith [mul_nonneg (sub_nonneg.2 (Real.sin_le_one θ)) (sub_nonneg.2 (Real.sin_le h))]
  · rw [Real.sin_neg] at h2
    linarith [mul_nonneg (neg_le_iff_add_nonneg'.1 (Real.neg_one_le_sin θ))
      (sub_nonneg.2 (Real.le_sin h.le))]

lemma ring_eq (n : ℕ) [NeZero n] (j : ZMod n) : ring n j = ZMod.toCircle j := by
  rw [ZMod.toCircle_eq_circleExp, ← mul_div_assoc]; rfl

lemma ring_sub (n : ℕ) [NeZero n] (i j : ZMod n) :
    (ZMod.toCircle (j - i) : ℂ) = Complex.exp ((twisted n j - twisted n i : ℝ) * Complex.I) := by
  rw [AddChar.map_sub_eq_div, ← ring_eq, ← ring_eq, ring, ring, ← Circle.exp_sub, Circle.coe_exp]

lemma dist_ring (n : ℕ) [NeZero n] (i j : ZMod n) :
    dist (ring n i) (ring n j) = ‖1 - (ZMod.toCircle (j - i) : ℂ)‖ := by
  change dist (ring n i : ℂ) (ring n j) = _
  rw [dist_eq_norm, AddChar.map_sub_eq_div, ← ring_eq, ← ring_eq, Circle.coe_div,
    one_sub_div (Circle.coe_ne_zero _), norm_div, Circle.norm_coe, div_one]

lemma equil (n : ℕ) [NeZero n] (r : ℝ) (i : ZMod n) :
    ∑ j, weight (ring n) r i j * Real.sin (twisted n j - twisted n i) = 0 := by
  rw [← Equiv.sum_comp (Equiv.addLeft i)]
  refine Function.Odd.sum_eq_zero fun k => ?_
  have hd : ‖1 - (ZMod.toCircle (-k) : ℂ)‖ = ‖1 - (ZMod.toCircle k : ℂ)‖ := by
    rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj, ← Complex.norm_conj, map_sub, map_one,
      Complex.conj_conj]
  have hs : ∀ j, Real.sin (twisted n j - twisted n i) = (ZMod.toCircle (j - i) : ℂ).im :=
    fun j => by rw [ring_sub, Complex.exp_ofReal_mul_I_im]
  simp only [weight, dist_ring, hs, Equiv.coe_addLeft, add_sub_cancel_left, hd]
  simp [AddChar.map_neg_eq_inv]

lemma ring_min (n : ℕ) [NeZero n] (hn : 5 ≤ n) (r : ℝ)
    (h1 : dist (ring n 0) (ring n 1) < r) (h2 : r ≤ √2) :
    ∀ᶠ w in 𝓝 (twisted n),
      energy (weight (ring n) r) (twisted n) ≤ energy (weight (ring n) r) w ∧
      (energy (weight (ring n) r) w ≤ energy (weight (ring n) r) (twisted n) →
          ∃ c : ℝ, ∀ j, w j = twisted n j + c) := by
  set u := twisted n
  set a := weight (ring n) r
  rw [← map_add_left_nhds_zero, eventually_map]
  have hev : ∀ᶠ v in 𝓝 (0 : ZMod n → ℝ), ∀ i j, 0 < Real.cos (u j - u i) →
      |v j - v i| < Real.cos (u j - u i) :=
    eventually_all.2 fun i => eventually_all.2 fun j => eventually_imp_distrib_left.2 fun hc =>
      ((by fun_prop : Continuous fun v : ZMod n → ℝ => |v j - v i|).tendsto' 0 0
        (by simp)).eventually_lt_const hc
  filter_upwards [hev] with v hv
  have h0 : ∀ i, ∑ j, a i j * Real.sin (u j - u i) = 0 := equil n r
  have hlin : ∑ i, ∑ j, (v j - v i) * (a i j * Real.sin (u j - u i)) = 0 := by
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, h0, mul_zero, sub_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    have : ∀ i, a i j * Real.sin (u j - u i) = -(a j i * Real.sin (u i - u j)) := fun i => by
      rw [show a i j = a j i by simp only [a, weight, ne_comm, dist_comm]; congr, ← neg_sub (u i),
        Real.sin_neg, mul_neg]
    simp [this, ← Finset.mul_sum, h0]
  let T i j := a i j * (Real.cos (u j - u i) - Real.cos (u j - u i + (v j - v i))) -
    (v j - v i) * (a i j * Real.sin (u j - u i))
  have hdiff : energy a (u + v) - energy a u = 1 / 2 * ∑ i, ∑ j, T i j := by
    simp only [T, energy, Pi.add_apply, add_sub_add_comm, mul_sub, mul_one, Finset.sum_sub_distrib,
      hlin]
    ring
  have hterm : ∀ i j, 0 ≤ T i j ∧
      (T i j = 0 → i ≠ j ∧ dist (ring n i) (ring n j) < r → v j = v i) := fun i j => by
    by_cases hij : i ≠ j ∧ dist (ring n i) (ring n j) < r
    · have hc : 0 < Real.cos (u j - u i) := by
        have := (Real.lt_sqrt dist_nonneg).1 (hij.2.trans_le h2)
        rw [dist_ring, norm_sub_sq_real, norm_one, Circle.norm_coe, Complex.inner, map_one,
          mul_one, ring_sub, Complex.exp_ofReal_mul_I_re] at this
        linarith
      obtain hz | hz := eq_or_ne (v j - v i) 0
      · simp [T, sub_eq_zero.1 hz]
      · have := taylor _ _ (hv i j hc).le hz
        simp only [T, a, weight, if_pos hij, one_mul]
        exact ⟨this.le, fun h => absurd h this.ne'⟩
    · simp [T, a, weight, hij]
  have hnn := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => (hterm i j).1
  refine ⟨by linarith, fun hle => ?_⟩
  have h3 := le_antisymm (by linarith) hnn
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => (hterm i j).1] at h3
  have : Fact (1 < n) := ⟨by omega⟩
  have hstep : Function.Periodic v 1 := fun i => by
    refine (hterm i _).2 ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => (hterm i j).1).1
      (h3 i (Finset.mem_univ _)) _ (Finset.mem_univ _)) ⟨by simp, ?_⟩
    rw [dist_ring] at h1 ⊢
    simpa using h1
  refine ⟨v 0, fun j => ?_⟩
  have := hstep.nsmul_eq j.val
  rw [nsmul_one, ZMod.natCast_zmod_val] at this
  exact congrArg (u j + ·) this

end KuraSync

open KuraSync OMA.S_arxiv_2504_01151_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2504_01151_c2.main := by
  refine ⟨fun M _ => complete_sync, fun n _ hn r h1 h2 => ?_⟩
  have h := ring_min n hn r h1 h2
  refine ⟨h.mono fun _ => And.left, h.mono fun _ => And.right, fun hs => ?_⟩
  have : Fact (1 < n) := ⟨by omega⟩
  refine zero_ne_one (α := ZMod n) (ZMod.injective_toCircle ?_)
  rw [← ring_eq, ← ring_eq]
  exact congrArg Real.Angle.toCircle (hs 0 1)
