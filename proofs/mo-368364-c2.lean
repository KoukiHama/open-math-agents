import OMAStatements.S_mo_368364_c2
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open OMA.S_mo_368364_c2
open InnerProductSpace Laplacian Gradient Set Filter MeasureTheory
open scoped Topology

private noncomputable def density (n : ℕ) (c r : ℝ) : ℝ :=
  r ^ (1 - (n : ℝ)) * (1 - r ^ 2) ^ (-c / 2)

private theorem density_pos (n : ℕ) (c : ℝ) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    0 < density n c r :=
  mul_pos (Real.rpow_pos_of_pos hr.1 _) (Real.rpow_pos_of_pos (by nlinarith [hr.1, hr.2]) _)

private theorem density_deriv (n : ℕ) (c : ℝ) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (density n c)
      ((1 - (n : ℝ)) * r ^ (1 - (n : ℝ) - 1) * (1 - r ^ 2) ^ (-c / 2) +
        r ^ (1 - (n : ℝ)) * ((-c / 2) * (1 - r ^ 2) ^ (-c / 2 - 1) * -(2 * r))) r := by
  have hp : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  change HasDerivAt (fun s : ℝ => s ^ (1 - (n : ℝ)) * (1 - s ^ 2) ^ (-c / 2)) _ r
  simpa [Pi.mul_def, mul_comm, mul_left_comm, mul_assoc] using
    (((hasDerivAt_id r).rpow_const (p := 1 - (n : ℝ)) (Or.inl hr.1.ne')).mul
      (((hasDerivAt_id r).pow 2).const_sub 1 |>.rpow_const (p := -c / 2) (Or.inl hp.ne')))

private theorem scale_deriv (n : ℕ) (c : ℝ) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (scale n c) (density n c r) r := by
  have hc : ContinuousOn (density n c) (Ioo (0 : ℝ) 1) :=
    fun x hx => (density_deriv n c hx).continuousAt.continuousWithinAt
  have hu : uIcc (1 / 2 : ℝ) r ⊆ Ioo (0 : ℝ) 1 :=
    (ordConnected_Ioo (a := (0 : ℝ)) (b := 1)).uIcc_subset (by norm_num) hr
  exact intervalIntegral.integral_hasDerivAt_right
    ((hc.mono hu).intervalIntegrable) (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hc r hr)
    (density_deriv n c hr).continuousAt

private theorem radial (n : ℕ) (c : ℝ) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    (1 - r ^ 2) * (deriv (deriv (scale n c)) r + ((n : ℝ) - 1) / r *
      deriv (scale n c) r) - c * r * deriv (scale n c) r = 0 := by
  have he : deriv (scale n c) =ᶠ[𝓝 r] density n c :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds hr) fun x hx => (scale_deriv n c hx).deriv
  have hp : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  rw [he.deriv_eq, (density_deriv n c hr).deriv, (scale_deriv n c hr).deriv]
  rw [Real.rpow_sub hr.1, Real.rpow_sub hp]
  simp only [Real.rpow_one, density]
  field_simp
  <;> ring

private theorem bounded_scale (n : ℕ) (c : ℝ) (hn : 1 ≤ n) (hc : 0 ≤ c) :
    BddAbove (scale n c '' Ioo (1 / 2 : ℝ) 1) ↔ c < 2 := by
  let p := -c / 2
  let q := 1 - (n : ℝ)
  have hp : p ≤ 0 := by dsimp [p]; linarith
  have hq : q ≤ 0 := by dsimp [q]; exact sub_nonpos.mpr (by exact_mod_cast hn)
  have cmp {x : ℝ} (hx : x ∈ Ioo (1 / 2 : ℝ) 1) :
      2 ^ p * (1 - x) ^ p ≤ density n c x ∧
        density n c x ≤ (1 / 2 : ℝ) ^ q * (1 - x) ^ p := by
    have hx0 : 0 < x := by linarith [hx.1]
    have hy : 0 < 1 - x := by linarith [hx.2]
    have hz : 0 < 1 + x := by linarith
    have h₁ : 1 ≤ x ^ q := by
      simpa using Real.rpow_le_rpow_of_nonpos hx0 hx.2.le hq
    have h₂ := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1 / 2) hx.1.le hq
    have h₃ := Real.rpow_le_rpow_of_nonpos hz (by linarith [hx.2] : 1 + x ≤ 2) hp
    have h₄ : (1 + x) ^ p ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith : 1 ≤ 1 + x) hp
    change _ ≤ x ^ q * (1 - x ^ 2) ^ p ∧ x ^ q * (1 - x ^ 2) ^ p ≤ _
    rw [show 1 - x ^ 2 = (1 - x) * (1 + x) by ring, Real.mul_rpow hy.le hz.le]
    constructor
    · calc
        _ ≤ (1 + x) ^ p * (1 - x) ^ p :=
          mul_le_mul_of_nonneg_right h₃ (Real.rpow_nonneg hy.le _)
        _ = 1 * ((1 - x) ^ p * (1 + x) ^ p) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h₁ (by positivity)
    · calc
        _ ≤ (1 / 2 : ℝ) ^ q * ((1 - x) ^ p * 1) :=
          mul_le_mul h₂ (mul_le_mul_of_nonneg_left h₄ (by positivity)) (by positivity)
            (by positivity)
        _ = _ := by ring
  let F : ℝ → ℝ := if p = -1 then fun x => -Real.log (1 - x)
    else fun x => -(1 - x) ^ (p + 1) / (p + 1)
  have hF {x : ℝ} (hx : x < 1) : HasDerivAt F ((1 - x) ^ p) x := by
    have hy : 0 < 1 - x := sub_pos.mpr hx
    have hlin : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := (hasDerivAt_id x).const_sub 1
    by_cases he : p = -1
    · simp only [F, if_pos he, he, Real.rpow_neg_one]
      simpa [Function.comp_def, Pi.neg_def] using ((Real.hasDerivAt_log hy.ne').comp x hlin).neg
    · have hd := ((hlin.rpow_const (p := p + 1) (Or.inl hy.ne')).neg).div_const (p + 1)
      have he' : p + 1 ≠ 0 := by intro h; apply he; linarith
      rw [show p + 1 - 1 = p by ring] at hd
      have hcoeff : -(-1 * (p + 1) * (1 - x) ^ p) / (p + 1) = (1 - x) ^ p := by
        field_simp [he']
        <;> ring
      rw [hcoeff] at hd
      simp only [F, if_neg he]
      exact hd
  have hmono (a : ℝ) (ha : ∀ x ∈ Ioo (1 / 2 : ℝ) 1, 0 ≤
      density n c x - a * (1 - x) ^ p) :
      MonotoneOn (fun x => scale n c x - a * F x) (Ioo (1 / 2 : ℝ) 1) := by
    have hd (x : ℝ) (hx : x ∈ Ioo (1 / 2 : ℝ) 1) := (scale_deriv n c
      (show x ∈ Ioo (0 : ℝ) 1 from ⟨by linarith [hx.1], hx.2⟩)).sub ((hF hx.2).const_mul a)
    apply monotoneOn_of_deriv_nonneg (convex_Ioo _ _) (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    · rw [interior_Ioo]
      exact fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Ioo]
      intro x hx
      rw [(hd x hx).deriv]
      exact ha x hx
  have hu : MonotoneOn (fun x => (1 / 2 : ℝ) ^ q * F x - scale n c x) (Ioo (1 / 2 : ℝ) 1) := by
    have hd (x : ℝ) (hx : x ∈ Ioo (1 / 2 : ℝ) 1) := ((hF hx.2).const_mul ((1 / 2 : ℝ) ^ q)).sub
      (scale_deriv n c (show x ∈ Ioo (0 : ℝ) 1 from ⟨by linarith [hx.1], hx.2⟩))
    apply monotoneOn_of_deriv_nonneg (convex_Ioo _ _) (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    · rw [interior_Ioo]
      exact fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Ioo]
      intro x hx
      rw [(hd x hx).deriv]
      exact sub_nonneg.mpr (cmp hx).2
  have hl := hmono (2 ^ p) fun x hx => sub_nonneg.mpr (cmp hx).1
  have hm : (3 / 4 : ℝ) ∈ Ioo (1 / 2 : ℝ) 1 := by norm_num
  have hs : StrictMonoOn (scale n c) (Ioo (1 / 2 : ℝ) 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    · exact fun x hx => (scale_deriv n c ⟨by linarith [hx.1], hx.2⟩).continuousAt.continuousWithinAt
    · rw [interior_Ioo]
      intro x hx
      have hx' : x ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
      rw [(scale_deriv n c hx').deriv]
      exact density_pos n c hx'
  constructor
  · intro ⟨b, hb⟩
    by_contra! hn'
    have hp' : p ≤ -1 := by dsimp [p]; linarith
    have ht : Tendsto F (𝓝[<] 1) atTop := by
      have hbase : Tendsto (fun x : ℝ => 1 - x) (𝓝[<] 1) (𝓝[>] 0) := by
        apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
        · have hi : Tendsto (fun x : ℝ => x) (𝓝[<] (1 : ℝ)) (𝓝 1) := nhdsWithin_le_nhds
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hi
        · filter_upwards [self_mem_nhdsWithin] with x hx
          exact sub_pos.mpr (show x < 1 from hx)
      by_cases he : p = -1
      · rw [show F = fun x => -Real.log (1 - x) from if_pos he, tendsto_neg_atTop_iff]
        exact Real.tendsto_log_nhdsGT_zero.comp hbase
      · have hneg : p + 1 < 0 := by linarith [lt_of_le_of_ne hp' he]
        have hh : 0 < -(p + 1)⁻¹ := neg_pos.mpr (inv_lt_zero.mpr hneg)
        have hlim : Tendsto (fun x : ℝ => (1 - x) ^ (p + 1)) (𝓝[<] 1) atTop :=
          (tendsto_rpow_neg_nhdsGT_zero hneg).comp hbase
        rw [show F = fun x => -(p + 1)⁻¹ * (1 - x) ^ (p + 1) by
          simp only [F, if_neg he]
          funext x
          rw [div_eq_mul_inv]
          ring]
        exact hlim.const_mul_atTop hh
    have hpos : 0 < (2 : ℝ) ^ p := by positivity
    have hev : ∀ᶠ x in 𝓝[<] (1 : ℝ), x ∈ Ioo (3 / 4 : ℝ) 1 := Ioo_mem_nhdsLT (by norm_num)
    obtain ⟨x, hx, hfx⟩ := (hev.and (tendsto_atTop.1 ht
      ((b - scale n c (3 / 4) + 2 ^ p * F (3 / 4)) / (2 ^ p) + 1))).exists
    have hx' : x ∈ Ioo (1 / 2 : ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
    have hh := hl hm hx' hx.1.le
    have hbx := hb (mem_image_of_mem _ hx')
    have hh' := mul_le_mul_of_nonneg_right hfx hpos.le
    rw [add_mul, div_mul_cancel₀ _ hpos.ne', one_mul] at hh'
    change scale n c x ≤ b at hbx
    dsimp only at hh
    linarith
  · intro h
    have hp' : 0 < p + 1 := by dsimp [p]; linarith
    have he : p ≠ -1 := by intro he; linarith
    refine ⟨scale n c (3 / 4) - (1 / 2 : ℝ) ^ q * F (3 / 4), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hf {y : ℝ} (hy : y < 1) : F y ≤ 0 := by
      simp only [F, if_neg he, neg_div, neg_nonpos]
      exact div_nonneg (Real.rpow_nonneg (by linarith) _) hp'.le
    by_cases hx' : x ≤ 3 / 4
    · have h₁ := hs.monotoneOn hx hm hx'
      have h₂ := mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) q) (hf hm.2)
      linarith
    · have h₁ := hu hm hx (le_of_not_ge hx')
      have h₂ := mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) q) (hf hx.2)
      dsimp only at h₁
      linarith

theorem OMA.solution : type_of% @OMA.S_mo_368364_c2.main := by
  refine ⟨?_, ?_, bounded_scale⟩
  · intro n c f x hx
    have hp : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
    have hd := ((((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_sub 1).log hp.ne').const_mul (c / 2)
    have hg : HasGradientAt (fun y => c / 2 * Real.log (1 - ‖y‖ ^ 2))
        ((-c / (1 - ‖x‖ ^ 2)) • x) x := by
      apply hasGradientAt_iff_hasFDerivAt.mpr
      have he : toDual ℝ (EuclideanSpace ℝ (Fin n)) ((-c / (1 - ‖x‖ ^ 2)) • x) =
          (c / 2) • (1 - ‖x‖ ^ 2)⁻¹ • -(2 • innerSL ℝ x) := by
        ext y
        simp only [toDual_apply_apply, inner_smul_left, RCLike.conj_to_real,
          ContinuousLinearMap.smul_apply, ContinuousLinearMap.neg_apply,
          innerSL_apply_apply, smul_eq_mul]
        ring
      rw [he]
      exact hd
    rw [hg.gradient]
    simp only [inner_smul_left, RCLike.conj_to_real]
    field_simp
    <;> ring
  · intro n c
    refine ⟨?_, fun r hr => radial n c hr⟩
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    · exact fun x hx => (scale_deriv n c ⟨by linarith [hx.1], hx.2⟩).continuousAt.continuousWithinAt
    · rw [interior_Ioo]
      intro x hx
      have hx' : x ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
      rw [(scale_deriv n c hx').deriv]
      exact density_pos n c hx'
