import OMAStatements.S_mo_362150_c3
import Mathlib

-- Problem: Euclidean volume of the operator-norm unit ball of real symmetric matrices
-- Upstream: open-math-agents statements/mo-362150-c3.lean (declaration OMA.S_mo_362150_c3.main)
-- Credit: @derek1403

namespace OMA.P_mo_362150_c3

open OMA.S_mo_362150_c3 MeasureTheory Matrix Filter Topology
open scoped Pointwise

/-! ### Module 0: Small reusable measure and matrix helpers -/

private lemma measure_image_add_left_eq {E : Type*} [MeasurableSpace E] [AddCommGroup E]
    [MeasurableAdd E] (μ : Measure E) [μ.IsAddLeftInvariant] (a : E) (s : Set E) :
    μ ((a + ·) '' s) = μ s := by
  have heq : (a + ·) '' s = (fun y => -a + y) ⁻¹' s := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; simpa using hx
    · intro hy; exact ⟨-a + y, hy, by simp⟩
  rw [heq, measure_preimage_add]

private lemma clm_smul_id_det_real (c : ℝ) :
    (c • ContinuousLinearMap.id ℝ ℝ).det = c := by
  change LinearMap.det (c • LinearMap.id : ℝ →ₗ[ℝ] ℝ) = c
  simp

private lemma matrix_det_toLin_eq {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) :
    (S.toLin'.toContinuousLinearMap).det = S.det := by
  change LinearMap.det S.toLin' = S.det
  rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin n))]
  congr 1
  ext i j
  simp

private lemma isOpen_forall_mem_compact {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {K : Set Y} (hK : IsCompact K) {f : X → Y → ℝ} (hf : Continuous fun p : X × Y => f p.1 p.2) :
    IsOpen {x : X | ∀ y ∈ K, 0 < f x y} := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hclosed_sub : IsClosed {p : X × K | f p.1 p.2.1 ≤ 0} :=
    isClosed_le (hf.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
      continuous_const
  have hclosed_proj : IsClosed (Prod.fst '' {p : X × K | f p.1 p.2.1 ≤ 0}) :=
    isClosedMap_fst_of_compactSpace _ hclosed_sub
  have heq : {x : X | ∀ y ∈ K, 0 < f x y} = (Prod.fst '' {p : X × K | f p.1 p.2.1 ≤ 0})ᶜ := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_image, Set.mem_ofPred_eq, Prod.exists,
      exists_and_right, exists_eq_right, not_exists, not_le, Subtype.forall]
  rw [heq]
  exact hclosed_proj.isOpen_compl

/-! ### Module 1: Real Beta integral and Euclidean ball integral -/

private lemma beta_lintegral (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (a - 1) * (1 - t) ^ (b - 1)) =
      ENNReal.ofReal (Real.Gamma a * Real.Gamma b / Real.Gamma (a + b)) := by
  have hG := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := (a : ℂ)) (t := (b : ℂ))
    (by simpa using ha) (by simpa using hb)
  have hG_add_ne : Complex.Gamma ((a : ℂ) + (b : ℂ)) ≠ 0 := by
    rw [← Complex.ofReal_add, Complex.Gamma_ofReal]
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.Gamma_pos_of_pos (add_pos ha hb)))
  have hbeta_c : Complex.betaIntegral (a : ℂ) (b : ℂ) =
      ((Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) : ℝ) : ℂ) := by
    have h1 : Complex.betaIntegral (a : ℂ) (b : ℂ) =
        Complex.Gamma (a : ℂ) * Complex.Gamma (b : ℂ) / Complex.Gamma ((a : ℂ) + (b : ℂ)) :=
      eq_div_of_mul_eq hG_add_ne (by rw [mul_comm]; exact hG.symm)
    rw [h1, ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal]
    push_cast
    rfl
  have hpt : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      (t : ℂ) ^ ((a : ℂ) - 1) * (1 - (t : ℂ)) ^ ((b : ℂ) - 1) =
        ((t ^ (a - 1) * (1 - t) ^ (b - 1) : ℝ) : ℂ) := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1.le
    have h1t0 : 0 ≤ 1 - t := by linarith [ht.2]
    rw [show ((a : ℂ) - 1) = ((a - 1 : ℝ) : ℂ) by push_cast; rfl,
      show ((b : ℂ) - 1) = ((b - 1 : ℝ) : ℂ) by push_cast; rfl,
      show (1 - (t : ℂ)) = ((1 - t : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow ht0, ← Complex.ofReal_cpow h1t0, ← Complex.ofReal_mul]
  have hbeta_eq : Complex.betaIntegral (a : ℂ) (b : ℂ) =
      ((∫ t in Set.Ioo (0 : ℝ) 1, t ^ (a - 1) * (1 - t) ^ (b - 1) : ℝ) : ℂ) := by
    unfold Complex.betaIntegral
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hpt]
    exact Complex.ofRealCLM.integral_comp_comm (by
      have hint_c := Complex.betaIntegral_convergent (u := (a : ℂ)) (v := (b : ℂ))
        (by simpa using ha) (by simpa using hb)
      have h1 := (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp hint_c
      have hre : IntegrableOn (fun t : ℝ =>
          ((t : ℂ) ^ ((a : ℂ) - 1) * (1 - (t : ℂ)) ^ ((b : ℂ) - 1)).re) (Set.Ioo 0 1) :=
        Complex.reCLM.integrable_comp h1
      exact hre.congr_fun (fun t ht => by
        show ((t : ℂ) ^ ((a : ℂ) - 1) * (1 - (t : ℂ)) ^ ((b : ℂ) - 1)).re = _
        rw [hpt t ht, Complex.ofReal_re]; rfl) measurableSet_Ioo)
  have hreal_eq : ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (a - 1) * (1 - t) ^ (b - 1) =
      Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) :=
    Complex.ofReal_injective (hbeta_eq.symm.trans hbeta_c)
  have hint_r : IntegrableOn (fun t : ℝ => t ^ (a - 1) * (1 - t) ^ (b - 1)) (Set.Ioo 0 1) := by
    have hint_c := Complex.betaIntegral_convergent (u := (a : ℂ)) (v := (b : ℂ))
      (by simpa using ha) (by simpa using hb)
    have h1 := (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp hint_c
    have hre : IntegrableOn (fun t : ℝ =>
        ((t : ℂ) ^ ((a : ℂ) - 1) * (1 - (t : ℂ)) ^ ((b : ℂ) - 1)).re) (Set.Ioo 0 1) :=
      Complex.reCLM.integrable_comp h1
    exact hre.congr_fun (fun t ht => by
      show ((t : ℂ) ^ ((a : ℂ) - 1) * (1 - (t : ℂ)) ^ ((b : ℂ) - 1)).re = _
      rw [hpt t ht, Complex.ofReal_re]) measurableSet_Ioo
  have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun t : ℝ => t ^ (a - 1) * (1 - t) ^ (b - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (by linarith [ht.2]) _)
  rw [← hreal_eq, ofReal_integral_eq_lintegral_ofReal hint_r hnonneg]

private lemma beta_interval_scaled (α β a b : ℝ) (hαβ : α < β) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∫⁻ d in Set.Ioo α β, ENNReal.ofReal ((d - α) ^ a * (β - d) ^ b) =
      ENNReal.ofReal ((β - α) ^ (a + b + 1) *
        (Real.Gamma (a + 1) * Real.Gamma (b + 1) / Real.Gamma (a + b + 2))) := by
  have hL : 0 < β - α := sub_pos.mpr hαβ
  let f : ℝ → ℝ := fun t => α + (β - α) * t
  have himg : f '' Set.Ioo 0 1 = Set.Ioo α β := by
    ext d
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      exact ⟨by dsimp [f]; nlinarith, by dsimp [f]; nlinarith⟩
    · intro ⟨hd1, hd2⟩
      refine ⟨(d - α) / (β - α), ⟨by positivity, by rw [div_lt_one hL]; linarith⟩, ?_⟩
      dsimp [f]; field_simp; ring
  have hfderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasFDerivWithinAt f ((β - α) • ContinuousLinearMap.id ℝ ℝ) (Set.Ioo 0 1) t := by
    intro t _
    have hd : HasDerivAt f (β - α) t := by
      have h1 := ((hasDerivAt_id t).const_mul (β - α)).const_add α
      exact h1.congr_deriv (by ring)
    exact (hd.hasFDerivAt.congr_fderiv (by ext; simp)).hasFDerivWithinAt
  have hinj : Set.InjOn f (Set.Ioo 0 1) := by
    intro t₁ _ t₂ _ heq
    dsimp [f] at heq
    nlinarith
  rw [← himg, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume measurableSet_Ioo hfderiv hinj]
  have hdet' : |((β - α) • ContinuousLinearMap.id ℝ ℝ).det| = β - α := by
    rw [clm_smul_id_det_real, abs_of_pos hL]
  have hcongr : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal |((β - α) • ContinuousLinearMap.id ℝ ℝ).det| *
        ENNReal.ofReal ((f t - α) ^ a * (β - f t) ^ b) =
      ENNReal.ofReal ((β - α) ^ (a + b + 1)) *
        ENNReal.ofReal (t ^ a * (1 - t) ^ b) := by
    intro t ⟨ht0, ht1⟩
    rw [hdet', ← ENNReal.ofReal_mul hL.le, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have h1 : f t - α = (β - α) * t := by dsimp [f]; ring
    have h2 : β - f t = (β - α) * (1 - t) := by dsimp [f]; ring
    rw [h1, h2, Real.mul_rpow hL.le ht0.le, Real.mul_rpow hL.le (by linarith)]
    calc (β - α) * ((β - α) ^ a * t ^ a * ((β - α) ^ b * (1 - t) ^ b))
        = ((β - α) ^ a * (β - α) ^ b * (β - α) ^ (1 : ℝ)) * (t ^ a * (1 - t) ^ b) := by
          rw [Real.rpow_one]; ring
      _ = (β - α) ^ (a + b + 1) * (t ^ a * (1 - t) ^ b) := by
          rw [← Real.rpow_add hL, ← Real.rpow_add hL]
  rw [setLIntegral_congr_fun measurableSet_Ioo hcongr, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hb_eq := beta_lintegral (a + 1) (b + 1) (by linarith) (by linarith)
  simp only [add_sub_cancel_right] at hb_eq
  rw [show a + 1 + (b + 1) = a + b + 2 by ring] at hb_eq
  rw [hb_eq, ← ENNReal.ofReal_mul (by positivity)]

private lemma one_sub_sq_lintegral (r : ℝ) (hr : 0 ≤ r) :
    ∫⁻ x in Set.Ioo (-1 : ℝ) 1, ENNReal.ofReal ((1 - x ^ 2) ^ r) =
      ENNReal.ofReal (Real.pi ^ (1 / 2 : ℝ) * Real.Gamma (r + 1) / Real.Gamma (r + 3 / 2)) := by
  have hsym : ∫⁻ x in Set.Ioo (-1 : ℝ) 1, ENNReal.ofReal ((1 - x ^ 2) ^ r) =
      2 * ∫⁻ x in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 - x ^ 2) ^ r) := by
    have hsplit : (Set.Ioo (-1 : ℝ) 1 : Set ℝ) =ᵐ[volume]
        (Set.Ioo (-1 : ℝ) 0 ∪ Set.Ioo (0 : ℝ) 1 : Set ℝ) := by
      have hset : Set.Ioo (-1 : ℝ) 1 = (Set.Ioo (-1 : ℝ) 0 ∪ Set.Ioo (0 : ℝ) 1) ∪ {0} := by
        ext x
        constructor
        · intro ⟨h1, h2⟩
          rcases lt_trichotomy x 0 with h | h | h
          · exact Or.inl (Or.inl ⟨h1, h⟩)
          · exact Or.inr h
          · exact Or.inl (Or.inr ⟨h, h2⟩)
        · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | rfl) <;> exact ⟨by linarith, by linarith⟩
      rw [hset]
      change (fun x : ℝ => x ∈ (Set.Ioo (-1 : ℝ) 0 ∪ Set.Ioo (0 : ℝ) 1) ∪ {0}) =ᵐ[volume]
        (fun x : ℝ => x ∈ Set.Ioo (-1 : ℝ) 0 ∪ Set.Ioo (0 : ℝ) 1)
      rw [Filter.EventuallyEq, ae_iff]
      have : {x : ℝ | ¬(x ∈ (Set.Ioo (-1 : ℝ) 0 ∪ Set.Ioo (0 : ℝ) 1) ∪ {0}) =
          (x ∈ Set.Ioo (-1 : ℝ) 0 ∪ Set.Ioo (0 : ℝ) 1)} = {0} := by
        ext x; by_cases h : x = 0 <;> simp [h]
      rw [this, Real.volume_singleton]
    rw [setLIntegral_congr hsplit,
      lintegral_union measurableSet_Ioo (Set.disjoint_left.mpr fun x h1 h2 => by linarith [h1.2, h2.1])]
    have hneg : ∫⁻ x in Set.Ioo (-1 : ℝ) 0, ENNReal.ofReal ((1 - x ^ 2) ^ r) =
        ∫⁻ x in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 - x ^ 2) ^ r) := by
      have hmp : MeasurePreserving Neg.neg (volume : Measure ℝ) volume :=
        Measure.measurePreserving_neg volume
      have h := hmp.setLIntegral_comp_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
        (fun x : ℝ => ENNReal.ofReal ((1 - x ^ 2) ^ r)) (Set.Ioo (-1 : ℝ) 0)
      have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Ioo (-1 : ℝ) 0 = Set.Ioo (0 : ℝ) 1 := by
        ext x; simp
      rw [hpre] at h
      simpa using h.symm
    rw [hneg, two_mul]
  rw [hsym]
  have hsq : ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ r) =
      2 * ∫⁻ x in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 - x ^ 2) ^ r) := by
    let f : ℝ → ℝ := fun x => x ^ 2
    have himg : f '' Set.Ioo 0 1 = Set.Ioo 0 1 := by
      ext t
      constructor
      · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩
        exact ⟨by positivity, by nlinarith⟩
      · intro ⟨ht0, ht1⟩
        refine ⟨Real.sqrt t, ⟨Real.sqrt_pos.mpr ht0, ?_⟩, Real.sq_sqrt ht0.le⟩
        calc Real.sqrt t < Real.sqrt 1 := Real.sqrt_lt_sqrt ht0.le ht1
          _ = 1 := Real.sqrt_one
    have hfderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        HasFDerivWithinAt f ((2 * x) • ContinuousLinearMap.id ℝ ℝ) (Set.Ioo 0 1) x := by
      intro x _
      have hd : HasDerivAt f (2 * x) x := (hasDerivAt_pow 2 x).congr_deriv (by ring)
      exact (hd.hasFDerivAt.congr_fderiv (by ext; simp)).hasFDerivWithinAt
    have hinj : Set.InjOn f (Set.Ioo 0 1) := by
      intro x₁ hx₁ x₂ hx₂ heq
      dsimp [f] at heq
      nlinarith [hx₁.1, hx₂.1]
    have hchange := lintegral_image_eq_lintegral_abs_det_fderiv_mul
      volume measurableSet_Ioo hfderiv hinj
      (fun t : ℝ => ENNReal.ofReal (t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ r))
    rw [himg] at hchange
    rw [hchange]
    have hcongr : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal |((2 * x) • ContinuousLinearMap.id ℝ ℝ).det| *
          ENNReal.ofReal ((f x) ^ (-(1 / 2 : ℝ)) * (1 - f x) ^ r) =
        2 * ENNReal.ofReal ((1 - x ^ 2) ^ r) := by
      intro x ⟨hx0, _⟩
      have hdet : |((2 * x) • ContinuousLinearMap.id ℝ ℝ).det| = 2 * x := by
        rw [clm_smul_id_det_real, abs_of_pos (by linarith : 0 < 2 * x)]
      rw [hdet, ← ENNReal.ofReal_mul (by linarith), show (2 : ENNReal) = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      dsimp [f]
      have hpow : x * (x ^ 2) ^ (-(1 / 2 : ℝ)) = 1 := by
        rw [show (x ^ 2) = x ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul hx0.le]
        norm_num
        rw [Real.rpow_neg_one, mul_inv_cancel₀ hx0.ne']
      calc (2 * x) * ((x ^ 2) ^ (-(1 / 2 : ℝ)) * (1 - x ^ 2) ^ r)
          = 2 * (x * (x ^ 2) ^ (-(1 / 2 : ℝ))) * (1 - x ^ 2) ^ r := by ring
        _ = 2 * (1 - x ^ 2) ^ r := by rw [hpow, mul_one]
    rw [setLIntegral_congr_fun measurableSet_Ioo hcongr, lintegral_const_mul' _ _ (by norm_num)]
  rw [← hsq]
  have hb_eq := beta_lintegral (1 / 2) (r + 1) (by norm_num) (by linarith)
  rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num,
    show r + 1 - 1 = r by ring,
    show (1 / 2 : ℝ) + (r + 1) = r + 3 / 2 by ring,
    Real.Gamma_one_half_eq,
    Real.sqrt_eq_rpow] at hb_eq
  exact hb_eq

private lemma ball_lintegral : ∀ (m : ℕ) (r : ℝ), 0 ≤ r →
    ∫⁻ u in {u : Fin m → ℝ | (∑ i, u i ^ 2) < 1},
      ENNReal.ofReal ((1 - ∑ i, u i ^ 2) ^ r) =
        ENNReal.ofReal (Real.pi ^ ((m : ℝ) / 2) * Real.Gamma (r + 1) /
          Real.Gamma (r + 1 + (m : ℝ) / 2))
  | 0, r, hr => by
    have hset : {u : Fin 0 → ℝ | (∑ i, u i ^ 2) < 1} = Set.univ := by
      ext u; simp
    rw [hset, Measure.restrict_univ]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero, Real.one_rpow,
      ENNReal.ofReal_one, lintegral_one, volume_pi]
    have hG_ne : Real.Gamma (r + 1) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos (by linarith))
    simp [hG_ne]
  | m + 1, r, hr => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
    have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
    let S : Set (ℝ × (Fin m → ℝ)) := {p | p.1 ^ 2 + ∑ i, p.2 i ^ 2 < 1}
    let g : ℝ × (Fin m → ℝ) → ENNReal := fun p =>
      S.indicator (fun q => ENNReal.ofReal ((1 - (q.1 ^ 2 + ∑ i, q.2 i ^ 2)) ^ r)) p
    have hS_open : IsOpen S := isOpen_lt (by fun_prop) continuous_const
    have hg_meas : Measurable g :=
      (ENNReal.measurable_ofReal.comp ((continuous_const.sub (by fun_prop)).measurable.pow_const r)).indicator
        hS_open.measurableSet
    have hrew :
        (∫⁻ u in {u : Fin (m + 1) → ℝ | (∑ i, u i ^ 2) < 1},
          ENNReal.ofReal ((1 - ∑ i, u i ^ 2) ^ r)) =
        ∫⁻ p : ℝ × (Fin m → ℝ), g p ∂(volume.prod volume) := by
      have h1 : (∫⁻ u in {u : Fin (m + 1) → ℝ | (∑ i, u i ^ 2) < 1},
          ENNReal.ofReal ((1 - ∑ i, u i ^ 2) ^ r)) =
        ∫⁻ u : Fin (m + 1) → ℝ, g (e u) ∂volume := by
        rw [← lintegral_indicator (isOpen_lt (by fun_prop) continuous_const).measurableSet]
        congr 1; funext u
        have hsum : ∑ i : Fin (m + 1), u i ^ 2 = (e u).1 ^ 2 + ∑ i : Fin m, (e u).2 i ^ 2 := by
          rw [Fin.sum_univ_succ]
          rfl
        simp [g, S, Set.indicator, hsum]
      rw [h1]
      exact hmp.lintegral_comp hg_meas
    rw [hrew, lintegral_prod _ hg_meas.aemeasurable]
    have hinner : ∀ x : ℝ,
        (∫⁻ w : Fin m → ℝ, g (x, w) ∂volume) =
        (Set.Ioo (-1 : ℝ) 1).indicator
          (fun x => ENNReal.ofReal ((1 - x ^ 2) ^ (r + (m : ℝ) / 2)) *
            ENNReal.ofReal (Real.pi ^ ((m : ℝ) / 2) * Real.Gamma (r + 1) /
              Real.Gamma (r + 1 + (m : ℝ) / 2))) x := by
      intro x
      by_cases hx : x ∈ Set.Ioo (-1 : ℝ) 1
      · rw [Set.indicator_of_mem hx]
        have hs : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
        let ρ : ℝ := Real.sqrt (1 - x ^ 2)
        have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hs
        have hρ_sq : ρ ^ 2 = 1 - x ^ 2 := Real.sq_sqrt hs.le
        let B : Set (Fin m → ℝ) := {u | ∑ i, u i ^ 2 < 1}
        have hB_open : IsOpen B := isOpen_lt (by fun_prop) continuous_const
        have hmem_iff : ∀ w : Fin m → ℝ, (x, w) ∈ S ↔ ρ⁻¹ • w ∈ B := by
          intro w
          have hsum : ∑ i : Fin m, (ρ⁻¹ * w i) ^ 2 = (∑ i : Fin m, w i ^ 2) / (1 - x ^ 2) := by
            simp_rw [mul_pow, ← Finset.mul_sum, inv_pow, hρ_sq, div_eq_inv_mul]
          change x ^ 2 + ∑ i, w i ^ 2 < 1 ↔ ∑ i, (ρ⁻¹ * w i) ^ 2 < 1
          rw [hsum, div_lt_one hs]
          constructor <;> intro h <;> linarith
        have himg : (fun u : Fin m → ℝ => ρ • u) '' B = {w | (x, w) ∈ S} := by
          ext w
          constructor
          · rintro ⟨u, hu, rfl⟩
            change (x, ρ • u) ∈ S
            rw [hmem_iff]
            simpa [inv_smul_smul₀ hρ_pos.ne'] using hu
          · intro hw
            exact ⟨ρ⁻¹ • w, (hmem_iff w).mp hw, smul_inv_smul₀ hρ_pos.ne' w⟩
        have h_eq1 : (∫⁻ w : Fin m → ℝ, g (x, w)) =
            ∫⁻ w in {w | (x, w) ∈ S},
              ENNReal.ofReal ((1 - (x ^ 2 + ∑ i, w i ^ 2)) ^ r) := by
          have hmeas_x : MeasurableSet {w : Fin m → ℝ | (x, w) ∈ S} :=
            (hS_open.preimage (continuous_const.prodMk continuous_id)).measurableSet
          rw [← lintegral_indicator hmeas_x]
          congr 1
        rw [h_eq1, ← himg]
        let f : (Fin m → ℝ) → (Fin m → ℝ) := fun u => ρ • u
        have hfderiv : ∀ u ∈ B,
            HasFDerivWithinAt f (ρ • ContinuousLinearMap.id ℝ (Fin m → ℝ)) B u :=
          fun u _ => ((ρ • ContinuousLinearMap.id ℝ (Fin m → ℝ)).hasFDerivAt).hasFDerivWithinAt
        have hinj : Set.InjOn f B := fun _ _ _ _ heq => smul_right_injective _ hρ_pos.ne' heq
        rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hB_open.measurableSet hfderiv hinj]
        have hdet : |(ρ • ContinuousLinearMap.id ℝ (Fin m → ℝ)).det| = ρ ^ m := by
          change |LinearMap.det (ρ • LinearMap.id : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ))| = ρ ^ m
          rw [LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_fin_fun,
            abs_of_pos (pow_pos hρ_pos m)]
        have hcongr : ∀ u ∈ B,
            ENNReal.ofReal |(ρ • ContinuousLinearMap.id ℝ (Fin m → ℝ)).det| *
              ENNReal.ofReal ((1 - (x ^ 2 + ∑ i, (f u) i ^ 2)) ^ r) =
            ENNReal.ofReal ((1 - x ^ 2) ^ (r + (m : ℝ) / 2)) *
              ENNReal.ofReal ((1 - ∑ i, u i ^ 2) ^ r) := by
          intro u hu
          have hu_lt : ∑ i, u i ^ 2 < 1 := hu
          rw [hdet, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hsum : ∑ i : Fin m, (f u) i ^ 2 = (1 - x ^ 2) * ∑ i : Fin m, u i ^ 2 := by
            simp only [f, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, hρ_sq]
          rw [hsum, show 1 - (x ^ 2 + (1 - x ^ 2) * ∑ i, u i ^ 2) =
              (1 - x ^ 2) * (1 - ∑ i, u i ^ 2) by ring,
            Real.mul_rpow hs.le (by linarith),
            show ρ ^ m = (1 - x ^ 2) ^ ((m : ℝ) / 2) by
              dsimp [ρ]; rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hs.le]; ring_nf]
          rw [← mul_assoc, ← Real.rpow_add hs, add_comm ((m : ℝ) / 2) r]
        rw [setLIntegral_congr_fun hB_open.measurableSet hcongr,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ball_lintegral m r hr]
      · rw [Set.indicator_of_notMem hx]
        have hempty : ∀ w : Fin m → ℝ, g (x, w) = 0 := by
          intro w
          have hnot : (x, w) ∉ S := by
            intro hmem
            have hsum_nn : 0 ≤ ∑ i : Fin m, w i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
            have hmem' : x ^ 2 + ∑ i, w i ^ 2 < 1 := hmem
            have hx2 : x ^ 2 < 1 := by linarith
            exact hx ⟨by nlinarith, by nlinarith⟩
          simp [g, hnot]
        simp [hempty]
    simp_rw [hinner]
    rw [lintegral_indicator measurableSet_Ioo,
      lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
      one_sub_sq_lintegral (r + (m : ℝ) / 2) (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hG_ne : Real.Gamma (r + 1 + (m : ℝ) / 2) ≠ 0 :=
      ne_of_gt (Real.Gamma_pos_of_pos (by positivity))
    have h1 : r + (m : ℝ) / 2 + 1 = r + 1 + (m : ℝ) / 2 := by ring
    have h2 : r + (m : ℝ) / 2 + 3 / 2 = r + 1 + ((m + 1 : ℕ) : ℝ) / 2 := by push_cast; ring
    have h3 : Real.pi ^ (1 / 2 : ℝ) * Real.pi ^ ((m : ℝ) / 2) =
        Real.pi ^ (((m + 1 : ℕ) : ℝ) / 2) := by
      rw [← Real.rpow_add Real.pi_pos]; push_cast; ring_nf
    rw [h1, h2]
    calc Real.pi ^ (1 / 2 : ℝ) * Real.Gamma (r + 1 + (m : ℝ) / 2) /
            Real.Gamma (r + 1 + ((m + 1 : ℕ) : ℝ) / 2) *
          (Real.pi ^ ((m : ℝ) / 2) * Real.Gamma (r + 1) / Real.Gamma (r + 1 + (m : ℝ) / 2))
        = (Real.pi ^ (1 / 2 : ℝ) * Real.pi ^ ((m : ℝ) / 2)) * Real.Gamma (r + 1) /
            Real.Gamma (r + 1 + ((m + 1 : ℕ) : ℝ) / 2) := by field_simp [hG_ne]
      _ = Real.pi ^ (((m + 1 : ℕ) : ℝ) / 2) * Real.Gamma (r + 1) /
            Real.Gamma (r + 1 + ((m + 1 : ℕ) : ℝ) / 2) := by rw [h3]

/-! ### Module 2: Symmetric matrix square root and Schur complement -/

private noncomputable def posDefSqrt {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    Matrix (Fin n) (Fin n) ℝ :=
  (hM.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
    Matrix.diagonal (fun i => Real.sqrt (hM.isHermitian.eigenvalues i)) *
    star (hM.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)

private lemma posDefSqrt_mul_self {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    posDefSqrt hM * posDefSqrt hM = M := by
  let hH : M.IsHermitian := hM.isHermitian
  let U : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hU_mul : star U * U = 1 := mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
  have hpos : ∀ i, 0 ≤ hH.eigenvalues i :=
    fun i => le_of_lt ((hH.posDef_iff_eigenvalues_pos.mp hM) i)
  have hspec : M = U * Matrix.diagonal (hH.eigenvalues) * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def] using hH.spectral_theorem
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun i => Real.sqrt (hH.eigenvalues i))
  have hDD : D * D = Matrix.diagonal (hH.eigenvalues) := by
    dsimp only [D]
    rw [diagonal_mul_diagonal]
    congr 1; funext i; exact Real.mul_self_sqrt (hpos i)
  calc posDefSqrt hM * posDefSqrt hM
      = U * D * star U * (U * D * star U) := rfl
    _ = U * D * (star U * U) * D * star U := by simp only [Matrix.mul_assoc]
    _ = U * (D * D) * star U := by rw [hU_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (hH.eigenvalues) * star U := by rw [hDD]
    _ = M := hspec.symm

private lemma posDefSqrt_transpose {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    (posDefSqrt hM).transpose = posDefSqrt hM := by
  change star (posDefSqrt hM) = posDefSqrt hM
  dsimp only [posDefSqrt]
  rw [star_mul, star_mul, star_star, Matrix.mul_assoc]
  have hd : star (Matrix.diagonal fun i => Real.sqrt (hM.isHermitian.eigenvalues i)) =
      Matrix.diagonal fun i => Real.sqrt (hM.isHermitian.eigenvalues i) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.diagonal, hij, Ne.symm hij]
  rw [hd]

private lemma posDefSqrt_det {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    (posDefSqrt hM).det = Real.sqrt M.det := by
  let hH : M.IsHermitian := hM.isHermitian
  let U : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hU_mul : U * star U = 1 := mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
  have hpos : ∀ i, 0 ≤ hH.eigenvalues i :=
    fun i => le_of_lt ((hH.posDef_iff_eigenvalues_pos.mp hM) i)
  have hdet_U : U.det * (star U).det = 1 := by
    rw [← Matrix.det_mul, hU_mul, Matrix.det_one]
  have hspec : M = U * Matrix.diagonal (hH.eigenvalues) * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def] using hH.spectral_theorem
  have hdet_M : M.det = ∏ i, hH.eigenvalues i := by
    have hd := congrArg Matrix.det hspec
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at hd
    calc M.det = (U.det * (star U).det) * ∏ i, hH.eigenvalues i := by rw [hd]; ring
      _ = ∏ i, hH.eigenvalues i := by rw [hdet_U, one_mul]
  change (U * Matrix.diagonal (fun i => Real.sqrt (hH.eigenvalues i)) * star U).det = _
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, hdet_M]
  calc U.det * (∏ i, Real.sqrt (hH.eigenvalues i)) * (star U).det
      = (U.det * (star U).det) * ∏ i, Real.sqrt (hH.eigenvalues i) := by ring
    _ = ∏ i, Real.sqrt (hH.eigenvalues i) := by rw [hdet_U, one_mul]
    _ = Real.sqrt (∏ i, hH.eigenvalues i) := (Real.sqrt_prod _ fun i _ => hpos i).symm

private lemma det_inv_add_inv_sub {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (h1A : (1 - A).PosDef) :
    A * (1 - A) * (A⁻¹ + (1 - A)⁻¹) = 1 ∧
    (A⁻¹ + (1 - A)⁻¹).det = (A.det * (1 - A).det)⁻¹ := by
  have hA_unit : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have h1A_unit : IsUnit (1 - A).det := (Matrix.isUnit_iff_isUnit_det (1 - A)).mp h1A.isUnit
  have hmul : A * (1 - A) * (A⁻¹ + (1 - A)⁻¹) = 1 := by
    rw [Matrix.mul_add]
    have h1 : A * (1 - A) * A⁻¹ = 1 - A := by
      have hcomm : A * (1 - A) = (1 - A) * A := by noncomm_ring
      rw [hcomm, Matrix.mul_assoc, Matrix.mul_nonsing_inv A hA_unit, Matrix.mul_one]
    have h2 : A * (1 - A) * (1 - A)⁻¹ = A := by
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv (1 - A) h1A_unit, Matrix.mul_one]
    rw [h1, h2]
    abel
  refine ⟨hmul, ?_⟩
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_one] at hdet
  exact eq_inv_of_mul_eq_one_right hdet

private lemma ellipsoid_ball_lintegral {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (h1A : (1 - A).PosDef) (r : ℝ) (hr : 0 ≤ r) :
    ∫⁻ v in {v : Fin n → ℝ | v ⬝ᵥ (A⁻¹ + (1 - A)⁻¹).mulVec v < 1},
      ENNReal.ofReal ((1 - v ⬝ᵥ (A⁻¹ + (1 - A)⁻¹).mulVec v) ^ r) =
    ENNReal.ofReal ((A.det * (1 - A).det) ^ (1 / 2 : ℝ) *
      (Real.pi ^ ((n : ℝ) / 2) * Real.Gamma (r + 1) / Real.Gamma (r + 1 + (n : ℝ) / 2))) := by
  let C : Matrix (Fin n) (Fin n) ℝ := A⁻¹ + (1 - A)⁻¹
  have hC : C.PosDef := hA.inv.add h1A.inv
  have hC_inv : C⁻¹.PosDef := hC.inv
  let S : Matrix (Fin n) (Fin n) ℝ := posDefSqrt hC_inv
  have hSS : S * S = C⁻¹ := posDefSqrt_mul_self hC_inv
  have hST : S.transpose = S := posDefSqrt_transpose hC_inv
  have hC_unit : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det C).mp hC.isUnit
  have hdetC_inv : C⁻¹.det = A.det * (1 - A).det := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', (det_inv_add_inv_sub hA h1A).2, inv_inv]
  have hdetS : S.det = (A.det * (1 - A).det) ^ (1 / 2 : ℝ) := by
    rw [posDefSqrt_det, hdetC_inv, Real.sqrt_eq_rpow]
  have hdetA_pos : 0 < A.det := hA.det_pos
  have hdet1A_pos : 0 < (1 - A).det := h1A.det_pos
  have hdetS_pos : 0 < S.det := by rw [hdetS]; positivity
  have hSC_comm : C * S = S * C := by
    have hcomm : S * C⁻¹ = C⁻¹ * S := by rw [← hSS, Matrix.mul_assoc]
    have h1 : C * (S * C⁻¹) * C = C * (C⁻¹ * S) * C := by rw [hcomm]
    have hL : C * (S * C⁻¹) * C = C * S := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.nonsing_inv_mul C hC_unit, Matrix.mul_one]
    have hR : C * (C⁻¹ * S) * C = S * C := by
      rw [← Matrix.mul_assoc C C⁻¹ S, Matrix.mul_nonsing_inv C hC_unit, Matrix.one_mul]
    exact hL.symm.trans (h1.trans hR)
  have hquad : ∀ u : Fin n → ℝ, (S.mulVec u) ⬝ᵥ C.mulVec (S.mulVec u) = u ⬝ᵥ u := by
    intro u
    have h1 : (S.mulVec u) ᵥ* C = u ᵥ* (S.transpose * C) := by
      rw [← Matrix.vecMul_transpose, Matrix.vecMul_vecMul]
    rw [Matrix.dotProduct_mulVec, h1, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      hST, Matrix.mul_assoc S C S, hSC_comm, ← Matrix.mul_assoc S S C, hSS,
      Matrix.nonsing_inv_mul C hC_unit]
    simp
  let B : Set (Fin n → ℝ) := {u | ∑ i, u i ^ 2 < 1}
  have hB_open : IsOpen B := isOpen_lt (by fun_prop) continuous_const
  have hS_unit : IsUnit S.det := isUnit_iff_ne_zero.mpr hdetS_pos.ne'
  have hdot_sq : ∀ u : Fin n → ℝ, u ⬝ᵥ u = ∑ i, u i ^ 2 := by
    intro u; simp [dotProduct, sq]
  have himg : (fun u => S.mulVec u) '' B = {v | v ⬝ᵥ C.mulVec v < 1} := by
    ext v
    constructor
    · rintro ⟨u, hu, rfl⟩
      change (S.mulVec u) ⬝ᵥ C.mulVec (S.mulVec u) < 1
      rw [hquad u, hdot_sq u]; exact hu
    · intro hv
      refine ⟨S⁻¹.mulVec v, ?_, by
        change S.mulVec (S⁻¹.mulVec v) = v
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv S hS_unit, Matrix.one_mulVec]⟩
      change ∑ i, (S⁻¹.mulVec v) i ^ 2 < 1
      rw [← hdot_sq, ← hquad (S⁻¹.mulVec v), Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv S hS_unit, Matrix.one_mulVec]
      exact hv
  rw [← himg]
  have hfderiv : ∀ u ∈ B,
      HasFDerivWithinAt (fun u => S.mulVec u) (S.toLin'.toContinuousLinearMap) B u :=
    fun u _ => (S.toLin'.toContinuousLinearMap.hasFDerivAt).hasFDerivWithinAt
  have hinj : Set.InjOn (fun u => S.mulVec u) B := by
    intro u₁ _ u₂ _ heq
    have := congrArg S⁻¹.mulVec heq
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul S hS_unit] using this
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hB_open.measurableSet hfderiv hinj]
  have hdet_lin : |(S.toLin'.toContinuousLinearMap).det| = S.det := by
    rw [matrix_det_toLin_eq, abs_of_pos hdetS_pos]
  have hcongr : ∀ u ∈ B,
      ENNReal.ofReal |(S.toLin'.toContinuousLinearMap).det| *
        ENNReal.ofReal ((1 - (S.mulVec u) ⬝ᵥ C.mulVec (S.mulVec u)) ^ r) =
      ENNReal.ofReal S.det * ENNReal.ofReal ((1 - ∑ i, u i ^ 2) ^ r) := by
    intro u _
    rw [hdet_lin, hquad u, hdot_sq u]
  rw [setLIntegral_congr_fun hB_open.measurableSet hcongr,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ball_lintegral n r hr, ← ENNReal.ofReal_mul hdetS_pos.le, hdetS]

private def blockEquiv (n : ℕ) : Fin n ⊕ Unit ≃ Fin (n + 1) :=
  { toFun := Sum.elim Fin.castSucc (fun _ => Fin.last n)
    invFun := Fin.lastCases (Sum.inr ()) Sum.inl
    left_inv := fun x => by cases x with | inl i => simp | inr u => cases u; simp
    right_inv := fun i => Fin.lastCases (by simp) (fun j => by simp) i }

private def blockRaw {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (d : ℝ) :
    Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ :=
  Matrix.fromBlocks A (Matrix.of fun i (_ : Unit) => v i)
    (Matrix.of fun (_ : Unit) j => v j) (Matrix.of fun (_ _ : Unit) => d)

private def blockMat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (d : ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  (blockRaw A v d).reindex (blockEquiv n) (blockEquiv n)

private lemma blockMat_sub_one {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (d : ℝ) :
    1 - blockMat A v d = blockMat (1 - A) (-v) (1 - d) := by
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [blockMat, blockRaw, blockEquiv, Matrix.one_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm]

private lemma posDef_reindex_iff {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (M : Matrix α α ℝ) :
    (M.reindex e e).PosDef ↔ M.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec, Matrix.posDef_iff_dotProduct_mulVec]
  have hh : (M.reindex e e).IsHermitian ↔ M.IsHermitian := by
    constructor
    · intro h; ext i j
      have := congrFun (congrFun h (e i)) (e j)
      simpa [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply] using this
    · intro h; ext i j
      have := congrFun (congrFun h (e.symm i)) (e.symm j)
      simpa [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply] using this
  have hquad : ∀ x : β → ℝ,
      star x ⬝ᵥ (M.reindex e e).mulVec x = star (x ∘ e) ⬝ᵥ M.mulVec (x ∘ e) := by
    intro x
    simp only [dotProduct, Matrix.mulVec, Matrix.reindex_apply, Matrix.submatrix_apply,
      star_trivial, Function.comp_apply]
    refine (Fintype.sum_equiv e (fun i => x (e i) * ∑ j, M i j * x (e j))
      (fun i => x i * ∑ j, M (e.symm i) (e.symm j) * x j) fun i => ?_).symm
    simp only [Equiv.symm_apply_apply]
    congr 1
    exact Fintype.sum_equiv e (fun j => M i j * x (e j)) (fun j => M i (e.symm j) * x j) fun j => by
      simp only [Equiv.symm_apply_apply]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨hh.mp h1, fun x hx => ?_⟩
    have hne : x ∘ e.symm ≠ 0 := fun h0 => hx (by funext i; simpa using congrFun h0 (e i))
    have hp := h2 hne
    rw [hquad] at hp
    simpa [Function.comp_def] using hp
  · rintro ⟨h1, h2⟩
    refine ⟨hh.mpr h1, fun x hx => ?_⟩
    have hne : x ∘ e ≠ 0 := fun h0 => hx (by funext i; simpa using congrFun h0 (e.symm i))
    rw [hquad]
    exact h2 hne

private lemma blockMat_posDef_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {v : Fin n → ℝ} {d : ℝ} (hA : A.IsHermitian) :
    (blockMat A v d).PosDef ↔ A.PosDef ∧ 0 < d - v ⬝ᵥ A⁻¹.mulVec v := by
  rw [blockMat, posDef_reindex_iff, Matrix.posDef_iff_dotProduct_mulVec,
    Matrix.posDef_iff_dotProduct_mulVec]
  have hF_herm : (blockRaw A v d).IsHermitian := by
    ext i j
    cases i <;> cases j <;> simp [blockRaw, Matrix.conjTranspose_apply]
    exact hA.apply _ _
  have hquad_raw : ∀ (x : Fin n → ℝ) (t : ℝ),
      star (Sum.elim x (fun _ : Unit => t)) ⬝ᵥ
        (blockRaw A v d).mulVec (Sum.elim x (fun _ : Unit => t)) =
      x ⬝ᵥ A.mulVec x + 2 * t * (x ⬝ᵥ v) + d * t ^ 2 := by
    intro x t
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fintype.sum_unique,
      star_trivial, Sum.elim_inl, Sum.elim_inr, blockRaw,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.of_apply]
    have h1 : ∑ i : Fin n, x i * (∑ j : Fin n, A i j * x j + v i * t) =
        (∑ i : Fin n, x i * ∑ j : Fin n, A i j * x j) + t * ∑ i : Fin n, x i * v i := by
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1; apply Finset.sum_congr rfl; intro i _; ring
    rw [h1]
    have h2 : ∑ j : Fin n, v j * x j = ∑ i : Fin n, x i * v i :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [h2]
    ring
  constructor
  · rintro ⟨_, hF⟩
    have hA_pd : A.PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨hA, fun x hx => ?_⟩
      have hy : Sum.elim x (fun _ : Unit => (0 : ℝ)) ≠ 0 := by
        intro h0; apply hx; funext i; exact congrFun h0 (Sum.inl i)
      have hp := hF hy
      rw [hquad_raw] at hp
      simpa using hp
    refine ⟨(Matrix.posDef_iff_dotProduct_mulVec.mp hA_pd), ?_⟩
    have hA_unit : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA_pd.isUnit
    have hAv : A.mulVec (A⁻¹.mulVec v) = v := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hA_unit, Matrix.one_mulVec]
    have hy : Sum.elim (-(A⁻¹.mulVec v)) (fun _ : Unit => (1 : ℝ)) ≠ 0 := by
      intro h0; have := congrFun h0 (Sum.inr ()); simp at this
    have hp := hF hy
    rw [hquad_raw, Matrix.mulVec_neg, hAv, neg_dotProduct, dotProduct_neg, neg_neg] at hp
    have hsym : A⁻¹.mulVec v ⬝ᵥ v = v ⬝ᵥ A⁻¹.mulVec v := dotProduct_comm _ _
    have hneg : -(A⁻¹.mulVec v) ⬝ᵥ v = -(v ⬝ᵥ A⁻¹.mulVec v) := by
      rw [neg_dotProduct, hsym]
    rw [hsym, hneg] at hp
    linarith
  · rintro ⟨⟨_, hA_pos⟩, hschur⟩
    have hA_pd : A.PosDef := Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hA, hA_pos⟩
    have hA_unit : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA_pd.isUnit
    have hAv : A.mulVec (A⁻¹.mulVec v) = v := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hA_unit, Matrix.one_mulVec]
    have hAT : A.transpose = A := hA
    refine ⟨hF_herm, fun y hy => ?_⟩
    let x : Fin n → ℝ := fun i => y (Sum.inl i)
    let t : ℝ := y (Sum.inr ())
    have hy_eq : y = Sum.elim x (fun _ => t) := by
      funext i; cases i with | inl j => rfl | inr u => cases u; rfl
    rw [hy_eq, hquad_raw]
    let w : Fin n → ℝ := x + t • A⁻¹.mulVec v
    have hcomp : w ⬝ᵥ A.mulVec w = x ⬝ᵥ A.mulVec x + 2 * t * (x ⬝ᵥ v) + t ^ 2 * (v ⬝ᵥ A⁻¹.mulVec v) := by
      dsimp only [w]
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, hAv, add_dotProduct, dotProduct_add,
        dotProduct_add, smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul]
      have hsym : A⁻¹.mulVec v ⬝ᵥ A.mulVec x = x ⬝ᵥ v := by
        calc A⁻¹.mulVec v ⬝ᵥ A.mulVec x
            = (A⁻¹.mulVec v) ᵥ* A ⬝ᵥ x := Matrix.dotProduct_mulVec _ _ _
          _ = (A.transpose.mulVec (A⁻¹.mulVec v)) ⬝ᵥ x := by rw [← Matrix.mulVec_transpose]
          _ = (A.mulVec (A⁻¹.mulVec v)) ⬝ᵥ x := by rw [hAT]
          _ = v ⬝ᵥ x := by rw [hAv]
          _ = x ⬝ᵥ v := dotProduct_comm _ _
      rw [hsym, dotProduct_comm (A⁻¹.mulVec v) v]
      simp only [smul_eq_mul]
      ring
    have hrew : x ⬝ᵥ A.mulVec x + 2 * t * (x ⬝ᵥ v) + d * t ^ 2 =
        w ⬝ᵥ A.mulVec w + (d - v ⬝ᵥ A⁻¹.mulVec v) * t ^ 2 := by rw [hcomp]; ring
    rw [hrew]
    by_cases ht : t = 0
    · have hx : x ≠ 0 := by
        intro h0; apply hy; rw [hy_eq]; funext i
        cases i with | inl j => exact congrFun h0 j | inr u => cases u; exact ht
      have hw : w = x := by simp [w, ht]
      rw [ht, hw]
      simpa using hA_pos hx
    · have h1 : 0 ≤ w ⬝ᵥ A.mulVec w := by
        simpa using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA_pd.posSemidef).2 w
      have h2 : 0 < (d - v ⬝ᵥ A⁻¹.mulVec v) * t ^ 2 := mul_pos hschur (sq_pos_of_ne_zero ht)
      linarith

private lemma blockMat_det {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (v : Fin n → ℝ) (d : ℝ) (hA : A.PosDef) :
    (blockMat A v d).det = A.det * (d - v ⬝ᵥ A⁻¹.mulVec v) := by
  have hA_unit : IsUnit A := hA.isUnit
  have hdet_unit : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA_unit
  let _ : Invertible A := hA_unit.invertible
  have hinv_eq : ⅟A = A⁻¹ := by
    rw [← Matrix.mul_one (⅟A), ← Matrix.mul_nonsing_inv A hdet_unit, ← Matrix.mul_assoc,
      invOf_mul_self, Matrix.one_mul]
  rw [blockMat, Matrix.det_reindex_self, blockRaw, Matrix.det_fromBlocks₁₁, hinv_eq]
  simp only [Matrix.det_unique, Matrix.sub_apply, Matrix.of_apply, Matrix.mul_apply,
    dotProduct, Matrix.mulVec]
  congr 1
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  exact congrArg (d - ·) (Finset.sum_comm.trans
    (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring))

/-! ### Module 3: Coordinate equivalence, recursion, and main volume theorem -/

private def P_open (n : ℕ) : Set (Sym2 (Fin n) → ℝ) :=
  {w | (sym w).PosDef ∧ (1 - sym w).PosDef}

private def P_closed (n : ℕ) : Set (Sym2 (Fin n) → ℝ) :=
  {w | (sym w).PosSemidef ∧ (1 - sym w).PosSemidef}

private lemma sym_isHermitian {n : ℕ} (w : Sym2 (Fin n) → ℝ) : (sym w).IsHermitian := by
  ext i j
  simp [sym, Sym2.eq_swap]

private lemma P_open_isOpen (n : ℕ) : IsOpen (P_open n) := by
  let S_unit : Set (Fin n → ℝ) := Metric.sphere (0 : Fin n → ℝ) 1
  have hcomp : IsCompact S_unit := isCompact_sphere 0 1
  have h1 : IsOpen {w : Sym2 (Fin n) → ℝ | (sym w).PosDef} := by
    have heq : {w : Sym2 (Fin n) → ℝ | (sym w).PosDef} =
        {w | ∀ x ∈ S_unit, 0 < x ⬝ᵥ (sym w).mulVec x} := by
      ext w
      rw [Set.mem_ofPred_eq, Matrix.posDef_iff_dotProduct_mulVec]
      constructor
      · rintro ⟨_, h⟩ x hx
        have hne : x ≠ 0 := by intro h0; simp [S_unit, h0] at hx
        simpa using h hne
      · intro h
        refine ⟨sym_isHermitian w, fun x hx => ?_⟩
        have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
        have hu : ‖x‖⁻¹ • x ∈ S_unit := by
          simp [S_unit, norm_smul, inv_mul_cancel₀ hpos.ne']
        have hp := h (‖x‖⁻¹ • x) hu
        rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hp
        have hinv2 : 0 < ‖x‖⁻¹ * ‖x‖⁻¹ := by positivity
        rw [star_trivial]
        nlinarith
    rw [heq]
    exact isOpen_forall_mem_compact hcomp (by simp only [dotProduct, Matrix.mulVec, sym]; fun_prop)
  have h2 : IsOpen {w : Sym2 (Fin n) → ℝ | (1 - sym w).PosDef} := by
    have heq : {w : Sym2 (Fin n) → ℝ | (1 - sym w).PosDef} =
        {w | ∀ x ∈ S_unit, 0 < x ⬝ᵥ (1 - sym w).mulVec x} := by
      ext w
      rw [Set.mem_ofPred_eq, Matrix.posDef_iff_dotProduct_mulVec]
      constructor
      · rintro ⟨_, h⟩ x hx
        have hne : x ≠ 0 := by intro h0; simp [S_unit, h0] at hx
        simpa using h hne
      · intro h
        refine ⟨Matrix.isHermitian_one.sub (sym_isHermitian w), fun x hx => ?_⟩
        have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
        have hu : ‖x‖⁻¹ • x ∈ S_unit := by
          simp [S_unit, norm_smul, inv_mul_cancel₀ hpos.ne']
        have hp := h (‖x‖⁻¹ • x) hu
        rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hp
        have hinv2 : 0 < ‖x‖⁻¹ * ‖x‖⁻¹ := by positivity
        rw [star_trivial]
        nlinarith
    rw [heq]
    exact isOpen_forall_mem_compact hcomp
      (by simp only [dotProduct, Matrix.mulVec, sym, Matrix.sub_apply]; fun_prop)
  exact h1.inter h2

private def symSplitToFun (n : ℕ) : Sym2 (Fin (n + 1)) → Sym2 (Fin n) ⊕ (Fin n ⊕ Unit) :=
  Sym2.lift ⟨fun i j =>
      Fin.lastCases
        (Fin.lastCases (Sum.inr (Sum.inr ())) (fun j' => Sum.inr (Sum.inl j')) j)
        (fun i' => Fin.lastCases (Sum.inr (Sum.inl i')) (fun j' => Sum.inl s(i', j')) j) i,
    fun i j => by
      induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
        simp [Sym2.eq_swap]⟩

private def symSplitInvFun (n : ℕ) : Sym2 (Fin n) ⊕ (Fin n ⊕ Unit) → Sym2 (Fin (n + 1)) :=
  Sum.elim
    (Sym2.map Fin.castSucc)
    (Sum.elim (fun i => s(i.castSucc, Fin.last n)) (fun _ => s(Fin.last n, Fin.last n)))

private def symSplitEquiv (n : ℕ) :
    Sym2 (Fin (n + 1)) ≃ Sym2 (Fin n) ⊕ (Fin n ⊕ Unit) :=
  { toFun := symSplitToFun n
    invFun := symSplitInvFun n
    left_inv := fun s => by
      refine Sym2.ind (fun i j => ?_) s
      induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
        simp [symSplitToFun, symSplitInvFun, Sym2.eq_swap]
    right_inv := fun x => by
      cases x with
      | inl s =>
        refine Sym2.ind (fun i j => ?_) s
        simp [symSplitToFun, symSplitInvFun]
      | inr y =>
        cases y with
        | inl i => simp [symSplitToFun, symSplitInvFun]
        | inr u => cases u; simp [symSplitToFun, symSplitInvFun] }

private def symBlockMeasEquiv (n : ℕ) :
    (Sym2 (Fin (n + 1)) → ℝ) ≃ᵐ (Sym2 (Fin n) → ℝ) × ((Fin n → ℝ) × ℝ) :=
  ((MeasurableEquiv.piCongrLeft (fun _ : Sym2 (Fin n) ⊕ (Fin n ⊕ Unit) => ℝ)
      (symSplitEquiv n)).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Sym2 (Fin n) ⊕ (Fin n ⊕ Unit) => ℝ))).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _)
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Unit => ℝ)).trans
        (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) (MeasurableEquiv.funUnique Unit ℝ))))

private lemma volume_preserving_symBlock (n : ℕ) :
    MeasurePreserving (symBlockMeasEquiv n) volume volume := by
  have h1 : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Sym2 (Fin n) ⊕ (Fin n ⊕ Unit) => ℝ)
        (symSplitEquiv n))
      (Measure.pi fun _ => (volume : Measure ℝ))
      (Measure.pi fun _ => (volume : Measure ℝ)) :=
    measurePreserving_piCongrLeft (fun _ : Sym2 (Fin n) ⊕ (Fin n ⊕ Unit) => (volume : Measure ℝ))
      (symSplitEquiv n)
  have h2 : MeasurePreserving
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Sym2 (Fin n) ⊕ (Fin n ⊕ Unit) => ℝ))
      (Measure.pi fun _ => (volume : Measure ℝ))
      ((Measure.pi fun _ => (volume : Measure ℝ)).prod (Measure.pi fun _ => (volume : Measure ℝ))) :=
    measurePreserving_sumPiEquivProdPi
      (fun _ : Sym2 (Fin n) ⊕ (Fin n ⊕ Unit) => (volume : Measure ℝ))
  have h3 : MeasurePreserving
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Unit => ℝ))
      (Measure.pi fun _ => (volume : Measure ℝ))
      ((Measure.pi fun _ => (volume : Measure ℝ)).prod (Measure.pi fun _ => (volume : Measure ℝ))) :=
    measurePreserving_sumPiEquivProdPi (fun _ : Fin n ⊕ Unit => (volume : Measure ℝ))
  have h4 : MeasurePreserving (MeasurableEquiv.funUnique Unit ℝ)
      (Measure.pi fun _ : Unit => (volume : Measure ℝ)) volume := by
    simpa [volume_pi] using volume_preserving_funUnique Unit ℝ
  have h34 : MeasurePreserving
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Unit => ℝ)).trans
        ((MeasurableEquiv.refl (Fin n → ℝ)).prodCongr (MeasurableEquiv.funUnique Unit ℝ)))
      (Measure.pi fun _ : Fin n ⊕ Unit => (volume : Measure ℝ))
      ((Measure.pi fun _ : Fin n => (volume : Measure ℝ)).prod volume) :=
    h3.trans ((MeasurePreserving.id (Measure.pi fun _ : Fin n => (volume : Measure ℝ))).prod h4)
  have h34_p : MeasurePreserving
      ((MeasurableEquiv.refl (Sym2 (Fin n) → ℝ)).prodCongr
        ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Unit => ℝ)).trans
          ((MeasurableEquiv.refl (Fin n → ℝ)).prodCongr (MeasurableEquiv.funUnique Unit ℝ))))
      ((Measure.pi fun _ : Sym2 (Fin n) => (volume : Measure ℝ)).prod
        (Measure.pi fun _ : Fin n ⊕ Unit => (volume : Measure ℝ)))
      ((Measure.pi fun _ : Sym2 (Fin n) => (volume : Measure ℝ)).prod
        ((Measure.pi fun _ : Fin n => (volume : Measure ℝ)).prod volume)) :=
    (MeasurePreserving.id (Measure.pi fun _ : Sym2 (Fin n) => (volume : Measure ℝ))).prod h34
  have h_all := (h1.trans h2).trans h34_p
  refine ⟨h_all.1, ?_⟩
  calc Measure.map (symBlockMeasEquiv n) (volume : Measure (Sym2 (Fin (n + 1)) → ℝ))
      = Measure.map (symBlockMeasEquiv n) (Measure.pi fun _ => (volume : Measure ℝ)) := by
          rw [volume_pi]
    _ = (Measure.pi fun _ => (volume : Measure ℝ)).prod
          ((Measure.pi fun _ => (volume : Measure ℝ)).prod volume) := h_all.2
    _ = (volume : Measure ((Sym2 (Fin n) → ℝ) × (Fin n → ℝ) × ℝ)) := by
          have hv1 : (volume : Measure (Sym2 (Fin n) → ℝ)) = Measure.pi fun _ => volume := volume_pi
          have hv2 : (volume : Measure (Fin n → ℝ)) = Measure.pi fun _ => volume := volume_pi
          rw [← hv1, ← hv2]
          rfl

private lemma symBlockMeasEquiv_fst {n : ℕ} (w : Sym2 (Fin (n + 1)) → ℝ) (s : Sym2 (Fin n)) :
    (symBlockMeasEquiv n w).1 s = w (s.map Fin.castSucc) := by
  change (Equiv.piCongrLeft (fun _ : Sym2 (Fin n) ⊕ (Fin n ⊕ Unit) => ℝ)
    (symSplitEquiv n) w) (Sum.inl s) = _
  have h : Sum.inl s = symSplitEquiv n (s.map Fin.castSucc) := by
    refine Sym2.ind (fun i j => ?_) s
    simp [symSplitEquiv, symSplitToFun]
  rw [h, Equiv.piCongrLeft_apply_apply]

private lemma symBlockMeasEquiv_snd_fst {n : ℕ} (w : Sym2 (Fin (n + 1)) → ℝ) (i : Fin n) :
    (symBlockMeasEquiv n w).2.1 i = w s(i.castSucc, Fin.last n) := by
  change (Equiv.piCongrLeft (fun _ : Sym2 (Fin n) ⊕ (Fin n ⊕ Unit) => ℝ)
    (symSplitEquiv n) w) (Sum.inr (Sum.inl i)) = _
  have h : Sum.inr (Sum.inl i) = symSplitEquiv n s(i.castSucc, Fin.last n) := by
    simp [symSplitEquiv, symSplitToFun]
  rw [h, Equiv.piCongrLeft_apply_apply]

private lemma symBlockMeasEquiv_snd_snd {n : ℕ} (w : Sym2 (Fin (n + 1)) → ℝ) :
    (symBlockMeasEquiv n w).2.2 = w s(Fin.last n, Fin.last n) := by
  change (Equiv.piCongrLeft (fun _ : Sym2 (Fin n) ⊕ (Fin n ⊕ Unit) => ℝ)
    (symSplitEquiv n) w) (Sum.inr (Sum.inr ())) = _
  have h : Sum.inr (Sum.inr ()) = symSplitEquiv n s(Fin.last n, Fin.last n) := by
    simp [symSplitEquiv, symSplitToFun]
  rw [h, Equiv.piCongrLeft_apply_apply]

private lemma sym_eq_blockMat {n : ℕ} (w : Sym2 (Fin (n + 1)) → ℝ) :
    sym w = blockMat (sym (symBlockMeasEquiv n w).1)
      (symBlockMeasEquiv n w).2.1 (symBlockMeasEquiv n w).2.2 := by
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases
  · simp only [sym, blockMat, blockRaw, blockEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.coe_fn_symm_mk, Fin.lastCases_last, Matrix.fromBlocks_apply₂₂, Matrix.of_apply]
    exact (symBlockMeasEquiv_snd_snd w).symm
  · rename_i j'
    simp only [sym, blockMat, blockRaw, blockEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.coe_fn_symm_mk, Fin.lastCases_last, Fin.lastCases_castSucc,
      Matrix.fromBlocks_apply₂₁, Matrix.of_apply]
    rw [Sym2.eq_swap]; exact (symBlockMeasEquiv_snd_fst w j').symm
  · rename_i i'
    simp only [sym, blockMat, blockRaw, blockEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.coe_fn_symm_mk, Fin.lastCases_last, Fin.lastCases_castSucc,
      Matrix.fromBlocks_apply₁₂, Matrix.of_apply]
    exact (symBlockMeasEquiv_snd_fst w i').symm
  · rename_i i' j'
    simp only [sym, blockMat, blockRaw, blockEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.coe_fn_symm_mk, Fin.lastCases_castSucc, Matrix.fromBlocks_apply₁₁]
    exact (symBlockMeasEquiv_fst w s(i', j')).symm

private noncomputable def I (n : ℕ) (a b : ℝ) : ENNReal :=
  ∫⁻ w in P_open n, ENNReal.ofReal ((sym w).det ^ a * (1 - sym w).det ^ b)

private lemma I_succ (n : ℕ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    I (n + 1) a b =
      ENNReal.ofReal (Real.pi ^ ((n : ℝ) / 2) *
        Real.Gamma (a + 1) * Real.Gamma (b + 1) /
        Real.Gamma (a + b + ((n : ℝ) + 4) / 2)) *
      I n (a + 1 / 2) (b + 1 / 2) := by
  let g : (Sym2 (Fin n) → ℝ) × ((Fin n → ℝ) × ℝ) → ENNReal := fun p =>
    {q : (Sym2 (Fin n) → ℝ) × ((Fin n → ℝ) × ℝ) |
      (blockMat (sym q.1) q.2.1 q.2.2).PosDef ∧ (1 - blockMat (sym q.1) q.2.1 q.2.2).PosDef}.indicator
      (fun q => ENNReal.ofReal ((blockMat (sym q.1) q.2.1 q.2.2).det ^ a *
        (1 - blockMat (sym q.1) q.2.1 q.2.2).det ^ b)) p
  have hS_open : IsOpen {p : (Sym2 (Fin n) → ℝ) × ((Fin n → ℝ) × ℝ) |
      (blockMat (sym p.1) p.2.1 p.2.2).PosDef ∧ (1 - blockMat (sym p.1) p.2.1 p.2.2).PosDef} := by
    have hpre : {p | (blockMat (sym p.1) p.2.1 p.2.2).PosDef ∧
        (1 - blockMat (sym p.1) p.2.1 p.2.2).PosDef} = (symBlockMeasEquiv n).symm ⁻¹' P_open (n + 1) := by
      ext p
      simp only [Set.mem_preimage, P_open, Set.mem_ofPred_eq, sym_eq_blockMat,
        MeasurableEquiv.apply_symm_apply]
    rw [hpre]
    have hcont : Continuous (symBlockMeasEquiv n).symm := by
      refine continuous_pi fun s => ?_
      have heval : ∀ (a : (Sym2 (Fin n) → ℝ) × ((Fin n → ℝ) × ℝ)),
          (symBlockMeasEquiv n).symm a s =
            match symSplitEquiv n s with
            | Sum.inl s' => a.1 s'
            | Sum.inr (Sum.inl i) => a.2.1 i
            | Sum.inr (Sum.inr _) => a.2.2 := by
        intro a
        set w := (symBlockMeasEquiv n).symm a
        have hw : symBlockMeasEquiv n w = a := (symBlockMeasEquiv n).apply_symm_apply a
        refine Sym2.ind (fun i j => ?_) s
        induction i using Fin.lastCases <;> induction j using Fin.lastCases
        · have := symBlockMeasEquiv_snd_snd w; rw [hw] at this
          simpa [symSplitEquiv, symSplitToFun] using this.symm
        · rename_i j'
          have := symBlockMeasEquiv_snd_fst w j'; rw [hw] at this
          rw [Sym2.eq_swap]
          simpa [symSplitEquiv, symSplitToFun] using this.symm
        · rename_i i'
          have := symBlockMeasEquiv_snd_fst w i'; rw [hw] at this
          simpa [symSplitEquiv, symSplitToFun] using this.symm
        · rename_i i' j'
          have := symBlockMeasEquiv_fst w s(i', j'); rw [hw] at this
          simpa [symSplitEquiv, symSplitToFun, Sym2.map_mk] using this.symm
      simp_rw [heval]
      cases symSplitEquiv n s with
      | inl s' => exact (continuous_apply s').comp continuous_fst
      | inr r =>
        cases r with
        | inl i => exact (continuous_apply i).comp (continuous_fst.comp continuous_snd)
        | inr u => exact continuous_snd.comp continuous_snd
    exact (P_open_isOpen (n + 1)).preimage hcont
  have hg_meas : Measurable g := by
    refine Measurable.indicator ?_ hS_open.measurableSet
    refine ENNReal.measurable_ofReal.comp ?_
    have hbm_cont : Continuous fun p : (Sym2 (Fin n) → ℝ) × ((Fin n → ℝ) × ℝ) =>
        blockMat (sym p.1) p.2.1 p.2.2 := by
      refine continuous_pi fun i => continuous_pi fun j => ?_
      induction i using Fin.lastCases <;> induction j using Fin.lastCases
      · have h : (fun p : (Sym2 (Fin n) → ℝ) × ((Fin n → ℝ) × ℝ) =>
            blockMat (sym p.1) p.2.1 p.2.2 (Fin.last n) (Fin.last n)) = fun p => p.2.2 := by
          funext p; simp [blockMat, blockRaw, blockEquiv]
        rw [h]; fun_prop
      · rename_i j'
        have h : (fun p : (Sym2 (Fin n) → ℝ) × ((Fin n → ℝ) × ℝ) =>
            blockMat (sym p.1) p.2.1 p.2.2 (Fin.last n) j'.castSucc) = fun p => p.2.1 j' := by
          funext p; simp [blockMat, blockRaw, blockEquiv]
        rw [h]; fun_prop
      · rename_i i'
        have h : (fun p : (Sym2 (Fin n) → ℝ) × ((Fin n → ℝ) × ℝ) =>
            blockMat (sym p.1) p.2.1 p.2.2 i'.castSucc (Fin.last n)) = fun p => p.2.1 i' := by
          funext p; simp [blockMat, blockRaw, blockEquiv]
        rw [h]; fun_prop
      · rename_i i' j'
        have h : (fun p : (Sym2 (Fin n) → ℝ) × ((Fin n → ℝ) × ℝ) =>
            blockMat (sym p.1) p.2.1 p.2.2 i'.castSucc j'.castSucc) = fun p => p.1 s(i', j') := by
          funext p; simp [blockMat, blockRaw, blockEquiv, sym]
        rw [h]; fun_prop
    have hdet_cont : Continuous fun p : (Sym2 (Fin n) → ℝ) × ((Fin n → ℝ) × ℝ) =>
        (blockMat (sym p.1) p.2.1 p.2.2).det := hbm_cont.matrix_det
    have hdet1_cont : Continuous fun p : (Sym2 (Fin n) → ℝ) × ((Fin n → ℝ) × ℝ) =>
        (1 - blockMat (sym p.1) p.2.1 p.2.2).det := (continuous_const.sub hbm_cont).matrix_det
    exact (hdet_cont.measurable.pow_const a).mul (hdet1_cont.measurable.pow_const b)
  have hrew : I (n + 1) a b = ∫⁻ p, g p ∂(volume.prod (volume.prod volume)) := by
    unfold I
    rw [← lintegral_indicator (P_open_isOpen (n + 1)).measurableSet]
    have hcomp : ∀ w, (P_open (n + 1)).indicator
        (fun w => ENNReal.ofReal ((sym w).det ^ a * (1 - sym w).det ^ b)) w =
        g (symBlockMeasEquiv n w) := by
      intro w
      have hbm := sym_eq_blockMat w
      by_cases h : w ∈ P_open (n + 1)
      · rw [Set.indicator_of_mem h]
        dsimp only [g]
        rw [Set.indicator_of_mem (show symBlockMeasEquiv n w ∈ _ by
          change (blockMat _ _ _).PosDef ∧ (1 - blockMat _ _ _).PosDef
          rwa [← hbm]), hbm]
      · rw [Set.indicator_of_notMem h]
        dsimp only [g]
        rw [Set.indicator_of_notMem (show symBlockMeasEquiv n w ∉ _ by
          change ¬((blockMat _ _ _).PosDef ∧ (1 - blockMat _ _ _).PosDef)
          rwa [← hbm])]
    simp_rw [hcomp]
    exact (volume_preserving_symBlock n).lintegral_comp hg_meas
  rw [hrew, lintegral_prod _ hg_meas.aemeasurable]
  have houter : ∀ w₁ : Sym2 (Fin n) → ℝ,
      (∫⁻ vd : (Fin n → ℝ) × ℝ, g (w₁, vd) ∂(volume.prod volume)) =
      (P_open n).indicator (fun w₁ =>
        ENNReal.ofReal (Real.pi ^ ((n : ℝ) / 2) *
          Real.Gamma (a + 1) * Real.Gamma (b + 1) /
          Real.Gamma (a + b + ((n : ℝ) + 4) / 2)) *
        ENNReal.ofReal ((sym w₁).det ^ (a + 1 / 2) * (1 - sym w₁).det ^ (b + 1 / 2))) w₁ := by
    intro w₁
    let A := sym w₁
    have hA_herm : A.IsHermitian := sym_isHermitian w₁
    have h1A_herm : (1 - A).IsHermitian := Matrix.isHermitian_one.sub hA_herm
    by_cases hw₁ : w₁ ∈ P_open n
    · rw [Set.indicator_of_mem hw₁]
      obtain ⟨hA_pd, h1A_pd⟩ := hw₁
      have hA_det_pos : 0 < A.det := hA_pd.det_pos
      have h1A_det_pos : 0 < (1 - A).det := h1A_pd.det_pos
      have hgw₁_meas : Measurable fun vd : (Fin n → ℝ) × ℝ => g (w₁, vd) :=
        hg_meas.comp (measurable_const.prodMk measurable_id)
      rw [lintegral_prod _ hgw₁_meas.aemeasurable]
      have hd_int : ∀ v : Fin n → ℝ,
          (∫⁻ d : ℝ, g (w₁, (v, d))) =
          {v : Fin n → ℝ | v ⬝ᵥ (A⁻¹ + (1 - A)⁻¹).mulVec v < 1}.indicator (fun v =>
            ENNReal.ofReal (A.det ^ a * (1 - A).det ^ b *
              (Real.Gamma (a + 1) * Real.Gamma (b + 1) / Real.Gamma (a + b + 2))) *
            ENNReal.ofReal ((1 - v ⬝ᵥ (A⁻¹ + (1 - A)⁻¹).mulVec v) ^ (a + b + 1))) v := by
        intro v
        let α : ℝ := v ⬝ᵥ A⁻¹.mulVec v
        let β : ℝ := 1 - v ⬝ᵥ (1 - A)⁻¹.mulVec v
        have hcond : ∀ d : ℝ,
            ((blockMat A v d).PosDef ∧ (1 - blockMat A v d).PosDef) ↔ d ∈ Set.Ioo α β := by
          intro d
          rw [blockMat_sub_one, blockMat_posDef_iff hA_herm, blockMat_posDef_iff h1A_herm]
          simp only [Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
          exact ⟨fun ⟨h1, h2⟩ => ⟨by dsimp [α]; exact h1.2 |> fun h => by linarith,
              by dsimp [β]; exact h2.2 |> fun h => by linarith⟩,
            fun ⟨h1, h2⟩ => ⟨⟨hA_pd, by dsimp [α] at h1; linarith⟩,
              ⟨h1A_pd, by dsimp [β] at h2; linarith⟩⟩⟩
        have hdiff : β - α = 1 - v ⬝ᵥ (A⁻¹ + (1 - A)⁻¹).mulVec v := by
          dsimp [α, β]
          rw [Matrix.add_mulVec, dotProduct_add]
          ring
        by_cases hv : v ⬝ᵥ (A⁻¹ + (1 - A)⁻¹).mulVec v < 1
        · rw [Set.indicator_of_mem (show v ∈ _ from hv)]
          have hαβ : α < β := by linarith [hdiff]
          have hcongr : ∀ d : ℝ, g (w₁, (v, d)) =
              (Set.Ioo α β).indicator (fun d =>
                ENNReal.ofReal (A.det ^ a * (1 - A).det ^ b) *
                ENNReal.ofReal ((d - α) ^ a * (β - d) ^ b)) d := by
            intro d
            by_cases hd : d ∈ Set.Ioo α β
            · rw [Set.indicator_of_mem hd]
              dsimp only [g]
              rw [Set.indicator_of_mem (show (w₁, (v, d)) ∈ _ from (hcond d).mpr hd)]
              rw [← ENNReal.ofReal_mul (by positivity)]
              congr 1
              rw [blockMat_sub_one, blockMat_det v d hA_pd, blockMat_det (-v) (1 - d) h1A_pd]
              simp only [Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
              rw [Real.mul_rpow hA_det_pos.le (by linarith [hd.1]),
                Real.mul_rpow h1A_det_pos.le (by linarith [hd.2])]
              dsimp only [α, β, A]; ring
            · rw [Set.indicator_of_notMem hd]
              have hnot : ¬((blockMat A v d).PosDef ∧ (1 - blockMat A v d).PosDef) :=
                mt (hcond d).mp hd
              dsimp only [g]
              exact Set.indicator_of_notMem (show (w₁, (v, d)) ∉ _ from hnot) _
          simp_rw [hcongr]
          rw [lintegral_indicator measurableSet_Ioo,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            beta_interval_scaled α β a b hαβ ha hb, hdiff,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
        · rw [Set.indicator_of_notMem (show v ∉ _ from hv)]
          have hzero : ∀ d : ℝ, g (w₁, (v, d)) = 0 := by
            intro d
            have hnot : ¬((blockMat A v d).PosDef ∧ (1 - blockMat A v d).PosDef) := by
              rw [hcond d]; intro hd; linarith [hd.1, hd.2, hdiff]
            dsimp only [g]
            exact Set.indicator_of_notMem (show (w₁, (v, d)) ∉ _ from hnot) _
          simp [hzero]
      simp_rw [hd_int]
      have hE_open : IsOpen {v : Fin n → ℝ | v ⬝ᵥ (A⁻¹ + (1 - A)⁻¹).mulVec v < 1} :=
        isOpen_lt (by simp only [dotProduct, Matrix.mulVec]; fun_prop) continuous_const
      rw [lintegral_indicator hE_open.measurableSet,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ellipsoid_ball_lintegral hA_pd h1A_pd (a + b + 1) (by linarith),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hG2_ne : Real.Gamma (a + b + 2) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos (by linarith))
      rw [show a + b + 1 + 1 = a + b + 2 by ring,
        show a + b + 2 + (n : ℝ) / 2 = a + b + ((n : ℝ) + 4) / 2 by ring,
        Real.mul_rpow hA_det_pos.le h1A_det_pos.le]
      have hAp : A.det ^ a * A.det ^ (1 / 2 : ℝ) = A.det ^ (a + 1 / 2) :=
        (Real.rpow_add hA_det_pos a (1 / 2)).symm
      have h1Ap : (1 - A).det ^ b * (1 - A).det ^ (1 / 2 : ℝ) = (1 - A).det ^ (b + 1 / 2) :=
        (Real.rpow_add h1A_det_pos b (1 / 2)).symm
      calc A.det ^ a * (1 - A).det ^ b *
              (Real.Gamma (a + 1) * Real.Gamma (b + 1) / Real.Gamma (a + b + 2)) *
            (A.det ^ (1 / 2 : ℝ) * (1 - A).det ^ (1 / 2 : ℝ) *
              (Real.pi ^ ((n : ℝ) / 2) * Real.Gamma (a + b + 2) /
                Real.Gamma (a + b + ((n : ℝ) + 4) / 2)))
          = (Real.pi ^ ((n : ℝ) / 2) * Real.Gamma (a + 1) * Real.Gamma (b + 1) /
              Real.Gamma (a + b + ((n : ℝ) + 4) / 2)) *
            ((A.det ^ a * A.det ^ (1 / 2 : ℝ)) * ((1 - A).det ^ b * (1 - A).det ^ (1 / 2 : ℝ))) := by
            field_simp [hG2_ne]
        _ = _ := by rw [hAp, h1Ap]
    · rw [Set.indicator_of_notMem hw₁]
      have hzero : ∀ vd : (Fin n → ℝ) × ℝ, g (w₁, vd) = 0 := by
        intro ⟨v, d⟩
        have hnot : ¬((blockMat A v d).PosDef ∧ (1 - blockMat A v d).PosDef) := by
          intro ⟨h1, h2⟩
          rw [blockMat_posDef_iff hA_herm] at h1
          rw [blockMat_sub_one, blockMat_posDef_iff h1A_herm] at h2
          exact hw₁ ⟨h1.1, h2.1⟩
        dsimp only [g]
        exact Set.indicator_of_notMem (show (w₁, (v, d)) ∉ _ from hnot) _
      simp [hzero]
  simp_rw [houter]
  rw [lintegral_indicator (P_open_isOpen n).measurableSet,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rfl

private lemma I_eq : ∀ (n : ℕ) (a b : ℝ), 0 ≤ a → 0 ≤ b →
    I n a b = ENNReal.ofReal
      (Real.pi ^ ((n : ℝ) * ((n : ℝ) - 1) / 4) *
        ∏ k ∈ Finset.Icc 1 n,
          Real.Gamma (a + ((k : ℝ) + 1) / 2) * Real.Gamma (b + ((k : ℝ) + 1) / 2) /
            Real.Gamma (a + b + ((n : ℝ) + (k : ℝ) + 2) / 2))
  | 0, a, b, _, _ => by
    unfold I
    have hset : P_open 0 = Set.univ := by
      ext w
      refine ⟨fun _ => Set.mem_univ _, fun _ => ?_⟩
      constructor
      · rw [Matrix.posDef_iff_dotProduct_mulVec]
        exact ⟨sym_isHermitian w, fun x hx => absurd (Subsingleton.elim x 0) hx⟩
      · rw [Matrix.posDef_iff_dotProduct_mulVec]
        exact ⟨Matrix.isHermitian_one.sub (sym_isHermitian w),
          fun x hx => absurd (Subsingleton.elim x 0) hx⟩
    rw [hset, Measure.restrict_univ]
    simp [Matrix.det_isEmpty, volume_pi]
  | n + 1, a, b, ha, hb => by
    rw [I_succ n a b ha hb, I_eq n (a + 1 / 2) (b + 1 / 2) (by linarith) (by linarith),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hpi : Real.pi ^ ((n : ℝ) / 2) * Real.pi ^ ((n : ℝ) * ((n : ℝ) - 1) / 4) =
        Real.pi ^ (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) / 4) := by
      rw [← Real.rpow_add Real.pi_pos]
      congr 1; push_cast; ring
    have hprod_shift :
        ∏ k ∈ Finset.Icc 1 n,
          Real.Gamma (a + 1 / 2 + ((k : ℝ) + 1) / 2) *
            Real.Gamma (b + 1 / 2 + ((k : ℝ) + 1) / 2) /
            Real.Gamma (a + 1 / 2 + (b + 1 / 2) + ((n : ℝ) + (k : ℝ) + 2) / 2) =
        ∏ k ∈ Finset.Icc 2 (n + 1),
          Real.Gamma (a + ((k : ℝ) + 1) / 2) * Real.Gamma (b + ((k : ℝ) + 1) / 2) /
            Real.Gamma (a + b + (((n + 1 : ℕ) : ℝ) + (k : ℝ) + 2) / 2) := by
      refine Finset.prod_bij (fun k _ => k + 1)
        (fun k hk => by simp only [Finset.mem_Icc] at hk ⊢; omega)
        (fun _ _ _ _ heq => by omega)
        (fun k hk => ⟨k - 1, by simp only [Finset.mem_Icc] at hk ⊢; omega, by
          simp only [Finset.mem_Icc] at hk; omega⟩)
        (fun k _ => by
          push_cast
          congr 1
          · congr 1 <;> congr 1 <;> ring
          · congr 1; ring)
    have hprod_split :
        ∏ k ∈ Finset.Icc 1 (n + 1),
          Real.Gamma (a + ((k : ℝ) + 1) / 2) * Real.Gamma (b + ((k : ℝ) + 1) / 2) /
            Real.Gamma (a + b + (((n + 1 : ℕ) : ℝ) + (k : ℝ) + 2) / 2) =
        (Real.Gamma (a + 1) * Real.Gamma (b + 1) /
          Real.Gamma (a + b + ((n : ℝ) + 4) / 2)) *
        ∏ k ∈ Finset.Icc 2 (n + 1),
          Real.Gamma (a + ((k : ℝ) + 1) / 2) * Real.Gamma (b + ((k : ℝ) + 1) / 2) /
            Real.Gamma (a + b + (((n + 1 : ℕ) : ℝ) + (k : ℝ) + 2) / 2) := by
      have hIcc : Finset.Icc 1 (n + 1) = insert 1 (Finset.Icc 2 (n + 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.prod_insert (by simp)]
      congr 1
      push_cast
      congr 1
      · congr 1 <;> congr 1 <;> ring
      · congr 1; ring
    rw [hprod_split, ← hprod_shift, ← hpi]
    ring

private def oneVec (n : ℕ) : Sym2 (Fin n) → ℝ :=
  Sym2.lift ⟨fun i j => if i = j then 1 else 0, fun i j => by by_cases h : i = j <;> simp [h, eq_comm]⟩

private lemma sym_oneVec (n : ℕ) : sym (oneVec n) = 1 := by
  ext i j
  simp [sym, oneVec, Matrix.one_apply]

private lemma sym_add {n : ℕ} (v w : Sym2 (Fin n) → ℝ) : sym (v + w) = sym v + sym w := by
  ext i j; simp [sym]

private lemma sym_sub {n : ℕ} (v w : Sym2 (Fin n) → ℝ) : sym (v - w) = sym v - sym w := by
  ext i j; simp [sym]

private lemma sym_smul {n : ℕ} (c : ℝ) (v : Sym2 (Fin n) → ℝ) : sym (c • v) = c • sym v := by
  ext i j; simp [sym]

private lemma H_eq_image_P_closed (n : ℕ) :
    H n = (fun w => (2 : ℝ) • w - oneVec n) '' P_closed n := by
  ext v
  have hiff : v ∈ H n ↔ (1 + sym v).PosSemidef ∧ (1 - sym v).PosSemidef := by
    let hM : (sym v).IsHermitian := sym_isHermitian v
    let U : Matrix (Fin n) (Fin n) ℝ := (hM.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
    have hU1 : star U * U = 1 := mem_unitaryGroup_iff'.mp hM.eigenvectorUnitary.2
    have hU2 : U * star U = 1 := mem_unitaryGroup_iff.mp hM.eigenvectorUnitary.2
    have hspec : sym v = U * diagonal (hM.eigenvalues) * star U := by
      simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def] using hM.spectral_theorem
    have hquad_diag : ∀ (d : Fin n → ℝ) (x : Fin n → ℝ),
        x ⬝ᵥ (U * diagonal d * star U).mulVec x =
          ∑ i : Fin n, d i * ((star U).mulVec x i) ^ 2 := by
      intro d x
      let y : Fin n → ℝ := (star U).mulVec x
      have hvec : x ᵥ* U = y := by
        rw [show U = (star U).transpose from rfl, Matrix.vecMul_transpose]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hvec]
      change y ⬝ᵥ (diagonal d).mulVec y = _
      simp only [dotProduct, Matrix.mulVec, diagonal, sq]
      refine Finset.sum_congr rfl fun i _ => ?_
      change y i * ∑ j : Fin n, (if i = j then d i else 0) * y j = d i * (y i * y i)
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      ring
    have h1p : (1 + sym v).PosSemidef ↔ ∀ i, -1 ≤ hM.eigenvalues i := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      have hhe : (1 + sym v).IsHermitian := Matrix.isHermitian_one.add hM
      have hspec1 : 1 + sym v = U * diagonal (fun i => 1 + hM.eigenvalues i) * star U := by
        calc 1 + sym v
            = U * 1 * star U + U * diagonal hM.eigenvalues * star U := by
              rw [Matrix.mul_one, hU2, ← hspec]
          _ = U * (diagonal (fun _ => (1 : ℝ)) + diagonal hM.eigenvalues) * star U := by
              rw [Matrix.diagonal_one, ← Matrix.add_mul, ← Matrix.mul_add]
          _ = U * diagonal (fun i => 1 + hM.eigenvalues i) * star U := by
              rw [← Matrix.diagonal_add]
      constructor
      · rintro ⟨_, hp⟩ i
        have h := hp (U.mulVec (Pi.single i 1))
        rw [star_trivial, hspec1, hquad_diag, Matrix.mulVec_mulVec, hU1, Matrix.one_mulVec] at h
        have : ∑ j : Fin n, (1 + hM.eigenvalues j) * ((Pi.single i (1 : ℝ) : Fin n → ℝ) j) ^ 2 =
            1 + hM.eigenvalues i := by
          simp [Pi.single_apply]
        linarith
      · intro heig
        refine ⟨hhe, fun x => ?_⟩
        rw [star_trivial, hspec1, hquad_diag]
        exact Finset.sum_nonneg fun i _ => mul_nonneg (by linarith [heig i]) (sq_nonneg _)
    have h1m : (1 - sym v).PosSemidef ↔ ∀ i, hM.eigenvalues i ≤ 1 := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      have hhe : (1 - sym v).IsHermitian := Matrix.isHermitian_one.sub hM
      have hspec1 : 1 - sym v = U * diagonal (fun i => 1 - hM.eigenvalues i) * star U := by
        calc 1 - sym v
            = U * 1 * star U - U * diagonal hM.eigenvalues * star U := by
              rw [Matrix.mul_one, hU2, ← hspec]
          _ = U * (diagonal (fun _ => (1 : ℝ)) - diagonal hM.eigenvalues) * star U := by
              rw [Matrix.diagonal_one, ← Matrix.sub_mul, ← Matrix.mul_sub]
          _ = U * diagonal (fun i => 1 - hM.eigenvalues i) * star U := by
              rw [← Matrix.diagonal_sub]
      constructor
      · rintro ⟨_, hp⟩ i
        have h := hp (U.mulVec (Pi.single i 1))
        rw [star_trivial, hspec1, hquad_diag, Matrix.mulVec_mulVec, hU1, Matrix.one_mulVec] at h
        have : ∑ j : Fin n, (1 - hM.eigenvalues j) * ((Pi.single i (1 : ℝ) : Fin n → ℝ) j) ^ 2 =
            1 - hM.eigenvalues i := by
          simp [Pi.single_apply]
        linarith
      · intro heig
        refine ⟨hhe, fun x => ?_⟩
        rw [star_trivial, hspec1, hquad_diag]
        exact Finset.sum_nonneg fun i _ => mul_nonneg (by linarith [heig i]) (sq_nonneg _)
    rw [h1p, h1m]
    have hnorm : v ∈ H n ↔ ∀ i, hM.eigenvalues i ^ 2 ≤ 1 := by
      have hsq : sym v * sym v = U * diagonal (fun i => hM.eigenvalues i ^ 2) * star U := by
        calc sym v * sym v
            = (U * diagonal hM.eigenvalues * star U) * (U * diagonal hM.eigenvalues * star U) := by
              conv_lhs => rw [hspec]
          _ = U * diagonal hM.eigenvalues * (star U * U) * diagonal hM.eigenvalues * star U := by
              simp only [Matrix.mul_assoc]
          _ = U * (diagonal hM.eigenvalues * diagonal hM.eigenvalues) * star U := by
              rw [hU1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = U * diagonal (fun i => hM.eigenvalues i ^ 2) * star U := by
              rw [diagonal_mul_diagonal]; congr 2; funext i; ring
      have hdot : ∀ x : Fin n → ℝ,
          (sym v).mulVec x ⬝ᵥ (sym v).mulVec x =
            ∑ i : Fin n, hM.eigenvalues i ^ 2 * ((star U).mulVec x i) ^ 2 := by
        intro x
        calc (sym v).mulVec x ⬝ᵥ (sym v).mulVec x
            = (sym v).mulVec x ᵥ* (sym v) ⬝ᵥ x := Matrix.dotProduct_mulVec _ _ _
          _ = ((sym v).transpose.mulVec ((sym v).mulVec x)) ⬝ᵥ x := by rw [← Matrix.mulVec_transpose]
          _ = ((sym v).mulVec ((sym v).mulVec x)) ⬝ᵥ x := by
              rw [show (sym v).transpose = sym v from hM]
          _ = x ⬝ᵥ (sym v * sym v).mulVec x := by rw [dotProduct_comm, Matrix.mulVec_mulVec]
          _ = ∑ i : Fin n, hM.eigenvalues i ^ 2 * ((star U).mulVec x i) ^ 2 := by
              rw [hsq, hquad_diag]
      have hx_norm : ∀ x : Fin n → ℝ,
          x ⬝ᵥ x = ∑ i : Fin n, ((star U).mulVec x i) ^ 2 := by
        intro x
        have := hquad_diag (fun _ => (1 : ℝ)) x
        rw [Matrix.diagonal_one, Matrix.mul_one, hU2, Matrix.one_mulVec] at this
        simpa using this
      constructor
      · intro hv i
        have h := hv (U.mulVec (Pi.single i 1))
        rw [hdot, hx_norm, Matrix.mulVec_mulVec, hU1, Matrix.one_mulVec] at h
        simpa [Pi.single_apply] using h
      · intro hle x
        rw [hdot, hx_norm]
        exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg ((star U).mulVec x i), hle i]
    rw [hnorm]
    exact ⟨fun h => ⟨fun i => by nlinarith [h i], fun i => by nlinarith [h i]⟩,
      fun ⟨h1, h2⟩ i => by nlinarith [h1 i, h2 i]⟩
  rw [hiff]
  constructor
  · intro ⟨h1, h2⟩
    refine ⟨(2 : ℝ)⁻¹ • (v + oneVec n), ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · rw [sym_smul, sym_add, sym_oneVec, add_comm]
        exact h1.smul (by norm_num)
      · have hrew : 1 - sym ((2 : ℝ)⁻¹ • (v + oneVec n)) = (2 : ℝ)⁻¹ • (1 - sym v) := by
          rw [sym_smul, sym_add, sym_oneVec]; ext i j; simp; ring
        rw [hrew]
        exact h2.smul (by norm_num)
    · ext s; simp
  · rintro ⟨w, ⟨hw1, hw2⟩, rfl⟩
    constructor
    · have hrew : 1 + sym ((2 : ℝ) • w - oneVec n) = (2 : ℝ) • sym w := by
        rw [sym_sub, sym_smul, sym_oneVec]; ext i j; simp
      rw [hrew]
      exact hw1.smul (by norm_num)
    · have hrew : 1 - sym ((2 : ℝ) • w - oneVec n) = (2 : ℝ) • (1 - sym w) := by
        rw [sym_sub, sym_smul, sym_oneVec]; ext i j; simp; ring
      rw [hrew]
      exact hw2.smul (by norm_num)

private lemma volume_P_closed_eq_P_open (n : ℕ) : volume (P_closed n) = volume (P_open n) := by
  have hsub : P_open n ⊆ P_closed n := fun w ⟨h1, h2⟩ => ⟨h1.posSemidef, h2.posSemidef⟩
  apply le_antisymm _ (measure_mono hsub)
  have hlt : volume (P_closed n) ≠ ⊤ := by
    have hbdd : P_closed n ⊆ Set.pi Set.univ fun _ => Set.Icc (-1 : ℝ) 1 := by
      intro w ⟨hw1, hw2⟩ s _
      have hw1' := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hw1).2
      have hw2' := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hw2).2
      refine Sym2.ind (fun i j => ?_) s
      have hdiag : ∀ k : Fin n, 0 ≤ w s(k, k) ∧ w s(k, k) ≤ 1 := by
        intro k
        have h1 := hw1' (Pi.single k 1)
        have h2 := hw2' (Pi.single k 1)
        simp only [star_trivial, dotProduct, Matrix.mulVec, sym, Matrix.sub_apply,
          Matrix.one_apply, Pi.single_apply, ite_mul, one_mul, zero_mul,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h1 h2
        exact ⟨h1, by linarith⟩
      by_cases hij : i = j
      · subst hij; exact ⟨by linarith [(hdiag i).1], (hdiag i).2⟩
      · have h1 := hw1' (Pi.single i 1 + Pi.single j 1)
        have h2 := hw1' (Pi.single i 1 - Pi.single j 1)
        have hcalc : ∀ sgn : ℝ, sgn ^ 2 = 1 →
            (Pi.single i (1 : ℝ) + sgn • Pi.single j 1) ⬝ᵥ
              (sym w).mulVec (Pi.single i 1 + sgn • Pi.single j 1) =
            w s(i, i) + w s(j, j) + 2 * sgn * w s(i, j) := by
          intro sgn hsgn
          simp only [dotProduct, Matrix.mulVec, sym, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Pi.single_apply, add_mul, mul_add, Finset.sum_add_distrib,
            ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
            Sym2.eq_swap (a := j) (b := i)]
          linear_combination w s(j, j) * hsgn
        have hp : 0 ≤ w s(i, i) + w s(j, j) + 2 * w s(i, j) := by
          have h := hcalc 1 (by norm_num)
          simp only [one_smul, mul_one] at h
          rw [star_trivial] at h1
          linarith
        have hm : 0 ≤ w s(i, i) + w s(j, j) - 2 * w s(i, j) := by
          have h := hcalc (-1) (by norm_num)
          have heq : Pi.single i (1 : ℝ) + (-1 : ℝ) • Pi.single j 1 = Pi.single i 1 - Pi.single j 1 := by
            ext k; simp; ring
          rw [heq] at h
          rw [star_trivial] at h2
          linarith
        exact ⟨by linarith [(hdiag i).2, (hdiag j).2], by linarith [(hdiag i).2, (hdiag j).2]⟩
    have hvol_box : volume (Set.pi Set.univ fun _ : Sym2 (Fin n) => Set.Icc (-1 : ℝ) 1) < ⊤ := by
      rw [volume_pi, Measure.pi_pi]
      exact ENNReal.prod_lt_top fun _ _ => by simp [Real.volume_Icc]
    exact (lt_of_le_of_lt (measure_mono hbdd) hvol_box).ne
  have hbound : ∀ ε : ℝ, 0 < ε → ε < 1 →
      ENNReal.ofReal ((1 - ε) ^ Nat.choose (n + 1) 2) * volume (P_closed n) ≤ volume (P_open n) := by
    intro ε hε0 hε1
    let T : (Sym2 (Fin n) → ℝ) → (Sym2 (Fin n) → ℝ) := fun w => (1 - ε) • w + (ε / 2) • oneVec n
    have hsubT : T '' P_closed n ⊆ P_open n := by
      rintro _ ⟨w, ⟨hw1, hw2⟩, rfl⟩
      have hposI : ((ε / 2) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := by
        rw [Matrix.posDef_iff_dotProduct_mulVec]
        refine ⟨by simp, fun x hx => ?_⟩
        rw [star_trivial, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.one_mulVec]
        have hxx : 0 < x ⬝ᵥ x := by
          have hnn : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg _
          refine lt_of_le_of_ne hnn fun heq => hx ?_
          funext i
          have hle : x i * x i ≤ x ⬝ᵥ x :=
            Finset.single_le_sum (f := fun j => x j * x j)
              (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
          exact mul_self_eq_zero.mp (le_antisymm (heq ▸ hle) (mul_self_nonneg _))
        exact mul_pos (by linarith) hxx
      constructor
      · have hrew : sym (T w) = (ε / 2) • 1 + (1 - ε) • sym w := by
          simp [T, sym_add, sym_smul, sym_oneVec, add_comm]
        rw [hrew]
        exact hposI.add_posSemidef (hw1.smul (by linarith))
      · have hrew : 1 - sym (T w) = (ε / 2) • 1 + (1 - ε) • (1 - sym w) := by
          simp [T, sym_add, sym_smul, sym_oneVec]; ext i j; simp; ring
        rw [hrew]
        exact hposI.add_posSemidef (hw2.smul (by linarith))
    have hvolT : volume (T '' P_closed n) =
        ENNReal.ofReal ((1 - ε) ^ Nat.choose (n + 1) 2) * volume (P_closed n) := by
      have himg : T '' P_closed n = (fun x => (ε / 2) • oneVec n + x) '' ((1 - ε) • P_closed n) := by
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨(1 - ε) • x, Set.smul_mem_smul_set hx, by simp [T, add_comm]⟩
        · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
          exact ⟨x, hx, by simp [T, add_comm]⟩
      rw [himg, measure_image_add_left_eq volume,
        Measure.addHaar_smul, Module.finrank_pi, Sym2.card, Fintype.card_fin,
        abs_of_pos (pow_pos (by linarith : 0 < 1 - ε) _)]
    rw [← hvolT]
    exact measure_mono hsubT
  have htend : Tendsto (fun m : ℕ =>
      ENNReal.ofReal ((1 - (1 / ((m : ℝ) + 2))) ^ Nat.choose (n + 1) 2) * volume (P_closed n))
      atTop (𝓝 (volume (P_closed n))) := by
    have h1 : Tendsto (fun m : ℕ => ((1 : ℝ) - (1 : ℝ) / ((m : ℝ) + 2)) ^ Nat.choose (n + 1) 2)
        atTop (𝓝 (((1 : ℝ) - 0) ^ Nat.choose (n + 1) 2)) := by
      refine Tendsto.pow ?_ _
      refine tendsto_const_nhds.sub ?_
      have hsub := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      have heq : (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 2)) =
          (fun m : ℕ => (1 : ℝ) / (((m + 1 : ℕ) : ℝ) + 1)) := by
        funext m; push_cast; ring
      rw [heq]
      exact hsub
    simp only [sub_zero, one_pow] at h1
    have h2 : Tendsto (fun m : ℕ =>
        ENNReal.ofReal (((1 : ℝ) - (1 : ℝ) / ((m : ℝ) + 2)) ^ Nat.choose (n + 1) 2)) atTop (𝓝 1) := by
      have := ENNReal.continuous_ofReal.continuousAt.tendsto.comp h1
      simpa [Function.comp_def] using this
    have := ENNReal.Tendsto.mul_const h2 (Or.inr hlt)
    simpa [one_mul] using this
  exact le_of_tendsto' htend fun m =>
    hbound (1 / ((m : ℝ) + 2)) (by positivity) (by rw [div_lt_one (by positivity)]; linarith)

end OMA.P_mo_362150_c3

theorem OMA.solution : type_of% @OMA.S_mo_362150_c3.main := by
  intro n
  rw [OMA.P_mo_362150_c3.H_eq_image_P_closed n]
  open scoped Pointwise in
  have himg : (fun w => (2 : ℝ) • w - OMA.P_mo_362150_c3.oneVec n) '' OMA.P_mo_362150_c3.P_closed n =
      (fun y => -OMA.P_mo_362150_c3.oneVec n + y) '' ((2 : ℝ) • OMA.P_mo_362150_c3.P_closed n) := by
    ext v
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(2 : ℝ) • x, Set.smul_mem_smul_set hx, by simp [sub_eq_add_neg, add_comm]⟩
    · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, by simp [sub_eq_add_neg, add_comm]⟩
  rw [himg, OMA.P_mo_362150_c3.measure_image_add_left_eq MeasureTheory.volume,
    MeasureTheory.Measure.addHaar_smul,
    Module.finrank_pi, Sym2.card, Fintype.card_fin,
    abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 2) _),
    OMA.P_mo_362150_c3.volume_P_closed_eq_P_open n]
  have hvol_open : MeasureTheory.volume (OMA.P_mo_362150_c3.P_open n) = OMA.P_mo_362150_c3.I n 0 0 := by
    unfold OMA.P_mo_362150_c3.I
    simp
  rw [hvol_open, OMA.P_mo_362150_c3.I_eq n 0 0 le_rfl le_rfl,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  simp only [zero_add, sq]
  ring
