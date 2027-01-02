import OMAStatements.S_mo_466167_c2
import Mathlib

namespace P466167
open OMA.S_mo_466167_c2 MeasureTheory ProbabilityTheory

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d J : ℕ}
  {D : EuclideanSpace ℝ ι →ₗ[ℝ] (ι → EuclideanSpace ℝ (Fin d))}
  {g₁ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {t : ℝ}

lemma drift_inner (x y : EuclideanSpace ℝ ι) :
    inner ℝ (drift D g₁ t x) y = -∑ i, g₁ t (D x i) * inner ℝ (D x i) (D y i) := by
  have hD i : D y i = ∑ l, y l • D (EuclideanSpace.single l 1) i := by
    conv_lhs => rw [← (EuclideanSpace.basisFun ι ℝ).sum_repr y]
    simp
  simp [drift, PiLp.inner_apply, hD, inner_sum, inner_smul_left, inner_smul_right, Finset.mul_sum]
  rw [Finset.sum_comm]
  congr! 3
  ring

lemma drift_sq {M L : ℝ} (hM : ∀ z, |g₁ t z| ≤ M) (hL : ∀ y, ∑ i, ‖D y i‖ ^ 2 ≤ L * ‖y‖ ^ 2)
    (x : EuclideanSpace ℝ ι) : ‖drift D g₁ t x‖ ^ 2 ≤ M ^ 2 * L * ∑ i, ‖D x i‖ ^ 2 := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  set S := ∑ i, ‖D x i‖ ^ 2 with hS
  have hS0 : 0 ≤ S := by positivity
  set b := drift D g₁ t x with hb
  have h1 : ‖b‖ ^ 2 ≤ M * ∑ i, ‖D x i‖ * ‖D b i‖ := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => rw [hb, drift_inner]
    rw [← hb, ← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => (le_abs_self _).trans ?_
    rw [abs_neg, abs_mul]
    exact mul_le_mul (hM _) (abs_real_inner_le_norm _ _) (abs_nonneg _) hM0
  have h3 : (‖b‖ ^ 2) ^ 2 ≤ M ^ 2 * (S * (L * ‖b‖ ^ 2)) := by
    refine (pow_le_pow_left₀ (by positivity) h1 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left ((Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
      (mul_le_mul_of_nonneg_left (hL b) hS0)) (sq_nonneg _)
  rcases (sq_nonneg ‖b‖).eq_or_lt with h0 | h0
  · rw [← h0, mul_assoc]
    rcases le_total 0 L with h | h
    · exact mul_nonneg (sq_nonneg _) (mul_nonneg h hS0)
    · simp [show S = 0 from le_antisymm ((hL x).trans (mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg _))) hS0]
  · exact le_of_mul_le_mul_right (by linear_combination h3) h0

lemma step {Ω : Type} {m m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {u v : Ω → ℝ} (hu : Measurable[m] u) (hv : Measurable[m] v) (u2 : MemLp u 2 P) (v2 : MemLp v 2 P)
    {η : Ω → Fin J → ℝ} (hi : Indep m (MeasurableSpace.comap η inferInstance) P)
    (h2 : ∀ j, MemLp (fun ω => η ω j) 2 P ∧ ∫ ω, η ω j ∂P = 0)
    (hc : ∀ i j, ∫ ω, η ω i * η ω j ∂P = if i = j then 1 else 0) (a : Fin J → ℝ) :
    Integrable (fun ω => (u ω + v ω * ∑ j, a j * η ω j) ^ 2) P ∧
    ∫ ω, (u ω + v ω * ∑ j, a j * η ω j) ^ 2 ∂P = ∫ ω, u ω ^ 2 + (∑ j, a j ^ 2) * v ω ^ 2 ∂P := by
  have Z : MemLp (fun ω => ∑ j, a j * η ω j) 2 P := memLp_finsetSum _ fun j _ => (h2 j).1.const_mul _
  have I (f : Ω → ℝ) (hf : Measurable[m] f) (g : (Fin J → ℝ) → ℝ) (hg : Measurable g) :
      IndepFun f (g ∘ η) P :=
    (show IndepFun f η P from indep_of_indep_of_le_left hi hf.comap_le).comp measurable_id hg
  have I1 := I _ (hu.mul hv) (fun w => ∑ j, a j * w j) (by fun_prop)
  have I2 := I _ (hv.pow_const 2) (fun w => (∑ j, a j * w j) ^ 2) (by fun_prop)
  have A1 := I1.integrable_mul (u2.integrable_mul v2) (Z.integrable one_le_two)
  have B1 := I2.integrable_mul v2.integrable_sq Z.integrable_sq
  have A2 : ∫ ω, u ω * v ω * ∑ j, a j * η ω j ∂P = 0 := by
    refine (I1.integral_fun_mul_eq_mul_integral (u2.integrable_mul v2).1 Z.1).trans ?_
    dsimp only [Function.comp_def]
    rw [integral_finsetSum _ fun j _ => ((h2 j).1.integrable one_le_two).const_mul _]
    simp [integral_const_mul, (h2 _).2]
  have B2 : ∫ ω, v ω ^ 2 * (∑ j, a j * η ω j) ^ 2 ∂P = (∫ ω, v ω ^ 2 ∂P) * ∑ j, a j ^ 2 := by
    refine (I2.integral_fun_mul_eq_mul_integral v2.integrable_sq.1 Z.integrable_sq.1).trans ?_
    have K j l : Integrable (fun ω => a j * a l * (η ω j * η ω l)) P :=
      ((h2 j).1.integrable_mul (h2 l).1).const_mul _
    have e ω : (∑ j, a j * η ω j) ^ 2 = ∑ j, ∑ l, a j * a l * (η ω j * η ω l) := by
      rw [pow_two, Finset.sum_mul_sum]
      congr! 2
      ring
    simp only [Function.comp_def, e]
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ => K j l]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun l _ => K j l]
    simp [integral_const_mul, hc, pow_two]
  have e ω : (u ω + v ω * ∑ j, a j * η ω j) ^ 2 = u ω ^ 2 + 2 * (u ω * v ω * ∑ j, a j * η ω j) +
      v ω ^ 2 * (∑ j, a j * η ω j) ^ 2 := by ring
  have A3 := A1.const_mul 2
  have C := u2.integrable_sq.add A3
  simp only [e]
  refine ⟨C.add B1, (integral_add C B1).trans ?_⟩
  rw [integral_add u2.integrable_sq (v2.integrable_sq.const_mul _), integral_const_mul]
  refine (congr_arg₂ _ (integral_add u2.integrable_sq A3) B2).trans ?_
  simp only [integral_const_mul, Pi.mul_apply, Function.comp_apply, A2]
  ring

end P466167

open P466167 OMA.S_mo_466167_c2 MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_466167_c2.main := by
  intro Ω m0 P _ ι _ _ d J D g₁ g₂ q e h ν M A B K L ℱ ξ X hh hν hA hB hq hg hb hX0 hX02 hξ h2 hc hrec
  have hM t z : |g₁ t z| ≤ M := (abs_of_nonneg (hν.trans (hb t z).1)).trans_le (hb t z).2.1
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 0)
  have hD := D.continuous_of_finiteDimensional.measurable
  have hdm t : Measurable (drift D g₁ t) := by
    have := (hg t).1
    unfold drift; fun_prop
  have hXm : ∀ k, Measurable[ℱ k] (X k) := by
    intro k
    induction k with
    | zero => exact hX0
    | succ k ih =>
      have := ih.mono (ℱ.mono k.le_succ) le_rfl
      have := (hξ k).1
      have := (hg (k * h)).2
      rw [funext (hrec k)]
      unfold sig; fun_prop
  have hXm' k : Measurable (X k) := (hXm k).mono (ℱ.le k) le_rfl
  set D' := D.toContinuousLinearMap
  have hDi z i : ‖D z i‖ ^ 2 ≤ ‖D'‖ ^ 2 * ‖z‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm (D z) i).trans (D'.le_opNorm z)) 2
  set C := Fintype.card ι * ‖D'‖ ^ 2 with hC
  have hL0 z : ∑ i, ‖D z i‖ ^ 2 ≤ C * ‖z‖ ^ 2 :=
    (Finset.sum_le_card_nsmul _ _ _ fun i _ => hDi z i).trans_eq (by simp [hC, mul_assoc])
  have Y2 k (hk : MemLp (X k) 2 P) : MemLp (fun ω => X k ω + h • drift D g₁ (k * h) (X k ω)) 2 P := by
    refine hk.add ((hk.of_le_mul (c := M * C) ((hdm _).comp (hXm' k)).aestronglyMeasurable
      (.of_forall fun ω => ?_)).const_smul h)
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ((drift_sq (hM _) hL0 _).trans ?_)
    exact (mul_le_mul_of_nonneg_left (hL0 _) (by positivity)).trans_eq (by ring)
  have V k (hk : MemLp (X k) 2 P) i : MemLp (fun ω => g₂ (k * h) (D (X k ω) i)) 2 P := by
    have := (hg (k * h)).2
    have := hXm' k
    have hf : AEStronglyMeasurable (fun ω => g₂ (k * h) (D (X k ω) i)) P :=
      (by fun_prop : Measurable _).aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq hf).2 <|
      (((hk.integrable_norm_pow two_ne_zero).const_mul (B * ‖D'‖ ^ 2)).add (integrable_const A)).mono'
      (hf.pow 2) (.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply]
    linarith [(hb (k * h) (D (X k ω) i)).2.2, mul_le_mul_of_nonneg_left (hDi (X k ω) i) hB]
  have key k (hk : MemLp (X k) 2 P) i : Integrable (fun ω => X (k + 1) ω i ^ 2) P ∧
      ∫ ω, X (k + 1) ω i ^ 2 ∂P = ∫ ω, (X k ω + h • drift D g₁ (k * h) (X k ω)) i ^ 2 +
        h * (∑ j, q j * e j i ^ 2) * g₂ (k * h) (D (X k ω) i) ^ 2 ∂P := by
    have e1 ω : X (k + 1) ω i = (X k ω + h • drift D g₁ (k * h) (X k ω)) i +
        g₂ (k * h) (D (X k ω) i) * ∑ j, √(h * q j) * e j i * ξ k ω j := by
      simp [hrec, sig, mul_right_comm]
    have e2 : h * ∑ j, q j * e j i ^ 2 = ∑ j, (√(h * q j) * e j i) ^ 2 := by
      simp only [mul_pow, Real.sq_sqrt (mul_nonneg hh.le (hq _)), Finset.mul_sum, mul_assoc]
    simp only [e1, e2]
    have := hXm k
    have := (hg (k * h)).2
    exact step (m := ℱ k) (by fun_prop) (by fun_prop) ((Y2 k hk).eval_piLp i) (V k hk i) (hξ k).2
      (h2 k) (hc k) _
  have hX : ∀ k, MemLp (X k) 2 P := by
    intro k
    induction k with
    | zero => exact (memLp_two_iff_integrable_sq_norm (hXm' 0).aestronglyMeasurable).2 hX02
    | succ k ih =>
      refine (memLp_two_iff_integrable_sq_norm (hXm' _).aestronglyMeasurable).2 ?_
      simp only [EuclideanSpace.real_norm_sq_eq]
      exact integrable_finsetSum _ fun i _ => (key k ih i).1
  have E k : ∫ ω, ‖X (k + 1) ω‖ ^ 2 ∂P = ∫ ω, ‖X k ω + h • drift D g₁ (k * h) (X k ω)‖ ^ 2 +
      ∑ i, h * (∑ j, q j * e j i ^ 2) * g₂ (k * h) (D (X k ω) i) ^ 2 ∂P := by
    simp only [EuclideanSpace.real_norm_sq_eq, ← Finset.sum_add_distrib]
    rw [integral_finsetSum _ fun i _ => (key k (hX k) i).1, integral_finsetSum]
    · exact Finset.sum_congr rfl fun i _ => (key k (hX k) i).2
    · exact fun i _ => ((Y2 k (hX k)).eval_piLp i).integrable_sq.add ((V k (hX k) i).integrable_sq.const_mul _)
  refine ⟨fun k => ⟨(hX k).integrable_norm_pow two_ne_zero, ?_⟩, fun hK hL hcfl k => ?_⟩
  · have i1 := (Y2 k (hX k)).integrable_norm_pow two_ne_zero
    have i2 i := (V k (hX k) i).integrable_sq
    have s j : ∫ ω, ‖sig D g₂ (k * h) (X k ω) (e j)‖ ^ 2 ∂P =
        ∑ i, e j i ^ 2 * ∫ ω, g₂ (k * h) (D (X k ω) i) ^ 2 ∂P := by
      simp only [← integral_const_mul]
      rw [← integral_finsetSum _ fun i _ => (i2 i).const_mul _]
      simp only [sig, EuclideanSpace.real_norm_sq_eq, mul_pow, mul_comm]
    rw [E, integral_add i1 (integrable_finsetSum _ fun i _ => (i2 i).const_mul _),
      integral_finsetSum _ fun i _ => (i2 i).const_mul _]
    simp only [integral_const_mul]
    simp only [s, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    congr! 3
    ring
  · induction k with
    | zero => simp
    | succ k ih =>
      have i1 := (Y2 k (hX k)).integrable_norm_pow two_ne_zero
      have i2 := integrable_finsetSum Finset.univ fun i _ =>
        (V k (hX k) i).integrable_sq.const_mul (h * ∑ j, q j * e j i ^ 2)
      have i3 := (hX k).integrable_norm_pow two_ne_zero
      have key : ∫ ω, ‖X (k + 1) ω‖ ^ 2 ∂P ≤ ∫ ω, ‖X k ω‖ ^ 2 + h * K * A * Fintype.card ι ∂P := by
        rw [E]
        refine integral_mono (i1.add i2) (i3.add (integrable_const _)) fun ω => ?_
        set z := X k ω
        have a2 : inner ℝ (drift D g₁ (k * h) z) z ≤ -(ν * ∑ i, ‖D z i‖ ^ 2) := by
          rw [drift_inner, Finset.mul_sum]
          refine neg_le_neg (Finset.sum_le_sum fun i _ => ?_)
          rw [real_inner_self_eq_norm_sq]
          exact mul_le_mul_of_nonneg_right (hb _ _).1 (sq_nonneg _)
        have a4 : ∑ i, h * (∑ j, q j * e j i ^ 2) * g₂ (k * h) (D z i) ^ 2 ≤
            ∑ i, h * K * (A + B * ‖D z i‖ ^ 2) :=
          Finset.sum_le_sum fun i _ => mul_le_mul (mul_le_mul_of_nonneg_left (hK i) hh.le) (hb _ _).2.2
            (sq_nonneg _) (mul_nonneg hh.le ((Finset.sum_nonneg fun j _ =>
              mul_nonneg (hq j) (sq_nonneg _)).trans (hK i)))
        simp [← Finset.mul_sum, Finset.sum_add_distrib] at a4
        have a5 := mul_le_mul_of_nonneg_left (drift_sq (hM (k * h)) hL z) (sq_nonneg h)
        have a6 := mul_le_mul_of_nonneg_left a2 (by positivity : 0 ≤ 2 * h)
        have a7 := mul_le_mul_of_nonneg_right hcfl
          (mul_nonneg hh.le (by positivity : 0 ≤ ∑ i, ‖D z i‖ ^ 2))
        simp [norm_add_sq_real, real_inner_comm _ z, real_inner_smul_left, norm_smul, mul_pow]
        linarith
      simp [integral_add i3 (integrable_const _)] at key ⊢
      linarith
