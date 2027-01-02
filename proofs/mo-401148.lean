import OMAStatements.S_mo_401148
import Mathlib

namespace OMA.P_mo_401148

open Real intervalIntegral Set MeasureTheory

noncomputable section

variable (c x : ℝ)

def e : ℝ := 1 / 2 + (2 * (1 + c ^ 2))⁻¹ / 3
def g : ℝ := arctan (c * x) / (2 * c) + 3 / 2 * x - e c * x ^ 3
def g1 : ℝ := (2 * (1 + (c * x) ^ 2))⁻¹ + 3 / 2 - 3 * e c * x ^ 2
def k : ℝ := c ^ 2 / (1 + (c * x) ^ 2) ^ 2 + 6 * e c
def q0 : ℝ := x * k c x / g c x

lemma k_pos : 0 < k c x := by unfold k e; positivity

lemma cont_k : Continuous (k c) := by
  unfold k
  exact (continuous_const.div (by fun_prop) fun x => by positivity).add continuous_const

lemma hg (hc : 0 < c) : HasDerivAt (g c) (g1 c x) x := by
  refine (((((hasDerivAt_id x).const_mul c).arctan.div_const (2 * c)).add
    ((hasDerivAt_id x).const_mul (3 / 2))).sub
    ((hasDerivAt_pow 3 x).const_mul (e c))).congr_deriv ?_
  simp [g1]
  field_simp

lemma hg1 : HasDerivAt (g1 c) (-(x * k c x)) x := by
  refine ((((((((hasDerivAt_id x).const_mul c).pow 2).const_add 1).const_mul 2).inv
    (by positivity : 2 * (1 + (c * x) ^ 2) ≠ 0)).add_const (3 / 2)).sub
    ((hasDerivAt_pow 2 x).const_mul (3 * e c))).congr_deriv ?_
  simp [k]
  field_simp
  ring

lemma g_bounds (hc : 0 < c) (h0 : 0 ≤ x) (h1 : x ≤ 1) : 5 / 6 * x ≤ g c x ∧ g c x ≤ 2 * x := by
  have ha0 : 0 ≤ arctan (c * x) / (2 * c) :=
    div_nonneg (arctan_nonneg.2 (by positivity)) (by positivity)
  have ha1 : arctan (c * x) / (2 * c) ≤ x / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [(le_tan (arctan_nonneg.2 (by positivity : 0 ≤ c * x))
      (arctan_lt_pi_div_two _)).trans_eq (tan_arctan _)]
  have he : e c ≤ 2 / 3 := by
    have : (2 * (1 + c ^ 2))⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos (by nlinarith)
    unfold e
    linarith
  have h2 : e c * x ^ 3 ≤ 2 / 3 * x :=
    mul_le_mul he (pow_le_of_le_one h0 h1 three_ne_zero) (by positivity) (by norm_num)
  have h3 : 0 ≤ e c * x ^ 3 := mul_nonneg (by unfold e; positivity) (by positivity)
  unfold g
  constructor <;> linarith

lemma q0_mul_g (hc : 0 < c) (h0 : 0 ≤ x) (h1 : x ≤ 1) : q0 c x * g c x = x * k c x :=
  div_mul_cancel_of_imp fun h => by
    have : x = 0 := by linarith [(g_bounds c x hc h0 h1).1]
    simp [this]

end

end OMA.P_mo_401148

section
open Real intervalIntegral Set MeasureTheory OMA.P_mo_401148

theorem OMA.solution : type_of% @OMA.S_mo_401148.main :=
  fun ⟨C, hC⟩ => by
    obtain ⟨c, hcC⟩ : ∃ c : ℝ, c = 50 * C ^ 2 + 1 := ⟨_, rfl⟩
    have hc1 : 1 ≤ c := by nlinarith
    have hc : 0 < c := by linarith
    have hq0nn : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ q0 c x := fun x hx =>
      div_nonneg (mul_nonneg hx.1 (k_pos c x).le)
        (by linarith [(g_bounds c x hc hx.1 hx.2).1, hx.1])
    have hq0int : ∀ b ∈ Icc (0:ℝ) 1, IntervalIntegrable (q0 c) volume 0 b := fun b hb => by
      refine (((cont_k c).intervalIntegrable 0 b).const_mul 2).mono_fun'
        (by unfold q0 g k; fun_prop : Measurable (q0 c)).aestronglyMeasurable
        ((ae_restrict_mem measurableSet_uIoc).mono fun x hx => ?_)
      rw [uIoc_of_le hb.1] at hx
      have h := (g_bounds c x hc hx.1.le (hx.2.trans hb.2)).1
      show ‖q0 c x‖ ≤ 2 * k c x
      rw [norm_of_nonneg (hq0nn x ⟨hx.1.le, hx.2.trans hb.2⟩)]
      exact (div_le_iff₀ (by linarith [hx.1])).2
        (by nlinarith [mul_le_mul_of_nonneg_left h (k_pos c x).le, mul_pos hx.1 (k_pos c x)])
    have hq1 := hq0int 1 (right_mem_Icc.2 zero_le_one)
    obtain ⟨I, hI⟩ : ∃ I : ℝ, I = ∫ x in (0:ℝ)..1, q0 c x := ⟨_, rfl⟩
    have hIlb : c / 8 ≤ I := by
      have hb : 1 / c ∈ Icc (0:ℝ) 1 := ⟨by positivity, (div_le_one hc).2 hc1⟩
      have h1 := integral_mono_on_of_le_Ioo hb.1
        (intervalIntegrable_const (c := c ^ 2 / 8)) (hq0int _ hb) fun x hx => by
        have h : c * x ≤ 1 := by linarith [(lt_div_iff₀ hc).1 hx.2]
        have hk : c ^ 2 / 4 ≤ k c x := by
          have : c ^ 2 / 4 ≤ c ^ 2 / (1 + (c * x) ^ 2) ^ 2 := by
            apply div_le_div_of_nonneg_left (sq_nonneg c) (by positivity)
            have : (c * x) ^ 2 ≤ 1 := pow_le_one₀ (mul_nonneg hc.le hx.1.le) h
            exact (pow_le_pow_left₀ (by positivity) (by linarith : 1 + (c * x) ^ 2 ≤ 2) 2).trans
              (by norm_num)
          unfold k e
          linarith [(by positivity : (0:ℝ) ≤ (2 * (1 + c ^ 2))⁻¹)]
        have h3 := g_bounds c x hc hx.1.le (hx.2.le.trans hb.2)
        rw [q0, le_div_iff₀ (by linarith [hx.1])]
        nlinarith [mul_le_mul_of_nonneg_left hk hx.1.le,
          mul_le_mul_of_nonneg_left h3.2 (by positivity : (0:ℝ) ≤ c ^ 2 / 8)]
      have h2 := integral_mono_interval le_rfl hb.1 hb.2
        ((ae_restrict_mem measurableSet_Ioc).mono fun x hx => hq0nn x ⟨hx.1.le, hx.2⟩) hq1
      rw [hI]
      refine le_trans (le_of_eq ?_) (h1.trans h2)
      simp
      field_simp
    have hIpos : 0 < I := by linarith
    have hcN : Continuous (fun x => g c x * (x * k c x)) :=
      (continuous_iff_continuousAt.2 fun x => (hg c x hc).continuousAt).mul
        (continuous_id.mul (cont_k c))
    obtain ⟨N, hN⟩ : ∃ N : ℝ, N = ∫ x in (0:ℝ)..1, g c x * (x * k c x) := ⟨_, rfl⟩
    have hNpos : 0 < N := by
      rw [hN]
      refine intervalIntegral_pos_of_pos_on (hcN.intervalIntegrable 0 1) (fun x hx => ?_)
        zero_lt_one
      have := (g_bounds c x hc hx.1.le hx.2.le).1
      exact mul_pos (by linarith [hx.1]) (mul_pos hx.1 (k_pos c x))
    have hxk : IntervalIntegrable (fun x => x * k c x) volume 0 1 :=
      (continuous_id.mul (cont_k c)).intervalIntegrable 0 1
    have g1_one : g1 c 1 = 0 := by unfold g1 e; ring
    have hN4 : N ≤ 4 := by
      have h1 := integral_mono_on zero_le_one (hcN.intervalIntegrable 0 1) (hxk.const_mul 2)
        fun x hx => mul_le_mul_of_nonneg_right
          (by linarith [(g_bounds c x hc hx.1 hx.2).2, hx.2] : g c x ≤ 2)
          (mul_nonneg hx.1 (k_pos c x).le)
      rw [intervalIntegral.integral_const_mul, integral_eq_sub_of_hasDerivAt
        (fun x _ => (hg1 c x).neg.congr_deriv (neg_neg _)) hxk, ← hN] at h1
      simp only [Pi.neg_apply, g1_one] at h1
      norm_num [g1] at h1
      linarith
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s = √(I / N) := ⟨_, rfl⟩
    have hs2 : s ^ 2 = I / N := by rw [hs, sq_sqrt (by positivity)]
    have key := hC (fun x => q0 c x / I) (fun x => s * g c x) (fun x => s * g1 c x)
      (fun x => s * -(x * k c x)) (1 / I)
      (fun x hx => div_nonneg (hq0nn x hx) hIpos.le) (hq1.div_const I)
      (by rw [intervalIntegral.integral_div, ← hI, div_self hIpos.ne']) (by positivity)
      (fun x _ => ((hg c x hc).const_mul s).hasDerivWithinAt)
      (fun x _ => ((hg1 c x).const_mul s).hasDerivWithinAt)
      (fun x hx => by
        simp only [← q0_mul_g c x hc hx.1 hx.2]
        ring)
      (by simp [g])
      (by
        have h : EqOn (fun x => x * (s * g c x) * (q0 c x / I))
            (fun x => s / I * (x * (x * k c x))) (uIcc 0 1) := fun x hx => by
          rw [uIcc_of_le zero_le_one] at hx
          simp only [← q0_mul_g c x hc hx.1 hx.2]
          ring
        have hd : ∀ x ∈ uIcc (0:ℝ) 1,
            HasDerivAt (fun y => g c y - y * g1 c y) (x * (x * k c x)) x := fun x _ =>
          ((hg c x hc).sub ((hasDerivAt_id x).mul (hg1 c x))).congr_deriv (by simp)
        rw [integral_congr h, intervalIntegral.integral_const_mul, integral_eq_sub_of_hasDerivAt hd
          ((continuous_id.mul (continuous_id.mul (cont_k c))).intervalIntegrable 0 1), g1_one]
        simp [g]
        ring)
      (by
        have h : EqOn (fun x => (s * g c x) ^ 2 * (q0 c x / I))
            (fun x => s ^ 2 / I * (g c x * (x * k c x))) (uIcc 0 1) := fun x hx => by
          rw [uIcc_of_le zero_le_one] at hx
          simp only [← q0_mul_g c x hc hx.1 hx.2]
          ring
        rw [integral_congr h, intervalIntegral.integral_const_mul, ← hN, hs2]
        field_simp)
      1 ⟨zero_le_one, le_rfl⟩
    have h1 := pow_le_pow_left₀ (abs_nonneg _) key 2
    rw [sq_abs, mul_pow, hs2, div_mul_eq_mul_div, div_le_iff₀ hNpos] at h1
    have h5 := (g_bounds c 1 hc zero_le_one le_rfl).1
    nlinarith [mul_le_mul hIlb (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 5 / 6)
        (by linarith : 5 / 6 ≤ g c 1) 2) (by positivity) hIpos.le,
      mul_le_mul_of_nonneg_left hN4 (sq_nonneg C), sq_nonneg C]

end
