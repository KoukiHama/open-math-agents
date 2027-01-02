import OMAStatements.S_mo_409380
import Mathlib

/-!
Disproof of MathOverflow #409380 (`OMA.S_mo_409380.main`).

Counterexample: the lacunary power series `f(z) = ∑' k : ℕ, z ^ (2 ^ k)` on the open unit disc.
1. `f` is holomorphic on `Metric.ball 0 1` by uniform convergence on every smaller open ball.
2. For `1 / 2 ≤ ‖z‖ < 1`, splitting the sum at `n + 1`, where `2 ^ n ≤ (1 - ‖z‖)⁻¹ < 2 ^ (n + 1)`,
   yields `‖f z‖ ≤ 5 * Real.log (1 / (1 - ‖z‖))`.
3. Isolating the `2 ^ K`-th Fourier mode of `g_{1 - r₁} - g_{1 - r₂}` gives the single-mode Bessel
   lower bound `2 * π * (r₁ ^ (2 ^ K) - r₂ ^ (2 ^ K)) ^ 2 ≤ ∫ ‖g_{1 - r₁} - g_{1 - r₂}‖ ^ 2`.
4. Given any `η ∈ (0, 1)`, choose `K` with `(1 - η / 2) ^ K < 1 / 4` and set
   `ε = min (η / 2) (1 / (4 * 2 ^ K))`. Then `(1 - ε) ^ (2 ^ K) ≥ 3 / 4` by Bernoulli's
   inequality, so the `L^2` squared distance is at least `2 * π * (1 / 2) ^ 2 = π / 2 > 1`.
-/

namespace MO409380Disproof

/-- The lacunary holomorphic function `f(z) = ∑_{k=0}^∞ z^{2^k}` on the open unit disc. -/
noncomputable def lacunary (z : ℂ) : ℂ :=
  ∑' k : ℕ, z ^ (2 ^ k)

private lemma summable_pow_two_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun k : ℕ => r ^ 2 ^ k) :=
  (summable_geometric_of_lt_one hr0 hr1).comp_injective (Nat.pow_right_injective le_rfl)

private lemma lacunary_differentiableOn : DifferentiableOn ℂ lacunary (Metric.ball 0 1) := by
  intro z hz
  obtain ⟨R, hzR, hR1⟩ := exists_between (mem_ball_zero_iff.1 hz)
  exact ((Complex.differentiableOn_tsum_of_summable_norm
    (summable_pow_two_pow ((norm_nonneg z).trans hzR.le) hR1)
    (fun _ => (differentiable_pow _).differentiableOn) Metric.isOpen_ball
    fun _ w hw => (norm_pow w _).trans_le
      (pow_le_pow_left₀ (norm_nonneg w) (mem_ball_zero_iff.1 hw).le _)).differentiableAt
    (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hzR))).differentiableWithinAt

private lemma lacunary_log_bound :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, (1 / 2 : ℝ) ≤ ‖z‖ →
      ‖lacunary z‖ ≤ 5 * Real.log (1 / (1 - ‖z‖)) := by
  intro z hz hhalf
  rw [mem_ball_zero_iff] at hz
  have h1 : 0 < 1 - ‖z‖ := by linarith
  have ht : 2 ≤ 1 / (1 - ‖z‖) := by
    rw [le_div_iff₀ h1]
    linarith
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near (one_le_two.trans ht) one_lt_two
  have hrN : ‖z‖ ^ 2 ^ (n + 1) ≤ 1 / 2 := by
    rw [div_lt_iff₀ h1] at hn'
    refine (pow_le_pow_left₀ (norm_nonneg z)
      (show ‖z‖ ≤ Real.exp (‖z‖ - 1) by linarith [Real.add_one_le_exp (‖z‖ - 1)]) _).trans
      (le_trans ?_ Real.exp_neg_one_lt_half.le)
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    push_cast
    linarith
  have hsum := summable_pow_two_pow (norm_nonneg z) hz
  have hle (j : ℕ) : ‖z‖ ^ 2 ^ (j + (n + 1)) ≤ 1 / 2 / 2 ^ j := by
    rw [pow_add, mul_comm, pow_mul]
    refine ((pow_le_pow_left₀ (by positivity) hrN _).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) Nat.lt_two_pow_self)).trans_eq ?_
    rw [pow_succ, one_div_pow]
    ring
  have htail := (((summable_nat_add_iff (n + 1)).2 hsum).tsum_le_tsum hle
    (summable_geometric_two' 1)).trans_eq (tsum_geometric_two' 1)
  have hhead := Finset.sum_le_card_nsmul (Finset.range (n + 1)) (fun k => ‖z‖ ^ 2 ^ k) 1
    fun k _ => pow_le_one₀ (norm_nonneg z) hz.le
  have hnorm : ‖lacunary z‖ ≤ ∑' k : ℕ, ‖z‖ ^ 2 ^ k :=
    tsum_of_norm_bounded hsum.hasSum fun _ => (norm_pow _ _).le
  rw [← hsum.sum_add_tsum_nat_add (n + 1)] at hnorm
  have hlog := Real.log_le_log (by positivity) hn
  rw [Real.log_pow] at hlog
  have := Real.log_le_log two_pos ht
  have := Real.log_two_gt_d9
  simp at hhead
  linarith [mul_le_mul_of_nonneg_left this.le (n.cast_nonneg (α := ℝ))]

private lemma coeff {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (K : ℕ) :
    ∫ θ in 0..2 * Real.pi,
      lacunary (r * Complex.exp (θ * Complex.I)) * Complex.exp (-(θ * Complex.I)) ^ 2 ^ K =
      2 * Real.pi * r ^ 2 ^ K := by
  have mode (n m : ℕ) : ∫ θ in 0..2 * Real.pi,
      (r * Complex.exp (θ * Complex.I)) ^ n * Complex.exp (-(θ * Complex.I)) ^ m =
      if n = m then 2 * (Real.pi : ℂ) * r ^ n else 0 := by
    have (θ : ℝ) : (r * Complex.exp (θ * Complex.I)) ^ n * Complex.exp (-(θ * Complex.I)) ^ m =
        r ^ n * Complex.exp ((n - m) * Complex.I * θ) := by
      rw [mul_pow, mul_assoc, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
      ring_nf
    simp_rw [this, intervalIntegral.integral_const_mul]
    split_ifs with h
    · simp [h, mul_comm]
    · have hc : ((n : ℂ) - m) * Complex.I ≠ 0 :=
        mul_ne_zero (sub_ne_zero.2 (Nat.cast_injective.ne h)) Complex.I_ne_zero
      have h2 : Complex.exp ((n - m) * Complex.I * (2 * Real.pi : ℝ)) = 1 :=
        Complex.exp_eq_one_iff.2 ⟨n - m, by push_cast; ring⟩
      rw [integral_exp_mul_complex hc, h2]
      simp
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := MeasureTheory.volume) (a := 0) (b := 2 * Real.pi)
    (F := fun k θ => (r * Complex.exp (θ * Complex.I)) ^ 2 ^ k *
      Complex.exp (-(θ * Complex.I)) ^ 2 ^ K)
    (fun k _ => r ^ 2 ^ k)
    (fun _ => (by fun_prop : Continuous _).aestronglyMeasurable)
    (fun _ => .of_forall fun _ _ => by simp [Complex.norm_exp, abs_of_nonneg hr0])
    (.of_forall fun _ _ => summable_pow_two_pow hr0 hr1)
    intervalIntegrable_const
    (.of_forall fun θ _ => (Summable.of_norm
      (f := fun k => (r * Complex.exp (θ * Complex.I)) ^ 2 ^ k)
      (by simpa [abs_of_nonneg hr0] using summable_pow_two_pow hr0 hr1)).hasSum.mul_right _)
  exact (h.unique (hasSum_single K fun k hk => (mode _ _).trans
    (if_neg fun e => hk (Nat.pow_right_injective le_rfl e)))).trans ((mode _ _).trans (if_pos rfl))

private lemma bessel_single_mode {r₁ r₂ : ℝ}
    (hr₁0 : 0 ≤ r₁) (hr₁1 : r₁ < 1) (hr₂0 : 0 ≤ r₂) (hr₂1 : r₂ < 1) (K : ℕ) :
    2 * Real.pi * (r₁ ^ 2 ^ K - r₂ ^ 2 ^ K) ^ 2 ≤
      ∫ θ in 0..2 * Real.pi,
        ‖lacunary (r₁ * Complex.exp (θ * Complex.I)) -
          lacunary (r₂ * Complex.exp (θ * Complex.I))‖ ^ 2 := by
  have hcont {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
      Continuous (fun θ : ℝ => lacunary (r * Complex.exp (θ * Complex.I))) :=
    continuous_tsum (fun _ => by fun_prop) (summable_pow_two_pow hr0 hr1) fun _ _ => by
      simp [abs_of_nonneg hr0]
  have h₁ := hcont hr₁0 hr₁1
  have h₂ := hcont hr₂0 hr₂1
  set c : ℝ := r₁ ^ 2 ^ K - r₂ ^ 2 ^ K with hc
  set g : ℝ → ℂ := fun θ => (lacunary (r₁ * Complex.exp (θ * Complex.I)) -
    lacunary (r₂ * Complex.exp (θ * Complex.I))) * Complex.exp (-(θ * Complex.I)) ^ 2 ^ K with hg
  have hgc : Continuous g := by fun_prop
  have key : ∫ θ in 0..2 * Real.pi, g θ = 2 * Real.pi * c := by
    simp only [hg, sub_mul]
    rw [intervalIntegral.integral_sub, coeff hr₁0 hr₁1, coeff hr₂0 hr₂1, hc]
    · push_cast
      ring
    all_goals exact (by fun_prop : Continuous _).intervalIntegrable _ _
  have hre : ∫ θ in 0..2 * Real.pi, (g θ).re = 2 * Real.pi * c :=
    (Complex.reCLM.intervalIntegral_comp_comm (hgc.intervalIntegrable _ _)).trans
      (by rw [key]; simp)
  calc 2 * Real.pi * c ^ 2 = ∫ θ in 0..2 * Real.pi, (2 * c * (g θ).re - c ^ 2) := by
        rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul, hre,
          intervalIntegral.integral_const, smul_eq_mul]
        · ring
        all_goals exact (by fun_prop : Continuous _).intervalIntegrable _ _
    _ ≤ _ := by
        refine intervalIntegral.integral_mono_on (by positivity)
          (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _) fun θ _ => ?_
        have : ‖lacunary (r₁ * Complex.exp (θ * Complex.I)) -
            lacunary (r₂ * Complex.exp (θ * Complex.I))‖ = ‖g θ‖ := by
          simp [hg, Complex.norm_exp]
        rw [this, Complex.sq_norm, Complex.normSq_apply]
        nlinarith [sq_nonneg ((g θ).re - c), sq_nonneg (g θ).im]

end MO409380Disproof

/-- Disproof of MathOverflow #409380 (`OMA.S_mo_409380.main`). -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_409380.main) := by
  intro hmain
  obtain ⟨η, ⟨hη0, hη1⟩, H⟩ := hmain _ MO409380Disproof.lacunary_differentiableOn
    ⟨5, by norm_num, 1 / 2, by norm_num, MO409380Disproof.lacunary_log_bound⟩ 1 one_pos
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 4 by norm_num)
    (show 1 - η / 2 < 1 by linarith)
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = min (η / 2) (1 / (4 * 2 ^ K)) := ⟨_, rfl⟩
  have hε0 : 0 < ε := hε ▸ lt_min (by linarith) (by positivity)
  have hεη : ε ≤ η / 2 := hε ▸ min_le_left _ _
  have hεK : ε ≤ 1 / (4 * 2 ^ K) := hε ▸ min_le_right _ _
  rw [le_div_iff₀ (by positivity)] at hεK
  have h1 : (1 - η / 2) ^ 2 ^ K ≤ 1 / 4 :=
    (pow_le_pow_of_le_one (by linarith) (by linarith) Nat.lt_two_pow_self.le).trans hK.le
  have h2 := one_add_mul_sub_le_pow (show -1 ≤ 1 - ε by linarith) (2 ^ K)
  push_cast at h2
  have h3 : 1 / 2 ≤ (1 - ε) ^ 2 ^ K - (1 - η / 2) ^ 2 ^ K := by linarith
  have hlow := MO409380Disproof.bessel_single_mode (r₁ := 1 - η / 2) (r₂ := 1 - ε)
    (by linarith) (by linarith) (by linarith) (by linarith) K
  have := hlow.trans_lt (H (η / 2) ⟨by linarith, by linarith⟩ ε ⟨hε0, by linarith⟩)
  nlinarith [Real.pi_gt_three, mul_le_mul h3 h3 (by norm_num) (by linarith)]
