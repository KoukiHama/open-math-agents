import OMAStatements.S_oeis_a205493_c2
import Mathlib

-- Credit: @pankajarm
-- Source: https://oeis.org/A205493

/-!
# A205493, both conjectures: row 3 of A205497 equals column 3, and `a(n+1)/a(n) → w^3 - 2w`

Credit: @pankajarm for the first conjunct (Conjecture 1) and its Lean proof below.

Second conjunct (Conjecture 2, the earlier edition oeis-a205493). Its proof is copied from the proof
of oeis-a205493 merged upstream (credited there to @survexman, batch pull request 191089), with the
namespace renamed and two local names changed; it is not claimed here. That proof has three parts.

* Analytic part (from the reduction `oeis-a205493.R1` by Air-crypto, pull request 156840): with the
  padded 4 × 4 anti-triangular walk matrices `transfer m`, if
  `a n = mass (T₄^(n+4)) - C(n+6,1) mass (T₃^(n+4)) + C(n+6,2) mass (T₂^(n+4)) - C(n+6,3) mass (T₁^(n+4))`
  then `a(n+1)/a(n) → 1 + 2 cos(π/9) = w^3 - 2w` (Perron–Frobenius by an explicit
  eigenvector, all other terms are `o(growth^n)`).
* Walk count (`H1`): the number of weakly alternating words of length `n+5` over an
  alphabet of size `m` equals the total mass of `transfer m ^ (n+4)`.
* Coefficient identity (`H2`, the sorting argument of the order-polynomial identity
  for the zig-zag poset, Petersen–Zhuang arXiv:2403.07181, Coons–Sullivant arXiv:1901.07443;
  Lean proof by PythonProgrammer77 in batch pull request 190329, sorting idea in perturbedmuffin’s
  desk note 824140).

First conjunct (new). Conjecture 1 is the case `k = 3` of the symmetry `T(N, k) = T(N, N - 2 - k)`
of the zig-zag Eulerian numbers (Stanley's symmetry for graded posets; noted for the zig-zag poset
by Petersen and Zhuang). The proof is the classical reciprocity route, written here in Lean.

* Weak words (PythonProgrammer77's lemma, reused as `weak_card_nat`): the number of weakly
  alternating words of length `N = n + 1` over `m` letters is `Σ_σ C(m + n - b(σ), N)`, summed over
  up-down permutations `σ` with `b(σ)` big returns.
* Strict words (`strict_card`): sorting a strictly alternating word with ties broken against the
  natural labeling `zlabel` (the same labeling, read in `ℕᵒᵈ`) gives an up-down permutation and a
  word that must rise strictly exactly where `σ` has no big return, so the number of strictly
  alternating words over `m` letters is `Σ_σ C(m + b(σ), N)`.
* Rank shift (`shift_card`): the zig-zag poset has rank one, so for `N ≥ 2` lowering the letters
  at odd positions by one bijects strictly alternating words over `m + 2` letters with weakly
  alternating words over `m + 1` letters.
* Comparison (`T_symm`): hence `Σ_k T(N,k) C(m + 2 + k, N) = Σ_k T(N,k) C(m + 1 + n - k, N)` for
  all `m`; as `T(N, N - 1) = 0` (`T_top`), reflecting the right side gives
  `Σ_{k < n} (T(N,k) - T(N,n-1-k)) C(m + k + 2, N) = 0`, and these binomial columns are
  triangular in `m` (`triangular`), so `T(N, k) = T(N, N - 2 - k)`.
* `row_col`: `M(3, n) = T(n + 5, n) = T(n + 5, 3) = M(n, 3) = a(n)`.
-/

namespace OMA.P_oeis_a205493_c2

open OMA.S_oeis_a205493_c2

open Matrix Filter Topology Finset
open scoped BigOperators Matrix.Norms.Frobenius

noncomputable section
private abbrev Mat := Matrix (Fin 4) (Fin 4) ℝ

/-- The padded walk matrix for weak alternating words over an alphabet of size `m`.
Complementing the ranks at the valley positions makes each step a sum inequality. -/
private def transfer (m : ℕ) : Mat :=
  fun i j => if 4-m ≤ i.val ∧ 4-m ≤ j.val ∧ 7-m ≤ i.val+j.val then 1 else 0

private def w : ℝ := 2 * Real.cos (Real.pi / 9)
private def growth : ℝ := w + 1

private lemma triple_angle : w ^ 3 - 3*w = 1 := by
  have ht := Real.cos_three_mul (Real.pi / 9)
  rw [show 3 * (Real.pi / 9) = Real.pi / 3 by ring, Real.cos_pi_div_three] at ht
  unfold w
  linarith

private lemma growth_gt : (5 : ℝ)/2 < growth := by
  unfold growth w
  have hc := Real.strictAntiOn_cos
    (show Real.pi / 9 ∈ Set.Icc 0 Real.pi by constructor <;> linarith [Real.pi_pos])
    (show Real.pi / 6 ∈ Set.Icc 0 Real.pi by constructor <;> linarith [Real.pi_pos])
    (show Real.pi / 9 < Real.pi / 6 by linarith [Real.pi_pos])
  rw [Real.cos_pi_div_six] at hc
  have hs := Real.sq_sqrt (show 0 ≤ (3 : ℝ) by norm_num)
  nlinarith [Real.sqrt_nonneg (3 : ℝ), sq_nonneg (Real.sqrt 3 - 3/2)]

private lemma growth_poly : growth^3 - 3*growth^2 + 1 = 0 := by
  unfold growth
  linear_combination triple_angle

private def growthVector : Fin 4 → ℝ := ![growth^2, 2*growth^2-1, growth^3-growth, growth^3]

private lemma growthVector_pos (i : Fin 4) : 0 < growthVector i := by
  have h := growth_gt
  have h' : 1 < growth := by linarith
  fin_cases i <;> simp [growthVector] <;> nlinarith [sq_nonneg growth, mul_pos (sub_pos.mpr h') (sq_pos_of_pos (by linarith : 0 < growth))]

private lemma transfer_growthVector (i : Fin 4) : (∑ j, transfer 4 i j * growthVector j) = growth * growthVector i := by
  have h0 : growthVector 0 = growth^2 := rfl
  have h1 : growthVector 1 = 2*growth^2-1 := rfl
  have h2 : growthVector 2 = growth^3-growth := rfl
  have h3 : growthVector 3 = growth^3 := rfl
  fin_cases i <;>
    norm_num [transfer, Fin.sum_univ_four, h0, h1, h2, h3]
  · ring
  · change _ = growth * (2*growth^2-1); ring
  · change _ = growth * (growth^3-growth); linear_combination -(growth+1) * growth_poly
  · change _ = growth * growth^3; linear_combination -(growth+1) * growth_poly

private def vectorSq : ℝ := ∑ i, growthVector i ^ 2

private lemma vectorSq_pos : 0 < vectorSq :=
sum_pos (fun i _ => sq_pos_of_pos (growthVector_pos i)) univ_nonempty

private def projection : Mat := Matrix.of fun i j => growthVector i * growthVector j / vectorSq

private lemma P_mul_P : projection*projection = projection := by
  ext i j
  rw [Matrix.mul_apply]
  change (∑ k : Fin 4, (growthVector i * growthVector k / vectorSq) * (growthVector k * growthVector j / vectorSq)) = growthVector i * growthVector j / vectorSq
  calc
    _ = ∑ k : Fin 4, (growthVector i * growthVector j / vectorSq ^ 2) * growthVector k ^ 2 := by
      apply sum_congr rfl
      intro k _
      ring
    _ = _ := by rw [← mul_sum]; change growthVector i * growthVector j / vectorSq ^ 2 * vectorSq = _; field_simp [vectorSq_pos.ne']

private lemma M_mul_P : transfer 4 * projection = growth • projection := by
  ext i j
  rw [Matrix.mul_apply]
  change (∑ k : Fin 4, transfer 4 i k * (growthVector k * growthVector j / vectorSq)) = growth * (growthVector i * growthVector j / vectorSq)
  calc
    _ = ∑ k : Fin 4, (transfer 4 i k * growthVector k) * (growthVector j / vectorSq) := by
      apply sum_congr rfl
      intro k _
      ring
    _ = _ := by rw [← sum_mul, transfer_growthVector]; ring

private lemma P_mul_M : projection * transfer 4 = growth • projection := by
  have hs : (transfer 4)ᵀ = transfer 4 := by ext i j; simp [transfer, Matrix.transpose_apply, Nat.add_comm]
  have hp : projectionᵀ = projection := by ext i j; simp [projection, Matrix.transpose_apply, mul_comm]
  have h := congrArg Matrix.transpose M_mul_P
  simpa [Matrix.transpose_mul, hs, hp] using h

private def restMat : Mat := growth⁻¹ • transfer 4 - projection

private lemma B_mul_P : restMat * projection = 0 := by
  rw [restMat, sub_mul, smul_mul_assoc, M_mul_P, smul_smul, inv_mul_cancel₀ (by linarith [growth_gt]),
    one_smul, P_mul_P, sub_self]

private lemma P_mul_B : projection * restMat = 0 := by
  rw [restMat, mul_sub, mul_smul_comm, P_mul_M, smul_smul, inv_mul_cancel₀ (by linarith [growth_gt]),
    one_smul, P_mul_P, sub_self]

private lemma normalized_transfer_pow (n : ℕ) : (growth⁻¹ • transfer 4)^(n+1) = projection + restMat^(n+1) := by
  have h : growth⁻¹ • transfer 4 = projection+restMat := by simp [restMat]
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ (growth⁻¹ • transfer 4), ih, h, add_mul, mul_add, mul_add, P_mul_P, P_mul_B, pow_succ restMat (n := n), mul_assoc,
      B_mul_P, mul_zero, add_zero, zero_add, pow_succ restMat, pow_succ restMat n]

private lemma frob_sq (A : Mat) : ‖A‖^2 = ∑ i, ∑ j, (A i j)^2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
  · simp
  · positivity

private lemma sum_M_sq : (∑ i : Fin 4, ∑ j : Fin 4, transfer 4 i j ^ 2) = 10 := by
  simp only [Fin.sum_univ_four]
  norm_num [transfer]

private lemma rest_norm_sq : ‖restMat‖^2 = 10/growth^2 - 1 := by
  have hg : 0 < growth := by linarith [growth_gt]
  have hs := vectorSq_pos
  have htr : ∑ i : Fin 4, ∑ j : Fin 4, transfer 4 i j * (growthVector i * growthVector j) = growth * vectorSq := by
    simp_rw [show ∀ i j, transfer 4 i j * (growthVector i * growthVector j) =
      growthVector i * (transfer 4 i j * growthVector j) from fun i j => by ring, ← mul_sum,
      transfer_growthVector]
    simp [vectorSq, pow_two, mul_sum, mul_left_comm]
  have hp : ∑ i : Fin 4, ∑ j : Fin 4, (growthVector i * growthVector j) ^ 2 = vectorSq ^ 2 := by
    simp_rw [mul_pow, ← mul_sum, ← sum_mul, vectorSq, pow_two]
  rw [frob_sq]
  have hexp (i j : Fin 4) : restMat i j ^ 2 =
      transfer 4 i j ^ 2 / growth ^ 2 -
        2 / (growth * vectorSq) * (transfer 4 i j * (growthVector i * growthVector j)) +
        1 / vectorSq ^ 2 * (growthVector i * growthVector j) ^ 2 := by
    simp [restMat, projection]; field_simp [hg.ne', hs.ne']; ring
  simp_rw [hexp, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_div]
  rw [sum_M_sq, htr, hp]; field_simp [hg.ne', hs.ne']; ring

private lemma rest_norm : ‖restMat‖ < 1 := by
  have hp : 0 < growth^2 := sq_pos_of_pos (by linarith [growth_gt] : 0 < growth)
  have h : 10 / growth^2 < 2 := (div_lt_iff₀ hp).2 (by nlinarith [growth_gt, sq_nonneg (growth-5/2)])
  nlinarith [rest_norm_sq, norm_nonneg restMat, mul_nonneg (norm_nonneg restMat) (norm_nonneg restMat)]

/-- Sum of the entries, or the sum of walk counts over all endpoints. -/
private def mass (A : Mat) : ℝ := ∑ i, ∑ j, A i j

private lemma mass_cont : Continuous mass := by
  unfold mass
  exact continuous_finsetSum _ (fun i _ => continuous_finsetSum _ (fun j _ => continuous_apply_apply i j))

private lemma mass_pos : 0 < mass projection := by
  exact sum_pos (fun i _ => sum_pos (fun j _ =>
    div_pos (mul_pos (growthVector_pos i) (growthVector_pos j)) vectorSq_pos) univ_nonempty) univ_nonempty

private lemma normalized (m k : ℕ) (q : ℝ) : mass ((q⁻¹ • transfer m)^k) = mass (transfer m ^ k) / q^k := by
  rw [smul_pow]
  simp [mass, ← mul_sum, inv_pow, div_eq_mul_inv, mul_comm]

private lemma lead_mass : Tendsto (fun n : ℕ => mass (transfer 4 ^ (n+4)) / growth^(n+4)) atTop (𝓝 (mass projection)) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one rest_norm).comp (tendsto_add_atTop_nat 4)
  have h' : Tendsto (fun n : ℕ => projection + restMat^(n+4)) atTop (𝓝 projection) := by
    simpa using (tendsto_const_nhds (x := projection)).add h
  convert (mass_cont.tendsto projection).comp h' using 1
  ext n
  rw [← normalized]
  change mass ((growth⁻¹ • transfer 4)^(n+3+1)) = mass (projection+restMat^(n+3+1))
  rw [normalized_transfer_pow]

private lemma small_norm (m : ℕ) (hm : m ≤ 3) :
    ‖((5/2 : ℝ)⁻¹ • transfer m)‖ < 1 := by
  have hs : ‖((5/2 : ℝ)⁻¹ • transfer m)‖ ^ 2 ≤ 24/25 := by
    rw [frob_sq]
    interval_cases m <;> simp only [Fin.sum_univ_four] <;> norm_num [transfer, Pi.smul_apply]
  nlinarith [norm_nonneg (((5/2 : ℝ)⁻¹ • transfer m) : Mat)]

private lemma choose_small (j : ℕ) :
    Tendsto (fun n : ℕ => ((n+6).choose j : ℝ) * ((5/2 : ℝ)/growth)^(n+4)) atTop (𝓝 0) := by
  have hL : 0 < growth := by linarith [growth_gt]
  have hr : |(5/2 : ℝ)/growth| < 1 := by
    rw [abs_of_pos (div_pos (by norm_num) hL), div_lt_iff₀ hL, one_mul]; exact growth_gt
  have h := ((tendsto_pow_const_mul_const_pow_of_abs_lt_one j hr).comp
    (tendsto_add_atTop_nat 4)).const_mul ((2 : ℝ) ^ j)
  refine squeeze_zero (fun n => mul_nonneg (Nat.cast_nonneg _)
      (pow_nonneg (div_nonneg (by norm_num) hL.le) _)) (fun n => ?_) (by simpa using h)
  rw [← mul_assoc, ← mul_pow]
  gcongr
  calc
    ((n+6).choose j : ℝ) ≤ ((n+6 : ℕ) : ℝ)^j := by exact_mod_cast Nat.choose_le_pow (n+6) j
    _ ≤ (2 * (↑n + 4)) ^ j := by gcongr; push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma lower_mass (m j : ℕ) (hm : m ≤ 3) :
    Tendsto (fun n : ℕ => ((n+6).choose j : ℝ) * mass (transfer m ^ (n+4)) / growth^(n+4)) atTop (𝓝 0) := by
  have hmat := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (small_norm m hm)).comp
     (tendsto_add_atTop_nat 4)
  have hm' : Tendsto (fun n : ℕ => mass (((5/2 : ℝ)⁻¹ • transfer m)^(n+4))) atTop (𝓝 0) := by
    have h := (mass_cont.tendsto 0).comp hmat
    have hz : mass 0 = 0 := by simp [mass]
    rw [hz] at h
    exact h
  have h := (choose_small j).mul hm'
  rw [zero_mul] at h
  convert h using 1
  ext n
  rw [normalized, div_pow]
  have hL : growth ≠ 0 := by linarith [growth_gt]
  field_simp [hL]

/-- The coefficient formula for the third big-return row, expressed as four walk counts. -/
private def CountIdentity (a : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, (a n : ℝ) =
    mass (transfer 4 ^ (n+4)) - ((n+6).choose 1 : ℝ) * mass (transfer 3 ^ (n+4)) +
      ((n+6).choose 2 : ℝ) * mass (transfer 2 ^ (n+4)) -
      ((n+6).choose 3 : ℝ) * mass (transfer 1 ^ (n+4))

private lemma limit_of_identity {a : ℕ → ℕ} (h : CountIdentity a) :
    Tendsto (fun n : ℕ => (a (n+1) : ℝ) / (a n : ℝ)) atTop (𝓝 (w^3-2*w)) := by
  let b : ℕ → ℝ := fun n => (a n : ℝ) / growth^(n+4)
  have hb : Tendsto b atTop (𝓝 (mass projection)) := by
    have ht := ((lead_mass.sub (lower_mass 3 1 (by decide))).add
      (lower_mass 2 2 (by decide))).sub (lower_mass 1 3 (by decide))
    rw [sub_zero, add_zero, sub_zero] at ht
    convert ht using 1
    ext n
    simp only [b, h n, sub_div, add_div]
  have hshift : Tendsto (fun n => b (n+1)) atTop (𝓝 (mass projection)) :=
    hb.comp (tendsto_add_atTop_nat 1)
  have hr := (tendsto_const_nhds (x := growth)).mul (hshift.div hb mass_pos.ne')
  rw [div_self mass_pos.ne', mul_one] at hr
  have he : growth = w^3-2*w := by unfold growth; linarith [triple_angle]
  rw [he] at hr
  apply hr.congr'
  filter_upwards [hb.eventually_ne mass_pos.ne'] with n hn
  rw [← he]
  change growth * (((a (n + 1) : ℝ) / growth^((n+1)+4)) / ((a n : ℝ) / growth^(n+4))) = _
  have hL : growth ≠ 0 := by linarith [growth_gt]
  have ha : (a n : ℝ) ≠ 0 := by
    intro hz
    apply hn
    simp [b, hz]
  rw [show n+1+4 = (n+4)+1 by omega, pow_succ]
  field_simp [hL, ha]

private abbrev Weak {N m : ℕ} (f : Fin N → Fin m) : Prop :=
  ∀ i j : Fin N, j.val = i.val + 1 → (Even i.val → f i ≤ f j) ∧ (Odd i.val → f j ≤ f i)

private def weakCount (n m : ℕ) : ℕ := (univ.filter (Weak (N := n) (m := m))).card

end

/-! ## H1: weakly alternating words are walks of the padded transfer matrix -/

section Walks

open Finset

/-- Walks of length `k` (k+1 vertices) in `Fin 4` for the padded relation of alphabet size `m`. -/
private def walks (m k : ℕ) : Finset (Fin (k+1) → Fin 4) :=
  univ.filter fun x => ∀ t : Fin k,
    4-m ≤ (x t.castSucc).val ∧ 4-m ≤ (x t.succ).val ∧ 7-m ≤ (x t.castSucc).val + (x t.succ).val

private lemma mem_walks_succ (m k : ℕ) (x : Fin (k+2) → Fin 4) :
    x ∈ walks m (k+1) ↔ Fin.init x ∈ walks m k ∧
      (4-m ≤ (x (Fin.last k).castSucc).val ∧ 4-m ≤ (x (Fin.last (k+1))).val ∧
        7-m ≤ (x (Fin.last k).castSucc).val + (x (Fin.last (k+1))).val) := by
  simp only [walks, mem_filter, mem_univ, true_and]
  rw [Fin.forall_fin_succ']
  rw [Fin.succ_last]
  have e : ∀ t : Fin k, (Fin.castSucc t).succ = (Fin.succ t).castSucc := fun t => Fin.succ_castSucc t
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun t => ?_, h2⟩
    have := h1 t
    rw [e t] at this
    exact this
  · rintro ⟨h1, h2⟩
    refine ⟨fun t => ?_, h2⟩
    have := h1 t
    rw [e t]
    exact this

private lemma walks_step (m k : ℕ) (j : Fin 4) :
    ((walks m (k+1)).filter fun x => x (Fin.last (k+1)) = j).card =
    ((walks m k).filter fun y => 4-m ≤ (y (Fin.last k)).val ∧ 4-m ≤ j.val ∧
        7-m ≤ (y (Fin.last k)).val + j.val).card := by
  refine card_bij' (fun x _ => Fin.init x) (fun y _ => Fin.snoc y j) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [mem_filter] at hx ⊢
    obtain ⟨hw, hl⟩ := hx
    rw [mem_walks_succ] at hw
    refine ⟨hw.1, ?_⟩
    rw [← hl]
    exact hw.2
  · intro y hy
    simp only [mem_filter] at hy ⊢
    refine ⟨?_, by simp⟩
    rw [mem_walks_succ]
    refine ⟨by simpa using hy.1, ?_⟩
    simpa using hy.2
  · intro x hx
    simp only [mem_filter] at hx
    rw [← hx.2]
    exact Fin.snoc_init_self x
  · intro y _
    exact Fin.init_snoc _ _

private lemma colsum (m k : ℕ) (j : Fin 4) :
    (∑ i, (transfer m ^ k) i j) = (((walks m k).filter fun x => x (Fin.last k) = j).card : ℝ) := by
  induction k generalizing j with
  | zero =>
    have h : ((walks m 0).filter fun x => x (Fin.last 0) = j) = {fun _ => j} := by
      ext x; simp [walks, funext_iff, Fin.fin_one_eq_zero]
    rw [h, card_singleton]
    simp [Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ]
    simp only [Matrix.mul_apply]
    rw [sum_comm]
    simp_rw [← sum_mul, ih]
    rw [walks_step]
    rw [card_eq_sum_card_fiberwise (f := fun y : Fin (k+1) → Fin 4 => y (Fin.last k)) (t := univ)
      (fun _ _ => mem_univ _)]
    push_cast
    apply sum_congr rfl
    intro l _
    rw [filter_filter]
    unfold transfer
    split_ifs with hr
    · rw [mul_one]
      congr 2
      ext y
      simp only [mem_filter]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h2]; exact hr, h2⟩
      · rintro ⟨h1, _, h2⟩; exact ⟨h1, h2⟩
    · rw [mul_zero]
      symm
      norm_cast
      rw [card_eq_zero, filter_eq_empty_iff]
      rintro y _ ⟨h1, h2⟩
      rw [h2] at h1
      exact hr h1

private lemma mass_eq (m k : ℕ) : mass (transfer m ^ k) = ((walks m k).card : ℝ) := by
  have h : mass (transfer m ^ k) = ∑ j : Fin 4, ∑ i : Fin 4, (transfer m ^ k) i j :=
sum_comm
  rw [h]
  simp_rw [colsum]
  rw [card_eq_sum_card_fiberwise (f := fun y : Fin (k+1) → Fin 4 => y (Fin.last k)) (t := univ)
      (fun _ _ => mem_univ _)]
  push_cast
  rfl

private def pad (m t x : ℕ) : ℕ := 4 - m + if t % 2 = 1 then x else m - 1 - x
private def unpad (m t y : ℕ) : ℕ := if t % 2 = 1 then y - (4 - m) else m - 1 - (y - (4 - m))

private lemma weak_eq_walks (k m : ℕ) (hk : 1 ≤ k) (h1 : 1 ≤ m) (h4 : m ≤ 4) :
    weakCount (k+1) m = (walks m k).card := by
  unfold weakCount walks
  apply card_nbij'
    (fun f t => (⟨pad m t.val (f t).val, by have := (f t).isLt; unfold pad; split_ifs <;> omega⟩ : Fin 4))
    (fun x t => (⟨unpad m t.val (x t).val, by have := (x t).isLt; unfold unpad; split_ifs <;> omega⟩ : Fin m))
  · intro f hf
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hf ⊢
    intro t
    have h := hf t.castSucc t.succ (by simp)
    have := (f t.castSucc).isLt; have := (f t.succ).isLt
    simp only [pad, Fin.val_castSucc, Fin.val_succ, Nat.even_iff, Nat.odd_iff, Fin.le_iff_val_le_val] at h ⊢
    split_ifs <;> omega
  · intro x hx
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
    intro i j hij
    have hi : i.val < k := by have := j.isLt; omega
    have h := hx ⟨i.val, hi⟩
    have e1 : (⟨i.val, hi⟩ : Fin k).castSucc = i := Fin.ext (by simp)
    have e2 : (⟨i.val, hi⟩ : Fin k).succ = j := Fin.ext (by simp [hij])
    rw [e1, e2] at h
    have := (x i).isLt; have := (x j).isLt
    simp only [unpad, Nat.even_iff, Nat.odd_iff, Fin.le_iff_val_le_val] at ⊢
    rw [hij]; split_ifs <;> omega
  · intro f _; funext t; apply Fin.ext
    have := (f t).isLt; simp [pad, unpad]; split_ifs <;> omega
  · intro x hx
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx
    funext t; apply Fin.ext
    have := (x t).isLt
    have hge : 4 - m ≤ (x t).val := by
      by_cases ht : t.val < k
      · have h := hx ⟨t.val, ht⟩
        have e1 : (⟨t.val, ht⟩ : Fin k).castSucc = t := Fin.ext (by simp)
        rw [e1] at h; exact h.1
      · have h := hx ⟨k-1, by omega⟩
        have e2 : (⟨k-1, by omega⟩ : Fin k).succ = t := Fin.ext (by simp; omega)
        rw [e2] at h; exact h.2.1
    simp [pad, unpad]; split_ifs <;> omega

/-- `H1` of the reduction. -/
private lemma walk_identity (n m : ℕ) (h1 : 1 ≤ m) (h4 : m ≤ 4) :
    (weakCount (n+5) m : ℝ) = mass (transfer m ^ (n+4)) := by
  rw [mass_eq, weak_eq_walks (n+4) m (by omega) h1 h4]

end Walks

end OMA.P_oeis_a205493_c2

/-!
## H2: the third coefficient of the zig-zag Eulerian polynomial

For a weakly alternating word, sort its positions by value, resolving ties by
an increasing labeling of the zig-zag poset. The resulting ranks form an
up-down permutation. For a permutation of length `N` with `d` big returns,
its fiber over an alphabet of size `m` is counted by `choose (m+N-1-d) N`.
Taking the third coefficient of the order-polynomial identity extracts `d = 3`.
-/


namespace OMA.P_oeis_a205493_c2.ZigzagCoefficient
open OMA.S_oeis_a205493_c2 OMA.P_oeis_a205493_c2
open Finset Classical
open scoped BigOperators

private def zlabel (i : ℕ) : ℕ := 2 * i + (if i % 2 = 1 then 3 else 0)

private lemma zlabel_injective : Function.Injective zlabel := by
  intro i j h; unfold zlabel at h; split_ifs at h <;> omega

private lemma zlabel_far {i j : ℕ} (h : i+1 < j) : zlabel i < zlabel j := by
  unfold zlabel; split_ifs <;> omega

private lemma zlabel_even {i : ℕ} (h : Even i) : zlabel i < zlabel (i+1) := by
  obtain ⟨k, hk⟩ := h; unfold zlabel; split_ifs <;> omega

private lemma zlabel_odd {i : ℕ} (h : Odd i) : zlabel (i+1) < zlabel i := by
  obtain ⟨k, hk⟩ := h; unfold zlabel; split_ifs <;> omega

private lemma desc_iff_big {N : ℕ} {σ : Equiv.Perm (Fin N)} (hσ : IsUpDown σ)
    {i j : Fin N} (hij : σ i < σ j) : zlabel j.val < zlabel i.val ↔ j.val+1 < i.val := by
  refine ⟨fun hl => ?_, zlabel_far⟩
  by_contra! h
  by_cases hsame : i = j
  · subst j; exact (lt_irrefl _ hl)
  have hne : i.val ≠ j.val := fun e => hsame (Fin.ext e)
  by_cases hfar : i.val+1 < j.val
  · exact (zlabel_far hfar).not_gt hl
  by_cases he : i.val < j.val
  · have hs : j.val = i.val+1 := by omega
    rcases Nat.even_or_odd i.val with hp | hp
    · exact (hs ▸ zlabel_even hp).not_gt hl
    · exact ((hσ _ _ hs).2 hp).not_gt hij
  · have hs : i.val = j.val+1 := by omega
    rcases Nat.even_or_odd j.val with hp | hp
    · exact ((hσ _ _ hs).1 hp).not_gt hij
    · exact (hs ▸ zlabel_odd hp).not_gt hl

private abbrev Strict {N m : ℕ} (f : Fin N → Fin m) : Prop :=
  ∀ i j : Fin N, j.val = i.val+1 → (Even i.val → f i < f j) ∧ (Odd i.val → f j < f i)

section RankL
variable {N m : ℕ} {α : Type*} [LinearOrder α]

private def tagL (lab : Fin N → α) (f : Fin N → Fin m) (i : Fin N) : Fin m ×ₗ α :=
  toLex (f i, lab i)

private lemma tagL_inj {lab : Fin N → α}
    (hlab : Function.Injective lab) (f : Fin N → Fin m) : Function.Injective (tagL lab f) :=
  fun i j h => hlab <| congrArg (fun z : Fin m ×ₗ α => (ofLex z).2) h

private noncomputable def rankL (lab : Fin N → α) (f : Fin N → Fin m) : Equiv.Perm (Fin N) :=
  (Tuple.sort (tagL lab f)).symm

private lemma tagL_sorted {lab : Fin N → α}
    (hlab : Function.Injective lab) (f : Fin N → Fin m) :
    StrictMono (fun i => tagL lab f ((rankL lab f).symm i)) :=
  (Tuple.monotone_sort (tagL lab f)).strictMono_of_injective
    ((tagL_inj hlab f).comp (Tuple.sort (tagL lab f)).injective)

private lemma rankL_lt {lab : Fin N → α}
    (hlab : Function.Injective lab) (f : Fin N → Fin m) (i j : Fin N) :
    rankL lab f i < rankL lab f j ↔ tagL lab f i < tagL lab f j := by
  simpa using ((tagL_sorted hlab f).lt_iff_lt (a := rankL lab f i) (b := rankL lab f j)).symm

private def labW {N : ℕ} (i : Fin N) : ℕ := zlabel i.val
private def labS {N : ℕ} (i : Fin N) : ℕᵒᵈ := OrderDual.toDual (zlabel i.val)

private lemma labW_inj {N : ℕ} : Function.Injective (labW (N := N)) :=
  fun _ _ h => Fin.ext (zlabel_injective h)
private lemma labS_inj {N : ℕ} : Function.Injective (labS (N := N)) :=
  fun _ _ h => Fin.ext (zlabel_injective (OrderDual.toDual.injective h))

private lemma rankedW {N m : ℕ} {f : Fin N → Fin m} (hf : Weak f) :
    IsUpDown (rankL labW f) := by
  intro i j hj
  constructor
  · intro he
    apply (rankL_lt labW_inj f i j).2
    apply Prod.Lex.toLex_lt_toLex.mpr
    rcases ((hf i j hj).1 he).lt_or_eq with h|h
    · exact Or.inl h
    · exact Or.inr ⟨h, by simpa [labW, hj] using zlabel_even he⟩
  · intro ho
    apply (rankL_lt labW_inj f j i).2
    apply Prod.Lex.toLex_lt_toLex.mpr
    rcases ((hf i j hj).2 ho).lt_or_eq with h|h
    · exact Or.inl h
    · exact Or.inr ⟨h, by simpa [labW, hj] using zlabel_odd ho⟩

private lemma rankedS {N m : ℕ} {f : Fin N → Fin m} (hf : Strict f) :
    IsUpDown (rankL labS f) := by
  intro i j hj
  constructor
  · intro he
    exact (rankL_lt labS_inj f i j).2 (Prod.Lex.toLex_lt_toLex.mpr (Or.inl ((hf i j hj).1 he)))
  · intro ho
    exact (rankL_lt labS_inj f j i).2 (Prod.Lex.toLex_lt_toLex.mpr (Or.inl ((hf i j hj).2 ho)))

private def SortedL (lab : Fin N → α) (σ : Equiv.Perm (Fin N)) (g : Fin N → Fin m) : Prop :=
  StrictMono (fun i => toLex (g i, lab (σ.symm i)))

private lemma weak_of_sorted {N m : ℕ} {σ : Equiv.Perm (Fin N)} (hσ : IsUpDown σ)
    {g : Fin N → Fin m} (hg : SortedL labW σ g) : Weak (g ∘ σ) := by
  have mono : Monotone g := monotone_iff_forall_lt.mpr fun i j hij =>
    (Prod.Lex.toLex_lt_toLex.mp (hg hij)).elim (fun h => h.le) (fun h => h.1.le)
  intro i j h
  exact ⟨fun he => mono ((hσ i j h).1 he).le, fun ho => mono ((hσ i j h).2 ho).le⟩

private lemma strict_of_sorted {N m : ℕ} {σ : Equiv.Perm (Fin N)} (hσ : IsUpDown σ)
    {g : Fin N → Fin m} (hg : SortedL labS σ g) : Strict (g ∘ σ) := by
  intro i j h
  constructor
  · intro he
    have hz : zlabel i.val < zlabel j.val := h ▸ zlabel_even he
    have hc := Prod.Lex.toLex_lt_toLex.mp (hg ((hσ i j h).1 he))
    simp only [Equiv.symm_apply_apply] at hc
    exact hc.elim id fun ⟨_, hc⟩ => absurd (OrderDual.toDual_lt_toDual.mp hc) hz.not_gt
  · intro ho
    have hz : zlabel j.val < zlabel i.val := h ▸ zlabel_odd ho
    have hc := Prod.Lex.toLex_lt_toLex.mp (hg ((hσ i j h).2 ho))
    simp only [Equiv.symm_apply_apply] at hc
    exact hc.elim id fun ⟨_, hc⟩ => absurd (OrderDual.toDual_lt_toDual.mp hc) hz.not_gt

private lemma rank_of_sortedL {lab : Fin N → α}
    {σ : Equiv.Perm (Fin N)} {g : Fin N → Fin m}
    (hg : SortedL lab σ g) : rankL lab (g ∘ σ) = σ := by
  have hs : StrictMono (tagL lab (g ∘ σ) ∘ σ.symm) := by
    simpa [tagL, Function.comp_def, SortedL] using hg
  have he : σ.symm = Tuple.sort (tagL lab (g ∘ σ)) := Tuple.eq_sort_iff.mpr
    ⟨hs.monotone, fun i j h e => ((hs h).ne e).elim⟩
  exact congrArg Equiv.symm he.symm

private lemma fiber_extL {lab : Fin N → α}
    {v w : Σ σ : {σ : Equiv.Perm (Fin N) // IsUpDown σ}, {g : Fin N → Fin m // SortedL lab σ.1 g}}
    (hs : v.1.1 = w.1.1) (hg : v.2.1 = w.2.1) : v = w := by
  rcases v with ⟨⟨σ,hσ⟩,⟨g,hg'⟩⟩
  rcases w with ⟨⟨τ,hτ⟩,⟨f,hf'⟩⟩
  cases hs; cases hg; rfl

private noncomputable def fiberW (N m : ℕ) :
    {f : Fin N → Fin m // Weak f} ≃
      (Σ σ : {σ : Equiv.Perm (Fin N) // IsUpDown σ}, {g : Fin N → Fin m // SortedL labW σ.1 g}) where
  toFun f := ⟨⟨rankL labW f.1, rankedW f.2⟩, ⟨f.1 ∘ (rankL labW f.1).symm, tagL_sorted labW_inj f.1⟩⟩
  invFun v := ⟨v.2.1 ∘ v.1.1, weak_of_sorted v.1.2 v.2.2⟩
  left_inv f := by ext i; simp
  right_inv := by
    rintro ⟨⟨σ,hσ⟩,⟨g,hg⟩⟩
    apply fiber_extL (rank_of_sortedL hg)
    funext i
    simp [rank_of_sortedL hg]

private noncomputable def fiberS (N m : ℕ) :
    {f : Fin N → Fin m // Strict f} ≃
      (Σ σ : {σ : Equiv.Perm (Fin N) // IsUpDown σ}, {g : Fin N → Fin m // SortedL labS σ.1 g}) where
  toFun f := ⟨⟨rankL labS f.1, rankedS f.2⟩, ⟨f.1 ∘ (rankL labS f.1).symm, tagL_sorted labS_inj f.1⟩⟩
  invFun v := ⟨v.2.1 ∘ v.1.1, strict_of_sorted v.1.2 v.2.2⟩
  left_inv f := by ext i; simp
  right_inv := by
    rintro ⟨⟨σ,hσ⟩,⟨g,hg⟩⟩
    apply fiber_extL (rank_of_sortedL hg)
    funext i
    simp [rank_of_sortedL hg]

end RankL

private def desc {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) : Finset (Fin n) :=
  univ.filter fun i => zlabel (σ.symm i.succ).val < zlabel (σ.symm i.castSucc).val

private def descNat {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) : Finset ℕ :=
  (desc σ).map Fin.valEmbedding

private lemma mem_descNat {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) (i : Fin n) :
    i.val ∈ descNat σ ↔ zlabel (σ.symm i.succ).val < zlabel (σ.symm i.castSucc).val := by
  simp [descNat, desc, Fin.val_inj]

private lemma descNat_subset {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) : descNat σ ⊆ range n := by
  intro r hr
  obtain ⟨i,_,rfl⟩ := mem_map.mp hr
  exact mem_range.mpr i.isLt

private lemma bigReturns_eq {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) (hσ : IsUpDown σ) :
    bigReturns σ = (descNat σ).card := by
  let nextPair : Fin n ↪ Fin (n+1) × Fin (n+1) :=
    ⟨fun i => (i.castSucc,i.succ), fun i j h => Fin.ext (congrArg (fun p => (p.1 : Fin (n+1)).val) h)⟩
  have heq : (univ.filter fun p : Fin (n+1) × Fin (n+1) => p.2.val = p.1.val+1 ∧
      (σ.symm p.2).val+1 < (σ.symm p.1).val) = (desc σ).map nextPair := by
    ext ⟨i,j⟩
    simp only [mem_filter, mem_univ, true_and, mem_map]
    constructor
    · rintro ⟨hij,hbig⟩
      have hj := j.isLt
      let r : Fin n := ⟨i.val,by omega⟩
      have he : r.castSucc = i := Fin.ext rfl
      have he' : r.succ = j := Fin.ext hij.symm
      refine ⟨r, ?_, Prod.ext he he'⟩
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩
      rw [he, he']
      exact (desc_iff_big hσ (by simpa using (show i < j from (Fin.lt_def.mpr (by omega))))).2 hbig
    · rintro ⟨r,hr,e⟩
      have e₁ : r.castSucc = i := congrArg Prod.fst e
      have e₂ : r.succ = j := congrArg Prod.snd e
      subst i; subst j
      refine ⟨rfl, ?_⟩
      apply (desc_iff_big hσ (by simp)).1
      exact (mem_filter.mp hr).2
  simp only [bigReturns, heq, descNat, card_map]

private def before (D : Finset ℕ) (k : ℕ) := ((range k).filter (· ∉ D)).card

private lemma before_le (D : Finset ℕ) (k : ℕ) : before D k ≤ k :=
  (card_le_card (filter_subset _ _)).trans_eq (card_range k)

private lemma before_mono (D : Finset ℕ) : Monotone (before D) :=
  fun _ _ hij => card_le_card (filter_subset_filter _ (range_mono hij))

private lemma before_succ (D : Finset ℕ) (k : ℕ) :
    before D (k+1) = before D k + (if k ∈ D then 0 else 1) := by
  classical
  simp only [before, range_add_one, filter_insert]
  by_cases h : k ∈ D <;> simp [h]

private lemma before_last {n : ℕ} {D : Finset ℕ} (hD : D ⊆ range n) : before D n = n-D.card := by
  have he : (range n).filter (· ∉ D) = range n \ D := by ext; simp
  simp only [before, he, card_sdiff_of_subset hD, card_range]

private def Allowed {n m : ℕ} (D : Finset ℕ) (g : Fin (n+1) → Fin m) :=
  ∀ i : Fin n, (g i.castSucc).val + (if i.val ∈ D then 1 else 0) ≤ (g i.succ).val

section DescL
variable {n m : ℕ} {α : Type*} [LinearOrder α]

private def descL (lab : Fin (n+1) → α) (σ : Equiv.Perm (Fin (n+1))) : Finset ℕ :=
  (univ.filter fun i : Fin n => lab (σ.symm i.succ) < lab (σ.symm i.castSucc)).map Fin.valEmbedding

private lemma mem_descL {lab : Fin (n+1) → α}
    (σ : Equiv.Perm (Fin (n+1))) (i : Fin n) :
    i.val ∈ descL lab σ ↔ lab (σ.symm i.succ) < lab (σ.symm i.castSucc) := by
  simp [descL, Fin.val_inj]

private lemma sorted_iff_allowedL {lab : Fin (n+1) → α}
    (hlab : Function.Injective lab) (σ : Equiv.Perm (Fin (n+1))) (g : Fin (n+1) → Fin m) :
    SortedL lab σ g ↔ Allowed (descL lab σ) g := by
  rw [SortedL, Fin.strictMono_iff_lt_succ]
  constructor
  · intro h i
    have hc := Prod.Lex.toLex_lt_toLex.mp (h i)
    by_cases hd : i.val ∈ descL lab σ
    · have hl := (mem_descL σ i).1 hd
      simp only [hd, if_true]
      exact hc.elim (fun lt => lt) fun ⟨_, lt⟩ => (hl.not_gt lt).elim
    · simp only [hd, if_false, Nat.add_zero]
      exact Fin.le_def.mp (hc.elim (fun h => h.le) (fun h => h.1.le))
  · intro h i
    apply Prod.Lex.toLex_lt_toLex.mpr
    have hi := h i
    by_cases hd : i.val ∈ descL lab σ
    · simp [hd] at hi; exact Or.inl (Fin.lt_def.mpr hi)
    · simp [hd] at hi
      rcases (Fin.le_def.mpr hi).lt_or_eq with l|e
      · exact Or.inl l
      · refine Or.inr ⟨e, lt_of_le_of_ne (le_of_not_gt (mt (mem_descL σ i).2 hd)) ?_⟩
        intro eq
        exact i.castSucc_lt_succ.ne <| σ.symm.injective <| hlab eq

private lemma desc_image_W {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) : descL labW σ = descNat σ := by
  unfold descL descNat desc labW
  congr 1

private lemma desc_image_S {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) :
    descL labS σ = range n \ descNat σ := by
  ext r
  simp only [descL, mem_map, mem_filter, mem_univ, true_and, mem_sdiff, mem_range, labS,
    OrderDual.toDual_lt_toDual]
  constructor
  · rintro ⟨i, hlt, rfl⟩
    exact ⟨i.isLt, fun hd => ((mem_descNat σ i).1 hd).not_gt hlt⟩
  · rintro ⟨hr, hnd⟩
    let i : Fin n := ⟨r, hr⟩
    refine ⟨i, ?_, rfl⟩
    have hne : zlabel (σ.symm i.succ).val ≠ zlabel (σ.symm i.castSucc).val := fun e =>
      i.castSucc_lt_succ.ne <| σ.symm.injective <| Fin.ext (zlabel_injective e.symm)
    exact lt_of_le_of_ne (le_of_not_gt (mt (mem_descNat σ i).2 hnd)) hne.symm

private def shifted {n m : ℕ} (D : Finset ℕ) (g : Fin (n+1) → Fin m)
    (i : Fin (n+1)) : Fin (m + before D n) :=
  ⟨(g i).val + before D i.val, Nat.add_lt_add_of_lt_of_le (g i).isLt (before_mono D (by omega))⟩

private lemma shifted_strict {n m : ℕ} {D : Finset ℕ} {g : Fin (n+1) → Fin m} (h : Allowed D g) :
    StrictMono (shifted D g) := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  have he := h i
  change (g i.castSucc).val + before D i.val < (g i.succ).val + before D (i.val+1)
  rw [before_succ]; split_ifs at * <;> omega

private lemma index_le_strict {n k : ℕ} {e : Fin (n+1) → Fin k} (h : StrictMono e) (i : Fin (n+1)) :
    i.val ≤ (e i).val := by
  induction i using Fin.induction with
  | zero => exact Nat.zero_le _
  | succ i ih => exact Nat.succ_le_of_lt (ih.trans_lt (h i.castSucc_lt_succ))

private lemma subtract_step {n m : ℕ} (D : Finset ℕ) {e : Fin (n+1) → Fin (m + before D n)}
    (h : StrictMono e) (i : Fin n) :
    ((e i.castSucc).val - before D i.val) + (if i.val ∈ D then 1 else 0) ≤
      (e i.succ).val - before D (i.val+1) := by
  have hi : (e i.castSucc).val < (e i.succ).val := h i.castSucc_lt_succ
  have hp : before D i.val ≤ (e i.castSucc).val := (before_le D _).trans (index_le_strict h i.castSucc)
  rw [before_succ]; split_ifs <;> omega

private def unshifted {n m : ℕ} (D : Finset ℕ) (e : Fin (n+1) → Fin (m + before D n))
    (h : StrictMono e) (i : Fin (n+1)) : Fin m := by
  let u (r : Fin (n+1)) := (e r).val - before D r.val
  have mono : Monotone u := by
    rw [Fin.monotone_iff_le_succ]
    intro r
    have hr := subtract_step D h r
    change (e r.castSucc).val - before D r.val ≤ (e r.succ).val - before D (r.val+1)
    omega
  have hi := mono (Fin.le_last i)
  have hl := (e (Fin.last n)).isLt
  have hp : before D n ≤ (e (Fin.last n)).val := (before_le D n).trans (index_le_strict h (Fin.last n))
  refine ⟨u i, hi.trans_lt ?_⟩
  change (e (Fin.last n)).val - before D n < m
  omega

private def shiftEquiv (n m : ℕ) (D : Finset ℕ) :
    {g : Fin (n+1) → Fin m // Allowed D g} ≃
    {e : Fin (n+1) → Fin (m + before D n) // StrictMono e} where
  toFun g := ⟨shifted D g.val, shifted_strict g.property⟩
  invFun e := ⟨unshifted D e.val e.property, fun i => subtract_step D e.property i⟩
  left_inv g := by
    apply Subtype.ext; funext i; apply Fin.ext
    exact Nat.add_sub_cancel _ _
  right_inv e := by
    apply Subtype.ext; funext i; apply Fin.ext
    exact Nat.sub_add_cancel ((before_le D i.val).trans (index_le_strict e.property i))

private noncomputable def subsetsEquiv (N K : ℕ) :
    {e : Fin N → Fin K // StrictMono e} ≃ {s : Finset (Fin K) // s.card = N} where
  toFun e := ⟨univ.image e.val, by rw [card_image_of_injective _ e.property.injective]; simp⟩
  invFun s := ⟨s.val.orderEmbOfFin s.property, (s.val.orderEmbOfFin s.property).strictMono⟩
  left_inv e := by
    apply Subtype.ext
    exact (orderEmbOfFin_unique _ (fun i => mem_image_of_mem e.val (mem_univ i)) e.property).symm
  right_inv s := Subtype.ext (image_orderEmbOfFin_univ s.val s.property)

private lemma fiber_cardL {lab : Fin (n+1) → α}
    (hlab : Function.Injective lab) (σ : Equiv.Perm (Fin (n+1))) :
    Fintype.card {g : Fin (n+1) → Fin m // SortedL lab σ g} =
      (m + (n - (descL lab σ).card)).choose (n+1) := by
  classical
  have hD : descL lab σ ⊆ range n := by
    intro r hr
    obtain ⟨i,_,rfl⟩ := mem_map.mp hr
    exact mem_range.mpr i.isLt
  let e := (Equiv.subtypeEquivRight (sorted_iff_allowedL hlab σ)).trans
    ((shiftEquiv n m (descL lab σ)).trans (subsetsEquiv _ _))
  rw [Fintype.card_congr e]
  simp [before_last hD]

end DescL

private lemma fiber_cardW (n m : ℕ) (σ : Equiv.Perm (Fin (n+1))) :
    Fintype.card {g : Fin (n+1) → Fin m // SortedL labW σ g} =
      (m + (n - (descNat σ).card)).choose (n+1) := by
  simpa [desc_image_W] using fiber_cardL (lab := labW) labW_inj σ

private lemma fiber_cardS (n m : ℕ) (σ : Equiv.Perm (Fin (n+1))) :
    Fintype.card {g : Fin (n+1) → Fin m // SortedL labS σ g} =
      (m + (descNat σ).card).choose (n+1) := by
  have hd : (descNat σ).card ≤ n := by simpa using card_le_card (descNat_subset σ)
  have hc : (range n \ descNat σ).card = n - (descNat σ).card := by
    rw [card_sdiff_of_subset (descNat_subset σ), card_range]
  simpa [desc_image_S, hc, Nat.sub_sub_self hd] using fiber_cardL (lab := labS) labS_inj σ

private lemma weak_card_nat (n m : ℕ) :
    (univ.filter (Weak (N := n+1) (m := m))).card =
      ∑ s : {σ : Equiv.Perm (Fin (n+1)) // IsUpDown σ},
        (m + (n - (descNat s.val).card)).choose (n+1) := by
  classical
  have h := Fintype.card_congr (fiberW (n+1) m)
  rw [Fintype.card_subtype, Fintype.card_sigma] at h
  simpa [fiber_cardW] using h

private lemma strict_card (n m : ℕ) :
    (univ.filter (Strict (N := n+1) (m := m))).card =
      ∑ s : {σ : Equiv.Perm (Fin (n+1)) // IsUpDown σ}, (m + (descNat s.val).card).choose (n+1) := by
  classical
  have h := Fintype.card_congr (fiberS (n+1) m)
  rw [Fintype.card_subtype, Fintype.card_sigma] at h
  simpa [fiber_cardS] using h

private lemma big_card (n : ℕ) :
    ((univ.filter fun σ : Equiv.Perm (Fin (n+1)) => IsUpDown σ ∧ bigReturns σ = 3).card : ℝ) =
      ∑ s : {σ : Equiv.Perm (Fin (n+1)) // IsUpDown σ},
        if (descNat s.val).card = 3 then (1:ℝ) else 0 := by
  classical
  let e : {σ : Equiv.Perm (Fin (n+1)) // IsUpDown σ ∧ bigReturns σ = 3} ≃
      {s : {σ : Equiv.Perm (Fin (n+1)) // IsUpDown σ} // (descNat s.val).card = 3} :=
    { toFun := fun σ => ⟨⟨σ.val, σ.property.1⟩, (bigReturns_eq σ.val σ.property.1).symm.trans σ.property.2⟩
      invFun := fun s => ⟨s.val.val, s.val.property, (bigReturns_eq _ s.val.property).trans s.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h := Fintype.card_congr e
  rw [Fintype.card_subtype, Fintype.card_subtype] at h
  rw [h, ← sum_filter]
  simp

private lemma choose_three_real (k : ℕ) :
    (k.choose 3 : ℝ) = (k:ℝ) * (k-1) * (k-2) / 6 := by
  by_cases hk : 2 ≤ k
  · have h := congrArg (fun z : ℕ => (z:ℝ)) (Nat.descFactorial_eq_factorial_mul_choose k 3)
    norm_num [Nat.descFactorial_succ, Nat.factorial, Nat.cast_sub (by omega : 1 ≤ k),
      Nat.cast_sub hk] at h
    linarith
  · have : k ≤ 1 := by omega
    interval_cases k <;> norm_num [Nat.choose]

private lemma third_coefficient (n d : ℕ) (hd : d ≤ n) :
    (if d = 3 then (1:ℝ) else 0) =
      ((4 + (n-d)).choose (n+1) : ℝ) - ((n+2).choose 1 : ℝ) * ((3+(n-d)).choose (n+1) : ℝ) +
         ((n+2).choose 2 : ℝ) * ((2+(n-d)).choose (n+1) : ℝ) -
         ((n+2).choose 3 : ℝ) * ((1+(n-d)).choose (n+1) : ℝ) := by
  have cell (m : ℕ) : ((m + (n-d)).choose (n+1) : ℝ) =
      if d < m then ((n+1+(m-1-d)).choose (m-1-d) : ℝ) else 0 := by
    split_ifs with hm
    · have he : m+(n-d) = n+1+(m-1-d) := by omega
      rw [he, Nat.choose_symm_of_eq_add (a := n+1) (b := m-1-d) rfl]
    · rw [Nat.choose_eq_zero_of_lt (by omega : m + (n-d) < n+1), Nat.cast_zero]
  rw [cell 4, cell 3, cell 2, cell 1]
  by_cases h : d ≤ 3
  · interval_cases d <;> norm_num [Nat.cast_choose_two, choose_three_real] <;> ring
  · simp [show d ≠ 3 by omega, show ¬d < 4 by omega, show ¬d < 3 by omega,
      show ¬d < 2 by omega, show ¬d < 1 by omega]

private lemma coefficient_identity (n : ℕ) :
    ((univ.filter fun σ : Equiv.Perm (Fin (n+1)) => IsUpDown σ ∧ bigReturns σ = 3).card : ℝ) =
      ((univ.filter (Weak (N := n+1) (m := 4))).card : ℝ) -
      ((n+2).choose 1 : ℝ) * (univ.filter (Weak (N := n+1) (m := 3))).card +
      ((n+2).choose 2 : ℝ) * (univ.filter (Weak (N := n+1) (m := 2))).card -
      ((n+2).choose 3 : ℝ) * (univ.filter (Weak (N := n+1) (m := 1))).card := by
  rw [big_card, weak_card_nat, weak_card_nat, weak_card_nat, weak_card_nat]
  simp only [Nat.cast_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro σ _
  exact third_coefficient n _ (by simpa using card_le_card (descNat_subset σ.val))

private lemma count_identity (n : ℕ) : (a n : ℝ) =
    (weakCount (n+5) 4 : ℝ) -
      ((n+6).choose 1 : ℝ) * weakCount (n+5) 3 +
      ((n+6).choose 2 : ℝ) * weakCount (n+5) 2 -
      ((n+6).choose 3 : ℝ) * weakCount (n+5) 1 :=
  coefficient_identity (n+4)

private lemma strict_bounds {n m : ℕ} (hn : 1 ≤ n) {f : Fin (n+1) → Fin (m+2)} (hf : Strict f)
    (i : Fin (n+1)) : i.val % 2 ≤ (f i).val ∧ (f i).val + (1 - i.val % 2) ≤ m + 1 := by
  have hfi := (f i).isLt
  rcases Nat.even_or_odd i.val with he | ho
  · have h0 : i.val % 2 = 0 := Nat.even_iff.mp he
    refine ⟨by omega, ?_⟩
    by_cases hlast : i.val + 1 ≤ n
    · have hj := (hf i ⟨i.val+1, by omega⟩ rfl).1 he
      have := (f ⟨i.val+1, by omega⟩).isLt
      rw [Fin.lt_def] at hj; omega
    · have hk : Odd (i.val - 1) := by rw [Nat.odd_iff]; omega
      have hj := (hf ⟨i.val-1, by omega⟩ i (by simp only; omega)).2 hk
      have := (f ⟨i.val-1, by omega⟩).isLt
      rw [Fin.lt_def] at hj; omega
  · have h1 : i.val % 2 = 1 := Nat.odd_iff.mp ho
    have hk : Even (i.val - 1) := by rw [Nat.even_iff]; omega
    have hj := (hf ⟨i.val-1, by omega⟩ i (by simp only; omega)).1 hk
    rw [Fin.lt_def] at hj; omega

private lemma shift_card (n m : ℕ) (hn : 1 ≤ n) :
    (univ.filter (Strict (N := n+1) (m := m+2))).card =
      (univ.filter (Weak (N := n+1) (m := m+1))).card := by
  apply card_nbij' (fun f i => ⟨min ((f i).val - i.val % 2) m, by omega⟩)
    (fun g i => ⟨(g i).val + i.val % 2, by have := (g i).isLt; have := Nat.mod_lt i.val two_pos; omega⟩)
  · intro f hf
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hf ⊢
    intro i j hij
    have bi := strict_bounds hn hf i
    have bj := strict_bounds hn hf j
    constructor
    · intro he
      have h := (hf i j hij).1 he
      have h0 : i.val % 2 = 0 := Nat.even_iff.mp he
      rw [Fin.lt_def] at h; rw [Fin.le_def]; simp only; omega
    · intro ho
      have h := (hf i j hij).2 ho
      have h1 : i.val % 2 = 1 := Nat.odd_iff.mp ho
      rw [Fin.lt_def] at h; rw [Fin.le_def]; simp only; omega
  · intro g hg
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hg ⊢
    intro i j hij
    constructor
    · intro he
      have h := (hg i j hij).1 he
      have h0 : i.val % 2 = 0 := Nat.even_iff.mp he
      rw [Fin.le_def] at h; rw [Fin.lt_def]; simp only; omega
    · intro ho
      have h := (hg i j hij).2 ho
      have h1 : i.val % 2 = 1 := Nat.odd_iff.mp ho
      rw [Fin.le_def] at h; rw [Fin.lt_def]; simp only; omega
  · intro f hf
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hf
    funext i
    have bi := strict_bounds hn hf i
    exact Fin.ext (by simp only; omega)
  · intro g _
    funext i
    have := (g i).isLt
    exact Fin.ext (by simp only; omega)

private lemma sum_by_returns (n : ℕ) (F : ℕ → ℕ) :
    ∑ s : {σ : Equiv.Perm (Fin (n+1)) // IsUpDown σ}, F (descNat s.val).card =
      ∑ k ∈ range (n+1), T (n+1) k * F k := by
  classical
  rw [← sum_subtype (univ.filter IsUpDown) (by simp) (fun σ => F (descNat σ).card)]
  rw [← sum_fiberwise_of_maps_to' (g := fun σ => (descNat σ).card) (t := range (n+1))
    (fun σ _ => mem_range.mpr (Nat.lt_succ_of_le (by simpa using card_le_card (descNat_subset σ))))]
  apply sum_congr rfl
  intro k _
  rw [sum_const, smul_eq_mul, filter_filter]
  congr 1
  unfold T
  congr 1
  apply filter_congr
  intro σ _
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, (bigReturns_eq σ h1).trans h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, (bigReturns_eq σ h1).symm.trans h2⟩

private lemma returns_lt {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin (n+1))) (hσ : IsUpDown σ) :
    (descNat σ).card < n := by
  have hle : (descNat σ).card ≤ n := by simpa using card_le_card (descNat_subset σ)
  rcases hle.lt_or_eq with h | h
  · exact h
  · exfalso
    have hall : descNat σ = range n :=
      eq_of_subset_of_card_le (descNat_subset σ) (by rw [card_range, h])
    have hbig : ∀ i : Fin n, (σ.symm i.succ).val + 1 < (σ.symm i.castSucc).val := fun i =>
      (desc_iff_big hσ (by simp)).1 ((mem_descNat σ i).1 (hall ▸ mem_range.mpr i.isLt))
    have key : ∀ j (hj : j ≤ n), 2 * j + (σ.symm ⟨j, by omega⟩).val ≤ (σ.symm 0).val := by
      intro j hj
      induction j with
      | zero => simp
      | succ j ih =>
        have h1 := hbig ⟨j, by omega⟩
        have h2 := ih (by omega)
        simp at h1
        omega
    have h3 := key n le_rfl
    have h4 := (σ.symm 0).isLt
    omega

private lemma T_top {n : ℕ} (hn : 1 ≤ n) : T (n+1) n = 0 := by
  unfold T
  rw [card_eq_zero, filter_eq_empty_iff]
  rintro σ - ⟨h1, h2⟩
  have := returns_lt hn σ h1
  rw [← bigReturns_eq σ h1] at this
  omega

private lemma triangular (p : ℕ) (u : ℕ → ℤ)
    (h : ∀ j, ∑ k ∈ range p, u k * ((j + k + 2).choose (p + 1) : ℤ) = 0) :
    ∀ k < p, u k = 0 := by
  have step : ∀ t, ∀ k < p, p - 1 - k = t → u k = 0 := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro k hk ht
      have hj := h t
      rw [sum_eq_single k] at hj
      · rw [show t + k + 2 = p + 1 by omega, Nat.choose_self] at hj
        simpa using hj
      · intro b hb hbk
        have hb' := mem_range.mp hb
        rcases lt_or_gt_of_ne hbk with hlt | hgt
        · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
        · rw [ih (p - 1 - b) (by omega) b hb' rfl]; simp
      · intro hk'; exact absurd (mem_range.mpr hk) hk'
  exact fun k hk => step _ k hk rfl

private lemma T_symm (n : ℕ) (hn : 1 ≤ n) : ∀ k < n, T (n+1) k = T (n+1) (n - 1 - k) := by
  have key : ∀ m, ∑ k ∈ range (n+1), T (n+1) k * (m + 2 + k).choose (n+1) =
      ∑ k ∈ range (n+1), T (n+1) k * (m + 1 + (n - k)).choose (n+1) := by
    intro m
    rw [← sum_by_returns n (fun d => (m + 2 + d).choose (n+1)),
      ← sum_by_returns n (fun d => (m + 1 + (n - d)).choose (n+1)),
      ← strict_card, ← weak_card_nat, shift_card n m hn]
  have key2 : ∀ m, ∑ k ∈ range n, ((T (n+1) k : ℤ) - T (n+1) (n - 1 - k)) *
      ((m + k + 2).choose (n+1) : ℤ) = 0 := by
    intro m
    have h := key m
    simp only [sum_range_succ, T_top hn, zero_mul, add_zero] at h
    rw [← sum_range_reflect (fun k => T (n+1) k * (m + 1 + (n - k)).choose (n+1)) n] at h
    have h' : ∑ k ∈ range n, T (n+1) k * (m + k + 2).choose (n+1) =
        ∑ k ∈ range n, T (n+1) (n - 1 - k) * (m + k + 2).choose (n+1) := by
      rw [sum_congr rfl (fun k _ => by rw [show m + k + 2 = m + 2 + k by omega]), h]
      exact sum_congr rfl fun k hk => by rw [show m + 1 + (n - (n - 1 - k)) = m + k + 2 by
        have := mem_range.mp hk; omega]
    have h'' := congrArg (fun z : ℕ => (z : ℤ)) h'
    push_cast at h''
    simp only [sub_mul, sum_sub_distrib, h'', sub_self]
  intro k hk
  have := triangular n _ key2 k hk
  omega

private lemma row_col (n : ℕ) : a n = M n 3 ∧ M n 3 = M 3 n := by
  refine ⟨rfl, ?_⟩
  unfold M
  have h := T_symm (n+4) (by omega) n (by omega)
  rw [show n + 3 + 2 = n + 4 + 1 by omega, show 3 + n + 2 = n + 4 + 1 by omega, h,
    show n + 4 - 1 - n = 3 by omega]

end OMA.P_oeis_a205493_c2.ZigzagCoefficient

open OMA.P_oeis_a205493_c2 OMA.P_oeis_a205493_c2.ZigzagCoefficient

theorem OMA.solution : type_of% @OMA.S_oeis_a205493_c2.main := by
  refine ⟨row_col, ?_⟩
  apply limit_of_identity
  intro n
  rw [count_identity n, walk_identity n 4 (by decide) (by decide),
    walk_identity n 3 (by decide) (by decide), walk_identity n 2 (by decide) (by decide),
    walk_identity n 1 (by decide) (by decide)]
