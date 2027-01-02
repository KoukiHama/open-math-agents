import OMAStatements.S_mo_454369_c2
import Mathlib

namespace ThetaRows
open OMA.S_mo_454369_c2 Real

/-- Summability of the shifted Gaussian series. -/
lemma summ {q : ℝ} (h0 : 0 < q) (h1 : q < 1) (c : ℝ) :
    Summable (fun n : ℤ => q ^ (((n : ℝ) + c) ^ 2)) := by
  set T : ℝ := -Real.log q / π with hTd
  have hl : Real.log q < 0 := Real.log_neg h0 h1
  have hT : 0 < T := div_pos (by linarith) pi_pos
  have hlog : Real.log q = -π * T := by rw [hTd]; field_simp
  refine (summable_pow_mul_jacobiTheta₂_term_bound (T * |c|) hT 0).of_nonneg_of_le
    (fun n => (rpow_pos_of_pos h0 _).le) (fun n => ?_)
  rw [pow_zero, one_mul, rpow_def_of_pos h0, hlog]
  apply Real.exp_le_exp.mpr
  have h2 : -(|c| * |(n : ℝ)|) ≤ (n : ℝ) * c := by
    rw [mul_comm |c|, ← abs_mul]; exact neg_abs_le _
  have h3 : T * (n : ℝ) ^ 2 - 2 * (T * |c|) * |(n : ℝ)| ≤ T * ((n : ℝ) + c) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left h2 hT.le, mul_nonneg hT.le (sq_nonneg c)]
  have h4 := mul_le_mul_of_nonneg_left h3 pi_pos.le
  push_cast
  linarith

/-- Splitting the integer lattice by the parity of the coordinate sum. -/
noncomputable def split : (ℤ × ℤ) ⊕ (ℤ × ℤ) ≃ ℤ × ℤ :=
  Equiv.ofBijective
    (Sum.elim (fun p => (p.1 + p.2, p.1 - p.2)) (fun p => (p.1 + p.2 + 1, p.1 - p.2))) (by
      constructor
      · rintro (⟨a, b⟩ | ⟨a, b⟩) (⟨c, d⟩ | ⟨c, d⟩) h <;>
          simp only [Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at h
        · rw [show a = c by omega, show b = d by omega]
        · omega
        · omega
        · rw [show a = c by omega, show b = d by omega]
      · rintro ⟨m, n⟩
        rcases Int.even_or_odd' (m + n) with ⟨k, hk | hk⟩
        · exact ⟨Sum.inl (k, k - n), by simp only [Sum.elim_inl, Prod.mk.injEq]; omega⟩
        · exact ⟨Sum.inr (k, k - n), by simp only [Sum.elim_inr, Prod.mk.injEq]; omega⟩)

lemma prod_split {f g : ℤ → ℝ} (hf : Summable f) (hg : Summable g) :
    (∑' n, f n) * (∑' n, g n) =
      (∑' p : ℤ × ℤ, f (p.1 + p.2) * g (p.1 - p.2)) +
      ∑' p : ℤ × ℤ, f (p.1 + p.2 + 1) * g (p.1 - p.2) := by
  have hs : Summable (fun z : ℤ × ℤ => f z.1 * g z.2) :=
    summable_mul_of_summable_norm hf.norm hg.norm
  rw [tsum_mul_tsum_of_summable_norm hf.norm hg.norm, ← split.tsum_eq]
  have hs' := (split.summable_iff).mpr hs
  exact Summable.tsum_sum (hs'.comp_injective Sum.inl_injective)
    (hs'.comp_injective Sum.inr_injective)

lemma prod_join {f g : ℤ → ℝ} (hf : Summable f) (hg : Summable g) :
    (∑' p : ℤ × ℤ, f p.1 * g p.2) = (∑' n, f n) * (∑' n, g n) :=
  (tsum_mul_tsum_of_summable_norm hf.norm hg.norm).symm

lemma sgn_abs (n : ℤ) : |(-1 : ℝ) ^ n| = 1 := by
  rcases Int.even_or_odd n with h | h
  · simp [h.neg_one_zpow]
  · simp [h.neg_one_zpow]

lemma sgn_mul (a b : ℤ) : (-1 : ℝ) ^ (a + b) * (-1) ^ (a - b) = 1 := by
  rw [← zpow_add₀ (by norm_num), show a + b + (a - b) = 2 * a by ring]
  exact (even_two_mul a).neg_one_zpow

lemma sgn_sub (a b : ℤ) : (-1 : ℝ) ^ (a - b) = (-1) ^ a * (-1) ^ b := by
  rw [← zpow_add₀ (by norm_num), show a - b = a + b - 2 * b by ring, zpow_sub₀ (by norm_num),
    (even_two_mul b).neg_one_zpow, div_one]

lemma sq_rpow {q : ℝ} (h0 : 0 < q) (x : ℝ) : (q ^ 2) ^ x = q ^ (2 * x) := by
  rw [rpow_mul h0.le]; norm_num

section
variable {q : ℝ} (h0 : 0 < q) (h1 : q < 1)
include h0 h1

lemma s3 : Summable (fun n : ℤ => q ^ ((n : ℝ) ^ 2)) := by simpa using summ h0 h1 0

lemma s2 : Summable (fun n : ℤ => q ^ (((n : ℝ) + 1 / 2) ^ 2)) := summ h0 h1 (1 / 2)

lemma s4 : Summable (fun n : ℤ => (-1 : ℝ) ^ n * q ^ ((n : ℝ) ^ 2)) := by
  refine Summable.of_norm_bounded (s3 h0 h1) (fun n => ?_)
  rw [norm_mul, Real.norm_eq_abs, sgn_abs, one_mul, Real.norm_of_nonneg (rpow_pos_of_pos h0 _).le]

lemma s2' : Summable (fun n : ℤ => (-1 : ℝ) ^ n * q ^ (((n : ℝ) + 1 / 2) ^ 2)) := by
  refine Summable.of_norm_bounded (s2 h0 h1) (fun n => ?_)
  rw [norm_mul, Real.norm_eq_abs, sgn_abs, one_mul, Real.norm_of_nonneg (rpow_pos_of_pos h0 _).le]

lemma q20 : 0 < q ^ 2 := by positivity
lemma q21 : q ^ 2 < 1 := by nlinarith

/-- theta_3(q)^2 = theta_3(q^2)^2 + theta_2(q^2)^2. -/
lemma three_sq : theta3 q * theta3 q = theta3 (q ^ 2) * theta3 (q ^ 2)
    + theta2 (q ^ 2) * theta2 (q ^ 2) := by
  have a := q20 h0 h1; have b := q21 h0 h1
  unfold theta3 theta2
  rw [prod_split (s3 h0 h1) (s3 h0 h1), ← prod_join (s3 a b) (s3 a b),
    ← prod_join (s2 a b) (s2 a b)]
  congr 1 <;> refine tsum_congr fun p => ?_ <;>
    · simp only [sq_rpow h0, ← rpow_add h0]
      congr 1; push_cast; ring

/-- theta_4(q)^2 = theta_3(q^2)^2 - theta_2(q^2)^2. -/
lemma four_sq : theta4 q * theta4 q = theta3 (q ^ 2) * theta3 (q ^ 2)
    - theta2 (q ^ 2) * theta2 (q ^ 2) := by
  have a := q20 h0 h1; have b := q21 h0 h1
  unfold theta4 theta3 theta2
  rw [prod_split (s4 h0 h1) (s4 h0 h1), ← prod_join (s3 a b) (s3 a b),
    ← prod_join (s2 a b) (s2 a b), sub_eq_add_neg, ← tsum_neg]
  congr 1 <;> refine tsum_congr fun p => ?_
  · rw [mul_mul_mul_comm, sgn_mul, one_mul]
    simp only [sq_rpow h0, ← rpow_add h0]
    congr 1; push_cast; ring
  · rw [mul_mul_mul_comm, zpow_add_one₀ (by norm_num), mul_right_comm ((-1 : ℝ) ^ (p.1 + p.2)),
      sgn_mul, one_mul, neg_one_mul]
    simp only [sq_rpow h0, ← rpow_add h0]
    congr 2; push_cast; ring

/-- theta_2(q)^2 = 2 theta_2(q^2) theta_3(q^2). -/
lemma two_sq : theta2 q * theta2 q = 2 * (theta2 (q ^ 2) * theta3 (q ^ 2)) := by
  have a := q20 h0 h1; have b := q21 h0 h1
  have shift : theta3 (q ^ 2) = ∑' n : ℤ, (q ^ 2) ^ (((n : ℝ) + 1) ^ 2) := by
    unfold theta3
    rw [← (Equiv.addRight (1 : ℤ)).tsum_eq]
    simp
  have e1 : theta2 (q ^ 2) * theta3 (q ^ 2) =
      ∑' p : ℤ × ℤ, q ^ ((((p.1 + p.2 : ℤ) : ℝ) + 1 / 2) ^ 2) *
        q ^ ((((p.1 - p.2 : ℤ) : ℝ) + 1 / 2) ^ 2) := by
    unfold theta2 theta3
    rw [← prod_join (s2 a b) (s3 a b)]
    refine tsum_congr fun p => ?_
    simp only [sq_rpow h0, ← rpow_add h0]
    congr 1; push_cast; ring
  have e2 : theta3 (q ^ 2) * theta2 (q ^ 2) =
      ∑' p : ℤ × ℤ, q ^ ((((p.1 + p.2 + 1 : ℤ) : ℝ) + 1 / 2) ^ 2) *
        q ^ ((((p.1 - p.2 : ℤ) : ℝ) + 1 / 2) ^ 2) := by
    rw [shift]
    unfold theta2
    rw [← prod_join (summ a b 1) (s2 a b)]
    refine tsum_congr fun p => ?_
    simp only [sq_rpow h0, ← rpow_add h0]
    congr 1; push_cast; ring
  have e3 : theta2 q * theta2 q = theta2 (q ^ 2) * theta3 (q ^ 2)
      + theta3 (q ^ 2) * theta2 (q ^ 2) := by
    rw [e1, e2]; exact prod_split (s2 h0 h1) (s2 h0 h1)
  rw [e3]; ring

/-- The alternating half-integer series cancels. -/
lemma alt_zero : (∑' n : ℤ, (-1 : ℝ) ^ n * q ^ (((n : ℝ) + 1 / 2) ^ 2)) = 0 := by
  have h := (Equiv.subLeft (-1 : ℤ)).tsum_eq
    (fun n : ℤ => (-1 : ℝ) ^ n * q ^ (((n : ℝ) + 1 / 2) ^ 2))
  have h2 : ∀ n : ℤ, (-1 : ℝ) ^ ((Equiv.subLeft (-1 : ℤ)) n) *
      q ^ ((((Equiv.subLeft (-1 : ℤ)) n : ℤ) + 1 / 2 : ℝ) ^ 2)
      = -((-1 : ℝ) ^ n * q ^ (((n : ℝ) + 1 / 2) ^ 2)) := by
    intro n
    rw [Equiv.subLeft_apply, sgn_sub, zpow_neg_one]
    have : ((((-1 - n : ℤ) : ℝ)) + 1 / 2) ^ 2 = ((n : ℝ) + 1 / 2) ^ 2 := by push_cast; ring
    rw [this]; norm_num
  rw [tsum_congr h2, tsum_neg] at h
  linarith

/-- theta_3(q) theta_4(q) = theta_4(q^2)^2. -/
lemma three_four : theta3 q * theta4 q = theta4 (q ^ 2) * theta4 (q ^ 2) := by
  have a := q20 h0 h1; have b := q21 h0 h1
  have e2 : (∑' p : ℤ × ℤ, q ^ (((p.1 + p.2 + 1 : ℤ) : ℝ) ^ 2) *
        ((-1 : ℝ) ^ (p.1 - p.2) * q ^ (((p.1 - p.2 : ℤ) : ℝ) ^ 2))) = 0 := by
    rw [← mul_zero (∑' n : ℤ, (-1 : ℝ) ^ n * (q ^ 2) ^ (((n : ℝ) + 1 / 2) ^ 2)),
      ← alt_zero a b, ← prod_join (s2' a b) (s2' a b)]
    refine tsum_congr fun p => ?_
    rw [mul_mul_mul_comm, ← sgn_sub, mul_left_comm]
    simp only [sq_rpow h0, ← rpow_add h0]
    congr 2; push_cast; ring
  unfold theta3 theta4
  rw [prod_split (s3 h0 h1) (s4 h0 h1), e2, add_zero, ← prod_join (s4 a b) (s4 a b)]
  refine tsum_congr fun p => ?_
  rw [mul_mul_mul_comm, ← sgn_sub, mul_left_comm]
  simp only [sq_rpow h0, ← rpow_add h0]
  congr 2; push_cast; ring

lemma pos3 : 0 < theta3 q :=
  (s3 h0 h1).tsum_pos (fun _ => (rpow_pos_of_pos h0 _).le) 0 (rpow_pos_of_pos h0 _)

lemma pos2 : 0 < theta2 q :=
  (s2 h0 h1).tsum_pos (fun _ => (rpow_pos_of_pos h0 _).le) 0 (rpow_pos_of_pos h0 _)

lemma jacobi : theta3 q ^ 4 = theta2 q ^ 4 + theta4 q ^ 4 := by
  have h3 := three_sq h0 h1
  have h4 := four_sq h0 h1
  have h2 := two_sq h0 h1
  calc theta3 q ^ 4 = (theta3 q * theta3 q) ^ 2 := by ring
    _ = (theta2 q * theta2 q) ^ 2 + (theta4 q * theta4 q) ^ 2 := by rw [h3, h4, h2]; ring
    _ = _ := by ring

end

lemma nome_pos (n : ℕ) : 0 < nome n := Real.exp_pos _

lemma nome_lt {n : ℕ} (hn : 0 < n) : nome n < 1 := by
  unfold nome
  rw [Real.exp_lt_one_iff]
  have : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  nlinarith [pi_pos, mul_pos pi_pos this]

lemma nome_four (n : ℕ) : nome (4 * n) = nome n ^ 2 := by
  unfold nome
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  ring

/-- At q = exp(-pi) Poisson summation exchanges theta_2 and theta_4. -/
lemma two_eq_four : theta2 (nome 1) = theta4 (nome 1) := by
  have hn : ∀ x : ℝ, nome 1 ^ x = Real.exp (-π * x) := by
    intro x
    unfold nome
    rw [← Real.exp_mul]; simp
  have key := Complex.tsum_exp_neg_quadratic (a := 1) (by simp) (-1 / 2)
  unfold theta2 theta4
  simp only [hn]
  have l : ∀ n : ℤ, Complex.exp (-π * 1 * n ^ 2 + 2 * π * (-1 / 2) * n)
      = Complex.exp (π / 4) * ((Real.exp (-π * ((n : ℝ) + 1 / 2) ^ 2) : ℝ) : ℂ) := by
    intro n
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  have r : ∀ n : ℤ, Complex.exp (-π / 1 * (n + Complex.I * (-1 / 2)) ^ 2)
      = Complex.exp (π / 4) * (((-1 : ℝ) ^ n * Real.exp (-π * (n : ℝ) ^ 2) : ℝ) : ℂ) := by
    intro n
    have hs : ((-1 : ℂ)) ^ n = Complex.exp (n * (π * Complex.I)) := by
      rw [Complex.exp_int_mul, Complex.exp_pi_mul_I]
    push_cast
    rw [hs, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    linear_combination (-(π : ℂ) / 4) * Complex.I_sq
  rw [tsum_congr l, tsum_congr r, tsum_mul_left, tsum_mul_left, Complex.one_cpow, div_one,
    one_mul] at key
  have k2 := mul_left_cancel₀ (Complex.exp_ne_zero _) key
  rw [← Complex.ofReal_tsum, ← Complex.ofReal_tsum] at k2
  exact Complex.ofReal_injective k2

lemma ratioQ_four (n : ℕ) (hn : 0 < n) : ratioQ n ^ 4 = ratioP n ^ 4 - 1 := by
  have j := jacobi (nome_pos n) (nome_lt hn)
  have p2 := (pos2 (nome_pos n) (nome_lt hn)).ne'
  unfold ratioQ ratioP
  rw [div_pow, div_pow, eq_sub_iff_add_eq, div_add_one (pow_ne_zero _ p2), j, add_comm]

lemma ratioR_four (n : ℕ) (hn : 0 < n) : ratioR n ^ 4 * ratioP n ^ 4 = ratioQ n ^ 4 := by
  have p2 := (pos2 (nome_pos n) (nome_lt hn)).ne'
  have p3 := (pos3 (nome_pos n) (nome_lt hn)).ne'
  unfold ratioQ ratioP ratioR
  field_simp

lemma landen (n : ℕ) (hn : 0 < n) :
    ratioR (4 * n) ^ 2 = 2 * ratioR n / (1 + ratioR n ^ 2) := by
  have h0 := nome_pos n
  have h1 := nome_lt hn
  have p3 := pos3 h0 h1
  have pA := pos3 (q20 h0 h1) (q21 h0 h1)
  have a := three_sq h0 h1
  have b := four_sq h0 h1
  have c := three_four h0 h1
  unfold ratioR
  rw [nome_four]
  have e : theta3 (nome n) ^ 2 + theta4 (nome n) ^ 2 = 2 * theta3 (nome n ^ 2) ^ 2 := by
    linear_combination a + b
  have e' : 1 + (theta4 (nome n) / theta3 (nome n)) ^ 2
      = 2 * theta3 (nome n ^ 2) ^ 2 / theta3 (nome n) ^ 2 := by
    rw [← e]; field_simp
  rw [e', div_pow, show theta4 (nome n ^ 2) ^ 2 = theta3 (nome n) * theta4 (nome n) by
    rw [c]; ring]
  field_simp

lemma row_one : ratioP 1 ^ 4 - 2 = 0 ∧ ratioQ 1 - 1 = 0 ∧ 2 * ratioR 1 ^ 4 - 1 = 0 := by
  have q1 : ratioQ 1 = 1 := by
    unfold ratioQ
    rw [← two_eq_four, div_self (pos2 (nome_pos 1) (nome_lt one_pos)).ne']
  have a := ratioQ_four 1 one_pos
  have b := ratioR_four 1 one_pos
  rw [q1] at a b
  have a' : ratioP 1 ^ 4 = 2 := by linarith
  rw [a'] at b
  refine ⟨by linarith, by linarith, by linarith⟩

lemma row_four : ratioP 4 ^ 2 - 2 * ratioP 4 - 1 = 0 ∧
      ratioQ 4 ^ 8 - 32 * ratioQ 4 ^ 4 - 32 = 0 ∧
      ratioR 4 ^ 8 + 32 * ratioR 4 ^ 4 - 32 = 0 := by
  have h0 := nome_pos 1
  have h1 := nome_lt one_pos
  have p2 := pos2 (q20 h0 h1) (q21 h0 h1)
  have hP : ratioP 4 ^ 2 - 2 * ratioP 4 - 1 = 0 := by
    have b := four_sq h0 h1
    have c := two_sq h0 h1
    rw [two_eq_four] at c
    have n4 : nome 4 = nome 1 ^ 2 := nome_four 1
    unfold ratioP
    rw [n4]
    field_simp
    linear_combination c - b
  have a := ratioQ_four 4 (by norm_num)
  have b := ratioR_four 4 (by norm_num)
  have pp : 0 < ratioP 4 := by
    have h0 := nome_pos 4
    have h1 : nome 4 < 1 := nome_lt (by norm_num)
    exact div_pos (pos3 h0 h1) (pos2 h0 h1)
  set x := ratioP 4
  have x4 : x ^ 4 = 12 * x + 5 := by linear_combination (x ^ 2 + 2 * x + 5) * hP
  have hQ : ratioQ 4 ^ 4 = 12 * x + 4 := by rw [a, x4]; ring
  have hQ8 : ratioQ 4 ^ 8 - 32 * ratioQ 4 ^ 4 - 32 = 0 := by
    rw [show ratioQ 4 ^ 8 = (ratioQ 4 ^ 4) ^ 2 by ring, hQ]
    linear_combination 144 * hP
  refine ⟨hP, hQ8, ?_⟩
  have hR : ratioR 4 ^ 4 * (12 * x + 5) = 12 * x + 4 := by rw [← x4, b, hQ]
  have hD : (12 * x + 5) ^ 2 ≠ 0 := by positivity
  apply mul_right_cancel₀ hD
  rw [show ratioR 4 ^ 8 = (ratioR 4 ^ 4) ^ 2 by ring]
  set r := ratioR 4 ^ 4
  linear_combination (r * (12 * x + 5) + (12 * x + 4) + 32 * (12 * x + 5)) * hR + 144 * hP

end ThetaRows

theorem OMA.solution : type_of% @OMA.S_mo_454369_c2.main := by
  exact ⟨fun q h0 h1 => ThetaRows.jacobi h0 h1, ThetaRows.landen, ThetaRows.row_one,
    ThetaRows.row_four⟩
