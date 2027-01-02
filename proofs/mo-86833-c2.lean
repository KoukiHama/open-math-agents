import OMAStatements.S_mo_86833_c2
import Mathlib

open OMA.S_mo_86833_c2 MeasureTheory intervalIntegral

namespace OMA.P_mo_86833_c2

private lemma integral_char (m : ℤ) :
    ∫ α in (0:ℝ)..1, addChar (α * m) = if m = 0 then 1 else 0 := by
  split_ifs with h
  · subst h; simp [addChar]
  · have hc : (2 * Real.pi * Complex.I * m : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero, h]
    have hf : (fun α : ℝ => addChar (α * m)) =
        fun α : ℝ => Complex.exp ((2 * Real.pi * Complex.I * m) * (α : ℂ)) := by
      funext α; simp only [addChar]; push_cast; ring_nf
    rw [hf, integral_exp_mul_complex hc]
    have h1 : Complex.exp (2 * Real.pi * Complex.I * m * ((1:ℝ):ℂ)) = 1 := by
      rw [← Complex.exp_int_mul_two_pi_mul_I m]; congr 1; push_cast; ring
    rw [h1]; simp

private lemma norm_addChar (t : ℝ) : ‖addChar t‖ = 1 := by
  unfold addChar
  have h : (2 * Real.pi * Complex.I * (t : ℂ)) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma addChar_add (u v : ℝ) : addChar (u + v) = addChar u * addChar v := by
  unfold addChar
  rw [Complex.ofReal_add, mul_add, Complex.exp_add]

private lemma addChar_periodic (u : ℝ) (z : ℤ) : addChar (u + z) = addChar u := by
  rw [addChar_add]
  have hz : addChar (z : ℝ) = 1 := by
    unfold addChar
    rw [show (2 * Real.pi * Complex.I * ((z : ℝ) : ℂ)) = (z : ℂ) * (2 * Real.pi * Complex.I) by
      push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I z
  rw [hz, mul_one]

private lemma norm_addChar_sub (u v : ℝ) : ‖addChar u - addChar v‖ ≤ 2 * Real.pi * |u - v| := by
  set t : ℝ := 2 * Real.pi * (u - v)
  have h1 : addChar u - addChar v = addChar v * (Complex.exp ((t : ℂ) * Complex.I) - 1) := by
    rw [mul_sub, mul_one]
    congr 1
    unfold addChar
    rw [← Complex.exp_add]
    congr 1
    simp only [t]
    push_cast
    ring
  rw [h1, norm_mul, norm_addChar, one_mul]
  have hsq : ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ^ 2 ≤ t ^ 2 := by
    rw [Complex.exp_mul_I, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.add_re, Complex.cos_ofReal_re,
      Complex.mul_re, Complex.sin_ofReal_re, Complex.I_re, mul_zero, Complex.sin_ofReal_im,
      Complex.I_im, mul_one, sub_self, add_zero, Complex.one_re, Complex.sub_im, Complex.add_im,
      Complex.cos_ofReal_im, Complex.mul_im, zero_add, Complex.one_im, sub_zero]
    have hsc := Real.sin_sq_add_cos_sq t
    have hcos := Real.one_sub_sq_div_two_le_cos (x := t)
    nlinarith
  have habs : ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ≤ |t| := by
    nlinarith [sq_abs t, norm_nonneg (Complex.exp ((t : ℂ) * Complex.I) - 1), abs_nonneg t]
  calc ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ≤ |t| := habs
    _ = 2 * Real.pi * |u - v| := by simp [t, abs_mul, abs_of_pos Real.pi_pos]

private lemma pow_sub_le (k : ℕ) (P x y : ℝ) (hx0 : 0 ≤ x) (hxP : x ≤ P)
    (hy0 : 0 ≤ y) (hyP : y ≤ P) :
    |x ^ k - y ^ k| ≤ (k : ℝ) * P ^ (k - 1) * |x - y| := by
  rcases k with _ | k
  · simp
  · rw [← geom_sum₂_mul x y (k + 1), abs_mul]
    have hsum : |∑ i ∈ Finset.range (k + 1), x ^ i * y ^ (k - i)| ≤ ((k + 1 : ℕ) : ℝ) * P ^ k := by
      calc |∑ i ∈ Finset.range (k + 1), x ^ i * y ^ (k - i)|
          ≤ ∑ i ∈ Finset.range (k + 1), |x ^ i * y ^ (k - i)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ Finset.range (k + 1), P ^ k := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            rw [abs_of_nonneg (mul_nonneg (pow_nonneg hx0 _) (pow_nonneg hy0 _))]
            calc x ^ i * y ^ (k - i) ≤ P ^ i * P ^ (k - i) :=
                  mul_le_mul (pow_le_pow_left₀ hx0 hxP i) (pow_le_pow_left₀ hy0 hyP (k - i))
                    (pow_nonneg hy0 _) (pow_nonneg (hx0.trans hxP) _)
              _ = P ^ (i + (k - i)) := (pow_add P i (k - i)).symm
              _ = P ^ k := by rw [Nat.add_sub_of_le hik]
        _ = ((k + 1 : ℕ) : ℝ) * P ^ k := by simp
    have hP0 : 0 ≤ P := hx0.trans hxP
    simpa [Nat.add_sub_cancel, mul_comm, mul_left_comm, mul_assoc] using
      mul_le_mul_of_nonneg_left hsum (abs_nonneg (x - y))

private lemma norm_arithFactor_div_le (k q : ℕ) (a : ℤ) (hq : 1 ≤ q) :
    ‖(q : ℂ)⁻¹ * arithFactor k q a‖ ≤ 1 := by
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have hS : ‖arithFactor k q a‖ ≤ (q : ℝ) := by
    calc ‖arithFactor k q a‖
        ≤ ∑ r ∈ Finset.range q, ‖addChar ((a : ℝ) * (r : ℝ) ^ k / q)‖ := norm_sum_le _ _
      _ = (q : ℝ) := by simp [norm_addChar]
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  calc (q : ℝ)⁻¹ * ‖arithFactor k q a‖ ≤ (q : ℝ)⁻¹ * q :=
        mul_le_mul_of_nonneg_left hS (inv_nonneg.mpr hq0.le)
    _ = 1 := inv_mul_cancel₀ hq0.ne'

private lemma block_arith_eq (k q m : ℕ) (a : ℤ) (hq : 1 ≤ q) :
    ∑ r ∈ Finset.Icc 1 q, addChar ((a : ℝ) / q * ((m * q + r : ℕ) : ℝ) ^ k) =
      arithFactor k q a := by
  have hper : ∀ r : ℕ,
      addChar ((a : ℝ) / q * ((m * q + r : ℕ) : ℝ) ^ k) =
        addChar ((a : ℝ) * (r : ℝ) ^ k / q) := by
    intro r
    have hmod : ((m * q + r : ℕ) : ℤ) ^ k ≡ (r : ℤ) ^ k [ZMOD (q : ℤ)] := by
      apply Int.ModEq.pow
      have : ((m * q + r : ℕ) : ℤ) = (r : ℤ) + (q : ℤ) * (m : ℤ) := by push_cast; ring
      rw [this]
      exact Int.modEq_add_fac_self
    obtain ⟨z, hz⟩ := hmod.symm.dvd
    have hreal : ((a : ℝ) / q * ((m * q + r : ℕ) : ℝ) ^ k) =
        ((a : ℝ) * (r : ℝ) ^ k / q) + ((a * z : ℤ) : ℝ) := by
      have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
      have hz' : (((m * q + r : ℕ) : ℝ) ^ k) = (r : ℝ) ^ k + (q : ℝ) * (z : ℝ) := by
        have := congrArg (Int.cast (R := ℝ)) hz
        push_cast at this
        rw [Nat.cast_add, Nat.cast_mul]
        linarith
      rw [hz']
      push_cast
      field_simp [hq0]
    rw [hreal, addChar_periodic]
  simp_rw [hper]
  unfold arithFactor
  have hq_eq : addChar ((a : ℝ) * (q : ℝ) ^ k / q) = addChar ((a : ℝ) * (0 : ℝ) ^ k / q) := by
    rcases k with _ | k
    · simp
    · have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
      have : (a : ℝ) * (q : ℝ) ^ (k + 1) / q = 0 + ((a * (q : ℤ) ^ k : ℤ) : ℝ) := by
        push_cast
        rw [pow_succ]
        field_simp [hq0]
        ring
      rw [this, addChar_periodic]
      simp
  obtain ⟨q', rfl⟩ := Nat.exists_eq_add_of_le' hq
  rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_eq_add_Ico _ (by omega), hq_eq, add_comm]
  have hI : Finset.Icc 1 q' = Finset.Ico 1 (q' + 1) := by ext x; simp [Nat.lt_succ_iff]
  simp [hI]

private lemma major_arc_bound (k P q : ℕ) (a : ℤ) (β : ℝ) (hq : 1 ≤ q) :
    ‖genFun P k ((a : ℝ) / q + β) -
      (q : ℂ)⁻¹ * arithFactor k q a * archFactor P k β‖ ≤
      2 * (q : ℝ) + 4 * Real.pi * |β| * (k : ℝ) * (P : ℝ) ^ k * (q : ℝ) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  rcases Nat.eq_zero_or_pos P with rfl | hPpos
  · simp only [genFun, archFactor, Nat.cast_zero, intervalIntegral.integral_same, mul_zero,
      sub_zero, Finset.Icc_eq_empty (by omega : ¬ (1 ≤ 0)), Finset.sum_empty, norm_zero]
    positivity
  set M := P / q
  set R := P % q
  have hPeq : M * q + R = P := by
    rw [mul_comm]
    exact Nat.div_add_mod P q
  have hRlt : R < q := Nat.mod_lt P (by omega)
  have hgen_split : genFun P k ((a : ℝ) / q + β) =
      (∑ m ∈ Finset.range M, ∑ r ∈ Finset.Icc 1 q,
        addChar (((a : ℝ) / q + β) * ((m * q + r : ℕ) : ℝ) ^ k)) +
      ∑ x ∈ Finset.Icc (M * q + 1) P, addChar (((a : ℝ) / q + β) * (x : ℝ) ^ k) := by
    unfold genFun
    have hsplit : ∀ n : ℕ,
        ∑ x ∈ Finset.Icc 1 (n * q), addChar (((a : ℝ) / q + β) * (x : ℝ) ^ k) =
        ∑ m ∈ Finset.range n, ∑ r ∈ Finset.Icc 1 q,
          addChar (((a : ℝ) / q + β) * ((m * q + r : ℕ) : ℝ) ^ k) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
          rw [Finset.sum_range_succ, ← ih]
          have hmul : (n + 1) * q = n * q + q := by ring
          have h1 : Finset.Icc 1 ((n + 1) * q) =
              Finset.Icc 1 (n * q) ∪ Finset.Icc (n * q + 1) ((n + 1) * q) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
          have hdisj : Disjoint (Finset.Icc 1 (n * q)) (Finset.Icc (n * q + 1) ((n + 1) * q)) := by
            rw [Finset.disjoint_left]; intro x hx1 hx2
            simp only [Finset.mem_Icc] at hx1 hx2; omega
          rw [h1, Finset.sum_union hdisj]
          congr 1
          refine Finset.sum_bij (fun x _ => x - n * q) ?_ ?_ ?_ ?_
          · intro x hx; simp only [Finset.mem_Icc] at hx ⊢; omega
          · intro x1 hx1 x2 hx2 heq; simp only [Finset.mem_Icc] at hx1 hx2; omega
          · intro r hr; refine ⟨n * q + r, ?_, by omega⟩
            simp only [Finset.mem_Icc] at hr ⊢; omega
          · intro x hx; simp only [Finset.mem_Icc] at hx
            congr 3; exact_mod_cast (by omega : x = n * q + (x - n * q))
    have h1 : Finset.Icc 1 P = Finset.Icc 1 (M * q) ∪ Finset.Icc (M * q + 1) P := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 (M * q)) (Finset.Icc (M * q + 1) P) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_Icc] at hx1 hx2; omega
    rw [h1, Finset.sum_union hdisj, hsplit M]
  have harch_split : archFactor P k β =
      (∑ m ∈ Finset.range M, ∫ γ in ((m * q : ℕ) : ℝ)..(((m + 1) * q : ℕ) : ℝ),
        addChar (β * γ ^ k)) +
      ∫ γ in ((M * q : ℕ) : ℝ)..(P : ℝ), addChar (β * γ ^ k) := by
    unfold archFactor
    have hint : ∀ c d : ℝ, IntervalIntegrable (fun γ : ℝ => addChar (β * γ ^ k)) volume c d := by
      intro c d
      apply Continuous.intervalIntegrable
      unfold addChar
      fun_prop
    have hsum : ∀ n : ℕ,
        ∫ γ in (0 : ℝ)..((n * q : ℕ) : ℝ), addChar (β * γ ^ k) =
        ∑ m ∈ Finset.range n, ∫ γ in ((m * q : ℕ) : ℝ)..(((m + 1) * q : ℕ) : ℝ),
          addChar (β * γ ^ k) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
          rw [Finset.sum_range_succ, ← ih,
            intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)]
    rw [← hsum M, intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)]
  have hdiff_eq :
      genFun P k ((a : ℝ) / q + β) - (q : ℂ)⁻¹ * arithFactor k q a * archFactor P k β =
      (∑ m ∈ Finset.range M,
        ((∑ r ∈ Finset.Icc 1 q,
          addChar (((a : ℝ) / q + β) * ((m * q + r : ℕ) : ℝ) ^ k)) -
         (q : ℂ)⁻¹ * arithFactor k q a *
           ∫ γ in ((m * q : ℕ) : ℝ)..(((m + 1) * q : ℕ) : ℝ), addChar (β * γ ^ k))) +
      ((∑ x ∈ Finset.Icc (M * q + 1) P, addChar (((a : ℝ) / q + β) * (x : ℝ) ^ k)) -
       (q : ℂ)⁻¹ * arithFactor k q a *
         ∫ γ in ((M * q : ℕ) : ℝ)..(P : ℝ), addChar (β * γ ^ k)) := by
    rw [hgen_split, harch_split, mul_add, Finset.mul_sum, Finset.sum_sub_distrib]
    ring
  rw [hdiff_eq]
  have hblock : ∀ m ∈ Finset.range M,
      ‖(∑ r ∈ Finset.Icc 1 q,
          addChar (((a : ℝ) / q + β) * ((m * q + r : ℕ) : ℝ) ^ k)) -
        (q : ℂ)⁻¹ * arithFactor k q a *
          ∫ γ in ((m * q : ℕ) : ℝ)..(((m + 1) * q : ℕ) : ℝ), addChar (β * γ ^ k)‖ ≤
      4 * Real.pi * |β| * (k : ℝ) * (P : ℝ) ^ (k - 1) * (q : ℝ) ^ 2 := by
    intro m hm
    have hmM : m < M := Finset.mem_range.mp hm
    have hmP : (m + 1) * q ≤ P := by nlinarith
    set c : ℂ := addChar (β * ((m * q : ℕ) : ℝ) ^ k)
    have h1 : ‖(∑ r ∈ Finset.Icc 1 q,
          addChar (((a : ℝ) / q + β) * ((m * q + r : ℕ) : ℝ) ^ k)) -
        arithFactor k q a * c‖ ≤
        2 * Real.pi * |β| * (k : ℝ) * (P : ℝ) ^ (k - 1) * (q : ℝ) ^ 2 := by
      rw [← block_arith_eq k q m a hq, Finset.sum_mul, ← Finset.sum_sub_distrib]
      calc ‖∑ r ∈ Finset.Icc 1 q,
              (addChar (((a : ℝ) / q + β) * ((m * q + r : ℕ) : ℝ) ^ k) -
               addChar ((a : ℝ) / q * ((m * q + r : ℕ) : ℝ) ^ k) * c)‖
          ≤ ∑ r ∈ Finset.Icc 1 q,
              ‖addChar (((a : ℝ) / q + β) * ((m * q + r : ℕ) : ℝ) ^ k) -
               addChar ((a : ℝ) / q * ((m * q + r : ℕ) : ℝ) ^ k) * c‖ := norm_sum_le _ _
        _ ≤ ∑ _r ∈ Finset.Icc 1 q,
              (2 * Real.pi * |β| * (k : ℝ) * (P : ℝ) ^ (k - 1) * (q : ℝ)) := by
            refine Finset.sum_le_sum fun r hr => ?_
            have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
            have hrq : r ≤ q := (Finset.mem_Icc.mp hr).2
            rw [add_mul, addChar_add, ← mul_sub, norm_mul, norm_addChar, one_mul]
            calc ‖addChar (β * ((m * q + r : ℕ) : ℝ) ^ k) - c‖
                ≤ 2 * Real.pi * |β * ((m * q + r : ℕ) : ℝ) ^ k - β * ((m * q : ℕ) : ℝ) ^ k| :=
                  norm_addChar_sub _ _
              _ = 2 * Real.pi * |β| * |((m * q + r : ℕ) : ℝ) ^ k - ((m * q : ℕ) : ℝ) ^ k| := by
                  rw [← mul_sub, abs_mul]; ring
              _ ≤ 2 * Real.pi * |β| * ((k : ℝ) * (P : ℝ) ^ (k - 1) *
                    |((m * q + r : ℕ) : ℝ) - ((m * q : ℕ) : ℝ)|) := by
                  apply mul_le_mul_of_nonneg_left _ (by positivity)
                  exact pow_sub_le k P _ _ (by positivity) (by exact_mod_cast (by nlinarith : m * q + r ≤ P))
                    (by positivity) (by exact_mod_cast (by nlinarith : m * q ≤ P))
              _ ≤ 2 * Real.pi * |β| * ((k : ℝ) * (P : ℝ) ^ (k - 1) * (q : ℝ)) := by
                  apply mul_le_mul_of_nonneg_left _ (by positivity)
                  apply mul_le_mul_of_nonneg_left _ (by positivity)
                  have : ((m * q + r : ℕ) : ℝ) - ((m * q : ℕ) : ℝ) = (r : ℝ) := by push_cast; ring
                  rw [this, abs_of_nonneg (by positivity)]
                  exact_mod_cast hrq
              _ = 2 * Real.pi * |β| * (k : ℝ) * (P : ℝ) ^ (k - 1) * (q : ℝ) := by ring
        _ = 2 * Real.pi * |β| * (k : ℝ) * (P : ℝ) ^ (k - 1) * (q : ℝ) ^ 2 := by
            simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
            ring
    have h2 : ‖arithFactor k q a * c -
        (q : ℂ)⁻¹ * arithFactor k q a *
          ∫ γ in ((m * q : ℕ) : ℝ)..(((m + 1) * q : ℕ) : ℝ), addChar (β * γ ^ k)‖ ≤
        2 * Real.pi * |β| * (k : ℝ) * (P : ℝ) ^ (k - 1) * (q : ℝ) ^ 2 := by
      have hc_int : arithFactor k q a * c =
          (q : ℂ)⁻¹ * arithFactor k q a *
            ∫ _γ in ((m * q : ℕ) : ℝ)..(((m + 1) * q : ℕ) : ℝ), c := by
        rw [intervalIntegral.integral_const, Complex.real_smul]
        have hlen : ((((m + 1) * q : ℕ) : ℝ) - ((m * q : ℕ) : ℝ)) = (q : ℝ) := by
          push_cast; ring
        rw [hlen]
        have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
        field_simp [hqC]
        simp
      rw [hc_int, ← mul_sub, ← intervalIntegral.integral_sub
        intervalIntegrable_const (by apply Continuous.intervalIntegrable; unfold addChar; fun_prop),
        norm_mul]
      have hle_int : ‖∫ γ in ((m * q : ℕ) : ℝ)..(((m + 1) * q : ℕ) : ℝ), (c - addChar (β * γ ^ k))‖ ≤
          2 * Real.pi * |β| * (k : ℝ) * (P : ℝ) ^ (k - 1) * (q : ℝ) ^ 2 := by
        have hbound : ∀ γ ∈ Set.uIoc ((m * q : ℕ) : ℝ) (((m + 1) * q : ℕ) : ℝ),
            ‖c - addChar (β * γ ^ k)‖ ≤
              2 * Real.pi * |β| * (k : ℝ) * (P : ℝ) ^ (k - 1) * (q : ℝ) := by
          intro γ hγ
          have hle : ((m * q : ℕ) : ℝ) ≤ (((m + 1) * q : ℕ) : ℝ) := by
            exact_mod_cast (by nlinarith : m * q ≤ (m + 1) * q)
          rw [Set.uIoc_of_le hle] at hγ
          calc ‖c - addChar (β * γ ^ k)‖
              ≤ 2 * Real.pi * |β * ((m * q : ℕ) : ℝ) ^ k - β * γ ^ k| := norm_addChar_sub _ _
            _ = 2 * Real.pi * |β| * |((m * q : ℕ) : ℝ) ^ k - γ ^ k| := by
                rw [← mul_sub, abs_mul]; ring
            _ ≤ 2 * Real.pi * |β| * ((k : ℝ) * (P : ℝ) ^ (k - 1) * |((m * q : ℕ) : ℝ) - γ|) := by
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                exact pow_sub_le k P _ _ (by positivity)
                  (by exact_mod_cast (by nlinarith : m * q ≤ P))
                  (by linarith [hγ.1, Nat.cast_nonneg (α := ℝ) (m * q)])
                  (hγ.2.trans (by exact_mod_cast hmP))
            _ ≤ 2 * Real.pi * |β| * ((k : ℝ) * (P : ℝ) ^ (k - 1) * (q : ℝ)) := by
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                rw [abs_of_nonpos (by linarith [hγ.1])]
                have : (((m + 1) * q : ℕ) : ℝ) - ((m * q : ℕ) : ℝ) = (q : ℝ) := by
                  push_cast; ring
                linarith [hγ.2]
            _ = 2 * Real.pi * |β| * (k : ℝ) * (P : ℝ) ^ (k - 1) * (q : ℝ) := by ring
        calc ‖∫ γ in ((m * q : ℕ) : ℝ)..(((m + 1) * q : ℕ) : ℝ), (c - addChar (β * γ ^ k))‖
            ≤ (2 * Real.pi * |β| * (k : ℝ) * (P : ℝ) ^ (k - 1) * (q : ℝ)) *
                |(((m + 1) * q : ℕ) : ℝ) - ((m * q : ℕ) : ℝ)| :=
              intervalIntegral.norm_integral_le_of_norm_le_const hbound
          _ = 2 * Real.pi * |β| * (k : ℝ) * (P : ℝ) ^ (k - 1) * (q : ℝ) ^ 2 := by
              have : (((m + 1) * q : ℕ) : ℝ) - ((m * q : ℕ) : ℝ) = (q : ℝ) := by
                push_cast; ring
              rw [this, abs_of_pos hq0]
              ring
      calc ‖(q : ℂ)⁻¹ * arithFactor k q a‖ *
            ‖∫ γ in ((m * q : ℕ) : ℝ)..(((m + 1) * q : ℕ) : ℝ), (c - addChar (β * γ ^ k))‖
          ≤ 1 * (2 * Real.pi * |β| * (k : ℝ) * (P : ℝ) ^ (k - 1) * (q : ℝ) ^ 2) :=
            mul_le_mul (norm_arithFactor_div_le k q a hq) hle_int (norm_nonneg _) zero_le_one
        _ = 2 * Real.pi * |β| * (k : ℝ) * (P : ℝ) ^ (k - 1) * (q : ℝ) ^ 2 := one_mul _
    calc ‖(∑ r ∈ Finset.Icc 1 q,
            addChar (((a : ℝ) / q + β) * ((m * q + r : ℕ) : ℝ) ^ k)) -
          (q : ℂ)⁻¹ * arithFactor k q a *
            ∫ γ in ((m * q : ℕ) : ℝ)..(((m + 1) * q : ℕ) : ℝ), addChar (β * γ ^ k)‖
        = ‖((∑ r ∈ Finset.Icc 1 q,
              addChar (((a : ℝ) / q + β) * ((m * q + r : ℕ) : ℝ) ^ k)) -
            arithFactor k q a * c) +
           (arithFactor k q a * c -
            (q : ℂ)⁻¹ * arithFactor k q a *
              ∫ γ in ((m * q : ℕ) : ℝ)..(((m + 1) * q : ℕ) : ℝ), addChar (β * γ ^ k))‖ := by
          congr 1; ring
      _ ≤ ‖(∑ r ∈ Finset.Icc 1 q,
              addChar (((a : ℝ) / q + β) * ((m * q + r : ℕ) : ℝ) ^ k)) -
            arithFactor k q a * c‖ +
          ‖arithFactor k q a * c -
            (q : ℂ)⁻¹ * arithFactor k q a *
              ∫ γ in ((m * q : ℕ) : ℝ)..(((m + 1) * q : ℕ) : ℝ), addChar (β * γ ^ k)‖ :=
          norm_add_le _ _
      _ ≤ 4 * Real.pi * |β| * (k : ℝ) * (P : ℝ) ^ (k - 1) * (q : ℝ) ^ 2 := by linarith
  have hrem :
      ‖(∑ x ∈ Finset.Icc (M * q + 1) P, addChar (((a : ℝ) / q + β) * (x : ℝ) ^ k)) -
        (q : ℂ)⁻¹ * arithFactor k q a *
          ∫ γ in ((M * q : ℕ) : ℝ)..(P : ℝ), addChar (β * γ ^ k)‖ ≤ 2 * (q : ℝ) := by
    have hrem1 : ‖∑ x ∈ Finset.Icc (M * q + 1) P, addChar (((a : ℝ) / q + β) * (x : ℝ) ^ k)‖ ≤
        (q : ℝ) := by
      calc ‖∑ x ∈ Finset.Icc (M * q + 1) P, addChar (((a : ℝ) / q + β) * (x : ℝ) ^ k)‖
          ≤ ∑ x ∈ Finset.Icc (M * q + 1) P, ‖addChar (((a : ℝ) / q + β) * (x : ℝ) ^ k)‖ :=
            norm_sum_le _ _
        _ = ((P + 1 - (M * q + 1) : ℕ) : ℝ) := by simp [norm_addChar, Nat.card_Icc]
        _ ≤ (q : ℝ) := by exact_mod_cast (by omega : P + 1 - (M * q + 1) ≤ q)
    have hrem2 : ‖(q : ℂ)⁻¹ * arithFactor k q a *
        ∫ γ in ((M * q : ℕ) : ℝ)..(P : ℝ), addChar (β * γ ^ k)‖ ≤ (q : ℝ) := by
      rw [norm_mul]
      have hint_le : ‖∫ γ in ((M * q : ℕ) : ℝ)..(P : ℝ), addChar (β * γ ^ k)‖ ≤ (q : ℝ) := by
        calc ‖∫ γ in ((M * q : ℕ) : ℝ)..(P : ℝ), addChar (β * γ ^ k)‖
            ≤ 1 * |(P : ℝ) - ((M * q : ℕ) : ℝ)| :=
              intervalIntegral.norm_integral_le_of_norm_le_const (fun γ _ => by rw [norm_addChar])
          _ = (R : ℝ) := by
              rw [one_mul, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast (by omega : M * q ≤ P)))]
              have : (P : ℝ) = ((M * q : ℕ) : ℝ) + (R : ℝ) := by exact_mod_cast hPeq.symm
              linarith
          _ ≤ (q : ℝ) := by exact_mod_cast hRlt.le
      calc ‖(q : ℂ)⁻¹ * arithFactor k q a‖ *
            ‖∫ γ in ((M * q : ℕ) : ℝ)..(P : ℝ), addChar (β * γ ^ k)‖
          ≤ 1 * (q : ℝ) := mul_le_mul (norm_arithFactor_div_le k q a hq) hint_le (norm_nonneg _) zero_le_one
        _ = (q : ℝ) := one_mul _
    calc ‖(∑ x ∈ Finset.Icc (M * q + 1) P, addChar (((a : ℝ) / q + β) * (x : ℝ) ^ k)) -
          (q : ℂ)⁻¹ * arithFactor k q a *
            ∫ γ in ((M * q : ℕ) : ℝ)..(P : ℝ), addChar (β * γ ^ k)‖
        ≤ ‖∑ x ∈ Finset.Icc (M * q + 1) P, addChar (((a : ℝ) / q + β) * (x : ℝ) ^ k)‖ +
          ‖(q : ℂ)⁻¹ * arithFactor k q a *
            ∫ γ in ((M * q : ℕ) : ℝ)..(P : ℝ), addChar (β * γ ^ k)‖ := norm_sub_le _ _
      _ ≤ 2 * (q : ℝ) := by linarith
  have hblocks :
      ‖∑ m ∈ Finset.range M,
        ((∑ r ∈ Finset.Icc 1 q,
          addChar (((a : ℝ) / q + β) * ((m * q + r : ℕ) : ℝ) ^ k)) -
         (q : ℂ)⁻¹ * arithFactor k q a *
           ∫ γ in ((m * q : ℕ) : ℝ)..(((m + 1) * q : ℕ) : ℝ), addChar (β * γ ^ k))‖ ≤
      4 * Real.pi * |β| * (k : ℝ) * (P : ℝ) ^ k * (q : ℝ) := by
    calc ‖∑ m ∈ Finset.range M, _‖
        ≤ ∑ m ∈ Finset.range M, ‖_‖ := norm_sum_le _ _
      _ ≤ ∑ _m ∈ Finset.range M, (4 * Real.pi * |β| * (k : ℝ) * (P : ℝ) ^ (k - 1) * (q : ℝ) ^ 2) :=
          Finset.sum_le_sum hblock
      _ = (M : ℝ) * (4 * Real.pi * |β| * (k : ℝ) * (P : ℝ) ^ (k - 1) * (q : ℝ) ^ 2) := by simp
      _ = 4 * Real.pi * |β| * (k : ℝ) * (P : ℝ) ^ (k - 1) * ((M : ℝ) * (q : ℝ)) * (q : ℝ) := by ring
      _ ≤ 4 * Real.pi * |β| * (k : ℝ) * (P : ℝ) ^ (k - 1) * (P : ℝ) * (q : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ hq0.le
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact_mod_cast (by omega : M * q ≤ P)
      _ = 4 * Real.pi * |β| * (k : ℝ) * (P : ℝ) ^ k * (q : ℝ) := by
          rcases k with _ | k
          · simp
          · simp only [Nat.add_sub_cancel, pow_succ]; ring
  calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
    _ ≤ 2 * (q : ℝ) + 4 * Real.pi * |β| * (k : ℝ) * (P : ℝ) ^ k * (q : ℝ) := by linarith

end OMA.P_mo_86833_c2

open OMA.P_mo_86833_c2

theorem OMA.solution : type_of% @OMA.S_mo_86833_c2.main := by
  refine ⟨?_, major_arc_bound⟩
  intro k s P n
  have hexp : ∀ α : ℝ, (genFun P k α) ^ s * addChar (-α * n) =
      ∑ t : Fin s → Finset.Icc 1 P,
        addChar (α * (((∑ i, ((t i).val) ^ k : ℕ) : ℤ) - (n : ℤ) : ℤ)) := by
    intro α
    have h1 : genFun P k α = ∑ x : Finset.Icc 1 P, addChar (α * ((x.val : ℕ) : ℝ) ^ k) := by
      unfold genFun
      exact (Finset.sum_coe_sort _ (fun x : ℕ => addChar (α * (x : ℝ) ^ k))).symm
    rw [h1, Finset.sum_pow', Fintype.piFinset_univ, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    simp only [addChar, ← Complex.exp_sum, ← Complex.exp_add]
    congr 1
    push_cast
    simp only [mul_sub, Finset.mul_sum]
    ring
  simp_rw [hexp]
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [integral_char, sub_eq_zero]
    rw [Finset.sum_boole]
    unfold reprCount
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 2
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact_mod_cast Iff.rfl
  · intro t _
    apply Continuous.intervalIntegrable
    unfold addChar
    fun_prop
