import OMAStatements.S_mo_296557
section

open Real Finset OMA.S_mo_296557

namespace SparseTrig

abbrev Mode (N : ℕ) := Fin N × Bool

def frequency {N : ℕ} (n : Fin N → ℕ) (z : Mode N) : ℤ :=
  if z.2 then n z.1 else -(n z.1 : ℤ)

noncomputable def coefficient {N : ℕ} (a b : Fin N → ℝ) (z : Mode N) : ℂ :=
  if z.2 then ((a z.1 : ℂ) - (b z.1 : ℂ)*Complex.I)/2
  else ((a z.1 : ℂ) + (b z.1 : ℂ)*Complex.I)/2

noncomputable def character (j : ℤ) (x : ℝ) : ℂ :=
  Complex.exp ((j:ℂ)*Complex.I*(x:ℂ))

def wordFrequency {N d : ℕ} (n : Fin N → ℕ) (w : Fin d → Mode N) : ℤ :=
  ∑ j, frequency n (w j)

private theorem integral_character (j : ℤ) :
    (∫ x in (0:ℝ)..2*π, character j x) = if j = 0 then (2:ℂ)*π else 0 := by
  unfold character
  split_ifs with h
  · simp [h]
  · rw [integral_exp_mul_complex (by simp [h]), show (j:ℂ)*Complex.I*(↑(2*π):ℂ) = j*(2*π*Complex.I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I]
    simp

private theorem moment_formula {N : ℕ} (n : Fin N → ℕ) (a b : Fin N → ℝ) (d : ℕ) :
    ((∫ x in (0:ℝ)..2*π, (wave n a b x)^d : ℝ):ℂ) =
      ∑ w : Fin d → Mode N, (∏ j, coefficient a b (w j)) * (if wordFrequency n w = 0 then (2:ℂ)*π else 0) := by
  have h (x : ℝ) : (wave n a b x:ℂ)^d =
      ∑ w : Fin d → Mode N, (∏ j, coefficient a b (w j)) * character (wordFrequency n w) x := by
    have e : (wave n a b x:ℂ) = ∑ z : Mode N, coefficient a b z * character (frequency n z) x := by
      simp only [wave, Complex.ofReal_sum, Fintype.sum_prod_type, Fintype.sum_bool]
      congr 1; ext i
      simp [coefficient, frequency, character, Complex.cos, Complex.sin]
      ring_nf
    rw [e, Fintype.sum_pow]
    simp [wordFrequency, character, sum_mul, Complex.exp_sum, prod_mul_distrib]
  rw [← intervalIntegral.integral_ofReal]
  simp only [Complex.ofReal_pow, h]
  rw [intervalIntegral.integral_finsetSum]
  · simp only [intervalIntegral.integral_const_mul, integral_character]
  · exact fun _ _ => Continuous.intervalIntegrable (by unfold character; fun_prop) _ _

private theorem parseval {N : ℕ} {n : Fin N → ℕ} (hn : valid n) (a b : Fin N → ℝ) :
    (∫ x in (0:ℝ)..2*π, (wave n a b x)^2) = π * ∑ i, ((a i)^2+(b i)^2) := by
  apply Complex.ofReal_injective
  have h (z w : Mode N) : frequency n z + frequency n w = 0 ↔ w = (z.1,!z.2) := by
    obtain ⟨i,u⟩ := z
    obtain ⟨j,v⟩ := w
    have := hn.2 i
    have := hn.2 j
    have := hn.1.eq_iff (a := j) (b := i)
    cases u <;> cases v <;> simp [frequency, ← this] <;> omega
  rw [moment_formula, ← (finTwoArrowEquiv _).symm.sum_comp, Fintype.sum_prod_type]
  simp only [wordFrequency, finTwoArrowEquiv_symm_apply, Fin.prod_univ_two, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, h, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true]
  push_cast
  rw [Fintype.sum_prod_type, mul_sum]
  congr 1; ext i
  simp [coefficient]
  linear_combination (-((π:ℂ) * (b i:ℂ)^2)) * Complex.I_sq

end SparseTrig

theorem OMA.solution : type_of% @OMA.S_mo_296557.main := by
  refine ⟨fun N ε hε => ?_, ?_⟩
  · obtain ⟨Q,hQ⟩ := exists_polynomial_near_of_continuousOn (-N) N abs continuous_abs.continuousOn (ε/(4*π)) (by positivity)
    let f (n : {n : Fin N → ℕ // valid n}) (d : Fin (Q.natDegree+3)) (w : Fin d → SparseTrig.Mode N) :=
      SparseTrig.wordFrequency n.1 w = 0
    obtain ⟨B,hB⟩ := (Set.finite_range fun p : Set.range f => univ.sup (Set.rangeSplitting f p).1).bddAbove
    refine ⟨B, fun n a b hn he => ?_⟩
    let p : Set.range f := ⟨_, ⟨n,hn⟩, rfl⟩
    let k := Set.rangeSplitting f p
    have hk : f k = f ⟨n,hn⟩ := Set.apply_rangeSplitting f p
    have hmom (d) (hd : d < Q.natDegree+3) :
        (∫ x in (0:ℝ)..2*π, (wave n a b x)^d) = ∫ x in (0:ℝ)..2*π, (wave k.1 a b x)^d := by
      apply Complex.ofReal_injective
      have (w : Fin d → SparseTrig.Mode N) : (SparseTrig.wordFrequency k.1 w = 0) = (SparseTrig.wordFrequency n w = 0) :=
        congrFun (congrFun hk ⟨d,hd⟩) w
      simp only [SparseTrig.moment_formula, this]
    have hme := (hmom 2 (by omega)).symm.trans he
    refine ⟨k.1,k.2,fun i => (le_sup (f := k.1) (mem_univ i)).trans (hB ⟨p,rfl⟩),hme,?_⟩
    have H (m : Fin N → ℕ) (hm : valid m) (h1 : (∫ x in (0:ℝ)..2*π, (wave m a b x)^2)=1) :
        |(∫ x in (0:ℝ)..2*π, |wave m a b x|)-(∫ x in (0:ℝ)..2*π, Q.eval (wave m a b x))| ≤ ε/2 := by
      rw [SparseTrig.parseval hm] at h1
      have hs : ∑ i, ((a i)^2+(b i)^2) ≤ 1 := by nlinarith [pi_gt_three]
      rw [← intervalIntegral.integral_sub]
      · refine (intervalIntegral.norm_integral_le_of_norm_le_const (E := ℝ) (C := ε/(4*π)) fun x _ => ?_).trans_eq ?_
        · refine (abs_sub_comm _ _).trans_le (hQ _ (abs_le.mp ?_)).le
          refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => (1:ℝ)) fun i _ => ?_).trans_eq (by simp))
          have := (single_le_sum (f := fun j => (a j)^2+(b j)^2) (fun _ _ => by positivity) (mem_univ i)).trans hs
          exact (sq_le_one_iff_abs_le_one _).1 (by nlinarith [sin_sq_add_cos_sq (m i*x), sq_nonneg (a i*sin (m i*x)-b i*cos (m i*x))])
        · rw [sub_zero, abs_of_pos two_pi_pos]; field_simp; ring
      all_goals exact Continuous.intervalIntegrable (by unfold wave; fun_prop) _ _
    have hpoly : (∫ x in (0:ℝ)..2*π, Q.eval (wave n a b x)) = ∫ x in (0:ℝ)..2*π, Q.eval (wave k.1 a b x) := by
      simp_rw [Polynomial.eval_eq_sum_range]
      rw [intervalIntegral.integral_finsetSum, intervalIntegral.integral_finsetSum]
      · refine sum_congr rfl fun j hj => ?_
        rw [mem_range] at hj
        simp only [intervalIntegral.integral_const_mul, hmom j (by omega)]
      all_goals exact fun _ _ => Continuous.intervalIntegrable (by unfold wave; fun_prop) _ _
    have Hn := H n hn he
    rw [hpoly] at Hn
    obtain ⟨_,_⟩ := abs_le.mp Hn
    obtain ⟨_,_⟩ := abs_le.mp (H k.1 k.2 hme)
    unfold score
    rw [abs_lt]
    constructor <;> linarith
  · have hn : valid ![1,2] := ⟨by decide, by decide⟩
    refine ⟨![1,2], fun _ => (√(2*π))⁻¹, 0, hn, fun _ => Or.inl (by positivity), ?_, ?_⟩
    · rw [SparseTrig.parseval hn]
      simp
      field_simp
      simp [pi_pos.le]
    · have hc : Continuous fun x : ℝ => |cos x+cos (2*x)| := by fun_prop
      have hI (a b : ℝ) : (∫ x in a..b, cos x+cos (2*x)) = sin b-sin a+(sin (2*b)-sin (2*a))/2 := by
        rw [intervalIntegral.integral_add (continuous_cos.intervalIntegrable _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
          integral_cos, intervalIntegral.integral_comp_mul_left cos two_ne_zero, integral_cos, smul_eq_mul, inv_mul_eq_div]
      have hper : Function.Periodic (fun x => |cos x+cos (2*x)|) (2*π) := fun x => by
        simp only [mul_add, two_mul (2*π), ← add_assoc, cos_add_two_pi]
      have hu : (∫ x in -(π/3)..π/3, |cos x+cos (2*x)|) = ∫ x in -(π/3)..π/3, cos x+cos (2*x) := by
        refine intervalIntegral.integral_congr fun x hx => abs_of_nonneg ?_
        rw [Set.uIcc_of_le (by linarith [pi_pos])] at hx
        have := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg x) (by linarith [pi_pos]) (abs_le.2 hx)
        rw [cos_abs, cos_pi_div_three] at this
        nlinarith [cos_two_mul x]
      have hv : (∫ x in π/3..-(π/3)+2*π, |cos x+cos (2*x)|) = -∫ x in π/3..-(π/3)+2*π, cos x+cos (2*x) := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun x hx => abs_of_nonpos ?_
        rw [Set.uIcc_of_le (by linarith [pi_pos])] at hx
        have := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg (x-π)) (by linarith [pi_pos] : π-π/3 ≤ π)
          (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)
        rw [cos_abs, cos_pi_sub, cos_sub_pi, cos_pi_div_three] at this
        nlinarith [cos_two_mul x, neg_one_le_cos x]
      have hf : (∫ x in (0:ℝ)..2*π, |cos x+cos (2*x)|) = 3*√3 := by
        rw [← zero_add (2*π), hper.intervalIntegral_add_eq 0 (-(π/3)),
          ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ (π/3)) (hc.intervalIntegrable _ _),
          hu, hv, hI, hI]
        simp [sin_two_mul]
        ring
      have hw (x : ℝ) : wave ![1,2] (fun _ => (√(2*π))⁻¹) 0 x = (√(2*π))⁻¹*(cos x+cos (2*x)) := by
        simp [wave, Fin.sum_univ_two, mul_add]
      have : 3*√3 < 4*√2 := lt_of_pow_lt_pow_left₀ 2 (by positivity) (by norm_num [mul_pow])
      have e : 0 ≤ (√(2*π))⁻¹ := by positivity
      simp only [score, hw, abs_mul, abs_of_nonneg e, intervalIntegral.integral_const_mul, hf]
      rw [sqrt_mul zero_le_two, show (√2*√π)⁻¹*(3*√3)/2 = 3*√3/(2*√2)/√π by ring]
      gcongr
      rw [div_lt_iff₀ (by positivity)]
      linarith

end
