import OMAStatements.S_mo_165461
/- References:
Alex R., Limit of a hypergeometric integral, MathOverflow, 2014, https://mathoverflow.net/questions/165461
Johannes Trost, Answer to Limit of a hypergeometric integral, MathOverflow, 2015, https://mathoverflow.net/a/199795
NIST Digital Library of Mathematical Functions, Euler beta integral (5.12.1), 2010, https://dlmf.nist.gov/5.12.E1
-/
section
open Polynomial MeasureTheory Set Filter
open OMA.S_mo_165461

namespace OMA.HypergeometricLimit

lemma substitute (g : ℝ → ℝ) (a b : ℕ) (z : ℝ) (hz : 0 < z) :
    z^(a+b+1) * (∫ t in (0 : ℝ)..1,
      (1-t^2)^b / (1-(1-z)*t)^(a+2*b+2) * g (t*z/(1-(1-z)*t))) =
      ∫ u in (0 : ℝ)..1, (1-u)^b * (u+z*(1-u))^a * (2*u+z*(1-u))^b * g u := by
  let D (u : ℝ) := u+z*(1-u)
  have hD (u : ℝ) (hu : u ∈ uIcc (0 : ℝ) 1) : 0 < D u := by
    rw [uIcc_of_le zero_le_one] at hu
    rcases hu.1.eq_or_lt with rfl | h
    · simpa [D]
    · dsimp [D]; nlinarith [hu.2]
  have hd (u : ℝ) (hu : u ∈ uIcc (0 : ℝ) 1) : HasDerivAt (fun u => u / D u) (z / D u ^ 2) u := by
    refine ((hasDerivAt_id u).div ((hasDerivAt_id u).add
      (((hasDerivAt_id u).const_sub 1).const_mul z)) (hD u hu).ne').congr_deriv ?_
    simp [D]; ring
  have h := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (g := fun t => z^(a+b+1) * ((1-t^2)^b / (1-(1-z)*t)^(a+2*b+2) * g (t*z/(1-(1-z)*t))))
    (HasDerivAt.continuousOn hd) (fun u hu => hd u (Ioo_subset_Icc_self hu))
    (fun u _ => div_nonneg hz.le (sq_nonneg (D u)))
  rw [zero_div, show (1 : ℝ) / D 1 = 1 by simp [D]] at h
  rw [← intervalIntegral.integral_const_mul, ← h]
  refine intervalIntegral.integral_congr fun u hu => ?_
  have hne := (hD u hu).ne'
  have hq : 1-(1-z)*(u/D u) = z/D u := by field_simp; dsimp [D]; ring
  have hr : 1-(u/D u)^2 = z*(1-u)*(2*u+z*(1-u))/D u^2 := by field_simp; dsimp [D]; ring
  have hs : u/D u*z/(z/D u) = u := by field_simp
  simp only [Function.comp_apply, hq, hr, hs]
  change _ = (1-u)^b * D u^a * (2*u+z*(1-u))^b * g u
  simp only [div_pow, mul_pow, pow_add, pow_mul]
  field_simp
  ring

lemma hypergeom_sum (N T : ℕ) (u : ℝ) :
    F N T u = ∑ k ∈ Finset.range (T+1), (-1 : ℝ)^k * T.choose k *
      (eval (N+1 : ℝ) (ascPochhammer ℝ k) / eval (N+2-T : ℝ) (ascPochhammer ℝ k)) * u^k := by
  simp only [F, ordinaryHypergeometric_eq_tsum, smul_eq_mul]
  rw [tsum_eq_sum (s := Finset.range (T+1)) fun k hk => by
    rw [ascPochhammer_eval_neg_coe_nat_of_lt (by simpa using hk)]; ring]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  field_simp

lemma beta_nat (a b : ℕ) :
    (∫ x in (0 : ℝ)..1, x^a*(1-x)^b) = (a.factorial : ℝ)*b.factorial/(a+b+1).factorial := by
  have h := Complex.betaIntegral_eq_Gamma_mul_div (a+1) (b+1) (by norm_cast; simp)
    (by norm_cast; simp)
  rw [show (a:ℂ)+1+(b+1) = (a+b+1 : ℕ)+1 by push_cast; ring] at h
  simp only [Complex.betaIntegral, Complex.Gamma_nat_eq_factorial, add_sub_cancel_right,
    Complex.cpow_natCast] at h
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  push_cast
  exact h

lemma signed_sum (p : ℝ[X]) (T : ℕ) (hp : p.natDegree < T) (a : ℝ) :
    ∑ k ∈ Finset.range (T+1), (-1 : ℝ)^k * T.choose k * p.eval (a+k) = 0 := by
  have h := congrFun (fwdDiff_iter_eq_zero_of_degree_lt hp) a
  rw [fwdDiff_iter_eq_sum_shift] at h
  rw [← mul_zero ((-1 : ℝ)^T), ← show _ = (0 : ℝ) from h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [← pow_sub_mul_pow (-1 : ℝ) (Nat.le_of_lt_succ (Finset.mem_range.1 hk))]
  simp
  ring_nf
  simp [pow_mul']

lemma moment_zero (N T A B c m : ℕ) (h1 : A = c+m) (h2 : c+T = N+1) (h3 : A+B+1 = N)
    (h4 : m < T) : (∫ u in (0 : ℝ)..1, u^A*(1-u)^B*F N T u) = 0 := by
  have hterm (k : ℕ) (r : ℝ) : (∫ u in (0 : ℝ)..1, u^A*(1-u)^B*(r*u^k)) =
      r * ((A+k).factorial * B.factorial / (N+k).factorial) := by
    rw [show N+k = A+k+B+1 by omega, ← beta_nat, ← intervalIntegral.integral_const_mul]
    congr 1; funext u; ring
  have hcoef (k : ℕ) :
      eval (N+1 : ℝ) (ascPochhammer ℝ k) / eval (c+1 : ℝ) (ascPochhammer ℝ k) *
          ((A+k).factorial * B.factorial / (N+k).factorial) =
        B.factorial * c.factorial / N.factorial * eval (c+1+k : ℝ) (ascPochhammer ℝ m) := by
    have hm := factorial_mul_ascPochhammer ℝ (c+k) m
    rw [show c+k+m = A+k by omega, Nat.cast_add, add_right_comm] at hm
    have := (ascPochhammer_pos k (N+1 : ℝ) (by positivity)).ne'
    have := (ascPochhammer_pos k (c+1 : ℝ) (by positivity)).ne'
    rw [← factorial_mul_ascPochhammer ℝ N, ← hm, ← factorial_mul_ascPochhammer ℝ c]
    field_simp
  have hc : (N+2-T : ℝ) = c+1 := by
    have : (c+T : ℝ) = N+1 := mod_cast h2
    linarith
  simp_rw [hypergeom_sum, hc, Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum fun _ _ =>
    (by fun_prop : Continuous _).intervalIntegrable 0 1]
  simp only [hterm]
  simp only [mul_assoc _ (_/_), hcoef, mul_left_comm _ (_/_ : ℝ), ← Finset.mul_sum]
  rw [signed_sum (ascPochhammer ℝ m) T (by rwa [ascPochhammer_natDegree]), mul_zero]

lemma homogeneous_integral (a b : ℕ) (z : ℝ) (g : ℝ → ℝ) (hg : Continuous g) :
    (∫ u in (0 : ℝ)..1, (1-u)^b * (u+z*(1-u))^a * (2*u+z*(1-u))^b * g u) =
      ∑ m ∈ Finset.range (a+b+1), ((1+X : ℝ[X])^a*(2+X)^b).coeff m *
        (∫ u in (0 : ℝ)..1, u^(a+b-m)*(1-u)^(b+m)*g u) * z^m := by
  have hq : ((1+X : ℝ[X])^a*(2+X)^b).natDegree < a+b+1 := by
    refine Nat.lt_succ_of_le (natDegree_mul_le.trans (add_le_add ?_ ?_)) <;>
      exact (natDegree_pow_le_of_le _ (by compute_degree)).trans (mul_one _).le
  simp only [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_mul_const]
  rw [← intervalIntegral.integral_finsetSum fun _ _ =>
    (by fun_prop : Continuous _).intervalIntegrable 0 1]
  refine intervalIntegral.integral_congr_ae (.of_forall fun u hu => ?_)
  have hn : u ≠ 0 := fun h => by simp [h] at hu
  have h : (u+z*(1-u))^a * (2*u+z*(1-u))^b =
      u^(a+b) * ((1+X : ℝ[X])^a*(2+X)^b).eval (z*(1-u)/u) := by
    simp only [eval_mul, eval_pow, eval_add, eval_one, eval_ofNat, eval_X, pow_add]
    rw [mul_mul_mul_comm, ← mul_pow, ← mul_pow]
    field_simp
  rw [mul_assoc ((1-u)^b), h, eval_eq_sum_range' hq, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [← pow_sub_mul_pow u (Nat.le_of_lt_succ (Finset.mem_range.1 hm)), div_pow, mul_pow, pow_add]
  field_simp

lemma choose_big (n : ℕ) (hn : 3 ≤ n) : 2*n ≤ n.choose 2+3 := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k _ ih => simp [Nat.choose_succ_succ']; omega

end OMA.HypergeometricLimit

open OMA.HypergeometricLimit

theorem OMA.solution : type_of% @OMA.S_mo_165461.main := by
  intro n N T hN hn hnT hTN
  let a := N+3-2*n
  let b := n-2
  let d := T+1-n
  let q : ℝ[X] := (1+X)^a*(2+X)^b
  let M (m : ℕ) := ∫ u in (0 : ℝ)..1, u^(a+b-m)*(1-u)^(b+m)*F N T u
  have hbig : 2*n ≤ N+3 := hN ▸ choose_big n hn
  have hzero (m : ℕ) (hm : m < d) : M m = 0 := by
    apply moment_zero N T _ (b+m) (N+1-T) (T-n-m)
    all_goals dsimp [a,b,d] at *; omega
  let R (z : ℝ) := ∑ k ∈ Finset.range (N-T+1), q.coeff (d+k) * M (d+k) * z^k
  have hR : Continuous R := by fun_prop
  have hR0 : R 0 = q.coeff d * M d := by
    dsimp [R]
    rw [Finset.sum_range_succ']
    simp
  have hRP (z : ℝ) (hz : 0 < z) : R z = P n N T z := by
    apply mul_left_cancel₀ (pow_ne_zero d hz.ne')
    rw [P, ← mul_assoc, ← pow_add, show d+(N+1-T) = a+b+1 by dsimp [a,b,d]; omega,
      show N+1 = a+2*b+2 by dsimp [a,b]; omega, substitute _ a b z hz,
      homogeneous_integral a b z (F N T) (by rw [funext (hypergeom_sum N T)]; fun_prop),
      show a+b+1 = d+(N-T+1) by dsimp [a,b,d]; omega, Finset.sum_range_add,
      Finset.sum_eq_zero, zero_add, Finset.mul_sum]
    · exact Finset.sum_congr rfl fun k _ => by ring
    · exact fun m hm => mul_eq_zero_of_left (mul_eq_zero_of_right _ (hzero m (Finset.mem_range.1 hm))) _
  have ht := ((hR.tendsto' 0 _ hR0).mono_left nhdsWithin_le_nhds).congr'
    (eventually_mem_nhdsWithin.mono hRP)
  dsimp [M] at ht
  rwa [show a+b-d = N-T by dsimp [a,b,d]; omega, show b+d = T-1 by dsimp [b,d]; omega] at ht
end
