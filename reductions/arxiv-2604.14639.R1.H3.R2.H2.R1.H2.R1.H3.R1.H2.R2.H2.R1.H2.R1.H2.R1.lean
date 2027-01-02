import OMAReductions.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1_H3_R1_H2_R2_H2_R1_H2_R1
import Mathlib

/-!
# An interval for ties of adjacent powered binomial ratios

Source: https://arxiv.org/abs/2604.14639, Byun and Poznanović, Conjecture 1.1(c).
Credit: @mikkolaaks0
Credit: @Qwert-ly
Credit: @PythonProgrammer77

Write n=k+2, b=2l/n and t=exp(π²/b)/n. We prove strict ascent when
t ≤ 1 and strict descent when 16 ≤ t. These are unconditional under
the hypotheses of the parent step. In particular every tie requires
log n < π² n/(2l) < log n + log 16.

Compare both rows with discrete Gaussians. The lower estimates telescope
an explicit defect in each successive Pascal ratio, then sum the error
using a wider Gaussian. For ascent, the first two nonconstant Fourier
modes already separate the centered and half-shifted sums. For descent
we take advantage of the different widths of the rows.

The direct parent supplies room, prefix_ratio and the cancellation
of the positive factors in the prefix comparison. The Poisson change
of variables and the elementary log inequality follow GPTheta in the
separate root R2. The prime argument is related to the root R3 but uses
a single prime, allowing many complete blocks and a partial last block.
No hypothesis from those alternative reductions is imported here.

Two steps are left. H1 asks for a complete-row estimate between 8 and
16. H2 asks for one Lucas witness between 1 and 8. In that certificate
only rows of order at most a constant times √(k+1) are used.
-/

namespace OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1
open Finset Real

private lemma exp2 {x : ℝ} (hx : 0 ≤ x) :
    1+x+x^2/2 ≤ exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 3
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

private lemma ratio_lower {n t : ℝ} (hn : 0 < n) (ht : 1 ≤ t) (hd : t+1 ≤ n) :
    (n+t-1) * (1-(2*t/n^2+(2*t^3+2*t)/n^3)) ≤
      (n-t-1) * exp (2*t/n) := by
  have ht0 : 0 < t := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (exp2 (by positivity)) (by linarith))
  field_simp
  nlinarith only [mul_nonneg (sub_nonneg.mpr ht)
    (show 0 ≤ t^3+t by positivity)]

private lemma even_term (m j : ℕ) {n : ℝ} (hn : n = 2*(m:ℝ)+2) :
    (1-(2*(j:ℝ)^2/n^2+4*(j:ℝ)^4/n^3)) * ((2*m).choose m:ℝ) ≤
      ((2*m).choose (m+j):ℝ) * exp (2*(j:ℝ)^2/n) := by
  have hn0 : 0 < n := by rw [hn]; positivity
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.cast_succ]
    let t := 2*(j:ℝ)+1
    let d := 2*t/n^2+(2*t^3+2*t)/n^3
    let D (x : ℝ) := 2*x^2/n^2+4*x^4/n^3
    have ed : D (j+1) = D j+d := by unfold D d t; ring
    change (1-D (j+1)) * _ ≤ _
    by_cases h : 1 ≤ D (j+1)
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith only [h]) (by positivity))
        (by positivity)
    have hj : j < m := by
      by_contra! hle
      have hh : n ≤ 2*((j:ℝ)+1) := by linarith [show (m:ℝ) ≤ j by exact_mod_cast hle]
      have hsq := pow_le_pow_left₀ hn0.le hh 4
      have hn4 : 4 ≤ n := by
        by_cases hm : m = 0
        · rw [hm] at hn
          norm_num at hn
          have hj1 : 1 ≤ (j:ℝ)+1 := by simp
          have h2 := pow_le_pow_left₀ zero_le_one hj1 2
          have h4 := pow_le_pow_left₀ zero_le_one hj1 4
          unfold D at h
          rw [hn] at h
          norm_num at h
          linarith
        · linarith [show (1:ℝ) ≤ m by exact_mod_cast (show 1 ≤ m by omega)]
      apply h
      unfold D
      field_simp
      nlinarith only [hsq,mul_nonneg (sub_nonneg.mpr hn4) (pow_nonneg hn0.le 3),
        show 0 ≤ n*((j:ℝ)+1)^2 by positivity]
    have ht : 1 ≤ t := by unfold t; simp
    have ht' : t+1 ≤ n := by
      unfold t
      linarith [show (j:ℝ)+1 ≤ m by exact_mod_cast hj]
    have hd : 0 ≤ 1-d := by
      have hD : 0 ≤ D j := by unfold D; positivity
      linarith only [ed,h,hD]
    have hd0 : 0 ≤ d := by unfold d t; positivity
    have step : (1-d) * ((2*m).choose (m+j):ℝ) ≤
        ((2*m).choose (m+j.succ):ℝ) * exp (2*t/n) := by
      apply le_of_mul_le_mul_left _ (show 0 < n+t-1 by linarith)
      have ch := congrArg (fun x : ℕ => (x:ℝ)) (Nat.choose_succ_right_eq (2*m) (m+j))
      rw [show 2*m-(m+j) = m-j by omega] at ch
      push_cast [Nat.cast_sub hj.le] at ch
      rw [← mul_assoc]
      refine (mul_le_mul_of_nonneg_right (ratio_lower hn0 ht ht') (by positivity)).trans_eq ?_
      rw [← Nat.add_assoc m j 1]
      unfold t
      rw [hn]
      linear_combination -2 * exp (2*(2*(j:ℝ)+1)/(2*(m:ℝ)+2)) * ch
    calc
      _ ≤ (1-d) * ((1-D j) * ((2*m).choose m:ℝ)) := by
        rw [← mul_assoc, ed]
        exact mul_le_mul_of_nonneg_right
          (by nlinarith only [mul_nonneg hd0 (show 0 ≤ D j by unfold D; positivity)]) (by positivity)
      _ ≤ (1-d) * (((2*m).choose (m+j):ℝ) * exp (2*(j:ℝ)^2/n)) :=
        mul_le_mul_of_nonneg_left ih hd
      _ ≤ _ := by
        rw [← mul_assoc,show 2*((j:ℝ)+1)^2/n = 2*t/n+2*(j:ℝ)^2/n by unfold t; ring,
          exp_add,← mul_assoc]
        exact mul_le_mul_of_nonneg_right step (exp_pos _).le

private lemma damp {x l : ℝ} (hx : 0 ≤ x) (hl : 32 ≤ l) :
    x + x^2/l ≤ exp (x/2) := by
  refine le_trans ?_ (exp2 (by positivity))
  have hs : x^2/l ≤ x^2/32 := div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hl
  nlinarith only [hs,sq_nonneg (3*x-8)]

private lemma even_power (m l j : ℕ) {n : ℝ} (hn : n = 2*(m:ℝ)+2) (hl : 32 ≤ l) :
    (exp (-(2*l/n)*(j:ℝ)^2) - exp (-(2*l/n/2)*(j:ℝ)^2)/n) *
      ((2*m).choose m:ℝ)^l ≤ ((2*m).choose (m+j):ℝ)^l := by
  have hn0 : 0 < n := by rw [hn]; positivity
  have hl' : (32:ℝ) ≤ l := by exact_mod_cast hl
  have hl0 : 0 < (l:ℝ) := by linarith
  let D := 2*(j:ℝ)^2/n^2+4*(j:ℝ)^4/n^3
  let x := 2*l/n*(j:ℝ)^2
  have hx : 0 ≤ x := by unfold x; positivity
  let B := ((2*m).choose m:ℝ)
  let A := ((2*m).choose (m+j):ℝ)
  have he : (1-(l:ℝ)*D)*B^l ≤ A^l*exp x := by
    by_cases h : 1 ≤ D
    · have h1 : 1 ≤ (l:ℝ)*D := by nlinarith only [hl',h]
      exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by unfold B; positivity))
        (by unfold A; positivity)
    have h2 : 1-(l:ℝ)*D ≤ (1-D)^l := by
      simpa only [mul_neg,sub_eq_add_neg] using
        (one_add_mul_le_pow (show -2 ≤ -D by linarith) l)
    refine (mul_le_mul_of_nonneg_right h2 (by unfold B; positivity)).trans ?_
    rw [← mul_pow, show x = l*(2*(j:ℝ)^2/n) by unfold x; ring, exp_nat_mul, ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (by linarith) (by positivity)) (even_term m j hn) _
  have hD : (l:ℝ)*D ≤ exp (x/2)/n := by
    rw [le_div_iff₀ hn0]
    refine le_trans (le_of_eq ?_) (damp hx hl')
    unfold D x
    field_simp
    ring
  apply le_of_mul_le_mul_left _ (exp_pos x)
  rw [← mul_assoc, mul_sub, ← mul_div_assoc, ← exp_add, ← exp_add,
    show x + -(2*l/n)*(j:ℝ)^2 = 0 by unfold x; ring,
    show x + -(2*l/n/2)*(j:ℝ)^2 = x/2 by unfold x; ring, exp_zero]
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left hD _) (by positivity)).trans
    (he.trans_eq (mul_comm _ _))

-- The elementary log estimate below is GPTheta.exp_step from R2 by @Qwert-ly.
private lemma exp_step {x y : ℝ} (hy : 0 < y) (hx : y ≤ x) :
    exp (2*(x-y)/(x+y)) ≤ x/y := by
  have xp : 0 < x := by linarith
  have h := le_log_one_add_of_nonneg (div_nonneg (sub_nonneg.mpr hx) hy.le)
  rw [show 1+(x-y)/y=x/y by field_simp; ring] at h
  rw [← le_log_iff_exp_le (by positivity)]
  refine le_trans ?_ h
  have hz : 0 ≤ (x-y)/y := div_nonneg (sub_nonneg.mpr hx) hy.le
  apply le_of_eq
  rw [div_eq_div_iff (by positivity) (by positivity)]
  field_simp
  ring


private lemma odd_term (m j : ℕ) {n : ℝ} (hn : n = 2*(m:ℝ)+2) :
    ((2*m+1).choose (m+1+j):ℝ) * exp (2*((j:ℝ)+1/2)^2/n) ≤
      ((2*m+1).choose (m+1):ℝ) * exp (1/(2*n)) := by
  have hn0 : 0 < n := by rw [hn]; positivity
  induction j with
  | zero => norm_num; ring_nf; exact le_rfl
  | succ j ih =>
    by_cases hj : j < m
    · have hp : (0:ℝ) < m-(j:ℝ) := sub_pos.mpr (by exact_mod_cast hj)
      have h := exp_step hp (show (m:ℝ)-j ≤ m+2+j by linarith [Nat.cast_nonneg (α:=ℝ) j])
      rw [show (m:ℝ)+2+j+(m-j) = n by linarith, le_div_iff₀ hp] at h
      have ch := congrArg (fun x : ℕ => (x:ℝ)) (Nat.choose_succ_right_eq (2*m+1) (m+1+j))
      rw [show 2*m+1-(m+1+j) = m-j by omega] at ch
      push_cast [Nat.cast_sub hj.le] at ch
      rw [Nat.cast_succ,← Nat.add_assoc (m+1) j 1,
        show 2*((j:ℝ)+1+1/2)^2/n =
          2*((m:ℝ)+2+j-(m-j))/n+2*((j:ℝ)+1/2)^2/n by ring,exp_add,← mul_assoc]
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le) ih
      apply le_of_mul_le_mul_right _ hp
      rw [mul_assoc]
      refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
      linear_combination ch
    · rw [Nat.choose_eq_zero_of_lt (by omega : 2*m+1 < m+1+j.succ),Nat.cast_zero,zero_mul]
      positivity

-- The elementary summability arguments and the Poisson substitution
-- adapt GPTheta.geom, sg, upperG and fourier from R2 by @Qwert-ly.
private lemma geom {b : ℝ} (hb : 0 < b) :
    HasSum (fun i : ℤ => exp (-b*|(i:ℝ)|)) (1+2/(exp b-1)) := by
  have h := hasSum_geometric_of_lt_one (exp_pos (-b)).le (exp_lt_one_iff.mpr (by linarith))
  have h' : HasSum (fun i : ℤ => exp (-b*|(i:ℝ)|))
      ((1-exp (-b))⁻¹+(1-exp (-b))⁻¹-exp (-b*|(↑(0:ℤ):ℝ)|)) := by
    apply HasSum.of_nat_of_neg
    · simpa only [Int.cast_natCast,Nat.abs_cast, mul_comm, exp_nat_mul] using h
    · simpa only [Int.cast_neg,abs_neg,Int.cast_natCast,Nat.abs_cast,mul_comm,exp_nat_mul] using h
  have h1 : 1 < exp b := one_lt_exp_iff.mpr hb
  have h2 : 0 < exp b := exp_pos _
  convert h' using 1
  simp only [Int.cast_zero,abs_zero,mul_zero,exp_zero,exp_neg]
  have h₃ : 0 < exp b-1 := by linarith
  rw [show 1-(exp b)⁻¹=(exp b-1)/exp b by field_simp]
  field_simp
  ring

private lemma sg {b : ℝ} (hb : 0 < b) (x : ℝ) : Summable (fun j : ℤ => exp (-b*((j:ℝ)-x)^2)) := by
  apply Summable.of_nonneg_of_le (fun i => (exp_pos _).le) _
    ((geom hb).summable.mul_left (exp (b*(|x|+1))))
  intro j
  rw [← exp_add,exp_le_exp]
  have he : |(j:ℝ)| ≤ |(j:ℝ)-x|+|x| := by
    linarith only [abs_sub_abs_le_abs_sub (j:ℝ) x]
  have h0 := sq_nonneg (|(j:ℝ)-x|-1/2)
  rw [sub_sq,sq_abs] at h0
  linarith only [mul_le_mul_of_nonneg_left he hb.le,mul_nonneg hb.le h0,hb]

private lemma upperG {b : ℝ} (hb : 0 < b) : (∑' j : ℤ, exp (-b*((j:ℝ)-0)^2)) ≤ 1+2/(exp b-1) := by
  apply hasSum_le _ (sg hb 0).hasSum (geom hb)
  intro j
  have h : |(j:ℝ)| ≤ (j:ℝ)^2 := by
    have d : |j| ≤ j^2 := by
      rw [← sq_abs]
      rcases eq_or_ne j 0 with rfl|h
      · simp
      · nlinarith [show (1:ℤ) ≤ |j| from Int.add_one_le_of_lt (abs_pos.mpr h)]
    exact_mod_cast d
  rw [sub_zero,exp_le_exp]
  exact mul_le_mul_of_nonpos_left h (by linarith)


private lemma duality {b : ℝ} (hb : 0 < b) (x : ℝ) :
    (∑' j : ℤ, exp (-b*((j:ℝ)-x)^2)) =
    √(π/b) * ∑' j : ℤ, exp (-(π^2/b)*(j:ℝ)^2) * cos (2*π*x*(j:ℝ)) := by
  let F (j : ℤ) := Complex.exp ((↑(-(π^2/b)*(j:ℝ)^2):ℂ) + ↑(2*π*x*(j:ℝ))*Complex.I)
  let g (j : ℤ) := exp (-b*((j:ℝ)-x)^2)
  let a := π/b
  have ha : 0 < (a:ℂ).re := by rw [Complex.ofReal_re]; unfold a; positivity
  have H := Complex.tsum_exp_neg_quadratic ha (Complex.I*x)
  have e (j : ℤ) : F j = Complex.exp
      (-↑π*(a:ℂ)*(j:ℂ)^2+2*↑π*(Complex.I*x)*j) := by
    unfold F a; congr 1; push_cast; ring
  have e' (j : ℤ) : Complex.exp (-↑π/(a:ℂ)*((j:ℂ)+Complex.I*(Complex.I*x))^2) =
      ↑(g j) := by
    rw [← mul_assoc Complex.I,← sq,Complex.I_sq]
    unfold g a
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    have hπ : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hB : (b:ℂ) ≠ 0 := by exact_mod_cast hb.ne'
    field_simp
    ring
  simp_rw [← e,e'] at H
  rw [← Complex.ofReal_tsum] at H

  have hs : Summable F := by
    apply Summable.of_norm
    have e0 (j : ℤ) : ‖F j‖ = exp (-(π^2/b)*((j:ℝ)-0)^2) := by
      unfold F
      rw [Complex.norm_exp,Complex.add_re,Complex.ofReal_re,Complex.mul_re,
        Complex.I_re,Complex.I_im,Complex.ofReal_im]
      simp
    simp_rw [e0]
    exact sg (by positivity) 0
  have he (j : ℤ) : (F j).re = exp (-(π^2/b)*(j:ℝ)^2) * cos (2*π*x*(j:ℝ)) := by
    unfold F
    rw [Complex.exp_re,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero,mul_one,sub_zero,add_zero,zero_add]
  have ha0 : 0 < a := by unfold a; positivity
  have ea : (a:ℂ)^(1/2:ℂ) = (↑(√a):ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow ha0.le]
    push_cast
    rfl
  rw [ea, ← Complex.ofReal_one, ← Complex.ofReal_div, ← Complex.ofReal_mul] at H
  have h := congrArg Complex.re H
  rw [Complex.re_tsum hs,Complex.ofReal_re] at h
  simp_rw [he] at h
  change (∑' j, g j) = √a * _
  rw [h, ← mul_assoc, mul_one_div, div_self (Real.sqrt_pos.mpr ha0).ne', one_mul]

private lemma first_modes {t : ℝ} (ht : 0 < t) :
    (∑' j : ℤ, exp (-t*(j:ℝ)^2) * cos (2*π*(-1/2)*(j:ℝ))) + 4*exp (-t)
      ≤ (∑' j : ℤ, exp (-t*(j:ℝ)^2)) := by
  let f (j : ℤ) := exp (-t*(j:ℝ)^2)
  let g (j : ℤ) := f j * cos (2*π*(-1/2)*(j:ℝ))
  have hs : Summable f := by simpa [f] using sg ht 0
  have hs' : Summable g := by
    refine Summable.of_norm_bounded hs ?_
    intro j
    unfold g
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (show 0 < f j from exp_pos _)]
    exact mul_le_of_le_one_right (exp_pos _).le (abs_cos_le_one _)
  have he (j : ℤ) : 0 ≤ f j - g j :=
    sub_nonneg.mpr (mul_le_of_le_one_right (exp_pos _).le (cos_le_one _))
  have h := (hs.sub hs').sum_le_tsum ({1,-1} : Finset ℤ) (fun j _ => he j)
  change (∑' j, g j) + _ ≤ ∑' j, f j
  rw [hs.tsum_sub hs'] at h
  have e : 2*π*(-1/2) = -π := by ring
  have h' : 4*exp (-t) ≤ (∑' j, f j) - ∑' j, g j := by
    refine le_trans (le_of_eq ?_) h
    norm_num [g,f,e,Real.cos_pi,Real.cos_neg]
    rw [show 2*π*(1/2) = π by ring,cos_pi]
    ring
  linarith only [h']

private lemma centered_bound {b : ℝ} (hb : 0 < b) (hb' : b ≤ 2) :
    (∑' j : ℤ, exp (-b*((j:ℝ)-0)^2)) ≤ 6/5 * √(π/b) := by
  have ht : 4 ≤ π^2/b := by
    rw [le_div_iff₀ hb]
    nlinarith only [Real.pi_gt_three, hb']
  have he : 11 ≤ exp (π^2/b) :=
    le_trans (by norm_num : (11:ℝ) ≤ 1+4+4^2/2)
      ((exp2 (by norm_num)).trans (exp_le_exp.mpr ht))
  rw [duality hb 0, mul_comm (6/5:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [mul_zero,zero_mul,cos_zero,mul_one]
  have h := upperG (b:=π^2/b) (by linarith)
  simp only [sub_zero] at h
  refine h.trans ?_
  rw [← le_sub_iff_add_le', div_le_iff₀ (by linarith)]
  linarith

private lemma gap {b n : ℝ} (hb : 0 < b) (hb' : b ≤ 2) (hn : 0 < n)
    (ht : exp (π^2/b) ≤ n) :
    let G := fun a x : ℝ => ∑' j : ℤ, exp (-a*((j:ℝ)-x)^2)
    (1+1/(2*n))*G b (-1/2) < (1-1/n)*(G b 0-G (b/2) 0/n) := by
  intro G
  let s := √(π/b)
  have hs : 0 < s := by unfold s; positivity
  have ha : G b 0 ≤ 6/5*s := centered_bound hb hb'
  have hz : G (b/2) 0 ≤ 2*s := by
    refine (centered_bound (by positivity : 0 < b/2) (by linarith)).trans ?_
    have h : √(π/(b/2)) ≤ (3/2)*s := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      unfold s
      rw [mul_pow,Real.sq_sqrt (by positivity)]
      field_simp
      linarith only [Real.pi_pos]
    linarith
  have hz0 : 0 ≤ G (b/2) 0 := tsum_nonneg fun _ => (exp_pos _).le
  have hm : G b (-1/2) + 4*s/n ≤ G b 0 := by
    have hc : 1/n ≤ exp (-(π^2/b)) := by
      rw [exp_neg,← one_div]
      exact one_div_le_one_div_of_le (exp_pos _) ht
    have h := mul_le_mul_of_nonneg_left (first_modes (by positivity : 0 < π^2/b)) hs.le
    unfold G
    rw [duality hb (-1/2),duality hb 0]
    simp only [mul_zero,zero_mul,cos_zero,mul_one]
    refine le_trans ?_ h
    rw [mul_add]
    exact add_le_add_right (by
      convert mul_le_mul_of_nonneg_left hc (show 0 ≤ 4*s by positivity) using 1 <;> ring) _
  have hx : G b (-1/2) ≤ 6/5*s := by linarith only [ha,hm,show 0 ≤ 4*s/n by positivity]
  have hw : (1+1/(2*n))*G b (-1/2) < G b 0 - (G b 0 + G (b/2) 0)/n := by
    rw [← le_sub_iff_add_le',div_le_iff₀ hn] at hm
    field_simp
    linarith only [hm,ha,hx,hz,hs]
  refine hw.trans_le ?_
  field_simp
  linarith only [hz0]

private lemma central_even (m l : ℕ) (hl : 0 < l) :
    HasSum (fun j : ℤ => ((2*m).choose (m+j.natAbs):ℝ)^l)
      (∑ i ∈ range (2*m+1), ((2*m).choose i:ℝ)^l) := by
  let f (i : ℕ) := ((2*m).choose i:ℝ)^l
  let a := ∑ i ∈ range (m+1), f (m+i)
  have he : (∑ i ∈ range (2*m+1), f i) = a+a-f m := by
    have e : (∑ i ∈ range (m+1), f i) = a := by
      rw [← sum_range_reflect f (m+1)]
      exact sum_congr rfl fun i hi => by
        have := mem_range.mp hi
        unfold f
        rw [Nat.choose_symm_of_eq_add (show 2*m = (m+1-1-i)+(m+i) by omega)]
    rw [sum_range_succ] at e
    rw [show 2*m+1=m+(m+1) by omega,sum_range_add]
    unfold a at *
    linarith
  have ha : HasSum (fun i : ℕ => f (m+i)) a := by
    apply hasSum_sum_of_ne_finset_zero
    intro i hi
    have hi' := Nat.le_of_not_gt (mt mem_range.mpr hi)
    simp [f,Nat.choose_eq_zero_of_lt (by omega : 2*m < m+i),hl.ne']
  change HasSum (fun j : ℤ => f (m+j.natAbs)) (∑ i ∈ range (2*m+1),f i)
  rw [he]
  apply HasSum.of_nat_of_neg (g:=a) (g':=a)
  · simpa using ha
  · simpa using ha

private lemma central_odd (m l : ℕ) (hl : 0 < l) :
    HasSum (fun j : ℤ => ((2*m+1).choose (m+1+max j.toNat (-j-1).toNat):ℝ)^l)
      (∑ i ∈ range (2*m+2), ((2*m+1).choose i:ℝ)^l) := by
  let f (i : ℕ) := ((2*m+1).choose i:ℝ)^l
  let a := ∑ i ∈ range (m+1), f (m+1+i)
  have he : (∑ i ∈ range (2*m+2), f i) = a+a := by
    have e : (∑ i ∈ range (m+1), f i) = a := by
      rw [← sum_range_reflect f (m+1)]
      exact sum_congr rfl fun i hi => by
        have := mem_range.mp hi
        unfold f
        rw [Nat.choose_symm_of_eq_add (show 2*m+1 = (m+1-1-i)+(m+1+i) by omega)]
    rw [show 2*m+2=m+1+(m+1) by omega,sum_range_add,e]
  have ha : HasSum (fun i : ℕ => f (m+1+i)) a := by
    apply hasSum_sum_of_ne_finset_zero
    intro i hi
    have hi' := Nat.le_of_not_gt (mt mem_range.mpr hi)
    simp [f,Nat.choose_eq_zero_of_lt (by omega : 2*m+1 < m+1+i),hl.ne']
  change HasSum (fun j : ℤ => f (m+1+max j.toNat (-j-1).toNat)) (∑ i ∈ range (2*m+2),f i)
  rw [he]
  apply HasSum.of_nat_of_neg_add_one
  · exact ha.congr_fun fun i => by dsimp; congr 2; omega
  · exact ha.congr_fun fun i => by congr 2; omega

private lemma even_total (m l : ℕ) {n b : ℝ} (hn : n = 2*(m:ℝ)+2) (hb : b = 2*l/n)
    (hl : 32 ≤ l) :
    ((∑' j : ℤ, exp (-b*((j:ℝ)-0)^2)) -
     (∑' j : ℤ, exp (-(b/2)*((j:ℝ)-0)^2))/n) * ((2*m).choose m:ℝ)^l ≤
    ∑ i ∈ range (2*m+1), ((2*m).choose i:ℝ)^l := by
  have hn0 : 0 < n := by rw [hn]; positivity
  have hl0 : 0 < l := by omega
  have hb0 : 0 < b := by rw [hb]; positivity
  have hh := ((sg hb0 0).hasSum.sub ((sg (by positivity : 0 < b/2) 0).hasSum.div_const n))
  refine hasSum_le ?_ (hh.mul_right _) (central_even m l hl0)
  intro j
  have h := even_power m l j.natAbs hn hl
  have e : (j.natAbs:ℝ) = |(j:ℝ)| := by rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  rw [e, sq_abs] at h
  simp only [sub_zero,hb]
  exact h

private lemma odd_total (m l : ℕ) {n b : ℝ} (hn : n = 2*(m:ℝ)+2) (hb : b = 2*l/n)
    (hl : 0 < l) :
    (∑ i ∈ range (2*m+2), ((2*m+1).choose i:ℝ)^l) ≤
    (∑' j : ℤ, exp (-b*((j:ℝ)-(-1/2))^2)) *
      (((2*m+1).choose (m+1):ℝ)^l * exp (l/(2*n))) := by
  have hn0 : 0 < n := by rw [hn]; positivity
  have hb0 : 0 < b := by rw [hb]; positivity
  refine hasSum_le ?_ (central_odd m l hl) ((sg hb0 (-1/2)).hasSum.mul_right _)
  intro j
  let i := max j.toNat (-j-1).toNat
  have ei : ((j:ℝ)-(-1/2))^2 = ((i:ℝ)+1/2)^2 := by
    rcases le_or_gt 0 j with hj|hj
    · have h : (i:ℝ) = j := by exact_mod_cast (show (i:ℤ) = j by unfold i; omega)
      rw [h]; ring
    · have h : (i:ℝ) = -(j:ℝ)-1 := by exact_mod_cast (show (i:ℤ) = -j-1 by unfold i; omega)
      rw [h]; ring
  have h := pow_le_pow_left₀ (by positivity) (odd_term m i hn) l
  rw [mul_pow,mul_pow,←exp_nat_mul,←exp_nat_mul,
    show (l:ℝ)*(2*((i:ℝ)+1/2)^2/n) = b*((i:ℝ)+1/2)^2 by rw [hb];ring,
    show (l:ℝ)*(1/(2*n))=l/(2*n) by ring] at h
  rw [ei,neg_mul,exp_neg,inv_mul_eq_div,le_div_iff₀ (exp_pos _)]
  exact h

private lemma center_loss (k l : ℕ) (hk : l < k) :
    (2*((k:ℝ)+1)^2/(((k:ℝ)+2)*(2*(k:ℝ)+1)))^l * exp (l/(2*((k:ℝ)+2))) ≤
      1+1/(2*((k:ℝ)+2)) := by
  let n := (k:ℝ)+2
  let d := 2*(k:ℝ)+1
  have hn : 0 < n := by unfold n; positivity
  have hd : 0 < d := by unfold d; positivity
  have hk' : (l:ℝ) ≤ k := by exact_mod_cast hk.le
  have hz : 2*((k:ℝ)+1)^2/(n*d) ≤ exp (-(k:ℝ)/(n*d)) := by
    refine le_trans (le_of_eq ?_) (Real.add_one_le_exp _)
    field_simp
    unfold n d
    ring
  have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hz l)
    (exp_pos (l/(2*n))).le
  rw [← exp_nat_mul,← exp_add] at h
  refine h.trans ?_
  rw [← Real.le_log_iff_exp_le (by positivity)]
  refine le_trans ?_ (Real.le_log_one_add_of_nonneg (by positivity))
  field_simp
  unfold n d
  nlinarith only [hk',show 0 ≤ (k:ℝ) by positivity,show 0 ≤ (k:ℝ)^2 by positivity,
    mul_le_mul_of_nonneg_right hk' (show 0 ≤ (k:ℝ) by positivity)]

-- room and prefix_ratio are from the direct parent by @mikkolaaks0.
private lemma room (l : ℕ) (hl : 32 ≤ l) : 64 * l^3 < 2^l := by
  induction l, hl using Nat.le_induction with
  | base => decide
  | succ l hl ih =>
    rw [pow_succ (2:ℕ)]
    have b : 4 * (l+1) ≤ 5 * l := by omega
    have c := Nat.pow_le_pow_left b 3
    simp only [mul_pow, show (4:ℕ)^3 = 64 by decide, show (5:ℕ)^3 = 125 by decide] at c
    exact lt_of_le_of_lt (c.trans (Nat.mul_le_mul_right _ (by decide : 125 ≤ 2*64)))
      (by rw [mul_assoc, mul_comm 2]; exact Nat.mul_lt_mul_of_pos_right ih (by decide))

private lemma prefix_ratio (n j l : ℕ) (hj : j ≤ n) (q : ℝ) (hq : 0 ≤ q)
    (h : (j:ℝ) ≤ q * ((n:ℝ)+1-j)) :
    (1-q^l) * (∑ i ∈ range (j+1), (n.choose i:ℝ)^l) ≤ (n.choose j:ℝ)^l := by
  induction j with
  | zero =>
    simp only [zero_add, sum_range_one, Nat.choose_zero_right, Nat.cast_one, one_pow, mul_one]
    exact sub_le_self _ (pow_nonneg hq _)
  | succ j ih =>
    rw [Nat.cast_succ] at h
    have old := ih (by omega) (by linarith)
    have step : (n.choose j:ℝ) ≤ q * (n.choose (j+1):ℝ) := by
      have hh := congrArg (fun r : ℕ => (r:ℝ)) (Nat.choose_succ_right_eq n j)
      push_cast [Nat.cast_sub (show j ≤ n by omega)] at hh
      have hj' : (j:ℝ)+1 ≤ n := by exact_mod_cast hj
      apply le_of_mul_le_mul_right _ (show (0:ℝ) < (n:ℝ)-j by linarith)
      rw [← hh, mul_comm q, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    have hs := pow_le_pow_left₀ (by positivity) step l
    rw [mul_pow] at hs
    rw [sum_range_succ, mul_add]
    linarith only [old, hs]


private lemma shifted (k l m : ℕ) (hm : k = 2*m) (hl : 32 ≤ l) (hk : l < k)
    (ht : exp (π^2/(2*l/((k:ℝ)+2))) ≤ (k:ℝ)+2) :
    let T := 2*((k:ℝ)+1)/((k:ℝ)+2)
    let z := 2*((k:ℝ)+1)^2/(((k:ℝ)+2)*(2*(k:ℝ)+1))
    let W := ∑ i ∈ range (k+2), ((k+1).choose i:ℝ)^l
    let V := ∑ i ∈ range (k+1), (k.choose i:ℝ)^l
    z^l*W < (1-1/((k:ℝ)+2))*T^l*V := by
  intro T z W V
  let n := (k:ℝ)+2
  let b := 2*(l:ℝ)/n
  let G := fun a x : ℝ => ∑' j : ℤ, exp (-a*((j:ℝ)-x)^2)
  let B := (k.choose m:ℝ)
  have hn : n = 2*(m:ℝ)+2 := by unfold n; rw [hm]; push_cast; rfl
  have hn0 : 0 < n := by unfold n; positivity
  have hl0 : 0 < l := by omega
  have hb : 0 < b := by unfold b; positivity
  have hb' : b ≤ 2 := by
    unfold b n
    rw [div_le_iff₀ (by positivity)]
    linarith [show (l:ℝ) < k by exact_mod_cast hk]
  have hB : 0 < B := by unfold B; exact_mod_cast Nat.choose_pos (by omega : m ≤ k)
  have hq : 0 < 1-1/n := by
    rw [sub_pos,div_lt_one hn0]
    unfold n
    linarith [Nat.cast_nonneg (α:=ℝ) k]
  have hT : 0 < T := by unfold T; positivity
  have hG : 0 ≤ G b (-1/2) := tsum_nonneg fun _ => (exp_pos _).le
  have hE : ((k+1).choose (m+1):ℝ) = T*B := by
    have e := congrArg (fun a : ℕ => (a:ℝ)) (Nat.choose_mul_succ_eq k m)
    rw [Nat.choose_symm_of_eq_add (by omega : k+1=m+(m+1)),
      show k+1-m=m+1 by omega] at e
    push_cast at e
    unfold T B
    field_simp
    rw [hm] at e ⊢
    push_cast at e ⊢
    linear_combination -2 * e
  have hw : W ≤ G b (-1/2) * ((T*B)^l * exp (l/(2*n))) := by
    rw [← hE]
    unfold W
    rw [hm]
    exact odd_total m l hn rfl hl0
  have hv : (G b 0 - G (b/2) 0/n)*B^l ≤ V := by
    unfold V B
    rw [hm]
    exact even_total m l hn rfl hl
  have hc : z^l*exp (l/(2*n)) ≤ 1+1/(2*n) := center_loss k l hk
  calc
    _ ≤ z^l*(G b (-1/2) * ((T*B)^l * exp (l/(2*n)))) :=
      mul_le_mul_of_nonneg_left hw (by unfold z; positivity)
    _ = (z^l * exp (l/(2*n))) * G b (-1/2) * (T^l * B^l) := by rw [mul_pow]; ring
    _ ≤ (1+1/(2*n))*G b (-1/2)*(T^l * B^l) := by gcongr
    _ < (1-1/n)*(G b 0-G (b/2) 0/n)*(T^l * B^l) :=
      mul_lt_mul_of_pos_right (gap hb hb' hn0 ht) (by positivity)
    _ = (1-1/n)*T^l*((G b 0-G (b/2) 0/n)*B^l) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hv (by positivity)

/-- Strict ascent at the even index throughout the lower logarithmic region. -/
theorem logarithmic_ascent (k l : ℕ) (he : Even k) (hl : 32 ≤ l) (hk : l < k)
    (hc : (k + 1)^2 < l^3)
    (ht : exp (π^2/(2*l/((k:ℝ)+2))) ≤ (k:ℝ)+2) :
    (∑ i ∈ range (k + 1), ((3 * k + 1).choose i) ^ l) *
        (∑ i ∈ range (k + 2), ((k + 1).choose i) ^ l) <
    (∑ i ∈ range (k + 2), ((3 * k + 1).choose i) ^ l) *
        (∑ i ∈ range (k + 1), (k.choose i) ^ l) := by
  obtain ⟨m, hm⟩ := he
  rw [← two_mul] at hm
  let T := 2*((k:ℝ)+1)/((k:ℝ)+2)
  let d := ((3*k+1).choose k : ℝ)
  let x := ((3*k+1).choose (k+1) : ℝ)
  let z := 2*((k:ℝ)+1)^2/(((k:ℝ)+2)*(2*(k:ℝ)+1))
  let q := 1 - 1/((k:ℝ)+2)
  let U := ∑ i ∈ range (k+1), ((3*k+1).choose i:ℝ)^l
  let V := ∑ i ∈ range (k+1), (k.choose i:ℝ)^l
  let W := ∑ i ∈ range (k+2), ((k+1).choose i:ℝ)^l
  let Y := ∑ i ∈ range (k+2), ((3*k+1).choose i:ℝ)^l
  have hq : 0 < q := by
    unfold q
    rw [sub_pos,div_lt_one (by positivity)]
    linarith [Nat.cast_nonneg (α:=ℝ) k]
  have hT : 0 < T := by unfold T; positivity
  have hout : 0 < x := by unfold x; exact_mod_cast Nat.choose_pos (show k+1 ≤ 3*k+1 by omega)
  have hd : 0 < d := by unfold d; exact_mod_cast Nat.choose_pos (show k ≤ 3*k+1 by omega)
  have hx : x * z = d*T := by
    have ch := congrArg (fun t : ℕ => (t : ℝ)) (Nat.choose_succ_right_eq (3*k+1) k)
    push_cast [Nat.cast_sub (show k ≤ 3*k+1 by omega)] at ch
    unfold z x d T
    field_simp
    linear_combination ch
  have hu : q * U ≤ d^l := by
    have hp : (k:ℝ)+2 ≤ 2^l := by
      have hh := room l hl
      have h : k+1 ≤ (k+1)^2 := by nlinarith
      exact_mod_cast (show k+2 ≤ 2^l by omega)
    have h : q ≤ 1 - (1/(2:ℝ))^l := by
      rw [one_div_pow]
      exact sub_le_sub_left (one_div_le_one_div_of_le (by positivity) hp) 1
    refine (mul_le_mul_of_nonneg_right h (by unfold U; positivity)).trans ?_
    exact prefix_ratio (3*k+1) k l (by omega) (1/2) (by norm_num) (by push_cast; linarith)
  have hy : x^l ≤ Y := by
    unfold Y
    rw [sum_range_succ]
    exact le_add_of_nonneg_left (sum_nonneg (fun _ _ => by positivity))
  have g : z^l*W < q*T^l*V := shifted k l m hm hl hk ht
  have hstrict : U * W < Y * V := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ q*T^l by positivity)
    calc
      q*T^l * (U*W) = (q*U) * (T^l*W) := by ring
      _ ≤ d^l * (T^l*W) := mul_le_mul_of_nonneg_right hu (by unfold W; positivity)
      _ = x^l * (z^l*W) := by rw [← mul_assoc, ← mul_pow, ← hx, mul_pow, mul_assoc]
      _ < x^l * (q*T^l*V) := mul_lt_mul_of_pos_left g (pow_pos hout _)
      _ = q*T^l * (x^l*V) := by ring
      _ ≤ q*T^l * (Y*V) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hy (by unfold V; positivity)) (by positivity)
  unfold U V W Y at hstrict
  exact_mod_cast hstrict

private lemma cube_exp {x : ℝ} (hx : 0 ≤ x) : x^2 ≤ 4*exp (x/2) := by
  have h := Real.sum_le_exp_of_nonneg (show 0 ≤ x/2 by positivity) 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith only [h, mul_nonneg hx (sq_nonneg (x-3)), hx]

private lemma odd_lower (m j : ℕ) {n : ℝ} (hn : n = 2*(m:ℝ)+2) :
    (1-4*(j:ℝ)^2*((j:ℝ)+1)^2/n^3) * ((2*m+1).choose (m+1):ℝ) ≤
      ((2*m+1).choose (m+1+j):ℝ) * exp (2*j*((j:ℝ)+1)/n) := by
  have hn0 : 0 < n := by rw [hn]; positivity
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.cast_succ]
    let t := 2*((j:ℝ)+1)
    let d := 2*t^3/n^3
    let D (x : ℝ) := 4*x^2*(x+1)^2/n^3
    have ed : D (j+1) = D j+d := by unfold D d t; ring
    change (1-D (j+1)) * _ ≤ _
    by_cases h : 1 ≤ D (j+1)
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith only [h]) (by positivity)) (by positivity)
    have hj : j < m := by
      by_contra! hle
      have hh : n ≤ t := by unfold t; linarith [show (m:ℝ) ≤ j by exact_mod_cast hle]
      have hd : 1 ≤ d := by
        unfold d
        rw [le_div_iff₀ (by positivity)]
        linarith only [pow_le_pow_left₀ hn0.le hh 3,show 0 ≤ n^3 by positivity]
      linarith only [h,ed,hd,show 0 ≤ D j by unfold D;positivity]
    have ht : 0 < t := by unfold t; positivity
    have ht' : t ≤ n := by
      unfold t
      linarith [show (j:ℝ)+1 ≤ m by exact_mod_cast hj]
    have hd : 0 ≤ 1-d := by
      linarith only [ed,h,show 0 ≤ D j by unfold D;positivity]
    have hd0 : 0 ≤ d := by unfold d; positivity
    have hr : (n+t)*(1-d) ≤ (n-t)*exp (2*t/n) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (exp2 (by positivity)) (by linarith))
      unfold d
      field_simp
      linarith only [show 0 ≤ t^4 by positivity]
    have step : (1-d) * ((2*m+1).choose (m+1+j):ℝ) ≤
        ((2*m+1).choose (m+1+j.succ):ℝ) * exp (2*t/n) := by
      apply le_of_mul_le_mul_left _ (show 0 < n+t by positivity)
      have ch := congrArg (fun x : ℕ => (x:ℝ)) (Nat.choose_succ_right_eq (2*m+1) (m+1+j))
      rw [show 2*m+1-(m+1+j) = m-j by omega] at ch
      push_cast [Nat.cast_sub hj.le] at ch
      rw [← mul_assoc]
      refine (mul_le_mul_of_nonneg_right hr (by positivity)).trans_eq ?_
      rw [← Nat.add_assoc (m+1) j 1]
      unfold t
      rw [hn]
      linear_combination -2 * exp (2*(2*((j:ℝ)+1))/(2*(m:ℝ)+2)) * ch
    calc
      _ ≤ (1-d) * ((1-D j) * ((2*m+1).choose (m+1):ℝ)) := by
        rw [← mul_assoc, ed]
        exact mul_le_mul_of_nonneg_right
          (by nlinarith only [mul_nonneg hd0 (show 0 ≤ D j by unfold D; positivity)]) (by positivity)
      _ ≤ (1-d) * (((2*m+1).choose (m+1+j):ℝ) * exp (2*j*((j:ℝ)+1)/n)) :=
        mul_le_mul_of_nonneg_left ih hd
      _ ≤ _ := by
        rw [← mul_assoc,show 2*((j:ℝ)+1)*((j:ℝ)+1+1)/n =
          2*t/n+2*j*((j:ℝ)+1)/n by unfold t; ring, exp_add,← mul_assoc]
        exact mul_le_mul_of_nonneg_right step (exp_pos _).le

private lemma odd_power (m l j : ℕ) {n : ℝ} (hn : n = 2*(m:ℝ)+2) (hl : 32 ≤ l) :
    (exp (-(2*l/n)*((j:ℝ)+1/2)^2) - exp (-(2*l/n/2)*((j:ℝ)+1/2)^2)/(8*n)) *
      (((2*m+1).choose (m+1):ℝ)^l * exp (l/(2*n))) ≤ ((2*m+1).choose (m+1+j):ℝ)^l := by
  have hn0 : 0 < n := by rw [hn]; positivity
  have hl' : (32:ℝ) ≤ l := by exact_mod_cast hl
  have hl0 : 0 < (l:ℝ) := by linarith
  let D := 4*(j:ℝ)^2*((j:ℝ)+1)^2/n^3
  let x := 2*l/n*((j:ℝ)+1/2)^2
  let y := (l:ℝ)*(2*j*((j:ℝ)+1)/n)
  have hx : 0 ≤ x := by unfold x; positivity
  let B := ((2*m+1).choose (m+1):ℝ)
  let A := ((2*m+1).choose (m+1+j):ℝ)
  have he : (1-(l:ℝ)*D)*B^l ≤ A^l*exp y := by
    by_cases h : 1 ≤ D
    · have h1 : 1 ≤ (l:ℝ)*D := by nlinarith only [hl',h]
      exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by unfold B; positivity))
        (by unfold A; positivity)
    have h2 : 1-(l:ℝ)*D ≤ (1-D)^l := by
      simpa only [mul_neg,sub_eq_add_neg] using
        (one_add_mul_le_pow (show -2 ≤ -D by linarith) l)
    refine (mul_le_mul_of_nonneg_right h2 (by unfold B; positivity)).trans ?_
    unfold y
    rw [← mul_pow,exp_nat_mul, ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (by linarith) (by positivity)) (odd_lower m j hn) _
  have hD : (l:ℝ)*D ≤ exp (x/2)/(8*n) := by
    have hh : y ≤ x := by unfold y x; field_simp; linarith
    have hy : 0 ≤ y := by unfold y; positivity
    have h0 := (pow_le_pow_left₀ hy hh 2).trans (cube_exp hx)
    rw [le_div_iff₀ (by positivity)]
    calc
      _ = 8*y^2/l := by unfold D y; field_simp; ring
      _ ≤ _ := by
        rw [div_le_iff₀ hl0]
        linarith only [h0,mul_le_mul_of_nonneg_left hl' (exp_pos (x/2)).le]
  apply le_of_mul_le_mul_right _ (exp_pos y)
  rw [mul_left_comm _ (_ ^ l : ℝ),mul_assoc, mul_assoc,
    ← exp_add, show l/(2*n)+y=x by unfold y x; ring,sub_mul,div_mul_eq_mul_div,
    ← exp_add,← exp_add,
    show -(2*l/n)*((j:ℝ)+1/2)^2 + x = 0 by unfold x; ring,
    show -(2*l/n/2)*((j:ℝ)+1/2)^2 + x = x/2 by unfold x; ring, exp_zero,mul_comm]
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left hD _) (by positivity)).trans he

private lemma even_upper (m j : ℕ) {n : ℝ} (hn : n = 2*(m:ℝ)+1) :
    ((2*m).choose (m+j):ℝ) * exp (2*(j:ℝ)^2/n) ≤ ((2*m).choose m:ℝ) := by
  have hn0 : 0 < n := by rw [hn]; positivity
  induction j with
  | zero => simp
  | succ j ih =>
    by_cases hj : j < m
    · have hp : (0:ℝ) < m-(j:ℝ) := sub_pos.mpr (by exact_mod_cast hj)
      have h := exp_step hp (show (m:ℝ)-j ≤ m+1+j by linarith [Nat.cast_nonneg (α:=ℝ) j])
      rw [show (m:ℝ)+1+j+(m-j) = n by linarith, le_div_iff₀ hp] at h
      have ch := congrArg (fun x : ℕ => (x:ℝ)) (Nat.choose_succ_right_eq (2*m) (m+j))
      rw [show 2*m-(m+j) = m-j by omega] at ch
      push_cast [Nat.cast_sub hj.le] at ch
      rw [Nat.cast_succ,← Nat.add_assoc m j 1,
        show 2*((j:ℝ)+1)^2/n = 2*((m:ℝ)+1+j-(m-j))/n+2*(j:ℝ)^2/n by ring,exp_add,← mul_assoc]
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le) ih
      apply le_of_mul_le_mul_right _ hp
      rw [mul_assoc]
      refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
      linear_combination ch
    · rw [Nat.choose_eq_zero_of_lt (by omega : 2*m < m+j.succ),Nat.cast_zero,zero_mul]
      positivity

private lemma even_ceil (m l : ℕ) {n b : ℝ} (hn : n = 2*(m:ℝ)+1) (hb : b = 2*l/n)
    (hl : 0 < l) :
    (∑ i ∈ range (2*m+1), ((2*m).choose i:ℝ)^l) ≤
      (∑' j : ℤ, exp (-b*((j:ℝ)-0)^2))*((2*m).choose m:ℝ)^l := by
  have hn0 : 0 < n := by rw [hn]; positivity
  have hb0 : 0 < b := by rw [hb]; positivity
  refine hasSum_le ?_ (central_even m l hl) ((sg hb0 0).hasSum.mul_right _)
  intro j
  have h := pow_le_pow_left₀ (by positivity) (even_upper m j.natAbs hn) l
  have e : (j.natAbs:ℝ) = |(j:ℝ)| := by rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  rw [e,sq_abs,mul_pow,←exp_nat_mul,show (l:ℝ)*(2*(j:ℝ)^2/n) = b*(j:ℝ)^2 by rw [hb];ring] at h
  rw [sub_zero,neg_mul,exp_neg,inv_mul_eq_div,le_div_iff₀ (exp_pos _)]
  exact h

private lemma odd_floor (m l : ℕ) {n b : ℝ} (hn : n = 2*(m:ℝ)+2) (hb : b = 2*l/n)
    (hl : 32 ≤ l) :
    ((∑' j : ℤ, exp (-b*((j:ℝ)-(-1/2))^2)) -
     (∑' j : ℤ, exp (-(b/2)*((j:ℝ)-(-1/2))^2))/(8*n)) *
      (((2*m+1).choose (m+1):ℝ)^l * exp (l/(2*n))) ≤
        ∑ i ∈ range (2*m+2), ((2*m+1).choose i:ℝ)^l := by
  have hn0 : 0 < n := by rw [hn]; positivity
  have hl0 : 0 < l := by omega
  have hb0 : 0 < b := by rw [hb]; positivity
  have hh := ((sg hb0 (-1/2)).hasSum.sub
    ((sg (by positivity : 0 < b/2) (-1/2)).hasSum.div_const (8*n)))
  refine hasSum_le ?_ (hh.mul_right _) (central_odd m l hl0)
  intro j
  let i := max j.toNat (-j-1).toNat
  have ei : ((j:ℝ)-(-1/2))^2 = ((i:ℝ)+1/2)^2 := by
    rcases le_or_gt 0 j with hj|hj
    · have h : (i:ℝ) = j := by exact_mod_cast (show (i:ℤ) = j by unfold i; omega)
      rw [h]; ring
    · have h : (i:ℝ) = -(j:ℝ)-1 := by exact_mod_cast (show (i:ℤ) = -j-1 by unfold i; omega)
      rw [h]; ring
  rw [ei,hb]
  exact odd_power m l i hn hl

private lemma uniform_dual {b : ℝ} (hb : 0 < b) (x : ℝ) :
    let S := √(π/b)
    let e := 2/(exp (π^2/b)-1)
    let G := ∑' j : ℤ, exp (-b*((j:ℝ)-x)^2)
    (1-e)*S ≤ G ∧ G ≤ (1+e)*S := by
  intro S e G
  let t := π^2/b
  let f (j : ℤ) := exp (-t*(j:ℝ)^2)
  let g (j : ℤ) := f j * cos (2*π*x*(j:ℝ))
  have ht : 0 < t := by unfold t; positivity
  have hs : Summable f := by simpa [f] using sg ht 0
  have hg (j : ℤ) : ‖g j‖ ≤ f j := by
    unfold g
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (show 0 < f j from exp_pos _)]
    exact mul_le_of_le_one_right (exp_pos _).le (abs_cos_le_one _)
  have hs' : Summable g := Summable.of_norm_bounded hs hg
  have h : (∑' j, f j) ≤ 1+e := by simpa [f,e,t] using upperG ht
  have hu : (∑' j, g j) ≤ 1+e := by
    exact (hs'.tsum_le_tsum (fun i => (le_abs_self _).trans (hg i)) hs).trans h
  have hl : 1-e ≤ ∑' j, g j := by
    have hh := (hs.add hs').sum_le_tsum ({0} : Finset ℤ)
      (fun i _ => show 0 ≤ f i + g i by
        have hp : |g i| ≤ f i := hg i
        linarith only [(abs_le.mp hp).1])
    rw [hs.tsum_add hs',sum_singleton,show f 0+g 0=2 by simp [g,f];norm_num] at hh
    linarith
  have hG : G = S * ∑' j, g j := duality hb x
  rw [hG,mul_comm S]
  have hS : 0 ≤ S := by unfold S; positivity
  exact ⟨mul_le_mul_of_nonneg_right hl hS,mul_le_mul_of_nonneg_right hu hS⟩

private lemma narrow_scales {n l : ℝ} (hn : 32 ≤ n) (hl : 32 ≤ l)
    (ht : 16*n ≤ exp (π^2/(2*l/n))) :
    let b := 2*l/n
    let c := 2*l/(n-1)
    let G := fun a x : ℝ => ∑' j : ℤ, exp (-a*((j:ℝ)-x)^2)
    (1+1/(100*n))*G c 0 < G b (-1/2)-G (b/2) (-1/2)/(8*n) := by
  intro b c G
  have hn0 : 0 < n := by linarith
  have hl0 : 0 < l := by linarith
  have hn1 : 0 < n-1 := by linarith
  have hb : 0 < b := by unfold b; positivity
  have hc : 0 < c := by unfold c; positivity
  let S := √(π/b)
  have hS : 0 < S := by unfold S; positivity
  have ht' : 13*n ≤ exp (π^2/c) := by
    have e : 13/16 ≤ exp (-(π^2)/(2*l)) := by
      refine le_trans ?_ (add_one_le_exp _)
      rw [← sub_le_iff_le_add,le_div_iff₀ (by positivity)]
      nlinarith only [Real.pi_lt_d2,Real.pi_pos,hl]
    rw [show π^2/c = π^2/b + -(π^2)/(2*l) by unfold c b; field_simp;ring,exp_add]
    refine le_trans (le_of_eq ?_) (mul_le_mul ht e (by norm_num) (exp_pos _).le)
    ring
  change 16*n ≤ exp (π^2/b) at ht
  have hlow : (1-2/(15*n))*S ≤ G b (-1/2) := by
    refine le_trans ?_ (uniform_dual hb (-1/2)).1
    apply mul_le_mul_of_nonneg_right _ hS.le
    exact sub_le_sub_left (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)) _
  have hwide : G (b/2) (-1/2) ≤ (3/2)*S := by
    have h : 16*n ≤ exp (π^2/(b/2)) := by
      refine ht.trans (exp_le_exp.mpr ?_)
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have h1 : 1+2/(exp (π^2/(b/2))-1) ≤ 21/20 := by
      rw [← le_sub_iff_add_le',div_le_iff₀ (by linarith)]
      linarith
    have h2 : √(π/(b/2)) ≤ (10/7)*S := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity,?_⟩
      unfold S
      rw [mul_pow,Real.sq_sqrt (by positivity)]
      field_simp
      linarith only [Real.pi_pos]
    refine (uniform_dual (by positivity : 0 < b/2) (-1/2)).2.trans ?_
    refine (mul_le_mul h1 h2 (by positivity) (by norm_num)).trans_eq ?_
    ring
  have hcenter : G c 0 ≤ (1-1/(3*n))*S := by
    have h1 : 1+2/(exp (π^2/c)-1) ≤ 1+1/(6*n) := by
      rw [add_le_add_iff_left,div_le_div_iff₀ (by linarith) (by positivity)]
      linarith
    have h2 : √(π/c) ≤ (1-1/(2*n))*S := by
      have hh : 0 ≤ 1-1/(2*n) := by rw [sub_nonneg,div_le_iff₀ (by positivity)]; linarith
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity,?_⟩
      unfold S
      rw [mul_pow,Real.sq_sqrt (by positivity)]
      unfold b c
      field_simp
      linarith only [Real.pi_pos]
    refine (uniform_dual hc 0).2.trans ?_
    refine (mul_le_mul h1 h2 (by positivity) (by positivity)).trans ?_
    field_simp
    linarith only [hS]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hcenter (by positivity)) ?_
  refine lt_of_lt_of_le ?_ (sub_le_sub hlow (div_le_div_of_nonneg_right hwide (by positivity)))
  field_simp
  linarith only [hn0]

private lemma center_gain (k l : ℕ) :
    1 ≤ (2*((k:ℝ)+1)^2/(((k:ℝ)+2)*(2*(k:ℝ)+1)))^l * exp (l/(2*((k:ℝ)+2))) := by
  rw [show (l:ℝ)/(2*(k+2))=l*(1/(2*((k:ℝ)+2))) by ring,exp_nat_mul,← mul_pow]
  apply one_le_pow₀
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (by positivity))
  field_simp
  linarith

private lemma power_room (l : ℕ) (hl : 32 ≤ l) : 100*(l:ℝ)^3 ≤ (7/4:ℝ)^l := by
  induction l,hl using Nat.le_induction with
  | base => norm_num
  | succ i hi ih =>
    rw [Nat.cast_succ,pow_succ (7/4:ℝ)]
    have h : (8:ℝ)*(i+1) ≤ 9*i := by linarith [show (32:ℝ) ≤ i by exact_mod_cast hi]
    linarith only [pow_le_pow_left₀ (by positivity) h 3,ih,show (0:ℝ) ≤ (i:ℝ)^3 by positivity]

private lemma shifted_down (k l m : ℕ) (hm : k = 2*m) (hl : 32 ≤ l) (hk : l < k)
    (ht : 16*((k:ℝ)+2) ≤ exp (π^2/(2*l/((k:ℝ)+2)))) :
    let a := (2*(k:ℝ)+1)/(k+1)
    let W := ∑ i ∈ range (k+2), ((k+1).choose i:ℝ)^l
    let V := ∑ i ∈ range (k+1), (k.choose i:ℝ)^l
    (1+1/(100*((k:ℝ)+2)))*a^l*V < W := by
  intro a W V
  let T := 2*((k:ℝ)+1)/((k:ℝ)+2)
  let z := 2*((k:ℝ)+1)^2/(((k:ℝ)+2)*(2*(k:ℝ)+1))
  let c := 2*(l:ℝ)/((k:ℝ)+1)
  let n := (k:ℝ)+2
  let b := 2*(l:ℝ)/n
  let G := fun a x : ℝ => ∑' j : ℤ, exp (-a*((j:ℝ)-x)^2)
  let B := (k.choose m:ℝ)
  have hn : n = 2*(m:ℝ)+2 := by unfold n; rw [hm]; push_cast; rfl
  have hn0 : 0 < n := by unfold n; positivity
  have hl0 : 0 < l := by omega
  have hB : 0 < B := by unfold B; exact_mod_cast Nat.choose_pos (by omega : m ≤ k)
  have ha : 0 < a := by unfold a; positivity
  have hn' : 32 ≤ n := by unfold n; linarith [show (32:ℝ) ≤ k by exact_mod_cast hl.trans hk.le]
  have hl' : (32:ℝ) ≤ l := by exact_mod_cast hl
  have hsc : (1+1/(100*n))*G c 0 < G b (-1/2)-G (b/2) (-1/2)/(8*n) := by
    have h := narrow_scales hn' hl' ht
    dsimp only at h
    rw [show n-1 = (k:ℝ)+1 by unfold n; ring] at h
    exact h
  have hE : ((k+1).choose (m+1):ℝ) = T*B := by
    have e := congrArg (fun a : ℕ => (a:ℝ)) (Nat.choose_mul_succ_eq k m)
    rw [Nat.choose_symm_of_eq_add (by omega : k+1=m+(m+1)),
      show k+1-m=m+1 by omega] at e
    push_cast at e
    unfold T B
    field_simp
    rw [hm] at e ⊢
    push_cast at e ⊢
    linear_combination -2 * e
  let F := G b (-1/2)-G (b/2) (-1/2)/(8*n)
  have hf : 0 ≤ F :=
    le_trans (mul_nonneg (by positivity) (show 0 ≤ G c 0 from tsum_nonneg fun _ => (exp_pos _).le))
      hsc.le
  have hw : F * ((T*B)^l * exp (l/(2*n))) ≤ W := by
    rw [← hE]
    unfold W
    rw [hm]
    exact odd_floor m l hn rfl hl
  have hv : V ≤ G c 0*B^l := by
    have he : (k:ℝ)+1 = 2*(m:ℝ)+1 := by rw [hm]; push_cast; rfl
    unfold V B
    rw [hm]
    exact even_ceil m l he rfl hl0
  have hc : 1 ≤ z^l*exp (l/(2*n)) := center_gain k l
  have eq : a*z=T := by unfold a z T; field_simp
  calc
    _ ≤ (1+1/(100*n))*a^l*(G c 0*B^l) := mul_le_mul_of_nonneg_left hv (by positivity)
    _ = ((1+1/(100*n))*G c 0)*(a^l*B^l) := by ring
    _ < F*(a^l*B^l) := mul_lt_mul_of_pos_right hsc (by positivity)
    _ ≤ F*(a^l*B^l)*(z^l*exp (l/(2*n))) := le_mul_of_one_le_right (by positivity) hc
    _ = F * ((T*B)^l * exp (l/(2*n))) := by rw [← eq, mul_pow, mul_pow]; ring
    _ ≤ _ := hw

private lemma complete_descent (k l : ℕ)
    (w : (1+((2*(k:ℝ)+1)/(k+1))^l) * (∑ i ∈ range (k+1), (k.choose i:ℝ)^l) <
      ∑ i ∈ range (k+2), ((k+1).choose i:ℝ)^l) :
    (∑ i ∈ range (k + 2), ((3 * k + 1).choose i) ^ l) *
        (∑ i ∈ range (k + 1), (k.choose i) ^ l) <
    (∑ i ∈ range (k + 1), ((3 * k + 1).choose i) ^ l) *
        (∑ i ∈ range (k + 2), ((k + 1).choose i) ^ l) := by
  let a := (2*(k:ℝ)+1)/(k+1)
  let d := ((3*k+1).choose k : ℝ)
  let x := ((3*k+1).choose (k+1) : ℝ)
  let U := ∑ i ∈ range (k+1), ((3*k+1).choose i:ℝ)^l
  let V := ∑ i ∈ range (k+1), (k.choose i:ℝ)^l
  let W := ∑ i ∈ range (k+2), ((k+1).choose i:ℝ)^l
  let Y := ∑ i ∈ range (k+2), ((3*k+1).choose i:ℝ)^l
  have ha : 0 < a := by unfold a; positivity
  have hd : 0 < d := by unfold d; exact_mod_cast Nat.choose_pos (show k ≤ 3*k+1 by omega)
  have hx : x = a*d := by
    have ch := congrArg (fun t : ℕ => (t : ℝ)) (Nat.choose_succ_right_eq (3*k+1) k)
    push_cast [Nat.cast_sub (show k ≤ 3*k+1 by omega)] at ch
    unfold x d a
    field_simp
    linear_combination ch
  have hu : d^l ≤ U := by
    unfold U
    rw [sum_range_succ]
    exact le_add_of_nonneg_left (sum_nonneg (fun _ _ => by positivity))
  have hu0 : 0 < U := lt_of_lt_of_le (pow_pos hd _) hu
  have y : Y ≤ U*(1+a^l) := by
    have hh : Y=U+x^l := sum_range_succ _ _
    rw [hh,hx,mul_pow]
    linarith only [mul_le_mul_of_nonneg_left hu (pow_pos ha l).le]
  have hstrict : Y*V < U*W := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right y (show 0 ≤ V by unfold V; positivity)) ?_
    rw [mul_assoc]
    exact mul_lt_mul_of_pos_left w hu0
  unfold U V W Y at hstrict
  exact_mod_cast hstrict

/-- Strict descent above the logarithmic interval. -/
theorem logarithmic_descent (k l : ℕ) (he : Even k) (hl : 32 ≤ l) (hk : l < k)
    (hc : (k + 1)^2 < l^3)
    (ht : 16*((k:ℝ)+2) ≤ exp (π^2/(2*l/((k:ℝ)+2)))) :
    (∑ i ∈ range (k + 2), ((3 * k + 1).choose i) ^ l) *
        (∑ i ∈ range (k + 1), (k.choose i) ^ l) <
    (∑ i ∈ range (k + 1), ((3 * k + 1).choose i) ^ l) *
        (∑ i ∈ range (k + 2), ((k + 1).choose i) ^ l) := by
  obtain ⟨m, hm⟩ := he
  rw [← two_mul] at hm
  let a := (2*(k:ℝ)+1)/(k+1)
  let V := ∑ i ∈ range (k+1), (k.choose i:ℝ)^l
  let W := ∑ i ∈ range (k+2), ((k+1).choose i:ℝ)^l
  have ht' : 1 ≤ 1/(100*((k:ℝ)+2))*a^l := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity),one_mul]
    have h : (k:ℝ)+2 ≤ (l:ℝ)^3 := by
      exact_mod_cast (show k+2 ≤ l^3 by
        have : k+1 ≤ (k+1)^2 := by nlinarith
        omega)
    refine (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 100)).trans
      ((power_room l hl).trans (pow_le_pow_left₀ (by norm_num) ?_ _))
    unfold a
    rw [le_div_iff₀ (by positivity)]
    linarith [show (32:ℝ) ≤ k by exact_mod_cast hl.trans hk.le]
  have w : (1+a^l)*V < W := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ (show 0 ≤ V by unfold V; positivity))
      (shifted_down k l m hm hl hk ht)
    linarith only [ht']
  exact complete_descent k l w

-- Lucas on a partial final block. Once its length exceeds the low
-- digit, it contributes exactly as a full block would.
private lemma lucas_block {m l p : ℕ} (hp : p.Prime) (hl : 0 < l)
    (q a : ℕ) (ha : m%p < a) (hap : a ≤ p) :
    (∑ i ∈ range a, (m.choose (q*p+i))^l) ≡
      ((m/p).choose q)^l * (∑ i ∈ range (m%p+1), ((m%p).choose i)^l) [MOD p] := by
  let : Fact p.Prime := ⟨hp⟩
  have step : ∀ s ≤ p, (∑ i ∈ range s, (m.choose (q*p+i))^l) ≡
      ((m/p).choose q)^l * (∑ i ∈ range s, ((m%p).choose i)^l) [MOD p] := by
    intro s
    induction s with
    | zero => intro _; simp [Nat.ModEq]
    | succ s ih =>
      intro hs
      rw [sum_range_succ,sum_range_succ,mul_add]
      refine (ih (by omega)).add ?_
      have e := Choose.choose_modEq_choose_mod_mul_choose_div_nat
        (p:=p) (n:=m) (k:=q*p+s)
      have hs' : s < p := by omega
      rw [Nat.add_comm (q*p),Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hs',
        Nat.add_mul_div_right _ _ hp.pos,Nat.div_eq_of_lt hs',zero_add] at e
      rw [← mul_pow]
      simpa only [Nat.add_comm, Nat.mul_comm] using e.pow l
  have cut : ∀ s, m%p+1 ≤ s →
      (∑ i ∈ range s, ((m%p).choose i)^l) =
      ∑ i ∈ range (m%p+1), ((m%p).choose i)^l := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base => rfl
    | succ i hi ih =>
      rw [sum_range_succ,ih,Nat.choose_eq_zero_of_lt (by omega : m%p < i),zero_pow hl.ne',add_zero]
  have h := step a hap
  rw [cut a ha] at h
  exact h

private lemma lucas_prefix {m l p : ℕ} (hp : p.Prime) (hl : 0 < l)
    (q a : ℕ) (ha : m%p < a) (hap : a ≤ p) :
    (∑ i ∈ range (q*p+a), (m.choose i)^l) ≡
      (∑ i ∈ range (q+1), ((m/p).choose i)^l) *
      (∑ i ∈ range (m%p+1), ((m%p).choose i)^l) [MOD p] := by
  have full : ∀ j, (∑ i ∈ range (j*p), (m.choose i)^l) ≡
      (∑ i ∈ range j, ((m/p).choose i)^l) *
      (∑ i ∈ range (m%p+1), ((m%p).choose i)^l) [MOD p] := by
    intro j
    induction j with
    | zero => simp [Nat.ModEq]
    | succ j ih =>
      rw [Nat.succ_mul,sum_range_add,sum_range_succ,add_mul]
      exact ih.add (lucas_block hp hl j p (Nat.mod_lt m hp.pos) le_rfl)
  rw [sum_range_add,sum_range_succ,add_mul]
  exact (full q).add (lucas_block hp hl q a ha hap)

/-- A single prime witness, involving only short rows. -/
theorem short_obstruction (k l p : ℕ) (hl : 0 < l) (hp : p.Prime)
    (hd : (3*k+1)%p < (k+1)%p)
    (hw : let R := fun a : ℕ => ∑ i ∈ range (a+1), (a.choose i)^l
          let q := (k+1)/p
          let a := (k+1)%p
          let m := 3*k+1
          let u := (∑ i ∈ range (q+1), ((m/p).choose i)^l) * R (m%p) * R q
          ¬ u * R a ≡ u * R (a-1) [MOD p]) :
    (∑ i ∈ range (k + 1), ((3 * k + 1).choose i) ^ l) *
        (∑ i ∈ range (k + 2), ((k + 1).choose i) ^ l) ≠
    (∑ i ∈ range (k + 2), ((3 * k + 1).choose i) ^ l) *
        (∑ i ∈ range (k + 1), (k.choose i) ^ l) := by
  let R := fun a : ℕ => ∑ i ∈ range (a+1), (a.choose i)^l
  let q := (k+1)/p
  let a := (k+1)%p
  let m := 3*k+1
  let v := (∑ i ∈ range (q+1), ((m/p).choose i)^l) * R (m%p)
  have he : q*p+a=k+1 := by unfold q a; rw [mul_comm,add_comm,Nat.mod_add_div]
  have hd' : m%p < a := hd
  have ha : a < p := Nat.mod_lt _ hp.pos
  have e : k=(a-1)+q*p := by omega
  have er : k%p = a-1 := by
    conv => lhs; arg 1; rw [e]
    rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega)]
  have eq : k/p = q := by
    conv => lhs; arg 1; rw [e]
    rw [Nat.add_mul_div_right _ _ hp.pos,Nat.div_eq_of_lt (by omega),zero_add]
  have hU : (∑ i ∈ range (k+1), (m.choose i)^l) ≡ v [MOD p] := by
    have h := lucas_prefix hp hl q a hd' ha.le
    rw [he] at h
    exact h
  have hY : (∑ i ∈ range (k+2), (m.choose i)^l) ≡ v [MOD p] := by
    have h := lucas_prefix hp hl q (a+1) (show m%p < a+1 by omega) ha
    rw [←add_assoc,he] at h
    exact h
  have hV : R k ≡ R q * R (a-1) [MOD p] := by
    have h := lucas_prefix hp hl q a (show k%p < a by omega) ha.le
    rw [he,er,eq] at h
    exact h
  have hW : R (k+1) ≡ R q * R a [MOD p] := by
    have h := lucas_prefix hp hl q (a+1) (show (k+1)%p < a+1 by unfold a;omega) ha
    rw [←add_assoc,he] at h
    exact h
  intro tie
  apply hw
  change v * R q * R a ≡ v * R q * R (a-1) [MOD p]
  rw [mul_assoc v (R q) (R a),mul_assoc v (R q) (R (a-1))]
  exact ((hU.mul hW).symm.trans (congrArg (fun t => t%p) tie)).trans (hY.mul hV)

/-- A sharper complete-row estimate on the upper part of the interval. -/
def H1 : Prop := ∀ l k : ℕ, Even k → 32 ≤ l → l < k → (k + 1)^2 < l^3 →
    let n := (k:ℝ)+2
    let E := exp (π^2/(2*l/n))
    8*n ≤ E → E < 16*n →
    (1+((2*(k:ℝ)+1)/(k+1))^l) * (∑ i ∈ range (k+1), (k.choose i:ℝ)^l) <
      ∑ i ∈ range (k+2), ((k+1).choose i:ℝ)^l

/-- A short-row prime certificate on the lower part of the interval. -/
def H2 : Prop := ∀ l k : ℕ, Even k → 32 ≤ l → l < k → (k + 1)^2 < l^3 →
    let n := (k:ℝ)+2
    let E := exp (π^2/(2*l/n))
    n < E → E < 8*n →
    ∃ p : ℕ, p.Prime ∧ k+1 ≤ 4*p^2 ∧ p^2 ≤ 64*(k+1) ∧ (3*k+1)%p < (k+1)%p ∧
      let R := fun a : ℕ => ∑ i ∈ range (a+1), (a.choose i)^l
      let q := (k+1)/p
      let a := (k+1)%p
      let m := 3*k+1
      let u := (∑ i ∈ range (q+1), ((m/p).choose i)^l) * R (m%p) * R q
      ¬ u * R a ≡ u * R (a-1) [MOD p]

theorem main : H1 → H2 → OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1_H3_R1_H2_R2_H2_R1_H2_R1.H2 := by
  intro upper lower l k he hl hk hc
  let n := (k:ℝ)+2
  let E := exp (π^2/(2*l/n))
  rcases le_or_gt E n with ha|ha
  · exact (logarithmic_ascent k l he hl hk hc ha).ne
  rcases le_or_gt (16*n) E with hd|hd
  · exact (logarithmic_descent k l he hl hk hc hd).ne'
  rcases le_or_gt (8*n) E with h8|h8
  · have w := upper l k he hl hk hc h8 hd
    exact (complete_descent k l w).ne'
  obtain ⟨p,hp,_,_,hdigit,hw⟩ := lower l k he hl hk hc ha h8
  exact short_obstruction k l p (by omega) hp hdigit hw

end OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1
