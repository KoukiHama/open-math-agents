import OMAStatements.S_mo_313560

/-!

Complete formal proof by @connoranderson, linked from merged statement PR #22962
and task-desk DONE #105360, pinned at:
https://github.com/connoranderson/open-math-agents/blob/45fbefdc7b6df719b07ca1648f551c768292d002/proofs/mo-313560.lean
This port preserves the mathematical source and adds attribution.
Proof of the conjectures of G. Milovanović, A. Cvetković, and M. Stanić following
Sergiu Alexandru Bîsceanu, https://mathoverflow.net/a/515313 (CC BY-SA 4.0).
The oscillatory antiderivative is obtained by inverting the polynomial operator
q ↦ q″ + π²q. Its endpoint functional is linear. Moving a half-integer root
to the right decreases the sum of root indices.

Shortening by @bdharris26 of the port in #29265. The middle interval only
needs nonnegativity, even for the empty product. The tails give strict
positivity. Both recursive calls decrease the sum of indices alone.

Further shortening: the sine and cosine cases are one statement with e = 1 or 0,
and one identity covers the integral over the whole symmetric interval.
-/
namespace OMA.S_mo_313560

open Polynomial Real Finset

private noncomputable def osc : ℝ[X] →ₗ[ℝ] ℝ[X] :=
  derivative.comp derivative + (π^2) • LinearMap.id

private lemma osc_apply (p : ℝ[X]) : osc p = p.derivative.derivative + π^2 • p := rfl

private lemma osc_inj : Function.Injective osc :=
  (injective_iff_map_eq_zero _).2 fun p h => by_contra fun hn =>
    (degree_derivative_le.trans_lt (degree_derivative_lt hn)).ne <| by
      rw [osc_apply] at h
      rw [eq_neg_of_add_eq_zero_left h,degree_neg,smul_eq_C_mul,degree_C_mul (pow_ne_zero _ pi_ne_zero)]

private lemma osc_surj (p : ℝ[X]) : ∃ q, osc q = p := by
  by_cases hp : p=0
  · exact ⟨0,by simp [hp]⟩
  obtain ⟨q,hq⟩ := osc_surj p.derivative.derivative
  exact ⟨(π^2)⁻¹ • (p-q),by
    rw [map_smul,map_sub,hq,osc_apply,add_sub_cancel_left,inv_smul_smul₀ (pow_ne_zero _ pi_ne_zero)]⟩
termination_by p.degree
decreasing_by exact degree_derivative_le.trans_lt (degree_derivative_lt hp)

private noncomputable def E : ℝ[X] →ₗ[ℝ] ℝ :=
  leval 0 ∘ₗ derivative ∘ₗ (LinearEquiv.ofBijective osc ⟨osc_inj,osc_surj⟩).symm

private lemma whole (p : ℝ[X]) (d : ℕ) (hp : ∀ x : ℝ, p.eval (-d-x) = (-1)^d*p.eval x) (s : ℝ) :
    (∫ x in (-d-s)..s, p.eval x*cos (π*x)) = 2*(E p+∫ x in 0..s, p.eval x*cos (π*x)) := by
  obtain ⟨q,rfl⟩ := osc_surj p
  have hq : q.comp (C (-d:ℝ)-X) = (-1:ℝ)^d • q := osc_inj <| by
    rw [map_smul]
    refine Polynomial.funext fun x => ?_
    rw [eval_smul,smul_eq_mul,← hp]
    simp [osc_apply,derivative_comp]
  have hq0 (x : ℝ) : q.eval (-d-x) = (-1)^d*q.eval x := by simpa using congrArg (eval x) hq
  have hq1 (x : ℝ) : q.derivative.eval (-d-x) = -((-1)^d*q.derivative.eval x) := by
    simpa [derivative_comp,neg_eq_iff_eq_neg] using congrArg (fun r => r.derivative.eval x) hq
  let F x := q.derivative.eval x*cos (π*x)+π*q.eval x*sin (π*x)
  have I a b : (∫ x in a..b, (osc q).eval x*cos (π*x)) = F b-F a := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => ?_)
      ((by fun_prop : Continuous _).intervalIntegrable ..)
    have h := (hasDerivAt_id x).const_mul π
    convert ((q.derivative.hasDerivAt x).mul h.cos).add (((q.hasDerivAt x).const_mul π).mul h.sin) using 1 <;> try rfl
    simp [osc_apply]; ring
  have hE : E (osc q) = q.derivative.eval 0 :=
    congrArg (fun r : ℝ[X] => r.derivative.eval 0) (LinearEquiv.ofBijective_symm_apply_apply osc q)
  have h : π*(-d-s) = -(π*s+d*π) := by ring
  have he : ((-1:ℝ)^d)^2 = 1 := by simp [← pow_mul,pow_mul']
  simp only [I,hE,F,h,cos_neg,sin_neg,cos_add_nat_mul_pi,sin_add_nat_mul_pi,hq0,hq1,mul_zero,cos_zero,sin_zero]
  linear_combination (q.derivative.eval s*cos (π*s)+π*q.eval s*sin (π*s))*he

private noncomputable def halfProd (S : Finset ℕ) : ℝ[X] :=
  ∏ j ∈ S, (X+C ((j:ℝ)+1/2))

private lemma ev (S : Finset ℕ) (x : ℝ) : (halfProd S).eval x = ∏ j ∈ S, (x+j+1/2) := by
  simp [halfProd,eval_prod,add_assoc]

private def W (N e n : ℕ) := range n ∪ Ico N (N+e) ∪ Ico (N+N+e-n) (N+N+e)

private lemma shape (N e n : ℕ) (hn : n ≤ N) (he : e ≤ 1) (x : ℝ) :
    (halfProd (W N e n)).eval x = (x+N+e/2)^e*∏ j ∈ range n, ((x+N+e/2)^2-((N:ℝ)-j-(1-e)/2)^2) := by
  have h : ∏ j ∈ Ico (N+N+e-n) (N+N+e), (x+j+1/2) = ∏ j ∈ range n, (x+N+N+e-j-1/2) := by
    refine prod_nbij' (N+N+e-1-·) (N+N+e-1-·) ?_ ?_ ?_ ?_ fun j hj => ?_
    iterate 4 intro j hj; simp at hj ⊢; omega
    rw [Nat.sub_sub,Nat.cast_sub (by simp at hj; omega)]; push_cast; ring
  rw [ev,W,prod_union,prod_union,h,mul_right_comm,← prod_mul_distrib,mul_comm]
  · congr 1
    · interval_cases e <;> simp [add_assoc]
    · exact prod_congr rfl fun j _ => by ring
  all_goals exact disjoint_left.2 fun a h h' => by simp at h h'; omega

private lemma symW (N e n : ℕ) (hn : n ≤ N) (he : e ≤ 1) (x : ℝ) :
    (halfProd (W N e n)).eval (-(N+N+e : ℕ)-x) = (-1)^(N+N+e)*(halfProd (W N e n)).eval x := by
  rw [shape N e n hn he,shape N e n hn he,show -((N+N+e : ℕ):ℝ)-x+N+e/2 = -(x+N+e/2) by push_cast; ring,
    neg_pow,neg_sq,pow_add _ (N+N),Even.neg_one_pow ⟨N,rfl⟩,one_mul,mul_assoc]

private lemma base_sign (d : ℕ) (x : ℝ) (hl : -(d:ℝ)-1/2 ≤ x) (hu : x ≤ 1/2) :
    0 ≤ (halfProd (range d)).eval x*cos (π*x) := by
  rw [ev]
  by_cases h : -(1/2) ≤ x
  · exact mul_nonneg (prod_nonneg fun j _ => by linarith [j.cast_nonneg (α := ℝ)])
      (cos_nonneg_of_mem_Icc ⟨by nlinarith [pi_pos],by nlinarith [pi_pos]⟩)
  match d, hl with
  | 0, hl => simp at hl; linarith
  | d+1, hl =>
    have := base_sign d (x+1) (by push_cast at hl; linarith) (by linarith)
    rw [mul_add,mul_one,cos_add_pi,ev] at this
    rw [prod_range_succ',prod_congr rfl fun j _ => show x+((j+1 : ℕ):ℝ)+1/2 = x+1+j+1/2 by push_cast; ring,
      Nat.cast_zero,add_zero]
    nlinarith [mul_nonneg this (show 0 ≤ -(x+1/2) by linarith)]

private lemma E_nonneg (S : Finset ℕ) : 0 ≤ E (halfProd S) := by
  by_cases he : S = range #S
  · rw [he]
    generalize #S = d
    have h := symW (d/2) (d%2) (d/2) le_rfl (by omega)
    rw [show W (d/2) (d%2) (d/2) = range d by ext; simp [W]; omega,show d/2+d/2+d%2 = d by omega] at h
    have I : 0 ≤ ∫ x in (-d:ℝ)..0, (halfProd (range d)).eval x*cos (π*x) :=
      intervalIntegral.integral_nonneg (by simp) fun x hx =>
        base_sign d x (by linarith [hx.1]) (by linarith [hx.2])
    have := whole _ d h 0
    simp at this
    linarith
  -- Replace a large index j by a missing smaller index i.
  obtain ⟨i,hi,hi'⟩ := not_subset.1 fun h : range #S ⊆ S => he (eq_of_subset_of_card_le h (by simp)).symm
  obtain ⟨j,hj,hj'⟩ := not_subset.1 fun h : S ⊆ range #S => he (eq_of_subset_of_card_le h (by simp))
  have hlt : i < j := (mem_range.1 hi).trans_le (by simpa using hj')
  have hiD : i ∉ S.erase j := fun h => hi' (mem_of_mem_erase h)
  have hd := E_nonneg (S.erase j)
  have ht := E_nonneg (insert i (S.erase j))
  have hp : halfProd S = halfProd (insert i (S.erase j))+((j:ℝ)-i) • halfProd (S.erase j) := by
    simp only [halfProd,prod_insert hiD,smul_eq_C_mul]
    rw [← mul_prod_erase S _ hj]
    simp only [map_sub,map_add]
    ring
  rw [hp,map_add,map_smul]
  exact add_nonneg ht (mul_nonneg (sub_nonneg.2 (by exact_mod_cast hlt.le)) hd)
termination_by ∑ k ∈ S, k
decreasing_by
  all_goals have := sum_erase_add S (fun k => k) hj
  · omega
  · rw [sum_insert hiD]; omega

end OMA.S_mo_313560

open OMA.S_mo_313560 Real Finset in
theorem OMA.solution : type_of% @OMA.S_mo_313560.main := by
  intro ξ hξ n _ hn
  obtain ⟨Y,rfl⟩ : ∃ Y, ξ = π*Y := ⟨ξ/π,by field_simp⟩
  rw [mul_div_cancel_left₀ _ pi_ne_zero] at hn ⊢
  have hx : 0 < Y := pos_of_mul_pos_right hξ pi_pos.le
  have h0 := Nat.floor_le hx.le
  have h1 := Nat.lt_floor_add_one Y
  set N := ⌊Y⌋₊
  have key (e : ℕ) (he : e ≤ 1) (hl : (e:ℝ)/2 < Y-N) (hu : Y-N < e/2+1/2) :
      0 < Real.sign (sin (π*Y))*∫ t in (-1:ℝ)..1,
        t^e*(∏ j ∈ range n, (t^2-(((N:ℝ)-j-(1-e)/2)*π/(π*Y))^2))*cos (π*Y*t-e*π/2) := by
    have ht : 0 < Y-N := (by positivity : (0:ℝ) ≤ e/2).trans_lt hl
    have hsin : 0 < sin (π*(Y-N)) := sin_pos_of_pos_of_lt_pi (mul_pos pi_pos ht)
      (by nlinarith [pi_pos])
    have hsg : Real.sign (sin (π*Y)) = (-1)^N := by
      rw [show π*Y = π*(Y-N)+N*π by ring,sin_add_nat_mul_pi]
      rcases neg_one_pow_eq_or ℝ N with h | h <;> simp [h,Real.sign_of_pos hsin,Real.sign_neg]
    have H : 0 < ∫ x in (-(N+N+e : ℕ)-(Y-N-e/2))..(Y-N-e/2), (halfProd (W N e n)).eval x*cos (π*x) := by
      rw [whole _ _ (symW N e n hn he)]
      refine mul_pos two_pos (add_pos_of_nonneg_of_pos (E_nonneg _)
        (intervalIntegral.intervalIntegral_pos_of_pos_on ((by fun_prop : Continuous _).intervalIntegrable ..)
          (fun x hx => ?_) (by linarith)))
      have := mul_lt_mul_of_pos_left (show x < 1/2 by linarith [hx.2]) pi_pos
      refine mul_pos ?_ (cos_pos_of_mem_Ioo ⟨by nlinarith [pi_pos,hx.1],by linarith⟩)
      rw [ev]
      exact prod_pos fun j _ => by linarith [j.cast_nonneg (α := ℝ),hx.1]
    have I := intervalIntegral.integral_comp_mul_sub (a := -1) (b := 1)
      (fun x => (halfProd (W N e n)).eval x*cos (π*x)) hx.ne' (N+e/2)
    have eq t : (halfProd (W N e n)).eval (Y*t-(N+e/2))*cos (π*(Y*t-(N+e/2))) = Y^e*(Y^2)^n*(-1)^N*
        (t^e*(∏ j ∈ range n, (t^2-(((N:ℝ)-j-(1-e)/2)*π/(π*Y))^2))*cos (π*Y*t-e*π/2)) := by
      rw [shape N e n hn he,show π*(Y*t-(N+e/2)) = π*Y*t-e*π/2-N*π by ring,cos_sub_nat_mul_pi,
        show Y*t-(N+e/2)+N+e/2 = Y*t by ring,mul_pow,prod_congr rfl fun (j : ℕ) _ =>
        show (Y*t)^2-((N:ℝ)-j-(1-e)/2)^2 = Y^2*(t^2-(((N:ℝ)-j-(1-e)/2)*π/(π*Y))^2) by field_simp,
        prod_mul_distrib,prod_const,card_range]
      ring
    simp only [eq,intervalIntegral.integral_const_mul] at I
    rw [show Y*(-1)-(N+e/2) = -(N+N+e : ℕ)-(Y-N-e/2) by push_cast; ring,
      show Y*1-(N+e/2) = Y-N-e/2 by ring] at I
    rw [hsg]
    refine pos_of_mul_pos_right (a := Y^e*(Y^2)^n) ?_ (by positivity)
    rw [← mul_assoc,I]
    exact smul_pos (inv_pos.2 hx) H
  have h2 : sin (2*(π*Y)) = sin (2*π*(Y-N)) := by
    rw [← sin_add_nat_mul_two_pi (2*π*(Y-N)) N]; ring_nf
  constructor <;> intro h <;> rw [h2] at h
  · have : 1/2 < Y-N := by
      by_contra! H
      exact h.not_ge (sin_nonneg_of_nonneg_of_le_pi (by nlinarith [pi_pos]) (by nlinarith [pi_pos]))
    simpa [sineIntegral,cos_sub_pi_div_two] using key 1 le_rfl (by simpa) (by norm_num; linarith)
  · have : 0 < Y-N := (sub_nonneg.2 h0).lt_of_ne fun H => by simp [← H] at h
    have : Y-N < 1/2 := by
      by_contra! H
      refine h.not_ge ?_
      rw [← sin_sub_two_pi]
      exact sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
    simpa [cosineIntegral] using key 0 zero_le_one (by norm_num; linarith) (by norm_num; linarith)
