import OMAReductions.R_mo_89219_R1

/-!
# Nonvanishing of all minimax integral second differences

For an integer branching factor c ≥ 2, put W(x) = (1-(1-x)^c)/c.
In this coordinate the negative central difference at every positive depth
is A W^k (1+c Q(W)) with A a nonzero integer and Q an integer polynomial.
The moments of W satisfy M(j+1)/M(j)=(j+1)/(1+c(j+1)). Consequently
the integral divided by A M(k) is one modulo c in the ring of fractions
with denominators congruent to one modulo c. This proves it is nonzero.

Source https://mathoverflow.net/questions/89219
Credit @Oceanswave
-/

open Polynomial intervalIntegral Finset in
theorem OMA.solution : OMA.R_mo_89219_R1.H2 := by
  intro c n hc hn
  obtain _|m := n
  · omega
  intro T P S h
  have hc1 : (0:ℝ) < c := Nat.cast_pos.2 (by omega)
  let W := fun x : ℝ => (1-(1-x)^c)/(c:ℝ)
  have cW (x : ℝ) : c*W x = 1-(1-x)^c := mul_div_cancel₀ _ hc1.ne'
  have hW : Continuous W := by dsimp [W]; fun_prop
  have I {f : ℝ → ℝ} (hf : Continuous f) : IntervalIntegrable f MeasureTheory.volume 0 1 :=
    hf.intervalIntegrable _ _
  have key (Q : ℤ[X]) : ∀ k : ℕ, ∃ D z : ℤ, (D : ZMod c) = 1 ∧
      D*(∫ x in (0:ℝ)..1, W x^k*aeval (W x) Q) = z*∫ x in (0:ℝ)..1, W x^k := by
    induction Q using recOnHorner with
    | M0 => exact fun _ => ⟨1, 0, by simp, by simp⟩
    | MC p a _ _ ih =>
      intro k
      obtain ⟨D, z, hD, h⟩ := ih k
      refine ⟨D, z+D*a, hD, ?_⟩
      simp [mul_add]
      rw [integral_add, integral_mul_const]
      · linear_combination h
      all_goals exact I (by fun_prop)
    | MX p _ ih =>
      intro k
      obtain ⟨D, z, hD, h⟩ := ih (k+1)
      refine ⟨D*(1+c*(k+1)), z*(k+1), by simp [hD], ?_⟩
      have hd (x : ℝ) : HasDerivAt (fun x => (1-x)*W x^(k+1)) ((k+1)*W x^k - (1+c*(k+1))*W x^(k+1)) x := by
        have hw : HasDerivAt W ((1-x)^(c-1)) x := by
          refine (((((hasDerivAt_id x).const_sub 1).pow c).const_sub 1).div_const (c:ℝ)).congr_deriv ?_
          simp [hc1.ne']
        refine (((hasDerivAt_id x).const_sub 1).mul (hw.pow (k+1))).congr_deriv ?_
        simp
        linear_combination (k+1)*W x^k*(mul_pow_sub_one (by omega : c≠0) (1-x)+cW x)
      have b := integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (I (by fun_prop))
      rw [integral_sub, integral_const_mul, integral_const_mul, show W 0 = 0 by simp [W]] at b
      · simp only [mul_comm p, map_mul, aeval_X, ← mul_assoc, ← pow_succ]
        push_cast
        linear_combination (1+(c:ℝ)*(k+1))*h - z*b
      all_goals exact I (by fun_prop)
  let Z := ((c:ℤ[X])*X)^c
  have hT (y : ℝ) : Function.Semiconj (aeval y : ℤ[X] → ℝ) T fun t => (1-(1-t)^c)^c := fun _ => by simp [T]
  have tr (x : ℝ) (j : ℕ) : aeval x (T^[j+1] X) = aeval (W x) (T^[j] Z) := by
    rw [(hT _).iterate_right _ _, (hT _).iterate_right _ _, Function.iterate_succ_apply]
    simp [Z, cW]
  have shape (j : ℕ) : ∃ a : ℤ, ∃ k, ∃ U : ℤ[X], a ≠ 0 ∧ (c:ℤ)^2 ∣ a ∧ ↑c ∣ U-1 ∧ T^[j] Z = C a*X^k*U := by
    induction j with
    | zero => exact ⟨c^c, c, 1, pow_ne_zero _ (by omega), pow_dvd_pow _ hc, by simp, by simp [Z, mul_pow]⟩
    | succ j ih =>
      obtain ⟨_, k, U, ha, ⟨b, rfl⟩, hU, hy⟩ := ih
      rw [Function.iterate_succ_apply', hy]
      obtain ⟨q, hq⟩ := sq_dvd_add_pow_sub_sub (-(C (c^2*b)*X^k*U)) 1 c
      refine ⟨(c^3*b)^c, k*c, (U - (c:ℤ[X])*(C b*X^k*U^2*q))^c,
        pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ (by omega)) (right_ne_zero_of_mul ha)),
        dvd_pow ⟨c*b, by ring⟩ (by omega), ?_, ?_⟩
      · refine .trans ?_ (sub_one_dvd_pow_sub_one _ _)
        rw [sub_right_comm]
        exact dvd_sub hU (dvd_mul_right _ _)
      · rw [map_pow, pow_mul, ← mul_pow, ← mul_pow]
        refine congrArg (·^c) ?_
        simp at hq ⊢
        linear_combination -hq
  obtain ⟨a, k, U, ha, hb, hU, hy⟩ := shape m
  set Y := T^[m] Z
  have sq (p : ℤ[X]) : p^2 ∣ T p :=
    (pow_dvd_pow p hc).trans (pow_dvd_pow_of_dvd (by simpa using sub_dvd_pow_sub_pow 1 (1-p) c) c)
  obtain ⟨L, hL⟩ : Y^2 ∣ T (T Y) - 2*T Y :=
    dvd_sub ((sq Y).trans ((dvd_pow_self _ two_ne_zero).trans (sq _))) ((sq Y).mul_left _)
  obtain ⟨d, hd⟩ := hb
  have hY : ↑c ∣ Y := by simp [hy, hd, pow_two, mul_assoc]
  obtain ⟨Q, hQ⟩ : ↑c ∣ U*(1+Y*L) - 1 := by
    convert dvd_add hU (hY.mul_right (U*L)) using 1
    ring
  have e : T^[m+1] Z + T^[m+1] Z - T^[m] Z - T^[m+1+1] Z = -(C a*X^k*((c:ℤ[X])*Q+1)) := by
    rw [Function.iterate_succ_apply' T (m+1), Function.iterate_succ_apply' T m, ← hQ]
    linear_combination -hL - (1+Y*L)*hy
  have pt (x : ℝ) : aeval x P = -a*(c*(W x^k*aeval (W x) Q) + W x^k) := by
    simp only [P, map_add, map_sub, tr]
    simp only [← map_add, ← map_sub, e]
    simp
    ring
  have h0 : ∫ x in (0:ℝ)..1, aeval x P = 0 := by
    have e := congrArg (Int.cast : ℤ → ℝ) h
    push_cast at e
    refine (mul_eq_zero.1 (?_ : _ * ∏ i ∈ S, ((i:ℝ)+1) = 0)).resolve_right
      (prod_ne_zero_iff.2 fun _ _ => by positivity)
    simp_rw [aeval_eq_sum_range]
    rw [integral_finsetSum fun _ _ => I (by fun_prop), sum_mul]
    refine (sum_congr rfl fun j hj => ?_).trans e
    rw [← mul_prod_erase S _ hj]
    simp
    field_simp
  simp_rw [pt, integral_const_mul] at h0
  have h1 := (mul_eq_zero.1 h0).resolve_left (by simpa using ha)
  rw [integral_add, integral_const_mul] at h1
  obtain ⟨D, z, hD, hz⟩ := key Q k
  have hM : 0 < ∫ x in (0:ℝ)..1, W x^k :=
    intervalIntegral_pos_of_pos_on (I (by fun_prop))
      (fun x hx => pow_pos (div_pos (sub_pos.2 (pow_lt_one₀ (sub_nonneg.2 hx.2.le) (sub_lt_self _ hx.1) (by omega))) hc1) _) one_pos
  have : Fact (1 < c) := ⟨hc⟩
  have h2 : D+c*z = 0 := by
    have : ((D:ℝ)+c*z)*(∫ x in (0:ℝ)..1, W x^k) = 0 := by linear_combination (D:ℝ)*h1 - c*hz
    exact_mod_cast (mul_eq_zero.1 this).resolve_right hM.ne'
  simpa [hD] using congrArg (Int.cast : ℤ → ZMod c) h2
  all_goals exact I (by fun_prop)
