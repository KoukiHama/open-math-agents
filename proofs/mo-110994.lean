import OMAStatements.S_mo_110994
import Mathlib

namespace OMA.P110994
open OMA.S_mo_110994 Set
open MeasureTheory hiding average

noncomputable def E (m : ℤ) (t : ℝ) : ℂ := Complex.exp (-2 * Real.pi * (m : ℂ) * (t : ℂ) * Complex.I)

theorem E_cont (m : ℤ) : Continuous (E m) := by unfold E; fun_prop

theorem E_add (m n : ℤ) (t : ℝ) : E (m + n) t = E m t * E n t := by
  unfold E; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem integral_E (m : ℤ) : ∫ t in (0:ℝ)..1, E m t = if m = 0 then 1 else 0 := by
  split_ifs with hm
  · simp [E, hm]
  · have hc : -2 * Real.pi * (m : ℂ) * Complex.I ≠ 0 := by simp [hm, Real.pi_ne_zero]
    have e : E m = fun t : ℝ => Complex.exp (-2 * Real.pi * (m : ℂ) * Complex.I * t) :=
      funext fun t => by unfold E; congr 1; ring
    rw [e, integral_exp_mul_complex hc, Complex.ofReal_one, mul_one,
      Complex.exp_eq_one_iff.2 ⟨-m, by push_cast; ring⟩]
    simp

theorem avg (g : ℝ → ℂ) (hg : ∀ a b, IntervalIntegrable g volume a b) (r : ℕ) (hr : 0 < r) :
    IntervalIntegrable (average g r) volume 0 1 ∧
      ∫ x in (0:ℝ)..1, average g r x = ∫ t in (0:ℝ)..1, g t := by
  have hr' : (r:ℝ) ≠ 0 := by positivity
  have hi : ∀ j ∈ Finset.univ, IntervalIntegrable (fun x => g ((x + (j : Fin r).val) / r)) volume 0 1 := by
    intro j _
    simpa [← div_eq_mul_inv, hr'] using
      ((hg (j.val / r) ((1 + j.val) / r)).comp_mul_right (c := (r:ℝ)⁻¹)).comp_add_right (j.val : ℝ)
  unfold average
  refine ⟨by simpa only [Finset.sum_apply] using (IntervalIntegrable.sum _ hi).div_const (r:ℂ), ?_⟩
  have h : ∀ j : ℕ, ∫ x in (0:ℝ)..1, g ((x + j) / r) = r * ∫ t in (j:ℝ)/r..(j+1 : ℕ)/r, g t := by
    intro j
    rw [intervalIntegral.integral_comp_add_right (fun y => g (y / r)),
      intervalIntegral.integral_comp_div g hr', Complex.real_smul]
    simp [add_comm]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_finsetSum hi]
  simp only [h, ← Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun j => ∫ t in (j:ℝ)/r..(j+1 : ℕ)/r, g t),
    intervalIntegral.sum_integral_adjacent_intervals (a := fun j : ℕ => (j:ℝ)/r) (fun j _ => hg _ _)]
  simp [hr', hr.ne']

theorem parseval {n : ℕ} (c : Fin n → ℂ) (s : Fin n → ℤ) (hs : Function.Injective s) :
    ∫ x in (0:ℝ)..1, ‖∑ i, c i * E (s i) x‖ ^ 2 = ∑ i, ‖c i‖ ^ 2 := by
  have h1 : ∀ x : ℝ, ((‖∑ i, c i * E (s i) x‖ ^ 2 : ℝ) : ℂ) =
      ∑ p : Fin n × Fin n, c p.1 * star (c p.2) * E (s p.1 - s p.2) x := by
    intro x
    push_cast
    rw [← Complex.mul_conj', map_sum, Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have e : star (E (s j) x) = E (-s j) x := by simp [E, ← Complex.exp_conj, map_ofNat]
    rw [map_mul, starRingEnd_apply, starRingEnd_apply, e, sub_eq_add_neg, E_add]; ring
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  simp only [h1]
  rw [intervalIntegral.integral_finsetSum fun p _ => ((E_cont _).intervalIntegrable 0 1).const_mul _,
    Fintype.sum_prod_type]
  simp [integral_E, sub_eq_zero, hs.eq_iff, Complex.mul_conj']

end OMA.P110994

open OMA.S_mo_110994 OMA.P110994 Set in
open MeasureTheory hiding average in
theorem OMA.solution : type_of% @OMA.S_mo_110994.main := by
  intro f hper hint ⟨B, hB⟩ r hr
  have hrpos : (0:ℝ) < r := Nat.cast_pos.2 hr
  have hrC : (r:ℂ) ≠ 0 := Nat.cast_ne_zero.2 hr.ne'
  have hfi := hper.intervalIntegrable₀ one_ne_zero hint
  have hii := (avg f hfi r hr).1
  have claim1 : ∀ k : ℤ, coeff (average f r) k = coeff f ((r : ℤ) * k) := by
    intro k
    have e : ∀ x : ℝ, average f r x * E k x = average (fun t => f t * E (r * k) t) r x := by
      intro x
      unfold average
      rw [div_mul_eq_mul_div, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      exact Complex.exp_eq_exp_iff_exists_int.2 ⟨k * j.val, by push_cast; field_simp; ring⟩
    exact (intervalIntegral.integral_congr fun x _ => e x).trans
      (avg _ (fun a b => (hfi a b).mul_continuousOn (E_cont _).continuousOn) r hr).2
  have hcell : ∀ j : ℕ, j < r → Icc ((j:ℝ)/r) (((j:ℝ)+1)/r) ⊆ Icc 0 1 := fun j hj =>
    Icc_subset_Icc (by positivity) ((div_le_one hrpos).2 (by exact_mod_cast hj))
  have hmem : ∀ j : ℕ, ∀ t ∈ Icc (0:ℝ) 1, (t + j) / r ∈ Icc ((j:ℝ)/r) (((j:ℝ)+1)/r) :=
    fun j t ht => ⟨by gcongr; linarith [ht.1], by rw [add_comm (j:ℝ)]; gcongr; exact ht.2⟩
  have claim2 : ∀ x ∈ Icc (0:ℝ) 1, ‖average f r x - coeff f 0‖ ≤ gap f r := by
    intro x hx
    have h0 : ∫ y in (0:ℝ)..1, average f r y = coeff f 0 := by simpa [coeff] using claim1 0
    have e : average f r x - coeff f 0 = ∫ y in (0:ℝ)..1, (average f r x - average f r y) := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const hii, h0]; simp
    rw [e]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := gap f r) fun y hy => ?_).trans_eq
      (by simp)
    rw [uIoc_of_le zero_le_one] at hy
    unfold average gap
    rw [← sub_div, ← Finset.sum_sub_distrib, norm_div, Complex.norm_natCast]
    gcongr
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    exact le_csSup ⟨B + B, fun _ ⟨_, ha, _, hb, e⟩ => e ▸ (norm_sub_le _ _).trans
      (add_le_add (hB _ (hcell j j.2 ha)) (hB _ (hcell j j.2 hb)))⟩
      ⟨_, hmem j x hx, _, hmem j y (Ioc_subset_Icc_self hy), rfl⟩
  have claim4 : ∀ L : ℝ, (∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      ‖f x - f y‖ ≤ L * |x - y|) → gap f r ≤ L / (r : ℝ) := by
    intro L hL
    have hL0 : 0 ≤ L := by simpa using (norm_nonneg _).trans (hL 0 (by simp) 1 (by simp))
    unfold gap
    gcongr
    refine (Finset.sum_le_sum (g := fun _ => L / r) fun j _ => Real.sSup_le ?_ (by positivity)).trans_eq
      (by simp; field_simp)
    rintro d ⟨x, hx, y, hy, rfl⟩
    refine (hL x (hcell j j.2 hx) y (hcell j j.2 hy)).trans ?_
    rw [div_eq_mul_one_div L]; gcongr
    exact (Real.dist_le_of_mem_Icc hx hy).trans_eq (by ring)
  have claim3 : ∀ (n : ℕ) (u v : Fin n → ℂ), ‖compressed f r u v‖ ≤
      gap f r * Real.sqrt (∑ i, ‖u i‖ ^ 2) * Real.sqrt (∑ i, ‖v i‖ ^ 2) := by
    intro n u v
    let h : ℝ → ℂ := fun x => average f r x - coeff f 0
    have hhi : IntervalIntegrable h volume 0 1 := hii.sub intervalIntegrable_const
    let U : ℝ → ℂ := fun x => ∑ i, star (u i) * E i.val x
    let V : ℝ → ℂ := fun x => ∑ j, v j * E (-j.val) x
    have hUc : Continuous U := continuous_finsetSum _ fun i _ => continuous_const.mul (E_cont _)
    have hVc : Continuous V := continuous_finsetSum _ fun i _ => continuous_const.mul (E_cont _)
    have hentry : ∀ i j : Fin n, ∫ x in (0:ℝ)..1, h x * E ((i.val:ℤ) - j.val) x =
        coeff f (r * ((i.val:ℤ) - j.val)) - (if i = j then coeff f 0 else 0) := by
      intro i j
      simp only [h, sub_mul]
      rw [intervalIntegral.integral_sub (hii.mul_continuousOn (E_cont _).continuousOn)
        (((E_cont _).intervalIntegrable _ _).const_mul _), intervalIntegral.integral_const_mul,
        integral_E]
      congr 1
      · exact claim1 _
      · simp [sub_eq_zero, Fin.val_inj]
    have hrep : compressed f r u v = ∫ x in (0:ℝ)..1, h x * U x * V x := by
      have e : ∀ x, h x * U x * V x = ∑ p : Fin n × Fin n,
          star (u p.1) * v p.2 * (h x * E ((p.1.val:ℤ) - p.2.val) x) := by
        intro x
        simp only [U, V]
        rw [mul_assoc, Finset.sum_mul_sum, Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [sub_eq_add_neg, E_add]; ring
      simp only [e]
      rw [intervalIntegral.integral_finsetSum fun p _ =>
        (hhi.mul_continuousOn (E_cont _).continuousOn).const_mul _, Fintype.sum_prod_type]
      simp only [intervalIntegral.integral_const_mul, hentry, compressed]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hPU : ∫ x in (0:ℝ)..1, ‖U x‖ ^ 2 = ∑ i, ‖u i‖ ^ 2 :=
      (parseval (fun i => star (u i)) (fun i => (i.val : ℤ))
        (Nat.cast_injective.comp Fin.val_injective)).trans (by simp)
    have hPV : ∫ x in (0:ℝ)..1, ‖V x‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 :=
      parseval v (fun i => -(i.val : ℤ))
        (neg_injective.comp (Nat.cast_injective.comp Fin.val_injective))
    have hCS : ∫ x in (0:ℝ)..1, ‖U x‖ * ‖V x‖ ≤
        Real.sqrt (∑ i, ‖u i‖ ^ 2) * Real.sqrt (∑ i, ‖v i‖ ^ 2) := by
      have hd := discrim_le_zero (a := ∑ i, ‖u i‖ ^ 2)
        (b := -2 * ∫ x in (0:ℝ)..1, ‖U x‖ * ‖V x‖) (c := ∑ i, ‖v i‖ ^ 2) fun t => by
        have : 0 ≤ ∫ x in (0:ℝ)..1, (t * ‖U x‖ - ‖V x‖) ^ 2 :=
          intervalIntegral.integral_nonneg zero_le_one fun x _ => sq_nonneg _
        have e : ∀ x, (t * ‖U x‖ - ‖V x‖) ^ 2 =
            t * t * ‖U x‖ ^ 2 + -2 * t * (‖U x‖ * ‖V x‖) + ‖V x‖ ^ 2 := fun x => by ring
        simp only [e] at this
        rw [intervalIntegral.integral_add, intervalIntegral.integral_add,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hPU, hPV] at this
        · linarith
        all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
      rw [← Real.sqrt_mul (by positivity)]
      apply Real.le_sqrt_of_sq_le
      unfold discrim at hd
      linarith
    rw [hrep, mul_assoc]
    refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun x => gap f r * (‖U x‖ * ‖V x‖))
      zero_le_one (ae_of_all _ fun x hx => ?_) (Continuous.intervalIntegrable (by fun_prop) _ _)).trans ?_
    · rw [norm_mul, norm_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_right (claim2 x (Ioc_subset_Icc_self hx)) (by positivity)
    · rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left hCS ((norm_nonneg _).trans (claim2 0 (by simp)))
  exact ⟨claim1, claim2, claim3, claim4⟩
