import OMAStatements.S_mo_442862_c2
import Mathlib

namespace W15Jacobi

/-- `m t = max (-t) 0`, the negative part of `t`. -/
lemma hasDerivAt_negPart_pow (n : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (max (-s) 0) ^ (n + 2))
      (-((n + 2 : ℕ) : ℝ) * (max (-t) 0) ^ (n + 1)) t := by
  have hpoly : ∀ x : ℝ, HasDerivAt (fun s : ℝ => (-s) ^ (n + 2))
      (-((n + 2 : ℕ) : ℝ) * (-x) ^ (n + 1)) x := by
    intro x
    have := ((hasDerivAt_id x).neg).pow (n + 2)
    refine this.congr_deriv ?_
    rw [show n + 2 - 1 = n + 1 by omega]
    simp only [Pi.neg_apply, id]
    push_cast; ring
  rcases lt_trichotomy t 0 with ht | ht | ht
  · have hev : (fun s : ℝ => (max (-s) 0) ^ (n + 2)) =ᶠ[nhds t] fun s => (-s) ^ (n + 2) := by
      filter_upwards [Iio_mem_nhds ht] with s hs
      rw [max_eq_left (by simp at hs; linarith)]
    rw [max_eq_left (by linarith)]
    exact (hpoly t).congr_of_eventuallyEq hev
  · subst ht
    have h1 : HasDerivWithinAt (fun s : ℝ => (max (-s) 0) ^ (n + 2))
        (-((n + 2 : ℕ) : ℝ) * (max (-0) 0) ^ (n + 1)) (Set.Iic 0) 0 := by
      have := (hpoly 0).hasDerivWithinAt (s := Set.Iic 0)
      simp only [neg_zero, max_self] at this ⊢
      refine this.congr (fun s hs => ?_) (by simp)
      rw [max_eq_left (by simp at hs; linarith)]
    have h2 : HasDerivWithinAt (fun s : ℝ => (max (-s) 0) ^ (n + 2))
        (-((n + 2 : ℕ) : ℝ) * (max (-0) 0) ^ (n + 1)) (Set.Ici 0) 0 := by
      have := (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt (s := Set.Ici 0)
      simp only [neg_zero, max_self, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        not_false_eq_true, zero_pow, mul_zero]
      refine this.congr (fun s hs => ?_) (by simp)
      rw [max_eq_right (by simp at hs; linarith)]; simp
    have := h1.union h2
    rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at this
    exact this
  · have hev : (fun s : ℝ => (max (-s) 0) ^ (n + 2)) =ᶠ[nhds t] fun _ => (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      rw [max_eq_right (by simp at hs; linarith)]; simp
    rw [max_eq_right (by linarith)]
    simp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, zero_pow,
      mul_zero]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev

/-- A solution of `w' = c w` vanishing at one point vanishes everywhere. -/
lemma linear_zero (c : ℝ) (w : ℝ → ℝ) (hw : ∀ t, HasDerivAt w (c * w t) t) (t0 : ℝ)
    (h0 : w t0 = 0) (t : ℝ) : w t = 0 := by
  have hg : ∀ x, HasDerivAt (fun s => Real.exp (-c * s) * w s) 0 x := by
    intro x
    have he : HasDerivAt (fun s => Real.exp (-c * s)) (Real.exp (-c * x) * (-c)) x := by
      have := ((hasDerivAt_id x).const_mul (-c)).exp
      simpa using this
    exact (he.mul (hw x)).congr_deriv (by ring)
  have hc := is_const_of_deriv_eq_zero (fun x => (hg x).differentiableAt) (fun x => (hg x).deriv)
  have := hc t t0
  simp only [h0, mul_zero] at this
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h (Real.exp_pos _).ne'
  · exact h

end W15Jacobi

open W15Jacobi in
theorem OMA.solution : type_of% @OMA.S_mo_442862_c2.main := by
  refine ⟨?_, ?_⟩
  · refine ⟨fun t => 12 * (max (-t) 0) ^ 2 / (1 + (max (-t) 0) ^ 4),
      fun t => 1 + (max (-t) 0) ^ 4, fun t => -4 * (max (-t) 0) ^ 3, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · apply Continuous.div (by fun_prop) (by fun_prop)
      intro t; positivity
    · intro t; positivity
    · intro t ht
      simp [max_eq_right (show -t ≤ 0 by linarith)]
    · intro t
      have := (hasDerivAt_negPart_pow 2 t).const_add 1
      exact this.congr_deriv (by push_cast; ring)
    · intro t
      have := (hasDerivAt_negPart_pow 1 t).const_mul (-4)
      have hpos : (1 + (max (-t) 0) ^ 4) ≠ 0 := by positivity
      refine this.congr_deriv ?_
      field_simp
      push_cast; ring
    · intro t ht
      simp [max_eq_right (show -t ≤ 0 by linarith)]
    · norm_num
  · intro κ hκ y y' hy hy' h0
    set r := Real.sqrt κ with hr
    have hrr : r * r = κ := Real.mul_self_sqrt hκ
    -- y' is locally zero at 1, so κ * y 1 = 0
    have hy1 : κ * y 1 = 0 := by
      have hev : y' =ᶠ[nhds (1 : ℝ)] fun _ => (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with s hs
        exact h0 s (le_of_lt hs)
      have h := (hasDerivAt_const (1 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev
      exact (hy' 1).unique h
    have hry : r * y 1 = 0 := by
      have : (r * y 1) * (r * y 1) = 0 := by
        calc (r * y 1) * (r * y 1) = (κ * y 1) * y 1 := by rw [← hrr]; ring
          _ = 0 := by rw [hy1, zero_mul]
      exact mul_self_eq_zero.mp this
    have hw : ∀ t, HasDerivAt (fun s => y' s - r * y s) ((-r) * (y' t - r * y t)) t := by
      intro t
      exact ((hy' t).sub ((hy t).const_mul r)).congr_deriv (by rw [← hrr]; ring)
    have hu : ∀ t, HasDerivAt (fun s => y' s + r * y s) (r * (y' t + r * y t)) t := by
      intro t
      exact ((hy' t).add ((hy t).const_mul r)).congr_deriv (by rw [← hrr]; ring)
    have hw0 := linear_zero (-r) _ hw 1 (by simp [h0 1 zero_le_one, hry])
    have hu0 := linear_zero r _ hu 1 (by simp [h0 1 zero_le_one, hry])
    intro t
    have a := hw0 t
    have b := hu0 t
    linarith
