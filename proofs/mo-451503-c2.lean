import OMAStatements.S_mo_451503_c2
import Mathlib

namespace BallCube451503

open MeasureTheory OMA.S_mo_451503_c2 Pointwise

theorem lower (n : ℕ) (hn : 0 < n) (c : ℝ) (hc : 0 < c) (hc1 : c < 1) :
    ENNReal.ofReal (((1 - c) / Real.sqrt n) ^ n) ≤ volume (S n c) := by
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hsq : Real.sqrt n ^ 2 = n := Real.sq_sqrt (by positivity)
  have h1 : 1 ≤ Real.sqrt n := by
    rw [Real.one_le_sqrt]; exact_mod_cast hn
  have hsub : Set.Icc (fun _ : Fin n => c / Real.sqrt n) (fun _ => 1 / Real.sqrt n) ⊆ S n c := by
    intro x hx
    have hx' : ∀ i, c / Real.sqrt n ≤ x i ∧ x i ≤ 1 / Real.sqrt n := fun i => ⟨hx.1 i, hx.2 i⟩
    have hle1 : 1 / Real.sqrt n ≤ 1 := by rw [div_le_one hs]; exact h1
    refine ⟨fun i => ⟨(hx' i).1, (hx' i).2.trans hle1⟩, ?_⟩
    have hpos : 0 ≤ c / Real.sqrt n := by positivity
    calc ∑ i, x i ^ 2 ≤ ∑ _i : Fin n, (1 / Real.sqrt n) ^ 2 := by
          apply Finset.sum_le_sum; intro i _
          have := (hx' i); exact pow_le_pow_left₀ (hpos.trans this.1) this.2 2
      _ = 1 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow, hsq]
          field_simp
  calc ENNReal.ofReal (((1 - c) / Real.sqrt n) ^ n)
      = volume (Set.Icc (fun _ : Fin n => c / Real.sqrt n) (fun _ => 1 / Real.sqrt n)) := by
        rw [Real.volume_Icc_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← ENNReal.ofReal_pow (by rw [← sub_div]; exact div_nonneg (by linarith) hs.le), sub_div]
    _ ≤ volume (S n c) := measure_mono hsub

theorem upper (n : ℕ) (hn : 0 < n) (c : ℝ) (hc : 0 < c) (hc1 : c < 1) :
    volume (S n c) ≤ ENNReal.ofReal (Real.sqrt (1 - c ^ 2) ^ n) * volume (ball n) := by
  set a := c / Real.sqrt n with ha
  set r := Real.sqrt (1 - c ^ 2) with hr
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hsq : Real.sqrt n ^ 2 = n := Real.sq_sqrt (by positivity)
  have ha0 : 0 ≤ a := by positivity
  have hna : (n : ℝ) * a ^ 2 = c ^ 2 := by
    rw [ha, div_pow, hsq]; field_simp
  have hr0 : 0 < r := Real.sqrt_pos.2 (by nlinarith)
  have hr2 : r ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (by nlinarith)
  have hsub : S n c ⊆ (fun x => x + (-fun _ : Fin n => a)) ⁻¹' (r • ball n) := by
    intro x hx
    simp only [Set.mem_preimage]
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hr0.ne']
    show ∑ i, (r⁻¹ • (x + -fun _ : Fin n => a) : Fin n → ℝ) i ^ 2 ≤ 1
    simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    have hterm : ∀ i, (x i + -a) ^ 2 ≤ x i ^ 2 - a ^ 2 := by
      intro i; have := (hx.1 i).1; nlinarith
    have hsum : ∑ i, (x i + -a) ^ 2 ≤ 1 - c ^ 2 := by
      calc ∑ i, (x i + -a) ^ 2 ≤ ∑ i, (x i ^ 2 - a ^ 2) := Finset.sum_le_sum fun i _ => hterm i
        _ = ∑ i, x i ^ 2 - n * a ^ 2 := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
        _ ≤ 1 - c ^ 2 := by rw [hna]; linarith [hx.2]
    rw [inv_pow, hr2]
    rw [inv_mul_le_iff₀ (by nlinarith)]
    linarith
  calc volume (S n c) ≤ volume ((fun x => x + (-fun _ : Fin n => a)) ⁻¹' (r • ball n)) :=
        measure_mono hsub
    _ = volume (r • ball n) := measure_preimage_add_right _ _ _
    _ = ENNReal.ofReal (r ^ n) * volume (ball n) := by
        rw [Measure.addHaar_smul, Module.finrank_fin_fun, abs_of_nonneg (by positivity)]

end BallCube451503

theorem OMA.solution : type_of% @OMA.S_mo_451503_c2.main := by
  intro n hn c hc hc1
  exact ⟨BallCube451503.lower n hn c hc hc1, BallCube451503.upper n hn c hc hc1⟩
