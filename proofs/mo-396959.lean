import OMAStatements.S_mo_396959
-- Credit: @LordMike. Shortened from the proof by @zarnab222-dev.
import Mathlib

namespace OMA.B396959

open OMA.S_mo_396959 Filter Topology Finset Real

theorem partA (m : ℕ) (h : Fin (m + 1) → ℝ) (μ s : ℝ) (hpos : ∀ i, 0 < h i)
    (hm : hasMean h μ) (hμ : 0 < μ) (hs : 0 < s) :
    exp (-s * μ) ≤ transform h s ∧
      transform h s ≤ exp (-s * μ) + (m : ℝ) * exp (-1) / (s * μ) := by
  have hm' : (∑ i, h i ^ 2) = μ * (∑ i, h i) := hm
  have hH : 0 < ∑ i, h i := sum_pos (fun i _ => hpos i) univ_nonempty
  unfold transform
  rw [le_div_iff₀ hH, div_le_iff₀ hH]
  constructor
  · have hterm : ∀ i, exp (-s * μ) * (-s) * h i ^ 2 + exp (-s * μ) * (s * μ + 1) * h i ≤
        h i * exp (-s * h i) := fun i => by
      have h2 : exp (-s * h i) = exp (-s * μ) * exp (-s * h i + s * μ) := by
        rw [← exp_add]; ring_nf
      rw [h2]
      linarith [mul_le_mul_of_nonneg_left (add_one_le_exp (-s * h i + s * μ))
        (mul_pos (hpos i) (exp_pos (-s * μ))).le]
    have hsum := sum_le_sum fun i (_ : i ∈ univ) => hterm i
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, hm'] at hsum
    linarith
  · obtain ⟨i0, _, hi0⟩ : ∃ i ∈ univ, μ * h i ≤ h i ^ 2 :=
      exists_le_of_sum_le univ_nonempty (by rw [← mul_sum, hm'])
    have hμle : μ ≤ h i0 := by nlinarith [hpos i0]
    have hle : h i0 ≤ ∑ i, h i := single_le_sum (fun i _ => (hpos i).le) (mem_univ i0)
    have h0 : h i0 * exp (-s * h i0) ≤ (∑ i, h i) * exp (-s * μ) :=
      mul_le_mul hle (exp_le_exp.mpr (by nlinarith)) (exp_pos _).le hH.le
    have hrest := sum_le_sum fun j (_ : j ∈ univ) =>
      show h (i0.succAbove j) * exp (-s * h (i0.succAbove j)) ≤ exp (-1) / s by
        rw [le_div_iff₀ hs, neg_mul]
        linarith [mul_exp_neg_le_exp_neg_one (s * h (i0.succAbove j))]
    rw [sum_const, card_fin, nsmul_eq_mul] at hrest
    have hfrac : (m : ℝ) * (exp (-1) / s) ≤ (m : ℝ) * exp (-1) / (s * μ) * (∑ i, h i) := by
      rw [show (m : ℝ) * exp (-1) / (s * μ) * (∑ i, h i) =
        (m : ℝ) * (exp (-1) / s) * ((∑ i, h i) / μ) by field_simp]
      exact le_mul_of_one_le_right (by positivity) ((one_le_div hμ).mpr (hμle.trans hle))
    rw [add_mul, Fin.sum_univ_succAbove _ i0]
    linarith

theorem worst_bound (m : ℕ) (s : ℝ) (hs : 0 < s) :
    ∀ v ∈ {v : ℝ | ∃ h : Fin (m + 1) → ℝ, (∀ i, 0 < h i) ∧ hasMean h 1 ∧ v = transform h s},
      v ≤ exp (-s) + (m : ℝ) * exp (-1) / s := by
  rintro v ⟨h, hpos, hm, rfl⟩
  simpa using (partA m h 1 s hpos hm one_pos hs).2

theorem lower_gen (m : ℕ) (s H Q : ℝ) (hs : 0 < s) (hH : H = 1 + (m : ℝ) / s)
    (hQ : Q = 1 + (m : ℝ) / s ^ 2) :
    (m : ℝ) * exp (-(H / Q)) / H ≤ s * worst m s := by
  have hHpos : 0 < H := by rw [hH]; positivity
  have hQpos : 0 < Q := by rw [hQ]; positivity
  obtain ⟨μ, hμdef⟩ : ∃ μ : ℝ, μ = Q / H := ⟨_, rfl⟩
  have hμ : 0 < μ := by rw [hμdef]; positivity
  obtain ⟨h', hh⟩ : ∃ h' : Fin (m + 1) → ℝ, h' = Fin.cons (1 / μ) fun _ => 1 / s / μ := ⟨_, rfl⟩
  have hs1 : ∑ i, h' i = H / μ := by
    simp [hh, Fin.sum_univ_succ, hH]; ring
  have hle : transform h' s ≤ worst m s := by
    refine le_csSup ⟨_, worst_bound m s hs⟩ ⟨h', ?_, ?_, rfl⟩
    · rw [hh]; exact Fin.cases (by simpa) fun _ => by simp; positivity
    · have hs2 : ∑ i, h' i ^ 2 = Q / μ ^ 2 := by
        simp [hh, Fin.sum_univ_succ, hQ]; ring
      rw [hasMean, hs1, hs2, hμdef]; field_simp
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hle hs.le)
  have e : -s * (1 / s / μ) = -(H / Q) := by rw [hμdef]; field_simp
  rw [transform, hs1, hh, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, e, sum_const, card_fin, nsmul_eq_mul]
  have : 0 ≤ s * exp (-s * (1 / μ)) / H := by positivity
  refine le_of_le_of_eq (le_add_of_nonneg_left this) ?_
  field_simp

theorem partB (m : ℕ) :
    Tendsto (fun s => s * worst m s) atTop (𝓝 ((m : ℝ) * exp (-1))) := by
  have t : ∀ n ≠ 0, Tendsto (fun s : ℝ => 1 + (m : ℝ) / s ^ n) atTop (𝓝 1) := fun n hn => by
    simpa using (tendsto_const_nhds.div_atTop (tendsto_pow_atTop hn)).const_add (1 : ℝ)
  have t1 : Tendsto (fun s : ℝ => 1 + (m : ℝ) / s) atTop (𝓝 1) := by simpa using t 1 one_ne_zero
  have tL := (((t1.div (t 2 two_ne_zero) one_ne_zero).neg.rexp).const_mul (m : ℝ)).div t1 one_ne_zero
  have tU := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).add_const ((m : ℝ) * exp (-1))
  rw [div_one, div_one] at tL
  rw [zero_add] at tU
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tL tU ?_ ?_
  all_goals filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  · exact lower_gen m s _ _ hs rfl rfl
  · refine (mul_le_mul_of_nonneg_left (csSup_le ?_ (worst_bound m s hs)) hs.le).trans_eq ?_
    · exact ⟨_, fun _ => 1, fun _ => one_pos, by simp [hasMean], rfl⟩
    · rw [pow_one]; field_simp

end OMA.B396959

theorem OMA.solution : type_of% @OMA.S_mo_396959.main :=
  ⟨OMA.B396959.partA, OMA.B396959.partB⟩
