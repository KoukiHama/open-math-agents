import OMAStatements.S_mo_242355

section

open MeasureTheory OMA.S_mo_242355 ContinuousLinearMap
open scoped Convolution

namespace OMA.P_mo_242355

private lemma density_props (A : Set ℝ) (hAm : MeasurableSet A)
    (hAsub : A ⊆ Set.Icc (-1) 1) (hApos : 0 < (volume A).toReal) :
    ∀ n : ℕ, (∀ x, 0 ≤ density A (n + 1) x) ∧
      (∀ x, density A (n + 1) x ≤ (volume A).toReal⁻¹) ∧
      (∀ x, x ∉ Set.Icc (-(n + 1 : ℝ)) (n + 1) → density A (n + 1) x = 0) ∧
      Integrable (density A (n + 1)) ∧ ∫ x, density A (n + 1) x = 1
  | 0 => ⟨Set.indicator_nonneg fun _ _ => by positivity,
      Set.indicator_le' (fun _ _ => le_rfl) fun _ _ => by positivity,
      fun _ hx => (Set.indicator_of_notMem (fun h => hx (by simpa using hAsub h)) _ :
        densityOne A _ = 0),
      (integrableOn_const (measure_ne_top_of_subset hAsub (by simp))).integrable_indicator hAm,
      (integral_indicator_const _ hAm).trans (mul_inv_cancel₀ hApos.ne')⟩
  | n + 1 => by
    obtain ⟨hnn, -, hsupp, hint, hvol⟩ := density_props A hAm hAsub hApos n
    obtain ⟨hnn1, hle1, -, hint1, hvol1⟩ := density_props A hAm hAsub hApos 0
    refine ⟨fun x => integral_nonneg fun y => mul_nonneg (hnn y) (hnn1 _), fun x => ?_,
      fun x hx => integral_eq_zero_of_ae (.of_forall fun y => ?_),
      hint.integrable_convolution (mul ℝ ℝ) hint1,
      (integral_convolution (mul ℝ ℝ) hint hint1).trans (by rw [hvol, hvol1]; exact one_mul 1)⟩
    · refine (integral_mono_of_nonneg (.of_forall fun y => mul_nonneg (hnn y) (hnn1 _))
        (hint.mul_const _) (.of_forall fun y => mul_le_mul_of_nonneg_left (hle1 _) (hnn y))).trans_eq ?_
      rw [integral_mul_const, hvol, one_mul]
    · by_contra h
      obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h
      have hy := not_imp_comm.1 (hsupp y) h1
      have hz := hAsub (Set.mem_of_indicator_ne_zero h2)
      refine hx ⟨?_, ?_⟩ <;> push_cast <;> linarith [hy.1, hy.2, hz.1, hz.2]

private lemma density_symm (A : Set ℝ) (hAsym : ∀ x, x ∈ A → -x ∈ A) :
    ∀ n x, density A (n + 1) (-x) = density A (n + 1) x
  | 0, x => by
    have hx : -x ∈ A ↔ x ∈ A := ⟨fun h => by simpa using hAsym _ h, hAsym x⟩
    classical simp only [density, densityOne, Set.indicator, hx]
  | n + 1, _ => convolution_neg_of_neg_eq (mul ℝ ℝ) (.of_forall (density_symm A hAsym n))
      (.of_forall (density_symm A hAsym 0))

private lemma density_assoc (A : Set ℝ) (hAm : MeasurableSet A)
    (hAsub : A ⊆ Set.Icc (-1) 1) (hApos : 0 < (volume A).toReal) (m : ℕ) :
    ∀ n, density A (m + n + 2) = density A (m + 1) ⋆[mul ℝ ℝ] density A (n + 1)
  | 0 => rfl
  | n + 1 => by
    have hp := density_props A hAm hAsub hApos
    obtain ⟨hnn, hle, -, hm, -⟩ := hp m
    have hn := (hp n).2.2.2.1
    have h1 := (hp 0).2.2.2.1
    ext x
    exact (congr_arg (fun f => (f ⋆[mul ℝ ℝ] density A 1) x)
      (density_assoc A hAm hAsub hApos m n)).trans (convolution_assoc _ _ _ (mul ℝ ℝ)
      (fun _ _ _ => mul_assoc _ _ _) hm.1 hn.1 h1.1
      (hm.ae_convolution_exists _ hn) (hn.norm.ae_convolution_exists _ h1.norm)
      (((hn.norm.integrable_convolution _ h1.norm).comp_sub_left x).bdd_mul hm.norm.1
        (c := (volume A).toReal⁻¹) (.of_forall fun y => by
          rw [norm_norm, Real.norm_of_nonneg (hnn y)]; exact hle y)))

end OMA.P_mo_242355

open OMA.P_mo_242355

theorem OMA.solution : type_of% @OMA.S_mo_242355.main := by
  constructor
  · intro A hAm hAsub hAsym hApos
    have hp := density_props A hAm hAsub hApos
    have hs := density_symm A hAsym
    refine ⟨?_, fun k hk => ?_⟩
    · have h : ∀ y, density A 1 y * density A 1 (0 - y) = (volume A).toReal⁻¹ * density A 1 y :=
        fun y => by
          rw [zero_sub, hs 0]
          by_cases hy : y ∈ A <;> simp [density, densityOne, hy]
      refine (integral_congr_ae (.of_forall h)).trans ?_
      rw [integral_const_mul, (hp 0).2.2.2.2, mul_one]
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
      obtain ⟨hnn, hle, hsupp, hint, hvol⟩ := hp n
      rw [show 2 * (n + 1) = n + n + 2 by ring, density_assoc A hAm hAsub hApos]
      simp only [convolution_def, mul_apply', zero_sub, hs n]
      have key : ∀ c : ℝ, 2 * c - 2 * (n + 1) * c ^ 2 ≤
          ∫ y, density A (n + 1) y * density A (n + 1) y := fun c => by
        have hS : Integrable ((Set.Icc (-(n + 1 : ℝ)) (n + 1)).indicator fun _ => c ^ 2) :=
          (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
        refine le_of_eq_of_le ?_ (integral_mono ((hint.const_mul (2 * c)).sub hS)
          (hint.bdd_mul hint.1 (c := (volume A).toReal⁻¹) (.of_forall fun y => ?_)) fun y => ?_)
        · rw [integral_sub' (hint.const_mul _) hS, integral_const_mul, hvol,
            integral_indicator_const _ measurableSet_Icc,
            Real.volume_real_Icc_of_le (neg_le_self (by positivity)), smul_eq_mul]
          ring
        · rw [Real.norm_of_nonneg (hnn y)]; exact hle y
        · by_cases hy : y ∈ Set.Icc (-(n + 1 : ℝ)) (n + 1)
          · simp only [Pi.sub_apply, Set.indicator_of_mem hy]
            nlinarith [sq_nonneg (density A (n + 1) y - c)]
          · rw [Pi.sub_apply, hsupp y hy, Set.indicator_of_notMem hy]; simp
      refine le_of_eq_of_le ?_ (key (1 / (2 * (n + 1))))
      push_cast
      field_simp
      ring
  · let A : Set ℝ := Set.Icc (-1) (-7 / 8) ∪ Set.Icc (7 / 8) 1
    have h : ∀ x, densityOne A x ≠ 0 → -1 ≤ x ∧ x ≤ -7 / 8 ∨ 7 / 8 ≤ x ∧ x ≤ 1 :=
      fun x hx => (Set.mem_of_indicator_ne_zero hx : x ∈ A)
    refine ⟨A, measurableSet_Icc.union measurableSet_Icc,
      Set.union_subset (Set.Icc_subset_Icc_right (by norm_num))
        (Set.Icc_subset_Icc_left (by norm_num)),
      fun x hx => Or.imp (fun h => ⟨by linarith [h.2], by linarith [h.1]⟩)
        (fun h => ⟨by linarith [h.2], by linarith [h.1]⟩) (Or.symm hx),
      (measureReal_union (Set.disjoint_left.2 fun x h1 h2 => by linarith [h1.2, h2.1])
        measurableSet_Icc (by simp) (by simp)).trans (by norm_num),
      (Set.indicator_of_notMem (by norm_num [A] : (0 : ℝ) ∉ A) _ : densityOne A 0 = 0),
      integral_eq_zero_of_ae (.of_forall fun y => ?_)⟩
    change (∫ z, densityOne A z * densityOne A (y - z)) * densityOne A (0 - y) = 0
    rw [← integral_mul_const]
    refine integral_eq_zero_of_ae (.of_forall fun z => ?_)
    by_contra hz
    obtain ⟨hz, hy⟩ := mul_ne_zero_iff.1 hz
    obtain ⟨hz, hyz⟩ := mul_ne_zero_iff.1 hz
    rcases h _ hz with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases h _ hyz with ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases h _ hy with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith

end
