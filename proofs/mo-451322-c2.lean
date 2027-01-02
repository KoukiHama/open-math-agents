import OMAStatements.S_mo_451322_c2

open Finset MeasureTheory
open OMA.S_mo_451322_c2

theorem OMA.solution : type_of% @OMA.S_mo_451322_c2.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h a n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hm
      rw [Nat.cast_succ, ← add_assoc] at hm ⊢
      have ha : a ≤ a + (n : ℝ) := by simpa using (Nat.cast_nonneg (R := ℝ) n)
      have hb : a + (n : ℝ) ≤ a + (n : ℝ) + 1 := by linarith
      have hleft := hm.mono (Set.Icc_subset_Icc_right hb)
      have hright := hm.mono (Set.Icc_subset_Icc_left ha)
      have hi := ih hleft
      have hl : IntervalIntegrable h volume a (a + n) := by
        exact (show AntitoneOn h (Set.uIcc a (a + n)) by rwa [Set.uIcc_of_le ha]).intervalIntegrable
      have hr : IntervalIntegrable h volume (a + n) (a + n + 1) := by
        exact (show AntitoneOn h (Set.uIcc (a + n) (a + n + 1)) by rwa [Set.uIcc_of_le hb]).intervalIntegrable
      have hu : (∫ x in (a + n)..(a + n + 1), h x) ≤ h (a + n) := by
        calc
          _ ≤ ∫ _ in (a + n)..(a + n + 1), h (a + n) :=
            intervalIntegral.integral_mono_on hb hr (by simp) (fun x hx =>
              hright ⟨le_rfl, hb⟩ hx hx.1)
          _ = _ := by simp
      have hd : h (a + n + 1) ≤ (∫ x in (a + n)..(a + n + 1), h x) := by
        calc
          _ = ∫ _ in (a + n)..(a + n + 1), h (a + n + 1) := by simp
          _ ≤ _ := intervalIntegral.integral_mono_on hb (by simp) hr (fun x hx =>
            hright hx ⟨hb, le_rfl⟩ hx.2)
      rw [sum_range_succ, ← intervalIntegral.integral_add_adjacent_intervals hl hr]
      constructor <;> linarith [hi.1, hi.2]
  · exact intervalIntegral.intervalIntegrable_log'
  · simpa using integral_log (a := (0 : ℝ)) (b := 1)
  · rw [intervalIntegrable_inv_iff, Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    norm_num
  · intro hi
    have hp : IntegrableOn (fun x : ℝ => x ^ (-2 : ℝ)) (Set.Ioo 0 1) := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hi
      refine hi.congr_fun (fun x hx => ?_) measurableSet_Ioo
      rw [Real.rpow_neg hx.1.le]
      norm_num
    have hn := (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mp hp
    norm_num at hn
