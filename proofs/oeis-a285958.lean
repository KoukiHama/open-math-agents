import OMAStatements.S_oeis_a285958
import Mathlib

namespace OMA.P285958

open OMA.S_oeis_a285958 Filter

/-! The transform deletes exactly the letters 1 that follow a 0, so `a n` is `n` plus the number of
occurrences of 01 among the first `n` letters of the Thue-Morse word (`a (m + 1) = m + dd m + 1`). -/

theorem tm_le (i : ℕ) : tm i ≤ 1 := by
  unfold tm; omega

theorem tm_even (j : ℕ) : tm (2 * j) = tm j := by
  rcases j.eq_zero_or_pos with rfl | h
  · rfl
  · simp [tm, Nat.digits_def' one_lt_two (mul_pos two_pos h)]

theorem tm_odd (j : ℕ) : tm (2 * j + 1) = 1 - tm j := by
  simp [tm, Nat.add_mod, Nat.add_div]
  omega

abbrev P (j : ℕ) : Prop := tm j = 0 ∧ tm (j + 1) = 1

abbrev K (j : ℕ) : Prop := ¬(tm (j - 1) = 0 ∧ tm j = 1)

abbrev dd := Nat.count P

theorem dd_odd (m : ℕ) : dd (2 * m + 1) = dd (2 * m) + if tm m = 0 then 1 else 0 := by
  have := tm_le m
  simp only [dd, P, Nat.count_succ, tm_even, tm_odd]
  split_ifs <;> omega

theorem dd_rec (m : ℕ) : dd (2 * m) + dd m = m + tm m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have e : tm (2 * m + 1 + 1) = tm (m + 1) := tm_even (m + 1)
    have := tm_le m
    have := tm_le (m + 1)
    simp only [dd, P, Nat.mul_succ, Nat.count_succ, e, tm_even, tm_odd] at ih ⊢
    split_ifs <;> omega

theorem dd_bd (m : ℕ) : m ≤ 3 * dd m + 3 * Nat.log 2 m + 3 ∧ 3 * dd m ≤ m + 3 * Nat.log 2 m + 3 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases lt_or_ge m 2 with h | h
    · have : dd m ≤ m := Nat.count_le _
      omega
    · rw [Nat.log_of_one_lt_of_le one_lt_two h]
      have := ih (m / 2) (by omega)
      have := dd_rec (m / 2)
      have := tm_le (m / 2)
      rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
      · rw [show 2 * k / 2 = k by omega] at *
        omega
      · rw [show (2 * k + 1) / 2 = k by omega] at *
        have := dd_odd k
        split_ifs at this <;> omega

theorem cnt (m : ℕ) : Nat.count K (m + 1) + dd m = m + 1 := by
  induction m with
  | zero => simp [Nat.count_succ, tm]
  | succ m ih =>
    simp only [dd, K, P, Nat.count_succ _ (m + 1), Nat.count_succ P, Nat.add_sub_cancel] at ih ⊢
    split_ifs <;> omega

theorem zz (k : ℕ) : tm (2 * k + tm k) = 0 ∧ Nat.count K (2 * k + tm k) = k + dd k := by
  have ht : tm (2 * k + tm k) = 0 ∧ dd (2 * k + tm k) = dd (2 * k) := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (tm_le k) with h | h <;> simp [h, tm_even, tm_odd, dd_odd]
  have := cnt (2 * k + tm k)
  rw [Nat.count_succ, if_pos (by simp [K, ht.1])] at this
  have := dd_rec k
  exact ⟨ht.1, by omega⟩

theorem rep_tm : ∀ ℓ s, K s → rep01 ((List.range' s ℓ).map tm) = ((List.range' s ℓ).filter (K ·)).map tm
  | 0, _, _ => rfl
  | 1, s, h => by rw [List.range'_one, List.filter_cons_of_pos (p := (K ·)) (decide_eq_true h)]; simp [rep01]
  | ℓ + 2, s, h => by
    by_cases h' : tm s = 0 ∧ tm (s + 1) = 1
    · simp [List.range'_succ, h', rep01, rep_tm ℓ (s + 2) (by simp [K, h'])]
    · rw [List.range'_succ, List.map_cons, rep01.eq_2, rep_tm (ℓ + 1) (s + 1) h', List.filter_cons_of_pos (p := (K ·)) (decide_eq_true h), List.map_cons]
      exact fun _ a b => h' ⟨a, by simp [List.range'_succ] at b; exact b.1⟩

theorem get_count {L j : ℕ} (hj : j < L) (h : K j) : ((List.range L).filter (K ·))[Nat.count K j]? = some j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hj
  rw [Nat.add_assoc, List.range_add, List.filter_append, List.getElem?_append_right, List.range_succ_eq_map,
    List.map_cons, Nat.add_zero, List.filter_cons_of_pos (p := (K ·)) (decide_eq_true h)] <;>
    simp [Nat.count, List.countP_eq_length_filter]

theorem A_at (i j : ℕ) (hj : j < 2 * i + 4) (h : K j) (e : Nat.count K j + 1 = i) : A285957 i = tm j := by
  subst e
  unfold A285957 tmWord
  rw [List.range_eq_range', rep_tm _ 0 (by simp [K, tm]), ← List.range_eq_range', Nat.add_sub_cancel, List.getD_eq_getElem?_getD, List.getElem?_map, get_count hj h]
  rfl

theorem final_aux : Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (nhds (4 / 3)) := by
  have hf : StrictMono fun k => k + dd k + 1 := fun x y h => by
    have : dd x ≤ dd y := Nat.count_monotone P h.le
    simp only; omega
  have h1 : ∀ k, A285957 (k + dd k + 1) = 0 := fun k => by
    have := tm_le k
    rw [A_at _ (2 * k + tm k) (by omega) (by simp [K, (zz k).1]) (by rw [(zz k).2])]
    exact (zz k).1
  have hinf : (Set.ofPred K).Infinite := Set.infinite_of_injective_forall_mem (f := fun k => 2 * k + tm k)
    (fun x y h => by have := tm_le x; have := tm_le y; simp only at h; omega) fun k => show K _ by simp [K, (zz k).1]
  have ha : ∀ m, a (m + 1) = m + dd m + 1 := fun m => by
    have := Nat.nth_comp_of_strictMono (p := fun i => 1 ≤ i ∧ A285957 i = 0) (n := m) hf (fun i ⟨hi, h⟩ => ?_)
      fun hfin => absurd hfin (Set.infinite_of_injective_forall_mem hf.injective fun k => ⟨Nat.le_add_left _ _, h1 k⟩)
    · simp [h1] at this
      exact this.symm
    have c := Nat.count_nth_of_infinite hinf (i - 1)
    have hK := Nat.nth_mem_of_infinite hinf (i - 1)
    generalize Nat.nth K (i - 1) = j at c hK
    have hb : j < 2 * i + 4 := by
      apply Nat.lt_of_count_lt_count (p := K)
      have := (zz i).2
      have := Nat.count_monotone K (show 2 * i + tm i ≤ 2 * i + 4 by have := tm_le i; omega)
      omega
    rw [A_at i j hb hK (by omega)] at h
    have e : 2 * (j / 2) + tm (j / 2) = j := by
      have := tm_le (j / 2)
      rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩ <;> simp [tm_even, tm_odd, Nat.add_div] at h this ⊢ <;> omega
    have := (zz (j / 2)).2
    rw [e] at this
    exact ⟨j / 2, by simp only; omega⟩
  have h : Tendsto (fun n : ℕ => (Real.logb 2 n + 2) / n) atTop (nhds 0) := by
    simpa [add_div, Function.comp_def] using (Real.isLittleO_logb_id_atTop.tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop).add (tendsto_const_div_atTop_nhds_zero_nat 2)
  refine (tendsto_add_atTop_iff_nat 1).1 (tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_) (h.comp (tendsto_add_atTop_nat 1))))
  have hl : (Nat.log 2 m : ℝ) ≤ Real.logb 2 (m + 1 : ℕ) :=
    (Nat.cast_le.2 (Nat.log_mono_right m.le_succ)).trans (Real.natLog_le_logb _ _)
  have h2 : (m : ℝ) ≤ 3 * dd m + 3 * Nat.log 2 m + 3 := mod_cast (dd_bd m).1
  have h3 : 3 * (dd m : ℝ) ≤ m + 3 * Nat.log 2 m + 3 := mod_cast (dd_bd m).2
  have e : (a (m + 1) : ℝ) / (m + 1 : ℕ) - 4 / 3 = (dd m - (m + 1) / 3) / (m + 1 : ℕ) := by
    rw [ha]; push_cast; field_simp; ring
  rw [Function.comp, e, norm_div, Real.norm_natCast, Real.norm_eq_abs]
  gcongr
  rw [abs_le]
  constructor <;> linarith

end OMA.P285958

theorem OMA.solution : type_of% @OMA.S_oeis_a285958.main := OMA.P285958.final_aux
