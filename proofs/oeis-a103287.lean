import OMAStatements.S_oeis_a103287



namespace Hanna
open OMA.S_oeis_a103287

private def descending (n : ℕ) := (row n).reverse

noncomputable def x (n j : ℕ) : ℝ := ((descending n).getD j 0 : ℕ) / (3 : ℝ)^n

private theorem row_len (n : ℕ) : (row n).length = n+1 := by
  induction n <;> simp [row, conv, *]

private theorem desc_sorted (n : ℕ) : (descending n).Pairwise (· ≥ ·) := by
  apply List.pairwise_reverse.mpr
  cases n with
  | zero => simp [row]
  | succ n => exact List.pairwise_insertionSort _ _

private def mix : List ℕ → List ℕ
  | [] => []
  | a :: l => (2*a+l.headD 0) :: mix l

private theorem mix_at (l : List ℕ) (j : ℕ) :
    (mix l).getD j 0 = 2*l.getD j 0 + l.getD (j+1) 0 := by
  induction l generalizing j with
  | nil => simp [mix]
  | cons a l ih => cases j <;> [exact congrArg (2*a+·) List.headD_eq_getD; exact ih _]

private theorem rev_conv_aux (l : List ℕ) (p : ℕ) :
    List.zipWith (·+·) (p :: l.map (2*·)) (l++[0]) = (p+l.headD 0) :: mix l := by
  induction l generalizing p <;> simp [mix, *]

private theorem rev_conv (l : List ℕ) :
    (conv l).reverse = l.reverse.headD 0 :: mix l.reverse := by
  unfold conv
  rw [List.reverse_zipWith (by simp)]
  simpa [← List.map_reverse] using rev_conv_aux l.reverse 0

private theorem anti_get {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) :
    Antitone (l.getD · 0) := by
  intro i j hij
  by_cases hj : j < l.length
  · have hi := hij.trans_lt hj
    simpa [hi, hj] using hl.rel_get_of_le (a := ⟨i, hi⟩) (b := ⟨j, hj⟩) hij
  · simp [List.getElem?_eq_none (not_lt.mp hj)]

private theorem mix_sorted {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) :
    (mix l).Pairwise (· ≥ ·) := by
  refine List.pairwise_iff_getElem.mpr fun i j hi hj hij => ?_
  rw [← List.getD_eq_getElem _ 0 hi, ← List.getD_eq_getElem _ 0 hj, mix_at, mix_at]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (anti_get hl hij.le)) (anti_get hl (Nat.succ_le_succ hij.le))

private theorem desc_step (n : ℕ) : descending (n+1) =
    (mix (descending n)).orderedInsert (· ≥ ·) ((descending n).headD 0) := by
  refine List.Perm.eq_of_pairwise (fun _ _ _ _ h h' => Nat.le_antisymm h' h)
    (desc_sorted _) ((mix_sorted (desc_sorted n)).orderedInsert _ _)
    (.trans ?_ (List.perm_orderedInsert _ _ _).symm)
  simp only [descending, ← rev_conv, row]
  exact (List.reverse_perm _).trans ((List.perm_insertionSort _ _).trans (List.reverse_perm _).symm)

private theorem mass (n : ℕ) : (descending n).sum = 3^n := by
  have mass_mix (l : List ℕ) : l.headD 0 + (mix l).sum = 3*l.sum := by
    induction l with
    | nil => rfl
    | cons a l ih => simp only [mix, List.headD_cons, List.sum_cons]; omega
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [desc_step, (List.perm_orderedInsert _ _ _).sum_eq, List.sum_cons, mass_mix, ih, pow_succ']

private theorem rank_mul {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) (j : ℕ) :
    (j+1)*l.getD j 0 ≤ l.sum := by
  induction l generalizing j with
  | nil => simp
  | cons a l ih =>
    cases j with
    | zero => simp
    | succ j =>
      have h := anti_get hl (Nat.zero_le (j+1))
      have h' := ih hl.of_cons j
      simp at h h' ⊢
      linarith

theorem x_head (n : ℕ) : x n 0 = (a n : ℝ) / (3:ℝ)^n := by
  simp [x, descending, a, List.getD_eq_getElem?_getD, row_len]

theorem x_nonneg (n j : ℕ) : 0 ≤ x n j := by unfold x; positivity

theorem x_rank (n j : ℕ) : x n j ≤ 1/((j:ℝ)+1) := by
  rw [x, div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
  exact_mod_cast mass n ▸ rank_mul (desc_sorted n) j

private theorem inserted_rank {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) (a j : ℕ) :
    (l.orderedInsert (· ≥ ·) a).getD j 0 ≤ max a (l.getD j 0) := by
  induction l generalizing j with
  | nil => cases j <;> simp
  | cons b l ih =>
    rw [List.orderedInsert_cons]
    split_ifs with h <;> cases j
    · exact le_max_left _ _
    · exact le_max_of_le_left ((anti_get hl (Nat.zero_le _)).trans h)
    · exact le_max_right _ _
    · exact ih hl.of_cons _

private theorem step_bound (n j : ℕ) :
    x (n+1) j ≤ max (x n 0 / 3) ((2*x n j + x n (j+1))/3) := by
  have h := inserted_rank (mix_sorted (desc_sorted n)) ((descending n).headD 0) j
  rw [← desc_step, mix_at, List.headD_eq_getD] at h
  refine (div_le_div_of_nonneg_right (Nat.cast_le.2 h) (by positivity : (0:ℝ) ≤ 3^(n+1))).trans_eq ?_
  push_cast [x]
  rw [← max_div_div_right (by positivity)]
  congr 1 <;> ring

theorem head_decreasing (n : ℕ) : x (n+1) 0 ≤ x n 0 := by
  have hx : x n 1 ≤ x n 0 := div_le_div_of_nonneg_right
    (Nat.cast_le.2 (anti_get (desc_sorted n) zero_le_one)) (by positivity)
  have := x_nonneg n 0
  apply (step_bound n 0).trans
  apply max_le <;> linarith

theorem excess_interval (t s : ℕ) : x (t+s) 0 ≤ x t 0/3 + 5/(5+(s:ℝ)) := by
  have B (r j : ℕ) : x (t+r) j ≤ x t 0/3 + 5/(5*(j:ℝ)+5+r) := by
    induction r generalizing j with
    | zero =>
      refine (x_rank t j).trans (le_add_of_nonneg_of_le (div_nonneg (x_nonneg _ _) zero_le_three) (le_of_eq ?_))
      rw [div_eq_div_iff (by positivity) (by positivity)]; push_cast; ring
    | succ r ih =>
      have ht : x (t+r) 0 ≤ x t 0 :=
        antitone_nat_of_succ_le (f := (x · 0)) head_decreasing (Nat.le_add_right _ _)
      have key (z : ℝ) (hz : 5 ≤ z) : (2*(5/z) + 5/(z+5))/3 ≤ 5/(z+1) := by
        have h5 : 0 < z+5 := by linarith
        have h1 : 0 < z+1 := by linarith
        have : 0 < z := by linarith
        field_simp
        nlinarith
      have hk := key (5*j+5+r) (by linarith [Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) r])
      rw [show (5*(j:ℝ)+5+r+1) = 5*j+5+(r+1 : ℕ) by push_cast; ring,
        show (5*(j:ℝ)+5+r+5) = 5*(j+1 : ℕ)+5+r by push_cast; ring] at hk
      have : (0:ℝ) ≤ 5/(5*j+5+(r+1 : ℕ)) := by positivity
      rcases le_max_iff.mp (step_bound (t+r) j) with h|h <;>
        rw [← add_assoc] <;> linarith [ih j, ih (j+1)]
  simpa using B s 0

theorem bound (n : ℕ) : (a n : ℝ)/3^n * (n+1) ≤ 30 := by
  rw [← x_head]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain rfl | hn := n.eq_zero_or_pos
    · have := x_rank 0 0
      norm_num at this ⊢
      linarith
    obtain ⟨t, s, rfl, h1, h2⟩ : ∃ t s, n = t+s ∧ t ≤ s ∧ s ≤ t+1 :=
      ⟨n/2, n-n/2, by omega, by omega, by omega⟩
    have := ih t (by omega)
    have c1 : (t:ℝ) ≤ s := by exact_mod_cast h1
    have c2 : (s:ℝ) ≤ t+1 := by exact_mod_cast h2
    have c : 5/(5+(s:ℝ)) * (t+s+1) ≤ 10 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
    have := mul_le_mul_of_nonneg_right (excess_interval t s) (show (0:ℝ) ≤ t+s+1 by positivity)
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left c2 (x_nonneg t 0)]
end Hanna

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a103287.main) :=
  by
  intro h
  have := (h.mul (.refl (u := fun n : ℕ => (n:ℝ)/3^n))).symm.tendsto_atTop ?_
  · obtain ⟨n, hn⟩ := (this.eventually_gt_atTop 30).exists
    have := Hanna.bound n
    have : (0:ℝ) ≤ OMA.S_oeis_a103287.a n / 3^n := by positivity
    rw [Pi.mul_apply, mul_div_assoc', ← div_mul_eq_mul_div] at hn
    linarith
  · refine (((Real.tendsto_logb_atTop (b := 3) (by norm_num)).comp tendsto_natCast_atTop_atTop).atTop_div_const
      (by norm_num : (0:ℝ) < 18)).congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with n hn
    simp
    field_simp
