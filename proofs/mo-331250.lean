import OMAStatements.S_mo_331250
section
open OMA.S_mo_331250

namespace Coin331250

open Finset

lemma below_max (a : ℝ) (h t : WithTop ℚ) :
    below a (max h t) ↔ below a h ∨ below a t := by
  have e : ∀ x, below a x ↔ (a : WithTop ℝ) < x.map (↑) := fun x => by cases x <;> simp [below]
  simp only [e, (Rat.cast_mono (K := ℝ)).withTop_map.map_max, lt_max_iff]

lemma below_fold (a : ℝ) (L : List (WithTop ℚ)) (b : WithTop ℚ) :
    below a (L.foldl max b) ↔ below a b ∨ ∃ c ∈ L, below a c := by
  induction L generalizing b <;> simp [*, below_max, or_assoc]

lemma combine_nonneg (h t : WithTop ℚ) (hh : 0 ≤ h) (ht : 0 ≤ t) :
    0 ≤ combine h t := by
  cases h <;> cases t
  · exact le_top
  · exact ht
  all_goals have := WithTop.coe_nonneg.mp hh
  · exact WithTop.coe_nonneg.mpr (by linarith)
  · have := WithTop.coe_nonneg.mp ht
    exact WithTop.coe_nonneg.mpr (le_min this (div_nonneg (mul_nonneg this (by linarith)) (by linarith)))

lemma threshold_nonneg (n j : ℕ) : 0 ≤ threshold n j := by
  induction n generalizing j with
  | zero => rw [threshold]; split <;> simp
  | succ n ih =>
    rw [threshold]
    dsimp only
    split_ifs
    exacts [le_top, le_rfl, List.foldlRecOn _ _ (combine_nonneg _ _ (ih _) (ih _))
      fun b hb _ _ => le_max_of_le_left hb]

lemma threshold_split {n j : ℕ} {a : ℝ} (hj : 2^n < j) (hk : j ≤ 2 * 2^n) :
    below a (threshold (n+1) j) ↔
      ∃ i : ℕ, j - 2^n ≤ i ∧ i ≤ 2^n ∧
        below a (combine (threshold n i) (threshold n (j-i))) := by
  simp only [threshold, if_neg hj.not_ge, if_neg hk.not_gt, below_fold, List.mem_map, List.mem_range,
    exists_exists_and_eq_and]
  constructor
  · rintro (hb | ⟨u, hu, hb⟩)
    · exact ⟨j - 2^n, le_rfl, by omega, by rwa [Nat.sub_sub_self (by omega : 2^n ≤ j)]⟩
    · exact ⟨_, by omega, by omega, hb⟩
  · rintro ⟨i, hi, hi', hb⟩
    exact .inr ⟨i - (j - 2^n), by omega, by rwa [Nat.add_sub_cancel' hi]⟩

lemma combine_real (a : ℝ) (h t : ℚ) :
    below a (combine h t) ↔ a < t ∧ a < t * (1 + h) / (1 + t) := by
  change a < ((min t (t * (1 + h) / (1 + t)) : ℚ) : ℝ) ↔ _
  simp

lemma combine_upper {a x : ℝ} (ha : 0 < a) (hx : 0 < x) (hx' : x < 1)
    (h t : WithTop ℚ) (hh : 0 ≤ h)
    (H : a ≤ x ∨ below (a-x) h) (T : below (a/(1-x)) t) :
    below a (combine h t) := by
  have H' : ∀ q : ℚ, h = q → a - x ≤ q := by
    rintro q rfl
    have : (0:ℝ) ≤ q := mod_cast WithTop.coe_nonneg.mp hh
    exact H.elim (fun _ => by linarith) le_of_lt
  cases t with
  | top =>
    cases h with
    | top => trivial
    | coe q =>
      show a < ((1+q : ℚ) : ℝ)
      push_cast
      linarith [H' q rfl]
  | coe t =>
    have hd : 0 < 1-x := by linarith
    have ht := (div_lt_iff₀ hd).mp T
    have ht0 : 0 < (t : ℝ) := (div_pos ha hd).trans T
    have : a < t := by nlinarith
    cases h with
    | top => exact this
    | coe q =>
      refine (combine_real ..).mpr ⟨this, (lt_div_iff₀ (by linarith)).mpr ?_⟩
      nlinarith [mul_le_mul_of_nonneg_right (H' q rfl) ht0.le]

lemma combine_lower {a : ℝ} (ha : 0 < a) (h t : WithTop ℚ)
    (hb : below a (combine h t)) :
    {x : ℝ | 0 < x ∧ x < 1 ∧ (a ≤ x ∨ below (a-x) h) ∧ below (a/(1-x)) t}.Infinite := by
  obtain ⟨u, hu, hu1, hT, hH⟩ : ∃ u : ℝ, 0 < u ∧ u ≤ 1 ∧ (∀ x < u, below (a/(1-x)) t) ∧
      ∀ q : ℚ, h = q → a - q < u := by
    cases t with
    | top =>
      refine ⟨1, one_pos, le_rfl, fun _ _ => trivial, ?_⟩
      rintro q rfl
      change a < ((1+q : ℚ) : ℝ) at hb
      push_cast at hb
      linarith
    | coe t =>
      have hat : a < t := by
        cases h
        exacts [hb, ((combine_real ..).mp hb).1]
      have ht := ha.trans hat
      have := div_pos ha ht
      have := (div_lt_one ht).mpr hat
      refine ⟨1 - a/t, by linarith, by linarith,
        fun x _ => (div_lt_comm₀ ht (by linarith)).mp (by linarith), ?_⟩
      rintro q rfl
      have := (lt_div_iff₀ (by linarith)).mp ((combine_real ..).mp hb).2
      have : a/t < 1-(a-q) := (div_lt_iff₀ ht).mpr (by nlinarith)
      linarith
  cases h with
  | top => exact (Set.Ioo_infinite hu).mono fun x hx => ⟨hx.1, hx.2.trans_le hu1, .inr trivial, hT x hx.2⟩
  | coe q =>
    refine (Set.Ioo_infinite (max_lt hu (hH q rfl))).mono fun x h => ?_
    have := max_lt_iff.mp h.1
    exact ⟨this.1, h.2.trans_le hu1, .inr (show a-x < q by linarith), hT x h.2⟩

noncomputable def leaves (s : ℝ → ℝ) : ℕ → ℝ → ℕ
  | 0, _ => 0
  | n+1, a =>
    (if a ≤ s a then 2^n else leaves s n (a-s a)) +
    (if 1 ≤ s a then 0 else leaves s n (a/(1-s a)))

lemma leaves_bound (s : ℝ → ℝ) (n : ℕ) (a : ℝ) : leaves s n a ≤ 2^n := by
  induction n generalizing a with
  | zero => simp [leaves]
  | succ n ih =>
    rw [leaves, pow_succ]
    have := ih (a-s a)
    have := ih (a/(1-s a))
    split_ifs <;> omega

lemma leaves_win (s : ℝ → ℝ) (n : ℕ) (a : ℝ) :
    winBy s n a = leaves s n a / 2^n := by
  induction n generalizing a with
  | zero => simp [winBy, leaves]
  | succ n ih =>
    simp only [winBy, leaves, ih, pow_succ]
    split_ifs <;> push_cast <;> field_simp <;> ring

lemma leaves_upper (s : ℝ → ℝ) (hs : Admissible s) (n : ℕ) (a : ℝ)
    (ha : 0 < a) (j : ℕ) (hj : j ≤ leaves s n a) : below a (threshold n j) := by
  induction n generalizing a j with
  | zero => simp_all [leaves, threshold, below]
  | succ n ih =>
    by_cases hj' : j ≤ 2^n
    · simp [threshold, hj', below]
    rw [leaves] at hj
    have hx : s a < 1 := by
      by_contra! h
      have := leaves_bound s n (a-s a)
      rw [if_pos h] at hj
      split_ifs at hj <;> omega
    rw [if_neg hx.not_ge] at hj
    have := leaves_bound s n (a/(1-s a))
    obtain ⟨H, hH, hHj, hHa⟩ : ∃ H ≤ 2^n, j ≤ H + leaves s n (a/(1-s a)) ∧
        (a ≤ s a ∨ below (a - s a) (threshold n H)) := by
      split_ifs at hj with h
      · exact ⟨_, le_rfl, hj, .inl h⟩
      · exact ⟨_, leaves_bound .., hj, .inr (ih _ (sub_pos.mpr (not_le.mp h)) _ le_rfl)⟩
    exact (threshold_split (not_le.mp hj') (by omega)).mpr ⟨H, by omega, hH,
      combine_upper ha (hs a ha) hx _ _ (threshold_nonneg _ _) hHa
        (ih _ (div_pos ha (sub_pos.mpr hx)) _ (by omega))⟩

lemma leaves_lower (n : ℕ) (a : ℝ) (ha : 0 < a) (j : ℕ)
    (hb : below a (threshold n j)) (F : Finset ℝ) (hF : a ∉ F) :
    ∃ (B : Finset ℝ) (p : ℝ → ℝ), Disjoint B F ∧ Admissible p ∧
      ∀ s : ℝ → ℝ, (∀ b ∈ B, s b = p b) → j ≤ leaves s n a := by
  induction n generalizing a j F with
  | zero =>
    obtain rfl : j = 0 := by
      by_contra h
      rw [threshold, if_neg h] at hb
      exact ha.not_gt (by simpa [below] using hb)
    exact ⟨∅, fun _ => 1, by simp, fun _ _ => one_pos, fun _ _ => Nat.zero_le _⟩
  | succ n ih =>
    by_cases hj : j ≤ 2^n
    · exact ⟨{a}, fun _ => max a 1, by simpa, fun _ _ => lt_max_of_lt_right one_pos,
        fun s hs => by simp [leaves, hs a, hj]⟩
    have hj' : j ≤ 2 * 2^n := by
      by_contra h
      simp only [threshold, if_neg hj, if_pos (not_le.mp h)] at hb
      exact ha.not_gt (by simpa [below] using hb)
    obtain ⟨i, -, hi', hc⟩ := (threshold_split (not_le.mp hj) hj').mp hb
    obtain ⟨x, ⟨hx, hx', hh, ht⟩, hxF⟩ := (combine_lower ha _ _ hc).exists_notMem_finset
      (F.image (a - ·) ∪ F.image (1 - a / ·))
    have hxf : a-x ∉ F := fun h => hxF (mem_union_left _ (mem_image.mpr ⟨_, h, sub_sub_cancel ..⟩))
    have htf : a/(1-x) ∉ F := fun h => hxF (mem_union_right _ (mem_image.mpr
      ⟨_, h, by simp [div_div_cancel₀ ha.ne']⟩))
    have hca : a < a/(1-x) := (lt_div_iff₀ (sub_pos.mpr hx')).mpr (by nlinarith [mul_pos ha hx])
    obtain ⟨H, p, hH, hp, hp'⟩ : ∃ (H : Finset ℝ) (p : ℝ → ℝ),
        Disjoint H (insert a (insert (a/(1-x)) F)) ∧ Admissible p ∧
        ∀ s : ℝ → ℝ, (∀ d ∈ H, s d = p d) → i ≤ if a ≤ x then 2^n else leaves s n (a-x) := by
      split_ifs with h
      · exact ⟨∅, fun _ => 1, by simp, fun _ _ => one_pos, fun _ _ => hi'⟩
      · exact ih _ (sub_pos.mpr (not_le.mp h)) i (hh.resolve_left h) _
          (by simp [hx.ne', ((sub_lt_self a hx).trans hca).ne, hxf])
    simp only [disjoint_insert_right] at hH
    obtain ⟨haH, hcH, hH⟩ := hH
    obtain ⟨T, q, hT, hq, hq'⟩ := ih _ (ha.trans hca) (j-i) ht (insert a (F ∪ H))
      (by simp [hca.ne', htf, hcH])
    simp only [disjoint_insert_right, disjoint_union_right] at hT
    obtain ⟨haT, hTF, hTH⟩ := hT
    refine ⟨insert a (H ∪ T), fun d => if d = a then x else if d ∈ H then p d else q d,
      disjoint_insert_left.mpr ⟨hF, disjoint_union_left.mpr ⟨hH, hTF⟩⟩, fun d hd => ?_, fun s hs => ?_⟩
    · dsimp only
      split_ifs
      exacts [hx, hp d hd, hq d hd]
    · have hra : s a = x := by simpa using hs a (mem_insert_self ..)
      have A := hp' s fun d hd => by
        simpa [ne_of_mem_of_not_mem hd haH, hd] using hs d (by simp [hd])
      have B := hq' s fun d hd => by
        simpa [ne_of_mem_of_not_mem hd haT, disjoint_left.mp hTH hd] using hs d (by simp [hd])
      rw [leaves, hra, if_neg (not_le.mpr hx')]
      omega

lemma row_upper (s : ℝ → ℝ) (hs : Admissible s) (n : ℕ) {a : ℝ} (ha : 0 < a) :
    winBy s n a ≤ tableValue n a := by
  classical
  rw [leaves_win, tableValue]
  gcongr
  refine (card_range _).symm.trans_le (card_le_card fun i hi => ?_)
  rw [mem_range] at hi
  exact mem_filter.mpr ⟨mem_range.mpr (hi.trans_le (leaves_bound ..)), leaves_upper s hs n a ha _ hi⟩

lemma row_realized (n : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ s : ℝ → ℝ, Admissible s ∧ tableValue n a ≤ winBy s n a := by
  classical
  let B := (range (2^n)).filter fun i => below a (threshold n (i+1))
  change ∃ s, Admissible s ∧ (B.card : ℝ) / 2^n ≤ _
  obtain hB | hB := B.eq_empty_or_nonempty
  · refine ⟨fun _ => 1, fun _ _ => one_pos, ?_⟩
    simp only [hB, card_empty, Nat.cast_zero, zero_div, leaves_win]
    positivity
  · obtain ⟨F, s, -, hs, hs'⟩ :=
      leaves_lower n a ha _ (mem_filter.mp (max'_mem _ hB)).2 ∅ (notMem_empty _)
    refine ⟨s, hs, ?_⟩
    rw [leaves_win]
    gcongr
    exact (card_le_card fun i hi => mem_range.mpr (Nat.lt_succ_of_le (le_max' _ i hi))).trans
      ((card_range _).trans_le (hs' s fun _ _ => rfl))

lemma win_le_one (s : ℝ → ℝ) (n : ℕ) (a : ℝ) : winBy s n a ≤ 1 := by
  rw [leaves_win]
  exact div_le_one_of_le₀ (mod_cast leaves_bound s n a) (by positivity)

end Coin331250

open Coin331250

theorem OMA.solution : type_of% @OMA.S_mo_331250.main := by
  intro a ha
  have htable : BddAbove (Set.range fun n => tableValue n a) :=
    ⟨1, Set.forall_mem_range.mpr fun n => by
      obtain ⟨s, -, hs⟩ := row_realized n ha
      exact hs.trans (win_le_one s n a)⟩
  have hgame : BddAbove {p | ∃ s, Admissible s ∧ p = policyValue s a} :=
    ⟨1, fun p ⟨s, _, e⟩ => e ▸ csSup_le (Set.range_nonempty _)
      (Set.forall_mem_range.mpr fun n => win_le_one s n a)⟩
  refine le_antisymm (csSup_le ⟨_, fun _ => 1, fun _ _ => one_pos, rfl⟩ ?_)
    (csSup_le (Set.range_nonempty _) (Set.forall_mem_range.mpr fun n => ?_))
  · rintro _ ⟨s, hs, rfl⟩
    exact csSup_le (Set.range_nonempty _) (Set.forall_mem_range.mpr fun n =>
      (row_upper s hs n ha).trans (le_csSup htable ⟨n, rfl⟩))
  · obtain ⟨s, hs, h⟩ := row_realized n ha
    exact h.trans ((le_csSup ⟨1, Set.forall_mem_range.mpr fun m => win_le_one s m a⟩ ⟨n, rfl⟩).trans
      (le_csSup hgame ⟨s, hs, rfl⟩))

end
