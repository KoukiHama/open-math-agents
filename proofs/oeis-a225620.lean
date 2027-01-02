import OMAStatements.S_oeis_a225620

-- Problem: A225620: Indices of partitions in the table of compositions of A228351.
-- Upstream: formal-conjectures statements/oeis-a225620.lean:0 (declaration OMA.S_oeis_a225620.main)
-- Credit: @timlantin (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.P225620
open OMA.S_oeis_a225620

/-! ## The code of a composition: `comp` and its inverse `enc` -/

lemma comp_step (z k : ℕ) : comp (2 ^ z * (2 * k + 1)) = (z + 1) :: comp k := by
  obtain ⟨n, hn⟩ : ∃ n, 2 ^ z * (2 * k + 1) = n + 1 :=
    Nat.exists_eq_succ_of_ne_zero (by positivity)
  have hv : padicValNat 2 (n + 1) = z := by
    rw [← hn, padicValNat.mul (by positivity) (by omega), padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd (by omega), add_zero]
  rw [hn, comp, hv, ← hn, pow_succ, Nat.mul_div_mul_left _ _ (by positivity)]
  congr 2
  omega

/-- The number whose composition is the given list. -/
def enc : List ℕ → ℕ
  | [] => 0
  | p :: l => 2 ^ (p - 1) * (2 * enc l + 1)

lemma comp_pos (k : ℕ) : ∀ x ∈ comp k, 0 < x := by
  induction k using comp.induct <;> simp_all [comp]

lemma enc_comp (n : ℕ) : enc (comp n) = n := by
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  obtain rfl | hn := eq_or_ne n 0
  · simp [comp, enc]
  obtain ⟨z, m, ⟨k, rfl⟩, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn
  rw [comp_step, enc, ih k (by nlinarith [Nat.one_le_two_pow (n := z)]), Nat.add_sub_cancel]

lemma comp_enc (l : List ℕ) (h : ∀ x ∈ l, 0 < x) : comp (enc l) = l := by
  induction l with
  | nil => simp [enc, comp]
  | cons p l ih =>
    rw [List.forall_mem_cons] at h
    rw [enc, comp_step, ih h.2, Nat.sub_add_cancel h.1]

lemma enc_bounds (l : List ℕ) (h : ∀ x ∈ l, 0 < x) :
    enc l < 2 ^ l.sum ∧ 2 ^ l.sum ≤ 2 * enc l + 1 := by
  induction l with
  | nil => simp [enc]
  | cons p l ih =>
    rw [List.forall_mem_cons] at h
    obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' h.1
    have := ih h.2
    rw [List.sum_cons, enc, Nat.add_sub_cancel, pow_add, pow_succ, mul_assoc]
    exact ⟨Nat.mul_lt_mul_of_pos_left (by omega) (by positivity),
      by linarith [Nat.mul_le_mul_left (2 ^ p) this.2]⟩

/-! ## (C1) -/

/-- The number of 0's in the binary expansion. -/
def zeros (n : ℕ) : ℕ := (Nat.digits 2 n).count 0

lemma b_zero : b 0 = 0 := by rw [b]; simp

lemma zeros_step (n k : ℕ) :
    zeros (n + 2 ^ ((Nat.digits 2 n).length + k)) = zeros n + k := by
  have h := Nat.digits_append_zeroes_append_digits (k := k) (m := 1) (n := n) one_lt_two one_pos
  rw [mul_one] at h
  rw [zeros, ← h]
  simp [zeros]

lemma b_step (n k : ℕ) :
    b (n + 2 ^ ((Nat.digits 2 n).length + k)) = 2 ^ (zeros n + k) * (2 * b n + 1) := by
  have hlt : n < 2 ^ ((Nat.digits 2 n).length + k) :=
    (Nat.lt_base_pow_length_digits one_lt_two).trans_le (Nat.pow_le_pow_right two_pos (by omega))
  have hlog : Nat.log 2 (n + 2 ^ ((Nat.digits 2 n).length + k)) = (Nat.digits 2 n).length + k :=
    Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by rw [pow_succ]; omega)
  rw [b, dif_neg (by omega), hlog]
  split_ifs with h
  · obtain rfl : n = 0 := by omega
    simp [b_zero, zeros]
  · rw [Nat.add_sub_cancel, ← zeros_step, zeros]

lemma b_decomp {n : ℕ} (hn : 0 < n) :
    ∃ n' k, n' < n ∧ n = n' + 2 ^ ((Nat.digits 2 n').length + k) := by
  have h := Nat.lt_pow_succ_log_self one_lt_two n
  rw [pow_succ] at h
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (Nat.pow_log_le_self 2 hn.ne')
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le
    ((Nat.digits_length_le_iff one_lt_two m).mpr (show m < 2 ^ Nat.log 2 n by omega))
  have := Nat.two_pow_pos (Nat.log 2 n)
  exact ⟨m, k, by omega, hk ▸ hm⟩

lemma b_pos {n : ℕ} (hn : 0 < n) : 0 < b n := by
  obtain ⟨n', k, -, rfl⟩ := b_decomp hn
  rw [b_step]
  positivity

lemma b_fwd (n : ℕ) :
    (comp (b n)).Pairwise (fun x y => y ≤ x) ∧ ∀ x ∈ comp (b n), x ≤ zeros n + 1 := by
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · simp [b_zero, comp]
  obtain ⟨n', k, hlt, rfl⟩ := b_decomp hn
  have h : ∀ x ∈ comp (b n'), x ≤ zeros n' + k + 1 :=
    fun x hx => ((ih n' hlt).2 x hx).trans (by omega)
  rw [b_step, comp_step, zeros_step, List.pairwise_cons, List.forall_mem_cons]
  exact ⟨⟨h, (ih n' hlt).1⟩, le_rfl, h⟩

lemma b_surj (l : List ℕ) (h : ∀ x ∈ l, 0 < x) (hp : l.Pairwise (fun x y => y ≤ x)) :
    ∃ n, b n = enc l ∧ zeros n + 1 = l.headD 1 := by
  induction l with
  | nil => exact ⟨0, b_zero, by simp [zeros]⟩
  | cons p l ih =>
    rw [List.forall_mem_cons] at h
    rw [List.pairwise_cons] at hp
    obtain ⟨n, hb, hz⟩ := ih h.2 hp.2
    have hle : l.headD 1 ≤ p := by
      cases l with
      | nil => exact h.1
      | cons q l => exact hp.1 q List.mem_cons_self
    refine ⟨n + 2 ^ ((Nat.digits 2 n).length + (p - l.headD 1)), ?_, ?_⟩
    · rw [b_step, hb, enc]
      congr 2
      omega
    · rw [zeros_step]
      show _ = p
      omega

lemma isPart_iff (x : ℕ) : IsPartitionIndex x ↔ ∃ i : ℕ, 0 < i ∧ b i = x := by
  constructor
  · rintro ⟨hx, hpw⟩
    obtain ⟨n, hb, -⟩ := b_surj _ (comp_pos x) hpw
    rw [enc_comp] at hb
    refine ⟨n, Nat.pos_of_ne_zero ?_, hb⟩
    rintro rfl
    rw [b_zero] at hb
    omega
  · rintro ⟨i, hi, rfl⟩
    exact ⟨b_pos hi, (b_fwd i).1⟩

lemma b_inj : Function.Injective b := by
  intro n
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  intro m h
  rcases Nat.eq_zero_or_pos n with rfl | hn <;> rcases Nat.eq_zero_or_pos m with rfl | hm
  · rfl
  · exact ((b_pos hm).ne (b_zero.symm.trans h)).elim
  · exact ((b_pos hn).ne' (h.trans b_zero)).elim
  obtain ⟨n', k, hlt, rfl⟩ := b_decomp hn
  obtain ⟨m', k', -, rfl⟩ := b_decomp hm
  have e := congrArg comp h
  rw [b_step, b_step, comp_step, comp_step, List.cons.injEq] at e
  obtain rfl := ih n' hlt (Function.LeftInverse.injective enc_comp e.2)
  rw [show k = k' by omega]

/-! ## (C2) -/

lemma enc_append (l : List ℕ) (q : ℕ) (hq : 0 < q) (hl : ∀ x ∈ l, 0 < x) :
    enc (l ++ [q]) = enc l + 2 ^ (l.sum + q - 1) := by
  induction l with
  | nil => simp [enc]
  | cons p l ih =>
    rw [List.forall_mem_cons] at hl
    rw [List.cons_append, enc, ih hl.2, enc, List.sum_cons,
      show p + l.sum + q - 1 = p - 1 + (l.sum + q - 1) + 1 by omega, pow_succ, pow_add]
    ring

lemma enc_rev (e : ℕ) (l : List ℕ) (h : ∀ x ∈ e :: l, 0 < x) :
    enc (e :: l).reverse = enc l.reverse + 2 ^ ((e :: l).sum - 1) := by
  rw [List.forall_mem_cons] at h
  rw [List.reverse_cons, enc_append _ _ h.1 (by simpa using h.2), List.sum_reverse, List.sum_cons,
    add_comm e]

/-- Colexicographic order reverses the order of the codes. -/
lemma lex_enc (d c : List ℕ) (h : d < c) (hd : ∀ x ∈ d, 0 < x) (hc : ∀ x ∈ c, 0 < x)
    (hs : d.sum = c.sum) : enc c.reverse < enc d.reverse := by
  induction h with
  | nil => simp at hc hs; omega
  | @rel e ds f cs hab =>
    rw [enc_rev _ _ hd, enc_rev _ _ hc, hs]
    refine Nat.add_lt_add_right ?_ _
    rw [List.forall_mem_cons] at hd hc
    rw [List.sum_cons, List.sum_cons] at hs
    have h1 := (enc_bounds cs.reverse (by simpa using hc.2)).1
    have h2 := (enc_bounds ds.reverse (by simpa using hd.2)).2
    rw [List.sum_reverse] at h1 h2
    have h3 := Nat.pow_le_pow_right two_pos (show cs.sum + 1 ≤ ds.sum by omega)
    rw [pow_succ] at h3
    omega
  | cons _ ih =>
    rw [enc_rev _ _ hd, enc_rev _ _ hc, hs]
    exact Nat.add_lt_add_right (ih (fun x hx => hd x (.tail _ hx)) (fun x hx => hc x (.tail _ hx))
      (Nat.add_left_cancel hs)) _

lemma comp_sum_of_mem {j y : ℕ} (h1 : 2 ^ (j - 1) ≤ y) (h2 : y < 2 ^ j) : (comp y).sum = j := by
  have h3 := enc_bounds _ (comp_pos y)
  rw [enc_comp] at h3
  have a1 := (Nat.pow_lt_pow_iff_right one_lt_two).mp (h1.trans_lt h3.1)
  have a2 : (comp y).sum < j + 1 :=
    (Nat.pow_lt_pow_iff_right one_lt_two).mp (by rw [pow_succ]; omega)
  omega

lemma two_pow_pred {j : ℕ} (hj : 1 ≤ j) : 2 ^ j = 2 * 2 ^ (j - 1) :=
  (mul_pow_sub_one (by omega) 2).symm

lemma blocks_range {j : ℕ} (hj : 1 ≤ j) (d : Composition j) :
    2 ^ (j - 1) ≤ enc d.blocks ∧ enc d.blocks < 2 ^ j := by
  have h := enc_bounds d.blocks fun _ => d.blocks_pos
  rw [d.blocks_sum] at h
  have := two_pow_pred hj
  omega

/-- The i-th composition of j in colexicographic order is the composition number 2^j - i. -/
lemma colexIndex_eq {j : ℕ} (hj : 1 ≤ j) (c : Composition j) :
    colexIndex c = 2 ^ j - enc c.blocks := by
  have key (d c : Composition j) (h : d.blocks.reverse < c.blocks.reverse) :
      enc c.blocks < enc d.blocks := by
    simpa using lex_enc _ _ h (fun _ h => d.blocks_pos (List.mem_reverse.mp h))
      (fun _ h => c.blocks_pos (List.mem_reverse.mp h)) (by simp)
  have hmono (d : Composition j) :
      d.blocks.reverse < c.blocks.reverse ↔ enc c.blocks < enc d.blocks := by
    refine ⟨key d c, fun h => ?_⟩
    rcases lt_trichotomy d.blocks.reverse c.blocks.reverse with h1 | h1 | h1
    · exact h1
    · rw [List.reverse_injective h1] at h
      omega
    · have := key c d h1
      omega
  unfold colexIndex
  rw [Finset.card_bij (t := Finset.Ioo (enc c.blocks) (2 ^ j))
    (fun (d : Composition j) _ => enc d.blocks), Nat.card_Ioo]
  · have := (blocks_range hj c).2
    omega
  · exact fun d hd => Finset.mem_Ioo.mpr
      ⟨(hmono d).mp (Finset.mem_filter.mp hd).2, (blocks_range hj d).2⟩
  · exact fun d _ e _ h => Composition.ext (by
      rw [← comp_enc d.blocks fun _ => d.blocks_pos, h, comp_enc _ fun _ => e.blocks_pos])
  · intro y hy
    rw [Finset.mem_Ioo] at hy
    have hs := comp_sum_of_mem (j := j) (y := y) (by have := (blocks_range hj c).1; omega) hy.2
    exact ⟨⟨comp y, fun h => comp_pos y _ h, hs⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (hmono _).mpr (hy.1.trans_eq (enc_comp y).symm)⟩, enc_comp y⟩

lemma stab {j m i : ℕ} (hj : 1 ≤ j) (hi1 : 1 ≤ i) (hi : i ≤ 2 ^ (j - 1)) (h : j ≤ m) :
    IsPartitionIndex (2 ^ m - i) ↔ IsPartitionIndex (2 ^ j - i) := by
  induction m, h using Nat.le_induction with
  | base => rfl
  | succ m h ih =>
    rw [← ih]
    have h2 := two_pow_pred (hj.trans h)
    have h3 : 2 ^ (j - 1) ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right two_pos (by omega)
    have h4 := pow_succ' 2 m
    have hc : comp (2 ^ (m + 1) - i) = comp (2 ^ m - i) ++ [1] := by
      have e : 2 ^ (m + 1) - i = enc (comp (2 ^ m - i) ++ [1]) := by
        rw [enc_append _ _ one_pos (comp_pos _), enc_comp,
          comp_sum_of_mem (j := m) (by omega) (by omega), Nat.add_sub_cancel]
        omega
      rw [e, comp_enc]
      exact List.forall_mem_append.mpr ⟨comp_pos _, by simp⟩
    unfold IsPartitionIndex
    rw [hc, List.pairwise_append]
    exact ⟨fun h => ⟨by omega, h.2.1⟩, fun h => ⟨by omega, h.2, List.pairwise_singleton _ _,
      fun x hx y hy => List.mem_singleton.mp hy ▸ comp_pos _ x hx⟩⟩

lemma T_iff {m i : ℕ} (hm : 1 ≤ m) (hi1 : 1 ≤ i) (hi : i ≤ 2 ^ (m - 1)) :
    IsColexPartitionIndex i ↔ IsPartitionIndex (2 ^ m - i) := by
  refine ⟨fun ⟨j, hj, _, hij, c, hc, hpw⟩ => ?_, fun h => ⟨m, hm, hi1, hi, ?_⟩⟩
  · have h : IsPartitionIndex (2 ^ j - i) := by
      have h2 := two_pow_pred hj
      have hb := blocks_range hj c
      rw [colexIndex_eq hj] at hc
      rw [show 2 ^ j - i = enc c.blocks by omega]
      exact ⟨by omega, by rwa [comp_enc _ fun _ => c.blocks_pos]⟩
    rcases le_total j m with hjm | hjm
    · exact (stab hj hi1 hij hjm).mpr h
    · exact (stab hm hi1 hi hjm).mp h
  · have h2 := two_pow_pred hm
    refine ⟨⟨comp (2 ^ m - i), fun h => comp_pos _ _ h,
      comp_sum_of_mem (by omega) (by omega)⟩, ?_, h.2⟩
    simp only [colexIndex_eq hm, enc_comp]
    omega

open Classical in
lemma refl_count {m : ℕ} (hm : 1 ≤ m) (u : ℕ) (hu : u ≤ 2 ^ (m - 1)) :
    Nat.count IsPartitionIndex (2 ^ m) =
      Nat.count IsPartitionIndex (2 ^ m - u) + Nat.count IsColexPartitionIndex (u + 1) := by
  have h2 := two_pow_pred hm
  induction u with
  | zero => simp [Nat.count_succ, show ¬ IsColexPartitionIndex 0 from fun ⟨_, _, h, _⟩ => by omega]
  | succ u ih =>
    rw [ih (by omega), show 2 ^ m - u = 2 ^ m - (u + 1) + 1 by omega, Nat.count_succ,
      Nat.count_succ _ (u + 1)]
    simp only [T_iff hm (Nat.le_add_left 1 u) hu]
    omega

open Classical in
lemma row_count {m : ℕ} (hm : 1 ≤ m) :
    Nat.count IsPartitionIndex (2 ^ m) =
      Nat.count IsPartitionIndex (2 ^ (m - 1)) + Fintype.card (Nat.Partition m) := by
  have h2 := two_pow_pred hm
  rw [show 2 ^ m = 2 ^ (m - 1) + 2 ^ (m - 1) by omega, Nat.count_add]
  congr 1
  rw [Nat.count_eq_card_filter_range, ← Finset.card_univ]
  refine Finset.card_bij (fun k hk => ⟨comp (2 ^ (m - 1) + k), fun h => comp_pos _ _ h,
      comp_sum_of_mem (by omega) (by simp at hk; omega)⟩)
    (fun _ _ => Finset.mem_univ _) (fun k1 hk1 k2 hk2 h => ?_) fun π _ => ?_
  · exact Nat.add_left_cancel (Function.LeftInverse.injective enc_comp
      ((Multiset.coe_eq_coe.mp (congrArg Nat.Partition.parts h)).eq_of_pairwise
        (fun _ _ _ _ h1 h2 => le_antisymm h2 h1) (Finset.mem_filter.mp hk1).2.2
        (Finset.mem_filter.mp hk2).2.2))
  · have hl := π.parts.sort_eq (· ≥ ·)
    have hpw := π.parts.pairwise_sort (· ≥ ·)
    generalize π.parts.sort (· ≥ ·) = l at hl hpw
    have hpos : ∀ x ∈ l, 0 < x := fun x hx => π.parts_pos (hl ▸ hx)
    have hb := enc_bounds l hpos
    rw [← Multiset.sum_coe, hl, π.parts_sum] at hb
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 2 ^ (m - 1) ≤ enc l by omega)
    have e : comp (2 ^ (m - 1) + k) = l := hk ▸ comp_enc l hpos
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by positivity, e ▸ hpw⟩,
      Nat.Partition.ext (e ▸ hl)⟩

open Classical in
lemma total_count (m : ℕ) : Nat.count IsPartitionIndex (2 ^ m) + 1 = A000070 m := by
  induction m with
  | zero => simp [A000070, Nat.count_one, IsPartitionIndex]
  | succ m ih =>
    rw [row_count (Nat.le_add_left 1 m), Nat.add_sub_cancel]
    unfold A000070 at *
    rw [Finset.sum_range_succ _ (m + 1)]
    omega

lemma T_inf : (Set.ofPred IsColexPartitionIndex).Infinite :=
  Set.infinite_of_injective_forall_mem (Nat.pow_right_injective le_rfl) fun j => by
    refine (T_iff (m := j + 1) (i := 2 ^ j) (by omega) Nat.one_le_two_pow (by simp)).mpr ?_
    rw [show 2 ^ (j + 1) - 2 ^ j = 2 ^ j * (2 * 0 + 1) by rw [pow_succ]; omega]
    exact ⟨by positivity, by rw [comp_step, comp]; simp⟩

end OMA.P225620

open OMA.S_oeis_a225620 OMA.P225620 in
theorem OMA.solution : type_of% @OMA.S_oeis_a225620.main :=
  ⟨⟨b_inj.injOn, fun n _ => by rw [a, funext fun x => propext (isPart_iff x)]⟩,
    fun m k hm hk hkp => by
    classical
    have h2 := two_pow_pred hm
    have hT : Nat.count IsColexPartitionIndex (2 ^ (m - 1) + 1) = Fintype.card (Nat.Partition m) := by
      have h3 := refl_count hm _ le_rfl
      rw [row_count hm, show 2 ^ m - 2 ^ (m - 1) = 2 ^ (m - 1) by omega] at h3
      omega
    have hTt : IsColexPartitionIndex (A228354 k) := Nat.nth_mem_of_infinite T_inf _
    have ht1 : A228354 k < 2 ^ (m - 1) + 1 := Nat.nth_lt_of_lt_count (by omega)
    have ⟨_, _, ht0, _⟩ := hTt
    have hc : Nat.count IsColexPartitionIndex (A228354 k + 1) = k := by
      rw [A228354, Nat.count_nth_succ_of_infinite T_inf]
      omega
    have hr := refl_count hm (A228354 k) (by omega)
    have hn := Nat.nth_count ((T_iff hm ht0 (by omega)).mp hTt)
    have htot := total_count m
    rw [a, show A000070 m - k - 1 = Nat.count IsPartitionIndex (2 ^ m - A228354 k) by omega, hn]
    simp [Nat.cast_sub (show A228354 k ≤ 2 ^ m by omega)]⟩
