import OMAStatements.S_mo_70586_c2

namespace OMA.S_mo_70586_c2

open Finset Classical
noncomputable section

def valid (x : Shape) : Prop := ∀ i, x (i + 1) ≤ x i

def good (n : ℕ) (x : Shape) : Prop :=
  valid x ∧ (∀ j ≥ n, x j = 0) ∧ ∑ i ∈ range n, x i = n

lemma addable_sub {x : Shape} (hx : valid x) : ∀ i, addable (x - box i) i
  | 0 => trivial
  | i+1 => by simpa [addable, box, Int.sub_one_lt_iff] using hx i

lemma desc {x : Shape} (hx : valid x) (i : ℕ) : (x + box i) (i+1) < (x + box i) i := by
  simpa [box, Int.lt_add_one_iff] using hx i

lemma shape_ok {n : ℕ} {x : Shape} (hx : x ∈ parts n) : good n x := by
  induction n generalizing x with
  | zero =>
    simp_all [parts, good, valid]
  | succ n ih =>
    simp [parts] at hx
    obtain ⟨z, hz, i, ⟨hi, ha⟩, rfl⟩ := hx
    obtain ⟨hv, hs, hw⟩ := ih hz
    refine ⟨fun j => ?_, fun j hj => ?_, ?_⟩
    · have := hv j
      cases i <;> simp [box, addable] at ha ⊢ <;> split_ifs <;> subst_vars <;> omega
    · simp [hs j (by omega), box, show j ≠ i by omega]
    · simp [box, sum_add_distrib, hi, sum_range_succ z, hs n le_rfl, hw]

lemma spec_sub {n i : ℕ} {x : Shape} (h : good (n+1) x) (hd : x (i+1) < x i) :
    i < n+1 ∧ good n (x - box i) := by
  obtain ⟨hv, hs, hw⟩ := h
  have hi : i < n+1 := by
    by_contra
    simp [hs i (by omega), hs (i+1) (by omega)] at hd
  let y := x - box i
  have hy : valid y := fun j => by
    have := hv j
    simp [y, box]
    split_ifs <;> subst_vars <;> omega
  have ht (j) (hj : n+1 ≤ j) : y j = 0 := by
    simp [y, box, hs j hj, show j ≠ i by omega]
  have hw' : ∑ j ∈ range (n+1), y j = n := by
    simp [y, box, sum_sub_distrib, Nat.le_of_lt_succ hi, hw]
  have hn : y n = 0 := by
    have := hy n
    rw [ht _ le_rfl] at this
    by_contra
    have := card_nsmul_le_sum (range (n+1)) y 1 fun j hj =>
      le_trans (by omega) (antitone_nat_of_succ_le hy (mem_range_succ_iff.1 hj))
    simp [hw'] at this
  rw [sum_range_succ, hn, add_zero] at hw'
  exact ⟨hi, hy, fun j hj => hj.eq_or_lt.elim (· ▸ hn) (ht j), hw'⟩

lemma parts_spec (n : ℕ) (x : Shape) : x ∈ parts n ↔ good n x := by
  refine ⟨shape_ok, ?_⟩
  induction n generalizing x with
  | zero => exact fun h => mem_singleton.2 (funext fun i => h.2.1 i i.zero_le)
  | succ n ih =>
    intro h
    obtain ⟨i, hd⟩ : ∃ i, x (i+1) < x i := by
      by_contra! c
      have : ∑ j ∈ range (n+1), x j ≤ 0 := sum_nonpos fun j hj =>
        (monotone_nat_of_le_succ c (mem_range.1 hj).le).trans_eq (h.2.1 _ le_rfl)
      have := h.2.2
      omega
    obtain ⟨hi, hy⟩ := spec_sub h hd
    exact mem_biUnion.2 ⟨_, ih _ hy, mem_image.2
      ⟨i, mem_filter.2 ⟨mem_range.2 hi, addable_sub h.1 i⟩, sub_add_cancel _ _⟩⟩

lemma not_addable {n i : ℕ} {x : Shape} (hx : x ∈ parts n) (hi : n < i) : ¬addable x i := by
  have hs := (shape_ok hx).2.1
  obtain _ | i := i
  · omega
  simp [addable, hs i (by omega), hs (i+1) (by omega)]

def down (k : ℕ) (f : Shape → ℝ) (x : Shape) : ℝ :=
  ∑ j ∈ range k, if x (j + 1) < x j then f (x - box j) else 0

def walk (n : ℕ) (f : Shape → ℝ) : ℝ :=
  ∑ x ∈ parts n, dim n x * f x

lemma walk_up {n k : ℕ} (hk : n < k) (f : Shape → ℝ) :
    walk (n+1) f = walk n (up k f) := by
  simp only [walk, dim, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [← show up (n+1) f x = up k f x from
    sum_subset (range_mono hk) fun i _ h => if_neg (not_addable hx (by simpa using h))]
  simp only [up, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  split_ifs with ha
  · simp [delta, show x + box i ∈ parts (n+1) from
      mem_biUnion.2 ⟨x, hx, mem_image_of_mem _ (mem_filter.2 ⟨hi, ha⟩)⟩]
  · simp

lemma dim_down (n : ℕ) {y : Shape} (hy : y ∈ parts (n+1)) :
    dim (n+1) y = down (n+1) (dim n) y := by
  simp only [dim, up, down, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rw [sum_eq_single_of_mem _ ((parts_spec n _).2 (spec_sub (shape_ok hy) h).2)]
    · simp [delta, addable_sub (shape_ok hy).1]
    exact fun x _ hne => by simp [delta, mt eq_sub_of_add_eq hne]
  · exact sum_eq_zero fun x hx => by
      simp [delta, show x + box i ≠ y from fun e => h (e ▸ desc (shape_ok hx).1 i)]

lemma commute {n k : ℕ} (hk : n < k) {x : Shape} (hx : x ∈ parts n) (f : Shape → ℝ) :
    up k (down k f) x - down k (up k f) x = f x := by
  let g (i : ℕ) := if addable x i then f x else 0
  have hv := (shape_ok hx).1
  trans ∑ i ∈ range k, (g i - g (i+1))
  · simp only [up, down, ite_sum_zero]
    conv_lhs => rhs; rw [sum_comm]
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [← sum_sub_distrib, sum_eq_single_of_mem i hi]
    · rw [if_pos (addable_sub hv i), if_pos (desc hv i), add_sub_cancel_right, sub_add_cancel]
      by_cases h : x (i+1) < x i <;> simp [g, addable, h]
    · intro j _ hj
      rw [sub_eq_zero, add_sub_right_comm]
      cases i <;> simp [addable, box, hj, hj.symm] <;> split_ifs <;> subst_vars <;> first | rfl | omega
  · rw [sum_range_sub']
    simp [g, not_addable hx hk]
    exact absurd trivial

lemma walk_down {n k : ℕ} (hk : n < k) (f : Shape → ℝ) :
    walk (n+1) (down k f) = (n+1 : ℝ) * walk n f := by
  have step (m : ℕ) (hm : m < k) (g : Shape → ℝ) :
      walk (m+1) (down k g) = walk m (down k (up k g)) + walk m g := by
    rw [walk_up hm]
    simp only [walk, ← sum_add_distrib]
    exact sum_congr rfl fun x hx => by linear_combination dim m x * commute hm hx g
  induction n generalizing f with
  | zero =>
    rw [step 0 hk]
    simp [walk, parts, down]
  | succ m ih =>
    have hm : m < k := by omega
    rw [step _ hk, ih hm, ← walk_up hm]
    push_cast
    ring

lemma mass_step (n : ℕ) : mass (n+1) = (n+1 : ℝ) * mass n := by
  rw [show mass (n+1) = walk (n+1) (down (n+1) (dim n)) from
    sum_congr rfl fun y hy => by rw [sq, ← dim_down n hy], walk_down n.lt_succ_self]
  simp [mass, walk, sq]

lemma mass_factorial (n : ℕ) : mass n = n.factorial := by
  induction n with
  | zero => simp [mass, parts, dim, delta]
  | succ n ih => simp [mass_step, ih, Nat.factorial_succ]

end
end OMA.S_mo_70586_c2

open OMA.S_mo_70586_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_70586_c2.main := by
  refine ⟨parts_spec, mass_step, ?_, mass_factorial, ?_⟩
  simp_rw [mass_factorial]
  all_goals exact Stirling.tendsto_stirlingSeq_sqrt_pi
