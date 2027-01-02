-- Credit: @CainMinami

import OMAReductions.R_oeis_a000009_R3_H4_R1_H2_R1

namespace A000009R3H4R1H2R1H1

open OMA.S_oeis_a000009
open OMA.R_oeis_a000009_R3

/-! ## Bounded partitions and binary-squaring unrolling -/

def boundedP (K n : ℕ) : ℕ :=
  (Finset.univ.filter (fun p : n.Partition => ∀ i ∈ p.parts, i ≤ K)).card

theorem pc_le_card (n : ℕ) (p : n.Partition) (i : ℕ) (hi : i ∈ p.parts) : i ≤ n := by
  have := Multiset.le_sum_of_mem hi
  rw [p.parts_sum] at this
  exact this

theorem partitionCount_eq_bounded (n : ℕ) : partitionCount n = boundedP n n := by
  unfold partitionCount boundedP
  rw [Finset.filter_true_of_mem (fun p _ => pc_le_card n p), Finset.card_univ]

theorem boundedP_zero (n : ℕ) : boundedP 0 n = if n = 0 then 1 else 0 := by
  unfold boundedP
  have key : ∀ p : n.Partition, (∀ i ∈ p.parts, i ≤ 0) ↔ p.parts = 0 := by
    intro p
    constructor
    · intro h
      rw [Multiset.eq_zero_iff_forall_notMem]
      intro i hi
      have := p.parts_pos hi
      have := h i hi
      omega
    · intro h i hi
      rw [h] at hi
      simp at hi
  simp only [key]
  split_ifs with hn
  · subst hn
    rw [Finset.card_eq_one]
    refine ⟨Nat.Partition.indiscrete 0, ?_⟩
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro _; exact Subsingleton.elim _ _
    · intro _
      have := p.parts_sum
      rw [Multiset.eq_zero_iff_forall_notMem]
      intro i hi
      have h1 := p.parts_pos hi
      have h2 := Multiset.le_sum_of_mem hi
      omega
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ hp
    have := p.parts_sum
    rw [hp] at this
    simp at this
    omega

theorem boundedP_succ (K n : ℕ) :
    boundedP (K + 1) n =
      boundedP K n + if K + 1 ≤ n then boundedP (K + 1) (n - (K + 1)) else 0 := by
  unfold boundedP
  rw [← Finset.card_filter_add_card_filter_not (fun p : n.Partition => K + 1 ∈ p.parts),
    Finset.filter_filter, Finset.filter_filter, add_comm]
  congr 1
  · congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h, hK⟩ i hi
      have := h i hi
      have : i ≠ K + 1 := fun e => hK (e ▸ hi)
      omega
    · intro h
      exact ⟨fun i hi => by have := h i hi; omega, fun hm => by have := h _ hm; omega⟩
  · split_ifs with hn
    · refine Finset.card_bij'
        (fun p hp => Nat.Partition.partitionWithPartEquiv (by omega) hn
          ⟨p, (Finset.mem_filter.1 hp).2.2⟩)
        (fun q _ => ((Nat.Partition.partitionWithPartEquiv (n := n) (a := K + 1)
          (by omega) hn).symm q).1) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        intro i hi
        rw [Nat.Partition.partitionWithPartEquiv_apply_parts] at hi
        exact hp.1 i (Multiset.mem_of_mem_erase hi)
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        rw [Nat.Partition.partitionWithPartEquiv_symm_apply_parts]
        refine ⟨fun i hi => ?_, Multiset.mem_cons_self _ _⟩
        rcases Multiset.mem_cons.1 hi with h | h
        · omega
        · exact hq i h
      · intro p hp
        simp
      · intro q hq
        simp
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro p _ ⟨_, hm⟩
      have := pc_le_card n p _ hm
      omega

theorem boundedP_of_le (n : ℕ) : ∀ K, n ≤ K → boundedP K n = boundedP n n := by
  intro K hK
  induction K, hK using Nat.le_induction with
  | base => rfl
  | succ K hK ih => rw [boundedP_succ, if_neg (by omega), add_zero, ih]

theorem boundedP_succ_sum (K R : ℕ) :
    ∀ i, i < (K + 1) * 2 ^ R →
      boundedP (K + 1) i =
        ∑ m ∈ Finset.range (2 ^ R),
          if m * (K + 1) ≤ i then boundedP K (i - m * (K + 1)) else 0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hR
    have hpow : 1 ≤ 2 ^ R := Nat.one_le_two_pow
    have hsplit : 2 ^ R = (2 ^ R - 1) + 1 := by omega
    rw [hsplit, Finset.sum_range_succ', boundedP_succ]
    simp only [Nat.zero_mul, Nat.zero_le, ↓reduceIte, Nat.sub_zero]
    rw [add_comm]
    congr 1
    by_cases hk : K + 1 ≤ i
    · rw [if_pos hk, ih (i - (K + 1)) (by omega) (by omega), hsplit, Finset.sum_range_succ]
      have hlast : ¬ ((2 ^ R - 1) * (K + 1) ≤ i - (K + 1)) := by
        intro hle
        have : (2 ^ R - 1 + 1) * (K + 1) ≤ i := by
          rw [add_mul, one_mul]; omega
        rw [← hsplit, mul_comm] at this
        omega
      rw [if_neg hlast, add_zero]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hiff : m * (K + 1) ≤ i - (K + 1) ↔ (m + 1) * (K + 1) ≤ i := by
        rw [add_mul, one_mul]; omega
      by_cases hm : m * (K + 1) ≤ i - (K + 1)
      · rw [if_pos hm, if_pos (hiff.1 hm)]
        congr 1
        rw [add_mul, one_mul]
        omega
      · rw [if_neg hm, if_neg (mt hiff.2 hm)]
    · rw [if_neg hk]
      symm
      refine Finset.sum_eq_zero fun m _ => ?_
      have : ¬ ((m + 1) * (K + 1) ≤ i) := by
        rw [add_mul, one_mul]; omega
      rw [if_neg this]

/-! ## List shift-add and iterated binary shift-add -/

def listShiftAdd (s : ℕ) (l : List ℕ) : List ℕ :=
  List.zipWith (· + ·) l (List.replicate s 0 ++ l)

def iterListShiftAdd (d : ℕ) : ℕ → List ℕ → List ℕ
  | 0, l => l
  | j + 1, l => listShiftAdd (d * (1 <<< j)) (iterListShiftAdd d j l)

theorem listShiftAdd_length (s : ℕ) (l : List ℕ) : (listShiftAdd s l).length = l.length := by
  simp [listShiftAdd]

theorem listShiftAdd_of_ge (s : ℕ) (l : List ℕ) (hs : l.length ≤ s) : listShiftAdd s l = l := by
  apply List.ext_getElem
  · simp [listShiftAdd]
  · intro i h1 h2
    simp only [listShiftAdd, List.getElem_zipWith]
    rw [List.getElem_append_left (by simp; omega), List.getElem_replicate, add_zero]

theorem listShiftAdd_getD (s : ℕ) (l : List ℕ) (i : ℕ) (hi : i < l.length) :
    (listShiftAdd s l).getD i 0 = l.getD i 0 + if s ≤ i then l.getD (i - s) 0 else 0 := by
  simp only [listShiftAdd, List.getD_eq_getElem?_getD, List.getElem?_zipWith]
  rw [List.getElem?_eq_getElem hi]
  by_cases hs : s ≤ i
  · rw [if_pos hs, List.getElem?_append_right (by simp; omega)]
    simp only [List.length_replicate]
    rw [List.getElem?_eq_getElem (by omega)]
    simp
  · rw [if_neg hs, List.getElem?_append_left (by simp; omega), List.getElem?_replicate]
    simp [show i < s by omega]

theorem iterListShiftAdd_length (d j : ℕ) (l : List ℕ) :
    (iterListShiftAdd d j l).length = l.length := by
  induction j with
  | zero => rfl
  | succ j ih => simp [iterListShiftAdd, listShiftAdd_length, ih]

theorem iterListShiftAdd_getD (d j : ℕ) (l : List ℕ) :
    ∀ i < l.length,
      (iterListShiftAdd d j l).getD i 0 =
        ∑ m ∈ Finset.range (2 ^ j), if m * d ≤ i then l.getD (i - m * d) 0 else 0 := by
  induction j with
  | zero =>
    intro i _
    simp [iterListShiftAdd]
  | succ j ih =>
    intro i hi
    have hlen : (iterListShiftAdd d j l).length = l.length := iterListShiftAdd_length d j l
    rw [iterListShiftAdd, listShiftAdd_getD _ _ _ (by omega), ih i hi]
    have hsh : 1 <<< j = 2 ^ j := by rw [Nat.shiftLeft_eq, one_mul]
    rw [hsh, pow_succ, mul_two, Finset.sum_range_add]
    congr 1
    by_cases h : d * 2 ^ j ≤ i
    · rw [if_pos h, ih (i - d * 2 ^ j) (by omega)]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hiff : m * d ≤ i - d * 2 ^ j ↔ (2 ^ j + m) * d ≤ i := by
        rw [add_mul, mul_comm (2 ^ j) d]; omega
      by_cases hm : m * d ≤ i - d * 2 ^ j
      · rw [if_pos hm, if_pos (hiff.1 hm)]
        congr 1
        rw [add_mul, mul_comm (2 ^ j) d]
        omega
      · rw [if_neg hm, if_neg (mt hiff.2 hm)]
    · rw [if_neg h]
      symm
      refine Finset.sum_eq_zero fun m _ => ?_
      have : ¬ ((2 ^ j + m) * d ≤ i) := by
        rw [add_mul, mul_comm (2 ^ j) d]; omega
      rw [if_neg this]

def qRow (N : ℕ) : ℕ → List ℕ
  | 0 => 1 :: List.replicate N 0
  | K + 1 => listShiftAdd (K + 1) (qRow N K)

theorem qRow_length (N K : ℕ) : (qRow N K).length = N + 1 := by
  induction K with
  | zero => simp [qRow]
  | succ K ih => simp [qRow, listShiftAdd_length, ih]

theorem strictPartitionCount_eq_qRow (N n : ℕ) (hn : n ≤ N) :
    strictPartitionCount n = (qRow N N).getD n 0 := by
  have heq : ∀ K, qRow N K = Nat.rec (motive := fun _ => List ℕ) (1 :: List.replicate N 0)
      (fun k l => List.zipWith (· + ·) l (List.replicate (k + 1) 0 ++ l)) K := by
    intro K
    induction K with
    | zero => rfl
    | succ K ih => simp only [qRow, listShiftAdd, ih]
  rw [heq N]
  exact strictPartitionCount_eq_rec N n hn

def pRow (N R : ℕ) : ℕ → List ℕ
  | 0 => 1 :: List.replicate N 0
  | K + 1 => iterListShiftAdd (K + 1) R (pRow N R K)

theorem pRow_spec (N R : ℕ) (hR : N < 2 ^ R) :
    ∀ K, (pRow N R K).length = N + 1 ∧ ∀ i ≤ N, (pRow N R K).getD i 0 = boundedP K i := by
  intro K
  induction K with
  | zero =>
    refine ⟨by simp [pRow], fun i _ => ?_⟩
    rw [boundedP_zero]
    rcases i with _ | i
    · simp [pRow]
    · simp [pRow, List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
  | succ K ih =>
    obtain ⟨hlen, hget⟩ := ih
    refine ⟨by simp [pRow, iterListShiftAdd_length, hlen], fun i hi => ?_⟩
    rw [pRow, iterListShiftAdd_getD _ _ _ i (by omega)]
    have hlt : i < (K + 1) * 2 ^ R := by
      have : 1 * 2 ^ R ≤ (K + 1) * 2 ^ R := Nat.mul_le_mul_right _ (by omega)
      omega
    rw [boundedP_succ_sum K R i hlt]
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs with hm
    · exact hget (i - m * (K + 1)) (by omega)
    · rfl

theorem partitionCount_eq_pRow (N R n : ℕ) (hR : N < 2 ^ R) (hn : n ≤ N) :
    partitionCount n = (pRow N R N).getD n 0 := by
  rw [(pRow_spec N R hR N).2 n hn, boundedP_of_le n N hn, ← partitionCount_eq_bounded]

/-! ## Packed base-`2^w` integers with guard-bit overflow check -/

def pack (w : ℕ) (l : List ℕ) : ℕ :=
  l.foldr (fun a acc => a + 2 ^ w * acc) 0

theorem pack_lt (w : ℕ) (l : List ℕ) (hl : ∀ x ∈ l, x < 2 ^ w) :
    pack w l < 2 ^ (w * l.length) := by
  induction l with
  | nil => simp [pack]
  | cons a l ih =>
    have ha : a < 2 ^ w := hl a (by simp)
    have hP := ih (fun x hx => hl x (by simp [hx]))
    simp only [pack, List.foldr_cons, List.length_cons] at hP ⊢
    calc a + 2 ^ w * l.foldr (fun a acc => a + 2 ^ w * acc) 0
        < 2 ^ w * (l.foldr (fun a acc => a + 2 ^ w * acc) 0 + 1) := by rw [mul_add]; omega
      _ ≤ 2 ^ w * 2 ^ (w * l.length) := Nat.mul_le_mul_left _ hP
      _ = 2 ^ (w * (l.length + 1)) := by rw [← pow_add]; ring_nf

theorem pack_digit (w : ℕ) (l : List ℕ) (hl : ∀ x ∈ l, x < 2 ^ w) (i : ℕ) :
    (pack w l / 2 ^ (w * i)) % 2 ^ w = l.getD i 0 := by
  induction l generalizing i with
  | nil => simp [pack]
  | cons a l ih =>
    have ha : a < 2 ^ w := hl a (by simp)
    have hl' : ∀ x ∈ l, x < 2 ^ w := fun x hx => hl x (by simp [hx])
    have hpos : 0 < 2 ^ w := Nat.two_pow_pos w
    simp only [pack, List.foldr_cons]
    rcases i with _ | i
    · rw [mul_zero, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
      simp
    · rw [show w * (i + 1) = w + w * i by ring, pow_add, ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt ha, zero_add]
      exact ih hl' i

theorem pack_append (w : ℕ) (l₁ l₂ : List ℕ) :
    pack w (l₁ ++ l₂) = pack w l₁ + 2 ^ (w * l₁.length) * pack w l₂ := by
  induction l₁ with
  | nil => simp [pack]
  | cons a l₁ ih =>
    simp only [pack, List.cons_append, List.foldr_cons, List.length_cons] at ih ⊢
    rw [ih, show w * (l₁.length + 1) = w + w * l₁.length by ring, pow_add]
    ring

theorem pack_replicate_zero (w k : ℕ) : pack w (List.replicate k 0) = 0 := by
  induction k with
  | zero => simp [pack]
  | succ k ih => simp [pack, List.replicate_succ] at ih ⊢; exact ih

theorem pack_shift (w k : ℕ) (l : List ℕ) :
    pack w (List.replicate k 0 ++ l) = 2 ^ (w * k) * pack w l := by
  rw [pack_append, pack_replicate_zero, List.length_replicate, zero_add]

theorem pack_add (w : ℕ) (l₁ l₂ : List ℕ) (h : l₁.length = l₂.length) :
    pack w (List.zipWith (· + ·) l₁ l₂) = pack w l₁ + pack w l₂ := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ <;> simp_all [pack]
  | cons a l₁ ih =>
    cases l₂ with
    | nil => simp at h
    | cons b l₂ =>
      simp only [pack, List.zipWith_cons_cons, List.foldr_cons, List.length_cons] at h ⊢
      have := ih l₂ (by omega)
      simp only [pack] at this
      rw [this]
      ring

theorem pack_take (w m : ℕ) (l : List ℕ) (hl : ∀ x ∈ l, x < 2 ^ w) :
    pack w (l.take m) = pack w l % 2 ^ (w * m) := by
  have hsplit := pack_append w (l.take m) (l.drop m)
  rw [List.take_append_drop] at hsplit
  have hlt := pack_lt w (l.take m) (fun x hx => hl x (List.mem_of_mem_take hx))
  rw [List.length_take] at hsplit hlt
  rcases le_total m l.length with hm | hm
  · rw [min_eq_left hm] at hsplit hlt
    rw [hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  · rw [min_eq_right hm] at hsplit hlt
    rw [List.take_of_length_le hm]
    have hfull := pack_lt w l hl
    refine (Nat.mod_eq_of_lt (lt_of_lt_of_le hfull ?_)).symm
    exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hm)

theorem testBit_add_two_pow_mul_lt (w a b i : ℕ) (hi : i < w) :
    (a + 2 ^ w * b).testBit i = a.testBit i := by
  have hdiv : (a + 2 ^ w * b) / 2 ^ i = a / 2 ^ i + 2 ^ (w - i) * b := by
    have hw : 2 ^ w = 2 ^ i * 2 ^ (w - i) := by
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt hi)]
    rw [hw, mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i)]
  have heven : 2 ∣ 2 ^ (w - i) := dvd_pow_self 2 (by omega)
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
  rcases heven with ⟨t, ht⟩
  rw [ht, mul_assoc, Nat.and_comm 1, Nat.and_comm 1, Nat.and_one_is_mod, Nat.and_one_is_mod, Nat.add_mul_mod_self_left]

theorem testBit_add_two_pow_mul_ge (w a b k : ℕ) (ha : a < 2 ^ w) :
    (a + 2 ^ w * b).testBit (w + k) = b.testBit k := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, pow_add, ← Nat.div_div_eq_div_mul,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos w), Nat.div_eq_of_lt ha, zero_add]

def guardMask (w : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => (1 <<< (w - 1)) + (guardMask w m <<< w)

theorem pack_guard_ok (w : ℕ) (hw : 1 ≤ w) (l : List ℕ) (hl : ∀ x ∈ l, x < 2 ^ w)
    (hg : (pack w l &&& guardMask w l.length) = 0) :
    ∀ x ∈ l, x < 2 ^ (w - 1) := by
  induction l with
  | nil => intro x hx; simp at hx
  | cons a l ih =>
    have ha : a < 2 ^ w := hl a (by simp)
    have hl' : ∀ x ∈ l, x < 2 ^ w := fun x hx => hl x (by simp [hx])
    have hgm : guardMask w (a :: l).length = 2 ^ (w - 1) + 2 ^ w * guardMask w l.length := by
      simp only [List.length_cons, guardMask, Nat.shiftLeft_eq, one_mul, mul_comm _ (2 ^ w)]
    have hpk : pack w (a :: l) = a + 2 ^ w * pack w l := rfl
    have hbit_lt : 2 ^ (w - 1) < 2 ^ w := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have ha_bit : a.testBit (w - 1) = false := by
      have h0 := congrArg (fun n => n.testBit (w - 1)) hg
      rw [Nat.testBit_and, Nat.zero_testBit, hpk, hgm,
        testBit_add_two_pow_mul_lt w a (pack w l) (w - 1) (by omega),
        testBit_add_two_pow_mul_lt w (2 ^ (w - 1)) (guardMask w l.length) (w - 1) (by omega),
        Nat.testBit_two_pow_self, Bool.and_true] at h0
      exact h0
    have ha_lt : a < 2 ^ (w - 1) := by
      have h2 : 2 ^ w = 2 * 2 ^ (w - 1) := by
        rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hw]
      have hq : a / 2 ^ (w - 1) < 2 := by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (w - 1))]
        omega
      have hmod : (a / 2 ^ (w - 1)) % 2 = 0 := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod] at ha_bit
        have hne : (a / 2 ^ (w - 1)) % 2 ≠ 1 := by
          intro h1
          rw [h1] at ha_bit
          simp at ha_bit
        omega
      have hq0 : a / 2 ^ (w - 1) = 0 := by rwa [Nat.mod_eq_of_lt hq] at hmod
      exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos (w - 1))).1 hq0
    have htail : (pack w l &&& guardMask w l.length) = 0 := by
      apply Nat.eq_of_testBit_eq
      intro k
      have h0 := congrArg (fun n => n.testBit (w + k)) hg
      rw [Nat.testBit_and, Nat.zero_testBit, hpk, hgm,
        testBit_add_two_pow_mul_ge w a (pack w l) k ha,
        testBit_add_two_pow_mul_ge w (2 ^ (w - 1)) (guardMask w l.length) k hbit_lt] at h0
      rw [Nat.testBit_and, Nat.zero_testBit, h0]
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ha_lt
    · exact ih hl' htail x hx

/-! ## Executable kernel checker -/

def stepChecked (w modMask gMask s : ℕ) (st : ℕ × Bool) : ℕ × Bool :=
  let B' := (st.1 + (st.1 <<< (w * s))) &&& modMask
  (B', st.2 && (B' &&& gMask == 0))

def binSteps (w N modMask gMask d : ℕ) : ℕ → ℕ × Bool → ℕ × Bool
  | 0, st => st
  | j + 1, st =>
    let st' := binSteps w N modMask gMask d j st
    if d * (1 <<< j) ≤ N then stepChecked w modMask gMask (d * (1 <<< j)) st' else st'

def buildQ (w N modMask gMask : ℕ) : ℕ → ℕ × Bool
  | 0 => (1, true)
  | K + 1 => stepChecked w modMask gMask (K + 1) (buildQ w N modMask gMask K)

def buildP (w N R modMask gMask : ℕ) : ℕ → ℕ × Bool
  | 0 => (1, true)
  | K + 1 => binSteps w N modMask gMask (K + 1) R (buildP w N R modMask gMask K)

def checkRange (w slotMask : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k + 1, P, Q =>
    (((P &&& slotMask) + 1) % (Q &&& slotMask) != 0) &&
      checkRange w slotMask k (P >>> w) (Q >>> w)

def fullCheck (w N R lo len : ℕ) : Bool :=
  let modMask := (1 <<< (w * (N + 1))) - 1
  let gMask := guardMask w (N + 1)
  let slotMask := (1 <<< w) - 1
  let stP := buildP w N R modMask gMask N
  let stQ := buildQ w N modMask gMask N
  stP.2 && stQ.2 && checkRange w slotMask len (stP.1 >>> (w * lo)) (stQ.1 >>> (w * lo))

def PackedOk (w : ℕ) (l : List ℕ) (st : ℕ × Bool) : Prop :=
  st.2 = true → st.1 = pack w l ∧ ∀ x ∈ l, x < 2 ^ (w - 1)

theorem stepChecked_ok (w N s : ℕ) (hw : 1 ≤ w) (l : List ℕ) (hl : l.length = N + 1)
    (st : ℕ × Bool) (hst : PackedOk w l st) :
    PackedOk w (listShiftAdd s l)
      (stepChecked w ((1 <<< (w * (N + 1))) - 1) (guardMask w (N + 1)) s st) := by
  intro hok
  simp only [stepChecked, Bool.and_eq_true, beq_iff_eq] at hok ⊢
  obtain ⟨hst2, hg⟩ := hok
  obtain ⟨hst1, hlt⟩ := hst hst2
  have h2 : 2 ^ (w - 1) + 2 ^ (w - 1) = 2 ^ w := by
    rw [← two_mul, mul_comm, ← pow_succ, Nat.sub_add_cancel hw]
  have hlt_w : ∀ x ∈ l, x < 2 ^ w := fun x hx =>
    lt_of_lt_of_le (hlt x hx) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hlt_shift : ∀ x ∈ List.replicate s 0 ++ l, x < 2 ^ w := by
    intro x hx
    rcases List.mem_append.1 hx with h | h
    · rw [List.eq_of_mem_replicate h]; exact Nat.two_pow_pos w
    · exact hlt_w x h
  have hlt_res : ∀ x ∈ listShiftAdd s l, x < 2 ^ w := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
    have hi' : i < l.length := by rw [listShiftAdd_length] at hi; exact hi
    have hget := listShiftAdd_getD s l i hi'
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at hget
    rw [hget]
    have ha : l.getD i 0 < 2 ^ (w - 1) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
      exact hlt _ (List.getElem_mem hi')
    have hb : (if s ≤ i then l.getD (i - s) 0 else 0) < 2 ^ (w - 1) := by
      split_ifs with hs
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        exact hlt _ (List.getElem_mem (by omega))
      · exact Nat.two_pow_pos (w - 1)
    omega
  have hB : ((st.1 + (st.1 <<< (w * s))) &&& ((1 <<< (w * (N + 1))) - 1)) =
      pack w (listShiftAdd s l) := by
    rw [hst1, Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod,
      mul_comm (pack w l)]
    have hpack_res : pack w (listShiftAdd s l) =
        pack w l + (2 ^ (w * s) * pack w l) % 2 ^ (w * (N + 1)) := by
      unfold listShiftAdd
      rw [List.zipWith_eq_zipWith_take_min]
      have hmin : min l.length (List.replicate s 0 ++ l).length = N + 1 := by simp [hl]
      rw [hmin, List.take_of_length_le (by omega),
        pack_add w _ _ (by simp [hl]), pack_take w (N + 1) _ hlt_shift, pack_shift]
    have hlt_pack : pack w (listShiftAdd s l) < 2 ^ (w * (N + 1)) := by
      have := pack_lt w (listShiftAdd s l) hlt_res
      rwa [listShiftAdd_length, hl] at this
    rw [← Nat.mod_eq_of_lt hlt_pack, hpack_res, Nat.add_mod_mod]
  refine ⟨hB, ?_⟩
  rw [hB] at hg
  have hlen_res : (listShiftAdd s l).length = N + 1 := by rw [listShiftAdd_length, hl]
  rw [← hlen_res] at hg
  exact pack_guard_ok w hw (listShiftAdd s l) hlt_res hg

theorem binSteps_ok (w N d : ℕ) (hw : 1 ≤ w) :
    ∀ j (l : List ℕ) (_ : l.length = N + 1) (st : ℕ × Bool),
      PackedOk w l st →
      PackedOk w (iterListShiftAdd d j l)
        (binSteps w N ((1 <<< (w * (N + 1))) - 1) (guardMask w (N + 1)) d j st) := by
  intro j
  induction j with
  | zero =>
    intro l _ st hst
    exact hst
  | succ j ih =>
    intro l hl st hst
    have hmid := ih l hl st hst
    have hlen : (iterListShiftAdd d j l).length = N + 1 := by
      rw [iterListShiftAdd_length, hl]
    simp only [binSteps, iterListShiftAdd]
    split_ifs with hle
    · exact stepChecked_ok w N (d * (1 <<< j)) hw _ hlen _ hmid
    · rw [listShiftAdd_of_ge (d * (1 <<< j)) _ (by omega)]
      exact hmid

theorem packedOk_init (w N : ℕ) (hw : 2 ≤ w) :
    PackedOk w (1 :: List.replicate N 0) (1, true) := by
  intro _
  refine ⟨?_, ?_⟩
  · simp only [pack, List.foldr_cons]
    have h0 : (List.replicate N 0).foldr (fun a acc => a + 2 ^ w * acc) 0 = 0 :=
      pack_replicate_zero w N
    rw [h0]; ring
  · intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Nat.one_lt_two_pow (by omega)
    · rw [List.eq_of_mem_replicate hx]; exact Nat.two_pow_pos (w - 1)

theorem buildQ_ok (w N : ℕ) (hw : 2 ≤ w) :
    ∀ K, PackedOk w (qRow N K)
      (buildQ w N ((1 <<< (w * (N + 1))) - 1) (guardMask w (N + 1)) K) := by
  intro K
  induction K with
  | zero => exact packedOk_init w N hw
  | succ K ih =>
    exact stepChecked_ok w N (K + 1) (by omega) (qRow N K) (qRow_length N K) _ ih

theorem buildP_ok (w N R : ℕ) (hw : 2 ≤ w) (hR : N < 2 ^ R) :
    ∀ K, PackedOk w (pRow N R K)
      (buildP w N R ((1 <<< (w * (N + 1))) - 1) (guardMask w (N + 1)) K) := by
  intro K
  induction K with
  | zero => exact packedOk_init w N hw
  | succ K ih =>
    exact binSteps_ok w N (K + 1) (by omega) R (pRow N R K) (pRow_spec N R hR K).1 _ ih

theorem checkRange_spec (w : ℕ) :
    ∀ len P Q, checkRange w ((1 <<< w) - 1) len P Q = true →
      ∀ k < len,
        (((P >>> (w * k)) % 2 ^ w + 1) % ((Q >>> (w * k)) % 2 ^ w)) ≠ 0 := by
  intro len
  induction len with
  | zero => intro _ _ _ k hk; omega
  | succ len ih =>
    intro P Q h k hk
    simp only [checkRange, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    obtain ⟨h0, hrest⟩ := h
    rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod,
      Nat.and_two_pow_sub_one_eq_mod] at h0
    rcases k with _ | k
    · simpa using h0
    · have hk' := ih (P >>> w) (Q >>> w) hrest k (by omega)
      have hsh : ∀ X : ℕ, (X >>> w) >>> (w * k) = X >>> (w * (k + 1)) := by
        intro X
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
          Nat.div_div_eq_div_mul, ← pow_add]
        congr 2; ring
      rwa [hsh P, hsh Q] at hk'

theorem nondiv_of_fullCheck (w N R lo len : ℕ) (hw : 2 ≤ w) (hR : N < 2 ^ R)
    (hfc : fullCheck w N R lo len = true)
    (n : ℕ) (hlo : lo ≤ n) (hhi : n < lo + len) (hn : n ≤ N) :
    ¬ strictPartitionCount n ∣ partitionCount n + 1 := by
  unfold fullCheck at hfc
  simp only [Bool.and_eq_true] at hfc
  obtain ⟨⟨hP2, hQ2⟩, hchk⟩ := hfc
  obtain ⟨hP1, hPlt⟩ := buildP_ok w N R hw hR N hP2
  obtain ⟨hQ1, hQlt⟩ := buildQ_ok w N hw N hQ2
  have hP_ltw : ∀ x ∈ pRow N R N, x < 2 ^ w := fun x hx =>
    lt_of_lt_of_le (hPlt x hx) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hQ_ltw : ∀ x ∈ qRow N N, x < 2 ^ w := fun x hx =>
    lt_of_lt_of_le (hQlt x hx) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hne := checkRange_spec w len _ _ hchk (n - lo) (by omega)
  have hsh : ∀ X : ℕ, (X >>> (w * lo)) >>> (w * (n - lo)) = X / 2 ^ (w * n) := by
    intro X
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add]
    congr 2
    have : lo + (n - lo) = n := by omega
    calc w * lo + w * (n - lo) = w * (lo + (n - lo)) := by ring
      _ = w * n := by rw [this]
  rw [hsh, hsh, hP1, hQ1, pack_digit w _ hP_ltw n, pack_digit w _ hQ_ltw n,
    ← partitionCount_eq_pRow N R n hR hn, ← strictPartitionCount_eq_qRow N n hn] at hne
  rw [Nat.dvd_iff_mod_eq_zero]
  exact hne

end A000009R3H4R1H2R1H1

theorem OMA.solution : OMA.R_oeis_a000009_R3_H4_R1_H2_R1.H1 := by
  intro n hlo hhi
  exact A000009R3H4R1H2R1H1.nondiv_of_fullCheck 84 614 10 308 307
    (by decide) (by decide) (by decide +kernel) n (by omega) (by omega) hhi
