import OMAStatements.S_oeis_a241151
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.NormNum

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4b85fd0737474990d43daa318e473060b764126b/proofs/oeis-a241151.lean
-- The following credit is retained from the original proof.
-- Credit: own proof (lane fresh). No site proof was adapted.
open OMA.S_oeis_a241151

namespace A241151Proof

open Multiset

/-- The distinct part values `≥ 2`. -/
def S {n : ℕ} (p : Nat.Partition n) : Finset ℕ := p.parts.toFinset.erase 1

/-- The values a `1` can merge with. -/
def M {n : ℕ} (p : Nat.Partition n) : Finset ℕ :=
  if 1 ∈ p.parts then (p.parts.erase 1).toFinset else ∅

/-- The parts of the neighbours of `p`. -/
def NF {n : ℕ} (p : Nat.Partition n) : Finset (Multiset ℕ) :=
  (S p).image (fun x => 1 ::ₘ (x - 1) ::ₘ p.parts.erase x) ∪
    (M p).image (fun y => (y + 1) ::ₘ (p.parts.erase 1).erase y)

lemma mem_NF {n : ℕ} (p : Nat.Partition n) (m : Multiset ℕ) :
    m ∈ NF p ↔ rawSplit p.parts m ∨ rawSplit m p.parts := by
  rw [NF, Finset.mem_union, Finset.mem_image, Finset.mem_image]
  refine or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · rintro ⟨x, hx, rfl⟩
    rw [S, Finset.mem_erase, mem_toFinset] at hx
    have := p.parts_pos hx.2
    obtain ⟨k, rfl⟩ : ∃ k, x = k + 2 := ⟨x - 2, by omega⟩
    exact ⟨k, _, (cons_erase hx.2).symm, rfl⟩
  · rintro ⟨k, r, h, rfl⟩
    exact ⟨k + 2, by simp [S, h]⟩
  · rintro ⟨y, hy, rfl⟩
    rw [M] at hy
    split_ifs at hy with h1
    · rw [mem_toFinset] at hy
      have := p.parts_pos (mem_of_mem_erase hy)
      obtain ⟨k, rfl⟩ : ∃ k, y = k + 1 := ⟨y - 1, by omega⟩
      exact ⟨k, _, rfl, by rw [cons_erase hy, cons_erase h1]⟩
    · simp at hy
  · rintro ⟨k, r, rfl, h⟩
    exact ⟨k + 1, by simp [M, h]⟩

-- An elementary replacement decreases the multiplicity of its
-- source. Two different sources cannot give the same multiset.
lemma source {s : Multiset ℕ} {x y a b : ℕ} (hx : x∈s) (h : a ≠ x)
    (e : a ::ₘ s.erase x=b ::ₘ s.erase y) : x=y := by
  by_contra ne
  have t := congrArg (Multiset.count x) e
  rw [count_cons,count_cons,count_erase_self,count_erase_of_ne ne] at t
  have := count_pos.mpr hx
  split_ifs at t <;> omega

lemma NF_card {n : ℕ} (p : Nat.Partition n) : (NF p).card = (S p).card + (M p).card := by
  have hx : ∀ x ∈ S p, x ∈ p.parts := fun x h => mem_toFinset.1 (Finset.mem_of_mem_erase h)
  have hy : ∀ y ∈ M p, 1 ∈ p.parts ∧ y ∈ p.parts.erase 1 := fun y h => by
    rw [M] at h
    split_ifs at h with h1
    · exact ⟨h1, mem_toFinset.1 h⟩
    · simp at h
  rw [NF, Finset.card_union_of_disjoint, Finset.card_image_of_injOn, Finset.card_image_of_injOn]
  · intro a ha b _ e
    exact source (hy a ha).2 (by omega) e
  · intro a ha b _ e
    have := p.parts_pos (hx a ha)
    exact source (hx a ha) (by omega) ((cons_inj_right _).1 e)
  · rw [Finset.disjoint_left]
    intro q hq hq'
    obtain ⟨x, h, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨y, h', e⟩ := Finset.mem_image.1 hq'
    have := congrArg card e
    simp only [card_cons] at this
    have := card_erase_add_one (hx x h)
    have := card_erase_add_one (hy y h').1
    have := card_erase_add_one (hy y h').2
    omega

/-- `T s = 2 + 3 + ... + (s + 1)`. -/
def T (s : ℕ) : ℕ := riordanStart s + s

lemma T_succ (s : ℕ) : T (s + 1) = T s + s + 2 := by
  simp only [T, riordanStart]; omega

lemma T_mono : Monotone T := monotone_nat_of_le_succ fun i => by rw [T_succ]; omega

lemma sum_Ico (m : ℕ) : ∑ x ∈ Finset.Ico 2 (m + 2), x = T m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Nat.Ico_succ_right_eq_insert_Ico (by omega), Finset.sum_insert (by simp), ih, T_succ]; omega

lemma T_le_sum (A : Finset ℕ) (hA : ∀ x ∈ A, 2 ≤ x) : T A.card ≤ ∑ x ∈ A, x := by
  induction A using Finset.induction_on_max with
  | empty => simp [T, riordanStart]
  | insert a s hlt ih =>
    have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
    rw [Finset.forall_mem_insert] at hA
    rw [Finset.card_insert_of_notMem ha, Finset.sum_insert ha, T_succ]
    have := Finset.card_le_card (show s ⊆ Finset.Ico 2 a from
      fun x hx => Finset.mem_Ico.2 ⟨hA.2 x hx, hlt x hx⟩)
    rw [Nat.card_Ico] at this
    have := ih hA.2
    omega

/-- The degree as a function of the two statistics. -/
def val (s j : ℕ) : ℕ := if j = 0 then s else 2 * s + min (j - 1) 1

lemma deg_eq {n : ℕ} (p : Nat.Partition n) :
    graphDegree p = val (S p).card (count 1 p.parts) := by
  classical
  have hdeg : graphDegree p = (NF p).card := by
    have h : Nat.Partition.parts '' (partitionGraph n).neighborSet p = NF p := by
      ext m
      rw [Finset.mem_coe, mem_NF]
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact hq
      · intro h
        have : (∀ i ∈ m, 0 < i) ∧ m.sum = p.parts.sum := by
          rcases h with ⟨k, r, h, rfl⟩ | ⟨k, r, rfl, h⟩ <;>
            have := fun i => @p.parts_pos i <;> rw [h] at this ⊢ <;> simp_all <;> omega
        exact ⟨⟨m, fun {i} => this.1 i, this.2.trans p.parts_sum⟩, h, rfl⟩
    unfold graphDegree
    rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
      ← Set.ncard_image_of_injective _ (fun a b => Nat.Partition.ext), h, Set.ncard_coe_finset]
  have e : S p = (p.parts.erase 1).toFinset.erase 1 := by
    ext x; simp +contextual [S, mem_erase_of_ne]
  rw [hdeg, NF_card, val, M]
  by_cases h1 : 1 ∈ p.parts
  · have := count_pos.2 h1
    rw [if_pos h1, if_neg (by omega), e]
    by_cases h2 : 1 ∈ p.parts.erase 1
    · have := Finset.card_erase_add_one (mem_toFinset.2 h2)
      have := count_pos.2 h2
      rw [count_erase_self] at this
      omega
    · have := count_eq_zero.2 h2
      rw [count_erase_self] at this
      rw [Finset.erase_eq_of_notMem (mt mem_toFinset.1 h2)]
      omega
  · simp [h1]

lemma stats {n} (p : Nat.Partition n) :
    count 1 p.parts + T (S p).card ≤ n ∧ ((S p).card = 0 → count 1 p.parts = n) := by
  have e := Finset.sum_multiset_count_of_subset p.parts (insert 1 (S p))
    (Finset.insert_erase_subset 1 _)
  rw [Finset.sum_insert (show 1 ∉ S p by simp [S]), p.parts_sum, smul_eq_mul, mul_one] at e
  have : T (S p).card ≤ ∑ x ∈ S p, count x p.parts • x :=
    (T_le_sum _ fun x h => by
      rw [S, Finset.mem_erase, mem_toFinset] at h; have := p.parts_pos h.2; omega).trans
    (Finset.sum_le_sum fun x h => Nat.le_mul_of_pos_left _
      (count_pos.2 (mem_toFinset.1 (Finset.mem_of_mem_erase h))))
  exact ⟨by omega, fun z => by simp [Finset.card_eq_zero.1 z] at e; omega⟩

/-- A partition with `j` ones and other part values `U`. -/
lemma build {n j : ℕ} (U : Finset ℕ) (hU : ∀ x ∈ U, 2 ≤ x) (h : j + ∑ x ∈ U, x = n) (hj : 0 < j) :
    ∃ p : Nat.Partition n, graphDegree p = val U.card j := by
  have h1 : 1 ∉ U := fun h => by have := hU 1 h; omega
  refine ⟨⟨replicate j 1 + U.val, fun {i} hi => ?_, by simpa using h⟩, ?_⟩
  · rcases mem_add.1 hi with hi | hi
    · rw [eq_of_mem_replicate hi]; decide
    · have := hU i hi; omega
  · rw [deg_eq]
    congr
    · ext x
      simp [S, hj.ne']
      grind
    · simp [h1]

def A1 (n : ℕ) : Finset ℕ := (Finset.range (n + 1)).filter (fun t => 0 < t ∧ T t + 1 ≤ n)
def A2 (n : ℕ) : Finset ℕ := (Finset.range (n + 1)).filter (fun t => T t + 2 ≤ n)

lemma mA1 {n t : ℕ} : t ∈ A1 n ↔ 0 < t ∧ T t + 1 ≤ n := by simp [A1, T]; omega

lemma mA2 {n t : ℕ} : t ∈ A2 n ↔ T t + 2 ≤ n := by
  rw [A2, Finset.mem_filter, Finset.mem_range]; unfold T; omega

lemma range_eq (n : ℕ) (hn : 2 ≤ n) :
    Set.range (@graphDegree n) = ↑((A1 n).image (2 * ·) ∪ (A2 n).image (2 * · + 1)) := by
  ext v
  simp only [Set.mem_range, Finset.mem_coe, Finset.mem_union, Finset.mem_image, mA1, mA2]
  constructor
  · rintro ⟨p, rfl⟩
    rw [deg_eq, val]
    obtain ⟨hb, hz⟩ := stats p
    generalize (S p).card = s at hb hz ⊢
    generalize count 1 p.parts = j at hb hz ⊢
    split_ifs with h
    · have : 0 < s := by by_contra! u; have := hz (by omega); omega
      obtain ⟨t, e | e⟩ := Nat.even_or_odd' s <;>
      have := T_succ t <;>
      have := T_mono (show t + 1 ≤ s by omega)
      · exact Or.inl ⟨t, by omega, e.symm⟩
      · exact Or.inr ⟨t, by omega, e.symm⟩
    · obtain h1 | h1 : j = 1 ∨ 2 ≤ j := by omega
      · have : 0 < s := by by_contra! u; have := hz (by omega); omega
        exact Or.inl ⟨s, ⟨this, by omega⟩, by omega⟩
      · exact Or.inr ⟨s, by omega, by omega⟩
  · rintro (⟨t, ⟨ht, hT⟩, rfl⟩ | ⟨t, hT, rfl⟩)
    · obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
      rw [T_succ] at hT
      have hk : n - 1 - T k ∉ Finset.Ico 2 (k + 2) := by simp; omega
      obtain ⟨p, hp⟩ := build (n := n) (j := 1) (insert (n - 1 - T k) (Finset.Ico 2 (k + 2)))
        ((Finset.forall_mem_insert ..).2 ⟨by omega, fun x h => (Finset.mem_Ico.1 h).1⟩)
        (by rw [Finset.sum_insert hk, sum_Ico]; omega) one_pos
      refine ⟨p, ?_⟩
      rw [hp, Finset.card_insert_of_notMem hk]
      simp [val]
    · obtain ⟨p, hp⟩ := build (n := n) (j := n - T t) (Finset.Ico 2 (t + 2))
        (fun x h => (Finset.mem_Ico.1 h).1) (by rw [sum_Ico]; omega) (by omega)
      refine ⟨p, ?_⟩
      rw [hp, val, if_neg (by omega), Nat.card_Ico]
      omega

lemma row (n r : ℕ) : riordanRow n r =
    (if T r + 2 ≤ n then 1 else 0) + (if 0 < r ∧ T r + 1 ≤ n then 1 else 0) := by
  cases r with
  | zero => simp [riordanRow, riordanEntry, riordanStart, T]
  | succ m =>
    rw [riordanRow, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_eq_zero]
    · rw [show riordanStart (m + 1) + m + 2 = T (m + 1) + 1 by unfold T; omega]
      unfold T
      simp [riordanEntry, add_comm]
    · intro c hc
      rw [Finset.mem_range] at hc
      simp [riordanEntry, hc.ne, show c ≠ m + 1 by omega]

lemma rhs_eq (n : ℕ) : riordanPartialSum n = (A1 n).card + (A2 n).card := by
  rw [A1, A2, Finset.card_filter, Finset.card_filter, add_comm, ← Finset.sum_add_distrib]
  simp only [← row]
  rw [show Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) by ext; simp; omega,
    Finset.sum_insert (by simp)]
  rfl

end A241151Proof

open A241151Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a241151.main := by
  intro n hn
  rw [range_eq n hn, Set.ncard_coe_finset, rhs_eq, Finset.card_union_of_disjoint,
    Finset.card_image_of_injective _ (fun a b h => by omega),
    Finset.card_image_of_injective _ (fun a b h => by omega)]
  simp only [Finset.disjoint_left, Finset.mem_image]
  rintro _ ⟨a, _, rfl⟩ ⟨b, _, h⟩
  omega
