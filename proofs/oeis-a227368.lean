import OMAStatements.S_oeis_a227368

-- Problem: A227368, the binary width of the least code of a partition of n+1 (A000267 conjecture).
-- Upstream: formal-conjectures statements/oeis-a227368.lean:0 (declaration OMA.S_oeis_a227368.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)
-- Reuse: based on the merged proof proofs/oeis-a000267.lean from main (by Bondyboy2001), shortened.

section
open OMA.S_oeis_a227368

-- Bits of a code with run lengths `l` (low bits first), one block per run; the last block is ones.
def blocks : List ℕ → List (List Bool)
  | [] => []
  | a :: l => List.replicate a (!l.length.bodd) :: blocks l

theorem blocks_spec (l : List ℕ) (h : ∀ x ∈ l, 0 < x) :
    (blocks l).flatten.splitBy (· == ·) = blocks l ∧
      (l ≠ [] → (blocks l).flatten.getLast? = some true) := by
  induction l with
  | nil => simp [blocks]
  | cons a l ih =>
    rw [List.forall_mem_cons] at h
    obtain ⟨ih1, ih2⟩ := ih h.2
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_one.2 h.1
    rw [blocks, List.flatten_cons, List.splitBy_append, ih1, List.splitBy_of_isChain]
    · refine ⟨rfl, fun _ => ?_⟩
      rw [List.getLast?_append]
      cases l with
      | nil => simp [blocks, List.getLast?_replicate]
      | cons b l => rw [ih2 (by simp)]; rfl
    · simp
    · exact List.isChain_replicate_of_rel _ (by simp)
    · cases l with
      | nil => simp [blocks]
      | cons b l =>
        obtain ⟨b, rfl⟩ := Nat.exists_eq_add_one.2 (h.2 b (by simp))
        simp [blocks, List.getLast?_replicate, List.head?_replicate, List.head?_append]

theorem code_for (a : ℕ) (l : List ℕ) (h : ∀ x ∈ a :: l, 0 < x) :
    ∃ c, partitionWeight c = (l.scanl (fun p q => p + (q - 1)) a).sum ∧ c.log2 + 1 = a + l.sum := by
  obtain ⟨hs, hl⟩ := blocks_spec _ h
  replace hl := hl (by simp)
  have hm : ∀ l, (blocks l).map List.length = l := fun l => by induction l <;> simp [blocks, *]
  have hn : (blocks (a :: l)).flatten.length = a + l.sum := by
    rw [List.length_flatten, hm, List.sum_cons]
  generalize e : (blocks (a :: l)).flatten = B at hs hl hn
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_some_iff] at hl
  obtain ⟨h0, hl⟩ := hl
  let c := Nat.ofBits fun i : Fin B.length => B[i]
  have h1 : 2 ^ (B.length - 1) ≤ c := Nat.ge_two_pow_of_testBit (by simp [c, h0, hl])
  have h3 := (Nat.two_pow_pos _).trans_le h1
  have h5 : c.log2 + 1 = B.length := by
    have h4 : B.length - 1 + 1 = B.length := by omega
    rw [(Nat.log2_eq_iff h3.ne').2 ⟨h1, by rw [h4]; exact Nat.ofBits_lt_two_pow _⟩, h4]
  have h6 : (List.range B.length).map c.testBit = B :=
    List.ext_getElem (by simp) fun i _ hi => by simp [c, hi]
  refine ⟨c, ?_, h5.trans hn⟩
  simp only [partitionWeight, if_neg h3.ne', h5, h6, hs, hm]

theorem bound (l : List ℕ) (a : ℕ) (h : ∀ x ∈ l, 0 < x) :
    ∀ p ∈ l.scanl (fun p q => p + (q - 1)) a, p + l.length ≤ a + l.sum := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih =>
    rw [List.forall_mem_cons] at h
    have := List.length_le_sum_of_one_le l h.2
    simp only [List.scanl_cons, List.forall_mem_cons, List.length_cons, List.sum_cons]
    exact ⟨by omega, fun p hp => by have := ih (a + (b - 1)) h.2 p hp; omega⟩

theorem weight_bound (c : ℕ) : 4 * partitionWeight c ≤ (c.log2 + 2)^2 := by
  unfold partitionWeight
  split_ifs
  · simp
  dsimp only
  generalize e : (List.range (c.log2 + 1)).map c.testBit = B
  have hs : ((B.splitBy (· == ·)).map List.length).sum = c.log2 + 1 := by
    simp [← List.length_flatten, ← e]
  have hp : ∀ x ∈ (B.splitBy (· == ·)).map List.length, 0 < x := by
    simp only [List.forall_mem_map, List.length_pos_iff]
    exact fun _ => List.ne_nil_of_mem_splitBy
  split
  · simp
  next a l e =>
    rw [e, List.sum_cons] at hs
    rw [e, List.forall_mem_cons] at hp
    have h1 := List.sum_le_card_nsmul _ _ fun p h => Nat.le_sub_of_add_le (bound l a hp.2 p h)
    have h2 := List.length_le_sum_of_one_le l hp.2
    have h3 := four_mul_le_sq_add (l.length + 1) (a + l.sum - l.length)
    rw [List.length_scanl, smul_eq_mul] at h1
    rw [show l.length + 1 + (a + l.sum - l.length) = c.log2 + 2 by omega, mul_assoc] at h3
    omega

theorem witness (n : ℕ) :
    ∃ c, partitionWeight c = n + 1 ∧ c.log2 + 1 = Nat.sqrt (4 * n + 1) := by
  have h1 := Nat.sqrt_le (4 * n + 1)
  have h2 := Nat.lt_succ_sqrt (4 * n + 1)
  generalize Nat.sqrt (4 * n + 1) = L at h1 h2 ⊢
  obtain ⟨m, w, rfl, hm, hlo, hhi⟩ :
      ∃ m w, L = m + w ∧ w ≤ m + 2 ∧ m * w < n + 1 ∧ n + 1 ≤ m * w + w := by
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' L
    · obtain _ | k := k
      · simp at h2
      · exact ⟨k, k + 2, by omega, le_rfl, by nlinarith, by nlinarith⟩
    · exact ⟨k, k + 1, by omega, by omega, by nlinarith, by nlinarith⟩
  obtain ⟨t, ht, t0⟩ : ∃ t, n + 1 = m * w + t ∧ 0 < t := ⟨n + 1 - m * w, by omega, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, w = t + d := Nat.exists_eq_add_of_le (by omega)
  cases m with
  | zero =>
    obtain rfl : d = 0 := by nlinarith
    obtain ⟨c, hc, hl⟩ := code_for t [] (by simpa)
    exact ⟨c, by simpa [ht] using hc, by simpa using hl⟩
  | succ m =>
    have ones : ∀ k a, (List.replicate k 1).scanl (fun p q => p + (q - 1)) a = List.replicate (k + 1) a :=
      fun k a => by induction k <;> simp [List.replicate_succ, *]
    obtain ⟨c, hc, hl⟩ := code_for t ((d + 1) :: List.replicate m 1) (by simp [t0])
    refine ⟨c, hc.trans ?_, hl.trans ?_⟩
    · simp [ones, ht]; ring
    · simp; omega

theorem OMA.solution : type_of% @OMA.S_oeis_a227368.main := by
  intro n
  obtain ⟨c, hc, hl⟩ := witness n
  have hex : ∃ k, partitionWeight k = n + 1 := ⟨c, hc⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min hex hk, ?_⟩
  have h1 := Nat.log_mono_right (b := 2) (Nat.find_min' hex hc)
  have h2 := weight_bound (Nat.find hex)
  rw [Nat.find_spec hex] at h2
  simp only [Nat.log2_eq_log_two] at hl h2 ⊢
  have h3 : Nat.sqrt (4 * n + 1) < Nat.log 2 (Nat.find hex) + 2 := Nat.sqrt_lt'.2 (by omega)
  omega

end
