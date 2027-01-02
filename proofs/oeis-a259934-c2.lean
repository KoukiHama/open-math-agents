import OMAStatements.S_oeis_a259934_c2

open OMA.S_oeis_a259934_c2

private theorem divisor_parts (n : ℕ) (hn : n ≠ 0) :
    ∃ l e : Finset ℕ,
      d n = 2 * l.card + e.card ∧
      (∀ i ∈ l, i ≠ 0 ∧ i * i < n) ∧
      (∀ i, i ∈ e ↔ i * i = n) := by
  let l := (Nat.divisors n).filter fun i => i < n / i
  let g := (Nat.divisors n).filter fun i => n / i < i
  let e := (Nat.divisors n).filter fun i => i = n / i
  have parts {i : ℕ} (hi : i ∈ Nat.divisors n) :
      i ≠ 0 ∧ n / i ≠ 0 ∧ i * (n / i) = n ∧
      n / i ∈ Nat.divisors n ∧ n / (n / i) = i := by
    have hd := (Nat.mem_divisors.mp hi).1
    have hp : i * (n / i) = n := Nat.mul_div_cancel' hd
    have hq : n / i ≠ 0 := by
      intro hz
      exact hn (by simpa [hz] using hp.symm)
    have hi0 : i ≠ 0 := by
      intro hz
      exact hn (by simpa [hz] using hp.symm)
    have hqd : n / i ∣ n := ⟨i, by rw [mul_comm, hp]⟩
    refine ⟨hi0, hq, hp, Nat.mem_divisors.mpr ⟨hqd, hn⟩, ?_⟩
    apply mul_left_cancel₀ hq
    rw [Nat.mul_div_cancel' hqd, mul_comm, hp]
  have hcard : l.card = g.card := by
    apply Finset.card_bij (fun i _ => n / i)
    · intro i hi
      have h := Finset.mem_filter.mp hi
      have p := parts h.1
      exact Finset.mem_filter.mpr ⟨p.2.2.2.1, by rw [p.2.2.2.2]; exact h.2⟩
    · intro i hi j hj hij
      have pi := parts (Finset.mem_filter.mp hi).1
      have pj := parts (Finset.mem_filter.mp hj).1
      rw [← pi.2.2.2.2, ← pj.2.2.2.2, hij]
    · intro j hj
      have h := Finset.mem_filter.mp hj
      have p := parts h.1
      exact ⟨n / j, Finset.mem_filter.mpr ⟨p.2.2.2.1, by rw [p.2.2.2.2]; exact h.2⟩,
        p.2.2.2.2⟩
  have hlg : Disjoint l g := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi hj
    exact (Nat.not_lt_of_ge (Finset.mem_filter.mp hj).2.le) (Finset.mem_filter.mp hi).2
  have hlge : Disjoint (l ∪ g) e := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi he
    have h := (Finset.mem_filter.mp he).2
    rcases Finset.mem_union.mp hi with hi | hi
    · have hh := (Finset.mem_filter.mp hi).2
      omega
    · have hh := (Finset.mem_filter.mp hi).2
      omega
  have hu : l ∪ g ∪ e = Nat.divisors n := by
    ext i
    simp only [Finset.mem_union, l, g, e, Finset.mem_filter]
    constructor
    · tauto
    · intro hi
      rcases lt_trichotomy i (n / i) with h | h | h
      · exact Or.inl (Or.inl ⟨hi, h⟩)
      · exact Or.inr ⟨hi, h⟩
      · exact Or.inl (Or.inr ⟨hi, h⟩)
  refine ⟨l, e, ?_, ?_, ?_⟩
  · unfold d
    rw [← hu, Finset.card_union_of_disjoint hlge, Finset.card_union_of_disjoint hlg, ← hcard]
    omega
  · intro i hi
    have h := Finset.mem_filter.mp hi
    have p := parts h.1
    refine ⟨p.1, ?_⟩
    rw [← p.2.2.1]
    exact Nat.mul_lt_mul_of_pos_left h.2 (Nat.pos_of_ne_zero p.1)
  · intro i
    simp only [e, Finset.mem_filter]
    · constructor
      · rintro ⟨hi, h⟩
        nth_rw 2 [h]
        exact (parts hi).2.2.1
      · intro h
        have hi : i ∈ Nat.divisors n := Nat.mem_divisors.mpr ⟨⟨i, h.symm⟩, hn⟩
        refine ⟨hi, ?_⟩
        apply mul_left_cancel₀ (parts hi).1
        exact h.trans (parts hi).2.2.1.symm

private theorem square_count (k : ℕ) (hk : 1 ≤ k) :
    Odd (d (k ^ 2)) ∧ d (k ^ 2) ≤ 2 * k - 1 := by
  obtain ⟨l, e, hc, hl, he⟩ := divisor_parts (k ^ 2) (by positivity)
  have heq : e = {k} := by
    ext i
    rw [he, Finset.mem_singleton, pow_two]
    constructor
    · intro h
      nlinarith
    · rintro rfl
      rfl
  have hsub : l ⊆ Finset.Ico 1 k := by
    intro i hi
    have ⟨hpos, hs⟩ := hl i hi
    rw [pow_two] at hs
    rw [Finset.mem_Ico]
    constructor
    · omega
    · by_contra! hg
      exact (Nat.not_lt_of_ge (Nat.mul_le_mul hg hg)) hs
  have hb := Finset.card_le_card hsub
  rw [Nat.card_Ico] at hb
  rw [heq, Finset.card_singleton] at hc
  exact ⟨⟨l.card, hc⟩, by omega⟩

private theorem nonsquare_count (n : ℕ) (hn : n ≠ 0)
    (hs : ∀ k : ℕ, k ^ 2 ≠ n) : Even (d n) := by
  obtain ⟨l, e, hc, _, he⟩ := divisor_parts n hn
  have hempty : e = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    exact hs i (by simpa [pow_two] using (he i).mp hi)
  rw [hempty, Finset.card_empty] at hc
  exact ⟨l.card, by omega⟩

private theorem double_count (k : ℕ) (hk : Odd k) : d (2 * k) = 2 * d k := by
  unfold d
  have h : Nat.Coprime 2 k := Nat.coprime_two_left.mpr hk
  rw [Nat.Coprime.divisors_mul h, Finset.card_map, Finset.card_attach, Finset.card_product]
  rw [Nat.Prime.divisors Nat.prime_two]
  have hcard : ({1, 2} : Finset ℕ).card = 2 := by decide
  rw [hcard]

theorem OMA.solution : type_of% @OMA.S_oeis_a259934_c2.main := by
  have first (k : ℕ) (hk : 1 ≤ k) : d (k ^ 2 + d (k ^ 2)) ≠ d (k ^ 2) := by
    obtain ⟨⟨a, ha⟩, hb⟩ := square_count k hk
    have hlow : k ^ 2 < k ^ 2 + d (k ^ 2) := by omega
    have hhigh : k ^ 2 + d (k ^ 2) < (k + 1) ^ 2 := by
      have hexpand : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
      omega
    have hs (i : ℕ) : i ^ 2 ≠ k ^ 2 + d (k ^ 2) := by
      intro h
      rcases le_or_gt i k with hi | hi
      · exact (not_lt_of_ge (Nat.pow_le_pow_left hi 2)) (by rwa [h])
      · have hh := Nat.pow_le_pow_left (show k + 1 ≤ i by omega) 2
        omega
    obtain ⟨b, hb⟩ := nonsquare_count _ (by omega) hs
    omega
  refine ⟨first, ?_⟩
  intro k hk he
  have hk0 : k ≠ 0 := by obtain ⟨a, ha⟩ := hk; omega
  have hs (i : ℕ) : i ^ 2 ≠ k := by
    intro h
    have hi : 1 ≤ i := by
      by_contra! hz
      have : i = 0 := by omega
      subst i
      simp_all
    exact first i hi (by simpa only [h] using he)
  have hodd : Odd (k + d k) := hk.add_even (nonsquare_count k hk0 hs)
  have hd := double_count k hk
  rw [hd, ← mul_add, double_count _ hodd, he]
