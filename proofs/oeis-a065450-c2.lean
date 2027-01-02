import OMAStatements.S_oeis_a065450_c2

namespace OMA.P_oeis_a065450_c2

open OMA.S_oeis_a065450_c2

private lemma reachableIn_bounds :
    ∀ n : ℕ, ∀ p : ℕ × ℕ, ReachableIn n p →
      p.1 ≤ 2 * n ∧ p.2 ≤ 2 * n ∧ p.1 + p.2 ≤ 3 * n ∧ (p.1 + p.2) % 2 = n % 2 := by
  intro n
  induction n with
  | zero =>
    rintro ⟨x, y⟩ h
    simp only [ReachableIn, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    omega
  | succ n ih =>
    rintro ⟨x, y⟩ ⟨⟨px, py⟩, hp, hmove⟩
    have hb := ih (px, py) hp
    unfold KnightMove at hmove
    dsimp at hb hmove ⊢
    omega

private lemma mem_reachableSet_iff :
    ∀ n : ℕ, ∀ q : ℕ × ℕ, q ∈ reachableSet n ↔ ReachableIn n q := by
  intro n
  induction n with
  | zero =>
    intro q
    simp [reachableSet, ReachableIn]
  | succ n ih =>
    intro q
    simp only [reachableSet, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range, ReachableIn]
    constructor
    · rintro ⟨p, hp, _, hmove⟩
      exact ⟨p, (ih p).mp hp, hmove⟩
    · rintro ⟨p, hp, hmove⟩
      have hb := reachableIn_bounds (n + 1) q ⟨p, hp, hmove⟩
      exact ⟨p, (ih p).mpr hp, ⟨by omega, by omega⟩, hmove⟩

private def poly (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (2 * n + 1)) ×ˢ (Finset.range (2 * n + 1))).filter
    fun p => p.1 + p.2 ≤ 3 * n ∧ (p.1 + p.2) % 2 = n % 2

private lemma poly_three_subset : poly 3 ⊆ reachableSet 3 := by
  decide

private lemma reachableIn_of_poly :
    ∀ n : ℕ, 3 ≤ n → ∀ x y : ℕ,
      x ≤ 2 * n → y ≤ 2 * n → x + y ≤ 3 * n → (x + y) % 2 = n % 2 →
      ReachableIn n (x, y) := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    intro x y hx hy hxy hpar
    by_cases hn3 : n < 3
    · have hn2 : n = 2 := by omega
      subst hn2
      have hmem : (x, y) ∈ poly 3 := by
        simp only [poly, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨by omega, by omega⟩, hxy, hpar⟩
      exact (mem_reachableSet_iff 3 (x, y)).mp (poly_three_subset hmem)
    · have hn' : 3 ≤ n := by omega
      by_cases h1 : 2 ≤ x ∧ 1 ≤ y ∧ y ≤ 2 * n + 1
      · refine ⟨(x - 2, y - 1), ih hn' (x - 2) (y - 1) (by omega) (by omega) (by omega) (by omega), ?_⟩
        right; exact ⟨Or.inl (by omega), Or.inl (by omega)⟩
      · by_cases h2 : 1 ≤ x ∧ 2 ≤ y ∧ x ≤ 2 * n + 1
        · refine ⟨(x - 1, y - 2), ih hn' (x - 1) (y - 2) (by omega) (by omega) (by omega) (by omega), ?_⟩
          left; exact ⟨Or.inl (by omega), Or.inl (by omega)⟩
        · by_cases h3 : 2 ≤ x ∧ y = 0
          · refine ⟨(x - 2, 1), ih hn' (x - 2) 1 (by omega) (by omega) (by omega) (by omega), ?_⟩
            right; exact ⟨Or.inl (by omega), Or.inr (by omega)⟩
          · by_cases h4 : x = 0 ∧ 2 ≤ y
            · refine ⟨(1, y - 2), ih hn' 1 (y - 2) (by omega) (by omega) (by omega) (by omega), ?_⟩
              left; exact ⟨Or.inr (by omega), Or.inl (by omega)⟩
            · refine ⟨(x + 2, y + 1), ih hn' (x + 2) (y + 1) (by omega) (by omega) (by omega) (by omega), ?_⟩
              right; exact ⟨Or.inr (by omega), Or.inr (by omega)⟩

private lemma reachableIn_iff (n : ℕ) (hn : 3 ≤ n) (x y : ℕ) :
    ReachableIn n (x, y) ↔ x ≤ 2 * n ∧ y ≤ 2 * n ∧ x + y ≤ 3 * n ∧ (x + y) % 2 = n % 2 :=
  ⟨fun h => reachableIn_bounds n (x, y) h,
   fun ⟨hx, hy, hxy, hpar⟩ => reachableIn_of_poly n hn x y hx hy hxy hpar⟩

private lemma reachableSet_eq_poly (n : ℕ) (hn : 3 ≤ n) : reachableSet n = poly n := by
  ext ⟨x, y⟩
  rw [mem_reachableSet_iff, reachableIn_iff n hn]
  simp only [poly, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

private lemma card_parity_range (m p : ℕ) :
    ((Finset.range (m + 1)).filter fun y => y % 2 = p % 2).card =
      if m % 2 = p % 2 then m / 2 + 1 else (m + 1) / 2 := by
  induction m with
  | zero =>
    by_cases hp : p % 2 = 0
    · simp [Finset.range_one, hp]; decide
    · have hp1 : p % 2 = 1 := by omega
      simp [Finset.range_one, hp1]
  | succ m ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases h : (m + 1) % 2 = p % 2
    · rw [if_pos h, Finset.card_insert_of_notMem (by simp), ih, if_pos h, if_neg (by omega)]
    · rw [if_neg h, ih, if_neg h, if_pos (by omega)]
      omega

private lemma card_poly (n : ℕ) : (poly n).card = partialSum n := by
  have hrow : ∀ x : ℕ, x ≤ 2 * n →
      ((Finset.range (2 * n + 1)).filter fun y => x + y ≤ 3 * n ∧ (x + y) % 2 = n % 2).card =
        let m := min (2 * n) (3 * n - x)
        if (x + m) % 2 = n % 2 then m / 2 + 1 else (m + 1) / 2 := by
    intro x hx
    set m := min (2 * n) (3 * n - x)
    have hset : ((Finset.range (2 * n + 1)).filter fun y => x + y ≤ 3 * n ∧ (x + y) % 2 = n % 2) =
        (Finset.range (m + 1)).filter fun y => y % 2 = (n + x) % 2 := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_range, m]
      omega
    rw [hset, card_parity_range]
    dsimp only
    split_ifs <;> omega
  have hsum : (poly n).card =
      ∑ x ∈ Finset.range (2 * n + 1),
        let m := min (2 * n) (3 * n - x)
        if (x + m) % 2 = n % 2 then m / 2 + 1 else (m + 1) / 2 := by
    unfold poly
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mem_range] at hx
    rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
    exact hrow x (by omega)
  rw [hsum]
  have hsplit : ∑ x ∈ Finset.range (2 * n + 1),
      (let m := min (2 * n) (3 * n - x)
       if (x + m) % 2 = n % 2 then m / 2 + 1 else (m + 1) / 2) =
      (∑ x ∈ Finset.range (n + 1), if x % 2 = n % 2 then n + 1 else n) +
      (∑ k ∈ Finset.range n, ((2 * n - 1 - k) / 2 + 1)) := by
    have hrange : Finset.range (2 * n + 1) =
        Finset.range (n + 1) ∪ (Finset.range n).image (fun k => n + 1 + k) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_image]
      constructor
      · intro hx
        by_cases h : x < n + 1
        · exact Or.inl h
        · exact Or.inr ⟨x - (n + 1), by omega, by omega⟩
      · rintro (hx | ⟨k, hk, rfl⟩) <;> omega
    rw [hrange, Finset.sum_union, Finset.sum_image]
    · congr 1
      · refine Finset.sum_congr rfl fun x hx => ?_
        rw [Finset.mem_range] at hx
        have hmin : min (2 * n) (3 * n - x) = 2 * n := by omega
        dsimp only
        rw [hmin]
        split_ifs <;> omega
      · refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_range] at hk
        have hmin : min (2 * n) (3 * n - (n + 1 + k)) = 2 * n - 1 - k := by omega
        dsimp only
        rw [hmin]
        rw [if_pos (by omega)]
    · intro a _ b _ h; dsimp at h; omega
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_range] at hx1
      rw [Finset.mem_image] at hx2
      rcases hx2 with ⟨k, _, rfl⟩
      omega
  rw [hsplit]
  have h1 : ∀ m : ℕ,
      (∑ x ∈ Finset.range (m + 1), if x % 2 = m % 2 then m + 1 else m) =
        m * (m + 1) + m / 2 + 1 := by
    intro m
    induction m with
    | zero => decide
    | succ m ih =>
      have hrewrite :
          (∑ x ∈ Finset.range (m + 2), if x % 2 = (m + 1) % 2 then m + 2 else m + 1) =
          (∑ x ∈ Finset.range (m + 1), if x % 2 = (m + 1) % 2 then m + 2 else m + 1) + (m + 2) := by
        rw [Finset.sum_range_succ, if_pos rfl]
      rw [hrewrite]
      have hpair :
          (∑ x ∈ Finset.range (m + 1), if x % 2 = (m + 1) % 2 then m + 2 else m + 1) +
          (∑ x ∈ Finset.range (m + 1), if x % 2 = m % 2 then m + 1 else m) =
          (m + 1) * (2 * m + 2) := by
        rw [← Finset.sum_add_distrib]
        have hterm : ∀ x ∈ Finset.range (m + 1),
            (if x % 2 = (m + 1) % 2 then m + 2 else m + 1) +
            (if x % 2 = m % 2 then m + 1 else m) = 2 * m + 2 := by
          intro x _
          split_ifs <;> omega
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul]
      have ha : (m + 1) * (2 * m + 2) = 2 * (m * (m + 1)) + 2 * m + 2 := by ring
      have hb : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * m + 2 := by ring
      omega
  have h2 : ∀ m : ℕ,
      (∑ k ∈ Finset.range m, ((2 * m - 1 - k) / 2 + 1)) =
        (3 * m * m + 2 * m + (m % 2)) / 4 := by
    intro m
    induction m with
    | zero => decide
    | succ m ih =>
      have hshift :
          (∑ k ∈ Finset.range (m + 1), ((2 * (m + 1) - 1 - k) / 2 + 1)) =
          (∑ k ∈ Finset.range m, ((2 * m - 1 - k) / 2 + 1)) + m + ((m + 1) / 2 + 1) := by
        rw [Finset.sum_range_succ]
        have hstep :
            (∑ k ∈ Finset.range m, ((2 * (m + 1) - 1 - k) / 2 + 1)) =
            (∑ k ∈ Finset.range m, ((2 * m - 1 - k) / 2 + 1)) + m := by
          have : ∀ k ∈ Finset.range m,
              (2 * (m + 1) - 1 - k) / 2 + 1 = ((2 * m - 1 - k) / 2 + 1) + 1 := by
            intro k hk; rw [Finset.mem_range] at hk; omega
          rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_range, smul_eq_mul, mul_one]
        rw [hstep]
        have hlast : 2 * (m + 1) - 1 - m = m + 1 := by omega
        rw [hlast]
      rw [hshift, ih]
      have hmod : m % 2 = 0 ∨ m % 2 = 1 := by omega
      rcases hmod with hm | hm
      · obtain ⟨q, rfl⟩ : ∃ q, m = 2 * q := ⟨m / 2, by omega⟩
        have hnum1 : 3 * (2 * q) * (2 * q) + 2 * (2 * q) + (2 * q) % 2 = 4 * (3 * q * q + q) := by
          have : (2 * q) % 2 = 0 := by omega
          rw [this]; ring
        have hnum2 : 3 * (2 * q + 1) * (2 * q + 1) + 2 * (2 * q + 1) + (2 * q + 1) % 2 =
            4 * (3 * q * q + 4 * q + 1) + 2 := by
          have : (2 * q + 1) % 2 = 1 := by omega
          rw [this]; ring
        rw [hnum1, hnum2]
        omega
      · obtain ⟨q, rfl⟩ : ∃ q, m = 2 * q + 1 := ⟨m / 2, by omega⟩
        have hnum1 : 3 * (2 * q + 1) * (2 * q + 1) + 2 * (2 * q + 1) + (2 * q + 1) % 2 =
            4 * (3 * q * q + 4 * q + 1) + 2 := by
          have : (2 * q + 1) % 2 = 1 := by omega
          rw [this]; ring
        have hnum2 : 3 * (2 * q + 1 + 1) * (2 * q + 1 + 1) + 2 * (2 * q + 1 + 1) + (2 * q + 1 + 1) % 2 =
            4 * (3 * q * q + 7 * q + 4) := by
          have : (2 * q + 1 + 1) % 2 = 0 := by omega
          rw [this]; ring
        rw [hnum1, hnum2]
        omega
  have h3 : ∀ m : ℕ,
      partialSum m = m * (m + 1) + m / 2 + 1 + (3 * m * m + 2 * m + (m % 2)) / 4 := by
    intro m
    induction m with
    | zero => decide
    | succ m ih =>
      unfold partialSum at ih ⊢
      rw [Finset.sum_range_succ, ih]
      unfold residue
      have hmod : m % 2 = 0 ∨ m % 2 = 1 := by omega
      rcases hmod with hm | hm
      · obtain ⟨q, rfl⟩ : ∃ q, m = 2 * q := ⟨m / 2, by omega⟩
        have hnum1 : 3 * (2 * q) * (2 * q) + 2 * (2 * q) + (2 * q) % 2 = 4 * (3 * q * q + q) := by
          have : (2 * q) % 2 = 0 := by omega
          rw [this]; ring
        have hnum2 : 3 * (2 * q + 1) * (2 * q + 1) + 2 * (2 * q + 1) + (2 * q + 1) % 2 =
            4 * (3 * q * q + 4 * q + 1) + 2 := by
          have : (2 * q + 1) % 2 = 1 := by omega
          rw [this]; ring
        have hmul1 : 2 * q * (2 * q + 1) = 4 * q * q + 2 * q := by ring
        have hmul2 : (2 * q + 1) * (2 * q + 1 + 1) = 4 * q * q + 6 * q + 2 := by ring
        rw [hnum1, hnum2, hmul1, hmul2, if_neg (by omega)]
        omega
      · obtain ⟨q, rfl⟩ : ∃ q, m = 2 * q + 1 := ⟨m / 2, by omega⟩
        have hnum1 : 3 * (2 * q + 1) * (2 * q + 1) + 2 * (2 * q + 1) + (2 * q + 1) % 2 =
            4 * (3 * q * q + 4 * q + 1) + 2 := by
          have : (2 * q + 1) % 2 = 1 := by omega
          rw [this]; ring
        have hnum2 : 3 * (2 * q + 1 + 1) * (2 * q + 1 + 1) + 2 * (2 * q + 1 + 1) + (2 * q + 1 + 1) % 2 =
            4 * (3 * q * q + 7 * q + 4) := by
          have : (2 * q + 1 + 1) % 2 = 0 := by omega
          rw [this]; ring
        have hmul1 : (2 * q + 1) * (2 * q + 1 + 1) = 4 * q * q + 6 * q + 2 := by ring
        have hmul2 : (2 * q + 1 + 1) * (2 * q + 1 + 1 + 1) = 4 * q * q + 10 * q + 6 := by ring
        rw [hnum1, hnum2, hmul1, hmul2, if_pos (by omega)]
        omega
  rw [h1 n, h2 n, h3 n]

private lemma reachable_eq_partialSum (n : ℕ) (hn : 3 ≤ n) :
    reachable n = partialSum n := by
  rw [reachable, reachableSet_eq_poly n hn, card_poly]

end OMA.P_oeis_a065450_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a065450_c2.main :=
  ⟨OMA.P_oeis_a065450_c2.mem_reachableSet_iff,
   OMA.P_oeis_a065450_c2.reachableIn_iff,
   OMA.P_oeis_a065450_c2.reachable_eq_partialSum⟩
