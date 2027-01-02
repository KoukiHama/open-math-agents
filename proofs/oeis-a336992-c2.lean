import OMAStatements.S_oeis_a336992_c2

open OMA.S_oeis_a336992_c2

private theorem leastMissing {s : Set ℕ} {m : ℕ}
    (hm : m ∉ s) (hl : ∀ k < m, k ∈ s) : sInf sᶜ = m := by
  apply le_antisymm (Nat.sInf_le hm)
  have hs : sInf sᶜ ∉ s := Nat.sInf_mem (s := sᶜ) ⟨m, hm⟩
  exact Nat.le_of_not_gt (fun h => hs (hl _ h))

private theorem orbitStart (m : ℕ) : m ∈ orbit m :=
  ⟨0, rfl⟩

private theorem orbitStep {m x : ℕ} (hx : x ∈ orbit m) : T x ∈ orbit m := by
  obtain ⟨k, rfl⟩ := hx
  exact ⟨k + 1, Function.iterate_succ_apply' T k m⟩

private theorem initialSegment (n : ℕ) : Set.Iio n ⊆ A n := by
  induction n with
  | zero =>
    intro x hx
    exact (Nat.not_lt_zero x hx).elim
  | succ n ih =>
    intro x hx
    change x < n + 1 at hx
    change x ∈ A n ∪ orbit (sInf (A n)ᶜ)
    by_cases h : x < n
    · exact Or.inl (ih h)
    have he : x = n := by omega
    subst x
    by_cases hn : n ∈ A n
    · exact Or.inl hn
    · exact Or.inr (by rw [leastMissing hn (fun k hk => ih hk)]; exact orbitStart n)

private theorem closedA (n : ℕ) : ∀ {x}, x ∈ A n → T x ∈ A n := by
  induction n with
  | zero => intro x hx; exact hx.elim
  | succ n ih =>
    intro x hx
    change x ∈ A n ∪ orbit (sInf (A n)ᶜ) at hx
    exact hx.elim (fun h => Or.inl (ih h)) (fun h => Or.inr (orbitStep h))

private theorem boundStep {b x : ℕ} (h : x % 3 = 0 → x ≤ b) :
    T x % 3 = 0 → T x ≤ b := by
  unfold T
  split
  · intro hm
    have hx : x % 3 = 0 := by omega
    have hb := h hx
    omega
  · omega

private theorem orbitBound {m x : ℕ} (hx : x ∈ orbit m) :
    x % 3 = 0 → x ≤ m := by
  obtain ⟨k, rfl⟩ := hx
  induction k with
  | zero => simp
  | succ k ih =>
    change T^[k + 1] m % 3 = 0 → T^[k + 1] m ≤ m
    rw [Function.iterate_succ_apply']
    exact boundStep ih

private theorem boundA (n : ℕ) : ∃ b : ℕ, ∀ x ∈ A n, x % 3 = 0 → x ≤ b := by
  induction n with
  | zero => exact ⟨0, fun _ h => h.elim⟩
  | succ n ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨max b (sInf (A n)ᶜ), ?_⟩
    intro x hx hm
    change x ∈ A n ∪ orbit (sInf (A n)ᶜ) at hx
    exact hx.elim (fun h => (hb x h hm).trans (le_max_left ..))
      (fun h => (orbitBound h hm).trans (le_max_right ..))

private theorem finiteA {n : ℕ} (hg : (gaps n).Finite) : (A n).Finite := by
  by_contra hi
  obtain ⟨g, hg⟩ := hg.bddAbove
  obtain ⟨b, hb⟩ := boundA n
  have beyond (k : ℕ) : ∃ x ∈ A n, k < x := by
    by_contra! h
    exact hi ((Set.finite_Iic k).subset h)
  obtain ⟨x, hx, hxg⟩ := beyond (max g b)
  have tail (d : ℕ) : x + d ∈ A n := by
    induction d with
    | zero => simpa using hx
    | succ d ih =>
      by_contra hn
      have hh : x + d ∈ gaps n :=
        ⟨ih, hn, beyond (x + d)⟩
      have h := hg hh
      omega
  have hx' := tail (2 * x)
  have h := hb (x + 2 * x) hx' (by omega)
  omega

private theorem orbitCalc (m : ℕ) (s : Finset ℕ) (hm : m ∈ s)
    (hs : ∀ x ∈ s, T x ∈ s)
    (hr : ∀ x ∈ s, ∃ k : Fin 9, T^[k.val] m = x) : orbit m = (s : Set ℕ) := by
  ext x
  constructor
  · rintro ⟨k, rfl⟩
    change T^[k] m ∈ s
    induction k with
    | zero => exact hm
    | succ k ih => rw [Function.iterate_succ_apply']; exact hs _ ih
  · intro hx
    obtain ⟨k, hk⟩ := hr x hx
    exact ⟨k.val, hk⟩

private theorem countThree : a 3 = 3 := by
  have h0 : orbit 0 = (({0} : Finset ℕ) : Set ℕ) :=
    orbitCalc 0 {0} (by decide) (by decide) (by decide)
  have h1 : orbit 1 = (({1, 2, 4} : Finset ℕ) : Set ℕ) :=
    orbitCalc 1 {1, 2, 4} (by decide) (by decide) (by decide)
  have h3 : orbit 3 = (({1, 2, 3, 4, 5, 8, 10, 16} : Finset ℕ) : Set ℕ) :=
    orbitCalc 3 {1, 2, 3, 4, 5, 8, 10, 16} (by decide) (by decide) (by decide)
  have hm0 : sInf (A 0)ᶜ = 0 :=
    leastMissing (by simp [A]) (fun k hk => (Nat.not_lt_zero k hk).elim)
  have hA1 : A 1 = (({0} : Finset ℕ) : Set ℕ) := by
    change ∅ ∪ orbit (sInf (A 0)ᶜ) = _
    rw [hm0, h0, Set.empty_union]
  have hm1 : sInf (A 1)ᶜ = 1 := by
    apply leastMissing
    · rw [hA1]; decide
    · intro k hk
      rw [hA1]
      have : k = 0 := by omega
      subst k
      decide
  have hA2 : A 2 = (({0, 1, 2, 4} : Finset ℕ) : Set ℕ) := by
    change A 1 ∪ orbit (sInf (A 1)ᶜ) = _
    rw [hm1, h1, hA1]
    ext x
    simp
    omega
  have hm2 : sInf (A 2)ᶜ = 3 := by
    apply leastMissing
    · rw [hA2]; decide
    · intro k hk
      rw [hA2]
      simp
      omega
  have hA3 : A 3 = (({0, 1, 2, 3, 4, 5, 8, 10, 16} : Finset ℕ) : Set ℕ) := by
    change A 2 ∪ orbit (sInf (A 2)ᶜ) = _
    rw [hm2, h3, hA2]
    ext x
    simp
    omega
  have hg : gaps 3 = (({5, 8, 10} : Finset ℕ) : Set ℕ) := by
    ext x
    simp only [gaps, Set.mem_setOf_eq, hA3, Finset.mem_coe,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, hn, y, hy, hxy⟩
      omega
    · intro hx
      exact ⟨by omega, by omega, 16, by omega, by omega⟩
  rw [a, hg, Set.ncard_coe_finset]
  decide

theorem OMA.solution : type_of% @OMA.S_oeis_a336992_c2.main := by
  refine ⟨initialSegment, ⟨?_, ?_⟩, countThree⟩
  · intro hg m
    apply (finiteA (hg (m + 1))).subset
    rintro x ⟨k, rfl⟩
    induction k with
    | zero => exact initialSegment (m + 1) (show m < m + 1 by omega)
    | succ k ih =>
      change T^[k + 1] m ∈ A (m + 1)
      rw [Function.iterate_succ_apply']
      exact closedA (m + 1) ih
  · intro ho n
    have hf (k : ℕ) : (A k).Finite := by
      induction k with
      | zero => exact Set.finite_empty
      | succ k ih => exact ih.union (ho _)
    exact (hf n).subset (fun _ hx => hx.1)
