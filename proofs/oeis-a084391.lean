import OMAStatements.S_oeis_a084391

-- Problem: A084391: For n>3, a(n) = smallest number divisible by exactly n-2 previous terms; a(n)=n for n<=3.
-- Upstream: formal-conjectures statements/oeis-a084391.lean:0 (declaration OMA.S_oeis_a084391.main)
-- Credit: @timlantin (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
--
-- Proof idea. Put u = 6^k and N = 4k + 4. By induction on k: a(N) = 4u, every earlier term
-- divides 6u and is smaller than 4u, and some earlier term equals 3u. This forces
-- a(N+1..N+4) = 6u, 18u, 12u, 24u. A candidate m for a later term misses exactly one previous
-- term, so of any two previous terms it is divisible by at least one; being new, it is at least
-- twice that term. Hence two previous terms that are at least half the claimed value rule out
-- every smaller m. Only a(N+2) = 18u needs more: there 6u divides m, so m = 12u, which every
-- previous term divides. So a(n+4) = 6 a(n) for n >= 4, and the g.f. identity follows by
-- comparing coefficients.

namespace OMA.P084391
open OMA.S_oeis_a084391

lemma card_iff (n : ℕ) (hn : 2 ≤ n) (f : ℕ → ℕ) (m : ℕ) :
    (Finset.univ.filter (fun i : Fin n => 1 ≤ i.1 ∧ f i.1 ∣ m)).card = n - 2 ↔
      ∃ i0, 1 ≤ i0 ∧ i0 < n ∧ ¬ f i0 ∣ m ∧ ∀ i, 1 ≤ i → i < n → i ≠ i0 → f i ∣ m := by
  have e1 : (Finset.univ.filter (fun i : Fin n => 1 ≤ i.1 ∧ f i.1 ∣ m)).card
      = ((Finset.Ico 1 n).filter (f · ∣ m)).card :=
    Finset.card_nbij Fin.val (by simp [Set.MapsTo]) Fin.val_injective.injOn fun b hb => by
      simp at hb
      exact ⟨⟨b, hb.1.2⟩, by simp [hb], rfl⟩
  have e2 := Finset.card_filter_add_card_filter_not (s := Finset.Ico 1 n) (f · ∣ m)
  rw [Nat.card_Ico] at e2
  rw [e1]
  trans ((Finset.Ico 1 n).filter (¬ f · ∣ m)).card = 1
  · omega
  rw [Finset.card_eq_one]
  refine exists_congr fun i0 => ?_
  simp only [Finset.eq_singleton_iff_unique_mem, Finset.mem_filter, Finset.mem_Ico]
  grind

lemma a_small (n : ℕ) (h : n ≤ 3) : a n = n := by
  rw [a.eq_1, if_pos h]

/-- Criterion for the value of `a n`, `n > 3`; `i0` is the previous term not dividing `T`. -/
lemma a_eq (n T i0 : ℕ) (h : 3 < n ∧ 0 < T ∧ 1 ≤ i0 ∧ i0 < n) (hnd : ¬ a i0 ∣ T)
    (H : ∀ i, 1 ≤ i → i < n → i ≠ i0 → a i ∣ T ∧ a i < T)
    (hmin : ∀ m, 0 < m → m < T → (∀ i, 1 ≤ i → i < n → a i ∣ m → 2 * a i ≤ m) →
      (∀ i j, 1 ≤ i → i < n → 1 ≤ j → j < n → i ≠ j → a i ∣ m ∨ a j ∣ m) →
      ∀ i, 1 ≤ i → i < n → a i ∣ m) : a n = T := by
  obtain ⟨hn, hT, h0, h0'⟩ := h
  rw [a.eq_1, if_neg (by omega)]
  refine IsLeast.csInf_eq ⟨⟨hT, fun i hi e => ?_, (card_iff n (by omega) a T).2
      ⟨i0, h0, h0', hnd, fun i h1 h2 h3 => (H i h1 h2 h3).1⟩⟩,
    fun m ⟨hm, h1, h2⟩ => le_of_not_gt fun hlt => ?_⟩
  · exact (H i hi i.2 fun h => hnd (by simp [← h, e])).2.ne e
  obtain ⟨k, c1, c2, c3, c4⟩ := (card_iff n (by omega) a m).1 h2
  refine c3 (hmin m hm hlt (fun i hi hi' h => not_lt.1 fun l => h1 ⟨i, hi'⟩ hi
      (Nat.eq_of_dvd_of_lt_two_mul hm.ne' h l).symm) (fun i j hi hi' hj hj' hij => ?_) k c1 c2)
  by_cases h : i = k
  exacts [.inr (c4 j hj hj' (h ▸ hij.symm)), .inl (c4 i hi hi' h)]

lemma a_four : a 4 = 4 := by
  have := a_small 2 (by omega)
  have := a_small 3 le_rfl
  refine a_eq 4 4 3 (by omega) (by rw [this]; omega) (fun i _ _ _ => ?_) fun m _ _ h2 hp => ?_
  · rw [a_small i (by omega)]
    interval_cases i <;> omega
  rcases hp 2 3 (by omega) (by omega) (by omega) (by omega) (by omega) with h | h <;>
    have := h2 _ (by omega) (by omega) h <;> omega

lemma step (N u : ℕ) (hN : 4 ≤ N) (hu : 0 < u) (hN4 : a N = 4 * u)
    (hprev : ∀ i, 1 ≤ i → i < N → a i ∣ 6 * u ∧ a i < 4 * u)
    (hj : ∃ j, 1 ≤ j ∧ j < N ∧ a j = 3 * u) :
    a (N + 1) = 6 * u ∧ a (N + 2) = 18 * u ∧ a (N + 3) = 12 * u ∧ a (N + 4) = 24 * u := by
  obtain ⟨j, hj1, hj2, hj3⟩ := hj
  have nd : ∀ c t : ℕ, ¬ c ∣ t → ¬ c * u ∣ t * u := fun c t h => mt (Nat.dvd_of_mul_dvd_mul_right hu) h
  have A1 : a (N + 1) = 6 * u := by
    refine a_eq _ _ N (by omega) (by rw [hN4]; exact nd 4 6 (by omega)) (fun i hi _ _ => ?_)
      fun m _ _ h2 hp => ?_
    · obtain ⟨d, l⟩ := hprev i hi (by omega)
      exact ⟨d, by omega⟩
    rcases hp j N hj1 (by omega) (by omega) (by omega) (by omega) with h | h <;>
      have := h2 _ (by omega) (by omega) h <;> omega
  have base : ∀ i, 1 ≤ i → i < N + 2 → i ≠ N → a i ∣ 6 * u ∧ a i ≤ 6 * u := fun i hi _ _ => by
    rcases (by omega : i < N ∨ i = N + 1) with h | h
    · obtain ⟨d, l⟩ := hprev i hi h
      exact ⟨d, by omega⟩
    · rw [h, A1]
      exact ⟨dvd_rfl, le_rfl⟩
  have all12 : ∀ i, 1 ≤ i → i < N + 2 → a i ∣ 12 * u ∧ a i ≤ 6 * u := fun i hi h => by
    by_cases e : i = N
    · rw [e, hN4]
      exact ⟨⟨3, by ring⟩, by omega⟩
    · exact (base i hi h e).imp_left (·.trans ⟨2, by ring⟩)
  have A2 : a (N + 2) = 18 * u := by
    refine a_eq _ _ N (by omega) (by rw [hN4]; exact nd 4 18 (by omega)) (fun i hi h e => ?_)
      fun m hm _ h2 hp => ?_
    · have := base i hi h e
      exact ⟨this.1.trans ⟨3, by ring⟩, by omega⟩
    have h6 : 6 * u ∣ m := by
      rcases hp (N + 1) N (by omega) (by omega) (by omega) (by omega) (by omega) with h | h
      · rwa [A1] at h
      rcases hp (N + 1) j (by omega) (by omega) hj1 (by omega) (by omega) with h' | h'
      · rwa [A1] at h'
      rw [hN4] at h
      rw [hj3] at h'
      have := Nat.lcm_dvd h' h
      rw [Nat.lcm_mul_right] at this
      exact (Nat.mul_dvd_mul_right (by decide) u).trans this
    have := h2 (N + 1) (by omega) (by omega) (by rwa [A1])
    obtain ⟨c, rfl⟩ := h6
    have : c < 3 := Nat.lt_of_mul_lt_mul_left (a := 6 * u) (by omega)
    interval_cases c <;> first | omega | exact fun i hi h => (all12 i hi h).1.trans ⟨1, by ring⟩
  have A3 : a (N + 3) = 12 * u := by
    refine a_eq _ _ (N + 2) (by omega) (by rw [A2]; exact nd 18 12 (by omega)) (fun i hi _ _ => ?_)
      fun m _ _ h2 hp => ?_
    · have := all12 i hi (by omega)
      exact ⟨this.1, by omega⟩
    rcases hp (N + 1) (N + 2) (by omega) (by omega) (by omega) (by omega) (by omega) with h | h <;>
      have := h2 _ (by omega) (by omega) h <;> omega
  have A4 : a (N + 4) = 24 * u := by
    refine a_eq _ _ (N + 2) (by omega) (by rw [A2]; exact nd 18 24 (by omega)) (fun i hi _ _ => ?_)
      fun m _ _ h2 hp => ?_
    · rcases (by omega : i < N + 2 ∨ i = N + 3) with h | h
      · have := all12 i hi h
        exact ⟨this.1.trans ⟨2, by ring⟩, by omega⟩
      · rw [h, A3]
        exact ⟨⟨2, by ring⟩, by omega⟩
    rcases hp (N + 2) (N + 3) (by omega) (by omega) (by omega) (by omega) (by omega) with h | h <;>
      have := h2 _ (by omega) (by omega) h <;> omega
  exact ⟨A1, A2, A3, A4⟩

/-- The invariant at the end of block `k`. -/
lemma inv (k : ℕ) : a (4 * k + 4) = 4 * 6 ^ k ∧
    (∀ i, 1 ≤ i → i < 4 * k + 4 → a i ∣ 6 * 6 ^ k ∧ a i < 4 * 6 ^ k) ∧
    ∃ j, 1 ≤ j ∧ j < 4 * k + 4 ∧ a j = 3 * 6 ^ k := by
  induction k with
  | zero =>
    refine ⟨a_four, fun i _ _ => ?_, 3, by omega, by omega, a_small 3 le_rfl⟩
    rw [a_small i (by omega)]
    interval_cases i <;> norm_num
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have hu : 0 < 6 ^ k := by positivity
    obtain ⟨A1, A2, A3, A4⟩ := step (4 * k + 4) (6 ^ k) (by omega) hu h1 h2 h3
    rw [show 4 * (k + 1) + 4 = 4 * k + 4 + 4 by ring, pow_succ']
    refine ⟨by omega, fun i hi _ => ?_, 4 * k + 4 + 2, by omega, by omega, by omega⟩
    rcases (by omega : i < 4 * k + 4 ∨ i = 4 * k + 4 ∨ i = 4 * k + 4 + 1 ∨ i = 4 * k + 4 + 2 ∨
      i = 4 * k + 4 + 3) with h | rfl | rfl | rfl | rfl
    · have := h2 i hi h
      exact ⟨this.1.mul_left 6, by omega⟩
    all_goals
      simp only [h1, A1, A2, A3, ← mul_assoc]
      exact ⟨Nat.mul_dvd_mul_right (by decide) _, by omega⟩

lemma block (k : ℕ) : a (4 * k + 4) = 4 * 6 ^ k ∧ a (4 * k + 5) = 6 * 6 ^ k ∧
    a (4 * k + 6) = 18 * 6 ^ k ∧ a (4 * k + 7) = 12 * 6 ^ k := by
  obtain ⟨h1, h2, h3⟩ := inv k
  obtain ⟨A1, A2, A3, -⟩ := step (4 * k + 4) (6 ^ k) (by omega) (by positivity) h1 h2 h3
  exact ⟨h1, A1, A2, A3⟩

lemma rec6 (n : ℕ) (hn : 4 ≤ n) : a (n + 4) = 6 * a n := by
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 4 ∧ n = 4 * k + 4 + r := ⟨(n - 4) / 4, (n - 4) % 4, by omega, by omega⟩
  have b := block k
  have c := block (k + 1)
  rw [pow_succ'] at c
  interval_cases r <;> grind

end OMA.P084391

theorem OMA.solution : type_of% @OMA.S_oeis_a084391.main := by
  ext n
  simp only [← map_ofNat (PowerSeries.C (R := ℤ))]
  ring_nf
  simp only [map_add, map_sub, PowerSeries.coeff_mul_C, PowerSeries.coeff_mul_X_pow',
    PowerSeries.coeff_X_pow, PowerSeries.coeff_X, PowerSeries.coeff_mk, PowerSeries.coeff_C]
  rcases Nat.lt_or_ge n 8 with h | h
  · have b := OMA.P084391.block 0
    norm_num at b
    interval_cases n <;> simp [b, OMA.P084391.a_small]
  · have := OMA.P084391.rec6 (n - 4) (by omega)
    grind
