import OMAStatements.S_mo_498138_c2
-- Problem: mo-498138-c2
-- Upstream: open-math-agents statements/mo-498138-c2.lean (declaration OMA.S_mo_498138_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
For `m ≥ 2`, "no factorization `m = (u+1)(v+1)` with `u, v ≥ 1`" is equivalent to primality (`Nat.exists_dvd_of_not_prime2` / `eq_one_or_self_of_dvd`); with `m = (x+y)² + 1` this gives the first equivalence (shift `x` by one, take `y = n - x`). Powerful ⇔ `b²c³`: `b²c³` is powerful since a prime dividing it divides `b` or `c`; conversely induct with `Nat.recOnPrimeCoprime`: a prime power `p^k` with `k ≠ 1` is `p^(2i)` or `p^(2(i-1)+3)`, and for coprime `a, b` the product being powerful makes each factor powerful (`Coprime.dvd_of_dvd_mul_right`), so the representations multiply. The third equivalence follows (both `b, c` are positive as the product is). Finally if `n` is odd, `2 ∣ n²+1`, so `n²+1 = 2` and `n = 1`.
-/

namespace OMA.P4981
open OMA.S_mo_498138_c2

lemma pow_rep (p k : ℕ) (hk : k ≠ 1) : ∃ b c : ℕ, p ^ k = b * b * c * c * c := by
  rcases Nat.even_or_odd k with ⟨i, hi⟩ | ⟨i, hi⟩
  · exact ⟨p ^ i, 1, by rw [hi, pow_add]; ring⟩
  · have hi1 : 1 ≤ i := by omega
    refine ⟨p ^ (i - 1), p, ?_⟩
    have : k = 2 * (i - 1) + 3 := by omega
    rw [this, pow_add, pow_mul]; ring

lemma powerful_of_rep (b c : ℕ) : Powerful (b * b * c * c * c) := by
  intro p hp hd
  have h1 : p ∣ b ∨ p ∣ c := by
    rcases (Nat.Prime.dvd_mul hp).1 hd with h | h
    · rcases (Nat.Prime.dvd_mul hp).1 h with h | h
      · rcases (Nat.Prime.dvd_mul hp).1 h with h | h
        · rcases (Nat.Prime.dvd_mul hp).1 h with h | h
          · exact Or.inl h
          · exact Or.inl h
        · exact Or.inr h
      · exact Or.inr h
    · exact Or.inr h
  rcases h1 with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · exact ⟨t * t * c * c * c, by ring⟩
  · exact ⟨b * b * t * t * (p * t), by ring⟩

lemma powerful_left (a b : ℕ) (hab : Nat.Coprime a b) (h : Powerful (a * b)) : Powerful a := by
  intro p hp hpa
  have h2 := h p hp (dvd_mul_of_dvd_left hpa b)
  have hc : Nat.Coprime (p ^ 2) b := (Nat.Coprime.coprime_dvd_left hpa hab).pow_left 2
  exact hc.dvd_of_dvd_mul_right h2

lemma rep_of_powerful (n : ℕ) : 0 < n → Powerful n → ∃ b c : ℕ, n = b * b * c * c * c := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => intro h; omega
  | prime_pow p k hp =>
    intro _ hpow
    by_cases hk : k = 1
    · subst hk
      have := hpow p hp (by simp)
      simp only [pow_one] at this
      exact absurd (Nat.le_of_dvd hp.pos this) (by nlinarith [hp.two_le])
    · exact pow_rep p k hk
  | coprime a b ha hb hab iha ihb =>
    intro _ hpow
    obtain ⟨b1, c1, e1⟩ := iha (by omega) (powerful_left a b hab hpow)
    obtain ⟨b2, c2, e2⟩ := ihb (by omega) (powerful_left b a hab.symm (by rwa [mul_comm]))
    exact ⟨b1 * b2, c1 * c2, by rw [e1, e2]; ring⟩

lemma prime_iff_noFactor (m : ℕ) (hm : 2 ≤ m) :
    (∀ u v : ℕ, 1 ≤ u → 1 ≤ v → m ≠ (u + 1) * (v + 1)) ↔ m.Prime := by
  constructor
  · intro h
    by_contra hnp
    obtain ⟨a, had, ha2, ham⟩ := Nat.exists_dvd_of_not_prime2 hm hnp
    obtain ⟨k, rfl⟩ := had
    have hk : 2 ≤ k := by
      rcases Nat.lt_or_ge k 2 with hk | hk
      · interval_cases k <;> simp_all
      · exact hk
    exact h (a - 1) (k - 1) (by omega) (by omega) (by
      rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)])
  · intro hp u v hu hv he
    have hd : u + 1 ∣ m := ⟨v + 1, he⟩
    rcases hp.eq_one_or_self_of_dvd _ hd with h | h
    · omega
    · rw [he] at h
      nlinarith

theorem sol_aux :
    ((∀ x : ℕ, 1 ≤ x → ∃ y : ℕ, 1 ≤ y ∧ ∀ u v : ℕ, 1 ≤ u → 1 ≤ v → (x + y) * (x + y) + 1 ≠ (u + 1) * (v + 1)) ↔
      ∀ x : ℕ, ∃ n : ℕ, x ≤ n ∧ (n * n + 1).Prime) ∧
    (∀ n : ℕ, 0 < n → (Powerful n ↔ ∃ b c : ℕ, n = b * b * c * c * c)) ∧
    ((∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → a * (a + 1) * (a + 2) ≠ b * b * c * c * c) ↔
      ∀ a : ℕ, 0 < a → ¬ Powerful (a * (a + 1) * (a + 2))) ∧
    (∀ n : ℕ, (n * n + 1).Prime → n = 1 ∨ Even n) := by
  have hb : ∀ n : ℕ, 0 < n → (Powerful n ↔ ∃ b c : ℕ, n = b * b * c * c * c) := fun n hn =>
    ⟨rep_of_powerful n hn, fun ⟨b, c, e⟩ => e ▸ powerful_of_rep b c⟩
  refine ⟨⟨fun h x => ?_, fun h x hx => ?_⟩, hb, ⟨fun h a ha hp => ?_, fun h a b c ha _ _ he => ?_⟩, ?_⟩
  · obtain ⟨y, hy, hq⟩ := h (x + 1) (by omega)
    refine ⟨x + 1 + y, by omega, (prime_iff_noFactor _ (by nlinarith)).1 hq⟩
  · obtain ⟨n, hn, hp⟩ := h (x + 1)
    refine ⟨n - x, by omega, ?_⟩
    rw [show x + (n - x) = n by omega]
    exact (prime_iff_noFactor _ (by nlinarith)).2 hp
  · have hpos : 0 < a * (a + 1) * (a + 2) := by positivity
    obtain ⟨b, c, e⟩ := (hb _ hpos).1 hp
    have hb0 : 0 < b := by
      rcases Nat.eq_zero_or_pos b with h0 | h0
      · rw [h0] at e; simp at e; omega
      · exact h0
    have hc0 : 0 < c := by
      rcases Nat.eq_zero_or_pos c with h0 | h0
      · rw [h0] at e; simp at e; omega
      · exact h0
    exact h a b c ha hb0 hc0 e
  · exact h a ha (he ▸ powerful_of_rep b c)
  · intro n hp
    rcases Nat.even_or_odd n with he | ho
    · exact Or.inr he
    · left
      have h2 : 2 ∣ n * n + 1 := (ho.mul ho).add_one.two_dvd
      rcases hp.eq_one_or_self_of_dvd 2 h2 with h | h
      · omega
      · have : n * n = 1 := by omega
        exact Nat.eq_one_of_mul_eq_one_right this

end OMA.P4981

theorem OMA.solution : type_of% @OMA.S_mo_498138_c2.main := OMA.P4981.sol_aux
