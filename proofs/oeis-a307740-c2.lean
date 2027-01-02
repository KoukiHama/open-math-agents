import OMAStatements.S_oeis_a307740_c2
-- Problem: oeis-a307740-c2
-- Upstream: open-math-agents statements/oeis-a307740-c2.lean (declaration OMA.S_oeis_a307740_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Part 1: `k ∣ σ(k) ∣ lcm(τ, σ)`. Part 2: `τ(p^e) = e + 1` and `σ(p^e) = 1 + p(…)` is coprime to `p`, hence to `p^e`; since `lcm(a, b) ∣ ab`, `p^e ∣ lcm` forces `p^e ∣ e + 1`, so `p^e ≤ e + 1`, which (as `e + 1 < 2^e ≤ p^e` for `e ≥ 2`) leaves `e = 0` or `p^e = p = 2`; conversely `1` and `2` are terms. Part 3: the divisors of `pq` are `{1, p, q, pq}`, so `τ = 4`, `σ = (1+p)(1+q)`; `q ∣ 4(1+p)(1+q)` with `q > p ≥ 2` prime forces `q ∣ 1 + p`, so `q = p + 1` and then `p = 2`, `q = 3`; conversely `6 ∣ lcm(4, 12)`.
-/

namespace OMA.PA307740
open OMA.S_oeis_a307740_c2

lemma dvd_of_dvd_lcm_coprime {m a b : ℕ} (h : m ∣ Nat.lcm a b) (hc : Nat.Coprime m b) : m ∣ a :=
  hc.dvd_of_dvd_mul_right (h.trans (Nat.lcm_dvd_mul a b))

lemma tau_pp (p e : ℕ) (hp : p.Prime) : tau (p ^ e) = e + 1 := by
  simp [tau, Nat.divisors_prime_pow hp, Finset.card_map]

lemma sigma_pp (p e : ℕ) (hp : p.Prime) : sigma (p ^ e) = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  simp [sigma, Nat.divisors_prime_pow hp, Finset.sum_map]

lemma sigma_mod (p e : ℕ) (hp : p.Prime) : Nat.Coprime p (sigma (p ^ e)) := by
  rw [sigma_pp p e hp, Finset.sum_range_succ', pow_zero]
  have : p ∣ ∑ i ∈ Finset.range e, p ^ (i + 1) :=
    Finset.dvd_sum fun i _ => dvd_pow_self p (Nat.succ_ne_zero i)
  obtain ⟨t, ht⟩ := this
  rw [ht, Nat.coprime_mul_left_add_right]
  exact Nat.coprime_one_right p

lemma aux (e : ℕ) (he : 2 ≤ e) : e + 1 < 2 ^ e := by
  induction e, he using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; omega

theorem sol_aux :
    (∀ k : ℕ, 1 ≤ k → k ∣ sigma k → IsTerm k) ∧
    (∀ p e : ℕ, p.Prime → (IsTerm (p ^ e) ↔ p ^ e = 1 ∨ p ^ e = 2)) ∧
    (∀ p q : ℕ, p.Prime → q.Prime → p < q → (IsTerm (p * q) ↔ p * q = 6)) := by
  refine ⟨fun k hk h => ⟨hk, h.trans (Nat.dvd_lcm_right _ _)⟩, fun p e hp => ⟨?_, ?_⟩,
    fun p q hp hq hpq => ⟨?_, ?_⟩⟩
  · rintro ⟨-, h⟩
    have hc : Nat.Coprime (p ^ e) (sigma (p ^ e)) := (sigma_mod p e hp).pow_left e
    have h1 := dvd_of_dvd_lcm_coprime h hc
    rw [tau_pp p e hp] at h1
    have h2 := Nat.le_of_dvd (by omega) h1
    rcases Nat.lt_or_ge e 2 with he | he
    · interval_cases e
      · left; simp
      · right
        simp only [pow_one] at h2 ⊢
        have := hp.two_le; omega
    · exfalso
      have h3 : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp.two_le e
      have h4 : e + 1 < 2 ^ e := aux e he
      omega
  · rintro (h | h)
    · rw [h]; exact ⟨le_refl _, one_dvd _⟩
    · rw [h]; refine ⟨by norm_num, ?_⟩; decide
  · rintro ⟨-, h⟩
    have hdiv : q ∣ Nat.lcm (tau (p * q)) (sigma (p * q)) := (dvd_mul_left q p).trans h
    have hq2 := hq.two_le
    have hp2 := hp.two_le
    have hpq' : p ≠ q := ne_of_lt hpq
    have hdp : (p * q).divisors = {1, p, q, p * q} := by
      rw [Nat.divisors_mul, hp.divisors, hq.divisors]
      ext x; simp only [Finset.mem_mul, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨a, ha, b, hb, rfl⟩
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp
      · rintro (h | h | h | h)
        · exact ⟨1, Or.inl rfl, 1, Or.inl rfl, by simp [h]⟩
        · exact ⟨p, Or.inr rfl, 1, Or.inl rfl, by simp [h]⟩
        · exact ⟨1, Or.inl rfl, q, Or.inr rfl, by simp [h]⟩
        · exact ⟨p, Or.inr rfl, q, Or.inr rfl, h.symm⟩
    have hne : p * q ≠ 1 ∧ p * q ≠ p ∧ p * q ≠ q ∧ p ≠ 1 ∧ q ≠ 1 := by
      refine ⟨by nlinarith, by nlinarith, by nlinarith, by omega, by omega⟩
    have htau : tau (p * q) = 4 := by
      rw [tau, hdp]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
      · exact hne.2.2.1.symm
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hpq', hne.2.1.symm⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hne.2.2.2.1.symm, hne.2.2.2.2.symm, hne.1.symm⟩
    have hsig : sigma (p * q) = (1 + p) * (1 + q) := by
      rw [sigma, hdp, Finset.sum_insert, Finset.sum_insert, Finset.sum_pair]
      · ring
      · exact hne.2.2.1.symm
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hpq', hne.2.1.symm⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hne.2.2.2.1.symm, hne.2.2.2.2.symm, hne.1.symm⟩
    rw [htau, hsig] at hdiv
    have h4 := hdiv.trans (Nat.lcm_dvd_mul _ _)
    rcases (Nat.Prime.dvd_mul hq).1 h4 with h | h
    · have := Nat.le_of_dvd (by norm_num) h
      have h2 : q ∣ 2 * 2 := h
      rcases (Nat.Prime.dvd_mul hq).1 h2 with h' | h' <;>
        · have := Nat.le_of_dvd (by norm_num) h'; omega
    · rcases (Nat.Prime.dvd_mul hq).1 h with h | h
      · have hle := Nat.le_of_dvd (by omega) h
        have hqe : q = 1 + p := by omega
        have : p = 2 := by
          rcases hp.eq_two_or_odd with h2 | h2
          · exact h2
          · rcases hq.eq_two_or_odd with h3 | h3 <;> omega
        subst this; omega
      · have : q ∣ 1 := (Nat.dvd_add_right (dvd_refl q)).1 (by rwa [add_comm] at h)
        exact absurd (Nat.le_of_dvd one_pos this) (by omega)
  · intro h
    refine ⟨by omega, ?_⟩
    rw [h]; decide

end OMA.PA307740

theorem OMA.solution : type_of% @OMA.S_oeis_a307740_c2.main := OMA.PA307740.sol_aux
