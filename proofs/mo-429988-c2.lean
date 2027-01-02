import OMAStatements.S_mo_429988_c2

open OMA.S_mo_429988_c2
open scoped BigOperators

private def pick (x N : ℕ) : ℕ :=
  (x + 1) * ∏ q ∈ (Finset.range (max N 2 + 1)).filter
    (fun q => q.Prime ∧ ¬ q ∣ x), q

private theorem pick_ge (x N : ℕ) (hx : 2 ≤ x) : 2 ≤ pick x N := by
  unfold pick
  have hp : 0 < ∏ q ∈ (Finset.range (max N 2 + 1)).filter
      (fun q => q.Prime ∧ ¬ q ∣ x), q := by
    apply Finset.prod_pos
    intro q hq
    exact (Finset.mem_filter.mp hq).2.1.pos
  nlinarith

private theorem dvd_pick (x N p : ℕ) (hp : p.Prime) (hle : p ≤ max N 2) :
    p ∣ pick x N ↔ ¬ p ∣ x := by
  unfold pick
  constructor
  · intro h hpx
    rcases hp.dvd_mul.mp h with h | h
    · have h1 : p ∣ 1 := (Nat.dvd_add_iff_right hpx).mpr h
      exact hp.not_dvd_one h1
    · obtain ⟨q, hq, hd⟩ := ((Nat.prime_iff.mp hp).dvd_finsetProd_iff (fun q : ℕ => q)).mp h
      have hq' := (Finset.mem_filter.mp hq).2
      have he : p = q := (Nat.prime_dvd_prime_iff_eq hp hq'.1).mp hd
      exact hq'.2 (he ▸ hpx)
  · intro h
    apply dvd_mul_of_dvd_right
    apply Finset.dvd_prod_of_mem
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp, h⟩

private theorem pick_parity (x N : ℕ) : pick x N % 2 ≠ x % 2 := by
  have h := dvd_pick x N 2 Nat.prime_two (le_max_right N 2)
  rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero] at h
  omega

private theorem prime_cases (a b k p : ℕ) (hk : 1 ≤ k) (hp : p.Prime)
    (h : p ∣ a ↔ ¬ p ∣ b) : ¬ p ∣ a + b ^ k := by
  intro hs
  by_cases hb : p ∣ b
  · have hb' : p ∣ b ^ k := dvd_pow hb (by omega)
    exact (h.mp ((Nat.dvd_add_iff_left hb').mpr hs)) hb
  · have ha := h.mpr hb
    exact hb (hp.dvd_of_dvd_pow ((Nat.dvd_add_iff_right ha).mpr hs))

theorem OMA.solution : type_of% @OMA.S_mo_429988_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b n ha hb hn hrun
    have hp : (a + b).Prime := by simpa using hrun 1 le_rfl hn
    letI : Fact (a + b).Prime := ⟨hp⟩
    have hne : (b : ZMod (a + b)) ≠ 0 := by
      intro hz
      have hd := (ZMod.natCast_eq_zero_iff b (a + b)).mp hz
      have := Nat.le_of_dvd (show 0 < b by omega) hd
      omega
    have hpow : (b : ZMod (a + b)) ^ (a + b - 1) = 1 :=
      ZMod.pow_card_sub_one_eq_one hne
    have horder := orderOf_dvd_of_pow_eq_one hpow
    have hle := Nat.le_of_dvd (show 0 < a + b - 1 by omega) horder
    have hnorder : n ≤ orderOf (b : ZMod (a + b)) := by
      by_contra! hh
      let d := orderOf (b : ZMod (a + b))
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos horder (by omega)
      have hpr := hrun (d + 1) (by omega) (by omega)
      have hcast : ((a + b ^ (d + 1) : ℕ) : ZMod (a + b)) = 0 := by
        push_cast
        rw [pow_succ, pow_orderOf_eq_one, one_mul, ← Nat.cast_add, ZMod.natCast_self]
      have hdiv := (ZMod.natCast_eq_zero_iff (a + b ^ (d + 1)) (a + b)).mp hcast
      have he := (Nat.prime_dvd_prime_iff_eq hp hpr).mp hdiv
      have hlt : b < b ^ (d + 1) := by
        simpa using (pow_lt_pow_right₀ (show 1 < b by omega) (show 1 < d + 1 by omega))
      omega
    exact ⟨hnorder, by omega⟩
  · intro b N hb
    refine ⟨pick b N, pick_ge b N hb, pick_parity b N, ?_⟩
    intro k hk p hp hN
    exact prime_cases _ _ k p hk hp (dvd_pick b N p hp (hN.trans (le_max_left N 2)))
  · intro a N ha
    refine ⟨pick a N, pick_ge a N ha, pick_parity a N, ?_⟩
    intro k hk p hp hN
    have h := dvd_pick a N p hp (hN.trans (le_max_left N 2))
    exact prime_cases _ _ k p hk hp (by tauto)
