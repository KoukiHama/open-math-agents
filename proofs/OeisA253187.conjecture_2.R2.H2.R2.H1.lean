import OMAReductions.R_OeisA253187_conjecture_2_R2_H2_R2
import Mathlib

/-
A number congruent to 1 mod 4 is a sum of two squares once every prime
congruent to 3 mod 4 and no larger than its square root has even valuation.
Any other such prime would be larger than the square root, and at most one
prime of that size can divide the number. That leaves a cofactor whose own
3 mod 4 primes are even, so the product cannot be 1 mod 4.
-/

open Nat

private lemma sq_mod_four (x : ℕ) : x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
  rcases Nat.even_or_odd x with hx | hx
  · obtain ⟨k, rfl⟩ := hx
    left
    have : (k + k) ^ 2 = 4 * k ^ 2 := by ring
    rw [this, Nat.mul_mod_right]
  · obtain ⟨k, rfl⟩ := hx
    right
    have : (2 * k + 1) ^ 2 = 1 + 4 * (k * (k + 1)) := by ring
    rw [this, Nat.add_mul_mod_self_left]

private lemma not_three_mod_four (n : ℕ)
    (h : ∀ q ∈ n.primeFactors, q % 4 = 3 → Even (padicValNat q n)) : n % 4 ≠ 3 := by
  obtain ⟨x, y, hxy⟩ := Nat.eq_sq_add_sq_iff.mpr h
  rw [hxy]
  have hx := sq_mod_four x
  have hy := sq_mod_four y
  rcases hx with hx | hx <;> rcases hy with hy | hy <;>
    simp [Nat.add_mod, hx, hy]

private lemma large_odd_impossible (M q : ℕ) (hM : M % 4 = 1) (hq : q ∈ M.primeFactors)
    (h3 : q % 4 = 3) (hbig : ¬ q ^ 2 ≤ M)
    (hfac : ∀ r ∈ M.primeFactors, r % 4 = 3 → r ^ 2 ≤ M → Even (padicValNat r M)) :
    False := by
  have hp := prime_of_mem_primeFactors hq
  have hne : M ≠ 0 := by omega
  have : Fact q.Prime := ⟨hp⟩
  have hge : 1 ≤ padicValNat q M :=
    one_le_padicValNat_of_dvd hne (dvd_of_mem_primeFactors hq)
  have hle : padicValNat q M ≤ 1 := by
    by_contra hgt
    have htwo : 2 ≤ padicValNat q M := by omega
    have hd := (padicValNat_dvd_iff_le hne).mpr htwo
    exact hbig (le_of_dvd (by omega) hd)
  have hval : padicValNat q M = 1 := by omega
  obtain ⟨t, ht⟩ := exists_eq_mul_right_of_dvd (dvd_of_mem_primeFactors hq)
  have htpos : 0 < t := by
    have hprod : 0 < q * t := by rw [← ht]; omega
    exact Nat.pos_of_mul_pos_left hprod
  have htlt : t < q := by
    have hmul : q * t < q * q := by
      rw [← ht, ← sq]
      exact Nat.lt_of_not_ge hbig
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hnd : ¬ q ∣ t := by
    intro hd
    have hsq : q ^ 2 ∣ M := by
      rw [ht, sq]
      exact mul_dvd_mul_left q hd
    have htwo : 2 ≤ padicValNat q M := (padicValNat_dvd_iff_le hne).mp hsq
    omega
  have htE : ∀ r ∈ t.primeFactors, r % 4 = 3 → Even (padicValNat r t) := by
    intro r hr hr3
    have hrp := prime_of_mem_primeFactors hr
    have hrne : r ≠ q := by
      intro heq
      exact hnd (heq ▸ dvd_of_mem_primeFactors hr)
    have hrlt : r < q := by
      have hrd : r ∣ t := dvd_of_mem_primeFactors hr
      exact lt_of_le_of_lt (le_of_dvd htpos hrd) htlt
    have hrM : r ∈ M.primeFactors := by
      refine mem_primeFactors.mpr ⟨hrp, ?_, hne⟩
      rw [ht]
      exact dvd_mul_of_dvd_right (dvd_of_mem_primeFactors hr) _
    have hr2 : r ^ 2 ≤ M := by
      have hrd : r ∣ t := dvd_of_mem_primeFactors hr
      have hrle : r ≤ t := le_of_dvd htpos hrd
      have h1 : r ^ 2 ≤ q * r := by
        rw [sq]
        exact Nat.mul_le_mul_right r hrlt.le
      have h2 : q * r ≤ q * t := Nat.mul_le_mul_left q hrle
      have : r ^ 2 ≤ q * t := h1.trans h2
      simpa [ht] using this
    have heM : Even (padicValNat r M) := hfac r hrM hr3 hr2
    have : Fact r.Prime := ⟨hrp⟩
    have hsplit : padicValNat r M = padicValNat r q + padicValNat r t := by
      rw [ht, padicValNat.mul (by omega) (by omega)]
    have hq0 : padicValNat r q = 0 := by
      apply padicValNat.eq_zero_of_not_dvd
      intro hd
      exact hrne ((prime_dvd_prime_iff_eq hrp hp).mp hd)
    rw [hsplit, hq0, zero_add] at heM
    exact heM
  have ht3 : t % 4 ≠ 3 := not_three_mod_four t htE
  have hq4 : q % 4 = 3 := h3
  have hprod : (q * t) % 4 ≠ 1 := by
    have ht4 : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 := by omega
    rcases ht4 with ht4 | ht4 | ht4
    · rw [Nat.mul_mod, hq4, ht4]; decide
    · rw [Nat.mul_mod, hq4, ht4]; decide
    · rw [Nat.mul_mod, hq4, ht4]; decide
  rw [← ht] at hprod
  exact hprod hM

theorem OMA.solution : OMA.R_OeisA253187_conjecture_2_R2_H2_R2.H1 := by
  intro M hM hfac
  apply Nat.eq_sq_add_sq_iff.mpr
  intro q hq h3
  by_cases hbig : q ^ 2 ≤ M
  · exact hfac q hq h3 hbig
  · exact (large_odd_impossible M q hM hq h3 hbig hfac).elim
