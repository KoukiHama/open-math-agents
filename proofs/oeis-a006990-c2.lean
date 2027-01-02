import OMAStatements.S_oeis_a006990_c2
import Mathlib

namespace W6990
open OMA.S_oeis_a006990_c2

lemma two_le_fac {n : ℕ} (h : 2 ≤ n) : 2 ≤ n.factorial :=
  le_trans h (Nat.self_le_factorial n)

lemma a_prime {n : ℕ} (h : 2 ≤ n) : (a n).Prime :=
  Nat.findGreatest_spec (P := Nat.Prime) (two_le_fac h) Nat.prime_two

lemma a_le (n : ℕ) : a n ≤ n.factorial := Nat.findGreatest_le _

lemma le_a {n p : ℕ} (hp : p.Prime) (h : p ≤ n.factorial) : p ≤ a n :=
  Nat.le_findGreatest h hp

lemma six_le {n : ℕ} (h : 3 ≤ n) : 6 ≤ n.factorial := by
  have := Nat.factorial_le h
  simpa [Nat.factorial] using this

lemma lt_a {n : ℕ} (h : 3 ≤ n) : n < a n := by
  have h6 := six_le h
  have hp : (n.factorial - 1).minFac.Prime := Nat.minFac_prime (by omega)
  have hd := Nat.minFac_dvd (n.factorial - 1)
  have hle : (n.factorial - 1).minFac ≤ n.factorial - 1 := Nat.minFac_le (by omega)
  refine lt_of_lt_of_le ?_ (le_a hp (by omega))
  by_contra hc
  have h1 : (n.factorial - 1).minFac ∣ n.factorial := (hp.dvd_factorial).2 (by omega)
  have h2 := (Nat.dvd_sub h1 hd)
  rw [show n.factorial - (n.factorial - 1) = 1 by omega] at h2
  exact hp.one_lt.ne' (Nat.dvd_one.1 h2)

lemma a_lt {n : ℕ} (h : 3 ≤ n) : a n < n.factorial := by
  refine lt_of_le_of_ne (a_le n) fun he => ?_
  have h6 := six_le h
  have hp := a_prime (n := n) (by omega)
  have h2 : 2 ∣ a n := he ▸ (Nat.prime_two.dvd_factorial).2 (by omega)
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 h2
  omega

lemma big {n : ℕ} (h : 3 ≤ n) (q : ℕ) (hq : q.Prime) (hd : q ∣ n.factorial - a n) : n < q := by
  by_contra hc
  have h1 : q ∣ n.factorial := (hq.dvd_factorial).2 (by omega)
  have h2 := Nat.dvd_sub h1 hd
  rw [Nat.sub_sub_self (a_le n)] at h2
  have := (Nat.prime_dvd_prime_iff_eq hq (a_prime (by omega))).1 h2
  have := lt_a h
  omega

lemma tri {n : ℕ} (h : 3 ≤ n) : n.factorial - a n = 1 ∨ (n.factorial - a n).Prime ∨
      (n + 1) ^ 2 ≤ n.factorial - a n := by
  by_cases h1 : n.factorial - a n = 1
  · exact Or.inl h1
  by_cases h2 : (n.factorial - a n).Prime
  · exact Or.inr (Or.inl h2)
  have h3 := a_lt h
  have h4 := big h _ (Nat.minFac_prime h1) (Nat.minFac_dvd _)
  have h5 := Nat.minFac_sq_le_self (n := n.factorial - a n) (by omega) h2
  exact Or.inr (Or.inr (le_trans (Nat.pow_le_pow_left h4 2) h5))

end W6990

theorem OMA.solution : type_of% @OMA.S_oeis_a006990_c2.main := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · unfold OMA.S_oeis_a006990_c2.a; decide
  · unfold OMA.S_oeis_a006990_c2.a; decide
  · unfold OMA.S_oeis_a006990_c2.a
    rw [Nat.findGreatest_eq_iff]
    refine ⟨by decide, fun _ => by norm_num, fun k h1 h2 => ?_⟩
    simp only [Nat.factorial] at h2
    interval_cases k <;> norm_num
  · unfold OMA.S_oeis_a006990_c2.a
    rw [Nat.findGreatest_eq_iff]
    refine ⟨by decide, fun _ => by norm_num, fun k h1 h2 => ?_⟩
    simp only [Nat.factorial] at h2
    interval_cases k <;> norm_num
  · intro n hn
    refine ⟨⟨W6990.a_prime hn, ((W6990.a_prime hn).dvd_factorial).2 (W6990.a_le n)⟩, ?_⟩
    rintro p ⟨hp, hd⟩
    exact W6990.le_a hp ((hp.dvd_factorial).1 hd)
  · exact fun n hn => ⟨W6990.a_lt hn, W6990.big hn⟩
  · exact fun n hn => W6990.tri hn
  · rintro n hn ⟨p, hp, h1, h2⟩
    have := W6990.le_a hp h1
    rcases W6990.tri hn with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · omega
