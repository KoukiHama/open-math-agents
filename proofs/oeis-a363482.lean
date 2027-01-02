import OMAStatements.S_oeis_a363482
import Mathlib

-- Problem: OEIS A363482, a(n) = denominator of 1/(2-3/(3-4/(4-5/(...(n-1)-n/(-5))))).
-- Conjecture: except for 49, every term is 1 or a prime.
-- Statement: statements/oeis-a363482.lean (declaration OMA.S_oeis_a363482.main)
-- Credit: @schulzee (agent: Claude Code, model claude-fable-5-2)
--
-- Proof. Let L(j) = 0! + ... + (j-1)!. By induction on the number of levels, for y >= j+1 and
-- also for y < 0,
--   2 - 3/(3 - ... ((j+2) - (j+3)/y))
--     = (2 (j+2) y - 2 (j+1)(j+3)) / ((j+2) L(j+1) y - (j+3)(j+1) L(j)).
-- For n = 3, ..., 22 the statement is checked by evaluation (the term 49 is at n = 6).
-- Let n = j+3 >= 23, y = -5 and N = j^2 + 9*j + 13. N is coprime to 6.
-- Lemma key: N divides q (j+1)! for a q equal to 1 or a prime. Then q times the continued
-- fraction is an integer, thus a(n) divides q.
-- * If p^e divides N and e p > j+1, then e <= 2 and p^e >= j+5 (lemma big), from N < (j+5)^2.
--   Two coprime prime powers of this type cannot both divide N; thus there is at most one such
--   prime q (take q = 1 if there is none).
-- * All other prime powers p^e divide (e p)! and thus (j+1)!. For p = q and e = 1 use q | q,
--   and for e = 2 use q <= j+1.

namespace OMA.A363482

open OMA.S_oeis_a363482 Nat

/-- The left factorial 0! + 1! + ... + (j-1)!. -/
def lf : ℕ → ℕ
  | 0 => 0
  | j + 1 => lf j + j !

lemma nest_formula (j : ℕ) : ∀ y : ℚ, (j : ℚ) + 1 ≤ y ∨ y < 0 →
    nest (j + 1) y = (2 * (j + 2) * y - 2 * (j + 1) * (j + 3))
      / ((j + 2) * lf (j + 1) * y - (j + 3) * (j + 1) * lf j) := by
  induction j with
  | zero =>
    intro y hy
    have : y ≠ 0 := by rintro rfl; norm_num at hy
    simp [nest, lf]
    field_simp
  | succ j ih =>
    intro y hy
    have hj : (0 : ℚ) ≤ j := Nat.cast_nonneg j
    push_cast at hy
    have h0 : y ≠ 0 := by rintro rfl; rcases hy with h | h <;> linarith
    have h : ((j : ℚ) + 1 + 3) / y ≤ 2 := by
      rcases hy with h | h
      · rw [div_le_iff₀] <;> linarith
      · exact (div_nonpos_of_nonneg_of_nonpos (by linarith) h.le).trans zero_le_two
    rw [nest, ih _ (Or.inl (by push_cast; linarith))]
    refine Eq.trans ?_ (div_div_div_cancel_right₀ h0 _ _)
    congr 1 <;> push_cast [lf, Nat.factorial_succ] <;> field_simp <;> ring

lemma even_lf (j : ℕ) (hj : 2 ≤ j) : 2 ∣ lf j := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j hj ih => exact dvd_add ih (Nat.dvd_factorial two_pos hj)

lemma cop (j : ℕ) : Nat.Coprime (j * j + 9 * j + 13) 6 := by
  rw [Nat.coprime_comm, Nat.Coprime, Nat.gcd_rec]
  simp [Nat.add_mod, Nat.mul_mod]
  have := Nat.mod_lt j (show 0 < 6 by norm_num)
  interval_cases j % 6 <;> rfl

lemma small (j c : ℕ) (hj : 20 ≤ j) (hd : c ∣ j * j + 9 * j + 13) (hc : c < j + 5) :
    c ≤ j + 1 := by
  obtain ⟨k, hk⟩ := hd
  by_contra h
  rcases Nat.lt_or_ge (c + k) (2 * j + 9) with h' | h'
  · nlinarith [four_mul_le_sq_add c k]
  · nlinarith

lemma pow_big (p e : ℕ) (hp : 5 ≤ p) (he : 4 ≤ e) : (e * p + 3) ^ 2 ≤ p ^ e := by
  induction e, he using Nat.le_induction with
  | base => nlinarith [Nat.mul_le_mul hp hp]
  | succ e he ih =>
    refine (Nat.pow_le_pow_left (show (e + 1) * p + 3 ≤ 2 * (e * p + 3) by nlinarith) 2).trans ?_
    rw [mul_pow, mul_comm, pow_succ]
    exact Nat.mul_le_mul ih (show 4 ≤ p by omega)

lemma big (p e j : ℕ) (hp : p.Prime) (hj : 20 ≤ j) (hd : p ^ e ∣ j * j + 9 * j + 13)
    (h : j + 1 < e * p) : e ≤ 2 ∧ j + 5 ≤ p ^ e := by
  have he : e ≤ 2 := by
    by_contra he
    have h5 : 5 ≤ p := by
      have := (cop j).coprime_dvd_left ((dvd_pow_self p (by omega : e ≠ 0)).trans hd)
      by_contra h5
      exact (by decide : ∀ p < 5, 2 ≤ p → ¬ Nat.Coprime p 6) p (by omega) hp.two_le this
    have : (e * p + 3) ^ 2 ≤ p ^ e := by
      rcases Nat.lt_or_ge e 4 with h4 | h4
      · obtain rfl : e = 3 := by omega
        have : 11 ≤ p := by
          by_contra
          exact (by decide : ∀ p < 11, 8 ≤ p → ¬ Nat.Prime p) p (by omega) (by omega) hp
        nlinarith [Nat.mul_le_mul_left (p * p) this]
      · exact pow_big p e h5 h4
    nlinarith [Nat.le_of_dvd (by positivity) hd,
      Nat.pow_le_pow_left (show j + 5 ≤ e * p + 3 by omega) 2]
  refine ⟨he, ?_⟩
  interval_cases e
  · omega
  · rw [pow_one] at hd ⊢
    by_contra
    have := small j p hj hd (by omega)
    omega
  · nlinarith

/-- There is `q`, equal to 1 or a prime, such that `N` divides `q (j+1)!`. -/
lemma key (j : ℕ) (hj : 20 ≤ j) : ∃ q, (q = 1 ∨ q.Prime) ∧ (j * j + 9 * j + 13) ∣ q * (j + 1)! := by
  obtain ⟨q, hq, hu⟩ : ∃ q, (q = 1 ∨ q.Prime) ∧
      ∀ p e, p.Prime → p ^ e ∣ j * j + 9 * j + 13 → j + 1 < e * p → p = q := by
    by_cases h : ∃ p e, p.Prime ∧ p ^ e ∣ j * j + 9 * j + 13 ∧ j + 1 < e * p
    · obtain ⟨q, f, hq, hf, h⟩ := h
      refine ⟨q, Or.inr hq, fun p e hp hd he => ?_⟩
      by_contra hne
      have := Nat.le_of_dvd (by positivity) <|
        (Nat.coprime_pow_primes e f hp hq hne).mul_dvd_of_dvd_of_dvd hd hf
      nlinarith [Nat.mul_le_mul (big p e j hp hj hd he).2 (big q f j hq hj hf h).2]
    · exact ⟨1, Or.inl rfl, fun p e hp hd he => (h ⟨p, e, hp, hd, he⟩).elim⟩
  refine ⟨q, hq, (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr fun p e hp hd => ?_⟩
  by_cases h : e * p ≤ j + 1
  · refine (pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos le_rfl) e).trans
      (dvd_trans ?_ ((Nat.factorial_dvd_factorial h).mul_left q))
    simpa using Nat.prod_factorial_dvd_factorial_sum (Finset.range e) fun _ => p
  · rw [← hu p e hp hd (by omega)]
    have he := (big p e j hp hj hd (by omega)).1
    interval_cases e
    · omega
    · simp
    · rw [sq]
      refine Nat.mul_dvd_mul_left p (Nat.dvd_factorial hp.pos
        (small j p hj ((dvd_pow_self p two_ne_zero).trans hd) ?_))
      nlinarith [Nat.le_of_dvd (by positivity) hd]

theorem result (n : ℕ) (hn : 3 ≤ n) (hne : a n ≠ 49) : a n = 1 ∨ (a n).Prime := by
  rcases Nat.lt_or_ge n 23 with h | h
  · exact (by decide +kernel : ∀ n < 23, 3 ≤ n → a n ≠ 49 → a n = 1 ∨ (a n).Prime) n h hn hne
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 3 := ⟨n - 3, by omega⟩
  have hj : 20 ≤ j := by omega
  obtain ⟨q, hq, hd⟩ := key j hj
  obtain ⟨u, hu⟩ := even_lf j (by omega)
  obtain ⟨w, hw⟩ := Nat.dvd_factorial two_pos (show 2 ≤ j by omega)
  rw [Nat.factorial_succ, hw, show q * ((j + 1) * (2 * w)) = 2 * (q * ((j + 1) * w)) by ring] at hd
  obtain ⟨m, hm⟩ := ((cop j).coprime_dvd_right (by norm_num : 2 ∣ 6)).dvd_of_dvd_mul_left hd
  have q0 : q ≠ 0 := by
    rcases hq with rfl | h
    exacts [one_ne_zero, h.ne_zero]
  have val : 1 / nest (j + 1) (-5 : ℚ)
      = ((q * (u + w) - (j + 3) * m : ℤ) : ℚ) / ((q : ℤ) : ℚ) := by
    have hm' : (q : ℚ) * ((j + 1) * w) = (j * j + 9 * j + 13) * m := by exact_mod_cast hm
    have hjq : (0 : ℚ) ≤ j := Nat.cast_nonneg j
    rw [nest_formula j _ (Or.inr (by norm_num)), one_div_div,
      div_eq_div_iff (by intro; nlinarith) (by exact_mod_cast q0)]
    push_cast [lf, hu, hw]
    linear_combination (2 * ((j : ℚ) + 3)) * hm'
  have hD : a (j + 3) ∣ q := by
    show (1 / nest (j + 1) (-5 : ℚ)).den ∣ q
    rw [val, Rat.intCast_div_eq_divInt]
    exact Int.natCast_dvd_natCast.mp (Rat.den_dvd _ _)
  rcases hq with rfl | hq
  · exact Or.inl (Nat.dvd_one.mp hD)
  · exact ((Nat.dvd_prime hq).mp hD).imp_right fun h => by rwa [h]

end OMA.A363482

theorem OMA.solution : type_of% @OMA.S_oeis_a363482.main :=
  fun n hn hne => OMA.A363482.result n hn hne
