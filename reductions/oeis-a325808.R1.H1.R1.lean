import OMAReductions.R_oeis_a325808_R1

-- Reduction oeis-a325808.R1.H1.R1 of step oeis-a325808.R1.H1
-- Credit: @jmillertasirio

namespace OMA.R_oeis_a325808_R1_H1_R1

open OMA.S_oeis_a325808 Polynomial

-- Source: https://oeis.org/A325808 (Antti Karttunen)
-- For 3 ∤ m, each divisor is its own inverse modulo 3. Complementing
-- the divisors therefore multiplies the divisor sum by m modulo 3.
private theorem unit_sum {m : ℕ} (hm : ¬ 3 ∣ m) (hs : ¬ 3 ∣ sigma m) :
    m % 3 = 1 := by
  have he : (m : ZMod 3) * (sigma m : ZMod 3) = 1 * (sigma m : ZMod 3) := by
    rw [one_mul, sigma, Nat.cast_sum, Finset.mul_sum]
    conv_rhs => rw [← Nat.sum_div_divisors m (fun d => (d : ZMod 3))]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdv := (Nat.mem_divisors.mp hd).1
    have hdn : (d : ZMod 3) ≠ 0 := fun h =>
      hm (dvd_trans ((ZMod.natCast_eq_zero_iff d 3).mp h) hdv)
    have inv : (d : ZMod 3) * d = 1 :=
      (by decide : ∀ x : ZMod 3, x ≠ 0 → x * x = 1) d hdn
    have fac : (m : ZMod 3) = ((m / d : ℕ) : ZMod 3) * d := by
      rw [← Nat.cast_mul, Nat.div_mul_cancel hdv]
    rw [fac, mul_assoc, inv, mul_one]
  have h : (m : ZMod 3) = 1 :=
    mul_right_cancel₀ (mt (ZMod.natCast_eq_zero_iff (sigma m) 3).mp hs) he
  rw [← ZMod.val_natCast, h]
  rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ba04c987b2c35b54837ed1ec121a1990ba9aa083/reductions/oeis-a325808.R1.lean (via LTS Wiki)
-- Credit: @sunidhiashtekar (digit_coeff and shift)
private theorem digit_coeff (n i : ℕ) :
    (tpoly n).coeff i = ((n / 3 ^ i : ℕ) : ZMod 3) := by
  have h : (tpoly n).coeff i = (((Nat.digits 3 n).getD i 0 : ℕ) : ZMod 3) := by
    unfold tpoly
    rw [finsetSum_coeff]
    simp only [coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with hi
    · rfl
    · simp only [List.getD_eq_default (Nat.digits 3 n) 0 (Nat.le_of_not_gt hi), Nat.cast_zero]
  rw [h, Nat.getD_digits _ _ (by decide : 2 ≤ 3), ZMod.natCast_mod]

private theorem shift (n : ℕ) : tpoly (3 * n) = X * tpoly n := by
  ext i
  cases i with
  | zero =>
    rw [coeff_X_mul_zero, digit_coeff, pow_zero, Nat.div_one, Nat.cast_mul,
      (ZMod.natCast_eq_zero_iff 3 3).mpr (dvd_refl _), zero_mul]
  | succ i =>
    rw [coeff_X_mul, digit_coeff, digit_coeff, pow_succ', Nat.mul_div_mul_left _ _ (by decide : 0 < 3)]

private theorem strip {a r : ℕ} (ha : ¬ 3 ∣ a) (e : ℕ)
    (hd : tpoly a ∣ tpoly (3 ^ e * r)) : tpoly a ∣ tpoly r := by
  induction e with
  | zero => simpa using hd
  | succ e ih =>
    rw [pow_succ', mul_assoc, shift] at hd
    obtain ⟨q, he⟩ := hd
    have hn : ¬ (X : (ZMod 3)[X]) ∣ tpoly a := by
      rwa [X_dvd_iff, digit_coeff, pow_zero, Nat.div_one, ZMod.natCast_eq_zero_iff]
    have hx : X ∣ tpoly a * q := he ▸ dvd_mul_right _ _
    obtain ⟨s, rfl⟩ := (prime_X.dvd_mul.mp hx).resolve_left hn
    rw [mul_left_comm (tpoly a) X] at he
    exact ih ⟨s, mul_left_cancel₀ X_ne_zero he⟩

private theorem top_digit (n : ℕ) (hn : 0 < n) :
    tpoly n ≠ 0 ∧ (tpoly n).natDegree = Nat.log 3 n := by
  have lo := Nat.pow_log_le_self 3 hn.ne'
  have hi := Nat.lt_pow_succ_log_self (by decide : 1 < 3) n
  have hnz : (tpoly n).coeff (Nat.log 3 n) ≠ 0 := by
    rw [digit_coeff, Ne, ZMod.natCast_eq_zero_iff]
    have hp : 0 < 3 ^ Nat.log 3 n := by positivity
    have hlo := (Nat.le_div_iff_mul_le hp).mpr (by simpa using lo :
      1 * 3 ^ Nat.log 3 n ≤ n)
    have hhi : n / 3 ^ Nat.log 3 n < 3 :=
      (Nat.div_lt_iff_lt_mul hp).mpr (by rwa [pow_succ'] at hi)
    omega
  refine ⟨fun h => hnz (by rw [h, coeff_zero]), natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_le_iff_coeff_eq_zero.mpr ?_) hnz⟩
  intro i hi'
  have lt : n < 3 ^ i := hi.trans_le (Nat.pow_le_pow_right (by decide) hi')
  rw [digit_coeff, Nat.div_eq_of_lt lt, Nat.cast_zero]

-- For equal lengths the quotient is a nonzero scalar. Each occupied
-- digit of a remains occupied in b, so digit by digit a ≤ 2b.
private theorem support_bound (a b : ℕ)
    (h : ∀ i : ℕ, 3 ∣ b / 3 ^ i → 3 ∣ a / 3 ^ i) : a ≤ 2 * b := by
  induction a using Nat.strong_induction_on generalizing b with
  | h a ih =>
    by_cases ha : a = 0
    · simp [ha]
    have h0 := h 0
    simp only [pow_zero, Nat.div_one] at h0
    have hrest : a / 3 ≤ 2 * (b / 3) := by
      apply ih _ (Nat.div_lt_self (by omega) (by decide)) (b / 3)
      intro i
      simpa only [Nat.div_div_eq_div_mul, pow_succ'] using h (i + 1)
    omega

private theorem size_bound {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hd : tpoly a ∣ tpoly b) : a ≤ 2 * b := by
  by_cases hab : a ≤ b
  · omega
  obtain ⟨q, hq⟩ := hd
  obtain ⟨hna, hda⟩ := top_digit a ha
  obtain ⟨hnb, hdb⟩ := top_digit b hb
  have hnq : q ≠ 0 := fun h => hnb (by rw [hq, h, mul_zero])
  have hlog := Nat.log_mono_right (b := 3) (le_of_not_ge hab)
  rw [hq, natDegree_mul hna hnq, hda] at hdb
  have he := eq_C_of_natDegree_eq_zero (p := q) (by omega)
  have hc : q.coeff 0 ≠ 0 := fun h => hnq (he.trans (by rw [h, map_zero]))
  rw [he] at hq
  apply support_bound
  intro i
  rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff,
    ← digit_coeff, ← digit_coeff, hq, coeff_mul_C]
  exact fun h => (mul_eq_zero.mp h).resolve_right hc

-- Equality needs no carryless condition. The quotient is 1.
def H1 : Prop := ∀ m : ℕ, m % 3 = 1 → sigma m = 2 * m → Even m

-- Strictly abundant, with no factor of 3 in the divisor sum.
def H2 : Prop := ∀ m : ℕ, m % 3 = 1 → 2 * m < sigma m → ¬ 3 ∣ sigma m →
  tpoly (2 * m) ∣ tpoly (sigma m) → Even m

-- All trailing zeros have been removed. In particular sigma m ≥ 3^e * m.
def H3 : Prop := ∀ m e r : ℕ, 0 < m → ¬ 3 ∣ m → 0 < e → ¬ 3 ∣ r →
  sigma m = 3 ^ e * r → m ≤ r → tpoly (2 * m) ∣ tpoly r → Even m

theorem main : H1 → H2 → H3 → OMA.R_oeis_a325808_R1.H1 := by
  intro h1 h2 h3 m hm h3m hlarge hd
  by_cases hs : 3 ∣ sigma m
  · obtain ⟨e, r, hr, he⟩ :=
      Nat.exists_eq_pow_mul_and_not_dvd (by omega : sigma m ≠ 0) 3 (by decide)
    have ep : 0 < e := by
      by_contra! h
      rw [he, show e = 0 by omega, pow_zero, one_mul] at hs
      exact hr hs
    have rp : 0 < r := by omega
    rw [he] at hd
    have hdiv := strip (by omega : ¬ 3 ∣ 2 * m) e hd
    have bound := size_bound (by omega : 0 < 2 * m) rp hdiv
    exact h3 m e r hm h3m ep hr he (by omega) hdiv
  · have hu := unit_sum h3m hs
    rcases hlarge.eq_or_lt with he | hl
    · exact h1 m hu he.symm
    · exact h2 m hu hl hs hd

end OMA.R_oeis_a325808_R1_H1_R1
