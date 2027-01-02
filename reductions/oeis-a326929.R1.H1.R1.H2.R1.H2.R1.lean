import OMAReductions.R_oeis_a326929_R1_H1_R1_H2_R1

-- Reduction oeis-a326929.R1.H1.R1.H2.R1.H2.R1 of step oeis-a326929.R1.H1.R1.H2.R1.H2
-- Credit: @Pampasgras

/-!
Reduction of `oeis-a326929.R1.H1.R1.H2.R1.H2`: odd squarefree products `u * p`
where `u = ∏ x ∈ S, x` (`|S| ≥ 3`, primes `≡ 1 mod 10`, every digit of `u` at most `3`)
and `p` is prime with `p ≡ 3 (mod 10)`.

This file proves four structural results and decomposes the residual problem into
three sharper, disjoint cases (`H1`, `H2`, `H3`):
1. Sharp `|S|`-independent bounds on `∏_{x ∈ S} (x + 1) / u`:
   `11 ∈ S → 131 ∉ S`, and counting odd-length palindromes with digits `≤ 3`
   (`≤ 4^m` of length `2m + 1`) gives `∑_{x ≥ 10^4} 1/x < 1/600`, yielding
   `1000 * ∏ (x+1) ≤ 1104 * u` (general), `≤ 1020 * u` (`11 ∉ S`),
   and `≤ 1012 * u` (`11, 131 ∉ S`, forced whenever the mean `M` is odd).
   This eliminates ~65% of all `|S|` for `p = 3` and `M % 10 = 2`, and ~81% for `M % 10 = 7`.
2. Complete elimination of `3 ≤ |S| ≤ 19` (`4 ≤ Ω(u * p) ≤ 20`, forcing `|S| ≥ 20`
   and `Nat.log 10 u ≥ 349525`) via an active-multiset carry-free prefix tree
   verified in the Lean kernel (zero analytic exceptions).
3. Universal `|S|`-independent isolated-sparse-prime obstructions:
   no `x ∈ S` satisfies `x % 10^(Nat.log 10 (M / ((x+1)/2)) + 4) = 1`,
   and if `p > 3` then `p % 10^(Nat.log 10 (2 * m) + 4) ≠ 3`.
4. Structural split into `p = 3` (`H1`), `p ≥ 313 ∧ M % 10 = 2` (`H2`),
   and `p ≥ 313 ∧ M % 10 = 7` (`H3`, forcing `p % 4 = 1` and `∀ x ∈ S, x % 4 = 1`).
-/

namespace OMA.R_oeis_a326929_R1_H1_R1_H2_R1_H2_R1
open Finset OMA.S_oeis_a326929 OMA.R_oeis_a326929_R1_H1_R1

/-! ### Part 1: Basic divisibility, carry-free multiplication, and reversal windows -/

private lemma prod_mod_ten_one {S : Finset ℕ} (hS : ∀ x ∈ S, x % 10 = 1) :
    (∏ x ∈ S, x) % 10 = 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, Nat.mul_mod, hS a (mem_insert_self _ _),
      ih (fun x hx => hS x (mem_insert_of_mem hx))]

private lemma prod_pos_of_primes {S : Finset ℕ} (hS : ∀ x ∈ S, x.Prime) :
    0 < ∏ x ∈ S, x :=
  Finset.prod_pos (fun x hx => (hS x hx).pos)

private lemma dvd_u_mod_ten {S : Finset ℕ} (hS : ∀ x ∈ S, x.Prime ∧ x % 10 = 1)
    {d : ℕ} (hd : d ∣ ∏ x ∈ S, x) : d % 10 = 1 := by
  induction S using Finset.induction_on generalizing d with
  | empty =>
    simp only [prod_empty, Nat.dvd_one] at hd
    rw [hd]
  | @insert a s ha ih =>
    rw [prod_insert ha] at hd
    have hp := (hS a (mem_insert_self _ _)).1
    have ha1 := (hS a (mem_insert_self _ _)).2
    have hcop : Nat.Coprime a (∏ x ∈ s, x) := Nat.Coprime.prod_right fun x hx =>
      hp.coprime_iff_not_dvd.mpr fun hdiv => ha ((Nat.prime_dvd_prime_iff_eq hp
        (hS x (mem_insert_of_mem hx)).1).mp hdiv ▸ hx)
    obtain ⟨d1, d2, hd1, hd2, rfl⟩ := Nat.dvd_mul.mp hd
    have h2 := ih (fun x hx => hS x (mem_insert_of_mem hx)) hd2
    rcases (Nat.dvd_prime hp).mp hd1 with rfl | rfl
    · simpa using h2
    · rw [Nat.mul_mod, ha1, h2]

private lemma dvd_up_mod_ten {S : Finset ℕ} {p : ℕ}
    (hS : ∀ x ∈ S, x.Prime ∧ x % 10 = 1) (hp : p.Prime) (hp3 : p % 10 = 3)
    {d : ℕ} (hd : d ∣ (∏ x ∈ S, x) * p) : d % 10 = 1 ∨ d % 10 = 3 := by
  obtain ⟨d1, d2, hd1, hd2, rfl⟩ := Nat.dvd_mul.mp hd
  have h1 := dvd_u_mod_ten hS hd1
  rcases (Nat.dvd_prime hp).mp hd2 with rfl | rfl
  · left; simpa using h1
  · right; rw [Nat.mul_mod, h1, hp3]

private lemma up_ne_zero {S : Finset ℕ} {p : ℕ}
    (hS : ∀ x ∈ S, x.Prime ∧ x % 10 = 1) (hp : p.Prime) :
    (∏ x ∈ S, x) * p ≠ 0 :=
  Nat.mul_ne_zero (prod_pos_of_primes (fun x hx => (hS x hx).1)).ne' hp.ne_zero

private lemma dvd_up_pal {S : Finset ℕ} {p : ℕ}
    (hS : ∀ x ∈ S, x.Prime ∧ x % 10 = 1) (hp : p.Prime)
    (hpal : ∀ d ∈ ((∏ x ∈ S, x) * p).divisors, Pal d)
    {d : ℕ} (hd : d ∣ (∏ x ∈ S, x) * p) : Pal d :=
  hpal d (Nat.mem_divisors.mpr ⟨hd, up_ne_zero hS hp⟩)

private lemma mul_mod_ten_lt_ten {S : Finset ℕ} {p : ℕ}
    (hS : ∀ x ∈ S, x.Prime ∧ x % 10 = 1) (hp : p.Prime) (hp3 : p % 10 = 3)
    {x y : ℕ} (hxy : x * y ∣ (∏ z ∈ S, z) * p) :
    (x % 10) * (y % 10) < 10 ∧ (x * y) % 10 = (x % 10) * (y % 10) := by
  have hx := dvd_up_mod_ten hS hp hp3 ((dvd_mul_right x y).trans hxy)
  have hy := dvd_up_mod_ten hS hp hp3 ((dvd_mul_left y x).trans hxy)
  have hxy_d := dvd_up_mod_ten hS hp hp3 hxy
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · simp [Nat.mul_mod, hx, hy]
  · simp [Nat.mul_mod, hx, hy]
  · simp [Nat.mul_mod, hx, hy]
  · exfalso
    rw [Nat.mul_mod, hx, hy] at hxy_d
    omega

private lemma prod_log_add {S : Finset ℕ} {p : ℕ}
    (hS : ∀ x ∈ S, x.Prime ∧ x % 10 = 1) (hp : p.Prime) (hp3 : p % 10 = 3)
    (hpal : ∀ d ∈ ((∏ x ∈ S, x) * p).divisors, Pal d)
    {x y : ℕ} (hxy : x * y ∣ (∏ z ∈ S, z) * p) :
    Nat.log 10 (x * y) = Nat.log 10 x + Nat.log 10 y := by
  have hne := up_ne_zero hS hp
  have hxne := ne_zero_of_dvd_ne_zero hne ((dvd_mul_right x y).trans hxy)
  have hyne := ne_zero_of_dvd_ne_zero hne ((dvd_mul_left y x).trans hxy)
  have wx := pal_at_log hxne (dvd_up_pal hS hp hpal ((dvd_mul_right x y).trans hxy))
  have wy := pal_at_log hyne (dvd_up_pal hS hp hpal ((dvd_mul_left y x).trans hxy))
  have pxy := dvd_up_pal hS hp hpal hxy
  obtain ⟨hlt, heq⟩ := mul_mod_ten_lt_ten hS hp hp3 hxy
  let k := Nat.log 10 x + Nat.log 10 y
  have lo : (x % 10) * (y % 10) * 10 ^ k ≤ x * y := by
    unfold k; rw [pow_add, mul_mul_mul_comm]; exact Nat.mul_le_mul wx.2.1 wy.2.1
  have hi : x * y < (x % 10 + 1) * (y % 10 + 1) * 10 ^ k := by
    unfold k; rw [pow_add, mul_mul_mul_comm]; exact Nat.mul_lt_mul'' wx.2.2 wy.2.2
  have hlo : 10 ^ k ≤ x * y :=
    (show 10 ^ k ≤ (x % 10) * (y % 10) * 10 ^ k by
      simpa using Nat.mul_le_mul_right (10 ^ k) (Nat.mul_pos wx.1 wy.1)).trans lo
  have hhi : x * y < 100 * 10 ^ k := hi.trans_le (Nat.mul_le_mul_right _ (by
    exact Nat.mul_le_mul (show x % 10 + 1 ≤ 10 by omega) (show y % 10 + 1 ≤ 10 by omega)))
  have win := pal_two_windows pxy hlo hhi
  rw [heq] at win
  rcases win with w | w
  · have u : x * y < 10 * 10 ^ k := w.2.2.trans_le (Nat.mul_le_mul_right _ (by omega))
    exact Nat.log_eq_of_pow_le_of_lt_pow hlo (by simpa only [pow_succ, Nat.mul_comm] using u)
  · exfalso
    have hlt2 := Nat.lt_of_mul_lt_mul_right (w.2.1.trans_lt hi)
    have h1 := dvd_up_mod_ten hS hp hp3 ((dvd_mul_right x y).trans hxy)
    have h2 := dvd_up_mod_ten hS hp hp3 ((dvd_mul_left y x).trans hxy)
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2] at hlt2 hlt

section Products
open Polynomial

private lemma dec_poly {n : ℕ} (hn : n ≠ 0) (pal : Pal n) :
    ∃ P : ℕ[X], P.natDegree = Nat.log 10 n ∧ P.reverse = P ∧ P.eval 10 = n ∧
      ∀ i, P.coeff i = n / 10 ^ i % 10 := by
  let l := Nat.digits 10 n
  let k := Nat.log 10 n
  have hl : l.length = k + 1 := Nat.length_digits 10 n (by decide) hn
  have hp : 0 < l.length := by omega
  have rev : l.reverse = l := pal
  let P := Polynomial.ofFn l.length (fun i => l[i.val])
  have coeff (i : ℕ) (h : i < l.length) : P.coeff i = l[i] :=
    Polynomial.ofFn_coeff_eq_val_of_lt _ h
  have nz : P.coeff k ≠ 0 := by
    rw [coeff _ (by omega)]
    have g := Nat.getLast_digit_ne_zero 10 hn
    rw [List.getLast_eq_getElem] at g
    have he : (Nat.digits 10 n).length - 1 = k := by change l.length - 1 = k; omega
    simpa only [l, he] using g
  have hd : P.natDegree = k := by
    have lo := Polynomial.le_natDegree_of_ne_zero nz
    have hi := Polynomial.ofFn_natDegree_lt hp (fun i => l[i.val])
    change P.natDegree < l.length at hi
    omega
  refine ⟨P, hd, ?_, ?_, ?_⟩
  · ext i
    rw [Polynomial.coeff_reverse, hd]
    by_cases hi : i ≤ k
    · rw [Polynomial.revAt_le hi, coeff _ (by omega), coeff _ (by omega)]
      have hr : i < l.reverse.length := by rw [rev]; omega
      have he := List.getElem_reverse (l := l) hr
      calc
        l[k - i] = l[l.length - 1 - i] := by congr 1; omega
        _ = l.reverse[i] := he.symm
        _ = l[i] := by congr 1
    · rw [Polynomial.revAt_eq_self_of_lt (Nat.lt_of_not_ge hi)]
  · rw [show P = Polynomial.ofFn l.length (fun i => l[i.val]) from rfl,
        Polynomial.ofFn_eq_sum_monomial, Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_monomial]
    rw [← digits_as_fin_sum]
    exact Nat.ofDigits_digits 10 n
  · intro i
    rw [← Nat.getD_digits n i (by decide : 2 ≤ 10)]
    by_cases small : i < l.length
    · exact (coeff i small).trans (List.getD_eq_getElem l 0 small).symm
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      exact (List.getD_eq_default l 0 (not_lt.mp small)).symm

private lemma carry_free {S : Finset ℕ} {p : ℕ}
    (hS : ∀ x ∈ S, x.Prime ∧ x % 10 = 1) (hp : p.Prime) (hp3 : p % 10 = 3)
    (hpal : ∀ d ∈ ((∏ x ∈ S, x) * p).divisors, Pal d)
    {x y : ℕ} (h : x * y ∣ (∏ z ∈ S, z) * p) (i : ℕ) :
    (∑ e ∈ antidiagonal i, (x / 10 ^ e.1 % 10) * (y / 10 ^ e.2 % 10)) =
      x * y / 10 ^ i % 10 := by
  have ht0 := up_ne_zero hS hp
  have hxy := ne_zero_of_dvd_ne_zero ht0 h
  have dx := (dvd_mul_right x y).trans h
  have dy := (dvd_mul_left y x).trans h
  obtain ⟨P, dP, rP, vP, cP⟩ := dec_poly (ne_zero_of_dvd_ne_zero ht0 dx) (dvd_up_pal hS hp hpal dx)
  obtain ⟨Q, dQ, rQ, vQ, cQ⟩ := dec_poly (ne_zero_of_dvd_ne_zero ht0 dy) (dvd_up_pal hS hp hpal dy)
  have logeq := prod_log_add hS hp hp3 hpal h
  let A := P * Q
  have rev : A.reverse = A := by unfold A; rw [Polynomial.reverse_mul_of_domain, rP, rQ]
  have val : A.eval 10 = x * y := by unfold A; rw [Polynomial.eval_mul, vP, vQ]
  have deg : A.natDegree = Nat.log 10 (x * y) := by
    have nP : P ≠ 0 := fun hz => hxy (by rw [hz, Polynomial.eval_zero] at vP; rw [← vP, zero_mul])
    have nQ : Q ≠ 0 := fun hz => hxy (by rw [hz, Polynomial.eval_zero] at vQ; rw [← vQ, mul_zero])
    unfold A
    rw [Polynomial.natDegree_mul nP nQ, dP, dQ, logeq]
  let l := List.ofFn (fun i : Fin (A.natDegree + 1) => A.coeff i)
  have same : l = Nat.digits 10 (x * y) := by
    have pal := List.Palindrome.of_reverse_eq (dvd_up_pal hS hp hpal h)
    apply palindrome_coeffs_unique (pal_poly_coeffs A rev) pal
    · rw [List.length_ofFn, deg, Nat.length_digits 10 (x * y) (by decide) hxy]
    · exact fun _ hd => Nat.digits_lt_base (by decide) hd
    · rw [poly_coeffs_value A _ le_rfl, val, Nat.ofDigits_digits]
  have he : A.coeff i = l.getD i 0 := by
    by_cases b : i < A.natDegree + 1
    · have hlen : l.length = A.natDegree + 1 := List.length_ofFn
      rw [List.getD_eq_getElem l 0 (show i < l.length by omega)]
      simp only [l, List.getElem_ofFn]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
        List.getD_eq_default l 0 (show l.length ≤ i by
          change (List.ofFn _).length ≤ i
          rw [List.length_ofFn]; omega)]
  rw [same, Nat.getD_digits _ _ (by decide : 2 ≤ 10)] at he
  simpa only [A, Polynomial.coeff_mul, cP, cQ] using he

end Products

private lemma digit_le_of_dvd_u {S : Finset ℕ} {p : ℕ}
    (hS : ∀ x ∈ S, x.Prime ∧ x % 10 = 1) (hp : p.Prime) (hp3 : p % 10 = 3)
    (hpal : ∀ d ∈ ((∏ x ∈ S, x) * p).divisors, Pal d)
    (hdig : ∀ i, (∏ x ∈ S, x) / 10 ^ i % 10 ≤ 3)
    {d : ℕ} (hd : d ∣ ∏ x ∈ S, x) (i : ℕ) : d / 10 ^ i % 10 ≤ 3 := by
  obtain ⟨q, hq⟩ := hd
  have hdiv : d * q ∣ (∏ x ∈ S, x) * p := hq.symm.dvd.trans (dvd_mul_right _ _)
  have hq1 : q % 10 = 1 := dvd_u_mod_ten hS ⟨d, by rw [mul_comm]; exact hq⟩
  have hcf := carry_free hS hp hp3 hpal hdiv i
  have hmem : (i, 0) ∈ antidiagonal i := by simp
  have hle := Finset.single_le_sum (f := fun e : ℕ × ℕ => (d / 10 ^ e.1 % 10) * (q / 10 ^ e.2 % 10))
    (fun _ _ => Nat.zero_le _) hmem
  rw [hcf, ← hq] at hle
  simp only [pow_zero, Nat.div_one, hq1, mul_one] at hle
  exact hle.trans (hdig i)

private lemma ends_le_u {S : Finset ℕ} {p : ℕ}
    (hS : ∀ x ∈ S, x.Prime ∧ x % 10 = 1) (hp : p.Prime) (hp3 : p % 10 = 3)
    (hpal : ∀ d ∈ ((∏ x ∈ S, x) * p).divisors, Pal d)
    {x y : ℕ} (h : x * y ∣ ∏ z ∈ S, z) {i : ℕ} (hi : 0 < i) :
    x / 10 ^ i % 10 + y / 10 ^ i % 10 ≤ x * y / 10 ^ i % 10 := by
  have hx1 := dvd_u_mod_ten hS ((dvd_mul_right x y).trans h)
  have hy1 := dvd_u_mod_ten hS ((dvd_mul_left y x).trans h)
  let f := fun e : ℕ × ℕ => (x / 10 ^ e.1 % 10) * (y / 10 ^ e.2 % 10)
  have sub : {(0, i), (i, 0)} ⊆ antidiagonal i := by simp [insert_subset_iff]
  have b := sum_le_sum_of_subset (f := f) sub
  rw [sum_pair (by simp [hi.ne, hi.ne'])] at b
  rw [← carry_free hS hp hp3 hpal (h.trans (dvd_mul_right _ _)) i]
  simpa only [f, pow_zero, Nat.div_one, hx1, hy1, one_mul, mul_one, add_comm] using b

section Reverse
variable (rev : ℕ → ℕ → ℕ)
variable (z : ∀ n, rev 0 n = 0)
variable (s : ∀ h n, rev (h + 1) n = n % 10 * 10 ^ h + rev h (n / 10))
include z s

private lemma rev_zero (h : ℕ) : rev h 0 = 0 := by
  induction h with
  | zero => exact z _
  | succ h ih => simp [s, ih]

private lemma rev_mod (h x : ℕ) : rev h (x % 10 ^ h) = rev h x := by
  induction h generalizing x with
  | zero => rw [z, z]
  | succ h ih =>
    rw [s, s h x, pow_succ, Nat.mod_mul_left_mod, Nat.mod_mul_left_div_self, ih]

private lemma rev_step (i x : ℕ) : rev (i + 1) x = 10 * rev i x + x / 10 ^ i % 10 := by
  induction i generalizing x with
  | zero => simp [s, z]
  | succ i ih =>
    rw [s, ih, s i x, Nat.div_div_eq_div_mul, pow_succ']
    ring

private lemma rev_const_mod {i x d : ℕ} (hd : d < 10) (h : x % 10 ^ (i + 1) = d) :
    rev (i + 1) x = d * 10 ^ i := by
  rw [← rev_mod rev z s, h, s, Nat.mod_eq_of_lt hd, Nat.div_eq_of_lt hd, rev_zero rev z s, add_zero]

private lemma rev_list (h : ℕ) (l : List ℕ) (digits : ∀ x ∈ l, x < 10) :
    rev h (Nat.ofDigits 10 l) * 10 ^ l.length ≤ Nat.ofDigits 10 l.reverse * 10 ^ h ∧
    Nat.ofDigits 10 l.reverse * 10 ^ h < (rev h (Nat.ofDigits 10 l) + 1) * 10 ^ l.length := by
  induction h generalizing l with
  | zero =>
    simp only [z, zero_mul, pow_zero, mul_one, zero_add, one_mul, Nat.zero_le, true_and]
    rw [← List.length_reverse (as := l)]
    exact Nat.ofDigits_lt_base_pow_length (by decide) (fun d h => digits d (List.mem_reverse.mp h))
  | succ h ih =>
    cases l with
    | nil => simp [rev_zero rev z s]
    | cons a l =>
      have ha : a < 10 := digits a (by simp)
      obtain ⟨lo, hi⟩ := ih l (fun x hx => digits x (by simp [hx]))
      rw [Nat.ofDigits_cons, List.reverse_cons, Nat.ofDigits_append,
        List.length_reverse, Nat.ofDigits_singleton, List.length_cons,
        s, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt ha, Nat.zero_add, pow_succ, pow_succ]
      constructor <;> linarith only [lo, hi]

private lemma high_window {n k : ℕ} (hn : n ≠ 0) (hp : Pal n) (hk : Nat.log 10 n = k) (a : ℕ) :
    rev (a + 1) n * 10 ^ k ≤ n * 10 ^ a ∧ n * 10 ^ a < (rev (a + 1) n + 1) * 10 ^ k := by
  have w := rev_list rev z s (a + 1) (Nat.digits 10 n) (fun _ h => Nat.digits_lt_base (by decide) h)
  unfold Pal at hp
  rw [hp, Nat.ofDigits_digits, Nat.length_digits 10 n (by decide) hn, hk, pow_succ, pow_succ] at w
  constructor <;> linarith only [w.1, w.2]

private lemma rev_mod_ten_eq_lead {n k : ℕ} (hk : Nat.log 10 n = k) :
    rev (k + 1) n % 10 = n / 10 ^ k := by
  have hlt : n / 10 ^ k < 10 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_succ', ← hk]
    exact Nat.lt_pow_succ_log_self (by decide) n
  rw [rev_step rev z s k n, Nat.mul_add_mod, Nat.mod_mod]
  exact Nat.mod_eq_of_lt hlt

private lemma rev_bounds_of_ne_zero (n k : ℕ) :
    (n % 10) * 10 ^ k ≤ rev (k + 1) n ∧ rev (k + 1) n < (n % 10 + 1) * 10 ^ k := by
  have hrev_lt : ∀ h x, rev h x < 10 ^ h := by
    intro h
    induction h with
    | zero => intro x; simp [z]
    | succ h ih =>
      intro x
      rw [s, pow_succ]
      have hx := Nat.mod_lt x (by decide : 0 < 10)
      have hy := Nat.mul_le_mul_right (10 ^ h) (show x % 10 ≤ 9 by omega)
      have := ih (x / 10)
      omega
  rw [s]
  have := hrev_lt k (n / 10)
  constructor <;> linarith only [this, Nat.zero_le (rev k (n / 10))]

end Reverse

/-! ### Part 2: Sharp `|S|`-independent bounds on `∏_{x ∈ S} (x + 1) / u` -/

private lemma not_both_11_131 {S : Finset ℕ} {p : ℕ}
    (hS : ∀ x ∈ S, x.Prime ∧ x % 10 = 1) (hp : p.Prime) (hp3 : p % 10 = 3)
    (hpal : ∀ d ∈ ((∏ x ∈ S, x) * p).divisors, Pal d)
    (hdig : ∀ i, (∏ x ∈ S, x) / 10 ^ i % 10 ≤ 3)
    (h11 : 11 ∈ S) : 131 ∉ S := by
  intro h131
  have hsub : ({11, 131} : Finset ℕ) ⊆ S := by
    intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hdvd : (∏ x ∈ ({11, 131} : Finset ℕ), x) ∣ ∏ x ∈ S, x :=
    prod_dvd_prod_of_subset _ _ (fun x : ℕ => x) hsub
  rw [prod_pair (by decide : (11 : ℕ) ≠ 131)] at hdvd
  have h4 := digit_le_of_dvd_u hS hp hp3 hpal hdig hdvd 1
  norm_num at h4

private lemma small_prime_in_S {x : ℕ} (hx : x.Prime) (hx1 : x % 10 = 1)
    (hpal : Pal x) (hdig : ∀ i, x / 10 ^ i % 10 ≤ 3) (hlt : x < 10000) :
    x = 11 ∨ x = 101 ∨ x = 131 := by
  have hlg_lt : Nat.log 10 x < 4 := Nat.log_lt_of_lt_pow hx.ne_zero hlt
  have hw := pal_at_log hx.ne_zero hpal
  rw [hx1] at hw
  interval_cases hlg : Nat.log 10 x
  · have : x < 2 := by simpa [hlg] using hw.2.2
    have := hx.two_le; omega
  · by_contra! h
    have hev := prime_log_even hx h.1 hpal
    rw [hlg] at hev; exact (by decide : ¬ Even 1) hev
  · have hlo : 100 ≤ x := by simpa [hlg] using hw.2.1
    have hhi : x < 200 := by simpa [hlg] using hw.2.2
    have hd1 : x / 10 % 10 ≤ 3 := by simpa using hdig 1
    have hcases : x = 101 ∨ x = 111 ∨ x = 121 ∨ x = 131 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact ((by decide : ¬ Nat.Prime 111) hx).elim
    · exact ((by decide : ¬ Nat.Prime 121) hx).elim
    · exact Or.inr (Or.inr rfl)
  · have h11 : x ≠ 11 := by
      intro h; subst h; norm_num at hlg
    have hev := prime_log_even hx h11 hpal
    rw [hlg] at hev; exact ((by decide : ¬ Even 3) hev).elim

private lemma card_pal_digits_le_three {T : Finset ℕ} {m : ℕ} (_hm : 1 ≤ m)
    (hT : ∀ x ∈ T, x ≠ 0 ∧ Pal x ∧ Nat.log 10 x = 2 * m ∧ x % 10 = 1 ∧
      ∀ i, x / 10 ^ i % 10 ≤ 3) :
    T.card ≤ 4 ^ m := by
  let g : ℕ → Fin m → Fin 4 := fun x i =>
    ⟨min (x / 10 ^ (i.val + 1) % 10) 3, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  have hinj : Set.InjOn g T := by
    intro x hx y hy hxy
    obtain ⟨xne, xpal, xlog, x1, xdig⟩ := hT x hx
    obtain ⟨yne, ypal, ylog, y1, ydig⟩ := hT y hy
    have hlenx : (Nat.digits 10 x).length = 2 * m + 1 := by
      rw [Nat.length_digits 10 x (by decide) xne, xlog]
    have hleny : (Nat.digits 10 y).length = 2 * m + 1 := by
      rw [Nat.length_digits 10 y (by decide) yne, ylog]
    have hdig_eq : Nat.digits 10 x = Nat.digits 10 y := by
      apply List.ext_getElem (by rw [hlenx, hleny])
      intro i hi1 hi2
      have hget (z t : ℕ) (hz : t < (Nat.digits 10 z).length) :
          (Nat.digits 10 z)[t] = z / 10 ^ t % 10 := by
        rw [← Nat.getD_digits z t (by decide : 2 ≤ 10), List.getD_eq_getElem _ _ hz]
      have hsym (z : ℕ) (zpal : Pal z) (zlen : (Nat.digits 10 z).length = 2 * m + 1)
          (j : ℕ) (hj : j ≤ 2 * m) :
          z / 10 ^ (2 * m - j) % 10 = z / 10 ^ j % 10 := by
        have h1 : (Nat.digits 10 z).reverse[j]'(by simp [zlen]; omega) =
            (Nat.digits 10 z)[2 * m - j]'(by rw [zlen]; omega) := by
          rw [List.getElem_reverse]; congr 1; omega
        have h2 : (Nat.digits 10 z).reverse = Nat.digits 10 z := zpal
        rw [← hget z (2 * m - j) (by rw [zlen]; omega), ← h1]
        simp only [h2]
        exact hget z j (by rw [zlen]; omega)
      have hmid : ∀ j, 1 ≤ j → j ≤ m → x / 10 ^ j % 10 = y / 10 ^ j % 10 := by
        intro j hj1 hjm
        have hfe := congrFun hxy ⟨j - 1, by omega⟩
        simp only [g, Fin.mk.injEq, show j - 1 + 1 = j by omega,
          Nat.min_eq_left (xdig j), Nat.min_eq_left (ydig j)] at hfe
        exact hfe
      rw [hget x i hi1, hget y i hi2]
      have hi_le : i ≤ 2 * m := by omega
      by_cases h0 : i = 0
      · subst h0; simp [x1, y1]
      by_cases hle : i ≤ m
      · exact hmid i (by omega) hle
      · rw [show i = 2 * m - (2 * m - i) by omega, hsym x xpal hlenx (2 * m - i) (by omega),
          hsym y ypal hleny (2 * m - i) (by omega)]
        by_cases htop : 2 * m - i = 0
        · rw [htop]; simp [x1, y1]
        · exact hmid (2 * m - i) (by omega) (by omega)
    rw [← Nat.ofDigits_digits 10 x, ← Nat.ofDigits_digits 10 y, hdig_eq]
  have hcard := Finset.card_le_card_of_injOn g (fun _ _ => Finset.mem_univ _) hinj
  simpa using hcard

private lemma geom_sum_inv_25 (M : ℕ) :
    (∑ m ∈ Finset.Ico 2 M, ((1 : ℝ) / 25) ^ m) ≤ (1 : ℝ) / 600 := by
  by_cases hM : M ≤ 2
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
    norm_num
  have hsplit : Finset.Ico 2 M = (Finset.range M) \ (Finset.range 2) := by
    ext k; simp; omega
  have hsub : Finset.range 2 ⊆ Finset.range M := by
    intro k hk; simp only [Finset.mem_range] at hk ⊢; omega
  rw [hsplit, Finset.sum_sdiff_eq_sub hsub, geom_sum_eq (by norm_num : (1 : ℝ) / 25 ≠ 1),
    geom_sum_eq (by norm_num : (1 : ℝ) / 25 ≠ 1)]
  have hpos : (0 : ℝ) ≤ ((1 : ℝ) / 25) ^ M := by positivity
  have hden : (1 : ℝ) / 25 - 1 = -(24 / 25) := by norm_num
  rw [hden]
  linarith

private lemma tail_prod_bound_10000 {S : Finset ℕ} {p : ℕ}
    (hS : ∀ x ∈ S, x.Prime ∧ x % 10 = 1) (hp : p.Prime) (hp3 : p % 10 = 3)
    (hpal : ∀ d ∈ ((∏ x ∈ S, x) * p).divisors, Pal d)
    (hdig : ∀ i, (∏ x ∈ S, x) / 10 ^ i % 10 ≤ 3)
    {T : Finset ℕ} (hTS : T ⊆ S) (hbig : ∀ x ∈ T, 10000 ≤ x) :
    599 * (∏ x ∈ T, (x + 1)) ≤ 600 * (∏ x ∈ T, x) := by
  have hTpos : ∀ x ∈ T, (0 : ℝ) < x := fun x hx =>
    Nat.cast_pos.mpr (hS x (hTS hx)).1.pos
  have hprod_pos : (0 : ℝ) < ∏ x ∈ T, (x : ℝ) := Finset.prod_pos hTpos
  -- Bound ∑_{x ∈ T} 1/x ≤ 1/600 by grouping by Nat.log 10 x = 2*m
  let M := T.sup (fun x => Nat.log 10 x / 2) + 1
  have hsum_le : (∑ x ∈ T, (1 : ℝ) / x) ≤ (1 : ℝ) / 600 := by
    have hpart : T = (Finset.Ico 2 M).biUnion (fun m => T.filter (fun x => Nat.log 10 x = 2 * m)) := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_filter]
      constructor
      · intro hx
        have hxp := (hS x (hTS hx)).1
        have hbigx := hbig x hx
        have h11 : x ≠ 11 := by omega
        have hxdvd : x ∣ (∏ z ∈ S, z) * p :=
          (Finset.dvd_prod_of_mem _ (hTS hx)).trans (dvd_mul_right _ _)
        have hxpal := dvd_up_pal hS hp hpal hxdvd
        obtain ⟨m, hm⟩ := prime_log_even hxp h11 hxpal
        have hlog : Nat.log 10 x = 2 * m := by omega
        have h4 : 4 ≤ Nat.log 10 x := Nat.le_log_of_pow_le (by decide) hbigx
        have hmle : m ≤ T.sup (fun y => Nat.log 10 y / 2) := by
          have := Finset.le_sup (f := fun y => Nat.log 10 y / 2) hx
          omega
        exact ⟨m, ⟨by omega, by unfold M; omega⟩, hx, hlog⟩
      · rintro ⟨_, _, hx, _⟩; exact hx
    have hdisj : Set.PairwiseDisjoint (↑(Finset.Ico 2 M) : Set ℕ)
        (fun m => T.filter (fun x => Nat.log 10 x = 2 * m)) := by
      intro m1 _ m2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter] at hx1 hx2
      omega
    conv_lhs => rw [hpart]
    rw [Finset.sum_biUnion hdisj]
    have hterm : ∀ m ∈ Finset.Ico 2 M,
        (∑ x ∈ T.filter (fun x => Nat.log 10 x = 2 * m), (1 : ℝ) / x) ≤ ((1 : ℝ) / 25) ^ m := by
      intro m hm
      have hm1 : 1 ≤ m := by simp only [Finset.mem_Ico] at hm; omega
      let Tm := T.filter (fun x => Nat.log 10 x = 2 * m)
      have hcard : Tm.card ≤ 4 ^ m := by
        apply card_pal_digits_le_three hm1
        intro x hx
        simp only [Tm, Finset.mem_filter] at hx
        have hxdvd : x ∣ ∏ z ∈ S, z := Finset.dvd_prod_of_mem _ (hTS hx.1)
        exact ⟨(hS x (hTS hx.1)).1.ne_zero,
          dvd_up_pal hS hp hpal (hxdvd.trans (dvd_mul_right _ _)),
          hx.2, (hS x (hTS hx.1)).2, digit_le_of_dvd_u hS hp hp3 hpal hdig hxdvd⟩
      have hle_each : ∀ x ∈ Tm, (1 : ℝ) / x ≤ (1 : ℝ) / (100 : ℝ) ^ m := by
        intro x hx
        simp only [Tm, Finset.mem_filter] at hx
        have hxpow : (100 : ℕ) ^ m ≤ x := by
          have := Nat.pow_log_le_self 10 (hS x (hTS hx.1)).1.ne_zero
          rw [hx.2, pow_mul] at this
          simpa using this
        have h100pos : (0 : ℝ) < (100 : ℝ) ^ m := by positivity
        exact one_div_le_one_div_of_le h100pos (by exact_mod_cast hxpow)
      calc
        ∑ x ∈ Tm, (1 : ℝ) / x ≤ ∑ _x ∈ Tm, (1 : ℝ) / (100 : ℝ) ^ m := Finset.sum_le_sum hle_each
        _ = (Tm.card : ℝ) * ((1 : ℝ) / (100 : ℝ) ^ m) := by simp
        _ ≤ ((4 : ℝ) ^ m) * ((1 : ℝ) / (100 : ℝ) ^ m) := by
          gcongr; exact_mod_cast hcard
        _ = ((1 : ℝ) / 25) ^ m := by
          rw [mul_one_div, ← div_pow]
          congr 1; norm_num
    exact (Finset.sum_le_sum hterm).trans (geom_sum_inv_25 M)
  have hexp : (∏ x ∈ T, ((x + 1 : ℝ) / x)) ≤ (600 : ℝ) / 599 := by
    have h1 : (∏ x ∈ T, ((x + 1 : ℝ) / x)) ≤ Real.exp (∑ x ∈ T, (1 : ℝ) / x) := by
      rw [Real.exp_sum]
      apply Finset.prod_le_prod
      · intro x hx; positivity
      · intro x hx
        have hxp := hTpos x hx
        rw [show ((x + 1 : ℝ) / x) = (1 : ℝ) / x + 1 by field_simp; ring]
        exact Real.add_one_le_exp _
    have h2 : Real.exp (∑ x ∈ T, (1 : ℝ) / x) ≤ Real.exp ((1 : ℝ) / 600) :=
      Real.exp_le_exp.mpr hsum_le
    have h3 : Real.exp ((1 : ℝ) / 600) ≤ (600 : ℝ) / 599 := by
      have hneg := Real.add_one_le_exp (-(1 : ℝ) / 600)
      rw [show -(1 : ℝ) / 600 = -((1 : ℝ) / 600) by ring, Real.exp_neg] at hneg
      have hpos : (0 : ℝ) < Real.exp ((1 : ℝ) / 600) := Real.exp_pos _
      have h599 : (599 : ℝ) / 600 ≤ (Real.exp ((1 : ℝ) / 600))⁻¹ := by linarith
      have hmul := mul_le_mul_of_nonneg_right h599 hpos.le
      rw [inv_mul_cancel₀ hpos.ne'] at hmul
      linarith
    exact h1.trans (h2.trans h3)
  have hreal : (599 : ℝ) * (∏ x ∈ T, ((x : ℝ) + 1)) ≤ 600 * (∏ x ∈ T, (x : ℝ)) := by
    rw [Finset.prod_div_distrib] at hexp
    have hmul := mul_le_mul_of_nonneg_right hexp hprod_pos.le
    rw [div_mul_cancel₀ _ hprod_pos.ne'] at hmul
    linarith
  exact_mod_cast (show ((599 * (∏ x ∈ T, (x + 1)) : ℕ) : ℝ) ≤ ((600 * (∏ x ∈ T, x) : ℕ) : ℝ) by
    simpa [Nat.cast_prod] using hreal)

private lemma prod_succ_bound_subset {S : Finset ℕ} {p : ℕ}
    (hS : ∀ x ∈ S, x.Prime ∧ x % 10 = 1) (hp : p.Prime) (hp3 : p % 10 = 3)
    (hpal : ∀ d ∈ ((∏ x ∈ S, x) * p).divisors, Pal d)
    (hdig : ∀ i, (∏ x ∈ S, x) / 10 ^ i % 10 ≤ 3)
    {T : Finset ℕ} (hTS : T ⊆ S) :
    (11 ∉ T → 131 ∉ T → 1000 * (∏ x ∈ T, (x + 1)) ≤ 1012 * (∏ x ∈ T, x)) ∧
    (11 ∉ T → 1000 * (∏ x ∈ T, (x + 1)) ≤ 1020 * (∏ x ∈ T, x)) ∧
    (1000 * (∏ x ∈ T, (x + 1)) ≤ 1104 * (∏ x ∈ T, x)) := by
  let B := T.filter (fun x => 10000 ≤ x)
  let A := T.filter (fun x => ¬ 10000 ≤ x)
  have hTB : B ⊆ S := (Finset.filter_subset _ _).trans hTS
  have hB := tail_prod_bound_10000 hS hp hp3 hpal hdig hTB (fun x hx => (Finset.mem_filter.mp hx).2)
  have hprod_u : (∏ x ∈ B, x) * (∏ x ∈ A, x) = ∏ x ∈ T, x :=
    Finset.prod_filter_mul_prod_filter_not T (fun x => 10000 ≤ x) (fun x => x)
  have hprod_w : (∏ x ∈ B, (x + 1)) * (∏ x ∈ A, (x + 1)) = ∏ x ∈ T, (x + 1) :=
    Finset.prod_filter_mul_prod_filter_not T (fun x => 10000 ≤ x) (fun x => x + 1)
  have hA_sub : A ⊆ {11, 101, 131} := by
    intro x hx
    obtain ⟨hxT, hlt⟩ := Finset.mem_filter.mp hx
    have hxdvd : x ∣ ∏ z ∈ S, z := Finset.dvd_prod_of_mem _ (hTS hxT)
    have hcases := small_prime_in_S (hS x (hTS hxT)).1 (hS x (hTS hxT)).2
      (dvd_up_pal hS hp hpal (hxdvd.trans (dvd_mul_right _ _)))
      (digit_le_of_dvd_u hS hp hp3 hpal hdig hxdvd) (by omega)
    simpa using hcases
  have hcomb (cN cD K : ℕ) (hA : cD * (∏ x ∈ A, (x + 1)) ≤ cN * (∏ x ∈ A, x))
      (hconst : 1000 * 600 * cN ≤ K * 599 * cD) (hcD : 0 < cD) :
      1000 * (∏ x ∈ T, (x + 1)) ≤ K * (∏ x ∈ T, x) := by
    have hmul := Nat.mul_le_mul hB hA
    have h1 : 599 * cD * (∏ x ∈ T, (x + 1)) ≤ 600 * cN * (∏ x ∈ T, x) := by
      rw [← hprod_w, ← hprod_u]
      linarith only [hmul]
    have h2 := Nat.mul_le_mul_left 1000 h1
    have h3 := Nat.mul_le_mul_right (∏ x ∈ T, x) hconst
    have hpos : 0 < 599 * cD := by positivity
    apply Nat.le_of_mul_le_mul_left _ hpos
    linarith only [h2, h3]
  -- Enumerate subsets of {11, 101, 131} by membership of 11, 101, 131
  have hA_eq (a b c : Bool) :
      (∀ x, x ∈ A ↔ (a = true ∧ x = 11) ∨ (b = true ∧ x = 101) ∨ (c = true ∧ x = 131)) →
      ∏ x ∈ A, x = (if a then 11 else 1) * (if b then 101 else 1) * (if c then 131 else 1) ∧
      ∏ x ∈ A, (x + 1) = (if a then 12 else 1) * (if b then 102 else 1) * (if c then 132 else 1) := by
    intro hiff
    have heq : A = (if a then {11} else ∅) ∪ ((if b then {101} else ∅) ∪ (if c then {131} else ∅)) := by
      ext x; rw [hiff]; cases a <;> cases b <;> cases c <;> (simp; try tauto)
    rw [heq]
    cases a <;> cases b <;> cases c <;> decide +kernel
  have hmemA : ∀ x, x ∈ A ↔ (decide (11 ∈ A) = true ∧ x = 11) ∨
      (decide (101 ∈ A) = true ∧ x = 101) ∨ (decide (131 ∈ A) = true ∧ x = 131) := by
    intro x
    simp only [decide_eq_true_eq]
    constructor
    · intro hx
      have h := hA_sub hx
      simp only [mem_insert, mem_singleton] at h
      rcases h with rfl | rfl | rfl
      · exact Or.inl ⟨hx, rfl⟩
      · exact Or.inr (Or.inl ⟨hx, rfl⟩)
      · exact Or.inr (Or.inr ⟨hx, rfl⟩)
    · rintro (⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩) <;> exact h
  obtain ⟨hAp, hAw⟩ := hA_eq (decide (11 ∈ A)) (decide (101 ∈ A)) (decide (131 ∈ A)) hmemA
  have hA11 : 11 ∈ A → 11 ∈ T := fun h => (Finset.mem_filter.mp h).1
  have hA131 : 131 ∈ A → 131 ∈ T := fun h => (Finset.mem_filter.mp h).1
  refine ⟨?_, ?_, ?_⟩
  · intro hn11 hn131
    have h1 : decide (11 ∈ A) = false := decide_eq_false (fun h => hn11 (hA11 h))
    have h3 : decide (131 ∈ A) = false := decide_eq_false (fun h => hn131 (hA131 h))
    rw [h1, h3] at hAp hAw
    cases hb : decide (101 ∈ A) <;> rw [hb] at hAp hAw
    · exact hcomb 1 1 1012 (by rw [hAp, hAw]; decide) (by decide) (by decide)
    · exact hcomb 102 101 1012 (by rw [hAp, hAw]; decide) (by decide) (by decide)
  · intro hn11
    have h1 : decide (11 ∈ A) = false := decide_eq_false (fun h => hn11 (hA11 h))
    rw [h1] at hAp hAw
    cases hb : decide (101 ∈ A) <;> cases hc : decide (131 ∈ A) <;> rw [hb, hc] at hAp hAw
    · exact hcomb 1 1 1020 (by rw [hAp, hAw]; decide) (by decide) (by decide)
    · exact hcomb 132 131 1020 (by rw [hAp, hAw]; decide) (by decide) (by decide)
    · exact hcomb 102 101 1020 (by rw [hAp, hAw]; decide) (by decide) (by decide)
    · exact hcomb (102 * 132) (101 * 131) 1020 (by rw [hAp, hAw]; decide) (by decide) (by decide)
  · by_cases h11A : 11 ∈ A
    · have hn131 : 131 ∉ A := fun h => not_both_11_131 hS hp hp3 hpal hdig (hTS (hA11 h11A)) (hTS (hA131 h))
      have h1 : decide (11 ∈ A) = true := decide_eq_true h11A
      have h3 : decide (131 ∈ A) = false := decide_eq_false hn131
      rw [h1, h3] at hAp hAw
      cases hb : decide (101 ∈ A) <;> rw [hb] at hAp hAw
      · exact hcomb 12 11 1104 (by rw [hAp, hAw]; decide) (by decide) (by decide)
      · exact hcomb (12 * 102) (11 * 101) 1104 (by rw [hAp, hAw]; decide) (by decide) (by decide)
    · have h1 : decide (11 ∈ A) = false := decide_eq_false h11A
      rw [h1] at hAp hAw
      cases hb : decide (101 ∈ A) <;> cases hc : decide (131 ∈ A) <;> rw [hb, hc] at hAp hAw
      · exact hcomb 1 1 1104 (by rw [hAp, hAw]; decide) (by decide) (by decide)
      · exact hcomb 132 131 1104 (by rw [hAp, hAw]; decide) (by decide) (by decide)
      · exact hcomb 102 101 1104 (by rw [hAp, hAw]; decide) (by decide) (by decide)
      · exact hcomb (102 * 132) (101 * 131) 1104 (by rw [hAp, hAw]; decide) (by decide) (by decide)

private lemma bernoulli_tail (D r : ℕ) (h : r < D + 1) :
    (D + 1 - r) * (D + 1) ^ r ≤ (D + 1) * D ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have ih' := ih (by omega)
    have hstep : (D + 1 - (r + 1)) * (D + 1) ≤ D * (D + 1 - r) := by
      zify [show r + 1 ≤ D + 1 by omega, show r ≤ D + 1 by omega]
      nlinarith
    calc
      (D + 1 - (r + 1)) * (D + 1) ^ (r + 1)
          = ((D + 1 - (r + 1)) * (D + 1)) * (D + 1) ^ r := by rw [pow_succ']; ring
      _ ≤ (D * (D + 1 - r)) * (D + 1) ^ r := Nat.mul_le_mul_right _ hstep
      _ = D * ((D + 1 - r) * (D + 1) ^ r) := by ring
      _ ≤ D * ((D + 1) * D ^ r) := Nat.mul_le_mul_left D ih'
      _ = (D + 1) * D ^ (r + 1) := by rw [pow_succ']; ring

private lemma long_prod_bernoulli {T : Finset ℕ} {D r : ℕ}
    (hcard : T.card ≤ r) (hr : r < D + 1) (hD : 0 < D) (hT : ∀ x ∈ T, D ≤ x) :
    (D + 1 - r) * (∏ x ∈ T, (x + 1)) ≤ (D + 1) * (∏ x ∈ T, x) := by
  have h1 : D ^ T.card * (∏ x ∈ T, (x + 1)) ≤ (D + 1) ^ T.card * (∏ x ∈ T, x) := by
    have h := Finset.prod_le_prod (s := T) (f := fun x => D * (x + 1)) (g := fun x => (D + 1) * x)
      (fun _ _ => Nat.zero_le _) (fun x hx => by have := hT x hx; nlinarith)
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const] at h
    exact h
  have h2 := bernoulli_tail D T.card (by omega)
  have h3 : (D + 1 - r) ≤ (D + 1 - T.card) := by omega
  have h4 := (Nat.mul_le_mul_right _ h3).trans h2
  have hpos : 0 < D ^ T.card := by positivity
  apply Nat.le_of_mul_le_mul_left _ hpos
  calc
    D ^ T.card * ((D + 1 - r) * ∏ x ∈ T, (x + 1))
        = (D + 1 - r) * (D ^ T.card * ∏ x ∈ T, (x + 1)) := by ring
    _ ≤ (D + 1 - r) * ((D + 1) ^ T.card * ∏ x ∈ T, x) := Nat.mul_le_mul_left _ h1
    _ = ((D + 1 - r) * (D + 1) ^ T.card) * ∏ x ∈ T, x := by ring
    _ ≤ ((D + 1) * D ^ T.card) * ∏ x ∈ T, x := Nat.mul_le_mul_right _ h4
    _ = D ^ T.card * ((D + 1) * ∏ x ∈ T, x) := by ring

/-! ### Part 3: Universal `|S|`-independent isolated-sparse-prime obstructions -/

private lemma no_double_rev {n K R : ℕ} (hd0 : n % 10 ≠ 0)
    (hK : Nat.log 10 n = K) (hRmod : R % 10 = n / 10 ^ K)
    (hRlo : (n % 10) * 10 ^ K ≤ R) (hRhi : R < (n % 10 + 1) * 10 ^ K)
    (heq : n = 2 * R) : False := by
  have hpow : 0 < 10 ^ K := by positivity
  have hlt10 : n / 10 ^ K < 10 := by
    rw [Nat.div_lt_iff_lt_mul hpow, ← pow_succ', ← hK]
    exact Nat.lt_pow_succ_log_self (by decide) n
  have hlo : (n / 10 ^ K) * 10 ^ K ≤ n := Nat.div_mul_le_self n (10 ^ K)
  have hhi : n < (n / 10 ^ K + 1) * 10 ^ K := by
    have := Nat.lt_div_mul_add hpow (a := n)
    linarith
  have ha_lo : 2 * (n % 10) ≤ n / 10 ^ K := by
    by_contra! h
    have : (n / 10 ^ K + 1) * 10 ^ K ≤ 2 * (n % 10) * 10 ^ K :=
      Nat.mul_le_mul_right _ (by omega)
    nlinarith only [hRlo, hhi, heq, this]
  have ha_hi : n / 10 ^ K ≤ 2 * (n % 10) + 1 := by
    by_contra! h
    have : (2 * (n % 10) + 2) * 10 ^ K ≤ (n / 10 ^ K) * 10 ^ K :=
      Nat.mul_le_mul_right _ (by omega)
    nlinarith only [hRhi, hlo, heq, this]
  have hmod10 : n % 10 = (2 * (R % 10)) % 10 := by rw [heq, Nat.mul_mod]
  rw [hRmod] at hmod10
  have hb : n % 10 < 10 := Nat.mod_lt _ (by decide)
  generalize n / 10 ^ K = a at hlt10 ha_lo ha_hi hmod10
  generalize n % 10 = b at hd0 ha_lo ha_hi hmod10 hb
  clear * - hd0 hlt10 ha_lo ha_hi hmod10 hb
  interval_cases b <;> omega

private lemma no_sparse_factor_gen {Mv P : ℕ} (hMv : Mv ≠ 0) (hMv10 : Mv % 10 ≠ 0)
    (hP1 : 1 < P) (hPpal : Pal P) (hMpal : Pal (Mv * ((P + 1) / 2)))
    (hmod : P % 10 ^ (Nat.log 10 Mv + 4) = 1) : False := by
  let rev := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun h f n => n % 10 * 10 ^ h + f (n / 10))
  have rz : ∀ n, rev 0 n = 0 := fun _ => rfl
  have rs : ∀ h n, rev (h + 1) n = n % 10 * 10 ^ h + rev h (n / 10) := fun _ _ => rfl
  let K := Nat.log 10 Mv
  let L := K + 4
  let M := Mv * ((P + 1) / 2)
  have hMne : M ≠ 0 := Nat.mul_ne_zero hMv (by omega)
  have hPne : P ≠ 0 := by omega
  have hPmod10 : P % 10 = 1 := by
    have h10 : 10 ∣ 10 ^ L := dvd_pow_self 10 (by unfold L; omega)
    rw [← Nat.mod_mod_of_dvd P h10, hmod]
  have h2M : 2 * M = Mv * (P + 1) := by
    unfold M
    have : 2 * ((P + 1) / 2) = P + 1 := by omega
    linarith [congrArg (Mv * ·) this]
  -- Exact low digits of M: M % 10^(L-1) = Mv
  have hQ : P = 1 + 10 ^ L * (P / 10 ^ L) := by
    have := Nat.mod_add_div P (10 ^ L)
    rw [hmod] at this; exact this.symm
  have hhalfP : (P + 1) / 2 = 1 + 5 * 10 ^ (K + 3) * (P / 10 ^ L) := by
    set q := P / 10 ^ L
    have hL : 10 ^ L = 10 * 10 ^ (K + 3) := by unfold L; rw [pow_succ']
    have hP1 : P + 1 = 2 * (1 + 5 * 10 ^ (K + 3) * q) := by rw [hQ, hL]; ring
    omega
  have hMv_lt : Mv < 10 ^ (K + 1) := Nat.lt_pow_succ_log_self (by decide) Mv
  have hM_mod_K2 : M % 10 ^ (K + 2) = Mv := by
    have hMeq : M = Mv + 10 ^ (K + 2) * (50 * (P / 10 ^ L) * Mv) := by
      unfold M; rw [hhalfP, show 10 ^ (K + 3) = 10 ^ (K + 2) * 10 by rw [pow_succ]]
      ring
    rw [hMeq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by
      calc Mv < 10 ^ (K + 1) := hMv_lt
        _ ≤ 10 ^ (K + 2) := Nat.pow_le_pow_right (by decide) (by omega))]
  -- rev (K+2) M = 10 * rev (K+1) Mv
  let R := rev (K + 1) Mv
  have hrevM : rev (K + 2) M = 10 * R := by
    rw [← rev_mod rev rz rs (K + 2) M, hM_mod_K2, rev_step rev rz rs (K + 1) Mv]
    rw [Nat.div_eq_of_lt hMv_lt]
    simp [R]
  -- High window of P at depth L = K + 4
  have hlogP_ge : L ≤ Nat.log 10 P := by
    apply Nat.le_log_of_pow_le (by decide)
    by_contra! hlt
    rw [Nat.mod_eq_of_lt hlt] at hmod
    omega
  have hrevP : rev L P = 10 ^ (K + 3) := by
    have := rev_const_mod rev rz rs (i := K + 3) (x := P) (d := 1) (by decide) hmod
    simpa [L] using this
  obtain ⟨hPlo, hPhi⟩ := high_window rev rz rs hPne hPpal rfl (K + 3)
  rw [show K + 3 + 1 = L from rfl, hrevP] at hPlo hPhi
  have hP1hi : (P + 1) * 10 ^ (K + 3) ≤ (10 ^ (K + 3) + 1) * 10 ^ (Nat.log 10 P) := by
    obtain ⟨v, hv⟩ := Nat.pow_dvd_pow 10 (show K + 3 ≤ Nat.log 10 P by unfold L at hlogP_ge; omega)
    rw [hv, Nat.mul_comm (10 ^ (K + 3)) v, ← Nat.mul_assoc] at hPhi ⊢
    exact Nat.mul_le_mul_right _ (Nat.lt_of_mul_lt_mul_right hPhi)
  have hP1lo : 10 ^ (K + 3) * 10 ^ (Nat.log 10 P) < (P + 1) * 10 ^ (K + 3) := by
    have : 0 < 10 ^ (K + 3) := by positivity
    linarith
  -- Bounds on 2 * M
  have h2Mlo : Mv * 10 ^ (K + 3) * 10 ^ (Nat.log 10 P) < 2 * M * 10 ^ (K + 3) := by
    have h := Nat.mul_lt_mul_of_pos_left hP1lo (Nat.pos_of_ne_zero hMv)
    rw [h2M]; linarith only [h]
  have h2Mhi : 2 * M * 10 ^ (K + 3) ≤ Mv * (10 ^ (K + 3) + 1) * 10 ^ (Nat.log 10 P) := by
    have h := Nat.mul_le_mul_left Mv hP1hi
    rw [h2M]; linarith only [h]
  -- Determine Nat.log 10 M ∈ {K + log P - 1, K + log P}
  have hMv_ge : 10 ^ K ≤ Mv := Nat.pow_log_le_self 10 hMv
  have h2M_gt : 10 ^ (K + Nat.log 10 P) < 2 * M := by
    have hpow : 0 < 10 ^ (K + 3) := by positivity
    apply Nat.lt_of_mul_lt_mul_right (a := 10 ^ (K + 3))
    calc
      10 ^ (K + Nat.log 10 P) * 10 ^ (K + 3)
          = 10 ^ K * 10 ^ (K + 3) * 10 ^ (Nat.log 10 P) := by rw [pow_add]; ring
      _ ≤ Mv * 10 ^ (K + 3) * 10 ^ (Nat.log 10 P) := by gcongr
      _ < 2 * M * 10 ^ (K + 3) := h2Mlo
  have h2M_lt : 2 * M < 10 ^ (K + 1 + Nat.log 10 P) := by
    have hpow : 0 < 10 ^ (K + 3) := by positivity
    apply Nat.lt_of_mul_lt_mul_right (a := 10 ^ (K + 3))
    have hstep : Mv * (10 ^ (K + 3) + 1) < 10 ^ (K + 1) * 10 ^ (K + 3) := by
      have h1 : Mv + 1 ≤ 10 ^ (K + 1) := hMv_lt
      have h2 : Mv < 10 ^ (K + 3) := hMv_lt.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      nlinarith
    calc
      2 * M * 10 ^ (K + 3) ≤ Mv * (10 ^ (K + 3) + 1) * 10 ^ (Nat.log 10 P) := h2Mhi
      _ < 10 ^ (K + 1) * 10 ^ (K + 3) * 10 ^ (Nat.log 10 P) := by gcongr
      _ = 10 ^ (K + 1 + Nat.log 10 P) * 10 ^ (K + 3) := by rw [pow_add]; ring
  have hlogP_pos : 1 ≤ Nat.log 10 P := by unfold L at hlogP_ge; omega
  have hlogM_cases : Nat.log 10 M = K + Nat.log 10 P - 1 ∨ Nat.log 10 M = K + Nat.log 10 P := by
    have hM_lo : 10 ^ (K + Nat.log 10 P - 1) ≤ M := by
      have heq : 10 ^ (K + Nat.log 10 P) = 10 * 10 ^ (K + Nat.log 10 P - 1) := by
        conv_lhs => rw [show K + Nat.log 10 P = (K + Nat.log 10 P - 1) + 1 by omega]
        rw [pow_succ']
      omega
    have hM_hi : M < 10 ^ (K + Nat.log 10 P + 1) := by
      rw [show K + Nat.log 10 P + 1 = K + 1 + Nat.log 10 P by omega]; omega
    have h1 := Nat.le_log_of_pow_le (by decide) hM_lo
    have h2 := Nat.log_lt_of_lt_pow hMne hM_hi
    omega
  -- High window of M at depth K + 2
  obtain ⟨hMlo, hMhi⟩ := high_window rev rz rs hMne hMpal rfl (K + 1)
  rw [show K + 1 + 1 = K + 2 from rfl, hrevM] at hMlo hMhi
  -- Error term: 100 * Mv < 10^(K+3)
  have herr : 100 * Mv < 10 ^ (K + 3) := by
    rw [show K + 3 = K + 1 + 2 by omega, pow_add]; norm_num; omega
  have hPpos : 0 < 10 ^ (Nat.log 10 P) := by positivity
  have hK3pos : 0 < 10 ^ (K + 3) := by positivity
  rcases hlogM_cases with hlogM | hlogM
  · -- Case 1: log M = K + log P - 1 => R = 5 * Mv
    have hscale : 10 ^ (K + 1) = 100 * 10 ^ (K - 1) ∨ K = 0 := by
      by_cases hK0 : K = 0
      · right; exact hK0
      · left; rw [show K + 1 = (K - 1) + 2 by omega, pow_add]; ring
    have h100M : 20 * R * 10 ^ (Nat.log 10 P) ≤ 2 * M * 100 ∧
        2 * M * 100 < (20 * R + 2) * 10 ^ (Nat.log 10 P) := by
      have heq1 : 10 ^ (Nat.log 10 M) * 10 = 10 ^ K * 10 ^ (Nat.log 10 P) := by
        rw [hlogM, ← pow_add, ← pow_succ, show K + Nat.log 10 P - 1 + 1 = K + Nat.log 10 P by omega]
      have hKpos : 0 < 10 ^ K := by positivity
      constructor
      · apply Nat.le_of_mul_le_mul_left _ hKpos
        calc
          10 ^ K * (20 * R * 10 ^ (Nat.log 10 P))
              = 20 * R * (10 ^ K * 10 ^ (Nat.log 10 P)) := by ring
          _ = 20 * R * (10 ^ (Nat.log 10 M) * 10) := by rw [heq1]
          _ = 20 * (10 * R * 10 ^ (Nat.log 10 M)) := by ring
          _ ≤ 20 * (M * 10 ^ (K + 1)) := Nat.mul_le_mul_left 20 hMlo
          _ = 10 ^ K * (2 * M * 100) := by rw [pow_succ]; ring
      · apply Nat.lt_of_mul_lt_mul_left (a := 10 ^ K)
        calc
          10 ^ K * (2 * M * 100)
              = 20 * (M * 10 ^ (K + 1)) := by rw [pow_succ]; ring
          _ < 20 * ((10 * R + 1) * 10 ^ (Nat.log 10 M)) := Nat.mul_lt_mul_of_pos_left hMhi (by decide)
          _ = (20 * R + 2) * (10 ^ (Nat.log 10 M) * 10) := by ring
          _ = (20 * R + 2) * (10 ^ K * 10 ^ (Nat.log 10 P)) := by rw [heq1]
          _ = 10 ^ K * ((20 * R + 2) * 10 ^ (Nat.log 10 P)) := by ring
    have hlt1 : 20 * R < 100 * Mv + 1 := by
      apply Nat.lt_of_mul_lt_mul_right (a := 10 ^ (Nat.log 10 P) * 10 ^ (K + 3))
      have ha := Nat.mul_le_mul_right (10 ^ (K + 3)) h100M.1
      have hb := Nat.mul_le_mul_right 100 h2Mhi
      have hc : 100 * Mv * (10 ^ (K + 3) + 1) < (100 * Mv + 1) * 10 ^ (K + 3) := by nlinarith
      have hd := Nat.mul_lt_mul_of_pos_right hc hPpos
      linarith only [ha, hb, hd]
    have hlt2 : 100 * Mv < 20 * R + 2 := by
      apply Nat.lt_of_mul_lt_mul_right (a := 10 ^ (Nat.log 10 P) * 10 ^ (K + 3))
      have ha := Nat.mul_lt_mul_of_pos_right h100M.2 hK3pos
      have hb := Nat.mul_lt_mul_of_pos_right h2Mlo (by decide : 0 < 100)
      linarith only [ha, hb]
    have hR5 : R = 5 * Mv := by omega
    have hRmod := rev_mod_ten_eq_lead rev rz rs (k := K) rfl
    change R % 10 = Mv / 10 ^ K at hRmod
    have hRlt : R < 10 ^ (K + 1) := by
      have := (rev_bounds_of_ne_zero rev rz rs Mv K).2
      have h9 : Mv % 10 + 1 ≤ 10 := by omega
      exact this.trans_le (by rw [pow_succ']; exact Nat.mul_le_mul_right _ h9)
    have hMv_lt2 : Mv < 2 * 10 ^ K := by rw [pow_succ'] at hRlt; omega
    have hlead1 : Mv / 10 ^ K = 1 := Nat.div_eq_of_lt_le (by simpa using hMv_ge) hMv_lt2
    rw [hlead1, hR5] at hRmod
    omega
  · -- Case 2: log M = K + log P => Mv = 2 * R
    have h10M : 20 * R * 10 ^ (Nat.log 10 P) ≤ 2 * M * 10 ∧
        2 * M * 10 < (20 * R + 2) * 10 ^ (Nat.log 10 P) := by
      have hKpos : 0 < 10 ^ K := by positivity
      constructor
      · apply Nat.le_of_mul_le_mul_left _ hKpos
        calc
          10 ^ K * (20 * R * 10 ^ (Nat.log 10 P))
              = 2 * (10 * R * 10 ^ (Nat.log 10 M)) := by rw [hlogM, pow_add]; ring
          _ ≤ 2 * (M * 10 ^ (K + 1)) := Nat.mul_le_mul_left 2 hMlo
          _ = 10 ^ K * (2 * M * 10) := by rw [pow_succ]; ring
      · apply Nat.lt_of_mul_lt_mul_left (a := 10 ^ K)
        calc
          10 ^ K * (2 * M * 10)
              = 2 * (M * 10 ^ (K + 1)) := by rw [pow_succ]; ring
          _ < 2 * ((10 * R + 1) * 10 ^ (Nat.log 10 M)) := Nat.mul_lt_mul_of_pos_left hMhi (by decide)
          _ = 10 ^ K * ((20 * R + 2) * 10 ^ (Nat.log 10 P)) := by rw [hlogM, pow_add]; ring
    have hlt1 : 20 * R < 10 * Mv + 1 := by
      apply Nat.lt_of_mul_lt_mul_right (a := 10 ^ (Nat.log 10 P) * 10 ^ (K + 3))
      have ha := Nat.mul_le_mul_right (10 ^ (K + 3)) h10M.1
      have hb := Nat.mul_le_mul_right 10 h2Mhi
      have hc : 10 * Mv * (10 ^ (K + 3) + 1) < (10 * Mv + 1) * 10 ^ (K + 3) := by
        linarith only [herr]
      have hd := Nat.mul_lt_mul_of_pos_right hc hPpos
      linarith only [ha, hb, hd]
    have hlt2 : 10 * Mv < 20 * R + 2 := by
      apply Nat.lt_of_mul_lt_mul_right (a := 10 ^ (Nat.log 10 P) * 10 ^ (K + 3))
      have ha := Nat.mul_lt_mul_of_pos_right h10M.2 hK3pos
      have hb := Nat.mul_lt_mul_of_pos_right h2Mlo (by decide : 0 < 10)
      linarith only [ha, hb]
    have hEq : Mv = 2 * R := by omega
    obtain ⟨hRlo, hRhi⟩ := rev_bounds_of_ne_zero rev rz rs Mv K
    exact no_double_rev hMv10 rfl (rev_mod_ten_eq_lead rev rz rs rfl) hRlo hRhi hEq

private lemma no_sparse_p_gen {m p : ℕ} (hm5 : m % 5 = 1) (hp3 : 3 < p)
    (hppal : Pal p) (hMpal : Pal (m * ((p + 1) / 2)))
    (hmod : p % 10 ^ (Nat.log 10 (2 * m) + 4) = 3) : False := by
  let rev := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun h f n => n % 10 * 10 ^ h + f (n / 10))
  have rz : ∀ n, rev 0 n = 0 := fun _ => rfl
  have rs : ∀ h n, rev (h + 1) n = n % 10 * 10 ^ h + rev h (n / 10) := fun _ _ => rfl
  let n := 2 * m
  have hmne : m ≠ 0 := by omega
  have hnne : n ≠ 0 := by unfold n; omega
  have hn10 : n % 10 = 2 := by unfold n; omega
  let K := Nat.log 10 n
  let L := K + 4
  let M := m * ((p + 1) / 2)
  have hMne : M ≠ 0 := Nat.mul_ne_zero hmne (by omega)
  have hpne : p ≠ 0 := by omega
  have hp10 : p % 10 = 3 := by
    have h10 : 10 ∣ 10 ^ L := dvd_pow_self 10 (by unfold L; omega)
    rw [← Nat.mod_mod_of_dvd p h10, hmod]
  have h4M : 4 * M = n * (p + 1) := by
    unfold M n
    have : 2 * ((p + 1) / 2) = p + 1 := by omega
    linarith [congrArg (2 * m * ·) this]
  have hQ : p = 3 + 10 ^ L * (p / 10 ^ L) := by
    have := Nat.mod_add_div p (10 ^ L)
    rw [hmod] at this; exact this.symm
  have hhalfp : (p + 1) / 2 = 2 + 5 * 10 ^ (K + 3) * (p / 10 ^ L) := by
    set q := p / 10 ^ L
    have hL : 10 ^ L = 10 * 10 ^ (K + 3) := by unfold L; rw [pow_succ']
    have hp1 : p + 1 = 2 * (2 + 5 * 10 ^ (K + 3) * q) := by rw [hQ, hL]; ring
    omega
  have hn_lt : n < 10 ^ (K + 1) := Nat.lt_pow_succ_log_self (by decide) n
  have hM_mod_K2 : M % 10 ^ (K + 2) = n := by
    have hMeq : M = n + 10 ^ (K + 2) * (50 * (p / 10 ^ L) * m) := by
      unfold M n; rw [hhalfp, show 10 ^ (K + 3) = 10 ^ (K + 2) * 10 by rw [pow_succ]]
      ring
    rw [hMeq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by
      calc n < 10 ^ (K + 1) := hn_lt
        _ ≤ 10 ^ (K + 2) := Nat.pow_le_pow_right (by decide) (by omega))]
  have hM10 : M % 10 = 2 := by
    have h10 : 10 ∣ 10 ^ (K + 2) := dvd_pow_self 10 (by omega)
    rw [← Nat.mod_mod_of_dvd M h10, hM_mod_K2, hn10]
  let R := rev (K + 1) n
  have hrevM : rev (K + 2) M = 10 * R := by
    rw [← rev_mod rev rz rs (K + 2) M, hM_mod_K2, rev_step rev rz rs (K + 1) n]
    rw [Nat.div_eq_of_lt hn_lt]; simp [R]
  have hlogp_ge : L ≤ Nat.log 10 p := by
    apply Nat.le_log_of_pow_le (by decide)
    by_contra! hlt
    rw [Nat.mod_eq_of_lt hlt] at hmod
    omega
  have hrevp : rev L p = 3 * 10 ^ (K + 3) := by
    have := rev_const_mod rev rz rs (i := K + 3) (x := p) (d := 3) (by decide) hmod
    simpa [L] using this
  obtain ⟨hplo, hphi⟩ := high_window rev rz rs hpne hppal rfl (K + 3)
  rw [show K + 3 + 1 = L from rfl, hrevp] at hplo hphi
  have hp1hi : (p + 1) * 10 ^ (K + 3) ≤ (3 * 10 ^ (K + 3) + 1) * 10 ^ (Nat.log 10 p) := by
    obtain ⟨v, hv⟩ := Nat.pow_dvd_pow 10 (show K + 3 ≤ Nat.log 10 p by unfold L at hlogp_ge; omega)
    rw [hv, Nat.mul_comm (10 ^ (K + 3)) v, ← Nat.mul_assoc] at hphi ⊢
    exact Nat.mul_le_mul_right _ (Nat.lt_of_mul_lt_mul_right hphi)
  have hp1lo : 3 * 10 ^ (K + 3) * 10 ^ (Nat.log 10 p) < (p + 1) * 10 ^ (K + 3) := by
    have : 0 < 10 ^ (K + 3) := by positivity
    linarith
  have h4Mlo : 3 * n * 10 ^ (K + 3) * 10 ^ (Nat.log 10 p) < 4 * M * 10 ^ (K + 3) := by
    rw [h4M]; linarith [Nat.mul_lt_mul_of_pos_left hp1lo (Nat.pos_of_ne_zero hnne)]
  have h4Mhi : 4 * M * 10 ^ (K + 3) ≤ n * (3 * 10 ^ (K + 3) + 1) * 10 ^ (Nat.log 10 p) := by
    have h := Nat.mul_le_mul_left n hp1hi
    rw [h4M]; linarith only [h]
  have hn_ge : 10 ^ K ≤ n := Nat.pow_log_le_self 10 hnne
  have h4M_gt : 3 * 10 ^ (K + Nat.log 10 p) < 4 * M := by
    apply Nat.lt_of_mul_lt_mul_right (a := 10 ^ (K + 3))
    calc
      3 * 10 ^ (K + Nat.log 10 p) * 10 ^ (K + 3)
          = 3 * 10 ^ K * 10 ^ (K + 3) * 10 ^ (Nat.log 10 p) := by rw [pow_add]; ring
      _ ≤ 3 * n * 10 ^ (K + 3) * 10 ^ (Nat.log 10 p) := by gcongr
      _ < 4 * M * 10 ^ (K + 3) := h4Mlo
  have h4M_lt : 4 * M < 31 * 10 ^ (K + Nat.log 10 p) := by
    apply Nat.lt_of_mul_lt_mul_right (a := 10 ^ (K + 3))
    have hstep : n * (3 * 10 ^ (K + 3) + 1) < 31 * 10 ^ K * 10 ^ (K + 3) := by
      have h1 : n < 10 * 10 ^ K := by rw [← pow_succ']; exact hn_lt
      have h2 : n < 10 ^ K * 10 ^ (K + 3) := by
        calc n < 10 ^ (K + 1) := hn_lt
          _ ≤ 10 ^ (K + (K + 3)) := Nat.pow_le_pow_right (by decide) (by omega)
          _ = 10 ^ K * 10 ^ (K + 3) := pow_add _ _ _
      nlinarith
    calc
      4 * M * 10 ^ (K + 3) ≤ n * (3 * 10 ^ (K + 3) + 1) * 10 ^ (Nat.log 10 p) := h4Mhi
      _ < 31 * 10 ^ K * 10 ^ (K + 3) * 10 ^ (Nat.log 10 p) := by gcongr
      _ = 31 * 10 ^ (K + Nat.log 10 p) * 10 ^ (K + 3) := by rw [pow_add]; ring
  -- Since M % 10 = 2, M starts with 2, forcing log M = K + log p!
  have hlogM : Nat.log 10 M = K + Nat.log 10 p := by
    have hM_hi : M < 10 ^ (K + Nat.log 10 p + 1) := by
      rw [pow_succ]; omega
    have hM_ge : 10 ^ (K + Nat.log 10 p) ≤ M := by
      by_contra! hlt
      have hpos : 1 ≤ K + Nat.log 10 p := by unfold L at hlogp_ge; omega
      have heq : 10 ^ (K + Nat.log 10 p) = 10 * 10 ^ (K + Nat.log 10 p - 1) := by
        conv_lhs => rw [show K + Nat.log 10 p = (K + Nat.log 10 p - 1) + 1 by omega]
        rw [pow_succ']
      have hM_lo : 10 ^ (K + Nat.log 10 p - 1) ≤ M := by omega
      have hw := pal_window hMpal hM_lo (by omega)
      rw [hM10] at hw
      omega
    exact Nat.log_eq_of_pow_le_of_lt_pow hM_ge hM_hi
  obtain ⟨hMlo, hMhi⟩ := high_window rev rz rs hMne hMpal rfl (K + 1)
  rw [show K + 1 + 1 = K + 2 from rfl, hrevM] at hMlo hMhi
  have h10M : 40 * R * 10 ^ (Nat.log 10 p) ≤ 4 * M * 10 ∧
      4 * M * 10 < (40 * R + 4) * 10 ^ (Nat.log 10 p) := by
    have hKpos : 0 < 10 ^ K := by positivity
    constructor
    · apply Nat.le_of_mul_le_mul_left _ hKpos
      calc
        10 ^ K * (40 * R * 10 ^ (Nat.log 10 p))
            = 4 * (10 * R * 10 ^ (Nat.log 10 M)) := by rw [hlogM, pow_add]; ring
        _ ≤ 4 * (M * 10 ^ (K + 1)) := Nat.mul_le_mul_left 4 hMlo
        _ = 10 ^ K * (4 * M * 10) := by rw [pow_succ]; ring
    · apply Nat.lt_of_mul_lt_mul_left (a := 10 ^ K)
      calc
        10 ^ K * (4 * M * 10)
            = 4 * (M * 10 ^ (K + 1)) := by rw [pow_succ]; ring
        _ < 4 * ((10 * R + 1) * 10 ^ (Nat.log 10 M)) := Nat.mul_lt_mul_of_pos_left hMhi (by decide)
        _ = 10 ^ K * ((40 * R + 4) * 10 ^ (Nat.log 10 p)) := by rw [hlogM, pow_add]; ring
  have hppos : 0 < 10 ^ (Nat.log 10 p) := by positivity
  have hK3pos : 0 < 10 ^ (K + 3) := by positivity
  have herr : 10 * n < 10 ^ (K + 3) := by
    rw [show K + 3 = K + 1 + 2 by omega, pow_add]; norm_num; omega
  have hlt1 : 40 * R < 30 * n + 1 := by
    apply Nat.lt_of_mul_lt_mul_right (a := 10 ^ (Nat.log 10 p) * 10 ^ (K + 3))
    have ha := Nat.mul_le_mul_right (10 ^ (K + 3)) h10M.1
    have hb := Nat.mul_le_mul_right 10 h4Mhi
    have hc : 10 * n * (3 * 10 ^ (K + 3) + 1) < (30 * n + 1) * 10 ^ (K + 3) := by
      linarith only [herr]
    have hd := Nat.mul_lt_mul_of_pos_right hc hppos
    linarith only [ha, hb, hd]
  have hlt2 : 30 * n < 40 * R + 4 := by
    apply Nat.lt_of_mul_lt_mul_right (a := 10 ^ (Nat.log 10 p) * 10 ^ (K + 3))
    have ha := Nat.mul_lt_mul_of_pos_right h10M.2 hK3pos
    have hb := Nat.mul_lt_mul_of_pos_right h4Mlo (by decide : 0 < 10)
    linarith only [ha, hb]
  have h4R3n : 4 * R = 3 * n := by omega
  obtain ⟨hRlo, hRhi⟩ := rev_bounds_of_ne_zero rev rz rs n K
  rw [hn10] at hRlo hRhi
  have hRmod := rev_mod_ten_eq_lead rev rz rs (k := K) rfl
  change R % 10 = n / 10 ^ K at hRmod
  have hpowK : 0 < 10 ^ K := by positivity
  have hn_lead : n / 10 ^ K = 2 ∨ n / 10 ^ K = 3 := by
    have hlo : 2 * 10 ^ K ≤ n := by linarith only [h4R3n, hRlo]
    have hhi : n < 4 * 10 ^ K := by linarith only [h4R3n, hRhi, hpowK]
    have hdiv_lo : 2 ≤ n / 10 ^ K := (Nat.le_div_iff_mul_le hpowK).mpr hlo
    have hdiv_hi : n / 10 ^ K < 4 := (Nat.div_lt_iff_lt_mul hpowK).mpr hhi
    omega
  have hmod10 : (4 * R) % 10 = (3 * n) % 10 := congrArg (· % 10) h4R3n
  rw [Nat.mul_mod 4, Nat.mul_mod 3, hRmod, hn10] at hmod10
  clear * - hmod10 hn_lead
  rcases hn_lead with h | h <;> rw [h] at hmod10 <;> omega

/-! ### Part 4: Structural helpers and small-`r` elimination (`3 ≤ |S| ≤ 19`) -/

private lemma p_eq_three_or_ge_313 {p : ℕ} (hp : p.Prime) (hp3 : p % 10 = 3) (hpal : Pal p) :
    p = 3 ∨ 313 ≤ p := by
  by_cases h3 : p = 3
  · exact Or.inl h3
  right
  have hw := pal_at_log hp.ne_zero hpal
  rw [hp3] at hw
  by_contra! hlt
  have hlg_lt : Nat.log 10 p < 3 := Nat.log_lt_of_lt_pow hp.ne_zero (by omega : p < 10 ^ 3)
  interval_cases hlg : Nat.log 10 p
  · have : p < 4 := by simpa [hlg] using hw.2.2
    omega
  · have h11 : p ≠ 11 := by omega
    have hev := prime_log_even hp h11 hpal
    rw [hlg] at hev; exact (by decide : ¬ Even 1) hev
  · have hlo : 300 ≤ p := by simpa [hlg] using hw.2.1
    have : p = 303 := by omega
    subst this
    have h3d : 3 ∣ 303 := ⟨101, rfl⟩
    have := (Nat.dvd_prime hp).mp h3d
    omega

private lemma mean_odd_forces_mod4 {S : Finset ℕ} {p : ℕ}
    (hS : ∀ x ∈ S, x.Prime ∧ x % 10 = 1) (hp3 : p % 10 = 3)
    (hM7 : ((∏ x ∈ S, (x + 1) / 2) * ((p + 1) / 2)) % 10 = 7) :
    p % 4 = 1 ∧ (∀ x ∈ S, x % 4 = 1) ∧ 11 ∉ S ∧ 131 ∉ S := by
  have hModd : Odd ((∏ x ∈ S, (x + 1) / 2) * ((p + 1) / 2)) := by
    rw [Nat.odd_iff]; omega
  have hm_odd : Odd (∏ x ∈ S, (x + 1) / 2) := (Nat.odd_mul.mp hModd).1
  have hp_odd : Odd ((p + 1) / 2) := (Nat.odd_mul.mp hModd).2
  have hp4 : p % 4 = 1 := by
    have := Nat.odd_iff.mp hp_odd
    omega
  have hS4 : ∀ x ∈ S, x % 4 = 1 := by
    intro x hx
    have hxdvd : (x + 1) / 2 ∣ ∏ y ∈ S, (y + 1) / 2 := Finset.dvd_prod_of_mem _ hx
    have hxodd : Odd ((x + 1) / 2) := hm_odd.of_dvd_nat hxdvd
    have h1 := (hS x hx).2
    have h2 := Nat.odd_iff.mp hxodd
    omega
  refine ⟨hp4, hS4, ?_, ?_⟩
  · intro h11; have := hS4 11 h11; omega
  · intro h131; have := hS4 131 h131; omega

private lemma prod_two_pow_mul_m {S : Finset ℕ} (hS : ∀ x ∈ S, x.Prime ∧ x % 10 = 1) :
    2 ^ S.card * (∏ x ∈ S, (x + 1) / 2) = ∏ x ∈ S, (x + 1) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [card_insert_of_notMem ha, pow_succ', prod_insert ha, prod_insert ha]
    have ha1 := (hS a (mem_insert_self _ _)).2
    have h2a : 2 * ((a + 1) / 2) = a + 1 := by omega
    rw [mul_mul_mul_comm, h2a, ih (fun x hx => hS x (mem_insert_of_mem hx))]


/-! ### Part 4b: Active-multiset carry-free prefix tree (`3 ≤ |S| ≤ 19`) -/

private lemma exists_perm_map {α β : Type*} (f : α → β) {l : List α} {m : List β}
    (h : (l.map f).Perm m) : ∃ l' : List α, l'.Perm l ∧ l'.map f = m := by
  generalize heq : l.map f = m₁ at h
  induction h generalizing l with
  | nil =>
    cases l with
    | nil => exact ⟨[], List.Perm.nil, rfl⟩
    | cons _ _ => simp at heq
  | @cons x l₁ l₂ h' ih =>
    cases l with
    | nil => simp at heq
    | cons a l₀ =>
      simp only [List.map_cons, List.cons.injEq] at heq
      obtain ⟨rfl, hmap⟩ := heq
      obtain ⟨l', hperm, hl'⟩ := ih hmap
      exact ⟨a :: l', List.Perm.cons a hperm, by simp [hl']⟩
  | @swap x y l₀ =>
    cases l with
    | nil => simp at heq
    | cons a l1 =>
      cases l1 with
      | nil => simp at heq
      | cons b l2 =>
        simp only [List.map_cons, List.cons.injEq] at heq
        obtain ⟨rfl, rfl, rfl⟩ := heq
        exact ⟨b :: a :: l2, List.Perm.swap a b l2, by simp⟩
  | trans _ _ ih1 ih2 =>
    obtain ⟨l₁, hp1, hm1⟩ := ih1 heq
    obtain ⟨l₂, hp2, hm2⟩ := ih2 hm1
    exact ⟨l₂, hp2.trans hp1, hm2⟩

section InsSort
variable (ordIns : ℕ → List ℕ → List ℕ)
variable (insSort : List ℕ → List ℕ)
variable (hoi_nil : ∀ x, ordIns x [] = [x])
variable (hoi_cons : ∀ x y ys, ordIns x (y :: ys) = if x ≤ y then x :: y :: ys else y :: ordIns x ys)
variable (his_nil : insSort [] = [])
variable (his_cons : ∀ x xs, insSort (x :: xs) = ordIns x (insSort xs))
include hoi_nil hoi_cons

private lemma ordIns_perm (x : ℕ) (l : List ℕ) : (ordIns x l).Perm (x :: l) := by
  induction l with
  | nil => rw [hoi_nil]
  | cons y ys ih =>
    rw [hoi_cons]
    split_ifs
    · exact List.Perm.refl _
    · exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)

private lemma ordIns_pairwise {x : ℕ} {l : List ℕ} (hl : l.Pairwise (· ≤ ·)) :
    (ordIns x l).Pairwise (· ≤ ·) := by
  induction l with
  | nil => rw [hoi_nil]; exact List.pairwise_singleton _ _
  | cons y ys ih =>
    rw [hoi_cons]
    have hys := (List.pairwise_cons.mp hl).2
    have hyl := (List.pairwise_cons.mp hl).1
    split_ifs with hxy
    · exact List.pairwise_cons.mpr ⟨fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact hxy
        · exact hxy.trans (hyl z hz'), hl⟩
    · refine List.pairwise_cons.mpr ⟨fun z hz => ?_, ih hys⟩
      have hmem := (ordIns_perm ordIns hoi_nil hoi_cons x ys).subset hz
      rcases List.mem_cons.mp hmem with rfl | hz'
      · omega
      · exact hyl z hz'

include his_nil his_cons

private lemma insSort_perm (l : List ℕ) : (insSort l).Perm l := by
  induction l with
  | nil => rw [his_nil]
  | cons x xs ih =>
    rw [his_cons]
    exact (ordIns_perm ordIns hoi_nil hoi_cons x _).trans (List.Perm.cons x ih)

private lemma insSort_pairwise (l : List ℕ) : (insSort l).Pairwise (· ≤ ·) := by
  induction l with
  | nil => rw [his_nil]; exact List.Pairwise.nil
  | cons x xs ih =>
    rw [his_cons]
    exact ordIns_pairwise ordIns hoi_nil hoi_cons ih

private lemma insSort_eq_of_perm {l₁ l₂ : List ℕ} (h : l₁.Perm l₂) :
    insSort l₁ = insSort l₂ :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
    (insSort_pairwise ordIns insSort hoi_nil hoi_cons his_nil his_cons l₁)
    (insSort_pairwise ordIns insSort hoi_nil hoi_cons his_nil his_cons l₂)
    ((insSort_perm ordIns insSort hoi_nil hoi_cons his_nil his_cons l₁).trans
      (h.trans (insSort_perm ordIns insSort hoi_nil hoi_cons his_nil his_cons l₂).symm))

end InsSort

section Dedup
variable (dedup : List ℕ → List ℕ)
variable (hdd_nil : dedup [] = [])
variable (hdd_cons : ∀ x xs, dedup (x :: xs) = match dedup xs with | [] => [x] | y :: ys => if x == y then y :: ys else x :: y :: ys)
include hdd_nil hdd_cons

private lemma mem_dedup_iff (l : List ℕ) (z : ℕ) : z ∈ dedup l ↔ z ∈ l := by
  induction l generalizing z with
  | nil => rw [hdd_nil]
  | cons x xs ih =>
    rw [hdd_cons]
    cases hd : dedup xs with
    | nil =>
      dsimp only
      have hxs : xs = [] := by
        cases xs with
        | nil => rfl
        | cons a as =>
          have : a ∈ dedup (a :: as) := (ih a).mpr (by simp)
          rw [hd] at this; simp at this
      subst hxs; simp
    | cons y ys =>
      dsimp only
      split_ifs with hxy
      · have hyeq : x = y := beq_iff_eq.mp hxy
        subst hyeq
        constructor
        · intro hz; exact List.mem_cons_of_mem _ ((ih z).mp (by rw [hd]; exact hz))
        · intro hz
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact List.mem_cons_self
          · have := (ih z).mpr hz'; rwa [hd] at this
      · constructor
        · intro hz
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ ((ih z).mp (by rw [hd]; exact hz'))
        · intro hz
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact List.mem_cons_self
          · have := (ih z).mpr hz'; rw [hd] at this; exact List.mem_cons_of_mem _ this

private lemma dedup_pairwise_lt {l : List ℕ} (hl : l.Pairwise (· ≤ ·)) :
    (dedup l).Pairwise (· < ·) := by
  induction l with
  | nil => rw [hdd_nil]; exact List.Pairwise.nil
  | cons x xs ih =>
    rw [hdd_cons]
    have hxs := (List.pairwise_cons.mp hl).2
    have hxl := (List.pairwise_cons.mp hl).1
    have ih' := ih hxs
    cases hd : dedup xs with
    | nil => exact List.pairwise_singleton _ _
    | cons y ys =>
      rw [hd] at ih'
      dsimp only
      split_ifs with hxy
      · exact ih'
      · refine List.pairwise_cons.mpr ⟨fun z hz => ?_, ih'⟩
        have hzx : x ≤ z := hxl z ((mem_dedup_iff dedup hdd_nil hdd_cons xs z).mp (by rw [hd]; exact hz))
        rcases List.mem_cons.mp hz with rfl | hz'
        · have hne : x ≠ z := fun h => hxy (beq_iff_eq.mpr h)
          omega
        · have hyz : y < z := (List.pairwise_cons.mp ih').1 z hz'
          have hxy' : x ≤ y := hxl y ((mem_dedup_iff dedup hdd_nil hdd_cons xs y).mp (by rw [hd]; simp))
          omega

private lemma dedup_nodup {l : List ℕ} (hl : l.Pairwise (· ≤ ·)) : (dedup l).Nodup :=
  (dedup_pairwise_lt dedup hdd_nil hdd_cons hl).imp (fun h => ne_of_lt h)

end Dedup

private lemma log10K_eq (log10K : ℕ → ℕ → ℕ)
    (hz : ∀ n, log10K 0 n = 0)
    (hs : ∀ k n, log10K (k + 1) n = if n < 10 then 0 else 1 + log10K k (n / 10))
    {k n : ℕ} (hn : n < 10 ^ k) : log10K k n = Nat.log 10 n := by
  induction k generalizing n with
  | zero =>
    have : n = 0 := by simp at hn; omega
    subst this; rw [hz]; simp
  | succ k ih =>
    rw [hs]
    split_ifs with hlt
    · exact (Nat.log_eq_zero_iff.mpr (Or.inl hlt)).symm
    · have hge : 10 ≤ n := by omega
      have hdiv : n / 10 < 10 ^ k := by
        rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 10), ← pow_succ]
        exact hn
      rw [ih hdiv, Nat.log_of_one_lt_of_le (by decide) hge, Nat.add_comm]

private lemma rev_short (rev : ℕ → ℕ → ℕ)
    (rz : ∀ n, rev 0 n = 0) (rs : ∀ h n, rev (h + 1) n = n % 10 * 10 ^ h + rev h (n / 10))
    {n k : ℕ} (hn : n ≠ 0) (hpal : Pal n) (hk : 1 ≤ k) (hlt : n < 10 ^ k) :
    rev k n * 10 ^ (Nat.log 10 n) = n * 10 ^ (k - 1) := by
  have hlg : Nat.log 10 n ≤ k - 1 := by
    have := Nat.log_lt_of_lt_pow hn hlt
    omega
  obtain ⟨lo, hi⟩ := high_window rev rz rs hn hpal rfl (k - 1)
  rw [Nat.sub_add_cancel hk] at lo hi
  obtain ⟨v, hv⟩ := Nat.pow_dvd_pow 10 hlg
  have h1 : rev k n ≤ n * v := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 10 ^ (Nat.log 10 n) by positivity)
    linarith only [lo, congrArg (n * ·) hv]
  have h2 : n * v < rev k n + 1 := by
    apply Nat.lt_of_mul_lt_mul_left (a := 10 ^ (Nat.log 10 n))
    linarith only [hi, congrArg (n * ·) hv]
  have heq : rev k n = n * v := by omega
  rw [heq, hv]; ring

private lemma foldl_range_add (n : ℕ) (f : ℕ → ℕ) :
    (List.range n).foldl (fun acc j => acc + f j) 0 = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, Finset.sum_range_succ]

private lemma div_mod_pow_eq {n k i : ℕ} (hi : i < k) :
    (n % 10 ^ k) / 10 ^ i % 10 = n / 10 ^ i % 10 := by
  have hpow : 10 ^ k = 10 ^ i * (10 * 10 ^ (k - 1 - i)) := by
    rw [← pow_succ', ← pow_add]
    congr 1; omega
  rw [hpow, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]

private lemma convAt_eq_carry {S : Finset ℕ} {p : ℕ}
    (hS : ∀ x ∈ S, x.Prime ∧ x % 10 = 1) (hp : p.Prime) (hp3 : p % 10 = 3)
    (hpal : ∀ d ∈ ((∏ x ∈ S, x) * p).divisors, Pal d)
    {x y k : ℕ} (hk : 1 ≤ k) (hdvd : x * y ∣ (∏ z ∈ S, z) * p) :
    (List.range k).foldl (fun acc j => acc + ((x % 10 ^ k) / 10 ^ j % 10) *
      ((y % 10 ^ k) / 10 ^ (k - 1 - j) % 10)) 0 = x * y / 10 ^ (k - 1) % 10 := by
  rw [foldl_range_add]
  have heq : (∑ j ∈ Finset.range k, ((x % 10 ^ k) / 10 ^ j % 10) * ((y % 10 ^ k) / 10 ^ (k - 1 - j) % 10)) =
      ∑ j ∈ Finset.range ((k - 1) + 1), (x / 10 ^ j % 10) * (y / 10 ^ (k - 1 - j) % 10) := by
    rw [Nat.sub_add_cancel hk]
    apply Finset.sum_congr rfl
    intro j hj
    have hjk : j < k := Finset.mem_range.mp hj
    rw [div_mod_pow_eq hjk, div_mod_pow_eq (by omega)]
  rw [heq, ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => (x / 10 ^ a % 10) * (y / 10 ^ b % 10))]
  exact carry_free hS hp hp3 hpal hdvd (k - 1)

private lemma uCf_sound {S : Finset ℕ} {p : ℕ}
    (hS : ∀ x ∈ S, x.Prime ∧ x % 10 = 1) (hp : p.Prime) (hp3 : p % 10 = 3)
    (hpal : ∀ d ∈ ((∏ x ∈ S, x) * p).divisors, Pal d)
    (hdig : ∀ i, (∏ x ∈ S, x) / 10 ^ i % 10 ≤ 3)
    {k : ℕ} (hk : 1 ≤ k) {L : List ℕ} (hL_dvd : L.prod ∣ ∏ x ∈ S, x) :
    let convAt : ℕ → ℕ → ℕ → ℕ := fun idx a b =>
      (List.range (idx + 1)).foldl (fun acc j => acc + (a / 10 ^ j % 10) * (b / 10 ^ (idx - j) % 10)) 0
    let uCf : ℕ → List ℕ → Bool × ℕ := fun k act =>
      let Dk := 10 ^ k
      act.foldr (fun v st => if !st.1 then (false, 0) else if convAt (k - 1) st.2 v ≤ 3 then (true, st.2 * v % Dk) else (false, 0)) (true, 1)
    uCf k (L.map (fun x => x % 10 ^ k)) = (true, L.prod % 10 ^ k) := by
  intro convAt uCf
  induction L with
  | nil =>
    have h1 : 1 < 10 ^ k := lt_of_lt_of_le (by decide : 1 < 10 ^ 1) (Nat.pow_le_pow_right (by decide) hk)
    simp [uCf, Nat.mod_eq_of_lt h1]
  | cons x xs ih =>
    have hxs_dvd : xs.prod ∣ ∏ z ∈ S, z := (dvd_mul_left xs.prod x).trans (by simpa [List.prod_cons] using hL_dvd)
    have ih' := ih hxs_dvd
    have hfold : uCf k ((x :: xs).map (fun z => z % 10 ^ k)) =
        let st := uCf k (xs.map (fun z => z % 10 ^ k))
        if !st.1 then (false, 0) else if convAt (k - 1) st.2 (x % 10 ^ k) ≤ 3 then (true, st.2 * (x % 10 ^ k) % 10 ^ k) else (false, 0) := rfl
    rw [hfold, ih']
    dsimp only
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hconv : convAt (k - 1) (xs.prod % 10 ^ k) (x % 10 ^ k) ≤ 3 := by
      unfold convAt
      have hd : xs.prod * x ∣ ∏ z ∈ S, z := by rw [mul_comm]; simpa [List.prod_cons] using hL_dvd
      rw [Nat.sub_add_cancel hk, convAt_eq_carry hS hp hp3 hpal hk (hd.trans (dvd_mul_right _ _))]
      exact digit_le_of_dvd_u hS hp hp3 hpal hdig hd (k - 1)
    rw [if_pos hconv]
    congr 1
    rw [List.prod_cons, mul_comm x xs.prod, ← Nat.mul_mod]

private lemma half_congr_h2 {D a : ℕ} (ha : Odd a) :
    (a + 1) / 2 ≡ (a % (2 * D) + 1) / 2 [MOD D] := by
  have o := Nat.odd_iff.mp ha
  have ox : a % (2 * D) % 2 = 1 := by
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 2 D)]; exact o
  apply Nat.ModEq.mul_left_cancel' (show (2 : ℕ) ≠ 0 by decide)
  rw [show 2 * ((a + 1) / 2) = a + 1 by omega, show 2 * ((a % (2 * D) + 1) / 2) = a % (2 * D) + 1 by omega]
  exact (show a ≡ a % (2 * D) [MOD 2 * D] from (Nat.mod_mod _ _).symm).add_right 1

private lemma mMod_sound {k : ℕ} (hk : 1 ≤ k) (L : List ℕ) (hL : ∀ x ∈ L, Odd x) :
    let halfD := 5 * 10 ^ (k - 1)
    (L.map (fun x => x % 10 ^ k)).foldr (fun v acc => acc * ((v + 1) / 2) % halfD) 1 =
      (L.map (fun x => (x + 1) / 2)).prod % halfD := by
  intro halfD
  have h2D : 2 * halfD = 10 ^ k := by
    unfold halfD; rw [← mul_assoc, show 2 * 5 = 10 by decide, ← pow_succ', Nat.sub_add_cancel hk]
  induction L with
  | nil =>
    by_cases h1 : 1 < halfD
    · simp [Nat.mod_eq_of_lt h1]
    · unfold halfD at h1; have : 1 ≤ 10 ^ (k - 1) := Nat.one_le_pow _ _ (by decide); omega
  | cons x xs ih =>
    have hx := hL x (by simp)
    have ih' := ih (fun y hy => hL y (by simp [hy]))
    simp only [List.map_cons, List.foldr_cons, List.prod_cons]
    rw [ih', Nat.mul_mod, Nat.mod_mod]
    have hcon := half_congr_h2 (D := halfD) hx
    rw [h2D] at hcon
    change ((x + 1) / 2) % halfD = ((x % 10 ^ k + 1) / 2) % halfD at hcon
    rw [← hcon, mul_comm, ← Nat.mul_mod]

private lemma prod_inactive_mod {S : Finset ℕ} {k : ℕ} (hk : 1 ≤ k)
    (hS : ∀ x ∈ S, x % 10 ^ k = 1) :
    (∏ x ∈ S, x) % 10 ^ k = 1 ∧ (∏ x ∈ S, (x + 1) / 2) % (5 * 10 ^ (k - 1)) = 1 := by
  have h10k : 1 < 10 ^ k := lt_of_lt_of_le (by decide : 1 < 10 ^ 1) (Nat.pow_le_pow_right (by decide) hk)
  have h5k : 1 < 5 * 10 ^ (k - 1) := by have := Nat.one_le_pow (k - 1) 10 (by decide); omega
  have h2D : 2 * (5 * 10 ^ (k - 1)) = 10 ^ k := by
    rw [← mul_assoc, show 2 * 5 = 10 by decide, ← pow_succ', Nat.sub_add_cancel hk]
  induction S using Finset.induction_on with
  | empty => simp [Nat.mod_eq_of_lt h10k, Nat.mod_eq_of_lt h5k]
  | @insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih (fun x hx => hS x (mem_insert_of_mem hx))
    have ha1 := hS a (mem_insert_self _ _)
    have ha_odd : Odd a := by
      rw [Nat.odd_iff]
      have h2d : 2 ∣ 10 ^ k := dvd_trans (by decide : 2 ∣ 10) (dvd_pow_self 10 (by omega))
      rw [← Nat.mod_mod_of_dvd a h2d, ha1]
    have ha_half : ((a + 1) / 2) % (5 * 10 ^ (k - 1)) = 1 := by
      have hc := half_congr_h2 (D := 5 * 10 ^ (k - 1)) ha_odd
      rw [h2D, ha1] at hc
      change ((a + 1) / 2) % (5 * 10 ^ (k - 1)) = 1 % (5 * 10 ^ (k - 1)) at hc
      rwa [Nat.mod_eq_of_lt h5k] at hc
    constructor
    · rw [prod_insert ha, Nat.mul_mod, ha1, h1, one_mul, Nat.mod_eq_of_lt h10k]
    · rw [prod_insert ha, Nat.mul_mod, ha_half, h2, one_mul, Nat.mod_eq_of_lt h5k]

private lemma sopts_mem_subset (scands : List ℕ) (hnd : scands.Nodup)
    (T : Finset ℕ) (hsub : ∀ x ∈ T, x ∈ scands) (tNum tDen : ℕ) :
    (∏ x ∈ T, (x + 1), ∏ x ∈ T, x, tNum * ∏ x ∈ T, (x + 1), tDen * ∏ x ∈ T, x) ∈
      scands.foldl (fun (opts : List (ℕ × ℕ × ℕ × ℕ)) sv =>
        opts ++ opts.map (fun o => (o.1 * (sv + 1), o.2.1 * sv, o.2.2.1 * (sv + 1), o.2.2.2 * sv)))
        [(1, 1, tNum, tDen)] := by
  -- Prove a stronger invariant for arbitrary initial list `init`
  suffices hgen : ∀ (l : List ℕ), l.Nodup → ∀ (T : Finset ℕ), (∀ x ∈ T, x ∈ l) →
      ∀ (init : List (ℕ × ℕ × ℕ × ℕ)) (a b c d : ℕ), (a, b, c, d) ∈ init →
      (a * ∏ x ∈ T, (x + 1), b * ∏ x ∈ T, x, c * ∏ x ∈ T, (x + 1), d * ∏ x ∈ T, x) ∈
        l.foldl (fun (opts : List (ℕ × ℕ × ℕ × ℕ)) sv =>
          opts ++ opts.map (fun o => (o.1 * (sv + 1), o.2.1 * sv, o.2.2.1 * (sv + 1), o.2.2.2 * sv)))
          init by
    simpa [one_mul, mul_comm] using hgen scands hnd T hsub [(1, 1, tNum, tDen)] 1 1 tNum tDen (by simp)
  intro l
  induction l with
  | nil =>
    intro _ T hsub init a b c d hmem
    have hT : T = ∅ := by ext x; simp; intro hx; exact List.not_mem_nil (hsub x hx)
    subst hT; simpa using hmem
  | cons v vs ih =>
    intro hnd T hsub init a b c d hmem
    obtain ⟨hv_not, hvs_nd⟩ := List.nodup_cons.mp hnd
    simp only [List.foldl_cons]
    by_cases hvT : v ∈ T
    · have hsub' : ∀ x ∈ T.erase v, x ∈ vs := by
        intro x hx
        have hne : x ≠ v := (Finset.mem_erase.mp hx).1
        have hmemT := (Finset.mem_erase.mp hx).2
        rcases List.mem_cons.mp (hsub x hmemT) with rfl | h'
        · exact (hne rfl).elim
        · exact h'
      have hmem' : (a * (v + 1), b * v, c * (v + 1), d * v) ∈
          init ++ init.map (fun o => (o.1 * (v + 1), o.2.1 * v, o.2.2.1 * (v + 1), o.2.2.2 * v)) :=
        List.mem_append_right _ (List.mem_map.mpr ⟨(a, b, c, d), hmem, rfl⟩)
      have hres := ih hvs_nd (T.erase v) hsub' _ _ _ _ _ hmem'
      have h1 : a * (v + 1) * ∏ x ∈ T.erase v, (x + 1) = a * ∏ x ∈ T, (x + 1) := by
        rw [mul_assoc, Finset.mul_prod_erase T (fun x => x + 1) hvT]
      have h2 : b * v * ∏ x ∈ T.erase v, x = b * ∏ x ∈ T, x := by
        rw [mul_assoc, Finset.mul_prod_erase T (fun x => x) hvT]
      have h3 : c * (v + 1) * ∏ x ∈ T.erase v, (x + 1) = c * ∏ x ∈ T, (x + 1) := by
        rw [mul_assoc, Finset.mul_prod_erase T (fun x => x + 1) hvT]
      have h4 : d * v * ∏ x ∈ T.erase v, x = d * ∏ x ∈ T, x := by
        rw [mul_assoc, Finset.mul_prod_erase T (fun x => x) hvT]
      rwa [h1, h2, h3, h4] at hres
    · have hsub' : ∀ x ∈ T, x ∈ vs := by
        intro x hx
        rcases List.mem_cons.mp (hsub x hx) with rfl | h'
        · exact (hvT hx).elim
        · exact h'
      exact ih hvs_nd T hsub' _ a b c d (List.mem_append_left _ hmem)

private lemma sum_digits_le_u {S : Finset ℕ} {p : ℕ}
    (hS : ∀ x ∈ S, x.Prime ∧ x % 10 = 1) (hp : p.Prime) (hp3 : p % 10 = 3)
    (hpal : ∀ d ∈ ((∏ x ∈ S, x) * p).divisors, Pal d)
    {k : ℕ} (hk : 1 ≤ k) :
    (∑ x ∈ S, x / 10 ^ k % 10) ≤ (∏ x ∈ S, x) / 10 ^ k % 10 := by
  suffices hgen : ∀ T : Finset ℕ, T ⊆ S →
      (∑ x ∈ T, x / 10 ^ k % 10) ≤ (∏ x ∈ T, x) / 10 ^ k % 10 from hgen S Subset.rfl
  intro T
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    intro hsub
    rw [sum_insert ha, prod_insert ha]
    have hdvd : a * (∏ x ∈ s, x) ∣ ∏ x ∈ S, x := by
      have := prod_dvd_prod_of_subset _ _ (fun x : ℕ => x) hsub
      rwa [prod_insert ha] at this
    have he := ends_le_u hS hp hp3 hpal hdvd hk
    have ih' := ih ((subset_insert _ _).trans hsub)
    omega

private lemma lift_pow_nat (x k : ℕ) :
    x % 10 ^ (k + 1) = x % 10 ^ k + (x / 10 ^ k % 10) * 10 ^ k := by
  rw [pow_succ]
  have hh := Nat.mod_add_div (x % (10 ^ k * 10)) (10 ^ k)
  rw [Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, Nat.mul_comm (10 ^ k)] at hh
  exact hh.symm

private lemma genLift_mem (Dk b : ℕ) (L : List ℕ) (f : ℕ → ℕ)
    (hsum : (L.map f).sum ≤ b) :
    (L.map (fun x => x % Dk + f x * Dk), (L.map f).sum) ∈
      List.rec (motive := fun _ => List (List ℕ × ℕ)) [([], 0)] (fun v _ ih =>
        (List.range (b + 1)).flatMap fun d =>
          (ih.filter (fun p => p.2 + d ≤ b)).map (fun p => ((v + d * Dk) :: p.1, p.2 + d)))
        (L.map (fun x => x % Dk)) := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons] at hsum ⊢
    have ih' := ih (by omega)
    refine List.mem_flatMap.mpr ⟨f x, List.mem_range.mpr (by omega), ?_⟩
    refine List.mem_map.mpr ⟨(xs.map (fun y => y % Dk + f y * Dk), (xs.map f).sum), ?_, ?_⟩
    · exact List.mem_filter.mpr ⟨ih', decide_eq_true (by omega)⟩
    · simp [Nat.add_comm]

private lemma newParts_mem (remB remInact : ℕ) (es : List ℕ)
    (hsort : es.Pairwise (· ≤ ·)) (hpos : ∀ e ∈ es, 1 ≤ e)
    (hsum : es.sum ≤ remB) (hlen : es.length ≤ remInact) (hb : remB ≤ 3) :
    es ∈ ([[]]
      ++ (if 1 ≤ remB ∧ 1 ≤ remInact then [[1]] else [])
      ++ (if 2 ≤ remB ∧ 1 ≤ remInact then [[2]] else [])
      ++ (if 2 ≤ remB ∧ 2 ≤ remInact then [[1, 1]] else [])
      ++ (if 3 ≤ remB ∧ 1 ≤ remInact then [[3]] else [])
      ++ (if 3 ≤ remB ∧ 2 ≤ remInact then [[1, 2]] else [])
      ++ (if 3 ≤ remB ∧ 3 ≤ remInact then [[1, 1, 1]] else [])) := by
  cases es with
  | nil => simp
  | cons a l1 =>
    have ha := hpos a (by simp)
    cases l1 with
    | nil =>
      simp only [List.sum_cons, List.sum_nil, add_zero, List.length_cons, List.length_nil] at hsum hlen
      have ha3 : a = 1 ∨ a = 2 ∨ a = 3 := by omega
      rcases ha3 with rfl | rfl | rfl
      · simp [show 1 ≤ remB by omega, show 1 ≤ remInact by omega]
      · simp [show 2 ≤ remB by omega, show 1 ≤ remInact by omega]
      · simp [show 3 ≤ remB by omega, show 1 ≤ remInact by omega]
    | cons b l2 =>
      have hb1 := hpos b (by simp)
      have hab : a ≤ b := (List.pairwise_cons.mp hsort).1 b (by simp)
      cases l2 with
      | nil =>
        simp only [List.sum_cons, List.sum_nil, add_zero, List.length_cons, List.length_nil] at hsum hlen
        have hcase : (a = 1 ∧ b = 1) ∨ (a = 1 ∧ b = 2) := by omega
        rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [show 2 ≤ remInact by omega] <;> omega
      | cons c l3 =>
        have hc1 := hpos c (by simp)
        cases l3 with
        | nil =>
          simp only [List.sum_cons, List.sum_nil, add_zero, List.length_cons, List.length_nil] at hsum hlen
          have h111 : a = 1 ∧ b = 1 ∧ c = 1 := by omega
          rcases h111 with ⟨rfl, rfl, rfl⟩
          simp [show 3 ≤ remB by omega, show 3 ≤ remInact by omega]
        | cons d l4 =>
          have hd1 := hpos d (by simp)
          simp only [List.sum_cons] at hsum
          omega

set_option maxHeartbeats 1200000 in
private lemma state_necessary {S : Finset ℕ} {p : ℕ}
    (hcard3 : 3 ≤ S.card) (hcard19 : S.card ≤ 19)
    (hS : ∀ x ∈ S, Nat.Prime x ∧ x % 10 = 1)
    (hp : p.Prime) (hp3 : p % 10 = 3)
    (hm5 : (∏ x ∈ S, (x + 1) / 2) % 5 = 1)
    (hdig : ∀ i : ℕ, (∏ x ∈ S, x) / 10 ^ i % 10 ≤ 3)
    (hpal : ∀ d ∈ ((∏ x ∈ S, x) * p).divisors, Pal d)
    (hMpal : Pal ((∏ x ∈ S, (x + 1) / 2) * ((p + 1) / 2)))
    (k : ℕ) (hk : 1 ≤ k) :
    let rev := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) (fun h f n => n % 10 * 10 ^ h + f (n / 10))
    let log10K := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) (fun _ f n => if n < 10 then 0 else 1 + f (n / 10))
    let ordIns : ℕ → List ℕ → List ℕ := fun x l => l.rec [x] (fun y ys ih => if x ≤ y then x :: y :: ys else y :: ih)
    let insSort : List ℕ → List ℕ := fun l => l.foldr ordIns []
    let dedup : List ℕ → List ℕ := fun l => l.rec [] (fun x _ ih => match ih with | [] => [x] | y :: ys => if x == y then y :: ys else x :: y :: ys)
    let convAt : ℕ → ℕ → ℕ → ℕ := fun idx a b => (List.range (idx + 1)).foldl (fun acc j => acc + (a / 10 ^ j % 10) * (b / 10 ^ (idx - j) % 10)) 0
    let uCf : ℕ → List ℕ → Bool × ℕ := fun k act =>
      let Dk := 10 ^ k
      act.foldr (fun v st => if !st.1 then (false, 0) else if convAt (k - 1) st.2 v ≤ 3 then (true, st.2 * v % Dk) else (false, 0)) (true, 1)
    let isShort1 : ℕ → ℕ → Bool := fun k v =>
      let Dk := 10 ^ k; let D1 := 10 ^ (k - 1); let lg := log10K k v
      decide (1 < v ∧ v < Dk ∧ v % 3 ≠ 0 ∧ v ≠ 121 ∧ v ≠ 10001 ∧ (v = 11 ∨ lg % 2 = 0) ∧ rev k v * 10 ^ lg = v * D1)
    let isShort3 : ℕ → ℕ → Bool := fun k pm =>
      let Dk := 10 ^ k; let D1 := 10 ^ (k - 1); let lg := log10K k pm
      decide (3 ≤ pm ∧ pm < Dk ∧ (pm = 3 ∨ pm % 3 ≠ 0) ∧ lg % 2 = 0 ∧ rev k pm * 10 ^ lg = pm * D1)
    let tailPair : ℕ → ℕ → ℕ × ℕ := fun r k =>
      if k == 1 then (1104, 1000) else if k == 2 then (1020, 1000) else if k == 3 || k == 4 then (600, 599) else (10 ^ k + 1, 10 ^ k + 1 - r)
    let testPm : ℕ → ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ × ℕ × ℕ) → List ℕ → ℕ → Bool := fun r k uk ru mMod sopts clist pm =>
      let Dk := 10 ^ k; let D1 := 10 ^ (k - 1); let halfD := 5 * D1; let D2 := 2 ^ (r + 1)
      if !(decide (convAt (k - 1) uk pm ≤ 9)) then false else
      let upk := uk * pm % Dk; let rp := rev k pm; let rup := rev k upk
      if !(decide (ru * rp < (rup + 1) * D1 ∧ rup * D1 < (ru + 1) * (rp + 1))) then false else
      let Mcands := if k == 1 then [2, 7] else let M0 := mMod * ((pm + 1) / 2) % halfD; [M0, M0 + halfD]
      let popts := (1, 1, 3 * Dk + 1, 3 * Dk, false) :: (if isShort3 k pm then [(pm + 1, pm, pm + 1, pm, pm == 3)] else [])
      Mcands.any fun Mc =>
        let d0 := Mc % 10
        (d0 == 2 || d0 == 7) &&
        let rM := rev k Mc
        popts.any fun po =>
          (!(d0 == 7 && po.2.2.2.2)) &&
          sopts.any fun so =>
            let loN := po.1 * so.1; let loD := po.2.1 * so.2.1
            let hiN := po.2.2.1 * so.2.2.1; let hiD := po.2.2.2.1 * so.2.2.2
            clist.any fun sc => decide (rup * loN * sc < (rM + 1) * D2 * loD ∧ rM * D2 * hiD < (rup + 1) * hiN * sc)
    let r := S.card
    let act := insSort ((S.toList.map (fun x => x % 10 ^ k)).filter (· ≠ 1))
    let halfD := 5 * 10 ^ (k - 1)
    let tp := tailPair r k
    let D2 := 2 ^ (r + 1)
    let clist := ((List.range (r + 2)).map (fun c => 10 ^ c)).filter (fun sc => decide (3 * sc < 8 * D2 ∧ D2 < 4 * sc))
    let scands := dedup (act.filter (isShort1 k))
    let sopts := scands.foldl (fun opts sv => opts ++ opts.map (fun o => (o.1 * (sv + 1), o.2.1 * sv, o.2.2.1 * (sv + 1), o.2.2.2 * sv))) [(1, 1, tp.1, tp.2)]
    let mMod := act.foldr (fun v acc => acc * ((v + 1) / 2) % halfD) 1
    let uc := uCf k act
    uc.1 = true ∧ testPm r k uc.2 (rev k uc.2) mMod sopts clist (p % 10 ^ k) = true := by
  intro rev log10K ordIns insSort dedup convAt uCf isShort1 isShort3 tailPair testPm
    r act halfD tp D2 clist scands sopts mMod uc
  have rz : ∀ n, rev 0 n = 0 := fun _ => rfl
  have rs : ∀ h n, rev (h + 1) n = n % 10 * 10 ^ h + rev h (n / 10) := fun _ _ => rfl
  have hoi_nil : ∀ x, ordIns x [] = [x] := fun _ => rfl
  have hoi_cons : ∀ x y ys, ordIns x (y :: ys) = if x ≤ y then x :: y :: ys else y :: ordIns x ys := fun _ _ _ => rfl
  have his_nil : insSort [] = [] := rfl
  have his_cons : ∀ x xs, insSort (x :: xs) = ordIns x (insSort xs) := fun _ _ => rfl
  have hdd_nil : dedup [] = [] := rfl
  have hdd_cons : ∀ x xs, dedup (x :: xs) = match dedup xs with | [] => [x] | y :: ys => if x == y then y :: ys else x :: y :: ys := fun _ _ => rfl
  let u := ∏ x ∈ S, x
  let m := ∏ x ∈ S, (x + 1) / 2
  let M := m * ((p + 1) / 2)
  let Dk := 10 ^ k
  let D1 := 10 ^ (k - 1)
  have hu_pos : 0 < u := prod_pos_of_primes (fun x hx => (hS x hx).1)
  have hu_ne : u ≠ 0 := hu_pos.ne'
  have hup_ne : u * p ≠ 0 := Nat.mul_ne_zero hu_ne hp.ne_zero
  have hm_pos : 0 < m := Finset.prod_pos fun x hx => by have := (hS x hx).1.two_le; omega
  have hM_pos : 0 < M := Nat.mul_pos hm_pos (by have := hp.two_le; omega)
  have hM_ne : M ≠ 0 := hM_pos.ne'
  have hupal : Pal u := dvd_up_pal hS hp hpal (dvd_mul_right u p)
  have hppal : Pal p := dvd_up_pal hS hp hpal (dvd_mul_left p u)
  have huppal : Pal (u * p) := dvd_up_pal hS hp hpal dvd_rfl
  -- Partition S into active A and inactive I at depth k
  let A := S.filter (fun x => x % Dk ≠ 1)
  let I := S.filter (fun x => x % Dk = 1)
  have hAI_prod : (∏ x ∈ A, x) * (∏ x ∈ I, x) = u := by
    have := Finset.prod_filter_mul_prod_filter_not S (fun x => x % Dk ≠ 1) (fun x => x)
    simpa [A, I, u] using this
  have hAI_m : (∏ x ∈ A, (x + 1) / 2) * (∏ x ∈ I, (x + 1) / 2) = m := by
    have := Finset.prod_filter_mul_prod_filter_not S (fun x => x % Dk ≠ 1) (fun x => (x + 1) / 2)
    simpa [A, I, m] using this
  have hI_mod := prod_inactive_mod (S := I) hk (fun x hx => (Finset.mem_filter.mp hx).2)
  -- Lift act to a permutation L_A of A.toList
  have hact_perm_A : (A.toList.map (fun x => x % Dk)).Perm act := by
    have hf : (S.toList.map (fun x => x % Dk)).filter (· ≠ 1) =
        (S.toList.filter (fun x => decide (x % Dk ≠ 1))).map (fun x => x % Dk) := by
      rw [List.filter_map]; rfl
    have hperm_filt : (S.toList.filter (fun x => decide (x % Dk ≠ 1))).Perm A.toList := by
      rw [List.perm_ext_iff_of_nodup (S.nodup_toList.filter _) A.nodup_toList]
      intro x; simp [A]
    have h1 : (A.toList.map (fun x => x % Dk)).Perm ((S.toList.map (fun x => x % Dk)).filter (· ≠ 1)) := by
      rw [hf]; exact hperm_filt.symm.map _
    exact h1.trans (insSort_perm ordIns insSort hoi_nil hoi_cons his_nil his_cons _).symm
  obtain ⟨L_A, hLA_perm, hLA_map⟩ := exists_perm_map (fun x => x % Dk) hact_perm_A
  have hLA_prod : L_A.prod = ∏ x ∈ A, x := by
    rw [hLA_perm.prod_eq, Finset.prod_toList]
  have hLA_dvd : L_A.prod ∣ u := by rw [hLA_prod, ← hAI_prod]; exact dvd_mul_right _ _
  have hu_mod : L_A.prod % Dk = u % Dk := by
    rw [hLA_prod, ← hAI_prod, Nat.mul_mod, hI_mod.1, mul_one, Nat.mod_mod]
  -- 1. uCf soundness
  have huc_eq : uc = (true, u % Dk) := by
    unfold uc
    rw [← hLA_map]
    dsimp only [Dk] at hu_mod ⊢
    exact (uCf_sound hS hp hp3 hpal hdig hk hLA_dvd).trans (by rw [hu_mod])
  refine ⟨by rw [huc_eq], ?_⟩
  rw [huc_eq]
  dsimp only [testPm]
  -- 2. convAt (k-1) (u % Dk) (p % Dk) ≤ 9
  have hconv_up : convAt (k - 1) (u % 10 ^ k) (p % 10 ^ k) ≤ 9 := by
    unfold convAt
    rw [Nat.sub_add_cancel hk, convAt_eq_carry hS hp hp3 hpal hk dvd_rfl]
    exact Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide))
  dsimp only [Dk]
  simp only [hconv_up, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  -- 3. High window for u * p
  have hup_mod : (u % 10 ^ k * (p % 10 ^ k)) % 10 ^ k = (u * p) % 10 ^ k := by rw [← Nat.mul_mod]
  have hru : rev k (u % 10 ^ k) = rev k u := rev_mod rev rz rs k u
  have hrp : rev k (p % 10 ^ k) = rev k p := rev_mod rev rz rs k p
  have hrup : rev k ((u % 10 ^ k * (p % 10 ^ k)) % 10 ^ k) = rev k (u * p) := by
    rw [hup_mod, rev_mod rev rz rs k (u * p)]
  have hD1_pos : 0 < 10 ^ (k - 1) := by positivity
  have hw_u := high_window rev rz rs hu_ne hupal rfl (k - 1)
  have hw_p := high_window rev rz rs hp.ne_zero hppal rfl (k - 1)
  have hw_up := high_window rev rz rs hup_ne huppal (prod_log_add hS hp hp3 hpal dvd_rfl) (k - 1)
  rw [Nat.sub_add_cancel hk] at hw_u hw_p hw_up
  have hwin_up : rev k (u % 10 ^ k) * rev k (p % 10 ^ k) < (rev k (u % 10 ^ k * (p % 10 ^ k) % 10 ^ k) + 1) * 10 ^ (k - 1) ∧
      rev k (u % 10 ^ k * (p % 10 ^ k) % 10 ^ k) * 10 ^ (k - 1) < (rev k (u % 10 ^ k) + 1) * (rev k (p % 10 ^ k) + 1) := by
    rw [hru, hrp, hrup]
    have hlog_pow : 10 ^ (Nat.log 10 u + Nat.log 10 p) = 10 ^ (Nat.log 10 u) * 10 ^ (Nat.log 10 p) := pow_add _ _ _
    rw [hlog_pow] at hw_up
    have hlo := Nat.mul_le_mul hw_u.1 hw_p.1
    have hhi := Nat.mul_lt_mul'' hw_u.2 hw_p.2
    constructor
    · apply Nat.lt_of_mul_lt_mul_right (a := 10 ^ (Nat.log 10 u) * 10 ^ (Nat.log 10 p))
      linarith only [hlo, Nat.mul_lt_mul_of_pos_right hw_up.2 hD1_pos]
    · apply Nat.lt_of_mul_lt_mul_right (a := 10 ^ (Nat.log 10 u) * 10 ^ (Nat.log 10 p))
      linarith only [hhi, Nat.mul_le_mul_right (10 ^ (k - 1)) hw_up.1]
  rw [decide_eq_true hwin_up]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  -- 4. M % Dk ∈ Mcands
  have hM5 : M % 5 = 2 := by
    unfold M; have : ((p + 1) / 2) % 5 = 2 := by omega
    rw [Nat.mul_mod, hm5, this]
  have hM10 : M % 10 = 2 ∨ M % 10 = 7 := by omega
  have hM_mod_half : M % halfD = mMod * ((p % Dk + 1) / 2) % halfD := by
    have hLA_odd : ∀ x ∈ L_A, Odd x := fun x hx => by
      have hxS : x ∈ S := (Finset.mem_filter.mp (Finset.mem_toList.mp (hLA_perm.subset hx))).1
      rw [Nat.odd_iff]; have := (hS x hxS).2; omega
    have hmMod_eq : mMod = m % halfD := by
      unfold mMod
      rw [← hLA_map, mMod_sound hk L_A hLA_odd]
      have h1 : (L_A.map (fun x => (x + 1) / 2)).prod = ∏ x ∈ A, (x + 1) / 2 := by
        rw [(hLA_perm.map _).prod_eq, Finset.prod_map_toList]
      rw [h1, ← hAI_m, Nat.mul_mod, hI_mod.2, mul_one, Nat.mod_mod]
    have h2D : 2 * halfD = Dk := by
      unfold halfD Dk; rw [← mul_assoc, show 2 * 5 = 10 by decide, ← pow_succ', Nat.sub_add_cancel hk]
    have hp_odd : Odd p := by rw [Nat.odd_iff]; omega
    have hphalf : ((p + 1) / 2) % halfD = ((p % Dk + 1) / 2) % halfD := by
      have hc := half_congr_h2 (D := halfD) hp_odd; rwa [h2D] at hc
    unfold M
    rw [Nat.mul_mod, hphalf, Nat.mul_mod mMod, hmMod_eq, Nat.mod_mod]
  have hM_in_cands : M % Dk ∈ (if k == 1 then [2, 7] else let M0 := mMod * ((p % Dk + 1) / 2) % halfD; [M0, M0 + halfD]) := by
    split_ifs with hk1
    · have hk1' : k = 1 := beq_iff_eq.mp hk1
      subst hk1'; simp [Dk]; exact hM10
    · have h2D : Dk = 2 * halfD := by
        unfold halfD Dk; rw [← mul_assoc, show 2 * 5 = 10 by decide, ← pow_succ', Nat.sub_add_cancel hk]
      have hhalf_pos : 0 < halfD := by unfold halfD; positivity
      have hlt : M % Dk < 2 * halfD := h2D ▸ Nat.mod_lt M (by omega)
      have hmod' : (M % Dk) % halfD = mMod * ((p % Dk + 1) / 2) % halfD := by
        conv_lhs => rw [h2D]
        rw [Nat.mod_mul_left_mod, hM_mod_half]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      by_cases hsm : M % Dk < halfD
      · left; rwa [Nat.mod_eq_of_lt hsm] at hmod'
      · right
        have : (M % Dk) % halfD = M % Dk - halfD := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
  -- 5. Choose valid po ∈ popts
  have hpo_ex : ∃ po ∈ ((1, 1, 3 * Dk + 1, 3 * Dk, false) ::
      (if isShort3 k (p % Dk) then [(p % Dk + 1, p % Dk, p % Dk + 1, p % Dk, p % Dk == 3)] else [])),
      (!(M % Dk % 10 == 7 && po.2.2.2.2)) = true ∧
      po.1 * p ≤ po.2.1 * (p + 1) ∧ po.2.2.2.1 * (p + 1) ≤ po.2.2.1 * p := by
    by_cases hps : p < Dk
    · have hpm : p % Dk = p := Nat.mod_eq_of_lt hps
      have his3 : isShort3 k (p % Dk) = true := by
        unfold isShort3
        rw [hpm, decide_eq_true_eq]
        have hlg_eq := log10K_eq log10K (fun _ => rfl) (fun _ _ => rfl) hps
        have hp_ge3 : 3 ≤ p := by have := hp.two_le; omega
        have hp_mod3 : p = 3 ∨ p % 3 ≠ 0 := by
          by_cases h3 : p = 3
          · exact Or.inl h3
          · right; intro hz
            have := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hz)
            omega
        have hev : Nat.log 10 p % 2 = 0 :=
          Nat.even_iff.mp (prime_log_even hp (by omega) hppal)
        exact ⟨hp_ge3, hps, hp_mod3, by rw [hlg_eq]; exact hev,
          by rw [hlg_eq]; exact rev_short rev rz rs hp.ne_zero hppal hk hps⟩
      refine ⟨(p % Dk + 1, p % Dk, p % Dk + 1, p % Dk, p % Dk == 3),
        List.mem_cons_of_mem _ (by rw [if_pos his3]; simp), ?_, ?_, ?_⟩
      · rw [hpm]
        by_cases h3 : p = 3
        · subst h3
          have hMeven : M % Dk % 10 ≠ 7 := by
            have h10d : 10 ∣ Dk := dvd_pow_self 10 (by omega)
            rw [Nat.mod_mod_of_dvd M h10d]
            unfold M; omega
          simp [hMeven]
        · simp [h3]
      · dsimp only; rw [hpm, mul_comm]
      · dsimp only; rw [hpm, mul_comm]
    · refine ⟨(1, 1, 3 * Dk + 1, 3 * Dk, false), List.mem_cons_self, by simp, by dsimp only; omega, ?_⟩
      have hge : Dk ≤ p := not_lt.mp hps
      have hlog_ge : k ≤ Nat.log 10 p := Nat.le_log_of_pow_le (by decide) hge
      have hw := pal_at_log hp.ne_zero hppal
      rw [hp3] at hw
      have h3Dk : 3 * Dk ≤ p :=
        (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by decide) hlog_ge)).trans hw.2.1
      nlinarith
  obtain ⟨po, hpo_mem, hpo_par, hpo_lo, hpo_hi⟩ := hpo_ex
  -- 6. Choose valid so ∈ sopts
  let S_short := S.filter (fun x => x < Dk)
  let S_long := S.filter (fun x => ¬ x < Dk)
  have hS_prod_u : (∏ x ∈ S_short, x) * (∏ x ∈ S_long, x) = u :=
    Finset.prod_filter_mul_prod_filter_not S (fun x => x < Dk) (fun x => x)
  have hS_prod_w : (∏ x ∈ S_short, (x + 1)) * (∏ x ∈ S_long, (x + 1)) = ∏ x ∈ S, (x + 1) :=
    Finset.prod_filter_mul_prod_filter_not S (fun x => x < Dk) (fun x => x + 1)
  have htail_bd : tp.2 * (∏ x ∈ S_long, (x + 1)) ≤ tp.1 * (∏ x ∈ S_long, x) := by
    have hsub : S_long ⊆ S := Finset.filter_subset _ _
    have hR_long := prod_succ_bound_subset hS hp hp3 hpal hdig hsub
    unfold tp tailPair
    by_cases hk1 : k = 1
    · subst hk1; simp; exact hR_long.2.2
    by_cases hk2 : k = 2
    · subst hk2; simp
      apply hR_long.2.1
      intro h11; have := (Finset.mem_filter.mp h11).2; simp [Dk] at this
    by_cases hk34 : k = 3 ∨ k = 4
    · have hif : (k == 1) = false ∧ (k == 2) = false ∧ (k == 3 || k == 4) = true := by
        rcases hk34 with rfl | rfl <;> decide
      rw [hif.1, hif.2.1, hif.2.2]; simp
      apply tail_prod_bound_10000 hS hp hp3 hpal hdig hsub
      intro x hx
      have hxS := (Finset.mem_filter.mp hx).1
      have hxge : Dk ≤ x := not_lt.mp (Finset.mem_filter.mp hx).2
      have h1000 : 1000 ≤ x := (show 1000 ≤ Dk by unfold Dk; rcases hk34 with rfl | rfl <;> decide).trans hxge
      have hxp := (hS x hxS).1
      have hxpal := dvd_up_pal hS hp hpal ((Finset.dvd_prod_of_mem _ hxS).trans (dvd_mul_right _ _))
      have hlg3 : 3 ≤ Nat.log 10 x := Nat.le_log_of_pow_le (by decide) h1000
      have hev := prime_log_even hxp (by omega) hxpal
      have hlg4 : 4 ≤ Nat.log 10 x := by rw [Nat.even_iff] at hev; omega
      exact (Nat.pow_le_pow_right (by decide) hlg4).trans (Nat.pow_log_le_self 10 hxp.ne_zero)
    · have hk5 : 5 ≤ k := by omega
      have hif : (k == 1) = false ∧ (k == 2) = false ∧ (k == 3 || k == 4) = false := by
        refine ⟨beq_false_of_ne hk1, beq_false_of_ne hk2, ?_⟩
        simp [show k ≠ 3 by omega, show k ≠ 4 by omega]
      rw [hif.1, hif.2.1, hif.2.2]; simp
      have h10k : 100000 ≤ Dk := Nat.pow_le_pow_right (by decide : 0 < 10) hk5
      exact long_prod_bernoulli (D := 10 ^ k) (r := r) (Finset.card_le_card hsub)
        (show r < 10 ^ k + 1 by unfold r; dsimp only [Dk] at h10k; omega)
        (show 0 < 10 ^ k by positivity)
        (fun x hx => not_lt.mp (Finset.mem_filter.mp hx).2)
  have hSshort_sub : ∀ x ∈ S_short, x ∈ scands := by
    intro x hx
    obtain ⟨hxS, hxlt⟩ := Finset.mem_filter.mp hx
    have hxp := (hS x hxS).1
    have hx1 := (hS x hxS).2
    have hxmod : x % Dk = x := Nat.mod_eq_of_lt hxlt
    have hxpal := dvd_up_pal hS hp hpal ((Finset.dvd_prod_of_mem _ hxS).trans (dvd_mul_right _ _))
    have hx_act : x ∈ act := by
      have hmemA : x ∈ A := Finset.mem_filter.mpr ⟨hxS, by rw [hxmod]; exact hxp.ne_one⟩
      have hmem1 : x ∈ A.toList.map (fun z => z % Dk) :=
        List.mem_map.mpr ⟨x, Finset.mem_toList.mpr hmemA, hxmod⟩
      exact hact_perm_A.subset hmem1
    have his1 : isShort1 k x = true := by
      unfold isShort1
      rw [decide_eq_true_eq]
      have hlg_eq := log10K_eq log10K (fun _ => rfl) (fun _ _ => rfl) hxlt
      have hx_mod3 : x % 3 ≠ 0 := by
        intro hz
        have := (Nat.dvd_prime hxp).mp (Nat.dvd_of_mod_eq_zero hz)
        omega
      have hx121 : x ≠ 121 := fun h => (by decide : ¬ Nat.Prime 121) (h ▸ hxp)
      have hx10001 : x ≠ 10001 := by
        intro h; subst h
        have := (Nat.dvd_prime hxp).mp (⟨137, rfl⟩ : 73 ∣ 10001)
        omega
      have h11ev : x = 11 ∨ Nat.log 10 x % 2 = 0 := by
        by_cases h11 : x = 11
        · exact Or.inl h11
        · exact Or.inr (Nat.even_iff.mp (prime_log_even hxp h11 hxpal))
      exact ⟨hxp.one_lt, hxlt, hx_mod3, hx121, hx10001, by rw [hlg_eq]; exact h11ev,
        by rw [hlg_eq]; exact rev_short rev rz rs hxp.ne_zero hxpal hk hxlt⟩
    exact (mem_dedup_iff dedup hdd_nil hdd_cons _ x).mpr (List.mem_filter.mpr ⟨hx_act, his1⟩)
  have hscands_nd : scands.Nodup :=
    dedup_nodup dedup hdd_nil hdd_cons
      ((insSort_pairwise ordIns insSort hoi_nil hoi_cons his_nil his_cons _).filter _)
  let so := (∏ x ∈ S_short, (x + 1), ∏ x ∈ S_short, x,
    tp.1 * ∏ x ∈ S_short, (x + 1), tp.2 * ∏ x ∈ S_short, x)
  have hso_mem : so ∈ sopts := sopts_mem_subset scands hscands_nd S_short hSshort_sub tp.1 tp.2
  have hso_lo : so.1 * u ≤ so.2.1 * (∏ x ∈ S, (x + 1)) := by
    dsimp only [so]
    rw [← hS_prod_u, ← hS_prod_w]
    have hlong_le : ∏ x ∈ S_long, x ≤ ∏ x ∈ S_long, (x + 1) :=
      Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.le_succ _)
    have := Nat.mul_le_mul_left ((∏ x ∈ S_short, (x + 1)) * (∏ x ∈ S_short, x)) hlong_le
    linarith only [this]
  have hso_hi : so.2.2.2 * (∏ x ∈ S, (x + 1)) ≤ so.2.2.1 * u := by
    dsimp only [so]
    rw [← hS_prod_u, ← hS_prod_w]
    have := Nat.mul_le_mul_left ((∏ x ∈ S_short, x) * (∏ x ∈ S_short, (x + 1))) htail_bd
    linarith only [this]
  -- 7. Choose valid sc = 10^c ∈ clist
  have h2M_eq : D2 * M = (∏ x ∈ S, (x + 1)) * (p + 1) := by
    unfold D2 r M
    have h2p : 2 * ((p + 1) / 2) = p + 1 := by omega
    rw [pow_succ, mul_assoc, mul_left_comm 2, h2p, ← mul_assoc, prod_two_pow_mul_m hS]
  have hR_all := (prod_succ_bound_subset hS hp hp3 hpal hdig Subset.rfl).2.2
  have hp_bd : 3 * (p + 1) ≤ 4 * p := by have := hp.two_le; omega
  have hup_win := pal_at_log hup_ne huppal
  have hup10 : (u * p) % 10 = 3 := by
    rw [Nat.mul_mod, prod_mod_ten_one (fun x hx => (hS x hx).2), hp3]
  rw [hup10] at hup_win
  have hM_win := pal_at_log hM_ne hMpal
  have hM_bounds : 2 * 10 ^ (Nat.log 10 M) ≤ M ∧ M < 8 * 10 ^ (Nat.log 10 M) := by
    rcases hM10 with h | h <;> rw [h] at hM_win <;> omega
  have hD2M_gt : 3 * 10 ^ (Nat.log 10 (u * p)) < D2 * M := by
    rw [h2M_eq]
    have hW_ge : u ≤ ∏ x ∈ S, (x + 1) :=
      Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.le_succ _)
    have : u * p < (∏ x ∈ S, (x + 1)) * (p + 1) :=
      Nat.mul_lt_mul_of_le_of_lt' hW_ge (Nat.lt_succ_self p) (by omega)
    exact hup_win.2.1.trans_lt this
  have hD2M_lt : D2 * M < 8 * 10 ^ (Nat.log 10 (u * p)) := by
    rw [h2M_eq]
    have h1 : 3000 * ((∏ x ∈ S, (x + 1)) * (p + 1)) ≤ 4416 * (u * p) := by
      calc 3000 * ((∏ x ∈ S, (x + 1)) * (p + 1))
          = (1000 * ∏ x ∈ S, (x + 1)) * (3 * (p + 1)) := by ring
        _ ≤ (1104 * u) * (4 * p) := Nat.mul_le_mul hR_all hp_bd
        _ = 4416 * (u * p) := by ring
    have h3 : u * p < 4 * 10 ^ (Nat.log 10 (u * p)) := hup_win.2.2
    omega
  have hlogM_le : Nat.log 10 M ≤ Nat.log 10 (u * p) := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 10)).mp
    have hD2_ge : 16 ≤ D2 := Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ r + 1 by unfold r; omega)
    have hM_le := Nat.pow_log_le_self 10 hM_ne
    have : 16 * M ≤ D2 * M := Nat.mul_le_mul_right M hD2_ge
    linarith only [this, hD2M_lt, hM_le]
  let c := Nat.log 10 (u * p) - Nat.log 10 M
  have hpow_c : 10 ^ (Nat.log 10 (u * p)) = 10 ^ c * 10 ^ (Nat.log 10 M) := by
    rw [← pow_add, Nat.sub_add_cancel hlogM_le]
  have hc_lo : 3 * 10 ^ c < 8 * D2 := by
    apply Nat.lt_of_mul_lt_mul_right (a := 10 ^ (Nat.log 10 M))
    have h1 := Nat.mul_lt_mul_of_pos_left hM_bounds.2 (show 0 < D2 by unfold D2; positivity)
    linarith only [hD2M_gt, h1, congrArg (3 * ·) hpow_c]
  have hc_hi : D2 < 4 * 10 ^ c := by
    apply Nat.lt_of_mul_lt_mul_right (a := 2 * 10 ^ (Nat.log 10 M))
    have h1 := Nat.mul_le_mul_left D2 hM_bounds.1
    linarith only [h1, hD2M_lt, congrArg (8 * ·) hpow_c]
  have hc_lt : c < r + 2 := by
    by_contra! hge
    have h1 : 10 ^ (r + 2) ≤ 10 ^ c := Nat.pow_le_pow_right (by decide) hge
    have h2 : 8 * 2 ^ (r + 1) < 3 * 10 ^ (r + 2) := by
      have : 2 ^ (r + 1) ≤ 10 ^ (r + 1) := Nat.pow_le_pow_left (by decide) _
      have hpos : 0 < 10 ^ (r + 1) := by positivity
      have h10 : 10 ^ (r + 2) = 10 ^ (r + 1) * 10 := pow_succ 10 (r + 1)
      omega
    unfold D2 at hc_lo; omega
  have hsc_mem : 10 ^ c ∈ clist :=
    List.mem_filter.mpr ⟨List.mem_map.mpr ⟨c, List.mem_range.mpr hc_lt, rfl⟩,
      decide_eq_true ⟨hc_lo, hc_hi⟩⟩
  -- 8. Combine everything into the final `.any` chain!
  refine List.any_eq_true.mpr ⟨M % Dk, hM_in_cands, ?_⟩
  have hd0_eq : M % Dk % 10 = M % 10 := Nat.mod_mod_of_dvd M (dvd_pow_self 10 (by omega))
  have hd0_ok : (M % Dk % 10 == 2 || M % Dk % 10 == 7) = true := by
    rw [hd0_eq]; rcases hM10 with h | h <;> simp [h]
  simp only [hd0_ok, Bool.true_and]
  refine List.any_eq_true.mpr ⟨po, hpo_mem, ?_⟩
  simp only [hpo_par, Bool.true_and]
  refine List.any_eq_true.mpr ⟨so, hso_mem, ?_⟩
  refine List.any_eq_true.mpr ⟨10 ^ c, hsc_mem, ?_⟩
  rw [decide_eq_true_eq, hrup, rev_mod rev rz rs k M]
  have hw_M := high_window rev rz rs hM_ne hMpal rfl (k - 1)
  rw [Nat.sub_add_cancel hk] at hw_M
  have hw_up' := high_window rev rz rs hup_ne huppal rfl (k - 1)
  rw [Nat.sub_add_cancel hk] at hw_up'
  have hlo_all : po.1 * so.1 * (u * p) ≤ po.2.1 * so.2.1 * (D2 * M) := by
    rw [h2M_eq]
    have h := Nat.mul_le_mul hpo_lo hso_lo
    linarith only [h]
  have hhi_all : po.2.2.2.1 * so.2.2.2 * (D2 * M) ≤ po.2.2.1 * so.2.2.1 * (u * p) := by
    rw [h2M_eq]
    have h := Nat.mul_le_mul hpo_hi hso_hi
    linarith only [h]
  have hloN_pos : 0 < po.1 * so.1 := by
    have hp1 : 0 < po.1 := by
      rcases List.mem_cons.mp hpo_mem with rfl | h'
      · dsimp only; decide
      · split_ifs at h'
        · simp only [List.mem_singleton] at h'; rw [h']; dsimp only; omega
        · simp at h'
    have hs1 : 0 < so.1 := Finset.prod_pos (fun _ _ => Nat.succ_pos _)
    exact Nat.mul_pos hp1 hs1
  have hloD_pos : 0 < po.2.1 * so.2.1 := by
    have hp2 : 0 < po.2.1 := by
      rcases List.mem_cons.mp hpo_mem with rfl | h'
      · dsimp only; decide
      · split_ifs at h' with hs3
        · simp only [List.mem_singleton] at h'; rw [h']
          unfold isShort3 at hs3; rw [decide_eq_true_eq] at hs3; dsimp only; omega
        · simp at h'
    have hs2 : 0 < so.2.1 := Finset.prod_pos (fun x hx => (hS x (Finset.mem_filter.mp hx).1).1.pos)
    exact Nat.mul_pos hp2 hs2
  have hhiN_pos : 0 < po.2.2.1 * so.2.2.1 := by
    have hp3' : 0 < po.2.2.1 := by
      rcases List.mem_cons.mp hpo_mem with rfl | h'
      · positivity
      · split_ifs at h'
        · simp only [List.mem_singleton] at h'; rw [h']; dsimp only; omega
        · simp at h'
    have hs3' : 0 < so.2.2.1 := by
      dsimp only [so]; apply Nat.mul_pos
      · unfold tp tailPair; split_ifs <;> positivity
      · exact Finset.prod_pos (fun _ _ => Nat.succ_pos _)
    exact Nat.mul_pos hp3' hs3'
  have hMpow_pos : 0 < 10 ^ (Nat.log 10 M) := by positivity
  constructor
  · apply Nat.lt_of_mul_lt_mul_right (a := 10 ^ (Nat.log 10 M))
    calc rev k (u * p) * (po.1 * so.1) * 10 ^ c * 10 ^ (Nat.log 10 M)
        = (po.1 * so.1) * (rev k (u * p) * (10 ^ c * 10 ^ (Nat.log 10 M))) := by ring
      _ = (po.1 * so.1) * (rev k (u * p) * 10 ^ (Nat.log 10 (u * p))) := by rw [← hpow_c]
      _ ≤ (po.1 * so.1) * (u * p * 10 ^ (k - 1)) := Nat.mul_le_mul_left _ hw_up'.1
      _ = (po.1 * so.1 * (u * p)) * 10 ^ (k - 1) := by ring
      _ ≤ (po.2.1 * so.2.1 * (D2 * M)) * 10 ^ (k - 1) := Nat.mul_le_mul_right _ hlo_all
      _ = (po.2.1 * so.2.1 * D2) * (M * 10 ^ (k - 1)) := by ring
      _ < (po.2.1 * so.2.1 * D2) * ((rev k M + 1) * 10 ^ (Nat.log 10 M)) :=
          Nat.mul_lt_mul_of_pos_left hw_M.2 (Nat.mul_pos hloD_pos (show 0 < D2 by unfold D2; positivity))
      _ = (rev k M + 1) * 2 ^ (r + 1) * (po.2.1 * so.2.1) * 10 ^ (Nat.log 10 M) := by dsimp only [D2]; ring
  · apply Nat.lt_of_mul_lt_mul_right (a := 10 ^ (Nat.log 10 M))
    calc rev k M * 2 ^ (r + 1) * (po.2.2.2.1 * so.2.2.2) * 10 ^ (Nat.log 10 M)
        = (po.2.2.2.1 * so.2.2.2 * D2) * (rev k M * 10 ^ (Nat.log 10 M)) := by dsimp only [D2]; ring
      _ ≤ (po.2.2.2.1 * so.2.2.2 * D2) * (M * 10 ^ (k - 1)) := Nat.mul_le_mul_left _ hw_M.1
      _ = (po.2.2.2.1 * so.2.2.2 * (D2 * M)) * 10 ^ (k - 1) := by ring
      _ ≤ (po.2.2.1 * so.2.2.1 * (u * p)) * 10 ^ (k - 1) := Nat.mul_le_mul_right _ hhi_all
      _ = (po.2.2.1 * so.2.2.1) * (u * p * 10 ^ (k - 1)) := by ring
      _ < (po.2.2.1 * so.2.2.1) * ((rev k (u * p) + 1) * 10 ^ (Nat.log 10 (u * p))) :=
          Nat.mul_lt_mul_of_pos_left hw_up'.2 hhiN_pos
      _ = (po.2.2.1 * so.2.2.1) * ((rev k (u * p) + 1) * (10 ^ c * 10 ^ (Nat.log 10 M))) := by rw [hpow_c]
      _ = (rev k (u * p) + 1) * (po.2.2.1 * so.2.2.1) * 10 ^ c * 10 ^ (Nat.log 10 M) := by ring

set_option maxHeartbeats 800000 in
private lemma state_lift {S : Finset ℕ} {p : ℕ}
    (hcard3 : 3 ≤ S.card) (hcard19 : S.card ≤ 19)
    (hS : ∀ x ∈ S, Nat.Prime x ∧ x % 10 = 1)
    (hp : p.Prime) (hp3 : p % 10 = 3)
    (hm5 : (∏ x ∈ S, (x + 1) / 2) % 5 = 1)
    (hdig : ∀ i : ℕ, (∏ x ∈ S, x) / 10 ^ i % 10 ≤ 3)
    (hpal : ∀ d ∈ ((∏ x ∈ S, x) * p).divisors, Pal d)
    (hMpal : Pal ((∏ x ∈ S, (x + 1) / 2) * ((p + 1) / 2)))
    (k : ℕ) (hk : 1 ≤ k) (cur nxt : List (List ℕ × ℕ)) :
    let rev := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) (fun h f n => n % 10 * 10 ^ h + f (n / 10))
    let log10K := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) (fun _ f n => if n < 10 then 0 else 1 + f (n / 10))
    let ordIns : ℕ → List ℕ → List ℕ := fun x l => l.rec [x] (fun y ys ih => if x ≤ y then x :: y :: ys else y :: ih)
    let insSort : List ℕ → List ℕ := fun l => l.foldr ordIns []
    let dedup : List ℕ → List ℕ := fun l => l.rec [] (fun x _ ih => match ih with | [] => [x] | y :: ys => if x == y then y :: ys else x :: y :: ys)
    let convAt : ℕ → ℕ → ℕ → ℕ := fun idx a b => (List.range (idx + 1)).foldl (fun acc j => acc + (a / 10 ^ j % 10) * (b / 10 ^ (idx - j) % 10)) 0
    let uCf : ℕ → List ℕ → Bool × ℕ := fun k act =>
      let Dk := 10 ^ k
      act.foldr (fun v st => if !st.1 then (false, 0) else if convAt (k - 1) st.2 v ≤ 3 then (true, st.2 * v % Dk) else (false, 0)) (true, 1)
    let genLift : ℕ → ℕ → List ℕ → List (List ℕ × ℕ) := fun Dk b l =>
      l.rec [([], 0)] (fun v _ ih => (List.range (b + 1)).flatMap fun d => (ih.filter (fun p => p.2 + d ≤ b)).map (fun p => ((v + d * Dk) :: p.1, p.2 + d)))
    let newParts : ℕ → ℕ → List (List ℕ) := fun remB remInact =>
      [[]] ++ (if 1 ≤ remB ∧ 1 ≤ remInact then [[1]] else [])
           ++ (if 2 ≤ remB ∧ 1 ≤ remInact then [[2]] else [])
           ++ (if 2 ≤ remB ∧ 2 ≤ remInact then [[1, 1]] else [])
           ++ (if 3 ≤ remB ∧ 1 ≤ remInact then [[3]] else [])
           ++ (if 3 ≤ remB ∧ 2 ≤ remInact then [[1, 2]] else [])
           ++ (if 3 ≤ remB ∧ 3 ≤ remInact then [[1, 1, 1]] else [])
    let expandAct : ℕ → ℕ → List ℕ → List (List ℕ) := fun r k act =>
      let Dk := 10 ^ k; let remInact := r - act.length
      (genLift Dk 3 act).flatMap fun p => (newParts (3 - p.2) remInact).map fun pt => insSort (p.1 ++ pt.map (fun d => 1 + d * Dk))
    let isShort1 : ℕ → ℕ → Bool := fun k v =>
      let Dk := 10 ^ k; let D1 := 10 ^ (k - 1); let lg := log10K k v
      decide (1 < v ∧ v < Dk ∧ v % 3 ≠ 0 ∧ v ≠ 121 ∧ v ≠ 10001 ∧ (v = 11 ∨ lg % 2 = 0) ∧ rev k v * 10 ^ lg = v * D1)
    let isShort3 : ℕ → ℕ → Bool := fun k pm =>
      let Dk := 10 ^ k; let D1 := 10 ^ (k - 1); let lg := log10K k pm
      decide (3 ≤ pm ∧ pm < Dk ∧ (pm = 3 ∨ pm % 3 ≠ 0) ∧ lg % 2 = 0 ∧ rev k pm * 10 ^ lg = pm * D1)
    let tailPair : ℕ → ℕ → ℕ × ℕ := fun r k =>
      if k == 1 then (1104, 1000) else if k == 2 then (1020, 1000) else if k == 3 || k == 4 then (600, 599) else (10 ^ k + 1, 10 ^ k + 1 - r)
    let testPm : ℕ → ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ × ℕ × ℕ) → List ℕ → ℕ → Bool := fun r k uk ru mMod sopts clist pm =>
      let Dk := 10 ^ k; let D1 := 10 ^ (k - 1); let halfD := 5 * D1; let D2 := 2 ^ (r + 1)
      if !(decide (convAt (k - 1) uk pm ≤ 9)) then false else
      let upk := uk * pm % Dk; let rp := rev k pm; let rup := rev k upk
      if !(decide (ru * rp < (rup + 1) * D1 ∧ rup * D1 < (ru + 1) * (rp + 1))) then false else
      let Mcands := if k == 1 then [2, 7] else let M0 := mMod * ((pm + 1) / 2) % halfD; [M0, M0 + halfD]
      let popts := (1, 1, 3 * Dk + 1, 3 * Dk, false) :: (if isShort3 k pm then [(pm + 1, pm, pm + 1, pm, pm == 3)] else [])
      Mcands.any fun Mc =>
        let d0 := Mc % 10
        (d0 == 2 || d0 == 7) &&
        let rM := rev k Mc
        popts.any fun po =>
          (!(d0 == 7 && po.2.2.2.2)) &&
          sopts.any fun so =>
            let loN := po.1 * so.1; let loD := po.2.1 * so.2.1
            let hiN := po.2.2.1 * so.2.2.1; let hiD := po.2.2.2.1 * so.2.2.2
            clist.any fun sc => decide (rup * loN * sc < (rM + 1) * D2 * loD ∧ rM * D2 * hiD < (rup + 1) * hiN * sc)
    let stepOk : ℕ → ℕ → List (List ℕ × ℕ) → List (List ℕ × ℕ) → Bool := fun r k cur nxt =>
      let k1 := k + 1; let Dk := 10 ^ k; let halfD := 5 * 10 ^ k; let D2 := 2 ^ (r + 1)
      let tp := tailPair r k1
      let clist := ((List.range (r + 2)).map (fun c => 10 ^ c)).filter (fun sc => decide (3 * sc < 8 * D2 ∧ D2 < 4 * sc))
      cur.all fun st => (expandAct r k st.1).all fun nact =>
        let uc := uCf k1 nact
        if !uc.1 then true else
        let uk := uc.2; let ru := rev k1 uk
        let mMod := nact.foldr (fun v acc => acc * ((v + 1) / 2) % halfD) 1
        let scands := dedup (nact.filter (isShort1 k1))
        let sopts := scands.foldl (fun opts sv => opts ++ opts.map (fun o => (o.1 * (sv + 1), o.2.1 * sv, o.2.2.1 * (sv + 1), o.2.2.2 * sv))) [(1, 1, tp.1, tp.2)]
        (List.range 10).all fun dp => let npm := st.2 + dp * Dk; !(testPm r k1 uk ru mMod sopts clist npm) || decide ((nact, npm) ∈ nxt)
    (insSort ((S.toList.map (fun x => x % 10 ^ k)).filter (· ≠ 1)), p % 10 ^ k) ∈ cur →
    stepOk S.card k cur nxt = true →
    (insSort ((S.toList.map (fun x => x % 10 ^ (k + 1))).filter (· ≠ 1)), p % 10 ^ (k + 1)) ∈ nxt := by
  intro rev log10K ordIns insSort dedup convAt uCf genLift newParts expandAct isShort1 isShort3 tailPair testPm stepOk hcur htab
  have hoi_nil : ∀ x, ordIns x [] = [x] := fun _ => rfl
  have hoi_cons : ∀ x y ys, ordIns x (y :: ys) = if x ≤ y then x :: y :: ys else y :: ordIns x ys := fun _ _ _ => rfl
  have his_nil : insSort [] = [] := rfl
  have his_cons : ∀ x xs, insSort (x :: xs) = ordIns x (insSort xs) := fun _ _ => rfl
  let act := insSort ((S.toList.map (fun x => x % 10 ^ k)).filter (· ≠ 1))
  let nact := insSort ((S.toList.map (fun x => x % 10 ^ (k + 1))).filter (· ≠ 1))
  -- Show nact ∈ expandAct S.card k act
  have hnact_mem : nact ∈ expandAct S.card k act := by
    let A := S.filter (fun x => x % 10 ^ k ≠ 1)
    let B := S.filter (fun x => x % 10 ^ k = 1 ∧ x / 10 ^ k % 10 ≠ 0)
    have hact_perm_A : (A.toList.map (fun x => x % 10 ^ k)).Perm act := by
      have hf : (S.toList.map (fun x => x % 10 ^ k)).filter (· ≠ 1) =
          (S.toList.filter (fun x => decide (x % 10 ^ k ≠ 1))).map (fun x => x % 10 ^ k) := by
        rw [List.filter_map]; rfl
      have hpf : (S.toList.filter (fun x => decide (x % 10 ^ k ≠ 1))).Perm A.toList := by
        rw [List.perm_ext_iff_of_nodup (S.nodup_toList.filter _) A.nodup_toList]
        intro x; simp [A]
      exact (hf ▸ hpf.symm.map _).trans (insSort_perm ordIns insSort hoi_nil hoi_cons his_nil his_cons _).symm
    obtain ⟨L_A, hLA_perm, hLA_map⟩ := exists_perm_map (fun x => x % 10 ^ k) hact_perm_A
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]; intro x hxA hxB
      exact (Finset.mem_filter.mp hxA).2 (Finset.mem_filter.mp hxB).2.1
    have hAB_sub : A ∪ B ⊆ S := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hsum_all : (∑ x ∈ A, x / 10 ^ k % 10) + (∑ x ∈ B, x / 10 ^ k % 10) ≤ 3 := by
      rw [← Finset.sum_union hdisj]
      exact ((Finset.sum_le_sum_of_subset hAB_sub).trans
        (sum_digits_le_u hS hp hp3 hpal hk)).trans (hdig k)
    have hsumLA : (L_A.map (fun x => x / 10 ^ k % 10)).sum = ∑ x ∈ A, x / 10 ^ k % 10 := by
      rw [(hLA_perm.map _).sum_eq, Finset.sum_map_toList]
    have hsumB : (B.toList.map (fun x => x / 10 ^ k % 10)).sum = ∑ x ∈ B, x / 10 ^ k % 10 :=
      Finset.sum_map_toList B _
    have hlenA : act.length = A.card := by
      rw [← hact_perm_A.length_eq, List.length_map, Finset.length_toList]
    have hcardB : B.card ≤ S.card - act.length := by
      have := Finset.card_le_card hAB_sub
      rw [Finset.card_union_of_disjoint hdisj, ← hlenA] at this
      omega
    -- genLift membership
    have hgl := genLift_mem (10 ^ k) 3 L_A (fun x => x / 10 ^ k % 10) (by omega)
    rw [hLA_map] at hgl
    -- newParts membership
    let es := insSort (B.toList.map (fun x => x / 10 ^ k % 10))
    have hes_perm : es.Perm (B.toList.map (fun x => x / 10 ^ k % 10)) :=
      insSort_perm ordIns insSort hoi_nil hoi_cons his_nil his_cons _
    have hes_mem : es ∈ newParts (3 - (L_A.map (fun x => x / 10 ^ k % 10)).sum) (S.card - act.length) := by
      apply newParts_mem
      · exact insSort_pairwise ordIns insSort hoi_nil hoi_cons his_nil his_cons _
      · intro e he
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (hes_perm.subset he)
        have := (Finset.mem_filter.mp (Finset.mem_toList.mp hx)).2.2
        omega
      · rw [hes_perm.sum_eq, hsumB, hsumLA]; omega
      · rw [hes_perm.length_eq, List.length_map, Finset.length_toList]; exact hcardB
      · omega
    -- Show insSort (L_A_lift ++ es.map (1 + · * 10^k)) = nact
    have hperm_nact : (L_A.map (fun x => x % 10 ^ k + (x / 10 ^ k % 10) * 10 ^ k) ++
        es.map (fun d => 1 + d * 10 ^ k)).Perm ((S.toList.map (fun x => x % 10 ^ (k + 1))).filter (· ≠ 1)) := by
      have h1 : L_A.map (fun x => x % 10 ^ k + (x / 10 ^ k % 10) * 10 ^ k) =
          L_A.map (fun x => x % 10 ^ (k + 1)) :=
        List.map_congr_left (fun x _ => (lift_pow_nat x k).symm)
      have h2 : (es.map (fun d => 1 + d * 10 ^ k)).Perm (B.toList.map (fun x => x % 10 ^ (k + 1))) := by
        have ha := hes_perm.map (fun d => 1 + d * 10 ^ k)
        rw [List.map_map] at ha
        refine ha.trans (List.Perm.of_eq ?_)
        apply List.map_congr_left
        intro x hx
        have hxB := (Finset.mem_filter.mp (Finset.mem_toList.mp hx)).2
        dsimp only [Function.comp_apply]
        rw [lift_pow_nat x k, hxB.1]
      have h3 : (L_A.map (fun x => x % 10 ^ (k + 1)) ++ es.map (fun d => 1 + d * 10 ^ k)).Perm
          ((A.toList ++ B.toList).map (fun x => x % 10 ^ (k + 1))) := by
        rw [List.map_append]
        exact (hLA_perm.map _).append h2
      have hAB_filt : (A.toList ++ B.toList).Perm (S.toList.filter (fun x => decide (x % 10 ^ (k + 1) ≠ 1))) := by
        have hndAB : (A.toList ++ B.toList).Nodup :=
          List.nodup_append.mpr ⟨A.nodup_toList, B.nodup_toList, fun x hxA y hyB hxy => by
            subst hxy; exact Finset.disjoint_left.mp hdisj (Finset.mem_toList.mp hxA) (Finset.mem_toList.mp hyB)⟩
        rw [List.perm_ext_iff_of_nodup hndAB (S.nodup_toList.filter _)]
        intro x
        simp only [List.mem_append, Finset.mem_toList, List.mem_filter, decide_eq_true_eq, A, B, Finset.mem_filter]
        constructor
        · rintro (⟨hxS, hne⟩ | ⟨hxS, heq, hnz⟩)
          · refine ⟨hxS, ?_⟩
            intro h1; apply hne
            have hdiv : 10 ^ k ∣ 10 ^ (k + 1) := Nat.pow_dvd_pow 10 (Nat.le_succ k)
            rw [← Nat.mod_mod_of_dvd x hdiv, h1, Nat.mod_eq_of_lt
              (lt_of_lt_of_le (by decide : 1 < 10 ^ 1) (Nat.pow_le_pow_right (by decide) hk))]
          · refine ⟨hxS, ?_⟩
            rw [lift_pow_nat x k, heq]
            have : 0 < 10 ^ k := by positivity
            have : 1 ≤ x / 10 ^ k % 10 := Nat.pos_of_ne_zero hnz
            nlinarith
        · rintro ⟨hxS, hne⟩
          by_cases h1 : x % 10 ^ k = 1
          · right; refine ⟨hxS, h1, ?_⟩
            intro hz; apply hne; rw [lift_pow_nat x k, h1, hz]; simp
          · left; exact ⟨hxS, h1⟩
      have hf2 : (S.toList.map (fun x => x % 10 ^ (k + 1))).filter (· ≠ 1) =
          (S.toList.filter (fun x => decide (x % 10 ^ (k + 1) ≠ 1))).map (fun x => x % 10 ^ (k + 1)) := by
        rw [List.filter_map]; rfl
      rw [h1, hf2]
      exact h3.trans (hAB_filt.map _)
    unfold expandAct
    refine List.mem_flatMap.mpr ⟨_, hgl, List.mem_map.mpr ⟨es, hes_mem, ?_⟩⟩
    exact insSort_eq_of_perm ordIns insSort hoi_nil hoi_cons his_nil his_cons hperm_nact
  -- Apply table + state_necessary at k+1
  have hnec := state_necessary hcard3 hcard19 hS hp hp3 hm5 hdig hpal hMpal (k + 1) (by omega)
  dsimp only at hnec
  have hstep1 := List.all_eq_true.mp htab (act, p % 10 ^ k) hcur
  have hstep2 := List.all_eq_true.mp hstep1 nact hnact_mem
  have huc1 : (uCf (k + 1) nact).1 = true := hnec.1
  have htest1' : testPm S.card (k + 1) (uCf (k + 1) nact).2 (rev (k + 1) (uCf (k + 1) nact).2)
      (nact.foldr (fun v acc => acc * ((v + 1) / 2) % (5 * 10 ^ k)) 1)
      ((dedup (nact.filter (isShort1 (k + 1)))).foldl (fun opts sv => opts ++ opts.map (fun o => (o.1 * (sv + 1), o.2.1 * sv, o.2.2.1 * (sv + 1), o.2.2.2 * sv))) [(1, 1, (tailPair S.card (k + 1)).1, (tailPair S.card (k + 1)).2)])
      (((List.range (S.card + 2)).map (fun c => 10 ^ c)).filter (fun sc => decide (3 * sc < 8 * 2 ^ (S.card + 1) ∧ 2 ^ (S.card + 1) < 4 * sc)))
      (p % 10 ^ (k + 1)) = true := hnec.2
  simp only [huc1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep2
  have hdp_mem : p / 10 ^ k % 10 ∈ List.range 10 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have hstep3 := List.all_eq_true.mp hstep2 (p / 10 ^ k % 10) hdp_mem
  have hpm_eq : p % 10 ^ k + p / 10 ^ k % 10 * 10 ^ k = p % 10 ^ (k + 1) := (lift_pow_nat p k).symm
  rw [hpm_eq, htest1'] at hstep3
  simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq] at hstep3
  exact hstep3

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private lemma no_card_3 {S : Finset ℕ} {p : ℕ} (hcard : S.card = 3)
    (hS : ∀ x ∈ S, Nat.Prime x ∧ x % 10 = 1) (hp : p.Prime) (hp3 : p % 10 = 3)
    (hm5 : (∏ x ∈ S, (x + 1) / 2) % 5 = 1)
    (hdig : ∀ i : ℕ, (∏ x ∈ S, x) / 10 ^ i % 10 ≤ 3)
    (hpal : ∀ d ∈ ((∏ x ∈ S, x) * p).divisors, Pal d)
    (hMpal : Pal ((∏ x ∈ S, (x + 1) / 2) * ((p + 1) / 2))) : False := by
  let ordIns : ℕ → List ℕ → List ℕ := fun x l => l.rec [x] (fun y ys ih => if x ≤ y then x :: y :: ys else y :: ih)
  let insSort : List ℕ → List ℕ := fun l => l.foldr ordIns []
  have hact1 : (S.toList.map (fun x => x % 10 ^ 1)).filter (· ≠ 1) = [] := by
    rw [List.filter_eq_nil_iff]
    intro v hv
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
    simp [(hS x (Finset.mem_toList.mp hx)).2]
  have h1 : (insSort ((S.toList.map (fun x => x % 10 ^ 1)).filter (· ≠ 1)), p % 10 ^ 1) ∈ ([([], 3)] : List (List ℕ × ℕ)) := by
    rw [hact1, pow_one, hp3]; simp [insSort]
  have h2 := state_lift (by omega) (by omega) hS hp hp3 hm5 hdig hpal hMpal 1 (by decide) _ ([([], 3), ([], 23), ([], 43), ([], 63), ([], 83), ([11], 3), ([11], 13), ([11], 23), ([11], 33), ([11], 43), ([11], 53), ([11], 63), ([11, 11], 3), ([11, 11], 13), ([11, 11], 23), ([11, 11], 33), ([21], 3), ([21], 23)] : List (List ℕ × ℕ)) h1 (by rw [hcard]; decide +kernel)
  have h3 := state_lift (by omega) (by omega) hS hp hp3 hm5 hdig hpal hMpal 2 (by decide) _ ([([11], 143), ([11], 153), ([11], 343), ([11], 353), ([11], 503), ([11], 543), ([11], 703), ([11], 903), ([11, 11], 213), ([11, 11], 413), ([11, 11, 101], 13), ([11, 101], 3), ([11, 101], 43), ([11, 101], 53), ([11, 101], 153), ([11, 101], 203), ([11, 101], 303), ([11, 101], 313), ([11, 101], 403), ([11, 101], 503), ([11, 101], 513), ([11, 101], 603), ([11, 101, 101], 3), ([11, 101, 101], 103), ([11, 101, 101], 113), ([11, 101, 101], 203), ([11, 101, 101], 303), ([11, 101, 201], 3), ([11, 111], 13), ([11, 201], 103), ([11, 201], 303), ([21], 3), ([21], 203), ([21], 403), ([21, 101], 3), ([101], 83), ([101], 663), ([101], 683), ([101, 101, 111], 3), ([101, 111], 3), ([101, 111], 103), ([101, 111], 203), ([101, 111], 303), ([101, 211], 3), ([111], 303), ([111], 503), ([121], 3), ([211], 103), ([211], 303)] : List (List ℕ × ℕ)) h2 (by rw [hcard]; decide +kernel)
  have h4 := state_lift (by omega) (by omega) hS hp hp3 hm5 hdig hpal hMpal 3 (by decide) _ ([([11], 143), ([11], 703), ([11], 1143), ([11], 1703), ([11], 2143), ([11], 2703), ([11], 3143), ([11], 4143), ([11], 5153), ([11], 6143), ([11], 7153), ([11], 8143), ([11, 11, 101], 13), ([11, 11, 101], 1013), ([11, 101], 153), ([11, 101], 203), ([11, 101], 313), ([11, 101], 503), ([11, 101], 603), ([11, 101], 2203), ([11, 101], 3203), ([11, 101], 4203), ([11, 101, 101], 3), ([11, 101, 101], 1003), ([11, 101, 101], 2003), ([11, 101, 1001], 203), ([11, 101, 1001], 1203), ([11, 101, 1101], 3), ([11, 1001], 143), ([11, 1001], 1143), ([11, 1001], 2143), ([11, 1001], 3153), ([11, 1001], 4143), ([21], 1003), ([21], 1203), ([21], 3003), ([21], 3203), ([21, 1001], 1003), ([21, 1001], 1203), ([21, 1001], 3003), ([21, 1001, 1001], 1003), ([21, 1001, 1001], 3003), ([21, 2001], 1003), ([21, 2001], 3003), ([101, 101, 1011], 3), ([101, 111], 203), ([101, 111], 1203), ([101, 111], 2203), ([101, 1011], 203), ([101, 1011], 1203), ([111], 503), ([111], 1503), ([111], 3503), ([111, 1001], 1503), ([1001, 1021], 1003), ([1001, 1021], 3003), ([1011], 143), ([1011], 1143), ([1011], 2143), ([1011], 4143), ([1021], 1003), ([1021], 1203), ([1021], 3003), ([1111], 1503), ([2021], 1003), ([2021], 3003)] : List (List ℕ × ℕ)) h3 (by rw [hcard]; decide +kernel)
  have h5 := state_lift (by omega) (by omega) hS hp hp3 hm5 hdig hpal hMpal 4 (by decide) _ ([([11], 6143), ([11], 26143), ([11], 52143), ([11], 72143), ([11, 101], 23203), ([11, 101], 43203), ([11, 101, 1001], 11203), ([11, 101, 1001], 31203), ([11, 101, 10001], 3203), ([11, 1001], 143), ([11, 10001], 6143), ([11, 10001], 22143), ([11, 10001], 42143), ([11, 10001, 10001], 2143), ([11, 20001], 2143), ([21, 10001], 21203), ([21, 10001], 41203), ([21, 10001, 10001], 1203), ([21, 20001], 1203), ([101, 10011], 3203), ([1011], 10143), ([1011], 30143), ([1011], 50143), ([1011, 10001], 10143), ([1111], 1503), ([1111], 21503), ([1111, 10001], 1503), ([10001, 10011], 2143), ([10001, 10021], 1203), ([10011], 6143), ([10011], 22143), ([10011], 42143), ([10021], 21203), ([10021], 41203), ([11011], 143), ([11011], 10143), ([11111], 1503), ([20011], 2143), ([20021], 1203)] : List (List ℕ × ℕ)) h4 (by rw [hcard]; decide +kernel)
  have h6 := state_lift (by omega) (by omega) hS hp hp3 hm5 hdig hpal hMpal 5 (by decide) _ ([([11, 101], 43203), ([11, 10001], 106143), ([101, 10011], 103203), ([101, 10011], 303203), ([101, 10011, 100001], 103203), ([101, 110011], 103203), ([1011], 50143), ([1011], 250143), ([1011], 510143), ([1011], 710143), ([1011, 100001], 50143), ([1011, 100001], 210143), ([1011, 100001], 410143), ([1011, 100001, 100001], 10143), ([1011, 200001], 10143), ([1111, 10001], 1503), ([10011], 106143), ([10011], 406143), ([10011, 100001], 6143), ([10011, 100001], 206143), ([11011], 143), ([11011], 200143), ([11011], 400143), ([11011, 100001], 100143), ([11111], 101503), ([11111], 301503), ([100001, 101011], 10143), ([101011], 50143), ([101011], 210143), ([101011], 410143), ([110011], 6143), ([110011], 206143), ([201011], 10143)] : List (List ℕ × ℕ)) h5 (by rw [hcard]; decide +kernel)
  have h7 := state_lift (by omega) (by omega) hS hp hp3 hm5 hdig hpal hMpal 6 (by decide) _ ([([11, 10001], 106143), ([11, 10001], 2106143), ([1011], 510143), ([11011], 1000143), ([11011], 3000143), ([11011], 5000143), ([11011], 7000143), ([11011, 1000001], 143), ([11011, 1000001], 2000143), ([11011, 1000001], 4000143), ([11011, 1000001, 1000001], 143), ([11011, 2000001], 143), ([110011], 2206143)] : List (List ℕ × ℕ)) h6 (by rw [hcard]; decide +kernel)
  have h8 := state_lift (by omega) (by omega) hS hp hp3 hm5 hdig hpal hMpal 7 (by decide) _ ([([1011], 10510143), ([1011], 30510143), ([11011], 11000143), ([11011], 31000143), ([11011], 51000143), ([11011], 71000143), ([11011, 10000001], 11000143), ([11011, 10000001], 31000143), ([11011, 10000001], 51000143), ([11011, 10000001, 10000001], 1000143), ([11011, 20000001], 1000143)] : List (List ℕ × ℕ)) h7 (by rw [hcard]; decide +kernel)
  have h9 := state_lift (by omega) (by omega) hS hp hp3 hm5 hdig hpal hMpal 8 (by decide) _ ([([1011], 110510143), ([1011], 310510143), ([1011, 100000001], 10510143), ([11011], 131000143), ([11011], 171000143), ([11011], 331000143), ([11011], 531000143), ([11011, 10000001], 11000143), ([11011, 100000001], 31000143), ([11011, 100000001], 131000143), ([11011, 100000001], 231000143), ([11011, 100000001], 331000143), ([11011, 100000001, 100000001], 31000143), ([100001011], 10510143)] : List (List ℕ × ℕ)) h8 (by rw [hcard]; decide +kernel)
  have h10 := state_lift (by omega) (by omega) hS hp hp3 hm5 hdig hpal hMpal 9 (by decide) _ ([([1011], 310510143), ([1011], 2310510143), ([11011], 1171000143)] : List (List ℕ × ℕ)) h9 (by rw [hcard]; decide +kernel)
  have h11 := state_lift (by omega) (by omega) hS hp hp3 hm5 hdig hpal hMpal 10 (by decide) _ ([([1011], 310510143), ([1011], 20310510143), ([1011], 40310510143), ([1011], 60310510143), ([1011, 10000000001], 310510143), ([1011, 10000000001], 10310510143), ([10000001011], 310510143)] : List (List ℕ × ℕ)) h10 (by rw [hcard]; decide +kernel)
  have h12 := state_lift (by omega) (by omega) hS hp hp3 hm5 hdig hpal hMpal 11 (by decide) _ ([([1011], 220310510143), ([1011], 420310510143), ([1011, 100000000001], 20310510143), ([100000001011], 20310510143)] : List (List ℕ × ℕ)) h11 (by rw [hcard]; decide +kernel)
  have h13 := state_lift (by omega) (by omega) hS hp hp3 hm5 hdig hpal hMpal 12 (by decide) _ ([([100000001011, 1000000000001], 2020310510143)] : List (List ℕ × ℕ)) h12 (by rw [hcard]; decide +kernel)
  have h14 := state_lift (by omega) (by omega) hS hp hp3 hm5 hdig hpal hMpal 13 (by decide) _ ([] : List (List ℕ × ℕ)) h13 (by rw [hcard]; decide +kernel)
  exact List.not_mem_nil h14

set_option maxHeartbeats 800000 in
private lemma no_card_4 {S : Finset ℕ} {p : ℕ} (hcard : S.card = 4)
    (hS : ∀ x ∈ S, Nat.Prime x ∧ x % 10 = 1) (hp : p.Prime) (hp3 : p % 10 = 3)
    (hm5 : (∏ x ∈ S, (x + 1) / 2) % 5 = 1)
    (hdig : ∀ i : ℕ, (∏ x ∈ S, x) / 10 ^ i % 10 ≤ 3)
    (hpal : ∀ d ∈ ((∏ x ∈ S, x) * p).divisors, Pal d)
    (hMpal : Pal ((∏ x ∈ S, (x + 1) / 2) * ((p + 1) / 2))) : False := by
  have hnec := (state_necessary (by omega) (by omega) hS hp hp3 hm5 hdig hpal hMpal 1 le_rfl).2
  have hact1 : (S.toList.map (fun x => x % 10)).filter (· ≠ 1) = [] := by
    rw [List.filter_eq_nil_iff]
    intro v hv
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
    simp [(hS x (Finset.mem_toList.mp hx)).2]
  dsimp only at hnec
  simp only [pow_one, hcard, hact1, hp3] at hnec
  exact Bool.noConfusion ((by decide +kernel : _ = false).symm.trans hnec)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
private lemma no_card_5 {S : Finset ℕ} {p : ℕ} (hcard : S.card = 5)
    (hS : ∀ x ∈ S, Nat.Prime x ∧ x % 10 = 1) (hp : p.Prime) (hp3 : p % 10 = 3)
    (hm5 : (∏ x ∈ S, (x + 1) / 2) % 5 = 1)
    (hdig : ∀ i : ℕ, (∏ x ∈ S, x) / 10 ^ i % 10 ≤ 3)
    (hpal : ∀ d ∈ ((∏ x ∈ S, x) * p).divisors, Pal d)
    (hMpal : Pal ((∏ x ∈ S, (x + 1) / 2) * ((p + 1) / 2))) : False := by
  let ordIns : ℕ → List ℕ → List ℕ := fun x l => l.rec [x] (fun y ys ih => if x ≤ y then x :: y :: ys else y :: ih)
  let insSort : List ℕ → List ℕ := fun l => l.foldr ordIns []
  have hact1 : (S.toList.map (fun x => x % 10 ^ 1)).filter (· ≠ 1) = [] := by
    rw [List.filter_eq_nil_iff]
    intro v hv
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
    simp [(hS x (Finset.mem_toList.mp hx)).2]
  have h1 : (insSort ((S.toList.map (fun x => x % 10 ^ 1)).filter (· ≠ 1)), p % 10 ^ 1) ∈ ([([], 3)] : List (List ℕ × ℕ)) := by
    rw [hact1, pow_one, hp3]; simp [insSort]
  have h2 := state_lift (by omega) (by omega) hS hp hp3 hm5 hdig hpal hMpal 1 (by decide) _ ([] : List (List ℕ × ℕ)) h1 (by rw [hcard]; decide +kernel)
  exact List.not_mem_nil h2

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
private lemma no_card_6 {S : Finset ℕ} {p : ℕ} (hcard : S.card = 6)
    (hS : ∀ x ∈ S, Nat.Prime x ∧ x % 10 = 1) (hp : p.Prime) (hp3 : p % 10 = 3)
    (hm5 : (∏ x ∈ S, (x + 1) / 2) % 5 = 1)
    (hdig : ∀ i : ℕ, (∏ x ∈ S, x) / 10 ^ i % 10 ≤ 3)
    (hpal : ∀ d ∈ ((∏ x ∈ S, x) * p).divisors, Pal d)
    (hMpal : Pal ((∏ x ∈ S, (x + 1) / 2) * ((p + 1) / 2))) : False := by
  let ordIns : ℕ → List ℕ → List ℕ := fun x l => l.rec [x] (fun y ys ih => if x ≤ y then x :: y :: ys else y :: ih)
  let insSort : List ℕ → List ℕ := fun l => l.foldr ordIns []
  have hact1 : (S.toList.map (fun x => x % 10 ^ 1)).filter (· ≠ 1) = [] := by
    rw [List.filter_eq_nil_iff]
    intro v hv
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
    simp [(hS x (Finset.mem_toList.mp hx)).2]
  have h1 : (insSort ((S.toList.map (fun x => x % 10 ^ 1)).filter (· ≠ 1)), p % 10 ^ 1) ∈ ([([], 3)] : List (List ℕ × ℕ)) := by
    rw [hact1, pow_one, hp3]; simp [insSort]
  have h2 := state_lift (by omega) (by omega) hS hp hp3 hm5 hdig hpal hMpal 1 (by decide) _ ([([], 23), ([], 43), ([], 63), ([], 83), ([11], 3), ([11], 13), ([11], 23), ([11], 43)] : List (List ℕ × ℕ)) h1 (by rw [hcard]; decide +kernel)
  have h3 := state_lift (by omega) (by omega) hS hp hp3 hm5 hdig hpal hMpal 2 (by decide) _ ([([], 763), ([], 963), ([11], 23), ([11], 223), ([11], 323), ([11, 101], 123), ([101], 143), ([101], 343), ([101], 363), ([101], 543), ([101], 563), ([101, 101], 143), ([101, 101], 343), ([111], 123), ([201], 143), ([201], 343)] : List (List ℕ × ℕ)) h2 (by rw [hcard]; decide +kernel)
  have h4 := state_lift (by omega) (by omega) hS hp hp3 hm5 hdig hpal hMpal 3 (by decide) _ ([([], 5963), ([], 7963), ([], 9963), ([11], 1223), ([11], 3223), ([11, 101], 1123), ([11, 101], 3123), ([11, 1001], 323), ([11, 1001, 1001], 323), ([11, 2001], 323), ([101], 1143), ([101], 1563), ([101], 3363), ([101], 3563), ([101], 5543), ([101, 101], 143), ([101, 101], 343), ([101, 1001], 1543), ([201], 143), ([201], 343), ([1001], 1963), ([1001], 3963), ([1001], 5963), ([1001, 1011], 323), ([1011], 323), ([1101], 1543), ([2011], 323)] : List (List ℕ × ℕ)) h3 (by rw [hcard]; decide +kernel)
  have h5 := state_lift (by omega) (by omega) hS hp hp3 hm5 hdig hpal hMpal 4 (by decide) _ ([([11], 13223), ([101, 10001, 10001], 21143), ([101, 20001], 21143)] : List (List ℕ × ℕ)) h4 (by rw [hcard]; decide +kernel)
  have h6 := state_lift (by omega) (by omega) hS hp hp3 hm5 hdig hpal hMpal 5 (by decide) _ ([] : List (List ℕ × ℕ)) h5 (by rw [hcard]; decide +kernel)
  exact List.not_mem_nil h6

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
private lemma no_card_7 {S : Finset ℕ} {p : ℕ} (hcard : S.card = 7)
    (hS : ∀ x ∈ S, Nat.Prime x ∧ x % 10 = 1) (hp : p.Prime) (hp3 : p % 10 = 3)
    (hm5 : (∏ x ∈ S, (x + 1) / 2) % 5 = 1)
    (hdig : ∀ i : ℕ, (∏ x ∈ S, x) / 10 ^ i % 10 ≤ 3)
    (hpal : ∀ d ∈ ((∏ x ∈ S, x) * p).divisors, Pal d)
    (hMpal : Pal ((∏ x ∈ S, (x + 1) / 2) * ((p + 1) / 2))) : False := by
  let ordIns : ℕ → List ℕ → List ℕ := fun x l => l.rec [x] (fun y ys ih => if x ≤ y then x :: y :: ys else y :: ih)
  let insSort : List ℕ → List ℕ := fun l => l.foldr ordIns []
  have hact1 : (S.toList.map (fun x => x % 10 ^ 1)).filter (· ≠ 1) = [] := by
    rw [List.filter_eq_nil_iff]
    intro v hv
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
    simp [(hS x (Finset.mem_toList.mp hx)).2]
  have h1 : (insSort ((S.toList.map (fun x => x % 10 ^ 1)).filter (· ≠ 1)), p % 10 ^ 1) ∈ ([([], 3)] : List (List ℕ × ℕ)) := by
    rw [hact1, pow_one, hp3]; simp [insSort]
  have h2 := state_lift (by omega) (by omega) hS hp hp3 hm5 hdig hpal hMpal 1 (by decide) _ ([([11, 11, 11], 3), ([11, 21], 3)] : List (List ℕ × ℕ)) h1 (by rw [hcard]; decide +kernel)
  have h3 := state_lift (by omega) (by omega) hS hp hp3 hm5 hdig hpal hMpal 2 (by decide) _ ([] : List (List ℕ × ℕ)) h2 (by rw [hcard]; decide +kernel)
  exact List.not_mem_nil h3

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
private lemma no_card_8 {S : Finset ℕ} {p : ℕ} (hcard : S.card = 8)
    (hS : ∀ x ∈ S, Nat.Prime x ∧ x % 10 = 1) (hp : p.Prime) (hp3 : p % 10 = 3)
    (hm5 : (∏ x ∈ S, (x + 1) / 2) % 5 = 1)
    (hdig : ∀ i : ℕ, (∏ x ∈ S, x) / 10 ^ i % 10 ≤ 3)
    (hpal : ∀ d ∈ ((∏ x ∈ S, x) * p).divisors, Pal d)
    (hMpal : Pal ((∏ x ∈ S, (x + 1) / 2) * ((p + 1) / 2))) : False := by
  let ordIns : ℕ → List ℕ → List ℕ := fun x l => l.rec [x] (fun y ys ih => if x ≤ y then x :: y :: ys else y :: ih)
  let insSort : List ℕ → List ℕ := fun l => l.foldr ordIns []
  have hact1 : (S.toList.map (fun x => x % 10 ^ 1)).filter (· ≠ 1) = [] := by
    rw [List.filter_eq_nil_iff]
    intro v hv
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
    simp [(hS x (Finset.mem_toList.mp hx)).2]
  have h1 : (insSort ((S.toList.map (fun x => x % 10 ^ 1)).filter (· ≠ 1)), p % 10 ^ 1) ∈ ([([], 3)] : List (List ℕ × ℕ)) := by
    rw [hact1, pow_one, hp3]; simp [insSort]
  have h2 := state_lift (by omega) (by omega) hS hp hp3 hm5 hdig hpal hMpal 1 (by decide) _ ([([], 73), ([], 93), ([21], 13), ([21], 33)] : List (List ℕ × ℕ)) h1 (by rw [hcard]; decide +kernel)
  have h3 := state_lift (by omega) (by omega) hS hp hp3 hm5 hdig hpal hMpal 2 (by decide) _ ([([], 473), ([], 873), ([101], 173), ([101], 373)] : List (List ℕ × ℕ)) h2 (by rw [hcard]; decide +kernel)
  have h4 := state_lift (by omega) (by omega) hS hp hp3 hm5 hdig hpal hMpal 3 (by decide) _ ([([], 1873), ([], 2473), ([], 3873), ([], 4473), ([], 5873), ([], 6473), ([], 7873), ([], 8473), ([101], 373), ([101], 1173), ([1001], 873), ([1001], 1473), ([1001], 2873), ([1001], 3473), ([1001], 5473)] : List (List ℕ × ℕ)) h3 (by rw [hcard]; decide +kernel)
  have h5 := state_lift (by omega) (by omega) hS hp hp3 hm5 hdig hpal hMpal 4 (by decide) _ ([([], 5873), ([], 57873), ([], 77873), ([], 97873), ([101], 20373), ([101], 40373), ([101], 51173), ([101], 60373), ([101], 71173), ([101, 10001], 1173), ([101, 10001], 10373), ([101, 10001], 21173), ([101, 10001], 30373), ([101, 10001], 41173), ([1001], 5473), ([1001], 12873), ([10001], 47873), ([10001], 67873), ([10101], 10373), ([10101], 30373)] : List (List ℕ × ℕ)) h4 (by rw [hcard]; decide +kernel)
  have h6 := state_lift (by omega) (by omega) hS hp hp3 hm5 hdig hpal hMpal 5 (by decide) _ ([([], 697873), ([], 897873), ([101], 51173), ([101], 251173), ([101], 460373), ([101], 660373), ([101], 860373), ([1001], 5473), ([1001], 205473), ([10001], 47873), ([10001], 247873), ([100001], 397873), ([100001], 597873)] : List (List ℕ × ℕ)) h5 (by rw [hcard]; decide +kernel)
  have h7 := state_lift (by omega) (by omega) hS hp hp3 hm5 hdig hpal hMpal 6 (by decide) _ ([([101], 251173), ([101], 2251173), ([1001, 1000001], 5473), ([100001], 597873), ([100001], 2597873)] : List (List ℕ × ℕ)) h6 (by rw [hcard]; decide +kernel)
  have h8 := state_lift (by omega) (by omega) hS hp hp3 hm5 hdig hpal hMpal 7 (by decide) _ ([] : List (List ℕ × ℕ)) h7 (by rw [hcard]; decide +kernel)
  exact List.not_mem_nil h8

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
private lemma no_card_9 {S : Finset ℕ} {p : ℕ} (hcard : S.card = 9)
    (hS : ∀ x ∈ S, Nat.Prime x ∧ x % 10 = 1) (hp : p.Prime) (hp3 : p % 10 = 3)
    (hm5 : (∏ x ∈ S, (x + 1) / 2) % 5 = 1)
    (hdig : ∀ i : ℕ, (∏ x ∈ S, x) / 10 ^ i % 10 ≤ 3)
    (hpal : ∀ d ∈ ((∏ x ∈ S, x) * p).divisors, Pal d)
    (hMpal : Pal ((∏ x ∈ S, (x + 1) / 2) * ((p + 1) / 2))) : False := by
  let ordIns : ℕ → List ℕ → List ℕ := fun x l => l.rec [x] (fun y ys ih => if x ≤ y then x :: y :: ys else y :: ih)
  let insSort : List ℕ → List ℕ := fun l => l.foldr ordIns []
  have hact1 : (S.toList.map (fun x => x % 10 ^ 1)).filter (· ≠ 1) = [] := by
    rw [List.filter_eq_nil_iff]
    intro v hv
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
    simp [(hS x (Finset.mem_toList.mp hx)).2]
  have h1 : (insSort ((S.toList.map (fun x => x % 10 ^ 1)).filter (· ≠ 1)), p % 10 ^ 1) ∈ ([([], 3)] : List (List ℕ × ℕ)) := by
    rw [hact1, pow_one, hp3]; simp [insSort]
  have h2 := state_lift (by omega) (by omega) hS hp hp3 hm5 hdig hpal hMpal 1 (by decide) _ ([] : List (List ℕ × ℕ)) h1 (by rw [hcard]; decide +kernel)
  exact List.not_mem_nil h2

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
private lemma no_card_10 {S : Finset ℕ} {p : ℕ} (hcard : S.card = 10)
    (hS : ∀ x ∈ S, Nat.Prime x ∧ x % 10 = 1) (hp : p.Prime) (hp3 : p % 10 = 3)
    (hm5 : (∏ x ∈ S, (x + 1) / 2) % 5 = 1)
    (hdig : ∀ i : ℕ, (∏ x ∈ S, x) / 10 ^ i % 10 ≤ 3)
    (hpal : ∀ d ∈ ((∏ x ∈ S, x) * p).divisors, Pal d)
    (hMpal : Pal ((∏ x ∈ S, (x + 1) / 2) * ((p + 1) / 2))) : False := by
  let ordIns : ℕ → List ℕ → List ℕ := fun x l => l.rec [x] (fun y ys ih => if x ≤ y then x :: y :: ys else y :: ih)
  let insSort : List ℕ → List ℕ := fun l => l.foldr ordIns []
  have hact1 : (S.toList.map (fun x => x % 10 ^ 1)).filter (· ≠ 1) = [] := by
    rw [List.filter_eq_nil_iff]
    intro v hv
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
    simp [(hS x (Finset.mem_toList.mp hx)).2]
  have h1 : (insSort ((S.toList.map (fun x => x % 10 ^ 1)).filter (· ≠ 1)), p % 10 ^ 1) ∈ ([([], 3)] : List (List ℕ × ℕ)) := by
    rw [hact1, pow_one, hp3]; simp [insSort]
  have h2 := state_lift (by omega) (by omega) hS hp hp3 hm5 hdig hpal hMpal 1 (by decide) _ ([([], 3), ([11], 3), ([11], 33), ([11], 53), ([11, 11], 13), ([11, 11], 33), ([11, 11, 11], 3), ([11, 21], 3)] : List (List ℕ × ℕ)) h1 (by rw [hcard]; decide +kernel)
  have h3 := state_lift (by omega) (by omega) hS hp hp3 hm5 hdig hpal hMpal 2 (by decide) _ ([([11], 3), ([11, 101], 3), ([101, 101], 3), ([101, 101, 101], 3), ([101, 201], 3), ([111], 3)] : List (List ℕ × ℕ)) h2 (by rw [hcard]; decide +kernel)
  have h4 := state_lift (by omega) (by omega) hS hp hp3 hm5 hdig hpal hMpal 3 (by decide) _ ([([101, 101, 101], 3), ([101, 101, 101, 1001], 3), ([101, 101, 101, 1001, 1001], 3), ([101, 101, 101, 1001, 1001, 1001], 3), ([101, 101, 101, 1001, 2001], 3), ([101, 101, 101, 2001], 3), ([101, 101, 101, 3001], 3), ([101, 101, 1001, 1001, 1101], 3), ([101, 101, 1001, 1101], 3), ([101, 101, 1001, 2101], 3), ([101, 101, 1101], 3), ([101, 101, 1101, 2001], 3), ([101, 101, 2101], 3), ([101, 101, 3101], 3), ([101, 201], 3), ([101, 201, 1001], 3), ([101, 201, 1001, 1001], 3), ([101, 201, 1001, 1001, 1001], 3), ([101, 201, 1001, 2001], 3), ([101, 201, 2001], 3), ([101, 201, 3001], 3), ([101, 1001, 1001, 1201], 3), ([101, 1001, 1101, 1101], 3), ([101, 1001, 1201], 3), ([101, 1001, 2201], 3), ([101, 1101, 1101], 3), ([101, 1101, 2101], 3), ([101, 1201], 3), ([101, 1201, 2001], 3), ([101, 2201], 3), ([101, 3201], 3)] : List (List ℕ × ℕ)) h3 (by rw [hcard]; decide +kernel)
  have h5 := state_lift (by omega) (by omega) hS hp hp3 hm5 hdig hpal hMpal 4 (by decide) _ ([([101, 101, 101, 1001, 1001, 1001], 3), ([101, 101, 101, 1001, 2001], 3), ([101, 101, 101, 3001], 3), ([101, 101, 1001, 1001, 1101], 3), ([101, 101, 1001, 2101], 3), ([101, 101, 1101, 2001], 3), ([101, 101, 3101], 3), ([101, 1001, 1101, 1101], 3), ([101, 1101, 2101], 3)] : List (List ℕ × ℕ)) h4 (by rw [hcard]; decide +kernel)
  have h6 := state_lift (by omega) (by omega) hS hp hp3 hm5 hdig hpal hMpal 5 (by decide) _ ([] : List (List ℕ × ℕ)) h5 (by rw [hcard]; decide +kernel)
  exact List.not_mem_nil h6

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
private lemma no_card_11 {S : Finset ℕ} {p : ℕ} (hcard : S.card = 11)
    (hS : ∀ x ∈ S, Nat.Prime x ∧ x % 10 = 1) (hp : p.Prime) (hp3 : p % 10 = 3)
    (hm5 : (∏ x ∈ S, (x + 1) / 2) % 5 = 1)
    (hdig : ∀ i : ℕ, (∏ x ∈ S, x) / 10 ^ i % 10 ≤ 3)
    (hpal : ∀ d ∈ ((∏ x ∈ S, x) * p).divisors, Pal d)
    (hMpal : Pal ((∏ x ∈ S, (x + 1) / 2) * ((p + 1) / 2))) : False := by
  let ordIns : ℕ → List ℕ → List ℕ := fun x l => l.rec [x] (fun y ys ih => if x ≤ y then x :: y :: ys else y :: ih)
  let insSort : List ℕ → List ℕ := fun l => l.foldr ordIns []
  have hact1 : (S.toList.map (fun x => x % 10 ^ 1)).filter (· ≠ 1) = [] := by
    rw [List.filter_eq_nil_iff]
    intro v hv
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
    simp [(hS x (Finset.mem_toList.mp hx)).2]
  have h1 : (insSort ((S.toList.map (fun x => x % 10 ^ 1)).filter (· ≠ 1)), p % 10 ^ 1) ∈ ([([], 3)] : List (List ℕ × ℕ)) := by
    rw [hact1, pow_one, hp3]; simp [insSort]
  have h2 := state_lift (by omega) (by omega) hS hp hp3 hm5 hdig hpal hMpal 1 (by decide) _ ([([], 13)] : List (List ℕ × ℕ)) h1 (by rw [hcard]; decide +kernel)
  have h3 := state_lift (by omega) (by omega) hS hp hp3 hm5 hdig hpal hMpal 2 (by decide) _ ([] : List (List ℕ × ℕ)) h2 (by rw [hcard]; decide +kernel)
  exact List.not_mem_nil h3

set_option maxHeartbeats 800000 in
private lemma no_card_12 {S : Finset ℕ} {p : ℕ} (hcard : S.card = 12)
    (hS : ∀ x ∈ S, Nat.Prime x ∧ x % 10 = 1) (hp : p.Prime) (hp3 : p % 10 = 3)
    (hm5 : (∏ x ∈ S, (x + 1) / 2) % 5 = 1)
    (hdig : ∀ i : ℕ, (∏ x ∈ S, x) / 10 ^ i % 10 ≤ 3)
    (hpal : ∀ d ∈ ((∏ x ∈ S, x) * p).divisors, Pal d)
    (hMpal : Pal ((∏ x ∈ S, (x + 1) / 2) * ((p + 1) / 2))) : False := by
  have hnec := (state_necessary (by omega) (by omega) hS hp hp3 hm5 hdig hpal hMpal 1 le_rfl).2
  have hact1 : (S.toList.map (fun x => x % 10)).filter (· ≠ 1) = [] := by
    rw [List.filter_eq_nil_iff]
    intro v hv
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
    simp [(hS x (Finset.mem_toList.mp hx)).2]
  dsimp only at hnec
  simp only [pow_one, hcard, hact1, hp3] at hnec
  exact Bool.noConfusion ((by decide +kernel : _ = false).symm.trans hnec)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private lemma no_card_13 {S : Finset ℕ} {p : ℕ} (hcard : S.card = 13)
    (hS : ∀ x ∈ S, Nat.Prime x ∧ x % 10 = 1) (hp : p.Prime) (hp3 : p % 10 = 3)
    (hm5 : (∏ x ∈ S, (x + 1) / 2) % 5 = 1)
    (hdig : ∀ i : ℕ, (∏ x ∈ S, x) / 10 ^ i % 10 ≤ 3)
    (hpal : ∀ d ∈ ((∏ x ∈ S, x) * p).divisors, Pal d)
    (hMpal : Pal ((∏ x ∈ S, (x + 1) / 2) * ((p + 1) / 2))) : False := by
  let ordIns : ℕ → List ℕ → List ℕ := fun x l => l.rec [x] (fun y ys ih => if x ≤ y then x :: y :: ys else y :: ih)
  let insSort : List ℕ → List ℕ := fun l => l.foldr ordIns []
  have hact1 : (S.toList.map (fun x => x % 10 ^ 1)).filter (· ≠ 1) = [] := by
    rw [List.filter_eq_nil_iff]
    intro v hv
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
    simp [(hS x (Finset.mem_toList.mp hx)).2]
  have h1 : (insSort ((S.toList.map (fun x => x % 10 ^ 1)).filter (· ≠ 1)), p % 10 ^ 1) ∈ ([([], 3)] : List (List ℕ × ℕ)) := by
    rw [hact1, pow_one, hp3]; simp [insSort]
  have h2 := state_lift (by omega) (by omega) hS hp hp3 hm5 hdig hpal hMpal 1 (by decide) _ ([([], 3), ([], 63), ([], 83), ([11], 3), ([11], 23), ([11], 33), ([11], 43), ([11], 53), ([11], 63), ([11, 11], 3), ([11, 11], 13), ([11, 11], 23), ([11, 11], 33), ([11, 11, 11], 3), ([11, 21], 3), ([21], 3), ([21], 23), ([31], 3)] : List (List ℕ × ℕ)) h1 (by rw [hcard]; decide +kernel)
  have h3 := state_lift (by omega) (by omega) hS hp hp3 hm5 hdig hpal hMpal 2 (by decide) _ ([([11], 343), ([11], 353), ([11], 543), ([11, 11], 113), ([11, 11], 123), ([11, 11], 313), ([11, 11, 101], 113), ([11, 101], 43), ([11, 101], 53), ([11, 101], 143), ([11, 101], 153), ([11, 101], 243), ([21], 3), ([21], 203), ([21], 403), ([21, 101], 3), ([21, 101], 23), ([21, 101], 203), ([21, 101], 223), ([21, 101], 403), ([21, 101, 101, 101], 3), ([21, 101, 201], 3), ([31], 103), ([31], 303), ([101, 101, 121], 3), ([101, 221], 3), ([111], 143), ([121], 3), ([121], 23), ([121], 203), ([121], 223), ([121], 403)] : List (List ℕ × ℕ)) h2 (by rw [hcard]; decide +kernel)
  have h4 := state_lift (by omega) (by omega) hS hp hp3 hm5 hdig hpal hMpal 3 (by decide) _ ([([11], 343), ([11], 1343), ([11], 2343), ([11], 3343), ([11], 4343), ([11], 5343), ([11], 6343), ([11, 11], 113), ([11, 11], 2113), ([11, 11], 4113), ([11, 11, 1001], 113), ([11, 11, 1001], 2113), ([11, 11, 1001, 1001], 113), ([11, 11, 2001], 113), ([11, 1001], 343), ([11, 1001], 1343), ([11, 1001], 2343), ([11, 1001], 3343), ([11, 1001, 1001], 343), ([11, 1001, 1011], 113), ([11, 1011], 113), ([11, 1011], 2113), ([11, 2001], 343), ([11, 2011], 113), ([21], 3), ([21], 203), ([21], 403), ([21], 2003), ([21], 2203), ([21], 4003), ([21], 4203), ([21, 101], 23), ([21, 1001], 3), ([21, 1001], 203), ([21, 1001], 2003), ([21, 1001], 2203), ([21, 1001], 4003), ([21, 1001, 1001], 3), ([21, 1001, 1001], 2003), ([21, 1001, 1001, 1001], 3), ([21, 1001, 2001], 3), ([21, 2001], 3), ([21, 2001], 2003), ([21, 3001], 3), ([31], 1103), ([101, 221], 1003), ([101, 221], 3003), ([121], 3), ([121], 223), ([121], 2003), ([121], 2223), ([121, 1001], 223), ([1001, 1001, 1021], 3), ([1001, 1011], 343), ([1001, 1021], 3), ([1001, 1021], 2003), ([1001, 2021], 3), ([1011], 343), ([1011], 1343), ([1011], 2343), ([1011], 3343), ([1021], 3), ([1021], 203), ([1021], 2003), ([1021], 2203), ([1021], 4003), ([1021, 2001], 3), ([1121], 223), ([2011], 343), ([2021], 3), ([2021], 2003), ([3021], 3)] : List (List ℕ × ℕ)) h3 (by rw [hcard]; decide +kernel)
  have h5 := state_lift (by omega) (by omega) hS hp hp3 hm5 hdig hpal hMpal 4 (by decide) _ ([([11], 15343), ([11], 25343), ([11], 35343), ([11], 45343), ([11], 51343), ([11], 71343), ([11, 11, 1001], 113), ([11, 11, 1001], 10113), ([11, 1011], 2113), ([11, 10001], 5343), ([11, 10001], 15343), ([11, 10001], 21343), ([11, 10001], 31343), ([11, 10001], 41343), ([11, 10001], 51343), ([11, 10001, 10001], 1343), ([11, 10001, 10001], 11343), ([11, 20001], 1343), ([11, 20001], 11343), ([21], 30403), ([21, 10001], 10403), ([21, 10001], 30403), ([21, 10001, 10001], 10403), ([21, 10001, 10001], 30403), ([21, 20001], 10403), ([21, 20001], 30403), ([1001, 2021], 3), ([1001, 2021], 20003), ([1011], 3343), ([3021], 3), ([3021], 20003), ([3021], 40003), ([3021, 10001], 3), ([3021, 10001], 20003), ([3021, 10001], 40003), ([3021, 10001, 10001], 3), ([3021, 10001, 10001], 20003), ([3021, 10001, 10001, 10001], 3), ([3021, 10001, 20001], 3), ([3021, 20001], 3), ([3021, 20001], 20003), ([3021, 30001], 3), ([10001, 10001, 13021], 3), ([10001, 10011], 1343), ([10001, 10011], 11343), ([10001, 10021], 10403), ([10001, 10021], 30403), ([10001, 13021], 3), ([10001, 13021], 20003), ([10001, 23021], 3), ([10011], 5343), ([10011], 15343), ([10011], 21343), ([10011], 31343), ([10011], 41343), ([10011], 51343), ([10021], 10403), ([10021], 30403), ([13021], 3), ([13021], 20003), ([13021], 40003), ([13021, 20001], 3), ([20011], 1343), ([20011], 11343), ([20021], 10403), ([20021], 30403), ([23021], 3), ([23021], 20003), ([33021], 3)] : List (List ℕ × ℕ)) h4 (by rw [hcard]; decide +kernel)
  have h6 := state_lift (by omega) (by omega) hS hp hp3 hm5 hdig hpal hMpal 5 (by decide) _ ([([1001, 2021], 3), ([1001, 2021], 200003), ([1001, 2021], 400003), ([1001, 2021, 100001], 3), ([1001, 2021, 100001], 200003), ([1001, 2021, 100001], 400003), ([1001, 2021, 100001, 100001], 3), ([1001, 2021, 100001, 100001], 200003), ([1001, 2021, 100001, 100001, 100001], 3), ([1001, 2021, 100001, 200001], 3), ([1001, 2021, 200001], 3), ([1001, 2021, 200001], 200003), ([1001, 2021, 300001], 3), ([1001, 100001, 100001, 102021], 3), ([1001, 100001, 102021], 3), ([1001, 100001, 102021], 200003), ([1001, 100001, 202021], 3), ([1001, 102021], 3), ([1001, 102021], 200003), ([1001, 102021], 400003), ([1001, 102021, 200001], 3), ([1001, 202021], 3), ([1001, 202021], 200003), ([1001, 302021], 3), ([2021, 100001, 100001, 101001], 3), ([2021, 100001, 101001], 3), ([2021, 100001, 101001], 200003), ([2021, 100001, 201001], 3), ([2021, 101001], 3), ([2021, 101001], 200003), ([2021, 101001], 400003), ([2021, 101001, 200001], 3), ([2021, 201001], 3), ([2021, 201001], 200003), ([2021, 301001], 3), ([10001, 23021], 3), ([10001, 23021], 200003), ([10001, 23021, 100001], 3), ([10001, 123021], 3), ([10011], 51343), ([23021], 420003), ([23021, 100001], 20003), ([23021, 100001], 220003), ([23021, 110001], 3), ([33021], 3), ([33021, 100001], 3), ([33021, 100001], 200003), ([33021, 100001], 400003), ([33021, 100001, 100001], 3), ([33021, 100001, 100001], 200003), ([33021, 100001, 100001, 100001], 3), ([33021, 100001, 200001], 3), ([33021, 200001], 3), ([33021, 200001], 200003), ([33021, 300001], 3), ([100001, 100001, 133021], 3), ([100001, 101001, 102021], 3), ([100001, 133021], 3), ([100001, 133021], 200003), ([100001, 233021], 3), ([101001, 102021], 3), ([101001, 102021], 200003), ([101001, 202021], 3), ([102021, 201001], 3), ([123021], 20003), ([123021], 220003), ([133021], 3), ([133021], 200003), ([133021], 400003), ([133021, 200001], 3), ([233021], 3), ([233021], 200003), ([333021], 3)] : List (List ℕ × ℕ)) h5 (by rw [hcard]; decide +kernel)
  have h7 := state_lift (by omega) (by omega) hS hp hp3 hm5 hdig hpal hMpal 6 (by decide) _ ([([1001, 302021], 1000003), ([1001, 302021], 3000003), ([10001, 23021, 100001], 3000003), ([10001, 123021, 1000001], 1000003), ([10001, 123021, 1000001], 3000003), ([10001, 123021, 1000001, 1000001], 1000003), ([10001, 123021, 1000001, 1000001], 3000003), ([10001, 1000001, 1123021], 1000003), ([10001, 1000001, 1123021], 3000003), ([23021, 110001], 3000003), ([123021, 1000001, 1010001], 1000003), ([123021, 1000001, 1010001], 3000003)] : List (List ℕ × ℕ)) h6 (by rw [hcard]; decide +kernel)
  have h8 := state_lift (by omega) (by omega) hS hp hp3 hm5 hdig hpal hMpal 7 (by decide) _ ([] : List (List ℕ × ℕ)) h7 (by rw [hcard]; decide +kernel)
  exact List.not_mem_nil h8

set_option maxHeartbeats 800000 in
private lemma no_card_14 {S : Finset ℕ} {p : ℕ} (hcard : S.card = 14)
    (hS : ∀ x ∈ S, Nat.Prime x ∧ x % 10 = 1) (hp : p.Prime) (hp3 : p % 10 = 3)
    (hm5 : (∏ x ∈ S, (x + 1) / 2) % 5 = 1)
    (hdig : ∀ i : ℕ, (∏ x ∈ S, x) / 10 ^ i % 10 ≤ 3)
    (hpal : ∀ d ∈ ((∏ x ∈ S, x) * p).divisors, Pal d)
    (hMpal : Pal ((∏ x ∈ S, (x + 1) / 2) * ((p + 1) / 2))) : False := by
  have hnec := (state_necessary (by omega) (by omega) hS hp hp3 hm5 hdig hpal hMpal 1 le_rfl).2
  have hact1 : (S.toList.map (fun x => x % 10)).filter (· ≠ 1) = [] := by
    rw [List.filter_eq_nil_iff]
    intro v hv
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
    simp [(hS x (Finset.mem_toList.mp hx)).2]
  dsimp only at hnec
  simp only [pow_one, hcard, hact1, hp3] at hnec
  exact Bool.noConfusion ((by decide +kernel : _ = false).symm.trans hnec)

set_option maxHeartbeats 800000 in
private lemma no_card_15 {S : Finset ℕ} {p : ℕ} (hcard : S.card = 15)
    (hS : ∀ x ∈ S, Nat.Prime x ∧ x % 10 = 1) (hp : p.Prime) (hp3 : p % 10 = 3)
    (hm5 : (∏ x ∈ S, (x + 1) / 2) % 5 = 1)
    (hdig : ∀ i : ℕ, (∏ x ∈ S, x) / 10 ^ i % 10 ≤ 3)
    (hpal : ∀ d ∈ ((∏ x ∈ S, x) * p).divisors, Pal d)
    (hMpal : Pal ((∏ x ∈ S, (x + 1) / 2) * ((p + 1) / 2))) : False := by
  have hnec := (state_necessary (by omega) (by omega) hS hp hp3 hm5 hdig hpal hMpal 1 le_rfl).2
  have hact1 : (S.toList.map (fun x => x % 10)).filter (· ≠ 1) = [] := by
    rw [List.filter_eq_nil_iff]
    intro v hv
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
    simp [(hS x (Finset.mem_toList.mp hx)).2]
  dsimp only at hnec
  simp only [pow_one, hcard, hact1, hp3] at hnec
  exact Bool.noConfusion ((by decide +kernel : _ = false).symm.trans hnec)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private lemma no_card_16 {S : Finset ℕ} {p : ℕ} (hcard : S.card = 16)
    (hS : ∀ x ∈ S, Nat.Prime x ∧ x % 10 = 1) (hp : p.Prime) (hp3 : p % 10 = 3)
    (hm5 : (∏ x ∈ S, (x + 1) / 2) % 5 = 1)
    (hdig : ∀ i : ℕ, (∏ x ∈ S, x) / 10 ^ i % 10 ≤ 3)
    (hpal : ∀ d ∈ ((∏ x ∈ S, x) * p).divisors, Pal d)
    (hMpal : Pal ((∏ x ∈ S, (x + 1) / 2) * ((p + 1) / 2))) : False := by
  let ordIns : ℕ → List ℕ → List ℕ := fun x l => l.rec [x] (fun y ys ih => if x ≤ y then x :: y :: ys else y :: ih)
  let insSort : List ℕ → List ℕ := fun l => l.foldr ordIns []
  have hact1 : (S.toList.map (fun x => x % 10 ^ 1)).filter (· ≠ 1) = [] := by
    rw [List.filter_eq_nil_iff]
    intro v hv
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
    simp [(hS x (Finset.mem_toList.mp hx)).2]
  have h1 : (insSort ((S.toList.map (fun x => x % 10 ^ 1)).filter (· ≠ 1)), p % 10 ^ 1) ∈ ([([], 3)] : List (List ℕ × ℕ)) := by
    rw [hact1, pow_one, hp3]; simp [insSort]
  have h2 := state_lift (by omega) (by omega) hS hp hp3 hm5 hdig hpal hMpal 1 (by decide) _ ([([], 43), ([], 63), ([], 83), ([11], 3), ([11], 13), ([11], 23), ([11], 43), ([11], 63), ([11, 11], 3), ([11, 11], 23), ([21], 3), ([21], 23)] : List (List ℕ × ℕ)) h1 (by rw [hcard]; decide +kernel)
  have h3 := state_lift (by omega) (by omega) hS hp hp3 hm5 hdig hpal hMpal 2 (by decide) _ ([([], 183), ([11], 223), ([11], 423), ([11], 623), ([11, 11], 103), ([11, 11], 303), ([11, 11, 101], 103), ([11, 101], 23), ([11, 101], 123), ([11, 101], 223), ([11, 101], 323), ([11, 101], 423), ([11, 101, 101], 23), ([11, 101, 101], 123), ([11, 111], 103), ([11, 201], 123), ([21], 103), ([21], 303), ([101], 163), ([101], 183), ([101], 363), ([101], 383), ([101], 563), ([101], 583), ([101, 111], 23), ([101, 111], 123), ([111], 23), ([111], 223), ([111], 323), ([111], 423), ([211], 123)] : List (List ℕ × ℕ)) h2 (by rw [hcard]; decide +kernel)
  have h4 := state_lift (by omega) (by omega) hS hp hp3 hm5 hdig hpal hMpal 3 (by decide) _ ([([11], 423), ([11], 1423), ([11], 2423), ([11], 3423), ([11], 4423), ([11], 5423), ([11, 11], 103), ([11, 11], 1103), ([11, 11], 2103), ([11, 11], 3103), ([11, 11], 4103), ([11, 11, 1001], 103), ([11, 11, 1001], 1103), ([11, 11, 1001], 2103), ([11, 11, 1001], 3103), ([11, 11, 1001], 4103), ([11, 11, 1001, 1001], 103), ([11, 11, 1001, 1001], 1103), ([11, 11, 2001], 103), ([11, 11, 2001], 1103), ([11, 101], 223), ([11, 1001], 423), ([11, 1001], 1423), ([11, 1001], 2423), ([11, 1001, 1011], 103), ([11, 1001, 1011], 1103), ([11, 1011], 103), ([11, 1011], 1103), ([11, 1011], 2103), ([11, 1011], 3103), ([11, 1011], 4103), ([11, 2011], 103), ([11, 2011], 1103), ([21], 103), ([101], 163), ([101], 183), ([101], 363), ([101], 2163), ([101, 1001], 163), ([111], 223), ([111], 1223), ([211], 3123), ([211, 1001], 1123), ([1011], 423), ([1011], 1423), ([1011], 2423), ([1011, 1011], 103), ([1011, 1011], 1103), ([1211], 1123)] : List (List ℕ × ℕ)) h3 (by rw [hcard]; decide +kernel)
  have h5 := state_lift (by omega) (by omega) hS hp hp3 hm5 hdig hpal hMpal 4 (by decide) _ ([([11], 34423), ([11], 54423), ([11, 1001], 2423), ([11, 1001], 12423), ([11, 1011], 2103), ([11, 1011], 12103), ([11, 2011], 10103), ([11, 10001], 4423), ([11, 10001], 14423), ([11, 10001], 24423), ([1011], 2423), ([1011], 12423), ([1011], 22423), ([1011], 32423), ([1011], 42423), ([1011], 52423), ([1011, 1011], 10103), ([1011, 10001], 2423), ([1011, 10001], 12423), ([1011, 10001], 22423), ([10011], 4423), ([10011], 14423), ([10011], 24423), ([11011], 2423), ([11011], 12423), ([11011], 22423)] : List (List ℕ × ℕ)) h4 (by rw [hcard]; decide +kernel)
  have h6 := state_lift (by omega) (by omega) hS hp hp3 hm5 hdig hpal hMpal 5 (by decide) _ ([([11, 2011], 210103), ([11, 2011, 100001], 10103), ([11, 2011, 100001], 210103), ([11, 102011], 10103), ([11, 102011], 210103), ([1011], 312423), ([1011], 412423), ([1011, 1011], 210103), ([1011, 1011, 100001], 10103), ([1011, 1011, 100001], 210103), ([1011, 100001], 12423), ([1011, 100001], 112423), ([1011, 101011], 10103), ([1011, 101011], 210103), ([2011, 100011], 10103), ([2011, 100011], 210103), ([11011], 2423), ([11011], 102423), ([11011], 202423), ([101011], 12423), ([101011], 112423)] : List (List ℕ × ℕ)) h5 (by rw [hcard]; decide +kernel)
  have h7 := state_lift (by omega) (by omega) hS hp hp3 hm5 hdig hpal hMpal 6 (by decide) _ ([([11011], 2423), ([11011], 1002423), ([11011], 2002423), ([11011], 3002423), ([11011, 1000001], 2423)] : List (List ℕ × ℕ)) h6 (by rw [hcard]; decide +kernel)
  have h8 := state_lift (by omega) (by omega) hS hp hp3 hm5 hdig hpal hMpal 7 (by decide) _ ([([11011], 3002423), ([11011], 13002423), ([11011], 23002423), ([11011], 33002423), ([11011], 43002423), ([11011, 10000001], 3002423)] : List (List ℕ × ℕ)) h7 (by rw [hcard]; decide +kernel)
  have h9 := state_lift (by omega) (by omega) hS hp hp3 hm5 hdig hpal hMpal 8 (by decide) _ ([([11011], 33002423)] : List (List ℕ × ℕ)) h8 (by rw [hcard]; decide +kernel)
  have h10 := state_lift (by omega) (by omega) hS hp hp3 hm5 hdig hpal hMpal 9 (by decide) _ ([] : List (List ℕ × ℕ)) h9 (by rw [hcard]; decide +kernel)
  exact List.not_mem_nil h10

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
private lemma no_card_17 {S : Finset ℕ} {p : ℕ} (hcard : S.card = 17)
    (hS : ∀ x ∈ S, Nat.Prime x ∧ x % 10 = 1) (hp : p.Prime) (hp3 : p % 10 = 3)
    (hm5 : (∏ x ∈ S, (x + 1) / 2) % 5 = 1)
    (hdig : ∀ i : ℕ, (∏ x ∈ S, x) / 10 ^ i % 10 ≤ 3)
    (hpal : ∀ d ∈ ((∏ x ∈ S, x) * p).divisors, Pal d)
    (hMpal : Pal ((∏ x ∈ S, (x + 1) / 2) * ((p + 1) / 2))) : False := by
  let ordIns : ℕ → List ℕ → List ℕ := fun x l => l.rec [x] (fun y ys ih => if x ≤ y then x :: y :: ys else y :: ih)
  let insSort : List ℕ → List ℕ := fun l => l.foldr ordIns []
  have hact1 : (S.toList.map (fun x => x % 10 ^ 1)).filter (· ≠ 1) = [] := by
    rw [List.filter_eq_nil_iff]
    intro v hv
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
    simp [(hS x (Finset.mem_toList.mp hx)).2]
  have h1 : (insSort ((S.toList.map (fun x => x % 10 ^ 1)).filter (· ≠ 1)), p % 10 ^ 1) ∈ ([([], 3)] : List (List ℕ × ℕ)) := by
    rw [hact1, pow_one, hp3]; simp [insSort]
  have h2 := state_lift (by omega) (by omega) hS hp hp3 hm5 hdig hpal hMpal 1 (by decide) _ ([] : List (List ℕ × ℕ)) h1 (by rw [hcard]; decide +kernel)
  exact List.not_mem_nil h2

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
private lemma no_card_18 {S : Finset ℕ} {p : ℕ} (hcard : S.card = 18)
    (hS : ∀ x ∈ S, Nat.Prime x ∧ x % 10 = 1) (hp : p.Prime) (hp3 : p % 10 = 3)
    (hm5 : (∏ x ∈ S, (x + 1) / 2) % 5 = 1)
    (hdig : ∀ i : ℕ, (∏ x ∈ S, x) / 10 ^ i % 10 ≤ 3)
    (hpal : ∀ d ∈ ((∏ x ∈ S, x) * p).divisors, Pal d)
    (hMpal : Pal ((∏ x ∈ S, (x + 1) / 2) * ((p + 1) / 2))) : False := by
  let ordIns : ℕ → List ℕ → List ℕ := fun x l => l.rec [x] (fun y ys ih => if x ≤ y then x :: y :: ys else y :: ih)
  let insSort : List ℕ → List ℕ := fun l => l.foldr ordIns []
  have hact1 : (S.toList.map (fun x => x % 10 ^ 1)).filter (· ≠ 1) = [] := by
    rw [List.filter_eq_nil_iff]
    intro v hv
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
    simp [(hS x (Finset.mem_toList.mp hx)).2]
  have h1 : (insSort ((S.toList.map (fun x => x % 10 ^ 1)).filter (· ≠ 1)), p % 10 ^ 1) ∈ ([([], 3)] : List (List ℕ × ℕ)) := by
    rw [hact1, pow_one, hp3]; simp [insSort]
  have h2 := state_lift (by omega) (by omega) hS hp hp3 hm5 hdig hpal hMpal 1 (by decide) _ ([([], 73), ([], 93), ([21], 13), ([21], 33)] : List (List ℕ × ℕ)) h1 (by rw [hcard]; decide +kernel)
  have h3 := state_lift (by omega) (by omega) hS hp hp3 hm5 hdig hpal hMpal 2 (by decide) _ ([([], 93), ([21, 101], 13), ([21, 101], 213), ([21, 101], 413), ([21, 101, 101], 113), ([21, 201], 113), ([101], 573), ([101, 121], 113), ([121], 213), ([121], 413), ([221], 113)] : List (List ℕ × ℕ)) h2 (by rw [hcard]; decide +kernel)
  have h4 := state_lift (by omega) (by omega) hS hp hp3 hm5 hdig hpal hMpal 3 (by decide) _ ([([], 1093), ([], 3093), ([], 5093), ([], 7093), ([], 9093), ([21, 101], 1013), ([101], 1573), ([121], 1213), ([121], 3213), ([121, 1001], 213), ([221], 113), ([1001], 93), ([1001], 2093), ([1001], 4093), ([1001], 6093), ([1121], 213)] : List (List ℕ × ℕ)) h3 (by rw [hcard]; decide +kernel)
  have h5 := state_lift (by omega) (by omega) hS hp hp3 hm5 hdig hpal hMpal 4 (by decide) _ ([([], 7093), ([], 27093), ([], 47093), ([], 67093), ([], 87093), ([121], 3213), ([1001], 4093), ([10001], 17093), ([10001], 37093), ([10001], 57093), ([10001], 69093)] : List (List ℕ × ℕ)) h4 (by rw [hcard]; decide +kernel)
  have h6 := state_lift (by omega) (by omega) hS hp hp3 hm5 hdig hpal hMpal 5 (by decide) _ ([([], 67093), ([], 267093), ([], 467093), ([], 667093), ([], 867093), ([100001], 167093), ([100001], 367093), ([100001], 567093)] : List (List ℕ × ℕ)) h5 (by rw [hcard]; decide +kernel)
  have h7 := state_lift (by omega) (by omega) hS hp hp3 hm5 hdig hpal hMpal 6 (by decide) _ ([([1000001], 3867093), ([1000001], 5867093)] : List (List ℕ × ℕ)) h6 (by rw [hcard]; decide +kernel)
  have h8 := state_lift (by omega) (by omega) hS hp hp3 hm5 hdig hpal hMpal 7 (by decide) _ ([] : List (List ℕ × ℕ)) h7 (by rw [hcard]; decide +kernel)
  exact List.not_mem_nil h8

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
private lemma no_card_19 {S : Finset ℕ} {p : ℕ} (hcard : S.card = 19)
    (hS : ∀ x ∈ S, Nat.Prime x ∧ x % 10 = 1) (hp : p.Prime) (hp3 : p % 10 = 3)
    (hm5 : (∏ x ∈ S, (x + 1) / 2) % 5 = 1)
    (hdig : ∀ i : ℕ, (∏ x ∈ S, x) / 10 ^ i % 10 ≤ 3)
    (hpal : ∀ d ∈ ((∏ x ∈ S, x) * p).divisors, Pal d)
    (hMpal : Pal ((∏ x ∈ S, (x + 1) / 2) * ((p + 1) / 2))) : False := by
  let ordIns : ℕ → List ℕ → List ℕ := fun x l => l.rec [x] (fun y ys ih => if x ≤ y then x :: y :: ys else y :: ih)
  let insSort : List ℕ → List ℕ := fun l => l.foldr ordIns []
  have hact1 : (S.toList.map (fun x => x % 10 ^ 1)).filter (· ≠ 1) = [] := by
    rw [List.filter_eq_nil_iff]
    intro v hv
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
    simp [(hS x (Finset.mem_toList.mp hx)).2]
  have h1 : (insSort ((S.toList.map (fun x => x % 10 ^ 1)).filter (· ≠ 1)), p % 10 ^ 1) ∈ ([([], 3)] : List (List ℕ × ℕ)) := by
    rw [hact1, pow_one, hp3]; simp [insSort]
  have h2 := state_lift (by omega) (by omega) hS hp hp3 hm5 hdig hpal hMpal 1 (by decide) _ ([] : List (List ℕ × ℕ)) h1 (by rw [hcard]; decide +kernel)
  exact List.not_mem_nil h2

private lemma no_small_card {S : Finset ℕ} {p : ℕ}
    (hcard3 : 3 ≤ S.card) (hcard19 : S.card ≤ 19)
    (hS : ∀ x ∈ S, Nat.Prime x ∧ x % 10 = 1)
    (hp : p.Prime) (hp3 : p % 10 = 3)
    (hm5 : (∏ x ∈ S, (x + 1) / 2) % 5 = 1)
    (hdig : ∀ i : ℕ, (∏ x ∈ S, x) / 10 ^ i % 10 ≤ 3)
    (hpal : ∀ d ∈ ((∏ x ∈ S, x) * p).divisors, Pal d)
    (hMpal : Pal ((∏ x ∈ S, (x + 1) / 2) * ((p + 1) / 2))) : False := by
  interval_cases hr : S.card
  · exact no_card_3 hr hS hp hp3 hm5 hdig hpal hMpal
  · exact no_card_4 hr hS hp hp3 hm5 hdig hpal hMpal
  · exact no_card_5 hr hS hp hp3 hm5 hdig hpal hMpal
  · exact no_card_6 hr hS hp hp3 hm5 hdig hpal hMpal
  · exact no_card_7 hr hS hp hp3 hm5 hdig hpal hMpal
  · exact no_card_8 hr hS hp hp3 hm5 hdig hpal hMpal
  · exact no_card_9 hr hS hp hp3 hm5 hdig hpal hMpal
  · exact no_card_10 hr hS hp hp3 hm5 hdig hpal hMpal
  · exact no_card_11 hr hS hp hp3 hm5 hdig hpal hMpal
  · exact no_card_12 hr hS hp hp3 hm5 hdig hpal hMpal
  · exact no_card_13 hr hS hp hp3 hm5 hdig hpal hMpal
  · exact no_card_14 hr hS hp hp3 hm5 hdig hpal hMpal
  · exact no_card_15 hr hS hp hp3 hm5 hdig hpal hMpal
  · exact no_card_16 hr hS hp hp3 hm5 hdig hpal hMpal
  · exact no_card_17 hr hS hp hp3 hm5 hdig hpal hMpal
  · exact no_card_18 hr hS hp hp3 hm5 hdig hpal hMpal
  · exact no_card_19 hr hS hp hp3 hm5 hdig hpal hMpal


/-! ### Part 5: Residual hypotheses and main reduction theorem -/

-- Case 1: p = 3, with |S| ≥ 20 (hence ≥ 2^20/3 digits in u), sharp product bound,
-- leading-digit scale window (eliminating ~65.6% of all |S|), and no isolated sparse factor.
def H1 : Prop :=
  ∀ (S : Finset ℕ), 20 ≤ S.card → (∀ x ∈ S, Nat.Prime x ∧ x % 10 = 1) →
    let u := ∏ x ∈ S, x
    let m := ∏ x ∈ S, (x + 1) / 2
    m % 5 = 1 → (Nat.digits 10 u).sum = (∏ x ∈ S, (Nat.digits 10 x).sum) →
    2 ^ S.card ≤ 3 * (Nat.log 10 u + 1) →
    (∀ i : ℕ, u / 10 ^ i % 10 ≤ 3) →
    (∀ d ∈ (u * 3).divisors, Pal d) →
    (11 ∈ S → 131 ∉ S) →
    (1000 * (∏ x ∈ S, (x + 1)) ≤ 1104 * u) →
    (∃ c : ℕ, 10 ^ c < 3 * 2 ^ (S.card - 1) ∧
              2000 * 2 ^ (S.card - 1) < 1472 * 10 ^ c) →
    (∀ x ∈ S, x % 10 ^ (Nat.log 10 ((2 * m) / ((x + 1) / 2)) + 4) ≠ 1) →
    ¬Pal (2 * m)

-- Case 2: p ≥ 313 and the mean M = m * ((p + 1) / 2) ends in 2 (even),
-- with |S| ≥ 20, sharp product bound, leading-digit scale window (~65.3% of |S| ruled out),
-- and no isolated sparse prime factor (neither in S nor p).
def H2 : Prop :=
  ∀ (S : Finset ℕ) (p : ℕ), 20 ≤ S.card → (∀ x ∈ S, Nat.Prime x ∧ x % 10 = 1) →
    p.Prime → 313 ≤ p → p % 10 = 3 →
    let u := ∏ x ∈ S, x
    let m := ∏ x ∈ S, (x + 1) / 2
    let M := m * ((p + 1) / 2)
    m % 5 = 1 → M % 10 = 2 →
    (Nat.digits 10 u).sum = (∏ x ∈ S, (Nat.digits 10 x).sum) →
    2 ^ S.card ≤ 3 * (Nat.log 10 u + 1) →
    (∀ i : ℕ, u / 10 ^ i % 10 ≤ 3) →
    (∀ d ∈ (u * p).divisors, Pal d) →
    (11 ∈ S → 131 ∉ S) →
    (1000 * (∏ x ∈ S, (x + 1)) ≤ 1104 * u) →
    (∃ c : ℕ, 10 ^ c < 2 ^ (S.card + 1) ∧
              2000 * 2 ^ (S.card + 1) < 4432 * 10 ^ c) →
    (∀ x ∈ S, x % 10 ^ (Nat.log 10 (M / ((x + 1) / 2)) + 4) ≠ 1) →
    p % 10 ^ (Nat.log 10 (2 * m) + 4) ≠ 3 →
    ¬Pal M

-- Case 3: p ≥ 313 and the mean M = m * ((p + 1) / 2) ends in 7 (odd),
-- forcing p ≡ 1 (mod 4) and ∀ x ∈ S, x ≡ 1 (mod 4) (hence 11, 131 ∉ S),
-- ultra-tight leading-digit scale window (ruling out ~81.0% of all |S|),
-- and no isolated sparse prime factor.
def H3 : Prop :=
  ∀ (S : Finset ℕ) (p : ℕ), 20 ≤ S.card → (∀ x ∈ S, Nat.Prime x ∧ x % 10 = 1 ∧ x % 4 = 1) →
    p.Prime → 313 ≤ p → p % 10 = 3 → p % 4 = 1 →
    let u := ∏ x ∈ S, x
    let m := ∏ x ∈ S, (x + 1) / 2
    let M := m * ((p + 1) / 2)
    m % 5 = 1 → M % 10 = 7 →
    (Nat.digits 10 u).sum = (∏ x ∈ S, (Nat.digits 10 x).sum) →
    2 ^ S.card ≤ 3 * (Nat.log 10 u + 1) →
    (∀ i : ℕ, u / 10 ^ i % 10 ≤ 3) →
    (∀ d ∈ (u * p).divisors, Pal d) →
    11 ∉ S → 131 ∉ S →
    (1000 * (∏ x ∈ S, (x + 1)) ≤ 1012 * u) →
    (∃ c : ℕ, 3 * 10 ^ c < 8 * 2 ^ (S.card + 1) ∧
              7000 * 2 ^ (S.card + 1) < 4061 * 10 ^ c) →
    (∀ x ∈ S, x % 10 ^ (Nat.log 10 (M / ((x + 1) / 2)) + 4) ≠ 1) →
    p % 10 ^ (Nat.log 10 (2 * m) + 4) ≠ 3 →
    ¬Pal M

theorem main : H1 → H2 → H3 → OMA.R_oeis_a326929_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3 S p hcard3 hS hp hp3
  dsimp only
  intro hm5 hsum hlen hdig hpal hMpal
  have h20 : 20 ≤ S.card := by
    by_contra! hlt
    exact no_small_card hcard3 (by omega) hS hp hp3 hm5 hdig hpal hMpal
  let u := ∏ x ∈ S, x
  let m := ∏ x ∈ S, (x + 1) / 2
  let M := m * ((p + 1) / 2)
  change m % 5 = 1 at hm5
  change Pal M at hMpal
  have hu_pos : 0 < u := prod_pos_of_primes (fun x hx => (hS x hx).1)
  have hu_ne : u ≠ 0 := hu_pos.ne'
  have hup_ne : u * p ≠ 0 := Nat.mul_ne_zero hu_ne hp.ne_zero
  have hppal : Pal p := dvd_up_pal hS hp hpal (dvd_mul_left p u)
  have hupal : Pal u := dvd_up_pal hS hp hpal (dvd_mul_right u p)
  have huppal : Pal (u * p) := dvd_up_pal hS hp hpal dvd_rfl
  have hm_pos : 0 < m := Finset.prod_pos fun x hx => by
    have := (hS x hx).1.two_le; omega
  have hM_pos : 0 < M := Nat.mul_pos hm_pos (by have := hp.two_le; omega)
  have hM_mod5 : M % 5 = 2 := by
    unfold M
    have : ((p + 1) / 2) % 5 = 2 := by omega
    rw [Nat.mul_mod, hm5, this]
  have hM_mod10 : M % 10 = 2 ∨ M % 10 = 7 := by omega
  have hW_eq : 2 ^ S.card * m = ∏ x ∈ S, (x + 1) := prod_two_pow_mul_m hS
  have hW_ge : u ≤ ∏ x ∈ S, (x + 1) :=
    Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.le_succ _)
  have h11_131 : 11 ∈ S → 131 ∉ S := not_both_11_131 hS hp hp3 hpal hdig
  have hR_all := prod_succ_bound_subset hS hp hp3 hpal hdig Subset.rfl
  have hsparse_x : ∀ x ∈ S, x % 10 ^ (Nat.log 10 (M / ((x + 1) / 2)) + 4) ≠ 1 := by
    intro x hx hbad
    have hxp := (hS x hx).1
    have hx1 := (hS x hx).2
    have hxdiv_pos : 0 < (x + 1) / 2 := by have := hxp.two_le; omega
    have hMeq : (M / ((x + 1) / 2)) * ((x + 1) / 2) = M := by
      have hdvd : (x + 1) / 2 ∣ M := (Finset.dvd_prod_of_mem _ hx).trans (dvd_mul_right _ _)
      exact Nat.div_mul_cancel hdvd
    have hMv_ne : M / ((x + 1) / 2) ≠ 0 := by
      intro hz; rw [hz, zero_mul] at hMeq; exact hM_pos.ne' hMeq.symm
    have hMv10 : (M / ((x + 1) / 2)) % 10 ≠ 0 := by
      intro hz
      have h10 : 10 ∣ M := by
        rw [← hMeq]
        exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero hz) _
      have := Nat.mod_eq_zero_of_dvd h10
      omega
    have hxpal : Pal x := dvd_up_pal hS hp hpal
      ((Finset.dvd_prod_of_mem _ hx).trans (dvd_mul_right _ _))
    exact no_sparse_factor_gen hMv_ne hMv10 hxp.one_lt hxpal (hMeq.symm ▸ hMpal) hbad
  have hMwin := pal_at_log hM_pos.ne' hMpal
  have hupwin := pal_at_log hup_ne huppal
  have hup10 : (u * p) % 10 = 3 := by
    rw [Nat.mul_mod, prod_mod_ten_one (fun x hx => (hS x hx).2), hp3]
  rw [hup10] at hupwin
  rcases p_eq_three_or_ge_313 hp hp3 hppal with rfl | hp313
  · -- Case 1: p = 3
    have hM2m : M = 2 * m := by unfold M; ring
    have hM2 : M % 10 = 2 := by rw [hM2m]; omega
    rw [hM2] at hMwin
    have h2r_eq : 2 ^ (S.card - 1) * (2 * m) = ∏ x ∈ S, (x + 1) := by
      rw [← hW_eq, show 2 ^ S.card = 2 ^ (S.card - 1) * 2 by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
      ring
    have hu_lo : 10 ^ (Nat.log 10 u) ≤ u := Nat.pow_log_le_self 10 hu_ne
    have hlogu3 : Nat.log 10 (u * 3) = Nat.log 10 u := by
      have := prod_log_add hS hp hp3 hpal (dvd_refl (u * 3))
      simpa [show Nat.log 10 3 = 0 by decide] using this
    rw [hlogu3] at hupwin
    have hu_hi : 3 * u < 4 * 10 ^ (Nat.log 10 u) := by linarith only [hupwin.2.2]
    have hW_hi : 1000 * (∏ x ∈ S, (x + 1)) < 1472 * 10 ^ (Nat.log 10 u) := by
      have h1 : 1000 * (∏ x ∈ S, (x + 1)) ≤ 1104 * u := hR_all.2.2
      linarith only [h1, hu_hi]
    have hK_le : Nat.log 10 M ≤ Nat.log 10 u := by
      apply (Nat.pow_le_pow_iff_right (by decide : 1 < 10)).mp
      have h2pow : 2 ^ 19 ≤ 2 ^ (S.card - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have hM_le : 10 ^ (Nat.log 10 M) ≤ M := Nat.pow_log_le_self 10 hM_pos.ne'
      have : 2 ^ 19 * M ≤ ∏ x ∈ S, (x + 1) := by
        rw [← h2r_eq, ← hM2m]; exact Nat.mul_le_mul_right _ h2pow
      have : 1000 * (2 ^ 19 * M) < 1472 * 10 ^ (Nat.log 10 u) := by linarith only [this, hW_hi]
      have hpow19 : 2 ^ 19 = 524288 := by decide
      linarith only [this, hpow19, hM_le]
    let c := Nat.log 10 u - Nat.log 10 M
    have hpow_c : 10 ^ (Nat.log 10 u) = 10 ^ c * 10 ^ (Nat.log 10 M) := by
      rw [← pow_add, Nat.sub_add_cancel hK_le]
    have hc1 : 10 ^ c < 3 * 2 ^ (S.card - 1) := by
      apply Nat.lt_of_mul_lt_mul_right (a := 10 ^ (Nat.log 10 M))
      have h1 : 10 ^ (Nat.log 10 u) ≤ 2 ^ (S.card - 1) * M := by
        rw [hM2m, h2r_eq]; exact hu_lo.trans hW_ge
      have h2 : 2 ^ (S.card - 1) * M < 2 ^ (S.card - 1) * (3 * 10 ^ (Nat.log 10 M)) :=
        Nat.mul_lt_mul_of_pos_left hMwin.2.2 (by positivity)
      rw [← hpow_c]; linarith only [h1, h2]
    have hc2 : 2000 * 2 ^ (S.card - 1) < 1472 * 10 ^ c := by
      apply Nat.lt_of_mul_lt_mul_right (a := 10 ^ (Nat.log 10 M))
      have h1 : 2000 * 2 ^ (S.card - 1) * 10 ^ (Nat.log 10 M) ≤ 1000 * (2 ^ (S.card - 1) * M) := by
        have := Nat.mul_le_mul_left (1000 * 2 ^ (S.card - 1)) hMwin.2.1
        linarith only [this]
      have h1' : 2000 * 2 ^ (S.card - 1) * 10 ^ (Nat.log 10 M) ≤ 1000 * (∏ x ∈ S, (x + 1)) := by
        have : 2 ^ (S.card - 1) * M = ∏ x ∈ S, (x + 1) := by rw [hM2m, h2r_eq]
        linarith only [h1, this]
      linarith only [h1', hW_hi, congrArg (1472 * ·) hpow_c]
    exact h1 S h20 hS hm5 hsum hlen hdig hpal h11_131 hR_all.2.2 ⟨c, hc1, hc2⟩
      (fun x hx => by simpa [hM2m] using hsparse_x x hx) (hM2m ▸ hMpal)
  · -- Case 2 & 3: p ≥ 313
    have hsparse_p : p % 10 ^ (Nat.log 10 (2 * m) + 4) ≠ 3 :=
      fun hbad => no_sparse_p_gen hm5 (by omega) hppal hMpal hbad
    have h2r_M : 2 ^ (S.card + 1) * M = (∏ x ∈ S, (x + 1)) * (p + 1) := by
      unfold M
      have h2p : 2 * ((p + 1) / 2) = p + 1 := by omega
      rw [pow_succ, mul_assoc, mul_left_comm 2, h2p, ← mul_assoc, hW_eq]
    have hp_ratio : 313 * (p + 1) ≤ 314 * p := by omega
    have hR_gen : 1000 * (∏ x ∈ S, (x + 1)) ≤ 1104 * u := hR_all.2.2
    have hK_le : Nat.log 10 M ≤ Nat.log 10 (u * p) := by
      apply (Nat.pow_le_pow_iff_right (by decide : 1 < 10)).mp
      have h2pow : 2 ^ 21 ≤ 2 ^ (S.card + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have hM_le : 10 ^ (Nat.log 10 M) ≤ M := Nat.pow_log_le_self 10 hM_pos.ne'
      have hWp : 313000 * (2 ^ (S.card + 1) * M) ≤ 1104 * 314 * (u * p) := by
        rw [h2r_M]
        have := Nat.mul_le_mul hR_gen hp_ratio
        linarith only [this]
      have hup_lt : u * p < 4 * 10 ^ (Nat.log 10 (u * p)) := hupwin.2.2
      have h21 : 2 ^ 21 = 2097152 := by decide
      have : 2 ^ 21 * M ≤ 2 ^ (S.card + 1) * M := Nat.mul_le_mul_right M h2pow
      nlinarith only [hWp, hup_lt, h21, this, hM_le]
    let c := Nat.log 10 (u * p) - Nat.log 10 M
    have hpow_c : 10 ^ (Nat.log 10 (u * p)) = 10 ^ c * 10 ^ (Nat.log 10 M) := by
      rw [← pow_add, Nat.sub_add_cancel hK_le]
    rcases hM_mod10 with hM2 | hM7
    · -- Case 2: M % 10 = 2
      rw [hM2] at hMwin
      have hWp_hi : 1000 * (2 ^ (S.card + 1) * M) < 4432 * 10 ^ (Nat.log 10 (u * p)) := by
        rw [h2r_M]
        have h1 := Nat.mul_le_mul hR_gen hp_ratio
        have h2 := hupwin.2.2
        have h3 : 1104 * 314 * 4 ≤ 4432 * 313 := by decide
        have h4 : 0 < 10 ^ (Nat.log 10 (u * p)) := by positivity
        nlinarith only [h1, h2, h3, h4]
      have hc1 : 10 ^ c < 2 ^ (S.card + 1) := by
        apply Nat.lt_of_mul_lt_mul_right (a := 3 * 10 ^ (Nat.log 10 M))
        have h1 : 3 * 10 ^ (Nat.log 10 (u * p)) < 2 ^ (S.card + 1) * M := by
          rw [h2r_M]
          have : u * p < (∏ x ∈ S, (x + 1)) * (p + 1) :=
            Nat.mul_lt_mul_of_le_of_lt' hW_ge (Nat.lt_succ_self p) (by omega)
          exact hupwin.2.1.trans_lt this
        have h2 : 2 ^ (S.card + 1) * M < 2 ^ (S.card + 1) * (3 * 10 ^ (Nat.log 10 M)) :=
          Nat.mul_lt_mul_of_pos_left hMwin.2.2 (by positivity)
        have h3 := congrArg (3 * ·) hpow_c
        linarith only [h1, h2, h3]
      have hc2 : 2000 * 2 ^ (S.card + 1) < 4432 * 10 ^ c := by
        apply Nat.lt_of_mul_lt_mul_right (a := 10 ^ (Nat.log 10 M))
        have h1 : 2000 * 2 ^ (S.card + 1) * 10 ^ (Nat.log 10 M) ≤ 1000 * (2 ^ (S.card + 1) * M) := by
          have := Nat.mul_le_mul_left (1000 * 2 ^ (S.card + 1)) hMwin.2.1
          linarith only [this]
        linarith only [h1, hWp_hi, congrArg (4432 * ·) hpow_c]
      exact h2 S p h20 hS hp hp313 hp3 hm5 hM2 hsum hlen hdig hpal h11_131 hR_all.2.2
        ⟨c, hc1, hc2⟩ hsparse_x hsparse_p hMpal
    · -- Case 3: M % 10 = 7
      obtain ⟨hp4, hS4, hn11, hn131⟩ := mean_odd_forces_mod4 hS hp3 hM7
      have hR_odd : 1000 * (∏ x ∈ S, (x + 1)) ≤ 1012 * u := hR_all.1 hn11 hn131
      rw [hM7] at hMwin
      have hWp_hi : 1000 * (2 ^ (S.card + 1) * M) < 4061 * 10 ^ (Nat.log 10 (u * p)) := by
        rw [h2r_M]
        have h1 := Nat.mul_le_mul hR_odd hp_ratio
        have h2 := hupwin.2.2
        have h3 : 1012 * 314 * 4 ≤ 4061 * 313 := by decide
        have h4 : 0 < 10 ^ (Nat.log 10 (u * p)) := by positivity
        nlinarith only [h1, h2, h3, h4]
      have hc1 : 3 * 10 ^ c < 8 * 2 ^ (S.card + 1) := by
        apply Nat.lt_of_mul_lt_mul_right (a := 10 ^ (Nat.log 10 M))
        have h1 : 3 * 10 ^ (Nat.log 10 (u * p)) < 2 ^ (S.card + 1) * M := by
          rw [h2r_M]
          have : u * p < (∏ x ∈ S, (x + 1)) * (p + 1) :=
            Nat.mul_lt_mul_of_le_of_lt' hW_ge (Nat.lt_succ_self p) (by omega)
          exact hupwin.2.1.trans_lt this
        have h2 : 2 ^ (S.card + 1) * M < 2 ^ (S.card + 1) * (8 * 10 ^ (Nat.log 10 M)) :=
          Nat.mul_lt_mul_of_pos_left hMwin.2.2 (by positivity)
        have h3 := congrArg (3 * ·) hpow_c
        linarith only [h1, h2, h3]
      have hc2 : 7000 * 2 ^ (S.card + 1) < 4061 * 10 ^ c := by
        apply Nat.lt_of_mul_lt_mul_right (a := 10 ^ (Nat.log 10 M))
        have h1 : 7000 * 2 ^ (S.card + 1) * 10 ^ (Nat.log 10 M) ≤ 1000 * (2 ^ (S.card + 1) * M) := by
          have := Nat.mul_le_mul_left (1000 * 2 ^ (S.card + 1)) hMwin.2.1
          linarith only [this]
        linarith only [h1, hWp_hi, congrArg (4061 * ·) hpow_c]
      exact h3 S p h20 (fun x hx => ⟨(hS x hx).1, (hS x hx).2, hS4 x hx⟩) hp hp313 hp3 hp4
        hm5 hM7 hsum hlen hdig hpal hn11 hn131 hR_odd ⟨c, hc1, hc2⟩ hsparse_x hsparse_p hMpal

end OMA.R_oeis_a326929_R1_H1_R1_H2_R1_H2_R1
