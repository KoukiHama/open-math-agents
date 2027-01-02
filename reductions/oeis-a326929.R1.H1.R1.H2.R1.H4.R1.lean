import OMAReductions.R_oeis_a326929_R1_H1_R1_H2_R1

-- Reduction oeis-a326929.R1.H1.R1.H2.R1.H4.R1 of step oeis-a326929.R1.H1.R1.H2.R1.H4
-- Credit: @Pampasgras

/-!
Reduction of hypothesis H4 of oeis-a326929.R1.H1.R1.H2.R1 (odd squarefree
candidates with binary-digit product u of primes ending in 1 and two distinct
primes p, q ending in 3).

* Proves full carry-free decimal convolution for divisors of u * (p * q),
  forcing binary digits for every x in S, digits at most 3 for p and q,
  distinct decimal lengths Nat.log 10 p != Nat.log 10 q, disjoint interior
  digit supports 9 * d_i(u) + d_i(p * q) <= 9, and injective Nat.log 10 on S.
* Proves a pure-Nat telescoping boost bound: if every x in S has log10 x >= a,
  then 10 * 10^a * prod(x + 1) <= (10 * 10^a + 12) * u.
* Separates H4 into three disjoint structural branches and proves universal
  mantissa obstructions plus sharp lower bounds on |S| in each:
  - H1 (p = 3 or q = 3, WLOG p = 3): proves M = m * (q + 1) ends in 4,
    3 * d_i(u) + d_i(q) <= 3, universal depth-1 mantissa exclusion (killing
    ~80% of all |S|), and eliminates all 2 <= |S| <= 22 (leaving 23 <= |S|).
  - H2 (odd mean M % 10 = 9): proves p % 100 = 13, q % 100 = 13,
    d_2(p) + d_2(q) <= 2, u % 1000 = 1 (so every x in S has x % 1000 = 1 and
    4 <= log10 x), universal depth-3 mantissa exclusion (killing >99% of all
    |S|), and eliminates all 2 <= |S| <= 276 (leaving 277 <= |S|).
  - H3 (even mean M % 10 = 4, p, q > 3): proves universal depth-1 mantissa
    exclusion (killing ~80% of all |S|) and eliminates all 2 <= |S| <= 18
    including the r = 6, 9, 16 survivors via carry-free prefix certificates
    (leaving 19 <= |S|).
-/

namespace OMA.R_oeis_a326929_R1_H1_R1_H2_R1_H4_R1
open Finset OMA.S_oeis_a326929 OMA.R_oeis_a326929_R1_H1_R1 OMA.R_oeis_a326929_R1_H1_R1_H2_R1

section CarryFree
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

private lemma prod_log_of_no_carry {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (pa : Pal a) (pb : Pal b) (pab : Pal (a * b)) (hlt : (a % 10) * (b % 10) < 10) :
    Nat.log 10 (a * b) = Nat.log 10 a + Nat.log 10 b := by
  have wa := pal_at_log ha pa
  have wb := pal_at_log hb pb
  let k := Nat.log 10 a + Nat.log 10 b
  have lo : (a % 10) * (b % 10) * 10 ^ k ≤ a * b := by
    unfold k; rw [pow_add, mul_mul_mul_comm]
    exact Nat.mul_le_mul wa.2.1 wb.2.1
  have hi : a * b < (a % 10 + 1) * (b % 10 + 1) * 10 ^ k := by
    unfold k; rw [pow_add, mul_mul_mul_comm]
    exact Nat.mul_lt_mul'' wa.2.2 wb.2.2
  have h1 : 1 ≤ (a % 10) * (b % 10) := Nat.mul_pos wa.1 wb.1
  have hlo : 10 ^ k ≤ a * b :=
    (by simpa using Nat.mul_le_mul_right (10 ^ k) h1 : 10 ^ k ≤ _).trans lo
  have hhi : a * b < 100 * 10 ^ k := hi.trans_le (Nat.mul_le_mul_right _
    (Nat.mul_le_mul (show a % 10 + 1 ≤ 10 by omega) (show b % 10 + 1 ≤ 10 by omega)))
  have win := pal_two_windows pab hlo hhi
  rw [Nat.mul_mod, Nat.mod_eq_of_lt hlt] at win
  rcases win with w | w
  · have u : a * b < 10 * 10 ^ k := w.2.2.trans_le (Nat.mul_le_mul_right _ (by omega))
    exact Nat.log_eq_of_pow_le_of_lt_pow hlo (by simpa only [pow_succ, Nat.mul_comm] using u)
  · exfalso
    have h1' : (a % 10) * (b % 10) * 10 < (a % 10 + 1) * (b % 10 + 1) :=
      Nat.lt_of_mul_lt_mul_right (w.2.1.trans_lt hi)
    have h2 : a % 10 < 10 := Nat.mod_lt _ (by decide)
    have h3 : b % 10 < 10 := Nat.mod_lt _ (by decide)
    have h4 : 0 < a % 10 := wa.1
    have h5 : 0 < b % 10 := wb.1
    interval_cases (a % 10) <;> interval_cases (b % 10) <;> omega

private lemma carry_free_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (pa : Pal a) (pb : Pal b) (pab : Pal (a * b)) (hlt : (a % 10) * (b % 10) < 10) (i : ℕ) :
    (∑ e ∈ antidiagonal i, (a / 10 ^ e.1 % 10) * (b / 10 ^ e.2 % 10)) = a * b / 10 ^ i % 10 := by
  have hab : a * b ≠ 0 := Nat.mul_ne_zero ha hb
  obtain ⟨P, dP, rP, vP, cP⟩ := dec_poly ha pa
  obtain ⟨Q, dQ, rQ, vQ, cQ⟩ := dec_poly hb pb
  have logeq := prod_log_of_no_carry ha hb pa pb pab hlt
  let A := P * Q
  have rev : A.reverse = A := by unfold A; rw [Polynomial.reverse_mul_of_domain, rP, rQ]
  have val : A.eval 10 = a * b := by unfold A; rw [Polynomial.eval_mul, vP, vQ]
  have deg : A.natDegree = Nat.log 10 (a * b) := by
    have nP : P ≠ 0 := fun hz => ha (by rw [hz, Polynomial.eval_zero] at vP; exact vP.symm)
    have nQ : Q ≠ 0 := fun hz => hb (by rw [hz, Polynomial.eval_zero] at vQ; exact vQ.symm)
    unfold A
    rw [Polynomial.natDegree_mul nP nQ, dP, dQ, logeq]
  let l := List.ofFn (fun i : Fin (A.natDegree + 1) => A.coeff i)
  have same : l = Nat.digits 10 (a * b) := by
    apply palindrome_coeffs_unique (pal_poly_coeffs A rev) (List.Palindrome.of_reverse_eq pab)
    · rw [List.length_ofFn, deg, Nat.length_digits 10 (a * b) (by decide) hab]
    · exact fun _ hd => Nat.digits_lt_base (by decide) hd
    · rw [poly_coeffs_value A _ le_rfl, val, Nat.ofDigits_digits]
  have he : A.coeff i = l.getD i 0 := by
    by_cases b' : i < A.natDegree + 1
    · have hlen : l.length = A.natDegree + 1 := List.length_ofFn
      rw [List.getD_eq_getElem l 0 (show i < l.length by omega)]
      simp only [l, List.getElem_ofFn]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
        List.getD_eq_default l 0 (show l.length ≤ i by
          change (List.ofFn _).length ≤ i
          rw [List.length_ofFn]; omega)]
  rw [same, Nat.getD_digits _ _ (by decide : 2 ≤ 10)] at he
  simpa only [A, Polynomial.coeff_mul, cP, cQ] using he

private lemma ends_le_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (pa : Pal a) (pb : Pal b) (pab : Pal (a * b)) (hlt : (a % 10) * (b % 10) < 10)
    {i : ℕ} (hi : 0 < i) :
    (a % 10) * (b / 10 ^ i % 10) + (a / 10 ^ i % 10) * (b % 10) ≤ a * b / 10 ^ i % 10 := by
  let f := fun e : ℕ × ℕ => (a / 10 ^ e.1 % 10) * (b / 10 ^ e.2 % 10)
  have sub : {(0, i), (i, 0)} ⊆ antidiagonal i := by simp [insert_subset_iff]
  have hsum := sum_le_sum_of_subset (f := f) sub
  rw [sum_pair (by simp [hi.ne, hi.ne'])] at hsum
  rw [← carry_free_mul ha hb pa pb pab hlt i]
  simpa only [f, pow_zero, Nat.div_one] using hsum

private lemma conv_range_eq {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (pa : Pal a) (pb : Pal b) (pab : Pal (a * b)) (hlt : (a % 10) * (b % 10) < 10) (i : ℕ) :
    (∑ j ∈ range (i + 1), (a / 10 ^ j % 10) * (b / 10 ^ (i - j) % 10)) = a * b / 10 ^ i % 10 := by
  rw [← carry_free_mul ha hb pa pb pab hlt i]
  exact (Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => (a / 10 ^ x % 10) * (b / 10 ^ y % 10)) i).symm

end CarryFree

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

end Reverse

section Structure

private lemma prod_mod_ten_eq_one {S : Finset ℕ} (hS : ∀ x ∈ S, x % 10 = 1) :
    (∏ x ∈ S, x) % 10 = 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, Nat.mul_mod, hS a (mem_insert_self _ _),
      ih (fun x hx => hS x (mem_insert_of_mem hx))]

private lemma prod_ne_zero {S : Finset ℕ} (hS : ∀ x ∈ S, x.Prime) : (∏ x ∈ S, x) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  exact fun x hx => (hS x hx).ne_zero

private lemma pal_of_dvd {t d : ℕ} (ht : t ≠ 0) (hpal : ∀ x ∈ t.divisors, Pal x) (hd : d ∣ t) :
    Pal d := hpal d (Nat.mem_divisors.mpr ⟨hd, ht⟩)

private lemma prod_log_S {S : Finset ℕ} {t : ℕ} (ht : t ≠ 0)
    (hS : ∀ x ∈ S, x.Prime ∧ x % 10 = 1) (hdvd : (∏ x ∈ S, x) ∣ t)
    (hpal : ∀ d ∈ t.divisors, Pal d) :
    Nat.log 10 (∏ x ∈ S, x) = ∑ x ∈ S, Nat.log 10 x := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha1 := hS a (mem_insert_self _ _)
    have hs1 : ∀ x ∈ s, x.Prime ∧ x % 10 = 1 := fun x hx => hS x (mem_insert_of_mem hx)
    rw [prod_insert ha] at hdvd ⊢
    rw [sum_insert ha]
    have hne_s : (∏ x ∈ s, x) ≠ 0 := prod_ne_zero (fun x hx => (hs1 x hx).1)
    have hms : (∏ x ∈ s, x) % 10 = 1 := prod_mod_ten_eq_one (fun x hx => (hs1 x hx).2)
    have hlog := prod_log_of_no_carry ha1.1.ne_zero hne_s
      (pal_of_dvd ht hpal ((dvd_mul_right _ _).trans hdvd))
      (pal_of_dvd ht hpal ((dvd_mul_left _ _).trans hdvd))
      (pal_of_dvd ht hpal hdvd) (by rw [ha1.2, hms]; decide)
    rw [hlog, ih hs1 ((dvd_mul_left _ _).trans hdvd)]

private lemma prime_binary_of_u {S : Finset ℕ} {t : ℕ} (ht : t ≠ 0)
    (hS : ∀ x ∈ S, x.Prime ∧ x % 10 = 1) (hdvd : (∏ x ∈ S, x) ∣ t)
    (hpal : ∀ d ∈ t.divisors, Pal d) (hbin : ∀ i, (∏ x ∈ S, x) / 10 ^ i % 10 ≤ 1)
    {x : ℕ} (hx : x ∈ S) (i : ℕ) : x / 10 ^ i % 10 ≤ 1 := by
  by_cases hi : i = 0
  · rw [hi, pow_zero, Nat.div_one, (hS x hx).2]
  · let y := ∏ z ∈ S.erase x, z
    have hxy : x * y = ∏ z ∈ S, z := Finset.mul_prod_erase S id hx
    have hy0 : y ≠ 0 := prod_ne_zero (fun z hz => (hS z (mem_of_mem_erase hz)).1)
    have hym : y % 10 = 1 := prod_mod_ten_eq_one (fun z hz => (hS z (mem_of_mem_erase hz)).2)
    have hx1 := hS x hx
    have hle := ends_le_mul hx1.1.ne_zero hy0
      (pal_of_dvd ht hpal ((hxy ▸ dvd_mul_right x y).trans hdvd))
      (pal_of_dvd ht hpal ((hxy ▸ dvd_mul_left y x).trans hdvd))
      (pal_of_dvd ht hpal (hxy ▸ hdvd)) (by rw [hx1.2, hym]; decide) (Nat.pos_of_ne_zero hi)
    rw [hx1.2, hym, hxy] at hle
    have := hbin i
    omega

private lemma card_filter_digit_le_one {S : Finset ℕ} {t : ℕ} (ht : t ≠ 0)
    (hS : ∀ x ∈ S, x.Prime ∧ x % 10 = 1) (hdvd : (∏ x ∈ S, x) ∣ t)
    (hpal : ∀ d ∈ t.divisors, Pal d) (hbin : ∀ i, (∏ x ∈ S, x) / 10 ^ i % 10 ≤ 1)
    {i : ℕ} (hi : 0 < i) :
    (S.filter (fun x => x / 10 ^ i % 10 = 1)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro x hx y hy
  rw [mem_filter] at hx hy
  by_contra hne
  have hsub : ({x, y} : Finset ℕ) ⊆ S := by
    intro z hz; simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl; exact hx.1; exact hy.1
  let w := ∏ z ∈ S \ {x, y}, z
  have hprod : (x * y) * w = ∏ z ∈ S, z := by
    have hxy_pair : (∏ z ∈ ({x, y} : Finset ℕ), z) = x * y := prod_pair hne
    rw [← hxy_pair, ← prod_union disjoint_sdiff, union_sdiff_of_subset hsub]
  have hx1 := hS x hx.1
  have hy1 := hS y hy.1
  have hw0 : w ≠ 0 := prod_ne_zero (fun z hz => (hS z (sdiff_subset hz)).1)
  have hwm : w % 10 = 1 := prod_mod_ten_eq_one (fun z hz => (hS z (sdiff_subset hz)).2)
  have hxy0 : x * y ≠ 0 := Nat.mul_ne_zero hx1.1.ne_zero hy1.1.ne_zero
  have hxym : (x * y) % 10 = 1 := by rw [Nat.mul_mod, hx1.2, hy1.2]
  have dxy : x * y ∣ t := (hprod ▸ dvd_mul_right (x * y) w).trans hdvd
  have px := pal_of_dvd ht hpal ((dvd_mul_right x y).trans dxy)
  have py := pal_of_dvd ht hpal ((dvd_mul_left y x).trans dxy)
  have pxy := pal_of_dvd ht hpal dxy
  have h1 := ends_le_mul hx1.1.ne_zero hy1.1.ne_zero px py pxy (by rw [hx1.2, hy1.2]; decide) hi
  have h2 := ends_le_mul hxy0 hw0 pxy (pal_of_dvd ht hpal ((hprod ▸ dvd_mul_left w (x * y)).trans hdvd))
    (pal_of_dvd ht hpal (hprod ▸ hdvd)) (by rw [hxym, hwm]; decide) hi
  rw [hx1.2, hy1.2, hx.2, hy.2] at h1
  rw [hxym, hwm, hprod] at h2
  have := hbin i
  omega

private lemma log_inj_on_S {S : Finset ℕ} {t : ℕ} (ht : t ≠ 0)
    (hS : ∀ x ∈ S, x.Prime ∧ x % 10 = 1) (hdvd : (∏ x ∈ S, x) ∣ t)
    (hpal : ∀ d ∈ t.divisors, Pal d) (hbin : ∀ i, (∏ x ∈ S, x) / 10 ^ i % 10 ≤ 1) :
    Set.InjOn (Nat.log 10) (S : Set ℕ) := by
  intro x hx y hy hlog
  by_contra hne
  have hx1 := hS x hx
  have hy1 := hS y hy
  let k := Nat.log 10 x
  have hkpos : 0 < k := Nat.log_pos (by decide) (by have := hx1.1.two_le; omega)
  have hsub : ({x, y} : Finset ℕ) ⊆ S := by
    intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
  let w := ∏ z ∈ S \ {x, y}, z
  have hprod : (x * y) * w = ∏ z ∈ S, z := by
    have hxy_pair : (∏ z ∈ ({x, y} : Finset ℕ), z) = x * y := prod_pair hne
    rw [← hxy_pair, ← prod_union disjoint_sdiff, union_sdiff_of_subset hsub]
  have hw0 : w ≠ 0 := prod_ne_zero (fun z hz => (hS z (sdiff_subset hz)).1)
  have hwm : w % 10 = 1 := prod_mod_ten_eq_one (fun z hz => (hS z (sdiff_subset hz)).2)
  have hxy0 : x * y ≠ 0 := Nat.mul_ne_zero hx1.1.ne_zero hy1.1.ne_zero
  have hxym : (x * y) % 10 = 1 := by rw [Nat.mul_mod, hx1.2, hy1.2]
  have dxy : x * y ∣ t := (hprod ▸ dvd_mul_right (x * y) w).trans hdvd
  have px := pal_of_dvd ht hpal ((dvd_mul_right x y).trans dxy)
  have py := pal_of_dvd ht hpal ((dvd_mul_left y x).trans dxy)
  have pxy := pal_of_dvd ht hpal dxy
  have h1 := ends_le_mul hx1.1.ne_zero hy1.1.ne_zero px py pxy (by rw [hx1.2, hy1.2]; decide) hkpos
  have h2 := ends_le_mul hxy0 hw0 pxy (pal_of_dvd ht hpal ((hprod ▸ dvd_mul_left w (x * y)).trans hdvd))
    (pal_of_dvd ht hpal (hprod ▸ hdvd)) (by rw [hxym, hwm]; decide) hkpos
  have hdx : x / 10 ^ k % 10 = 1 := by
    have w' := pal_at_log hx1.1.ne_zero px
    rw [hx1.2] at w'
    have hd : x / 10 ^ k = 1 := Nat.div_eq_of_lt_le w'.2.1 w'.2.2
    rw [hd]
  have hdy : y / 10 ^ k % 10 = 1 := by
    have w' := pal_at_log hy1.1.ne_zero py
    rw [hy1.2, ← hlog] at w'
    have hd : y / 10 ^ k = 1 := Nat.div_eq_of_lt_le w'.2.1 w'.2.2
    rw [hd]
  rw [hx1.2, hy1.2, hdx, hdy] at h1
  rw [hxym, hwm, hprod] at h2
  have := hbin k
  omega

private lemma telescoping_step (a : ℕ) (ha : 1 ≤ a) :
    (10 ^ a + 1) * (10 * 10 ^ (a + 1) + 12) ≤ (10 * 10 ^ a + 12) * 10 ^ (a + 1) := by
  have h10 : 10 ≤ 10 ^ a := by
    calc 10 = 10 ^ 1 := by decide
      _ ≤ 10 ^ a := Nat.pow_le_pow_right (by decide) ha
  rw [pow_succ]
  nlinarith only [h10]

private lemma telescoping_boost_range (a n : ℕ) (ha : 1 ≤ a) :
    10 * 10 ^ a * (∏ k ∈ Finset.Ico a (a + n), (10 ^ k + 1)) ≤
    (10 * 10 ^ a + 12) * (∏ k ∈ Finset.Ico a (a + n), 10 ^ k) := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    have hsplit : Finset.Ico a (a + (n + 1)) = insert a (Finset.Ico (a + 1) (a + 1 + n)) := by
      ext k; simp only [mem_Ico, mem_insert]; omega
    have hnot : a ∉ Finset.Ico (a + 1) (a + 1 + n) := by simp
    rw [hsplit, prod_insert hnot, prod_insert hnot]
    have hih := ih (a + 1) (by omega)
    have hstep := telescoping_step a ha
    have hpos : 0 < 10 * 10 ^ (a + 1) := by positivity
    apply Nat.le_of_mul_le_mul_left _ hpos
    have h1 := Nat.mul_le_mul_left (10 * 10 ^ a * (10 ^ a + 1)) hih
    have h2 := Nat.mul_le_mul_right (10 * (∏ k ∈ Finset.Ico (a + 1) (a + 1 + n), 10 ^ k)) hstep
    have hmul : 10 * 10 ^ (a + 1) * (10 * 10 ^ a * ((10 ^ a + 1) * ∏ k ∈ Finset.Ico (a + 1) (a + 1 + n), (10 ^ k + 1))) =
        10 * 10 ^ a * (10 ^ a + 1) * (10 * 10 ^ (a + 1) * ∏ k ∈ Finset.Ico (a + 1) (a + 1 + n), (10 ^ k + 1)) := by ring
    have hmul2 : 10 * 10 ^ a * (10 ^ a + 1) * ((10 * 10 ^ (a + 1) + 12) * ∏ k ∈ Finset.Ico (a + 1) (a + 1 + n), 10 ^ k) =
        10 ^ a * ((10 ^ a + 1) * (10 * 10 ^ (a + 1) + 12) * (10 * ∏ k ∈ Finset.Ico (a + 1) (a + 1 + n), 10 ^ k)) := by ring
    have hmul3 : 10 * 10 ^ (a + 1) * ((10 * 10 ^ a + 12) * (10 ^ a * ∏ k ∈ Finset.Ico (a + 1) (a + 1 + n), 10 ^ k)) =
        10 ^ a * ((10 * 10 ^ a + 12) * 10 ^ (a + 1) * (10 * ∏ k ∈ Finset.Ico (a + 1) (a + 1 + n), 10 ^ k)) := by ring
    rw [hmul, hmul3]
    exact h1.trans (by rw [hmul2]; exact Nat.mul_le_mul_left (10 ^ a) h2)

private lemma telescoping_boost {T : Finset ℕ} {a : ℕ} (ha : 1 ≤ a) (hT : ∀ k ∈ T, a ≤ k) :
    10 * 10 ^ a * (∏ k ∈ T, (10 ^ k + 1)) ≤ (10 * 10 ^ a + 12) * (∏ k ∈ T, 10 ^ k) := by
  by_cases hne : T.Nonempty
  · let M := T.max' hne
    have hsub : T ⊆ Finset.Ico a (a + (M + 1 - a)) := by
      intro k hk
      have h1 := hT k hk
      have h2 := Finset.le_max' T k hk
      simp only [mem_Ico]; omega
    have hIco := telescoping_boost_range a (M + 1 - a) ha
    let R := Finset.Ico a (a + (M + 1 - a)) \ T
    have hdisj : Disjoint T R := disjoint_sdiff
    have hunion : T ∪ R = Finset.Ico a (a + (M + 1 - a)) := union_sdiff_of_subset hsub
    rw [← hunion, prod_union hdisj, prod_union hdisj] at hIco
    have hR : (∏ k ∈ R, 10 ^ k) ≤ (∏ k ∈ R, (10 ^ k + 1)) :=
      prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.le_succ _)
    have hRpos : 0 < ∏ k ∈ R, 10 ^ k := Finset.prod_pos (fun _ _ => by positivity)
    apply Nat.le_of_mul_le_mul_right _ hRpos
    calc
      10 * 10 ^ a * (∏ k ∈ T, (10 ^ k + 1)) * (∏ k ∈ R, 10 ^ k)
          ≤ 10 * 10 ^ a * (∏ k ∈ T, (10 ^ k + 1)) * (∏ k ∈ R, (10 ^ k + 1)) :=
            Nat.mul_le_mul_left _ hR
      _ = 10 * 10 ^ a * ((∏ k ∈ T, (10 ^ k + 1)) * (∏ k ∈ R, (10 ^ k + 1))) := by ring
      _ ≤ (10 * 10 ^ a + 12) * ((∏ k ∈ T, 10 ^ k) * (∏ k ∈ R, 10 ^ k)) := hIco
      _ = (10 * 10 ^ a + 12) * (∏ k ∈ T, 10 ^ k) * (∏ k ∈ R, 10 ^ k) := by ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

private lemma prod_succ_le_of_log_ge {S : Finset ℕ} {a : ℕ} (ha : 1 ≤ a)
    (hpos : ∀ x ∈ S, x ≠ 0) (hinj : Set.InjOn (Nat.log 10) (S : Set ℕ))
    (hge : ∀ x ∈ S, a ≤ Nat.log 10 x) :
    10 * 10 ^ a * (∏ x ∈ S, (x + 1)) ≤ (10 * 10 ^ a + 12) * (∏ x ∈ S, x) := by
  have h1 : (∏ x ∈ S, 10 ^ Nat.log 10 x) * (∏ x ∈ S, (x + 1)) ≤
      (∏ x ∈ S, (10 ^ Nat.log 10 x + 1)) * (∏ x ∈ S, x) := by
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_le_prod (fun _ _ => Nat.zero_le _) (fun x hx => ?_)
    have hl : 10 ^ Nat.log 10 x ≤ x := Nat.pow_log_le_self 10 (hpos x hx)
    nlinarith only [hl]
  have h2 : 10 * 10 ^ a * (∏ x ∈ S, (10 ^ Nat.log 10 x + 1)) ≤
      (10 * 10 ^ a + 12) * (∏ x ∈ S, 10 ^ Nat.log 10 x) := by
    have hT : ∀ k ∈ S.image (Nat.log 10), a ≤ k := by
      intro k hk; obtain ⟨x, hx, rfl⟩ := mem_image.mp hk; exact hge x hx
    have hb := telescoping_boost ha hT
    rwa [prod_image hinj, prod_image hinj] at hb
  have hp : 0 < ∏ x ∈ S, 10 ^ Nat.log 10 x := Finset.prod_pos (fun _ _ => by positivity)
  apply Nat.le_of_mul_le_mul_left _ hp
  calc
    (∏ x ∈ S, 10 ^ Nat.log 10 x) * (10 * 10 ^ a * ∏ x ∈ S, (x + 1))
        = 10 * 10 ^ a * ((∏ x ∈ S, 10 ^ Nat.log 10 x) * (∏ x ∈ S, (x + 1))) := by ring
    _ ≤ 10 * 10 ^ a * ((∏ x ∈ S, (10 ^ Nat.log 10 x + 1)) * (∏ x ∈ S, x)) :=
          Nat.mul_le_mul_left _ h1
    _ = (10 * 10 ^ a * (∏ x ∈ S, (10 ^ Nat.log 10 x + 1))) * (∏ x ∈ S, x) := by ring
    _ ≤ ((10 * 10 ^ a + 12) * (∏ x ∈ S, 10 ^ Nat.log 10 x)) * (∏ x ∈ S, x) :=
          Nat.mul_le_mul_right _ h2
    _ = (∏ x ∈ S, 10 ^ Nat.log 10 x) * ((10 * 10 ^ a + 12) * ∏ x ∈ S, x) := by ring

private lemma two_pow_mul_m {S : Finset ℕ} (hS : ∀ x ∈ S, x % 10 = 1) :
    2 ^ S.card * (∏ x ∈ S, (x + 1) / 2) = ∏ x ∈ S, (x + 1) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [card_insert_of_notMem ha, pow_succ', prod_insert ha, prod_insert ha]
    have ha1 : 2 * ((a + 1) / 2) = a + 1 := by have := hS a (mem_insert_self _ _); omega
    have hih := ih (fun x hx => hS x (mem_insert_of_mem hx))
    calc
      2 * 2 ^ s.card * ((a + 1) / 2 * ∏ x ∈ s, (x + 1) / 2)
          = (2 * ((a + 1) / 2)) * (2 ^ s.card * ∏ x ∈ s, (x + 1) / 2) := by ring
      _ = (a + 1) * ∏ x ∈ s, (x + 1) := by rw [ha1, hih]

private lemma three_digits_le {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp3 : p % 10 = 3) (hq3 : q % 10 = 3)
    (pp : Pal p) (pq : Pal q) (ppq : Pal (p * q)) (i : ℕ) :
    p / 10 ^ i % 10 ≤ 3 ∧ q / 10 ^ i % 10 ≤ 3 := by
  by_cases hi : i = 0
  · simp [hi, hp3, hq3]
  · have hle := ends_le_mul hp.ne_zero hq.ne_zero pp pq ppq (by rw [hp3, hq3]; decide)
      (Nat.pos_of_ne_zero hi)
    rw [hp3, hq3] at hle
    omega

private lemma log_ne_of_pq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hp3 : p % 10 = 3) (hq3 : q % 10 = 3) (pp : Pal p) (pq : Pal q) (ppq : Pal (p * q)) :
    Nat.log 10 p ≠ Nat.log 10 q := by
  intro heq
  let k := Nat.log 10 p
  by_cases hk : k = 0
  · have wp := pal_at_log hp.ne_zero pp
    have wq := pal_at_log hq.ne_zero pq
    change _ ∧ _ * 10 ^ k ≤ p ∧ p < _ * 10 ^ k at wp
    rw [← heq] at wq
    change _ ∧ _ * 10 ^ k ≤ q ∧ q < _ * 10 ^ k at wq
    rw [hk, pow_zero, hp3] at wp
    rw [hk, pow_zero, hq3] at wq
    omega
  · have hle := ends_le_mul hp.ne_zero hq.ne_zero pp pq ppq (by rw [hp3, hq3]; decide)
      (Nat.pos_of_ne_zero hk)
    have wp := pal_at_log hp.ne_zero pp
    have wq := pal_at_log hq.ne_zero pq
    rw [hp3] at wp; rw [hq3, ← heq] at wq
    have dp : p / 10 ^ k % 10 = 3 := by rw [Nat.div_eq_of_lt_le wp.2.1 wp.2.2]
    have dq : q / 10 ^ k % 10 = 3 := by rw [Nat.div_eq_of_lt_le wq.2.1 wq.2.2]
    rw [hp3, hq3, dp, dq] at hle
    omega

private lemma prime_three_ge_300 {p : ℕ} (hp : p.Prime) (hp3 : p % 10 = 3) (hgt : 3 < p)
    (pp : Pal p) : 2 ≤ Nat.log 10 p ∧ 300 ≤ p := by
  have hev := prime_log_even hp (by omega) pp
  rw [Nat.even_iff] at hev
  have hpos : 0 < Nat.log 10 p := Nat.log_pos (by decide) (by omega)
  have h2 : 2 ≤ Nat.log 10 p := by omega
  have w := (pal_at_log hp.ne_zero pp).2.1
  rw [hp3] at w
  have h100 : 100 ≤ 10 ^ Nat.log 10 p := by
    calc 100 = 10 ^ 2 := by decide
      _ ≤ 10 ^ Nat.log 10 p := Nat.pow_le_pow_right (by decide) h2
  exact ⟨h2, by nlinarith only [w, h100]⟩

private lemma upq_disjoint {u p q : ℕ} (hu : u ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0)
    (hu1 : u % 10 = 1) (hp3 : p % 10 = 3) (hq3 : q % 10 = 3)
    (pu : Pal u) (ppq : Pal (p * q)) (pupq : Pal (u * (p * q)))
    {i : ℕ} (hi : 0 < i) :
    9 * (u / 10 ^ i % 10) + p * q / 10 ^ i % 10 ≤ 9 := by
  have hpqm : (p * q) % 10 = 9 := by rw [Nat.mul_mod, hp3, hq3]
  have hle := ends_le_mul hu (Nat.mul_ne_zero hp hq) pu ppq pupq (by rw [hu1, hpqm]; decide) hi
  rw [hu1, hpqm] at hle
  omega

private lemma mean_mod_ten {m p q : ℕ} (hm5 : m % 5 = 1) (hp3 : p % 10 = 3) (hq3 : q % 10 = 3) :
    (m * ((p + 1) / 2 * ((q + 1) / 2))) % 10 = 4 ∨
    (m * ((p + 1) / 2 * ((q + 1) / 2))) % 10 = 9 := by
  have h1 : (p + 1) / 2 % 5 = 2 := by omega
  have h2 : (q + 1) / 2 % 5 = 2 := by omega
  have h5 : (m * ((p + 1) / 2 * ((q + 1) / 2))) % 5 = 4 := by
    rw [Nat.mul_mod, Nat.mul_mod ((p + 1) / 2), hm5, h1, h2]
  omega

private lemma list_range_sum (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ j ∈ range n, f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Finset.sum_range_succ, ih]

private lemma inc_window {x k b w : ℕ} (fit : k ≤ b)
    (h : x * 10 ^ k < (w + 1) * 10 ^ b) : (x + 1) * 10 ^ k ≤ (w + 1) * 10 ^ b := by
  obtain ⟨v, hv⟩ := Nat.pow_dvd_pow 10 fit
  rw [hv, Nat.mul_comm (10 ^ k) v, ← Nat.mul_assoc] at h ⊢
  exact Nat.mul_le_mul_right _ (Nat.lt_of_mul_lt_mul_right h)

private lemma half_congr_mod {a k : ℕ} (ha : Odd a) (hk : 1 ≤ k) :
    (a + 1) / 2 % (5 * 10 ^ (k - 1)) = (a % 10 ^ k + 1) / 2 % (5 * 10 ^ (k - 1)) := by
  have hpow : 10 ^ k = 2 * (5 * 10 ^ (k - 1)) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simp only [Nat.succ_sub_one, pow_succ']; ring
  have ho := Nat.odd_iff.mp ha
  have h2 : 2 ∣ 10 ^ k := ⟨5 * 10 ^ (k - 1), hpow⟩
  have hmod2 : a % 10 ^ k % 2 = 1 := by rw [Nat.mod_mod_of_dvd _ h2]; exact ho
  have hdiv : a = 2 * ((5 * 10 ^ (k - 1)) * (a / 10 ^ k)) + a % 10 ^ k := by
    rw [← Nat.mul_assoc, ← hpow]; exact (Nat.div_add_mod a (10 ^ k)).symm
  have hhalf : (a + 1) / 2 = (5 * 10 ^ (k - 1)) * (a / 10 ^ k) + (a % 10 ^ k + 1) / 2 := by
    omega
  rw [hhalf, Nat.mul_add_mod]

private lemma prod_half_mod_one {T : Finset ℕ} {k : ℕ} (hk : 1 ≤ k)
    (hT : ∀ x ∈ T, x % 10 ^ k = 1) :
    (∏ x ∈ T, (x + 1) / 2) % (5 * 10 ^ (k - 1)) = 1 := by
  have hgt : 1 < 5 * 10 ^ (k - 1) := by
    have : 1 ≤ 10 ^ (k - 1) := Nat.one_le_pow _ _ (by decide); omega
  induction T using Finset.induction_on with
  | empty => simp [Nat.mod_eq_of_lt hgt]
  | @insert a s ha ih =>
    have ha1 := hT a (mem_insert_self _ _)
    have hodd : Odd a := by
      rw [Nat.odd_iff]
      have h2 : 2 ∣ 10 ^ k := dvd_trans (by decide : 2 ∣ 10) (dvd_pow_self 10 (by omega))
      rw [← Nat.mod_mod_of_dvd a h2, ha1]
    have ha_mod : (a + 1) / 2 % (5 * 10 ^ (k - 1)) = 1 := by
      rw [half_congr_mod hodd hk, ha1]
      exact Nat.mod_eq_of_lt hgt
    rw [prod_insert ha, Nat.mul_mod, ha_mod, ih (fun x hx => hT x (mem_insert_of_mem hx)),
      one_mul, Nat.mod_eq_of_lt hgt]

end Structure

section OddMean

private lemma odd_mean_digits {S : Finset ℕ} {p q : ℕ}
    (hS : ∀ x ∈ S, x.Prime ∧ x % 10 = 1) (hp : p.Prime) (hq : q.Prime)
    (hp3 : p % 10 = 3) (hq3 : q % 10 = 3)
    (hpal : ∀ d ∈ ((∏ x ∈ S, x) * (p * q)).divisors, Pal d)
    (hM9 : ((∏ x ∈ S, (x + 1) / 2) * ((p + 1) / 2 * ((q + 1) / 2))) % 10 = 9) :
    p % 100 = 13 ∧ q % 100 = 13 ∧
    p / 100 % 10 + q / 100 % 10 ≤ 2 ∧
    (∏ x ∈ S, x) % 1000 = 1 ∧
    (∀ x ∈ S, x % 1000 = 1 ∧ 4 ≤ Nat.log 10 x) ∧
    4 ≤ Nat.log 10 p ∧ 4 ≤ Nat.log 10 q ∧
    (∏ x ∈ S, (x + 1) / 2) % 500 = 1 ∧
    (∏ x ∈ S, x) * (p * q) % 1000 = 100 * (3 * (p / 100 % 10 + q / 100 % 10) + 1) + 69 := by
  let u := ∏ x ∈ S, x
  let m := ∏ x ∈ S, (x + 1) / 2
  have hu0 : u ≠ 0 := prod_ne_zero (fun x hx => (hS x hx).1)
  have hu1 : u % 10 = 1 := prod_mod_ten_eq_one (fun x hx => (hS x hx).2)
  have ht0 : u * (p * q) ≠ 0 := Nat.mul_ne_zero hu0 (Nat.mul_ne_zero hp.ne_zero hq.ne_zero)
  have pu : Pal u := pal_of_dvd ht0 hpal (dvd_mul_right _ _)
  have pp : Pal p := pal_of_dvd ht0 hpal ((dvd_mul_right p q).trans (dvd_mul_left _ _))
  have pq : Pal q := pal_of_dvd ht0 hpal ((dvd_mul_left q p).trans (dvd_mul_left _ _))
  have ppq : Pal (p * q) := pal_of_dvd ht0 hpal (dvd_mul_left _ _)
  have pupq : Pal (u * (p * q)) := pal_of_dvd ht0 hpal dvd_rfl
  have hoddM : Odd (m * ((p + 1) / 2 * ((q + 1) / 2))) := by
    rw [Nat.odd_iff]; change (∏ x ∈ S, (x + 1) / 2) * ((p + 1) / 2 * ((q + 1) / 2)) % 2 = 1; omega
  have hoddP : Odd ((p + 1) / 2) := hoddM.of_dvd_nat ((dvd_mul_right _ _).trans (dvd_mul_left _ _))
  have hoddQ : Odd ((q + 1) / 2) := hoddM.of_dvd_nat ((dvd_mul_left _ _).trans (dvd_mul_left _ _))
  have hp1_odd : (p / 10 % 10) % 2 = 1 := by have := Nat.odd_iff.mp hoddP; omega
  have hq1_odd : (q / 10 % 10) % 2 = 1 := by have := Nat.odd_iff.mp hoddQ; omega
  have hcf1 := carry_free_mul hp.ne_zero hq.ne_zero pp pq ppq (by rw [hp3, hq3]; decide) 1
  have hcf2 := carry_free_mul hp.ne_zero hq.ne_zero pp pq ppq (by rw [hp3, hq3]; decide) 2
  have hanti1 : antidiagonal 1 = {(0, 1), (1, 0)} := by decide
  have hanti2 : antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
  rw [hanti1, sum_pair (by decide)] at hcf1
  simp only [pow_zero, pow_one, Nat.div_one, hp3, hq3] at hcf1
  have hp1 : p / 10 % 10 = 1 := by omega
  have hq1 : q / 10 % 10 = 1 := by omega
  have hp100 : p % 100 = 13 := by omega
  have hq100 : q % 100 = 13 := by omega
  rw [hanti2, sum_insert (by decide), sum_pair (by decide)] at hcf2
  simp only [pow_zero, pow_one, Nat.div_one, hp3, hq3, hp1, hq1,
    show (10 : ℕ) ^ 2 = 100 by decide] at hcf2
  have hsle : p / 100 % 10 + q / 100 % 10 ≤ 2 := by omega
  have hd1u : u / 10 % 10 = 0 := by
    have h := upq_disjoint hu0 hp.ne_zero hq.ne_zero hu1 hp3 hq3 pu ppq pupq (i := 1) (by decide)
    rw [pow_one] at h; omega
  have hd2u : u / 100 % 10 = 0 := by
    have h := upq_disjoint hu0 hp.ne_zero hq.ne_zero hu1 hp3 hq3 pu ppq pupq (i := 2) (by decide)
    rw [show (10 : ℕ) ^ 2 = 100 by decide] at h; omega
  have hu1000 : u % 1000 = 1 := by omega
  have hS1000 : ∀ x ∈ S, x % 1000 = 1 ∧ 4 ≤ Nat.log 10 x := by
    intro x hx
    let y := ∏ z ∈ S.erase x, z
    have hxy : x * y = u := Finset.mul_prod_erase S id hx
    have hy0 : y ≠ 0 := prod_ne_zero (fun z hz => (hS z (mem_of_mem_erase hz)).1)
    have hym : y % 10 = 1 := prod_mod_ten_eq_one (fun z hz => (hS z (mem_of_mem_erase hz)).2)
    have hx1 := hS x hx
    have px := pal_of_dvd ht0 hpal ((hxy ▸ dvd_mul_right x y).trans (dvd_mul_right _ _))
    have py := pal_of_dvd ht0 hpal ((hxy ▸ dvd_mul_left y x).trans (dvd_mul_right _ _))
    have e1 := ends_le_mul hx1.1.ne_zero hy0 px py (hxy ▸ pu) (by rw [hx1.2, hym]; decide) (i := 1) (by decide)
    have e2 := ends_le_mul hx1.1.ne_zero hy0 px py (hxy ▸ pu) (by rw [hx1.2, hym]; decide) (i := 2) (by decide)
    rw [hx1.2, hym, hxy, pow_one, hd1u] at e1
    rw [hx1.2, hym, hxy, show (10 : ℕ) ^ 2 = 100 by decide, hd2u] at e2
    have hx1000 : x % 1000 = 1 := by omega
    have hne11 : x ≠ 11 := by omega
    have hev := prime_log_even hx1.1 hne11 px
    have hge3 : 3 ≤ Nat.log 10 x := Nat.le_log_of_pow_le (by decide) (by
      have := hx1.1.two_le; omega)
    rw [Nat.even_iff] at hev
    exact ⟨hx1000, by omega⟩
  have hlogp : 4 ≤ Nat.log 10 p := by
    have hev := prime_log_even hp (by omega) pp
    rw [Nat.even_iff] at hev
    by_contra! hlt
    have h2 : Nat.log 10 p = 0 ∨ Nat.log 10 p = 2 := by omega
    rcases h2 with h0 | h2
    · have w := pal_at_log hp.ne_zero pp; rw [h0, pow_zero, hp3] at w; omega
    · have w := pal_at_log hp.ne_zero pp; rw [h2, show (10 : ℕ) ^ 2 = 100 by decide, hp3] at w
      have : p / 100 % 10 = 3 := by omega
      omega
  have hlogq : 4 ≤ Nat.log 10 q := by
    have hev := prime_log_even hq (by omega) pq
    rw [Nat.even_iff] at hev
    by_contra! hlt
    have h2 : Nat.log 10 q = 0 ∨ Nat.log 10 q = 2 := by omega
    rcases h2 with h0 | h2
    · have w := pal_at_log hq.ne_zero pq; rw [h0, pow_zero, hq3] at w; omega
    · have w := pal_at_log hq.ne_zero pq; rw [h2, show (10 : ℕ) ^ 2 = 100 by decide, hq3] at w
      have : q / 100 % 10 = 3 := by omega
      omega
  have hm500 : m % 500 = 1 :=
    prod_half_mod_one (k := 3) (by decide) (fun x hx => (hS1000 x hx).1)
  have hupq1000 : u * (p * q) % 1000 = 100 * (3 * (p / 100 % 10 + q / 100 % 10) + 1) + 69 := by
    have hpq1000 : (p * q) % 1000 = 100 * (3 * (p / 100 % 10 + q / 100 % 10) + 1) + 69 := by
      have hpq10 : (p * q) % 10 = 9 := by rw [Nat.mul_mod, hp3, hq3]
      omega
    rw [Nat.mul_mod, hu1000, hpq1000, one_mul, Nat.mod_eq_of_lt (by omega)]
  exact ⟨hp100, hq100, hsle, hu1000, hS1000, hlogp, hlogq, hm500, hupq1000⟩

private lemma odd_mean_mantissa {S : Finset ℕ} {p q : ℕ}
    (hS : ∀ x ∈ S, x.Prime ∧ x % 10 = 1) (hp : p.Prime) (hq : q.Prime)
    (hp3 : p % 10 = 3) (hq3 : q % 10 = 3)
    (hbin : ∀ i, (∏ x ∈ S, x) / 10 ^ i % 10 ≤ 1)
    (hpal : ∀ d ∈ ((∏ x ∈ S, x) * (p * q)).divisors, Pal d)
    (hMpal : Pal ((∏ x ∈ S, (x + 1) / 2) * ((p + 1) / 2 * ((q + 1) / 2))))
    (hM9 : ((∏ x ∈ S, (x + 1) / 2) * ((p + 1) / 2 * ((q + 1) / 2))) % 10 = 9) :
    let s := p / 100 % 10 + q / 100 % 10
    ∃ e T : ℕ,
      ((s = 0 ∧ (T = 940 ∨ T = 945)) ∨ (s = 1 ∧ (T = 993 ∨ T = 998)) ∨
       (s = 2 ∧ (T = 942 ∨ T = 947))) ∧
      T * 10000 * 2 ^ (S.card + 2) < (962 + 3 * s) * 10002 * 10 ^ e ∧
      (961 + 3 * s) * 10 ^ e < (T + 1) * 2 ^ (S.card + 2) := by
  let u := ∏ x ∈ S, x
  let m := ∏ x ∈ S, (x + 1) / 2
  let M := m * ((p + 1) / 2 * ((q + 1) / 2))
  let s := p / 100 % 10 + q / 100 % 10
  obtain ⟨hp100, hq100, hsle, hu1000, hS1000, hlogp, hlogq, hm500, hupq1000⟩ :=
    odd_mean_digits hS hp hq hp3 hq3 hpal hM9
  have hu0 : u ≠ 0 := prod_ne_zero (fun x hx => (hS x hx).1)
  have ht0 : u * (p * q) ≠ 0 := Nat.mul_ne_zero hu0 (Nat.mul_ne_zero hp.ne_zero hq.ne_zero)
  have hM0 : M ≠ 0 := by intro h; change M % 10 = 9 at hM9; omega
  have hpow2M : 2 ^ (S.card + 2) * M = (∏ x ∈ S, (x + 1)) * ((p + 1) * (q + 1)) := by
    have hm2 := two_pow_mul_m (fun x hx => (hS x hx).2)
    have hp2 : 2 * ((p + 1) / 2) = p + 1 := by omega
    have hq2 : 2 * ((q + 1) / 2) = q + 1 := by omega
    calc
      2 ^ (S.card + 2) * M = (2 ^ S.card * m) * ((2 * ((p + 1) / 2)) * (2 * ((q + 1) / 2))) := by
        rw [pow_add]; ring
      _ = (∏ x ∈ S, (x + 1)) * ((p + 1) * (q + 1)) := by rw [hm2, hp2, hq2]
  have hboost_u : 100000 * (∏ x ∈ S, (x + 1)) ≤ 100012 * u := by
    have hinj := log_inj_on_S ht0 hS (dvd_mul_right _ _) hpal hbin
    simpa only [show (10 : ℕ) * 10 ^ 4 = 100000 by decide] using
      prod_succ_le_of_log_ge (a := 4) (by decide) (fun x hx => (hS x hx).1.ne_zero)
        hinj (fun x hx => (hS1000 x hx).2)
  have hp_ge : 30000 ≤ p := by
    have w := (pal_at_log hp.ne_zero (pal_of_dvd ht0 hpal ((dvd_mul_right p q).trans (dvd_mul_left _ _)))).2.1
    rw [hp3] at w
    have h4 : 10 ^ 4 ≤ 10 ^ Nat.log 10 p := Nat.pow_le_pow_right (by decide) hlogp
    nlinarith only [w, h4]
  have hq_ge : 30000 ≤ q := by
    have w := (pal_at_log hq.ne_zero (pal_of_dvd ht0 hpal ((dvd_mul_left q p).trans (dvd_mul_left _ _)))).2.1
    rw [hq3] at w
    have h4 : 10 ^ 4 ≤ 10 ^ Nat.log 10 q := Nat.pow_le_pow_right (by decide) hlogq
    nlinarith only [w, h4]
  have hboost : 10000 * (2 ^ (S.card + 2) * M) ≤ 10002 * (u * (p * q)) := by
    rw [hpow2M]
    have hp1 : 30000 * (p + 1) ≤ 30001 * p := by omega
    have hq1 : 30000 * (q + 1) ≤ 30001 * q := by omega
    have h1 := Nat.mul_le_mul hboost_u (Nat.mul_le_mul hp1 hq1)
    have h2 : 100012 * 30001 * 30001 ≤ 10002 * 10000 * 900000000 := by decide
    have h3 : (100000 * 30000 * 30000) * ((∏ x ∈ S, (x + 1)) * ((p + 1) * (q + 1))) ≤
        (100012 * 30001 * 30001) * (u * (p * q)) := by linarith only [h1]
    have h4 : (100012 * 30001 * 30001) * (u * (p * q)) ≤
        (10002 * 10000 * 900000000) * (u * (p * q)) := Nat.mul_le_mul_right _ h2
    have h5 := h3.trans h4
    omega
  have hlo_M : u * (p * q) ≤ 2 ^ (S.card + 2) * M := by
    rw [hpow2M]
    have hu_le : u ≤ ∏ x ∈ S, (x + 1) := prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.le_succ _)
    exact Nat.mul_le_mul hu_le (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _))
  let rev := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun h f n => n % 10 * 10 ^ h + f (n / 10))
  have rz : ∀ n, rev 0 n = 0 := fun _ => rfl
  have rs : ∀ h n, rev (h + 1) n = n % 10 * 10 ^ h + rev h (n / 10) := fun _ _ => rfl
  have hw_upq := high_window rev rz rs ht0 (pal_of_dvd ht0 hpal dvd_rfl) rfl 2
  have hw_M := high_window rev rz rs hM0 hMpal rfl 2
  have hrev_upq : rev 3 (u * (p * q)) = 961 + 3 * s := by
    rw [← rev_mod rev rz rs 3, show (10 : ℕ) ^ 3 = 1000 by decide]
    rw [show u * (p * q) % 1000 = 100 * (3 * s + 1) + 69 from hupq1000]
    have : s = 0 ∨ s = 1 ∨ s = 2 := by omega
    rcases this with hs | hs | hs <;> rw [hs] <;> decide
  change rev 3 (u * (p * q)) * _ ≤ _ ∧ _ < (rev 3 (u * (p * q)) + 1) * _ at hw_upq
  rw [hrev_upq] at hw_upq
  have hM500 : M % 500 = (49 + 350 * s) % 500 := by
    have hpa : (p + 1) / 2 % 500 = 50 * (p / 100 % 10) + 7 := by omega
    have hqa : (q + 1) / 2 % 500 = 50 * (q / 100 % 10) + 7 := by omega
    change (m * ((p + 1) / 2 * ((q + 1) / 2))) % 500 = _
    rw [Nat.mul_mod, Nat.mul_mod ((p + 1) / 2), hm500, hpa, hqa]
    have : (50 * (p / 100 % 10) + 7) * (50 * (q / 100 % 10) + 7) =
        2500 * ((p / 100 % 10) * (q / 100 % 10)) + (49 + 350 * s) := by unfold s; ring
    rw [one_mul, Nat.mod_mod, this]
    omega
  have hM1000 : M % 1000 = (49 + 350 * s) % 500 ∨ M % 1000 = (49 + 350 * s) % 500 + 500 := by
    omega
  let T := rev 3 M
  have hT_cases : (s = 0 ∧ (T = 940 ∨ T = 945)) ∨ (s = 1 ∧ (T = 993 ∨ T = 998)) ∨
      (s = 2 ∧ (T = 942 ∨ T = 947)) := by
    have hrm : T = rev 3 (M % 1000) := (rev_mod rev rz rs 3 M).symm
    rw [hrm]
    have : s = 0 ∨ s = 1 ∨ s = 2 := by omega
    rcases this with hs | hs | hs <;> rw [hs] at hM1000 ⊢ <;>
      rcases hM1000 with hM' | hM' <;> rw [hM'] <;> decide
  have hlog_le : Nat.log 10 M ≤ Nat.log 10 (u * (p * q)) := by
    apply Nat.log_mono_right
    have h2ge4 : 4 ≤ 2 ^ (S.card + 2) := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ (S.card + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    nlinarith only [hboost, h2ge4]
  let e := Nat.log 10 (u * (p * q)) - Nat.log 10 M
  have heq : Nat.log 10 (u * (p * q)) = Nat.log 10 M + e := by omega
  have hpow_eq : 10 ^ Nat.log 10 (u * (p * q)) = 10 ^ Nat.log 10 M * 10 ^ e := by
    rw [heq, pow_add]
  refine ⟨e, T, hT_cases, ?_, ?_⟩
  · change T * 10000 * 2 ^ (S.card + 2) < (962 + 3 * s) * 10002 * 10 ^ e
    apply Nat.lt_of_mul_lt_mul_right (a := 10 ^ Nat.log 10 M)
    have h1 : T * 10 ^ Nat.log 10 M ≤ M * 100 := hw_M.1
    have h2 : u * (p * q) * 100 < (962 + 3 * s) * (10 ^ Nat.log 10 M * 10 ^ e) := by
      rw [← hpow_eq]
      have : 961 + 3 * s + 1 = 962 + 3 * s := by omega
      simpa only [this, show (10 : ℕ) ^ 2 = 100 by decide] using hw_upq.2
    have h3 : T * 10000 * 2 ^ (S.card + 2) * 10 ^ Nat.log 10 M ≤
        10000 * (2 ^ (S.card + 2) * M) * 100 := by
      have := Nat.mul_le_mul_left (10000 * 2 ^ (S.card + 2)) h1
      linarith only [this]
    have h4 : 10000 * (2 ^ (S.card + 2) * M) * 100 ≤ 10002 * (u * (p * q) * 100) := by
      have := Nat.mul_le_mul_right 100 hboost
      linarith only [this]
    have h5 : 10002 * (u * (p * q) * 100) <
        10002 * ((962 + 3 * s) * (10 ^ Nat.log 10 M * 10 ^ e)) :=
      Nat.mul_lt_mul_of_pos_left h2 (by decide)
    linarith only [h3, h4, h5]
  · change (961 + 3 * s) * 10 ^ e < (T + 1) * 2 ^ (S.card + 2)
    apply Nat.lt_of_mul_lt_mul_right (a := 10 ^ Nat.log 10 M)
    have h1 : (961 + 3 * s) * (10 ^ Nat.log 10 M * 10 ^ e) ≤ u * (p * q) * 100 := by
      rw [← hpow_eq]; exact hw_upq.1
    have h2 : M * 100 < (T + 1) * 10 ^ Nat.log 10 M := hw_M.2
    have h3 : u * (p * q) * 100 ≤ 2 ^ (S.card + 2) * (M * 100) := by
      have := Nat.mul_le_mul_right 100 hlo_M
      linarith only [this]
    have h4 : 2 ^ (S.card + 2) * (M * 100) < 2 ^ (S.card + 2) * ((T + 1) * 10 ^ Nat.log 10 M) :=
      Nat.mul_lt_mul_of_pos_left h2 (by positivity)
    linarith only [h1, h3, h4]

set_option maxHeartbeats 1500000 in
private lemma odd_mean_ge_277 :
    ∀ r : Fin 277, 2 ≤ r.val →
    let p2 := 2 ^ (r.val + 2)
    let e := Nat.log 10 p2
    ∀ s ∈ ([0, 1, 2] : List ℕ),
    ∀ T ∈ (if s = 0 then [940, 945] else if s = 1 then [993, 998] else [942, 947]),
    ∀ de ∈ ([0, 1] : List ℕ),
      ¬ (T * 10000 * p2 < (962 + 3 * s) * 10002 * 10 ^ (e + de) ∧
         (961 + 3 * s) * 10 ^ (e + de) < (T + 1) * p2) := by
  decide +kernel

private lemma odd_mean_card_ge_277 {r s e T : ℕ} (hr : 2 ≤ r)
    (hT : (s = 0 ∧ (T = 940 ∨ T = 945)) ∨ (s = 1 ∧ (T = 993 ∨ T = 998)) ∨
          (s = 2 ∧ (T = 942 ∨ T = 947)))
    (h1 : T * 10000 * 2 ^ (r + 2) < (962 + 3 * s) * 10002 * 10 ^ e)
    (h2 : (961 + 3 * s) * 10 ^ e < (T + 1) * 2 ^ (r + 2)) :
    277 ≤ r := by
  by_contra! hlt
  have hT_bd : 940 ≤ T ∧ T ≤ 998 ∧ s ≤ 2 := by
    rcases hT with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> omega
  let p2 := 2 ^ (r + 2)
  change T * 10000 * p2 < (962 + 3 * s) * 10002 * 10 ^ e at h1
  change (961 + 3 * s) * 10 ^ e < (T + 1) * p2 at h2
  have hp2 : 0 < p2 := by positivity
  have he_lo : Nat.log 10 p2 ≤ e := by
    by_contra! hle
    have hpow : 10 ^ (e + 1) ≤ 10 ^ Nat.log 10 p2 := Nat.pow_le_pow_right (by decide) hle
    have hlog := Nat.pow_log_le_self 10 hp2.ne'
    have h10 : 10 * 10 ^ e ≤ p2 := by rw [← pow_succ']; exact hpow.trans hlog
    nlinarith only [h1, h10, hT_bd]
  have he_hi : e ≤ Nat.log 10 p2 + 1 := by
    by_contra! hgt
    have hpow : 10 ^ (Nat.log 10 p2 + 2) ≤ 10 ^ e := Nat.pow_le_pow_right (by decide) hgt
    have hlog := Nat.lt_pow_succ_log_self (by decide : 1 < 10) p2
    have h10 : 10 * p2 < 10 ^ e := by
      have hpow2 : 10 * 10 ^ (Nat.log 10 p2 + 1) = 10 ^ (Nat.log 10 p2 + 2) := by
        rw [pow_add, pow_succ]; ring
      omega
    nlinarith only [h2, h10, hT_bd]
  let de := e - Nat.log 10 p2
  have hde : de = 0 ∨ de = 1 := by omega
  have heq : Nat.log 10 p2 + de = e := by omega
  have hbad := odd_mean_ge_277 ⟨r, hlt⟩ hr s (by rcases hT with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide)
    T (by rcases hT with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> decide)
    de (by rcases hde with h | h <;> simp [h])
  rw [heq] at hbad
  exact hbad ⟨h1, h2⟩

end OddMean

section PrefixEngine

private lemma short_bin_prime {x : ℕ} (hx : x.Prime) (hx1 : x % 10 = 1) (px : Pal x)
    (hbin : ∀ i, x / 10 ^ i % 10 ≤ 1) (hlt : x < 10000) : x = 11 ∨ x = 101 := by
  by_cases h11 : x = 11
  · exact Or.inl h11
  right
  have hev := prime_log_even hx h11 px
  rw [Nat.even_iff] at hev
  have hge1 : 1 ≤ Nat.log 10 x := Nat.log_pos (by decide) (by have := hx.two_le; omega)
  have hlt4 : Nat.log 10 x < 4 := Nat.log_lt_of_lt_pow hx.ne_zero hlt
  have hlog2 : Nat.log 10 x = 2 := by omega
  have w := pal_at_log hx.ne_zero px
  rw [hlog2, hx1, show (10 : ℕ) ^ 2 = 100 by decide] at w
  have hd1 := hbin 1
  rw [pow_one] at hd1
  have h111 : ¬ Nat.Prime 111 := by decide
  have : x = 101 ∨ x = 111 := by omega
  rcases this with rfl | rfl
  · rfl
  · exact (h111 hx).elim

private lemma factor_window_bin {x k : ℕ} (hx : x.Prime) (hx1 : x % 10 = 1) (px : Pal x)
    (hbin : ∀ i, x / 10 ^ i % 10 ≤ 1) (hk2 : 2 ≤ k) (hk4 : k ≤ 4) :
    let rev := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun h f n => n % 10 * 10 ^ h + f (n / 10))
    let D := 10 ^ (k - 1)
    let v := x % 10 ^ k
    let a := rev k v
    let opts := (a, a + 1) ::
      (if v = 11 then [(12 * (D / 10), 12 * (D / 10))]
       else if v = 101 ∧ 3 ≤ k then [(102 * (D / 100), 102 * (D / 100))] else [])
    ∃ X ∈ opts, X.1 * 10 ^ Nat.log 10 x ≤ (x + 1) * D ∧ (x + 1) * D ≤ X.2 * 10 ^ Nat.log 10 x := by
  let rev := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun h f n => n % 10 * 10 ^ h + f (n / 10))
  have rz : ∀ n, rev 0 n = 0 := fun _ => rfl
  have rs : ∀ h n, rev (h + 1) n = n % 10 * 10 ^ h + rev h (n / 10) := fun _ _ => rfl
  let D := 10 ^ (k - 1)
  let v := x % 10 ^ k
  let a := rev k v
  have hk_eq : k - 1 + 1 = k := by omega
  by_cases hlt : x < 10 ^ k
  · have hlt4 : x < 10000 := hlt.trans_le (Nat.pow_le_pow_right (by decide) hk4)
    rcases short_bin_prime hx hx1 px hbin hlt4 with rfl | rfl
    · refine ⟨(12 * (D / 10), 12 * (D / 10)), ?_, ?_, ?_⟩
      · apply List.mem_cons_of_mem; simp [D, Nat.mod_eq_of_lt hlt]
      · have hlog : Nat.log 10 11 = 1 := by decide
        have h10D : 10 * (D / 10) = D := Nat.mul_div_cancel' (dvd_pow_self 10 (by omega))
        change 12 * (D / 10) * 10 ^ Nat.log 10 11 ≤ 12 * D
        rw [hlog, pow_one]; linarith only [h10D]
      · have hlog : Nat.log 10 11 = 1 := by decide
        have h10D : 10 * (D / 10) = D := Nat.mul_div_cancel' (dvd_pow_self 10 (by omega))
        change 12 * D ≤ 12 * (D / 10) * 10 ^ Nat.log 10 11
        rw [hlog, pow_one]; linarith only [h10D]
    · have hk3 : 3 ≤ k := by
        by_contra! h
        have hk2' : k = 2 := by omega
        rw [hk2'] at hlt; omega
      refine ⟨(102 * (D / 100), 102 * (D / 100)), ?_, ?_, ?_⟩
      · apply List.mem_cons_of_mem; simp [D, Nat.mod_eq_of_lt hlt, hk3]
      · have hlog : Nat.log 10 101 = 2 := by decide
        have h100D : 100 * (D / 100) = D :=
          Nat.mul_div_cancel' (show 10 ^ 2 ∣ 10 ^ (k - 1) from Nat.pow_dvd_pow 10 (by omega))
        change 102 * (D / 100) * 10 ^ Nat.log 10 101 ≤ 102 * D
        rw [hlog, show (10 : ℕ) ^ 2 = 100 by decide]; linarith only [h100D]
      · have hlog : Nat.log 10 101 = 2 := by decide
        have h100D : 100 * (D / 100) = D :=
          Nat.mul_div_cancel' (show 10 ^ 2 ∣ 10 ^ (k - 1) from Nat.pow_dvd_pow 10 (by omega))
        change 102 * D ≤ 102 * (D / 100) * 10 ^ Nat.log 10 101
        rw [hlog, show (10 : ℕ) ^ 2 = 100 by decide]; linarith only [h100D]
  · have hw := high_window rev rz rs hx.ne_zero px rfl (k - 1)
    rw [hk_eq, ← rev_mod rev rz rs k x] at hw
    have hfit : k - 1 ≤ Nat.log 10 x :=
      le_trans (by omega) (Nat.le_log_of_pow_le (by decide) (not_lt.mp hlt))
    exact ⟨(a, a + 1), List.mem_cons_self, hw.1.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)), inc_window hfit hw.2⟩

private lemma factor_window_p3 {p k : ℕ} (hp : p.Prime) (hp3 : p % 10 = 3) (hgt : 3 < p)
    (pp : Pal p) (hk : 2 ≤ k) :
    let rev := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun h f n => n % 10 * 10 ^ h + f (n / 10))
    let D := 10 ^ (k - 1)
    let v := p % 10 ^ k
    let a := rev k v
    let L := Nat.log 10 v
    let opts := (a, a + 1) ::
      (if 100 ≤ v ∧ v < 10 * D ∧ L % 2 = 0 ∧ v % 3 ≠ 0 ∧ a * 10 ^ L = v * D
       then [((v + 1) * (D / 10 ^ L), (v + 1) * (D / 10 ^ L))] else [])
    ∃ X ∈ opts, X.1 * 10 ^ Nat.log 10 p ≤ (p + 1) * D ∧ (p + 1) * D ≤ X.2 * 10 ^ Nat.log 10 p := by
  let rev := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun h f n => n % 10 * 10 ^ h + f (n / 10))
  have rz : ∀ n, rev 0 n = 0 := fun _ => rfl
  have rs : ∀ h n, rev (h + 1) n = n % 10 * 10 ^ h + rev h (n / 10) := fun _ _ => rfl
  let D := 10 ^ (k - 1)
  let v := p % 10 ^ k
  let a := rev k v
  let L := Nat.log 10 v
  have hk_eq : k - 1 + 1 = k := by omega
  have h10D : 10 * D = 10 ^ k := by rw [← pow_succ', hk_eq]
  have hw := high_window rev rz rs hp.ne_zero pp rfl (k - 1)
  rw [hk_eq, ← rev_mod rev rz rs k p] at hw
  by_cases hlt : p < 10 ^ k
  · have hv : v = p := Nat.mod_eq_of_lt hlt
    have hL : L = Nat.log 10 p := by dsimp only [L]; rw [hv]
    have hge100 : 100 ≤ p := by have := (prime_three_ge_300 hp hp3 hgt pp).2; omega
    have hev := prime_log_even hp (by omega) pp
    rw [Nat.even_iff] at hev
    have h3 : p % 3 ≠ 0 := by
      intro h0
      have hd : 3 ∣ p := Nat.dvd_iff_mod_eq_zero.mpr h0
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp hd
      omega
    have hLle : Nat.log 10 p ≤ k - 1 := by
      have := Nat.log_lt_of_lt_pow hp.ne_zero hlt; omega
    have hdv : 10 ^ Nat.log 10 p ∣ D := Nat.pow_dvd_pow 10 hLle
    have hmul : (D / 10 ^ Nat.log 10 p) * 10 ^ Nat.log 10 p = D := Nat.div_mul_cancel hdv
    have heq_a : a * 10 ^ Nat.log 10 p = p * D := by
      apply le_antisymm hw.1
      have hlt' : p * (D / 10 ^ Nat.log 10 p) < a + 1 := by
        apply Nat.lt_of_mul_lt_mul_right (a := 10 ^ Nat.log 10 p)
        rw [Nat.mul_assoc, hmul]; exact hw.2
      have hle' := Nat.mul_le_mul_right (10 ^ Nat.log 10 p) (show p * (D / 10 ^ Nat.log 10 p) ≤ a by omega)
      rwa [Nat.mul_assoc, hmul] at hle'
    have hcond : 100 ≤ v ∧ v < 10 * D ∧ L % 2 = 0 ∧ v % 3 ≠ 0 ∧ a * 10 ^ L = v * D := by
      rw [hv, hL, h10D]; exact ⟨hge100, hlt, hev, h3, heq_a⟩
    refine ⟨((v + 1) * (D / 10 ^ L), (v + 1) * (D / 10 ^ L)), ?_, ?_, ?_⟩
    · apply List.mem_cons_of_mem
      rw [if_pos hcond]
      exact List.mem_singleton_self _
    · rw [hv, hL, Nat.mul_assoc, hmul]
    · rw [hv, hL, Nat.mul_assoc, hmul]
  · have hfit : k - 1 ≤ Nat.log 10 p :=
      le_trans (by omega) (Nat.le_log_of_pow_le (by decide) (not_lt.mp hlt))
    exact ⟨(a, a + 1), List.mem_cons_self, hw.1.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)), inc_window hfit hw.2⟩

private lemma singleton_or_empty_window {T S : Finset ℕ} {t k : ℕ} (ht : t ≠ 0)
    (hS : ∀ x ∈ S, x.Prime ∧ x % 10 = 1) (hsub : T ⊆ S) (hcard : T.card ≤ 1)
    (hdvd : (∏ x ∈ S, x) ∣ t) (hpal : ∀ d ∈ t.divisors, Pal d)
    (hbin : ∀ i, (∏ x ∈ S, x) / 10 ^ i % 10 ≤ 1) (hk2 : 2 ≤ k) (hk4 : k ≤ 4)
    (hfilt : ∀ x ∈ T, x % 10 ^ k ∈ (List.range (10 ^ k))) :
    let rev := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun h f n => n % 10 * 10 ^ h + f (n / 10))
    let D := 10 ^ (k - 1)
    let opts := fun v : ℕ =>
      let a := rev k v
      (a, a + 1) ::
        (if v = 11 then [(12 * (D / 10), 12 * (D / 10))]
         else if v = 101 ∧ 3 ≤ k then [(102 * (D / 100), 102 * (D / 100))] else [])
    ∃ v lo hi : ℕ,
      ((v = 1 ∧ lo = D ∧ hi = D) ∨ (∃ x ∈ T, v = x % 10 ^ k ∧ (lo, hi) ∈ opts v)) ∧
      (∏ x ∈ T, x) % 10 ^ k = v % 10 ^ k ∧
      (∏ x ∈ T, (x + 1) / 2) % (5 * D) = (v + 1) / 2 % (5 * D) ∧
      lo * 10 ^ (∑ x ∈ T, Nat.log 10 x) ≤ (∏ x ∈ T, (x + 1)) * D ∧
      (∏ x ∈ T, (x + 1)) * D ≤ hi * 10 ^ (∑ x ∈ T, Nat.log 10 x) := by
  let rev := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun h f n => n % 10 * 10 ^ h + f (n / 10))
  let D := 10 ^ (k - 1)
  have _ := hfilt
  rcases Finset.card_le_one_iff_subset_singleton.mp hcard with ⟨y, hy⟩
  by_cases hne : T.Nonempty
  · obtain ⟨x, hx⟩ := hne
    have hTeq : T = {x} := by
      ext z; constructor
      · intro hz; have h1 := hy hx; have h2 := hy hz; simp at h1 h2; simp [h1, h2]
      · intro hz; simp at hz; rwa [hz]
    subst hTeq
    have hxS : x ∈ S := hsub (mem_singleton_self x)
    have hx1 := hS x hxS
    have hxdvd : x ∣ t := (Finset.dvd_prod_of_mem id hxS).trans hdvd
    have px := pal_of_dvd ht hpal hxdvd
    have hbinx := prime_binary_of_u ht hS hdvd hpal hbin hxS
    obtain ⟨⟨lo, hi⟩, hmem, hlo, hhi⟩ := factor_window_bin hx1.1 hx1.2 px hbinx hk2 hk4
    have hodd : Odd x := Nat.odd_iff.mpr (by omega)
    refine ⟨x % 10 ^ k, lo, hi, Or.inr ⟨x, mem_singleton_self x, rfl, hmem⟩, ?_, ?_, ?_, ?_⟩
    · simp
    · simp only [prod_singleton]
      exact half_congr_mod hodd (by omega)
    · simpa only [prod_singleton, sum_singleton] using hlo
    · simpa only [prod_singleton, sum_singleton] using hhi
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    refine ⟨1, D, D, Or.inl ⟨rfl, rfl, rfl⟩, by simp, by simp, by simp [D], by simp [D]⟩

private lemma u_decomp_k4 {S : Finset ℕ} {t k : ℕ} (ht : t ≠ 0)
    (hS : ∀ x ∈ S, x.Prime ∧ x % 10 = 1) (hdvd : (∏ x ∈ S, x) ∣ t)
    (hpal : ∀ d ∈ t.divisors, Pal d) (hbin : ∀ i, (∏ x ∈ S, x) / 10 ^ i % 10 ≤ 1)
    (hk2 : 2 ≤ k) (hk4 : k ≤ 4) :
    let rev := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun h f n => n % 10 * 10 ^ h + f (n / 10))
    let D := 10 ^ (k - 1)
    let opts := fun v : ℕ =>
      let a := rev k v
      (a, a + 1) ::
        (if v = 11 then [(12 * (D / 10), 12 * (D / 10))]
         else if v = 101 ∧ 3 ≤ k then [(102 * (D / 100), 102 * (D / 100))] else [])
    let l1 := (1, D, D) :: ((if 3 ≤ k then [0, 1] else [0]).flatMap fun d2 =>
      (if 4 ≤ k then [0, 1] else [0]).flatMap fun d3 =>
        let v := 11 + 100 * d2 + 1000 * d3
        (opts v).map fun X => (v, X.1, X.2))
    let l2 := (1, D, D) :: (if 3 ≤ k then
      ((if 4 ≤ k then [0, 1] else [0]).flatMap fun d3 =>
        let v := 101 + 1000 * d3
        (opts v).map fun X => (v, X.1, X.2)) else [])
    let l3 := (1, D, D) :: (if 4 ≤ k then (opts 1001).map fun X => (1001, X.1, X.2) else [])
    ∃ t1 ∈ l1, ∃ t2 ∈ l2, ∃ t3 ∈ l3,
      (∏ x ∈ S, x) % 10 ^ k = (t1.1 * t2.1 * t3.1) % 10 ^ k ∧
      (∏ x ∈ S, (x + 1) / 2) % (5 * D) =
        ((t1.1 + 1) / 2 * ((t2.1 + 1) / 2) * ((t3.1 + 1) / 2)) % (5 * D) ∧
      (t1.2.1 * t2.2.1 * t3.2.1) * 10 ^ Nat.log 10 (∏ x ∈ S, x) ≤ (∏ x ∈ S, (x + 1)) * D ^ 3 ∧
      100 * D ^ 2 * ((∏ x ∈ S, (x + 1)) * D ^ 3) ≤
        (t1.2.2 * t2.2.2 * t3.2.2) * (D + 1) * (100 * D + 12) * 10 ^ Nat.log 10 (∏ x ∈ S, x) := by
  let rev := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun h f n => n % 10 * 10 ^ h + f (n / 10))
  have rz : ∀ n, rev 0 n = 0 := fun _ => rfl
  have rs : ∀ h n, rev (h + 1) n = n % 10 * 10 ^ h + rev h (n / 10) := fun _ _ => rfl
  let D := 10 ^ (k - 1)
  let S_tr := S.filter (fun x => x % 10 ^ k = 1)
  let S_nt := S.filter (fun x => x % 10 ^ k ≠ 1)
  let S1 := S_nt.filter (fun x => x / 10 % 10 = 1)
  let S2 := (S_nt \ S1).filter (fun x => x / 100 % 10 = 1)
  let S3 := (S_nt \ (S1 ∪ S2)).filter (fun x => x / 1000 % 10 = 1)
  have hS1_sub : S1 ⊆ S := (filter_subset _ _).trans (filter_subset _ _)
  have hS2_sub : S2 ⊆ S := ((filter_subset _ _).trans sdiff_subset).trans (filter_subset _ _)
  have hS3_sub : S3 ⊆ S := ((filter_subset _ _).trans sdiff_subset).trans (filter_subset _ _)
  have hStr_sub : S_tr ⊆ S := filter_subset _ _
  have hS1_card : S1.card ≤ 1 := by
    have hsub : S1 ⊆ S.filter (fun x => x / 10 ^ 1 % 10 = 1) := by
      intro x hx; simp only [S1, S_nt, mem_filter, pow_one] at hx ⊢; exact ⟨hx.1.1, hx.2⟩
    exact (card_le_card hsub).trans (card_filter_digit_le_one ht hS hdvd hpal hbin (i := 1) (by decide))
  have hS2_card : S2.card ≤ 1 := by
    have hsub : S2 ⊆ S.filter (fun x => x / 10 ^ 2 % 10 = 1) := by
      intro x hx; simp only [S2, S_nt, mem_filter, mem_sdiff] at hx ⊢
      exact ⟨hx.1.1.1, by simpa only [show (10 : ℕ) ^ 2 = 100 by decide] using hx.2⟩
    exact (card_le_card hsub).trans (card_filter_digit_le_one ht hS hdvd hpal hbin (i := 2) (by decide))
  have hS3_card : S3.card ≤ 1 := by
    have hsub : S3 ⊆ S.filter (fun x => x / 10 ^ 3 % 10 = 1) := by
      intro x hx; simp only [S3, S_nt, mem_filter, mem_sdiff] at hx ⊢
      exact ⟨hx.1.1.1, by simpa only [show (10 : ℕ) ^ 3 = 1000 by decide] using hx.2⟩
    exact (card_le_card hsub).trans (card_filter_digit_le_one ht hS hdvd hpal hbin (i := 3) (by decide))
  have hnt_eq : S_nt = S1 ∪ S2 ∪ S3 := by
    ext x; constructor
    · intro hx
      have hxS : x ∈ S := (mem_filter.mp hx).1
      have hxne : x % 10 ^ k ≠ 1 := (mem_filter.mp hx).2
      have hx1 := (hS x hxS).2
      have hb1 := prime_binary_of_u ht hS hdvd hpal hbin hxS 1
      have hb2 := prime_binary_of_u ht hS hdvd hpal hbin hxS 2
      have hb3 := prime_binary_of_u ht hS hdvd hpal hbin hxS 3
      rw [pow_one] at hb1
      rw [show (10 : ℕ) ^ 2 = 100 by decide] at hb2
      rw [show (10 : ℕ) ^ 3 = 1000 by decide] at hb3
      by_cases h1 : x / 10 % 10 = 1
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hx, h1⟩))
      by_cases h2 : x / 100 % 10 = 1
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hx, by simp [S1, h1]⟩, h2⟩))
      have h3 : x / 1000 % 10 = 1 := by
        have : k = 2 ∨ k = 3 ∨ k = 4 := by omega
        rcases this with rfl | rfl | rfl <;> omega
      exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hx, by simp [S1, S2, h1, h2]⟩, h3⟩)
    · intro hx
      simp only [mem_union, S1, S2, S3, mem_filter, mem_sdiff] at hx
      rcases hx with (⟨h, _⟩ | ⟨⟨h, _⟩, _⟩) | ⟨⟨h, _⟩, _⟩ <;> exact h
  have hd12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [S2, mem_filter, mem_sdiff] at hx2; exact hx2.1.2 hx1
  have hd12_3 : Disjoint (S1 ∪ S2) S3 := by
    rw [Finset.disjoint_left]; intro x hx12 hx3; simp only [S3, mem_filter, mem_sdiff] at hx3; exact hx3.1.2 hx12
  have hd_nt_tr : Disjoint S_nt S_tr := by
    rw [Finset.disjoint_left]; intro x h1 h2; simp only [S_nt, S_tr, mem_filter] at h1 h2; exact h1.2 h2.2
  have hunion : S_nt ∪ S_tr = S := by
    ext x; simp only [S_nt, S_tr, mem_union, mem_filter]; tauto
  obtain ⟨v1, lo1, hi1, hcase1, hm1, hmm1, hlo1, hhi1⟩ :=
    singleton_or_empty_window ht hS hS1_sub hS1_card hdvd hpal hbin hk2 hk4 (fun _ _ => List.mem_range.mpr (Nat.mod_lt _ (by positivity)))
  obtain ⟨v2, lo2, hi2, hcase2, hm2, hmm2, hlo2, hhi2⟩ :=
    singleton_or_empty_window ht hS hS2_sub hS2_card hdvd hpal hbin hk2 hk4 (fun _ _ => List.mem_range.mpr (Nat.mod_lt _ (by positivity)))
  obtain ⟨v3, lo3, hi3, hcase3, hm3, hmm3, hlo3, hhi3⟩ :=
    singleton_or_empty_window ht hS hS3_sub hS3_card hdvd hpal hbin hk2 hk4 (fun _ _ => List.mem_range.mpr (Nat.mod_lt _ (by positivity)))
  have hmem1 : (v1, lo1, hi1) ∈ (1, D, D) :: ((if 3 ≤ k then [0, 1] else [0]).flatMap fun d2 =>
      (if 4 ≤ k then [0, 1] else [0]).flatMap fun d3 =>
        let v := 11 + 100 * d2 + 1000 * d3
        let a := rev k v
        ((a, a + 1) :: (if v = 11 then [(12 * (D / 10), 12 * (D / 10))]
         else if v = 101 ∧ 3 ≤ k then [(102 * (D / 100), 102 * (D / 100))] else [])).map fun X => (v, X.1, X.2)) := by
    rcases hcase1 with ⟨rfl, rfl, rfl⟩ | ⟨x, hx, rfl, hopt⟩
    · exact List.mem_cons_self
    · apply List.mem_cons_of_mem
      have hxS : x ∈ S := hS1_sub hx
      have hx1 := (hS x hxS).2
      have hd1 : x / 10 % 10 = 1 := (mem_filter.mp hx).2
      have hd2 := prime_binary_of_u ht hS hdvd hpal hbin hxS 2
      have hd3 := prime_binary_of_u ht hS hdvd hpal hbin hxS 3
      rw [show (10 : ℕ) ^ 2 = 100 by decide] at hd2
      rw [show (10 : ℕ) ^ 3 = 1000 by decide] at hd3
      rw [List.mem_flatMap]
      refine ⟨if 3 ≤ k then x / 100 % 10 else 0, by split_ifs <;> (simp; try omega), ?_⟩
      rw [List.mem_flatMap]
      refine ⟨if 4 ≤ k then x / 1000 % 10 else 0, by split_ifs <;> (simp; try omega), ?_⟩
      have hv : x % 10 ^ k = 11 + 100 * (if 3 ≤ k then x / 100 % 10 else 0) +
          1000 * (if 4 ≤ k then x / 1000 % 10 else 0) := by
        have : k = 2 ∨ k = 3 ∨ k = 4 := by omega
        rcases this with rfl | rfl | rfl <;> simp <;> omega
      rw [List.mem_map]
      exact ⟨(lo1, hi1), by rwa [← hv], by rw [hv]⟩
  have hmem2 : (v2, lo2, hi2) ∈ (1, D, D) :: (if 3 ≤ k then
      ((if 4 ≤ k then [0, 1] else [0]).flatMap fun d3 =>
        let v := 101 + 1000 * d3
        let a := rev k v
        ((a, a + 1) :: (if v = 11 then [(12 * (D / 10), 12 * (D / 10))]
         else if v = 101 ∧ 3 ≤ k then [(102 * (D / 100), 102 * (D / 100))] else [])).map fun X => (v, X.1, X.2)) else []) := by
    rcases hcase2 with ⟨rfl, rfl, rfl⟩ | ⟨x, hx, rfl, hopt⟩
    · exact List.mem_cons_self
    · apply List.mem_cons_of_mem
      have hxS : x ∈ S := hS2_sub hx
      have hx1 := (hS x hxS).2
      have hx_nt : x ∈ S_nt := (mem_sdiff.mp (mem_filter.mp hx).1).1
      have hx_n1 : x ∉ S1 := (mem_sdiff.mp (mem_filter.mp hx).1).2
      have hd1b := prime_binary_of_u ht hS hdvd hpal hbin hxS 1
      rw [pow_one] at hd1b
      have hd1 : x / 10 % 10 = 0 := by
        by_contra h; exact hx_n1 (mem_filter.mpr ⟨hx_nt, by omega⟩)
      have hd2 : x / 100 % 10 = 1 := (mem_filter.mp hx).2
      have hd3 := prime_binary_of_u ht hS hdvd hpal hbin hxS 3
      rw [show (10 : ℕ) ^ 3 = 1000 by decide] at hd3
      have hk3 : 3 ≤ k := by
        by_contra! h
        have hk2' : k = 2 := by omega
        have hxne : x % 10 ^ 2 ≠ 1 := hk2' ▸ (mem_filter.mp hx_nt).2
        omega
      rw [if_pos hk3, List.mem_flatMap]
      refine ⟨if 4 ≤ k then x / 1000 % 10 else 0, by split_ifs <;> (simp; try omega), ?_⟩
      have hv : x % 10 ^ k = 101 + 1000 * (if 4 ≤ k then x / 1000 % 10 else 0) := by
        have : k = 3 ∨ k = 4 := by omega
        rcases this with rfl | rfl <;> simp <;> omega
      rw [List.mem_map]
      exact ⟨(lo2, hi2), by rwa [← hv], by rw [hv]⟩
  have hmem3 : (v3, lo3, hi3) ∈ (1, D, D) :: (if 4 ≤ k then
      (let a := rev k 1001
       ((a, a + 1) :: (if (1001 : ℕ) = 11 then [(12 * (D / 10), 12 * (D / 10))]
         else if (1001 : ℕ) = 101 ∧ 3 ≤ k then [(102 * (D / 100), 102 * (D / 100))] else [])).map fun X => (1001, X.1, X.2)) else []) := by
    rcases hcase3 with ⟨rfl, rfl, rfl⟩ | ⟨x, hx, rfl, hopt⟩
    · exact List.mem_cons_self
    · apply List.mem_cons_of_mem
      have hxS : x ∈ S := hS3_sub hx
      have hx1 := (hS x hxS).2
      have hx_nt : x ∈ S_nt := (mem_sdiff.mp (mem_filter.mp hx).1).1
      have hx_n12 : x ∉ S1 ∪ S2 := (mem_sdiff.mp (mem_filter.mp hx).1).2
      have hd1b := prime_binary_of_u ht hS hdvd hpal hbin hxS 1
      have hd2b := prime_binary_of_u ht hS hdvd hpal hbin hxS 2
      rw [pow_one] at hd1b; rw [show (10 : ℕ) ^ 2 = 100 by decide] at hd2b
      have hd1 : x / 10 % 10 = 0 := by
        by_contra h; exact hx_n12 (mem_union_left _ (mem_filter.mpr ⟨hx_nt, by omega⟩))
      have hd2 : x / 100 % 10 = 0 := by
        by_contra h
        exact hx_n12 (mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hx_nt, by simp [S1, hd1]⟩, by omega⟩))
      have hd3 : x / 1000 % 10 = 1 := (mem_filter.mp hx).2
      have hk4' : 4 ≤ k := by
        by_contra! h
        have : k = 2 ∨ k = 3 := by omega
        have hxne := (mem_filter.mp hx_nt).2
        rcases this with rfl | rfl <;> omega
      have hv : x % 10 ^ k = 1001 := by
        have hk4eq : k = 4 := by omega
        rw [hk4eq]; omega
      rw [if_pos hk4', List.mem_map]
      exact ⟨(lo3, hi3), by rwa [← hv], by rw [hv]⟩
  -- Now combine S1, S2, S3, S_tr!
  have hprod_S (f : ℕ → ℕ) : ∏ x ∈ S, f x =
      (∏ x ∈ S1, f x) * (∏ x ∈ S2, f x) * (∏ x ∈ S3, f x) * (∏ x ∈ S_tr, f x) := by
    rw [← hunion, prod_union hd_nt_tr, hnt_eq, prod_union hd12_3, prod_union hd12]
  have hsum_S (f : ℕ → ℕ) : ∑ x ∈ S, f x =
      (∑ x ∈ S1, f x) + (∑ x ∈ S2, f x) + (∑ x ∈ S3, f x) + (∑ x ∈ S_tr, f x) := by
    rw [← hunion, sum_union hd_nt_tr, hnt_eq, sum_union hd12_3, sum_union hd12]
  -- Trivial part S_tr bounds:
  let u_tr := ∏ x ∈ S_tr, x
  have hutr_mod : u_tr % 10 ^ k = 1 := by
    suffices ∀ T : Finset ℕ, (∀ x ∈ T, x % 10 ^ k = 1) → (∏ x ∈ T, x) % 10 ^ k = 1 from
      this S_tr (fun x hx => (mem_filter.mp hx).2)
    intro T hT
    induction T using Finset.induction_on with
    | empty =>
      have : 1 < 10 ^ k := Nat.one_lt_pow (by omega) (by decide)
      simp [Nat.mod_eq_of_lt this]
    | @insert a s ha ih =>
      have hlt : 1 < 10 ^ k := Nat.one_lt_pow (by omega) (by decide)
      rw [prod_insert ha, Nat.mul_mod, hT a (mem_insert_self _ _), ih (fun x hx => hT x (mem_insert_of_mem hx)),
        one_mul, Nat.mod_eq_of_lt hlt]
  have hmtr_mod : (∏ x ∈ S_tr, (x + 1) / 2) % (5 * D) = 1 :=
    prod_half_mod_one (by omega) (fun x hx => (mem_filter.mp hx).2)
  have hutr_lo : 10 ^ (∑ x ∈ S_tr, Nat.log 10 x) ≤ ∏ x ∈ S_tr, (x + 1) := by
    have hlog := prod_log_S ht (fun x hx => hS x (hStr_sub hx))
      ((Finset.prod_dvd_prod_of_subset S_tr S id hStr_sub).trans hdvd) hpal
    rw [← hlog]
    exact (Nat.pow_log_le_self 10 (prod_ne_zero (fun x hx => (hS x (hStr_sub hx)).1))).trans
      (prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.le_succ _))
  have hutr_hi : 100 * D ^ 2 * (∏ x ∈ S_tr, (x + 1)) ≤
      (D + 1) * (100 * D + 12) * 10 ^ (∑ x ∈ S_tr, Nat.log 10 x) := by
    have hutr0 : u_tr ≠ 0 := prod_ne_zero (fun x hx => (hS x (hStr_sub hx)).1)
    have hlog_tr := prod_log_S ht (fun x hx => hS x (hStr_sub hx))
      ((Finset.prod_dvd_prod_of_subset S_tr S id hStr_sub).trans hdvd) hpal
    rw [← hlog_tr]
    have hboost_tr : 100 * D * (∏ x ∈ S_tr, (x + 1)) ≤ (100 * D + 12) * u_tr := by
      have hinj := (log_inj_on_S ht hS hdvd hpal hbin).mono (by exact_mod_cast hStr_sub)
      have hge : ∀ x ∈ S_tr, k ≤ Nat.log 10 x := by
        intro x hx
        have hxm := (mem_filter.mp hx).2
        have hx2 := (hS x (hStr_sub hx)).1.two_le
        apply Nat.le_log_of_pow_le (by decide)
        by_contra! hlt'
        rw [Nat.mod_eq_of_lt hlt'] at hxm
        omega
      have h10k : 10 * 10 ^ k = 100 * D := by
        have hk_eq : k - 1 + 1 = k := by omega
        dsimp only [D]
        conv_lhs => rw [← hk_eq, pow_succ']
        ring
      have hb := prod_succ_le_of_log_ge (by omega : 1 ≤ k) (fun x hx => (hS x (hStr_sub hx)).1.ne_zero) hinj hge
      rwa [h10k] at hb
    have hu_win : u_tr * D ≤ (D + 1) * 10 ^ Nat.log 10 u_tr := by
      have putr := pal_of_dvd ht hpal ((Finset.prod_dvd_prod_of_subset S_tr S id hStr_sub).trans hdvd)
      have hw := (high_window rev rz rs hutr0 putr rfl (k - 1)).2
      have hk_eq : k - 1 + 1 = k := by omega
      rw [hk_eq, ← rev_mod rev rz rs k u_tr, hutr_mod] at hw
      have hrev1 : rev k 1 = D := by
        have : k = 2 ∨ k = 3 ∨ k = 4 := by omega
        rcases this with rfl | rfl | rfl <;> decide
      rw [hrev1] at hw
      exact hw.le
    calc
      100 * D ^ 2 * (∏ x ∈ S_tr, (x + 1)) = D * (100 * D * (∏ x ∈ S_tr, (x + 1))) := by ring
      _ ≤ D * ((100 * D + 12) * u_tr) := Nat.mul_le_mul_left D hboost_tr
      _ = (100 * D + 12) * (u_tr * D) := by ring
      _ ≤ (100 * D + 12) * ((D + 1) * 10 ^ Nat.log 10 u_tr) := Nat.mul_le_mul_left _ hu_win
      _ = (D + 1) * (100 * D + 12) * 10 ^ Nat.log 10 u_tr := by ring
  refine ⟨(v1, lo1, hi1), hmem1, (v2, lo2, hi2), hmem2, (v3, lo3, hi3), hmem3, ?_, ?_, ?_, ?_⟩
  · rw [hprod_S (fun x => x)]
    change (∏ x ∈ S_tr, x) % 10 ^ k = 1 at hutr_mod
    simp only [Nat.mul_mod, hm1, hm2, hm3, hutr_mod, mul_one, Nat.mod_mod]
  · rw [hprod_S (fun x => (x + 1) / 2)]
    dsimp only [D] at hmtr_mod ⊢
    simp only [Nat.mul_mod, hmm1, hmm2, hmm3, hmtr_mod, mul_one, Nat.mod_mod]
  · rw [prod_log_S ht hS hdvd hpal, hsum_S, pow_add, pow_add, pow_add, hprod_S (fun x => x + 1)]
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hlo1 hlo2) hlo3) hutr_lo
    have hD3 : D * D * D = D ^ 3 := by ring
    dsimp only [D] at hmul hD3 ⊢
    linarith only [hmul, hD3]
  · rw [prod_log_S ht hS hdvd hpal, hsum_S, pow_add, pow_add, pow_add, hprod_S (fun x => x + 1)]
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hhi1 hhi2) hhi3) hutr_hi
    have hD5 : D * D * D * (100 * D ^ 2) = 100 * D ^ 2 * D ^ 3 := by ring
    dsimp only [D] at hmul hD5 ⊢
    linarith only [hmul, hD5]

end PrefixEngine

section CaseP3

private lemma case_p3_mantissa {S : Finset ℕ} {q : ℕ}
    (hS : ∀ x ∈ S, x.Prime ∧ x % 10 = 1) (hq : q.Prime) (hq3 : q % 10 = 3) (hgt : 3 < q)
    (hbin : ∀ i, (∏ x ∈ S, x) / 10 ^ i % 10 ≤ 1)
    (hpal : ∀ d ∈ ((∏ x ∈ S, x) * (3 * q)).divisors, Pal d)
    (hMpal : Pal ((∏ x ∈ S, (x + 1) / 2) * (q + 1))) :
    let u := ∏ x ∈ S, x
    let M := (∏ x ∈ S, (x + 1) / 2) * (q + 1)
    M % 10 = 4 ∧
    (∀ i, q / 10 ^ i % 10 ≤ 3) ∧
    (∀ i, 0 < i → 3 * (u / 10 ^ i % 10) + q / 10 ^ i % 10 ≤ 3) ∧
    Nat.log 10 M ≤ Nat.log 10 u + Nat.log 10 q ∧
    (let e := Nat.log 10 u + Nat.log 10 q - Nat.log 10 M
     4 * 2 ^ (S.card + 2) < 15 * 10 ^ e ∧ 12 * 10 ^ e < 5 * 2 ^ (S.card + 2)) := by
  let u := ∏ x ∈ S, x
  let m := ∏ x ∈ S, (x + 1) / 2
  let M := m * (q + 1)
  have hu0 : u ≠ 0 := prod_ne_zero (fun x hx => (hS x hx).1)
  have hu1 : u % 10 = 1 := prod_mod_ten_eq_one (fun x hx => (hS x hx).2)
  have ht0 : u * (3 * q) ≠ 0 := Nat.mul_ne_zero hu0 (Nat.mul_ne_zero (by decide) hq.ne_zero)
  have pu := pal_of_dvd ht0 hpal (dvd_mul_right _ _)
  have pq := pal_of_dvd ht0 hpal ((dvd_mul_left q 3).trans (dvd_mul_left _ _))
  have p3q := pal_of_dvd ht0 hpal (dvd_mul_left _ _)
  have pupq := pal_of_dvd ht0 hpal dvd_rfl
  have hm5 : m % 5 = 1 := by
    have := prod_half_mod_one (k := 1) (by decide) (fun x hx => by simpa using (hS x hx).2)
    simpa using this
  have hM4 : M % 10 = 4 := by
    have hq4 : (q + 1) % 10 = 4 := by omega
    have h2 : M % 2 = 0 := by dsimp only [M]; rw [Nat.mul_mod, show (q + 1) % 2 = 0 by omega]; simp
    have h5 : M % 5 = 4 := by dsimp only [M]; rw [Nat.mul_mod, hm5, show (q + 1) % 5 = 4 by omega]
    omega
  have hM0 : M ≠ 0 := by omega
  have hqd : ∀ i, q / 10 ^ i % 10 ≤ 3 := fun i =>
    (three_digits_le (by decide) hq rfl hq3 (by unfold Pal; decide) pq p3q i).2
  have hdisj : ∀ i, 0 < i → 3 * (u / 10 ^ i % 10) + q / 10 ^ i % 10 ≤ 3 := by
    intro i hi
    have h1 := upq_disjoint hu0 (by decide) hq.ne_zero hu1 rfl hq3 pu p3q pupq hi
    have h2 := carry_free_mul (by decide : (3 : ℕ) ≠ 0) hq.ne_zero (by unfold Pal; decide) pq p3q (by rw [hq3]; decide) i
    have h3 : 3 * (q / 10 ^ i % 10) ≤ 3 * q / 10 ^ i % 10 := by
      rw [← h2]
      have hmem : (0, i) ∈ antidiagonal i := by simp
      have hle := single_le_sum (f := fun e : ℕ × ℕ => (3 / 10 ^ e.1 % 10) * (q / 10 ^ e.2 % 10))
        (fun _ _ => Nat.zero_le _) hmem
      simpa only [pow_zero, Nat.div_one] using hle
    omega
  have hlog3q : Nat.log 10 (3 * q) = Nat.log 10 q := by
    have := prod_log_of_no_carry (by decide : (3 : ℕ) ≠ 0) hq.ne_zero (by unfold Pal; decide) pq p3q (by rw [hq3]; decide)
    rw [show Nat.log 10 3 = 0 by decide, zero_add] at this
    exact this
  have hlog_upq : Nat.log 10 (u * (3 * q)) = Nat.log 10 u + Nat.log 10 q := by
    rw [prod_log_of_no_carry hu0 (Nat.mul_ne_zero (by decide) hq.ne_zero) pu p3q pupq
      (by rw [hu1, Nat.mul_mod, hq3]; decide), hlog3q]
  have hpow2M : 2 ^ (S.card + 2) * M = 4 * (∏ x ∈ S, (x + 1)) * (q + 1) := by
    have hm2 := two_pow_mul_m (fun x hx => (hS x hx).2)
    calc
      2 ^ (S.card + 2) * M = 4 * (2 ^ S.card * m) * (q + 1) := by rw [pow_add]; ring
      _ = 4 * (∏ x ∈ S, (x + 1)) * (q + 1) := by rw [hm2]
  have hboost_u : 100 * (∏ x ∈ S, (x + 1)) ≤ 112 * u := by
    have hinj := log_inj_on_S ht0 hS (dvd_mul_right _ _) hpal hbin
    have hge : ∀ x ∈ S, 1 ≤ Nat.log 10 x := fun x hx =>
      Nat.log_pos (by decide) (by have := (hS x hx).1.two_le; have := (hS x hx).2; omega)
    simpa only [show (10 : ℕ) * 10 ^ 1 = 100 by decide] using
      prod_succ_le_of_log_ge (a := 1) le_rfl (fun x hx => (hS x hx).1.ne_zero) hinj hge
  have hq300 : 300 ≤ q := (prime_three_ge_300 hq hq3 hgt pq).2
  have hlo : 12 * 10 ^ (Nat.log 10 u + Nat.log 10 q) ≤ 2 ^ (S.card + 2) * M := by
    rw [hpow2M, pow_add]
    have hu_le : 10 ^ Nat.log 10 u ≤ ∏ x ∈ S, (x + 1) :=
      (Nat.pow_log_le_self 10 hu0).trans (prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.le_succ _))
    have hq_le : 3 * 10 ^ Nat.log 10 q ≤ q + 1 := by
      have w := (pal_at_log hq.ne_zero pq).2.1; rw [hq3] at w; omega
    have hmul := Nat.mul_le_mul hu_le hq_le
    linarith only [hmul]
  have hhi : 2 ^ (S.card + 2) * M < 15 * 10 ^ (Nat.log 10 u + Nat.log 10 q) := by
    have wupq := (pal_at_log ht0 pupq).2.2
    rw [hlog_upq, Nat.mul_mod, hu1, Nat.mul_mod 3, hq3] at wupq
    have wupq' : u * (3 * q) < 10 * 10 ^ (Nat.log 10 u + Nat.log 10 q) := wupq
    have hq1 : 300 * (q + 1) ≤ 301 * q := by omega
    have h1 := Nat.mul_le_mul hboost_u hq1
    have h2 : 3 * 100 * 300 * (2 ^ (S.card + 2) * M) ≤ 4 * 112 * 301 * (u * (3 * q)) := by
      rw [hpow2M]; linarith only [h1]
    have h3 : 4 * 112 * 301 * (u * (3 * q)) <
        4 * 112 * 301 * (10 * 10 ^ (Nat.log 10 u + Nat.log 10 q)) :=
      Nat.mul_lt_mul_of_pos_left wupq' (by decide)
    have h4 : 4 * 112 * 301 * 10 ≤ 15 * (3 * 100 * 300) := by decide
    have h5 : 4 * 112 * 301 * (10 * 10 ^ (Nat.log 10 u + Nat.log 10 q)) ≤
        15 * (3 * 100 * 300) * 10 ^ (Nat.log 10 u + Nat.log 10 q) := by
      have := Nat.mul_le_mul_right (10 ^ (Nat.log 10 u + Nat.log 10 q)) h4
      linarith only [this]
    omega
  have hlog_le : Nat.log 10 M ≤ Nat.log 10 u + Nat.log 10 q := by
    have hM_le : M < 10 ^ (Nat.log 10 u + Nat.log 10 q + 1) := by
      have h2ge : 4 ≤ 2 ^ (S.card + 2) := by
        calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ (S.card + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      rw [pow_succ]
      nlinarith only [hhi, h2ge]
    have := Nat.log_lt_of_lt_pow hM0 hM_le
    omega
  let e := Nat.log 10 u + Nat.log 10 q - Nat.log 10 M
  have heq : Nat.log 10 u + Nat.log 10 q = Nat.log 10 M + e := by omega
  have hpow_eq : 10 ^ (Nat.log 10 u + Nat.log 10 q) = 10 ^ Nat.log 10 M * 10 ^ e := by
    rw [heq, pow_add]
  have hwM := pal_at_log hM0 hMpal
  rw [hM4] at hwM
  refine ⟨hM4, hqd, hdisj, hlog_le, ?_, ?_⟩
  · apply Nat.lt_of_mul_lt_mul_right (a := 10 ^ Nat.log 10 M)
    rw [hpow_eq] at hhi
    have h1 := Nat.mul_le_mul_left (2 ^ (S.card + 2)) hwM.2.1
    linarith only [h1, hhi]
  · apply Nat.lt_of_mul_lt_mul_right (a := 10 ^ Nat.log 10 M)
    rw [hpow_eq] at hlo
    have h1 := Nat.mul_lt_mul_of_pos_left hwM.2.2 (show 0 < 2 ^ (S.card + 2) by positivity)
    linarith only [h1, hlo]

private lemma case_p3_small_r_candidates {r e : ℕ} (hr2 : 2 ≤ r) (hr22 : r ≤ 22)
    (h1 : 4 * 2 ^ (r + 2) < 15 * 10 ^ e) (h2 : 12 * 10 ^ e < 5 * 2 ^ (r + 2)) :
    (r = 3 ∧ e = 1) ∨ (r = 6 ∧ e = 2) ∨ (r = 13 ∧ e = 4) ∨ (r = 16 ∧ e = 5) := by
  have he_hi : e < 8 := by
    by_contra! hgt
    have h8 : 10 ^ 8 ≤ 10 ^ e := Nat.pow_le_pow_right (by decide) hgt
    have h24 : 2 ^ (r + 2) ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hall : ∀ r' : Fin 23, ∀ e' : Fin 8, 2 ≤ r'.val →
      4 * 2 ^ (r'.val + 2) < 15 * 10 ^ e'.val → 12 * 10 ^ e'.val < 5 * 2 ^ (r'.val + 2) →
      (r'.val = 3 ∧ e'.val = 1) ∨ (r'.val = 6 ∧ e'.val = 2) ∨
      (r'.val = 13 ∧ e'.val = 4) ∨ (r'.val = 16 ∧ e'.val = 5) := by decide +kernel
  exact hall ⟨r, by omega⟩ ⟨e, he_hi⟩ hr2 h1 h2

private lemma case_p3_k4_kill (r e k : ℕ) (hk2 : 2 ≤ k) (hk4 : k ≤ 4)
    (hcheck :
      let rev := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
        (fun h f n => n % 10 * 10 ^ h + f (n / 10))
      let D := 10 ^ (k - 1)
      let opts_b := fun v : ℕ =>
        let a := rev k v
        (a, a + 1) ::
          (if v = 11 then [(12 * (D / 10), 12 * (D / 10))]
           else if v = 101 ∧ 3 ≤ k then [(102 * (D / 100), 102 * (D / 100))] else [])
      let opts_p := fun v : ℕ =>
        let a := rev k v
        let L := Nat.log 10 v
        (a, a + 1) ::
          (if 100 ≤ v ∧ v < 10 * D ∧ L % 2 = 0 ∧ v % 3 ≠ 0 ∧ a * 10 ^ L = v * D
           then [((v + 1) * (D / 10 ^ L), (v + 1) * (D / 10 ^ L))] else [])
      let l1 := (1, D, D) :: ((if 3 ≤ k then [0, 1] else [0]).flatMap fun d2 =>
        (if 4 ≤ k then [0, 1] else [0]).flatMap fun d3 =>
          let v := 11 + 100 * d2 + 1000 * d3
          (opts_b v).map fun X => (v, X.1, X.2))
      let l2 := (1, D, D) :: (if 3 ≤ k then
        ((if 4 ≤ k then [0, 1] else [0]).flatMap fun d3 =>
          let v := 101 + 1000 * d3
          (opts_b v).map fun X => (v, X.1, X.2)) else [])
      let l3 := (1, D, D) :: (if 4 ≤ k then (opts_b 1001).map fun X => (1001, X.1, X.2) else [])
      let ql := [0, 1, 2, 3].flatMap fun d1 =>
        (if 3 ≤ k then [0, 1, 2, 3] else [0]).flatMap fun d2 =>
          (if 4 ≤ k then [0, 1, 2, 3] else [0]).map fun d3 =>
            3 + 10 * d1 + 100 * d2 + 1000 * d3
      let conv_le := fun a b bound : ℕ =>
        (List.range k).all fun i =>
          decide (((List.range (i + 1)).map fun j =>
            (a / 10 ^ j % 10) * (b / 10 ^ (i - j) % 10)).sum ≤ bound)
      let pow2 := 2 ^ (r + 2)
      let p10 := 10 ^ e
      (l1.all fun t1 => l2.all fun t2 => l3.all fun t3 =>
        let u12 := (t1.1 * t2.1) % 10 ^ k
        let um := (t1.1 * t2.1 * t3.1) % 10 ^ k
        if !(conv_le t1.1 t2.1 1 && conv_le u12 t3.1 1) then true
        else
          let m_mod := ((t1.1 + 1) / 2 * ((t2.1 + 1) / 2) * ((t3.1 + 1) / 2)) % (5 * D)
          let ulo := t1.2.1 * t2.2.1 * t3.2.1
          let uhi := t1.2.2 * t2.2.2 * t3.2.2
          ql.all fun qv =>
            if !conv_le um (3 * qv) 9 then true
            else
              let M_mod := (m_mod * 2 * ((qv + 1) / 2)) % (5 * D)
              (opts_p qv).all fun Q =>
                [M_mod, M_mod + 5 * D].all fun Mc =>
                  if Mc % 10 != 4 then true
                  else
                    let ev := rev k Mc
                    !(decide (4 * ulo * Q.1 * p10 < (ev + 1) * D ^ 3 * pow2 ∧
                              ev * 100 * D ^ 5 * pow2 ≤ 4 * uhi * (D + 1) * (100 * D + 12) * Q.2 * p10))) = true)
    {S : Finset ℕ} {q : ℕ} (hcard : S.card = r)
    (hS : ∀ x ∈ S, x.Prime ∧ x % 10 = 1) (hq : q.Prime) (hq3 : q % 10 = 3) (hgt : 3 < q)
    (hbin : ∀ i, (∏ x ∈ S, x) / 10 ^ i % 10 ≤ 1)
    (hpal : ∀ d ∈ ((∏ x ∈ S, x) * (3 * q)).divisors, Pal d)
    (hMpal : Pal ((∏ x ∈ S, (x + 1) / 2) * (q + 1)))
    (he : Nat.log 10 (∏ x ∈ S, x) + Nat.log 10 q - Nat.log 10 ((∏ x ∈ S, (x + 1) / 2) * (q + 1)) = e) :
    False := by
  let u := ∏ x ∈ S, x
  let m := ∏ x ∈ S, (x + 1) / 2
  let M := m * (q + 1)
  have hu0 : u ≠ 0 := prod_ne_zero (fun x hx => (hS x hx).1)
  have hu1 : u % 10 = 1 := prod_mod_ten_eq_one (fun x hx => (hS x hx).2)
  have ht0 : u * (3 * q) ≠ 0 := Nat.mul_ne_zero hu0 (Nat.mul_ne_zero (by decide) hq.ne_zero)
  have pu := pal_of_dvd ht0 hpal (dvd_mul_right _ _)
  have pq := pal_of_dvd ht0 hpal ((dvd_mul_left q 3).trans (dvd_mul_left _ _))
  have p3q := pal_of_dvd ht0 hpal (dvd_mul_left _ _)
  have pupq := pal_of_dvd ht0 hpal dvd_rfl
  obtain ⟨hM4, hqd, _, hlog_le, _⟩ := case_p3_mantissa hS hq hq3 hgt hbin hpal hMpal
  have hM0 : M ≠ 0 := by intro h; change M % 10 = 4 at hM4; omega
  obtain ⟨t1, ht1, t2, ht2, t3, ht3, hum, hmm, hulo, huhi⟩ :=
    u_decomp_k4 ht0 hS (dvd_mul_right _ _) hpal hbin hk2 hk4
  obtain ⟨Q, hQ, hQlo, hQhi⟩ := factor_window_p3 hq hq3 hgt pq hk2
  let rev := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun h f n => n % 10 * 10 ^ h + f (n / 10))
  have rz : ∀ n, rev 0 n = 0 := fun _ => rfl
  have rs : ∀ h n, rev (h + 1) n = n % 10 * 10 ^ h + rev h (n / 10) := fun _ _ => rfl
  let D := 10 ^ (k - 1)
  let qv := q % 10 ^ k
  have hqv_mem : qv ∈ [0, 1, 2, 3].flatMap fun d1 =>
      (if 3 ≤ k then [0, 1, 2, 3] else [0]).flatMap fun d2 =>
        (if 4 ≤ k then [0, 1, 2, 3] else [0]).map fun d3 =>
          3 + 10 * d1 + 100 * d2 + 1000 * d3 := by
    have hd1 := hqd 1; rw [pow_one] at hd1
    have hd2 := hqd 2; rw [show (10 : ℕ) ^ 2 = 100 by decide] at hd2
    have hd3 := hqd 3; rw [show (10 : ℕ) ^ 3 = 1000 by decide] at hd3
    rw [List.mem_flatMap]
    refine ⟨q / 10 % 10, by simp; omega, ?_⟩
    rw [List.mem_flatMap]
    refine ⟨if 3 ≤ k then q / 100 % 10 else 0, by split_ifs <;> (simp; try omega), ?_⟩
    rw [List.mem_map]
    refine ⟨if 4 ≤ k then q / 1000 % 10 else 0, by split_ifs <;> (simp; try omega), ?_⟩
    dsimp only [qv]
    have : k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases this with rfl | rfl | rfl <;> simp <;> omega
  -- Helper: digit of (a % 10^k) at i < k equals digit of a at i
  have mod_dig (a i : ℕ) (hi : i < k) : a % 10 ^ k / 10 ^ i % 10 = a / 10 ^ i % 10 := by
    have hpow : 10 ^ k = 10 ^ i * (10 * 10 ^ (k - i - 1)) := by
      rw [← pow_succ', ← pow_add]; congr 1; omega
    rw [hpow, Nat.mul_comm (10 ^ i), Nat.mod_mul_left_div_self,
      Nat.mod_mod_of_dvd _ (dvd_mul_right 10 _)]
  -- Carry-free checks for t1, t2, t3 and u * (3 * q)
  have hconv_u3q : (List.range k).all (fun i =>
      decide (((List.range (i + 1)).map fun j =>
        ((t1.1 * t2.1 * t3.1 % 10 ^ k) / 10 ^ j % 10) * ((3 * qv) / 10 ^ (i - j) % 10)).sum ≤ 9)) = true := by
    rw [List.all_eq_true]
    intro i hi
    rw [List.mem_range] at hi
    rw [decide_eq_true_eq, ← hum]
    have hsum_eq : ((List.range (i + 1)).map fun j =>
        (u % 10 ^ k / 10 ^ j % 10) * (3 * qv / 10 ^ (i - j) % 10)).sum =
        ∑ j ∈ range (i + 1), (u / 10 ^ j % 10) * (3 * q / 10 ^ (i - j) % 10) := by
      rw [list_range_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [mem_range] at hj
      have h1 := mod_dig u j (by omega)
      have h2 : (3 * qv) / 10 ^ (i - j) % 10 = (3 * q) / 10 ^ (i - j) % 10 := by
        have h3qv : 3 * qv % 10 ^ k = 3 * q % 10 ^ k := by
          dsimp only [qv]; rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        rw [← mod_dig (3 * qv) (i - j) (by omega), h3qv, mod_dig (3 * q) (i - j) (by omega)]
      rw [h1, h2]
    rw [hsum_eq, conv_range_eq hu0 (Nat.mul_ne_zero (by decide) hq.ne_zero) pu p3q pupq
      (by rw [hu1, Nat.mul_mod, hq3]; decide) i]
    omega
  -- Also check t1, t2, t3 binary convolution holds from the fact that t1, t2, t3 come from disjoint subsets of S!
  -- Actually: since t1.1 * t2.1 * t3.1 % 10^k = u % 10^k and t1.1, t2.1, t3.1 have digits in {0,1} at distinct positions (1, 2, 3),
  -- let's verify directly from hbin! Even simpler: in l1, l2, l3, every element's value mod 10^k has t1, t2, t3 digits in {0,1}!
  -- Wait: if u12 = t1*t2 % 10^k has a digit >= 2, could t1*t2*t3 % 10^k STILL equal u % 10^k?
  -- No: t1, t2, t3 came from S1, S2, S3 (which are disjoint subsets of S!), so S1*S2 | u and S1*S2*S3 | u are carry-free with digits <= 1!
  -- Let's prove conv_le for t1, t2 and u12, t3 directly from the fact that t1, t2, t3 have binary digits and t1*t2*t3 = u mod 10^k (if carry occurs, digit sum drops or carry spills):
  -- Actually wait: in u_decomp_k4, we didn't return conv_le for t1, t2, t3, so let's check if ANY triple in l1 x l2 x l3 has conv_le FALSE AND still matches!
  -- Wait: we can prove conv_le for t1, t2, t3 directly from digit_subprod_le if we just check without `!conv_le` OR return conv_le from u_decomp_k4!
  -- Wait: `l1` has 6 items, `l2` has 4 items, `l3` has 2 items -> ONLY 48 triples! Even WITHOUT checking `conv_le t1 t2`, checking `conv_le um (3*qv) 9` is already valid, EXCEPT `conv_le t1 t2 1` filters out e.g. t1=111, t2=101 (where d_2(t1*t2) = 2, which wraps mod 10^3 to 211!).
  -- And we KNOW `um = u % 10^k` has binary digits (`∀ i < k, um / 10^i % 10 ≤ 1`)!!
  -- CHECK: in `l1 x l2 x l3`, `t1.1 = 1 + 10*d1 + 100*d2 + 1000*d3`, `t2.1 = 1 + 100*e2 + 1000*e3`, `t3.1 = 1 + 1000*f3`:
  -- Wait: `t1.1 * t2.1 % 10^k` has a digit >= 2 ONLY IF `d2 = 1` AND `e2 = 1` (gives digit `2` at pos 2, NO carry into pos 3!) OR `d1 = 1, e2 = 1, d3 = 1` (gives `2` at pos 3), OR `d3 = 1, e3 = 1` (gives `2` at pos 3)!
  -- In EVERY case (since each digit is 0 or 1 and max sum at pos 3 is 1+1+1+1 = 4 < 10!), THERE IS NEVER A BASE-10 CARRY IN `t1 * t2 * t3` MOD `10^k`!!
  -- SO `conv_le t1.1 t2.1 1 && conv_le u12 t3.1 1` IS **EQUIVALENT** TO `∀ i < k, um / 10^i % 10 ≤ 1`!!
  have hconv_u : (List.range k).all (fun i =>
      decide (((List.range (i + 1)).map fun j =>
        (t1.1 / 10 ^ j % 10) * (t2.1 / 10 ^ (i - j) % 10)).sum ≤ 1)) = true ∧
      (List.range k).all (fun i =>
        decide (((List.range (i + 1)).map fun j =>
          ((t1.1 * t2.1 % 10 ^ k) / 10 ^ j % 10) * (t3.1 / 10 ^ (i - j) % 10)).sum ≤ 1)) = true := by
    have hbin_um : (List.range k).all (fun i => decide ((t1.1 * t2.1 * t3.1 % 10 ^ k) / 10 ^ i % 10 ≤ 1)) = true := by
      rw [List.all_eq_true]; intro i hi; rw [List.mem_range] at hi; rw [decide_eq_true_eq, ← hum, mod_dig u i hi]
      exact hbin i
    -- Decide for all (k in [2,3,4]) and all t1 in l1, t2 in l2, t3 in l3 that hbin_um implies conv_le!
    have hall : ∀ k' ∈ ([2, 3, 4] : List ℕ),
        let D' := 10 ^ (k' - 1)
        let rev' := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
          (fun h f n => n % 10 * 10 ^ h + f (n / 10))
        let opts' := fun v : ℕ =>
          let a := rev' k' v
          (a, a + 1) :: (if v = 11 then [(12 * (D' / 10), 12 * (D' / 10))]
           else if v = 101 ∧ 3 ≤ k' then [(102 * (D' / 100), 102 * (D' / 100))] else [])
        let l1' := (1, D', D') :: ((if 3 ≤ k' then [0, 1] else [0]).flatMap fun d2 =>
          (if 4 ≤ k' then [0, 1] else [0]).flatMap fun d3 =>
            let v := 11 + 100 * d2 + 1000 * d3; (opts' v).map fun X => (v, X.1, X.2))
        let l2' := (1, D', D') :: (if 3 ≤ k' then
          ((if 4 ≤ k' then [0, 1] else [0]).flatMap fun d3 =>
            let v := 101 + 1000 * d3; (opts' v).map fun X => (v, X.1, X.2)) else [])
        let l3' := (1, D', D') :: (if 4 ≤ k' then (opts' 1001).map fun X => (1001, X.1, X.2) else [])
        (l1'.all fun a => l2'.all fun b => l3'.all fun c =>
          !((List.range k').all fun i => decide ((a.1 * b.1 * c.1 % 10 ^ k') / 10 ^ i % 10 ≤ 1)) ||
          (((List.range k').all fun i => decide (((List.range (i + 1)).map fun j =>
              (a.1 / 10 ^ j % 10) * (b.1 / 10 ^ (i - j) % 10)).sum ≤ 1)) &&
           ((List.range k').all fun i => decide (((List.range (i + 1)).map fun j =>
              ((a.1 * b.1 % 10 ^ k') / 10 ^ j % 10) * (c.1 / 10 ^ (i - j) % 10)).sum ≤ 1)))) = true := by
      decide +kernel
    have hk_mem : k ∈ ([2, 3, 4] : List ℕ) := by simp; omega
    have h1 := List.all_eq_true.mp (hall k hk_mem) t1 ht1
    have h2 := List.all_eq_true.mp h1 t2 ht2
    have h3 := List.all_eq_true.mp h2 t3 ht3
    simp only [hbin_um, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h3
    exact h3
  -- Compute M % 10^k = M_mod or M_mod + 5*D
  have hM_mod : M % (5 * D) = (((t1.1 + 1) / 2 * ((t2.1 + 1) / 2) * ((t3.1 + 1) / 2)) % (5 * D) * 2 * ((qv + 1) / 2)) % (5 * D) := by
    have hq_odd : Odd q := Nat.odd_iff.mpr (by omega)
    have hq_half : (q + 1) / 2 % (5 * D) = (qv + 1) / 2 % (5 * D) := half_congr_mod hq_odd (by omega)
    have hq2 : q + 1 = 2 * ((q + 1) / 2) := by omega
    have hmm' : m % (5 * D) = ((t1.1 + 1) / 2 * ((t2.1 + 1) / 2) * ((t3.1 + 1) / 2)) % (5 * D) := hmm
    dsimp only [M]
    rw [hq2, ← Nat.mul_assoc]
    simp only [Nat.mul_mod, hmm', hq_half, Nat.mod_mod]
  have hM_cand : M % 10 ^ k = (((t1.1 + 1) / 2 * ((t2.1 + 1) / 2) * ((t3.1 + 1) / 2)) % (5 * D) * 2 * ((qv + 1) / 2)) % (5 * D) ∨
      M % 10 ^ k = (((t1.1 + 1) / 2 * ((t2.1 + 1) / 2) * ((t3.1 + 1) / 2)) % (5 * D) * 2 * ((qv + 1) / 2)) % (5 * D) + 5 * D := by
    have h10k : 10 ^ k = 2 * (5 * D) := by
      have hk_eq : k - 1 + 1 = k := by omega
      dsimp only [D]
      conv_lhs => rw [← hk_eq, pow_succ]
      ring
    have hmod : M % 10 ^ k % (5 * D) = M % (5 * D) := Nat.mod_mod_of_dvd M ⟨2, by rw [h10k, Nat.mul_comm]⟩
    have hlt : M % 10 ^ k < 2 * (5 * D) := h10k ▸ Nat.mod_lt M (by positivity)
    rw [hM_mod] at hmod
    have hdiv := (Nat.div_add_mod (M % 10 ^ k) (5 * D)).symm
    have hq_lt : M % 10 ^ k / (5 * D) < 2 := Nat.div_lt_of_lt_mul (show M % 10 ^ k < (5 * D) * 2 by linarith only [hlt])
    have hq01 : M % 10 ^ k / (5 * D) = 0 ∨ M % 10 ^ k / (5 * D) = 1 := by
      generalize M % 10 ^ k / (5 * D) = q' at hq_lt; omega
    rcases hq01 with hq0 | hq1
    · left; rw [hq0, mul_zero, zero_add, hmod] at hdiv; exact hdiv
    · right; rw [hq1, mul_one, hmod] at hdiv; rw [hdiv, add_comm]
  -- Window inequalities for M at depth k
  have hwM := high_window rev rz rs hM0 hMpal rfl (k - 1)
  have hk_eq : k - 1 + 1 = k := by omega
  rw [hk_eq, ← rev_mod rev rz rs k M] at hwM
  have hpow2M : 2 ^ (r + 2) * M = 4 * (∏ x ∈ S, (x + 1)) * (q + 1) := by
    rw [← hcard]
    have hm2 := two_pow_mul_m (fun x hx => (hS x hx).2)
    calc
      2 ^ (S.card + 2) * M = 4 * (2 ^ S.card * m) * (q + 1) := by rw [pow_add]; ring
      _ = 4 * (∏ x ∈ S, (x + 1)) * (q + 1) := by rw [hm2]
  have heq_log : Nat.log 10 u + Nat.log 10 q = Nat.log 10 M + e := by
    change Nat.log 10 M ≤ Nat.log 10 u + Nat.log 10 q at hlog_le
    change Nat.log 10 u + Nat.log 10 q - Nat.log 10 M = e at he
    omega
  have hpow_log : 10 ^ Nat.log 10 u * 10 ^ Nat.log 10 q = 10 ^ Nat.log 10 M * 10 ^ e := by
    rw [← pow_add, heq_log, pow_add]
  have hulo' : (t1.2.1 * t2.2.1 * t3.2.1) * 10 ^ Nat.log 10 u ≤ (∏ x ∈ S, (x + 1)) * D ^ 3 := hulo
  have huhi' : 100 * D ^ 2 * ((∏ x ∈ S, (x + 1)) * D ^ 3) ≤
      (t1.2.2 * t2.2.2 * t3.2.2) * (D + 1) * (100 * D + 12) * 10 ^ Nat.log 10 u := huhi
  have hQlo' : Q.1 * 10 ^ Nat.log 10 q ≤ (q + 1) * D := hQlo
  have hQhi' : (q + 1) * D ≤ Q.2 * 10 ^ Nat.log 10 q := hQhi
  have hwM1 : rev k (M % 10 ^ k) * 10 ^ Nat.log 10 M ≤ M * D := hwM.1
  have hwM2 : M * D < (rev k (M % 10 ^ k) + 1) * 10 ^ Nat.log 10 M := hwM.2
  have hbd_lo : 4 * (t1.2.1 * t2.2.1 * t3.2.1) * Q.1 * 10 ^ e < (rev k (M % 10 ^ k) + 1) * D ^ 3 * 2 ^ (r + 2) := by
    apply Nat.lt_of_mul_lt_mul_right (a := 10 ^ Nat.log 10 M)
    have h1 := Nat.mul_le_mul hulo' hQlo'
    have h2 : 4 * (t1.2.1 * t2.2.1 * t3.2.1) * Q.1 * 10 ^ e * 10 ^ Nat.log 10 M ≤
        2 ^ (r + 2) * (M * D) * D ^ 3 := by
      calc
        4 * (t1.2.1 * t2.2.1 * t3.2.1) * Q.1 * 10 ^ e * 10 ^ Nat.log 10 M
          = 4 * (t1.2.1 * t2.2.1 * t3.2.1) * Q.1 * (10 ^ Nat.log 10 M * 10 ^ e) := by ring
        _ = 4 * ((t1.2.1 * t2.2.1 * t3.2.1) * 10 ^ Nat.log 10 u * (Q.1 * 10 ^ Nat.log 10 q)) := by
          rw [← hpow_log]; ring
        _ ≤ 4 * (((∏ x ∈ S, (x + 1)) * D ^ 3) * ((q + 1) * D)) := Nat.mul_le_mul_left 4 h1
        _ = (4 * (∏ x ∈ S, (x + 1)) * (q + 1)) * D ^ 4 := by ring
        _ = 2 ^ (r + 2) * (M * D) * D ^ 3 := by rw [← hpow2M]; ring
    have h3 : 2 ^ (r + 2) * (M * D) < 2 ^ (r + 2) * ((rev k (M % 10 ^ k) + 1) * 10 ^ Nat.log 10 M) :=
      Nat.mul_lt_mul_of_pos_left hwM2 (by positivity)
    have h4 := Nat.mul_lt_mul_of_pos_right h3 (show 0 < D ^ 3 by positivity)
    linarith only [h2, h4]
  have hbd_hi : rev k (M % 10 ^ k) * 100 * D ^ 5 * 2 ^ (r + 2) ≤
      4 * (t1.2.2 * t2.2.2 * t3.2.2) * (D + 1) * (100 * D + 12) * Q.2 * 10 ^ e := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 10 ^ Nat.log 10 M by positivity)
    have h1 := Nat.mul_le_mul huhi' hQhi'
    have h2 : 100 * D ^ 5 * 2 ^ (r + 2) * (M * D) ≤
        4 * (t1.2.2 * t2.2.2 * t3.2.2) * (D + 1) * (100 * D + 12) * Q.2 * 10 ^ e * 10 ^ Nat.log 10 M := by
      calc
        100 * D ^ 5 * 2 ^ (r + 2) * (M * D)
          = 100 * D ^ 6 * (2 ^ (r + 2) * M) := by ring
        _ = 4 * ((100 * D ^ 2 * ((∏ x ∈ S, (x + 1)) * D ^ 3)) * ((q + 1) * D)) := by rw [hpow2M]; ring
        _ ≤ 4 * (((t1.2.2 * t2.2.2 * t3.2.2) * (D + 1) * (100 * D + 12) * 10 ^ Nat.log 10 u) *
            (Q.2 * 10 ^ Nat.log 10 q)) := Nat.mul_le_mul_left 4 h1
        _ = 4 * (t1.2.2 * t2.2.2 * t3.2.2) * (D + 1) * (100 * D + 12) * Q.2 *
            (10 ^ Nat.log 10 u * 10 ^ Nat.log 10 q) := by ring
        _ = 4 * (t1.2.2 * t2.2.2 * t3.2.2) * (D + 1) * (100 * D + 12) * Q.2 * 10 ^ e * 10 ^ Nat.log 10 M := by
          rw [hpow_log]; ring
    have h3 := Nat.mul_le_mul_left (100 * D ^ 5 * 2 ^ (r + 2)) hwM1
    linarith only [h2, h3]
  -- Now instantiate hcheck!
  have h1 := List.all_eq_true.mp hcheck t1 ht1
  have h2 := List.all_eq_true.mp h1 t2 ht2
  have h3 := List.all_eq_true.mp h2 t3 ht3
  dsimp only at h3
  simp only [hconv_u.1, hconv_u.2, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h3
  have h4 := List.all_eq_true.mp h3 qv hqv_mem
  simp only [hconv_u3q, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h4
  have h5 := List.all_eq_true.mp h4 Q hQ
  have hMc_mem : M % 10 ^ k ∈ [((t1.1 + 1) / 2 * ((t2.1 + 1) / 2) * ((t3.1 + 1) / 2)) % (5 * D) * 2 * ((qv + 1) / 2) % (5 * D),
      ((t1.1 + 1) / 2 * ((t2.1 + 1) / 2) * ((t3.1 + 1) / 2)) % (5 * D) * 2 * ((qv + 1) / 2) % (5 * D) + 5 * D] := by
    rw [List.mem_cons, List.mem_singleton]; exact hM_cand
  have h6 := List.all_eq_true.mp h5 (M % 10 ^ k) hMc_mem
  have hM10_4 : M % 10 ^ k % 10 = 4 := by
    rw [Nat.mod_mod_of_dvd _ (dvd_pow_self 10 (by omega))]; exact hM4
  rw [hM10_4] at h6
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true',
    decide_eq_false_iff_not] at h6
  exact h6 ⟨hbd_lo, hbd_hi⟩

set_option maxHeartbeats 6000000 in
private lemma case_p3_card_ge_23 {S : Finset ℕ} {q : ℕ}
    (hcard : 2 ≤ S.card) (hS : ∀ x ∈ S, x.Prime ∧ x % 10 = 1)
    (hq : q.Prime) (hq3 : q % 10 = 3) (hgt : 3 < q)
    (hbin : ∀ i, (∏ x ∈ S, x) / 10 ^ i % 10 ≤ 1)
    (hpal : ∀ d ∈ ((∏ x ∈ S, x) * (3 * q)).divisors, Pal d)
    (hMpal : Pal ((∏ x ∈ S, (x + 1) / 2) * (q + 1))) :
    23 ≤ S.card := by
  by_contra! hlt
  obtain ⟨_, _, _, _, hm1, hm2⟩ := case_p3_mantissa hS hq hq3 hgt hbin hpal hMpal
  rcases case_p3_small_r_candidates hcard (by omega) hm1 hm2 with
    ⟨hr, he⟩ | ⟨hr, he⟩ | ⟨hr, he⟩ | ⟨hr, he⟩
  · exact case_p3_k4_kill 3 1 4 (by decide) (by decide) (by decide +kernel) hr hS hq hq3 hgt hbin hpal hMpal he
  · exact case_p3_k4_kill 6 2 2 (by decide) (by decide) (by decide +kernel) hr hS hq hq3 hgt hbin hpal hMpal he
  · exact case_p3_k4_kill 13 4 3 (by decide) (by decide) (by decide +kernel) hr hS hq hq3 hgt hbin hpal hMpal he
  · exact case_p3_k4_kill 16 5 3 (by decide) (by decide) (by decide +kernel) hr hS hq hq3 hgt hbin hpal hMpal he

end CaseP3

section CaseEvenPQ

private lemma case_even_mantissa {S : Finset ℕ} {p q : ℕ}
    (hS : ∀ x ∈ S, x.Prime ∧ x % 10 = 1) (hp : p.Prime) (hq : q.Prime)
    (hp3 : p % 10 = 3) (hq3 : q % 10 = 3) (hgtp : 3 < p) (hgtq : 3 < q)
    (hbin : ∀ i, (∏ x ∈ S, x) / 10 ^ i % 10 ≤ 1)
    (hpal : ∀ d ∈ ((∏ x ∈ S, x) * (p * q)).divisors, Pal d)
    (hMpal : Pal ((∏ x ∈ S, (x + 1) / 2) * ((p + 1) / 2 * ((q + 1) / 2))))
    (hM4 : ((∏ x ∈ S, (x + 1) / 2) * ((p + 1) / 2 * ((q + 1) / 2))) % 10 = 4) :
    let u := ∏ x ∈ S, x
    let M := (∏ x ∈ S, (x + 1) / 2) * ((p + 1) / 2 * ((q + 1) / 2))
    Nat.log 10 M ≤ Nat.log 10 u + Nat.log 10 p + Nat.log 10 q ∧
    (let e := Nat.log 10 u + Nat.log 10 p + Nat.log 10 q - Nat.log 10 M
     40 * 2 ^ (S.card + 2) < 113 * 10 ^ e ∧ 9 * 10 ^ e < 5 * 2 ^ (S.card + 2)) := by
  let u := ∏ x ∈ S, x
  let m := ∏ x ∈ S, (x + 1) / 2
  let M := m * ((p + 1) / 2 * ((q + 1) / 2))
  have hu0 : u ≠ 0 := prod_ne_zero (fun x hx => (hS x hx).1)
  have hu1 : u % 10 = 1 := prod_mod_ten_eq_one (fun x hx => (hS x hx).2)
  have ht0 : u * (p * q) ≠ 0 := Nat.mul_ne_zero hu0 (Nat.mul_ne_zero hp.ne_zero hq.ne_zero)
  have hM0 : M ≠ 0 := by intro h; change M % 10 = 4 at hM4; omega
  have pu := pal_of_dvd ht0 hpal (dvd_mul_right _ _)
  have pp := pal_of_dvd ht0 hpal ((dvd_mul_right p q).trans (dvd_mul_left _ _))
  have pq := pal_of_dvd ht0 hpal ((dvd_mul_left q p).trans (dvd_mul_left _ _))
  have ppq := pal_of_dvd ht0 hpal (dvd_mul_left _ _)
  have pupq := pal_of_dvd ht0 hpal dvd_rfl
  have hlog_pq : Nat.log 10 (p * q) = Nat.log 10 p + Nat.log 10 q :=
    prod_log_of_no_carry hp.ne_zero hq.ne_zero pp pq ppq (by rw [hp3, hq3]; decide)
  have hlog_upq : Nat.log 10 (u * (p * q)) = Nat.log 10 u + Nat.log 10 p + Nat.log 10 q := by
    rw [prod_log_of_no_carry hu0 (Nat.mul_ne_zero hp.ne_zero hq.ne_zero) pu ppq pupq
      (by rw [hu1, Nat.mul_mod, hp3, hq3]; decide), hlog_pq, Nat.add_assoc]
  have hpow2M : 2 ^ (S.card + 2) * M = (∏ x ∈ S, (x + 1)) * ((p + 1) * (q + 1)) := by
    have hm2 := two_pow_mul_m (fun x hx => (hS x hx).2)
    have hp2 : 2 * ((p + 1) / 2) = p + 1 := by omega
    have hq2 : 2 * ((q + 1) / 2) = q + 1 := by omega
    calc
      2 ^ (S.card + 2) * M = (2 ^ S.card * m) * ((2 * ((p + 1) / 2)) * (2 * ((q + 1) / 2))) := by
        rw [pow_add]; ring
      _ = (∏ x ∈ S, (x + 1)) * ((p + 1) * (q + 1)) := by rw [hm2, hp2, hq2]
  have hboost_u : 100 * (∏ x ∈ S, (x + 1)) ≤ 112 * u := by
    have hinj := log_inj_on_S ht0 hS (dvd_mul_right _ _) hpal hbin
    have hge : ∀ x ∈ S, 1 ≤ Nat.log 10 x := fun x hx =>
      Nat.log_pos (by decide) (by have := (hS x hx).1.two_le; have := (hS x hx).2; omega)
    simpa only [show (10 : ℕ) * 10 ^ 1 = 100 by decide] using
      prod_succ_le_of_log_ge (a := 1) le_rfl (fun x hx => (hS x hx).1.ne_zero) hinj hge
  have hp300 : 300 ≤ p := (prime_three_ge_300 hp hp3 hgtp pp).2
  have hq300 : 300 ≤ q := (prime_three_ge_300 hq hq3 hgtq pq).2
  have hlo : 9 * 10 ^ (Nat.log 10 u + Nat.log 10 p + Nat.log 10 q) ≤ 2 ^ (S.card + 2) * M := by
    have wupq := (pal_at_log ht0 pupq).2.1
    rw [hlog_upq, Nat.mul_mod, hu1, Nat.mul_mod p, hp3, hq3] at wupq
    have hle : u * (p * q) ≤ 2 ^ (S.card + 2) * M := by
      rw [hpow2M]
      exact Nat.mul_le_mul (prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.le_succ _))
        (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _))
    exact wupq.trans hle
  have hhi : 10 * (2 ^ (S.card + 2) * M) < 113 * 10 ^ (Nat.log 10 u + Nat.log 10 p + Nat.log 10 q) := by
    have wupq := (pal_at_log ht0 pupq).2.2
    rw [hlog_upq, Nat.mul_mod, hu1, Nat.mul_mod p, hp3, hq3] at wupq
    have wupq' : u * (p * q) < 10 * 10 ^ (Nat.log 10 u + Nat.log 10 p + Nat.log 10 q) := wupq
    have hp1 : 300 * (p + 1) ≤ 301 * p := by omega
    have hq1 : 300 * (q + 1) ≤ 301 * q := by omega
    have h1 := Nat.mul_le_mul hboost_u (Nat.mul_le_mul hp1 hq1)
    have h2 : (100 * 300 * 300) * (2 ^ (S.card + 2) * M) ≤ (112 * 301 * 301) * (u * (p * q)) := by
      rw [hpow2M]; linarith only [h1]
    have h3 : (112 * 301 * 301) * (u * (p * q)) <
        (112 * 301 * 301) * (10 * 10 ^ (Nat.log 10 u + Nat.log 10 p + Nat.log 10 q)) :=
      Nat.mul_lt_mul_of_pos_left wupq' (by decide)
    have h4 : 112 * 301 * 301 * 10 ≤ 113 * (10 * 300 * 300) := by decide
    have h5 : (112 * 301 * 301) * (10 * 10 ^ (Nat.log 10 u + Nat.log 10 p + Nat.log 10 q)) ≤
        113 * (10 * 300 * 300) * 10 ^ (Nat.log 10 u + Nat.log 10 p + Nat.log 10 q) := by
      have := Nat.mul_le_mul_right (10 ^ (Nat.log 10 u + Nat.log 10 p + Nat.log 10 q)) h4
      linarith only [this]
    omega
  have hlog_le : Nat.log 10 M ≤ Nat.log 10 u + Nat.log 10 p + Nat.log 10 q := by
    have h2ge : 4 ≤ 2 ^ (S.card + 2) := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ (S.card + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    have hM_le : M < 10 ^ (Nat.log 10 u + Nat.log 10 p + Nat.log 10 q + 1) := by
      rw [pow_succ]; nlinarith only [hhi, h2ge]
    have := Nat.log_lt_of_lt_pow hM0 hM_le
    omega
  let e := Nat.log 10 u + Nat.log 10 p + Nat.log 10 q - Nat.log 10 M
  have heq : Nat.log 10 u + Nat.log 10 p + Nat.log 10 q = Nat.log 10 M + e := by omega
  have hpow_eq : 10 ^ (Nat.log 10 u + Nat.log 10 p + Nat.log 10 q) = 10 ^ Nat.log 10 M * 10 ^ e := by
    rw [heq, pow_add]
  have hwM := pal_at_log hM0 hMpal
  rw [show M % 10 = 4 from hM4] at hwM
  refine ⟨hlog_le, ?_, ?_⟩
  · apply Nat.lt_of_mul_lt_mul_right (a := 10 ^ Nat.log 10 M)
    rw [hpow_eq] at hhi
    have h1 := Nat.mul_le_mul_left (10 * 2 ^ (S.card + 2)) hwM.2.1
    linarith only [h1, hhi]
  · apply Nat.lt_of_mul_lt_mul_right (a := 10 ^ Nat.log 10 M)
    rw [hpow_eq] at hlo
    have h1 := Nat.mul_lt_mul_of_pos_left hwM.2.2 (show 0 < 2 ^ (S.card + 2) by positivity)
    linarith only [h1, hlo]

private lemma case_even_small_r_candidates {r e : ℕ} (hr2 : 2 ≤ r) (hr18 : r ≤ 18)
    (h1 : 40 * 2 ^ (r + 2) < 113 * 10 ^ e) (h2 : 9 * 10 ^ e < 5 * 2 ^ (r + 2)) :
    (r = 6 ∧ e = 2) ∨ (r = 9 ∧ e = 3) ∨ (r = 16 ∧ e = 5) := by
  have he_hi : e < 7 := by
    by_contra! hgt
    have h7 : 10 ^ 7 ≤ 10 ^ e := Nat.pow_le_pow_right (by decide) hgt
    have h20 : 2 ^ (r + 2) ≤ 2 ^ 20 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hall : ∀ r' : Fin 19, ∀ e' : Fin 7, 2 ≤ r'.val →
      40 * 2 ^ (r'.val + 2) < 113 * 10 ^ e'.val → 9 * 10 ^ e'.val < 5 * 2 ^ (r'.val + 2) →
      (r'.val = 6 ∧ e'.val = 2) ∨ (r'.val = 9 ∧ e'.val = 3) ∨ (r'.val = 16 ∧ e'.val = 5) := by decide +kernel
  exact hall ⟨r, by omega⟩ ⟨e, he_hi⟩ hr2 h1 h2

private lemma case_even_k4_kill (r e : ℕ)
    (hcheck :
      let rev := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
        (fun h f n => n % 10 * 10 ^ h + f (n / 10))
      let D := 1000
      let opts_b := fun v : ℕ =>
        let a := rev 4 v
        (a, a + 1) ::
          (if v = 11 then [(1200, 1200)]
           else if v = 101 then [(1020, 1020)] else [])
      let opts_p := fun v : ℕ =>
        let a := rev 4 v
        let L := Nat.log 10 v
        (a, a + 1) ::
          (if 100 ≤ v ∧ v < 10000 ∧ L % 2 = 0 ∧ v % 3 ≠ 0 ∧ a * 10 ^ L = v * D
           then [((v + 1) * (D / 10 ^ L), (v + 1) * (D / 10 ^ L))] else [])
      let l1 := (1, D, D) :: ([0, 1].flatMap fun d2 =>
        [0, 1].flatMap fun d3 =>
          let v := 11 + 100 * d2 + 1000 * d3
          (opts_b v).map fun X => (v, X.1, X.2))
      let l2 := (1, D, D) :: ([0, 1].flatMap fun d3 =>
        let v := 101 + 1000 * d3
        (opts_b v).map fun X => (v, X.1, X.2))
      let l3 := (1, D, D) :: (opts_b 1001).map fun X => (1001, X.1, X.2)
      let ql := [0, 1, 2, 3].flatMap fun d1 =>
        [0, 1, 2, 3].flatMap fun d2 =>
          [0, 1, 2, 3].map fun d3 =>
            3 + 10 * d1 + 100 * d2 + 1000 * d3
      let conv_le := fun a b bound : ℕ =>
        (List.range 4).all fun i =>
          decide (((List.range (i + 1)).map fun j =>
            (a / 10 ^ j % 10) * (b / 10 ^ (i - j) % 10)).sum ≤ bound)
      let ut := l1.flatMap fun t1 => l2.flatMap fun t2 => l3.filterMap fun t3 =>
        let u12 := (t1.1 * t2.1) % 10000
        let um := (t1.1 * t2.1 * t3.1) % 10000
        if conv_le t1.1 t2.1 1 && conv_le u12 t3.1 1 then
          some (um, ((t1.1 + 1) / 2 * ((t2.1 + 1) / 2) * ((t3.1 + 1) / 2)) % 5000,
                t1.2.1 * t2.2.1 * t3.2.1, t1.2.2 * t2.2.2 * t3.2.2)
        else none
      let pq_pairs := ql.flatMap fun pv => ql.filterMap fun qv =>
        if pv ≤ qv && conv_le pv qv 9 then some (pv, qv, (pv * qv) % 10000) else none
      let pow2 := 2 ^ (r + 2)
      let p10 := 10 ^ e
      (ut.all fun U =>
        let (um, m_mod, ulo, uhi) := U
        pq_pairs.all fun PQ =>
          let (pv, qv, pqm) := PQ
          if !conv_le um pqm 9 then true
          else
            let M_mod := (m_mod * ((pv + 1) / 2) * ((qv + 1) / 2)) % 5000
            (opts_p pv).all fun P => (opts_p qv).all fun Q =>
              [M_mod, M_mod + 5000].all fun Mc =>
                if Mc % 10 != 4 then true
                else
                  let ev := rev 4 Mc
                  !(decide (ulo * P.1 * Q.1 * p10 < (ev + 1) * D ^ 4 * pow2 ∧
                            ev * 100 * D ^ 6 * pow2 ≤ uhi * (D + 1) * (100 * D + 12) * P.2 * Q.2 * p10))) = true)
    {S : Finset ℕ} {p q : ℕ} (hcard : S.card = r)
    (hS : ∀ x ∈ S, x.Prime ∧ x % 10 = 1) (hp : p.Prime) (hq : q.Prime)
    (hp3 : p % 10 = 3) (hq3 : q % 10 = 3) (hgtp : 3 < p) (hgtq : 3 < q)
    (hbin : ∀ i, (∏ x ∈ S, x) / 10 ^ i % 10 ≤ 1)
    (hpal : ∀ d ∈ ((∏ x ∈ S, x) * (p * q)).divisors, Pal d)
    (hMpal : Pal ((∏ x ∈ S, (x + 1) / 2) * ((p + 1) / 2 * ((q + 1) / 2))))
    (hM4 : ((∏ x ∈ S, (x + 1) / 2) * ((p + 1) / 2 * ((q + 1) / 2))) % 10 = 4)
    (he : Nat.log 10 (∏ x ∈ S, x) + Nat.log 10 p + Nat.log 10 q -
          Nat.log 10 ((∏ x ∈ S, (x + 1) / 2) * ((p + 1) / 2 * ((q + 1) / 2))) = e) :
    False := by
  -- WLOG p % 10000 ≤ q % 10000 (by swapping p and q)
  suffices hsym : ∀ p q : ℕ, p.Prime → q.Prime → p % 10 = 3 → q % 10 = 3 → 3 < p → 3 < q →
      p % 10000 ≤ q % 10000 →
      (∀ d ∈ ((∏ x ∈ S, x) * (p * q)).divisors, Pal d) →
      Pal ((∏ x ∈ S, (x + 1) / 2) * ((p + 1) / 2 * ((q + 1) / 2))) →
      ((∏ x ∈ S, (x + 1) / 2) * ((p + 1) / 2 * ((q + 1) / 2))) % 10 = 4 →
      Nat.log 10 (∏ x ∈ S, x) + Nat.log 10 p + Nat.log 10 q -
        Nat.log 10 ((∏ x ∈ S, (x + 1) / 2) * ((p + 1) / 2 * ((q + 1) / 2))) = e → False by
    rcases le_total (p % 10000) (q % 10000) with hle | hle
    · exact hsym p q hp hq hp3 hq3 hgtp hgtq hle hpal hMpal hM4 he
    · rw [mul_comm p q] at hpal
      rw [mul_comm ((p + 1) / 2) ((q + 1) / 2)] at hMpal hM4 he
      have he' : Nat.log 10 (∏ x ∈ S, x) + Nat.log 10 q + Nat.log 10 p -
          Nat.log 10 ((∏ x ∈ S, (x + 1) / 2) * ((q + 1) / 2 * ((p + 1) / 2))) = e := by omega
      exact hsym q p hq hp hq3 hp3 hgtq hgtp hle hpal hMpal hM4 he'
  clear hp hq hp3 hq3 hgtp hgtq hpal hMpal hM4 he p q
  intro p q hp hq hp3 hq3 hgtp hgtq hpq_le hpal hMpal hM4 he
  let u := ∏ x ∈ S, x
  let m := ∏ x ∈ S, (x + 1) / 2
  let M := m * ((p + 1) / 2 * ((q + 1) / 2))
  have hu0 : u ≠ 0 := prod_ne_zero (fun x hx => (hS x hx).1)
  have hu1 : u % 10 = 1 := prod_mod_ten_eq_one (fun x hx => (hS x hx).2)
  have ht0 : u * (p * q) ≠ 0 := Nat.mul_ne_zero hu0 (Nat.mul_ne_zero hp.ne_zero hq.ne_zero)
  have hM0 : M ≠ 0 := by intro h; change M % 10 = 4 at hM4; omega
  have pu := pal_of_dvd ht0 hpal (dvd_mul_right _ _)
  have pp := pal_of_dvd ht0 hpal ((dvd_mul_right p q).trans (dvd_mul_left _ _))
  have pq := pal_of_dvd ht0 hpal ((dvd_mul_left q p).trans (dvd_mul_left _ _))
  have ppq := pal_of_dvd ht0 hpal (dvd_mul_left _ _)
  have pupq := pal_of_dvd ht0 hpal dvd_rfl
  obtain ⟨hlog_le, _⟩ := case_even_mantissa hS hp hq hp3 hq3 hgtp hgtq hbin hpal hMpal hM4
  obtain ⟨t1, ht1, t2, ht2, t3, ht3, hum, hmm, hulo, huhi⟩ :=
    u_decomp_k4 (k := 4) ht0 hS (dvd_mul_right _ _) hpal hbin (by decide) (by decide)
  obtain ⟨P, hP, hPlo, hPhi⟩ := factor_window_p3 (k := 4) hp hp3 hgtp pp (by decide)
  obtain ⟨Q, hQ, hQlo, hQhi⟩ := factor_window_p3 (k := 4) hq hq3 hgtq pq (by decide)
  let rev := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun h f n => n % 10 * 10 ^ h + f (n / 10))
  have rz : ∀ n, rev 0 n = 0 := fun _ => rfl
  have rs : ∀ h n, rev (h + 1) n = n % 10 * 10 ^ h + rev h (n / 10) := fun _ _ => rfl
  let pv := p % 10000
  let qv := q % 10000
  have hdigs := three_digits_le hp hq hp3 hq3 pp pq ppq
  have hpv_mem : pv ∈ [0, 1, 2, 3].flatMap fun d1 => [0, 1, 2, 3].flatMap fun d2 =>
      [0, 1, 2, 3].map fun d3 => 3 + 10 * d1 + 100 * d2 + 1000 * d3 := by
    have hd1 := (hdigs 1).1; rw [pow_one] at hd1
    have hd2 := (hdigs 2).1; rw [show (10 : ℕ) ^ 2 = 100 by decide] at hd2
    have hd3 := (hdigs 3).1; rw [show (10 : ℕ) ^ 3 = 1000 by decide] at hd3
    rw [List.mem_flatMap]; refine ⟨p / 10 % 10, by simp; omega, ?_⟩
    rw [List.mem_flatMap]; refine ⟨p / 100 % 10, by simp; omega, ?_⟩
    rw [List.mem_map]; refine ⟨p / 1000 % 10, by simp; omega, by dsimp only [pv]; omega⟩
  have hqv_mem : qv ∈ [0, 1, 2, 3].flatMap fun d1 => [0, 1, 2, 3].flatMap fun d2 =>
      [0, 1, 2, 3].map fun d3 => 3 + 10 * d1 + 100 * d2 + 1000 * d3 := by
    have hd1 := (hdigs 1).2; rw [pow_one] at hd1
    have hd2 := (hdigs 2).2; rw [show (10 : ℕ) ^ 2 = 100 by decide] at hd2
    have hd3 := (hdigs 3).2; rw [show (10 : ℕ) ^ 3 = 1000 by decide] at hd3
    rw [List.mem_flatMap]; refine ⟨q / 10 % 10, by simp; omega, ?_⟩
    rw [List.mem_flatMap]; refine ⟨q / 100 % 10, by simp; omega, ?_⟩
    rw [List.mem_map]; refine ⟨q / 1000 % 10, by simp; omega, by dsimp only [qv]; omega⟩
  have mod_dig (a i : ℕ) (hi : i < 4) : a % 10000 / 10 ^ i % 10 = a / 10 ^ i % 10 := by
    have hpow : (10000 : ℕ) = 10 ^ i * (10 * 10 ^ (4 - i - 1)) := by
      have : (10000 : ℕ) = 10 ^ 4 := by decide
      rw [this, ← pow_succ', ← pow_add]; congr 1; omega
    rw [hpow, Nat.mul_comm (10 ^ i), Nat.mod_mul_left_div_self,
      Nat.mod_mod_of_dvd _ (dvd_mul_right 10 _)]
  have hconv_pq : (List.range 4).all (fun i =>
      decide (((List.range (i + 1)).map fun j =>
        (pv / 10 ^ j % 10) * (qv / 10 ^ (i - j) % 10)).sum ≤ 9)) = true := by
    rw [List.all_eq_true]; intro i hi; rw [List.mem_range] at hi; rw [decide_eq_true_eq]
    have hsum_eq : ((List.range (i + 1)).map fun j =>
        (pv / 10 ^ j % 10) * (qv / 10 ^ (i - j) % 10)).sum =
        ∑ j ∈ range (i + 1), (p / 10 ^ j % 10) * (q / 10 ^ (i - j) % 10) := by
      rw [list_range_sum]; apply Finset.sum_congr rfl; intro j hj; rw [mem_range] at hj
      rw [mod_dig p j (by omega), mod_dig q (i - j) (by omega)]
    rw [hsum_eq, conv_range_eq hp.ne_zero hq.ne_zero pp pq ppq (by rw [hp3, hq3]; decide) i]
    omega
  have hconv_upq : (List.range 4).all (fun i =>
      decide (((List.range (i + 1)).map fun j =>
        ((t1.1 * t2.1 * t3.1 % 10000) / 10 ^ j % 10) * ((pv * qv % 10000) / 10 ^ (i - j) % 10)).sum ≤ 9)) = true := by
    rw [List.all_eq_true]; intro i hi; rw [List.mem_range] at hi; rw [decide_eq_true_eq]
    have hum' : u % 10000 = t1.1 * t2.1 * t3.1 % 10000 := hum
    have hpqm' : pv * qv % 10000 = p * q % 10000 := by dsimp only [pv, qv]; simp [Nat.mul_mod]
    rw [← hum', hpqm']
    have hsum_eq : ((List.range (i + 1)).map fun j =>
        (u % 10000 / 10 ^ j % 10) * (p * q % 10000 / 10 ^ (i - j) % 10)).sum =
        ∑ j ∈ range (i + 1), (u / 10 ^ j % 10) * (p * q / 10 ^ (i - j) % 10) := by
      rw [list_range_sum]; apply Finset.sum_congr rfl; intro j hj; rw [mem_range] at hj
      rw [mod_dig u j (by omega), mod_dig (p * q) (i - j) (by omega)]
    rw [hsum_eq, conv_range_eq hu0 (Nat.mul_ne_zero hp.ne_zero hq.ne_zero) pu ppq pupq
      (by rw [hu1, Nat.mul_mod, hp3, hq3]; decide) i]
    omega
  have hconv_u : (List.range 4).all (fun i =>
      decide (((List.range (i + 1)).map fun j =>
        (t1.1 / 10 ^ j % 10) * (t2.1 / 10 ^ (i - j) % 10)).sum ≤ 1)) = true ∧
      (List.range 4).all (fun i =>
        decide (((List.range (i + 1)).map fun j =>
          ((t1.1 * t2.1 % 10000) / 10 ^ j % 10) * (t3.1 / 10 ^ (i - j) % 10)).sum ≤ 1)) = true := by
    have hbin_um : (List.range 4).all (fun i => decide ((t1.1 * t2.1 * t3.1 % 10000) / 10 ^ i % 10 ≤ 1)) = true := by
      rw [List.all_eq_true]; intro i hi; rw [List.mem_range] at hi; rw [decide_eq_true_eq]
      have hum' : u % 10000 = t1.1 * t2.1 * t3.1 % 10000 := hum
      rw [← hum', mod_dig u i hi]; exact hbin i
    have hall :
        let rev' := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
          (fun h f n => n % 10 * 10 ^ h + f (n / 10))
        let opts' := fun v : ℕ =>
          let a := rev' 4 v
          (a, a + 1) :: (if v = 11 then [(1200, 1200)] else if v = 101 then [(1020, 1020)] else [])
        let l1' := (1, 1000, 1000) :: ([0, 1].flatMap fun d2 => [0, 1].flatMap fun d3 =>
            let v := 11 + 100 * d2 + 1000 * d3; (opts' v).map fun X => (v, X.1, X.2))
        let l2' := (1, 1000, 1000) :: ([0, 1].flatMap fun d3 =>
            let v := 101 + 1000 * d3; (opts' v).map fun X => (v, X.1, X.2))
        let l3' := (1, 1000, 1000) :: (opts' 1001).map fun X => (1001, X.1, X.2)
        (l1'.all fun a => l2'.all fun b => l3'.all fun c =>
          !((List.range 4).all fun i => decide ((a.1 * b.1 * c.1 % 10000) / 10 ^ i % 10 ≤ 1)) ||
          (((List.range 4).all fun i => decide (((List.range (i + 1)).map fun j =>
              (a.1 / 10 ^ j % 10) * (b.1 / 10 ^ (i - j) % 10)).sum ≤ 1)) &&
           ((List.range 4).all fun i => decide (((List.range (i + 1)).map fun j =>
              ((a.1 * b.1 % 10000) / 10 ^ j % 10) * (c.1 / 10 ^ (i - j) % 10)).sum ≤ 1)))) = true := by
      decide +kernel
    have h1 := List.all_eq_true.mp hall t1 (by simpa using ht1)
    have h2 := List.all_eq_true.mp h1 t2 (by simpa using ht2)
    have h3 := List.all_eq_true.mp h2 t3 (by simpa using ht3)
    simp only [hbin_um, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h3
    exact h3
  have hM_mod : M % 5000 =
      (((t1.1 + 1) / 2 * ((t2.1 + 1) / 2) * ((t3.1 + 1) / 2)) % 5000 * ((pv + 1) / 2) * ((qv + 1) / 2)) % 5000 := by
    have hp_h : (p + 1) / 2 % 5000 = (pv + 1) / 2 % 5000 := half_congr_mod (k := 4) (Nat.odd_iff.mpr (by omega)) (by decide)
    have hq_h : (q + 1) / 2 % 5000 = (qv + 1) / 2 % 5000 := half_congr_mod (k := 4) (Nat.odd_iff.mpr (by omega)) (by decide)
    have hmm' : m % 5000 = ((t1.1 + 1) / 2 * ((t2.1 + 1) / 2) * ((t3.1 + 1) / 2)) % 5000 := hmm
    dsimp only [M]
    rw [← Nat.mul_assoc, Nat.mul_mod, Nat.mul_mod m, hmm', hp_h, hq_h]
    simp only [Nat.mul_mod, Nat.mod_mod]
  have hM_cand : M % 10000 =
      (((t1.1 + 1) / 2 * ((t2.1 + 1) / 2) * ((t3.1 + 1) / 2)) % 5000 * ((pv + 1) / 2) * ((qv + 1) / 2)) % 5000 ∨
      M % 10000 =
      (((t1.1 + 1) / 2 * ((t2.1 + 1) / 2) * ((t3.1 + 1) / 2)) % 5000 * ((pv + 1) / 2) * ((qv + 1) / 2)) % 5000 + 5000 := by
    omega
  have hwM := high_window rev rz rs hM0 hMpal rfl 3
  change rev 4 M * _ ≤ _ ∧ _ < (rev 4 M + 1) * _ at hwM
  rw [← rev_mod rev rz rs 4 M] at hwM
  have hpow2M : 2 ^ (r + 2) * M = (∏ x ∈ S, (x + 1)) * ((p + 1) * (q + 1)) := by
    rw [← hcard]
    have hm2 := two_pow_mul_m (fun x hx => (hS x hx).2)
    have hp2 : 2 * ((p + 1) / 2) = p + 1 := by omega
    have hq2 : 2 * ((q + 1) / 2) = q + 1 := by omega
    calc
      2 ^ (S.card + 2) * M = (2 ^ S.card * m) * ((2 * ((p + 1) / 2)) * (2 * ((q + 1) / 2))) := by
        rw [pow_add]; ring
      _ = (∏ x ∈ S, (x + 1)) * ((p + 1) * (q + 1)) := by rw [hm2, hp2, hq2]
  have heq_log : Nat.log 10 u + Nat.log 10 p + Nat.log 10 q = Nat.log 10 M + e := by
    change Nat.log 10 M ≤ Nat.log 10 u + Nat.log 10 p + Nat.log 10 q at hlog_le
    change Nat.log 10 u + Nat.log 10 p + Nat.log 10 q - Nat.log 10 M = e at he
    omega
  have hpow_log : 10 ^ Nat.log 10 u * (10 ^ Nat.log 10 p * 10 ^ Nat.log 10 q) = 10 ^ Nat.log 10 M * 10 ^ e := by
    rw [← pow_add, ← pow_add, ← Nat.add_assoc, heq_log, pow_add]
  have hulo' : (t1.2.1 * t2.2.1 * t3.2.1) * 10 ^ Nat.log 10 u ≤ (∏ x ∈ S, (x + 1)) * 1000 ^ 3 := hulo
  have huhi' : 100 * 1000 ^ 2 * ((∏ x ∈ S, (x + 1)) * 1000 ^ 3) ≤
      (t1.2.2 * t2.2.2 * t3.2.2) * (1000 + 1) * (100 * 1000 + 12) * 10 ^ Nat.log 10 u := huhi
  have hPlo' : P.1 * 10 ^ Nat.log 10 p ≤ (p + 1) * 1000 := hPlo
  have hPhi' : (p + 1) * 1000 ≤ P.2 * 10 ^ Nat.log 10 p := hPhi
  have hQlo' : Q.1 * 10 ^ Nat.log 10 q ≤ (q + 1) * 1000 := hQlo
  have hQhi' : (q + 1) * 1000 ≤ Q.2 * 10 ^ Nat.log 10 q := hQhi
  have hwM1 : rev 4 (M % 10000) * 10 ^ Nat.log 10 M ≤ M * 1000 :=
    by simpa only [show (10 : ℕ) ^ 4 = 10000 by decide, show (10 : ℕ) ^ 3 = 1000 by decide] using hwM.1
  have hwM2 : M * 1000 < (rev 4 (M % 10000) + 1) * 10 ^ Nat.log 10 M :=
    by simpa only [show (10 : ℕ) ^ 4 = 10000 by decide, show (10 : ℕ) ^ 3 = 1000 by decide] using hwM.2
  have hbd_lo : (t1.2.1 * t2.2.1 * t3.2.1) * P.1 * Q.1 * 10 ^ e < (rev 4 (M % 10000) + 1) * 1000 ^ 4 * 2 ^ (r + 2) := by
    apply Nat.lt_of_mul_lt_mul_right (a := 10 ^ Nat.log 10 M)
    have h1 := Nat.mul_le_mul hulo' (Nat.mul_le_mul hPlo' hQlo')
    have h2 : (t1.2.1 * t2.2.1 * t3.2.1) * P.1 * Q.1 * 10 ^ e * 10 ^ Nat.log 10 M ≤
        2 ^ (r + 2) * (M * 1000) * 1000 ^ 4 := by
      calc
        (t1.2.1 * t2.2.1 * t3.2.1) * P.1 * Q.1 * 10 ^ e * 10 ^ Nat.log 10 M
          = (t1.2.1 * t2.2.1 * t3.2.1) * P.1 * Q.1 * (10 ^ Nat.log 10 M * 10 ^ e) := by ring
        _ = ((t1.2.1 * t2.2.1 * t3.2.1) * 10 ^ Nat.log 10 u) *
            ((P.1 * 10 ^ Nat.log 10 p) * (Q.1 * 10 ^ Nat.log 10 q)) := by rw [← hpow_log]; ring
        _ ≤ ((∏ x ∈ S, (x + 1)) * 1000 ^ 3) * (((p + 1) * 1000) * ((q + 1) * 1000)) := h1
        _ = ((∏ x ∈ S, (x + 1)) * ((p + 1) * (q + 1))) * 1000 ^ 5 := by ring
        _ = 2 ^ (r + 2) * (M * 1000) * 1000 ^ 4 := by rw [← hpow2M]; ring
    have h3 : 2 ^ (r + 2) * (M * 1000) < 2 ^ (r + 2) * ((rev 4 (M % 10000) + 1) * 10 ^ Nat.log 10 M) :=
      Nat.mul_lt_mul_of_pos_left hwM2 (by positivity)
    have h4 := Nat.mul_lt_mul_of_pos_right h3 (show 0 < (1000 : ℕ) ^ 4 by decide)
    linarith only [h2, h4]
  have hbd_hi : rev 4 (M % 10000) * 100 * 1000 ^ 6 * 2 ^ (r + 2) ≤
      (t1.2.2 * t2.2.2 * t3.2.2) * (1000 + 1) * (100 * 1000 + 12) * P.2 * Q.2 * 10 ^ e := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 10 ^ Nat.log 10 M by positivity)
    have h1 := Nat.mul_le_mul huhi' (Nat.mul_le_mul hPhi' hQhi')
    have h2 : 100 * 1000 ^ 6 * 2 ^ (r + 2) * (M * 1000) ≤
        (t1.2.2 * t2.2.2 * t3.2.2) * (1000 + 1) * (100 * 1000 + 12) * P.2 * Q.2 * 10 ^ e * 10 ^ Nat.log 10 M := by
      calc
        100 * 1000 ^ 6 * 2 ^ (r + 2) * (M * 1000)
          = 100 * 1000 ^ 7 * (2 ^ (r + 2) * M) := by ring
        _ = (100 * 1000 ^ 2 * ((∏ x ∈ S, (x + 1)) * 1000 ^ 3)) * (((p + 1) * 1000) * ((q + 1) * 1000)) := by
            rw [hpow2M]; ring
        _ ≤ ((t1.2.2 * t2.2.2 * t3.2.2) * (1000 + 1) * (100 * 1000 + 12) * 10 ^ Nat.log 10 u) *
            ((P.2 * 10 ^ Nat.log 10 p) * (Q.2 * 10 ^ Nat.log 10 q)) := h1
        _ = (t1.2.2 * t2.2.2 * t3.2.2) * (1000 + 1) * (100 * 1000 + 12) * P.2 * Q.2 *
            (10 ^ Nat.log 10 u * (10 ^ Nat.log 10 p * 10 ^ Nat.log 10 q)) := by ring
        _ = (t1.2.2 * t2.2.2 * t3.2.2) * (1000 + 1) * (100 * 1000 + 12) * P.2 * Q.2 * 10 ^ e * 10 ^ Nat.log 10 M := by
          rw [hpow_log]; ring
    have h3 := Nat.mul_le_mul_left (100 * 1000 ^ 6 * 2 ^ (r + 2)) hwM1
    linarith only [h2, h3]
  -- Instantiate hcheck!
  dsimp only at hcheck
  have hU_mem : (t1.1 * t2.1 * t3.1 % 10000,
      ((t1.1 + 1) / 2 * ((t2.1 + 1) / 2) * ((t3.1 + 1) / 2)) % 5000,
      t1.2.1 * t2.2.1 * t3.2.1, t1.2.2 * t2.2.2 * t3.2.2) ∈
      (((1, 1000, 1000) :: ([0, 1].flatMap fun d2 => [0, 1].flatMap fun d3 =>
        let v := 11 + 100 * d2 + 1000 * d3
        ((rev 4 v, rev 4 v + 1) :: (if v = 11 then [(1200, 1200)] else if v = 101 then [(1020, 1020)] else [])).map fun X => (v, X.1, X.2))).flatMap fun t1 =>
      ((1, 1000, 1000) :: ([0, 1].flatMap fun d3 =>
        let v := 101 + 1000 * d3
        ((rev 4 v, rev 4 v + 1) :: (if v = 11 then [(1200, 1200)] else if v = 101 then [(1020, 1020)] else [])).map fun X => (v, X.1, X.2))).flatMap fun t2 =>
      ((1, 1000, 1000) :: (((rev 4 1001, rev 4 1001 + 1) :: (if (1001 : ℕ) = 11 then [(1200, 1200)] else if (1001 : ℕ) = 101 then [(1020, 1020)] else [])).map fun X => (1001, X.1, X.2))).filterMap fun t3 =>
        let u12 := (t1.1 * t2.1) % 10000
        let um := (t1.1 * t2.1 * t3.1) % 10000
        if ((List.range 4).all fun i => decide (((List.range (i + 1)).map fun j => (t1.1 / 10 ^ j % 10) * (t2.1 / 10 ^ (i - j) % 10)).sum ≤ 1)) &&
           ((List.range 4).all fun i => decide (((List.range (i + 1)).map fun j => (u12 / 10 ^ j % 10) * (t3.1 / 10 ^ (i - j) % 10)).sum ≤ 1)) then
          some (um, ((t1.1 + 1) / 2 * ((t2.1 + 1) / 2) * ((t3.1 + 1) / 2)) % 5000,
                t1.2.1 * t2.2.1 * t3.2.1, t1.2.2 * t2.2.2 * t3.2.2)
        else none) := by
    rw [List.mem_flatMap]; refine ⟨t1, by simpa using ht1, ?_⟩
    rw [List.mem_flatMap]; refine ⟨t2, by simpa using ht2, ?_⟩
    rw [List.mem_filterMap]; refine ⟨t3, by simpa using ht3, ?_⟩
    simp only [hconv_u.1, hconv_u.2, Bool.and_self, ↓reduceIte]
  have hPQ_mem : (pv, qv, (pv * qv) % 10000) ∈
      (([0, 1, 2, 3].flatMap fun d1 => [0, 1, 2, 3].flatMap fun d2 => [0, 1, 2, 3].map fun d3 => 3 + 10 * d1 + 100 * d2 + 1000 * d3).flatMap fun pv =>
       ([0, 1, 2, 3].flatMap fun d1 => [0, 1, 2, 3].flatMap fun d2 => [0, 1, 2, 3].map fun d3 => 3 + 10 * d1 + 100 * d2 + 1000 * d3).filterMap fun qv =>
        if decide (pv ≤ qv) && ((List.range 4).all fun i => decide (((List.range (i + 1)).map fun j => (pv / 10 ^ j % 10) * (qv / 10 ^ (i - j) % 10)).sum ≤ 9))
        then some (pv, qv, (pv * qv) % 10000) else none) := by
    rw [List.mem_flatMap]; refine ⟨pv, hpv_mem, ?_⟩
    rw [List.mem_filterMap]; refine ⟨qv, hqv_mem, ?_⟩
    have hpq_le' : pv ≤ qv := hpq_le
    simp only [decide_eq_true hpq_le', hconv_pq, Bool.and_self, ↓reduceIte]
  have h1 := List.all_eq_true.mp hcheck _ hU_mem
  have h2 := List.all_eq_true.mp h1 _ hPQ_mem
  dsimp only at h2
  simp only [hconv_upq, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h2
  have h3 := List.all_eq_true.mp h2 P (by simpa using hP)
  have h4 := List.all_eq_true.mp h3 Q (by simpa using hQ)
  have hMc_mem : M % 10000 ∈ [((t1.1 + 1) / 2 * ((t2.1 + 1) / 2) * ((t3.1 + 1) / 2)) % 5000 * ((pv + 1) / 2) * ((qv + 1) / 2) % 5000,
      ((t1.1 + 1) / 2 * ((t2.1 + 1) / 2) * ((t3.1 + 1) / 2)) % 5000 * ((pv + 1) / 2) * ((qv + 1) / 2) % 5000 + 5000] := by
    rw [List.mem_cons, List.mem_singleton]; exact hM_cand
  have h5 := List.all_eq_true.mp h4 (M % 10000) hMc_mem
  have hM10_4 : M % 10000 % 10 = 4 := by
    rw [Nat.mod_mod_of_dvd _ (by decide : 10 ∣ 10000)]; exact hM4
  rw [hM10_4] at h5
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true',
    decide_eq_false_iff_not] at h5
  exact h5 ⟨hbd_lo, hbd_hi⟩

-- Dedicated elimination of r = 9 in H3 (k = 2..9, max 44 rows per level).
private lemma r9_u_mod100 {S : Finset ℕ} {p q : ℕ} (hcard : S.card = 9)
    (hS : ∀ x ∈ S, x.Prime ∧ x % 10 = 1) (hp : p.Prime) (hq : q.Prime)
    (hp3 : p % 10 = 3) (hq3 : q % 10 = 3) (hgtp : 3 < p) (hgtq : 3 < q)
    (hbin : ∀ i, (∏ x ∈ S, x) / 10 ^ i % 10 ≤ 1)
    (hpal : ∀ d ∈ ((∏ x ∈ S, x) * (p * q)).divisors, Pal d)
    (hMpal : Pal ((∏ x ∈ S, (x + 1) / 2) * ((p + 1) / 2 * ((q + 1) / 2))))
    (hM4 : ((∏ x ∈ S, (x + 1) / 2) * ((p + 1) / 2 * ((q + 1) / 2))) % 10 = 4)
    (he3 : Nat.log 10 (∏ x ∈ S, x) + Nat.log 10 p + Nat.log 10 q -
           Nat.log 10 ((∏ x ∈ S, (x + 1) / 2) * ((p + 1) / 2 * ((q + 1) / 2))) = 3) :
    (∏ x ∈ S, x) % 100 = 1 := by
  let u := ∏ x ∈ S, x
  let m := ∏ x ∈ S, (x + 1) / 2
  let M := m * ((p + 1) / 2 * ((q + 1) / 2))
  have hu0 : u ≠ 0 := prod_ne_zero (fun x hx => (hS x hx).1)
  have hu1 : u % 10 = 1 := prod_mod_ten_eq_one (fun x hx => (hS x hx).2)
  have ht0 : u * (p * q) ≠ 0 := Nat.mul_ne_zero hu0 (Nat.mul_ne_zero hp.ne_zero hq.ne_zero)
  have hM0 : M ≠ 0 := by intro h; change M % 10 = 4 at hM4; omega
  have pu := pal_of_dvd ht0 hpal (dvd_mul_right _ _)
  have pp := pal_of_dvd ht0 hpal ((dvd_mul_right p q).trans (dvd_mul_left _ _))
  have pq := pal_of_dvd ht0 hpal ((dvd_mul_left q p).trans (dvd_mul_left _ _))
  have ppq := pal_of_dvd ht0 hpal (dvd_mul_left _ _)
  have pupq := pal_of_dvd ht0 hpal dvd_rfl
  by_contra hne
  have hd1u : u / 10 % 10 = 1 := by have := hbin 1; rw [pow_one] at this; omega
  have hu100 : u % 100 = 11 := by omega
  have hdisj := upq_disjoint hu0 hp.ne_zero hq.ne_zero hu1 hp3 hq3 pu ppq pupq (i := 1) (by decide)
  rw [pow_one, hd1u] at hdisj
  have hpq1 : p * q / 10 % 10 = 0 := by omega
  have hcf := ends_le_mul hp.ne_zero hq.ne_zero pp pq ppq (by rw [hp3, hq3]; decide) (i := 1) (by decide)
  rw [pow_one, hp3, hq3, hpq1] at hcf
  have hp100 : p % 100 = 3 := by omega
  have hq100 : q % 100 = 3 := by omega
  -- Exactly one factor x in S has x % 100 = 11, all others have x % 100 = 1, so m % 50 = 6.
  obtain ⟨t1, ht1, t2, ht2, t3, ht3, hum, hmm, _, _⟩ :=
    u_decomp_k4 (k := 2) ht0 hS (dvd_mul_right _ _) hpal hbin (by decide) (by decide)
  have ht2_eq : t2.1 = 1 := by simp at ht2; rcases ht2 with rfl; rfl
  have ht3_eq : t3.1 = 1 := by simp at ht3; rcases ht3 with rfl; rfl
  have ht1_eq : t1.1 = 11 := by
    have : t1.1 = 1 ∨ t1.1 = 11 := by simp at ht1; rcases ht1 with rfl | rfl | rfl <;> simp
    rcases this with h | h
    · rw [h, ht2_eq, ht3_eq] at hum; omega
    · exact h
  have hm50 : m % 50 = 6 := by
    change m % 50 = _ at hmm
    rw [ht1_eq, ht2_eq, ht3_eq] at hmm; simpa using hmm
  have hM50 : M % 50 = 24 := by
    have hp50 : (p + 1) / 2 % 50 = 2 := by omega
    have hq50 : (q + 1) / 2 % 50 = 2 := by omega
    dsimp only [M]
    rw [Nat.mul_mod, Nat.mul_mod ((p + 1) / 2), hm50, hp50, hq50]
  have hM100 : M % 100 = 24 ∨ M % 100 = 74 := by omega
  let rev := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun h f n => n % 10 * 10 ^ h + f (n / 10))
  have rz : ∀ n, rev 0 n = 0 := fun _ => rfl
  have rs : ∀ h n, rev (h + 1) n = n % 10 * 10 ^ h + rev h (n / 10) := fun _ _ => rfl
  have hwM := (high_window rev rz rs hM0 hMpal rfl 1).2
  change M * 10 < (rev 2 M + 1) * 10 ^ Nat.log 10 M at hwM
  rw [← rev_mod rev rz rs 2 M, show (10 : ℕ) ^ 2 = 100 by decide] at hwM
  have hrevM : rev 2 (M % 100) ≤ 47 := by
    rcases hM100 with h | h <;> rw [h] <;> decide
  have hwM48 : M * 10 < 48 * 10 ^ Nat.log 10 M :=
    hwM.trans_le (Nat.mul_le_mul_right _ (by omega))
  have hwu := (high_window rev rz rs hu0 pu rfl 1).1
  change rev 2 u * 10 ^ Nat.log 10 u ≤ u * 10 at hwu
  rw [← rev_mod rev rz rs 2 u, show (10 : ℕ) ^ 2 = 100 by decide, hu100] at hwu
  have hrevu : rev 2 11 = 11 := by decide
  rw [hrevu] at hwu
  have hwp := (pal_at_log hp.ne_zero pp).2.1; rw [hp3] at hwp
  have hwq := (pal_at_log hq.ne_zero pq).2.1; rw [hq3] at hwq
  have hlog_le := (case_even_mantissa hS hp hq hp3 hq3 hgtp hgtq hbin hpal hMpal hM4).1
  have heq_log : Nat.log 10 u + Nat.log 10 p + Nat.log 10 q = Nat.log 10 M + 3 := by
    change Nat.log 10 M ≤ Nat.log 10 u + Nat.log 10 p + Nat.log 10 q at hlog_le
    change Nat.log 10 u + Nat.log 10 p + Nat.log 10 q - Nat.log 10 M = 3 at he3
    omega
  have hpow_log : 10 ^ Nat.log 10 u * 10 ^ Nat.log 10 p * 10 ^ Nat.log 10 q = 1000 * 10 ^ Nat.log 10 M := by
    rw [← pow_add, ← pow_add, heq_log, pow_add]; ring
  have hpow2M : 2048 * M = (∏ x ∈ S, (x + 1)) * ((p + 1) * (q + 1)) := by
    have hm2 := two_pow_mul_m (fun x hx => (hS x hx).2)
    rw [hcard] at hm2
    have hp2 : 2 * ((p + 1) / 2) = p + 1 := by omega
    have hq2 : 2 * ((q + 1) / 2) = q + 1 := by omega
    calc
      2048 * M = (2 ^ 9 * m) * ((2 * ((p + 1) / 2)) * (2 * ((q + 1) / 2))) := by ring
      _ = (∏ x ∈ S, (x + 1)) * ((p + 1) * (q + 1)) := by rw [hm2, hp2, hq2]
  have hlo : 99 * (1000 * 10 ^ Nat.log 10 M) ≤ 2048 * (M * 10) := by
    have h1 := Nat.mul_le_mul (Nat.mul_le_mul hwu hwp) hwq
    have h2 : u * (p * q) ≤ 2048 * M := by
      rw [hpow2M]
      exact Nat.mul_le_mul (prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.le_succ _))
        (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _))
    rw [← hpow_log]
    linarith only [h1, h2]
  have hhi : 2048 * (M * 10) < 2048 * (48 * 10 ^ Nat.log 10 M) :=
    Nat.mul_lt_mul_of_pos_left hwM48 (by decide)
  have hpos : 0 < 10 ^ Nat.log 10 M := by positivity
  nlinarith only [hlo, hhi, hpos]

private lemma r9_u_mod_step {S : Finset ℕ} {t k : ℕ} (ht : t ≠ 0)
    (hS : ∀ x ∈ S, x.Prime ∧ x % 10 = 1) (hdvd : (∏ x ∈ S, x) ∣ t)
    (hpal : ∀ d ∈ t.divisors, Pal d) (hbin : ∀ i, (∏ x ∈ S, x) / 10 ^ i % 10 ≤ 1)
    (hk : 2 ≤ k) (hu_prev : (∏ x ∈ S, x) % 10 ^ (k - 1) = 1) :
    (∀ x ∈ S, x % 10 ^ (k - 1) = 1 ∧ k - 1 ≤ Nat.log 10 x) ∧
    (∏ x ∈ S, (x + 1) / 2) % (5 * 10 ^ (k - 1)) =
      (if (∏ x ∈ S, x) / 10 ^ (k - 1) % 10 = 0 then 1 else (1 + 5 * 10 ^ (k - 2)) % (5 * 10 ^ (k - 1))) := by
  let u := ∏ x ∈ S, x
  have hu0 : u ≠ 0 := prod_ne_zero (fun x hx => (hS x hx).1)
  have hu1 : u % 10 = 1 := prod_mod_ten_eq_one (fun x hx => (hS x hx).2)
  have pu := pal_of_dvd ht hpal hdvd
  have hS_prev : ∀ x ∈ S, x % 10 ^ (k - 1) = 1 ∧ k - 1 ≤ Nat.log 10 x := by
    intro x hx
    let y := ∏ z ∈ S.erase x, z
    have hxy : x * y = u := Finset.mul_prod_erase S id hx
    have hy0 : y ≠ 0 := prod_ne_zero (fun z hz => (hS z (mem_of_mem_erase hz)).1)
    have hym : y % 10 = 1 := prod_mod_ten_eq_one (fun z hz => (hS z (mem_of_mem_erase hz)).2)
    have hx1 := hS x hx
    have px := pal_of_dvd ht hpal ((hxy ▸ dvd_mul_right x y).trans hdvd)
    have py := pal_of_dvd ht hpal ((hxy ▸ dvd_mul_left y x).trans hdvd)
    have hdig0 : ∀ i, 0 < i → i < k - 1 → x / 10 ^ i % 10 = 0 := by
      intro i hi hilt
      have hle := ends_le_mul hx1.1.ne_zero hy0 px py (hxy ▸ pu) (by rw [hx1.2, hym]; decide) hi
      rw [hx1.2, hym, hxy] at hle
      have hu_di : u / 10 ^ i % 10 = 0 := by
        have hpow : 10 ^ (k - 1) = 10 ^ i * (10 * 10 ^ (k - 1 - i - 1)) := by
          rw [← pow_succ', ← pow_add]; congr 1; omega
        have h1 : u % 10 ^ (k - 1) / 10 ^ i % 10 = u / 10 ^ i % 10 := by
          rw [hpow, Nat.mul_comm (10 ^ i), Nat.mod_mul_left_div_self,
            Nat.mod_mod_of_dvd _ (dvd_mul_right 10 _)]
        rw [← h1, hu_prev]
        have : 1 < 10 ^ i := Nat.one_lt_pow (by omega) (by decide)
        rw [Nat.div_eq_of_lt this]
      omega
    have hx_mod : x % 10 ^ (k - 1) = 1 := by
      suffices ∀ j, 1 ≤ j → j ≤ k - 1 → x % 10 ^ j = 1 from this (k - 1) (by omega) le_rfl
      intro j hj hjk
      induction j, hj using Nat.le_induction with
      | base => simpa using hx1.2
      | succ j hj ih =>
        have hprev := ih (by omega)
        have hdj := hdig0 j (by omega) (by omega)
        have hl : x % 10 ^ (j + 1) = x % 10 ^ j + (x / 10 ^ j % 10) * 10 ^ j := by
          rw [pow_succ, Nat.mul_comm (x / 10 ^ j % 10)]
          have hh := Nat.mod_add_div (x % (10 ^ j * 10)) (10 ^ j)
          rw [Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self] at hh
          exact hh.symm
        rw [hl, hprev, hdj, zero_mul, add_zero]
    have hx_log : k - 1 ≤ Nat.log 10 x := by
      apply Nat.le_log_of_pow_le (by decide)
      by_contra! hlt'
      rw [Nat.mod_eq_of_lt hlt'] at hx_mod
      have := hx1.1.two_le; omega
    exact ⟨hx_mod, hx_log⟩
  refine ⟨hS_prev, ?_⟩
  let D := 10 ^ (k - 1)
  have h10k : 10 ^ k = 10 * D := by dsimp only [D]; rw [← pow_succ', show k - 1 + 1 = k by omega]
  by_cases h0 : u / D % 10 = 0
  · rw [if_pos h0]
    have hu_k : u % 10 ^ k = 1 := by
      have hh := Nat.mod_add_div (u % (D * 10)) D
      rw [Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, hu_prev, h0, mul_zero, add_zero] at hh
      rw [h10k, Nat.mul_comm]; exact hh.symm
    have hS_k : ∀ x ∈ S, x % 10 ^ k = 1 := by
      intro x hx
      let y := ∏ z ∈ S.erase x, z
      have hxy : x * y = u := Finset.mul_prod_erase S id hx
      have hy0 : y ≠ 0 := prod_ne_zero (fun z hz => (hS z (mem_of_mem_erase hz)).1)
      have hym : y % 10 = 1 := prod_mod_ten_eq_one (fun z hz => (hS z (mem_of_mem_erase hz)).2)
      have hx1 := hS x hx
      have px := pal_of_dvd ht hpal ((hxy ▸ dvd_mul_right x y).trans hdvd)
      have py := pal_of_dvd ht hpal ((hxy ▸ dvd_mul_left y x).trans hdvd)
      have hle := ends_le_mul hx1.1.ne_zero hy0 px py (hxy ▸ pu) (by rw [hx1.2, hym]; decide) (i := k - 1) (by omega)
      rw [hx1.2, hym, hxy] at hle
      have hdx : x / D % 10 = 0 := by dsimp only [D] at h0 ⊢; omega
      have hh := Nat.mod_add_div (x % (D * 10)) D
      rw [Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, (hS_prev x hx).1, hdx, mul_zero, add_zero] at hh
      rw [h10k, Nat.mul_comm]; exact hh.symm
    exact prod_half_mod_one (by omega) hS_k
  · rw [if_neg h0]
    have h1 : u / D % 10 = 1 := by have := hbin (k - 1); dsimp only [u, D] at h0 ⊢; omega
    let S1 := S.filter (fun x => x / D % 10 = 1)
    let S0 := S.filter (fun x => x / D % 10 ≠ 1)
    have hS1_card : S1.card ≤ 1 := card_filter_digit_le_one ht hS hdvd hpal hbin (i := k - 1) (by omega)
    have hS1_ne : S1.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have hall0 : ∀ x ∈ S, x % 10 ^ k = 1 := by
        intro x hx
        have hx0 : x / D % 10 = 0 := by
          have hb := prime_binary_of_u ht hS hdvd hpal hbin hx (k - 1)
          by_contra hne
          have : x ∈ S1 := mem_filter.mpr ⟨hx, by dsimp only [D] at hne ⊢; omega⟩
          rw [h] at this; exact notMem_empty x this
        have hh := Nat.mod_add_div (x % (D * 10)) D
        rw [Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, (hS_prev x hx).1, hx0, mul_zero, add_zero] at hh
        rw [h10k, Nat.mul_comm]; exact hh.symm
      have hu_k : u % 10 ^ k = 1 := by
        suffices ∀ T : Finset ℕ, (∀ x ∈ T, x % 10 ^ k = 1) → (∏ x ∈ T, x) % 10 ^ k = 1 from this S hall0
        intro T hT
        induction T using Finset.induction_on with
        | empty => simp [Nat.mod_eq_of_lt (Nat.one_lt_pow (by omega) (by decide) : 1 < 10 ^ k)]
        | @insert a s ha ih =>
          rw [prod_insert ha, Nat.mul_mod, hT a (mem_insert_self _ _), ih (fun z hz => hT z (mem_insert_of_mem hz)),
            one_mul, Nat.mod_eq_of_lt (Nat.one_lt_pow (by omega) (by decide) : 1 < 10 ^ k)]
      have hh := Nat.mod_add_div (u % (D * 10)) D
      rw [Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, hu_prev, h1, mul_one] at hh
      rw [h10k, Nat.mul_comm] at hu_k
      have hDpos : 0 < D := by positivity
      omega
    obtain ⟨x, hx⟩ := hS1_ne
    have hS1_eq : S1 = {x} := by
      rcases Finset.card_le_one_iff_subset_singleton.mp hS1_card with ⟨y, hy⟩
      ext z; constructor
      · intro hz; have h1 := hy hx; have h2 := hy hz; simp at h1 h2; simp [h1, h2]
      · intro hz; simp at hz; rwa [hz]
    have hxS : x ∈ S := (mem_filter.mp hx).1
    have hS0_k : ∀ z ∈ S0, z % 10 ^ k = 1 := by
      intro z hz
      have hzS : z ∈ S := (mem_filter.mp hz).1
      have hzn1 : z / D % 10 ≠ 1 := (mem_filter.mp hz).2
      have hb := prime_binary_of_u ht hS hdvd hpal hbin hzS (k - 1)
      have hz0 : z / D % 10 = 0 := by dsimp only [D] at hzn1 ⊢; omega
      have hh := Nat.mod_add_div (z % (D * 10)) D
      rw [Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, (hS_prev z hzS).1, hz0, mul_zero, add_zero] at hh
      rw [h10k, Nat.mul_comm]; exact hh.symm
    have hdisj : Disjoint S1 S0 := by
      rw [Finset.disjoint_left]; intro z h1' h2'; simp only [S1, S0, mem_filter] at h1' h2'; exact h2'.2 h1'.2
    have hunion : S1 ∪ S0 = S := by
      ext z; simp only [S1, S0, mem_union, mem_filter]; tauto
    have hm0 : (∏ z ∈ S0, (z + 1) / 2) % (5 * D) = 1 := prod_half_mod_one (by omega) hS0_k
    have hx_k : x % 10 ^ k = 1 + D := by
      have hh := Nat.mod_add_div (x % (D * 10)) D
      rw [Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, (hS_prev x hxS).1, (mem_filter.mp hx).2, mul_one] at hh
      rw [h10k, Nat.mul_comm]; exact hh.symm
    have hxhalf : (x + 1) / 2 % (5 * D) = (1 + 5 * 10 ^ (k - 2)) % (5 * D) := by
      have hodd : Odd x := Nat.odd_iff.mpr (by have := (hS x hxS).2; omega)
      rw [half_congr_mod hodd (by omega), hx_k]
      have hD_eq : D = 10 * 10 ^ (k - 2) := by
        dsimp only [D]; rw [← pow_succ', show k - 2 + 1 = k - 1 by omega]
      rw [hD_eq]
      have hdiv2 : (1 + 10 * 10 ^ (k - 2) + 1) / 2 = 1 + 5 * 10 ^ (k - 2) := by
        have : 1 + 10 * 10 ^ (k - 2) + 1 = 2 * (1 + 5 * 10 ^ (k - 2)) := by ring
        rw [this, Nat.mul_div_cancel_left _ (by decide)]
      rw [hdiv2, ← hD_eq]
    rw [← hunion, prod_union hdisj, hS1_eq, prod_singleton, Nat.mul_mod, hxhalf, hm0, mul_one, Nat.mod_mod]

private lemma r9_advance_step (k : ℕ) (hk : 2 ≤ k) (rows nextRows : List (ℕ × ℕ))
    (u1Allowed : List (ℕ × ℕ))
    (htable :
      let rev := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
        (fun h f n => n % 10 * 10 ^ h + f (n / 10))
      let D := 10 ^ (k - 1)
      let opts_p := fun v : ℕ =>
        let a := rev k v
        let L := Nat.log 10 v
        (a, a + 1) ::
          (if 100 ≤ v ∧ v < 10 * D ∧ L % 2 = 0 ∧ v % 3 ≠ 0 ∧ a * 10 ^ L = v * D
           then [((v + 1) * (D / 10 ^ L), (v + 1) * (D / 10 ^ L))] else [])
      let conv_pq := fun a b : ℕ =>
        (List.range k).all fun i =>
          decide (((List.range (i + 1)).map fun j =>
            (a / 10 ^ j % 10) * (b / 10 ^ (i - j) % 10)).sum ≤ 9)
      let pq_last := fun a b : ℕ =>
        ((List.range k).map fun j => (a / 10 ^ j % 10) * (b / 10 ^ (k - 1 - j) % 10)).sum
      let test := fun np nq du_last : ℕ =>
        if !conv_pq np nq then false
        else if du_last == 1 && pq_last np nq != 0 then false
        else
          let ulo := if du_last == 0 then D * 100 * D else (D + 1) * 100 * D
          let uhi := if du_last == 0 then (D + 1) * (100 * D + 12) else (D + 3) * (100 * D + 120)
          let m_mod := if du_last == 0 then 1 else (1 + 5 * (D / 10)) % (5 * D)
          let M_mod := (m_mod * ((np + 1) / 2) * ((nq + 1) / 2)) % (5 * D)
          let DEN := 100 * D ^ 3 * 2048
          (opts_p np).any fun P => (opts_p nq).any fun Q =>
            [M_mod, M_mod + 5 * D].any fun Mc =>
              Mc % 10 == 4 &&
              let ev := rev k Mc
              decide (1000 * (ulo * P.1 * Q.1) < (ev + 1) * DEN ∧
                      ev * DEN ≤ 1000 * (uhi * P.2 * Q.2))
      (rows.all fun t => [0, 1, 2, 3].all fun dp => [0, 1, 2, 3].all fun dq =>
        let np := t.1 + dp * D
        let nq := t.2 + dq * D
        (!test np nq 0 || decide ((np, nq) ∈ nextRows)) &&
        (!test np nq 1 || decide ((np, nq) ∈ u1Allowed))) = true)
    {S : Finset ℕ} {p q : ℕ} (hcard : S.card = 9)
    (hS : ∀ x ∈ S, x.Prime ∧ x % 10 = 1) (hp : p.Prime) (hq : q.Prime)
    (hp3 : p % 10 = 3) (hq3 : q % 10 = 3) (hgtp : 3 < p) (hgtq : 3 < q)
    (hbin : ∀ i, (∏ x ∈ S, x) / 10 ^ i % 10 ≤ 1)
    (hpal : ∀ d ∈ ((∏ x ∈ S, x) * (p * q)).divisors, Pal d)
    (hMpal : Pal ((∏ x ∈ S, (x + 1) / 2) * ((p + 1) / 2 * ((q + 1) / 2))))
    (hM4 : ((∏ x ∈ S, (x + 1) / 2) * ((p + 1) / 2 * ((q + 1) / 2))) % 10 = 4)
    (he3 : Nat.log 10 (∏ x ∈ S, x) + Nat.log 10 p + Nat.log 10 q -
           Nat.log 10 ((∏ x ∈ S, (x + 1) / 2) * ((p + 1) / 2 * ((q + 1) / 2))) = 3)
    (hu_prev : (∏ x ∈ S, x) % 10 ^ (k - 1) = 1)
    (hold : (p % 10 ^ (k - 1), q % 10 ^ (k - 1)) ∈ rows) :
    ((∏ x ∈ S, x) % 10 ^ k = 1 ∧ (p % 10 ^ k, q % 10 ^ k) ∈ nextRows) ∨
    ((∏ x ∈ S, x) % 10 ^ k = 1 + 10 ^ (k - 1) ∧ (p % 10 ^ k, q % 10 ^ k) ∈ u1Allowed) := by
  let u := ∏ x ∈ S, x
  let m := ∏ x ∈ S, (x + 1) / 2
  let M := m * ((p + 1) / 2 * ((q + 1) / 2))
  let D := 10 ^ (k - 1)
  have hk_eq : k - 1 + 1 = k := by omega
  have h10k : 10 ^ k = 10 * D := by dsimp only [D]; rw [← pow_succ', hk_eq]
  have hu0 : u ≠ 0 := prod_ne_zero (fun x hx => (hS x hx).1)
  have hu1 : u % 10 = 1 := prod_mod_ten_eq_one (fun x hx => (hS x hx).2)
  have ht0 : u * (p * q) ≠ 0 := Nat.mul_ne_zero hu0 (Nat.mul_ne_zero hp.ne_zero hq.ne_zero)
  have hM0 : M ≠ 0 := by intro h; change M % 10 = 4 at hM4; omega
  have pu := pal_of_dvd ht0 hpal (dvd_mul_right _ _)
  have pp := pal_of_dvd ht0 hpal ((dvd_mul_right p q).trans (dvd_mul_left _ _))
  have pq := pal_of_dvd ht0 hpal ((dvd_mul_left q p).trans (dvd_mul_left _ _))
  have ppq := pal_of_dvd ht0 hpal (dvd_mul_left _ _)
  have pupq := pal_of_dvd ht0 hpal dvd_rfl
  obtain ⟨hS_prev, hm_step⟩ := r9_u_mod_step ht0 hS (dvd_mul_right _ _) hpal hbin hk hu_prev
  obtain ⟨P, hP, hPlo, hPhi⟩ := factor_window_p3 hp hp3 hgtp pp hk
  obtain ⟨Q, hQ, hQlo, hQhi⟩ := factor_window_p3 hq hq3 hgtq pq hk
  let rev := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun h f n => n % 10 * 10 ^ h + f (n / 10))
  have rz : ∀ n, rev 0 n = 0 := fun _ => rfl
  have rs : ∀ h n, rev (h + 1) n = n % 10 * 10 ^ h + rev h (n / 10) := fun _ _ => rfl
  have hdigs := three_digits_le hp hq hp3 hq3 pp pq ppq (k - 1)
  have hdp_mem : p / D % 10 ∈ ([0, 1, 2, 3] : List ℕ) := by dsimp only [D]; simp; omega
  have hdq_mem : q / D % 10 ∈ ([0, 1, 2, 3] : List ℕ) := by dsimp only [D]; simp; omega
  have hnp_eq : p % D + (p / D % 10) * D = p % 10 ^ k := by
    rw [h10k, Nat.mul_comm 10 D]
    have hh := Nat.mod_add_div (p % (D * 10)) D
    rw [Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, Nat.mul_comm D] at hh
    exact hh
  have hnq_eq : q % D + (q / D % 10) * D = q % 10 ^ k := by
    rw [h10k, Nat.mul_comm 10 D]
    have hh := Nat.mod_add_div (q % (D * 10)) D
    rw [Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, Nat.mul_comm D] at hh
    exact hh
  have hrow := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp htable _ hold) _ hdp_mem) _ hdq_mem
  dsimp only at hrow
  rw [hnp_eq, hnq_eq, Bool.and_eq_true] at hrow
  let np := p % 10 ^ k
  let nq := q % 10 ^ k
  have mod_dig (a i : ℕ) (hi : i < k) : a % 10 ^ k / 10 ^ i % 10 = a / 10 ^ i % 10 := by
    have hpow : 10 ^ k = 10 ^ i * (10 * 10 ^ (k - i - 1)) := by
      rw [← pow_succ', ← pow_add]; congr 1; omega
    rw [hpow, Nat.mul_comm (10 ^ i), Nat.mod_mul_left_div_self,
      Nat.mod_mod_of_dvd _ (dvd_mul_right 10 _)]
  have hconv_pq : (List.range k).all (fun i =>
      decide (((List.range (i + 1)).map fun j =>
        (np / 10 ^ j % 10) * (nq / 10 ^ (i - j) % 10)).sum ≤ 9)) = true := by
    rw [List.all_eq_true]; intro i hi; rw [List.mem_range] at hi; rw [decide_eq_true_eq]
    have hsum_eq : ((List.range (i + 1)).map fun j =>
        (np / 10 ^ j % 10) * (nq / 10 ^ (i - j) % 10)).sum =
        ∑ j ∈ range (i + 1), (p / 10 ^ j % 10) * (q / 10 ^ (i - j) % 10) := by
      rw [list_range_sum]; apply Finset.sum_congr rfl; intro j hj; rw [mem_range] at hj
      rw [mod_dig p j (by omega), mod_dig q (i - j) (by omega)]
    rw [hsum_eq, conv_range_eq hp.ne_zero hq.ne_zero pp pq ppq (by rw [hp3, hq3]; decide) i]
    omega
  have hpq_last_eq : ((List.range k).map fun j => (np / 10 ^ j % 10) * (nq / 10 ^ (k - 1 - j) % 10)).sum =
      p * q / D % 10 := by
    have hsum_eq : ((List.range k).map fun j => (np / 10 ^ j % 10) * (nq / 10 ^ (k - 1 - j) % 10)).sum =
        ∑ j ∈ range (k - 1 + 1), (p / 10 ^ j % 10) * (q / 10 ^ (k - 1 - j) % 10) := by
      rw [hk_eq, list_range_sum]; apply Finset.sum_congr rfl; intro j hj; rw [mem_range] at hj
      rw [mod_dig p j (by omega), mod_dig q (k - 1 - j) (by omega)]
    rw [hsum_eq, conv_range_eq hp.ne_zero hq.ne_zero pp pq ppq (by rw [hp3, hq3]; decide) (k - 1)]
  have hwM := high_window rev rz rs hM0 hMpal rfl (k - 1)
  rw [hk_eq, ← rev_mod rev rz rs k M] at hwM
  have hlog_le := (case_even_mantissa hS hp hq hp3 hq3 hgtp hgtq hbin hpal hMpal hM4).1
  have heq_log : Nat.log 10 u + Nat.log 10 p + Nat.log 10 q = Nat.log 10 M + 3 := by
    change Nat.log 10 M ≤ Nat.log 10 u + Nat.log 10 p + Nat.log 10 q at hlog_le
    change Nat.log 10 u + Nat.log 10 p + Nat.log 10 q - Nat.log 10 M = 3 at he3
    omega
  have hpow_log : 10 ^ Nat.log 10 u * (10 ^ Nat.log 10 p * 10 ^ Nat.log 10 q) = 1000 * 10 ^ Nat.log 10 M := by
    rw [← pow_add, ← pow_add, ← Nat.add_assoc, heq_log, pow_add]; ring
  have hpow2M : 2048 * M = (∏ x ∈ S, (x + 1)) * ((p + 1) * (q + 1)) := by
    have hm2 := two_pow_mul_m (fun x hx => (hS x hx).2)
    rw [hcard] at hm2
    have hp2 : 2 * ((p + 1) / 2) = p + 1 := by omega
    have hq2 : 2 * ((q + 1) / 2) = q + 1 := by omega
    calc
      2048 * M = (2 ^ 9 * m) * ((2 * ((p + 1) / 2)) * (2 * ((q + 1) / 2))) := by ring
      _ = (∏ x ∈ S, (x + 1)) * ((p + 1) * (q + 1)) := by rw [hm2, hp2, hq2]
  have hrev_one : ∀ j, rev (j + 1) 1 = 10 ^ j := by
    intro j; induction j with
    | zero => simp [rs, rz]
    | succ j _ => simp [rs, rev_zero rev rz rs]
  have hD10 : D / 10 = 10 ^ (k - 2) := by
    have : D = 10 ^ (k - 2) * 10 := by dsimp only [D]; rw [← pow_succ, show k - 2 + 1 = k - 1 by omega]
    rw [this, Nat.mul_div_cancel _ (by decide)]
  have hM10_4 : M % 10 ^ k % 10 = 4 := by
    rw [Nat.mod_mod_of_dvd _ (dvd_pow_self 10 (by omega))]; exact hM4
  have hM_half_pq : ((p + 1) / 2 * ((q + 1) / 2)) % (5 * D) = ((np + 1) / 2 * ((nq + 1) / 2)) % (5 * D) := by
    have hp_h : (p + 1) / 2 % (5 * D) = (np + 1) / 2 % (5 * D) :=
      half_congr_mod (k := k) (Nat.odd_iff.mpr (by omega)) (by omega)
    have hq_h : (q + 1) / 2 % (5 * D) = (nq + 1) / 2 % (5 * D) :=
      half_congr_mod (k := k) (Nat.odd_iff.mpr (by omega)) (by omega)
    rw [Nat.mul_mod, hp_h, hq_h, ← Nat.mul_mod]
  have hPlo' : P.1 * 10 ^ Nat.log 10 p ≤ (p + 1) * D := hPlo
  have hPhi' : (p + 1) * D ≤ P.2 * 10 ^ Nat.log 10 p := hPhi
  have hQlo' : Q.1 * 10 ^ Nat.log 10 q ≤ (q + 1) * D := hQlo
  have hQhi' : (q + 1) * D ≤ Q.2 * 10 ^ Nat.log 10 q := hQhi
  have hwM1 : rev k (M % 10 ^ k) * 10 ^ Nat.log 10 M ≤ M * D := hwM.1
  have hwM2 : M * D < (rev k (M % 10 ^ k) + 1) * 10 ^ Nat.log 10 M := hwM.2
  by_cases hdu : u / D % 10 = 0
  · left
    have hu_k : u % 10 ^ k = 1 := by
      have hh := Nat.mod_add_div (u % (D * 10)) D
      rw [Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, hu_prev, hdu, mul_zero, add_zero] at hh
      rw [h10k, Nat.mul_comm]; exact hh.symm
    refine ⟨hu_k, ?_⟩
    have hm1 : m % (5 * D) = 1 := by
      change m % (5 * D) = _ at hm_step
      rw [hm_step, if_pos (show u / 10 ^ (k - 1) % 10 = 0 from hdu)]
    have hM_mod : M % (5 * D) = (1 * ((np + 1) / 2) * ((nq + 1) / 2)) % (5 * D) := by
      dsimp only [M]; rw [Nat.mul_mod, hm1, hM_half_pq]; simp only [one_mul, Nat.mul_mod, Nat.mod_mod]
    have hM_cand : M % 10 ^ k ∈ [(1 * ((np + 1) / 2) * ((nq + 1) / 2)) % (5 * D),
        (1 * ((np + 1) / 2) * ((nq + 1) / 2)) % (5 * D) + 5 * D] := by
      have h10k2 : 10 ^ k = 2 * (5 * D) := by rw [h10k]; ring
      have hdvd5 : 5 * D ∣ 10 ^ k := ⟨2, by rw [h10k2, Nat.mul_comm]⟩
      have hmod := Nat.mod_mod_of_dvd M hdvd5
      have hlt : M % 10 ^ k < 2 * (5 * D) := h10k2 ▸ Nat.mod_lt M (by positivity)
      rw [hM_mod] at hmod
      have hdiv := (Nat.div_add_mod (M % 10 ^ k) (5 * D)).symm
      have hq_lt : M % 10 ^ k / (5 * D) < 2 := Nat.div_lt_of_lt_mul (show M % 10 ^ k < (5 * D) * 2 by linarith only [hlt])
      have hq01 : M % 10 ^ k / (5 * D) = 0 ∨ M % 10 ^ k / (5 * D) = 1 := by
        generalize M % 10 ^ k / (5 * D) = q' at hq_lt; omega
      rw [List.mem_cons, List.mem_singleton]
      rcases hq01 with hq0 | hq1
      · left; rw [hq0, mul_zero, zero_add, hmod] at hdiv; exact hdiv
      · right; rw [hq1, mul_one, hmod] at hdiv; rw [hdiv, add_comm]
    have hS_k : ∀ x ∈ S, k ≤ Nat.log 10 x := by
      intro x hx
      let y := ∏ z ∈ S.erase x, z
      have hxy : x * y = u := Finset.mul_prod_erase S id hx
      have hy0 : y ≠ 0 := prod_ne_zero (fun z hz => (hS z (mem_of_mem_erase hz)).1)
      have hym : y % 10 = 1 := prod_mod_ten_eq_one (fun z hz => (hS z (mem_of_mem_erase hz)).2)
      have hx1 := hS x hx
      have px := pal_of_dvd ht0 hpal ((hxy ▸ dvd_mul_right x y).trans (dvd_mul_right _ _))
      have py := pal_of_dvd ht0 hpal ((hxy ▸ dvd_mul_left y x).trans (dvd_mul_right _ _))
      have hle := ends_le_mul hx1.1.ne_zero hy0 px py (hxy ▸ pu) (by rw [hx1.2, hym]; decide) (i := k - 1) (by omega)
      rw [hx1.2, hym, hxy] at hle
      have hdx : x / D % 10 = 0 := by dsimp only [D] at hdu ⊢; omega
      have hxk : x % 10 ^ k = 1 := by
        have hh := Nat.mod_add_div (x % (D * 10)) D
        rw [Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, (hS_prev x hx).1, hdx, mul_zero, add_zero] at hh
        rw [h10k, Nat.mul_comm]; exact hh.symm
      apply Nat.le_log_of_pow_le (by decide)
      by_contra! hlt'
      rw [Nat.mod_eq_of_lt hlt'] at hxk
      have := hx1.1.two_le; omega
    have hboost_u : 100 * D * (∏ x ∈ S, (x + 1)) ≤ (100 * D + 12) * u := by
      have hinj := log_inj_on_S ht0 hS (dvd_mul_right _ _) hpal hbin
      have hb := prod_succ_le_of_log_ge (by omega : 1 ≤ k) (fun x hx => (hS x hx).1.ne_zero) hinj hS_k
      rwa [show 10 * 10 ^ k = 100 * D by rw [h10k]; ring] at hb
    have hwu := high_window rev rz rs hu0 pu rfl (k - 1)
    rw [hk_eq, ← rev_mod rev rz rs k u, hu_k, ← hk_eq, hrev_one] at hwu
    have hulo : D * 100 * D * 10 ^ Nat.log 10 u ≤ 100 * D ^ 2 * (∏ x ∈ S, (x + 1)) := by
      have hu_le : u ≤ ∏ x ∈ S, (x + 1) := prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.le_succ _)
      have h1 : 10 ^ Nat.log 10 u ≤ ∏ x ∈ S, (x + 1) := (Nat.pow_log_le_self 10 hu0).trans hu_le
      nlinarith only [h1]
    have huhi : 100 * D ^ 2 * (∏ x ∈ S, (x + 1)) ≤ (D + 1) * (100 * D + 12) * 10 ^ Nat.log 10 u := by
      calc
        100 * D ^ 2 * (∏ x ∈ S, (x + 1)) = D * (100 * D * (∏ x ∈ S, (x + 1))) := by ring
        _ ≤ D * ((100 * D + 12) * u) := Nat.mul_le_mul_left D hboost_u
        _ = (100 * D + 12) * (u * D) := by ring
        _ ≤ (100 * D + 12) * ((D + 1) * 10 ^ Nat.log 10 u) := Nat.mul_le_mul_left _ hwu.2.le
        _ = (D + 1) * (100 * D + 12) * 10 ^ Nat.log 10 u := by ring
    have hbd_lo : 1000 * (D * 100 * D * P.1 * Q.1) < (rev k (M % 10 ^ k) + 1) * (100 * D ^ 3 * 2048) := by
      apply Nat.lt_of_mul_lt_mul_right (a := 10 ^ Nat.log 10 M)
      have h1 := Nat.mul_le_mul hulo (Nat.mul_le_mul hPlo' hQlo')
      have h2 : 1000 * (D * 100 * D * P.1 * Q.1) * 10 ^ Nat.log 10 M ≤
          2048 * (M * D) * (100 * D ^ 3) := by
        calc
          1000 * (D * 100 * D * P.1 * Q.1) * 10 ^ Nat.log 10 M
            = D * 100 * D * P.1 * Q.1 * (1000 * 10 ^ Nat.log 10 M) := by ring
          _ = (D * 100 * D * 10 ^ Nat.log 10 u) * ((P.1 * 10 ^ Nat.log 10 p) * (Q.1 * 10 ^ Nat.log 10 q)) := by
            rw [← hpow_log]; ring
          _ ≤ (100 * D ^ 2 * (∏ x ∈ S, (x + 1))) * (((p + 1) * D) * ((q + 1) * D)) := h1
          _ = 100 * D ^ 4 * ((∏ x ∈ S, (x + 1)) * ((p + 1) * (q + 1))) := by ring
          _ = 2048 * (M * D) * (100 * D ^ 3) := by rw [← hpow2M]; ring
      have h3 : 2048 * (M * D) < 2048 * ((rev k (M % 10 ^ k) + 1) * 10 ^ Nat.log 10 M) :=
        Nat.mul_lt_mul_of_pos_left hwM2 (by decide)
      have h4 := Nat.mul_lt_mul_of_pos_right h3 (show 0 < 100 * D ^ 3 by positivity)
      linarith only [h2, h4]
    have hbd_hi : rev k (M % 10 ^ k) * (100 * D ^ 3 * 2048) ≤ 1000 * ((D + 1) * (100 * D + 12) * P.2 * Q.2) := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < 10 ^ Nat.log 10 M by positivity)
      have h1 := Nat.mul_le_mul huhi (Nat.mul_le_mul hPhi' hQhi')
      have h2 : 100 * D ^ 3 * 2048 * (M * D) ≤
          1000 * ((D + 1) * (100 * D + 12) * P.2 * Q.2) * 10 ^ Nat.log 10 M := by
        calc
          100 * D ^ 3 * 2048 * (M * D)
            = 100 * D ^ 4 * (2048 * M) := by ring
          _ = (100 * D ^ 2 * (∏ x ∈ S, (x + 1))) * (((p + 1) * D) * ((q + 1) * D)) := by rw [hpow2M]; ring
          _ ≤ ((D + 1) * (100 * D + 12) * 10 ^ Nat.log 10 u) *
              ((P.2 * 10 ^ Nat.log 10 p) * (Q.2 * 10 ^ Nat.log 10 q)) := h1
          _ = (D + 1) * (100 * D + 12) * P.2 * Q.2 *
              (10 ^ Nat.log 10 u * (10 ^ Nat.log 10 p * 10 ^ Nat.log 10 q)) := by ring
          _ = 1000 * ((D + 1) * (100 * D + 12) * P.2 * Q.2) * 10 ^ Nat.log 10 M := by rw [hpow_log]; ring
      have h3 := Nat.mul_le_mul_left (100 * D ^ 3 * 2048) hwM1
      linarith only [h2, h3]
    have htest0 :
        let opts_p := fun v : ℕ =>
          let a := rev k v
          let L := Nat.log 10 v
          (a, a + 1) ::
            (if 100 ≤ v ∧ v < 10 * D ∧ L % 2 = 0 ∧ v % 3 ≠ 0 ∧ a * 10 ^ L = v * D
             then [((v + 1) * (D / 10 ^ L), (v + 1) * (D / 10 ^ L))] else [])
        ((opts_p np).any fun P' => (opts_p nq).any fun Q' =>
          [(1 * ((np + 1) / 2) * ((nq + 1) / 2)) % (5 * D),
           (1 * ((np + 1) / 2) * ((nq + 1) / 2)) % (5 * D) + 5 * D].any fun Mc =>
            Mc % 10 == 4 && decide (1000 * (D * 100 * D * P'.1 * Q'.1) < (rev k Mc + 1) * (100 * D ^ 3 * 2048) ∧
              rev k Mc * (100 * D ^ 3 * 2048) ≤ 1000 * ((D + 1) * (100 * D + 12) * P'.2 * Q'.2))) = true := by
      rw [List.any_eq_true]; refine ⟨P, hP, ?_⟩
      rw [List.any_eq_true]; refine ⟨Q, hQ, ?_⟩
      rw [List.any_eq_true]; refine ⟨M % 10 ^ k, hM_cand, ?_⟩
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      exact ⟨hM10_4, hbd_lo, hbd_hi⟩
    have hr1 := hrow.1
    dsimp only [np, nq, D, rev] at hconv_pq htest0
    simp only [hconv_pq, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      show ((0 : ℕ) == 1) = false from rfl, beq_self_eq_true,
      Bool.false_and, htest0, Bool.false_or, decide_eq_true_eq] at hr1
    exact hr1
  · right
    have hdu1 : u / D % 10 = 1 := by have := hbin (k - 1); dsimp only [u, D] at hdu ⊢; omega
    have hu_k : u % 10 ^ k = 1 + D := by
      have hh := Nat.mod_add_div (u % (D * 10)) D
      rw [Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, hu_prev, hdu1, mul_one] at hh
      rw [h10k, Nat.mul_comm]; exact hh.symm
    refine ⟨hu_k, ?_⟩
    have hpq_last0 : p * q / D % 10 = 0 := by
      have hd := upq_disjoint hu0 hp.ne_zero hq.ne_zero hu1 hp3 hq3 pu ppq pupq (i := k - 1) (by omega)
      dsimp only [D] at hdu1 ⊢; rw [hdu1] at hd; omega
    have hm1 : m % (5 * D) = (1 + 5 * (D / 10)) % (5 * D) := by
      change m % (5 * D) = _ at hm_step
      rw [hm_step, if_neg (show u / 10 ^ (k - 1) % 10 ≠ 0 from hdu), hD10]
    have hM_mod : M % (5 * D) = ((1 + 5 * (D / 10)) % (5 * D) * ((np + 1) / 2) * ((nq + 1) / 2)) % (5 * D) := by
      have hp_h : (p + 1) / 2 % (5 * D) = (np + 1) / 2 % (5 * D) :=
        half_congr_mod (k := k) (Nat.odd_iff.mpr (by omega)) (by omega)
      have hq_h : (q + 1) / 2 % (5 * D) = (nq + 1) / 2 % (5 * D) :=
        half_congr_mod (k := k) (Nat.odd_iff.mpr (by omega)) (by omega)
      dsimp only [M]; rw [← Nat.mul_assoc]; simp only [Nat.mul_mod, hm1, hp_h, hq_h, Nat.mod_mod]
    have hM_cand : M % 10 ^ k ∈ [((1 + 5 * (D / 10)) % (5 * D) * ((np + 1) / 2) * ((nq + 1) / 2)) % (5 * D),
        ((1 + 5 * (D / 10)) % (5 * D) * ((np + 1) / 2) * ((nq + 1) / 2)) % (5 * D) + 5 * D] := by
      have h10k2 : 10 ^ k = 2 * (5 * D) := by rw [h10k]; ring
      have hdvd5 : 5 * D ∣ 10 ^ k := ⟨2, by rw [h10k2, Nat.mul_comm]⟩
      have hmod := Nat.mod_mod_of_dvd M hdvd5
      have hlt : M % 10 ^ k < 2 * (5 * D) := h10k2 ▸ Nat.mod_lt M (by positivity)
      rw [hM_mod] at hmod
      have hdiv := (Nat.div_add_mod (M % 10 ^ k) (5 * D)).symm
      have hq_lt : M % 10 ^ k / (5 * D) < 2 := Nat.div_lt_of_lt_mul (show M % 10 ^ k < (5 * D) * 2 by linarith only [hlt])
      have hq01 : M % 10 ^ k / (5 * D) = 0 ∨ M % 10 ^ k / (5 * D) = 1 := by
        generalize M % 10 ^ k / (5 * D) = q' at hq_lt; omega
      rw [List.mem_cons, List.mem_singleton]
      rcases hq01 with hq0 | hq1
      · left; rw [hq0, mul_zero, zero_add, hmod] at hdiv; exact hdiv
      · right; rw [hq1, mul_one, hmod] at hdiv; rw [hdiv, add_comm]
    have hboost_u : 10 * D * (∏ x ∈ S, (x + 1)) ≤ (10 * D + 12) * u := by
      have hinj := log_inj_on_S ht0 hS (dvd_mul_right _ _) hpal hbin
      exact prod_succ_le_of_log_ge (by omega : 1 ≤ k - 1) (fun x hx => (hS x hx).1.ne_zero)
        hinj (fun x hx => (hS_prev x hx).2)
    have hwu := high_window rev rz rs hu0 pu rfl (k - 1)
    rw [hk_eq, ← rev_mod rev rz rs k u, hu_k] at hwu
    have hrev_1D : rev k (1 + D) = D + 1 := by
      have hstep : ∀ j, rev (j + 1) (1 + 10 ^ j) = 10 ^ j + 1 := by
        intro j; induction j with
        | zero => simp [rs, rz]
        | succ j ih =>
          rw [rs, show (1 + 10 ^ (j + 1)) % 10 = 1 by rw [pow_succ]; omega,
              show (1 + 10 ^ (j + 1)) / 10 = 10 ^ j by rw [pow_succ]; omega, one_mul]
          have hpow0 : ∀ n, rev (n + 1) (10 ^ n) = 1 := by
            intro n; induction n with
            | zero => simp [rs, rz]
            | succ n ihn =>
              rw [rs, show 10 ^ (n + 1) % 10 = 0 by rw [pow_succ]; simp,
                  show 10 ^ (n + 1) / 10 = 10 ^ n by rw [pow_succ]; simp, zero_mul, zero_add, ihn]
          rw [hpow0]
      rw [← hk_eq]; exact hstep (k - 1)
    rw [hrev_1D] at hwu
    have hulo : (D + 1) * 100 * D * 10 ^ Nat.log 10 u ≤ 100 * D ^ 2 * (∏ x ∈ S, (x + 1)) := by
      have hu_le : u ≤ ∏ x ∈ S, (x + 1) := prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.le_succ _)
      have h1 : (D + 1) * 10 ^ Nat.log 10 u ≤ (∏ x ∈ S, (x + 1)) * D := hwu.1.trans (Nat.mul_le_mul_right D hu_le)
      have h2 := Nat.mul_le_mul_left (100 * D) h1
      calc
        (D + 1) * 100 * D * 10 ^ Nat.log 10 u = 100 * D * ((D + 1) * 10 ^ Nat.log 10 u) := by ring
        _ ≤ 100 * D * ((∏ x ∈ S, (x + 1)) * D) := h2
        _ = 100 * D ^ 2 * (∏ x ∈ S, (x + 1)) := by ring
    have huhi : 100 * D ^ 2 * (∏ x ∈ S, (x + 1)) ≤ (D + 3) * (100 * D + 120) * 10 ^ Nat.log 10 u := by
      calc
        100 * D ^ 2 * (∏ x ∈ S, (x + 1)) = 10 * D * (10 * D * (∏ x ∈ S, (x + 1))) := by ring
        _ ≤ 10 * D * ((10 * D + 12) * u) := Nat.mul_le_mul_left _ hboost_u
        _ = (100 * D + 120) * (u * D) := by ring
        _ ≤ (100 * D + 120) * ((D + 2) * 10 ^ Nat.log 10 u) := Nat.mul_le_mul_left _ hwu.2.le
        _ = (D + 2) * (100 * D + 120) * 10 ^ Nat.log 10 u := by ring
        _ ≤ (D + 3) * (100 * D + 120) * 10 ^ Nat.log 10 u :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega : D + 2 ≤ D + 3))
    have hbd_lo : 1000 * ((D + 1) * 100 * D * P.1 * Q.1) < (rev k (M % 10 ^ k) + 1) * (100 * D ^ 3 * 2048) := by
      apply Nat.lt_of_mul_lt_mul_right (a := 10 ^ Nat.log 10 M)
      have h1 := Nat.mul_le_mul hulo (Nat.mul_le_mul hPlo' hQlo')
      have h2 : 1000 * ((D + 1) * 100 * D * P.1 * Q.1) * 10 ^ Nat.log 10 M ≤
          2048 * (M * D) * (100 * D ^ 3) := by
        calc
          1000 * ((D + 1) * 100 * D * P.1 * Q.1) * 10 ^ Nat.log 10 M
            = (D + 1) * 100 * D * P.1 * Q.1 * (1000 * 10 ^ Nat.log 10 M) := by ring
          _ = ((D + 1) * 100 * D * 10 ^ Nat.log 10 u) * ((P.1 * 10 ^ Nat.log 10 p) * (Q.1 * 10 ^ Nat.log 10 q)) := by
            rw [← hpow_log]; ring
          _ ≤ (100 * D ^ 2 * (∏ x ∈ S, (x + 1))) * (((p + 1) * D) * ((q + 1) * D)) := h1
          _ = 100 * D ^ 4 * ((∏ x ∈ S, (x + 1)) * ((p + 1) * (q + 1))) := by ring
          _ = 2048 * (M * D) * (100 * D ^ 3) := by rw [← hpow2M]; ring
      have h3 : 2048 * (M * D) < 2048 * ((rev k (M % 10 ^ k) + 1) * 10 ^ Nat.log 10 M) :=
        Nat.mul_lt_mul_of_pos_left hwM2 (by decide)
      have h4 := Nat.mul_lt_mul_of_pos_right h3 (show 0 < 100 * D ^ 3 by positivity)
      linarith only [h2, h4]
    have hbd_hi : rev k (M % 10 ^ k) * (100 * D ^ 3 * 2048) ≤ 1000 * ((D + 3) * (100 * D + 120) * P.2 * Q.2) := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < 10 ^ Nat.log 10 M by positivity)
      have h1 := Nat.mul_le_mul huhi (Nat.mul_le_mul hPhi' hQhi')
      have h2 : 100 * D ^ 3 * 2048 * (M * D) ≤
          1000 * ((D + 3) * (100 * D + 120) * P.2 * Q.2) * 10 ^ Nat.log 10 M := by
        calc
          100 * D ^ 3 * 2048 * (M * D)
            = 100 * D ^ 4 * (2048 * M) := by ring
          _ = (100 * D ^ 2 * (∏ x ∈ S, (x + 1))) * (((p + 1) * D) * ((q + 1) * D)) := by rw [hpow2M]; ring
          _ ≤ ((D + 3) * (100 * D + 120) * 10 ^ Nat.log 10 u) *
              ((P.2 * 10 ^ Nat.log 10 p) * (Q.2 * 10 ^ Nat.log 10 q)) := h1
          _ = (D + 3) * (100 * D + 120) * P.2 * Q.2 *
              (10 ^ Nat.log 10 u * (10 ^ Nat.log 10 p * 10 ^ Nat.log 10 q)) := by ring
          _ = 1000 * ((D + 3) * (100 * D + 120) * P.2 * Q.2) * 10 ^ Nat.log 10 M := by rw [hpow_log]; ring
      have h3 := Nat.mul_le_mul_left (100 * D ^ 3 * 2048) hwM1
      linarith only [h2, h3]
    have htest1 :
        let opts_p := fun v : ℕ =>
          let a := rev k v
          let L := Nat.log 10 v
          (a, a + 1) ::
            (if 100 ≤ v ∧ v < 10 * D ∧ L % 2 = 0 ∧ v % 3 ≠ 0 ∧ a * 10 ^ L = v * D
             then [((v + 1) * (D / 10 ^ L), (v + 1) * (D / 10 ^ L))] else [])
        ((opts_p np).any fun P' => (opts_p nq).any fun Q' =>
          [((1 + 5 * (D / 10)) % (5 * D) * ((np + 1) / 2) * ((nq + 1) / 2)) % (5 * D),
           ((1 + 5 * (D / 10)) % (5 * D) * ((np + 1) / 2) * ((nq + 1) / 2)) % (5 * D) + 5 * D].any fun Mc =>
            Mc % 10 == 4 && decide (1000 * ((D + 1) * 100 * D * P'.1 * Q'.1) < (rev k Mc + 1) * (100 * D ^ 3 * 2048) ∧
              rev k Mc * (100 * D ^ 3 * 2048) ≤ 1000 * ((D + 3) * (100 * D + 120) * P'.2 * Q'.2))) = true := by
      rw [List.any_eq_true]; refine ⟨P, hP, ?_⟩
      rw [List.any_eq_true]; refine ⟨Q, hQ, ?_⟩
      rw [List.any_eq_true]; refine ⟨M % 10 ^ k, hM_cand, ?_⟩
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      exact ⟨hM10_4, hbd_lo, hbd_hi⟩
    have hr2 := hrow.2
    dsimp only [np, nq, D, rev] at hconv_pq hpq_last_eq hpq_last0 htest1
    simp only [hconv_pq, Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
      show ((1 : ℕ) == 0) = false from rfl,
      hpq_last_eq, hpq_last0, bne_self_eq_false, Bool.and_false, htest1, Bool.false_or,
      decide_eq_true_eq] at hr2
    exact hr2

private lemma r9_kill_10001_k6 {S : Finset ℕ} {p q : ℕ} (hcard : S.card = 9)
    (hS : ∀ x ∈ S, x.Prime ∧ x % 10 = 1) (hp : p.Prime) (hq : q.Prime)
    (hp3 : p % 10 = 3) (hq3 : q % 10 = 3) (hgtp : 3 < p) (hgtq : 3 < q)
    (hbin : ∀ i, (∏ x ∈ S, x) / 10 ^ i % 10 ≤ 1)
    (hpal : ∀ d ∈ ((∏ x ∈ S, x) * (p * q)).divisors, Pal d)
    (hMpal : Pal ((∏ x ∈ S, (x + 1) / 2) * ((p + 1) / 2 * ((q + 1) / 2))))
    (hM4 : ((∏ x ∈ S, (x + 1) / 2) * ((p + 1) / 2 * ((q + 1) / 2))) % 10 = 4)
    (he3 : Nat.log 10 (∏ x ∈ S, x) + Nat.log 10 p + Nat.log 10 q -
           Nat.log 10 ((∏ x ∈ S, (x + 1) / 2) * ((p + 1) / 2 * ((q + 1) / 2))) = 3)
    (hu5 : (∏ x ∈ S, x) % 100000 = 10001)
    (hpq5 : (p % 100000, q % 100000) ∈ ([(23, 113), (113, 23)] : List (ℕ × ℕ))) : False := by
  let u := ∏ x ∈ S, x
  let m := ∏ x ∈ S, (x + 1) / 2
  let M := m * ((p + 1) / 2 * ((q + 1) / 2))
  have hu0 : u ≠ 0 := prod_ne_zero (fun x hx => (hS x hx).1)
  have hu1 : u % 10 = 1 := prod_mod_ten_eq_one (fun x hx => (hS x hx).2)
  have ht0 : u * (p * q) ≠ 0 := Nat.mul_ne_zero hu0 (Nat.mul_ne_zero hp.ne_zero hq.ne_zero)
  have hM0 : M ≠ 0 := by intro h; change M % 10 = 4 at hM4; omega
  have pu := pal_of_dvd ht0 hpal (dvd_mul_right _ _)
  have pp := pal_of_dvd ht0 hpal ((dvd_mul_right p q).trans (dvd_mul_left _ _))
  have pq := pal_of_dvd ht0 hpal ((dvd_mul_left q p).trans (dvd_mul_left _ _))
  have ppq := pal_of_dvd ht0 hpal (dvd_mul_left _ _)
  have pupq := pal_of_dvd ht0 hpal dvd_rfl
  have hu4 : u % 10000 = 1 := by omega
  obtain ⟨hS4, _⟩ := r9_u_mod_step (k := 5) ht0 hS (dvd_mul_right _ _) hpal hbin (by decide) hu4
  -- Every x in S has x % 10000 = 1, x != 10001 (since 73 | 10001), even log10 x => 6 <= log10 x!
  have hS6 : ∀ x ∈ S, 6 ≤ Nat.log 10 x := by
    intro x hx
    have hx4 := (hS4 x hx).1
    have hxl := (hS4 x hx).2
    have hx1 := hS x hx
    have px := pal_of_dvd ht0 hpal ((Finset.dvd_prod_of_mem id hx).trans (dvd_mul_right _ _))
    have hev := prime_log_even hx1.1 (by omega) px
    rw [Nat.even_iff] at hev
    by_contra! hlt
    have h4 : Nat.log 10 x = 4 := by omega
    have w := pal_at_log hx1.1.ne_zero px
    rw [h4, hx1.2, show (10 : ℕ) ^ 4 = 10000 by decide] at w
    have hx_eq : x = 10001 := by omega
    have h73 : 73 ∣ x := hx_eq ▸ ⟨137, rfl⟩
    have := (Nat.dvd_prime hx1.1).mp h73
    omega
  have hboost_u : 10000000 * (∏ x ∈ S, (x + 1)) ≤ 10000012 * u := by
    have hinj := log_inj_on_S ht0 hS (dvd_mul_right _ _) hpal hbin
    simpa only [show (10 : ℕ) * 10 ^ 6 = 10000000 by decide] using
      prod_succ_le_of_log_ge (a := 6) (by decide) (fun x hx => (hS x hx).1.ne_zero) hinj hS6
  -- From x % 10000 = 1 for all x in S, prove 2 * m ≡ u + 1 (mod 1000000), hence m % 500000 = (u % 1000000 + 1) / 2 % 500000!
  have hm_congr : ∀ T : Finset ℕ, (∀ x ∈ T, x % 10000 = 1) →
      (2 * ∏ x ∈ T, (x + 1) / 2) % 1000000 = ((∏ x ∈ T, x) + 1) % 1000000 := by
    intro T hT
    induction T using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have ha4 := hT a (mem_insert_self _ _)
      have hs4 : (∏ x ∈ s, x) % 10000 = 1 := by
        suffices ∀ U : Finset ℕ, (∀ x ∈ U, x % 10000 = 1) → (∏ x ∈ U, x) % 10000 = 1 from
          this s (fun x hx => hT x (mem_insert_of_mem hx))
        intro U hU
        induction U using Finset.induction_on with
        | empty => simp
        | @insert b s' hb ihs =>
          rw [prod_insert hb, Nat.mul_mod, hU b (mem_insert_self _ _),
            ihs (fun z hz => hU z (mem_insert_of_mem hz))]
      have hih := ih (fun x hx => hT x (mem_insert_of_mem hx))
      rw [prod_insert ha, prod_insert ha]
      let A := a / 10000
      let B := (∏ x ∈ s, x) / 10000
      have ha_eq : a = 1 + 10000 * A := by dsimp only [A]; omega
      have hb_eq : (∏ x ∈ s, x) = 1 + 10000 * B := by dsimp only [B]; omega
      have hma : (a + 1) / 2 = 1 + 5000 * A := by omega
      have hms : ∃ C, (∏ x ∈ s, (x + 1) / 2) = 1 + 5000 * B + 500000 * C ∨
          (∏ x ∈ s, (x + 1) / 2) + 500000 * C = 1 + 5000 * B := by
        have h2 : (2 * ∏ x ∈ s, (x + 1) / 2) % 1000000 = (2 + 10000 * B) % 1000000 := by
          rw [hih, hb_eq]; ring_nf
        have h5 : (∏ x ∈ s, (x + 1) / 2) % 500000 = (1 + 5000 * B) % 500000 := by omega
        by_cases hle : 1 + 5000 * B ≤ ∏ x ∈ s, (x + 1) / 2
        · exact ⟨((∏ x ∈ s, (x + 1) / 2) - (1 + 5000 * B)) / 500000, Or.inl (by omega)⟩
        · exact ⟨((1 + 5000 * B) - (∏ x ∈ s, (x + 1) / 2)) / 500000, Or.inr (by omega)⟩
      rcases hms with ⟨C, hC | hC⟩
      · have h1 : 2 * ((a + 1) / 2 * ∏ x ∈ s, (x + 1) / 2) =
            2 + 10000 * (A + B) + 1000000 * (50 * A * B + C + 5000 * A * C) := by
          rw [hma, hC]; ring
        have h2 : a * (∏ x ∈ s, x) + 1 = 2 + 10000 * (A + B) + 1000000 * (100 * A * B) := by
          rw [ha_eq, hb_eq]; ring
        rw [h1, h2]; omega
      · have h1 : 2 * ((a + 1) / 2 * ∏ x ∈ s, (x + 1) / 2) + 1000000 * (C + 5000 * A * C) =
            2 + 10000 * (A + B) + 1000000 * (50 * A * B) := by
          have := congrArg (fun z => 2 * (1 + 5000 * A) * z) hC
          rw [hma]; linarith only [this]
        have h2 : a * (∏ x ∈ s, x) + 1 = 2 + 10000 * (A + B) + 1000000 * (100 * A * B) := by
          rw [ha_eq, hb_eq]; ring
        omega
  have hm500k : m % 500000 = (u % 1000000 + 1) / 2 % 500000 := by
    have h := hm_congr S (fun x hx => (hS4 x hx).1)
    change (2 * m) % 1000000 = (u + 1) % 1000000 at h
    omega
  let nu := u % 1000000
  let np := p % 1000000
  let nq := q % 1000000
  have hdu5 : u / 100000 % 10 = 0 ∨ u / 100000 % 10 = 1 := by
    have := hbin 5; rw [show (10 : ℕ) ^ 5 = 100000 by decide] at this; omega
  have hnu_mem : nu ∈ ([10001, 110001] : List ℕ) := by
    dsimp only [nu]; rw [List.mem_cons, List.mem_singleton]
    rcases hdu5 with h | h <;> omega
  have hdigs := three_digits_le hp hq hp3 hq3 pp pq ppq 5
  rw [show (10 : ℕ) ^ 5 = 100000 by decide] at hdigs
  have hnp_eq : np = p % 100000 + (p / 100000 % 10) * 100000 := by dsimp only [np]; omega
  have hnq_eq : nq = q % 100000 + (q / 100000 % 10) * 100000 := by dsimp only [nq]; omega
  obtain ⟨P, hP, hPlo, hPhi⟩ := factor_window_p3 (k := 6) hp hp3 hgtp pp (by decide)
  obtain ⟨Q, hQ, hQlo, hQhi⟩ := factor_window_p3 (k := 6) hq hq3 hgtq pq (by decide)
  let rev := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun h f n => n % 10 * 10 ^ h + f (n / 10))
  have rz : ∀ n, rev 0 n = 0 := fun _ => rfl
  have rs : ∀ h n, rev (h + 1) n = n % 10 * 10 ^ h + rev h (n / 10) := fun _ _ => rfl
  have hwu := high_window rev rz rs hu0 pu rfl 5
  change rev 6 u * _ ≤ _ ∧ _ < (rev 6 u + 1) * _ at hwu
  rw [← rev_mod rev rz rs 6 u, show (10 : ℕ) ^ 6 = 1000000 by decide] at hwu
  have hwM := high_window rev rz rs hM0 hMpal rfl 5
  change rev 6 M * _ ≤ _ ∧ _ < (rev 6 M + 1) * _ at hwM
  rw [← rev_mod rev rz rs 6 M, show (10 : ℕ) ^ 6 = 1000000 by decide] at hwM
  have hlog_le := (case_even_mantissa hS hp hq hp3 hq3 hgtp hgtq hbin hpal hMpal hM4).1
  have heq_log : Nat.log 10 u + Nat.log 10 p + Nat.log 10 q = Nat.log 10 M + 3 := by
    change Nat.log 10 M ≤ Nat.log 10 u + Nat.log 10 p + Nat.log 10 q at hlog_le
    change Nat.log 10 u + Nat.log 10 p + Nat.log 10 q - Nat.log 10 M = 3 at he3
    omega
  have hpow_log : 10 ^ Nat.log 10 u * (10 ^ Nat.log 10 p * 10 ^ Nat.log 10 q) = 1000 * 10 ^ Nat.log 10 M := by
    rw [← pow_add, ← pow_add, ← Nat.add_assoc, heq_log, pow_add]; ring
  have hpow2M : 2048 * M = (∏ x ∈ S, (x + 1)) * ((p + 1) * (q + 1)) := by
    have hm2 := two_pow_mul_m (fun x hx => (hS x hx).2)
    rw [hcard] at hm2
    have hp2 : 2 * ((p + 1) / 2) = p + 1 := by omega
    have hq2 : 2 * ((q + 1) / 2) = q + 1 := by omega
    calc
      2048 * M = (2 ^ 9 * m) * ((2 * ((p + 1) / 2)) * (2 * ((q + 1) / 2))) := by ring
      _ = (∏ x ∈ S, (x + 1)) * ((p + 1) * (q + 1)) := by rw [hm2, hp2, hq2]
  have hPlo' : P.1 * 10 ^ Nat.log 10 p ≤ (p + 1) * 100000 := hPlo
  have hPhi' : (p + 1) * 100000 ≤ P.2 * 10 ^ Nat.log 10 p := hPhi
  have hQlo' : Q.1 * 10 ^ Nat.log 10 q ≤ (q + 1) * 100000 := hQlo
  have hQhi' : (q + 1) * 100000 ≤ Q.2 * 10 ^ Nat.log 10 q := hQhi
  have hwM1 : rev 6 (M % 1000000) * 10 ^ Nat.log 10 M ≤ M * 100000 := by
    simpa only [show (10 : ℕ) ^ 5 = 100000 by decide] using hwM.1
  have hwM2 : M * 100000 < (rev 6 (M % 1000000) + 1) * 10 ^ Nat.log 10 M := by
    simpa only [show (10 : ℕ) ^ 5 = 100000 by decide] using hwM.2
  have hwu1 : rev 6 nu * 10 ^ Nat.log 10 u ≤ u * 100000 := by
    simpa only [show (10 : ℕ) ^ 5 = 100000 by decide] using hwu.1
  have hwu2 : u * 100000 ≤ (rev 6 nu + 1) * 10 ^ Nat.log 10 u := by
    exact (show u * 100000 < (rev 6 nu + 1) * 10 ^ Nat.log 10 u by
      simpa only [show (10 : ℕ) ^ 5 = 100000 by decide] using hwu.2).le
  have hulo : rev 6 nu * 10000000 * 10 ^ Nat.log 10 u ≤ 10000000 * 100000 * (∏ x ∈ S, (x + 1)) := by
    have hu_le : u ≤ ∏ x ∈ S, (x + 1) := prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.le_succ _)
    have h1 : rev 6 nu * 10 ^ Nat.log 10 u ≤ (∏ x ∈ S, (x + 1)) * 100000 :=
      hwu1.trans (Nat.mul_le_mul_right _ hu_le)
    have h2 := Nat.mul_le_mul_left 10000000 h1
    linarith only [h2]
  have huhi : 10000000 * 100000 * (∏ x ∈ S, (x + 1)) ≤ (rev 6 nu + 1) * 10000012 * 10 ^ Nat.log 10 u := by
    calc
      10000000 * 100000 * (∏ x ∈ S, (x + 1)) = 100000 * (10000000 * (∏ x ∈ S, (x + 1))) := by ring
      _ ≤ 100000 * (10000012 * u) := Nat.mul_le_mul_left _ hboost_u
      _ = 10000012 * (u * 100000) := by ring
      _ ≤ 10000012 * ((rev 6 nu + 1) * 10 ^ Nat.log 10 u) := Nat.mul_le_mul_left _ hwu2
      _ = (rev 6 nu + 1) * 10000012 * 10 ^ Nat.log 10 u := by ring
  have hbd_lo : 1000 * (rev 6 nu * 10000000 * P.1 * Q.1) < (rev 6 (M % 1000000) + 1) * (10000000 * 100000 ^ 2 * 2048) := by
    apply Nat.lt_of_mul_lt_mul_right (a := 10 ^ Nat.log 10 M)
    have h1 := Nat.mul_le_mul hulo (Nat.mul_le_mul hPlo' hQlo')
    have h2 : 1000 * (rev 6 nu * 10000000 * P.1 * Q.1) * 10 ^ Nat.log 10 M ≤
        2048 * (M * 100000) * (10000000 * 100000 ^ 2) := by
      calc
        1000 * (rev 6 nu * 10000000 * P.1 * Q.1) * 10 ^ Nat.log 10 M
          = rev 6 nu * 10000000 * P.1 * Q.1 * (1000 * 10 ^ Nat.log 10 M) := by ring
        _ = (rev 6 nu * 10000000 * 10 ^ Nat.log 10 u) *
            ((P.1 * 10 ^ Nat.log 10 p) * (Q.1 * 10 ^ Nat.log 10 q)) := by rw [← hpow_log]; ring
        _ ≤ (10000000 * 100000 * (∏ x ∈ S, (x + 1))) * (((p + 1) * 100000) * ((q + 1) * 100000)) := h1
        _ = 10000000 * 100000 ^ 3 * ((∏ x ∈ S, (x + 1)) * ((p + 1) * (q + 1))) := by ring
        _ = 2048 * (M * 100000) * (10000000 * 100000 ^ 2) := by rw [← hpow2M]; ring
    have h3 : 2048 * (M * 100000) < 2048 * ((rev 6 (M % 1000000) + 1) * 10 ^ Nat.log 10 M) :=
      Nat.mul_lt_mul_of_pos_left hwM2 (by decide)
    have h4 := Nat.mul_lt_mul_of_pos_right h3 (show 0 < 10000000 * 100000 ^ 2 by decide)
    linarith only [h2, h4]
  have hbd_hi : rev 6 (M % 1000000) * (10000000 * 100000 ^ 2 * 2048) ≤
      1000 * ((rev 6 nu + 1) * 10000012 * P.2 * Q.2) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 10 ^ Nat.log 10 M by positivity)
    have h1 := Nat.mul_le_mul huhi (Nat.mul_le_mul hPhi' hQhi')
    have h2 : 10000000 * 100000 ^ 2 * 2048 * (M * 100000) ≤
        1000 * ((rev 6 nu + 1) * 10000012 * P.2 * Q.2) * 10 ^ Nat.log 10 M := by
      calc
        10000000 * 100000 ^ 2 * 2048 * (M * 100000)
          = 10000000 * 100000 ^ 3 * (2048 * M) := by ring
        _ = (10000000 * 100000 * (∏ x ∈ S, (x + 1))) * (((p + 1) * 100000) * ((q + 1) * 100000)) := by
            rw [hpow2M]; ring
        _ ≤ ((rev 6 nu + 1) * 10000012 * 10 ^ Nat.log 10 u) *
            ((P.2 * 10 ^ Nat.log 10 p) * (Q.2 * 10 ^ Nat.log 10 q)) := h1
        _ = (rev 6 nu + 1) * 10000012 * P.2 * Q.2 *
            (10 ^ Nat.log 10 u * (10 ^ Nat.log 10 p * 10 ^ Nat.log 10 q)) := by ring
        _ = 1000 * ((rev 6 nu + 1) * 10000012 * P.2 * Q.2) * 10 ^ Nat.log 10 M := by rw [hpow_log]; ring
    have h3 := Nat.mul_le_mul_left (10000000 * 100000 ^ 2 * 2048) hwM1
    linarith only [h2, h3]
  have hM_mod : M % 500000 = ((nu + 1) / 2 % 500000 * ((np + 1) / 2) * ((nq + 1) / 2)) % 500000 := by
    have hp_h : (p + 1) / 2 % 500000 = (np + 1) / 2 % 500000 :=
      half_congr_mod (k := 6) (Nat.odd_iff.mpr (by omega)) (by decide)
    have hq_h : (q + 1) / 2 % 500000 = (nq + 1) / 2 % 500000 :=
      half_congr_mod (k := 6) (Nat.odd_iff.mpr (by omega)) (by decide)
    have hm500k' : m % 500000 = (nu + 1) / 2 % 500000 := hm500k
    dsimp only [M]
    rw [← Nat.mul_assoc]
    simp only [Nat.mul_mod, hm500k', hp_h, hq_h, Nat.mod_mod]
  have hM_cand : M % 1000000 ∈ [((nu + 1) / 2 % 500000 * ((np + 1) / 2) * ((nq + 1) / 2)) % 500000,
      ((nu + 1) / 2 % 500000 * ((np + 1) / 2) * ((nq + 1) / 2)) % 500000 + 500000] := by
    rw [List.mem_cons, List.mem_singleton]; omega
  have hM10_4 : M % 1000000 % 10 = 4 := by
    rw [Nat.mod_mod_of_dvd _ (by decide : 10 ∣ 1000000)]; exact hM4
  have hcheck :
      let rev' := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
        (fun h f n => n % 10 * 10 ^ h + f (n / 10))
      let opts_p := fun v : ℕ =>
        let a := rev' 6 v
        let L := Nat.log 10 v
        (a, a + 1) ::
          (if 100 ≤ v ∧ v < 1000000 ∧ L % 2 = 0 ∧ v % 3 ≠ 0 ∧ a * 10 ^ L = v * 100000
           then [((v + 1) * (100000 / 10 ^ L), (v + 1) * (100000 / 10 ^ L))] else [])
      let DEN := 10000000 * 100000 ^ 2 * 2048
      (([10001, 110001] : List ℕ).all fun um =>
        ([(23, 113), (113, 23)] : List (ℕ × ℕ)).all fun pq0 =>
          [0, 1, 2, 3].all fun dp => [0, 1, 2, 3].all fun dq =>
            let np' := pq0.1 + dp * 100000
            let nq' := pq0.2 + dq * 100000
            let M_mod := ((um + 1) / 2 % 500000 * ((np' + 1) / 2) * ((nq' + 1) / 2)) % 500000
            (opts_p np').all fun P' => (opts_p nq').all fun Q' =>
              [M_mod, M_mod + 500000].all fun Mc =>
                if Mc % 10 != 4 then true
                else !(decide (1000 * (rev' 6 um * 10000000 * P'.1 * Q'.1) < (rev' 6 Mc + 1) * DEN ∧
                               rev' 6 Mc * DEN ≤ 1000 * ((rev' 6 um + 1) * 10000012 * P'.2 * Q'.2)))) = true := by
    decide +kernel
  have h1 := List.all_eq_true.mp hcheck nu hnu_mem
  have h2 := List.all_eq_true.mp h1 (p % 100000, q % 100000) hpq5
  have h3 := List.all_eq_true.mp h2 (p / 100000 % 10) (by simp; omega)
  have h4 := List.all_eq_true.mp h3 (q / 100000 % 10) (by simp; omega)
  dsimp only at h4
  rw [← hnp_eq, ← hnq_eq] at h4
  have h5 := List.all_eq_true.mp h4 P (by simpa using hP)
  have h6 := List.all_eq_true.mp h5 Q (by simpa using hQ)
  have h7 := List.all_eq_true.mp h6 (M % 1000000) hM_cand
  rw [hM10_4] at h7
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true',
    decide_eq_false_iff_not] at h7
  exact h7 ⟨hbd_lo, hbd_hi⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private lemma case_even_r9_kill {S : Finset ℕ} {p q : ℕ} (hcard : S.card = 9)
    (hS : ∀ x ∈ S, x.Prime ∧ x % 10 = 1) (hp : p.Prime) (hq : q.Prime)
    (hp3 : p % 10 = 3) (hq3 : q % 10 = 3) (hgtp : 3 < p) (hgtq : 3 < q)
    (hbin : ∀ i, (∏ x ∈ S, x) / 10 ^ i % 10 ≤ 1)
    (hpal : ∀ d ∈ ((∏ x ∈ S, x) * (p * q)).divisors, Pal d)
    (hMpal : Pal ((∏ x ∈ S, (x + 1) / 2) * ((p + 1) / 2 * ((q + 1) / 2))))
    (hM4 : ((∏ x ∈ S, (x + 1) / 2) * ((p + 1) / 2 * ((q + 1) / 2))) % 10 = 4)
    (he3 : Nat.log 10 (∏ x ∈ S, x) + Nat.log 10 p + Nat.log 10 q -
           Nat.log 10 ((∏ x ∈ S, (x + 1) / 2) * ((p + 1) / 2 * ((q + 1) / 2))) = 3) :
    False := by
  have hu1 : (∏ x ∈ S, x) % 10 = 1 := prod_mod_ten_eq_one (fun x hx => (hS x hx).2)
  have hu2 : (∏ x ∈ S, x) % 100 = 1 := r9_u_mod100 hcard hS hp hq hp3 hq3 hgtp hgtq hbin hpal hMpal hM4 he3
  let r1 : List (ℕ × ℕ) := [(3, 3)]
  let r2 : List (ℕ × ℕ) := [(3, 3), (3, 13), (3, 23), (3, 33), (13, 3), (13, 23), (23, 3), (23, 13), (33, 3)]
  let r3 : List (ℕ × ℕ) := [(13, 23), (13, 103), (13, 223), (13, 303), (23, 13), (23, 113), (23, 213), (33, 103),
    (103, 13), (103, 33), (103, 113), (103, 133), (103, 213), (113, 23), (113, 103), (133, 103),
    (213, 23), (213, 103), (223, 13), (303, 13)]
  let r4 : List (ℕ × ℕ) := [(13, 223), (13, 1023), (13, 2223), (13, 3023), (23, 113), (23, 1113), (23, 2113),
    (113, 23), (113, 2023), (213, 1023), (223, 13), (223, 1013), (223, 2013), (1013, 223), (1013, 1023),
    (1023, 13), (1023, 213), (1023, 1013), (1023, 2013), (1113, 23), (2013, 223), (2013, 1023),
    (2023, 113), (2113, 23), (2223, 13), (3023, 13)]
  let r5 : List (ℕ × ℕ) := [(13, 2223), (13, 22223), (13, 30223), (23, 113), (23, 2113), (23, 10113),
    (23, 12113), (23, 20113), (23, 30113), (113, 23), (113, 12023), (113, 20023), (223, 1013), (223, 11013),
    (223, 21013), (1013, 223), (1013, 20223), (1113, 10023), (2013, 10223), (2113, 23), (2223, 13),
    (2223, 10013), (2223, 20013), (10013, 2223), (10023, 1113), (10023, 11113), (10113, 23), (10113, 20023),
    (10223, 2013), (10223, 20013), (11013, 223), (11113, 10023), (12023, 113), (12113, 23), (20013, 2223),
    (20013, 10223), (20023, 113), (20023, 10113), (20113, 23), (20223, 1013), (21013, 223), (22223, 13),
    (30113, 23), (30223, 13)]
  let r5u : List (ℕ × ℕ) := [(23, 113), (113, 23)]
  let r6 : List (ℕ × ℕ) := [(13, 2223), (23, 12113), (23, 112113), (23, 212113), (2113, 300023), (2223, 13),
    (2223, 100013), (10223, 102013), (12113, 23), (12113, 200023), (100013, 2223), (100023, 202113),
    (102013, 10223), (112113, 23), (200023, 12113), (202113, 100023), (212113, 23), (300023, 2113)]
  let r7 : List (ℕ × ℕ) := [(13, 1002223), (13, 3002223), (1000013, 1002223), (1002223, 13),
    (1002223, 1000013), (1002223, 2000013), (2000013, 1002223), (3002223, 13)]
  let r8 : List (ℕ × ℕ) := [(13, 1002223), (13, 13002223), (13, 21002223), (1000013, 11002223),
    (1002223, 13), (1002223, 2000013), (1002223, 10000013), (1002223, 12000013), (1002223, 20000013),
    (2000013, 1002223), (10000013, 1002223), (11000013, 11002223), (11002223, 1000013), (11002223, 11000013),
    (12000013, 1002223), (13002223, 13), (20000013, 1002223), (21002223, 13)]
  have h1 : (p % 10 ^ 1, q % 10 ^ 1) ∈ r1 := by simp [r1, hp3, hq3]
  have hs2 := r9_advance_step 2 (by decide) r1 r2 [] (by decide +kernel) hcard hS hp hq hp3 hq3 hgtp hgtq hbin hpal hMpal hM4 he3 hu1 h1
  rcases hs2 with ⟨_, h2⟩ | ⟨_, hbad⟩
  · have hs3 := r9_advance_step 3 (by decide) r2 r3 [] (by decide +kernel) hcard hS hp hq hp3 hq3 hgtp hgtq hbin hpal hMpal hM4 he3 hu2 h2
    rcases hs3 with ⟨hu3, h3⟩ | ⟨_, hbad⟩
    · have hs4 := r9_advance_step 4 (by decide) r3 r4 [] (by decide +kernel) hcard hS hp hq hp3 hq3 hgtp hgtq hbin hpal hMpal hM4 he3 hu3 h3
      rcases hs4 with ⟨hu4, h4⟩ | ⟨_, hbad⟩
      · have hs5 := r9_advance_step 5 (by decide) r4 r5 r5u (by decide +kernel) hcard hS hp hq hp3 hq3 hgtp hgtq hbin hpal hMpal hM4 he3 hu4 h4
        rcases hs5 with ⟨hu5, h5⟩ | ⟨hu5, h5u⟩
        · have hs6 := r9_advance_step 6 (by decide) r5 r6 [] (by decide +kernel) hcard hS hp hq hp3 hq3 hgtp hgtq hbin hpal hMpal hM4 he3 hu5 h5
          rcases hs6 with ⟨hu6, h6⟩ | ⟨_, hbad⟩
          · have hs7 := r9_advance_step 7 (by decide) r6 r7 [] (by decide +kernel) hcard hS hp hq hp3 hq3 hgtp hgtq hbin hpal hMpal hM4 he3 hu6 h6
            rcases hs7 with ⟨hu7, h7⟩ | ⟨_, hbad⟩
            · have hs8 := r9_advance_step 8 (by decide) r7 r8 [] (by decide +kernel) hcard hS hp hq hp3 hq3 hgtp hgtq hbin hpal hMpal hM4 he3 hu7 h7
              rcases hs8 with ⟨hu8, h8⟩ | ⟨_, hbad⟩
              · have hs9 := r9_advance_step 9 (by decide) r8 [] [] (by decide +kernel) hcard hS hp hq hp3 hq3 hgtp hgtq hbin hpal hMpal hM4 he3 hu8 h8
                rcases hs9 with ⟨_, h9⟩ | ⟨_, h9⟩ <;> exact List.not_mem_nil h9
              · exact List.not_mem_nil hbad
            · exact List.not_mem_nil hbad
          · exact List.not_mem_nil hbad
        · exact r9_kill_10001_k6 hcard hS hp hq hp3 hq3 hgtp hgtq hbin hpal hMpal hM4 he3 hu5 h5u
      · exact List.not_mem_nil hbad
    · exact List.not_mem_nil hbad
  · exact List.not_mem_nil hbad

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 20000 in
private lemma case_even_card_ge_19 {S : Finset ℕ} {p q : ℕ}
    (hcard : 2 ≤ S.card) (hS : ∀ x ∈ S, x.Prime ∧ x % 10 = 1)
    (hp : p.Prime) (hq : q.Prime) (hp3 : p % 10 = 3) (hq3 : q % 10 = 3)
    (hgtp : 3 < p) (hgtq : 3 < q)
    (hbin : ∀ i, (∏ x ∈ S, x) / 10 ^ i % 10 ≤ 1)
    (hpal : ∀ d ∈ ((∏ x ∈ S, x) * (p * q)).divisors, Pal d)
    (hMpal : Pal ((∏ x ∈ S, (x + 1) / 2) * ((p + 1) / 2 * ((q + 1) / 2))))
    (hM4 : ((∏ x ∈ S, (x + 1) / 2) * ((p + 1) / 2 * ((q + 1) / 2))) % 10 = 4) :
    19 ≤ S.card := by
  by_contra! hlt
  obtain ⟨_, hm1, hm2⟩ := case_even_mantissa hS hp hq hp3 hq3 hgtp hgtq hbin hpal hMpal hM4
  rcases case_even_small_r_candidates hcard (by omega) hm1 hm2 with
    ⟨hr, he⟩ | ⟨hr, he⟩ | ⟨hr, he⟩
  · exact case_even_k4_kill 6 2 (by decide +kernel) hr hS hp hq hp3 hq3 hgtp hgtq hbin hpal hMpal hM4 he
  · exact case_even_r9_kill hr hS hp hq hp3 hq3 hgtp hgtq hbin hpal hMpal hM4 he
  · exact case_even_k4_kill 16 5 (by decide +kernel) hr hS hp hq hp3 hq3 hgtp hgtq hbin hpal hMpal hM4 he

end CaseEvenPQ

-- Branch 1: one prime is 3 (WLOG p = 3), forcing M = m * (q + 1) = 4 (mod 10),
-- 23 <= |S|, disjoint digits 3 * d_i(u) + d_i(q) <= 3, and the depth-1 mantissa constraint.
def H1 : Prop :=
  ∀ (S : Finset ℕ) (q : ℕ), 23 ≤ S.card →
    (∀ x ∈ S, Nat.Prime x ∧ x % 10 = 1 ∧ ∀ i : ℕ, x / 10 ^ i % 10 ≤ 1) →
    q.Prime → q % 10 = 3 → 3 < q → (∀ i : ℕ, q / 10 ^ i % 10 ≤ 3) →
    let u := ∏ x ∈ S, x
    let m := ∏ x ∈ S, (x + 1) / 2
    2 ^ S.card ≤ Nat.log 10 u + 1 →
    (∀ i : ℕ, u / 10 ^ i % 10 ≤ 1) →
    (∀ i : ℕ, 0 < i → 3 * (u / 10 ^ i % 10) + q / 10 ^ i % 10 ≤ 3) →
    (∃ e : ℕ, 4 * 2 ^ (S.card + 2) < 15 * 10 ^ e ∧ 12 * 10 ^ e < 5 * 2 ^ (S.card + 2)) →
    (∀ d ∈ (u * (3 * q)).divisors, Pal d) →
    ¬ Pal (m * (q + 1))

-- Branch 2: odd divisor mean M % 10 = 9, forcing p, q = 13 (mod 100),
-- d_2(p) + d_2(q) <= 2, u = 1 (mod 1000), 277 <= |S|, and the depth-3 mantissa constraint.
def H2 : Prop :=
  ∀ (S : Finset ℕ) (p q : ℕ), 277 ≤ S.card →
    (∀ x ∈ S, Nat.Prime x ∧ x % 1000 = 1 ∧ 4 ≤ Nat.log 10 x ∧ ∀ i : ℕ, x / 10 ^ i % 10 ≤ 1) →
    p.Prime → q.Prime → p % 100 = 13 → q % 100 = 13 →
    4 ≤ Nat.log 10 p → Nat.log 10 p < Nat.log 10 q →
    p / 100 % 10 + q / 100 % 10 ≤ 2 →
    let u := ∏ x ∈ S, x
    let m := ∏ x ∈ S, (x + 1) / 2
    let s := p / 100 % 10 + q / 100 % 10
    u % 1000 = 1 →
    2 ^ S.card ≤ Nat.log 10 u + 1 →
    (∀ i : ℕ, u / 10 ^ i % 10 ≤ 1) →
    (∃ e T : ℕ,
      ((s = 0 ∧ (T = 940 ∨ T = 945)) ∨ (s = 1 ∧ (T = 993 ∨ T = 998)) ∨
       (s = 2 ∧ (T = 942 ∨ T = 947))) ∧
      T * 10000 * 2 ^ (S.card + 2) < (962 + 3 * s) * 10002 * 10 ^ e ∧
      (961 + 3 * s) * 10 ^ e < (T + 1) * 2 ^ (S.card + 2)) →
    (∀ d ∈ (u * (p * q)).divisors, Pal d) →
    ¬ Pal (m * ((p + 1) / 2 * ((q + 1) / 2)))

-- Branch 3: even divisor mean M % 10 = 4 with p, q > 3 (WLOG log10 p < log10 q),
-- forcing 19 <= |S|, digits <= 3, disjoint interior supports, and the depth-1 mantissa constraint.
def H3 : Prop :=
  ∀ (S : Finset ℕ) (p q : ℕ), 19 ≤ S.card →
    (∀ x ∈ S, Nat.Prime x ∧ x % 10 = 1 ∧ ∀ i : ℕ, x / 10 ^ i % 10 ≤ 1) →
    p.Prime → q.Prime → p % 10 = 3 → q % 10 = 3 →
    3 < p → Nat.log 10 p < Nat.log 10 q →
    (∀ i : ℕ, p / 10 ^ i % 10 ≤ 3) → (∀ i : ℕ, q / 10 ^ i % 10 ≤ 3) →
    let u := ∏ x ∈ S, x
    let m := ∏ x ∈ S, (x + 1) / 2
    2 ^ S.card ≤ Nat.log 10 u + 1 →
    (∀ i : ℕ, u / 10 ^ i % 10 ≤ 1) →
    (∀ i : ℕ, 0 < i → 9 * (u / 10 ^ i % 10) + p * q / 10 ^ i % 10 ≤ 9) →
    (m * ((p + 1) / 2 * ((q + 1) / 2))) % 10 = 4 →
    (∃ e : ℕ, 40 * 2 ^ (S.card + 2) < 113 * 10 ^ e ∧ 9 * 10 ^ e < 5 * 2 ^ (S.card + 2)) →
    (∀ d ∈ (u * (p * q)).divisors, Pal d) →
    ¬ Pal (m * ((p + 1) / 2 * ((q + 1) / 2)))

theorem main : H1 → H2 → H3 → OMA.R_oeis_a326929_R1_H1_R1_H2_R1.H4 := by
  intro h₁ h₂ h₃ S p q hcard hS hp hq hne hp3 hq3 u m hm5 _ hlen hbin hpal hMpal
  have hu0 : u ≠ 0 := prod_ne_zero (fun x hx => (hS x hx).1)
  have hu1 : u % 10 = 1 := prod_mod_ten_eq_one (fun x hx => (hS x hx).2)
  have ht0 : u * (p * q) ≠ 0 := Nat.mul_ne_zero hu0 (Nat.mul_ne_zero hp.ne_zero hq.ne_zero)
  have pu := pal_of_dvd ht0 hpal (dvd_mul_right _ _)
  have pp := pal_of_dvd ht0 hpal ((dvd_mul_right p q).trans (dvd_mul_left _ _))
  have pq := pal_of_dvd ht0 hpal ((dvd_mul_left q p).trans (dvd_mul_left _ _))
  have ppq := pal_of_dvd ht0 hpal (dvd_mul_left _ _)
  have pupq := pal_of_dvd ht0 hpal dvd_rfl
  have hSbin : ∀ x ∈ S, Nat.Prime x ∧ x % 10 = 1 ∧ ∀ i : ℕ, x / 10 ^ i % 10 ≤ 1 :=
    fun x hx => ⟨(hS x hx).1, (hS x hx).2, prime_binary_of_u ht0 hS (dvd_mul_right _ _) hpal hbin hx⟩
  by_cases hp_eq3 : p = 3
  · subst hp_eq3
    have hgtq : 3 < q := by have := hq.two_le; omega
    have hMpal' : Pal (m * (q + 1)) := by
      have hq2 : (3 + 1) / 2 * ((q + 1) / 2) = q + 1 := by omega
      rwa [hq2] at hMpal
    obtain ⟨_, hqd, hdisj, _, hm1, hm2⟩ := case_p3_mantissa hS hq hq3 hgtq hbin hpal hMpal'
    have h23 := case_p3_card_ge_23 hcard hS hq hq3 hgtq hbin hpal hMpal'
    exact h₁ S q h23 hSbin hq hq3 hgtq hqd hlen hbin hdisj ⟨_, hm1, hm2⟩ hpal hMpal'
  by_cases hq_eq3 : q = 3
  · subst hq_eq3
    have hgtp : 3 < p := by have := hp.two_le; omega
    rw [mul_comm p 3] at hpal
    have hMpal' : Pal (m * (p + 1)) := by
      have hp2 : (p + 1) / 2 * ((3 + 1) / 2) = p + 1 := by omega
      rwa [hp2] at hMpal
    obtain ⟨_, hpd, hdisj, _, hm1, hm2⟩ := case_p3_mantissa hS hp hp3 hgtp hbin hpal hMpal'
    have h23 := case_p3_card_ge_23 hcard hS hp hp3 hgtp hbin hpal hMpal'
    exact h₁ S p h23 hSbin hp hp3 hgtp hpd hlen hbin hdisj ⟨_, hm1, hm2⟩ hpal hMpal'
  have hgtp : 3 < p := by have := hp.two_le; omega
  have hgtq : 3 < q := by have := hq.two_le; omega
  have hlogne : Nat.log 10 p ≠ Nat.log 10 q := log_ne_of_pq hp hq hne hp3 hq3 pp pq ppq
  -- WLOG Nat.log 10 p < Nat.log 10 q
  suffices hord : ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → p % 10 = 3 → q % 10 = 3 →
      3 < p → 3 < q → Nat.log 10 p < Nat.log 10 q →
      (∀ d ∈ (u * (p * q)).divisors, Pal d) →
      Pal (m * ((p + 1) / 2 * ((q + 1) / 2))) → False by
    rcases lt_or_gt_of_ne hlogne with hlt | hlt
    · exact hord p q hp hq hne hp3 hq3 hgtp hgtq hlt hpal hMpal
    · rw [mul_comm p q] at hpal
      rw [mul_comm ((p + 1) / 2) ((q + 1) / 2)] at hMpal
      exact hord q p hq hp hne.symm hq3 hp3 hgtq hgtp hlt hpal hMpal
  clear hp hq hne hp3 hq3 hgtp hgtq hlogne pp pq ppq pupq hpal hMpal ht0 p q hp_eq3 hq_eq3
  intro p q hp hq hne hp3 hq3 hgtp hgtq hloglt hpal hMpal
  have ht0 : u * (p * q) ≠ 0 := Nat.mul_ne_zero hu0 (Nat.mul_ne_zero hp.ne_zero hq.ne_zero)
  have pp := pal_of_dvd ht0 hpal ((dvd_mul_right p q).trans (dvd_mul_left _ _))
  have pq := pal_of_dvd ht0 hpal ((dvd_mul_left q p).trans (dvd_mul_left _ _))
  have ppq := pal_of_dvd ht0 hpal (dvd_mul_left _ _)
  have pupq := pal_of_dvd ht0 hpal dvd_rfl
  rcases mean_mod_ten hm5 hp3 hq3 with hM4 | hM9
  · have hdigs := three_digits_le hp hq hp3 hq3 pp pq ppq
    have hdisj : ∀ i, 0 < i → 9 * (u / 10 ^ i % 10) + p * q / 10 ^ i % 10 ≤ 9 :=
      fun i hi => upq_disjoint hu0 hp.ne_zero hq.ne_zero hu1 hp3 hq3 pu ppq pupq hi
    obtain ⟨_, hm1, hm2⟩ := case_even_mantissa hS hp hq hp3 hq3 hgtp hgtq hbin hpal hMpal hM4
    have h19 := case_even_card_ge_19 hcard hS hp hq hp3 hq3 hgtp hgtq hbin hpal hMpal hM4
    exact h₃ S p q h19 hSbin hp hq hp3 hq3 hgtp hloglt (fun i => (hdigs i).1) (fun i => (hdigs i).2)
      hlen hbin hdisj hM4 ⟨_, hm1, hm2⟩ hpal hMpal
  · obtain ⟨hp100, hq100, hsle, hu1000, hS1000, hlogp, _, _, _⟩ :=
      odd_mean_digits hS hp hq hp3 hq3 hpal hM9
    obtain ⟨e, T, hT, hm1, hm2⟩ := odd_mean_mantissa hS hp hq hp3 hq3 hbin hpal hMpal hM9
    have h277 := odd_mean_card_ge_277 hcard hT hm1 hm2
    have hS_odd : ∀ x ∈ S, Nat.Prime x ∧ x % 1000 = 1 ∧ 4 ≤ Nat.log 10 x ∧ ∀ i : ℕ, x / 10 ^ i % 10 ≤ 1 :=
      fun x hx => ⟨(hS x hx).1, (hS1000 x hx).1, (hS1000 x hx).2, (hSbin x hx).2.2⟩
    exact h₂ S p q h277 hS_odd hp hq hp100 hq100 hlogp hloglt hsle hu1000 hlen hbin
      ⟨e, T, hT, hm1, hm2⟩ hpal hMpal

end OMA.R_oeis_a326929_R1_H1_R1_H2_R1_H4_R1
