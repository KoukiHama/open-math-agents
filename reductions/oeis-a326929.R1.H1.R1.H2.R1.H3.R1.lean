import OMAReductions.R_oeis_a326929_R1_H1_R1_H2_R1

-- Reduction oeis-a326929.R1.H1.R1.H2.R1.H3.R1 of step oeis-a326929.R1.H1.R1.H2.R1.H3
-- Credit: @Pampasgras

namespace OMA.R_oeis_a326929_R1_H1_R1_H2_R1_H3_R1
open Finset OMA.S_oeis_a326929 OMA.R_oeis_a326929_R1_H1_R1

-- ============================================================================
-- Section 1: Carry-free digit multiplication & binary-digit structure
-- ============================================================================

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

private lemma product_log_eq {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0)
    (px : Pal x) (py : Pal y) (pxy : Pal (x * y)) (h10 : (x % 10) * (y % 10) < 10) :
    Nat.log 10 (x * y) = Nat.log 10 x + Nat.log 10 y := by
  let k := Nat.log 10 x + Nat.log 10 y
  have wx := pal_at_log hx px
  have wy := pal_at_log hy py
  have lo : (x % 10) * (y % 10) * 10 ^ k ≤ x * y := by
    unfold k; rw [pow_add, mul_mul_mul_comm]; exact Nat.mul_le_mul wx.2.1 wy.2.1
  have hi : x * y < (x % 10 + 1) * (y % 10 + 1) * 10 ^ k := by
    unfold k; rw [pow_add, mul_mul_mul_comm]; exact Nat.mul_lt_mul'' wx.2.2 wy.2.2
  have hlo : 10 ^ k ≤ x * y :=
    (show 10 ^ k ≤ (x % 10) * (y % 10) * 10 ^ k by
      simpa using Nat.mul_le_mul_right (10 ^ k) (Nat.mul_pos wx.1 wy.1)).trans lo
  have hhi : x * y < 100 * 10 ^ k := hi.trans_le (Nat.mul_le_mul_right _
    (Nat.mul_le_mul (show x % 10 + 1 ≤ 10 by omega) (show y % 10 + 1 ≤ 10 by omega)))
  have win := pal_two_windows pxy hlo hhi
  rw [Nat.mul_mod, Nat.mod_eq_of_lt h10] at win
  rcases win with w | w
  · have u : x * y < 10 * 10 ^ k := w.2.2.trans_le (Nat.mul_le_mul_right _ (by omega))
    exact Nat.log_eq_of_pow_le_of_lt_pow hlo (by simpa only [pow_succ, Nat.mul_comm] using u)
  · exfalso
    have h1 := Nat.lt_of_mul_lt_mul_right (w.2.1.trans_lt hi)
    have hpos : 0 < x % 10 ∧ 0 < y % 10 := ⟨wx.1, wy.1⟩
    have hlt1 : x % 10 < 10 := Nat.mod_lt _ (by decide)
    have hlt2 : y % 10 < 10 := Nat.mod_lt _ (by decide)
    interval_cases a : x % 10 <;> interval_cases b : y % 10 <;> omega

private lemma carry_free_mul {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0)
    (px : Pal x) (py : Pal y) (pxy : Pal (x * y)) (h10 : (x % 10) * (y % 10) < 10) (i : ℕ) :
    (∑ e ∈ antidiagonal i, (x / 10 ^ e.1 % 10) * (y / 10 ^ e.2 % 10)) = x * y / 10 ^ i % 10 := by
  have hxy : x * y ≠ 0 := Nat.mul_ne_zero hx hy
  obtain ⟨P, dP, rP, vP, cP⟩ := dec_poly hx px
  obtain ⟨Q, dQ, rQ, vQ, cQ⟩ := dec_poly hy py
  have logeq := product_log_eq hx hy px py pxy h10
  let A := P * Q
  have rev : A.reverse = A := by unfold A; rw [Polynomial.reverse_mul_of_domain, rP, rQ]
  have val : A.eval 10 = x * y := by unfold A; rw [Polynomial.eval_mul, vP, vQ]
  have deg : A.natDegree = Nat.log 10 (x * y) := by
    have nP : P ≠ 0 := fun hz => hx (by rw [hz, Polynomial.eval_zero] at vP; exact vP.symm)
    have nQ : Q ≠ 0 := fun hz => hy (by rw [hz, Polynomial.eval_zero] at vQ; exact vQ.symm)
    unfold A; rw [Polynomial.natDegree_mul nP nQ, dP, dQ, logeq]
  let l := List.ofFn (fun i : Fin (A.natDegree + 1) => A.coeff i)
  have same : l = Nat.digits 10 (x * y) := by
    apply palindrome_coeffs_unique (pal_poly_coeffs A rev) (List.Palindrome.of_reverse_eq pxy)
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
          change (List.ofFn _).length ≤ i; rw [List.length_ofFn]; omega)]
  rw [same, Nat.getD_digits _ _ (by decide : 2 ≤ 10)] at he
  simpa only [A, Polynomial.coeff_mul, cP, cQ] using he

end Products

private lemma ends_le_mul {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0)
    (px : Pal x) (py : Pal y) (pxy : Pal (x * y)) (h10 : (x % 10) * (y % 10) < 10)
    {i : ℕ} (hi : 0 < i) :
    (x % 10) * (y / 10 ^ i % 10) + (x / 10 ^ i % 10) * (y % 10) ≤ x * y / 10 ^ i % 10 := by
  let f := fun e : ℕ × ℕ => (x / 10 ^ e.1 % 10) * (y / 10 ^ e.2 % 10)
  have sub : {(0, i), (i, 0)} ⊆ antidiagonal i := by simp [insert_subset_iff]
  have b := sum_le_sum_of_subset (f := f) sub
  rw [sum_pair (by simp [hi.ne, hi.ne'])] at b
  rw [← carry_free_mul hx hy px py pxy h10 i]
  simpa only [f, pow_zero, Nat.div_one] using b

private lemma two_terms_le_mul {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0)
    (px : Pal x) (py : Pal y) (pxy : Pal (x * y)) (h10 : (x % 10) * (y % 10) < 10)
    {i j : ℕ} (hj : 0 < j) :
    (x / 10 ^ (i + j) % 10) * (y % 10) + (x / 10 ^ i % 10) * (y / 10 ^ j % 10) ≤
      x * y / 10 ^ (i + j) % 10 := by
  let f := fun e : ℕ × ℕ => (x / 10 ^ e.1 % 10) * (y / 10 ^ e.2 % 10)
  have sub : {(i + j, 0), (i, j)} ⊆ antidiagonal (i + j) := by simp [insert_subset_iff]
  have b := sum_le_sum_of_subset (f := f) sub
  rw [sum_pair (by simp [hj.ne'])] at b
  rw [← carry_free_mul hx hy px py pxy h10 (i + j)]
  simpa only [f, pow_zero, Nat.div_one] using b

private lemma lift_digit (n D : ℕ) :
    n % D + D * ((n / D) % 10) = n % (10 * D) := by
  rw [← Nat.mod_mul_left_div_self, ← Nat.mod_mul_left_mod n 10 D]
  exact Nat.mod_add_div _ _

private lemma prod_mod10_one {S : Finset ℕ} (h : ∀ x ∈ S, x % 10 = 1) :
    (∏ x ∈ S, x) % 10 = 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [prod_insert ha, Nat.mul_mod, h a (mem_insert_self _ _),
      ih (fun x hx => h x (mem_insert_of_mem hx))]

private lemma prod_pos_of_primes {S : Finset ℕ} (h : ∀ x ∈ S, Nat.Prime x) :
    0 < ∏ x ∈ S, x :=
  Finset.prod_pos (fun x hx => (h x hx).pos)

private lemma pal_of_subset_prod {S T : Finset ℕ} {p : ℕ}
    (hS : ∀ x ∈ S, Nat.Prime x ∧ x % 10 = 1) (hp : p.Prime)
    (hpal : ∀ d ∈ ((∏ x ∈ S, x) * p).divisors, Pal d) (hsub : T ⊆ S) :
    Pal (∏ x ∈ T, x) := by
  have hu : (∏ x ∈ S, x) * p ≠ 0 :=
    Nat.mul_ne_zero (prod_pos_of_primes (fun x hx => (hS x hx).1)).ne' hp.ne_zero
  have hdvd : (∏ x ∈ T, x) ∣ (∏ x ∈ S, x) * p :=
    (Finset.prod_dvd_prod_of_subset T S id hsub).trans (dvd_mul_right _ _)
  exact hpal _ (Nat.mem_divisors.mpr ⟨hdvd, hu⟩)

private lemma pal_of_subset_mul_p {S T : Finset ℕ} {p : ℕ}
    (hS : ∀ x ∈ S, Nat.Prime x ∧ x % 10 = 1) (hp : p.Prime)
    (hpal : ∀ d ∈ ((∏ x ∈ S, x) * p).divisors, Pal d) (hsub : T ⊆ S) :
    Pal ((∏ x ∈ T, x) * p) := by
  have hu : (∏ x ∈ S, x) * p ≠ 0 :=
    Nat.mul_ne_zero (prod_pos_of_primes (fun x hx => (hS x hx).1)).ne' hp.ne_zero
  have hdvd : (∏ x ∈ T, x) * p ∣ (∏ x ∈ S, x) * p :=
    mul_dvd_mul_right (Finset.prod_dvd_prod_of_subset T S id hsub) p
  exact hpal _ (Nat.mem_divisors.mpr ⟨hdvd, hu⟩)

private lemma subset_binary {S T : Finset ℕ} {p : ℕ}
    (hS : ∀ x ∈ S, Nat.Prime x ∧ x % 10 = 1) (hp : p.Prime)
    (hbin : ∀ i, (∏ x ∈ S, x) / 10 ^ i % 10 ≤ 1)
    (hpal : ∀ d ∈ ((∏ x ∈ S, x) * p).divisors, Pal d) (hsub : T ⊆ S) (i : ℕ) :
    (∏ x ∈ T, x) / 10 ^ i % 10 ≤ 1 := by
  have eq : (∏ x ∈ T, x) * (∏ x ∈ S \ T, x) = ∏ x ∈ S, x := by
    rw [mul_comm]; exact Finset.prod_sdiff hsub
  have h1 : (∏ x ∈ T, x) % 10 = 1 := prod_mod10_one (fun x hx => (hS x (hsub hx)).2)
  have h2 : (∏ x ∈ S \ T, x) % 10 = 1 :=
    prod_mod10_one (fun x hx => (hS x (Finset.sdiff_subset hx)).2)
  by_cases hi : i = 0
  · rw [hi, pow_zero, Nat.div_one, h1]
  have he := ends_le_mul
    (prod_pos_of_primes (fun x hx => (hS x (hsub hx)).1)).ne'
    (prod_pos_of_primes (fun x hx => (hS x (Finset.sdiff_subset hx)).1)).ne'
    (pal_of_subset_prod hS hp hpal hsub)
    (pal_of_subset_prod hS hp hpal Finset.sdiff_subset)
    (eq ▸ pal_of_subset_prod hS hp hpal Subset.rfl)
    (by rw [h1, h2]; decide)
    (Nat.pos_of_ne_zero hi)
  rw [eq, h1, h2] at he
  have hb := hbin i
  omega

private lemma mem_binary {S : Finset ℕ} {p x : ℕ}
    (hS : ∀ z ∈ S, Nat.Prime z ∧ z % 10 = 1) (hp : p.Prime)
    (hbin : ∀ i, (∏ z ∈ S, z) / 10 ^ i % 10 ≤ 1)
    (hpal : ∀ d ∈ ((∏ z ∈ S, z) * p).divisors, Pal d) (hx : x ∈ S) (i : ℕ) :
    x / 10 ^ i % 10 ≤ 1 := by
  have h := subset_binary hS hp hbin hpal (Finset.singleton_subset_iff.mpr hx) i
  simpa using h

private lemma disjoint_digits {S : Finset ℕ} {p x y : ℕ}
    (hS : ∀ z ∈ S, Nat.Prime z ∧ z % 10 = 1) (hp : p.Prime)
    (hbin : ∀ i, (∏ z ∈ S, z) / 10 ^ i % 10 ≤ 1)
    (hpal : ∀ d ∈ ((∏ z ∈ S, z) * p).divisors, Pal d)
    (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) {i : ℕ} (hi : 0 < i) :
    x / 10 ^ i % 10 + y / 10 ^ i % 10 ≤ 1 := by
  have hsub : {x, y} ⊆ S := by simp [Finset.insert_subset_iff, hx, hy]
  have hp1 := pal_of_subset_prod hS hp hpal (Finset.singleton_subset_iff.mpr hx)
  have hp2 := pal_of_subset_prod hS hp hpal (Finset.singleton_subset_iff.mpr hy)
  have hp12 := pal_of_subset_prod hS hp hpal hsub
  simp only [Finset.prod_singleton] at hp1 hp2
  rw [Finset.prod_pair hne] at hp12
  have hb := subset_binary hS hp hbin hpal hsub i
  rw [Finset.prod_pair hne] at hb
  have he := ends_le_mul (hS x hx).1.ne_zero (hS y hy).1.ne_zero hp1 hp2 hp12
    (by rw [(hS x hx).2, (hS y hy).2]; decide) hi
  rw [(hS x hx).2, (hS y hy).2] at he
  omega

private lemma distinct_logs {S : Finset ℕ} {p x y : ℕ}
    (hS : ∀ z ∈ S, Nat.Prime z ∧ z % 10 = 1) (hp : p.Prime)
    (hbin : ∀ i, (∏ z ∈ S, z) / 10 ^ i % 10 ≤ 1)
    (hpal : ∀ d ∈ ((∏ z ∈ S, z) * p).divisors, Pal d)
    (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) :
    Nat.log 10 x ≠ Nat.log 10 y := by
  intro heq
  have px : Pal x := by
    simpa using pal_of_subset_prod hS hp hpal (Finset.singleton_subset_iff.mpr hx)
  have py : Pal y := by
    simpa using pal_of_subset_prod hS hp hpal (Finset.singleton_subset_iff.mpr hy)
  have wx := pal_at_log (hS x hx).1.ne_zero px
  have wy := pal_at_log (hS y hy).1.ne_zero py
  rw [(hS x hx).2] at wx
  rw [(hS y hy).2] at wy
  have hx10 : 10 ≤ x := by
    have := (hS x hx).1.two_le; have := (hS x hx).2; omega
  have hlog_pos : 0 < Nat.log 10 x := Nat.log_pos (by decide) hx10
  have dx : x / 10 ^ Nat.log 10 x % 10 = 1 := by
    rw [Nat.div_eq_of_lt_le wx.2.1 wx.2.2]
  have dy : y / 10 ^ Nat.log 10 x % 10 = 1 := by
    rw [heq, Nat.div_eq_of_lt_le wy.2.1 wy.2.2]
  have hd := disjoint_digits hS hp hbin hpal hx hy hne hlog_pos
  omega

private lemma subset_log_sum {S T : Finset ℕ} {p : ℕ}
    (hS : ∀ z ∈ S, Nat.Prime z ∧ z % 10 = 1) (hp : p.Prime)
    (hpal : ∀ d ∈ ((∏ z ∈ S, z) * p).divisors, Pal d) (hsub : T ⊆ S) :
    Nat.log 10 (∏ x ∈ T, x) = ∑ x ∈ T, Nat.log 10 x := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
    have haS : a ∈ S := hsub (mem_insert_self _ _)
    have hTsub : T ⊆ S := (subset_insert _ _).trans hsub
    rw [prod_insert ha, sum_insert ha, ← ih hTsub]
    have pa : Pal a := by
      simpa using pal_of_subset_prod hS hp hpal (Finset.singleton_subset_iff.mpr haS)
    have pT := pal_of_subset_prod hS hp hpal hTsub
    have paT := pal_of_subset_prod hS hp hpal hsub
    rw [prod_insert ha] at paT
    have h1 : a % 10 = 1 := (hS a haS).2
    have h2 : (∏ x ∈ T, x) % 10 = 1 := prod_mod10_one (fun x hx => (hS x (hTsub hx)).2)
    exact product_log_eq (hS a haS).1.ne_zero
      (prod_pos_of_primes (fun x hx => (hS x (hTsub hx)).1)).ne'
      pa pT paT (by rw [h1, h2]; decide)

-- ============================================================================
-- Section 2: No 4..8-digit binary palindromic primes & pure-Nat tail bound
-- ============================================================================

private lemma not_prime_of_mul {n a b : ℕ} (ha : 1 < a) (hb : 1 < b) (heq : a * b = n) :
    ¬ Nat.Prime n := by
  intro hp
  have hdvd : a ∣ n := ⟨b, heq.symm⟩
  rcases (Nat.dvd_prime hp).mp hdvd with h1 | h2
  · omega
  · have : a * 1 < a * b := Nat.mul_lt_mul_of_pos_left hb (by omega)
    omega

private lemma digits_expand_4 {x : ℕ} (hlo : 10 ^ 4 ≤ x) (hhi : x < 2 * 10 ^ 4)
    (hpal : Pal x) (h1 : x % 10 = 1) (hbin : ∀ i, x / 10 ^ i % 10 ≤ 1) :
    x = 10001 ∨ x = 10101 ∨ x = 11011 ∨ x = 11111 := by
  have hx0 : x ≠ 0 := by omega
  have hlog : Nat.log 10 x = 4 := Nat.log_eq_of_pow_le_of_lt_pow hlo (by omega)
  have hlen : (Nat.digits 10 x).length = 5 := by
    rw [Nat.length_digits 10 x (by decide) hx0, hlog]
  have get_d (i : ℕ) (hi : i < 5) : (Nat.digits 10 x)[i]'(by omega) = x / 10 ^ i % 10 := by
    rw [← Nat.getD_digits x i (by decide : 2 ≤ 10), List.getD_eq_getElem _ _ (by omega)]
  have hrev : (Nat.digits 10 x).reverse = Nat.digits 10 x := hpal
  have sym (i : ℕ) (hi : i < 5) : x / 10 ^ (4 - i) % 10 = x / 10 ^ i % 10 := by
    have h := List.getElem_reverse (l := Nat.digits 10 x) (i := i) (by rw [List.length_reverse]; omega)
    rw [← get_d i hi, ← get_d (4 - i) (by omega)]
    calc
      (Nat.digits 10 x)[4 - i]'(by omega)
          = (Nat.digits 10 x)[(Nat.digits 10 x).length - 1 - i]'(by omega) := by congr 1; omega
      _ = (Nat.digits 10 x).reverse[i]'(by rw [List.length_reverse]; omega) := h.symm
      _ = (Nat.digits 10 x)[i]'(by omega) := by congr 1
  have d3 : x / 1000 % 10 = x / 10 % 10 := by simpa using sym 1 (by decide)
  have b1 := hbin 1; have b2 := hbin 2
  norm_num at b1 b2
  have h10000 : x / 10000 = 1 := by omega
  have h_b1 : x / 10 % 10 = 0 ∨ x / 10 % 10 = 1 := by omega
  have h_b2 : x / 100 % 10 = 0 ∨ x / 100 % 10 = 1 := by omega
  rcases h_b1 with c1 | c1 <;> rcases h_b2 with c2 | c2 <;> omega

private lemma digits_expand_6 {x : ℕ} (hlo : 10 ^ 6 ≤ x) (hhi : x < 2 * 10 ^ 6)
    (hpal : Pal x) (h1 : x % 10 = 1) (hbin : ∀ i, x / 10 ^ i % 10 ≤ 1) :
    x = 1000001 ∨ x = 1001001 ∨ x = 1010101 ∨ x = 1011101 ∨
    x = 1100011 ∨ x = 1101011 ∨ x = 1110111 ∨ x = 1111111 := by
  have hx0 : x ≠ 0 := by omega
  have hlog : Nat.log 10 x = 6 := Nat.log_eq_of_pow_le_of_lt_pow hlo (by omega)
  have hlen : (Nat.digits 10 x).length = 7 := by
    rw [Nat.length_digits 10 x (by decide) hx0, hlog]
  have get_d (i : ℕ) (hi : i < 7) : (Nat.digits 10 x)[i]'(by omega) = x / 10 ^ i % 10 := by
    rw [← Nat.getD_digits x i (by decide : 2 ≤ 10), List.getD_eq_getElem _ _ (by omega)]
  have hrev : (Nat.digits 10 x).reverse = Nat.digits 10 x := hpal
  have sym (i : ℕ) (hi : i < 7) : x / 10 ^ (6 - i) % 10 = x / 10 ^ i % 10 := by
    have h := List.getElem_reverse (l := Nat.digits 10 x) (i := i) (by rw [List.length_reverse]; omega)
    rw [← get_d i hi, ← get_d (6 - i) (by omega)]
    calc
      (Nat.digits 10 x)[6 - i]'(by omega)
          = (Nat.digits 10 x)[(Nat.digits 10 x).length - 1 - i]'(by omega) := by congr 1; omega
      _ = (Nat.digits 10 x).reverse[i]'(by rw [List.length_reverse]; omega) := h.symm
      _ = (Nat.digits 10 x)[i]'(by omega) := by congr 1
  have d5 : x / 100000 % 10 = x / 10 % 10 := by simpa using sym 1 (by decide)
  have d4 : x / 10000 % 10 = x / 100 % 10 := by simpa using sym 2 (by decide)
  have b1 := hbin 1; have b2 := hbin 2; have b3 := hbin 3
  norm_num at b1 b2 b3
  have h_b1 : x / 10 % 10 = 0 ∨ x / 10 % 10 = 1 := by omega
  have h_b2 : x / 100 % 10 = 0 ∨ x / 100 % 10 = 1 := by omega
  have h_b3 : x / 1000 % 10 = 0 ∨ x / 1000 % 10 = 1 := by omega
  rcases h_b1 with c1 | c1 <;> rcases h_b2 with c2 | c2 <;> rcases h_b3 with c3 | c3 <;> omega

private lemma no_mid_bin_prime {x : ℕ} (hp : x.Prime) (hpal : Pal x) (h1 : x % 10 = 1)
    (hbin : ∀ i, x / 10 ^ i % 10 ≤ 1) (h11 : x ≠ 11) (h101 : x ≠ 101) :
    10 ^ 8 ≤ x := by
  by_contra! hlt
  have hx10 : 10 ≤ x := by have := hp.two_le; omega
  have hev := prime_log_even hp h11 hpal
  rw [Nat.even_iff] at hev
  have hk_pos : 0 < Nat.log 10 x := Nat.log_pos (by decide) hx10
  have hk_lt : Nat.log 10 x < 8 := Nat.log_lt_of_lt_pow hp.ne_zero hlt
  have hk_cases : Nat.log 10 x = 2 ∨ Nat.log 10 x = 4 ∨ Nat.log 10 x = 6 := by omega
  have w := pal_at_log hp.ne_zero hpal
  rw [h1] at w
  rcases hk_cases with h2 | h4 | h6
  · rw [h2] at w
    have b1 := hbin 1; norm_num at b1
    have : x = 101 ∨ x = 111 := by omega
    rcases this with rfl | rfl
    · exact h101 rfl
    · exact not_prime_of_mul (a := 3) (b := 37) (by decide) (by decide) rfl hp
  · rw [h4] at w
    rcases digits_expand_4 (by omega) (by omega) hpal h1 hbin with rfl | rfl | rfl | rfl
    · exact not_prime_of_mul (a := 73) (b := 137) (by decide) (by decide) rfl hp
    · exact not_prime_of_mul (a := 3) (b := 3367) (by decide) (by decide) rfl hp
    · exact not_prime_of_mul (a := 7) (b := 1573) (by decide) (by decide) rfl hp
    · exact not_prime_of_mul (a := 41) (b := 271) (by decide) (by decide) rfl hp
  · rw [h6] at w
    rcases digits_expand_6 (by omega) (by omega) hpal h1 hbin with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact not_prime_of_mul (a := 101) (b := 9901) (by decide) (by decide) rfl hp
    · exact not_prime_of_mul (a := 3) (b := 333667) (by decide) (by decide) rfl hp
    · exact not_prime_of_mul (a := 73) (b := 13837) (by decide) (by decide) rfl hp
    · exact not_prime_of_mul (a := 7) (b := 144443) (by decide) (by decide) rfl hp
    · exact not_prime_of_mul (a := 11) (b := 100001) (by decide) (by decide) rfl hp
    · exact not_prime_of_mul (a := 67) (b := 16433) (by decide) (by decide) rfl hp
    · exact not_prime_of_mul (a := 3) (b := 370037) (by decide) (by decide) rfl hp
    · exact not_prime_of_mul (a := 239) (b := 4649) (by decide) (by decide) rfl hp

private lemma telescope_step (n : ℕ) (hn : 1 ≤ n) :
    10 * (10 ^ n - 2) * (10 ^ n + 1) ≤ (10 ^ (n + 1) - 2) * 10 ^ n := by
  have h10 : 10 ≤ 10 ^ n := Nat.pow_le_pow_right (by decide : 0 < 10) hn
  rw [pow_succ]
  zify [show 2 ≤ 10 ^ n by omega, show 2 ≤ 10 ^ n * 10 by omega]
  nlinarith

private lemma telescope_Ico (a : ℕ) (ha : 1 ≤ a) :
    ∀ N, a ≤ N → ∀ A : Finset ℕ, A ⊆ Finset.Ico a N →
      (10 ^ a - 2) * 10 ^ N * (∏ n ∈ A, (10 ^ n + 1)) ≤
        10 ^ a * (10 ^ N - 2) * (∏ n ∈ A, 10 ^ n) := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base =>
    intro A hA
    have : A = ∅ := by
      rw [Finset.Ico_self] at hA; exact Finset.subset_empty.mp hA
    subst this; simp; ring_nf; exact le_rfl
  | succ N hN ih =>
    intro A hA
    have hN1 : 1 ≤ N := le_trans ha hN
    have h10N : 10 ≤ 10 ^ N := Nat.pow_le_pow_right (by decide : 0 < 10) hN1
    by_cases hmem : N ∈ A
    · let B := A.erase N
      have hBsub : B ⊆ Finset.Ico a N := by
        intro x hx
        have h1 := hA (Finset.mem_of_mem_erase hx)
        have h2 := Finset.ne_of_mem_erase hx
        simp only [Finset.mem_Ico] at h1 ⊢; omega
      have hih := ih B hBsub
      have hins : insert N B = A := Finset.insert_erase hmem
      have hnot : N ∉ B := Finset.notMem_erase N A
      rw [← hins, prod_insert hnot, prod_insert hnot]
      have hstep := telescope_step N hN1
      calc
        (10 ^ a - 2) * 10 ^ (N + 1) * ((10 ^ N + 1) * ∏ n ∈ B, (10 ^ n + 1))
            = 10 * (10 ^ N + 1) * ((10 ^ a - 2) * 10 ^ N * ∏ n ∈ B, (10 ^ n + 1)) := by
              rw [pow_succ]; ring
        _ ≤ 10 * (10 ^ N + 1) * (10 ^ a * (10 ^ N - 2) * ∏ n ∈ B, 10 ^ n) :=
              Nat.mul_le_mul_left _ hih
        _ = 10 ^ a * (10 * (10 ^ N - 2) * (10 ^ N + 1)) * ∏ n ∈ B, 10 ^ n := by ring
        _ ≤ 10 ^ a * ((10 ^ (N + 1) - 2) * 10 ^ N) * ∏ n ∈ B, 10 ^ n :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hstep)
        _ = 10 ^ a * (10 ^ (N + 1) - 2) * (10 ^ N * ∏ n ∈ B, 10 ^ n) := by ring
    · have hAsub : A ⊆ Finset.Ico a N := by
        intro x hx
        have h1 := hA hx
        have h2 : x ≠ N := fun h => hmem (h ▸ hx)
        simp only [Finset.mem_Ico] at h1 ⊢; omega
      have hih := ih A hAsub
      have hstep : 10 * (10 ^ N - 2) ≤ 10 ^ (N + 1) - 2 := by
        rw [pow_succ]; omega
      calc
        (10 ^ a - 2) * 10 ^ (N + 1) * ∏ n ∈ A, (10 ^ n + 1)
            = 10 * ((10 ^ a - 2) * 10 ^ N * ∏ n ∈ A, (10 ^ n + 1)) := by rw [pow_succ]; ring
        _ ≤ 10 * (10 ^ a * (10 ^ N - 2) * ∏ n ∈ A, 10 ^ n) := Nat.mul_le_mul_left _ hih
        _ = 10 ^ a * (10 * (10 ^ N - 2)) * ∏ n ∈ A, 10 ^ n := by ring
        _ ≤ 10 ^ a * (10 ^ (N + 1) - 2) * ∏ n ∈ A, 10 ^ n :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hstep)

private lemma prod_inc_bound_distinct_logs {T : Finset ℕ} {a : ℕ} (ha : 1 ≤ a)
    (hge : ∀ x ∈ T, 10 ^ a ≤ x)
    (hinj : Set.InjOn (fun x => Nat.log 10 x) (T : Set ℕ)) :
    (10 ^ a - 2) * (∏ x ∈ T, (x + 1)) ≤ 10 ^ a * (∏ x ∈ T, x) := by
  let A := T.image (fun x => Nat.log 10 x)
  let N := max a (A.sup id + 1)
  have hsub : A ⊆ Finset.Ico a N := by
    intro k hk
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
    have hlog : a ≤ Nat.log 10 x := Nat.le_log_of_pow_le (by decide) (hge x hx)
    have hsup : Nat.log 10 x ≤ A.sup id := Finset.le_sup (f := id) hk
    simp only [Finset.mem_Ico]; omega
  have htel := telescope_Ico a ha N (le_max_left _ _) A hsub
  have htel' : (10 ^ a - 2) * (∏ n ∈ A, (10 ^ n + 1)) ≤ 10 ^ a * (∏ n ∈ A, 10 ^ n) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 10 ^ N by positivity)
    have hle : 10 ^ N - 2 ≤ 10 ^ N := Nat.sub_le _ _
    calc
      (10 ^ a - 2) * (∏ n ∈ A, (10 ^ n + 1)) * 10 ^ N
          = (10 ^ a - 2) * 10 ^ N * (∏ n ∈ A, (10 ^ n + 1)) := by ring
      _ ≤ 10 ^ a * (10 ^ N - 2) * (∏ n ∈ A, 10 ^ n) := htel
      _ ≤ 10 ^ a * 10 ^ N * (∏ n ∈ A, 10 ^ n) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hle)
      _ = 10 ^ a * (∏ n ∈ A, 10 ^ n) * 10 ^ N := by ring
  have h1 : ∏ n ∈ A, (10 ^ n + 1) = ∏ x ∈ T, (10 ^ Nat.log 10 x + 1) :=
    Finset.prod_image (fun x hx y hy h => hinj hx hy h)
  have h2 : ∏ n ∈ A, 10 ^ n = ∏ x ∈ T, 10 ^ Nat.log 10 x :=
    Finset.prod_image (fun x hx y hy h => hinj hx hy h)
  rw [h1, h2] at htel'
  have hpoint : ∀ x ∈ T, 10 ^ Nat.log 10 x * (x + 1) ≤ (10 ^ Nat.log 10 x + 1) * x := by
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le (by positivity) (hge x hx)
    have hle : 10 ^ Nat.log 10 x ≤ x := Nat.pow_log_le_self 10 hxpos.ne'
    nlinarith
  have hprod : (∏ x ∈ T, 10 ^ Nat.log 10 x) * (∏ x ∈ T, (x + 1)) ≤
      (∏ x ∈ T, (10 ^ Nat.log 10 x + 1)) * (∏ x ∈ T, x) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _) hpoint
  have hposA : 0 < ∏ x ∈ T, 10 ^ Nat.log 10 x := Finset.prod_pos (fun _ _ => by positivity)
  apply Nat.le_of_mul_le_mul_right _ hposA
  calc
    (10 ^ a - 2) * (∏ x ∈ T, (x + 1)) * (∏ x ∈ T, 10 ^ Nat.log 10 x)
        = (10 ^ a - 2) * ((∏ x ∈ T, 10 ^ Nat.log 10 x) * (∏ x ∈ T, (x + 1))) := by ring
    _ ≤ (10 ^ a - 2) * ((∏ x ∈ T, (10 ^ Nat.log 10 x + 1)) * (∏ x ∈ T, x)) :=
          Nat.mul_le_mul_left _ hprod
    _ = ((10 ^ a - 2) * (∏ x ∈ T, (10 ^ Nat.log 10 x + 1))) * (∏ x ∈ T, x) := by ring
    _ ≤ (10 ^ a * (∏ x ∈ T, 10 ^ Nat.log 10 x)) * (∏ x ∈ T, x) :=
          Nat.mul_le_mul_right _ htel'
    _ = 10 ^ a * (∏ x ∈ T, x) * (∏ x ∈ T, 10 ^ Nat.log 10 x) := by ring

-- Sharp product-increment bound separating {11, 101} from primes >= 10^8.
private lemma prod_inc_sharp {S : Finset ℕ} {p : ℕ}
    (hS : ∀ x ∈ S, Nat.Prime x ∧ x % 10 = 1) (hp : p.Prime)
    (hbin : ∀ i, (∏ x ∈ S, x) / 10 ^ i % 10 ≤ 1)
    (hpal : ∀ d ∈ ((∏ x ∈ S, x) * p).divisors, Pal d) :
    let fnum := (if 11 ∈ S then 12 else 1) * (if 101 ∈ S then 102 else 1)
    let fden := (if 11 ∈ S then 11 else 1) * (if 101 ∈ S then 101 else 1)
    fnum * (∏ x ∈ S, x) ≤ fden * (∏ x ∈ S, (x + 1)) ∧
    fden * (10 ^ 8 - 2) * (∏ x ∈ S, (x + 1)) ≤ fnum * 10 ^ 8 * (∏ x ∈ S, x) := by
  let T := (S.erase 11).erase 101
  have hTsub : T ⊆ S := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hTge : ∀ x ∈ T, 10 ^ 8 ≤ x := by
    intro x hx
    have hxS := hTsub hx
    have h101 : x ≠ 101 := Finset.ne_of_mem_erase hx
    have h11 : x ≠ 11 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
    exact no_mid_bin_prime (hS x hxS).1
      (by simpa using pal_of_subset_prod hS hp hpal (Finset.singleton_subset_iff.mpr hxS))
      (hS x hxS).2 (mem_binary hS hp hbin hpal hxS) h11 h101
  have hTbd : (10 ^ 8 - 2) * (∏ x ∈ T, (x + 1)) ≤ 10 ^ 8 * (∏ x ∈ T, x) := by
    apply prod_inc_bound_distinct_logs (by decide) hTge
    intro x hx y hy heq
    by_contra hne
    exact distinct_logs hS hp hbin hpal (hTsub hx) (hTsub hy) hne heq
  have hTlo : ∏ x ∈ T, x ≤ ∏ x ∈ T, (x + 1) :=
    Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.le_succ _)
  have hsplit : ∀ f : ℕ → ℕ,
      (∏ x ∈ S, f x) = (if 11 ∈ S then f 11 else 1) * (if 101 ∈ S then f 101 else 1) * (∏ x ∈ T, f x) := by
    intro f
    by_cases h11 : 11 ∈ S <;> by_cases h101 : 101 ∈ S
    · have h101' : 101 ∈ S.erase 11 := Finset.mem_erase.mpr ⟨by decide, h101⟩
      have e1 := (Finset.mul_prod_erase S f h11).symm
      have e2 := (Finset.mul_prod_erase (S.erase 11) f h101').symm
      simp only [h11, h101, ↓reduceIte, T]; rw [e1, e2]; ring
    · have e1 := (Finset.mul_prod_erase S f h11).symm
      have e2 : (S.erase 11).erase 101 = S.erase 11 :=
        Finset.erase_eq_of_notMem (fun h => h101 (Finset.mem_of_mem_erase h))
      simp only [h11, h101, ↓reduceIte, T, e2]; rw [e1]; ring
    · have e1 : S.erase 11 = S := Finset.erase_eq_of_notMem h11
      have e2 := (Finset.mul_prod_erase S f h101).symm
      simp only [h11, h101, ↓reduceIte, T, e1]; rw [e2]; ring
    · have e1 : S.erase 11 = S := Finset.erase_eq_of_notMem h11
      have e2 : S.erase 101 = S := Finset.erase_eq_of_notMem h101
      simp only [h11, h101, ↓reduceIte, T, e1, e2]; ring
  dsimp only
  have hu := hsplit id
  have hup := hsplit (fun x => x + 1)
  simp only [id] at hu
  rw [hu, hup]
  constructor
  · have : ((if 11 ∈ S then 12 else 1) * (if 101 ∈ S then 102 else 1)) *
        ((if 11 ∈ S then 11 else 1) * (if 101 ∈ S then 101 else 1)) =
        ((if 11 ∈ S then 11 else 1) * (if 101 ∈ S then 101 else 1)) *
        ((if 11 ∈ S then 11 + 1 else 1) * (if 101 ∈ S then 101 + 1 else 1)) := by
      split_ifs <;> ring
    calc
      ((if 11 ∈ S then 12 else 1) * (if 101 ∈ S then 102 else 1)) *
          ((if 11 ∈ S then 11 else 1) * (if 101 ∈ S then 101 else 1) * ∏ x ∈ T, x)
          = (((if 11 ∈ S then 12 else 1) * (if 101 ∈ S then 102 else 1)) *
              ((if 11 ∈ S then 11 else 1) * (if 101 ∈ S then 101 else 1))) * ∏ x ∈ T, x := by ring
      _ = (((if 11 ∈ S then 11 else 1) * (if 101 ∈ S then 101 else 1)) *
              ((if 11 ∈ S then 11 + 1 else 1) * (if 101 ∈ S then 101 + 1 else 1))) * ∏ x ∈ T, x := by rw [this]
      _ ≤ (((if 11 ∈ S then 11 else 1) * (if 101 ∈ S then 101 else 1)) *
              ((if 11 ∈ S then 11 + 1 else 1) * (if 101 ∈ S then 101 + 1 else 1))) * ∏ x ∈ T, (x + 1) :=
            Nat.mul_le_mul_left _ hTlo
      _ = _ := by ring
  · have : ((if 11 ∈ S then 11 else 1) * (if 101 ∈ S then 101 else 1)) *
        ((if 11 ∈ S then 11 + 1 else 1) * (if 101 ∈ S then 101 + 1 else 1)) =
        ((if 11 ∈ S then 12 else 1) * (if 101 ∈ S then 102 else 1)) *
        ((if 11 ∈ S then 11 else 1) * (if 101 ∈ S then 101 else 1)) := by
      split_ifs <;> ring
    calc
      ((if 11 ∈ S then 11 else 1) * (if 101 ∈ S then 101 else 1)) * (10 ^ 8 - 2) *
          ((if 11 ∈ S then 11 + 1 else 1) * (if 101 ∈ S then 101 + 1 else 1) * ∏ x ∈ T, (x + 1))
          = (((if 11 ∈ S then 11 else 1) * (if 101 ∈ S then 101 else 1)) *
              ((if 11 ∈ S then 11 + 1 else 1) * (if 101 ∈ S then 101 + 1 else 1))) *
              ((10 ^ 8 - 2) * ∏ x ∈ T, (x + 1)) := by ring
      _ ≤ (((if 11 ∈ S then 11 else 1) * (if 101 ∈ S then 101 else 1)) *
              ((if 11 ∈ S then 11 + 1 else 1) * (if 101 ∈ S then 101 + 1 else 1))) *
              (10 ^ 8 * ∏ x ∈ T, x) := Nat.mul_le_mul_left _ hTbd
      _ = (((if 11 ∈ S then 12 else 1) * (if 101 ∈ S then 102 else 1)) *
              ((if 11 ∈ S then 11 else 1) * (if 101 ∈ S then 101 else 1))) *
              (10 ^ 8 * ∏ x ∈ T, x) := by rw [this]
      _ = _ := by ring

-- ============================================================================
-- Section 3: Reversal helpers & universal sparse-prime obstructions
-- ============================================================================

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

private lemma rev_small (h x : ℕ) : rev h x < 10 ^ h := by
  induction h generalizing x with
  | zero => simp [z]
  | succ h ih =>
    have hx := Nat.mod_lt x (by decide : 0 < 10)
    have hy := Nat.mul_le_mul_right (10 ^ h) (show x % 10 ≤ 9 by omega)
    rw [s, pow_succ]
    have := ih (x / 10)
    omega

private lemma rev_step (h x : ℕ) : rev (h + 1) x = 10 * rev h x + x / 10 ^ h % 10 := by
  induction h generalizing x with
  | zero => simp [s, z]
  | succ h ih =>
    rw [s, ih (x / 10), s h x, Nat.div_div_eq_div_mul, ← pow_succ', pow_succ]
    ring

private lemma rev_one {k x : ℕ} (hk : 1 ≤ k) (h : x % 10 ^ k = 1) : rev k x = 10 ^ (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [← rev_mod rev z s (m + 1) x, h, s]
  have hdiv : (1 : ℕ) / 10 = 0 := by decide
  rw [hdiv, rev_zero rev z s]
  simp

private lemma rev_pad {k x : ℕ} (h : x < 10 ^ k) (d : ℕ) :
    rev (k + d) x = 10 ^ d * rev k x := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, rev_step rev z s, ih]
    have hlt : x < 10 ^ (k + d) := h.trans_le (Nat.pow_le_pow_right (by decide : 0 < 10) (by omega))
    rw [Nat.div_eq_of_lt hlt, Nat.zero_mod, add_zero, pow_succ]
    ring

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

private lemma rev_mod10 {k x : ℕ} : rev (k + 1) x % 10 = x / 10 ^ k % 10 := by
  rw [rev_step rev z s, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))

private lemma rev_bounds {k x : ℕ} :
    (x % 10) * 10 ^ k ≤ rev (k + 1) x ∧ rev (k + 1) x < (x % 10 + 1) * 10 ^ k := by
  rw [s]
  have hs := rev_small rev z s k (x / 10)
  have hring : (x % 10 + 1) * 10 ^ k = x % 10 * 10 ^ k + 10 ^ k := by ring
  omega

end Reverse

private lemma inc_window {x k b w : ℕ} (fit : k ≤ b)
    (h : x * 10 ^ k < (w + 1) * 10 ^ b) : (x + 1) * 10 ^ k ≤ (w + 1) * 10 ^ b := by
  obtain ⟨v, hv⟩ := Nat.pow_dvd_pow 10 fit
  rw [hv, Nat.mul_comm (10 ^ k) v, ← Nat.mul_assoc] at h ⊢
  exact Nat.mul_le_mul_right _ (Nat.lt_of_mul_lt_mul_right h)

private lemma no_five_rev {L M : ℕ} (hlo : 10 ^ L ≤ M)
    (rev : ℕ → ℕ → ℕ) (z : ∀ n, rev 0 n = 0)
    (s : ∀ h n, rev (h + 1) n = n % 10 * 10 ^ h + rev h (n / 10))
    (heq : rev (L + 1) M = 5 * M) : False := by
  have hlt : 5 * M < 10 ^ (L + 1) := heq ▸ rev_small rev z s (L + 1) M
  have hM2 : M < 2 * 10 ^ L := by rw [pow_succ] at hlt; omega
  have htop : M / 10 ^ L = 1 := Nat.div_eq_of_lt_le (by simpa using hlo) (by simpa using hM2)
  have hm := congrArg (· % 10) heq
  rw [rev_mod10 rev z s, htop] at hm
  omega

private lemma no_two_rev {L M : ℕ} (hlo : 10 ^ L ≤ M) (hhi : M < 10 ^ (L + 1))
    (h0 : 0 < M % 10)
    (rev : ℕ → ℕ → ℕ) (z : ∀ n, rev 0 n = 0)
    (s : ∀ h n, rev (h + 1) n = n % 10 * 10 ^ h + rev h (n / 10))
    (heq : M = 2 * rev (L + 1) M) : False := by
  have hpos : 0 < 10 ^ L := by positivity
  have hd0_lt : M % 10 < 10 := Nat.mod_lt M (by decide)
  have hdt_lo : 1 ≤ M / 10 ^ L := (Nat.le_div_iff_mul_le hpos).mpr (by simpa using hlo)
  have hdt_lt : M / 10 ^ L < 10 :=
    (Nat.div_lt_iff_lt_mul hpos).mpr (by rw [pow_succ, Nat.mul_comm] at hhi; exact hhi)
  have hMlo : (M / 10 ^ L) * 10 ^ L ≤ M := Nat.div_mul_le_self M (10 ^ L)
  have hMhi : M < (M / 10 ^ L + 1) * 10 ^ L := by
    have h1 := Nat.mod_add_div M (10 ^ L)
    have h2 := Nat.mod_lt M hpos
    linarith [show (M / 10 ^ L + 1) * 10 ^ L = 10 ^ L * (M / 10 ^ L) + 10 ^ L by ring]
  obtain ⟨rlo, rhi⟩ := rev_bounds rev z s (k := L) (x := M)
  have hge : 2 * (M % 10) ≤ M / 10 ^ L := by
    have h1 : (2 * (M % 10)) * 10 ^ L < (M / 10 ^ L + 1) * 10 ^ L := by
      have : (2 * (M % 10)) * 10 ^ L = 2 * (M % 10 * 10 ^ L) := by ring
      linarith only [heq, rlo, hMhi, this]
    have := Nat.lt_of_mul_lt_mul_right h1
    omega
  have hlt : M / 10 ^ L < 2 * (M % 10) + 2 := by
    have h1 : (M / 10 ^ L) * 10 ^ L < (2 * (M % 10) + 2) * 10 ^ L := by
      have : (2 * (M % 10) + 2) * 10 ^ L = 2 * ((M % 10 + 1) * 10 ^ L) := by ring
      linarith only [heq, rhi, hMlo, this]
    exact Nat.lt_of_mul_lt_mul_right h1
  have hmod := congrArg (· % 10) heq
  rw [Nat.mul_mod, rev_mod10 rev z s, Nat.mod_eq_of_lt hdt_lt] at hmod
  have hmod' : M % 10 = (2 * (M / 10 ^ L)) % 10 := by
    have h2m : (2 : ℕ) % 10 = 2 := rfl
    rwa [h2m] at hmod
  generalize M % 10 = a at h0 hd0_lt hge hlt hmod'
  generalize M / 10 ^ L = b at hdt_lo hdt_lt hge hlt hmod'
  interval_cases b <;> omega

private lemma no_sparse_single {x M_x : ℕ} (hx : x.Prime) (px : Pal x) (hx1 : x % 10 = 1)
    (hMx : M_x ≠ 0) (hMx10 : M_x % 10 ≠ 0) (hpal : Pal (M_x * ((x + 1) / 2))) :
    x % 10 ^ (Nat.log 10 M_x + 3) ≠ 1 := by
  intro hmod
  let rev := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun h f n => n % 10 * 10 ^ h + f (n / 10))
  have rz : ∀ n, rev 0 n = 0 := fun _ => rfl
  have rs : ∀ h n, rev (h + 1) n = n % 10 * 10 ^ h + rev h (n / 10) := fun _ _ => rfl
  let L := Nat.log 10 M_x
  let a := L + 3
  let M := M_x * ((x + 1) / 2)
  have hMlo : 10 ^ L ≤ M_x := Nat.pow_log_le_self 10 hMx
  have hMhi : M_x < 10 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide) M_x
  have hkx : a ≤ Nat.log 10 x := Nat.le_log_of_pow_le (by decide) (by
    by_contra! hlt
    exact hx.ne_one ((Nat.mod_eq_of_lt hlt).symm.trans hmod))
  let kx := Nat.log 10 x
  have hkx_pos : 1 ≤ kx := by omega
  have hpow_kx : 10 ^ kx = 10 * 10 ^ (kx - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hkx_pos]
  have hhalf : (x + 1) / 2 = 1 + 5 * 10 ^ (L + 2) * (x / 10 ^ a) := by
    have hdiv : 1 + 10 ^ a * (x / 10 ^ a) = x := by
      have := Nat.mod_add_div x (10 ^ a)
      rwa [show x % 10 ^ a = 1 from hmod] at this
    have hpa : 10 ^ a = 10 * 10 ^ (L + 2) := by unfold a; rw [pow_succ']
    have h2 : 2 * ((x + 1) / 2) = x + 1 := by omega
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    calc
      2 * ((x + 1) / 2) = x + 1 := h2
      _ = 1 + 10 ^ a * (x / 10 ^ a) + 1 := by linarith only [hdiv]
      _ = 1 + 10 * 10 ^ (L + 2) * (x / 10 ^ a) + 1 := by rw [hpa]
      _ = 2 * (1 + 5 * 10 ^ (L + 2) * (x / 10 ^ a)) := by ring
  have hMmod : M % 10 ^ (L + 2) = M_x := by
    have hlt : M_x < 10 ^ (L + 2) := hMhi.trans_le (Nat.pow_le_pow_right (by decide : 0 < 10) (by omega))
    have hM_eq : M = M_x + 10 ^ (L + 2) * (5 * M_x * (x / 10 ^ a)) := by
      unfold M; rw [hhalf]; ring
    rw [hM_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  have hxwin := high_window rev rz rs hx.ne_zero px rfl (L + 2)
  have hrevx : rev (L + 3) x = 10 ^ (L + 2) := rev_one rev rz rs (by omega) hmod
  rw [hrevx] at hxwin
  have hxinc := inc_window (show L + 2 ≤ kx by omega) hxwin.2
  have h2M : 2 * M = M_x * (x + 1) := by
    unfold M
    have : 2 * ((x + 1) / 2) = x + 1 := by omega
    linarith [congrArg (M_x * ·) this]
  have hM_ge : 5 * M_x * 10 ^ (kx - 1) ≤ M := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 2 * 10 ^ (L + 2) by positivity)
    have h1 := Nat.mul_le_mul_left M_x (hxwin.1.trans (Nat.mul_le_mul_right _ (Nat.le_add_right x 1)))
    change M_x * (10 ^ (L + 2) * 10 ^ kx) ≤ M_x * ((x + 1) * 10 ^ (L + 2)) at h1
    rw [hpow_kx] at h1
    calc
      5 * M_x * 10 ^ (kx - 1) * (2 * 10 ^ (L + 2))
          = M_x * (10 ^ (L + 2) * (10 * 10 ^ (kx - 1))) := by ring
      _ ≤ M_x * ((x + 1) * 10 ^ (L + 2)) := h1
      _ = (2 * M) * 10 ^ (L + 2) := by rw [← Nat.mul_assoc, ← h2M]
      _ = M * (2 * 10 ^ (L + 2)) := by ring
  have hM_lt : M < (5 * M_x + 1) * 10 ^ (kx - 1) := by
    apply Nat.lt_of_mul_lt_mul_right (a := 2 * 10 ^ (L + 2))
    have h1 := Nat.mul_le_mul_left M_x hxinc
    rw [hpow_kx] at h1
    have h5lt : 5 * M_x < 10 ^ (L + 2) := by rw [pow_succ]; omega
    have hpos : 0 < 10 ^ (kx - 1) := by positivity
    nlinarith only [h1, h2M, h5lt, hpos]
  have hMne : M ≠ 0 := by
    have : 0 < 5 * M_x * 10 ^ (kx - 1) := by positivity
    omega
  by_cases h5 : 5 * M_x < 10 ^ (L + 1)
  · have hlogM : Nat.log 10 M = L + (kx - 1) := Nat.log_eq_of_pow_le_of_lt_pow
      (by rw [pow_add]; exact (Nat.mul_le_mul_right _ (by omega : 10 ^ L ≤ 5 * M_x)).trans hM_ge)
      (by rw [show L + (kx - 1) + 1 = (L + 1) + (kx - 1) by omega, pow_add]
          exact hM_lt.trans_le (Nat.mul_le_mul_right _ (by omega)))
    have hMw := high_window rev rz rs hMne hpal hlogM L
    rw [pow_add] at hMw
    have hlo' : rev (L + 1) M * 10 ^ (kx - 1) ≤ M := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < 10 ^ L by positivity)
      linarith only [hMw.1]
    have hhi' : M < (rev (L + 1) M + 1) * 10 ^ (kx - 1) := by
      apply Nat.lt_of_mul_lt_mul_right (a := 10 ^ L)
      linarith only [hMw.2]
    have heq : rev (L + 1) M = 5 * M_x := by
      have h1 : rev (L + 1) M < 5 * M_x + 1 := Nat.lt_of_mul_lt_mul_right (hlo'.trans_lt hM_lt)
      have h2 : 5 * M_x < rev (L + 1) M + 1 := Nat.lt_of_mul_lt_mul_right (hM_ge.trans_lt hhi')
      omega
    have hrm : rev (L + 1) M = rev (L + 1) M_x := by
      rw [← rev_mod rev rz rs (L + 1) M, ← rev_mod rev rz rs (L + 1) M_x]
      have hd : 10 ^ (L + 1) ∣ 10 ^ (L + 2) := Nat.pow_dvd_pow 10 (by omega)
      rw [← Nat.mod_mod_of_dvd M hd, hMmod]
    rw [hrm] at heq
    exact no_five_rev hMlo rev rz rs heq
  · have h5ge : 10 ^ (L + 1) ≤ 5 * M_x := Nat.le_of_not_lt h5
    have h5hi : 5 * M_x < 10 ^ (L + 2) := by rw [pow_succ]; omega
    have hlogM : Nat.log 10 M = (L + 1) + (kx - 1) := Nat.log_eq_of_pow_le_of_lt_pow
      (by rw [pow_add]; exact (Nat.mul_le_mul_right _ h5ge).trans hM_ge)
      (by rw [show L + 1 + (kx - 1) + 1 = (L + 2) + (kx - 1) by omega, pow_add]
          exact hM_lt.trans_le (Nat.mul_le_mul_right _ (by omega)))
    have hMw := high_window rev rz rs hMne hpal hlogM (L + 1)
    rw [pow_add] at hMw
    have hlo' : rev (L + 2) M * 10 ^ (kx - 1) ≤ M := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < 10 ^ (L + 1) by positivity)
      linarith only [hMw.1]
    have hhi' : M < (rev (L + 2) M + 1) * 10 ^ (kx - 1) := by
      apply Nat.lt_of_mul_lt_mul_right (a := 10 ^ (L + 1))
      linarith only [hMw.2]
    have heq : rev (L + 2) M = 5 * M_x := by
      have h1 : rev (L + 2) M < 5 * M_x + 1 := Nat.lt_of_mul_lt_mul_right (hlo'.trans_lt hM_lt)
      have h2 : 5 * M_x < rev (L + 2) M + 1 := Nat.lt_of_mul_lt_mul_right (hM_ge.trans_lt hhi')
      omega
    have hrm : rev (L + 2) M = 10 * rev (L + 1) M_x := by
      rw [← rev_mod rev rz rs (L + 2) M, hMmod]
      simpa [pow_one] using rev_pad rev rz rs hMhi 1
    rw [hrm] at heq
    exact no_two_rev hMlo hMhi (Nat.pos_of_ne_zero hMx10) rev rz rs (by omega)

private lemma no_sparse_u_odd {S : Finset ℕ} {p M0 : ℕ}
    (hS : ∀ x ∈ S, Nat.Prime x ∧ x % 10 = 1) (hp : p.Prime)
    (hcard : 1 ≤ S.card)
    (hbin : ∀ i, (∏ x ∈ S, x) / 10 ^ i % 10 ≤ 1)
    (hpal : ∀ d ∈ ((∏ x ∈ S, x) * p).divisors, Pal d)
    (hM0 : M0 ≠ 0) (hM0_odd : M0 % 2 = 1)
    (hMpal : Pal ((∏ x ∈ S, (x + 1) / 2) * M0)) :
    (∏ x ∈ S, x) % 10 ^ (Nat.log 10 (5 ^ S.card * M0) + 3) ≠ 1 := by
  intro hmod
  let rev := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun h f n => n % 10 * 10 ^ h + f (n / 10))
  have rz : ∀ n, rev 0 n = 0 := fun _ => rfl
  have rs : ∀ h n, rev (h + 1) n = n % 10 * 10 ^ h + rev h (n / 10) := fun _ _ => rfl
  let u := ∏ x ∈ S, x
  let m := ∏ x ∈ S, (x + 1) / 2
  let s := S.card
  let W := 5 ^ s * M0
  let Lw := Nat.log 10 W
  let a := Lw + 3
  let M := m * M0
  have hWne : W ≠ 0 := by unfold W; positivity
  have hWlo : 10 ^ Lw ≤ W := Nat.pow_log_le_self 10 hWne
  have hWhi : W < 10 ^ (Lw + 1) := Nat.lt_pow_succ_log_self (by decide) W
  have hM0_le_W : M0 ≤ W := by
    unfold W; exact Nat.le_mul_of_pos_left M0 (by positivity)
  have hM0_lt_a1 : M0 < 10 ^ (Lw + 2) :=
    (hM0_le_W.trans_lt hWhi).trans_le (Nat.pow_le_pow_right (by decide : 0 < 10) (by omega))
  have hx_mod : ∀ x ∈ S, x % 10 ^ a = 1 := by
    intro x hx
    have hxu : ∀ i, 0 < i → i < a → x / 10 ^ i % 10 = 0 := by
      intro i hi hia
      have hu_i : u / 10 ^ i % 10 = 0 := by
        have h2 : u % 10 ^ (i + 1) = 1 := by
          rw [← Nat.mod_mod_of_dvd u (Nat.pow_dvd_pow 10 hia), hmod,
            Nat.mod_eq_of_lt (lt_of_lt_of_le (by decide : 1 < 10 ^ 2)
              (Nat.pow_le_pow_right (by decide : 0 < 10) (by omega)))]
        have h3 : (u % 10 ^ (i + 1)) / 10 ^ i = u / 10 ^ i % 10 := by
          rw [pow_succ', Nat.mod_mul_left_div_self]
        rw [← h3, h2, Nat.div_eq_of_lt (lt_of_lt_of_le (by decide : 1 < 10 ^ 1)
          (Nat.pow_le_pow_right (by decide : 0 < 10) hi))]
      have eq : x * (∏ y ∈ S.erase x, y) = u := Finset.mul_prod_erase S id hx
      have h1 : x % 10 = 1 := (hS x hx).2
      have h2 : (∏ y ∈ S.erase x, y) % 10 = 1 :=
        prod_mod10_one (fun y hy => (hS y (Finset.mem_of_mem_erase hy)).2)
      have he := ends_le_mul (hS x hx).1.ne_zero
        (prod_pos_of_primes (fun y hy => (hS y (Finset.mem_of_mem_erase hy)).1)).ne'
        (by simpa using pal_of_subset_prod hS hp hpal (Finset.singleton_subset_iff.mpr hx))
        (pal_of_subset_prod hS hp hpal (Finset.erase_subset x S))
        (eq ▸ pal_of_subset_prod hS hp hpal Subset.rfl)
        (by rw [h1, h2]; decide) hi
      rw [eq, h1, h2, hu_i] at he
      omega
    suffices ∀ k, 1 ≤ k → k ≤ a → x % 10 ^ k = 1 from this a (by omega) le_rfl
    intro k hk hka
    induction k, hk using Nat.le_induction with
    | base => simpa using (hS x hx).2
    | succ k hk ih =>
      have hsplit : x % 10 ^ (k + 1) = x % 10 ^ k + 10 ^ k * (x / 10 ^ k % 10) := by
        rw [pow_succ', ← lift_digit]
      rw [hsplit, ih (by omega), hxu k hk (by omega), mul_zero, add_zero]
  have hm_mod : m % 10 ^ (Lw + 2) = 1 := by
    suffices ∀ T : Finset ℕ, T ⊆ S → (∏ x ∈ T, (x + 1) / 2) % 10 ^ (Lw + 2) = 1 from
      this S Subset.rfl
    intro T hT
    have h1lt : 1 < 10 ^ (Lw + 2) :=
      lt_of_lt_of_le (by decide : 1 < 10 ^ 2) (Nat.pow_le_pow_right (by decide : 0 < 10) (by omega))
    induction T using Finset.induction_on with
    | empty => simp [Nat.mod_eq_of_lt h1lt]
    | @insert x T hx ih =>
      have hxS := hT (mem_insert_self _ _)
      have hxm := hx_mod x hxS
      have hdiv : 1 + 10 ^ a * (x / 10 ^ a) = x := by
        have := Nat.mod_add_div x (10 ^ a)
        rwa [hxm] at this
      have hpa : 10 ^ a = 10 * 10 ^ (Lw + 2) := by unfold a; rw [pow_succ']
      have hhalf : (x + 1) / 2 = 1 + 10 ^ (Lw + 2) * (5 * (x / 10 ^ a)) := by
        have h2 : 2 * ((x + 1) / 2) = x + 1 := by have := (hS x hxS).2; omega
        apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
        calc
          2 * ((x + 1) / 2) = x + 1 := h2
          _ = 1 + 10 ^ a * (x / 10 ^ a) + 1 := by linarith only [hdiv]
          _ = 1 + 10 * 10 ^ (Lw + 2) * (x / 10 ^ a) + 1 := by rw [hpa]
          _ = 2 * (1 + 10 ^ (Lw + 2) * (5 * (x / 10 ^ a))) := by ring
      have h1 : ((x + 1) / 2) % 10 ^ (Lw + 2) = 1 := by
        rw [hhalf, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1lt]
      rw [prod_insert hx, Nat.mul_mod, h1, ih ((subset_insert _ _).trans hT), one_mul,
        Nat.mod_eq_of_lt h1lt]
  have hMmod : M % 10 ^ (Lw + 2) = M0 := by
    unfold M; rw [Nat.mul_mod, hm_mod, one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hM0_lt_a1]
  have hx_ge : ∀ x ∈ S, 10 ^ a ≤ x := by
    intro x hx
    by_contra! hlt
    exact (hS x hx).1.ne_one ((Nat.mod_eq_of_lt hlt).symm.trans (hx_mod x hx))
  have hprod_le : (10 ^ a - 2) * (∏ x ∈ S, (x + 1)) ≤ 10 ^ a * u := by
    apply prod_inc_bound_distinct_logs (by omega) hx_ge
    intro x hx y hy heq
    by_contra hne
    exact distinct_logs hS hp hbin hpal hx hy hne heq
  have hu_ne : u ≠ 0 := (prod_pos_of_primes (fun x hx => (hS x hx).1)).ne'
  have hpu : Pal u := pal_of_subset_prod hS hp hpal Subset.rfl
  let K := Nat.log 10 u
  have hK_ge : s * a ≤ K := by
    rw [show K = ∑ x ∈ S, Nat.log 10 x from subset_log_sum hS hp hpal Subset.rfl]
    calc
      s * a = ∑ _x ∈ S, a := by simp [s]
      _ ≤ ∑ x ∈ S, Nat.log 10 x :=
        Finset.sum_le_sum (fun x hx => Nat.le_log_of_pow_le (by decide) (hx_ge x hx))
  have hs_le_K : s ≤ K := by
    have ha1 : 1 ≤ a := by omega
    nlinarith
  have h2m : 2 ^ s * m = ∏ x ∈ S, (x + 1) := by
    unfold m s
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun x hx => ?_)
    have := (hS x hx).2; omega
  have h10M : 10 ^ s * M = W * (∏ x ∈ S, (x + 1)) := by
    unfold M W
    calc
      10 ^ s * (m * M0) = (2 * 5) ^ s * m * M0 := by ring
      _ = 5 ^ s * M0 * (2 ^ s * m) := by rw [mul_pow]; ring
      _ = 5 ^ s * M0 * (∏ x ∈ S, (x + 1)) := by rw [h2m]
  have hu_le_prod : u ≤ ∏ x ∈ S, (x + 1) :=
    Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.le_succ _)
  have hu_win := high_window rev rz rs hu_ne hpu rfl (Lw + 2)
  have hrevu : rev (Lw + 3) u = 10 ^ (Lw + 2) := rev_one rev rz rs (by omega) hmod
  rw [hrevu] at hu_win
  have hpowK : 10 ^ K = 10 ^ s * 10 ^ (K - s) := by
    rw [← pow_add, Nat.add_sub_cancel' hs_le_K]
  have hM_ge : W * 10 ^ (K - s) ≤ M := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 10 ^ s by positivity)
    rw [h10M, ← Nat.mul_assoc, Nat.mul_comm (10 ^ s) W, Nat.mul_assoc, ← hpowK]
    exact Nat.mul_le_mul_left W ((Nat.pow_log_le_self 10 hu_ne).trans hu_le_prod)
  have hM_lt : M < (W + 1) * 10 ^ (K - s) := by
    apply Nat.lt_of_mul_lt_mul_left (a := 10 ^ s * (10 ^ a - 2) * 10 ^ (Lw + 2))
    have h1 : 10 ^ s * (10 ^ a - 2) * 10 ^ (Lw + 2) * M =
        W * ((10 ^ a - 2) * (∏ x ∈ S, (x + 1))) * 10 ^ (Lw + 2) := by
      calc
        _ = (10 ^ a - 2) * 10 ^ (Lw + 2) * (10 ^ s * M) := by ring
        _ = (10 ^ a - 2) * 10 ^ (Lw + 2) * (W * ∏ x ∈ S, (x + 1)) := by rw [h10M]
        _ = _ := by ring
    have h2 : W * ((10 ^ a - 2) * (∏ x ∈ S, (x + 1))) * 10 ^ (Lw + 2) <
        W * 10 ^ a * ((10 ^ (Lw + 2) + 1) * 10 ^ K) := by
      have hposW : 0 < W := Nat.pos_of_ne_zero hWne
      have hle := Nat.mul_le_mul_right (10 ^ (Lw + 2)) (Nat.mul_le_mul_left W hprod_le)
      have hlt := Nat.mul_lt_mul_of_pos_left hu_win.2 (show 0 < W * 10 ^ a by positivity)
      linarith only [hle, hlt]
    rw [h1]
    have h3 : W * 10 ^ a * ((10 ^ (Lw + 2) + 1) * 10 ^ K) ≤
        10 ^ s * (10 ^ a - 2) * 10 ^ (Lw + 2) * ((W + 1) * 10 ^ (K - s)) := by
      rw [hpowK]
      have hsub_le : W * 10 ^ a * (10 ^ (Lw + 2) + 1) ≤ (10 ^ a - 2) * 10 ^ (Lw + 2) * (W + 1) := by
        have hpa : 10 ^ a = 10 * 10 ^ (Lw + 2) := by unfold a; rw [pow_succ']
        have hpa2 : 2 ≤ 10 ^ a := le_trans (by decide : 2 ≤ 10 ^ 3)
          (Nat.pow_le_pow_right (by decide : 0 < 10) (by omega))
        have hWlt : 10 * W < 10 ^ (Lw + 2) := by rw [pow_succ]; omega
        zify [hpa2]
        nlinarith only [hpa, hWlt]
      calc
        W * 10 ^ a * ((10 ^ (Lw + 2) + 1) * (10 ^ s * 10 ^ (K - s)))
            = (W * 10 ^ a * (10 ^ (Lw + 2) + 1)) * (10 ^ s * 10 ^ (K - s)) := by ring
        _ ≤ ((10 ^ a - 2) * 10 ^ (Lw + 2) * (W + 1)) * (10 ^ s * 10 ^ (K - s)) :=
              Nat.mul_le_mul_right _ hsub_le
        _ = 10 ^ s * (10 ^ a - 2) * 10 ^ (Lw + 2) * ((W + 1) * 10 ^ (K - s)) := by ring
    exact h2.trans_le h3
  have hMne : M ≠ 0 := by
    have : 0 < W * 10 ^ (K - s) := by positivity
    omega
  have hlogM : Nat.log 10 M = Lw + (K - s) := Nat.log_eq_of_pow_le_of_lt_pow
    (by rw [pow_add]; exact (Nat.mul_le_mul_right _ hWlo).trans hM_ge)
    (by rw [show Lw + (K - s) + 1 = (Lw + 1) + (K - s) by omega, pow_add]
        exact hM_lt.trans_le (Nat.mul_le_mul_right _ (by omega)))
  have hMw := high_window rev rz rs hMne hMpal hlogM Lw
  rw [pow_add] at hMw
  have hlo' : rev (Lw + 1) M * 10 ^ (K - s) ≤ M := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 10 ^ Lw by positivity)
    linarith only [hMw.1]
  have hhi' : M < (rev (Lw + 1) M + 1) * 10 ^ (K - s) := by
    apply Nat.lt_of_mul_lt_mul_right (a := 10 ^ Lw)
    linarith only [hMw.2]
  have heq : rev (Lw + 1) M = W := by
    have h1 : rev (Lw + 1) M < W + 1 := Nat.lt_of_mul_lt_mul_right (hlo'.trans_lt hM_lt)
    have h2 : W < rev (Lw + 1) M + 1 := Nat.lt_of_mul_lt_mul_right (hM_ge.trans_lt hhi')
    omega
  have hrm : rev (Lw + 1) M = rev (Lw + 1) M0 := by
    rw [← rev_mod rev rz rs (Lw + 1) M, ← rev_mod rev rz rs (Lw + 1) M0]
    have hd : 10 ^ (Lw + 1) ∣ 10 ^ (Lw + 2) := Nat.pow_dvd_pow 10 (by omega)
    rw [← Nat.mod_mod_of_dvd M hd, hMmod]
  rw [hrm] at heq
  let Lt := Nat.log 10 M0
  have hLt_le : Lt ≤ Lw := Nat.log_mono_right hM0_le_W
  have hM0lo : 10 ^ Lt ≤ M0 := Nat.pow_log_le_self 10 hM0
  have hM0hi : M0 < 10 ^ (Lt + 1) := Nat.lt_pow_succ_log_self (by decide) M0
  have hpad : rev (Lw + 1) M0 = 10 ^ (Lw - Lt) * rev (Lt + 1) M0 := by
    have : Lw + 1 = (Lt + 1) + (Lw - Lt) := by omega
    rw [this]; exact rev_pad rev rz rs hM0hi (Lw - Lt)
  rw [hpad] at heq
  by_cases hdiff : Lt < Lw
  · have h2dvd : 2 ∣ 10 ^ (Lw - Lt) :=
      dvd_trans (by decide : 2 ∣ 10) (dvd_pow_self 10 (by omega))
    have h2W : 2 ∣ W := by rw [← heq]; exact dvd_mul_of_dvd_left h2dvd _
    have hWodd : W % 2 = 1 := by
      unfold W; rw [Nat.mul_mod, hM0_odd]
      have : 5 ^ s % 2 = 1 := by
        induction s with
        | zero => simp
        | succ k ih => rw [pow_succ, Nat.mul_mod, ih]
      rw [this]
    omega
  · have hEq : Lw = Lt := by omega
    rw [hEq, Nat.sub_self, pow_zero, one_mul] at heq
    have hlt : W < 10 ^ (Lt + 1) := heq ▸ rev_small rev rz rs (Lt + 1) M0
    have hs1 : s = 1 := by
      by_contra hne
      have hs2 : 2 ≤ s := by omega
      have h25 : 25 ≤ 5 ^ s :=
        le_trans (by decide : 25 ≤ 5 ^ 2) (Nat.pow_le_pow_right (by decide : 0 < 5) hs2)
      have : 25 * 10 ^ Lt ≤ W := Nat.mul_le_mul h25 hM0lo
      rw [pow_succ] at hlt; omega
    have hW5 : W = 5 * M0 := by unfold W; rw [hs1, pow_one]
    rw [hW5] at heq
    exact no_five_rev hM0lo rev rz rs heq

-- ============================================================================
-- Section 4: Closed depth-5 active binary states (41 states, all r)
-- ============================================================================

private lemma active_states5_closure :
    let states5 : List (ℕ × ℕ × Bool × Bool) :=
      [(1, 1, false, false), (11, 6, false, false), (11, 6, true, false),
       (101, 51, false, false), (101, 51, false, true), (111, 56, false, false),
       (1001, 501, false, false), (1011, 506, false, false), (1101, 551, false, false),
       (1101, 25551, false, false), (1101, 25551, false, true), (1111, 306, false, false),
       (1111, 306, false, true), (1111, 306, true, false), (1111, 306, true, true),
       (1111, 556, false, false), (10001, 5001, false, false), (10011, 5006, false, false),
       (10011, 30006, false, false), (10011, 30006, true, false), (10101, 5051, false, false),
       (10101, 5051, false, true), (10111, 5056, false, false), (10111, 30056, false, false),
       (11001, 5501, false, false), (11011, 3006, false, false), (11011, 3006, true, false),
       (11011, 5506, false, false), (11011, 30506, false, false), (11101, 5551, false, false),
       (11101, 30551, false, false), (11101, 30551, false, true), (11111, 5306, false, false),
       (11111, 5306, false, true), (11111, 5556, false, false), (11111, 28056, false, false),
       (11111, 30306, false, false), (11111, 30306, false, true), (11111, 30306, true, false),
       (11111, 30306, true, true), (11111, 30556, false, false)]
    let active5 : List ℕ :=
      [11, 101, 111, 1001, 1011, 1101, 1111, 10001, 10011, 10101, 10111, 11001, 11011, 11101, 11111]
    let conv_ok := fun u x : ℕ =>
      (List.range 5).all fun k =>
        ((List.range (k + 1)).foldl (fun acc i => acc + (u / 10 ^ i % 10) * (x / 10 ^ (k - i) % 10)) 0) ≤ 1
    (states5.all fun st => active5.all fun x =>
      !conv_ok st.1 x ||
      let nu := (st.1 * x) % 100000
      let nm := (st.2.1 * ((x + 1) / 2)) % 50000
      decide ((nu, nm, st.2.2.1, st.2.2.2) ∈ states5) &&
      (!(decide (x = 11) && !st.2.2.1) || decide ((nu, nm, true, st.2.2.2) ∈ states5)) &&
      (!(decide (x = 101) && !st.2.2.2) || decide ((nu, nm, st.2.2.1, true) ∈ states5))) = true := by
  decide +kernel

private lemma active5_mem_of_bin {x : ℕ} (hx1 : x % 10 = 1) (hbin : ∀ i, x / 10 ^ i % 10 ≤ 1)
    (hne : x % 100000 ≠ 1) :
    x % 100000 ∈ ([11, 101, 111, 1001, 1011, 1101, 1111, 10001, 10011, 10101, 10111, 11001,
      11011, 11101, 11111] : List ℕ) := by
  have b1 := hbin 1; have b2 := hbin 2; have b3 := hbin 3; have b4 := hbin 4
  norm_num at b1 b2 b3 b4
  have hexp : x % 100000 = 1 + 10 * (x / 10 % 10) + 100 * (x / 100 % 10) +
      1000 * (x / 1000 % 10) + 10000 * (x / 10000 % 10) := by omega
  have h0 : x / 10 % 10 = 0 ∨ x / 10 % 10 = 1 := by omega
  have h1 : x / 100 % 10 = 0 ∨ x / 100 % 10 = 1 := by omega
  have h2 : x / 1000 % 10 = 0 ∨ x / 1000 % 10 = 1 := by omega
  have h3 : x / 10000 % 10 = 0 ∨ x / 10000 % 10 = 1 := by omega
  rcases h0 with a | a <;> rcases h1 with b | b <;> rcases h2 with c | c <;> rcases h3 with d | d <;>
    simp [hexp, a, b, c, d] at hne ⊢

private lemma foldl_conv_eq (u x k : ℕ) :
    (List.range (k + 1)).foldl (fun acc i => acc + (u / 10 ^ i % 10) * (x / 10 ^ (k - i) % 10)) 0 =
      ∑ e ∈ antidiagonal k, (u / 10 ^ e.1 % 10) * (x / 10 ^ e.2 % 10) := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => (u / 10 ^ a % 10) * (x / 10 ^ b % 10))]
  have hgen (n : ℕ) (f : ℕ → ℕ) : (List.range n).foldl (fun a i => a + f i) 0 = ∑ i ∈ Finset.range n, f i := by
    induction n with
    | zero => simp
    | succ n ih => rw [List.range_succ, List.foldl_concat, ih, Finset.sum_range_succ]
  exact hgen (k + 1) (fun i => (u / 10 ^ i % 10) * (x / 10 ^ (k - i) % 10))

private lemma mem_states5 {S : Finset ℕ} {p : ℕ}
    (hS : ∀ x ∈ S, Nat.Prime x ∧ x % 10 = 1) (hp : p.Prime)
    (hbin : ∀ i, (∏ x ∈ S, x) / 10 ^ i % 10 ≤ 1)
    (hpal : ∀ d ∈ ((∏ x ∈ S, x) * p).divisors, Pal d) :
    ((∏ x ∈ S, x) % 100000, (∏ x ∈ S, (x + 1) / 2) % 50000,
      decide (11 ∈ S), decide (101 ∈ S)) ∈
    ([(1, 1, false, false), (11, 6, false, false), (11, 6, true, false),
      (101, 51, false, false), (101, 51, false, true), (111, 56, false, false),
      (1001, 501, false, false), (1011, 506, false, false), (1101, 551, false, false),
      (1101, 25551, false, false), (1101, 25551, false, true), (1111, 306, false, false),
      (1111, 306, false, true), (1111, 306, true, false), (1111, 306, true, true),
      (1111, 556, false, false), (10001, 5001, false, false), (10011, 5006, false, false),
      (10011, 30006, false, false), (10011, 30006, true, false), (10101, 5051, false, false),
      (10101, 5051, false, true), (10111, 5056, false, false), (10111, 30056, false, false),
      (11001, 5501, false, false), (11011, 3006, false, false), (11011, 3006, true, false),
      (11011, 5506, false, false), (11011, 30506, false, false), (11101, 5551, false, false),
      (11101, 30551, false, false), (11101, 30551, false, true), (11111, 5306, false, false),
      (11111, 5306, false, true), (11111, 5556, false, false), (11111, 28056, false, false),
      (11111, 30306, false, false), (11111, 30306, false, true), (11111, 30306, true, false),
      (11111, 30306, true, true), (11111, 30556, false, false)] : List (ℕ × ℕ × Bool × Bool)) := by
  suffices ∀ T : Finset ℕ, T ⊆ S →
      ((∏ x ∈ T, x) % 100000, (∏ x ∈ T, (x + 1) / 2) % 50000,
        decide (11 ∈ T), decide (101 ∈ T)) ∈ _ from this S Subset.rfl
  intro T hT
  induction T using Finset.induction_on with
  | empty => simp
  | @insert x T hx ih =>
    have hTsub : T ⊆ S := (subset_insert _ _).trans hT
    have hxS : x ∈ S := hT (mem_insert_self _ _)
    have hih := ih hTsub
    have huT_eq : (∏ y ∈ insert x T, y) % 100000 = ((∏ y ∈ T, y) % 100000 * (x % 100000)) % 100000 := by
      rw [prod_insert hx, mul_comm, Nat.mul_mod]
    have hmT_eq : (∏ y ∈ insert x T, (y + 1) / 2) % 50000 =
        ((∏ y ∈ T, (y + 1) / 2) % 50000 * ((x % 100000 + 1) / 2)) % 50000 := by
      rw [prod_insert hx, mul_comm, Nat.mul_mod]
      have hhalf : ((x + 1) / 2) % 50000 = ((x % 100000 + 1) / 2) % 50000 := by
        have := (hS x hxS).2; omega
      rw [hhalf, Nat.mul_mod_mod]
    by_cases hx1 : x % 100000 = 1
    · have hne11 : x ≠ 11 := by omega
      have hne101 : x ≠ 101 := by omega
      have h11 : decide (11 ∈ insert x T) = decide (11 ∈ T) := by simp [hne11.symm]
      have h101 : decide (101 ∈ insert x T) = decide (101 ∈ T) := by simp [hne101.symm]
      rw [huT_eq, hmT_eq, hx1, h11, h101]
      simpa [Nat.mul_one, Nat.mod_mod] using hih
    · have hxmem := active5_mem_of_bin (hS x hxS).2 (mem_binary hS hp hbin hpal hxS) hx1
      have hcl := active_states5_closure
      have hstep := List.all_eq_true.mp (List.all_eq_true.mp hcl _ hih) _ hxmem
      have hconv : ((List.range 5).all fun k =>
          ((List.range (k + 1)).foldl (fun acc i => acc +
            (((∏ y ∈ T, y) % 100000) / 10 ^ i % 10) * ((x % 100000) / 10 ^ (k - i) % 10)) 0) ≤ 1) = true := by
        rw [List.all_eq_true]
        intro k hk
        have hk5 : k < 5 := List.mem_range.mp hk
        rw [decide_eq_true_eq, foldl_conv_eq]
        have hdig_mod (n i : ℕ) (hi : i < 5) : (n % 100000) / 10 ^ i % 10 = n / 10 ^ i % 10 := by
          have hd : 10 ^ (i + 1) ∣ 100000 := by
            have : 100000 = 10 ^ 5 := by decide
            rw [this]; exact Nat.pow_dvd_pow 10 hi
          have h1 : (n % 10 ^ (i + 1)) / 10 ^ i = n / 10 ^ i % 10 := by
            rw [pow_succ', Nat.mod_mul_left_div_self]
          have h2 : ((n % 100000) % 10 ^ (i + 1)) / 10 ^ i = (n % 100000) / 10 ^ i % 10 := by
            rw [pow_succ', Nat.mod_mul_left_div_self]
          rw [← h2, Nat.mod_mod_of_dvd n hd, h1]
        have hsum_eq : (∑ e ∈ antidiagonal k,
            (((∏ y ∈ T, y) % 100000) / 10 ^ e.1 % 10) * ((x % 100000) / 10 ^ e.2 % 10)) =
            ∑ e ∈ antidiagonal k, ((∏ y ∈ T, y) / 10 ^ e.1 % 10) * (x / 10 ^ e.2 % 10) := by
          refine Finset.sum_congr rfl (fun e he => ?_)
          have he' : e.1 + e.2 = k := by simpa using he
          rw [hdig_mod _ _ (by omega), hdig_mod _ _ (by omega)]
        rw [hsum_eq]
        have h1 : (∏ y ∈ T, y) % 10 = 1 := prod_mod10_one (fun y hy => (hS y (hTsub hy)).2)
        have h2 : x % 10 = 1 := (hS x hxS).2
        have hpal_ins := pal_of_subset_prod hS hp hpal hT
        rw [prod_insert hx, mul_comm] at hpal_ins
        rw [carry_free_mul
          (prod_pos_of_primes (fun y hy => (hS y (hTsub hy)).1)).ne'
          (hS x hxS).1.ne_zero
          (pal_of_subset_prod hS hp hpal hTsub)
          (by simpa using pal_of_subset_prod hS hp hpal (Finset.singleton_subset_iff.mpr hxS))
          hpal_ins
          (by rw [h1, h2]; decide) k]
        have hbi := subset_binary hS hp hbin hpal hT k
        rw [prod_insert hx, mul_comm] at hbi
        exact hbi
      simp only [hconv, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hstep
      rw [huT_eq, hmT_eq]
      by_cases h11 : x = 11
      · have hnot11 : 11 ∉ T := h11 ▸ hx
        have hne101 : x ≠ 101 := by omega
        have h1 : decide (11 ∈ insert x T) = true := by simp [h11]
        have h2 : decide (101 ∈ insert x T) = decide (101 ∈ T) := by simp [hne101.symm]
        have h3 : decide (11 ∈ T) = false := decide_eq_false hnot11
        rw [h1, h2]
        have hs := hstep.1.2
        have hx11 : x % 100000 = 11 := by rw [h11]
        rw [hx11]
        simp only [hx11, h3, decide_true, Bool.not_false, Bool.and_self, Bool.not_true, Bool.false_or,
          decide_eq_true_eq] at hs
        exact hs
      · by_cases h101 : x = 101
        · have hnot101 : 101 ∉ T := h101 ▸ hx
          have h1 : decide (11 ∈ insert x T) = decide (11 ∈ T) := by simp [Ne.symm h11]
          have h2 : decide (101 ∈ insert x T) = true := by simp [h101]
          have h3 : decide (101 ∈ T) = false := decide_eq_false hnot101
          rw [h1, h2]
          have hs := hstep.2
          have hx101 : x % 100000 = 101 := by rw [h101]
          rw [hx101]
          simp only [hx101, h3, decide_true, Bool.not_false, Bool.and_self, Bool.not_true, Bool.false_or,
            decide_eq_true_eq] at hs
          exact hs
        · have h1 : decide (11 ∈ insert x T) = decide (11 ∈ T) := by simp [Ne.symm h11]
          have h2 : decide (101 ∈ insert x T) = decide (101 ∈ T) := by simp [Ne.symm h101]
          rw [h1, h2]
          exact hstep.1.1

-- Clean consequences of mem_states5 (all checked instantaneously on 41 states):
private lemma states5_props :
    let states5 : List (ℕ × ℕ × Bool × Bool) :=
      [(1, 1, false, false), (11, 6, false, false), (11, 6, true, false),
       (101, 51, false, false), (101, 51, false, true), (111, 56, false, false),
       (1001, 501, false, false), (1011, 506, false, false), (1101, 551, false, false),
       (1101, 25551, false, false), (1101, 25551, false, true), (1111, 306, false, false),
       (1111, 306, false, true), (1111, 306, true, false), (1111, 306, true, true),
       (1111, 556, false, false), (10001, 5001, false, false), (10011, 5006, false, false),
       (10011, 30006, false, false), (10011, 30006, true, false), (10101, 5051, false, false),
       (10101, 5051, false, true), (10111, 5056, false, false), (10111, 30056, false, false),
       (11001, 5501, false, false), (11011, 3006, false, false), (11011, 3006, true, false),
       (11011, 5506, false, false), (11011, 30506, false, false), (11101, 5551, false, false),
       (11101, 30551, false, false), (11101, 30551, false, true), (11111, 5306, false, false),
       (11111, 5306, false, true), (11111, 5556, false, false), (11111, 28056, false, false),
       (11111, 30306, false, false), (11111, 30306, false, true), (11111, 30306, true, false),
       (11111, 30306, true, true), (11111, 30556, false, false)]
    (states5.all fun st =>
      decide ((st.1 % 100 = 1 ∨ st.1 % 100 = 11) ∧
        (st.1 % 100 = 1 → st.2.2.1 = false ∧ st.2.1 % 10 = 1 ∧
          (st.1 % 1000 = 1 → st.2.2.2 = false ∧ st.2.1 % 100 = 1) ∧
          (st.1 % 1000 = 101 → st.2.1 % 100 = 51) ∧
          (st.1 % 1000 = 1 ∨ st.1 % 1000 = 101)) ∧
        (st.1 % 100 = 11 → st.2.1 % 10 = 6 ∧
          (st.2.2.1 = true → st.2.1 % 100 = 6) ∧
          (st.2.1 % 100 = 6 ∨ st.2.1 % 100 = 56)))) = true := by
  decide +kernel

-- Binary upper bound on u from leading digits:
private lemma binary_sum_bound {n k : ℕ} (hbin : ∀ i, n / 10 ^ i % 10 ≤ 1)
    (hlt : n < 10 ^ (k + 1)) : 9 * n < 10 ^ (k + 1) := by
  induction k generalizing n with
  | zero =>
    have h0 := hbin 0; norm_num at h0
    have : n < 10 := hlt
    omega
  | succ k ih =>
    have h0 := hbin 0; norm_num at h0
    have hdiv : n / 10 < 10 ^ (k + 1) := by rw [pow_succ'] at hlt; omega
    have hbin' : ∀ i, (n / 10) / 10 ^ i % 10 ≤ 1 := by
      intro i; rw [Nat.div_div_eq_div_mul, ← pow_succ']; exact hbin (i + 1)
    have hih := ih hbin' hdiv
    rw [pow_succ']
    omega

private lemma binary_u_upper {u : ℕ} (hu : u ≠ 0) (hpal : Pal u) (h1 : u % 10 = 1)
    (hbin : ∀ i, u / 10 ^ i % 10 ≤ 1) :
    let K := Nat.log 10 u
    9 * u < 10 * 10 ^ K ∧
    (u % 100 = 1 → 1 ≤ K → 90 * u < 91 * 10 ^ K) ∧
    (u % 1000 = 1 → 2 ≤ K → 900 * u < 901 * 10 ^ K) := by
  let K := Nat.log 10 u
  have hult : u < 10 ^ (K + 1) := Nat.lt_pow_succ_log_self (by decide) u
  have h9 : 9 * u < 10 * 10 ^ K := by
    have := binary_sum_bound hbin hult
    rw [pow_succ, mul_comm (10 ^ K) 10] at this
    exact this
  let rev := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun h f n => n % 10 * 10 ^ h + f (n / 10))
  have rz : ∀ n, rev 0 n = 0 := fun _ => rfl
  have rs : ∀ h n, rev (h + 1) n = n % 10 * 10 ^ h + rev h (n / 10) := fun _ _ => rfl
  refine ⟨h9, ?_, ?_⟩
  · intro h100 hK1
    have hw := high_window rev rz rs hu hpal rfl 1
    change rev (1 + 1) u * 10 ^ K ≤ u * 10 ^ 1 ∧ u * 10 ^ 1 < (rev (1 + 1) u + 1) * 10 ^ K at hw
    have hr : rev (1 + 1) u = 10 := by
      rw [← rev_mod rev rz rs (1 + 1) u, show 10 ^ (1 + 1) = 100 by decide, h100]; rfl
    rw [hr] at hw
    have hKpow : 10 ^ K = 10 * 10 ^ (K - 1) := by rw [← pow_succ', Nat.sub_add_cancel hK1]
    have hlo : 10 ^ K ≤ u := Nat.pow_log_le_self 10 hu
    let r := u - 10 ^ K
    have hrlt : r < 10 ^ (K - 1) := by
      have : u * 10 < 11 * 10 ^ K := by linarith only [hw.2]
      unfold r; rw [hKpow] at this hlo ⊢; omega
    have hrbin : ∀ i, r / 10 ^ i % 10 ≤ 1 := by
      intro i
      by_cases hi : i < K - 1
      · have hdvd : 10 ^ (i + 1) ∣ 10 ^ K := Nat.pow_dvd_pow 10 (by omega)
        obtain ⟨q, hq⟩ := hdvd
        have heq : r / 10 ^ i % 10 = u / 10 ^ i % 10 := by
          have h1 : r + 10 ^ K = u := Nat.sub_add_cancel hlo
          have hq' : 10 ^ K = 10 ^ i * (10 * q) := by rw [hq, pow_succ']; ring
          rw [← h1, hq', Nat.add_mul_div_left _ _ (show 0 < 10 ^ i by positivity),
            Nat.add_mul_mod_self_left]
        rw [heq]; exact hbin i
      · have : r < 10 ^ i := hrlt.trans_le (Nat.pow_le_pow_right (by decide : 0 < 10) (by omega))
        rw [Nat.div_eq_of_lt this]; simp
    have h9r : 9 * r < 10 ^ (K - 1) := by
      by_cases hK2 : K = 1
      · rw [hK2] at hrlt; norm_num at hrlt; omega
      · have : K - 1 = (K - 2) + 1 := by omega
        rw [this] at hrlt ⊢
        exact binary_sum_bound hrbin hrlt
    rw [hKpow] at hlo ⊢
    unfold r at h9r; omega
  · intro h1000 hK2
    have hw := high_window rev rz rs hu hpal rfl 2
    change rev (2 + 1) u * 10 ^ K ≤ u * 10 ^ 2 ∧ u * 10 ^ 2 < (rev (2 + 1) u + 1) * 10 ^ K at hw
    have hr : rev (2 + 1) u = 100 := by
      rw [← rev_mod rev rz rs (2 + 1) u, show 10 ^ (2 + 1) = 1000 by decide, h1000]; rfl
    rw [hr] at hw
    have hKpow : 10 ^ K = 100 * 10 ^ (K - 2) := by
      calc 10 ^ K = 10 ^ ((K - 2) + 2) := by congr 1; omega
        _ = 10 ^ (K - 2) * 10 ^ 2 := pow_add 10 (K - 2) 2
        _ = 100 * 10 ^ (K - 2) := by ring
    have hlo : 10 ^ K ≤ u := Nat.pow_log_le_self 10 hu
    let r := u - 10 ^ K
    have hrlt : r < 10 ^ (K - 2) := by
      have : u * 100 < 101 * 10 ^ K := by linarith only [hw.2]
      unfold r; rw [hKpow] at this hlo ⊢; omega
    have hrbin : ∀ i, r / 10 ^ i % 10 ≤ 1 := by
      intro i
      by_cases hi : i < K - 2
      · have hdvd : 10 ^ (i + 1) ∣ 10 ^ K := Nat.pow_dvd_pow 10 (by omega)
        obtain ⟨q, hq⟩ := hdvd
        have heq : r / 10 ^ i % 10 = u / 10 ^ i % 10 := by
          have h1 : r + 10 ^ K = u := Nat.sub_add_cancel hlo
          have hq' : 10 ^ K = 10 ^ i * (10 * q) := by rw [hq, pow_succ']; ring
          rw [← h1, hq', Nat.add_mul_div_left _ _ (show 0 < 10 ^ i by positivity),
            Nat.add_mul_mod_self_left]
        rw [heq]; exact hbin i
      · have : r < 10 ^ i := hrlt.trans_le (Nat.pow_le_pow_right (by decide : 0 < 10) (by omega))
        rw [Nat.div_eq_of_lt this]; simp
    have h9r : 9 * r < 10 ^ (K - 2) := by
      by_cases hK3 : K = 2
      · rw [hK3] at hrlt; norm_num at hrlt; omega
      · have : K - 2 = (K - 3) + 1 := by omega
        rw [this] at hrlt ⊢
        exact binary_sum_bound hrbin hrlt
    rw [hKpow] at hlo ⊢
    unfold r at h9r; omega

-- ============================================================================
-- Section 5: Universal depth-1/2 bounds & full elimination of p=5 (r<=300)
--            and p%10=9 (r<=12)
-- ============================================================================

-- Helper: 10^|S| * m = 5^|S| * prod_{x in S} (x+1)
private lemma ten_pow_mul_m {S : Finset ℕ} (hS : ∀ x ∈ S, Nat.Prime x ∧ x % 10 = 1) :
    10 ^ S.card * (∏ x ∈ S, (x + 1) / 2) = 5 ^ S.card * (∏ x ∈ S, (x + 1)) := by
  have h2m : 2 ^ S.card * (∏ x ∈ S, (x + 1) / 2) = ∏ x ∈ S, (x + 1) := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun x hx => ?_)
    have := (hS x hx).2; omega
  calc
    10 ^ S.card * (∏ x ∈ S, (x + 1) / 2)
        = (2 * 5) ^ S.card * (∏ x ∈ S, (x + 1) / 2) := by ring
    _ = 5 ^ S.card * (2 ^ S.card * (∏ x ∈ S, (x + 1) / 2)) := by rw [mul_pow]; ring
    _ = 5 ^ S.card * (∏ x ∈ S, (x + 1)) := by rw [h2m]

-- Universal p=5 depth-2 mantissa exclusion (kills 90.04% of all r):
private lemma p5_depth2 {S : Finset ℕ} (hcard : 3 ≤ S.card)
    (hS : ∀ x ∈ S, Nat.Prime x ∧ x % 10 = 1)
    (hlen : 2 ^ S.card ≤ Nat.log 10 (∏ x ∈ S, x) + 1)
    (hbin : ∀ i, (∏ x ∈ S, x) / 10 ^ i % 10 ≤ 1)
    (hpal : ∀ d ∈ ((∏ x ∈ S, x) * 5).divisors, Pal d)
    (hMpal : Pal ((∏ x ∈ S, (x + 1) / 2) * 3)) :
    let u := ∏ x ∈ S, x
    let m := ∏ x ∈ S, (x + 1) / 2
    let v := 3 * 5 ^ S.card
    let T := 10 ^ Nat.log 10 v
    (u % 100 = 1 → (m * 3) % 10 = 3 ∧
      ((3000 * T < 1002 * v ∧ 10 * v < 31 * T) ∨ (3500 * T < 1022 * v ∧ 101 * v < 360 * T))) ∧
    (u % 100 = 11 → (m * 3) % 10 = 8 ∧
      ((8100 * T < 1226 * v ∧ 11 * v < 82 * T) ∨ (8600 * T < 1124 * v ∧ 11 * v < 87 * T))) := by
  let u := ∏ x ∈ S, x
  let m := ∏ x ∈ S, (x + 1) / 2
  let r := S.card
  let v := 3 * 5 ^ r
  let L := Nat.log 10 v
  let T := 10 ^ L
  let K := Nat.log 10 u
  have hp5 : Nat.Prime 5 := by decide
  have hu_ne : u ≠ 0 := (prod_pos_of_primes (fun x hx => (hS x hx).1)).ne'
  have hpu : Pal u := pal_of_subset_prod hS hp5 hpal Subset.rfl
  have hu1 : u % 10 = 1 := prod_mod10_one (fun x hx => (hS x hx).2)
  have hst := List.all_eq_true.mp states5_props _ (mem_states5 hS hp5 hbin hpal)
  rw [decide_eq_true_eq] at hst
  dsimp only at hst
  change 2 ^ r ≤ K + 1 at hlen
  have hK7 : 7 ≤ K := by
    have : 8 ≤ 2 ^ r := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide : 0 < 2) hcard)
    omega
  have hr_le_K : r ≤ K := by
    have h2r : r + 1 ≤ 2 ^ r := by
      clear hlen hK7 hst; induction r with
      | zero => simp
      | succ k ih => rw [pow_succ]; omega
    omega
  have hsharp := prod_inc_sharp hS hp5 hbin hpal
  dsimp only at hsharp
  have hub := binary_u_upper hu_ne hpu hu1 hbin
  dsimp only at hub
  have h10M : 10 ^ r * (m * 3) = v * (∏ x ∈ S, (x + 1)) := by
    have := ten_pow_mul_m hS
    unfold m r v; linarith [congrArg (· * 3) this]
  have hvlo : T ≤ v := Nat.pow_log_le_self 10 (by unfold v; positivity)
  have hvhi : v < 10 * T := by
    have := Nat.lt_pow_succ_log_self (by decide : 1 < 10) v
    simpa [T, L, pow_succ, Nat.mul_comm] using this
  have hMne : m * 3 ≠ 0 := by
    have : 0 < ∏ x ∈ S, (x + 1) / 2 := Finset.prod_pos (fun x hx => by have := (hS x hx).1.two_le; omega)
    omega
  let rev := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun h f n => n % 10 * 10 ^ h + f (n / 10))
  have rz : ∀ n, rev 0 n = 0 := fun _ => rfl
  have rs : ∀ h n, rev (h + 1) n = n % 10 * 10 ^ h + rev h (n / 10) := fun _ _ => rfl
  -- General helper: if A * 10^K <= 1000 * prod(x+1) < B * 10^K (with 1000 <= A, B <= 1226)
  -- and (m*3)%100 = 10*d1 + d0 (d0 in {3, 8}), then M has log = K - r + L and rev 2 (m*3) matches!
  have match2 (A B d0 d1 : ℕ) (hA : 1000 ≤ A) (hB : B ≤ 1226) (hd0 : d0 = 3 ∨ d0 = 8) (hd1 : d1 < 10)
      (hlo : A * 10 ^ K ≤ 1000 * (∏ x ∈ S, (x + 1)))
      (hhi : 1000 * (∏ x ∈ S, (x + 1)) < B * 10 ^ K)
      (hm100 : (m * 3) % 100 = 10 * d1 + d0) :
      (10 * d0 + d1) * 1000 * T < B * 10 * v ∧ A * v < (10 * d0 + d1 + 1) * 100 * T := by
    have hpowK : 10 ^ K = 10 ^ r * 10 ^ (K - r) := by
      rw [← pow_add, Nat.add_sub_cancel' hr_le_K]
    have hMlo : A * v * 10 ^ (K - r) ≤ 1000 * (m * 3) := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 10 ^ r by positivity)
      calc
        10 ^ r * (A * v * 10 ^ (K - r)) = v * (A * (10 ^ r * 10 ^ (K - r))) := by ring
        _ = v * (A * 10 ^ K) := by rw [← hpowK]
        _ ≤ v * (1000 * ∏ x ∈ S, (x + 1)) := Nat.mul_le_mul_left v hlo
        _ = 1000 * (v * ∏ x ∈ S, (x + 1)) := by ring
        _ = 10 ^ r * (1000 * (m * 3)) := by rw [← h10M]; ring
    have hMhi : 1000 * (m * 3) < B * v * 10 ^ (K - r) := by
      apply Nat.lt_of_mul_lt_mul_left (a := 10 ^ r)
      calc
        10 ^ r * (1000 * (m * 3)) = 1000 * (10 ^ r * (m * 3)) := by ring
        _ = 1000 * (v * ∏ x ∈ S, (x + 1)) := by rw [h10M]
        _ = v * (1000 * ∏ x ∈ S, (x + 1)) := by ring
        _ < v * (B * 10 ^ K) := Nat.mul_lt_mul_of_pos_left hhi (by unfold v; positivity)
        _ = 10 ^ r * (B * v * 10 ^ (K - r)) := by rw [hpowK]; ring
    -- Deduce Nat.log 10 (m*3) = L + (K - r) (cannot wrap to L+1+(K-r) since d0 >= 3 and B*v < 12260*T < 30000*T!)
    have hMge : 10 ^ (L + (K - r)) ≤ m * 3 := by
      rw [pow_add]; change T * 10 ^ (K - r) ≤ m * 3
      have h1 : 1000 * T * 10 ^ (K - r) ≤ A * v * 10 ^ (K - r) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul hA hvlo)
      have h2 : 1000 * (T * 10 ^ (K - r)) = 1000 * T * 10 ^ (K - r) := by ring
      omega
    have hMlt_wrap : m * 3 < 10 * 10 ^ (L + (K - r)) := by
      by_contra! hge
      have hhi2 : m * 3 < 100 * 10 ^ (L + (K - r)) := by
        rw [pow_add]; change m * 3 < 100 * (T * 10 ^ (K - r))
        have h1 : B * v * 10 ^ (K - r) ≤ 1226 * (10 * T) * 10 ^ (K - r) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul hB hvhi.le)
        have h2 : 1226 * (10 * T) * 10 ^ (K - r) = 12260 * (T * 10 ^ (K - r)) := by ring
        omega
      have hw := pal_window (k := L + (K - r) + 1) hMpal
        (by rw [pow_succ, Nat.mul_comm]; exact hge)
        (by change m * 3 < 10 * 10 ^ (L + (K - r) + 1); rw [pow_succ]; linarith only [hhi2])
      have hd0' : (m * 3) % 10 = d0 := by omega
      rw [hd0', pow_succ] at hw
      have h1 : B * v * 10 ^ (K - r) ≤ 12260 * (T * 10 ^ (K - r)) := by
        have := Nat.mul_le_mul hB hvhi.le
        calc B * v * 10 ^ (K - r) ≤ (1226 * (10 * T)) * 10 ^ (K - r) := Nat.mul_le_mul_right _ this
          _ = 12260 * (T * 10 ^ (K - r)) := by ring
      have h2 : 10 ^ (L + (K - r)) = T * 10 ^ (K - r) := by rw [pow_add]
      rw [h2] at hw
      rcases hd0 with rfl | rfl <;> omega
    have hlogM : Nat.log 10 (m * 3) = L + (K - r) :=
      Nat.log_eq_of_pow_le_of_lt_pow hMge (by simpa [pow_succ, Nat.mul_comm] using hMlt_wrap)
    have hMw := high_window rev rz rs hMne hMpal hlogM 1
    have hrevM : rev (1 + 1) (m * 3) = 10 * d0 + d1 := by
      rw [← rev_mod rev rz rs (1 + 1) (m * 3), show 10 ^ (1 + 1) = 100 by decide, hm100, rs,
        show (1 : ℕ) = 0 + 1 from rfl, rs, rz]
      omega
    rw [hrevM, pow_one, pow_add] at hMw
    have hpos : 0 < 10 ^ (K - r) := by positivity
    constructor
    · apply Nat.lt_of_mul_lt_mul_right (a := 10 ^ (K - r))
      calc
        (10 * d0 + d1) * 1000 * T * 10 ^ (K - r)
            = 1000 * ((10 * d0 + d1) * (T * 10 ^ (K - r))) := by ring
        _ ≤ 1000 * ((m * 3) * 10) := Nat.mul_le_mul_left 1000 hMw.1
        _ = 10 * (1000 * (m * 3)) := by ring
        _ < 10 * (B * v * 10 ^ (K - r)) := Nat.mul_lt_mul_of_pos_left hMhi (by decide)
        _ = B * 10 * v * 10 ^ (K - r) := by ring
    · apply Nat.lt_of_mul_lt_mul_right (a := 10 * 10 ^ (K - r))
      calc
        A * v * (10 * 10 ^ (K - r)) = 10 * (A * v * 10 ^ (K - r)) := by ring
        _ ≤ 10 * (1000 * (m * 3)) := Nat.mul_le_mul_left 10 hMlo
        _ = 1000 * ((m * 3) * 10) := by ring
        _ < 1000 * ((10 * d0 + d1 + 1) * (T * 10 ^ (K - r))) := Nat.mul_lt_mul_of_pos_left hMw.2 (by decide)
        _ = (10 * d0 + d1 + 1) * 100 * T * (10 * 10 ^ (K - r)) := by ring
  have match2' (A B d0 d1 : ℕ) (hA : 1000 ≤ A) (hB : B ≤ 1226) (hd0 : d0 = 3 ∨ d0 = 8) (hd1 : d1 < 10)
      (hlo : A * 10 ^ K ≤ 1000 * (∏ x ∈ S, (x + 1)))
      (hhi : 1000 * (∏ x ∈ S, (x + 1)) < B * 10 ^ K)
      (hm100 : (m * 3) % 100 = 10 * d1 + d0) :
      (10 * d0 + d1) * 100 * T < B * v ∧ A * v < (10 * d0 + d1 + 1) * 100 * T := by
    have h := match2 A B d0 d1 hA hB hd0 hd1 hlo hhi hm100
    refine ⟨Nat.lt_of_mul_lt_mul_left (a := 10) (by linarith only [h.1]), h.2⟩
  constructor
  · intro hu100
    have hu100' : u % 100000 % 100 = 1 := by omega
    have h1 := hst.2.1 hu100'
    have hno11 : 11 ∉ S := by intro hm; have := h1.1; simp [hm] at this
    have hm10 : m % 10 = 1 := by have h' : m % 50000 % 10 = 1 := h1.2.1; omega
    refine ⟨by omega, ?_⟩
    rcases h1.2.2.2.2 with hu1000 | hu1000
    · left
      have h1a := h1.2.2.1 hu1000
      have hno101 : 101 ∉ S := by intro hm; have := h1a.1; simp [hm] at this
      have hm100 : (m * 3) % 100 = 3 := by
        have h' : m % 50000 % 100 = 1 := h1a.2; omega
      have hsharp' : 99999998 * (∏ x ∈ S, (x + 1)) ≤ 100000000 * u := by
        have h' := hsharp.2; change _ ≤ _ * u at h'
        simp only [hno11, hno101, ↓reduceIte, one_mul, mul_one] at h'
        norm_num at h'; exact h'
      have hu900 : 900 * u < 901 * 10 ^ K := hub.2.2 (by omega) (by omega)
      have hlo : 1000 * 10 ^ K ≤ 1000 * (∏ x ∈ S, (x + 1)) := by
        have : u ≤ ∏ x ∈ S, (x + 1) :=
          Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.le_succ _)
        exact Nat.mul_le_mul_left 1000 ((Nat.pow_log_le_self 10 hu_ne).trans this)
      have hhi : 1000 * (∏ x ∈ S, (x + 1)) < 1002 * 10 ^ K := by
        have hpos : 0 < 10 ^ K := by positivity
        nlinarith only [hsharp', hu900, hpos]
      have hm2 := match2' 1000 1002 3 0 (by decide) (by decide) (Or.inl rfl) (by decide) hlo hhi (by omega)
      dsimp only [v, T, L, r] at hm2
      exact ⟨by linarith only [hm2.1], by linarith only [hm2.2]⟩
    · right
      have hm51 : m % 50000 % 100 = 51 := h1.2.2.2.1 hu1000
      have hm100 : (m * 3) % 100 = 53 := by omega
      have hsharp' : 101 * 99999998 * (∏ x ∈ S, (x + 1)) ≤ 102 * 100000000 * u := by
        have h' := hsharp.2; change _ ≤ _ * u at h'
        by_cases h101 : 101 ∈ S <;>
          (simp only [hno11, h101, ↓reduceIte, one_mul, mul_one] at h'; norm_num at h'; nlinarith only [h'])
      have hu90 : 90 * u < 91 * 10 ^ K := hub.2.1 (by omega) (by omega)
      have hlo : 1010 * 10 ^ K ≤ 1000 * (∏ x ∈ S, (x + 1)) := by
        have hwu := high_window rev rz rs hu_ne hpu rfl 2
        have hru : rev (2 + 1) u = 101 := by
          rw [← rev_mod rev rz rs (2 + 1) u, show 10 ^ (2 + 1) = 1000 by decide]
          have : u % 1000 = 101 := by omega
          rw [this]; rfl
        rw [hru] at hwu
        have : u ≤ ∏ x ∈ S, (x + 1) :=
          Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.le_succ _)
        linarith only [hwu.1, this]
      have hhi : 1000 * (∏ x ∈ S, (x + 1)) < 1022 * 10 ^ K := by
        have hpos : 0 < 10 ^ K := by positivity
        nlinarith only [hsharp', hu90, hpos]
      have hm2 := match2' 1010 1022 3 5 (by decide) (by decide) (Or.inl rfl) (by decide) hlo hhi (by omega)
      dsimp only [v, T, L, r] at hm2
      exact ⟨by linarith only [hm2.1], by linarith only [hm2.2]⟩
  · intro hu11
    have hu11' : u % 100000 % 100 = 11 := by omega
    have h1 := hst.2.2 hu11'
    have hm10 : m % 10 = 6 := by have h' : m % 50000 % 10 = 6 := h1.1; omega
    refine ⟨by omega, ?_⟩
    have hlo : 1100 * 10 ^ K ≤ 1000 * (∏ x ∈ S, (x + 1)) := by
      have hwu := high_window rev rz rs hu_ne hpu rfl 1
      have hru : rev (1 + 1) u = 11 := by
        rw [← rev_mod rev rz rs (1 + 1) u, show 10 ^ (1 + 1) = 100 by decide, hu11]; rfl
      rw [hru] at hwu
      have : u ≤ ∏ x ∈ S, (x + 1) :=
        Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.le_succ _)
      linarith only [hwu.1, this]
    rcases h1.2.2 with hm6 | hm56
    · left
      have hm6' : m % 50000 % 100 = 6 := hm6
      have hm100 : (m * 3) % 100 = 18 := by omega
      have hsharp' : 11 * 101 * 99999998 * (∏ x ∈ S, (x + 1)) ≤ 12 * 102 * 100000000 * u := by
        have h' := hsharp.2; change _ ≤ _ * u at h'
        by_cases h11 : 11 ∈ S <;> by_cases h101 : 101 ∈ S <;>
          (simp only [h11, h101, ↓reduceIte, one_mul, mul_one] at h'; norm_num at h'; nlinarith only [h'])
      have hhi : 1000 * (∏ x ∈ S, (x + 1)) < 1226 * 10 ^ K := by
        have hpos : 0 < 10 ^ K := by positivity
        nlinarith only [hsharp', hub.1, hpos]
      have hm2 := match2' 1100 1226 8 1 (by decide) (by decide) (Or.inr rfl) (by decide) hlo hhi (by omega)
      dsimp only [v, T, L, r] at hm2
      exact ⟨by linarith only [hm2.1], by linarith only [hm2.2]⟩
    · right
      have hm56' : m % 50000 % 100 = 56 := hm56
      have hno11 : 11 ∉ S := by
        intro hm; have h' : m % 50000 % 100 = 6 := h1.2.1 (decide_eq_true hm); omega
      have hm100 : (m * 3) % 100 = 68 := by omega
      have hsharp' : 101 * 99999998 * (∏ x ∈ S, (x + 1)) ≤ 102 * 100000000 * u := by
        have h' := hsharp.2; change _ ≤ _ * u at h'
        by_cases h101 : 101 ∈ S <;>
          (simp only [hno11, h101, ↓reduceIte, one_mul, mul_one] at h'; norm_num at h'; nlinarith only [h'])
      have hhi : 1000 * (∏ x ∈ S, (x + 1)) < 1124 * 10 ^ K := by
        have hpos : 0 < 10 ^ K := by positivity
        nlinarith only [hsharp', hub.1, hpos]
      have hm2 := match2' 1100 1124 8 6 (by decide) (by decide) (Or.inr rfl) (by decide) hlo hhi (by omega)
      dsimp only [v, T, L, r] at hm2
      exact ⟨by linarith only [hm2.1], by linarith only [hm2.2]⟩

-- Split p=5 check into (a) fast 297-step depth-2 filter into 28 7-digit Qs, and (b) 28x41 depth-5 kill!
private lemma p5_d2_only_28 :
    ∀ r : ℕ, 3 ≤ r → r ≤ 300 →
      let v := 3 * 5 ^ r
      let T := 10 ^ Nat.log 10 v
      ((3000 * T < 1002 * v ∧ 10 * v < 31 * T) ∨
       (3500 * T < 1022 * v ∧ 101 * v < 360 * T) ∨
       (8100 * T < 1226 * v ∧ 11 * v < 82 * T) ∨
       (8600 * T < 1124 * v ∧ 11 * v < 87 * T)) →
      6 ≤ Nat.log 10 v ∧ (v / (T / 1000000)) ∈
        ([7324218, 7152557, 6984919, 3492459, 6821210, 6661338, 7754818, 3029225,
          7395570, 7222237, 7052966, 3526483, 6887662, 3443831, 6726232, 7830365,
          3058736, 7292596, 7121675, 3560837, 6954761, 3477380, 6791759, 6632577,
          7906648, 3088534, 7721336, 3016147] : List ℕ) := by
  let Qs : List ℕ :=
    [7324218, 7152557, 6984919, 3492459, 6821210, 6661338, 7754818, 3029225,
     7395570, 7222237, 7052966, 3526483, 6887662, 3443831, 6726232, 7830365,
     3058736, 7292596, 7121675, 3560837, 6954761, 3477380, 6791759, 6632577,
     7906648, 3088534, 7721336, 3016147]
  let d2_ok := fun v T : ℕ =>
    decide ((3000 * T < 1002 * v ∧ 10 * v < 31 * T) ∨
            (3500 * T < 1022 * v ∧ 101 * v < 360 * T) ∨
            (8100 * T < 1226 * v ∧ 11 * v < 82 * T) ∨
            (8600 * T < 1124 * v ∧ 11 * v < 87 * T))
  let step := Nat.rec (motive := fun _ => ℕ × ℕ × Bool) (375, 100, true)
    (fun _ cur =>
      let v' := 5 * cur.1
      let T' := if 10 * cur.2.1 ≤ v' then 10 * cur.2.1 else cur.2.1
      let ok' := cur.2.2 && (!d2_ok v' T' || (decide (1000000 ≤ T') && decide ((v' / (T' / 1000000)) ∈ Qs)))
      (v', T', ok'))
  have hcheck : (step 297).2.2 = true := by
    unfold step d2_ok Qs; decide +kernel
  have hstep_inv : ∀ n : ℕ, (step n).1 = 3 * 5 ^ (n + 3) ∧
      (step n).2.1 = 10 ^ Nat.log 10 (3 * 5 ^ (n + 3)) := by
    intro n
    induction n with
    | zero =>
      refine ⟨by decide, ?_⟩
      have : Nat.log 10 375 = 2 := Nat.log_eq_of_pow_le_of_lt_pow (by decide) (by decide)
      simp [step, this]
    | succ n ih =>
      have hv' : (step (n + 1)).1 = 5 * (step n).1 := rfl
      have hvn : (step (n + 1)).1 = 3 * 5 ^ (n + 1 + 3) := by rw [hv', ih.1]; ring
      refine ⟨hvn, ?_⟩
      have hT' : (step (n + 1)).2.1 =
          if 10 * (step n).2.1 ≤ (step (n + 1)).1 then 10 * (step n).2.1 else (step n).2.1 := rfl
      rw [hT', ih.2, hvn]
      let L0 := Nat.log 10 (3 * 5 ^ (n + 3))
      have hlo0 : 10 ^ L0 ≤ 3 * 5 ^ (n + 3) := Nat.pow_log_le_self 10 (by positivity)
      have hhi0 : 3 * 5 ^ (n + 3) < 10 ^ (L0 + 1) := Nat.lt_pow_succ_log_self (by decide) _
      have heq5 : 3 * 5 ^ (n + 1 + 3) = 5 * (3 * 5 ^ (n + 3)) := by ring
      split_ifs with h10
      · have h10' : 10 ^ (L0 + 1) ≤ 3 * 5 ^ (n + 1 + 3) := by
          rw [pow_succ 10 L0, mul_comm]; exact h10
        have hlt' : 3 * 5 ^ (n + 1 + 3) < 10 ^ (L0 + 1 + 1) := by
          rw [heq5, pow_succ 10 (L0 + 1)]; omega
        have hlog : Nat.log 10 (3 * 5 ^ (n + 1 + 3)) = L0 + 1 :=
          Nat.log_eq_of_pow_le_of_lt_pow h10' hlt'
        rw [hlog, pow_succ 10 L0, mul_comm (10 ^ L0) 10]
      · have hlt' : 3 * 5 ^ (n + 1 + 3) < 10 ^ (L0 + 1) := by
          rw [pow_succ 10 L0, mul_comm (10 ^ L0) 10]; exact lt_of_not_ge h10
        have hge' : 10 ^ L0 ≤ 3 * 5 ^ (n + 1 + 3) := by
          rw [heq5]; exact hlo0.trans (Nat.le_mul_of_pos_left _ (by decide))
        have hlog : Nat.log 10 (3 * 5 ^ (n + 1 + 3)) = L0 :=
          Nat.log_eq_of_pow_le_of_lt_pow hge' hlt'
        rw [hlog]
  have hstep_mono : ∀ a b : ℕ, a ≤ b → (step b).2.2 = true → (step a).2.2 = true := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => exact id
    | succ b hab ih =>
      intro h; apply ih
      have : (step (b + 1)).2.2 = ((step b).2.2 && _) := rfl
      rw [this, Bool.and_eq_true] at h; exact h.1
  intro r hr3 hr300 v T hd2
  have hr4 : 4 ≤ r := by
    by_contra! hlt
    have heq : r = 3 := by omega
    have hv3 : v = 375 := by unfold v; rw [heq]; decide
    have hL3 : Nat.log 10 v = 2 := by rw [hv3]; exact Nat.log_eq_of_pow_le_of_lt_pow (by decide) (by decide)
    have hT3 : T = 100 := by unfold T; rw [hL3]; decide
    rw [hv3, hT3] at hd2; omega
  have hsub := hstep_mono (r - 3) 297 (by omega) hcheck
  have hprev : r - 3 = (r - 4) + 1 := by omega
  rw [hprev] at hsub
  have hst_eq : (step ((r - 4) + 1)).2.2 =
      ((step (r - 4)).2.2 &&
       (!d2_ok (step ((r - 4) + 1)).1 (step ((r - 4) + 1)).2.1 ||
        (decide (1000000 ≤ (step ((r - 4) + 1)).2.1) &&
         decide (((step ((r - 4) + 1)).1 / ((step ((r - 4) + 1)).2.1 / 1000000)) ∈ Qs)))) := rfl
  rw [hst_eq, Bool.and_eq_true, Bool.or_eq_true] at hsub
  have hinv := hstep_inv ((r - 4) + 1)
  have hreq : (r - 4) + 1 + 3 = r := by omega
  rw [hreq] at hinv
  change (step ((r - 4) + 1)).1 = v ∧ (step ((r - 4) + 1)).2.1 = T at hinv
  rw [hinv.1, hinv.2] at hsub
  have hd2t : d2_ok v T = true := by unfold d2_ok; rw [decide_eq_true_eq]; exact hd2
  rcases hsub.2 with h | h
  · simp [hd2t] at h
  · rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
    refine ⟨?_, h.2⟩
    have : 10 ^ 6 ≤ 10 ^ Nat.log 10 v := h.1
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 10)).mp this

private lemma p5_d5_kill_28 :
    ∀ Q ∈ ([7324218, 7152557, 6984919, 3492459, 6821210, 6661338, 7754818, 3029225,
       7395570, 7222237, 7052966, 3526483, 6887662, 3443831, 6726232, 7830365,
       3058736, 7292596, 7121675, 3560837, 6954761, 3477380, 6791759, 6632577,
       7906648, 3088534, 7721336, 3016147] : List ℕ),
    ∀ st ∈ ([(1, 1, false, false), (11, 6, false, false), (11, 6, true, false),
       (101, 51, false, false), (101, 51, false, true), (111, 56, false, false),
       (1001, 501, false, false), (1011, 506, false, false), (1101, 551, false, false),
       (1101, 25551, false, false), (1101, 25551, false, true), (1111, 306, false, false),
       (1111, 306, false, true), (1111, 306, true, false), (1111, 306, true, true),
       (1111, 556, false, false), (10001, 5001, false, false), (10011, 5006, false, false),
       (10011, 30006, false, false), (10011, 30006, true, false), (10101, 5051, false, false),
       (10101, 5051, false, true), (10111, 5056, false, false), (10111, 30056, false, false),
       (11001, 5501, false, false), (11011, 3006, false, false), (11011, 3006, true, false),
       (11011, 5506, false, false), (11011, 30506, false, false), (11101, 5551, false, false),
       (11101, 30551, false, false), (11101, 30551, false, true), (11111, 5306, false, false),
       (11111, 5306, false, true), (11111, 5556, false, false), (11111, 28056, false, false),
       (11111, 30306, false, false), (11111, 30306, false, true), (11111, 30306, true, false),
       (11111, 30306, true, true), (11111, 30556, false, false)] : List (ℕ × ℕ × Bool × Bool)),
    ∀ Mend ∈ ([(st.2.1 * 3) % 50000, (st.2.1 * 3) % 50000 + 50000] : List ℕ),
    ∀ sh ∈ ([1, 10] : List ℕ),
      let ru := (st.1 % 10) * 10000 + (st.1 / 10 % 10) * 1000 + (st.1 / 100 % 10) * 100 +
        (st.1 / 1000 % 10) * 10 + (st.1 / 10000 % 10)
      let rM := (Mend % 10) * 10000 + (Mend / 10 % 10) * 1000 + (Mend / 100 % 10) * 100 +
        (Mend / 1000 % 10) * 10 + (Mend / 10000 % 10)
      let fnum := (if st.2.2.1 then 12 else 1) * (if st.2.2.2 then 102 else 1)
      let fden := (if st.2.2.1 then 11 else 1) * (if st.2.2.2 then 101 else 1)
      ¬ (Q * ru * fnum < (rM + 1) * sh * 1000000 * fden ∧
         rM * sh * 1000000000000 * fden < (Q + 1) * (ru + 1) * fnum * 1000001) := by
  have hall :
      ([7324218, 7152557, 6984919, 3492459, 6821210, 6661338, 7754818, 3029225,
        7395570, 7222237, 7052966, 3526483, 6887662, 3443831, 6726232, 7830365,
        3058736, 7292596, 7121675, 3560837, 6954761, 3477380, 6791759, 6632577,
        7906648, 3088534, 7721336, 3016147] : List ℕ).all (fun Q =>
      ([(1, 1, false, false), (11, 6, false, false), (11, 6, true, false),
        (101, 51, false, false), (101, 51, false, true), (111, 56, false, false),
        (1001, 501, false, false), (1011, 506, false, false), (1101, 551, false, false),
        (1101, 25551, false, false), (1101, 25551, false, true), (1111, 306, false, false),
        (1111, 306, false, true), (1111, 306, true, false), (1111, 306, true, true),
        (1111, 556, false, false), (10001, 5001, false, false), (10011, 5006, false, false),
        (10011, 30006, false, false), (10011, 30006, true, false), (10101, 5051, false, false),
        (10101, 5051, false, true), (10111, 5056, false, false), (10111, 30056, false, false),
        (11001, 5501, false, false), (11011, 3006, false, false), (11011, 3006, true, false),
        (11011, 5506, false, false), (11011, 30506, false, false), (11101, 5551, false, false),
        (11101, 30551, false, false), (11101, 30551, false, true), (11111, 5306, false, false),
        (11111, 5306, false, true), (11111, 5556, false, false), (11111, 28056, false, false),
        (11111, 30306, false, false), (11111, 30306, false, true), (11111, 30306, true, false),
        (11111, 30306, true, true), (11111, 30556, false, false)] : List (ℕ × ℕ × Bool × Bool)).all (fun st =>
      ([(st.2.1 * 3) % 50000, (st.2.1 * 3) % 50000 + 50000] : List ℕ).all (fun Mend =>
      ([1, 10] : List ℕ).all (fun sh =>
        let ru := (st.1 % 10) * 10000 + (st.1 / 10 % 10) * 1000 + (st.1 / 100 % 10) * 100 +
          (st.1 / 1000 % 10) * 10 + (st.1 / 10000 % 10)
        let rM := (Mend % 10) * 10000 + (Mend / 10 % 10) * 1000 + (Mend / 100 % 10) * 100 +
          (Mend / 1000 % 10) * 10 + (Mend / 10000 % 10)
        let fnum := (if st.2.2.1 then 12 else 1) * (if st.2.2.2 then 102 else 1)
        let fden := (if st.2.2.1 then 11 else 1) * (if st.2.2.2 then 101 else 1)
        !(decide (Q * ru * fnum < (rM + 1) * sh * 1000000 * fden ∧
                  rM * sh * 1000000000000 * fden < (Q + 1) * (ru + 1) * fnum * 1000001)))))) = true := by
    decide +kernel
  intro Q hQ st hst Mend hMend sh hsh
  have h1 := List.all_eq_true.mp hall Q hQ
  have h2 := List.all_eq_true.mp h1 st hst
  have h3 := List.all_eq_true.mp h2 Mend hMend
  have h4 := List.all_eq_true.mp h3 sh hsh
  simpa only [Bool.not_eq_true', decide_eq_false_iff_not] using h4

private lemma p5_no_le_300 {S : Finset ℕ} (hcard : 3 ≤ S.card) (hle : S.card ≤ 300)
    (hS : ∀ x ∈ S, Nat.Prime x ∧ x % 10 = 1)
    (hlen : 2 ^ S.card ≤ Nat.log 10 (∏ x ∈ S, x) + 1)
    (hbin : ∀ i, (∏ x ∈ S, x) / 10 ^ i % 10 ≤ 1)
    (hpal : ∀ d ∈ ((∏ x ∈ S, x) * 5).divisors, Pal d)
    (hMpal : Pal ((∏ x ∈ S, (x + 1) / 2) * 3)) : False := by
  let u := ∏ x ∈ S, x
  let m := ∏ x ∈ S, (x + 1) / 2
  let r := S.card
  let v := 3 * 5 ^ r
  let L := Nat.log 10 v
  let T := 10 ^ L
  let K := Nat.log 10 u
  have hp5 : Nat.Prime 5 := by decide
  have hst_mem := mem_states5 hS hp5 hbin hpal
  have hst := List.all_eq_true.mp states5_props _ hst_mem
  rw [decide_eq_true_eq] at hst
  dsimp only at hst
  have hd2 := p5_depth2 hcard hS hlen hbin hpal hMpal
  dsimp only at hd2
  have hd2_any : (3000 * T < 1002 * v ∧ 10 * v < 31 * T) ∨
      (3500 * T < 1022 * v ∧ 101 * v < 360 * T) ∨
      (8100 * T < 1226 * v ∧ 11 * v < 82 * T) ∨
      (8600 * T < 1124 * v ∧ 11 * v < 87 * T) := by
    rcases hst.1 with h1 | h11
    · rcases (hd2.1 (by omega)).2 with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rcases (hd2.2 (by omega)).2 with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
  obtain ⟨hL6, hQmem⟩ := p5_d2_only_28 r hcard hle hd2_any
  let rev5 := fun n : ℕ =>
    (n % 10) * 10000 + (n / 10 % 10) * 1000 + (n / 100 % 10) * 100 +
    (n / 1000 % 10) * 10 + (n / 10000 % 10)
  let S0 := 10 ^ (L - 6)
  have hL6' : 6 ≤ L := hL6
  have hT_eq : T = 1000000 * S0 := by
    unfold T S0
    calc 10 ^ L = 10 ^ (6 + (L - 6)) := by congr 1; omega
      _ = 10 ^ 6 * 10 ^ (L - 6) := pow_add 10 6 (L - 6)
      _ = 1000000 * 10 ^ (L - 6) := by norm_num
  have hT_div : T / 1000000 = S0 := by rw [hT_eq, Nat.mul_div_cancel_left _ (by decide)]
  let Q := v / S0
  have hQmem' : Q ∈ ([7324218, 7152557, 6984919, 3492459, 6821210, 6661338, 7754818, 3029225,
       7395570, 7222237, 7052966, 3526483, 6887662, 3443831, 6726232, 7830365,
       3058736, 7292596, 7121675, 3560837, 6954761, 3477380, 6791759, 6632577,
       7906648, 3088534, 7721336, 3016147] : List ℕ) := by
    unfold Q; rw [← hT_div]; exact hQmem
  have hQlo : Q * S0 ≤ v := Nat.div_mul_le_self v S0
  have hQhi : v < (Q + 1) * S0 := by
    have h1 := Nat.mod_add_div v S0
    have h2 := Nat.mod_lt v (show 0 < S0 by unfold S0; positivity)
    unfold Q; linarith [h1, h2, show (v / S0 + 1) * S0 = S0 * (v / S0) + S0 by ring]
  have hMend_mem : (m * 3) % 100000 ∈ [(m % 50000 * 3) % 50000, (m % 50000 * 3) % 50000 + 50000] := by
    have h50 : (m * 3) % 100000 % 50000 = (m % 50000 * 3) % 50000 := by
      rw [Nat.mod_mod_of_dvd _ (by decide : 50000 ∣ 100000), Nat.mul_mod,
        show 3 % 50000 = 3 by decide]
    have hlt := Nat.mod_lt (m * 3) (by decide : 0 < 100000)
    by_cases h : (m * 3) % 100000 < 50000
    · exact List.mem_cons.mpr (Or.inl (by rw [← h50, Nat.mod_eq_of_lt h]))
    · refine List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl ?_)))
      have : (m * 3) % 100000 % 50000 = (m * 3) % 100000 - 50000 := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  let rev := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun h f n => n % 10 * 10 ^ h + f (n / 10))
  have rz : ∀ n, rev 0 n = 0 := fun _ => rfl
  have rs : ∀ h n, rev (h + 1) n = n % 10 * 10 ^ h + rev h (n / 10) := fun _ _ => rfl
  have hrev5_eq (n : ℕ) : rev 5 n = rev5 (n % 100000) := by
    rw [← rev_mod rev rz rs 5 n, show 10 ^ 5 = 100000 by decide]
    simp only [rev5, rs, rz, add_zero, pow_zero, mul_one]; omega
  have hu_ne : u ≠ 0 := (prod_pos_of_primes (fun x hx => (hS x hx).1)).ne'
  have hpu : Pal u := pal_of_subset_prod hS hp5 hpal Subset.rfl
  have huw := high_window rev rz rs hu_ne hpu rfl 4
  change rev 5 u * 10 ^ Nat.log 10 u ≤ u * 10 ^ 4 ∧ u * 10 ^ 4 < (rev 5 u + 1) * 10 ^ Nat.log 10 u at huw
  rw [hrev5_eq u] at huw
  have hMne : m * 3 ≠ 0 := by
    have : 0 < ∏ x ∈ S, (x + 1) / 2 := Finset.prod_pos (fun x hx => by have := (hS x hx).1.two_le; omega)
    omega
  have hr_le_K : r ≤ K := by
    change 2 ^ r ≤ K + 1 at hlen
    have h2r : r + 1 ≤ 2 ^ r := by
      clear hlen hst hst_mem hd2 hd2_any hQmem hQmem'
      induction r with
      | zero => simp
      | succ k ih => rw [pow_succ]; omega
    omega
  have hpowK : 10 ^ K = 10 ^ r * 10 ^ (K - r) := by
    rw [← pow_add, Nat.add_sub_cancel' hr_le_K]
  have h10M : 10 ^ r * (m * 3) = v * (∏ x ∈ S, (x + 1)) := by
    have := ten_pow_mul_m hS
    unfold m r v; linarith [congrArg (· * 3) this]
  have hsharp := prod_inc_sharp hS hp5 hbin hpal
  dsimp only at hsharp
  let fnum := (if decide (11 ∈ S) then 12 else 1) * (if decide (101 ∈ S) then 102 else 1)
  let fden := (if decide (11 ∈ S) then 11 else 1) * (if decide (101 ∈ S) then 101 else 1)
  have hf_lo : fnum * u ≤ fden * (∏ x ∈ S, (x + 1)) := by
    simpa only [fnum, fden, decide_eq_true_eq] using hsharp.1
  have hf_hi : fden * 1000000 * (∏ x ∈ S, (x + 1)) ≤ fnum * 1000001 * u := by
    have h' : fden * (10 ^ 8 - 2) * (∏ x ∈ S, (x + 1)) ≤ fnum * 10 ^ 8 * u := by
      simpa only [fnum, fden, decide_eq_true_eq] using hsharp.2
    have h1 : fden * (10 ^ 8 - 2) * 1000001 * (∏ x ∈ S, (x + 1)) ≤ fnum * 10 ^ 8 * 1000001 * u := by
      linarith only [Nat.mul_le_mul_right 1000001 h']
    have h2 : 1000000 * 10 ^ 8 ≤ (10 ^ 8 - 2) * 1000001 := by decide
    have h3 : fden * 1000000 * (∏ x ∈ S, (x + 1)) * 10 ^ 8 ≤ fnum * 1000001 * u * 10 ^ 8 := by
      calc fden * 1000000 * (∏ x ∈ S, (x + 1)) * 10 ^ 8
          = fden * (1000000 * 10 ^ 8) * (∏ x ∈ S, (x + 1)) := by ring
        _ ≤ fden * ((10 ^ 8 - 2) * 1000001) * (∏ x ∈ S, (x + 1)) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2)
        _ = fden * (10 ^ 8 - 2) * 1000001 * (∏ x ∈ S, (x + 1)) := by ring
        _ ≤ fnum * 10 ^ 8 * 1000001 * u := h1
        _ = fnum * 1000001 * u * 10 ^ 8 := by ring
    exact Nat.le_of_mul_le_mul_right h3 (by decide)
  -- Determine shift sh in {1, 10} such that 10^(log (m*3)) = sh * T * 10^(K - r)
  have hvlo : T ≤ v := Nat.pow_log_le_self 10 (by unfold v; positivity)
  have hvhi : v < 10 * T := by
    have := Nat.lt_pow_succ_log_self (by decide : 1 < 10) v
    simpa [T, L, pow_succ, Nat.mul_comm] using this
  have hM_lo_T : T * 10 ^ (K - r) ≤ m * 3 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 10 ^ r by positivity)
    have hu_le : 10 ^ K ≤ ∏ x ∈ S, (x + 1) :=
      (Nat.pow_log_le_self 10 hu_ne).trans
        (Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.le_succ _))
    calc
      10 ^ r * (T * 10 ^ (K - r)) = T * 10 ^ K := by rw [hpowK]; ring
      _ ≤ v * (∏ x ∈ S, (x + 1)) := Nat.mul_le_mul hvlo hu_le
      _ = 10 ^ r * (m * 3) := h10M.symm
  have hM_hi_T : m * 3 < 100 * (T * 10 ^ (K - r)) := by
    apply Nat.lt_of_mul_lt_mul_left (a := 10 ^ r)
    have hup3 : ∏ x ∈ S, (x + 1) < 3 * 10 ^ K := by
      have hub := (binary_u_upper hu_ne hpu (prod_mod10_one (fun x hx => (hS x hx).2)) hbin).1
      have hfd : 1 ≤ fden := by unfold fden; split_ifs <;> decide
      have hfn : fnum ≤ 2 * fden := by unfold fnum fden; split_ifs <;> decide
      have h1 : fden * 1000000 * (∏ x ∈ S, (x + 1)) ≤ 2 * fden * 1000001 * u := by
        calc _ ≤ fnum * 1000001 * u := hf_hi
          _ ≤ (2 * fden) * 1000001 * u := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hfn)
          _ = 2 * fden * 1000001 * u := by ring
      have h2 : 1000000 * (∏ x ∈ S, (x + 1)) ≤ 2 * 1000001 * u :=
        Nat.le_of_mul_le_mul_left (by linarith only [h1]) (show 0 < fden by omega)
      have hpos : 0 < 10 ^ K := by positivity
      nlinarith only [h2, hub, hpos]
    calc
      10 ^ r * (m * 3) = v * (∏ x ∈ S, (x + 1)) := h10M
      _ < (10 * T) * (3 * 10 ^ K) := Nat.mul_lt_mul'' hvhi hup3
      _ ≤ 100 * T * 10 ^ K := by
            have : 0 ≤ T * 10 ^ K := Nat.zero_le _; linarith
      _ = 10 ^ r * (100 * (T * 10 ^ (K - r))) := by rw [hpowK]; ring
  obtain ⟨sh, hsh_mem, hsh_eq⟩ : ∃ sh ∈ ([1, 10] : List ℕ), 10 ^ Nat.log 10 (m * 3) = sh * T * 10 ^ (K - r) := by
    by_cases hlt10 : m * 3 < 10 * (T * 10 ^ (K - r))
    · refine ⟨1, by simp, ?_⟩
      have hlog : Nat.log 10 (m * 3) = L + (K - r) := Nat.log_eq_of_pow_le_of_lt_pow
        (by rw [pow_add]; exact hM_lo_T)
        (by rw [show L + (K - r) + 1 = (L + (K - r)) + 1 by rfl, pow_succ 10 (L + (K - r)),
                mul_comm (10 ^ (L + (K - r))) 10, pow_add]; exact hlt10)
      rw [hlog, pow_add, one_mul]
    · refine ⟨10, by simp, ?_⟩
      have hlog : Nat.log 10 (m * 3) = L + (K - r) + 1 := Nat.log_eq_of_pow_le_of_lt_pow
        (by rw [pow_succ 10 (L + (K - r)), mul_comm (10 ^ (L + (K - r))) 10, pow_add]; exact le_of_not_gt hlt10)
        (by rw [pow_succ 10 (L + (K - r) + 1), pow_succ 10 (L + (K - r)), pow_add]
            change m * 3 < 100 * (T * 10 ^ (K - r)) at hM_hi_T
            dsimp only [T] at hM_hi_T
            linarith only [hM_hi_T])
      rw [hlog, pow_succ, pow_add]; ring
  have hMw := high_window rev rz rs hMne hMpal rfl 4
  change rev 5 (m * 3) * 10 ^ Nat.log 10 (m * 3) ≤ m * 3 * 10 ^ 4 ∧
    m * 3 * 10 ^ 4 < (rev 5 (m * 3) + 1) * 10 ^ Nat.log 10 (m * 3) at hMw
  rw [hrev5_eq (m * 3), hsh_eq] at hMw
  have hfail_sh := p5_d5_kill_28 Q hQmem' _ hst_mem _ hMend_mem sh hsh_mem
  apply hfail_sh
  have hpos_all : 0 < 10 ^ r * S0 * 10 ^ 4 * 10 ^ (K - r) := by unfold S0; positivity
  constructor
  · -- Q * ru * fnum < (rM + 1) * sh * 1000000 * fden
    apply Nat.lt_of_mul_lt_mul_right (a := 10 ^ r * S0 * 10 ^ 4 * 10 ^ (K - r))
    have h1 : Q * rev5 (u % 100000) * fnum * (10 ^ r * S0 * 10 ^ 4 * 10 ^ (K - r)) ≤
        fden * (m * 3 * 10 ^ 4) * (10 ^ r * 10 ^ 4) := by
      have hu1 := Nat.mul_le_mul_left fnum huw.1
      have h2 := Nat.mul_le_mul_right (10 ^ 4) hf_lo
      have h3 : fnum * (rev5 (u % 100000) * 10 ^ K) ≤ fden * (∏ x ∈ S, (x + 1)) * 10 ^ 4 := by
        linarith only [hu1, h2]
      have h4 := Nat.mul_le_mul hQlo h3
      calc
        Q * rev5 (u % 100000) * fnum * (10 ^ r * S0 * 10 ^ 4 * 10 ^ (K - r))
            = (Q * S0) * (fnum * (rev5 (u % 100000) * (10 ^ r * 10 ^ (K - r)))) * 10 ^ 4 := by ring
        _ = (Q * S0) * (fnum * (rev5 (u % 100000) * 10 ^ K)) * 10 ^ 4 := by rw [← hpowK]
        _ ≤ v * (fden * (∏ x ∈ S, (x + 1)) * 10 ^ 4) * 10 ^ 4 := Nat.mul_le_mul_right _ h4
        _ = fden * (v * (∏ x ∈ S, (x + 1))) * (10 ^ 4 * 10 ^ 4) := by ring
        _ = fden * (10 ^ r * (m * 3)) * (10 ^ 4 * 10 ^ 4) := by rw [h10M]
        _ = fden * (m * 3 * 10 ^ 4) * (10 ^ r * 10 ^ 4) := by ring
    have h2 : fden * (m * 3 * 10 ^ 4) * (10 ^ r * 10 ^ 4) <
        (rev5 ((m * 3) % 100000) + 1) * sh * 1000000 * fden * (10 ^ r * S0 * 10 ^ 4 * 10 ^ (K - r)) := by
      have hfd : 0 < fden := by unfold fden; split_ifs <;> decide
      have hlt := Nat.mul_lt_mul_of_pos_left hMw.2 (show 0 < fden * (10 ^ r * 10 ^ 4) by positivity)
      calc
        fden * (m * 3 * 10 ^ 4) * (10 ^ r * 10 ^ 4)
            = fden * (10 ^ r * 10 ^ 4) * (m * 3 * 10 ^ 4) := by ring
        _ < fden * (10 ^ r * 10 ^ 4) * ((rev5 ((m * 3) % 100000) + 1) * (sh * T * 10 ^ (K - r))) := hlt
        _ = (rev5 ((m * 3) % 100000) + 1) * sh * 1000000 * fden * (10 ^ r * S0 * 10 ^ 4 * 10 ^ (K - r)) := by
              rw [hT_eq]; ring
    exact h1.trans_lt h2
  · -- rM * sh * 1000000000000 * fden < (Q + 1) * (ru + 1) * fnum * 1000001
    apply Nat.lt_of_mul_lt_mul_right (a := 10 ^ r * S0 * 10 ^ 4 * 10 ^ (K - r))
    have h1 : rev5 ((m * 3) % 100000) * sh * 1000000000000 * fden *
        (10 ^ r * S0 * 10 ^ 4 * 10 ^ (K - r)) ≤
        fden * 1000000 * (v * (∏ x ∈ S, (x + 1))) * (10 ^ 4 * 10 ^ 4) := by
      have hle := Nat.mul_le_mul_left (fden * 1000000 * 10 ^ r * 10 ^ 4) hMw.1
      calc
        rev5 ((m * 3) % 100000) * sh * 1000000000000 * fden * (10 ^ r * S0 * 10 ^ 4 * 10 ^ (K - r))
            = fden * 1000000 * 10 ^ r * 10 ^ 4 * (rev5 ((m * 3) % 100000) * (sh * (1000000 * S0) * 10 ^ (K - r))) := by ring
        _ = fden * 1000000 * 10 ^ r * 10 ^ 4 * (rev5 ((m * 3) % 100000) * (sh * T * 10 ^ (K - r))) := by rw [← hT_eq]
        _ ≤ fden * 1000000 * 10 ^ r * 10 ^ 4 * (m * 3 * 10 ^ 4) := hle
        _ = fden * 1000000 * (10 ^ r * (m * 3)) * (10 ^ 4 * 10 ^ 4) := by ring
        _ = fden * 1000000 * (v * (∏ x ∈ S, (x + 1))) * (10 ^ 4 * 10 ^ 4) := by rw [h10M]
    have h2 : fden * 1000000 * (v * (∏ x ∈ S, (x + 1))) * (10 ^ 4 * 10 ^ 4) <
        (Q + 1) * (rev5 (u % 100000) + 1) * fnum * 1000001 * (10 ^ r * S0 * 10 ^ 4 * 10 ^ (K - r)) := by
      have hfn : 0 < fnum := by unfold fnum; split_ifs <;> decide
      have hlt_u := Nat.mul_lt_mul_of_pos_left huw.2 (show 0 < fnum * 1000001 by positivity)
      have hlt_v := Nat.mul_lt_mul'' hQhi (lt_of_le_of_lt (Nat.mul_le_mul_right (10 ^ 4) hf_hi) (by
        calc
          fnum * 1000001 * u * 10 ^ 4 = fnum * 1000001 * (u * 10 ^ 4) := by ring
          _ < fnum * 1000001 * ((rev5 (u % 100000) + 1) * 10 ^ K) := hlt_u))
      calc
        fden * 1000000 * (v * (∏ x ∈ S, (x + 1))) * (10 ^ 4 * 10 ^ 4)
            = v * (fden * 1000000 * (∏ x ∈ S, (x + 1)) * 10 ^ 4) * 10 ^ 4 := by ring
        _ < ((Q + 1) * S0) * (fnum * 1000001 * ((rev5 (u % 100000) + 1) * 10 ^ K)) * 10 ^ 4 :=
              Nat.mul_lt_mul_of_pos_right hlt_v (by positivity)
        _ = (Q + 1) * (rev5 (u % 100000) + 1) * fnum * 1000001 * (10 ^ r * S0 * 10 ^ 4 * 10 ^ (K - r)) := by
              rw [hpowK]; ring
    exact h1.trans_lt h2

-- ============================================================================
-- Section 6: Case p % 10 = 9 (universal structure + depth-1 + all 3<=r<=12)
-- ============================================================================

private lemma p9_structure {S : Finset ℕ} {p : ℕ} (hcard : 3 ≤ S.card)
    (hS : ∀ x ∈ S, Nat.Prime x ∧ x % 10 = 1) (hp : p.Prime) (hp9 : p % 10 = 9)
    (hlen : 2 ^ S.card ≤ Nat.log 10 (∏ x ∈ S, x) + 1)
    (hbin : ∀ i, (∏ x ∈ S, x) / 10 ^ i % 10 ≤ 1)
    (hpal : ∀ d ∈ ((∏ x ∈ S, x) * p).divisors, Pal d)
    (hMpal : Pal ((∏ x ∈ S, (x + 1) / 2) * ((p + 1) / 2))) :
    let u := ∏ x ∈ S, x
    let m := ∏ x ∈ S, (x + 1) / 2
    let v := 5 ^ S.card
    let T := 10 ^ Nat.log 10 v
    929 ≤ p ∧ p % 20 = 9 ∧ u % 100 = 1 ∧ (m * ((p + 1) / 2)) % 10 = 5 ∧
    (∀ x ∈ S, x ≠ 101 → 10 ^ 8 ≤ x) ∧
    (∀ i j : ℕ, u / 10 ^ i % 10 = 1 → 0 < j → p / 10 ^ j % 10 ≠ 0 → u / 10 ^ (i + j) % 10 = 0) ∧
    (3 * v < 4 * T ∨ 5000 * T < 511 * v) := by
  let u := ∏ x ∈ S, x
  let m := ∏ x ∈ S, (x + 1) / 2
  let r := S.card
  let v := 5 ^ r
  let L := Nat.log 10 v
  let T := 10 ^ L
  let K := Nat.log 10 u
  let kp := Nat.log 10 p
  let M := m * ((p + 1) / 2)
  have hu_ne : u ≠ 0 := (prod_pos_of_primes (fun x hx => (hS x hx).1)).ne'
  have hpu : Pal u := pal_of_subset_prod hS hp hpal Subset.rfl
  have hpp : Pal p := by
    have := pal_of_subset_mul_p hS hp hpal (Finset.empty_subset S)
    simpa using this
  have hpup : Pal (u * p) := pal_of_subset_mul_p hS hp hpal Subset.rfl
  have hu1 : u % 10 = 1 := prod_mod10_one (fun x hx => (hS x hx).2)
  have hm_pos : 0 < m := Finset.prod_pos (fun x hx => by have := (hS x hx).1.two_le; omega)
  have hMne : M ≠ 0 := by
    have : 0 < (p + 1) / 2 := by have := hp.two_le; omega
    unfold M; positivity
  have hM_mod10_pos : 0 < M % 10 := (pal_at_log hMne hMpal).1
  have hst := List.all_eq_true.mp states5_props _ (mem_states5 hS hp hbin hpal)
  rw [decide_eq_true_eq] at hst
  dsimp only at hst
  have h5M : 5 ∣ M := by
    unfold M; apply dvd_mul_of_dvd_right
    rw [Nat.dvd_iff_mod_eq_zero]; omega
  have hM5 : M % 10 = 5 := by omega
  have hModd : M % 2 = 1 := by omega
  have hm_odd : m % 2 = 1 := by
    have h1 : (m * ((p + 1) / 2)) % 2 = 1 := hModd
    rw [Nat.mul_mod] at h1
    rcases (show m % 2 = 0 ∨ m % 2 = 1 by omega) with hm0 | hm1
    · simp [hm0] at h1
    · exact hm1
  have hp20 : p % 20 = 9 := by
    have h1 : (m * ((p + 1) / 2)) % 2 = 1 := hModd
    rw [Nat.mul_mod, hm_odd, one_mul, Nat.mod_mod] at h1
    omega
  have hu100 : u % 100 = 1 := by
    rcases hst.1 with h1 | h11
    · omega
    · have h2 : m % 50000 % 10 = 6 := (hst.2.2 h11).1; omega
  have hno11 : 11 ∉ S := by
    have := (hst.2.1 (by omega)).1; intro hm; simp [hm] at this
  have hp929 : 929 ≤ p := by
    by_contra! hlt
    have hp10 : 10 ≤ p := by
      by_contra! h
      have hp9' : p = 9 := by omega
      subst hp9'
      exact not_prime_of_mul (a := 3) (b := 3) (by decide) (by decide) rfl hp
    have hev := prime_log_even hp (by omega) hpp
    rw [Nat.even_iff] at hev
    have hkl : kp < 3 := Nat.log_lt_of_lt_pow hp.ne_zero (by omega : p < 10 ^ 3)
    have hkp : kp = 2 := by
      have : 0 < kp := Nat.log_pos (by decide) hp10; omega
    have wp := pal_at_log hp.ne_zero hpp
    change _ ∧ (p % 10) * 10 ^ kp ≤ p ∧ p < (p % 10 + 1) * 10 ^ kp at wp
    rw [hp9, hkp] at wp
    have hp909 : p = 909 := by omega
    subst hp909
    exact not_prime_of_mul (a := 3) (b := 303) (by decide) (by decide) rfl hp
  have hge8 : ∀ x ∈ S, x ≠ 101 → 10 ^ 8 ≤ x := by
    intro x hx hne
    exact no_mid_bin_prime (hS x hx).1
      (by simpa using pal_of_subset_prod hS hp hpal (Finset.singleton_subset_iff.mpr hx))
      (hS x hx).2 (mem_binary hS hp hbin hpal hx) (fun h => hno11 (h ▸ hx)) hne
  have hdisj : ∀ i j : ℕ, u / 10 ^ i % 10 = 1 → 0 < j → p / 10 ^ j % 10 ≠ 0 →
      u / 10 ^ (i + j) % 10 = 0 := by
    intro i j hui hj hpj
    have h2 := two_terms_le_mul (i := i) hu_ne hp.ne_zero hpu hpp hpup (by rw [hu1, hp9]; decide) hj
    rw [hui, hp9] at h2
    have hlt := Nat.mod_lt (u * p / 10 ^ (i + j)) (by decide : 0 < 10)
    have hb := hbin (i + j)
    omega
  -- Depth-1 mantissa bound: 3*v < 4*T ∨ 5000*T < 511*v
  have hd1 : 3 * v < 4 * T ∨ 5000 * T < 511 * v := by
    change 2 ^ r ≤ K + 1 at hlen
    have hK7 : 7 ≤ K := by
      have : 8 ≤ 2 ^ r := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide : 0 < 2) hcard)
      omega
    have hr_le_K : r ≤ K := by
      have h2r : r + 1 ≤ 2 ^ r := by
        clear hlen hK7 hst hdisj; induction r with
        | zero => simp
        | succ k ih => rw [pow_succ]; omega
      omega
    have hpowK : 10 ^ K = 10 ^ r * 10 ^ (K - r) := by
      rw [← pow_add, Nat.add_sub_cancel' hr_le_K]
    have hsharp := (prod_inc_sharp hS hp hbin hpal).2
    have hsharp' : 101 * 99999998 * (∏ x ∈ S, (x + 1)) ≤ 102 * 100000000 * u := by
      change _ ≤ _ * u at hsharp
      by_cases h101 : 101 ∈ S <;>
        (simp only [hno11, h101, ↓reduceIte, one_mul, mul_one] at hsharp; norm_num at hsharp; nlinarith only [hsharp])
    have hu90 : 90 * u < 91 * 10 ^ K := (binary_u_upper hu_ne hpu hu1 hbin).2.1 hu100 (by omega)
    have hprod_hi : 1000 * (∏ x ∈ S, (x + 1)) < 1022 * 10 ^ K := by
      have hpos : 0 < 10 ^ K := by positivity
      nlinarith only [hsharp', hu90, hpos]
    have hprod_lo : 10 ^ K ≤ ∏ x ∈ S, (x + 1) :=
      (Nat.pow_log_le_self 10 hu_ne).trans
        (Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.le_succ _))
    have wp := pal_at_log hp.ne_zero hpp
    change _ ∧ (p % 10) * 10 ^ kp ≤ p ∧ p < (p % 10 + 1) * 10 ^ kp at wp
    rw [hp9] at wp
    have hp_lo : 9 * 10 ^ kp < p + 1 := by omega
    have hp_hi : p + 1 < 10 * 10 ^ kp := by
      have hne : p + 1 ≠ 10 * 10 ^ kp := by
        intro heq
        have h9dvd : 9 ∣ p := by
          have h10p : 10 * 10 ^ kp = 10 ^ (kp + 1) := by rw [pow_succ']
          have h1 : 10 ^ (kp + 1) % 9 = 1 := by
            clear * -; induction (kp + 1) with
            | zero => simp
            | succ n ih => rw [pow_succ, Nat.mul_mod, ih]
          rw [Nat.dvd_iff_mod_eq_zero]; omega
        rcases (Nat.dvd_prime hp).mp h9dvd with h1 | h2 <;> omega
      omega
    have h10M : 2 * 10 ^ r * M = v * (p + 1) * (∏ x ∈ S, (x + 1)) := by
      have h1 := ten_pow_mul_m hS
      have h2 : 2 * ((p + 1) / 2) = p + 1 := by omega
      unfold M m r v
      calc
        2 * 10 ^ S.card * ((∏ x ∈ S, (x + 1) / 2) * ((p + 1) / 2))
            = (10 ^ S.card * ∏ x ∈ S, (x + 1) / 2) * (2 * ((p + 1) / 2)) := by ring
        _ = (5 ^ S.card * ∏ x ∈ S, (x + 1)) * (p + 1) := by rw [h1, h2]
        _ = _ := by ring
    let E := 10 ^ (K - r) * 10 ^ kp
    have hEpos : 0 < E := by unfold E; positivity
    have hMlo : 9 * v * E < 2 * M := by
      apply Nat.lt_of_mul_lt_mul_left (a := 10 ^ r)
      calc
        10 ^ r * (9 * v * E) = v * (9 * 10 ^ kp) * 10 ^ K := by unfold E; rw [hpowK]; ring
        _ < v * (p + 1) * (∏ x ∈ S, (x + 1)) :=
              lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right
                (Nat.mul_lt_mul_of_pos_left hp_lo (by unfold v; positivity)) (by positivity))
                (Nat.mul_le_mul_left _ hprod_lo)
        _ = 10 ^ r * (2 * M) := by linarith only [h10M]
    have hMhi : 100 * M < 511 * v * E := by
      apply Nat.lt_of_mul_lt_mul_left (a := 2 * 10 ^ r)
      calc
        2 * 10 ^ r * (100 * M) = 100 * (2 * 10 ^ r * M) := by ring
        _ = 100 * (v * (p + 1) * (∏ x ∈ S, (x + 1))) := by rw [h10M]
        _ < 100 * (v * (10 * 10 ^ kp) * (∏ x ∈ S, (x + 1))) :=
              Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right
                (Nat.mul_lt_mul_of_pos_left hp_hi (by unfold v; positivity))
                (by have hposK : 0 < 10 ^ K := by positivity
                    exact lt_of_lt_of_le hposK hprod_lo)) (by decide)
        _ = v * 10 ^ kp * (1000 * ∏ x ∈ S, (x + 1)) := by ring
        _ < v * 10 ^ kp * (1022 * 10 ^ K) := Nat.mul_lt_mul_of_pos_left hprod_hi (by unfold v; positivity)
        _ = 2 * 10 ^ r * (511 * v * E) := by unfold E; rw [hpowK]; ring
    have hvlo : T ≤ v := Nat.pow_log_le_self 10 (by unfold v; positivity)
    have hvhi : v < 10 * T := by
      have := Nat.lt_pow_succ_log_self (by decide : 1 < 10) v
      simpa [T, L, pow_succ, Nat.mul_comm] using this
    have hpowE : 10 ^ (L + (K - r) + kp) = T * E := by
      unfold T E; rw [pow_add, pow_add, mul_assoc]
    have hMge1 : 10 ^ (L + (K - r) + kp) ≤ M := by
      rw [hpowE]; nlinarith only [hMlo, hvlo, hEpos]
    have hMlt100 : M < 100 * 10 ^ (L + (K - r) + kp) := by
      rw [hpowE]; nlinarith only [hMhi, hvhi, hEpos]
    have hw := pal_two_windows hMpal hMge1 hMlt100
    change (_ ∧ _ ≤ M ∧ M < _) ∨ (_ ∧ _ ≤ M ∧ M < _) at hw
    rw [hM5, hpowE] at hw
    rcases hw with w | w
    · left
      have : 9 * v * E < 12 * T * E := by linarith only [hMlo, w.2.2]
      have := Nat.lt_of_mul_lt_mul_right this
      omega
    · right
      have : 5000 * T * E < 511 * v * E := by linarith only [w.2.1, hMhi]
      exact Nat.lt_of_mul_lt_mul_right this
  exact ⟨hp929, hp20, hu100, hM5, hge8, hdisj, hd1⟩

-- Eliminate ALL 3 <= |S| <= 12 for p % 10 = 9 (depth 1 kills r=4..12; depth 2 kills r=3)!
private lemma p9_no_le_12 {S : Finset ℕ} {p : ℕ} (hcard : 3 ≤ S.card) (hle : S.card ≤ 12)
    (hS : ∀ x ∈ S, Nat.Prime x ∧ x % 10 = 1) (hp : p.Prime) (hp9 : p % 10 = 9)
    (hlen : 2 ^ S.card ≤ Nat.log 10 (∏ x ∈ S, x) + 1)
    (hbin : ∀ i, (∏ x ∈ S, x) / 10 ^ i % 10 ≤ 1)
    (hpal : ∀ d ∈ ((∏ x ∈ S, x) * p).divisors, Pal d)
    (hMpal : Pal ((∏ x ∈ S, (x + 1) / 2) * ((p + 1) / 2))) : False := by
  obtain ⟨hp929, hp20, hu100, hM5, _, _, hd1⟩ :=
    p9_structure hcard hS hp hp9 hlen hbin hpal hMpal
  have hr3 : S.card = 3 := by
    by_contra hne
    have : S.card = 4 ∨ S.card = 5 ∨ S.card = 6 ∨ S.card = 7 ∨ S.card = 8 ∨
        S.card = 9 ∨ S.card = 10 ∨ S.card = 11 ∨ S.card = 12 := by omega
    rcases this with h | h | h | h | h | h | h | h | h <;> rw [h] at hd1 <;>
      norm_num [Nat.log_eq_of_pow_le_of_lt_pow] at hd1
  -- Case S.card = 3: 5^3 = 125, u % 100 = 1, p % 20 = 9 => check p % 100 in {09, 29, 49, 69, 89}!
  let u := ∏ x ∈ S, x
  let m := ∏ x ∈ S, (x + 1) / 2
  let M := m * ((p + 1) / 2)
  let K := Nat.log 10 u
  let kp := Nat.log 10 p
  have hu_ne : u ≠ 0 := (prod_pos_of_primes (fun x hx => (hS x hx).1)).ne'
  have hpu : Pal u := pal_of_subset_prod hS hp hpal Subset.rfl
  have hpp : Pal p := by
    have := pal_of_subset_mul_p hS hp hpal (Finset.empty_subset S); simpa using this
  have hu1 : u % 10 = 1 := prod_mod10_one (fun x hx => (hS x hx).2)
  have hst := List.all_eq_true.mp states5_props _ (mem_states5 hS hp hbin hpal)
  rw [decide_eq_true_eq] at hst
  dsimp only at hst
  have h1 := hst.2.1 (by omega)
  have hno11 : 11 ∉ S := by intro hm; have := h1.1; simp [hm] at this
  have hm50 : m % 50 = 1 := by
    rcases h1.2.2.2.2 with h | h
    · have := (h1.2.2.1 h).2; omega
    · have := h1.2.2.2.1 h; omega
  have hK7 : 7 ≤ K := by rw [hr3] at hlen; change 2 ^ 3 ≤ K + 1 at hlen; omega
  have hpowK : 10 ^ K = 1000 * 10 ^ (K - 3) := by
    have : K = 3 + (K - 3) := by omega
    conv_lhs => rw [this, pow_add]; norm_num
  have hsharp := (prod_inc_sharp hS hp hbin hpal).2
  have hsharp' : 101 * 99999998 * (∏ x ∈ S, (x + 1)) ≤ 102 * 100000000 * u := by
    change _ ≤ _ * u at hsharp
    by_cases h101 : 101 ∈ S <;>
      (simp only [hno11, h101, ↓reduceIte, one_mul, mul_one] at hsharp; norm_num at hsharp; nlinarith only [hsharp])
  have hu90 : 90 * u < 91 * 10 ^ K := (binary_u_upper hu_ne hpu hu1 hbin).2.1 hu100 (by omega)
  have hprod_hi : 1000 * (∏ x ∈ S, (x + 1)) < 1022 * 10 ^ K := by
    have hpos : 0 < 10 ^ K := by positivity
    nlinarith only [hsharp', hu90, hpos]
  have hprod_lo : 10 ^ K ≤ ∏ x ∈ S, (x + 1) :=
    (Nat.pow_log_le_self 10 hu_ne).trans
      (Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.le_succ _))
  let rev := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun h f n => n % 10 * 10 ^ h + f (n / 10))
  have rz : ∀ n, rev 0 n = 0 := fun _ => rfl
  have rs : ∀ h n, rev (h + 1) n = n % 10 * 10 ^ h + rev h (n / 10) := fun _ _ => rfl
  have hpw := high_window rev rz rs hp.ne_zero hpp rfl 1
  have hkp1 : 1 ≤ kp := Nat.le_log_of_pow_le (by decide) (by omega)
  have hpinc := inc_window hkp1 hpw.2
  have h10M : 2000 * M = 125 * (p + 1) * (∏ x ∈ S, (x + 1)) := by
    have h1 := ten_pow_mul_m hS
    rw [hr3] at h1
    have h2 : 2 * ((p + 1) / 2) = p + 1 := by omega
    unfold M m
    calc
      2000 * ((∏ x ∈ S, (x + 1) / 2) * ((p + 1) / 2))
          = (10 ^ 3 * ∏ x ∈ S, (x + 1) / 2) * (2 * ((p + 1) / 2)) := by ring
      _ = (5 ^ 3 * ∏ x ∈ S, (x + 1)) * (p + 1) := by rw [h1, h2]
      _ = _ := by ring
  let E := 10 ^ (K - 3) * 10 ^ kp
  have hEpos : 0 < E := by unfold E; positivity
  let p1 := p / 10 % 10
  have hp1_even : p1 = 0 ∨ p1 = 2 ∨ p1 = 4 ∨ p1 = 6 ∨ p1 = 8 := by unfold p1; omega
  have hrevp : rev (1 + 1) p = 90 + p1 := by
    rw [rs, show (1 : ℕ) = 0 + 1 from rfl, rs, rz, hp9]; unfold p1; omega
  rw [hrevp] at hpw hpinc
  have h16M : 16 * M = (p + 1) * (∏ x ∈ S, (x + 1)) := by linarith only [h10M]
  have hMlo : (90 + p1) * 1000 * E ≤ 160 * M := by
    have h1 : (90 + p1) * 10 ^ kp ≤ (p + 1) * 10 := by linarith only [hpw.1]
    calc
      (90 + p1) * 1000 * E = ((90 + p1) * 10 ^ kp) * 10 ^ K := by unfold E; rw [hpowK]; ring
      _ ≤ ((p + 1) * 10) * (∏ x ∈ S, (x + 1)) := Nat.mul_le_mul h1 hprod_lo
      _ = 10 * ((p + 1) * (∏ x ∈ S, (x + 1))) := by ring
      _ = 160 * M := by rw [← h16M]; ring
  have hMhi : 160000 * M < (91 + p1) * 1022 * 1000 * E := by
    have h1 : (p + 1) * 10 ≤ (91 + p1) * 10 ^ kp := by linarith only [hpinc]
    have h2 : 10 * (p + 1) * (1000 * ∏ x ∈ S, (x + 1)) < ((91 + p1) * 10 ^ kp) * (1022 * 10 ^ K) :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (by linarith only [h1]))
        (Nat.mul_lt_mul_of_pos_left hprod_hi (by positivity))
    calc
      160000 * M = 10000 * (16 * M) := by ring
      _ = 10 * (p + 1) * (1000 * ∏ x ∈ S, (x + 1)) := by rw [h16M]; ring
      _ < ((91 + p1) * 10 ^ kp) * (1022 * 10 ^ K) := h2
      _ = (91 + p1) * 1022 * 1000 * E := by unfold E; rw [hpowK]; ring
  have hMne : M ≠ 0 := by
    have hpos : 0 < (90 + p1) * 1000 * E := by positivity
    omega
  have hp1_le8 : p1 ≤ 8 := by rcases hp1_even with h | h | h | h | h <;> omega
  have hlogM : Nat.log 10 M = (K - 3) + kp + 2 := by
    have hE2 : 10 ^ ((K - 3) + kp + 2) = 100 * E := by unfold E; rw [pow_add, pow_add]; ring
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · rw [hE2]; nlinarith only [hMlo, hEpos]
    · rw [pow_succ, hE2]; nlinarith only [hMhi, hEpos, hp1_le8]
  have hMw := high_window rev rz rs hMne hMpal hlogM 1
  have hE2 : 10 ^ ((K - 3) + kp + 2) = 100 * E := by unfold E; rw [pow_add, pow_add]; ring
  rw [hE2, pow_one] at hMw
  have hM50 : M % 50 = ((p % 100 + 1) / 2) % 50 := by
    unfold M
    rw [Nat.mul_mod, hm50, one_mul, Nat.mod_mod]
    have : ((p + 1) / 2) % 50 = ((p % 100 + 1) / 2) % 50 := by omega
    exact this
  have hrevM : rev (1 + 1) M = 50 + (M / 10 % 10) := by
    rw [rs, show (1 : ℕ) = 0 + 1 from rfl, rs, rz, hM5]; omega
  rw [hrevM] at hMw
  have hM1 : M / 10 % 10 = p1 / 2 ∨ M / 10 % 10 = p1 / 2 + 5 := by
    have hp100 : p % 100 = 10 * p1 + 9 := by unfold p1; omega
    rw [hp100] at hM50
    omega
  rcases hp1_even with h | h | h | h | h <;> rw [h] at hMlo hMhi hM1 <;>
    rcases hM1 with hm1 | hm1 <;> rw [hm1] at hMw <;> norm_num at hMlo hMhi hMw <;>
    nlinarith only [hMlo, hMhi, hMw.1, hMw.2, hEpos]

-- ============================================================================
-- Section 7: Case p % 10 = 7 (universal structure, r=10 depth-4, r=3 tail)
-- ============================================================================

private lemma rev_add (rev : ℕ → ℕ → ℕ) (z : ∀ n, rev 0 n = 0)
    (s : ∀ h n, rev (h + 1) n = n % 10 * 10 ^ h + rev h (n / 10)) (d k n : ℕ) :
    rev (d + k) n = rev d n * 10 ^ k + rev k (n / 10 ^ d) := by
  induction d generalizing n with
  | zero => simp [z]
  | succ d ih =>
    rw [show d + 1 + k = (d + k) + 1 by omega, s, s, ih (n / 10), Nat.div_div_eq_div_mul, ← pow_succ']
    rw [pow_add]
    ring

private lemma rev_zero_arg (rev : ℕ → ℕ → ℕ) (z : ∀ n, rev 0 n = 0)
    (s : ∀ h n, rev (h + 1) n = n % 10 * 10 ^ h + rev h (n / 10)) (k : ℕ) :
    rev k 0 = 0 := by
  induction k with
  | zero => exact z 0
  | succ k ih => rw [s]; simp [ih]

private lemma rev_self_of_pal (rev : ℕ → ℕ → ℕ) (z : ∀ n, rev 0 n = 0)
    (s : ∀ h n, rev (h + 1) n = n % 10 * 10 ^ h + rev h (n / 10))
    {n : ℕ} (hn : n ≠ 0) (hp : Pal n) : rev (Nat.log 10 n + 1) n = n := by
  have hw := high_window rev z s hn hp rfl (Nat.log 10 n)
  have hpos : 0 < 10 ^ Nat.log 10 n := by positivity
  have h1 : rev (Nat.log 10 n + 1) n ≤ n := Nat.le_of_mul_le_mul_right hw.1 hpos
  have h2 : n < rev (Nat.log 10 n + 1) n + 1 := Nat.lt_of_mul_lt_mul_right hw.2
  omega

private lemma rev_short_pal (rev : ℕ → ℕ → ℕ) (z : ∀ n, rev 0 n = 0)
    (s : ∀ h n, rev (h + 1) n = n % 10 * 10 ^ h + rev h (n / 10))
    {n d : ℕ} (hn : n ≠ 0) (hp : Pal n) (hlt : Nat.log 10 n < d) :
    rev d n = n * 10 ^ (d - 1 - Nat.log 10 n) := by
  have hdeq : d = (Nat.log 10 n + 1) + (d - 1 - Nat.log 10 n) := by omega
  conv_lhs => rw [hdeq]
  rw [rev_add rev z s, rev_self_of_pal rev z s hn hp]
  have hdiv : n / 10 ^ (Nat.log 10 n + 1) = 0 :=
    Nat.div_eq_of_lt (Nat.lt_pow_succ_log_self (by decide) n)
  rw [hdiv, rev_zero_arg rev z s, add_zero]

private lemma rev_succ_step (rev : ℕ → ℕ → ℕ) (z : ∀ n, rev 0 n = 0)
    (s : ∀ h n, rev (h + 1) n = n % 10 * 10 ^ h + rev h (n / 10)) (d n : ℕ) :
    rev (d + 1) n = 10 * rev d n + n / 10 ^ d % 10 := by
  rw [rev_add rev z s d 1 n, pow_one, show (1 : ℕ) = 0 + 1 from rfl, s, z]
  ring

private lemma pal_p7_opt {p d : ℕ} (hp : p.Prime) (hpp : Pal p) (hp7 : p % 10 = 7)
    (hd1 : 1 ≤ d) (hd10 : d ≤ 10) :
    let rev := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun h f n => n % 10 * 10 ^ h + f (n / 10))
    let D := 10 ^ (d - 1)
    let v := p % 10 ^ d
    let a := rev d v
    let opts : List (ℕ × ℕ) :=
      (a, a + 1) ::
        (([0, 2, 4, 6, 8] : List ℕ).filterMap fun Lp =>
          if 10 ^ Lp ≤ v ∧ v < 10 ^ (Lp + 1) ∧ v < D ∧ a * 10 ^ Lp = v * D then
            some (a + D / 10 ^ Lp, a + D / 10 ^ Lp)
          else none)
    ∃ P ∈ opts, P.1 * 10 ^ Nat.log 10 p ≤ (p + 1) * D ∧ (p + 1) * D ≤ P.2 * 10 ^ Nat.log 10 p := by
  let rev := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun h f n => n % 10 * 10 ^ h + f (n / 10))
  have rz : ∀ n, rev 0 n = 0 := fun _ => rfl
  have rs : ∀ h n, rev (h + 1) n = n % 10 * 10 ^ h + rev h (n / 10) := fun _ _ => rfl
  let D := 10 ^ (d - 1)
  let v := p % 10 ^ d
  let a := rev d v
  have ha : a = rev d p := rev_mod rev rz rs d p
  by_cases hge : d - 1 ≤ Nat.log 10 p
  · refine ⟨(a, a + 1), List.mem_cons_self, ?_, ?_⟩
    · have hw := high_window rev rz rs hp.ne_zero hpp rfl (d - 1)
      rw [Nat.sub_add_cancel hd1, ← ha] at hw
      dsimp only [D]
      exact hw.1.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
    · have hw := high_window rev rz rs hp.ne_zero hpp rfl (d - 1)
      rw [Nat.sub_add_cancel hd1] at hw
      have hi := inc_window hge hw.2
      rw [← ha] at hi
      exact hi
  · push Not at hge
    let kp := Nat.log 10 p
    have hkp_lt : kp < d - 1 := hge
    have hpltD : p < D := (Nat.lt_pow_succ_log_self (by decide) p).trans_le
      (Nat.pow_le_pow_right (by decide : 0 < 10) (by omega))
    have hplt10d : p < 10 ^ d := hpltD.trans (Nat.pow_lt_pow_right (by decide) (by omega))
    have hv : v = p := Nat.mod_eq_of_lt hplt10d
    have hev : Even kp := prime_log_even hp (by omega) hpp
    obtain ⟨m, hm⟩ := hev
    have hkp_mem : kp ∈ ([0, 2, 4, 6, 8] : List ℕ) := by
      have : kp ≤ 8 := by omega
      have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> simp [hm]
    have hrev_sh : a = p * 10 ^ (d - 1 - kp) := ha.trans (rev_short_pal rev rz rs hp.ne_zero hpp (by omega))
    have ha_mul : a * 10 ^ kp = v * D := by
      rw [hv, hrev_sh, mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
    have hD_div : D / 10 ^ kp = 10 ^ (d - 1 - kp) := by
      unfold D
      have h1 : 10 ^ (d - 1) = 10 ^ (d - 1 - kp) * 10 ^ kp := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      rw [h1, Nat.mul_div_cancel _ (by positivity)]
    have hcond : 10 ^ kp ≤ v ∧ v < 10 ^ (kp + 1) ∧ v < D ∧ a * 10 ^ kp = v * D := by
      rw [hv]; exact ⟨Nat.pow_log_le_self 10 hp.ne_zero, Nat.lt_pow_succ_log_self (by decide) p, hpltD, by rw [← hv]; exact ha_mul⟩
    refine ⟨(a + D / 10 ^ kp, a + D / 10 ^ kp), List.mem_cons_of_mem _ ?_, ?_, ?_⟩
    · rw [List.mem_filterMap]
      refine ⟨kp, hkp_mem, ?_⟩
      change (if 10 ^ kp ≤ v ∧ v < 10 ^ (kp + 1) ∧ v < D ∧ a * 10 ^ kp = v * D then
        some (a + D / 10 ^ kp, a + D / 10 ^ kp) else none) = some _
      rw [if_pos hcond]
    · have heq : (a + D / 10 ^ kp) * 10 ^ kp = (p + 1) * D := by
        rw [add_mul, ha_mul, hv, hD_div, ← pow_add, Nat.sub_add_cancel (by omega)]; ring
      exact heq.le
    · have heq : (a + D / 10 ^ kp) * 10 ^ kp = (p + 1) * D := by
        rw [add_mul, ha_mul, hv, hD_div, ← pow_add, Nat.sub_add_cancel (by omega)]; ring
      exact heq.ge

private lemma pal_u1_opt {x d : ℕ} (hx : x.Prime) (hpx : Pal x) (hx1 : x % 10 = 1)
    (hbin : ∀ i, x / 10 ^ i % 10 ≤ 1) (hd1 : 1 ≤ d) (hd10 : d ≤ 10) :
    let rev := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun h f n => n % 10 * 10 ^ h + f (n / 10))
    let D := 10 ^ (d - 1)
    let v := x % 10 ^ d
    let a := rev d v
    let opts : List (ℕ × ℕ) :=
      (a, a + 1) ::
        (if 2 ≤ d ∧ v = 11 then [(12 * (D / 10), 12 * (D / 10))] else []) ++
        (if 3 ≤ d ∧ v = 101 then [(102 * (D / 100), 102 * (D / 100))] else []) ++
        (if d = 10 ∧ 10 ^ 8 ≤ v ∧ v < 10 ^ 9 ∧ a * 10 ^ 8 = v * 10 ^ 9 then [(a + 10, a + 10)] else [])
    ∃ X ∈ opts, X.1 * 10 ^ Nat.log 10 x ≤ (x + 1) * D ∧ (x + 1) * D ≤ X.2 * 10 ^ Nat.log 10 x := by
  let rev := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun h f n => n % 10 * 10 ^ h + f (n / 10))
  have rz : ∀ n, rev 0 n = 0 := fun _ => rfl
  have rs : ∀ h n, rev (h + 1) n = n % 10 * 10 ^ h + rev h (n / 10) := fun _ _ => rfl
  let D := 10 ^ (d - 1)
  let v := x % 10 ^ d
  let a := rev d v
  have ha : a = rev d x := rev_mod rev rz rs d x
  by_cases hge : d - 1 ≤ Nat.log 10 x
  · refine ⟨(a, a + 1), ?_, ?_, ?_⟩
    · simp only [List.mem_append, List.mem_cons]; left; left; left; rfl
    · have hw := high_window rev rz rs hx.ne_zero hpx rfl (d - 1)
      rw [Nat.sub_add_cancel hd1, ← ha] at hw
      dsimp only [D]
      exact hw.1.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
    · have hw := high_window rev rz rs hx.ne_zero hpx rfl (d - 1)
      rw [Nat.sub_add_cancel hd1] at hw
      have hi := inc_window hge hw.2
      rw [← ha] at hi
      exact hi
  · push Not at hge
    have hxltD : x < D := (Nat.lt_pow_succ_log_self (by decide) x).trans_le
      (Nat.pow_le_pow_right (by decide : 0 < 10) (by omega))
    have hv : v = x := Nat.mod_eq_of_lt (hxltD.trans (Nat.pow_lt_pow_right (by decide) (by omega)))
    by_cases h11 : x = 11
    · have hkx : Nat.log 10 x = 1 := by rw [h11]; exact Nat.log_eq_of_pow_le_of_lt_pow (by decide) (by decide)
      have hd2 : 2 ≤ d := by omega
      have hD10 : 10 * (D / 10) = D := by
        unfold D; have : 10 ^ (d - 1) = 10 * 10 ^ (d - 2) := by
          calc 10 ^ (d - 1) = 10 ^ ((d - 2) + 1) := by congr 1; omega
            _ = 10 * 10 ^ (d - 2) := by rw [pow_succ']
        rw [this, Nat.mul_div_cancel_left _ (by decide)]
      refine ⟨(12 * (D / 10), 12 * (D / 10)), ?_, ?_, ?_⟩
      · have hc : 2 ≤ d ∧ v = 11 := ⟨hd2, hv.trans h11⟩
        simp only [List.mem_append, List.mem_cons]
        left; left; right; rw [if_pos hc]; exact List.mem_cons_self
      · dsimp only [D] at hD10 ⊢; rw [hkx, pow_one, h11]; linarith only [hD10]
      · dsimp only [D] at hD10 ⊢; rw [hkx, pow_one, h11]; linarith only [hD10]
    · by_cases h101 : x = 101
      · have hkx : Nat.log 10 x = 2 := by rw [h101]; exact Nat.log_eq_of_pow_le_of_lt_pow (by decide) (by decide)
        have hd3 : 3 ≤ d := by omega
        have hD100 : 100 * (D / 100) = D := by
          unfold D
          have : 10 ^ (d - 1) = 100 * 10 ^ (d - 3) := by
            calc 10 ^ (d - 1) = 10 ^ (2 + (d - 3)) := by congr 1; omega
              _ = 10 ^ 2 * 10 ^ (d - 3) := pow_add 10 2 (d - 3)
              _ = 100 * 10 ^ (d - 3) := by norm_num
          rw [this, Nat.mul_div_cancel_left _ (by decide)]
        refine ⟨(102 * (D / 100), 102 * (D / 100)), ?_, ?_, ?_⟩
        · have hc : 3 ≤ d ∧ v = 101 := ⟨hd3, hv.trans h101⟩
          simp only [List.mem_append, List.mem_cons]
          left; right; rw [if_pos hc]; exact List.mem_cons_self
        · dsimp only [D] at hD100 ⊢; rw [hkx, h101]; norm_num; linarith only [hD100]
        · dsimp only [D] at hD100 ⊢; rw [hkx, h101]; norm_num; linarith only [hD100]
      · have hge8 : 10 ^ 8 ≤ x := no_mid_bin_prime hx hpx hx1 hbin h11 h101
        have hkx8 : 8 ≤ Nat.log 10 x := Nat.le_log_of_pow_le (by decide) hge8
        have hd10eq : d = 10 := by omega
        have hkx : Nat.log 10 x = 8 := by omega
        have hxlt9 : x < 10 ^ 9 := by dsimp only [D] at hxltD; rw [hd10eq] at hxltD; exact hxltD
        have hrev_sh : a = x * 10 := by
          have := ha.trans (rev_short_pal rev rz rs hx.ne_zero hpx (by omega))
          rw [hd10eq, hkx] at this; simpa using this
        have ha_mul : a * 10 ^ 8 = v * 10 ^ 9 := by rw [hv, hrev_sh]; ring
        refine ⟨(a + 10, a + 10), ?_, ?_, ?_⟩
        · have hc : d = 10 ∧ 10 ^ 8 ≤ v ∧ v < 10 ^ 9 ∧ a * 10 ^ 8 = v * 10 ^ 9 :=
            ⟨hd10eq, hv ▸ hge8, hv ▸ hxlt9, ha_mul⟩
          simp only [List.mem_append, List.mem_cons]
          right; rw [if_pos hc]; exact List.mem_cons_self
        · dsimp only [D]; rw [hkx, hrev_sh, hd10eq]; norm_num; omega
        · dsimp only [D]; rw [hkx, hrev_sh, hd10eq]; norm_num; omega

-- Universal p%10 = 7 structure & depth-1 mantissa exclusion (kills 64.34% of all r):
private lemma p7_structure {S : Finset ℕ} {p : ℕ} (hcard : 3 ≤ S.card)
    (hS : ∀ x ∈ S, Nat.Prime x ∧ x % 10 = 1) (hp : p.Prime) (hp7 : p % 10 = 7)
    (hlen : 2 ^ S.card ≤ Nat.log 10 (∏ x ∈ S, x) + 1)
    (hbin : ∀ i, (∏ x ∈ S, x) / 10 ^ i % 10 ≤ 1)
    (hpal : ∀ d ∈ ((∏ x ∈ S, x) * p).divisors, Pal d)
    (hMpal : Pal ((∏ x ∈ S, (x + 1) / 2) * ((p + 1) / 2))) :
    let u := ∏ x ∈ S, x
    let m := ∏ x ∈ S, (x + 1) / 2
    let M := m * ((p + 1) / 2)
    let v := 5 ^ (S.card + 1)
    let T := 10 ^ Nat.log 10 v
    (M % 10 = 4 ∨ M % 10 = 9) ∧
    (∀ i j : ℕ, u / 10 ^ i % 10 = 1 → u / 10 ^ (i + j) % 10 = 1 → 0 < j → p / 10 ^ j % 10 ≤ 2) ∧
    (M % 10 = 4 → 5000 * T < 1226 * v ∧ 7 * v < 50 * T) ∧
    (M % 10 = 9 → u % 100 = 1 ∧ p % 20 = 17 ∧ 1125 * T < 1022 * v ∧ 7 * v < 10 * T) := by
  let u := ∏ x ∈ S, x
  let m := ∏ x ∈ S, (x + 1) / 2
  let M := m * ((p + 1) / 2)
  let r := S.card
  let v := 5 ^ (r + 1)
  let L := Nat.log 10 v
  let T := 10 ^ L
  let K := Nat.log 10 u
  let kp := Nat.log 10 p
  have hu_ne : u ≠ 0 := (prod_pos_of_primes (fun x hx => (hS x hx).1)).ne'
  have hpu : Pal u := pal_of_subset_prod hS hp hpal Subset.rfl
  have hpp : Pal p := by
    have := pal_of_subset_mul_p hS hp hpal (Finset.empty_subset S); simpa using this
  have hpup : Pal (u * p) := pal_of_subset_mul_p hS hp hpal Subset.rfl
  have hu1 : u % 10 = 1 := prod_mod10_one (fun x hx => (hS x hx).2)
  have hst := List.all_eq_true.mp states5_props _ (mem_states5 hS hp hbin hpal)
  rw [decide_eq_true_eq] at hst
  dsimp only at hst
  have hm10 : m % 10 = 1 ∨ m % 10 = 6 := by
    rcases hst.1 with h1 | h11
    · have := (hst.2.1 h1).2.1; left; omega
    · have := (hst.2.2 h11).1; right; omega
  have hM49 : M % 10 = 4 ∨ M % 10 = 9 := by
    have hph : ((p + 1) / 2) % 10 = 4 ∨ ((p + 1) / 2) % 10 = 9 := by omega
    unfold M; rw [Nat.mul_mod]
    rcases hm10 with h1 | h1 <;> rcases hph with h4 | h4 <;> rw [h1, h4] <;> decide
  have hcap : ∀ i j : ℕ, u / 10 ^ i % 10 = 1 → u / 10 ^ (i + j) % 10 = 1 → 0 < j →
      p / 10 ^ j % 10 ≤ 2 := by
    intro i j hui huij hj
    have h2 := two_terms_le_mul (i := i) hu_ne hp.ne_zero hpu hpp hpup (by rw [hu1, hp7]; decide) hj
    rw [hui, huij, hp7] at h2
    have hlt := Nat.mod_lt (u * p / 10 ^ (i + j)) (by decide : 0 < 10)
    omega
  change 2 ^ r ≤ K + 1 at hlen
  have hr1_le_K : r + 1 ≤ K := by
    have h2r : r + 2 ≤ 2 ^ r := by
      have : ∀ k, k + 5 ≤ 2 ^ (k + 3) := by
        intro k; induction k with
        | zero => decide
        | succ k ih => rw [show k + 1 + 3 = (k + 3) + 1 by omega, pow_succ]; omega
      have := this (r - 3)
      rw [show r - 3 + 3 = r by omega] at this; omega
    omega
  have hpowK : 10 ^ K = 10 ^ (r + 1) * 10 ^ (K - (r + 1)) := by
    rw [← pow_add, Nat.add_sub_cancel' hr1_le_K]
  have h10M : 10 ^ (r + 1) * M = v * (p + 1) * (∏ x ∈ S, (x + 1)) := by
    have h1 := ten_pow_mul_m hS
    have h2 : 2 * ((p + 1) / 2) = p + 1 := by omega
    unfold M m r v
    calc
      10 ^ (S.card + 1) * ((∏ x ∈ S, (x + 1) / 2) * ((p + 1) / 2))
          = 5 * (10 ^ S.card * ∏ x ∈ S, (x + 1) / 2) * (2 * ((p + 1) / 2)) := by rw [pow_succ]; ring
      _ = 5 * (5 ^ S.card * ∏ x ∈ S, (x + 1)) * (p + 1) := by rw [h1, h2]
      _ = 5 ^ (S.card + 1) * (p + 1) * (∏ x ∈ S, (x + 1)) := by rw [pow_succ]; ring
  have wp := pal_at_log hp.ne_zero hpp
  change _ ∧ (p % 10) * 10 ^ kp ≤ p ∧ p < (p % 10 + 1) * 10 ^ kp at wp
  rw [hp7] at wp
  have hp_lo : 7 * 10 ^ kp < p + 1 := by omega
  have hp_hi : p + 1 ≤ 8 * 10 ^ kp := by omega
  have hprod_lo : 10 ^ K ≤ ∏ x ∈ S, (x + 1) :=
    (Nat.pow_log_le_self 10 hu_ne).trans
      (Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.le_succ _))
  let E := 10 ^ (K - (r + 1)) * 10 ^ kp
  have hEpos : 0 < E := by unfold E; positivity
  have hMlo : 7 * v * E < M := by
    apply Nat.lt_of_mul_lt_mul_left (a := 10 ^ (r + 1))
    calc
      10 ^ (r + 1) * (7 * v * E) = v * (7 * 10 ^ kp) * 10 ^ K := by unfold E; rw [hpowK]; ring
      _ < v * (p + 1) * (∏ x ∈ S, (x + 1)) :=
            lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right
              (Nat.mul_lt_mul_of_pos_left hp_lo (by unfold v; positivity)) (by positivity))
              (Nat.mul_le_mul_left _ hprod_lo)
      _ = 10 ^ (r + 1) * M := h10M.symm
  have hvlo : T ≤ v := Nat.pow_log_le_self 10 (by unfold v; positivity)
  have hvhi : v < 10 * T := by
    have := Nat.lt_pow_succ_log_self (by decide : 1 < 10) v
    simpa [T, L, pow_succ, Nat.mul_comm] using this
  have hpowE : 10 ^ (L + (K - (r + 1)) + kp) = T * E := by
    unfold T E; rw [pow_add, pow_add, mul_assoc]
  have hMge1 : 10 ^ (L + (K - (r + 1)) + kp) ≤ M := by
    rw [hpowE]; nlinarith only [hMlo, hvlo, hEpos]
  have hsharp := (prod_inc_sharp hS hp hbin hpal).2
  have hub := binary_u_upper hu_ne hpu hu1 hbin
  dsimp only at hub
  refine ⟨hM49, hcap, ?_, ?_⟩
  · intro hM4
    have hsharp' : 11 * 101 * 99999998 * (∏ x ∈ S, (x + 1)) ≤ 12 * 102 * 100000000 * u := by
      change _ ≤ _ * u at hsharp
      by_cases h11 : 11 ∈ S <;> by_cases h101 : 101 ∈ S <;>
        (simp only [h11, h101, ↓reduceIte, one_mul, mul_one] at hsharp; norm_num at hsharp; nlinarith only [hsharp])
    have hprod_hi : 1000 * (∏ x ∈ S, (x + 1)) < 1226 * 10 ^ K := by
      have hpos : 0 < 10 ^ K := by positivity
      nlinarith only [hsharp', hub.1, hpos]
    have hMhi : 125 * M < 1226 * v * E := by
      apply Nat.lt_of_mul_lt_mul_left (a := 8 * 10 ^ (r + 1))
      calc
        8 * 10 ^ (r + 1) * (125 * M) = 1000 * (10 ^ (r + 1) * M) := by ring
        _ = 1000 * (v * (p + 1) * (∏ x ∈ S, (x + 1))) := by rw [h10M]
        _ ≤ 1000 * (v * (8 * 10 ^ kp) * (∏ x ∈ S, (x + 1))) :=
              Nat.mul_le_mul_left 1000 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left v hp_hi))
        _ = 8 * v * 10 ^ kp * (1000 * ∏ x ∈ S, (x + 1)) := by ring
        _ < 8 * v * 10 ^ kp * (1226 * 10 ^ K) := Nat.mul_lt_mul_of_pos_left hprod_hi (by unfold v; positivity)
        _ = 8 * 10 ^ (r + 1) * (1226 * v * E) := by unfold E; rw [hpowK]; ring
    have hMlt100 : M < 100 * 10 ^ (L + (K - (r + 1)) + kp) := by
      rw [hpowE]; nlinarith only [hMhi, hvhi, hEpos]
    have hw := pal_two_windows hMpal hMge1 hMlt100
    change (_ ∧ _ ≤ M ∧ M < _) ∨ (_ ∧ _ ≤ M ∧ M < _) at hw
    rw [hM4, hpowE] at hw
    rcases hw with w | w
    · exfalso; nlinarith only [hMlo, w.2.2, hvlo, hEpos]
    · constructor
      · have : 5000 * T * E < 1226 * v * E := by linarith only [w.2.1, hMhi]
        exact Nat.lt_of_mul_lt_mul_right this
      · have : 7 * v * E < 50 * T * E := by linarith only [hMlo, w.2.2]
        exact Nat.lt_of_mul_lt_mul_right this
  · intro hM9
    have hm1 : m % 10 = 1 := by
      have h1 : (m * ((p + 1) / 2)) % 10 = 9 := hM9
      rw [Nat.mul_mod] at h1
      rcases hm10 with h | h <;> rw [h] at h1 <;> omega
    have hu100 : u % 100 = 1 := by
      rcases hst.1 with h1 | h11
      · omega
      · have := (hst.2.2 h11).1; omega
    have hno11 : 11 ∉ S := by
      have := (hst.2.1 (by omega)).1; intro hm; simp [hm] at this
    have hp20 : p % 20 = 17 := by
      have h1 : (m * ((p + 1) / 2)) % 10 = 9 := hM9
      rw [Nat.mul_mod, hm1, one_mul, Nat.mod_mod] at h1
      omega
    have hsharp' : 101 * 99999998 * (∏ x ∈ S, (x + 1)) ≤ 102 * 100000000 * u := by
      change _ ≤ _ * u at hsharp
      by_cases h101 : 101 ∈ S <;>
        (simp only [hno11, h101, ↓reduceIte, one_mul, mul_one] at hsharp; norm_num at hsharp; nlinarith only [hsharp])
    have hu90 : 90 * u < 91 * 10 ^ K := hub.2.1 hu100 (by omega)
    have hprod_hi : 1000 * (∏ x ∈ S, (x + 1)) < 1022 * 10 ^ K := by
      have hpos : 0 < 10 ^ K := by positivity
      nlinarith only [hsharp', hu90, hpos]
    have hMhi : 125 * M < 1022 * v * E := by
      apply Nat.lt_of_mul_lt_mul_left (a := 8 * 10 ^ (r + 1))
      calc
        8 * 10 ^ (r + 1) * (125 * M) = 1000 * (10 ^ (r + 1) * M) := by ring
        _ = 1000 * (v * (p + 1) * (∏ x ∈ S, (x + 1))) := by rw [h10M]
        _ ≤ 1000 * (v * (8 * 10 ^ kp) * (∏ x ∈ S, (x + 1))) :=
              Nat.mul_le_mul_left 1000 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left v hp_hi))
        _ = 8 * v * 10 ^ kp * (1000 * ∏ x ∈ S, (x + 1)) := by ring
        _ < 8 * v * 10 ^ kp * (1022 * 10 ^ K) := Nat.mul_lt_mul_of_pos_left hprod_hi (by unfold v; positivity)
        _ = 8 * 10 ^ (r + 1) * (1022 * v * E) := by unfold E; rw [hpowK]; ring
    have hMlt100 : M < 100 * 10 ^ (L + (K - (r + 1)) + kp) := by
      rw [hpowE]; nlinarith only [hMhi, hvhi, hEpos]
    have hw := pal_two_windows hMpal hMge1 hMlt100
    change (_ ∧ _ ≤ M ∧ M < _) ∨ (_ ∧ _ ≤ M ∧ M < _) at hw
    rw [hM9, hpowE] at hw
    rcases hw with w | w
    · refine ⟨hu100, hp20, ?_, ?_⟩
      · have : 1125 * T * E < 1022 * v * E := by linarith only [w.2.1, hMhi]
        exact Nat.lt_of_mul_lt_mul_right this
      · have : 7 * v * E < 10 * T * E := by linarith only [hMlo, w.2.2]
        exact Nat.lt_of_mul_lt_mul_right this
    · exfalso; nlinarith only [w.2.1, hMhi, hvhi, hEpos]

-- Project 41 states5 to 18 states4 (for r = 10, p % 10 = 7):
private lemma mem_states4 {S : Finset ℕ} {p : ℕ}
    (hS : ∀ x ∈ S, Nat.Prime x ∧ x % 10 = 1) (hp : p.Prime)
    (hbin : ∀ i, (∏ x ∈ S, x) / 10 ^ i % 10 ≤ 1)
    (hpal : ∀ d ∈ ((∏ x ∈ S, x) * p).divisors, Pal d) :
    ((∏ x ∈ S, x) % 10000, (∏ x ∈ S, (x + 1) / 2) % 5000,
      decide (11 ∈ S), decide (101 ∈ S)) ∈
    ([(1, 1, false, false), (11, 6, false, false), (11, 6, true, false),
      (101, 51, false, false), (101, 51, false, true), (111, 56, false, false),
      (1001, 501, false, false), (1011, 506, false, false), (1011, 3006, false, false),
      (1011, 3006, true, false), (1101, 551, false, false), (1101, 551, false, true),
      (1111, 306, false, false), (1111, 306, false, true), (1111, 306, true, false),
      (1111, 306, true, true), (1111, 556, false, false), (1111, 3056, false, false)] :
      List (ℕ × ℕ × Bool × Bool)) := by
  have hproj :
      ([(1, 1, false, false), (11, 6, false, false), (11, 6, true, false),
        (101, 51, false, false), (101, 51, false, true), (111, 56, false, false),
        (1001, 501, false, false), (1011, 506, false, false), (1101, 551, false, false),
        (1101, 25551, false, false), (1101, 25551, false, true), (1111, 306, false, false),
        (1111, 306, false, true), (1111, 306, true, false), (1111, 306, true, true),
        (1111, 556, false, false), (10001, 5001, false, false), (10011, 5006, false, false),
        (10011, 30006, false, false), (10011, 30006, true, false), (10101, 5051, false, false),
        (10101, 5051, false, true), (10111, 5056, false, false), (10111, 30056, false, false),
        (11001, 5501, false, false), (11011, 3006, false, false), (11011, 3006, true, false),
        (11011, 5506, false, false), (11011, 30506, false, false), (11101, 5551, false, false),
        (11101, 30551, false, false), (11101, 30551, false, true), (11111, 5306, false, false),
        (11111, 5306, false, true), (11111, 5556, false, false), (11111, 28056, false, false),
        (11111, 30306, false, false), (11111, 30306, false, true), (11111, 30306, true, false),
        (11111, 30306, true, true), (11111, 30556, false, false)] : List (ℕ × ℕ × Bool × Bool)).all
      (fun st => decide ((st.1 % 10000, st.2.1 % 5000, st.2.2.1, st.2.2.2) ∈
        ([(1, 1, false, false), (11, 6, false, false), (11, 6, true, false),
          (101, 51, false, false), (101, 51, false, true), (111, 56, false, false),
          (1001, 501, false, false), (1011, 506, false, false), (1011, 3006, false, false),
          (1011, 3006, true, false), (1101, 551, false, false), (1101, 551, false, true),
          (1111, 306, false, false), (1111, 306, false, true), (1111, 306, true, false),
          (1111, 306, true, true), (1111, 556, false, false), (1111, 3056, false, false)] :
          List (ℕ × ℕ × Bool × Bool)))) = true := by decide +kernel
  have h := List.all_eq_true.mp hproj _ (mem_states5 hS hp hbin hpal)
  rw [decide_eq_true_eq] at h
  have hu : (∏ x ∈ S, x) % 100000 % 10000 = (∏ x ∈ S, x) % 10000 :=
    Nat.mod_mod_of_dvd _ (by decide)
  have hm : (∏ x ∈ S, (x + 1) / 2) % 50000 % 5000 = (∏ x ∈ S, (x + 1) / 2) % 5000 :=
    Nat.mod_mod_of_dvd _ (by decide)
  simpa only [hu, hm] using h

-- Helper: digit extraction commutes with mod 10^d for k < d
private lemma digit_mod_pow (n d k : ℕ) (hk : k < d) :
    (n % 10 ^ d) / 10 ^ k % 10 = n / 10 ^ k % 10 := by
  have hd : 10 ^ (k + 1) ∣ 10 ^ d := Nat.pow_dvd_pow 10 hk
  have h1 : (n % 10 ^ (k + 1)) / 10 ^ k = n / 10 ^ k % 10 := by
    rw [pow_succ', Nat.mod_mul_left_div_self]
  have h2 : ((n % 10 ^ d) % 10 ^ (k + 1)) / 10 ^ k = (n % 10 ^ d) / 10 ^ k % 10 := by
    rw [pow_succ', Nat.mod_mul_left_div_self]
  rw [← h2, Nat.mod_mod_of_dvd n hd, h1]

-- Helper: half mod (5 * 10^(d-1)) depends only on mod 10^d for odd n
private lemma half_mod_five_pow {n d : ℕ} (hd : 1 ≤ d) (hodd : n % 2 = 1) :
    ((n + 1) / 2) % (5 * 10 ^ (d - 1)) = ((n % 10 ^ d + 1) / 2) % (5 * 10 ^ (d - 1)) := by
  have h10 : 10 ^ d = 2 * (5 * 10 ^ (d - 1)) := by
    calc 10 ^ d = 10 * 10 ^ (d - 1) := by rw [← pow_succ', Nat.sub_add_cancel hd]
      _ = 2 * (5 * 10 ^ (d - 1)) := by ring
  have hdiv : n = n % 10 ^ d + 2 * (5 * 10 ^ (d - 1)) * (n / 10 ^ d) := by
    rw [← h10]; exact (Nat.mod_add_div n (10 ^ d)).symm
  have hhalf : (n + 1) / 2 = (n % 10 ^ d + 1) / 2 + (5 * 10 ^ (d - 1)) * (n / 10 ^ d) := by
    have he1 : 2 * ((n + 1) / 2) = n + 1 := by omega
    have he2 : 2 * ((n % 10 ^ d + 1) / 2) = n % 10 ^ d + 1 := by
      have : (n % 10 ^ d) % 2 = 1 := by
        have h2d : 2 ∣ 10 ^ d := by rw [h10]; exact dvd_mul_right 2 _
        rw [Nat.mod_mod_of_dvd n h2d]; exact hodd
      omega
    linarith only [hdiv, he1, he2]
  rw [hhalf, Nat.add_mul_mod_self_left]

-- Eliminate r = 10, p % 10 = 7 at depth 4 via 3-level table (18 -> 35 -> 5 -> 0):
private lemma p7_no_r10 {S : Finset ℕ} {p : ℕ} (hr10 : S.card = 10)
    (hS : ∀ x ∈ S, Nat.Prime x ∧ x % 10 = 1) (hp : p.Prime) (hp7 : p % 10 = 7)
    (hlen : 2 ^ S.card ≤ Nat.log 10 (∏ x ∈ S, x) + 1)
    (hbin : ∀ i, (∏ x ∈ S, x) / 10 ^ i % 10 ≤ 1)
    (hpal : ∀ d ∈ ((∏ x ∈ S, x) * p).divisors, Pal d)
    (hMpal : Pal ((∏ x ∈ S, (x + 1) / 2) * ((p + 1) / 2))) : False := by
  let u := ∏ x ∈ S, x
  let m := ∏ x ∈ S, (x + 1) / 2
  let M := m * ((p + 1) / 2)
  let K := Nat.log 10 u
  let kp := Nat.log 10 p
  have hu_ne : u ≠ 0 := (prod_pos_of_primes (fun x hx => (hS x hx).1)).ne'
  have hpu : Pal u := pal_of_subset_prod hS hp hpal Subset.rfl
  have hpp : Pal p := by
    have := pal_of_subset_mul_p hS hp hpal (Finset.empty_subset S); simpa using this
  have hpup : Pal (u * p) := pal_of_subset_mul_p hS hp hpal Subset.rfl
  have hu1 : u % 10 = 1 := prod_mod10_one (fun x hx => (hS x hx).2)
  have hMne : M ≠ 0 := by
    have hm : 0 < m := Finset.prod_pos (fun x hx => by have := (hS x hx).1.two_le; omega)
    have hp1 : 0 < (p + 1) / 2 := by have := hp.two_le; omega
    unfold M; positivity
  have hM10 : M % 10 ≠ 0 := (pal_at_log hMne hMpal).1.ne'
  have hK11 : 11 ≤ K := by rw [hr10] at hlen; change 2 ^ 10 ≤ K + 1 at hlen; omega
  have h10M : 10 ^ 11 * M = 48828125 * (p + 1) * (∏ x ∈ S, (x + 1)) := by
    have h1 := ten_pow_mul_m hS
    rw [hr10] at h1
    have h2 : 2 * ((p + 1) / 2) = p + 1 := by omega
    unfold M m
    calc
      10 ^ 11 * ((∏ x ∈ S, (x + 1) / 2) * ((p + 1) / 2))
          = 5 * (10 ^ 10 * ∏ x ∈ S, (x + 1) / 2) * (2 * ((p + 1) / 2)) := by ring
      _ = 5 * (5 ^ 10 * ∏ x ∈ S, (x + 1)) * (p + 1) := by rw [h1, h2]
      _ = 48828125 * (p + 1) * (∏ x ∈ S, (x + 1)) := by ring
  have hsharp := prod_inc_sharp hS hp hbin hpal
  dsimp only at hsharp
  let fnum := (if decide (11 ∈ S) then 12 else 1) * (if decide (101 ∈ S) then 102 else 1)
  let fden := (if decide (11 ∈ S) then 11 else 1) * (if decide (101 ∈ S) then 101 else 1)
  have hf_lo : fnum * u ≤ fden * (∏ x ∈ S, (x + 1)) := by
    simpa only [fnum, fden, decide_eq_true_eq] using hsharp.1
  have hf_hi : fden * 1000000 * (∏ x ∈ S, (x + 1)) ≤ fnum * 1000001 * u := by
    have h' : fden * (10 ^ 8 - 2) * (∏ x ∈ S, (x + 1)) ≤ fnum * 10 ^ 8 * u := by
      simpa only [fnum, fden, decide_eq_true_eq] using hsharp.2
    have h1 : fden * (10 ^ 8 - 2) * 1000001 * (∏ x ∈ S, (x + 1)) ≤ fnum * 10 ^ 8 * 1000001 * u := by
      linarith only [Nat.mul_le_mul_right 1000001 h']
    have h2 : 1000000 * 10 ^ 8 ≤ (10 ^ 8 - 2) * 1000001 := by decide
    have h3 : fden * 1000000 * (∏ x ∈ S, (x + 1)) * 10 ^ 8 ≤ fnum * 1000001 * u * 10 ^ 8 := by
      calc fden * 1000000 * (∏ x ∈ S, (x + 1)) * 10 ^ 8
          = fden * (1000000 * 10 ^ 8) * (∏ x ∈ S, (x + 1)) := by ring
        _ ≤ fden * ((10 ^ 8 - 2) * 1000001) * (∏ x ∈ S, (x + 1)) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2)
        _ = fden * (10 ^ 8 - 2) * 1000001 * (∏ x ∈ S, (x + 1)) := by ring
        _ ≤ fnum * 10 ^ 8 * 1000001 * u := h1
        _ = fnum * 1000001 * u * 10 ^ 8 := by ring
    exact Nat.le_of_mul_le_mul_right h3 (by decide)
  -- Deduce Nat.log 10 M = K + kp - 3 (i.e. 10^(log M) = 10 * 10^(K + kp - 4))
  have hlogM : 10 ^ Nat.log 10 M = 10 * 10 ^ (K + kp - 4) := by
    have wp := pal_at_log hp.ne_zero hpp
    change _ ∧ (p % 10) * 10 ^ kp ≤ p ∧ p < (p % 10 + 1) * 10 ^ kp at wp
    rw [hp7] at wp
    have hprod_lo : 10 ^ K ≤ ∏ x ∈ S, (x + 1) :=
      (Nat.pow_log_le_self 10 hu_ne).trans
        (Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.le_succ _))
    have hprod_hi : ∏ x ∈ S, (x + 1) < 2 * 10 ^ K := by
      have hub := (binary_u_upper hu_ne hpu hu1 hbin).1
      have hfd : 1 ≤ fden := by unfold fden; split_ifs <;> decide
      have hfn : 10 * fnum ≤ 12 * fden := by unfold fnum fden; split_ifs <;> decide
      have h1 : 10 * fden * 1000000 * (∏ x ∈ S, (x + 1)) ≤ 12 * fden * 1000001 * u := by
        calc 10 * fden * 1000000 * (∏ x ∈ S, (x + 1))
            = 10 * (fden * 1000000 * (∏ x ∈ S, (x + 1))) := by ring
          _ ≤ 10 * (fnum * 1000001 * u) := Nat.mul_le_mul_left 10 hf_hi
          _ = (10 * fnum) * 1000001 * u := by ring
          _ ≤ (12 * fden) * 1000001 * u := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hfn)
          _ = 12 * fden * 1000001 * u := by ring
      have h2 : 10000000 * (∏ x ∈ S, (x + 1)) ≤ 12000012 * u :=
        Nat.le_of_mul_le_mul_left (by linarith only [h1]) (show 0 < fden by omega)
      have hpos : 0 < 10 ^ K := by positivity
      nlinarith only [h2, hub, hpos]
    have hpow11 : 10 ^ (K + kp) = 10 ^ 11 * 10 ^ (K + kp - 11) := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    have hpow3 : 10 ^ (K + kp - 3) = 10 ^ 8 * 10 ^ (K + kp - 11) := by
      calc 10 ^ (K + kp - 3) = 10 ^ (8 + (K + kp - 11)) := by congr 1; omega
        _ = 10 ^ 8 * 10 ^ (K + kp - 11) := pow_add 10 8 _
    have hMge : 10 ^ (K + kp - 3) ≤ M := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 10 ^ 11 by decide)
      calc
        10 ^ 11 * 10 ^ (K + kp - 3) = 10 ^ 8 * 10 ^ (K + kp) := by rw [hpow3, hpow11]; ring
        _ = 10 ^ 8 * (10 ^ kp * 10 ^ K) := by rw [pow_add, mul_comm (10 ^ K)]
        _ ≤ 48828125 * (7 * 10 ^ kp) * 10 ^ K := by
              have : 0 ≤ 10 ^ kp * 10 ^ K := Nat.zero_le _; nlinarith only [this]
        _ ≤ 48828125 * (p + 1) * (∏ x ∈ S, (x + 1)) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hprod_lo
        _ = 10 ^ 11 * M := h10M.symm
    have hMlt : M < 10 ^ (K + kp - 3 + 1) := by
      apply Nat.lt_of_mul_lt_mul_left (a := 10 ^ 11)
      calc
        10 ^ 11 * M = 48828125 * (p + 1) * (∏ x ∈ S, (x + 1)) := h10M
        _ < 48828125 * (8 * 10 ^ kp) * (2 * 10 ^ K) :=
              lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))
                (Nat.mul_lt_mul_of_pos_left hprod_hi (by positivity))
        _ < 10 ^ 9 * (10 ^ kp * 10 ^ K) := by
              have hpos : 0 < 10 ^ kp * 10 ^ K := by positivity
              nlinarith only [hpos]
        _ = 10 ^ 11 * 10 ^ (K + kp - 3 + 1) := by
              rw [pow_succ 10 (K + kp - 3), hpow3, mul_comm (10 ^ kp) (10 ^ K), ← pow_add, hpow11]; ring
    rw [Nat.log_eq_of_pow_le_of_lt_pow hMge hMlt]
    calc 10 ^ (K + kp - 3) = 10 ^ ((K + kp - 4) + 1) := by congr 1; omega
      _ = 10 * 10 ^ (K + kp - 4) := by rw [pow_succ, mul_comm]
  let rev := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun h f n => n % 10 * 10 ^ h + f (n / 10))
  have rz : ∀ n, rev 0 n = 0 := fun _ => rfl
  have rs : ∀ h n, rev (h + 1) n = n % 10 * 10 ^ h + rev h (n / 10) := fun _ _ => rfl
  let test_r10 := fun (d : ℕ) (st : ℕ × ℕ × Bool × Bool × ℕ) =>
    let u4 := st.1; let m4 := st.2.1; let f11 := st.2.2.1; let f101 := st.2.2.2.1; let pv := st.2.2.2.2
    let D := 10 ^ (d - 1)
    let mod := 5 * D
    let ud := u4 % (10 ^ d)
    let md := m4 % mod
    let conv_ok := (List.range d).all fun k =>
      ((List.range (k + 1)).foldl (fun acc i => acc + (ud / 10 ^ i % 10) * (pv / 10 ^ (k - i) % 10)) 0) ≤ 9
    let ru := rev d ud
    let fn := (if f11 then 12 else 1) * (if f101 then 102 else 1)
    let fd := (if f11 then 11 else 1) * (if f101 then 101 else 1)
    let rp := rev d pv
    let op : List (ℕ × ℕ) :=
      (rp, rp + 1) ::
        (([0, 2, 4, 6, 8] : List ℕ).filterMap fun Lp =>
          if 10 ^ Lp ≤ pv ∧ pv < 10 ^ (Lp + 1) ∧ pv < D ∧ rp * 10 ^ Lp = pv * D then
            some (rp + D / 10 ^ Lp, rp + D / 10 ^ Lp)
          else none)
    let Mbase := (md * (((pv + 1) / 2) % mod)) % mod
    conv_ok &&
      op.any fun P =>
        [Mbase, Mbase + mod].any fun Mend =>
          decide (Mend % 10 ≠ 0) &&
            let rM := rev d Mend
            decide (48828125 * ru * fn * P.1 < (rM + 1) * 10 * 10000000 * D * fd ∧
                    rM * 10 * 10000000000000 * D * fd < 48828125 * (ru + 1) * fn * 1000001 * P.2)
  have hstep (d : ℕ) (hd2 : 2 ≤ d) (hd4 : d ≤ 4)
      (prev curr : List (ℕ × ℕ × Bool × Bool × ℕ))
      (hprev : (u % 10000, m % 5000, decide (11 ∈ S), decide (101 ∈ S), p % 10 ^ (d - 1)) ∈ prev)
      (hcov : (prev.all fun st => (List.range 10).all fun dig =>
        let np := st.2.2.2.2 + dig * 10 ^ (d - 1)
        let nst := (st.1, st.2.1, st.2.2.1, st.2.2.2.1, np)
        !test_r10 d nst || decide (nst ∈ curr)) = true) :
      (u % 10000, m % 5000, decide (11 ∈ S), decide (101 ∈ S), p % 10 ^ d) ∈ curr := by
    let D := 10 ^ (d - 1)
    let mod := 5 * D
    have hdig_lt : p / D % 10 < 10 := Nat.mod_lt _ (by decide)
    have hlift : p % D + (p / D % 10) * D = p % 10 ^ d := by
      have h1 := lift_digit p D
      have h10 : 10 * D = 10 ^ d := by unfold D; rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      rw [h10] at h1; linarith only [h1]
    have hc1 := List.all_eq_true.mp hcov _ hprev
    have hc2 := List.all_eq_true.mp hc1 (p / D % 10) (List.mem_range.mpr hdig_lt)
    dsimp only [D] at hlift
    rw [hlift] at hc2
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc2
    rcases hc2 with hfalse | hmem
    · exfalso
      have htest : test_r10 d (u % 10000, m % 5000, decide (11 ∈ S), decide (101 ∈ S), p % 10 ^ d) = true := by
        unfold test_r10
        rw [Bool.and_eq_true]
        have hud : u % 10000 % 10 ^ d = u % 10 ^ d :=
          Nat.mod_mod_of_dvd u (by have h4 : 10000 = 10 ^ 4 := rfl; rw [h4]; exact Nat.pow_dvd_pow 10 hd4)
        have hmd : m % 5000 % mod = m % mod :=
          Nat.mod_mod_of_dvd m (by
            have : 5000 = 5 * 10 ^ 3 := by decide
            rw [this]; exact Nat.mul_dvd_mul_left 5 (Nat.pow_dvd_pow 10 (by omega)))
        constructor
        · rw [List.all_eq_true]
          intro k hk
          have hkd : k < d := List.mem_range.mp hk
          rw [decide_eq_true_eq, foldl_conv_eq, hud]
          have hsum_eq : (∑ e ∈ antidiagonal k, ((u % 10 ^ d) / 10 ^ e.1 % 10) * ((p % 10 ^ d) / 10 ^ e.2 % 10)) =
              ∑ e ∈ antidiagonal k, (u / 10 ^ e.1 % 10) * (p / 10 ^ e.2 % 10) := by
            refine Finset.sum_congr rfl (fun e he => ?_)
            have he' : e.1 + e.2 = k := by simpa using he
            rw [digit_mod_pow u d e.1 (by omega), digit_mod_pow p d e.2 (by omega)]
          rw [hsum_eq, carry_free_mul hu_ne hp.ne_zero hpu hpp hpup (by rw [hu1, hp7]; decide) k]
          have := Nat.mod_lt (u * p / 10 ^ k) (by decide : 0 < 10); omega
        · rw [hud, hmd, List.any_eq_true]
          obtain ⟨P, hPmem, hPlo, hPhi⟩ := pal_p7_opt (d := d) hp hpp hp7 (by omega) (by omega)
          refine ⟨P, hPmem, ?_⟩
          rw [List.any_eq_true]
          have hMmod : M % mod = (m % mod * (((p % 10 ^ d + 1) / 2) % mod)) % mod := by
            unfold M; rw [Nat.mul_mod, half_mod_five_pow (n := p) (d := d) (by omega) (by omega)]
          have hMend_mem : M % 10 ^ d ∈ [M % mod, M % mod + mod] := by
            have h10d : 10 ^ d = 2 * mod := by
              unfold mod D
              calc 10 ^ d = 10 * 10 ^ (d - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
                _ = 2 * (5 * 10 ^ (d - 1)) := by ring
            have hmod_eq : M % 10 ^ d % mod = M % mod := Nat.mod_mod_of_dvd M (by rw [h10d]; exact dvd_mul_left mod 2)
            have hlt := Nat.mod_lt M (show 0 < 10 ^ d by positivity)
            by_cases h : M % 10 ^ d < mod
            · exact List.mem_cons.mpr (Or.inl (by rw [← hmod_eq, Nat.mod_eq_of_lt h]))
            · refine List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl ?_)))
              have : M % 10 ^ d % mod = M % 10 ^ d - mod := by
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              omega
          refine ⟨M % 10 ^ d, hMmod ▸ hMend_mem, ?_⟩
          rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
          have hM10' : M % 10 ^ d % 10 ≠ 0 := by
            rw [Nat.mod_mod_of_dvd M (dvd_pow_self 10 (by omega))]; exact hM10
          refine ⟨hM10', ?_⟩
          have huw := high_window rev rz rs hu_ne hpu rfl (d - 1)
          rw [Nat.sub_add_cancel (by omega), ← rev_mod rev rz rs d u] at huw
          have hMw := high_window rev rz rs hMne hMpal rfl (d - 1)
          rw [Nat.sub_add_cancel (by omega), ← rev_mod rev rz rs d M, hlogM] at hMw
          have hpow11 : 10 ^ (K + kp) = 10 ^ 4 * 10 ^ (K + kp - 4) := by
            calc 10 ^ (K + kp) = 10 ^ (4 + (K + kp - 4)) := by congr 1; omega
              _ = 10 ^ 4 * 10 ^ (K + kp - 4) := pow_add 10 4 _
          have hpow_kk : 10 ^ K * 10 ^ kp = 10 ^ (K + kp) := (pow_add 10 K kp).symm
          constructor
          · apply Nat.lt_of_mul_lt_mul_right (a := 10 ^ (K + kp))
            have h1 : 48828125 * rev d (u % 10 ^ d) * fnum * P.1 * 10 ^ (K + kp) ≤
                fden * (10 ^ 11 * M) * D ^ 2 := by
              have ha := Nat.mul_le_mul_left fnum huw.1
              have hb := Nat.mul_le_mul_right D hf_lo
              have hc : fnum * (rev d (u % 10 ^ d) * 10 ^ K) ≤ fden * (∏ x ∈ S, (x + 1)) * D := by
                calc fnum * (rev d (u % 10 ^ d) * 10 ^ K) ≤ fnum * (u * D) := ha
                  _ = fnum * u * D := by ring
                  _ ≤ fden * (∏ x ∈ S, (x + 1)) * D := hb
              have hd := Nat.mul_le_mul hc hPlo
              calc
                48828125 * rev d (u % 10 ^ d) * fnum * P.1 * 10 ^ (K + kp)
                    = 48828125 * ((fnum * (rev d (u % 10 ^ d) * 10 ^ K)) * (P.1 * 10 ^ kp)) := by rw [← hpow_kk]; ring
                _ ≤ 48828125 * ((fden * (∏ x ∈ S, (x + 1)) * D) * ((p + 1) * D)) := Nat.mul_le_mul_left _ hd
                _ = fden * (48828125 * (p + 1) * (∏ x ∈ S, (x + 1))) * D ^ 2 := by ring
                _ = fden * (10 ^ 11 * M) * D ^ 2 := by rw [← h10M]
            have h2 : fden * (10 ^ 11 * M) * D ^ 2 <
                (rev d (M % 10 ^ d) + 1) * 10 * 10000000 * D * fden * 10 ^ (K + kp) := by
              have hfd : 0 < fden := by unfold fden; split_ifs <;> decide
              have hlt := Nat.mul_lt_mul_of_pos_left hMw.2 (show 0 < fden * 10 ^ 11 * D by positivity)
              calc
                fden * (10 ^ 11 * M) * D ^ 2 = fden * 10 ^ 11 * D * (M * D) := by ring
                _ < fden * 10 ^ 11 * D * ((rev d (M % 10 ^ d) + 1) * (10 * 10 ^ (K + kp - 4))) := hlt
                _ = (rev d (M % 10 ^ d) + 1) * 10 * 10000000 * D * fden * (10 ^ 4 * 10 ^ (K + kp - 4)) := by ring
                _ = (rev d (M % 10 ^ d) + 1) * 10 * 10000000 * D * fden * 10 ^ (K + kp) := by rw [← hpow11]
            exact h1.trans_lt h2
          · apply Nat.lt_of_mul_lt_mul_right (a := 10 ^ (K + kp))
            have h1 : rev d (M % 10 ^ d) * 10 * 10000000000000 * D * fden * 10 ^ (K + kp) ≤
                fden * 1000000 * (10 ^ 11 * M) * D ^ 2 := by
              have hle := Nat.mul_le_mul_left (fden * 1000000 * 10 ^ 11 * D) hMw.1
              calc
                rev d (M % 10 ^ d) * 10 * 10000000000000 * D * fden * 10 ^ (K + kp)
                    = fden * 1000000 * 10 ^ 11 * D * (rev d (M % 10 ^ d) * (10 * 10 ^ (K + kp - 4))) := by
                          rw [hpow11]; ring
                _ ≤ fden * 1000000 * 10 ^ 11 * D * (M * D) := hle
                _ = fden * 1000000 * (10 ^ 11 * M) * D ^ 2 := by ring
            have h2 : fden * 1000000 * (10 ^ 11 * M) * D ^ 2 <
                48828125 * (rev d (u % 10 ^ d) + 1) * fnum * 1000001 * P.2 * 10 ^ (K + kp) := by
              have hfn : 0 < fnum := by unfold fnum; split_ifs <;> decide
              have hlt_u := Nat.mul_lt_mul_of_pos_left huw.2 (show 0 < fnum * 1000001 by positivity)
              have hu_bound : fden * 1000000 * (∏ x ∈ S, (x + 1)) * D <
                  fnum * 1000001 * ((rev d (u % 10 ^ d) + 1) * 10 ^ K) :=
                lt_of_le_of_lt (Nat.mul_le_mul_right D hf_hi) (by
                  calc fnum * 1000001 * u * D = fnum * 1000001 * (u * D) := by ring
                    _ < fnum * 1000001 * ((rev d (u % 10 ^ d) + 1) * 10 ^ K) := hlt_u)
              have hp_pos : 0 < (p + 1) * D := by positivity
              have hmul : (fden * 1000000 * (∏ x ∈ S, (x + 1)) * D) * ((p + 1) * D) <
                  (fnum * 1000001 * ((rev d (u % 10 ^ d) + 1) * 10 ^ K)) * (P.2 * 10 ^ kp) :=
                lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hu_bound hp_pos)
                  (Nat.mul_le_mul_left _ hPhi)
              calc
                fden * 1000000 * (10 ^ 11 * M) * D ^ 2
                    = 48828125 * ((fden * 1000000 * (∏ x ∈ S, (x + 1)) * D) * ((p + 1) * D)) := by rw [h10M]; ring
                _ < 48828125 * ((fnum * 1000001 * ((rev d (u % 10 ^ d) + 1) * 10 ^ K)) * (P.2 * 10 ^ kp)) :=
                      Nat.mul_lt_mul_of_pos_left hmul (by decide)
                _ = 48828125 * (rev d (u % 10 ^ d) + 1) * fnum * 1000001 * P.2 * 10 ^ (K + kp) := by
                      rw [← hpow_kk]; ring
            exact h1.trans_lt h2
      rw [htest] at hfalse; exact Bool.noConfusion hfalse
    · exact hmem
  let L1 : List (ℕ × ℕ × Bool × Bool × ℕ) :=
    [(1, 1, false, false, 7), (11, 6, false, false, 7), (11, 6, true, false, 7),
     (101, 51, false, false, 7), (101, 51, false, true, 7), (111, 56, false, false, 7),
     (1001, 501, false, false, 7), (1011, 506, false, false, 7), (1011, 3006, false, false, 7),
     (1011, 3006, true, false, 7), (1101, 551, false, false, 7), (1101, 551, false, true, 7),
     (1111, 306, false, false, 7), (1111, 306, false, true, 7), (1111, 306, true, false, 7),
     (1111, 306, true, true, 7), (1111, 556, false, false, 7), (1111, 3056, false, false, 7)]
  let L2 : List (ℕ × ℕ × Bool × Bool × ℕ) :=
    [(1, 1, false, false, 7), (11, 6, false, false, 7), (11, 6, false, false, 17),
     (11, 6, true, false, 7), (11, 6, true, false, 17), (11, 6, true, false, 27),
     (101, 51, false, false, 7), (101, 51, false, true, 7), (111, 56, false, false, 7),
     (111, 56, false, false, 17), (1001, 501, false, false, 7), (1011, 506, false, false, 7),
     (1011, 506, false, false, 17), (1011, 3006, false, false, 7), (1011, 3006, false, false, 17),
     (1011, 3006, true, false, 7), (1011, 3006, true, false, 17), (1011, 3006, true, false, 27),
     (1101, 551, false, false, 7), (1101, 551, false, true, 7), (1111, 306, false, false, 7),
     (1111, 306, false, false, 17), (1111, 306, false, true, 7), (1111, 306, false, true, 17),
     (1111, 306, false, true, 27), (1111, 306, true, false, 7), (1111, 306, true, false, 17),
     (1111, 306, true, false, 27), (1111, 306, true, true, 7), (1111, 306, true, true, 17),
     (1111, 306, true, true, 27), (1111, 556, false, false, 7), (1111, 556, false, false, 17),
     (1111, 3056, false, false, 7), (1111, 3056, false, false, 17)]
  let L3 : List (ℕ × ℕ × Bool × Bool × ℕ) :=
    [(101, 51, false, true, 7), (1101, 551, false, true, 7), (1111, 306, true, true, 7),
     (1111, 306, true, true, 107), (1111, 306, true, true, 207)]
  have h1 : (u % 10000, m % 5000, decide (11 ∈ S), decide (101 ∈ S), p % 10 ^ 1) ∈ L1 := by
    have h4 := List.mem_map_of_mem (f := fun st : ℕ × ℕ × Bool × Bool => (st.1, st.2.1, st.2.2.1, st.2.2.2, 7))
      (mem_states4 hS hp hbin hpal)
    rw [pow_one, hp7]
    exact h4
  have hcov2 : (L1.all fun st => (List.range 10).all fun dig =>
      let np := st.2.2.2.2 + dig * 10 ^ (2 - 1)
      let nst := (st.1, st.2.1, st.2.2.1, st.2.2.2.1, np)
      !test_r10 2 nst || decide (nst ∈ L2)) = true := by decide +kernel
  have h2 := hstep 2 (by decide) (by decide) L1 L2 h1 hcov2
  have hcov3 : (L2.all fun st => (List.range 10).all fun dig =>
      let np := st.2.2.2.2 + dig * 10 ^ (3 - 1)
      let nst := (st.1, st.2.1, st.2.2.1, st.2.2.2.1, np)
      !test_r10 3 nst || decide (nst ∈ L3)) = true := by decide +kernel
  have h3 := hstep 3 (by decide) (by decide) L2 L3 h2 hcov3
  have hcov4 : (L3.all fun st => (List.range 10).all fun dig =>
      let np := st.2.2.2.2 + dig * 10 ^ (4 - 1)
      let nst := (st.1, st.2.1, st.2.2.1, st.2.2.2.1, np)
      !test_r10 4 nst || decide (nst ∈ ([] : List (ℕ × ℕ × Bool × Bool × ℕ)))) = true := by decide +kernel
  have h4 := hstep 4 (by decide) (by decide) L3 [] h3 hcov4
  exact List.not_mem_nil h4

-- Standalone r=3 coverage lemmas (fast kernel checks, zero heartbeat pressure on p7_no_r3):
private lemma r3_cov (d : ℕ) (prev curr : List (ℕ × ℕ × ℕ × ℕ))
    (h : (prev.all fun t =>
      let D := 10 ^ (d - 1)
      let mod := 5 * D
      let D3_16 := 16 * D ^ 3
      let rev : ℕ → ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
        (fun h f n => n % 10 * 10 ^ h + f (n / 10))
      ([(t.1, t.2.1, t.2.2.1), (t.1 + D, t.2.1, t.2.2.1),
        (t.1, t.2.1 + D, t.2.2.1), (t.1, t.2.1, t.2.2.1 + D)] : List (ℕ × ℕ × ℕ)).all fun xyz =>
        let xv := xyz.1; let yv := xyz.2.1; let zv := xyz.2.2
        let xyv := (xv * yv) % (10 ^ d)
        let uv := (xyv * zv) % (10 ^ d)
        let c1 := (List.range d).all fun k =>
          ((List.range (k + 1)).foldl (fun acc i => acc + (xv / 10 ^ i % 10) * (yv / 10 ^ (k - i) % 10)) 0) ≤ 1
        let c2 := (List.range d).all fun k =>
          ((List.range (k + 1)).foldl (fun acc i => acc + (xyv / 10 ^ i % 10) * (zv / 10 ^ (k - i) % 10)) 0) ≤ 1
        let ord := Nat.ble (rev d xv) (rev d yv) && Nat.ble (rev d yv) (rev d zv)
        !(c1 && c2 && ord) ||
          let optU := fun v : ℕ =>
            let a := rev d v
            (a, a + 1) ::
              (if 2 ≤ d ∧ v = 11 then [(12 * (D / 10), 12 * (D / 10))] else []) ++
              (if 3 ≤ d ∧ v = 101 then [(102 * (D / 100), 102 * (D / 100))] else []) ++
              (if d = 10 ∧ 10 ^ 8 ≤ v ∧ v < 10 ^ 9 ∧ a * 10 ^ 8 = v * 10 ^ 9 then [(a + 10, a + 10)] else [])
          let ox := optU xv; let oy := optU yv; let oz := optU zv
          let mxyz := (((xv + 1) / 2) * ((yv + 1) / 2) * ((zv + 1) / 2)) % mod
          (List.range 10).all fun dig =>
            let pv := t.2.2.2 + dig * D
            let c3 := (List.range d).all fun k =>
              ((List.range (k + 1)).foldl (fun acc i => acc + (uv / 10 ^ i % 10) * (pv / 10 ^ (k - i) % 10)) 0) ≤ 9
            let rp := rev d pv
            let optP : List (ℕ × ℕ) :=
              (rp, rp + 1) ::
                (([0, 2, 4, 6, 8] : List ℕ).filterMap fun Lp =>
                  if 10 ^ Lp ≤ pv ∧ pv < 10 ^ (Lp + 1) ∧ pv < D ∧ rp * 10 ^ Lp = pv * D then
                    some (rp + D / 10 ^ Lp, rp + D / 10 ^ Lp)
                  else none)
            let mmod := (mxyz * ((pv + 1) / 2)) % mod
            let ok := c3 &&
              ox.any fun X =>
              oy.any fun Y =>
              oz.any fun Z =>
              optP.any fun P =>
                let lo := X.1 * Y.1 * Z.1 * P.1
                let hi := X.2 * Y.2 * Z.2 * P.2
                ([mmod, mmod + mod] : List ℕ).any fun Mend =>
                  decide (Mend % 10 ≠ 0) &&
                    let e := rev d Mend
                    ([1, 10] : List ℕ).any fun j =>
                      decide (10 * lo < (e + 1) * D3_16 * j ∧ e * D3_16 * j ≤ 10 * hi)
            !ok || decide ((xv, yv, zv, pv) ∈ curr)) = true) :
    ∀ t ∈ prev,
      let D := 10 ^ (d - 1)
      let mod := 5 * D
      let D3_16 := 16 * D ^ 3
      let rev : ℕ → ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
        (fun h f n => n % 10 * 10 ^ h + f (n / 10))
      ∀ xyz ∈ ([(t.1, t.2.1, t.2.2.1), (t.1 + D, t.2.1, t.2.2.1),
               (t.1, t.2.1 + D, t.2.2.1), (t.1, t.2.1, t.2.2.1 + D)] : List (ℕ × ℕ × ℕ)),
      ∀ dig < 10,
        let xv := xyz.1; let yv := xyz.2.1; let zv := xyz.2.2; let pv := t.2.2.2 + dig * D
        let xyv := (xv * yv) % (10 ^ d)
        let uv := (xyv * zv) % (10 ^ d)
        let c1 := (List.range d).all fun k =>
          ((List.range (k + 1)).foldl (fun acc i => acc + (xv / 10 ^ i % 10) * (yv / 10 ^ (k - i) % 10)) 0) ≤ 1
        let c2 := (List.range d).all fun k =>
          ((List.range (k + 1)).foldl (fun acc i => acc + (xyv / 10 ^ i % 10) * (zv / 10 ^ (k - i) % 10)) 0) ≤ 1
        let c3 := (List.range d).all fun k =>
          ((List.range (k + 1)).foldl (fun acc i => acc + (uv / 10 ^ i % 10) * (pv / 10 ^ (k - i) % 10)) 0) ≤ 9
        let optU := fun v : ℕ =>
          let a := rev d v
          (a, a + 1) ::
            (if 2 ≤ d ∧ v = 11 then [(12 * (D / 10), 12 * (D / 10))] else []) ++
            (if 3 ≤ d ∧ v = 101 then [(102 * (D / 100), 102 * (D / 100))] else []) ++
            (if d = 10 ∧ 10 ^ 8 ≤ v ∧ v < 10 ^ 9 ∧ a * 10 ^ 8 = v * 10 ^ 9 then [(a + 10, a + 10)] else [])
        let rp := rev d pv
        let optP : List (ℕ × ℕ) :=
          (rp, rp + 1) ::
            (([0, 2, 4, 6, 8] : List ℕ).filterMap fun Lp =>
              if 10 ^ Lp ≤ pv ∧ pv < 10 ^ (Lp + 1) ∧ pv < D ∧ rp * 10 ^ Lp = pv * D then
                some (rp + D / 10 ^ Lp, rp + D / 10 ^ Lp)
              else none)
        let mmod := (((xv + 1) / 2) * ((yv + 1) / 2) * ((zv + 1) / 2) * ((pv + 1) / 2)) % mod
        c1 = true → c2 = true → c3 = true →
        rev d xv ≤ rev d yv → rev d yv ≤ rev d zv →
        (∃ X ∈ optU xv, ∃ Y ∈ optU yv, ∃ Z ∈ optU zv, ∃ P ∈ optP,
          ∃ Mend ∈ [mmod, mmod + mod], Mend % 10 ≠ 0 ∧
            ∃ j ∈ ([1, 10] : List ℕ),
              10 * (X.1 * Y.1 * Z.1 * P.1) < (rev d Mend + 1) * D3_16 * j ∧
              rev d Mend * D3_16 * j ≤ 10 * (X.2 * Y.2 * Z.2 * P.2)) →
        (xv, yv, zv, pv) ∈ curr := by
  intro t ht
  dsimp only
  intro xyz hxyz dig hdig hc1 hc2 hc3 ho1 ho2 hex
  have h1 := List.all_eq_true.mp h t ht
  have h2 := List.all_eq_true.mp h1 xyz hxyz
  dsimp only at h2
  have hpre : (((((List.range d).all fun k =>
        ((List.range (k + 1)).foldl (fun acc i => acc + (xyz.1 / 10 ^ i % 10) * (xyz.2.1 / 10 ^ (k - i) % 10)) 0) ≤ 1) &&
        ((List.range d).all fun k =>
        ((List.range (k + 1)).foldl (fun acc i => acc + ((xyz.1 * xyz.2.1 % 10 ^ d) / 10 ^ i % 10) * (xyz.2.2 / 10 ^ (k - i) % 10)) 0) ≤ 1)) &&
        (Nat.ble ((Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) (fun h f n => n % 10 * 10 ^ h + f (n / 10))) d xyz.1)
                 ((Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) (fun h f n => n % 10 * 10 ^ h + f (n / 10))) d xyz.2.1) &&
         Nat.ble ((Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) (fun h f n => n % 10 * 10 ^ h + f (n / 10))) d xyz.2.1)
                 ((Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) (fun h f n => n % 10 * 10 ^ h + f (n / 10))) d xyz.2.2)))) = true := by
    simp only [hc1, hc2, Nat.ble_eq.mpr ho1, Nat.ble_eq.mpr ho2, Bool.and_self]
  rw [hpre, Bool.not_true, Bool.false_or] at h2
  have h3 := List.all_eq_true.mp h2 dig (List.mem_range.mpr hdig)
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h3
  rcases h3 with hf | hmem
  · exfalso
    obtain ⟨X, hX, Y, hY, Z, hZ, P, hP, Mend, hMend, hM10, j, hj, hlo, hhi⟩ := hex
    have hmmod_eq : (((xyz.1 + 1) / 2) * ((xyz.2.1 + 1) / 2) * ((xyz.2.2 + 1) / 2) % (5 * 10 ^ (d - 1)) *
        ((t.2.2.2 + dig * 10 ^ (d - 1) + 1) / 2)) % (5 * 10 ^ (d - 1)) =
        (((xyz.1 + 1) / 2) * ((xyz.2.1 + 1) / 2) * ((xyz.2.2 + 1) / 2) *
        ((t.2.2.2 + dig * 10 ^ (d - 1) + 1) / 2)) % (5 * 10 ^ (d - 1)) := by
      rw [Nat.mod_mul_mod]
    rw [hc3, Bool.true_and, hmmod_eq] at hf
    have htrue : true = false := by
      rw [← hf]
      symm
      rw [List.any_eq_true]; refine ⟨X, hX, ?_⟩
      rw [List.any_eq_true]; refine ⟨Y, hY, ?_⟩
      rw [List.any_eq_true]; refine ⟨Z, hZ, ?_⟩
      rw [List.any_eq_true]; refine ⟨P, hP, ?_⟩
      rw [List.any_eq_true]; refine ⟨Mend, hMend, ?_⟩
      rw [Bool.and_eq_true, decide_eq_true_eq]; refine ⟨hM10, ?_⟩
      rw [List.any_eq_true]; refine ⟨j, hj, ?_⟩
      rw [decide_eq_true_eq]; exact ⟨hlo, hhi⟩
    exact Bool.noConfusion htrue
  · exact hmem

private lemma r3_cov_2_5 :
    let chk := fun (d : ℕ) (prev curr : List (ℕ × ℕ × ℕ × ℕ)) =>
      prev.all fun t =>
        let D := 10 ^ (d - 1)
        let mod := 5 * D
        let D3_16 := 16 * D ^ 3
        let rev : ℕ → ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
          (fun h f n => n % 10 * 10 ^ h + f (n / 10))
        ([(t.1, t.2.1, t.2.2.1), (t.1 + D, t.2.1, t.2.2.1),
          (t.1, t.2.1 + D, t.2.2.1), (t.1, t.2.1, t.2.2.1 + D)] : List (ℕ × ℕ × ℕ)).all fun xyz =>
          let xv := xyz.1; let yv := xyz.2.1; let zv := xyz.2.2
          let xyv := (xv * yv) % (10 ^ d)
          let uv := (xyv * zv) % (10 ^ d)
          let c1 := (List.range d).all fun k =>
            ((List.range (k + 1)).foldl (fun acc i => acc + (xv / 10 ^ i % 10) * (yv / 10 ^ (k - i) % 10)) 0) ≤ 1
          let c2 := (List.range d).all fun k =>
            ((List.range (k + 1)).foldl (fun acc i => acc + (xyv / 10 ^ i % 10) * (zv / 10 ^ (k - i) % 10)) 0) ≤ 1
          let ord := Nat.ble (rev d xv) (rev d yv) && Nat.ble (rev d yv) (rev d zv)
          !(c1 && c2 && ord) ||
            let optU := fun v : ℕ =>
              let a := rev d v
              (a, a + 1) ::
                (if 2 ≤ d ∧ v = 11 then [(12 * (D / 10), 12 * (D / 10))] else []) ++
                (if 3 ≤ d ∧ v = 101 then [(102 * (D / 100), 102 * (D / 100))] else []) ++
                (if d = 10 ∧ 10 ^ 8 ≤ v ∧ v < 10 ^ 9 ∧ a * 10 ^ 8 = v * 10 ^ 9 then [(a + 10, a + 10)] else [])
            let ox := optU xv; let oy := optU yv; let oz := optU zv
            let mxyz := (((xv + 1) / 2) * ((yv + 1) / 2) * ((zv + 1) / 2)) % mod
            (List.range 10).all fun dig =>
              let pv := t.2.2.2 + dig * D
              let c3 := (List.range d).all fun k =>
                ((List.range (k + 1)).foldl (fun acc i => acc + (uv / 10 ^ i % 10) * (pv / 10 ^ (k - i) % 10)) 0) ≤ 9
              let rp := rev d pv
              let optP : List (ℕ × ℕ) :=
                (rp, rp + 1) ::
                  (([0, 2, 4, 6, 8] : List ℕ).filterMap fun Lp =>
                    if 10 ^ Lp ≤ pv ∧ pv < 10 ^ (Lp + 1) ∧ pv < D ∧ rp * 10 ^ Lp = pv * D then
                      some (rp + D / 10 ^ Lp, rp + D / 10 ^ Lp)
                    else none)
              let mmod := (mxyz * ((pv + 1) / 2)) % mod
              let ok := c3 &&
                ox.any fun X =>
                oy.any fun Y =>
                oz.any fun Z =>
                optP.any fun P =>
                  let lo := X.1 * Y.1 * Z.1 * P.1
                  let hi := X.2 * Y.2 * Z.2 * P.2
                  ([mmod, mmod + mod] : List ℕ).any fun Mend =>
                    decide (Mend % 10 ≠ 0) &&
                      let e := rev d Mend
                      ([1, 10] : List ℕ).any fun j =>
                        decide (10 * lo < (e + 1) * D3_16 * j ∧ e * D3_16 * j ≤ 10 * hi)
              !ok || decide ((xv, yv, zv, pv) ∈ curr)
    let T1 : List (ℕ × ℕ × ℕ × ℕ) := [(1, 1, 1, 7)]
    let T2 : List (ℕ × ℕ × ℕ × ℕ) := [(1, 1, 1, 7), (1, 1, 1, 27), (1, 1, 1, 47), (1, 1, 1, 67), (1, 1, 1, 87)]
    let T3 : List (ℕ × ℕ × ℕ × ℕ) :=
      [(1, 1, 1, 107), (1, 1, 1, 307), (1, 1, 1, 507), (1, 1, 1, 707), (1, 1, 1, 907), (1, 1, 101, 107),
       (1, 1, 1, 127), (1, 1, 1, 327), (1, 1, 1, 527), (1, 1, 1, 727), (1, 1, 1, 927), (1, 1, 101, 127),
       (1, 1, 1, 147), (1, 1, 1, 347), (1, 1, 1, 547), (1, 1, 1, 747), (1, 1, 1, 947), (1, 1, 101, 147),
       (1, 1, 1, 167), (1, 1, 1, 367), (1, 1, 1, 567), (1, 1, 1, 767), (1, 1, 1, 967), (1, 1, 101, 167),
       (1, 1, 1, 187), (1, 1, 1, 387), (1, 1, 1, 587), (1, 1, 1, 787), (1, 1, 1, 987), (1, 1, 101, 187)]
    let T4 : List (ℕ × ℕ × ℕ × ℕ) :=
      [(1, 1, 101, 1147), (1, 1, 101, 3147), (1, 1, 101, 2167), (1, 1, 1, 8387), (1, 1, 1001, 387),
       (1, 1, 1001, 2387), (1, 1, 1, 587), (1, 1, 1, 2587), (1, 1, 1, 4587), (1, 1, 1, 6587),
       (1, 1, 1, 8587), (1, 1, 1001, 587), (1, 1, 1001, 2587), (1, 1, 1, 787), (1, 1, 1, 2787),
       (1, 1, 1, 4787), (1, 1, 1, 6787), (1, 1, 1, 8787), (1, 1, 1001, 787), (1, 1, 1001, 2787),
       (1, 1, 1, 987), (1, 1, 1, 2987), (1, 1, 1, 4987), (1, 1, 1, 6987), (1, 1, 1, 8987),
       (1, 1, 1001, 987), (1, 1, 1001, 2987), (1, 1, 101, 187)]
    let T5 : List (ℕ × ℕ × ℕ × ℕ) :=
      [(1, 1, 101, 11147), (1, 1, 101, 31147), (1, 1, 101, 13147), (1, 1, 101, 33147),
       (1, 1, 101, 10187), (1, 1, 101, 30187), (1, 1, 101, 50187), (1, 1, 101, 70187), (1, 10001, 101, 10187)]
    chk 2 T1 T2 = true ∧ chk 3 T2 T3 = true ∧ chk 4 T3 T4 = true ∧ chk 5 T4 T5 = true := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private lemma r3_cov_6_10 :
    let chk := fun (d : ℕ) (prev curr : List (ℕ × ℕ × ℕ × ℕ)) =>
      prev.all fun t =>
        let D := 10 ^ (d - 1)
        let mod := 5 * D
        let D3_16 := 16 * D ^ 3
        let rev : ℕ → ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
          (fun h f n => n % 10 * 10 ^ h + f (n / 10))
        ([(t.1, t.2.1, t.2.2.1), (t.1 + D, t.2.1, t.2.2.1),
          (t.1, t.2.1 + D, t.2.2.1), (t.1, t.2.1, t.2.2.1 + D)] : List (ℕ × ℕ × ℕ)).all fun xyz =>
          let xv := xyz.1; let yv := xyz.2.1; let zv := xyz.2.2
          let xyv := (xv * yv) % (10 ^ d)
          let uv := (xyv * zv) % (10 ^ d)
          let c1 := (List.range d).all fun k =>
            ((List.range (k + 1)).foldl (fun acc i => acc + (xv / 10 ^ i % 10) * (yv / 10 ^ (k - i) % 10)) 0) ≤ 1
          let c2 := (List.range d).all fun k =>
            ((List.range (k + 1)).foldl (fun acc i => acc + (xyv / 10 ^ i % 10) * (zv / 10 ^ (k - i) % 10)) 0) ≤ 1
          let ord := Nat.ble (rev d xv) (rev d yv) && Nat.ble (rev d yv) (rev d zv)
          !(c1 && c2 && ord) ||
            let optU := fun v : ℕ =>
              let a := rev d v
              (a, a + 1) ::
                (if 2 ≤ d ∧ v = 11 then [(12 * (D / 10), 12 * (D / 10))] else []) ++
                (if 3 ≤ d ∧ v = 101 then [(102 * (D / 100), 102 * (D / 100))] else []) ++
                (if d = 10 ∧ 10 ^ 8 ≤ v ∧ v < 10 ^ 9 ∧ a * 10 ^ 8 = v * 10 ^ 9 then [(a + 10, a + 10)] else [])
            let ox := optU xv; let oy := optU yv; let oz := optU zv
            let mxyz := (((xv + 1) / 2) * ((yv + 1) / 2) * ((zv + 1) / 2)) % mod
            (List.range 10).all fun dig =>
              let pv := t.2.2.2 + dig * D
              let c3 := (List.range d).all fun k =>
                ((List.range (k + 1)).foldl (fun acc i => acc + (uv / 10 ^ i % 10) * (pv / 10 ^ (k - i) % 10)) 0) ≤ 9
              let rp := rev d pv
              let optP : List (ℕ × ℕ) :=
                (rp, rp + 1) ::
                  (([0, 2, 4, 6, 8] : List ℕ).filterMap fun Lp =>
                    if 10 ^ Lp ≤ pv ∧ pv < 10 ^ (Lp + 1) ∧ pv < D ∧ rp * 10 ^ Lp = pv * D then
                      some (rp + D / 10 ^ Lp, rp + D / 10 ^ Lp)
                    else none)
              let mmod := (mxyz * ((pv + 1) / 2)) % mod
              let ok := c3 &&
                ox.any fun X =>
                oy.any fun Y =>
                oz.any fun Z =>
                optP.any fun P =>
                  let lo := X.1 * Y.1 * Z.1 * P.1
                  let hi := X.2 * Y.2 * Z.2 * P.2
                  ([mmod, mmod + mod] : List ℕ).any fun Mend =>
                    decide (Mend % 10 ≠ 0) &&
                      let e := rev d Mend
                      ([1, 10] : List ℕ).any fun j =>
                        decide (10 * lo < (e + 1) * D3_16 * j ∧ e * D3_16 * j ≤ 10 * hi)
              !ok || decide ((xv, yv, zv, pv) ∈ curr)
    let T5 : List (ℕ × ℕ × ℕ × ℕ) :=
      [(1, 1, 101, 11147), (1, 1, 101, 31147), (1, 1, 101, 13147), (1, 1, 101, 33147),
       (1, 1, 101, 10187), (1, 1, 101, 30187), (1, 1, 101, 50187), (1, 1, 101, 70187), (1, 10001, 101, 10187)]
    let T6 : List (ℕ × ℕ × ℕ × ℕ) :=
      [(1, 1, 101, 113147), (1, 1, 101, 313147), (1, 1, 101, 133147), (1, 1, 101, 333147),
       (1, 1, 101, 110187), (1, 1, 101, 310187), (1, 1, 101, 510187), (1, 1, 101, 710187),
       (1, 1, 101, 910187), (1, 100001, 101, 110187), (1, 1, 101, 130187), (1, 1, 101, 330187),
       (1, 1, 101, 530187), (1, 1, 101, 730187), (1, 1, 101, 930187), (1, 100001, 101, 130187),
       (1, 1, 101, 150187), (1, 1, 101, 350187), (1, 1, 101, 550187), (1, 1, 101, 750187),
       (1, 1, 101, 950187), (1, 100001, 101, 150187), (1, 1, 101, 170187), (1, 1, 101, 370187),
       (1, 1, 101, 570187), (1, 1, 101, 770187), (1, 1, 101, 970187)]
    let T7 : List (ℕ × ℕ × ℕ × ℕ) :=
      [(1, 1, 101, 1133147), (1, 1, 101, 3133147), (1, 1, 101, 1333147), (1, 1, 101, 3333147),
       (1, 1, 101, 1530187), (1, 1, 101, 3530187), (1, 1, 101, 5530187), (1, 1, 101, 1730187),
       (1, 1, 101, 3730187), (1, 1, 101, 5730187), (1, 1, 101, 1930187), (1, 1, 101, 3930187),
       (1, 1, 101, 5930187), (1, 1, 101, 170187), (1, 1, 101, 2170187), (1, 1, 101, 370187),
       (1, 1, 101, 2370187), (1, 1, 101, 570187), (1, 1, 101, 2570187), (1, 1, 101, 770187), (1, 1, 101, 970187)]
    let T8 : List (ℕ × ℕ × ℕ × ℕ) :=
      [(1, 1, 101, 11333147), (1, 1, 101, 31333147), (1, 1, 101, 13333147), (1, 1, 101, 33333147),
       (1, 1, 101, 3530187), (1, 1, 101, 23530187), (1, 1, 101, 43530187), (1, 1, 101, 5530187),
       (1, 1, 101, 25530187), (1, 1, 101, 45530187), (1, 1, 101, 72170187), (1, 10000001, 101, 12170187),
       (1, 1, 101, 570187), (1, 1, 101, 20570187), (1, 1, 101, 40570187), (1, 1, 101, 2570187),
       (1, 1, 101, 22570187), (1, 1, 101, 42570187)]
    let T9 : List (ℕ × ℕ × ℕ × ℕ) :=
      [(1, 1, 101, 113333147), (1, 1, 101, 313333147), (1, 1, 101, 133333147), (1, 1, 101, 333333147),
       (1, 1, 101, 5530187), (1, 1, 101, 205530187), (1, 1, 101, 405530187), (1, 1, 101, 25530187),
       (1, 1, 101, 225530187), (1, 1, 101, 425530187), (1, 1, 101, 45530187), (1, 1, 101, 245530187),
       (1, 1, 101, 445530187)]
    let T10 : List (ℕ × ℕ × ℕ × ℕ) :=
      [(1, 1, 101, 1133333147), (1, 1, 101, 3133333147), (1, 1, 101, 1333333147), (1, 1, 101, 3333333147)]
    chk 6 T5 T6 = true ∧ chk 7 T6 T7 = true ∧ chk 8 T7 T8 = true ∧ chk 9 T8 T9 = true ∧ chk 10 T9 T10 = true := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private lemma r3_kill_long :
    let rev := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun h f n => n % 10 * 10 ^ h + f (n / 10))
    ∀ pv ∈ ([1133333147, 3133333147, 1333333147, 3333333147] : List ℕ),
      let D := 10 ^ 9
      let mod := 5 * D
      let D3_16 := 16 * D ^ 3
      let au := 10 ^ 9
      let az := 1010000000
      let ap := rev 10 pv
      let mmod := (51 * ((pv + 1) / 2)) % mod
      ∀ Mend ∈ ([mmod, mmod + mod] : List ℕ),
      ∀ j ∈ ([1, 10] : List ℕ),
        let e := rev 10 Mend
        ¬ (10 * (au * au * az * ap) < (e + 1) * D3_16 * j ∧
           e * D3_16 * j ≤ 10 * ((au + 1) * (au + 1) * (az + 1) * (ap + 1))) := by
  have hall :
      let rev := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
        (fun h f n => n % 10 * 10 ^ h + f (n / 10))
      ([1133333147, 3133333147, 1333333147, 3333333147] : List ℕ).all (fun pv =>
        let D := 10 ^ 9
        let mod := 5 * D
        let D3_16 := 16 * D ^ 3
        let au := 10 ^ 9
        let az := 1010000000
        let ap := rev 10 pv
        let mmod := (51 * ((pv + 1) / 2)) % mod
        [mmod, mmod + mod].all fun Mend =>
          let e := rev 10 Mend
          [1, 10].all fun j =>
            !(decide (10 * (au * au * az * ap) < (e + 1) * D3_16 * j ∧
                      e * D3_16 * j ≤ 10 * ((au + 1) * (au + 1) * (az + 1) * (ap + 1))))) = true := by
    decide +kernel
  dsimp only
  intro pv hpv Mend hMend j hj
  have h1 := List.all_eq_true.mp hall pv hpv
  have h2 := List.all_eq_true.mp h1 Mend hMend
  have h3 := List.all_eq_true.mp h2 j hj
  simpa only [Bool.not_eq_true', decide_eq_false_iff_not] using h3

private lemma bin_tail_bound {n k : ℕ} (hn : n ≠ 0) (hpn : Pal n)
    (hbn : ∀ i, n / 10 ^ i % 10 ≤ 1) (hk1 : 1 ≤ k) (hmod : n % 10 ^ k = 1)
    (hkle : k ≤ Nat.log 10 n) :
    9 * (n + 1) * 10 ^ k ≤ (9 * 10 ^ k + 19) * 10 ^ Nat.log 10 n := by
  let rev := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun h f n => n % 10 * 10 ^ h + f (n / 10))
  have rz : ∀ m, rev 0 m = 0 := fun _ => rfl
  have rs : ∀ h m, rev (h + 1) m = m % 10 * 10 ^ h + rev h (m / 10) := fun _ _ => rfl
  let kn := Nat.log 10 n
  have hlo : 10 ^ kn ≤ n := Nat.pow_log_le_self 10 hn
  have hpow_kn : 10 ^ kn = 10 ^ (kn - k + 1) * 10 ^ (k - 1) := by
    rw [← pow_add]; congr 1; omega
  by_cases heq : k = kn
  · have hlt2 : n < 2 * 10 ^ kn := by
      have := (pal_at_log hn hpn).2.2
      have hn1 : n % 10 = 1 := by rw [← Nat.mod_mod_of_dvd n (dvd_pow_self 10 (show k ≠ 0 by omega)), hmod]
      rw [hn1] at this; exact this
    have hsub : n = 10 ^ kn + 1 := by
      have h1 := Nat.mod_add_div n (10 ^ kn)
      rw [← heq, hmod] at h1
      have hq : n / 10 ^ kn = 1 := Nat.div_eq_of_lt_le (by simpa using hlo) (by simpa using hlt2)
      rw [heq, hq, mul_one] at h1; linarith only [h1]
    change 9 * (n + 1) * 10 ^ k ≤ (9 * 10 ^ k + 19) * 10 ^ kn
    rw [hsub, heq]
    have h1 : 1 ≤ 10 ^ kn := Nat.one_le_pow _ _ (by decide)
    nlinarith only [h1]
  · have hlt : k < kn := by omega
    have hw := high_window rev rz rs hn hpn rfl (k - 1)
    rw [Nat.sub_add_cancel hk1, rev_one rev rz rs hk1 hmod] at hw
    let r := n - 10 ^ kn
    have hrlt : r < 10 ^ (kn - k + 1) := by
      have h1 : n * 10 ^ (k - 1) < (10 ^ (k - 1) + 1) * 10 ^ kn := hw.2
      have hsub_add : r * 10 ^ (k - 1) + 10 ^ kn * 10 ^ (k - 1) = n * 10 ^ (k - 1) := by
        unfold r; rw [← add_mul, Nat.sub_add_cancel hlo]
      have h2 : r * 10 ^ (k - 1) < 10 ^ (kn - k + 1) * 10 ^ (k - 1) := by
        rw [hpow_kn] at h1 hsub_add
        have hexp : (10 ^ (k - 1) + 1) * (10 ^ (kn - k + 1) * 10 ^ (k - 1)) =
            10 ^ (kn - k + 1) * 10 ^ (k - 1) * 10 ^ (k - 1) + 10 ^ (kn - k + 1) * 10 ^ (k - 1) := by ring
        linarith only [h1, hsub_add, hexp]
      exact Nat.lt_of_mul_lt_mul_right h2
    have hrbin : ∀ i, r / 10 ^ i % 10 ≤ 1 := by
      intro i
      by_cases hi : i < kn - k + 1
      · have hdvd : 10 ^ (i + 1) ∣ 10 ^ kn := Nat.pow_dvd_pow 10 (by omega)
        obtain ⟨t, ht⟩ := hdvd
        have heq' : r / 10 ^ i % 10 = n / 10 ^ i % 10 := by
          have h1 : r + 10 ^ kn = n := Nat.sub_add_cancel hlo
          have ht' : 10 ^ kn = 10 ^ i * (10 * t) := by rw [ht, pow_succ']; ring
          rw [← h1, ht', Nat.add_mul_div_left _ _ (show 0 < 10 ^ i by positivity),
            Nat.add_mul_mod_self_left]
        rw [heq']; exact hbn i
      · have : r < 10 ^ i := hrlt.trans_le (Nat.pow_le_pow_right (by decide : 0 < 10) (by omega))
        rw [Nat.div_eq_of_lt this]; simp
    have h9r : 9 * r < 10 ^ (kn - k + 1) := by
      have hkn1 : kn - k + 1 = (kn - k) + 1 := rfl
      rw [hkn1] at hrlt ⊢
      exact binary_sum_bound hrbin hrlt
    have h10k_le : 10 ^ k ≤ 10 ^ kn := Nat.pow_le_pow_right (by decide : 0 < 10) hkle
    have h9rk : 9 * r * 10 ^ k < 10 * 10 ^ kn := by
      have hpow_k : 10 ^ k = 10 * 10 ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel hk1]
      calc
        9 * r * 10 ^ k = 10 * ((9 * r) * 10 ^ (k - 1)) := by rw [hpow_k]; ring
        _ < 10 * (10 ^ (kn - k + 1) * 10 ^ (k - 1)) := Nat.mul_lt_mul_of_pos_left
              (Nat.mul_lt_mul_of_pos_right h9r (by positivity)) (by decide)
        _ = 10 * 10 ^ kn := by rw [← hpow_kn]
    have hn_eq : n = r + 10 ^ kn := (Nat.sub_add_cancel hlo).symm
    change 9 * (n + 1) * 10 ^ k ≤ (9 * 10 ^ k + 19) * 10 ^ kn
    rw [hn_eq]; nlinarith only [h9rk, h10k_le]

-- Helper: 3-state (Z, C) automaton transition check for r=3, p%10=7, 101 in S
private lemma r3_auto_step :
    ([( (-31 : ℤ), (7 : ℤ) ), (-63, 15), (-41, 5)].all fun st =>
      (List.range 10).all fun dp =>
        (List.range 10).all fun dM =>
          let num : ℤ := 51 * dp + st.2 - 2 * dM
          let Z2 : ℤ := 10 * st.1 + 80 * dM - 51 * dp
          let C2 : ℤ := num / 10
          !(decide (num % 10 = 0 ∧ -79 ≤ Z2 ∧ Z2 ≤ 156)) ||
            (decide (st ≠ (-41, 5)) &&
             decide (dp ≠ 7) &&
             (decide (dp = 1 ∧ (Z2, C2) = (-41, 5)) ||
              decide (dp = 3 ∧ (Z2, C2) = (-63, 15))))) = true := by
  decide +kernel

-- Depth-10 prefix isolation for r = 3, p % 10 = 7:
private lemma p7_r3_prefix {S : Finset ℕ} {p : ℕ} (hr3 : S.card = 3)
    (hS : ∀ x ∈ S, Nat.Prime x ∧ x % 10 = 1) (hp : p.Prime) (hp7 : p % 10 = 7)
    (hbin : ∀ i, (∏ x ∈ S, x) / 10 ^ i % 10 ≤ 1)
    (hpal : ∀ d ∈ ((∏ x ∈ S, x) * p).divisors, Pal d)
    (hMpal : Pal ((∏ x ∈ S, (x + 1) / 2) * ((p + 1) / 2))) :
    ∃ x y z : ℕ, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ S = {x, y, z} ∧
      x % 10 ^ 10 = 1 ∧ y % 10 ^ 10 = 1 ∧ z % 10 ^ 10 = 101 ∧
      p % 10 ^ 10 ∈ ([1133333147, 3133333147, 1333333147, 3333333147] : List ℕ) ∧
      ∃ jM ∈ ([1, 10] : List ℕ),
        10 * 10 ^ Nat.log 10 (((x + 1) / 2) * ((y + 1) / 2) * ((z + 1) / 2) * ((p + 1) / 2)) =
        jM * 10 ^ (Nat.log 10 x + Nat.log 10 y + Nat.log 10 z + Nat.log 10 p) := by
  let rev := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun h f n => n % 10 * 10 ^ h + f (n / 10))
  have rz : ∀ n, rev 0 n = 0 := fun _ => rfl
  have rs : ∀ h n, rev (h + 1) n = n % 10 * 10 ^ h + rev h (n / 10) := fun _ _ => rfl
  -- Extract the 3 primes in S and sort them by rev 10:
  obtain ⟨a0, b0, c0, hab0, hac0, hbc0, hS0⟩ := Finset.card_eq_three.mp hr3
  have hsort : ∃ x y z : ℕ, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ S = {x, y, z} ∧
      rev 10 x ≤ rev 10 y ∧ rev 10 y ≤ rev 10 z := by
    rcases le_total (rev 10 a0) (rev 10 b0) with h1 | h1
    · rcases le_total (rev 10 b0) (rev 10 c0) with h2 | h2
      · exact ⟨a0, b0, c0, hab0, hac0, hbc0, hS0, h1, h2⟩
      · rcases le_total (rev 10 a0) (rev 10 c0) with h3 | h3
        · exact ⟨a0, c0, b0, hac0, hab0, hbc0.symm, by rw [hS0]; ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> rintro (rfl | rfl | rfl) <;> simp, h3, h2⟩
        · exact ⟨c0, a0, b0, hac0.symm, hbc0.symm, hab0, by rw [hS0]; ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> rintro (rfl | rfl | rfl) <;> simp, h3, h1⟩
    · rcases le_total (rev 10 a0) (rev 10 c0) with h2 | h2
      · exact ⟨b0, a0, c0, hab0.symm, hbc0, hac0, by rw [hS0]; ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> rintro (rfl | rfl | rfl) <;> simp, h1, h2⟩
      · rcases le_total (rev 10 b0) (rev 10 c0) with h3 | h3
        · exact ⟨b0, c0, a0, hbc0, hab0.symm, hac0.symm, by rw [hS0]; ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> rintro (rfl | rfl | rfl) <;> simp, h3, h2⟩
        · exact ⟨c0, b0, a0, hbc0.symm, hac0.symm, hab0.symm, by rw [hS0]; ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> rintro (rfl | rfl | rfl) <;> simp, h3, h1⟩
  obtain ⟨x, y, z, hxy, hxz, hyz, hS3, hord1, hord2⟩ := hsort
  have hxS : x ∈ S := by rw [hS3]; simp
  have hyS : y ∈ S := by rw [hS3]; simp
  have hzS : z ∈ S := by rw [hS3]; simp
  have hpx' := hS x hxS; have hpy' := hS y hyS; have hpz' := hS z hzS
  have hu_eq : ∏ w ∈ S, w = x * y * z := by
    rw [hS3, prod_insert (by simp [hxy, hxz]), prod_pair hyz]; ring
  have hm_eq : ∏ w ∈ S, (w + 1) / 2 = ((x + 1) / 2) * ((y + 1) / 2) * ((z + 1) / 2) := by
    rw [hS3, prod_insert (by simp [hxy, hxz]), prod_pair hyz]; ring
  let u := x * y * z
  let M := ((x + 1) / 2) * ((y + 1) / 2) * ((z + 1) / 2) * ((p + 1) / 2)
  have hMpal' : Pal M := by simpa only [hm_eq] using hMpal
  have hbin_u : ∀ i, u / 10 ^ i % 10 ≤ 1 := by simpa only [hu_eq] using hbin
  have hpal_x : Pal x := by simpa using pal_of_subset_prod hS hp hpal (Finset.singleton_subset_iff.mpr hxS)
  have hpal_y : Pal y := by simpa using pal_of_subset_prod hS hp hpal (Finset.singleton_subset_iff.mpr hyS)
  have hpal_z : Pal z := by simpa using pal_of_subset_prod hS hp hpal (Finset.singleton_subset_iff.mpr hzS)
  have hpal_xy : Pal (x * y) := by
    have := pal_of_subset_prod hS hp hpal (show ({x, y} : Finset ℕ) ⊆ S by intro w hw; simp at hw; rcases hw with rfl | rfl <;> assumption)
    rwa [prod_pair hxy] at this
  have hpal_u : Pal u := by simpa only [hu_eq] using pal_of_subset_prod hS hp hpal Subset.rfl
  have hpal_p : Pal p := by
    have := pal_of_subset_mul_p hS hp hpal (Finset.empty_subset S); simpa using this
  have hpal_up : Pal (u * p) := by simpa only [hu_eq] using pal_of_subset_mul_p hS hp hpal Subset.rfl
  have hbin_x : ∀ i, x / 10 ^ i % 10 ≤ 1 := mem_binary hS hp hbin hpal hxS
  have hbin_y : ∀ i, y / 10 ^ i % 10 ≤ 1 := mem_binary hS hp hbin hpal hyS
  have hbin_z : ∀ i, z / 10 ^ i % 10 ≤ 1 := mem_binary hS hp hbin hpal hzS
  have hbin_xy : ∀ i, (x * y) / 10 ^ i % 10 ≤ 1 := by
    have := subset_binary hS hp hbin hpal (show ({x, y} : Finset ℕ) ⊆ S by intro w hw; simp at hw; rcases hw with rfl | rfl <;> assumption)
    simpa [prod_pair hxy] using this
  have hxy1 : (x * y) % 10 = 1 := by rw [Nat.mul_mod, hpx'.2, hpy'.2]
  have hu1 : u % 10 = 1 := by unfold u; rw [Nat.mul_mod, hxy1, hpz'.2]
  have hu_ne : u ≠ 0 := by unfold u; exact mul_ne_zero (mul_ne_zero hpx'.1.ne_zero hpy'.1.ne_zero) hpz'.1.ne_zero
  have hMne : M ≠ 0 := by
    have hx2 : 0 < (x + 1) / 2 := by have := hpx'.1.two_le; omega
    have hy2 : 0 < (y + 1) / 2 := by have := hpy'.1.two_le; omega
    have hz2 : 0 < (z + 1) / 2 := by have := hpz'.1.two_le; omega
    have hp2 : 0 < (p + 1) / 2 := by have := hp.two_le; omega
    unfold M; positivity
  have hM10 : M % 10 ≠ 0 := (pal_at_log hMne hMpal').1.ne'
  have h16M : 16 * M = (x + 1) * (y + 1) * (z + 1) * (p + 1) := by
    have hx2 : 2 * ((x + 1) / 2) = x + 1 := by have := hpx'.2; omega
    have hy2 : 2 * ((y + 1) / 2) = y + 1 := by have := hpy'.2; omega
    have hz2 : 2 * ((z + 1) / 2) = z + 1 := by have := hpz'.2; omega
    have hp2 : 2 * ((p + 1) / 2) = p + 1 := by omega
    unfold M
    calc
      16 * (((x + 1) / 2) * ((y + 1) / 2) * ((z + 1) / 2) * ((p + 1) / 2))
          = (2 * ((x + 1) / 2)) * (2 * ((y + 1) / 2)) * (2 * ((z + 1) / 2)) * (2 * ((p + 1) / 2)) := by ring
      _ = (x + 1) * (y + 1) * (z + 1) * (p + 1) := by rw [hx2, hy2, hz2, hp2]
  -- Check 10 * 10^(log M) = j * 10^(kx + ky + kz + kp) with j in {1, 10}:
  let Ksum := Nat.log 10 x + Nat.log 10 y + Nat.log 10 z + Nat.log 10 p
  have hKsum_pos : 1 ≤ Ksum := by
    have : 1 ≤ Nat.log 10 x := Nat.le_log_of_pow_le (by decide) (by have := hpx'.1.two_le; have := hpx'.2; omega)
    omega
  obtain ⟨jM, hjM_mem, hjM_eq⟩ : ∃ j ∈ ([1, 10] : List ℕ), 10 * 10 ^ Nat.log 10 M = j * 10 ^ Ksum := by
    have hwx := pal_at_log hpx'.1.ne_zero hpal_x; rw [hpx'.2] at hwx
    have hwy := pal_at_log hpy'.1.ne_zero hpal_y; rw [hpy'.2] at hwy
    have hwz := pal_at_log hpz'.1.ne_zero hpal_z; rw [hpz'.2] at hwz
    have hwp := pal_at_log hp.ne_zero hpal_p; rw [hp7] at hwp
    have hMlo : 10 ^ (Ksum - 1) ≤ M := by
      have h1 : 7 * 10 ^ Ksum < 16 * M := by
        rw [h16M]
        have h1x : 10 ^ Nat.log 10 x ≤ x + 1 := by linarith only [hwx.2.1]
        have h1y : 10 ^ Nat.log 10 y ≤ y + 1 := by linarith only [hwy.2.1]
        have h1z : 10 ^ Nat.log 10 z ≤ z + 1 := by linarith only [hwz.2.1]
        have h1p : 7 * 10 ^ Nat.log 10 p < p + 1 := by linarith only [hwp.2.1]
        calc
          7 * 10 ^ Ksum = 10 ^ Nat.log 10 x * 10 ^ Nat.log 10 y * 10 ^ Nat.log 10 z * (7 * 10 ^ Nat.log 10 p) := by
                unfold Ksum; rw [pow_add, pow_add, pow_add]; ring
          _ < (x + 1) * (y + 1) * (z + 1) * (p + 1) :=
                lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul h1x h1y) h1z))
                  (Nat.mul_lt_mul_of_pos_left h1p (by positivity))
      have hpow : 10 ^ Ksum = 10 * 10 ^ (Ksum - 1) := by rw [← pow_succ', Nat.sub_add_cancel hKsum_pos]
      rw [hpow] at h1; omega
    have hMhi : M < 10 * 10 ^ Ksum := by
      have h1 : 16 * M ≤ 64 * 10 ^ Ksum := by
        rw [h16M]
        have h1x : x + 1 ≤ 2 * 10 ^ Nat.log 10 x := by linarith only [hwx.2.2]
        have h1y : y + 1 ≤ 2 * 10 ^ Nat.log 10 y := by linarith only [hwy.2.2]
        have h1z : z + 1 ≤ 2 * 10 ^ Nat.log 10 z := by linarith only [hwz.2.2]
        have h1p : p + 1 ≤ 8 * 10 ^ Nat.log 10 p := by linarith only [hwp.2.2]
        calc
          (x + 1) * (y + 1) * (z + 1) * (p + 1)
              ≤ (2 * 10 ^ Nat.log 10 x) * (2 * 10 ^ Nat.log 10 y) * (2 * 10 ^ Nat.log 10 z) * (8 * 10 ^ Nat.log 10 p) :=
                Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1x h1y) h1z) h1p
          _ = 64 * 10 ^ Ksum := by unfold Ksum; rw [pow_add, pow_add, pow_add]; ring
      have hpos : 0 < 10 ^ Ksum := by positivity
      omega
    by_cases hlt : M < 10 ^ Ksum
    · refine ⟨1, by simp, ?_⟩
      have hlog : Nat.log 10 M = Ksum - 1 := Nat.log_eq_of_pow_le_of_lt_pow hMlo
        (by rwa [Nat.sub_add_cancel hKsum_pos])
      rw [hlog, ← pow_succ', Nat.sub_add_cancel hKsum_pos, one_mul]
    · refine ⟨10, by simp, ?_⟩
      have hlog : Nat.log 10 M = Ksum := Nat.log_eq_of_pow_le_of_lt_pow (by omega)
        (by simpa [pow_succ, mul_comm] using hMhi)
      rw [hlog]
  -- Ordering of rev d for all d <= 10:
  have hrev_mono (d : ℕ) (hd : d ≤ 10) (a b : ℕ) (h : rev 10 a ≤ rev 10 b) : rev d a ≤ rev d b := by
    have h1 := rev_add rev rz rs d (10 - d) a
    have h2 := rev_add rev rz rs d (10 - d) b
    rw [Nat.add_sub_of_le hd] at h1 h2
    have hr1 : rev (10 - d) (a / 10 ^ d) < 10 ^ (10 - d) := rev_small rev rz rs _ _
    have hr2 : rev (10 - d) (b / 10 ^ d) < 10 ^ (10 - d) := rev_small rev rz rs _ _
    have hpos : 0 < 10 ^ (10 - d) := by positivity
    nlinarith only [h, h1, h2, hr1, hr2, hpos]
  have hr3_step (d : ℕ) (hd2 : 2 ≤ d) (hd10 : d ≤ 10)
      (prev curr : List (ℕ × ℕ × ℕ × ℕ))
      (hprev : (x % 10 ^ (d - 1), y % 10 ^ (d - 1), z % 10 ^ (d - 1), p % 10 ^ (d - 1)) ∈ prev)
      (hcov : (prev.all fun t =>
        let D := 10 ^ (d - 1)
        let mod := 5 * D
        let D3_16 := 16 * D ^ 3
        let rev : ℕ → ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
          (fun h f n => n % 10 * 10 ^ h + f (n / 10))
        ([(t.1, t.2.1, t.2.2.1), (t.1 + D, t.2.1, t.2.2.1),
          (t.1, t.2.1 + D, t.2.2.1), (t.1, t.2.1, t.2.2.1 + D)] : List (ℕ × ℕ × ℕ)).all fun xyz =>
          let xv := xyz.1; let yv := xyz.2.1; let zv := xyz.2.2
          let xyv := (xv * yv) % (10 ^ d)
          let uv := (xyv * zv) % (10 ^ d)
          let c1 := (List.range d).all fun k =>
            ((List.range (k + 1)).foldl (fun acc i => acc + (xv / 10 ^ i % 10) * (yv / 10 ^ (k - i) % 10)) 0) ≤ 1
          let c2 := (List.range d).all fun k =>
            ((List.range (k + 1)).foldl (fun acc i => acc + (xyv / 10 ^ i % 10) * (zv / 10 ^ (k - i) % 10)) 0) ≤ 1
          let ord := Nat.ble (rev d xv) (rev d yv) && Nat.ble (rev d yv) (rev d zv)
          !(c1 && c2 && ord) ||
            let optU := fun v : ℕ =>
              let a := rev d v
              (a, a + 1) ::
                (if 2 ≤ d ∧ v = 11 then [(12 * (D / 10), 12 * (D / 10))] else []) ++
                (if 3 ≤ d ∧ v = 101 then [(102 * (D / 100), 102 * (D / 100))] else []) ++
                (if d = 10 ∧ 10 ^ 8 ≤ v ∧ v < 10 ^ 9 ∧ a * 10 ^ 8 = v * 10 ^ 9 then [(a + 10, a + 10)] else [])
            let ox := optU xv; let oy := optU yv; let oz := optU zv
            let mxyz := (((xv + 1) / 2) * ((yv + 1) / 2) * ((zv + 1) / 2)) % mod
            (List.range 10).all fun dig =>
              let pv := t.2.2.2 + dig * D
              let c3 := (List.range d).all fun k =>
                ((List.range (k + 1)).foldl (fun acc i => acc + (uv / 10 ^ i % 10) * (pv / 10 ^ (k - i) % 10)) 0) ≤ 9
              let rp := rev d pv
              let optP : List (ℕ × ℕ) :=
                (rp, rp + 1) ::
                  (([0, 2, 4, 6, 8] : List ℕ).filterMap fun Lp =>
                    if 10 ^ Lp ≤ pv ∧ pv < 10 ^ (Lp + 1) ∧ pv < D ∧ rp * 10 ^ Lp = pv * D then
                      some (rp + D / 10 ^ Lp, rp + D / 10 ^ Lp)
                    else none)
              let mmod := (mxyz * ((pv + 1) / 2)) % mod
              let ok := c3 &&
                ox.any fun X =>
                oy.any fun Y =>
                oz.any fun Z =>
                optP.any fun P =>
                  let lo := X.1 * Y.1 * Z.1 * P.1
                  let hi := X.2 * Y.2 * Z.2 * P.2
                  ([mmod, mmod + mod] : List ℕ).any fun Mend =>
                    decide (Mend % 10 ≠ 0) &&
                      let e := rev d Mend
                      ([1, 10] : List ℕ).any fun j =>
                        decide (10 * lo < (e + 1) * D3_16 * j ∧ e * D3_16 * j ≤ 10 * hi)
              !ok || decide ((xv, yv, zv, pv) ∈ curr)) = true) :
      (x % 10 ^ d, y % 10 ^ d, z % 10 ^ d, p % 10 ^ d) ∈ curr := by
    let D := 10 ^ (d - 1)
    let mod := 5 * D
    let D3_16 := 16 * D ^ 3
    have h10d : 10 * D = 10 ^ d := by unfold D; rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have hlift (n : ℕ) : n % D + (n / D % 10) * D = n % 10 ^ d := by
      have h1 := lift_digit n D; rw [h10d] at h1; linarith only [h1]
    have hsum_dig : x / D % 10 + y / D % 10 + z / D % 10 ≤ 1 := by
      have h1 := ends_le_mul (i := d - 1) hpx'.1.ne_zero hpy'.1.ne_zero hpal_x hpal_y hpal_xy
        (by rw [hpx'.2, hpy'.2]; decide) (by omega)
      have h2 := ends_le_mul (i := d - 1) (mul_ne_zero hpx'.1.ne_zero hpy'.1.ne_zero) hpz'.1.ne_zero
        hpal_xy hpal_z hpal_u (by rw [hxy1, hpz'.2]; decide) (by omega)
      rw [hpx'.2, hpy'.2] at h1
      rw [hxy1, hpz'.2] at h2
      have h3 := hbin_u (d - 1)
      unfold u D at *; omega
    have hxyz_mem : (x % 10 ^ d, y % 10 ^ d, z % 10 ^ d) ∈
        [(x % D, y % D, z % D), (x % D + D, y % D, z % D),
         (x % D, y % D + D, z % D), (x % D, y % D, z % D + D)] := by
      have hx_eq := hlift x; have hy_eq := hlift y; have hz_eq := hlift z
      have hcase : (x / D % 10 = 0 ∧ y / D % 10 = 0 ∧ z / D % 10 = 0) ∨
          (x / D % 10 = 1 ∧ y / D % 10 = 0 ∧ z / D % 10 = 0) ∨
          (x / D % 10 = 0 ∧ y / D % 10 = 1 ∧ z / D % 10 = 0) ∨
          (x / D % 10 = 0 ∧ y / D % 10 = 0 ∧ z / D % 10 = 1) := by omega
      rcases hcase with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;>
        (rw [a] at hx_eq; rw [b] at hy_eq; rw [c] at hz_eq; simp [← hx_eq, ← hy_eq, ← hz_eq])
    have hp_dig_lt : p / D % 10 < 10 := Nat.mod_lt _ (by decide)
    have hp_eq : p % 10 ^ (d - 1) + (p / D % 10) * 10 ^ (d - 1) = p % 10 ^ d := hlift p
    have hres := r3_cov d prev curr hcov _ hprev _ hxyz_mem (p / D % 10) hp_dig_lt
    dsimp only at hres
    rw [hp_eq] at hres
    apply hres
    · rw [List.all_eq_true]; intro k hk; have hkd := List.mem_range.mp hk
      rw [decide_eq_true_eq, foldl_conv_eq]
      have hseq : (∑ e ∈ antidiagonal k, ((x % 10 ^ d) / 10 ^ e.1 % 10) * ((y % 10 ^ d) / 10 ^ e.2 % 10)) =
          ∑ e ∈ antidiagonal k, (x / 10 ^ e.1 % 10) * (y / 10 ^ e.2 % 10) :=
        Finset.sum_congr rfl (fun e he => by have : e.1 + e.2 = k := by simpa using he
                                             rw [digit_mod_pow x d e.1 (by omega), digit_mod_pow y d e.2 (by omega)])
      rw [hseq, carry_free_mul hpx'.1.ne_zero hpy'.1.ne_zero hpal_x hpal_y hpal_xy (by rw [hpx'.2, hpy'.2]; decide) k]
      exact hbin_xy k
    · have hxy_mod : (x % 10 ^ d * (y % 10 ^ d)) % 10 ^ d = (x * y) % 10 ^ d := (Nat.mul_mod x y _).symm
      rw [hxy_mod, List.all_eq_true]; intro k hk; have hkd := List.mem_range.mp hk
      rw [decide_eq_true_eq, foldl_conv_eq]
      have hseq : (∑ e ∈ antidiagonal k, (((x * y) % 10 ^ d) / 10 ^ e.1 % 10) * ((z % 10 ^ d) / 10 ^ e.2 % 10)) =
          ∑ e ∈ antidiagonal k, ((x * y) / 10 ^ e.1 % 10) * (z / 10 ^ e.2 % 10) :=
        Finset.sum_congr rfl (fun e he => by have : e.1 + e.2 = k := by simpa using he
                                             rw [digit_mod_pow (x * y) d e.1 (by omega), digit_mod_pow z d e.2 (by omega)])
      rw [hseq, carry_free_mul (mul_ne_zero hpx'.1.ne_zero hpy'.1.ne_zero) hpz'.1.ne_zero hpal_xy hpal_z hpal_u (by rw [hxy1, hpz'.2]; decide) k]
      exact hbin_u k
    · have hxy_mod : (x % 10 ^ d * (y % 10 ^ d)) % 10 ^ d = (x * y) % 10 ^ d := (Nat.mul_mod x y _).symm
      have hu_mod : ((x % 10 ^ d * (y % 10 ^ d)) % 10 ^ d * (z % 10 ^ d)) % 10 ^ d = u % 10 ^ d := by
        rw [hxy_mod, ← Nat.mul_mod]
      rw [hu_mod, List.all_eq_true]; intro k hk; have hkd := List.mem_range.mp hk
      rw [decide_eq_true_eq, foldl_conv_eq]
      have hseq : (∑ e ∈ antidiagonal k, ((u % 10 ^ d) / 10 ^ e.1 % 10) * ((p % 10 ^ d) / 10 ^ e.2 % 10)) =
          ∑ e ∈ antidiagonal k, (u / 10 ^ e.1 % 10) * (p / 10 ^ e.2 % 10) :=
        Finset.sum_congr rfl (fun e he => by have : e.1 + e.2 = k := by simpa using he
                                             rw [digit_mod_pow u d e.1 (by omega), digit_mod_pow p d e.2 (by omega)])
      rw [hseq, carry_free_mul hu_ne hp.ne_zero hpal_u hpal_p hpal_up (by rw [hu1, hp7]; decide) k]
      have := Nat.mod_lt (u * p / 10 ^ k) (by decide : 0 < 10); omega
    · change rev d (x % 10 ^ d) ≤ rev d (y % 10 ^ d)
      rw [rev_mod rev rz rs d x, rev_mod rev rz rs d y]; exact hrev_mono d hd10 x y hord1
    · change rev d (y % 10 ^ d) ≤ rev d (z % 10 ^ d)
      rw [rev_mod rev rz rs d y, rev_mod rev rz rs d z]; exact hrev_mono d hd10 y z hord2
    · obtain ⟨X, hXm, hXlo, hXhi⟩ := pal_u1_opt hpx'.1 hpal_x hpx'.2 hbin_x (by omega) hd10
      obtain ⟨Y, hYm, hYlo, hYhi⟩ := pal_u1_opt hpy'.1 hpal_y hpy'.2 hbin_y (by omega) hd10
      obtain ⟨Z, hZm, hZlo, hZhi⟩ := pal_u1_opt hpz'.1 hpal_z hpz'.2 hbin_z (by omega) hd10
      obtain ⟨P, hPm, hPlo, hPhi⟩ := pal_p7_opt hp hpal_p hp7 (by omega) hd10
      have hMmod : M % mod = (((x % 10 ^ d + 1) / 2) * ((y % 10 ^ d + 1) / 2) *
          ((z % 10 ^ d + 1) / 2) * ((p % 10 ^ d + 1) / 2)) % mod := by
        unfold M
        rw [Nat.mul_mod, Nat.mul_mod (((x + 1) / 2) * ((y + 1) / 2)), Nat.mul_mod ((x + 1) / 2)]
        rw [half_mod_five_pow (n := x) (d := d) (by omega) (by have := hpx'.2; omega),
            half_mod_five_pow (n := y) (d := d) (by omega) (by have := hpy'.2; omega),
            half_mod_five_pow (n := z) (d := d) (by omega) (by have := hpz'.2; omega),
            half_mod_five_pow (n := p) (d := d) (by omega) (by omega)]
        rw [← Nat.mul_mod ((x % 10 ^ d + 1) / 2), ← Nat.mul_mod (((x % 10 ^ d + 1) / 2) * _), ← Nat.mul_mod]
      have hMend_mem : M % 10 ^ d ∈ [M % mod, M % mod + mod] := by
        have h10d' : 10 ^ d = 2 * mod := by unfold mod; linarith only [h10d]
        have hmod_eq : M % 10 ^ d % mod = M % mod := Nat.mod_mod_of_dvd M (by rw [h10d']; exact dvd_mul_left mod 2)
        have hlt := Nat.mod_lt M (show 0 < 10 ^ d by positivity)
        by_cases h : M % 10 ^ d < mod
        · exact List.mem_cons.mpr (Or.inl (by rw [← hmod_eq, Nat.mod_eq_of_lt h]))
        · refine List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl ?_)))
          have : M % 10 ^ d % mod = M % 10 ^ d - mod := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
      have hMw := high_window rev rz rs hMne hMpal' rfl (d - 1)
      rw [Nat.sub_add_cancel (by omega), ← rev_mod rev rz rs d M] at hMw
      have hpow_ks : 10 ^ Nat.log 10 x * 10 ^ Nat.log 10 y * 10 ^ Nat.log 10 z * 10 ^ Nat.log 10 p = 10 ^ Ksum := by
        unfold Ksum; rw [pow_add, pow_add, pow_add]
      have hprod_lo : (X.1 * Y.1 * Z.1 * P.1) * 10 ^ Ksum ≤ 16 * M * D ^ 4 := by
        have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hXlo hYlo) hZlo) hPlo
        calc
          (X.1 * Y.1 * Z.1 * P.1) * 10 ^ Ksum
              = (X.1 * 10 ^ Nat.log 10 x) * (Y.1 * 10 ^ Nat.log 10 y) *
                (Z.1 * 10 ^ Nat.log 10 z) * (P.1 * 10 ^ Nat.log 10 p) := by rw [← hpow_ks]; ring
          _ ≤ ((x + 1) * D) * ((y + 1) * D) * ((z + 1) * D) * ((p + 1) * D) := h
          _ = ((x + 1) * (y + 1) * (z + 1) * (p + 1)) * D ^ 4 := by ring
          _ = 16 * M * D ^ 4 := by rw [← h16M]
      have hprod_hi : 16 * M * D ^ 4 ≤ (X.2 * Y.2 * Z.2 * P.2) * 10 ^ Ksum := by
        have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hXhi hYhi) hZhi) hPhi
        calc
          16 * M * D ^ 4 = ((x + 1) * (y + 1) * (z + 1) * (p + 1)) * D ^ 4 := by rw [h16M]
          _ = ((x + 1) * D) * ((y + 1) * D) * ((z + 1) * D) * ((p + 1) * D) := by ring
          _ ≤ (X.2 * 10 ^ Nat.log 10 x) * (Y.2 * 10 ^ Nat.log 10 y) *
              (Z.2 * 10 ^ Nat.log 10 z) * (P.2 * 10 ^ Nat.log 10 p) := h
          _ = (X.2 * Y.2 * Z.2 * P.2) * 10 ^ Ksum := by rw [← hpow_ks]; ring
      refine ⟨X, hXm, Y, hYm, Z, hZm, P, hPm, M % 10 ^ d, hMmod ▸ hMend_mem,
        by rw [Nat.mod_mod_of_dvd M (dvd_pow_self 10 (by omega))]; exact hM10, jM, hjM_mem, ?_, ?_⟩
      · apply Nat.lt_of_mul_lt_mul_right (a := 10 ^ Ksum)
        have hlt := Nat.mul_lt_mul_of_pos_left hMw.2 (show 0 < 10 * 16 * D ^ 3 by positivity)
        calc
          10 * (X.1 * Y.1 * Z.1 * P.1) * 10 ^ Ksum = 10 * ((X.1 * Y.1 * Z.1 * P.1) * 10 ^ Ksum) := by ring
          _ ≤ 10 * (16 * M * D ^ 4) := Nat.mul_le_mul_left 10 hprod_lo
          _ = 10 * 16 * D ^ 3 * (M * D) := by ring
          _ < 10 * 16 * D ^ 3 * ((rev d (M % 10 ^ d) + 1) * 10 ^ Nat.log 10 M) := hlt
          _ = (rev d (M % 10 ^ d) + 1) * (16 * D ^ 3) * (10 * 10 ^ Nat.log 10 M) := by ring
          _ = (rev d (M % 10 ^ d) + 1) * D3_16 * jM * 10 ^ Ksum := by rw [hjM_eq]; unfold D3_16; ring
      · apply Nat.le_of_mul_le_mul_right _ (show 0 < 10 ^ Ksum by positivity)
        have hle := Nat.mul_le_mul_left (10 * 16 * D ^ 3) hMw.1
        calc
          rev d (M % 10 ^ d) * D3_16 * jM * 10 ^ Ksum
              = rev d (M % 10 ^ d) * (16 * D ^ 3) * (jM * 10 ^ Ksum) := by unfold D3_16; ring
          _ = rev d (M % 10 ^ d) * (16 * D ^ 3) * (10 * 10 ^ Nat.log 10 M) := by rw [← hjM_eq]
          _ = 10 * 16 * D ^ 3 * (rev d (M % 10 ^ d) * 10 ^ Nat.log 10 M) := by ring
          _ ≤ 10 * 16 * D ^ 3 * (M * D) := hle
          _ = 10 * (16 * M * D ^ 4) := by ring
          _ ≤ 10 * ((X.2 * Y.2 * Z.2 * P.2) * 10 ^ Ksum) := Nat.mul_le_mul_left 10 hprod_hi
          _ = 10 * (X.2 * Y.2 * Z.2 * P.2) * 10 ^ Ksum := by ring
  -- Run the 9 exact depth transitions using standalone pre-checked coverage lemmas:
  have hm10 : (x % 10 ^ 10, y % 10 ^ 10, z % 10 ^ 10, p % 10 ^ 10) ∈
      ([(1, 1, 101, 1133333147), (1, 1, 101, 3133333147), (1, 1, 101, 1333333147), (1, 1, 101, 3333333147)] :
        List (ℕ × ℕ × ℕ × ℕ)) := by
    obtain ⟨hc2, hc3, hc4, hc5⟩ := r3_cov_2_5
    obtain ⟨hc6, hc7, hc8, hc9, hc10⟩ := r3_cov_6_10
    have hm1 : (x % 10 ^ 1, y % 10 ^ 1, z % 10 ^ 1, p % 10 ^ 1) ∈ ([(1, 1, 1, 7)] : List (ℕ × ℕ × ℕ × ℕ)) := by
      simp [hpx'.2, hpy'.2, hpz'.2, hp7]
    have hm2 := hr3_step 2 (by decide) (by decide) _ _ hm1 hc2
    have hm3 := hr3_step 3 (by decide) (by decide) _ _ hm2 hc3
    have hm4 := hr3_step 4 (by decide) (by decide) _ _ hm3 hc4
    have hm5 := hr3_step 5 (by decide) (by decide) _ _ hm4 hc5
    have hm6 := hr3_step 6 (by decide) (by decide) _ _ hm5 hc6
    have hm7 := hr3_step 7 (by decide) (by decide) _ _ hm6 hc7
    have hm8 := hr3_step 8 (by decide) (by decide) _ _ hm7 hc8
    have hm9 := hr3_step 9 (by decide) (by decide) _ _ hm8 hc9
    exact hr3_step 10 (by decide) (by decide) _ _ hm9 hc10
  clear hr3_step hrev_mono
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm10
  have hx10 : x % 10 ^ 10 = 1 := by rcases hm10 with h | h | h | h <;> exact h.1
  have hy10 : y % 10 ^ 10 = 1 := by rcases hm10 with h | h | h | h <;> exact h.2.1
  have hz10 : z % 10 ^ 10 = 101 := by rcases hm10 with h | h | h | h <;> exact h.2.2.1
  have hp10_mem : p % 10 ^ 10 ∈ ([1133333147, 3133333147, 1333333147, 3333333147] : List ℕ) := by
    rcases hm10 with h | h | h | h <;> rw [h.2.2.2] <;> simp
  exact ⟨x, y, z, hxy, hxz, hyz, hS3, hx10, hy10, hz10, hp10_mem, jM, hjM_mem, hjM_eq⟩

-- Eliminate r = 3, p % 10 = 7 completely (z = 101 + 3-state (Z, C) tail automaton):
private lemma p7_no_r3 {S : Finset ℕ} {p : ℕ} (hr3 : S.card = 3)
    (hS : ∀ x ∈ S, Nat.Prime x ∧ x % 10 = 1) (hp : p.Prime) (hp7 : p % 10 = 7)
    (hbin : ∀ i, (∏ x ∈ S, x) / 10 ^ i % 10 ≤ 1)
    (hpal : ∀ d ∈ ((∏ x ∈ S, x) * p).divisors, Pal d)
    (hMpal : Pal ((∏ x ∈ S, (x + 1) / 2) * ((p + 1) / 2))) : False := by
  let rev := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun h f n => n % 10 * 10 ^ h + f (n / 10))
  have rz : ∀ n, rev 0 n = 0 := fun _ => rfl
  have rs : ∀ h n, rev (h + 1) n = n % 10 * 10 ^ h + rev h (n / 10) := fun _ _ => rfl
  obtain ⟨x, y, z, hxy, hxz, hyz, hS3, hx10, hy10, hz10, hp10_mem, jM, hjM_mem, hjM_eq⟩ :=
    p7_r3_prefix hr3 hS hp hp7 hbin hpal hMpal
  have hxS : x ∈ S := by rw [hS3]; simp
  have hyS : y ∈ S := by rw [hS3]; simp
  have hzS : z ∈ S := by rw [hS3]; simp
  have hpx' := hS x hxS; have hpy' := hS y hyS; have hpz' := hS z hzS
  have hu_eq : ∏ w ∈ S, w = x * y * z := by
    rw [hS3, prod_insert (by simp [hxy, hxz]), prod_pair hyz]; ring
  have hm_eq : ∏ w ∈ S, (w + 1) / 2 = ((x + 1) / 2) * ((y + 1) / 2) * ((z + 1) / 2) := by
    rw [hS3, prod_insert (by simp [hxy, hxz]), prod_pair hyz]; ring
  let u := x * y * z
  let M := ((x + 1) / 2) * ((y + 1) / 2) * ((z + 1) / 2) * ((p + 1) / 2)
  let Ksum := Nat.log 10 x + Nat.log 10 y + Nat.log 10 z + Nat.log 10 p
  have hMpal' : Pal M := by simpa only [hm_eq] using hMpal
  have hpal_x : Pal x := by simpa using pal_of_subset_prod hS hp hpal (Finset.singleton_subset_iff.mpr hxS)
  have hpal_y : Pal y := by simpa using pal_of_subset_prod hS hp hpal (Finset.singleton_subset_iff.mpr hyS)
  have hpal_z : Pal z := by simpa using pal_of_subset_prod hS hp hpal (Finset.singleton_subset_iff.mpr hzS)
  have hpal_xy : Pal (x * y) := by
    have := pal_of_subset_prod hS hp hpal (show ({x, y} : Finset ℕ) ⊆ S by intro w hw; simp at hw; rcases hw with rfl | rfl <;> assumption)
    rwa [prod_pair hxy] at this
  have hpal_u : Pal u := by simpa only [hu_eq] using pal_of_subset_prod hS hp hpal Subset.rfl
  have hpal_p : Pal p := by
    have := pal_of_subset_mul_p hS hp hpal (Finset.empty_subset S); simpa using this
  have hpal_up : Pal (u * p) := by simpa only [hu_eq] using pal_of_subset_mul_p hS hp hpal Subset.rfl
  have hbin_x : ∀ i, x / 10 ^ i % 10 ≤ 1 := mem_binary hS hp hbin hpal hxS
  have hbin_y : ∀ i, y / 10 ^ i % 10 ≤ 1 := mem_binary hS hp hbin hpal hyS
  have hbin_z : ∀ i, z / 10 ^ i % 10 ≤ 1 := mem_binary hS hp hbin hpal hzS
  have hbin_xy : ∀ i, (x * y) / 10 ^ i % 10 ≤ 1 := by
    have := subset_binary hS hp hbin hpal (show ({x, y} : Finset ℕ) ⊆ S by intro w hw; simp at hw; rcases hw with rfl | rfl <;> assumption)
    simpa [prod_pair hxy] using this
  have hxy1 : (x * y) % 10 = 1 := by rw [Nat.mul_mod, hpx'.2, hpy'.2]
  have hu1 : u % 10 = 1 := by unfold u; rw [Nat.mul_mod, hxy1, hpz'.2]
  have hu_ne : u ≠ 0 := by unfold u; exact mul_ne_zero (mul_ne_zero hpx'.1.ne_zero hpy'.1.ne_zero) hpz'.1.ne_zero
  have hMne : M ≠ 0 := by
    have hx2 : 0 < (x + 1) / 2 := by have := hpx'.1.two_le; omega
    have hy2 : 0 < (y + 1) / 2 := by have := hpy'.1.two_le; omega
    have hz2 : 0 < (z + 1) / 2 := by have := hpz'.1.two_le; omega
    have hp2 : 0 < (p + 1) / 2 := by have := hp.two_le; omega
    unfold M; positivity
  have h16M : 16 * M = (x + 1) * (y + 1) * (z + 1) * (p + 1) := by
    have hx2 : 2 * ((x + 1) / 2) = x + 1 := by have := hpx'.2; omega
    have hy2 : 2 * ((y + 1) / 2) = y + 1 := by have := hpy'.2; omega
    have hz2 : 2 * ((z + 1) / 2) = z + 1 := by have := hpz'.2; omega
    have hp2 : 2 * ((p + 1) / 2) = p + 1 := by omega
    unfold M
    calc
      16 * (((x + 1) / 2) * ((y + 1) / 2) * ((z + 1) / 2) * ((p + 1) / 2))
          = (2 * ((x + 1) / 2)) * (2 * ((y + 1) / 2)) * (2 * ((z + 1) / 2)) * (2 * ((p + 1) / 2)) := by ring
      _ = (x + 1) * (y + 1) * (z + 1) * (p + 1) := by rw [hx2, hy2, hz2, hp2]
  have hp1000 : p % 1000 = 147 := by
    have hmem := hp10_mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    have : p % 10 ^ 10 % 1000 = 147 := by
      rcases hmem with h | h | h | h <;> rw [h]
    rwa [Nat.mod_mod_of_dvd p ⟨10 ^ 7, by norm_num⟩] at this
  have hp_ge9 : 9 ≤ Nat.log 10 p := by
    apply Nat.le_log_of_pow_le (by decide)
    have hmem := hp10_mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    have : 10 ^ 9 ≤ p % 10 ^ 10 := by
      rcases hmem with h | h | h | h <;> rw [h] <;> norm_num
    exact this.trans (Nat.mod_le p _)
  -- Deduce z = 101 (long z fails at d = 10):
  have hz_eq : z = 101 := by
    by_contra hne
    have hz8 : 10 ^ 8 ≤ z := no_mid_bin_prime hpz'.1 hpal_z hpz'.2 hbin_z (by omega) hne
    have hkz9 : 9 ≤ Nat.log 10 z := by
      have hev : Even (Nat.log 10 z) := prime_log_even hpz'.1 (by omega) hpal_z
      have h8 : 8 ≤ Nat.log 10 z := Nat.le_log_of_pow_le (by decide) hz8
      have hne8 : Nat.log 10 z ≠ 8 := by
        intro h8eq
        have hlt9 : z < 10 ^ 9 := by
          have := Nat.lt_pow_succ_log_self (by decide : 1 < 10) z; rwa [h8eq] at this
        have : z = 101 := by
          have := Nat.mod_eq_of_lt (hlt9.trans (by norm_num : 10 ^ 9 < 10 ^ 10)); omega
        exact hne this
      obtain ⟨m, hm⟩ := hev; omega
    have hkx9 : 9 ≤ Nat.log 10 x := Nat.le_log_of_pow_le (by decide) (by
      by_contra! hlt
      exact hpx'.1.ne_one ((Nat.mod_eq_of_lt (hlt.trans (by norm_num : 10 ^ 9 < 10 ^ 10))).symm.trans hx10))
    have hky9 : 9 ≤ Nat.log 10 y := Nat.le_log_of_pow_le (by decide) (by
      by_contra! hlt
      exact hpy'.1.ne_one ((Nat.mod_eq_of_lt (hlt.trans (by norm_num : 10 ^ 9 < 10 ^ 10))).symm.trans hy10))
    have hwx := high_window rev rz rs hpx'.1.ne_zero hpal_x rfl 9
    have hwy := high_window rev rz rs hpy'.1.ne_zero hpal_y rfl 9
    have hwz := high_window rev rz rs hpz'.1.ne_zero hpal_z rfl 9
    have hwp := high_window rev rz rs hp.ne_zero hpal_p rfl 9
    have hrx : rev 10 x = 10 ^ 9 := by rw [← rev_mod rev rz rs 10 x, hx10]; rfl
    have hry : rev 10 y = 10 ^ 9 := by rw [← rev_mod rev rz rs 10 y, hy10]; rfl
    have hrz : rev 10 z = 1010000000 := by rw [← rev_mod rev rz rs 10 z, hz10]; rfl
    have hrp : rev 10 p = rev 10 (p % 10 ^ 10) := (rev_mod rev rz rs 10 p).symm
    have hix := inc_window hkx9 hwx.2; have hiy := inc_window hky9 hwy.2
    have hiz := inc_window hkz9 hwz.2; have hip := inc_window hp_ge9 hwp.2
    change rev 10 x * _ ≤ _ ∧ _ < (rev 10 x + 1) * _ at hwx
    change rev 10 y * _ ≤ _ ∧ _ < (rev 10 y + 1) * _ at hwy
    change rev 10 z * _ ≤ _ ∧ _ < (rev 10 z + 1) * _ at hwz
    change rev 10 p * _ ≤ _ ∧ _ < (rev 10 p + 1) * _ at hwp
    change _ ≤ (rev 10 x + 1) * _ at hix; change _ ≤ (rev 10 y + 1) * _ at hiy
    change _ ≤ (rev 10 z + 1) * _ at hiz; change _ ≤ (rev 10 p + 1) * _ at hip
    rw [hrx] at hwx hix; rw [hry] at hwy hiy; rw [hrz] at hwz hiz; rw [hrp] at hwp hip
    have hMw := high_window rev rz rs hMne hMpal' rfl 9
    change rev 10 M * _ ≤ _ ∧ _ < (rev 10 M + 1) * _ at hMw
    rw [← rev_mod rev rz rs 10 M] at hMw
    let D := 10 ^ 9; let mod := 5 * D; let D3_16 := 16 * D ^ 3
    have hMmod : M % mod = (51 * ((p % 10 ^ 10 + 1) / 2)) % mod := by
      unfold M
      have hx' : ((x + 1) / 2) % mod = 1 := by
        rw [half_mod_five_pow (n := x) (d := 10) (by decide) (by have := hpx'.2; omega), hx10]
        norm_num
      have hy' : ((y + 1) / 2) % mod = 1 := by
        rw [half_mod_five_pow (n := y) (d := 10) (by decide) (by have := hpy'.2; omega), hy10]
        norm_num
      have hz' : ((z + 1) / 2) % mod = 51 := by
        rw [half_mod_five_pow (n := z) (d := 10) (by decide) (by have := hpz'.2; omega), hz10]
        norm_num
      have hp' : ((p + 1) / 2) % mod = ((p % 10 ^ 10 + 1) / 2) % mod :=
        half_mod_five_pow (n := p) (d := 10) (by decide) (by omega)
      rw [Nat.mul_mod, Nat.mul_mod (((x + 1) / 2) * _), Nat.mul_mod ((x + 1) / 2),
          hx', hy', hz', hp']
      have h1m : 1 % mod = 1 := Nat.mod_eq_of_lt (by unfold mod D; norm_num)
      have h51m : 51 % mod = 51 := Nat.mod_eq_of_lt (by unfold mod D; norm_num)
      rw [one_mul, h1m, one_mul, h51m]
      conv_rhs => rw [Nat.mul_mod, h51m]
    have hMend_mem : M % 10 ^ 10 ∈ [M % mod, M % mod + mod] := by
      have h10d' : 10 ^ 10 = 2 * mod := by unfold mod D; norm_num
      have hmod_eq : M % 10 ^ 10 % mod = M % mod := Nat.mod_mod_of_dvd M (by rw [h10d']; exact dvd_mul_left mod 2)
      have hlt := Nat.mod_lt M (by positivity : 0 < 10 ^ 10)
      by_cases h : M % 10 ^ 10 < mod
      · exact List.mem_cons.mpr (Or.inl (by rw [← hmod_eq, Nat.mod_eq_of_lt h]))
      · refine List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl ?_)))
        have hge : mod ≤ M % 10 ^ 10 := Nat.le_of_not_lt h
        have hsub : M % 10 ^ 10 - mod < mod :=
          Nat.sub_lt_left_of_lt_add hge (by rw [← two_mul, ← h10d']; exact hlt)
        have : M % 10 ^ 10 % mod = M % 10 ^ 10 - mod := by
          rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub]
        rw [← hmod_eq, this, Nat.sub_add_cancel hge]
    apply r3_kill_long (p % 10 ^ 10) hp10_mem (M % 10 ^ 10) (hMmod ▸ hMend_mem) jM hjM_mem
    have hpow_ks : 10 ^ Nat.log 10 x * 10 ^ Nat.log 10 y * 10 ^ Nat.log 10 z * 10 ^ Nat.log 10 p = 10 ^ Ksum := by
      unfold Ksum; rw [pow_add, pow_add, pow_add]
    have hlo_p : (10 ^ 9 * 10 ^ 9 * 1010000000 * rev 10 (p % 10 ^ 10)) * 10 ^ Ksum ≤ 16 * M * D ^ 4 := by
      have h1 : 10 ^ 9 * 10 ^ Nat.log 10 x ≤ (x + 1) * D := hwx.1.trans (Nat.mul_le_mul_right D (Nat.le_succ x))
      have h2 : 10 ^ 9 * 10 ^ Nat.log 10 y ≤ (y + 1) * D := hwy.1.trans (Nat.mul_le_mul_right D (Nat.le_succ y))
      have h3 : 1010000000 * 10 ^ Nat.log 10 z ≤ (z + 1) * D := hwz.1.trans (Nat.mul_le_mul_right D (Nat.le_succ z))
      have h4 : rev 10 (p % 10 ^ 10) * 10 ^ Nat.log 10 p ≤ (p + 1) * D := hwp.1.trans (Nat.mul_le_mul_right D (Nat.le_succ p))
      have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4
      calc
        (10 ^ 9 * 10 ^ 9 * 1010000000 * rev 10 (p % 10 ^ 10)) * 10 ^ Ksum
            = (10 ^ 9 * 10 ^ Nat.log 10 x) * (10 ^ 9 * 10 ^ Nat.log 10 y) *
              (1010000000 * 10 ^ Nat.log 10 z) * (rev 10 (p % 10 ^ 10) * 10 ^ Nat.log 10 p) := by rw [← hpow_ks]; ring
        _ ≤ ((x + 1) * D) * ((y + 1) * D) * ((z + 1) * D) * ((p + 1) * D) := h
        _ = 16 * M * D ^ 4 := by rw [h16M]; ring
    have hhi_p : 16 * M * D ^ 4 ≤ ((10 ^ 9 + 1) * (10 ^ 9 + 1) * (1010000000 + 1) * (rev 10 (p % 10 ^ 10) + 1)) * 10 ^ Ksum := by
      have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hix hiy) hiz) hip
      calc
        16 * M * D ^ 4 = ((x + 1) * D) * ((y + 1) * D) * ((z + 1) * D) * ((p + 1) * D) := by rw [h16M]; ring
        _ ≤ _ := h
        _ = _ := by rw [← hpow_ks]; ring
    constructor
    · apply Nat.lt_of_mul_lt_mul_right (a := 10 ^ Ksum)
      have hlt := Nat.mul_lt_mul_of_pos_left hMw.2 (show 0 < 10 * 16 * D ^ 3 by positivity)
      calc
        10 * (10 ^ 9 * 10 ^ 9 * 1010000000 * rev 10 (p % 10 ^ 10)) * 10 ^ Ksum
            ≤ 10 * (16 * M * D ^ 4) := by rw [mul_assoc]; exact Nat.mul_le_mul_left 10 hlo_p
        _ = 10 * 16 * D ^ 3 * (M * D) := by ring
        _ < 10 * 16 * D ^ 3 * ((rev 10 (M % 10 ^ 10) + 1) * 10 ^ Nat.log 10 M) := hlt
        _ = (rev 10 (M % 10 ^ 10) + 1) * D3_16 * (10 * 10 ^ Nat.log 10 M) := by unfold D3_16; ring
        _ = (rev 10 (M % 10 ^ 10) + 1) * D3_16 * jM * 10 ^ Ksum := by rw [hjM_eq]; ring
    · apply Nat.le_of_mul_le_mul_right _ (show 0 < 10 ^ Ksum by positivity)
      have hle := Nat.mul_le_mul_left (10 * 16 * D ^ 3) hMw.1
      calc
        rev 10 (M % 10 ^ 10) * D3_16 * jM * 10 ^ Ksum
            = rev 10 (M % 10 ^ 10) * (16 * D ^ 3) * (jM * 10 ^ Ksum) := by unfold D3_16; ring
        _ = rev 10 (M % 10 ^ 10) * (16 * D ^ 3) * (10 * 10 ^ Nat.log 10 M) := by rw [← hjM_eq]
        _ = 10 * 16 * D ^ 3 * (rev 10 (M % 10 ^ 10) * 10 ^ Nat.log 10 M) := by ring
        _ ≤ 10 * 16 * D ^ 3 * (M * D) := hle
        _ = 10 * (16 * M * D ^ 4) := by ring
        _ ≤ _ := (Nat.mul_le_mul_left 10 hhi_p).trans_eq (mul_assoc 10 _ _).symm
  -- Now z = 101, x % 10^10 = 1, y % 10^10 = 1, p % 1000 = 147!
  have hx_ge10 : 10 ^ 10 ≤ x := by
    by_contra! hlt; exact hpx'.1.ne_one ((Nat.mod_eq_of_lt hlt).symm.trans hx10)
  have hy_ge10 : 10 ^ 10 ≤ y := by
    by_contra! hlt; exact hpy'.1.ne_one ((Nat.mod_eq_of_lt hlt).symm.trans hy10)
  have hex_j : ∃ j : ℕ, 1 ≤ j ∧ (x / 10 ^ j % 10 ≠ 0 ∨ y / 10 ^ j % 10 ≠ 0) := by
    refine ⟨Nat.log 10 x, Nat.le_log_of_pow_le (by decide) (by omega), Or.inl ?_⟩
    have := (pal_at_log hpx'.1.ne_zero hpal_x).2
    have hdiv : x / 10 ^ Nat.log 10 x = 1 := by
      rw [hpx'.2] at this
      exact Nat.div_eq_of_lt_le (by simpa using this.1) (by simpa using this.2)
    rw [hdiv]; decide
  classical
  let j := Nat.find hex_j
  have hj_spec := Nat.find_spec hex_j
  have hj_min : ∀ i, 1 ≤ i → i < j → x / 10 ^ i % 10 = 0 ∧ y / 10 ^ i % 10 = 0 := by
    intro i hi1 hij
    have hnot := Nat.find_min hex_j hij
    push Not at hnot
    exact hnot hi1
  have hj10 : 10 ≤ j := by
    by_contra! hlt
    have hx_d : x / 10 ^ j % 10 = 0 := by
      rw [← digit_mod_pow x 10 j hlt, hx10, Nat.div_eq_of_lt (lt_of_lt_of_le (by decide : 1 < 10 ^ 1) (Nat.pow_le_pow_right (by decide : 0 < 10) hj_spec.1))]
    have hy_d : y / 10 ^ j % 10 = 0 := by
      rw [← digit_mod_pow y 10 j hlt, hy10, Nat.div_eq_of_lt (lt_of_lt_of_le (by decide : 1 < 10 ^ 1) (Nat.pow_le_pow_right (by decide : 0 < 10) hj_spec.1))]
    rcases hj_spec.2 with h | h <;> exact h (by assumption)
  have hmod_from_zero (n k : ℕ) (hk1 : 1 ≤ k) (h0 : n % 10 = 1)
      (hz : ∀ i, 1 ≤ i → i < k → n / 10 ^ i % 10 = 0) : n % 10 ^ k = 1 := by
    induction k, hk1 using Nat.le_induction with
    | base => simpa using h0
    | succ k hk1 ih =>
      have hprev := ih (fun i hi1 hik => hz i hi1 (by omega))
      have hdig := hz k hk1 (by omega)
      have hl := lift_digit n (10 ^ k)
      rw [hprev, hdig, mul_zero, add_zero, ← pow_succ'] at hl
      exact hl.symm
  have hxj : x % 10 ^ j = 1 := hmod_from_zero x j (by omega) hpx'.2 (fun i hi1 hij => (hj_min i hi1 hij).1)
  have hyj : y % 10 ^ j = 1 := hmod_from_zero y j (by omega) hpy'.2 (fun i hi1 hij => (hj_min i hi1 hij).2)
  have hnot_both : ¬ (x / 10 ^ j % 10 = 1 ∧ y / 10 ^ j % 10 = 1) := by
    rintro ⟨h1, h2⟩
    have hle := ends_le_mul (i := j) hpx'.1.ne_zero hpy'.1.ne_zero hpal_x hpal_y hpal_xy
      (by rw [hpx'.2, hpy'.2]; decide) (by omega)
    rw [hpx'.2, hpy'.2, h1, h2] at hle
    exact absurd (hle.trans (hbin_xy j)) (by decide)
  -- Swap x, y WLOG so q / 10^j % 10 = 1, s / 10^j % 10 = 0:
  have hwlog : ∃ q s : ℕ, q.Prime ∧ s.Prime ∧ Pal q ∧ Pal s ∧ q % 10 = 1 ∧ s % 10 = 1 ∧
      (∀ i, q / 10 ^ i % 10 ≤ 1) ∧ (∀ i, s / 10 ^ i % 10 ≤ 1) ∧
      q % 10 ^ j = 1 ∧ s % 10 ^ j = 1 ∧ q / 10 ^ j % 10 = 1 ∧ s / 10 ^ j % 10 = 0 ∧
      u = q * s * 101 ∧ 8 * M = 51 * (q + 1) * (s + 1) * (p + 1) ∧
      M = ((q + 1) / 2) * ((s + 1) / 2) * 51 * ((p + 1) / 2) := by
    have hbx := hbin_x j; have hby := hbin_y j
    have hj_ne : x / 10 ^ j % 10 ≠ 0 ∨ y / 10 ^ j % 10 ≠ 0 := hj_spec.2
    rcases hj_ne with hxne | hyne
    · have hxq : x / 10 ^ j % 10 = 1 := by omega
      have hys : y / 10 ^ j % 10 = 0 := by
        by_contra hyne; exact hnot_both ⟨hxq, by omega⟩
      refine ⟨x, y, hpx'.1, hpy'.1, hpal_x, hpal_y, hpx'.2, hpy'.2, hbin_x, hbin_y, hxj, hyj, hxq, hys,
        by unfold u; rw [hz_eq], by rw [hz_eq] at h16M; linarith only [h16M], by unfold M; rw [hz_eq]⟩
    · have hyq : y / 10 ^ j % 10 = 1 := by omega
      have hxs : x / 10 ^ j % 10 = 0 := by
        by_contra hxne; exact hnot_both ⟨by omega, hyq⟩
      refine ⟨y, x, hpy'.1, hpx'.1, hpal_y, hpal_x, hpy'.2, hpx'.2, hbin_y, hbin_x, hyj, hxj, hyq, hxs,
        by unfold u; rw [hz_eq]; ring, by rw [hz_eq] at h16M; linarith only [h16M],
        by unfold M; rw [hz_eq]; ring⟩
  obtain ⟨q, s, hq_pr, hs_pr, hpal_q, hpal_s, hq1, hs1, hbin_q, hbin_s, hqj, hsj, hq_dj, hs_dj,
    hu_qs, h8M, hM_qs⟩ := hwlog
  have hsj1 : s % 10 ^ (j + 1) = 1 := by
    have hl := lift_digit s (10 ^ j)
    rw [hsj, hs_dj, mul_zero, add_zero, ← pow_succ'] at hl; exact hl.symm
  let Q := 10 ^ Nat.log 10 q
  let S0 := 10 ^ Nat.log 10 s
  let P0 := 10 ^ Nat.log 10 p
  let E := Q * S0 * P0
  have hQpos : 0 < Q := by unfold Q; positivity
  have hS0pos : 0 < S0 := by unfold S0; positivity
  have hP0pos : 0 < P0 := by unfold P0; positivity
  have hEpos : 0 < E := by unfold E; positivity
  have hq_lo : Q ≤ q := Nat.pow_log_le_self 10 hq_pr.ne_zero
  have hs_lo : S0 ≤ s := Nat.pow_log_le_self 10 hs_pr.ne_zero
  have hkq_ge : j ≤ Nat.log 10 q := Nat.le_log_of_pow_le (by decide) (by
    by_contra! hlt; exact hq_pr.ne_one ((Nat.mod_eq_of_lt hlt).symm.trans hqj))
  have hks_ge : j + 1 ≤ Nat.log 10 s := Nat.le_log_of_pow_le (by decide) (by
    by_contra! hlt; exact hs_pr.ne_one ((Nat.mod_eq_of_lt hlt).symm.trans hsj1))
  have hq_ub : 9 * (q + 1) * 10 ^ j ≤ (9 * 10 ^ j + 19) * Q :=
    bin_tail_bound hq_pr.ne_zero hpal_q hbin_q (by omega) hqj hkq_ge
  have hs_ub : 9 * (s + 1) * 10 ^ (j + 1) ≤ (9 * 10 ^ (j + 1) + 19) * S0 :=
    bin_tail_bound hs_pr.ne_zero hpal_s hbin_s (by omega) hsj1 hks_ge
  have hs_ub' : 9 * (s + 1) * 10 ^ j ≤ (9 * 10 ^ j + 2) * S0 := by
    have h1 : 10 ^ (j + 1) = 10 * 10 ^ j := by rw [pow_succ, mul_comm]
    rw [h1] at hs_ub; nlinarith only [hs_ub, hS0pos]
  -- Deduce (q+1)*(s+1) * 9 * 10^j <= (9 * 10^j + 22) * Q * S0:
  have hqs_ub : 9 * (q + 1) * (s + 1) * 10 ^ j ≤ (9 * 10 ^ j + 22) * (Q * S0) := by
    have hmul := Nat.mul_le_mul hq_ub hs_ub'
    have h10j : 38 ≤ 9 * 10 ^ j := by
      have : 10 ^ 10 ≤ 10 ^ j := Nat.pow_le_pow_right (by decide : 0 < 10) hj10
      omega
    have hpos : 0 < 9 * 10 ^ j := by positivity
    apply Nat.le_of_mul_le_mul_right _ hpos
    calc
      9 * (q + 1) * (s + 1) * 10 ^ j * (9 * 10 ^ j)
          = (9 * (q + 1) * 10 ^ j) * (9 * (s + 1) * 10 ^ j) := by ring
      _ ≤ ((9 * 10 ^ j + 19) * Q) * ((9 * 10 ^ j + 2) * S0) := hmul
      _ = ((9 * 10 ^ j) * (9 * 10 ^ j) + 21 * (9 * 10 ^ j) + 38) * (Q * S0) := by ring
      _ ≤ ((9 * 10 ^ j) * (9 * 10 ^ j) + 22 * (9 * 10 ^ j)) * (Q * S0) := by
            nlinarith only [h10j, show 0 ≤ Q * S0 by exact Nat.zero_le _]
      _ = (9 * 10 ^ j + 22) * (Q * S0) * (9 * 10 ^ j) := by ring
  -- Deduce 10^(log M) = 10 * E:
  have hwp := pal_at_log hp.ne_zero hpal_p; rw [hp7] at hwp
  have hlogM_eq : 10 ^ Nat.log 10 M = 10 * E := by
    have hloM : 10 * E ≤ M := by
      have h1 : 51 * 7 * E < 8 * M := by
        rw [h8M]
        have := Nat.mul_le_mul (Nat.mul_le_mul (by omega : Q ≤ q + 1) (by omega : S0 ≤ s + 1))
          (by omega : 7 * P0 ≤ p + 1)
        have hlt : 7 * P0 < p + 1 := by omega
        have h2 := Nat.mul_lt_mul_of_pos_left hlt (show 0 < 51 * (q + 1) * (s + 1) by positivity)
        have h3 : 51 * Q * S0 ≤ 51 * (q + 1) * (s + 1) := by nlinarith only [hq_lo, hs_lo]
        unfold E; nlinarith only [h2, h3, hP0pos]
      omega
    have hhiM : M < 100 * E := by
      have h1 : 9 * (8 * M) * 10 ^ j ≤ 51 * 8 * (9 * 10 ^ j + 22) * E := by
        have hp8 : p + 1 ≤ 8 * P0 := by omega
        calc
          9 * (8 * M) * 10 ^ j = 51 * (9 * (q + 1) * (s + 1) * 10 ^ j) * (p + 1) := by rw [h8M]; ring
          _ ≤ 51 * ((9 * 10 ^ j + 22) * (Q * S0)) * (8 * P0) :=
                Nat.mul_le_mul (Nat.mul_le_mul_left 51 hqs_ub) hp8
          _ = 51 * 8 * (9 * 10 ^ j + 22) * E := by unfold E; ring
      have h10j : 10 ^ 10 ≤ 10 ^ j := Nat.pow_le_pow_right (by decide : 0 < 10) hj10
      nlinarith only [h1, h10j, hEpos]
    have hlog : Nat.log 10 M = Nat.log 10 q + Nat.log 10 s + Nat.log 10 p + 1 := by
      have hE10 : 10 ^ (Nat.log 10 q + Nat.log 10 s + Nat.log 10 p + 1) = 10 * E := by
        unfold E Q S0 P0; rw [pow_succ, pow_add, pow_add]; ring
      apply Nat.log_eq_of_pow_le_of_lt_pow
      · rw [hE10]; exact hloM
      · rw [pow_succ, hE10]; linarith only [hhiM]
    rw [hlog, pow_succ]; unfold E Q S0 P0; rw [pow_add, pow_add]; ring
  -- Congruence 2 * M ≡ 51 * (p + 1) (mod 10^j):
  have hcong : 2 * M % 10 ^ j = (51 * (p + 1)) % 10 ^ j := by
    have hq_div : q = 1 + 10 ^ j * (q / 10 ^ j) := by
      have := (Nat.mod_add_div q (10 ^ j)).symm; rwa [hqj] at this
    have hs_div : s = 1 + 10 ^ j * (s / 10 ^ j) := by
      have := (Nat.mod_add_div s (10 ^ j)).symm; rwa [hsj] at this
    have h10j : 10 ^ j = 2 * (5 * 10 ^ (j - 1)) := by
      calc 10 ^ j = 10 * 10 ^ (j - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        _ = 2 * (5 * 10 ^ (j - 1)) := by ring
    have hqh : (q + 1) / 2 = 1 + 5 * 10 ^ (j - 1) * (q / 10 ^ j) := by
      have h2 : 2 * ((q + 1) / 2) = q + 1 := by omega
      have h3 : q + 1 = 2 * (1 + 5 * 10 ^ (j - 1) * (q / 10 ^ j)) :=
        calc q + 1 = (1 + 10 ^ j * (q / 10 ^ j)) + 1 := congrArg (· + 1) hq_div
          _ = 1 + (2 * (5 * 10 ^ (j - 1))) * (q / 10 ^ j) + 1 :=
                congrArg (fun t => 1 + t * (q / 10 ^ j) + 1) h10j
          _ = 2 * (1 + 5 * 10 ^ (j - 1) * (q / 10 ^ j)) := by ring
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (h2.trans h3)
    have hsh : (s + 1) / 2 = 1 + 5 * 10 ^ (j - 1) * (s / 10 ^ j) := by
      have h2 : 2 * ((s + 1) / 2) = s + 1 := by omega
      have h3 : s + 1 = 2 * (1 + 5 * 10 ^ (j - 1) * (s / 10 ^ j)) :=
        calc s + 1 = (1 + 10 ^ j * (s / 10 ^ j)) + 1 := congrArg (· + 1) hs_div
          _ = 1 + (2 * (5 * 10 ^ (j - 1))) * (s / 10 ^ j) + 1 :=
                congrArg (fun t => 1 + t * (s / 10 ^ j) + 1) h10j
          _ = 2 * (1 + 5 * 10 ^ (j - 1) * (s / 10 ^ j)) := by ring
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (h2.trans h3)
    have h2p : 2 * ((p + 1) / 2) = p + 1 := by omega
    have hpow2 : 10 ^ j ∣ 50 * (10 ^ (j - 1)) ^ 2 := by
      have : 50 * (10 ^ (j - 1)) ^ 2 = 10 ^ j * (5 * 10 ^ (j - 1)) := by
        rw [h10j]; ring
      rw [this]; exact dvd_mul_right _ _
    obtain ⟨w, hw⟩ := hpow2
    have h2M : 2 * M = 51 * (p + 1) + 10 ^ j * (51 * ((p + 1) / 2) * (q / 10 ^ j + s / 10 ^ j + w * (q / 10 ^ j) * (s / 10 ^ j))) := by
      rw [hM_qs, hqh, hsh]
      calc
        2 * ((1 + 5 * 10 ^ (j - 1) * (q / 10 ^ j)) * (1 + 5 * 10 ^ (j - 1) * (s / 10 ^ j)) * 51 * ((p + 1) / 2))
            = 51 * (2 * ((p + 1) / 2)) + 51 * ((p + 1) / 2) *
              ((2 * (5 * 10 ^ (j - 1))) * (q / 10 ^ j + s / 10 ^ j) +
               (50 * (10 ^ (j - 1)) ^ 2) * (q / 10 ^ j) * (s / 10 ^ j)) := by ring
        _ = 51 * (p + 1) + 10 ^ j * (51 * ((p + 1) / 2) * (q / 10 ^ j + s / 10 ^ j + w * (q / 10 ^ j) * (s / 10 ^ j))) := by
              rw [h2p, ← h10j, hw]; ring
    rw [h2M, Nat.add_mul_mod_self_left]
  -- Define Z(i) and C(i) for 1 <= i <= j:
  let Z : ℕ → ℤ := fun i => 80 * (Nat.cast (rev i M) : ℤ) - 51 * (Nat.cast (rev i p) : ℤ)
  let C : ℕ → ℤ := fun i => (51 * ((Nat.cast (p % 10 ^ i) : ℤ) + 1) - 2 * (Nat.cast (M % 10 ^ i) : ℤ)) / (10 ^ i : ℤ)
  have hC_exact (i : ℕ) (hij : i ≤ j) :
      51 * ((Nat.cast (p % 10 ^ i) : ℤ) + 1) - 2 * (Nat.cast (M % 10 ^ i) : ℤ) = (10 ^ i : ℤ) * C i := by
    have hdvd : 10 ^ i ∣ 10 ^ j := Nat.pow_dvd_pow 10 hij
    have hci : (2 * M) % 10 ^ i = (51 * (p + 1)) % 10 ^ i := by
      rw [← Nat.mod_mod_of_dvd (2 * M) hdvd, hcong, Nat.mod_mod_of_dvd _ hdvd]
    have hci' : (2 * (M % 10 ^ i)) % 10 ^ i = (51 * (p % 10 ^ i + 1)) % 10 ^ i := by
      have hp1 : (p + 1) % 10 ^ i = (p % 10 ^ i + 1) % 10 ^ i := by
        rw [Nat.add_mod p 1]; conv_rhs => rw [Nat.add_mod, Nat.mod_mod]
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, hci, Nat.mul_mod, hp1, ← Nat.mul_mod]
    have hzdvd : (10 ^ i : ℤ) ∣ 51 * ((Nat.cast (p % 10 ^ i) : ℤ) + 1) - 2 * (Nat.cast (M % 10 ^ i) : ℤ) := by
      rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod]
      have h1 : (51 * ((Nat.cast (p % 10 ^ i) : ℤ) + 1)) % (10 ^ i : ℤ) =
          (Nat.cast ((51 * (p % 10 ^ i + 1)) % 10 ^ i) : ℤ) := by push_cast; rfl
      have h2 : (2 * (Nat.cast (M % 10 ^ i) : ℤ)) % (10 ^ i : ℤ) =
          (Nat.cast ((2 * (M % 10 ^ i)) % 10 ^ i) : ℤ) := by push_cast; rfl
      rw [h1, h2, hci', sub_self, Int.zero_emod]
    unfold C; exact (Int.mul_ediv_cancel' hzdvd).symm
  -- Bounds -79 <= Z(i) <= 156 for all 1 <= i <= j with i - 1 <= Nat.log 10 p:
  have hZ_bounds (i : ℕ) (hi1 : 1 ≤ i) (hij : i ≤ j) (hip : i - 1 ≤ Nat.log 10 p) :
      -79 ≤ Z i ∧ Z i ≤ 156 := by
    have hMw := high_window rev rz rs hMne hMpal' rfl (i - 1)
    rw [Nat.sub_add_cancel hi1, hlogM_eq] at hMw
    have hpw := high_window rev rz rs hp.ne_zero hpal_p rfl (i - 1)
    rw [Nat.sub_add_cancel hi1] at hpw
    have hpinc := inc_window hip hpw.2
    constructor
    · -- Lower bound: 51 * rev i p < 80 * rev i M + 80
      have hnat : 51 * rev i p < 80 * rev i M + 80 := by
        apply Nat.lt_of_mul_lt_mul_right (a := E)
        have h1 : 51 * rev i p * E < 51 * (p + 1) * Q * S0 * 10 ^ (i - 1) := by
          have hpos_i : 0 < 10 ^ (i - 1) := by positivity
          have : rev i p * P0 < (p + 1) * 10 ^ (i - 1) :=
            hpw.1.trans_lt (by rw [add_mul, one_mul]; exact Nat.lt_add_of_pos_right hpos_i)
          calc
            51 * rev i p * E = 51 * Q * S0 * (rev i p * P0) := by unfold E; ring
            _ < 51 * Q * S0 * ((p + 1) * 10 ^ (i - 1)) := Nat.mul_lt_mul_of_pos_left this (by positivity)
            _ = 51 * (p + 1) * Q * S0 * 10 ^ (i - 1) := by ring
        have h2 : 51 * (p + 1) * Q * S0 * 10 ^ (i - 1) ≤ 8 * M * 10 ^ (i - 1) := by
          rw [h8M]
          have : Q * S0 ≤ (q + 1) * (s + 1) := Nat.mul_le_mul (by omega) (by omega)
          calc
            51 * (p + 1) * Q * S0 * 10 ^ (i - 1) = 51 * (p + 1) * 10 ^ (i - 1) * (Q * S0) := by ring
            _ ≤ 51 * (p + 1) * 10 ^ (i - 1) * ((q + 1) * (s + 1)) := Nat.mul_le_mul_left _ this
            _ = 51 * (q + 1) * (s + 1) * (p + 1) * 10 ^ (i - 1) := by ring
        have h3 : 8 * M * 10 ^ (i - 1) < (80 * rev i M + 80) * E := by
          calc
            8 * M * 10 ^ (i - 1) = 8 * (M * 10 ^ (i - 1)) := by ring
            _ < 8 * ((rev i M + 1) * (10 * E)) := Nat.mul_lt_mul_of_pos_left hMw.2 (by decide)
            _ = (80 * rev i M + 80) * E := by ring
        exact lt_trans (lt_of_lt_of_le h1 h2) h3
      unfold Z; omega
    · -- Upper bound: 80 * rev i M <= 51 * rev i p + 156
      have hnat : 80 * rev i M ≤ 51 * rev i p + 156 := by
        have hpow_ji : 10 ^ j = 10 ^ (i - 1) * 10 ^ (j - i + 1) := by
          rw [← pow_add]; congr 1; omega
        have hji10 : 10 ≤ 10 ^ (j - i + 1) := by
          have : 10 ^ 1 ≤ 10 ^ (j - i + 1) := Nat.pow_le_pow_right (by decide : 0 < 10) (by omega)
          simpa using this
        have h1 : 9 * (80 * rev i M) * E * 10 ^ (j - i + 1) ≤
            9 * (51 * rev i p + 51) * E * 10 ^ (j - i + 1) + 51 * 22 * 8 * E := by
          have hA : 9 * (80 * rev i M) * E * 10 ^ (j - i + 1) ≤ 9 * (8 * M) * 10 ^ j := by
            have := Nat.mul_le_mul_left (9 * 8) hMw.1
            have := Nat.mul_le_mul_right (10 ^ (j - i + 1)) this
            calc
              9 * (80 * rev i M) * E * 10 ^ (j - i + 1)
                  = 9 * 8 * (rev i M * (10 * E)) * 10 ^ (j - i + 1) := by ring
              _ ≤ 9 * 8 * (M * 10 ^ (i - 1)) * 10 ^ (j - i + 1) := this
              _ = 9 * (8 * M) * (10 ^ (i - 1) * 10 ^ (j - i + 1)) := by ring
              _ = 9 * (8 * M) * 10 ^ j := by rw [← hpow_ji]
          have hB : 9 * (8 * M) * 10 ^ j ≤ 9 * (51 * (p + 1) * Q * S0) * 10 ^ j + 51 * 22 * 8 * E := by
            have hp8 : p + 1 ≤ 8 * P0 := by omega
            calc
              9 * (8 * M) * 10 ^ j = 51 * (9 * (q + 1) * (s + 1) * 10 ^ j) * (p + 1) := by rw [h8M]; ring
              _ ≤ 51 * ((9 * 10 ^ j + 22) * (Q * S0)) * (p + 1) :=
                    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 51 hqs_ub)
              _ = 9 * (51 * (p + 1) * Q * S0) * 10 ^ j + 51 * 22 * (Q * S0) * (p + 1) := by ring
              _ ≤ 9 * (51 * (p + 1) * Q * S0) * 10 ^ j + 51 * 22 * (Q * S0) * (8 * P0) :=
                    Nat.add_le_add_left (Nat.mul_le_mul_left _ hp8) _
              _ = 9 * (51 * (p + 1) * Q * S0) * 10 ^ j + 51 * 22 * 8 * E := by unfold E; ring
          have hC : 9 * (51 * (p + 1) * Q * S0) * 10 ^ j ≤
              9 * (51 * rev i p + 51) * E * 10 ^ (j - i + 1) := by
            have := Nat.mul_le_mul_left (9 * 51 * Q * S0) hpinc
            have := Nat.mul_le_mul_right (10 ^ (j - i + 1)) this
            calc
              9 * (51 * (p + 1) * Q * S0) * 10 ^ j
                  = 9 * 51 * Q * S0 * ((p + 1) * 10 ^ (i - 1)) * 10 ^ (j - i + 1) := by rw [hpow_ji]; ring
              _ ≤ 9 * 51 * Q * S0 * ((rev i p + 1) * P0) * 10 ^ (j - i + 1) := this
              _ = 9 * (51 * rev i p + 51) * E * 10 ^ (j - i + 1) := by unfold E; ring
          exact hA.trans (hB.trans (Nat.add_le_add_right hC _))
        have h2 : 9 * (80 * rev i M) * 10 ^ (j - i + 1) ≤
            9 * (51 * rev i p + 51) * 10 ^ (j - i + 1) + 51 * 22 * 8 := by
          apply Nat.le_of_mul_le_mul_right _ hEpos
          calc
            9 * (80 * rev i M) * 10 ^ (j - i + 1) * E = 9 * (80 * rev i M) * E * 10 ^ (j - i + 1) := by ring
            _ ≤ 9 * (51 * rev i p + 51) * E * 10 ^ (j - i + 1) + 51 * 22 * 8 * E := h1
            _ = (9 * (51 * rev i p + 51) * 10 ^ (j - i + 1) + 51 * 22 * 8) * E := by ring
        by_contra! hgt
        have h3 : 9 * (51 * rev i p + 157) * 10 ^ (j - i + 1) ≤ 9 * (80 * rev i M) * 10 ^ (j - i + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 9 hgt)
        have h4 : 9 * (51 * rev i p + 157) * 10 ^ (j - i + 1) =
            9 * (51 * rev i p + 51) * 10 ^ (j - i + 1) + 954 * 10 ^ (j - i + 1) := by ring
        linarith only [h2, h3, h4, hji10]
      unfold Z; omega
  -- Initial state at i = 3: (Z 3, C 3) = (-31, 7)
  have hM3_274 : M % 1000 = 274 := by
    have hM500 : M % 500 = 274 := by
      have h1 : (2 * M) % 1000 = (51 * (p + 1)) % 1000 := by
        have hd : 1000 ∣ 10 ^ j := by
          have : 1000 = 10 ^ 3 := by decide
          rw [this]; exact Nat.pow_dvd_pow 10 (by omega)
        rw [← Nat.mod_mod_of_dvd (2 * M) hd, hcong, Nat.mod_mod_of_dvd _ hd]
      have h2 : (51 * (p + 1)) % 1000 = 548 := by
        rw [Nat.mul_mod, show (p + 1) % 1000 = (p % 1000 + 1) % 1000 by omega, hp1000]
      rw [h2] at h1; omega
    by_cases h : M % 1000 = 274
    · exact h
    · exfalso
      have h774 : M % 1000 = 774 := by omega
      have hZ3 := (hZ_bounds 3 (by decide) (by omega) (by omega)).2
      have hrM3 : rev 3 M = 477 := by
        rw [← rev_mod rev rz rs 3 M, show 10 ^ 3 = 1000 by decide, h774]; rfl
      have hrp3 : rev 3 p = 741 := by
        rw [← rev_mod rev rz rs 3 p, show 10 ^ 3 = 1000 by decide, hp1000]; rfl
      unfold Z at hZ3; rw [hrM3, hrp3] at hZ3; omega
  have hinit : (Z 3, C 3) = (-31, 7) := by
    have hrM3 : rev 3 M = 472 := by
      rw [← rev_mod rev rz rs 3 M, show 10 ^ 3 = 1000 by decide, hM3_274]; rfl
    have hrp3 : rev 3 p = 741 := by
      rw [← rev_mod rev rz rs 3 p, show 10 ^ 3 = 1000 by decide, hp1000]; rfl
    unfold Z C
    rw [hrM3, hrp3, show (10 : ℕ) ^ 3 = 1000 by decide, hp1000, hM3_274]
    decide
  -- Step lemma: from state (Z i, C i) in {(-31,7), (-63,15), (-41,5)}, step i -> i + 1
  have htrans (i : ℕ) (hi1 : 1 ≤ i) (hij : i + 1 ≤ j) (hip : i ≤ Nat.log 10 p)
      (hst : (Z i, C i) ∈ ([((-31 : ℤ), (7 : ℤ)), (-63, 15), (-41, 5)] : List (ℤ × ℤ))) :
      (Z i, C i) ≠ (-41, 5) ∧ p / 10 ^ i % 10 ≠ 7 ∧
      ((p / 10 ^ i % 10 = 1 ∧ (Z (i + 1), C (i + 1)) = (-41, 5)) ∨
       (p / 10 ^ i % 10 = 3 ∧ (Z (i + 1), C (i + 1)) = (-63, 15))) := by
    let dp := p / 10 ^ i % 10
    let dM := M / 10 ^ i % 10
    have hdp_lt : dp < 10 := Nat.mod_lt _ (by decide)
    have hdM_lt : dM < 10 := Nat.mod_lt _ (by decide)
    have hZ_rec : Z (i + 1) = 10 * Z i + 80 * (Nat.cast dM : ℤ) - 51 * (Nat.cast dp : ℤ) := by
      unfold Z dp dM
      have h1 := rev_succ_step rev rz rs i M
      have h2 := rev_succ_step rev rz rs i p
      rw [h1, h2]; push_cast; ring
    have hC_rec : (10 : ℤ) * C (i + 1) = 51 * (Nat.cast dp : ℤ) + C i - 2 * (Nat.cast dM : ℤ) := by
      have he1 := hC_exact i (by omega)
      have he2 := hC_exact (i + 1) hij
      have hlp : p % 10 ^ (i + 1) = p % 10 ^ i + 10 ^ i * dp := by
        have := lift_digit p (10 ^ i); rw [← pow_succ'] at this; unfold dp; linarith only [this]
      have hlM : M % 10 ^ (i + 1) = M % 10 ^ i + 10 ^ i * dM := by
        have := lift_digit M (10 ^ i); rw [← pow_succ'] at this; unfold dM; linarith only [this]
      have hpow : (10 ^ (i + 1) : ℤ) = (10 ^ i : ℤ) * 10 := by rw [pow_succ]
      have heq_int : (10 ^ i : ℤ) * (10 * C (i + 1)) = (10 ^ i : ℤ) * (51 * (Nat.cast dp : ℤ) + C i - 2 * (Nat.cast dM : ℤ)) := by
        calc
          (10 ^ i : ℤ) * (10 * C (i + 1)) = (10 ^ (i + 1) : ℤ) * C (i + 1) := by rw [hpow]; ring
          _ = 51 * ((Nat.cast (p % 10 ^ (i + 1)) : ℤ) + 1) - 2 * (Nat.cast (M % 10 ^ (i + 1)) : ℤ) := he2.symm
          _ = (51 * ((Nat.cast (p % 10 ^ i) : ℤ) + 1) - 2 * (Nat.cast (M % 10 ^ i) : ℤ)) +
              (10 ^ i : ℤ) * (51 * (Nat.cast dp : ℤ) - 2 * (Nat.cast dM : ℤ)) := by rw [hlp, hlM]; push_cast; ring
          _ = (10 ^ i : ℤ) * C i + (10 ^ i : ℤ) * (51 * (Nat.cast dp : ℤ) - 2 * (Nat.cast dM : ℤ)) := by rw [he1]
          _ = (10 ^ i : ℤ) * (51 * (Nat.cast dp : ℤ) + C i - 2 * (Nat.cast dM : ℤ)) := by ring
      exact mul_left_cancel₀ (by positivity : (10 ^ i : ℤ) ≠ 0) heq_int
    have hnum_mod : (51 * (Nat.cast dp : ℤ) + C i - 2 * (Nat.cast dM : ℤ)) % 10 = 0 := by
      rw [← hC_rec]; omega
    have hC_div : (51 * (Nat.cast dp : ℤ) + C i - 2 * (Nat.cast dM : ℤ)) / 10 = C (i + 1) := by
      rw [← hC_rec]; omega
    have hZb := hZ_bounds (i + 1) (by omega) hij (by omega)
    have h1 := List.all_eq_true.mp r3_auto_step _ hst
    have h2 := List.all_eq_true.mp h1 dp (List.mem_range.mpr hdp_lt)
    have h3 := List.all_eq_true.mp h2 dM (List.mem_range.mpr hdM_lt)
    dsimp only at h3
    rw [← hZ_rec, hC_div] at h3
    have hcond : (51 * (Nat.cast dp : ℤ) + C i - 2 * (Nat.cast dM : ℤ)) % 10 = 0 ∧ -79 ≤ Z (i + 1) ∧ Z (i + 1) ≤ 156 :=
      ⟨hnum_mod, hZb.1, hZb.2⟩
    simp only [hcond, and_self, decide_true, Bool.not_true, Bool.false_or,
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h3
    exact ⟨h3.1.1, h3.1.2, h3.2⟩
  -- By induction, (Z i, C i) stays in the 3 states for all 3 <= i <= min j (Nat.log 10 p + 1):
  have hreach (i : ℕ) (hi3 : 3 ≤ i) (hij : i ≤ j) (hip : i - 1 ≤ Nat.log 10 p) :
      (Z i, C i) ∈ ([((-31 : ℤ), (7 : ℤ)), (-63, 15), (-41, 5)] : List (ℤ × ℤ)) := by
    induction i, hi3 using Nat.le_induction with
    | base => rw [hinit]; simp
    | succ k hk3 ih =>
      have hst := ih (by omega) (by omega)
      have ht := htrans k (by omega) hij (by omega) hst
      rcases ht.2.2 with ⟨_, heq⟩ | ⟨_, heq⟩ <;> rw [heq] <;> simp
  -- Case split on Nat.log 10 p < j vs j <= Nat.log 10 p:
  by_cases hkpj : Nat.log 10 p < j
  · have hst := hreach (Nat.log 10 p) (by omega) (by omega) (by omega)
    have ht := htrans (Nat.log 10 p) (by omega) (by omega) le_rfl hst
    have htop : p / 10 ^ Nat.log 10 p % 10 = 7 := by
      have hdiv : p / 10 ^ Nat.log 10 p = 7 := Nat.div_eq_of_lt_le hwp.2.1 hwp.2.2
      rw [hdiv]
    exact ht.2.1 htop
  · push Not at hkpj
    have hst_j2 := hreach (j - 2) (by omega) (by omega) (by omega)
    have ht1 := htrans (j - 2) (by omega) (by omega) (by omega) hst_j2
    rw [show j - 2 + 1 = j - 1 by omega] at ht1
    have hst_j1 := hreach (j - 1) (by omega) (by omega) (by omega)
    have ht2 := htrans (j - 1) (by omega) (by omega) (by omega) hst_j1
    have hdp3 : p / 10 ^ (j - 2) % 10 = 3 := by
      rcases ht1.2.2 with ⟨_, hbad⟩ | ⟨h3, _⟩
      · exact (ht2.1 hbad).elim
      · exact h3
    -- Carry contradiction in u * p at index j: u_2 = 1, u_j = 1, p_0 = 7, p_{j-2} = 3 => 7 + 3 = 10 > 9!
    have hu_modj : u % 10 ^ j = 101 := by
      rw [hu_qs, Nat.mul_mod, Nat.mul_mod q s, hqj, hsj]
      have : 101 < 10 ^ j := lt_of_lt_of_le (by decide : 101 < 10 ^ 10) (Nat.pow_le_pow_right (by decide : 0 < 10) hj10)
      simpa using Nat.mod_eq_of_lt this
    have hu2 : u / 10 ^ 2 % 10 = 1 := by
      rw [← digit_mod_pow u j 2 (by omega), hu_modj]; decide
    have huj : u / 10 ^ j % 10 = 1 := by
      have hq_d : q = 1 + 10 ^ j * (q / 10 ^ j) := by
        have := (Nat.mod_add_div q (10 ^ j)).symm; rwa [hqj] at this
      have hs_d : s = 1 + 10 ^ (j + 1) * (s / 10 ^ (j + 1)) := by
        have := (Nat.mod_add_div s (10 ^ (j + 1))).symm; rwa [hsj1] at this
      have h10j1 : 10 ^ (j + 1) = 10 ^ j * 10 := pow_succ 10 j
      have h10j_101 : 101 < 10 ^ j :=
        lt_of_lt_of_le (by decide : 101 < 10 ^ 10) (Nat.pow_le_pow_right (by decide : 0 < 10) hj10)
      have hu_exp : u = 101 + 10 ^ j * (101 * (q / 10 ^ j) +
          10 * (s / 10 ^ (j + 1)) * (101 * (1 + 10 ^ j * (q / 10 ^ j)))) := by
        have h1 : s = 1 + 10 ^ j * 10 * (s / 10 ^ (j + 1)) :=
          hs_d.trans (congrArg (fun t => 1 + t * (s / 10 ^ (j + 1))) h10j1)
        calc
          u = q * s * 101 := hu_qs
          _ = (1 + 10 ^ j * (q / 10 ^ j)) * (1 + 10 ^ j * 10 * (s / 10 ^ (j + 1))) * 101 :=
                congrArg (· * 101) (congrArg₂ (· * ·) hq_d h1)
          _ = 101 + 10 ^ j * (101 * (q / 10 ^ j) +
                10 * (s / 10 ^ (j + 1)) * (101 * (1 + 10 ^ j * (q / 10 ^ j)))) := by ring
      rw [hu_exp, Nat.add_mul_div_left _ _ (show 0 < 10 ^ j by positivity),
          Nat.div_eq_of_lt h10j_101, zero_add, mul_assoc 10, Nat.add_mul_mod_self_left,
          Nat.mul_mod, show 101 % 10 = 1 by decide, one_mul, Nat.mod_mod, hq_dj]
    have hcarry := two_terms_le_mul (i := 2) (j := j - 2) hu_ne hp.ne_zero hpal_u hpal_p hpal_up
      (by rw [hu1, hp7]; decide) (by omega)
    rw [show 2 + (j - 2) = j by omega, huj, hu2, hp7, hdp3] at hcarry
    have hlt10 := Nat.mod_lt (u * p / 10 ^ j) (by decide : 0 < 10)
    omega

-- Eliminate ALL 3 <= |S| <= 11 for p % 10 = 7:
private lemma p7_no_le_11 {S : Finset ℕ} {p : ℕ} (hcard : 3 ≤ S.card) (hle : S.card ≤ 11)
    (hS : ∀ x ∈ S, Nat.Prime x ∧ x % 10 = 1) (hp : p.Prime) (hp7 : p % 10 = 7)
    (hlen : 2 ^ S.card ≤ Nat.log 10 (∏ x ∈ S, x) + 1)
    (hbin : ∀ i, (∏ x ∈ S, x) / 10 ^ i % 10 ≤ 1)
    (hpal : ∀ d ∈ ((∏ x ∈ S, x) * p).divisors, Pal d)
    (hMpal : Pal ((∏ x ∈ S, (x + 1) / 2) * ((p + 1) / 2))) : False := by
  by_cases hr3 : S.card = 3
  · exact p7_no_r3 hr3 hS hp hp7 hbin hpal hMpal
  · by_cases hr10 : S.card = 10
    · exact p7_no_r10 hr10 hS hp hp7 hlen hbin hpal hMpal
    · obtain ⟨hM49, _, h4, h9⟩ := p7_structure hcard hS hp hp7 hlen hbin hpal hMpal
      have hcases : S.card = 4 ∨ S.card = 5 ∨ S.card = 6 ∨ S.card = 7 ∨
          S.card = 8 ∨ S.card = 9 ∨ S.card = 11 := by omega
      rcases hM49 with hm4 | hm9
      · have hd := h4 hm4
        rcases hcases with h | h | h | h | h | h | h <;> rw [h] at hd <;>
          norm_num [Nat.log_eq_of_pow_le_of_lt_pow] at hd
      · have hd := (h9 hm9).2.2
        rcases hcases with h | h | h | h | h | h | h <;> rw [h] at hd <;>
          norm_num [Nat.log_eq_of_pow_le_of_lt_pow] at hd

-- ============================================================================
-- Section 8: Reduction hypotheses H1, H2, H3 and main theorem
-- ============================================================================

-- Case p = 5: |S| >= 301, distinct logs, 10^8 lower bound, universal sparse obstructions,
-- and depth-2 mantissa constraints (eliminating 90.04% of all r >= 301).
def H1 : Prop :=
  ∀ (S : Finset ℕ), 301 ≤ S.card → (∀ x ∈ S, Nat.Prime x ∧ x % 10 = 1) →
    let u := ∏ x ∈ S, x
    let m := ∏ x ∈ S, (x + 1) / 2
    let v := 3 * 5 ^ S.card
    let T := 10 ^ Nat.log 10 v
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → Nat.log 10 x ≠ Nat.log 10 y) →
    (∀ x ∈ S, x ≠ 11 → x ≠ 101 → 10 ^ 8 ≤ x) →
    (∀ x ∈ S, x % 10 ^ (Nat.log 10 ((∏ y ∈ S.erase x, (y + 1) / 2) * 3) + 3) ≠ 1) →
    u % 10 ^ (Nat.log 10 (5 ^ S.card * 3) + 3) ≠ 1 →
    (u % 100 = 1 ∨ u % 100 = 11) →
    (u % 100 = 1 → (m * 3) % 10 = 3 ∧
      ((3000 * T < 1002 * v ∧ 10 * v < 31 * T) ∨
       (3500 * T < 1022 * v ∧ 101 * v < 360 * T))) →
    (u % 100 = 11 → (m * 3) % 10 = 8 ∧
      ((8100 * T < 1226 * v ∧ 11 * v < 82 * T) ∨
       (8600 * T < 1124 * v ∧ 11 * v < 87 * T))) →
    m % 5 = 1 → (Nat.digits 10 u).sum = (∏ x ∈ S, (Nat.digits 10 x).sum) →
    2 ^ S.card ≤ Nat.log 10 u + 1 →
    (∀ i : ℕ, u / 10 ^ i % 10 ≤ 1) →
    (∀ d ∈ (u * 5).divisors, Pal d) →
    ¬ Pal (m * 3)

-- Case p % 10 = 7: |S| >= 12, distinct logs, 10^8 lower bound, carry cap p_j <= 2,
-- universal sparse obstructions, and depth-1 mantissa exclusion (64.34% of r >= 12).
def H2 : Prop :=
  ∀ (S : Finset ℕ) (p : ℕ), 12 ≤ S.card → (∀ x ∈ S, Nat.Prime x ∧ x % 10 = 1) →
    p.Prime → p % 10 = 7 →
    let u := ∏ x ∈ S, x
    let m := ∏ x ∈ S, (x + 1) / 2
    let M := m * ((p + 1) / 2)
    let v := 5 ^ (S.card + 1)
    let T := 10 ^ Nat.log 10 v
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → Nat.log 10 x ≠ Nat.log 10 y) →
    (∀ x ∈ S, x ≠ 11 → x ≠ 101 → 10 ^ 8 ≤ x) →
    (∀ x ∈ S, x % 10 ^ (Nat.log 10 ((∏ y ∈ S.erase x, (y + 1) / 2) * ((p + 1) / 2)) + 3) ≠ 1) →
    (∀ i j : ℕ, u / 10 ^ i % 10 = 1 → u / 10 ^ (i + j) % 10 = 1 → 0 < j → p / 10 ^ j % 10 ≤ 2) →
    (M % 10 = 4 ∨ M % 10 = 9) →
    (M % 10 = 4 → 5000 * T < 1226 * v ∧ 7 * v < 50 * T) →
    (M % 10 = 9 → u % 100 = 1 ∧ p % 20 = 17 ∧
      u % 10 ^ (Nat.log 10 (5 ^ S.card * ((p + 1) / 2)) + 3) ≠ 1 ∧
      1125 * T < 1022 * v ∧ 7 * v < 10 * T) →
    m % 5 = 1 → (Nat.digits 10 u).sum = (∏ x ∈ S, (Nat.digits 10 x).sum) →
    2 ^ S.card ≤ Nat.log 10 u + 1 →
    (∀ i : ℕ, u / 10 ^ i % 10 ≤ 1) →
    (∀ d ∈ (u * p).divisors, Pal d) →
    ¬ Pal M

-- Case p % 10 = 9: |S| >= 13, p >= 929, p % 20 = 9, u % 100 = 1, M % 10 = 5,
-- distinct logs, 10^8 lower bound, disjoint u/p digit supports, universal sparse
-- obstructions, and depth-1 mantissa exclusion (86.6% of r >= 13).
def H3 : Prop :=
  ∀ (S : Finset ℕ) (p : ℕ), 13 ≤ S.card → (∀ x ∈ S, Nat.Prime x ∧ x % 10 = 1) →
    p.Prime → p % 10 = 9 → 929 ≤ p → p % 20 = 9 →
    let u := ∏ x ∈ S, x
    let m := ∏ x ∈ S, (x + 1) / 2
    let M := m * ((p + 1) / 2)
    let v := 5 ^ S.card
    let T := 10 ^ Nat.log 10 v
    u % 100 = 1 → M % 10 = 5 →
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → Nat.log 10 x ≠ Nat.log 10 y) →
    (∀ x ∈ S, x ≠ 101 → 10 ^ 8 ≤ x) →
    (∀ x ∈ S, x % 10 ^ (Nat.log 10 ((∏ y ∈ S.erase x, (y + 1) / 2) * ((p + 1) / 2)) + 3) ≠ 1) →
    u % 10 ^ (Nat.log 10 (5 ^ S.card * ((p + 1) / 2)) + 3) ≠ 1 →
    (∀ i j : ℕ, u / 10 ^ i % 10 = 1 → 0 < j → p / 10 ^ j % 10 ≠ 0 → u / 10 ^ (i + j) % 10 = 0) →
    (3 * v < 4 * T ∨ 5000 * T < 511 * v) →
    m % 5 = 1 → (Nat.digits 10 u).sum = (∏ x ∈ S, (Nat.digits 10 x).sum) →
    2 ^ S.card ≤ Nat.log 10 u + 1 →
    (∀ i : ℕ, u / 10 ^ i % 10 ≤ 1) →
    (∀ d ∈ (u * p).divisors, Pal d) →
    ¬ Pal M

theorem main : H1 → H2 → H3 → OMA.R_oeis_a326929_R1_H1_R1_H2_R1.H3 := by
  intro h1 h2 h3 S p hcard hS hp hpcase
  dsimp only
  intro hm5 hsum hlen hbin hpal hMpal
  have hdist : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Nat.log 10 x ≠ Nat.log 10 y :=
    fun x hx y hy hne => distinct_logs hS hp hbin hpal hx hy hne
  have hge8 : ∀ x ∈ S, x ≠ 11 → x ≠ 101 → 10 ^ 8 ≤ x := fun x hx h11 h101 =>
    no_mid_bin_prime (hS x hx).1
      (by simpa using pal_of_subset_prod hS hp hpal (Finset.singleton_subset_iff.mpr hx))
      (hS x hx).2 (mem_binary hS hp hbin hpal hx) h11 h101
  have hsparse : ∀ x ∈ S,
      x % 10 ^ (Nat.log 10 ((∏ y ∈ S.erase x, (y + 1) / 2) * ((p + 1) / 2)) + 3) ≠ 1 := by
    intro x hx
    let Mx := (∏ y ∈ S.erase x, (y + 1) / 2) * ((p + 1) / 2)
    have hM_eq : Mx * ((x + 1) / 2) = (∏ y ∈ S, (y + 1) / 2) * ((p + 1) / 2) := by
      unfold Mx
      rw [mul_right_comm, Finset.prod_erase_mul S (fun y => (y + 1) / 2) hx]
    have hMx_pos : 0 < Mx := by
      have h1 : 0 < ∏ y ∈ S.erase x, (y + 1) / 2 :=
        Finset.prod_pos (fun y hy => by have := (hS y (Finset.mem_of_mem_erase hy)).1.two_le; omega)
      have h2 : 0 < (p + 1) / 2 := by have := hp.two_le; omega
      unfold Mx; positivity
    have hM_ne : (∏ y ∈ S, (y + 1) / 2) * ((p + 1) / 2) ≠ 0 := by
      have h1 : 0 < (x + 1) / 2 := by have := (hS x hx).1.two_le; omega
      rw [← hM_eq]; positivity
    have hM10 : ((∏ y ∈ S, (y + 1) / 2) * ((p + 1) / 2)) % 10 ≠ 0 := (pal_at_log hM_ne hMpal).1.ne'
    have hMx10 : Mx % 10 ≠ 0 := by
      intro h0
      have : (Mx * ((x + 1) / 2)) % 10 = 0 := by rw [Nat.mul_mod, h0, zero_mul, Nat.zero_mod]
      rw [hM_eq] at this; exact hM10 this
    exact no_sparse_single (hS x hx).1
      (by simpa using pal_of_subset_prod hS hp hpal (Finset.singleton_subset_iff.mpr hx))
      (hS x hx).2 hMx_pos.ne' hMx10 (hM_eq.symm ▸ hMpal)
  rcases hpcase with rfl | hp7 | hp9
  · by_cases hle : S.card ≤ 300
    · exact p5_no_le_300 hcard hle hS hlen hbin hpal hMpal
    · have hst := List.all_eq_true.mp states5_props _ (mem_states5 hS hp hbin hpal)
      rw [decide_eq_true_eq] at hst
      dsimp only at hst
      have hu100 : (∏ x ∈ S, x) % 100 = 1 ∨ (∏ x ∈ S, x) % 100 = 11 := by
        rcases hst.1 with h | h <;> omega
      have hd2 := p5_depth2 hcard hS hlen hbin hpal hMpal
      have hsp_u := no_sparse_u_odd hS hp (by omega) hbin hpal (by decide : (3 : ℕ) ≠ 0) (by decide) hMpal
      exact h1 S (by omega) hS hdist hge8 hsparse hsp_u hu100 hd2.1 hd2.2 hm5 hsum hlen hbin hpal hMpal
  · by_cases hle : S.card ≤ 11
    · exact p7_no_le_11 hcard hle hS hp hp7 hlen hbin hpal hMpal
    · obtain ⟨hM49, hcap, h4, h9⟩ := p7_structure hcard hS hp hp7 hlen hbin hpal hMpal
      have h9' : (∏ x ∈ S, (x + 1) / 2) * ((p + 1) / 2) % 10 = 9 →
          (∏ x ∈ S, x) % 100 = 1 ∧ p % 20 = 17 ∧
          (∏ x ∈ S, x) % 10 ^ (Nat.log 10 (5 ^ S.card * ((p + 1) / 2)) + 3) ≠ 1 ∧
          1125 * 10 ^ Nat.log 10 (5 ^ (S.card + 1)) < 1022 * 5 ^ (S.card + 1) ∧
          7 * 5 ^ (S.card + 1) < 10 * 10 ^ Nat.log 10 (5 ^ (S.card + 1)) := by
        intro hm9
        obtain ⟨hu100, hp20, hb1, hb2⟩ := h9 hm9
        have hsp_u := no_sparse_u_odd hS hp (by omega) hbin hpal
          (by have := hp.two_le; omega) (by omega) hMpal
        exact ⟨hu100, hp20, hsp_u, hb1, hb2⟩
      exact h2 S p (by omega) hS hp hp7 hdist hge8 hsparse hcap hM49 h4 h9' hm5 hsum hlen hbin hpal hMpal
  · by_cases hle : S.card ≤ 12
    · exact p9_no_le_12 hcard hle hS hp hp9 hlen hbin hpal hMpal
    · obtain ⟨hp929, hp20, hu100, hM5, hge8', hdisj, hd1⟩ :=
        p9_structure hcard hS hp hp9 hlen hbin hpal hMpal
      have hsp_u := no_sparse_u_odd hS hp (by omega) hbin hpal
        (by have := hp.two_le; omega) (by omega) hMpal
      exact h3 S p (by omega) hS hp hp9 hp929 hp20 hu100 hM5 hdist hge8' hsparse hsp_u
        hdisj hd1 hm5 hsum hlen hbin hpal hMpal

end OMA.R_oeis_a326929_R1_H1_R1_H2_R1_H3_R1
