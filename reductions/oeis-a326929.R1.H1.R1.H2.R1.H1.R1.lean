import OMAReductions.R_oeis_a326929_R1_H1_R1_H2_R1

-- Reduction oeis-a326929.R1.H1.R1.H2.R1.H1.R1 of step oeis-a326929.R1.H1.R1.H2.R1.H1
-- Credit: @Pampasgras

/-!
Further reduction of the all-units-digit-1 squarefree odd case (`H1` of
`oeis-a326929.R1.H1.R1.H2.R1`).

We establish four obstructions valid for arbitrary cardinality `r = S.card >= 4`:
1. Carry-free decimal polynomial multiplication for every subset of `S`,
   forcing at most 4 primes of any given decimal length and bounding
   `prod_{log10 p >= 2*m} (1 + 1/p) <= (99*100^(m-1)) / (99*100^(m-1) - 4)`.
2. Universal sparse-prime obstruction: for every `p in S`, writing
   `b = prod_{q in S.erase p} (q + 1) / 2`, we have `p % 10^(log10 b + 3) != 1`.
3. Universal depth-2 mantissa separation: using the exact finite closure of
   carry-free depth-2 states `(c1, c2, m % 500)`, we eliminate over 31% of all
   `r >= 4` (including `r = 4, 5, 6, 9, 12, 14, 15, 19, 22, ...`) and strictly
   separate odd means (`m % 10 = 1`, `mu(5^r) in [1, 1.545) U (7.246, 10)`)
   from even means (`m % 10 = 6`, `mu(5^r) in (2.887, 5.910) \ [3.030, 3.151]`),
   pinning `Nat.log 10 m` exactly in each regime.
4. Complete elimination of `r in {7, 8, 10, 13, 16, 17}` via a unified
   carry-free active-multiset prefix tree verified in the kernel.

This splits `H1` into three disjoint structural hypotheses:
- `H1`: odd mean without wraparound (`23 <= S.card`, `1 <= mu(5^r) < 1.545`),
- `H2`: odd mean with wraparound (`20 <= S.card`, `7.246 < mu(5^r) < 10`),
- `H3`: even mean (`11 <= S.card`, `2.887 < mu(5^r) < 5.910`).
-/

namespace OMA.R_oeis_a326929_R1_H1_R1_H2_R1_H1_R1
open Finset Polynomial OMA.S_oeis_a326929 OMA.R_oeis_a326929_R1_H1_R1 OMA.R_oeis_a326929_R1_H1_R1_H2_R1

/-! ### Section 1: Carry-free decimal polynomial multiplication and degree bounds -/

private lemma prod_mod_ten_eq_one {T : Finset ℕ} (hT : ∀ x ∈ T, x % 10 = 1) :
    (∏ x ∈ T, x) % 10 = 1 := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Nat.mul_mod, hT a (mem_insert_self _ _),
        ih (fun x hx => hT x (mem_insert_of_mem hx))]

private lemma prod_ne_zero_of_mod_ten {T : Finset ℕ} (hT : ∀ x ∈ T, x % 10 = 1) :
    (∏ x ∈ T, x) ≠ 0 := by
  intro h
  have := prod_mod_ten_eq_one hT
  rw [h] at this
  omega

private lemma prod_pal_of_subset {S T : Finset ℕ} (hS : ∀ x ∈ S, Nat.Prime x ∧ x % 10 = 1)
    (hPal : ∀ d ∈ (∏ x ∈ S, x).divisors, Pal d) (hT : T ⊆ S) :
    Pal (∏ x ∈ T, x) := by
  have hdvd : (∏ x ∈ T, x) ∣ (∏ x ∈ S, x) :=
    Finset.prod_dvd_prod_of_subset T S id hT
  have hne : (∏ x ∈ S, x) ≠ 0 := prod_ne_zero_of_mod_ten (fun x hx => (hS x hx).2)
  exact hPal _ (Nat.mem_divisors.mpr ⟨hdvd, hne⟩)

private lemma mem_pal_of_mem {S : Finset ℕ} (hS : ∀ x ∈ S, Nat.Prime x ∧ x % 10 = 1)
    (hPal : ∀ d ∈ (∏ x ∈ S, x).divisors, Pal d) {x : ℕ} (hx : x ∈ S) : Pal x := by
  simpa using prod_pal_of_subset hS hPal (Finset.singleton_subset_iff.mpr hx)

private lemma log_mul_units_one {x y : ℕ} (hx1 : x % 10 = 1) (hy1 : y % 10 = 1)
    (hpx : Pal x) (hpy : Pal y) :
    Nat.log 10 (x * y) = Nat.log 10 x + Nat.log 10 y := by
  have hx0 : x ≠ 0 := by omega
  have hy0 : y ≠ 0 := by omega
  have wx := pal_at_log hx0 hpx
  have wy := pal_at_log hy0 hpy
  rw [hx1] at wx
  rw [hy1] at wy
  have hlo : 10 ^ (Nat.log 10 x + Nat.log 10 y) ≤ x * y := by
    rw [pow_add]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hhi : x * y < 10 ^ (Nat.log 10 x + Nat.log 10 y + 1) := by
    have h4 : x * y < 4 * 10 ^ (Nat.log 10 x + Nat.log 10 y) := by
      rw [pow_add]
      calc x * y < (2 * 10 ^ Nat.log 10 x) * (2 * 10 ^ Nat.log 10 y) :=
            Nat.mul_lt_mul'' (by omega) (by omega)
        _ = 4 * (10 ^ Nat.log 10 x * 10 ^ Nat.log 10 y) := by ring
    rw [pow_succ]
    omega
  exact Nat.log_eq_of_pow_le_of_lt_pow hlo hhi

private lemma dec_poly_props {n : ℕ} (hn : n ≠ 0) (pal : Pal n) :
    let l := Nat.digits 10 n
    let P := Polynomial.ofFn l.length (fun i => l[i.val])
    P.natDegree = Nat.log 10 n ∧ P.reverse = P ∧ P.eval 10 = n ∧
      ∀ i, P.coeff i = n / 10 ^ i % 10 := by
  intro l P
  let k := Nat.log 10 n
  have hl : l.length = k + 1 := Nat.length_digits 10 n (by decide) hn
  have hp : 0 < l.length := by omega
  have rev : l.reverse = l := pal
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
  refine ⟨hd, ?_, ?_, ?_⟩
  · ext i
    rw [Polynomial.coeff_reverse, hd]
    by_cases hi : i ≤ k
    · rw [Polynomial.revAt_le hi, coeff _ (by omega), coeff _ (by omega)]
      have hr : i < l.reverse.length := by rw [rev]; omega
      have he := List.getElem_reverse (l := l) hr
      calc l[k - i] = l[l.length - 1 - i] := by congr 1; omega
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

private lemma dec_poly_mul_eq {x y : ℕ} (hx1 : x % 10 = 1) (hy1 : y % 10 = 1)
    (hpx : Pal x) (hpy : Pal y) (hpxy : Pal (x * y)) :
    let P := fun n => Polynomial.ofFn (Nat.digits 10 n).length (fun i => (Nat.digits 10 n)[i.val])
    P x * P y = P (x * y) := by
  intro P
  have hx0 : x ≠ 0 := by omega
  have hy0 : y ≠ 0 := by omega
  have hxy0 : x * y ≠ 0 := Nat.mul_ne_zero hx0 hy0
  obtain ⟨dP, rP, vP, _⟩ := dec_poly_props hx0 hpx
  obtain ⟨dQ, rQ, vQ, _⟩ := dec_poly_props hy0 hpy
  obtain ⟨dR, _, _, cR⟩ := dec_poly_props hxy0 hpxy
  change (P x).natDegree = Nat.log 10 x at dP
  change (P x).reverse = P x at rP
  change (P x).eval 10 = x at vP
  change (P y).natDegree = Nat.log 10 y at dQ
  change (P y).reverse = P y at rQ
  change (P y).eval 10 = y at vQ
  have logeq := log_mul_units_one hx1 hy1 hpx hpy
  let A := P x * P y
  have nP : P x ≠ 0 := fun hz => hx0 (by rw [hz, Polynomial.eval_zero] at vP; exact vP.symm)
  have nQ : P y ≠ 0 := fun hz => hy0 (by rw [hz, Polynomial.eval_zero] at vQ; exact vQ.symm)
  have rev : A.reverse = A := by unfold A; rw [Polynomial.reverse_mul_of_domain, rP, rQ]
  have val : A.eval 10 = x * y := by unfold A; rw [Polynomial.eval_mul, vP, vQ]
  have deg : A.natDegree = Nat.log 10 (x * y) := by
    unfold A; rw [Polynomial.natDegree_mul nP nQ, dP, dQ, logeq]
  let l := List.ofFn (fun i : Fin (A.natDegree + 1) => A.coeff i)
  have same : l = Nat.digits 10 (x * y) := by
    apply palindrome_coeffs_unique (pal_poly_coeffs A rev) (List.Palindrome.of_reverse_eq hpxy)
    · rw [List.length_ofFn, deg, Nat.length_digits 10 (x * y) (by decide) hxy0]
    · exact fun _ hd => Nat.digits_lt_base (by decide) hd
    · rw [poly_coeffs_value A _ le_rfl, val, Nat.ofDigits_digits]
  ext i
  rw [cR i]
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
  exact he

private lemma prod_dec_poly_eq {S T : Finset ℕ} (hS : ∀ x ∈ S, Nat.Prime x ∧ x % 10 = 1)
    (hPal : ∀ d ∈ (∏ x ∈ S, x).divisors, Pal d) (hT : T ⊆ S) :
    let P := fun n => Polynomial.ofFn (Nat.digits 10 n).length (fun i => (Nat.digits 10 n)[i.val])
    (∏ x ∈ T, P x) = P (∏ x ∈ T, x) := by
  intro P
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    ext i
    have h1 : P 1 = Polynomial.ofFn 1 (fun _ => 1) := rfl
    rw [h1]
    cases i with
    | zero => simp [Polynomial.ofFn_coeff_eq_val_of_lt]
    | succ i =>
      rw [Polynomial.coeff_one, if_neg (Nat.succ_ne_zero i)]
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt]
      have := Polynomial.ofFn_natDegree_lt (by decide : 0 < 1) (fun _ : Fin 1 => (1 : ℕ))
      omega
  | @insert a s ha ih =>
    have hs : s ⊆ S := (subset_insert a s).trans hT
    have haS : a ∈ S := hT (mem_insert_self a s)
    have hpa : Pal a := mem_pal_of_mem hS hPal haS
    have hps : Pal (∏ x ∈ s, x) := prod_pal_of_subset hS hPal hs
    have hpas : Pal (a * ∏ x ∈ s, x) := by
      have h1 := prod_pal_of_subset hS hPal hT
      rwa [Finset.prod_insert ha] at h1
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ih hs]
    exact dec_poly_mul_eq (hS a haS).2
      (prod_mod_ten_eq_one (fun x hx => (hS x (hs hx)).2)) hpa hps hpas

private lemma log_prod_eq_sum {S T : Finset ℕ} (hS : ∀ x ∈ S, Nat.Prime x ∧ x % 10 = 1)
    (hPal : ∀ d ∈ (∏ x ∈ S, x).divisors, Pal d) (hT : T ⊆ S) :
    Nat.log 10 (∏ x ∈ T, x) = ∑ x ∈ T, Nat.log 10 x := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hs : s ⊆ S := (subset_insert a s).trans hT
    have haS : a ∈ S := hT (mem_insert_self a s)
    have hpa : Pal a := mem_pal_of_mem hS hPal haS
    have hps : Pal (∏ x ∈ s, x) := prod_pal_of_subset hS hPal hs
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ← ih hs]
    exact log_mul_units_one (hS a haS).2
      (prod_mod_ten_eq_one (fun x hx => (hS x (hs hx)).2)) hpa hps

private lemma coeff_prod_mono {T : Finset ℕ} {F G : ℕ → ℕ[X]}
    (h : ∀ x ∈ T, ∀ i, (F x).coeff i ≤ (G x).coeff i) (i : ℕ) :
    (∏ x ∈ T, F x).coeff i ≤ (∏ x ∈ T, G x).coeff i := by
  induction T using Finset.induction_on generalizing i with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Polynomial.coeff_mul, Polynomial.coeff_mul]
    exact Finset.sum_le_sum fun p _ =>
      Nat.mul_le_mul (h a (mem_insert_self a s) p.1)
        (ih (fun x hx => h x (mem_insert_of_mem hx)) p.2)

private lemma deg_card_le_four {S : Finset ℕ} (hS : ∀ x ∈ S, Nat.Prime x ∧ x % 10 = 1)
    (hPal : ∀ d ∈ (∏ x ∈ S, x).divisors, Pal d) (d : ℕ) (hd : 0 < d) :
    (S.filter (fun p => Nat.log 10 p = d)).card ≤ 4 := by
  by_contra! h5
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq
    (show 5 ≤ (S.filter (fun p => Nat.log 10 p = d)).card by omega)
  have hTS : T ⊆ S := hTsub.trans (Finset.filter_subset _ _)
  let P := fun n => Polynomial.ofFn (Nat.digits 10 n).length (fun i => (Nat.digits 10 n)[i.val])
  have hdom : ∀ x ∈ T, ∀ i, ((1 : ℕ[X]) + X ^ d).coeff i ≤ (P x).coeff i := by
    intro x hx i
    have hxS := hTS hx
    have hxd : Nat.log 10 x = d := (Finset.mem_filter.mp (hTsub hx)).2
    have hpx : Pal x := mem_pal_of_mem hS hPal hxS
    have hx0 : x ≠ 0 := (hS x hxS).1.ne_zero
    obtain ⟨_, _, _, hc⟩ := dec_poly_props hx0 hpx
    have hci : (P x).coeff i = x / 10 ^ i % 10 := hc i
    rw [hci]
    by_cases hi0 : i = 0
    · rw [hi0]
      simp [Polynomial.coeff_X_pow, hd.ne, (hS x hxS).2]
    by_cases hid : i = d
    · rw [hid]
      have wx := pal_at_log hx0 hpx
      rw [(hS x hxS).2, hxd] at wx
      have hq : x / 10 ^ d = 1 := by
        have h1 : 1 ≤ x / 10 ^ d := (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
        have h2 : x / 10 ^ d < 2 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by omega)
        omega
      simp [Polynomial.coeff_one, Polynomial.coeff_X_pow, hd.ne', hq]
    simp [Polynomial.coeff_one, Polynomial.coeff_X_pow, hi0, hid]
  have hmono := coeff_prod_mono hdom (2 * d)
  rw [Finset.prod_const, hTcard] at hmono
  have h10 : 10 ≤ (((1 : ℕ[X]) + X ^ d) ^ 5).coeff (2 * d) := by
    have hbin : ((1 : ℕ[X]) + X ^ d) ^ 5 =
        1 + 5 * X ^ d + 10 * X ^ (2 * d) + 10 * X ^ (3 * d) + 5 * X ^ (4 * d) + X ^ (5 * d) := by
      simp only [pow_mul']; ring
    rw [hbin]
    have hne1 : d ≠ 2 * d := by omega
    have hnz : 2 * d ≠ 0 := by omega
    simp [Polynomial.coeff_one, Polynomial.coeff_X_pow, Ne.symm hne1, hd.ne', hnz]
  have hprod := prod_dec_poly_eq hS hPal hTS
  change (∏ x ∈ T, P x) = P (∏ x ∈ T, x) at hprod
  rw [hprod] at hmono
  have hc9 : (P (∏ x ∈ T, x)).coeff (2 * d) ≤ 9 := by
    have hT0 := prod_ne_zero_of_mod_ten (fun x hx => (hS x (hTS hx)).2)
    have hc := (dec_poly_props hT0 (prod_pal_of_subset hS hPal hTS)).2.2.2 (2 * d)
    change (P (∏ x ∈ T, x)).coeff (2 * d) = (∏ x ∈ T, x) / 10 ^ (2 * d) % 10 at hc
    rw [hc]; omega
  exact absurd (h10.trans hmono) (by omega)

private lemma small_primes_le_two {p : ℕ} (hp : p.Prime) (hp1 : p % 10 = 1) (hpal : Pal p)
    (hlog : Nat.log 10 p ≤ 2) :
    p ∈ ({11, 101, 131, 151, 181, 191} : Finset ℕ) := by
  have hp2 := hp.two_le
  have hlt : p < 200 := by
    have w := pal_at_log hp.ne_zero hpal
    rw [hp1] at w
    have hpow : 10 ^ Nat.log 10 p ≤ 100 :=
      (Nat.pow_le_pow_right (by decide) hlog).trans (by decide)
    omega
  obtain ⟨q, hq_lt, hqp⟩ : ∃ q < 20, p = 10 * q + 1 := ⟨p / 10, by omega, by omega⟩
  subst hqp
  interval_cases q
  all_goals first
    | decide
    | (exfalso; norm_num at hp; done)
    | (exfalso; revert hpal; unfold Pal; decide)

private lemma even_log_of_ge {p : ℕ} (hp : p.Prime) (hpal : Pal p) (hlog : 2 ≤ Nat.log 10 p) :
    Even (Nat.log 10 p) := by
  have hne11 : p ≠ 11 := by
    intro h; subst h; norm_num [show Nat.log 10 11 = 1 by decide] at hlog
  exact prime_log_even hp hne11 hpal

private lemma prod_one_sub_ge {T : Finset ℕ} (f : ℕ → ℚ) (hf0 : ∀ x ∈ T, 0 ≤ f x)
    (hf1 : ∀ x ∈ T, f x ≤ 1) :
    1 - ∑ x ∈ T, f x ≤ ∏ x ∈ T, (1 - f x) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have h1 := ih (fun x hx => hf0 x (mem_insert_of_mem hx)) (fun x hx => hf1 x (mem_insert_of_mem hx))
    have ha0 := hf0 a (mem_insert_self _ _)
    have ha1 := hf1 a (mem_insert_self _ _)
    have hs0 : 0 ≤ ∑ x ∈ s, f x := Finset.sum_nonneg (fun x hx => hf0 x (mem_insert_of_mem hx))
    nlinarith

private lemma prod_one_add_le_inv {T : Finset ℕ} (f : ℕ → ℚ) (hf0 : ∀ x ∈ T, 0 ≤ f x)
    (hsum : ∑ x ∈ T, f x < 1) :
    (1 - ∑ x ∈ T, f x) * (∏ x ∈ T, (1 + f x)) ≤ 1 := by
  have hf1 : ∀ x ∈ T, f x ≤ 1 := fun x hx => by
    have hle : f x ≤ ∑ y ∈ T, f y := Finset.single_le_sum hf0 hx
    linarith
  have hsub := prod_one_sub_ge f hf0 hf1
  have hpos : 0 ≤ ∏ x ∈ T, (1 + f x) := Finset.prod_nonneg (fun x hx => by linarith [hf0 x hx])
  calc (1 - ∑ x ∈ T, f x) * (∏ x ∈ T, (1 + f x))
      ≤ (∏ x ∈ T, (1 - f x)) * (∏ x ∈ T, (1 + f x)) := mul_le_mul_of_nonneg_right hsub hpos
    _ = ∏ x ∈ T, ((1 - f x) * (1 + f x)) := (Finset.prod_mul_distrib).symm
    _ ≤ ∏ x ∈ T, (1 : ℚ) := Finset.prod_le_prod
          (fun x hx => by nlinarith [hf0 x hx, hf1 x hx])
          (fun x hx => by nlinarith [hf0 x hx])
    _ = 1 := by simp

private lemma geom_sum_hundred_from (m N : ℕ) (hm : 1 ≤ m) :
    ∑ k ∈ Finset.Ico m (N + m), ((4 : ℚ) / (100 : ℚ) ^ k) ≤
      (4 : ℚ) / ((99 : ℚ) * (100 : ℚ) ^ (m - 1)) := by
  have h : ∀ n : ℕ, ∑ k ∈ Finset.range n, ((4 : ℚ) / (100 : ℚ) ^ (k + m)) =
      (4 : ℚ) / ((99 : ℚ) * (100 : ℚ) ^ (m - 1)) * (1 - (1 : ℚ) / (100 : ℚ) ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      have hm' : m = (m - 1) + 1 := by omega
      have hp1 : (100 : ℚ) ^ (n + m) = (100 : ℚ) ^ n * (100 : ℚ) ^ (m - 1) * 100 := by
        conv_lhs => rw [hm']
        rw [show n + (m - 1 + 1) = n + (m - 1) + 1 by omega, pow_succ, pow_add]
      rw [hp1, pow_succ]
      have h0 : (100 : ℚ) ^ (m - 1) ≠ 0 := by positivity
      have h1 : (100 : ℚ) ^ n ≠ 0 := by positivity
      field_simp
      ring
  have hshift : ∑ k ∈ Finset.Ico m (N + m), ((4 : ℚ) / (100 : ℚ) ^ k) =
      ∑ k ∈ Finset.range N, ((4 : ℚ) / (100 : ℚ) ^ (k + m)) := by
    rw [Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel_right]
    apply Finset.sum_congr rfl
    intro k _
    rw [Nat.add_comm]
  rw [hshift, h N]
  have hpos1 : (0 : ℚ) ≤ (1 : ℚ) / (100 : ℚ) ^ N := by positivity
  have hpos2 : (0 : ℚ) ≤ (4 : ℚ) / ((99 : ℚ) * (100 : ℚ) ^ (m - 1)) := by positivity
  nlinarith

private lemma long_prod_bound_m {S : Finset ℕ} (hS : ∀ x ∈ S, Nat.Prime x ∧ x % 10 = 1)
    (hPal : ∀ d ∈ (∏ x ∈ S, x).divisors, Pal d) (m : ℕ) (hm : 1 ≤ m) :
    let Lset := S.filter (fun p => 2 * m ≤ Nat.log 10 p)
    (99 * 100 ^ (m - 1) - 4) * (∏ p ∈ Lset, (p + 1)) ≤
      (99 * 100 ^ (m - 1)) * (∏ p ∈ Lset, p) := by
  intro Lset
  let M := Lset.sup (fun p => Nat.log 10 p)
  have hsum : ∑ p ∈ Lset, ((1 : ℚ) / (p : ℚ)) ≤ (4 : ℚ) / ((99 : ℚ) * (100 : ℚ) ^ (m - 1)) := by
    have hpart : Lset = (Finset.Ico m (M + m)).biUnion
        (fun k => Lset.filter (fun p => Nat.log 10 p = 2 * k)) := by
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_filter]
      constructor
      · intro hp
        have hpS : p ∈ S := (Finset.mem_filter.mp hp).1
        have hge : 2 * m ≤ Nat.log 10 p := (Finset.mem_filter.mp hp).2
        have hpp : Pal p := mem_pal_of_mem hS hPal hpS
        obtain ⟨k, hk⟩ := even_log_of_ge (hS p hpS).1 hpp (by omega)
        have hleM : Nat.log 10 p ≤ M := Finset.le_sup (f := fun p => Nat.log 10 p) hp
        exact ⟨k, ⟨by omega, by omega⟩, hp, by omega⟩
      · rintro ⟨_, _, hp, _⟩; exact hp
    have hdisj : Set.PairwiseDisjoint (↑(Finset.Ico m (M + m)) : Set ℕ)
        (fun k => Lset.filter (fun p => Nat.log 10 p = 2 * k)) := by
      intro i _ j _ hij
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hpi hpj
      have hi := (Finset.mem_filter.mp hpi).2
      have hj := (Finset.mem_filter.mp hpj).2
      exact hij (by omega)
    calc ∑ p ∈ Lset, ((1 : ℚ) / (p : ℚ))
        = ∑ k ∈ Finset.Ico m (M + m),
            ∑ p ∈ Lset.filter (fun p => Nat.log 10 p = 2 * k), ((1 : ℚ) / (p : ℚ)) := by
          conv_lhs => rw [hpart]
          exact Finset.sum_biUnion hdisj
      _ ≤ ∑ k ∈ Finset.Ico m (M + m), ((4 : ℚ) / (100 : ℚ) ^ k) := by
          apply Finset.sum_le_sum
          intro k hk
          have hkm : m ≤ k := (Finset.mem_Ico.mp hk).1
          have hcard : (Lset.filter (fun p => Nat.log 10 p = 2 * k)).card ≤ 4 := by
            have hsub : Lset.filter (fun p => Nat.log 10 p = 2 * k) ⊆
                S.filter (fun p => Nat.log 10 p = 2 * k) := by
              intro p hp
              simp only [Finset.mem_filter] at hp ⊢
              exact ⟨(Finset.mem_filter.mp hp.1).1, hp.2⟩
            exact (Finset.card_le_card hsub).trans (deg_card_le_four hS hPal (2 * k) (by omega))
          have hterm : ∀ p ∈ Lset.filter (fun p => Nat.log 10 p = 2 * k),
              ((1 : ℚ) / (p : ℚ)) ≤ (1 : ℚ) / (100 : ℚ) ^ k := by
            intro p hp
            have hlogp : Nat.log 10 p = 2 * k := (Finset.mem_filter.mp hp).2
            have hpS : p ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
            have hpow : (100 : ℕ) ^ k ≤ p := by
              have : (100 : ℕ) ^ k = 10 ^ (2 * k) := by rw [pow_mul]; norm_num
              rw [this, ← hlogp]
              exact Nat.pow_log_le_self 10 (hS p hpS).1.ne_zero
            have hpowQ : (100 : ℚ) ^ k ≤ (p : ℚ) := by exact_mod_cast hpow
            exact one_div_le_one_div_of_le (by positivity) hpowQ
          calc ∑ p ∈ Lset.filter (fun p => Nat.log 10 p = 2 * k), ((1 : ℚ) / (p : ℚ))
              ≤ ∑ _p ∈ Lset.filter (fun p => Nat.log 10 p = 2 * k), ((1 : ℚ) / (100 : ℚ) ^ k) :=
                Finset.sum_le_sum hterm
            _ = ((Lset.filter (fun p => Nat.log 10 p = 2 * k)).card : ℚ) * ((1 : ℚ) / (100 : ℚ) ^ k) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (4 : ℚ) * ((1 : ℚ) / (100 : ℚ) ^ k) := by
                apply mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
            _ = (4 : ℚ) / (100 : ℚ) ^ k := by ring
      _ ≤ (4 : ℚ) / ((99 : ℚ) * (100 : ℚ) ^ (m - 1)) := geom_sum_hundred_from m M hm
  have hden_ge99 : (99 : ℚ) ≤ (99 : ℚ) * (100 : ℚ) ^ (m - 1) := by
    have : (1 : ℚ) ≤ (100 : ℚ) ^ (m - 1) := one_le_pow₀ (by norm_num)
    linarith
  have hlt1 : (4 : ℚ) / ((99 : ℚ) * (100 : ℚ) ^ (m - 1)) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have hber := prod_one_add_le_inv (T := Lset) (fun p => (1 : ℚ) / (p : ℚ))
    (fun p _ => by positivity) (hsum.trans_lt hlt1)
  have hge : 1 - (4 : ℚ) / ((99 : ℚ) * (100 : ℚ) ^ (m - 1)) ≤ 1 - ∑ p ∈ Lset, ((1 : ℚ) / (p : ℚ)) := by
    linarith
  have hprod_nonneg : (0 : ℚ) ≤ ∏ p ∈ Lset, (1 + (1 : ℚ) / (p : ℚ)) :=
    Finset.prod_nonneg (fun p _ => by positivity)
  have hq : (1 - (4 : ℚ) / ((99 : ℚ) * (100 : ℚ) ^ (m - 1))) *
      (∏ p ∈ Lset, (1 + (1 : ℚ) / (p : ℚ))) ≤ 1 :=
    (mul_le_mul_of_nonneg_right hge hprod_nonneg).trans hber
  have hcast : ∏ p ∈ Lset, (1 + (1 : ℚ) / (p : ℚ)) =
      ((∏ p ∈ Lset, (p + 1) : ℕ) : ℚ) / ((∏ p ∈ Lset, p : ℕ) : ℚ) := by
    rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hS p (Finset.mem_filter.mp hp).1).1.ne_zero
    push_cast
    field_simp
  rw [hcast] at hq
  have hden_pos : (0 : ℚ) < ((∏ p ∈ Lset, p : ℕ) : ℚ) :=
    Nat.cast_pos.mpr (Finset.prod_pos (fun p hp => (hS p (Finset.mem_filter.mp hp).1).1.pos))
  have hC_pos : (0 : ℚ) < (99 : ℚ) * (100 : ℚ) ^ (m - 1) := by linarith
  have hsub_eq : 1 - (4 : ℚ) / ((99 : ℚ) * (100 : ℚ) ^ (m - 1)) =
      ((99 * 100 ^ (m - 1) - 4 : ℕ) : ℚ) / ((99 : ℚ) * (100 : ℚ) ^ (m - 1)) := by
    have h4le : 4 ≤ 99 * 100 ^ (m - 1) := by
      have : 1 ≤ 100 ^ (m - 1) := Nat.one_le_pow _ _ (by decide)
      omega
    rw [Nat.cast_sub h4le]
    push_cast
    field_simp
  rw [hsub_eq] at hq
  have hq2 : ((99 * 100 ^ (m - 1) - 4 : ℕ) : ℚ) * ((∏ p ∈ Lset, (p + 1) : ℕ) : ℚ) ≤
      ((99 * 100 ^ (m - 1) : ℕ) : ℚ) * ((∏ p ∈ Lset, p : ℕ) : ℚ) := by
    have hmul := mul_le_mul_of_nonneg_right hq (mul_pos hC_pos hden_pos).le
    have hsimp : (((99 * 100 ^ (m - 1) - 4 : ℕ) : ℚ) / ((99 : ℚ) * (100 : ℚ) ^ (m - 1))) *
        (((∏ p ∈ Lset, (p + 1) : ℕ) : ℚ) / ((∏ p ∈ Lset, p : ℕ) : ℚ)) *
        (((99 : ℚ) * (100 : ℚ) ^ (m - 1)) * ((∏ p ∈ Lset, p : ℕ) : ℚ)) =
        ((99 * 100 ^ (m - 1) - 4 : ℕ) : ℚ) * ((∏ p ∈ Lset, (p + 1) : ℕ) : ℚ) := by
      field_simp
    rw [hsimp, one_mul] at hmul
    push_cast at hmul ⊢
    exact hmul
  exact_mod_cast hq2

private lemma long_prod_bound_gt_two {S : Finset ℕ} (hS : ∀ x ∈ S, Nat.Prime x ∧ x % 10 = 1)
    (hPal : ∀ d ∈ (∏ x ∈ S, x).divisors, Pal d) :
    let Lset := S.filter (fun p => 2 < Nat.log 10 p)
    2474 * (∏ p ∈ Lset, (p + 1)) ≤ 2475 * (∏ p ∈ Lset, p) := by
  intro Lset
  have heq : Lset = S.filter (fun p => 2 * 2 ≤ Nat.log 10 p) := by
    ext p
    simp only [Lset, Finset.mem_filter]
    constructor
    · rintro ⟨hpS, hgt⟩
      have hpp := mem_pal_of_mem hS hPal hpS
      have hev := even_log_of_ge (hS p hpS).1 hpp (by omega)
      rw [Nat.even_iff] at hev
      exact ⟨hpS, by omega⟩
    · rintro ⟨hpS, hge⟩
      exact ⟨hpS, by omega⟩
  rw [heq]
  have hb := long_prod_bound_m hS hPal 2 (by decide)
  norm_num at hb ⊢
  omega

/-! ### Section 2: Reversal helpers and universal sparse-prime obstruction -/

section Reverse
variable (rev : ℕ → ℕ → ℕ)
variable (rz : ∀ n, rev 0 n = 0)
variable (rs : ∀ h n, rev (h + 1) n = n % 10 * 10 ^ h + rev h (n / 10))
include rz rs

private lemma rev_zero (h : ℕ) : rev h 0 = 0 := by
  induction h with
  | zero => exact rz _
  | succ h ih => simp [rs, ih]

private lemma rev_mod (h x : ℕ) : rev h (x % 10 ^ h) = rev h x := by
  induction h generalizing x with
  | zero => rw [rz, rz]
  | succ h ih =>
    rw [rs, rs h x, pow_succ, Nat.mod_mul_left_mod, Nat.mod_mul_left_div_self, ih]

private lemma rev_list (h : ℕ) (l : List ℕ) (digits : ∀ x ∈ l, x < 10) :
    rev h (Nat.ofDigits 10 l) * 10 ^ l.length ≤ Nat.ofDigits 10 l.reverse * 10 ^ h ∧
    Nat.ofDigits 10 l.reverse * 10 ^ h < (rev h (Nat.ofDigits 10 l) + 1) * 10 ^ l.length := by
  induction h generalizing l with
  | zero =>
    simp only [rz, zero_mul, pow_zero, mul_one, zero_add, one_mul, Nat.zero_le, true_and]
    rw [← List.length_reverse (as := l)]
    exact Nat.ofDigits_lt_base_pow_length (by decide) (fun d h => digits d (List.mem_reverse.mp h))
  | succ h ih =>
    cases l with
    | nil => simp [rev_zero rev rz rs]
    | cons a l =>
      have ha : a < 10 := digits a (by simp)
      obtain ⟨lo, hi⟩ := ih l (fun x hx => digits x (by simp [hx]))
      rw [Nat.ofDigits_cons, List.reverse_cons, Nat.ofDigits_append,
        List.length_reverse, Nat.ofDigits_singleton, List.length_cons,
        rs, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt ha, Nat.zero_add, pow_succ, pow_succ]
      constructor <;> linarith only [lo, hi]

private lemma high_window {n k : ℕ} (hn : n ≠ 0) (hp : Pal n) (hk : Nat.log 10 n = k) (a : ℕ) :
    rev (a + 1) n * 10 ^ k ≤ n * 10 ^ a ∧ n * 10 ^ a < (rev (a + 1) n + 1) * 10 ^ k := by
  have w := rev_list rev rz rs (a + 1) (Nat.digits 10 n) (fun _ h => Nat.digits_lt_base (by decide) h)
  unfold Pal at hp
  rw [hp, Nat.ofDigits_digits, Nat.length_digits 10 n (by decide) hn, hk, pow_succ, pow_succ] at w
  constructor <;> linarith only [w.1, w.2]

private lemma rev_step (i x : ℕ) : rev (i + 1) x = 10 * rev i x + x / 10 ^ i % 10 := by
  induction i generalizing x with
  | zero => simp [rs, rz]
  | succ i ih =>
    rw [rs, ih, rs i x, Nat.div_div_eq_div_mul, pow_succ']
    ring

private lemma rev_one {i x : ℕ} (h : x % 10 ^ (i + 1) = 1) : rev (i + 1) x = 10 ^ i := by
  rw [← rev_mod rev rz rs, h, rs]
  simp [rev_zero rev rz rs]

private lemma rev_of_lt {k b : ℕ} (hb : b < 10 ^ k) : rev (k + 1) b = 10 * rev k b := by
  rw [rev_step rev rz rs k b, Nat.div_eq_of_lt hb]
  simp

private lemma rev_mod_ten_eq_top {k b : ℕ} (hk : 1 ≤ k) :
    rev k b % 10 = b / 10 ^ (k - 1) % 10 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [rev_step rev rz rs j b, Nat.add_sub_cancel, Nat.mul_add_mod_self_left,
      Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]

end Reverse

private lemma rev_ge_lead (rev : ℕ → ℕ → ℕ)
    (rs : ∀ h n, rev (h + 1) n = n % 10 * 10 ^ h + rev h (n / 10))
    {k b : ℕ} (hk : 1 ≤ k) :
    (b % 10) * 10 ^ (k - 1) ≤ rev k b := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [rs, Nat.add_sub_cancel]
  exact Nat.le_add_right _ _

private lemma mean_factor_mod_five {x : ℕ} (hx : x % 10 = 1) : ((x + 1) / 2) % 5 = 1 := by omega

private lemma prod_mean_mod_five {T : Finset ℕ} (hT : ∀ x ∈ T, x % 10 = 1) :
    (∏ x ∈ T, (x + 1) / 2) % 5 = 1 := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Nat.mul_mod, mean_factor_mod_five (hT a (mem_insert_self _ _)),
        ih (fun x hx => hT x (mem_insert_of_mem hx))]

private lemma no_sparse_prime {S : Finset ℕ} (hcard : 4 ≤ S.card)
    (hS : ∀ x ∈ S, Nat.Prime x ∧ x % 10 = 1)
    (hPal : ∀ d ∈ (∏ x ∈ S, x).divisors, Pal d)
    (hmPal : Pal (∏ x ∈ S, (x + 1) / 2))
    {p : ℕ} (hpS : p ∈ S) :
    p % 10 ^ (Nat.log 10 (∏ q ∈ S.erase p, (q + 1) / 2) + 3) ≠ 1 := by
  let rev := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun h f n => n % 10 * 10 ^ h + f (n / 10))
  have rz : ∀ n, rev 0 n = 0 := fun _ => rfl
  have rs : ∀ h n, rev (h + 1) n = n % 10 * 10 ^ h + rev h (n / 10) := fun _ _ => rfl
  intro hmod
  let b := ∏ q ∈ S.erase p, (q + 1) / 2
  let m := ∏ x ∈ S, (x + 1) / 2
  let K := Nat.log 10 b + 1
  change p % 10 ^ (K + 2) = 1 at hmod
  have hm_eq : m = b * ((p + 1) / 2) := by
    unfold m b
    rw [← Finset.mul_prod_erase S (fun x => (x + 1) / 2) hpS, mul_comm]
  have hp_prime : p.Prime := (hS p hpS).1
  have hp1 : p % 10 = 1 := (hS p hpS).2
  have hp_pal : Pal p := mem_pal_of_mem hS hPal hpS
  have hb_mod5 : b % 5 = 1 := prod_mean_mod_five (fun q hq => (hS q (Finset.mem_of_mem_erase hq)).2)
  have hb_pos : 0 < b := Finset.prod_pos (fun q hq => by have := (hS q (Finset.mem_of_mem_erase hq)).1.two_le; omega)
  have hb_ge10 : 10 ≤ b := by
    have herase : 3 ≤ (S.erase p).card := by rw [Finset.card_erase_of_mem hpS]; omega
    have hge6 : ∀ q ∈ S.erase p, 6 ≤ (q + 1) / 2 := by
      intro q hq
      have hqp := (hS q (Finset.mem_of_mem_erase hq)).1
      have hq1 := (hS q (Finset.mem_of_mem_erase hq)).2
      have := hqp.two_le
      omega
    have h6 : 6 ^ (S.erase p).card ≤ b := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod (fun _ _ => by omega) hge6
    have h63 : 6 ^ 3 ≤ 6 ^ (S.erase p).card := Nat.pow_le_pow_right (by decide) herase
    omega
  have hK2 : 2 ≤ K := by
    have : 1 ≤ Nat.log 10 b := Nat.log_pos (by decide) hb_ge10
    omega
  have hb_lo : 10 ^ (K - 1) ≤ b := by
    have : K - 1 = Nat.log 10 b := by omega
    rw [this]; exact Nat.pow_log_le_self 10 hb_pos.ne'
  have hb_hi : b < 10 ^ K := Nat.lt_pow_succ_log_self (by decide) b
  have hp_gt1 : 1 < p := hp_prime.one_lt
  have hdiv_pos : 1 ≤ p / 10 ^ (K + 2) := by
    have hdm := Nat.mod_add_div p (10 ^ (K + 2))
    rw [hmod] at hdm
    by_contra! h0
    have hz : p / 10 ^ (K + 2) = 0 := Nat.lt_one_iff.mp h0
    rw [hz, mul_zero, add_zero] at hdm
    omega
  have hp_ge_pow : 10 ^ (K + 2) ≤ p := by
    have hdm := Nat.mod_add_div p (10 ^ (K + 2))
    have h1 : 10 ^ (K + 2) ≤ 10 ^ (K + 2) * (p / 10 ^ (K + 2)) := by
      simpa using Nat.mul_le_mul_left (10 ^ (K + 2)) hdiv_pos
    omega
  let dp := Nat.log 10 p
  have hdp_ge : K + 2 ≤ dp := Nat.le_log_of_pow_le (by decide) hp_ge_pow
  have hm_mod : m % 10 ^ (K + 1) = b := by
    have hdm := Nat.mod_add_div p (10 ^ (K + 2))
    rw [hmod] at hdm
    set t := p / 10 ^ (K + 2)
    have hp_half : (p + 1) / 2 = 1 + 5 * 10 ^ (K + 1) * t := by
      have hpow : 10 ^ (K + 2) = 10 * 10 ^ (K + 1) := by rw [pow_succ']
      rw [hpow] at hdm
      have h2 : p + 1 = 2 * (1 + 5 * 10 ^ (K + 1) * t) := by linarith only [hdm]
      rw [h2, Nat.mul_div_cancel_left _ (by decide)]
    have hm_val : m = b + 10 ^ (K + 1) * (5 * b * t) := by
      rw [hm_eq, hp_half]; ring
    rw [hm_val, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (hb_hi.trans (Nat.pow_lt_pow_right (by decide) (by omega)))]
  have hrev_m : rev (K + 1) m = 10 * rev K b := by
    rw [← rev_mod rev rz rs (K + 1) m, hm_mod, rev_of_lt rev rz rs hb_hi]
  have hp_win := high_window rev rz rs hp_prime.ne_zero hp_pal rfl (K + 1)
  have hrev_p : rev (K + 2) p = 10 ^ (K + 1) := rev_one rev rz rs hmod
  rw [hrev_p] at hp_win
  have hp1_lo : 10 ^ dp < p + 1 := by
    have := Nat.pow_log_le_self 10 hp_prime.ne_zero
    change 10 ^ dp ≤ p at this
    omega
  have hp1_hi : (p + 1) * 10 ^ (K + 2) < (10 ^ (K + 2) + 11) * 10 ^ dp := by
    have h1 : p * 10 ^ (K + 1) < (10 ^ (K + 1) + 1) * 10 ^ dp := hp_win.2
    have h2 : 10 ^ (K + 2) ≤ 10 ^ dp := Nat.pow_le_pow_right (by decide) hdp_ge
    have hpow : 10 ^ (K + 2) = 10 * 10 ^ (K + 1) := by rw [pow_succ']
    calc (p + 1) * 10 ^ (K + 2)
        = 10 * (p * 10 ^ (K + 1)) + 10 ^ (K + 2) := by rw [hpow]; ring
      _ < 10 * ((10 ^ (K + 1) + 1) * 10 ^ dp) + 10 ^ dp := by nlinarith only [h1, h2]
      _ = (10 ^ (K + 2) + 11) * 10 ^ dp := by rw [hpow]; ring
  have h2m : 2 * m = b * (p + 1) := by
    rw [hm_eq]
    have hp2 : 2 * ((p + 1) / 2) = p + 1 := by omega
    calc 2 * (b * ((p + 1) / 2)) = b * (2 * ((p + 1) / 2)) := by ring
      _ = b * (p + 1) := by rw [hp2]
  have hm_ne : m ≠ 0 := by
    have : 0 < 2 * m := by rw [h2m]; positivity
    omega
  have hdm_win := high_window rev rz rs hm_ne hmPal rfl K
  rw [hrev_m] at hdm_win
  by_cases hbeven : b % 2 = 0
  · let c := b / 2
    have hbc : b = 2 * c := by omega
    have hb6 : b % 10 = 6 := by omega
    have hm_lo : c * 10 ^ dp < m := by
      have h1 : b * 10 ^ dp < 2 * m := by rw [h2m]; exact Nat.mul_lt_mul_of_pos_left hp1_lo hb_pos
      rw [hbc] at h1
      nlinarith only [h1]
    have hm_hi : m * 10 ^ (K + 2) < c * (10 ^ (K + 2) + 11) * 10 ^ dp := by
      have h1 : b * ((p + 1) * 10 ^ (K + 2)) < b * ((10 ^ (K + 2) + 11) * 10 ^ dp) :=
        Nat.mul_lt_mul_of_pos_left hp1_hi hb_pos
      have hL : b * ((p + 1) * 10 ^ (K + 2)) = 2 * (m * 10 ^ (K + 2)) := by
        rw [← mul_assoc, ← h2m]; ring
      have hR : b * ((10 ^ (K + 2) + 11) * 10 ^ dp) = 2 * (c * (10 ^ (K + 2) + 11) * 10 ^ dp) := by
        rw [hbc]; ring
      rw [hL, hR] at h1
      omega
    have h11c : 11 * c < 10 ^ (K + 1) := by
      have : 11 * c ≤ 6 * b := by omega
      have hpow : 10 ^ (K + 1) = 10 * 10 ^ K := by rw [pow_succ']
      omega
    by_cases hc_big : 10 ^ (K - 1) ≤ c
    · have hlogm : Nat.log 10 m = dp + K - 1 := by
        apply Nat.log_eq_of_pow_le_of_lt_pow
        · have : 10 ^ (dp + K - 1) = 10 ^ (K - 1) * 10 ^ dp := by
            rw [← pow_add]; congr 1; omega
          rw [this]
          exact (Nat.mul_le_mul_right _ hc_big).trans hm_lo.le
        · have hlt1 : c + 1 ≤ 10 ^ K := by omega
          have hpow1 : 10 ^ (dp + K - 1 + 1) = 10 ^ K * 10 ^ dp := by
            rw [← pow_add]; congr 1; omega
          rw [hpow1]
          apply Nat.lt_of_mul_lt_mul_right (a := 10 ^ (K + 2))
          have hpow2 : 10 ^ (K + 2) = 10 * 10 ^ (K + 1) := by rw [pow_succ']
          have hdp0 : 0 < 10 ^ dp := by positivity
          have hltc : c * (10 ^ (K + 2) + 11) < 10 ^ K * 10 ^ (K + 2) := by
            have : (c + 1) * 10 ^ (K + 2) ≤ 10 ^ K * 10 ^ (K + 2) := Nat.mul_le_mul_right _ hlt1
            nlinarith only [this, h11c, hpow2]
          calc m * 10 ^ (K + 2) < c * (10 ^ (K + 2) + 11) * 10 ^ dp := hm_hi
            _ < 10 ^ K * 10 ^ (K + 2) * 10 ^ dp := Nat.mul_lt_mul_of_pos_right hltc hdp0
            _ = 10 ^ K * 10 ^ dp * 10 ^ (K + 2) := by ring
      rw [hlogm] at hdm_win
      have hpow_m : 10 ^ (dp + K - 1) = 10 ^ (K - 1) * 10 ^ dp := by
        rw [← pow_add]; congr 1; omega
      have hpow_K : 10 ^ K = 10 * 10 ^ (K - 1) := by
        have : K = (K - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ']
      rw [hpow_m, hpow_K] at hdm_win
      have hrb_le : rev K b ≤ c := by
        by_contra! hgt
        have h1 : (c + 1) * 10 ^ dp ≤ rev K b * 10 ^ dp := Nat.mul_le_mul_right _ hgt
        have h2 : rev K b * 10 ^ dp ≤ m := by
          apply Nat.le_of_mul_le_mul_left _ (show 0 < 10 * 10 ^ (K - 1) by positivity)
          linarith only [hdm_win.1]
        have h3 : (c + 1) * 10 ^ dp ≤ m := h1.trans h2
        have h4 : (c + 1) * 10 ^ (K + 2) * 10 ^ dp ≤ m * 10 ^ (K + 2) := by
          have := Nat.mul_le_mul_right (10 ^ (K + 2)) h3
          linarith only [this]
        have hpow2 : 10 ^ (K + 2) = 10 * 10 ^ (K + 1) := by rw [pow_succ']
        have hdp0 : 0 < 10 ^ dp := by positivity
        nlinarith only [hm_hi, h4, h11c, hpow2, hdp0]
      have hlead := rev_ge_lead rev rs (show 1 ≤ K by omega) (b := b)
      rw [hb6] at hlead
      have : 6 * 10 ^ (K - 1) ≤ c := hlead.trans hrb_le
      omega
    · have hc_lo : 10 ^ (K - 2) ≤ c := by
        have hpow : 10 ^ (K - 1) = 10 * 10 ^ (K - 2) := by
          have : K - 1 = (K - 2) + 1 := by omega
          conv_lhs => rw [this, pow_succ']
        omega
      have hlogm : Nat.log 10 m = dp + K - 2 := by
        apply Nat.log_eq_of_pow_le_of_lt_pow
        · have : 10 ^ (dp + K - 2) = 10 ^ (K - 2) * 10 ^ dp := by
            rw [← pow_add]; congr 1; omega
          rw [this]
          exact (Nat.mul_le_mul_right _ hc_lo).trans hm_lo.le
        · have hpow1 : 10 ^ (dp + K - 2 + 1) = 10 ^ (K - 1) * 10 ^ dp := by
            rw [← pow_add]; congr 1; omega
          rw [hpow1]
          apply Nat.lt_of_mul_lt_mul_right (a := 10 ^ (K + 2))
          have hpow2 : 10 ^ (K + 2) = 10 * 10 ^ (K + 1) := by rw [pow_succ']
          have hdp0 : 0 < 10 ^ dp := by positivity
          have hltc : c * (10 ^ (K + 2) + 11) < 10 ^ (K - 1) * 10 ^ (K + 2) := by
            have : (c + 1) * 10 ^ (K + 2) ≤ 10 ^ (K - 1) * 10 ^ (K + 2) := Nat.mul_le_mul_right _ (by omega)
            nlinarith only [this, h11c, hpow2]
          calc m * 10 ^ (K + 2) < c * (10 ^ (K + 2) + 11) * 10 ^ dp := hm_hi
            _ < 10 ^ (K - 1) * 10 ^ (K + 2) * 10 ^ dp := Nat.mul_lt_mul_of_pos_right hltc hdp0
            _ = 10 ^ (K - 1) * 10 ^ dp * 10 ^ (K + 2) := by ring
      rw [hlogm] at hdm_win
      have hpow_m : 10 ^ (dp + K - 2) = 10 ^ (K - 2) * 10 ^ dp := by
        rw [← pow_add]; congr 1; omega
      have hpow_K : 10 ^ K = 100 * 10 ^ (K - 2) := by
        have hKeq : K = (K - 2) + 2 := by omega
        calc 10 ^ K = 10 ^ ((K - 2) + 2) := by rw [← hKeq]
          _ = 100 * 10 ^ (K - 2) := by rw [pow_add]; ring
      rw [hpow_m, hpow_K] at hdm_win
      have hpos2 : 0 < 10 ^ (K - 2) := by positivity
      have hlo_r : 10 * rev K b * 10 ^ dp ≤ 100 * m := by
        apply Nat.le_of_mul_le_mul_right _ hpos2
        linarith only [hdm_win.1]
      have hhi_r : 100 * m < (10 * rev K b + 1) * 10 ^ dp := by
        apply Nat.lt_of_mul_lt_mul_right (a := 10 ^ (K - 2))
        linarith only [hdm_win.2]
      have h10c_lt : 10 * c ≤ rev K b := by
        have h1 : 100 * (c * 10 ^ dp) < 100 * m := Nat.mul_lt_mul_of_pos_left hm_lo (by decide)
        have h2 : 100 * c * 10 ^ dp < (10 * rev K b + 1) * 10 ^ dp := by linarith only [h1, hhi_r]
        have h3 : 100 * c < 10 * rev K b + 1 := Nat.lt_of_mul_lt_mul_right h2
        omega
      have h10c_ge : rev K b ≤ 10 * c := by
        by_contra! hgt
        have h1 : (100 * c + 10) * 10 ^ dp ≤ 10 * rev K b * 10 ^ dp :=
          Nat.mul_le_mul_right _ (by omega)
        have h2 : (100 * c + 10) * 10 ^ dp ≤ 100 * m := h1.trans hlo_r
        have h3 : (100 * c + 10) * 10 ^ (K + 2) * 10 ^ dp ≤ 100 * (m * 10 ^ (K + 2)) := by
          have := Nat.mul_le_mul_right (10 ^ (K + 2)) h2
          linarith only [this]
        have hdp0 : 0 < 10 ^ dp := by positivity
        have h1100c : 1100 * c < 10 * 10 ^ (K + 2) := by
          have hpow3 : 10 ^ (K + 2) = 100 * 10 ^ K := by rw [pow_add]; ring
          omega
        nlinarith only [hm_hi, h3, h1100c, hdp0]
      have hreq : rev K b = 10 * c := by omega
      have htop := rev_mod_ten_eq_top rev rz rs (show 1 ≤ K by omega) (b := b)
      rw [hreq] at htop
      have hlead_pos : 1 ≤ b / 10 ^ (K - 1) := (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
      have hlead_lt : b / 10 ^ (K - 1) < 10 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by
        have hKeq : K = (K - 1) + 1 := by omega
        have hpow : 10 ^ K = 10 ^ (K - 1) * 10 := by
          calc 10 ^ K = 10 ^ ((K - 1) + 1) := by rw [← hKeq]
            _ = 10 ^ (K - 1) * 10 := by rw [pow_succ]
        omega)
      rw [Nat.mod_eq_of_lt hlead_lt] at htop
      omega
  · have hb1 : b % 10 = 1 := by omega
    have hm1 : m % 10 = 1 := by
      have : m % 10 = (m % 10 ^ (K + 1)) % 10 :=
        (Nat.mod_mod_of_dvd m (dvd_pow_self 10 (by omega))).symm
      rw [this, hm_mod, hb1]
    have hpow_dp : 10 ^ dp = 10 * 10 ^ (dp - 1) := by
      have hdeq : dp = (dp - 1) + 1 := by omega
      calc 10 ^ dp = 10 ^ ((dp - 1) + 1) := by rw [← hdeq]
        _ = 10 * 10 ^ (dp - 1) := by rw [pow_succ']
    have hm_lo : 5 * b * 10 ^ (dp - 1) < m := by
      have h1 : b * 10 ^ dp < 2 * m := by rw [h2m]; exact Nat.mul_lt_mul_of_pos_left hp1_lo hb_pos
      rw [hpow_dp] at h1
      linarith only [h1]
    have hm_hi : m * 10 ^ (K + 2) < 5 * b * (10 ^ (K + 2) + 11) * 10 ^ (dp - 1) := by
      have h1 : b * ((p + 1) * 10 ^ (K + 2)) < b * ((10 ^ (K + 2) + 11) * 10 ^ dp) :=
        Nat.mul_lt_mul_of_pos_left hp1_hi hb_pos
      have hL : b * ((p + 1) * 10 ^ (K + 2)) = 2 * (m * 10 ^ (K + 2)) := by
        rw [← mul_assoc, ← h2m]; ring
      have hR : b * ((10 ^ (K + 2) + 11) * 10 ^ dp) =
          2 * (5 * b * (10 ^ (K + 2) + 11) * 10 ^ (dp - 1)) := by
        rw [hpow_dp]; ring
      rw [hL, hR] at h1
      omega
    have h55b : 55 * b < 10 ^ (K + 2) := by
      have hpow2 : 10 ^ (K + 2) = 100 * 10 ^ K := by rw [pow_add]; ring
      omega
    by_cases h5b_big : 10 ^ K ≤ 5 * b
    · have hlogm : Nat.log 10 m = dp + K - 1 := by
        apply Nat.log_eq_of_pow_le_of_lt_pow
        · have : 10 ^ (dp + K - 1) = 10 ^ K * 10 ^ (dp - 1) := by
            rw [← pow_add]; congr 1; omega
          rw [this]
          exact (Nat.mul_le_mul_right _ h5b_big).trans hm_lo.le
        · have h5b_lt : 5 * b + 1 ≤ 10 ^ (K + 1) := by
            have : 10 ^ (K + 1) = 10 * 10 ^ K := by rw [pow_succ']
            omega
          have hpow1 : 10 ^ (dp + K - 1 + 1) = 10 ^ (K + 1) * 10 ^ (dp - 1) := by
            rw [← pow_add]; congr 1; omega
          rw [hpow1]
          apply Nat.lt_of_mul_lt_mul_right (a := 10 ^ (K + 2))
          have hdp0 : 0 < 10 ^ (dp - 1) := by positivity
          have hlt5 : 5 * b * (10 ^ (K + 2) + 11) < 10 ^ (K + 1) * 10 ^ (K + 2) := by
            have : (5 * b + 1) * 10 ^ (K + 2) ≤ 10 ^ (K + 1) * 10 ^ (K + 2) := Nat.mul_le_mul_right _ h5b_lt
            nlinarith only [this, h55b]
          calc m * 10 ^ (K + 2) < 5 * b * (10 ^ (K + 2) + 11) * 10 ^ (dp - 1) := hm_hi
            _ < 10 ^ (K + 1) * 10 ^ (K + 2) * 10 ^ (dp - 1) := Nat.mul_lt_mul_of_pos_right hlt5 hdp0
            _ = 10 ^ (K + 1) * 10 ^ (dp - 1) * 10 ^ (K + 2) := by ring
      rw [hlogm] at hdm_win
      have hpow_m : 10 ^ (dp + K - 1) = 10 ^ K * 10 ^ (dp - 1) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow_m] at hdm_win
      have hposK : 0 < 10 ^ K := by positivity
      have hlo_r : 10 * rev K b * 10 ^ (dp - 1) ≤ m := by
        apply Nat.le_of_mul_le_mul_right _ hposK
        linarith only [hdm_win.1]
      have hhi_r : m < (10 * rev K b + 1) * 10 ^ (dp - 1) := by
        apply Nat.lt_of_mul_lt_mul_right (a := 10 ^ K)
        linarith only [hdm_win.2]
      have hle1 : 5 * b ≤ 10 * rev K b := by
        have h1 : 5 * b < 10 * rev K b + 1 := Nat.lt_of_mul_lt_mul_right (hm_lo.trans hhi_r)
        omega
      have hge1 : 10 * rev K b ≤ 5 * b := by
        by_contra! hgt
        have h1 : (5 * b + 1) * 10 ^ (dp - 1) ≤ m :=
          (Nat.mul_le_mul_right _ hgt).trans hlo_r
        have h2 : (5 * b + 1) * 10 ^ (K + 2) * 10 ^ (dp - 1) ≤ m * 10 ^ (K + 2) := by
          have := Nat.mul_le_mul_right (10 ^ (K + 2)) h1
          linarith only [this]
        have hdp0 : 0 < 10 ^ (dp - 1) := by positivity
        nlinarith only [hm_hi, h2, h55b, hdp0]
      omega
    · have h5b_lo : 5 * 10 ^ (K - 1) ≤ 5 * b := Nat.mul_le_mul_left 5 hb_lo
      have hlogm : Nat.log 10 m = dp + K - 2 := by
        apply Nat.log_eq_of_pow_le_of_lt_pow
        · have : 10 ^ (dp + K - 2) = 10 ^ (K - 1) * 10 ^ (dp - 1) := by
            rw [← pow_add]; congr 1; omega
          rw [this]
          have : 10 ^ (K - 1) ≤ 5 * b := by omega
          exact (Nat.mul_le_mul_right _ this).trans hm_lo.le
        · have hpow1 : 10 ^ (dp + K - 2 + 1) = 10 ^ K * 10 ^ (dp - 1) := by
            rw [← pow_add]; congr 1; omega
          rw [hpow1]
          apply Nat.lt_of_mul_lt_mul_right (a := 10 ^ (K + 2))
          have hdp0 : 0 < 10 ^ (dp - 1) := by positivity
          have hlt5 : 5 * b * (10 ^ (K + 2) + 11) < 10 ^ K * 10 ^ (K + 2) := by
            have : (5 * b + 1) * 10 ^ (K + 2) ≤ 10 ^ K * 10 ^ (K + 2) := Nat.mul_le_mul_right _ (by omega)
            nlinarith only [this, h55b]
          calc m * 10 ^ (K + 2) < 5 * b * (10 ^ (K + 2) + 11) * 10 ^ (dp - 1) := hm_hi
            _ < 10 ^ K * 10 ^ (K + 2) * 10 ^ (dp - 1) := Nat.mul_lt_mul_of_pos_right hlt5 hdp0
            _ = 10 ^ K * 10 ^ (dp - 1) * 10 ^ (K + 2) := by ring
      have wm := pal_at_log hm_ne hmPal
      rw [hm1, hlogm] at wm
      have hpow_m : 10 ^ (dp + K - 2) = 10 ^ (K - 1) * 10 ^ (dp - 1) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow_m] at wm
      have hge5 : 5 * (10 ^ (K - 1) * 10 ^ (dp - 1)) < m := by
        have := (Nat.mul_le_mul_right (10 ^ (dp - 1)) h5b_lo).trans_lt hm_lo
        linarith only [this]
      linarith only [wm.2.2, hge5]

/-! ### Section 3: Universal depth-2 mantissa separation and parity dichotomy -/

private lemma mean_parity_iff {S : Finset ℕ} (hS : ∀ x ∈ S, Nat.Prime x ∧ x % 10 = 1) :
    (∏ x ∈ S, (x + 1) / 2) % 2 = 1 ↔ ∀ x ∈ S, (x / 10) % 2 = 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Nat.mul_mod]
    have ha1 := (hS a (mem_insert_self _ _)).2
    have hfa : ((a + 1) / 2) % 2 = 1 ↔ (a / 10) % 2 = 0 := by omega
    have hih := ih (fun x hx => hS x (mem_insert_of_mem hx))
    simp only [Finset.mem_insert, forall_eq_or_imp]
    constructor
    · intro h
      have hm1 : ((a + 1) / 2) % 2 < 2 := Nat.mod_lt _ (by decide)
      have hm2 : (∏ x ∈ s, (x + 1) / 2) % 2 < 2 := Nat.mod_lt _ (by decide)
      have h1 : ((a + 1) / 2) % 2 = 1 := by
        by_contra hne
        have hz : ((a + 1) / 2) % 2 = 0 := by omega
        rw [hz] at h; simp at h
      have h2 : (∏ x ∈ s, (x + 1) / 2) % 2 = 1 := by
        rw [h1] at h; omega
      exact ⟨hfa.mp h1, hih.mp h2⟩
    · rintro ⟨h1, h2⟩
      rw [hfa.mpr h1, hih.mpr h2]

private lemma prod_ten_mul_mean {S : Finset ℕ} (hS : ∀ x ∈ S, Nat.Prime x ∧ x % 10 = 1) :
    10 ^ S.card * (∏ x ∈ S, (x + 1) / 2) = 5 ^ S.card * (∏ x ∈ S, (x + 1)) := by
  have h10 : (10 : ℕ) ^ S.card = 5 ^ S.card * 2 ^ S.card := by
    rw [← mul_pow]
    norm_num
  rw [h10, mul_assoc]
  congr 1
  rw [← Finset.prod_const 2, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro x hx
  have hx1 := (hS x hx).2
  omega

private lemma mean_log_dichotomy {S : Finset ℕ} (hS : ∀ x ∈ S, Nat.Prime x ∧ x % 10 = 1)
    (hPal : ∀ d ∈ (∏ x ∈ S, x).divisors, Pal d) :
    let u := ∏ x ∈ S, x
    let m := ∏ x ∈ S, (x + 1) / 2
    let r := S.card
    let L := Nat.log 10 (5 ^ r)
    ∃ mult : ℕ, (mult = 1 ∨ mult = 10) ∧
      10 ^ (Nat.log 10 m + r) = mult * 10 ^ (Nat.log 10 u + L) := by
  intro u m r L
  have h10m := prod_ten_mul_mean hS
  change 10 ^ r * m = 5 ^ r * (∏ x ∈ S, (x + 1)) at h10m
  have hu_pos : 0 < u := Nat.pos_of_ne_zero (prod_ne_zero_of_mod_ten (fun x hx => (hS x hx).2))
  have hm_pos : 0 < m := Finset.prod_pos (fun x hx => by have := (hS x hx).1.two_le; omega)
  have h5_lo : 10 ^ L ≤ 5 ^ r := Nat.pow_log_le_self 10 (by positivity)
  have h5_hi : 5 ^ r < 10 * 10 ^ L := by
    simpa [pow_succ, mul_comm] using Nat.lt_pow_succ_log_self (by decide : 1 < 10) (5 ^ r)
  have hu_lo : 10 ^ Nat.log 10 u ≤ u := Nat.pow_log_le_self 10 hu_pos.ne'
  have hu_pal : Pal u := prod_pal_of_subset hS hPal Subset.rfl
  have hu_hi : u < 2 * 10 ^ Nat.log 10 u := by
    have w := pal_at_log hu_pos.ne' hu_pal
    rw [prod_mod_ten_eq_one (fun x hx => (hS x hx).2)] at w
    omega
  have hprod_lo : u ≤ ∏ x ∈ S, (x + 1) :=
    Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.le_succ _)
  -- Upper bound on prod (x + 1) <= 2 * u (in fact <= 1.2 * u, using 11 and m=1 bound 99/95!)
  have hprod_hi : ∏ x ∈ S, (x + 1) ≤ 2 * u := by
    let S1 := S.filter (fun p => 2 * 1 ≤ Nat.log 10 p)
    let S0 := S.filter (fun p => ¬ 2 * 1 ≤ Nat.log 10 p)
    have hsplit_p : (∏ p ∈ S1, (p + 1)) * (∏ p ∈ S0, (p + 1)) = ∏ p ∈ S, (p + 1) :=
      Finset.prod_filter_mul_prod_filter_not S _ _
    have hsplit_u : (∏ p ∈ S1, p) * (∏ p ∈ S0, p) = u :=
      Finset.prod_filter_mul_prod_filter_not S _ _
    have hb1 := long_prod_bound_m hS hPal 1 (by decide)
    norm_num at hb1
    have hS0_sub : S0 ⊆ {11} := by
      intro p hp
      have hpS := (Finset.mem_filter.mp hp).1
      have hlt2 : Nat.log 10 p < 2 := by have := (Finset.mem_filter.mp hp).2; omega
      have hmem := small_primes_le_two (hS p hpS).1 (hS p hpS).2 (mem_pal_of_mem hS hPal hpS) (by omega)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
      · rfl
      all_goals norm_num [show Nat.log 10 101 = 2 by decide, show Nat.log 10 131 = 2 by decide,
        show Nat.log 10 151 = 2 by decide, show Nat.log 10 181 = 2 by decide,
        show Nat.log 10 191 = 2 by decide] at hlt2
    have hb0 : 11 * (∏ p ∈ S0, (p + 1)) ≤ 12 * (∏ p ∈ S0, p) := by
      rcases Finset.subset_singleton_iff.mp hS0_sub with h | h <;> rw [h] <;> simp
    have hmul := Nat.mul_le_mul hb1 hb0
    have hL : (95 * ∏ p ∈ S1, (p + 1)) * (11 * ∏ p ∈ S0, (p + 1)) = 1045 * ∏ p ∈ S, (p + 1) := by
      rw [← hsplit_p]; ring
    have hR : (99 * ∏ p ∈ S1, p) * (12 * ∏ p ∈ S0, p) = 1188 * u := by
      rw [← hsplit_u]; ring
    rw [hL, hR] at hmul
    omega
  have hlo : 10 ^ (Nat.log 10 u + L) ≤ 10 ^ r * m := by
    rw [h10m, pow_add, mul_comm (10 ^ Nat.log 10 u)]
    exact Nat.mul_le_mul h5_lo (hu_lo.trans hprod_lo)
  have hhi : 10 ^ r * m < 100 * 10 ^ (Nat.log 10 u + L) := by
    rw [h10m, pow_add]
    have h1 : 5 ^ r * (∏ x ∈ S, (x + 1)) < (10 * 10 ^ L) * (4 * 10 ^ Nat.log 10 u) := by
      apply Nat.mul_lt_mul'' h5_hi
      omega
    have h2 : (10 * 10 ^ L) * (4 * 10 ^ Nat.log 10 u) = 40 * (10 ^ Nat.log 10 u * 10 ^ L) := by ring
    omega
  have hlog_eq : Nat.log 10 (10 ^ r * m) = Nat.log 10 m + r := by
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · rw [pow_add, mul_comm (10 ^ Nat.log 10 m)]
      exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 10 hm_pos.ne')
    · rw [show Nat.log 10 m + r + 1 = (Nat.log 10 m + 1) + r by omega, pow_add, mul_comm _ (10 ^ r)]
      exact Nat.mul_lt_mul_of_pos_left (Nat.lt_pow_succ_log_self (by decide) m) (by positivity)
  have hlog_lo : Nat.log 10 u + L ≤ Nat.log 10 m + r := by
    rw [← hlog_eq]
    exact Nat.le_log_of_pow_le (by decide) hlo
  have hlog_hi : Nat.log 10 m + r < Nat.log 10 u + L + 2 := by
    rw [← hlog_eq]
    apply Nat.log_lt_of_lt_pow (by positivity)
    calc 10 ^ r * m < 100 * 10 ^ (Nat.log 10 u + L) := hhi
      _ = 10 ^ (Nat.log 10 u + L + 2) := by rw [pow_add]; ring
  rcases (show Nat.log 10 m + r = Nat.log 10 u + L ∨ Nat.log 10 m + r = Nat.log 10 u + L + 1 by omega)
    with heq | heq
  · exact ⟨1, Or.inl rfl, by rw [heq, one_mul]⟩
  · exact ⟨10, Or.inr rfl, by rw [heq, pow_succ']⟩

private lemma carry_free_depth2_step {x y : ℕ} (hx1 : x % 10 = 1) (hy1 : y % 10 = 1)
    (hpx : Pal x) (hpy : Pal y) (hpxy : Pal (x * y)) :
    (x * y) / 10 % 10 = x / 10 % 10 + y / 10 % 10 ∧
    (x * y) / 100 % 10 = x / 100 % 10 + (x / 10 % 10) * (y / 10 % 10) + y / 100 % 10 := by
  let P := fun n => Polynomial.ofFn (Nat.digits 10 n).length (fun i => (Nat.digits 10 n)[i.val])
  have hmul := dec_poly_mul_eq hx1 hy1 hpx hpy hpxy
  change P x * P y = P (x * y) at hmul
  have hx0 : x ≠ 0 := by omega
  have hy0 : y ≠ 0 := by omega
  have hxy0 : x * y ≠ 0 := Nat.mul_ne_zero hx0 hy0
  have cx := (dec_poly_props hx0 hpx).2.2.2
  have cy := (dec_poly_props hy0 hpy).2.2.2
  have cxy := (dec_poly_props hxy0 hpxy).2.2.2
  have hc1 : (P x * P y).coeff 1 = (P x).coeff 0 * (P y).coeff 1 + (P x).coeff 1 * (P y).coeff 0 := by
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
    simp [add_comm]
  have hc2 : (P x * P y).coeff 2 =
      (P x).coeff 0 * (P y).coeff 2 + (P x).coeff 1 * (P y).coeff 1 + (P x).coeff 2 * (P y).coeff 0 := by
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => (P x).coeff a * (P y).coeff b)]
    simp [Finset.sum_range_succ]
  rw [hmul] at hc1 hc2
  have gx (i : ℕ) : (P x).coeff i = x / 10 ^ i % 10 := cx i
  have gy (i : ℕ) : (P y).coeff i = y / 10 ^ i % 10 := cy i
  have gxy (i : ℕ) : (P (x * y)).coeff i = x * y / 10 ^ i % 10 := cxy i
  rw [gx 0, gx 1, gy 0, gy 1, gxy 1] at hc1
  rw [gx 0, gx 1, gx 2, gy 0, gy 1, gy 2, gxy 2] at hc2
  norm_num [hx1, hy1] at hc1 hc2
  exact ⟨by omega, by omega⟩

private lemma half_mod_500 {x : ℕ} (hx1 : x % 10 = 1) :
    ((x + 1) / 2) % 500 = (1 + 5 * (x / 10 % 10) + 50 * (x / 100 % 10)) % 500 := by
  have h : x = 1 + 10 * (x / 10 % 10) + 100 * (x / 100 % 10) + 1000 * (x / 1000) := by omega
  have h2 : (x + 1) / 2 = 1 + 5 * (x / 10 % 10) + 50 * (x / 100 % 10) + 500 * (x / 1000) := by omega
  rw [h2, Nat.add_mul_mod_self_left]

set_option maxHeartbeats 4000000 in
private lemma depth2_closure_mem {S T : Finset ℕ} (hS : ∀ x ∈ S, Nat.Prime x ∧ x % 10 = 1)
    (hPal : ∀ d ∈ (∏ x ∈ S, x).divisors, Pal d) (hT : T ⊆ S) :
    let buckets : List (List ℕ) := [
      [1], [51], [101], [151], [201], [251], [301], [351], [401], [451],
      [6], [56,306], [106,356], [156,406], [206,456], [6,256], [56,306], [106,356], [156,406], [206,456],
      [11], [36,61], [111,336], [136,161], [211,436], [236,261], [36,311], [336,361], [136,411], [436,461],
      [16], [66,316], [66,116,366], [116,166,216,366,416], [16,166,216,416,466], [16,216,266,316,466], [16,66,116,266,316], [66,116,316,366,416], [116,166,216,366,416], [16,166,216,416,466],
      [21], [71], [121], [96,171], [121,221,396], [171,196,271,396], [196,221,296,321,496], [96,271,296,371,496], [96,296,321,396,421], [96,196,371,396,471],
      [26], [76,326], [126,376], [176,426], [126,226,476], [26,176,276,426], [76,176,226,326,476], [26,76,126,226,276,376,476], [26,76,176,226,276,326,376,426], [26,76,126,176,226,276,326,376,476],
      [31], [81], [131], [181], [231], [156,281], [331,456], [256,381], [56,231,431], [256,281,356,481],
      [36], [86,336], [136,386], [186,436], [236,486], [36,286], [86,186,336], [136,236,386,486], [36,186,286,436], [86,236,336,486],
      [41], [91], [141], [191], [241], [291], [341], [216,391], [16,441], [316,491],
      [46], [96,346], [146,396], [196,446], [246,496], [46,296], [96,346], [146,396], [196,246,446], [46,246,296,496]
    ]
    let uT := ∏ p ∈ T, p
    let mT := (∏ p ∈ T, (p + 1) / 2) % 500
    mT ∈ buckets.getD (10 * (uT / 10 % 10) + uT / 100 % 10) [] := by
  intro buckets
  have hclosed : ((List.range 10).all fun c1 => (List.range 10).all fun c2 =>
      (buckets.getD (10 * c1 + c2) []).all fun ms =>
      (List.range 10).all fun a1 => (List.range 10).all fun a2 =>
        !(c1 + a1 < 10 && c2 + c1 * a1 + a2 < 10) ||
        decide ((ms * (1 + 5 * a1 + 50 * a2)) % 500 ∈
          buckets.getD (10 * (c1 + a1) + (c2 + c1 * a1 + a2)) [])) = true := by
    unfold buckets
    decide +kernel
  induction T using Finset.induction_on with
  | empty =>
    change 1 ∈ buckets.getD 0 []
    unfold buckets; decide
  | @insert a s ha ih =>
    intro uT mT
    have hs : s ⊆ S := (subset_insert a s).trans hT
    have haS : a ∈ S := hT (mem_insert_self a s)
    have hih := ih hs
    let us := ∏ p ∈ s, p
    let ms := (∏ p ∈ s, (p + 1) / 2) % 500
    change ms ∈ buckets.getD (10 * (us / 10 % 10) + us / 100 % 10) [] at hih
    have huT : uT = a * us := Finset.prod_insert ha
    have hstep := carry_free_depth2_step (hS a haS).2
      (prod_mod_ten_eq_one (fun x hx => (hS x (hs hx)).2))
      (mem_pal_of_mem hS hPal haS) (prod_pal_of_subset hS hPal hs)
      (by rw [← huT]; exact prod_pal_of_subset hS hPal hT)
    set c1 := us / 10 % 10
    set c2 := us / 100 % 10
    set a1 := a / 10 % 10
    set a2 := a / 100 % 10
    have hc1 : c1 < 10 := Nat.mod_lt _ (by decide)
    have hc2 : c2 < 10 := Nat.mod_lt _ (by decide)
    have ha1 : a1 < 10 := Nat.mod_lt _ (by decide)
    have ha2 : a2 < 10 := Nat.mod_lt _ (by decide)
    have hnc1 : c1 + a1 < 10 := by
      have : uT / 10 % 10 < 10 := Nat.mod_lt _ (by decide)
      rw [huT] at this; omega
    have hnc2 : c2 + c1 * a1 + a2 < 10 := by
      have : uT / 100 % 10 < 10 := Nat.mod_lt _ (by decide)
      rw [huT] at this
      have hcomm : a1 * c1 = c1 * a1 := mul_comm a1 c1
      omega
    have hcl := List.all_eq_true.mp hclosed c1 (List.mem_range.mpr hc1)
    have hcl := List.all_eq_true.mp hcl c2 (List.mem_range.mpr hc2)
    have hcl := List.all_eq_true.mp hcl ms hih
    have hcl := List.all_eq_true.mp hcl a1 (List.mem_range.mpr ha1)
    have hcl := List.all_eq_true.mp hcl a2 (List.mem_range.mpr ha2)
    simp only [hnc1, hnc2, decide_true, Bool.and_self, Bool.not_true, Bool.false_or,
      decide_eq_true_eq] at hcl
    have hmT_eq : mT = (ms * (1 + 5 * a1 + 50 * a2)) % 500 := by
      unfold mT ms
      rw [Finset.prod_insert ha, Nat.mul_mod, half_mod_500 (hS a haS).2, mul_comm]
      simp only [Nat.mod_mul_mod, Nat.mul_mod_mod, a1, a2]
    have hidx1 : uT / 10 % 10 = c1 + a1 := by rw [huT, hstep.1]; ring
    have hidx2 : uT / 100 % 10 = c2 + c1 * a1 + a2 := by
      rw [huT, hstep.2]; ring
    rw [hmT_eq, hidx1, hidx2]
    exact hcl

set_option maxHeartbeats 6000000 in
private lemma depth2_windows {S : Finset ℕ} (hS : ∀ x ∈ S, Nat.Prime x ∧ x % 10 = 1)
    (hPal : ∀ d ∈ (∏ x ∈ S, x).divisors, Pal d)
    (hmPal : Pal (∏ x ∈ S, (x + 1) / 2)) :
    let u := ∏ x ∈ S, x
    let m := ∏ x ∈ S, (x + 1) / 2
    let r := S.card
    let L := Nat.log 10 (5 ^ r)
    (m % 2 = 1 →
      (1000 * 5 ^ r < 1545 * 10 ^ L ∧ Nat.log 10 m + r = Nat.log 10 u + L) ∨
      (7246 * 10 ^ L < 1000 * 5 ^ r ∧ Nat.log 10 m + r = Nat.log 10 u + L + 1)) ∧
    (m % 2 = 0 →
      2887 * 10 ^ L < 1000 * 5 ^ r ∧ 1000 * 5 ^ r < 5910 * 10 ^ L ∧
      (1000 * 5 ^ r < 3030 * 10 ^ L ∨ 3151 * 10 ^ L < 1000 * 5 ^ r) ∧
      Nat.log 10 m + r = Nat.log 10 u + L) := by
  intro u m r L
  let buckets : List (List ℕ) := [
    [1], [51], [101], [151], [201], [251], [301], [351], [401], [451],
    [6], [56,306], [106,356], [156,406], [206,456], [6,256], [56,306], [106,356], [156,406], [206,456],
    [11], [36,61], [111,336], [136,161], [211,436], [236,261], [36,311], [336,361], [136,411], [436,461],
    [16], [66,316], [66,116,366], [116,166,216,366,416], [16,166,216,416,466], [16,216,266,316,466], [16,66,116,266,316], [66,116,316,366,416], [116,166,216,366,416], [16,166,216,416,466],
    [21], [71], [121], [96,171], [121,221,396], [171,196,271,396], [196,221,296,321,496], [96,271,296,371,496], [96,296,321,396,421], [96,196,371,396,471],
    [26], [76,326], [126,376], [176,426], [126,226,476], [26,176,276,426], [76,176,226,326,476], [26,76,126,226,276,376,476], [26,76,176,226,276,326,376,426], [26,76,126,176,226,276,326,376,476],
    [31], [81], [131], [181], [231], [156,281], [331,456], [256,381], [56,231,431], [256,281,356,481],
    [36], [86,336], [136,386], [186,436], [236,486], [36,286], [86,186,336], [136,236,386,486], [36,186,286,436], [86,236,336,486],
    [41], [91], [141], [191], [241], [291], [341], [216,391], [16,441], [316,491],
    [46], [96,346], [146,396], [196,446], [246,496], [46,296], [96,346], [146,396], [196,246,446], [46,246,296,496]
  ]
  -- Partition S into short (log10 <= 2) and long (2 < log10)
  let Sshort := S.filter (fun p => Nat.log 10 p ≤ 2)
  let Slong := S.filter (fun p => 2 < Nat.log 10 p)
  have hSlong_eq : Slong = S.filter (fun p => ¬ Nat.log 10 p ≤ 2) := by
    ext p; simp only [Slong, Finset.mem_filter]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
  have hu_split : (∏ p ∈ Sshort, p) * (∏ p ∈ Slong, p) = u := by
    rw [hSlong_eq]; exact Finset.prod_filter_mul_prod_filter_not S _ _
  have hm_split : (∏ p ∈ Sshort, (p + 1) / 2) * (∏ p ∈ Slong, (p + 1) / 2) = m := by
    rw [hSlong_eq]; exact Finset.prod_filter_mul_prod_filter_not S _ _
  have hp1_split : (∏ p ∈ Sshort, (p + 1)) * (∏ p ∈ Slong, (p + 1)) = ∏ p ∈ S, (p + 1) := by
    rw [hSlong_eq]; exact Finset.prod_filter_mul_prod_filter_not S _ _
  have hlog_split : Nat.log 10 (∏ p ∈ Sshort, p) + Nat.log 10 (∏ p ∈ Slong, p) = Nat.log 10 u := by
    rw [← hu_split]
    exact (log_mul_units_one
      (prod_mod_ten_eq_one (fun x hx => (hS x (Finset.mem_filter.mp hx).1).2))
      (prod_mod_ten_eq_one (fun x hx => (hS x (Finset.mem_filter.mp hx).1).2))
      (prod_pal_of_subset hS hPal (Finset.filter_subset _ _))
      (prod_pal_of_subset hS hPal (Finset.filter_subset _ _))).symm
  have hSshort_sub : Sshort ⊆ ({11, 101, 131, 151, 181, 191} : Finset ℕ) := by
    intro p hp
    have hpS := (Finset.mem_filter.mp hp).1
    exact small_primes_le_two (hS p hpS).1 (hS p hpS).2 (mem_pal_of_mem hS hPal hpS)
      (Finset.mem_filter.mp hp).2
  let us := ∏ p ∈ Sshort, p
  let ul := ∏ p ∈ Slong, p
  let sn := ∏ p ∈ Sshort, (p + 1)
  let sd := 10 ^ Nat.log 10 us
  let sm := (∏ p ∈ Sshort, (p + 1) / 2) % 500
  let lm := (∏ p ∈ Slong, (p + 1) / 2) % 500
  let c1 := ul / 10 % 10
  let c2 := ul / 100 % 10
  have hlm_mem : lm ∈ buckets.getD (10 * c1 + c2) [] :=
    depth2_closure_mem hS hPal (Finset.filter_subset _ _)
  -- Reversal and high_window bounds
  let rev := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun h f n => n % 10 * 10 ^ h + f (n / 10))
  have rz : ∀ n, rev 0 n = 0 := fun _ => rfl
  have rs : ∀ h n, rev (h + 1) n = n % 10 * 10 ^ h + rev h (n / 10) := fun _ _ => rfl
  have hul_ne : ul ≠ 0 := prod_ne_zero_of_mod_ten (fun x hx => (hS x (Finset.mem_filter.mp hx).1).2)
  have hul_pal : Pal ul := prod_pal_of_subset hS hPal (Finset.filter_subset _ _)
  have hul_win := high_window rev rz rs hul_ne hul_pal rfl 2
  have hrev_ul : rev (2 + 1) ul = 100 + 10 * c1 + c2 := by
    have hul1 : ul % 10 = 1 := prod_mod_ten_eq_one (fun x hx => (hS x (Finset.mem_filter.mp hx).1).2)
    have h1 : rev 1 ul = 1 := by simp [rs, rz, hul1]
    have h2 : rev 2 ul = 10 + c1 := by
      change rev (1 + 1) ul = 10 + c1
      rw [rev_step rev rz rs 1 ul, h1]; simp [c1]
    rw [rev_step rev rz rs 2 ul, h2]
    change 10 * (10 + c1) + ul / 100 % 10 = 100 + 10 * c1 + c2
    ring
  rw [hrev_ul] at hul_win
  have hm_ne : m ≠ 0 := (Finset.prod_pos (fun x hx => by have := (hS x hx).1.two_le; omega)).ne'
  have hm_win := high_window rev rz rs hm_ne hmPal rfl 2
  obtain ⟨mult, hmult, hscale⟩ := mean_log_dichotomy hS hPal
  have h2475 := long_prod_bound_gt_two hS hPal
  have h10m := prod_ten_mul_mean hS
  change 10 ^ r * m = 5 ^ r * (∏ x ∈ S, (x + 1)) at h10m
  rw [← hp1_split] at h10m
  -- Combine bounds to get the pure-Nat inequalities on 5^r and 10^L
  let m500 := (sm * lm) % 500
  have hm_mod500 : m % 500 = m500 := by
    unfold m500 sm lm
    rw [← hm_split, Nat.mul_mod]
  have hm_mod1000 : m % 1000 = m500 ∨ m % 1000 = m500 + 500 := by
    have hlt := Nat.mod_lt m (by decide : 0 < 1000)
    have h5 : (m % 1000) % 500 = m500 := by
      rw [Nat.mod_mod_of_dvd m (by decide : 500 ∣ 1000), hm_mod500]
    omega
  have hrev_m : rev (2 + 1) m = 100 * (m % 1000 % 10) + 10 * (m % 1000 / 10 % 10) + m % 1000 / 100 % 10 := by
    rw [← rev_mod rev rz rs (2 + 1) m]
    have h1000 : (10 : ℕ) ^ (2 + 1) = 1000 := by decide
    rw [h1000]
    have h1 : rev 1 (m % 1000) = m % 1000 % 10 := by simp [rs, rz]
    have h2 : rev 2 (m % 1000) = 10 * (m % 1000 % 10) + m % 1000 / 10 % 10 := by
      change rev (1 + 1) (m % 1000) = _
      rw [rev_step rev rz rs 1, h1]; simp
    rw [rev_step rev rz rs 2, h2]
    ring
  set m1000 := m % 1000
  set r3 := 100 * (m1000 % 10) + 10 * (m1000 / 10 % 10) + m1000 / 100 % 10
  rw [hrev_m] at hm_win
  change r3 * 10 ^ Nat.log 10 m ≤ m * 10 ^ 2 ∧ m * 10 ^ 2 < (r3 + 1) * 10 ^ Nat.log 10 m at hm_win
  have hscale_full : 10 ^ (Nat.log 10 m + r) = mult * sd * 10 ^ Nat.log 10 ul * 10 ^ L := by
    rw [hscale, ← hlog_split, pow_add, pow_add]
    unfold sd; ring
  have hpos_ul : 0 < 10 ^ Nat.log 10 ul := by positivity
  -- Lower bound: 2474 * r3 * mult * sd * 10^L < 2475 * sn * (101 + 10*c1 + c2) * 5^r
  have hlo_ineq : 2474 * r3 * mult * sd * 10 ^ L < 2475 * sn * (101 + 10 * c1 + c2) * 5 ^ r := by
    have h1 : r3 * 10 ^ (Nat.log 10 m + r) ≤ 100 * (10 ^ r * m) := by
      rw [pow_add]
      have := Nat.mul_le_mul_right (10 ^ r) hm_win.1
      linarith only [this]
    rw [hscale_full, h10m] at h1
    have h2 : 2474 * (r3 * (mult * sd * 10 ^ Nat.log 10 ul * 10 ^ L)) ≤
        2474 * (100 * (5 ^ r * (sn * ∏ p ∈ Slong, (p + 1)))) := Nat.mul_le_mul_left 2474 h1
    have h3 : 2474 * (100 * (5 ^ r * (sn * ∏ p ∈ Slong, (p + 1)))) ≤
        2475 * (5 ^ r * sn * (ul * 10 ^ 2)) := by
      have := Nat.mul_le_mul_left (100 * 5 ^ r * sn) h2475
      change 100 * 5 ^ r * sn * (2474 * ∏ p ∈ Slong, (p + 1)) ≤ 100 * 5 ^ r * sn * (2475 * ul) at this
      linarith only [this]
    have h4 : 2475 * (5 ^ r * sn * (ul * 10 ^ 2)) <
        2475 * (5 ^ r * sn * ((100 + 10 * c1 + c2 + 1) * 10 ^ Nat.log 10 ul)) := by
      apply Nat.mul_lt_mul_of_pos_left _ (by decide)
      apply Nat.mul_lt_mul_of_pos_left hul_win.2
      have hsn_pos : 0 < sn := Finset.prod_pos (fun x _ => by omega)
      positivity
    have h5 := (h2.trans h3).trans_lt h4
    apply Nat.lt_of_mul_lt_mul_right (a := 10 ^ Nat.log 10 ul)
    linarith only [h5]
  -- Upper bound: sn * (100 + 10*c1 + c2) * 5^r < (r3 + 1) * mult * sd * 10^L
  have hhi_ineq : sn * (100 + 10 * c1 + c2) * 5 ^ r < (r3 + 1) * mult * sd * 10 ^ L := by
    have h1 : 100 * (10 ^ r * m) < (r3 + 1) * 10 ^ (Nat.log 10 m + r) := by
      rw [pow_add]
      have := Nat.mul_lt_mul_of_pos_right hm_win.2 (show 0 < 10 ^ r by positivity)
      linarith only [this]
    rw [hscale_full, h10m] at h1
    have hpl : ul ≤ ∏ p ∈ Slong, (p + 1) :=
      Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.le_succ _)
    have h2 : 5 ^ r * sn * ((100 + 10 * c1 + c2) * 10 ^ Nat.log 10 ul) ≤
        100 * (5 ^ r * (sn * ∏ p ∈ Slong, (p + 1))) := by
      have h2a := Nat.mul_le_mul_left (5 ^ r * sn) hul_win.1
      have h2b := Nat.mul_le_mul_left (5 ^ r * sn * 100) hpl
      linarith only [h2a, h2b]
    have h3 := h2.trans_lt h1
    apply Nat.lt_of_mul_lt_mul_right (a := 10 ^ Nat.log 10 ul)
    linarith only [h3]
  -- Carry-free condition between Sshort and Slong
  have hcf := carry_free_depth2_step
    (prod_mod_ten_eq_one (fun x hx => (hS x (Finset.mem_filter.mp hx).1).2))
    (prod_mod_ten_eq_one (fun x hx => (hS x (Finset.mem_filter.mp hx).1).2))
    (prod_pal_of_subset hS hPal (Finset.filter_subset _ _))
    (prod_pal_of_subset hS hPal (Finset.filter_subset _ _))
    (by rw [hu_split]; exact prod_pal_of_subset hS hPal Subset.rfl)
  change (us * ul) / 10 % 10 = us / 10 % 10 + c1 ∧
      (us * ul) / 100 % 10 = us / 100 % 10 + (us / 10 % 10) * c1 + c2 at hcf
  have hcf1 : us / 10 % 10 + c1 ≤ 9 := by
    have : (us * ul) / 10 % 10 < 10 := Nat.mod_lt _ (by decide)
    omega
  have hcf2 : us / 100 % 10 + (us / 10 % 10) * c1 + c2 ≤ 9 := by
    have : (us * ul) / 100 % 10 < 10 := Nat.mod_lt _ (by decide)
    omega
  -- Encode Sshort as a sublist of [11, 101, 131, 151, 181, 191]
  have hshort_props : ∃ sub ∈ ([11, 101, 131, 151, 181, 191] : List ℕ).sublists,
      let stepCF := fun (acc : Bool × ℕ × ℕ) (p : ℕ) =>
        let a1 := p / 10 % 10; let a2 := p / 100 % 10
        (acc.1 && decide (acc.2.1 + a1 ≤ 9) && decide (acc.2.2 + acc.2.1 * a1 + a2 ≤ 9),
         acc.2.1 + a1, acc.2.2 + acc.2.1 * a1 + a2)
      let cf := sub.foldl stepCF (true, 0, 0)
      cf.1 = true ∧ cf.2.1 = us / 10 % 10 ∧ cf.2.2 = us / 100 % 10 ∧
      (sub.map (fun p => p + 1)).prod = sn ∧
      (sub.map (fun p => if p = 11 then 10 else 100)).prod = sd ∧
      sub.foldl (fun acc p => (acc * ((p + 1) / 2)) % 500) 1 = sm := by
    let base : List ℕ := [11, 101, 131, 151, 181, 191]
    let sub := base.filter (fun p => decide (p ∈ Sshort))
    have hsub_mem : sub ∈ base.sublists := List.mem_sublists.mpr (List.filter_sublist)
    have hsub_nd : sub.Nodup := (by decide : base.Nodup).filter _
    have hsub_fin : sub.toFinset = Sshort := by
      ext p
      simp only [List.mem_toFinset, sub, List.mem_filter, decide_eq_true_eq]
      constructor
      · exact fun h => h.2
      · intro hp
        have hmem := hSshort_sub hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        exact ⟨by simp [base]; tauto, hp⟩
    have hprod_map (f : ℕ → ℕ) : (sub.map f).prod = ∏ p ∈ Sshort, f p := by
      rw [← hsub_fin, List.prod_toFinset _ hsub_nd]
    have hfold_cf : ∀ l : List ℕ, l.Nodup → l.toFinset ⊆ S →
        let stepCF := fun (acc : Bool × ℕ × ℕ) (p : ℕ) =>
          let a1 := p / 10 % 10; let a2 := p / 100 % 10
          (acc.1 && decide (acc.2.1 + a1 ≤ 9) && decide (acc.2.2 + acc.2.1 * a1 + a2 ≤ 9),
           acc.2.1 + a1, acc.2.2 + acc.2.1 * a1 + a2)
        let cf := l.foldl stepCF (true, 0, 0)
        cf.1 = true ∧ cf.2.1 = l.prod / 10 % 10 ∧ cf.2.2 = l.prod / 100 % 10 := by
      intro l
      induction l using List.reverseRecOn with
      | nil => intro _ _; simp
      | append_singleton l a ih =>
        intro hnd hsub
        have hnd' : l.Nodup := (List.nodup_append.mp hnd).1
        have ha_not : a ∉ l := fun h => (List.nodup_append.mp hnd).2.2 a h a (by simp) rfl
        have hsub' : l.toFinset ⊆ S := fun x hx => hsub (by simp [List.mem_toFinset.mp hx])
        have haS : a ∈ S := hsub (by simp)
        obtain ⟨h1, h2, h3⟩ := ih hnd' hsub'
        simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.prod_append,
          List.prod_cons, List.prod_nil, mul_one]
        have hl_prod : l.prod = ∏ x ∈ l.toFinset, x := by
          simpa using (List.prod_toFinset id hnd').symm
        have hl_pal : Pal l.prod := by rw [hl_prod]; exact prod_pal_of_subset hS hPal hsub'
        have hl1 : l.prod % 10 = 1 := by
          rw [hl_prod]; exact prod_mod_ten_eq_one (fun x hx => (hS x (hsub' hx)).2)
        have hla_pal : Pal (l.prod * a) := by
          have heq : (l ++ [a]).toFinset = insert a l.toFinset := by ext x; simp
          have hp : Pal (∏ x ∈ (l ++ [a]).toFinset, x) := prod_pal_of_subset hS hPal hsub
          rw [heq, Finset.prod_insert (by simp [ha_not]), ← hl_prod, mul_comm] at hp
          exact hp
        have hst := carry_free_depth2_step hl1 (hS a haS).2 hl_pal (mem_pal_of_mem hS hPal haS) hla_pal
        have hlt1 : (l.prod * a) / 10 % 10 < 10 := Nat.mod_lt _ (by decide)
        have hlt2 : (l.prod * a) / 100 % 10 < 10 := Nat.mod_lt _ (by decide)
        dsimp only at h1 h2 h3 ⊢
        rw [h1, h2, h3]
        refine ⟨?_, by omega, by omega⟩
        simp only [Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨by omega, by omega⟩
    have hfold_sm : ∀ l : List ℕ,
        l.foldl (fun acc p => (acc * ((p + 1) / 2)) % 500) 1 = (l.map (fun p => (p + 1) / 2)).prod % 500 := by
      intro l
      induction l using List.reverseRecOn with
      | nil => simp
      | append_singleton l a ih =>
        simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.map_append,
          List.map_cons, List.map_nil, List.prod_append, List.prod_cons, List.prod_nil, mul_one, ih]
        rw [Nat.mod_mul_mod]
    have hcf_sub := hfold_cf sub hsub_nd (by rw [hsub_fin]; exact Finset.filter_subset _ _)
    have hprod_id : sub.prod = us := by simpa using hprod_map id
    have hsd_eq : sd = ∏ p ∈ Sshort, (if p = 11 then 10 else 100) := by
      unfold sd us
      rw [log_prod_eq_sum hS hPal (Finset.filter_subset _ _), ← Finset.prod_pow_eq_pow_sum]
      apply Finset.prod_congr rfl
      intro p hp
      have hmem := hSshort_sub hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    refine ⟨sub, hsub_mem, hcf_sub.1, ?_, ?_, hprod_map (fun p => p + 1), ?_, ?_⟩
    · rw [hcf_sub.2.1, hprod_id]
    · rw [hcf_sub.2.2, hprod_id]
    · rw [hprod_map, ← hsd_eq]
    · rw [hfold_sm, hprod_map]
  obtain ⟨sub, hsub_mem, hcf_ok, hsc1_eq, hsc2_eq, hsn_m, hsd_m, hsm_m⟩ := hshort_props
  -- Now run a single fast kernel check over the 18 carry-free sublists x 243 bucket states!
  have h5_lo : 10 ^ L ≤ 5 ^ r := Nat.pow_log_le_self 10 (by positivity)
  have h5_hi : 5 ^ r < 10 * 10 ^ L := by
    simpa [pow_succ, mul_comm] using Nat.lt_pow_succ_log_self (by decide : 1 < 10) (5 ^ r)
  have hkernel : (([11, 101, 131, 151, 181, 191] : List ℕ).sublists.all fun sb =>
      let stepCF := fun (acc : Bool × ℕ × ℕ) (p : ℕ) =>
        let a1 := p / 10 % 10; let a2 := p / 100 % 10
        (acc.1 && decide (acc.2.1 + a1 ≤ 9) && decide (acc.2.2 + acc.2.1 * a1 + a2 ≤ 9),
         acc.2.1 + a1, acc.2.2 + acc.2.1 * a1 + a2)
      let cf := sb.foldl stepCF (true, 0, 0)
      if !cf.1 then true else
      let sc1 := cf.2.1
      let sc2 := cf.2.2
      let sn_m := (sb.map (fun p => p + 1)).prod
      let sd_m := (sb.map (fun p => if p = 11 then 10 else 100)).prod
      let sm_m := sb.foldl (fun acc p => (acc * ((p + 1) / 2)) % 500) 1
      (List.range (10 - sc1)).all fun lc1 =>
        let lim2 := 10 - (sc2 + sc1 * lc1)
        (List.range lim2).all fun lc2 =>
        (buckets.getD (10 * lc1 + lc2) []).all fun lm0 =>
          let m5 := (sm_m * lm0) % 500
          [m5, m5 + 500].all fun m10 =>
            if m10 % 10 == 0 then true else
            let r3v := 100 * (m10 % 10) + 10 * (m10 / 10 % 10) + m10 / 100 % 10
            [1, 10].all fun mv =>
              let lo_n := 2474 * r3v * mv * sd_m
              let lo_d := 2475 * sn_m * (101 + 10 * lc1 + lc2)
              let hi_n := (r3v + 1) * mv * sd_m
              let hi_d := sn_m * (100 + 10 * lc1 + lc2)
              if hi_n ≤ hi_d || lo_n ≥ 10 * lo_d || lo_n * hi_d ≥ hi_n * lo_d then true
              else if m10 % 2 == 1 then
                (mv == 1 && 1000 * hi_n ≤ 1545 * hi_d) ||
                (mv == 10 && 7246 * lo_d ≤ 1000 * lo_n)
              else
                mv == 1 && 2887 * lo_d ≤ 1000 * lo_n && 1000 * hi_n ≤ 5910 * hi_d &&
                (1000 * hi_n ≤ 3030 * hi_d || 3151 * lo_d ≤ 1000 * lo_n)) = true := by
    unfold buckets
    decide +kernel
  have hcheck := List.all_eq_true.mp hkernel sub hsub_mem
  dsimp only at hcheck
  rw [hcf_ok, hsc1_eq, hsc2_eq, hsn_m, hsd_m, hsm_m] at hcheck
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcheck
  have hcheck := List.all_eq_true.mp hcheck c1 (List.mem_range.mpr (by omega))
  have hcheck := List.all_eq_true.mp hcheck c2 (List.mem_range.mpr (by omega))
  have hcheck := List.all_eq_true.mp hcheck lm hlm_mem
  have hm1000_mem : m1000 ∈ [m500, m500 + 500] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact hm_mod1000
  have hcheck := List.all_eq_true.mp hcheck m1000 hm1000_mem
  have hm10_nz : m1000 % 10 ≠ 0 := by
    have h1 : m1000 % 10 = m % 10 := Nat.mod_mod_of_dvd m (by decide : 10 ∣ 1000)
    rw [h1]
    exact (pal_at_log hm_ne hmPal).1.ne'
  simp only [beq_iff_eq, hm10_nz, ↓reduceIte] at hcheck
  have hmult_mem : mult ∈ [1, 10] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hmult
  have hcheck := List.all_eq_true.mp hcheck mult hmult_mem
  set lo_n := 2474 * r3 * mult * sd
  set lo_d := 2475 * sn * (101 + 10 * c1 + c2)
  set hi_n := (r3 + 1) * mult * sd
  set hi_d := sn * (100 + 10 * c1 + c2)
  -- The interval [lo_n/lo_d, hi_n/hi_d] contains 5^r / 10^L in [1, 10), so the empty-check is false!
  have hnot_empty1 : ¬ hi_n ≤ hi_d := by
    intro h
    have h1 : hi_d * 5 ^ r < hi_n * 10 ^ L := by simpa [hi_d, hi_n] using hhi_ineq
    have h2 : hi_n * 10 ^ L ≤ hi_d * 10 ^ L := Nat.mul_le_mul_right _ h
    have h3 : hi_d * 10 ^ L ≤ hi_d * 5 ^ r := Nat.mul_le_mul_left _ h5_lo
    omega
  have hnot_empty2 : ¬ lo_n ≥ 10 * lo_d := by
    intro h
    have h1 : lo_n * 10 ^ L < lo_d * 5 ^ r := by
      have : 2474 * r3 * mult * sd * 10 ^ L < 2475 * sn * (101 + 10 * c1 + c2) * 5 ^ r := hlo_ineq
      simpa [lo_n, lo_d] using this
    have h2 : lo_d * 5 ^ r < lo_d * (10 * 10 ^ L) :=
      Nat.mul_lt_mul_of_pos_left h5_hi (by unfold lo_d sn; positivity)
    have h3 : 10 * lo_d * 10 ^ L ≤ lo_n * 10 ^ L := Nat.mul_le_mul_right _ h
    linarith only [h1, h2, h3]
  have hnot_empty3 : ¬ lo_n * hi_d ≥ hi_n * lo_d := by
    intro h
    have h1 : lo_n * 10 ^ L < lo_d * 5 ^ r := by simpa [lo_n, lo_d] using hlo_ineq
    have h2 : hi_d * 5 ^ r < hi_n * 10 ^ L := by simpa [hi_d, hi_n] using hhi_ineq
    have h3 : (lo_n * 10 ^ L) * hi_d < (lo_d * 5 ^ r) * hi_d :=
      Nat.mul_lt_mul_of_pos_right h1 (by unfold hi_d sn; positivity)
    have h4 : (hi_d * 5 ^ r) * lo_d < (hi_n * 10 ^ L) * lo_d :=
      Nat.mul_lt_mul_of_pos_right h2 (by unfold lo_d sn; positivity)
    have h5 : (lo_n * hi_d) * 10 ^ L < (hi_n * lo_d) * 10 ^ L := by linarith only [h3, h4]
    have h6 : lo_n * hi_d < hi_n * lo_d := Nat.lt_of_mul_lt_mul_right h5
    omega
  have hne_bool : (decide (hi_n ≤ hi_d) || decide (lo_n ≥ 10 * lo_d) || decide (lo_n * hi_d ≥ hi_n * lo_d)) = false := by
    simp [hnot_empty1, hnot_empty2, hnot_empty3]
  rw [hne_bool] at hcheck
  simp only [Bool.false_eq_true, ↓reduceIte] at hcheck
  have hm_par : m1000 % 2 = m % 2 := Nat.mod_mod_of_dvd m (by decide : 2 ∣ 1000)
  have hscale_m : (mult = 1 → Nat.log 10 m + r = Nat.log 10 u + L) ∧
      (mult = 10 → Nat.log 10 m + r = Nat.log 10 u + L + 1) := by
    constructor
    · intro h1; rw [h1, one_mul] at hscale
      exact Nat.pow_right_injective (by decide : 1 < 10) hscale
    · intro h10; rw [h10, ← pow_succ'] at hscale
      exact Nat.pow_right_injective (by decide : 1 < 10) hscale
  have hhi_pos : 0 < hi_d := by unfold hi_d sn; positivity
  have hlo_pos : 0 < lo_d := by unfold lo_d sn; positivity
  have hlt_of_hi (C : ℕ) (hC : 1000 * hi_n ≤ C * hi_d) : 1000 * 5 ^ r < C * 10 ^ L := by
    have h1 : hi_d * (1000 * 5 ^ r) < 1000 * hi_n * 10 ^ L := by
      have := Nat.mul_lt_mul_of_pos_left hhi_ineq (by decide : 0 < 1000)
      change 1000 * (hi_d * 5 ^ r) < 1000 * (hi_n * 10 ^ L) at this
      linarith only [this]
    have h2 : 1000 * hi_n * 10 ^ L ≤ C * hi_d * 10 ^ L := Nat.mul_le_mul_right _ hC
    apply Nat.lt_of_mul_lt_mul_left (a := hi_d)
    linarith only [h1, h2]
  have hgt_of_lo (C : ℕ) (hC : C * lo_d ≤ 1000 * lo_n) : C * 10 ^ L < 1000 * 5 ^ r := by
    have h1 : 1000 * lo_n * 10 ^ L < lo_d * (1000 * 5 ^ r) := by
      have := Nat.mul_lt_mul_of_pos_left hlo_ineq (by decide : 0 < 1000)
      change 1000 * (lo_n * 10 ^ L) < 1000 * (lo_d * 5 ^ r) at this
      linarith only [this]
    have h2 : C * lo_d * 10 ^ L ≤ 1000 * lo_n * 10 ^ L := Nat.mul_le_mul_right _ hC
    apply Nat.lt_of_mul_lt_mul_left (a := lo_d)
    linarith only [h1, h2]
  constructor
  · intro hodd
    have h1 : m1000 % 2 = 1 := hm_par.trans hodd
    simp only [h1, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true,
      beq_iff_eq, decide_eq_true_eq] at hcheck
    rcases hcheck with ⟨hm1, hb⟩ | ⟨hm10, hb⟩
    · exact Or.inl ⟨hlt_of_hi 1545 hb, hscale_m.1 hm1⟩
    · exact Or.inr ⟨hgt_of_lo 7246 hb, hscale_m.2 hm10⟩
  · intro heven
    have h0 : m1000 % 2 ≠ 1 := by rw [hm_par, heven]; decide
    simp only [beq_iff_eq, h0, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq] at hcheck
    obtain ⟨⟨⟨hm1, hlo_e⟩, hhi_e⟩, hgap⟩ := hcheck
    refine ⟨hgt_of_lo 2887 hlo_e, hlt_of_hi 5910 hhi_e, ?_, hscale_m.1 hm1⟩
    rcases hgap with hga | hgb
    · exact Or.inl (hlt_of_hi 3030 hga)
    · exact Or.inr (hgt_of_lo 3151 hgb)

/-! ### Section 4: Unified fixed-cardinality carry-free prefix-tree engine -/

private lemma ins_perm (ins : ℕ → List ℕ → List ℕ)
    (hi_nil : ∀ x, ins x [] = [x])
    (hi_cons : ∀ x y ys, ins x (y :: ys) = if Nat.ble x y then x :: y :: ys else y :: ins x ys)
    (x : ℕ) (l : List ℕ) : (ins x l).Perm (x :: l) := by
  induction l with
  | nil => rw [hi_nil]
  | cons y ys ih =>
    rw [hi_cons]
    split_ifs
    · exact List.Perm.refl _
    · exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)

private lemma ins_sorted (ins : ℕ → List ℕ → List ℕ)
    (hi_nil : ∀ x, ins x [] = [x])
    (hi_cons : ∀ x y ys, ins x (y :: ys) = if Nat.ble x y then x :: y :: ys else y :: ins x ys)
    (x : ℕ) (l : List ℕ) (hl : l.Pairwise (· ≤ ·)) :
    (ins x l).Pairwise (· ≤ ·) := by
  induction l with
  | nil => rw [hi_nil]; exact List.pairwise_singleton _ _
  | cons y ys ih =>
    rw [hi_cons]
    rw [List.pairwise_cons] at hl
    split_ifs with hxy
    · have hxy' : x ≤ y := Nat.ble_eq.mp hxy
      rw [List.pairwise_cons]
      refine ⟨fun z hz => ?_, List.pairwise_cons.mpr hl⟩
      rcases List.mem_cons.mp hz with rfl | hzs
      · exact hxy'
      · exact hxy'.trans (hl.1 z hzs)
    · have hxy' : ¬ x ≤ y := fun h => hxy (Nat.ble_eq.mpr h)
      rw [List.pairwise_cons]
      refine ⟨fun z hz => ?_, ih hl.2⟩
      have hzm := (ins_perm ins hi_nil hi_cons x ys).mem_iff.mp hz
      rcases List.mem_cons.mp hzm with rfl | hzs
      · omega
      · exact hl.1 z hzs

private lemma insSort_perm (ins : ℕ → List ℕ → List ℕ)
    (hi_nil : ∀ x, ins x [] = [x])
    (hi_cons : ∀ x y ys, ins x (y :: ys) = if Nat.ble x y then x :: y :: ys else y :: ins x ys)
    (insSort : List ℕ → List ℕ)
    (hs_nil : insSort [] = [])
    (hs_cons : ∀ x xs, insSort (x :: xs) = ins x (insSort xs))
    (l : List ℕ) : (insSort l).Perm l := by
  induction l with
  | nil => rw [hs_nil]
  | cons x xs ih =>
    rw [hs_cons]
    exact (ins_perm ins hi_nil hi_cons x _).trans (List.Perm.cons x ih)

private lemma insSort_sorted (ins : ℕ → List ℕ → List ℕ)
    (hi_nil : ∀ x, ins x [] = [x])
    (hi_cons : ∀ x y ys, ins x (y :: ys) = if Nat.ble x y then x :: y :: ys else y :: ins x ys)
    (insSort : List ℕ → List ℕ)
    (hs_nil : insSort [] = [])
    (hs_cons : ∀ x xs, insSort (x :: xs) = ins x (insSort xs))
    (l : List ℕ) : (insSort l).Pairwise (· ≤ ·) := by
  induction l with
  | nil => rw [hs_nil]; exact List.Pairwise.nil
  | cons x xs ih =>
    rw [hs_cons]
    exact ins_sorted ins hi_nil hi_cons x _ ih

private lemma insSort_eq_of_perm (ins : ℕ → List ℕ → List ℕ)
    (hi_nil : ∀ x, ins x [] = [x])
    (hi_cons : ∀ x y ys, ins x (y :: ys) = if Nat.ble x y then x :: y :: ys else y :: ins x ys)
    (insSort : List ℕ → List ℕ)
    (hs_nil : insSort [] = [])
    (hs_cons : ∀ x xs, insSort (x :: xs) = ins x (insSort xs))
    {l₁ l₂ : List ℕ} (h : l₁.Perm l₂) :
    insSort l₁ = insSort l₂ := by
  have hp : (insSort l₁).Perm (insSort l₂) :=
    (insSort_perm ins hi_nil hi_cons insSort hs_nil hs_cons l₁).trans
      (h.trans (insSort_perm ins hi_nil hi_cons insSort hs_nil hs_cons l₂).symm)
  exact hp.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
    (insSort_sorted ins hi_nil hi_cons insSort hs_nil hs_cons l₁)
    (insSort_sorted ins hi_nil hi_cons insSort hs_nil hs_cons l₂)

private lemma digList_len (digList : ℕ → ℕ → List ℕ)
    (hd_zero : ∀ n, digList 0 n = [])
    (hd_succ : ∀ l n, digList (l + 1) n = (n % 10) :: digList l (n / 10))
    (l n : ℕ) : (digList l n).length = l := by
  induction l generalizing n with
  | zero => rw [hd_zero]; rfl
  | succ l ih => rw [hd_succ, List.length_cons, ih]

private lemma digList_getD (digList : ℕ → ℕ → List ℕ)
    (_hd_zero : ∀ n, digList 0 n = [])
    (hd_succ : ∀ l n, digList (l + 1) n = (n % 10) :: digList l (n / 10))
    (l n i : ℕ) (hi : i < l) :
    (digList l n).getD i 0 = n / 10 ^ i % 10 := by
  induction l generalizing n i with
  | zero => omega
  | succ l ih =>
    rw [hd_succ]
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.getD_cons_succ, ih (n / 10) i (by omega), Nat.div_div_eq_div_mul, pow_succ']

private lemma pow10Log_eq (pow10Log : ℕ → ℕ → ℕ)
    (hp10_zero : ∀ n, pow10Log 0 n = 1)
    (hp10_succ : ∀ l n, pow10Log (l + 1) n = if Nat.blt n 10 then 1 else 10 * pow10Log l (n / 10))
    (l n : ℕ) (hn : n ≠ 0) (hl : Nat.log 10 n ≤ l) :
    pow10Log l n = 10 ^ Nat.log 10 n := by
  induction l generalizing n with
  | zero =>
    rw [hp10_zero]
    have : Nat.log 10 n = 0 := by omega
    rw [this, pow_zero]
  | succ l ih =>
    rw [hp10_succ]
    split_ifs with hlt
    · have : Nat.log 10 n = 0 := Nat.log_eq_zero_iff.mpr (Or.inl (Nat.blt_eq.mp hlt))
      rw [this, pow_zero]
    · have hge : 10 ≤ n := Nat.le_of_not_lt (fun h => hlt (Nat.blt_eq.mpr h))
      have hdiv_ne : n / 10 ≠ 0 := by omega
      have hlog : Nat.log 10 n = Nat.log 10 (n / 10) + 1 := Nat.log_of_one_lt_of_le (by decide) hge
      rw [hlog] at hl ⊢
      rw [ih (n / 10) hdiv_ne (by omega), pow_succ']

private lemma exists_perm_map_eq {α β : Type*} {f : α → β} {l : List α} {l' : List β}
    (h : l'.Perm (l.map f)) : ∃ L : List α, L.Perm l ∧ L.map f = l' := by
  induction l' generalizing l with
  | nil =>
    have hl : l = [] := by
      have := h.length_eq
      simp at this
      exact List.eq_nil_of_length_eq_zero this.symm
    exact ⟨[], by rw [hl], rfl⟩
  | cons b bs ih =>
    have hb : b ∈ l.map f := h.mem_iff.mp List.mem_cons_self
    obtain ⟨a, ha_mem, rfl⟩ := List.mem_map.mp hb
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem ha_mem
    have hperm_l : (a :: (l₁ ++ l₂)).Perm (l₁ ++ a :: l₂) := List.perm_middle.symm
    have hmap : (f a :: bs).Perm (f a :: (l₁ ++ l₂).map f) := by
      have hm := hperm_l.symm.map f
      simp only [List.map_append, List.map_cons] at hm ⊢
      have h' := h
      simp only [List.map_append, List.map_cons] at h'
      exact h'.trans hm
    obtain ⟨L, hL_perm, hL_map⟩ := ih ((List.perm_cons (f a)).mp hmap)
    exact ⟨a :: L, (List.Perm.cons a hL_perm).trans hperm_l, by simp [hL_map]⟩

private lemma list_foldl_add_eq_sum (l : List ℕ) (a : ℕ) :
    l.foldl (· + ·) a = a + l.sum := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih => simp [ih, add_assoc]

private lemma list_foldl_mul_eq_prod (l : List ℕ) (a : ℕ) :
    l.foldl (· * ·) a = a * l.prod := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih => simp [ih, mul_assoc]

private lemma mulPoly_len (md : ℕ) (p q : List ℕ) :
    ((List.range (md + 1)).map fun i =>
      ((List.range (i + 1)).map fun j => p.getD j 0 * q.getD (i - j) 0).foldl (· + ·) 0).length = md + 1 := by
  simp

private lemma mulPoly_getD (md : ℕ) (p q : List ℕ) (i : ℕ) (hi : i ≤ md) :
    ((List.range (md + 1)).map fun i =>
      ((List.range (i + 1)).map fun j => p.getD j 0 * q.getD (i - j) 0).foldl (· + ·) 0).getD i 0 =
    ∑ j ∈ Finset.range (i + 1), p.getD j 0 * q.getD (i - j) 0 := by
  have hlt : i < ((List.range (md + 1)).map fun i =>
      ((List.range (i + 1)).map fun j => p.getD j 0 * q.getD (i - j) 0).foldl (· + ·) 0).length := by
    simp; omega
  rw [List.getD_eq_getElem _ _ hlt, List.getElem_map, List.getElem_range,
      list_foldl_add_eq_sum, zero_add]
  have hsum : ∀ n (g : ℕ → ℕ), ((List.range n).map g).sum = ∑ j ∈ Finset.range n, g j := by
    intro n g
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
          ih, Finset.sum_range_succ]
  rw [hsum]

private lemma mulPoly_le_coeff (md : ℕ) {p q : List ℕ} {P Q : ℕ[X]}
    (hp : ∀ i ≤ md, p.getD i 0 ≤ P.coeff i) (hq : ∀ i ≤ md, q.getD i 0 ≤ Q.coeff i)
    (i : ℕ) (hi : i ≤ md) :
    ((List.range (md + 1)).map fun i =>
      ((List.range (i + 1)).map fun j => p.getD j 0 * q.getD (i - j) 0).foldl (· + ·) 0).getD i 0 ≤
    (P * Q).coeff i := by
  rw [mulPoly_getD md p q i hi, Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => P.coeff a * Q.coeff b)]
  apply Finset.sum_le_sum
  intro j hj
  have hji : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  exact Nat.mul_le_mul (hp j (by omega)) (hq (i - j) (by omega))

private lemma addShift_eq_mulPoly (digList : ℕ → ℕ → List ℕ)
    (hd_zero : ∀ n, digList 0 n = [])
    (hd_succ : ∀ l n, digList (l + 1) n = (n % 10) :: digList l (n / 10))
    {md k v c : ℕ} (hk : k ≤ md) (hv : v < 10 ^ k) (hc : c < 10)
    {cP : List ℕ} (hlen : cP.length = md + 1) :
    let mulPoly := fun (p q : List ℕ) =>
      (List.range (md + 1)).map fun i =>
        ((List.range (i + 1)).map fun j => p.getD j 0 * q.getD (i - j) 0).foldl (· + ·) 0
    List.zipWith (fun a b => a + c * b) (mulPoly cP (digList (md + 1) v)) (List.replicate k 0 ++ cP) =
      mulPoly cP (digList (md + 1) (v + c * 10 ^ k)) := by
  intro mulPoly
  have hmlen : ∀ q, (mulPoly cP q).length = md + 1 := fun _ => by simp [mulPoly]
  have hzlen : (List.zipWith (fun a b => a + c * b) (mulPoly cP (digList (md + 1) v)) (List.replicate k 0 ++ cP)).length = md + 1 := by
    simp [hmlen, hlen]
  apply List.ext_getElem (by rw [hzlen, hmlen])
  intro i hi1 hi2
  have himd : i ≤ md := by rw [hzlen] at hi1; omega
  have hget : ∀ q, (mulPoly cP q)[i]'(by rw [hmlen]; omega) =
      ∑ j ∈ Finset.range (i + 1), cP.getD j 0 * q.getD (i - j) 0 := by
    intro q
    rw [← List.getD_eq_getElem (mulPoly cP q) 0 (by rw [hmlen]; omega)]
    exact mulPoly_getD md cP q i himd
  rw [List.getElem_zipWith, hget, hget]
  have hdig_vc : ∀ t ≤ md, (digList (md + 1) (v + c * 10 ^ k)).getD t 0 =
      (digList (md + 1) v).getD t 0 + if t = k then c else 0 := by
    intro t ht
    rw [digList_getD digList hd_zero hd_succ (md + 1) _ t (by omega),
        digList_getD digList hd_zero hd_succ (md + 1) _ t (by omega)]
    by_cases hlt : t < k
    · have hneq : t ≠ k := by omega
      rw [if_neg hneq, add_zero]
      have hdvd : 10 ^ (t + 1) ∣ 10 ^ k := Nat.pow_dvd_pow 10 (by omega)
      obtain ⟨q, hq⟩ := hdvd
      have h1 : (v + c * 10 ^ k) / 10 ^ t % 10 = (v + c * (10 ^ t * 10 * q)) / 10 ^ t % 10 := by
        rw [hq, pow_succ]
      rw [h1, show c * (10 ^ t * 10 * q) = 10 ^ t * (10 * (c * q)) by ring,
          Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]
    · by_cases heq : t = k
      · subst heq; rw [if_pos rfl]
        rw [Nat.div_eq_of_lt hv, Nat.zero_mod, zero_add,
            Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hv, zero_add,
            Nat.mod_eq_of_lt hc]
      · have hgt : k < t := by omega
        rw [if_neg heq, add_zero]
        have hlt1 : v < 10 ^ t := hv.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
        have hlt2 : v + c * 10 ^ k < 10 ^ t := by
          have h10k : 10 ^ (k + 1) ≤ 10 ^ t := Nat.pow_le_pow_right (by decide) (by omega)
          have : c * 10 ^ k + 10 ^ k ≤ 10 * 10 ^ k := by
            have := Nat.mul_le_mul_right (10 ^ k) (show c + 1 ≤ 10 by omega)
            linarith only [this]
          rw [pow_succ'] at h10k; omega
        rw [Nat.div_eq_of_lt hlt1, Nat.div_eq_of_lt hlt2]
  have hrep : (List.replicate k 0 ++ cP)[i]'(by simp [hlen]; omega) =
      if i < k then 0 else cP.getD (i - k) 0 := by
    rw [List.getElem_append]
    split_ifs with h1 h2
    · simp
    · simp at h1; omega
    · simp at h1; omega
    · simp only [List.length_replicate]
      rw [List.getD_eq_getElem cP 0 (by omega)]
  rw [hrep]
  have hsum_eq : ∑ j ∈ Finset.range (i + 1), cP.getD j 0 * (digList (md + 1) (v + c * 10 ^ k)).getD (i - j) 0 =
      (∑ j ∈ Finset.range (i + 1), cP.getD j 0 * (digList (md + 1) v).getD (i - j) 0) +
      ∑ j ∈ Finset.range (i + 1), cP.getD j 0 * (if i - j = k then c else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have hji : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [hdig_vc (i - j) (by omega), mul_add]
  rw [hsum_eq]
  congr 1
  by_cases hik : i < k
  · rw [if_pos hik, mul_zero]
    symm; apply Finset.sum_eq_zero
    intro j hj; rw [if_neg (by omega), mul_zero]
  · rw [if_neg hik]
    have hmem : i - k ∈ Finset.range (i + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single (i - k)]
    · rw [if_pos (by omega), mul_comm]
    · intro j hj hne
      have hji : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [if_neg (by omega), mul_zero]
    · intro h; exact absurd hmem h

private lemma mulPoly_digList_one (digList : ℕ → ℕ → List ℕ)
    (hd_zero : ∀ n, digList 0 n = [])
    (hd_succ : ∀ l n, digList (l + 1) n = (n % 10) :: digList l (n / 10))
    {md : ℕ} {cP : List ℕ} (hlen : cP.length = md + 1) :
    ((List.range (md + 1)).map fun i =>
      ((List.range (i + 1)).map fun j => cP.getD j 0 * (digList (md + 1) 1).getD (i - j) 0).foldl (· + ·) 0) = cP := by
  apply List.ext_getElem (by simp [hlen])
  intro i hi1 hi2
  have himd : i ≤ md := by omega
  rw [← List.getD_eq_getElem _ 0 hi1, mulPoly_getD md cP (digList (md + 1) 1) i himd]
  rw [Finset.sum_eq_single i]
  · rw [Nat.sub_self, digList_getD digList hd_zero hd_succ (md + 1) 1 0 (by omega),
        List.getD_eq_getElem cP 0 hi2]
    simp
  · intro j hj hne
    have hji : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [digList_getD digList hd_zero hd_succ (md + 1) 1 (i - j) (by omega)]
    have h10 : 1 < 10 ^ (i - j) := by
      have : 10 ≤ 10 ^ (i - j) := Nat.le_self_pow (by omega) 10; omega
    rw [Nat.div_eq_of_lt h10]; simp
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

private lemma digList_mod_le_poly (digList : ℕ → ℕ → List ℕ)
    (hd_zero : ∀ n, digList 0 n = [])
    (hd_succ : ∀ l n, digList (l + 1) n = (n % 10) :: digList l (n / 10))
    {n k md : ℕ} (hn : n ≠ 0) (hp : Pal n) :
    let P := Polynomial.ofFn (Nat.digits 10 n).length (fun i => (Nat.digits 10 n)[i.val])
    ∀ i ≤ md, (digList (md + 1) (n % 10 ^ (k + 1))).getD i 0 ≤ P.coeff i := by
  intro P i hi
  rw [digList_getD digList hd_zero hd_succ (md + 1) (n % 10 ^ (k + 1)) i (by omega)]
  have hc := (dec_poly_props hn hp).2.2.2 i
  change P.coeff i = n / 10 ^ i % 10 at hc
  rw [hc]
  by_cases hik : i ≤ k
  · have hdvd : 10 ^ i * 10 ∣ 10 ^ (k + 1) := by
      have : 10 ^ i * 10 = 10 ^ (i + 1) := (pow_succ 10 i).symm
      rw [this]
      exact Nat.pow_dvd_pow 10 (by omega)
    have heq : (n % 10 ^ (k + 1)) / 10 ^ i % 10 = n / 10 ^ i % 10 := by
      rw [← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd n hdvd, Nat.mod_mul_right_div_self]
    rw [heq]
  · have hlt : n % 10 ^ (k + 1) < 10 ^ i :=
      (Nat.mod_lt n (by positivity)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.div_eq_of_lt hlt]
    simp

private lemma poly_ok_of_le_prod {S T : Finset ℕ} (hS : ∀ x ∈ S, Nat.Prime x ∧ x % 10 = 1)
    (hPal : ∀ d ∈ (∏ x ∈ S, x).divisors, Pal d) (hT : T ⊆ S) (md : ℕ) {cP : List ℕ}
    (hlen : cP.length = md + 1)
    (hle : ∀ i ≤ md, cP.getD i 0 ≤
      (∏ x ∈ T, Polynomial.ofFn (Nat.digits 10 x).length (fun i => (Nat.digits 10 x)[i.val])).coeff i) :
    cP.all (fun c => Nat.ble c 9) = true := by
  rw [List.all_eq_true]
  intro c hc
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  have himd : i ≤ md := by omega
  have h1 := hle i himd
  rw [List.getD_eq_getElem cP 0 hi] at h1
  have hprod := prod_dec_poly_eq hS hPal hT
  dsimp only at hprod
  rw [hprod] at h1
  have hT0 := prod_ne_zero_of_mod_ten (fun x hx => (hS x (hT hx)).2)
  have hc9 := (dec_poly_props hT0 (prod_pal_of_subset hS hPal hT)).2.2.2 i
  rw [hc9] at h1
  have hlt10 : (∏ x ∈ T, x) / 10 ^ i % 10 < 10 := Nat.mod_lt _ (by decide)
  exact Nat.ble_eq.mpr (by omega)

private lemma mod_half_cong {x k : ℕ} (hx1 : x % 10 = 1) (hk : 1 ≤ k) :
    ((x + 1) / 2) % (5 * 10 ^ k) = ((x % 10 ^ (k + 1) + 1) / 2) % (5 * 10 ^ k) := by
  have hpow : 10 ^ (k + 1) = 2 * (5 * 10 ^ k) := by rw [pow_succ']; ring
  have hdm := Nat.mod_add_div x (10 ^ (k + 1))
  have hx1' : x % 10 ^ (k + 1) % 10 = 1 := by
    rw [Nat.mod_mod_of_dvd x (dvd_pow_self 10 (by omega)), hx1]
  have h2 : (x + 1) / 2 = (x % 10 ^ (k + 1) + 1) / 2 + (5 * 10 ^ k) * (x / 10 ^ (k + 1)) := by
    set q := x / 10 ^ (k + 1)
    set M := 5 * 10 ^ k
    set r := x % 10 ^ (k + 1)
    have hx : x = r + 2 * (M * q) := by
      rw [← mul_assoc, ← hpow]; exact hdm.symm
    rw [hx]; omega
  rw [h2, Nat.add_mul_mod_self_left]

set_option maxHeartbeats 1600000 in
private lemma step_sound
    (rev : ℕ → ℕ → ℕ)
    (rz : ∀ n, rev 0 n = 0)
    (rs : ∀ h n, rev (h + 1) n = n % 10 * 10 ^ h + rev h (n / 10))
    (ins : ℕ → List ℕ → List ℕ)
    (hi_nil : ∀ x, ins x [] = [x])
    (hi_cons : ∀ x y ys, ins x (y :: ys) = if Nat.ble x y then x :: y :: ys else y :: ins x ys)
    (insSort : List ℕ → List ℕ)
    (hs_nil : insSort [] = [])
    (hs_cons : ∀ x xs, insSort (x :: xs) = ins x (insSort xs))
    (digList : ℕ → ℕ → List ℕ)
    (hd_zero : ∀ n, digList 0 n = [])
    (hd_succ : ∀ l n, digList (l + 1) n = (n % 10) :: digList l (n / 10))
    (pow10Log : ℕ → ℕ → ℕ)
    (hp10_zero : ∀ n, pow10Log 0 n = 1)
    (hp10_succ : ∀ l n, pow10Log (l + 1) n = if Nat.blt n 10 then 1 else 10 * pow10Log l (n / 10))
    {S : Finset ℕ} {r mult k : ℕ} {odd_m : Bool}
    (hcard : S.card = r) (hk : 1 ≤ k)
    (hS : ∀ x ∈ S, Nat.Prime x ∧ x % 10 = 1)
    (hPal : ∀ d ∈ (∏ x ∈ S, x).divisors, Pal d)
    (hmPal : Pal (∏ x ∈ S, (x + 1) / 2))
    (hpar : (∏ x ∈ S, (x + 1) / 2) % 2 = if odd_m then 1 else 0)
    (hscale : 10 ^ (Nat.log 10 (∏ x ∈ S, (x + 1) / 2) + r) =
      mult * 10 ^ (Nat.log 10 (∏ x ∈ S, x) + Nat.log 10 (5 ^ r))) :
    let F5 := 5 ^ r
    let P10L := 10 ^ Nat.log 10 (5 ^ r)
    let D := 10 ^ k
    let M5 := 5 * D
    let m_idx := (k + 2) / 2
    let C_num := 99 * 100 ^ (m_idx - 1)
    let C_den := C_num - 4
    let md := k + 3
    let zK := List.replicate k 0
    let addShift := fun (base shift : List ℕ) (c : ℕ) =>
      List.zipWith (fun a b => a + c * b) base (zK ++ shift)
    let mulPoly := fun (p q : List ℕ) =>
      (List.range (md + 1)).map fun i =>
        ((List.range (i + 1)).map fun j => p.getD j 0 * q.getD (i - j) 0).foldl (· + ·) 0
    let polyOk := fun (p : List ℕ) => p.all (fun c => Nat.ble c 9)
    let canTerm := ((k == 1) && !odd_m) || (Nat.ble 2 k && (k % 2 == 0))
    let short2 : List ℕ := if odd_m then [101, 181] else [101, 131, 151, 181, 191]
    let addWake : ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → List (List ℕ × List ℕ) :=
      Nat.rec
        (fun _ _ cs cl _ => [(cs, cl)])
        (fun _ ih minC slots cs cl cP =>
          (cs, cl) ::
          if slots == 0 then [] else
          let lim := 9 - cP.getD k 0
          ((List.range (lim + 1 - minC)).flatMap fun idx =>
            let c := minC + idx
            if (k == 1) && odd_m && (c % 2 == 1) then [] else
            let nP := addShift cP cP c
            if polyOk nP then ih c (slots - 1) cs (ins (1 + c * D) cl) nP else []))
    let checkWin := fun (st : List ℕ × List ℕ) =>
      let cs2 := st.1; let cl2 := st.2
      let sn := (cs2.map (fun p => p + 1)).foldl (· * ·) 1
      let sd := (cs2.map (fun p => pow10Log k p)).foldl (· * ·) 1
      let cm1 := cs2.foldl (fun acc p => (acc * ((p + 1) / 2)) % M5) 1
      let cm := cl2.foldl (fun acc v => (acc * ((v + 1) / 2)) % M5) cm1
      let ul_mod := cl2.foldl (fun acc v => (acc * v) % (10 * D)) 1
      let u_pref := rev (k + 1) ul_mod
      let lhs_lo := F5 * sn * u_pref
      let rhs_lo_base := mult * P10L * sd
      let lhs_hi := F5 * sn * (u_pref + 1) * C_num
      let rhs_hi_base := mult * P10L * sd * C_den
      let tgt_d := if odd_m then 1 else 6
      [cm, cm + M5].any fun m_low =>
        (m_low % 10 == tgt_d) &&
        let rm := rev (k + 1) m_low
        Nat.blt lhs_lo ((rm + 1) * rhs_lo_base) &&
        Nat.blt (rm * rhs_hi_base) lhs_hi
    let stepState := fun (st : List ℕ × List ℕ) =>
      let cs0 := st.1; let cl0 := st.2
      let initP := cs0.foldl (fun acc p => mulPoly acc (digList (md + 1) p)) (digList (md + 1) 1)
      let accA := cl0.foldl (fun acc v =>
        let dv := digList (md + 1) v
        acc.flatMap fun tr =>
          let cs := tr.1; let cl := tr.2.1; let cP := tr.2.2
          let baseP := mulPoly cP dv
          let bTerm :=
            if canTerm then
              let cand := v + D
              if (rev (k + 1) cand == cand) &&
                 ((k != 2) || short2.contains cand) &&
                 !cs.contains cand then
                let nP := addShift baseP cP 1
                if polyOk nP then [(ins cand cs, cl, nP)] else []
              else []
            else []
          let bCont :=
            (List.range 10).flatMap fun d =>
              if Nat.ble (cP.getD k 0 + d) 9 then
                let nv := v + d * D
                let nP := if d == 0 then baseP else addShift baseP cP d
                if polyOk nP then [(cs, ins nv cl, nP)] else []
              else []
          bTerm ++ bCont) [(cs0, [], initP)]
      let p10k1 := D + 1
      let accB := accA.flatMap fun tr =>
        let cs := tr.1; let cl := tr.2.1; let cP := tr.2.2
        let bAdd :=
          if canTerm && Nat.blt (cs.length + cl.length) r && !cs.contains p10k1 then
            let nP := addShift cP cP 1
            if polyOk nP then [(ins p10k1 cs, cl, nP)] else []
          else []
        tr :: bAdd
      let accC := accB.flatMap fun tr =>
        let cs := tr.1; let cl := tr.2.1; let cP := tr.2.2
        addWake (9 - cP.getD k 0) 1 (r - cs.length - cl.length) cs cl cP
      accC.filter checkWin
    let mkState := fun (j : ℕ) =>
      (insSort (S.filter (fun p => Nat.log 10 p ≤ j)).toList,
       insSort ((S.filter (fun p => j < Nat.log 10 p ∧ p % 10 ^ (j + 1) ≠ 1)).toList.map
         (fun p => p % 10 ^ (j + 1))))
    mkState k ∈ stepState (mkState (k - 1)) := by
  intro F5 P10L D M5 m_idx C_num C_den md zK addShift mulPoly polyOk canTerm short2 addWake checkWin stepState mkState
  let P := fun n => Polynomial.ofFn (Nat.digits 10 n).length (fun i => (Nat.digits 10 n)[i.val])
  -- Define the 5 disjoint pieces of S at depth k
  let Sshort0 := S.filter (fun p => Nat.log 10 p ≤ k - 1)
  let Sact0 := S.filter (fun p => k - 1 < Nat.log 10 p ∧ p % 10 ^ k ≠ 1)
  let SshortK := S.filter (fun p => Nat.log 10 p ≤ k)
  let SactK := S.filter (fun p => k < Nat.log 10 p ∧ p % 10 ^ (k + 1) ≠ 1)
  let StermAct := S.filter (fun p => Nat.log 10 p = k ∧ p % 10 ^ k ≠ 1)
  let SstayAct := S.filter (fun p => k < Nat.log 10 p ∧ p % 10 ^ k ≠ 1)
  let StermSleep := S.filter (fun p => Nat.log 10 p = k ∧ p % 10 ^ k = 1)
  let Swake := S.filter (fun p => k < Nat.log 10 p ∧ p % 10 ^ k = 1 ∧ p % 10 ^ (k + 1) ≠ 1)
  have hodd_even : odd_m = true → ∀ x ∈ S, (x / 10) % 2 = 0 := by
    intro ho
    rw [ho, if_pos rfl] at hpar
    exact (mean_parity_iff hS).mp hpar
  -- Helper: any p in S with log10 p = k satisfies canTerm, rev(k+1) p = p, p = p%10^k + D, and k != 2 or p in short2
  have hterm_props : ∀ p ∈ S, Nat.log 10 p = k →
      canTerm = true ∧ rev (k + 1) p = p ∧ p = p % 10 ^ k + D ∧ (k ≠ 2 ∨ p ∈ short2) := by
    intro p hpS hlog
    have hpp := mem_pal_of_mem hS hPal hpS
    have hp1 := (hS p hpS).2
    have hpr := (hS p hpS).1
    have hct : canTerm = true := by
      unfold canTerm
      by_cases hk1 : k = 1
      · have hne_odd : odd_m = false := by
          by_contra hnt
          have ho : odd_m = true := by cases odd_m <;> simp_all
          have hev := hodd_even ho p hpS
          have hmem := small_primes_le_two hpr hp1 hpp (by omega)
          have hlt20 : p < 20 := by
            have w := pal_at_log hpr.ne_zero hpp; rw [hp1, hlog, hk1] at w; norm_num at w; omega
          have hp11 : p = 11 := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          rw [hp11] at hev; norm_num at hev
        simp [hk1, hne_odd]
      · have hev := even_log_of_ge hpr hpp (by omega)
        rw [hlog, Nat.even_iff] at hev
        simp [Nat.ble_eq.mpr (show 2 ≤ k by omega), hev]
    have hrev_eq : rev (k + 1) p = p := by
      have hw := high_window rev rz rs hpr.ne_zero hpp hlog k
      have hpos : 0 < 10 ^ k := by positivity
      have hle : rev (k + 1) p ≤ p := Nat.le_of_mul_le_mul_right hw.1 hpos
      have hlt : p < rev (k + 1) p + 1 := Nat.lt_of_mul_lt_mul_right hw.2
      omega
    have hpeq : p = p % 10 ^ k + D := by
      have hw := pal_at_log hpr.ne_zero hpp
      rw [hp1, hlog] at hw
      have hdm := Nat.mod_add_div p (10 ^ k)
      have hq : p / 10 ^ k = 1 := by
        have h1 : 1 ≤ p / 10 ^ k := (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
        have h2 : p / 10 ^ k < 2 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by omega)
        omega
      rw [hq, mul_one] at hdm
      exact hdm.symm
    have hsh2 : k ≠ 2 ∨ p ∈ short2 := by
      by_cases hk2 : k = 2
      · right
        have hmem := small_primes_le_two hpr hp1 hpp (by omega)
        have hge100 : 100 ≤ p := by
          have := Nat.pow_log_le_self 10 hpr.ne_zero; rw [hlog, hk2] at this; norm_num at this; exact this
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
        · omega
        all_goals
          unfold short2
          cases hodd : odd_m
          · simp
          · have hev := hodd_even hodd _ hpS
            first | (exfalso; norm_num at hev; done) | simp
      · exact Or.inl hk2
    exact ⟨hct, hrev_eq, hpeq, hsh2⟩
  -- Helper: mulPoly preserves getD 0 = 1 and length = md + 1
  have hmul_zero (p q : List ℕ) (hp0 : p.getD 0 0 = 1) (hq0 : q.getD 0 0 = 1) :
      (mulPoly p q).getD 0 0 = 1 := by
    rw [mulPoly_getD md p q 0 (Nat.zero_le _)]
    simp only [Nat.zero_add, Finset.sum_range_one, Nat.sub_zero, hp0, hq0, mul_one]
  have hmul_k_ge (p q : List ℕ) (hp0 : p.getD 0 0 = 1) (hq0 : q.getD 0 0 = 1) :
      p.getD k 0 + q.getD k 0 ≤ (mulPoly p q).getD k 0 := by
    rw [mulPoly_getD md p q k (by omega)]
    have hsub : ({0, k} : Finset ℕ) ⊆ Finset.range (k + 1) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      exact Finset.mem_range.mpr (by omega)
    have hsum := Finset.sum_le_sum_of_subset (f := fun j => p.getD j 0 * q.getD (k - j) 0) hsub
    rw [Finset.sum_pair (by omega : 0 ≠ k)] at hsum
    simp only [Nat.sub_zero, Nat.sub_self, hp0, hq0, one_mul, mul_one] at hsum
    omega
  -- Stage 0: initial polynomial for cs0 = insSort Sshort0.toList
  have hcs0_perm : (insSort Sshort0.toList).Perm Sshort0.toList :=
    insSort_perm ins hi_nil hi_cons insSort hs_nil hs_cons _
  have hinitP_props : ∀ L : List ℕ, L.Nodup → L.toFinset ⊆ S → (∀ x ∈ L, Nat.log 10 x ≤ k) →
      let Q := L.foldl (fun acc p => mulPoly acc (digList (md + 1) p)) (digList (md + 1) 1)
      Q.length = md + 1 ∧ Q.getD 0 0 = 1 ∧
      ∀ i ≤ md, Q.getD i 0 ≤ (∏ x ∈ L.toFinset, P x).coeff i := by
    intro L
    induction L using List.reverseRecOn with
    | nil =>
      intro _ _ _
      simp only [List.foldl_nil]
      refine ⟨digList_len digList hd_zero hd_succ _ _, ?_, ?_⟩
      · rw [digList_getD digList hd_zero hd_succ (md + 1) 1 0 (by omega)]; simp
      · intro i hi
        rw [digList_getD digList hd_zero hd_succ (md + 1) 1 i (by omega)]
        simp only [List.toFinset_nil, Finset.prod_empty, Polynomial.coeff_one]
        cases i with
        | zero => simp
        | succ i =>
          have hlt : 1 < 10 ^ (i + 1) := by
            have : 10 ≤ 10 ^ (i + 1) := Nat.le_self_pow (Nat.succ_ne_zero i) 10
            omega
          rw [Nat.div_eq_of_lt hlt]; simp
    | append_singleton l a ih =>
      intro hnd hsub hlog
      have hnd' : l.Nodup := (List.nodup_append.mp hnd).1
      have ha_not : a ∉ l := fun h => (List.nodup_append.mp hnd).2.2 a h a (by simp) rfl
      have hsub' : l.toFinset ⊆ S := fun x hx => hsub (by simp [List.mem_toFinset.mp hx])
      have haS : a ∈ S := hsub (by simp)
      have hlog' : ∀ x ∈ l, Nat.log 10 x ≤ k := fun x hx => hlog x (by simp [hx])
      have hloga : Nat.log 10 a ≤ k := hlog a (by simp)
      obtain ⟨hlen, h0, hle⟩ := ih hnd' hsub' hlog'
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
      have ha_mod : a % 10 ^ (k + 1) = a :=
        Nat.mod_eq_of_lt ((Nat.lt_pow_succ_log_self (by decide) a).trans_le
          (Nat.pow_le_pow_right (by decide) (by omega)))
      have ha_dig0 : (digList (md + 1) a).getD 0 0 = 1 := by
        rw [digList_getD digList hd_zero hd_succ (md + 1) a 0 (by omega)]
        simp [(hS a haS).2]
      have ha_dig_le : ∀ i ≤ md, (digList (md + 1) a).getD i 0 ≤ (P a).coeff i := by
        intro i hi
        have h := digList_mod_le_poly digList hd_zero hd_succ (k := k) (md := md)
          (hS a haS).1.ne_zero (mem_pal_of_mem hS hPal haS) i hi
        rwa [ha_mod] at h
      refine ⟨mulPoly_len md _ _, hmul_zero _ _ h0 ha_dig0, ?_⟩
      intro i hi
      have hfin : (l ++ [a]).toFinset = insert a l.toFinset := by ext x; simp
      rw [hfin, Finset.prod_insert (by simp [ha_not]), mul_comm (P a)]
      exact mulPoly_le_coeff md hle ha_dig_le i hi
  have hinitP := hinitP_props (insSort Sshort0.toList)
    (hcs0_perm.nodup_iff.mpr (Finset.nodup_toList _))
    (fun x hx => Finset.filter_subset _ _ (Finset.mem_toList.mp (hcs0_perm.mem_iff.mp (List.mem_toFinset.mp hx))))
    (fun x hx => by
      have hm := Finset.mem_toList.mp (hcs0_perm.mem_iff.mp hx)
      have := (Finset.mem_filter.mp hm).2; omega)
  have hcs0_fin : (insSort Sshort0.toList).toFinset = Sshort0 := by
    ext x; simp [hcs0_perm.mem_iff]
  rw [hcs0_fin] at hinitP
  -- Stage A: lift Sact0 via L_act with L_act.Perm Sact0.toList and L_act.map (% 10^k) = cl0
  have hcl0_eq : (mkState (k - 1)).2 = insSort (Sact0.toList.map (fun p => p % 10 ^ k)) := by
    have hk' : k - 1 + 1 = k := by omega
    simp only [mkState, Sact0, hk']
  have hcs0_eq : (mkState (k - 1)).1 = insSort Sshort0.toList := rfl
  obtain ⟨L_act, hLact_perm, hLact_map⟩ := exists_perm_map_eq
    (insSort_perm ins hi_nil hi_cons insSort hs_nil hs_cons (Sact0.toList.map (fun p => p % 10 ^ k)))
  have hstageA_gen : ∀ L : List ℕ, L.Nodup → L.toFinset ⊆ Sact0 →
      let Ls := L.filter (fun p => decide (Nat.log 10 p = k))
      let La := L.filter (fun p => decide (k < Nat.log 10 p))
      let accL := (L.map (fun p => p % 10 ^ k)).foldl (fun acc v =>
        let dv := digList (md + 1) v
        acc.flatMap fun tr =>
          let cs := tr.1; let cl := tr.2.1; let cP := tr.2.2
          let baseP := mulPoly cP dv
          let bTerm :=
            if canTerm then
              let cand := v + D
              if (rev (k + 1) cand == cand) &&
                 ((k != 2) || short2.contains cand) &&
                 !cs.contains cand then
                let nP := addShift baseP cP 1
                if polyOk nP then [(ins cand cs, cl, nP)] else []
              else []
            else []
          let bCont :=
            (List.range 10).flatMap fun d =>
              if Nat.ble (cP.getD k 0 + d) 9 then
                let nv := v + d * D
                let nP := if d == 0 then baseP else addShift baseP cP d
                if polyOk nP then [(cs, ins nv cl, nP)] else []
              else []
          bTerm ++ bCont)
        [(insSort Sshort0.toList, [],
          (insSort Sshort0.toList).foldl (fun acc p => mulPoly acc (digList (md + 1) p)) (digList (md + 1) 1))]
      ∃ cP, (insSort (Sshort0.toList ++ Ls), insSort (La.map (fun p => p % 10 ^ (k + 1))), cP) ∈ accL ∧
        cP.length = md + 1 ∧ cP.getD 0 0 = 1 ∧
        ∀ i ≤ md, cP.getD i 0 ≤ (∏ x ∈ Sshort0 ∪ L.toFinset, P x).coeff i := by
    intro L
    induction L using List.reverseRecOn with
    | nil =>
      intro _ _
      refine ⟨_, ?_, hinitP.1, hinitP.2.1, ?_⟩
      · simp [hs_nil]
      · simpa using hinitP.2.2
    | append_singleton l p ih =>
      intro hnd hsub
      have hnd' : l.Nodup := (List.nodup_append.mp hnd).1
      have hp_not : p ∉ l := fun h => (List.nodup_append.mp hnd).2.2 p h p (by simp) rfl
      have hsub' : l.toFinset ⊆ Sact0 := fun x hx => hsub (by simp [List.mem_toFinset.mp hx])
      have hp_act0 : p ∈ Sact0 := hsub (by simp)
      have hpS : p ∈ S := (Finset.mem_filter.mp hp_act0).1
      have hplog_ge : k ≤ Nat.log 10 p := by have := (Finset.mem_filter.mp hp_act0).2.1; omega
      have hp_not_short0 : p ∉ Sshort0 := by
        intro hm; have := (Finset.mem_filter.mp hm).2; omega
      have hp_not_union : p ∉ Sshort0 ∪ l.toFinset := by
        simp [hp_not_short0, hp_not]
      have hUsub : Sshort0 ∪ (l ++ [p]).toFinset ⊆ S := by
        intro x hx
        rcases Finset.mem_union.mp hx with h1 | h2
        · exact (Finset.mem_filter.mp h1).1
        · exact (Finset.mem_filter.mp (hsub h2)).1
      have hUeq : Sshort0 ∪ (l ++ [p]).toFinset = insert p (Sshort0 ∪ l.toFinset) := by
        ext x; simp [or_comm]
      obtain ⟨cP, hmem_l, hlen_l, h0_l, hle_l⟩ := ih hnd' hsub'
      simp only [List.map_append, List.map_cons, List.map_nil, List.foldl_append,
        List.foldl_cons, List.foldl_nil]
      set ls := l.filter (fun q => decide (Nat.log 10 q = k))
      set la := l.filter (fun q => decide (k < Nat.log 10 q))
      by_cases hpk : Nat.log 10 p = k
      · obtain ⟨hct, hrev_p, hpeq, hsh2⟩ := hterm_props p hpS hpk
        have hnot_cs : p ∉ insSort (Sshort0.toList ++ ls) := by
          rw [(insSort_perm ins hi_nil hi_cons insSort hs_nil hs_cons _).mem_iff]
          intro hmem
          rcases List.mem_append.mp hmem with h1 | h2
          · exact hp_not_short0 (Finset.mem_toList.mp h1)
          · exact hp_not (List.mem_of_mem_filter h2)
        have hdig_p : ∀ i ≤ md, (digList (md + 1) p).getD i 0 ≤ (P p).coeff i := by
          have hp_mod : p % 10 ^ (k + 1) = p :=
            Nat.mod_eq_of_lt ((Nat.lt_pow_succ_log_self (by decide) p).trans_le
              (Nat.pow_le_pow_right (by decide) (by omega)))
          intro i hi
          have h := digList_mod_le_poly digList hd_zero hd_succ (k := k) (md := md)
            (hS p hpS).1.ne_zero (mem_pal_of_mem hS hPal hpS) i hi
          rwa [hp_mod] at h
        have hdig0 : (digList (md + 1) p).getD 0 0 = 1 := by
          rw [digList_getD digList hd_zero hd_succ (md + 1) p 0 (by omega)]; simp [(hS p hpS).2]
        let nP := mulPoly cP (digList (md + 1) p)
        have hnP_le : ∀ i ≤ md, nP.getD i 0 ≤ (∏ x ∈ Sshort0 ∪ (l ++ [p]).toFinset, P x).coeff i := by
          intro i hi
          rw [hUeq, Finset.prod_insert hp_not_union, mul_comm (P p)]
          exact mulPoly_le_coeff md hle_l hdig_p i hi
        have hnP_ok : polyOk nP = true :=
          poly_ok_of_le_prod hS hPal hUsub md (mulPoly_len md _ _) hnP_le
        have hperm_cs : ins p (insSort (Sshort0.toList ++ ls)) =
            insSort (Sshort0.toList ++ (l ++ [p]).filter (fun q => decide (Nat.log 10 q = k))) := by
          rw [← hs_cons]
          apply insSort_eq_of_perm ins hi_nil hi_cons insSort hs_nil hs_cons
          simp only [List.filter_append, List.filter_cons, hpk, decide_true, ↓reduceIte,
            List.filter_nil]
          rw [← List.append_assoc]
          exact List.perm_append_singleton p (Sshort0.toList ++ ls) |>.symm
        have hfil_la : (l ++ [p]).filter (fun q => decide (k < Nat.log 10 q)) = la := by
          simp [la, hpk]
        refine ⟨nP, ?_, mulPoly_len md _ _, hmul_zero _ _ h0_l hdig0, hnP_le⟩
        rw [List.mem_flatMap]
        refine ⟨_, hmem_l, ?_⟩
        rw [List.mem_append]; left
        have hc_eq : p % 10 ^ k + D = p := hpeq.symm
        have hshift_eq : addShift (mulPoly cP (digList (md + 1) (p % 10 ^ k))) cP 1 = nP := by
          have h1 := addShift_eq_mulPoly digList hd_zero hd_succ (md := md) (k := k)
            (v := p % 10 ^ k) (c := 1) (by omega) (Nat.mod_lt p (by positivity)) (by decide) hlen_l
          dsimp only at h1
          rw [one_mul] at h1
          exact h1.trans (by rw [hc_eq])
        have hcond : ((rev (k + 1) p == p) && ((k != 2) || short2.contains p) &&
            !(insSort (Sshort0.toList ++ ls)).contains p) = true := by
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne,
            List.contains_iff_mem, Bool.not_eq_true']
          exact ⟨⟨hrev_p, hsh2⟩, by simp [hnot_cs]⟩
        dsimp only
        rw [hshift_eq]
        simp only [hct, ↓reduceIte, hc_eq, hcond, hnP_ok, List.mem_singleton, Prod.mk.injEq]
        exact ⟨hperm_cs.symm, by rw [hfil_la], trivial⟩
      · have hpgt : k < Nat.log 10 p := by omega
        let d := p / 10 ^ k % 10
        have hd_lt : d < 10 := Nat.mod_lt _ (by decide)
        have hnv : p % 10 ^ k + d * D = p % 10 ^ (k + 1) := by
          have h1 := Nat.mod_add_div (p % 10 ^ (k + 1)) (10 ^ k)
          rw [pow_succ, Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, mul_comm (10 ^ k)] at h1
          exact h1
        have hdig_nv : ∀ i ≤ md, (digList (md + 1) (p % 10 ^ (k + 1))).getD i 0 ≤ (P p).coeff i :=
          digList_mod_le_poly digList hd_zero hd_succ (hS p hpS).1.ne_zero (mem_pal_of_mem hS hPal hpS)
        have hdig0 : (digList (md + 1) (p % 10 ^ (k + 1))).getD 0 0 = 1 := by
          rw [digList_getD digList hd_zero hd_succ (md + 1) _ 0 (by omega)]
          simp [Nat.mod_mod_of_dvd p (dvd_pow_self 10 (Nat.succ_ne_zero k)), (hS p hpS).2]
        let nP := mulPoly cP (digList (md + 1) (p % 10 ^ (k + 1)))
        have hnP_le : ∀ i ≤ md, nP.getD i 0 ≤ (∏ x ∈ Sshort0 ∪ (l ++ [p]).toFinset, P x).coeff i := by
          intro i hi
          rw [hUeq, Finset.prod_insert hp_not_union, mul_comm (P p)]
          exact mulPoly_le_coeff md hle_l hdig_nv i hi
        have hnP_ok : polyOk nP = true :=
          poly_ok_of_le_prod hS hPal hUsub md (mulPoly_len md _ _) hnP_le
        have hdk_le9 : cP.getD k 0 + d ≤ 9 := by
          have hge := hmul_k_ge cP (digList (md + 1) (p % 10 ^ (k + 1))) h0_l hdig0
          have hdk : (digList (md + 1) (p % 10 ^ (k + 1))).getD k 0 = d := by
            rw [digList_getD digList hd_zero hd_succ (md + 1) _ k (by omega),
                pow_succ, Nat.mod_mul_right_div_self, Nat.mod_mod]
          rw [hdk] at hge
          have h9 := List.all_eq_true.mp hnP_ok (nP.getD k 0) (by
            have hkl : k < nP.length := by rw [mulPoly_len]; omega
            rw [List.getD_eq_getElem nP 0 hkl]
            exact List.getElem_mem hkl)
          have h9' : nP.getD k 0 ≤ 9 := Nat.ble_eq.mp h9
          dsimp only [nP] at h9'
          omega
        have hfil_ls : (l ++ [p]).filter (fun q => decide (Nat.log 10 q = k)) = ls := by
          simp [ls, hpk]
        have hperm_cl : ins (p % 10 ^ (k + 1)) (insSort (la.map (fun q => q % 10 ^ (k + 1)))) =
            insSort (((l ++ [p]).filter (fun q => decide (k < Nat.log 10 q))).map (fun q => q % 10 ^ (k + 1))) := by
          rw [← hs_cons]
          apply insSort_eq_of_perm ins hi_nil hi_cons insSort hs_nil hs_cons
          simp only [List.filter_append, List.filter_cons, hpgt, decide_true, ↓reduceIte,
            List.filter_nil, List.map_append, List.map_cons, List.map_nil]
          exact List.perm_append_singleton _ _ |>.symm
        have hshift_eq : (if d == 0 then mulPoly cP (digList (md + 1) (p % 10 ^ k))
            else addShift (mulPoly cP (digList (md + 1) (p % 10 ^ k))) cP d) = nP := by
          split_ifs with hd0
          · have hd0' : d = 0 := beq_iff_eq.mp hd0
            have hnv0 : p % 10 ^ k = p % 10 ^ (k + 1) := by rw [← hnv, hd0', zero_mul, add_zero]
            rw [hnv0]
          · have h1 := addShift_eq_mulPoly digList hd_zero hd_succ (md := md) (k := k)
              (v := p % 10 ^ k) (c := d) (by omega) (Nat.mod_lt p (by positivity)) hd_lt hlen_l
            dsimp only at h1
            exact h1.trans (by rw [hnv])
        refine ⟨nP, ?_, mulPoly_len md _ _, hmul_zero _ _ h0_l hdig0, hnP_le⟩
        rw [List.mem_flatMap]
        refine ⟨_, hmem_l, ?_⟩
        rw [List.mem_append]; right
        rw [List.mem_flatMap]
        refine ⟨d, List.mem_range.mpr hd_lt, ?_⟩
        dsimp only
        rw [hshift_eq]
        simp only [Nat.ble_eq.mpr hdk_le9, ↓reduceIte, hnv, hnP_ok, List.mem_singleton, Prod.mk.injEq]
        exact ⟨by rw [hfil_ls], hperm_cl.symm, trivial⟩
  -- Specialize Stage A to L_act
  have hLact_fin : L_act.toFinset = Sact0 := by
    ext x; simp [hLact_perm.mem_iff]
  have hA := hstageA_gen L_act (hLact_perm.nodup_iff.mpr (Finset.nodup_toList _)) (by rw [hLact_fin])
  rw [hLact_map, hLact_fin] at hA
  obtain ⟨cP_A, hmemA, hlenA, h0A, hleA⟩ := hA
  -- Stage B: handle StermSleep subset {D + 1}
  have hStermSleep_sub : StermSleep ⊆ {D + 1} := by
    intro p hp
    have hpS := (Finset.mem_filter.mp hp).1
    have hlog := (Finset.mem_filter.mp hp).2.1
    have hmod := (Finset.mem_filter.mp hp).2.2
    have hpeq := (hterm_props p hpS hlog).2.2.1
    rw [hmod] at hpeq
    simp [Finset.mem_singleton, hpeq, add_comm]
  have hshort_eq_B : Sshort0 ∪ (L_act.filter (fun p => decide (Nat.log 10 p = k))).toFinset ∪ StermSleep = SshortK := by
    ext x
    simp only [Finset.mem_union, List.mem_toFinset, List.mem_filter, decide_eq_true_eq,
      hLact_perm.mem_iff, Finset.mem_toList, Sshort0, Sact0, StermSleep, SshortK, Finset.mem_filter]
    constructor
    · rintro ((⟨h1, h2⟩ | ⟨⟨h1, _, _⟩, h2⟩) | ⟨h1, h2, _⟩) <;> exact ⟨h1, by omega⟩
    · rintro ⟨h1, h2⟩
      by_cases hlt : Nat.log 10 x ≤ k - 1
      · exact Or.inl (Or.inl ⟨h1, hlt⟩)
      · by_cases hm1 : x % 10 ^ k = 1
        · exact Or.inr ⟨h1, by omega, hm1⟩
        · exact Or.inl (Or.inr ⟨⟨h1, by omega, hm1⟩, by omega⟩)
  have hstay_eq : (L_act.filter (fun p => decide (k < Nat.log 10 p))).toFinset = SstayAct := by
    ext x
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq,
      hLact_perm.mem_iff, Finset.mem_toList, Sact0, SstayAct, Finset.mem_filter]
    constructor
    · rintro ⟨⟨h1, _, h3⟩, h2⟩; exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, by omega, h3⟩, h2⟩
  have hstay_perm : (L_act.filter (fun p => decide (k < Nat.log 10 p))).Perm SstayAct.toList := by
    apply (List.perm_ext_iff_of_nodup ((hLact_perm.nodup_iff.mpr (Finset.nodup_toList _)).filter _)
      (Finset.nodup_toList _)).mpr
    intro x
    have := Finset.ext_iff.mp hstay_eq x
    simpa only [List.mem_toFinset, Finset.mem_toList] using this
  have hstageB : ∃ cP_B,
      (insSort SshortK.toList, insSort (SstayAct.toList.map (fun p => p % 10 ^ (k + 1))), cP_B) ∈
        (let cs0 := (mkState (k - 1)).1; let cl0 := (mkState (k - 1)).2
         let initP := cs0.foldl (fun acc p => mulPoly acc (digList (md + 1) p)) (digList (md + 1) 1)
         let accA := cl0.foldl (fun acc v =>
           let dv := digList (md + 1) v
           acc.flatMap fun tr =>
             let cs := tr.1; let cl := tr.2.1; let cP := tr.2.2
             let baseP := mulPoly cP dv
             let bTerm :=
               if canTerm then
                 let cand := v + D
                 if (rev (k + 1) cand == cand) &&
                    ((k != 2) || short2.contains cand) &&
                    !cs.contains cand then
                   let nP := addShift baseP cP 1
                   if polyOk nP then [(ins cand cs, cl, nP)] else []
                 else []
               else []
             let bCont :=
               (List.range 10).flatMap fun d =>
                 if Nat.ble (cP.getD k 0 + d) 9 then
                   let nv := v + d * D
                   let nP := if d == 0 then baseP else addShift baseP cP d
                   if polyOk nP then [(cs, ins nv cl, nP)] else []
                 else []
             bTerm ++ bCont) [(cs0, [], initP)]
         let p10k1 := D + 1
         accA.flatMap fun tr =>
           let cs := tr.1; let cl := tr.2.1; let cP := tr.2.2
           let bAdd :=
             if canTerm && Nat.blt (cs.length + cl.length) r && !cs.contains p10k1 then
               let nP := addShift cP cP 1
               if polyOk nP then [(ins p10k1 cs, cl, nP)] else []
             else []
           tr :: bAdd) ∧
      cP_B.length = md + 1 ∧ cP_B.getD 0 0 = 1 ∧
      ∀ i ≤ md, cP_B.getD i 0 ≤ (∏ x ∈ SshortK ∪ SstayAct, P x).coeff i := by
    have hcl_eq : insSort ((L_act.filter (fun p => decide (k < Nat.log 10 p))).map (fun p => p % 10 ^ (k + 1))) =
        insSort (SstayAct.toList.map (fun p => p % 10 ^ (k + 1))) :=
      insSort_eq_of_perm ins hi_nil hi_cons insSort hs_nil hs_cons (hstay_perm.map _)
    have hcsA_nd : (Sshort0.toList ++ L_act.filter (fun p => decide (Nat.log 10 p = k))).Nodup := by
      rw [List.nodup_append]
      refine ⟨Finset.nodup_toList _, (hLact_perm.nodup_iff.mpr (Finset.nodup_toList _)).filter _, ?_⟩
      intro x hx y hy hxy
      subst hxy
      have h1 := (Finset.mem_filter.mp (Finset.mem_toList.mp hx)).2
      have h2 := (List.mem_filter.mp hy).2
      have h2' : Nat.log 10 x = k := of_decide_eq_true h2
      omega
    rcases Finset.subset_singleton_iff.mp hStermSleep_sub with hts_empty | hts_sing
    · -- StermSleep = ∅
      have hcs_eq : insSort (Sshort0.toList ++ L_act.filter (fun p => decide (Nat.log 10 p = k))) =
          insSort SshortK.toList := by
        apply insSort_eq_of_perm ins hi_nil hi_cons insSort hs_nil hs_cons
        apply (List.perm_ext_iff_of_nodup hcsA_nd (Finset.nodup_toList _)).mpr
        intro x
        have := Finset.ext_iff.mp hshort_eq_B x
        rw [hts_empty, Finset.union_empty] at this
        simpa only [List.mem_append, Finset.mem_toList, Finset.mem_union, List.mem_toFinset] using this
      have hU_eq : Sshort0 ∪ Sact0 = SshortK ∪ SstayAct := by
        ext x
        simp only [Finset.mem_union, Sshort0, Sact0, SshortK, SstayAct, Finset.mem_filter]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
          · exact Or.inl ⟨h1, by omega⟩
          · by_cases hk' : Nat.log 10 x ≤ k
            · exact Or.inl ⟨h1, hk'⟩
            · exact Or.inr ⟨h1, by omega, h3⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
          · by_cases hlt : Nat.log 10 x ≤ k - 1
            · exact Or.inl ⟨h1, hlt⟩
            · right; refine ⟨h1, by omega, ?_⟩
              intro hm1
              have : x ∈ StermSleep := Finset.mem_filter.mpr ⟨h1, by omega, hm1⟩
              rw [hts_empty] at this; simp at this
          · exact Or.inr ⟨h1, by omega, h3⟩
      rw [hcs_eq, hcl_eq] at hmemA
      rw [hU_eq] at hleA
      refine ⟨cP_A, ?_, hlenA, h0A, hleA⟩
      rw [List.mem_flatMap]
      exact ⟨_, by rw [hcs0_eq, hcl0_eq]; exact hmemA, List.mem_cons_self⟩
    · -- StermSleep = {D + 1}
      have hp_mem : D + 1 ∈ StermSleep := by rw [hts_sing]; simp
      have hpS : D + 1 ∈ S := (Finset.mem_filter.mp hp_mem).1
      have hplog : Nat.log 10 (D + 1) = k := (Finset.mem_filter.mp hp_mem).2.1
      have hpmod : (D + 1) % 10 ^ k = 1 := (Finset.mem_filter.mp hp_mem).2.2
      have hct : canTerm = true := (hterm_props (D + 1) hpS hplog).1
      have hp_not_A : D + 1 ∉ Sshort0 ∪ Sact0 := by
        intro hm
        rcases Finset.mem_union.mp hm with h1 | h2
        · have := (Finset.mem_filter.mp h1).2; omega
        · have := (Finset.mem_filter.mp h2).2.2; exact this hpmod
      have hp_not_cs : D + 1 ∉ insSort (Sshort0.toList ++ L_act.filter (fun p => decide (Nat.log 10 p = k))) := by
        rw [(insSort_perm ins hi_nil hi_cons insSort hs_nil hs_cons _).mem_iff]
        intro hm
        rcases List.mem_append.mp hm with h1 | h2
        · exact hp_not_A (Finset.mem_union_left _ (Finset.mem_toList.mp h1))
        · exact hp_not_A (Finset.mem_union_right _ (Finset.mem_toList.mp (hLact_perm.mem_iff.mp (List.mem_of_mem_filter h2))))
      have hlen_lt : (insSort (Sshort0.toList ++ L_act.filter (fun p => decide (Nat.log 10 p = k)))).length +
          (insSort (SstayAct.toList.map (fun p => p % 10 ^ (k + 1)))).length < r := by
        rw [(insSort_perm ins hi_nil hi_cons insSort hs_nil hs_cons _).length_eq,
            (insSort_perm ins hi_nil hi_cons insSort hs_nil hs_cons _).length_eq,
            List.length_append, List.length_map, Finset.length_toList, Finset.length_toList]
        have hdisj_sa : Disjoint Sshort0 Sact0 := by
          rw [Finset.disjoint_left]; intro x h1 h2
          have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2.1; omega
        have hsum_act : (L_act.filter (fun p => decide (Nat.log 10 p = k))).length + SstayAct.card = Sact0.card := by
          rw [← Finset.length_toList SstayAct, ← hstay_perm.length_eq]
          have hfil : ∀ l : List ℕ, (∀ x ∈ l, k ≤ Nat.log 10 x) →
              (l.filter (fun p => decide (Nat.log 10 p = k))).length +
              (l.filter (fun p => decide (k < Nat.log 10 p))).length = l.length := by
            intro l
            induction l with
            | nil => intro _; simp
            | cons x xs ih =>
              intro hx
              have hx1 := hx x (by simp)
              have ih1 := ih (fun y hy => hx y (by simp [hy]))
              by_cases he : Nat.log 10 x = k
              · simp [he]; omega
              · simp [he, show k < Nat.log 10 x by omega]; omega
          rw [hfil L_act (fun x hx => by
            have := (Finset.mem_filter.mp (Finset.mem_toList.mp (hLact_perm.mem_iff.mp hx))).2.1; omega),
            hLact_perm.length_eq, Finset.length_toList]
        have hss : insert (D + 1) (Sshort0 ∪ Sact0) ⊆ S := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | h2
          · exact hpS
          · rcases Finset.mem_union.mp h2 with h3 | h4
            · exact (Finset.mem_filter.mp h3).1
            · exact (Finset.mem_filter.mp h4).1
        have hle_r := Finset.card_le_card hss
        rw [Finset.card_insert_of_notMem hp_not_A, Finset.card_union_of_disjoint hdisj_sa, hcard] at hle_r
        omega
      have hU_eq : insert (D + 1) (Sshort0 ∪ Sact0) = SshortK ∪ SstayAct := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_union, Sshort0, Sact0, SshortK, SstayAct, Finset.mem_filter]
        constructor
        · rintro (rfl | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
          · exact Or.inl ⟨hpS, by omega⟩
          · exact Or.inl ⟨h1, by omega⟩
          · by_cases hk' : Nat.log 10 x ≤ k
            · exact Or.inl ⟨h1, hk'⟩
            · exact Or.inr ⟨h1, by omega, h3⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
          · by_cases hlt : Nat.log 10 x ≤ k - 1
            · exact Or.inr (Or.inl ⟨h1, hlt⟩)
            · by_cases hm1 : x % 10 ^ k = 1
              · left
                have : x ∈ StermSleep := Finset.mem_filter.mpr ⟨h1, by omega, hm1⟩
                rw [hts_sing, Finset.mem_singleton] at this; exact this
              · exact Or.inr (Or.inr ⟨h1, by omega, hm1⟩)
          · exact Or.inr (Or.inr ⟨h1, by omega, h3⟩)
      have hdig_p : ∀ i ≤ md, (digList (md + 1) (D + 1)).getD i 0 ≤ (P (D + 1)).coeff i := by
        have hp_mod : (D + 1) % 10 ^ (k + 1) = D + 1 :=
          Nat.mod_eq_of_lt ((Nat.lt_pow_succ_log_self (by decide) (D + 1)).trans_le
            (Nat.pow_le_pow_right (by decide) (by omega)))
        intro i hi
        have h := digList_mod_le_poly digList hd_zero hd_succ (k := k) (md := md)
          (hS _ hpS).1.ne_zero (mem_pal_of_mem hS hPal hpS) i hi
        rwa [hp_mod] at h
      have hdig0 : (digList (md + 1) (D + 1)).getD 0 0 = 1 := by
        rw [digList_getD digList hd_zero hd_succ (md + 1) _ 0 (by omega)]; simp [(hS _ hpS).2]
      let nP := mulPoly cP_A (digList (md + 1) (D + 1))
      have hUsub : SshortK ∪ SstayAct ⊆ S := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hnP_le : ∀ i ≤ md, nP.getD i 0 ≤ (∏ x ∈ SshortK ∪ SstayAct, P x).coeff i := by
        intro i hi
        rw [← hU_eq, Finset.prod_insert hp_not_A, mul_comm (P (D + 1))]
        exact mulPoly_le_coeff md hleA hdig_p i hi
      have hnP_ok : polyOk nP = true :=
        poly_ok_of_le_prod hS hPal hUsub md (mulPoly_len md _ _) hnP_le
      have hcs_eq : ins (D + 1) (insSort (Sshort0.toList ++ L_act.filter (fun p => decide (Nat.log 10 p = k)))) =
          insSort SshortK.toList := by
        rw [← hs_cons]
        apply insSort_eq_of_perm ins hi_nil hi_cons insSort hs_nil hs_cons
        apply (List.perm_ext_iff_of_nodup (List.nodup_cons.mpr ⟨by
          intro hm; exact hp_not_cs ((insSort_perm ins hi_nil hi_cons insSort hs_nil hs_cons _).mem_iff.mpr hm), hcsA_nd⟩)
          (Finset.nodup_toList _)).mpr
        intro x
        have := Finset.ext_iff.mp hshort_eq_B x
        rw [hts_sing] at this
        simp only [List.mem_cons, List.mem_append, Finset.mem_toList, Finset.mem_union,
          List.mem_toFinset, Finset.mem_singleton] at this ⊢
        tauto
      rw [hcl_eq] at hmemA
      refine ⟨nP, ?_, mulPoly_len md _ _, hmul_zero _ _ h0A hdig0, hnP_le⟩
      rw [List.mem_flatMap]
      refine ⟨_, by rw [hcs0_eq, hcl0_eq]; exact hmemA, ?_⟩
      apply List.mem_cons_of_mem
      have hshift_eq : addShift cP_A cP_A 1 = nP := by
        have h1 := addShift_eq_mulPoly digList hd_zero hd_succ (md := md) (k := k)
          (v := 1) (c := 1) (by omega)
          (by have : 10 ≤ 10 ^ k := Nat.le_self_pow (by omega) 10; omega) (by decide) hlenA
        dsimp only at h1
        rw [mulPoly_digList_one digList hd_zero hd_succ hlenA, one_mul] at h1
        rwa [show 1 + 10 ^ k = D + 1 by unfold D; ring] at h1
      dsimp only
      rw [hshift_eq]
      have hblt : Nat.blt ((insSort (Sshort0.toList ++ L_act.filter (fun p => decide (Nat.log 10 p = k)))).length +
          (insSort (SstayAct.toList.map (fun p => p % 10 ^ (k + 1)))).length) r = true :=
        Nat.blt_eq.mpr hlen_lt
      simp [hct, hblt, hp_not_cs, hnP_ok, hcs_eq.symm]
  obtain ⟨cP_B, hmemB, hlenB, h0B, hleB⟩ := hstageB
  -- Stage C: addWake induction on fuel
  have haddWake_sound : ∀ fuel (T Base : Finset ℕ) (minC slots : ℕ) (cs cl cP : List ℕ),
      T ⊆ Swake → Base ⊆ S → Disjoint Base T →
      1 ≤ minC → (∀ p ∈ T, minC ≤ p / D % 10) →
      T.card ≤ slots → insSort cl = cl →
      cP.length = md + 1 → cP.getD 0 0 = 1 →
      (∀ i ≤ md, cP.getD i 0 ≤ (∏ x ∈ Base, P x).coeff i) →
      9 - cP.getD k 0 ≤ fuel →
      (cs, insSort (cl ++ T.toList.map (fun p => p % 10 ^ (k + 1)))) ∈
        addWake fuel minC slots cs cl cP := by
    intro fuel
    induction fuel with
    | zero =>
      intro T Base minC slots cs cl cP hTw hBS hdisj hmin1 hminT hslots hcl_s hlenP h0P hleP hfuel
      have hTe : T = ∅ := by
        by_contra hne
        obtain ⟨p, hpT⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        have hpW := hTw hpT
        have hpS := (Finset.mem_filter.mp hpW).1
        have hpmod1 := (Finset.mem_filter.mp hpW).2.2.1
        have hpmod2 := (Finset.mem_filter.mp hpW).2.2.2
        let c := p / D % 10
        have hnv : p % 10 ^ (k + 1) = 1 + c * D := by
          have h1 := Nat.mod_add_div (p % 10 ^ (k + 1)) (10 ^ k)
          rw [pow_succ, Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, mul_comm (10 ^ k), hpmod1] at h1
          exact h1.symm
        have hc_pos : 1 ≤ c := by
          by_contra! hc0; have : c = 0 := by omega
          rw [this, zero_mul, add_zero] at hnv; exact hpmod2 hnv
        have hdig_p : ∀ i ≤ md, (digList (md + 1) (1 + c * D)).getD i 0 ≤ (P p).coeff i := by
          rw [← hnv]
          exact digList_mod_le_poly digList hd_zero hd_succ (hS p hpS).1.ne_zero (mem_pal_of_mem hS hPal hpS)
        have hdig0 : (digList (md + 1) (1 + c * D)).getD 0 0 = 1 := by
          rw [digList_getD digList hd_zero hd_succ (md + 1) _ 0 (by omega), ← hnv,
              pow_zero, Nat.div_one, Nat.mod_mod_of_dvd p (dvd_pow_self 10 (Nat.succ_ne_zero k)), (hS p hpS).2]
        have hdigk : (digList (md + 1) (1 + c * D)).getD k 0 = c := by
          rw [digList_getD digList hd_zero hd_succ (md + 1) _ k (by omega), ← hnv,
              pow_succ, Nat.mod_mul_right_div_self, Nat.mod_mod]
        let nP := mulPoly cP (digList (md + 1) (1 + c * D))
        have hge := hmul_k_ge cP (digList (md + 1) (1 + c * D)) h0P hdig0
        rw [hdigk] at hge
        have hp_notB : p ∉ Base := Finset.disjoint_right.mp hdisj hpT
        have hnP_le : ∀ i ≤ md, nP.getD i 0 ≤ (∏ x ∈ insert p Base, P x).coeff i := by
          intro i hi
          rw [Finset.prod_insert hp_notB, mul_comm (P p)]
          exact mulPoly_le_coeff md hleP hdig_p i hi
        have hok := poly_ok_of_le_prod hS hPal (Finset.insert_subset hpS hBS) md (mulPoly_len md _ _) hnP_le
        have h9 : nP.getD k 0 ≤ 9 := Nat.ble_eq.mp (List.all_eq_true.mp hok _ (by
          have hkl : k < nP.length := by rw [mulPoly_len]; omega
          rw [List.getD_eq_getElem nP 0 hkl]; exact List.getElem_mem hkl))
        dsimp only [nP] at h9
        omega
      rw [hTe]; simp [addWake, hcl_s]
    | succ f ih =>
      intro T Base minC slots cs cl cP hTw hBS hdisj hmin1 hminT hslots hcl_s hlenP h0P hleP hfuel
      by_cases hTe : T = ∅
      · rw [hTe]; simp [addWake, hcl_s]
      · have hne : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hTe
        obtain ⟨p, hpT, hp_min⟩ := Finset.exists_min_image T (fun q => q / D % 10) hne
        have hpW := hTw hpT
        have hpS := (Finset.mem_filter.mp hpW).1
        have hpmod1 := (Finset.mem_filter.mp hpW).2.2.1
        have hpmod2 := (Finset.mem_filter.mp hpW).2.2.2
        let c := p / D % 10
        have hnv : p % 10 ^ (k + 1) = 1 + c * D := by
          have h1 := Nat.mod_add_div (p % 10 ^ (k + 1)) (10 ^ k)
          rw [pow_succ, Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, mul_comm (10 ^ k), hpmod1] at h1
          exact h1.symm
        have hc_pos : 1 ≤ c := by
          by_contra! hc0; have : c = 0 := by omega
          rw [this, zero_mul, add_zero] at hnv; exact hpmod2 hnv
        have hmin_le : minC ≤ c := hminT p hpT
        have hslots_ne : slots ≠ 0 := by
          have := Finset.card_pos.mpr hne; omega
        have hdig_p : ∀ i ≤ md, (digList (md + 1) (1 + c * D)).getD i 0 ≤ (P p).coeff i := by
          rw [← hnv]
          exact digList_mod_le_poly digList hd_zero hd_succ (hS p hpS).1.ne_zero (mem_pal_of_mem hS hPal hpS)
        have hdig0 : (digList (md + 1) (1 + c * D)).getD 0 0 = 1 := by
          rw [digList_getD digList hd_zero hd_succ (md + 1) _ 0 (by omega), ← hnv,
              pow_zero, Nat.div_one, Nat.mod_mod_of_dvd p (dvd_pow_self 10 (Nat.succ_ne_zero k)), (hS p hpS).2]
        have hdigk : (digList (md + 1) (1 + c * D)).getD k 0 = c := by
          rw [digList_getD digList hd_zero hd_succ (md + 1) _ k (by omega), ← hnv,
              pow_succ, Nat.mod_mul_right_div_self, Nat.mod_mod]
        let nP := mulPoly cP (digList (md + 1) (1 + c * D))
        have hge := hmul_k_ge cP (digList (md + 1) (1 + c * D)) h0P hdig0
        rw [hdigk] at hge
        have hp_notB : p ∉ Base := Finset.disjoint_right.mp hdisj hpT
        have hnP_le : ∀ i ≤ md, nP.getD i 0 ≤ (∏ x ∈ insert p Base, P x).coeff i := by
          intro i hi
          rw [Finset.prod_insert hp_notB, mul_comm (P p)]
          exact mulPoly_le_coeff md hleP hdig_p i hi
        have hok : polyOk (mulPoly cP (digList (md + 1) (1 + c * D))) = true :=
          poly_ok_of_le_prod hS hPal (Finset.insert_subset hpS hBS) md (mulPoly_len md _ _) hnP_le
        have h9 : nP.getD k 0 ≤ 9 := Nat.ble_eq.mp (List.all_eq_true.mp hok _ (by
          have hkl : k < nP.length := by rw [mulPoly_len]; omega
          rw [List.getD_eq_getElem nP 0 hkl]; exact List.getElem_mem hkl))
        dsimp only [nP] at h9
        have hc_le_lim : c ≤ 9 - cP.getD k 0 := by omega
        have hnot_odd1 : ((k == 1) && odd_m && (c % 2 == 1)) = false := by
          by_cases hk1 : k = 1
          · cases ho : odd_m
            · simp
            · have hev := hodd_even ho p hpS
              have hc_eq : c = p / 10 % 10 := by simp [c, D, hk1]
              have : c % 2 = 0 := by rw [hc_eq]; omega
              simp [this]
          · simp [hk1]
        have hcl_ins_s : insSort (ins (1 + c * D) cl) = ins (1 + c * D) cl := by
          rw [← hcl_s, ← hs_cons]
          exact insSort_eq_of_perm ins hi_nil hi_cons insSort hs_nil hs_cons
            (insSort_perm ins hi_nil hi_cons insSort hs_nil hs_cons _)
        have hih := ih (T.erase p) (insert p Base) c (slots - 1) cs (ins (1 + c * D) cl) nP
          ((Finset.erase_subset p T).trans hTw)
          (Finset.insert_subset hpS hBS)
          (Finset.disjoint_insert_left.mpr ⟨Finset.notMem_erase p T,
            Finset.disjoint_of_subset_right (Finset.erase_subset p T) hdisj⟩)
          hc_pos
          (fun q hq => hp_min q (Finset.mem_of_mem_erase hq))
          (by rw [Finset.card_erase_of_mem hpT]; omega)
          hcl_ins_s
          (mulPoly_len md _ _)
          (hmul_zero _ _ h0P hdig0)
          hnP_le
          (by dsimp only [nP]; omega)
        have hperm_cl : insSort (ins (1 + c * D) cl ++ (T.erase p).toList.map (fun q => q % 10 ^ (k + 1))) =
            insSort (cl ++ T.toList.map (fun q => q % 10 ^ (k + 1))) := by
          apply insSort_eq_of_perm ins hi_nil hi_cons insSort hs_nil hs_cons
          have hT_perm : T.toList.Perm (p :: (T.erase p).toList) := by
            apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList _)
              (List.nodup_cons.mpr ⟨by simp, Finset.nodup_toList _⟩)).mpr
            intro x
            simp only [Finset.mem_toList, List.mem_cons, Finset.mem_erase]
            by_cases hxp : x = p
            · subst hxp; simp [hpT]
            · simp [hxp]
          have h1 : (ins (1 + c * D) cl ++ (T.erase p).toList.map (fun q => q % 10 ^ (k + 1))).Perm
              ((1 + c * D) :: (cl ++ (T.erase p).toList.map (fun q => q % 10 ^ (k + 1)))) :=
            ((ins_perm ins hi_nil hi_cons _ _).append_right _).trans (by simp)
          have h2 : ((1 + c * D) :: (cl ++ (T.erase p).toList.map (fun q => q % 10 ^ (k + 1)))).Perm
              (cl ++ (p :: (T.erase p).toList).map (fun q => q % 10 ^ (k + 1))) := by
            rw [List.map_cons, hnv]; exact List.perm_middle.symm
          exact h1.trans (h2.trans (List.Perm.append_left cl (hT_perm.symm.map _)))
        rw [hperm_cl] at hih
        have hslots_f : (slots == 0) = false := beq_false_of_ne hslots_ne
        have hshift_eq : addShift cP cP c = mulPoly cP (digList (md + 1) (1 + c * D)) := by
          have h1 := addShift_eq_mulPoly digList hd_zero hd_succ (md := md) (k := k)
            (v := 1) (c := c) (by omega)
            (by have : 10 ≤ 10 ^ k := Nat.le_self_pow (by omega) 10; omega)
            (Nat.mod_lt _ (by decide)) hlenP
          dsimp only at h1
          rw [mulPoly_digList_one digList hd_zero hd_succ hlenP] at h1
          exact h1
        change (cs, _) ∈ (cs, cl) :: _
        apply List.mem_cons_of_mem
        rw [hslots_f, if_neg (by decide), List.mem_flatMap]
        refine ⟨c - minC, List.mem_range.mpr (by omega), ?_⟩
        have hcm : minC + (c - minC) = c := by omega
        dsimp only
        simp only [hcm, hnot_odd1, Bool.false_eq_true, ↓reduceIte, hshift_eq, hok]
        exact hih
  -- Apply Stage C to Swake!
  have hSactK_eq : SstayAct ∪ Swake = SactK := by
    ext x
    simp only [Finset.mem_union, SstayAct, Swake, SactK, Finset.mem_filter]
    constructor
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, _, h4⟩)
      · refine ⟨h1, h2, ?_⟩
        intro hm1
        have : x % 10 ^ k = 1 := by
          have := Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow 10 (by omega : k ≤ k + 1))
          rw [hm1] at this; exact this.symm.trans (Nat.mod_eq_of_lt (by
            have : 10 ≤ 10 ^ k := Nat.le_self_pow (by omega) 10; omega))
        exact h3 this
      · exact ⟨h1, h2, h4⟩
    · rintro ⟨h1, h2, h3⟩
      by_cases hm1 : x % 10 ^ k = 1
      · exact Or.inr ⟨h1, h2, hm1, h3⟩
      · exact Or.inl ⟨h1, h2, hm1⟩
  have hdisj_wake : Disjoint (SshortK ∪ SstayAct) Swake := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    have hw := Finset.mem_filter.mp h2
    rcases Finset.mem_union.mp h1 with hs | ha
    · have := (Finset.mem_filter.mp hs).2; omega
    · exact (Finset.mem_filter.mp ha).2.2 hw.2.2.1
  have hdisj_ss : Disjoint SshortK SstayAct := by
    rw [Finset.disjoint_left]; intro x h1 h2
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2.1; omega
  have hwake_slots : Swake.card ≤ r - (insSort SshortK.toList).length -
      (insSort (SstayAct.toList.map (fun p => p % 10 ^ (k + 1)))).length := by
    rw [(insSort_perm ins hi_nil hi_cons insSort hs_nil hs_cons _).length_eq,
        (insSort_perm ins hi_nil hi_cons insSort hs_nil hs_cons _).length_eq,
        List.length_map, Finset.length_toList, Finset.length_toList]
    have hsub : (SshortK ∪ SstayAct) ∪ Swake ⊆ S :=
      Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        (Finset.filter_subset _ _)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj_wake, Finset.card_union_of_disjoint hdisj_ss, hcard] at hle
    omega
  have hmem_addWake := haddWake_sound (9 - cP_B.getD k 0) Swake (SshortK ∪ SstayAct) 1
    (r - (insSort SshortK.toList).length - (insSort (SstayAct.toList.map (fun p => p % 10 ^ (k + 1)))).length)
    (insSort SshortK.toList) (insSort (SstayAct.toList.map (fun p => p % 10 ^ (k + 1)))) cP_B
    Subset.rfl (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    hdisj_wake le_rfl
    (fun p hp => by
      have hpW := Finset.mem_filter.mp hp
      have hnv : p % 10 ^ (k + 1) = 1 + (p / D % 10) * D := by
        have h1 := Nat.mod_add_div (p % 10 ^ (k + 1)) (10 ^ k)
        rw [pow_succ, Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, mul_comm (10 ^ k), hpW.2.2.1] at h1
        exact h1.symm
      by_contra! hc0; have : p / D % 10 = 0 := by omega
      rw [this, zero_mul, add_zero] at hnv; exact hpW.2.2.2 hnv)
    hwake_slots
    (insSort_eq_of_perm ins hi_nil hi_cons insSort hs_nil hs_cons
      (insSort_perm ins hi_nil hi_cons insSort hs_nil hs_cons _))
    hlenB h0B hleB le_rfl
  have hclK_eq : insSort (insSort (SstayAct.toList.map (fun p => p % 10 ^ (k + 1))) ++
      Swake.toList.map (fun p => p % 10 ^ (k + 1))) =
      insSort (SactK.toList.map (fun p => p % 10 ^ (k + 1))) := by
    apply insSort_eq_of_perm ins hi_nil hi_cons insSort hs_nil hs_cons
    have hdisj_sw : Disjoint SstayAct Swake := Finset.disjoint_of_subset_left Finset.subset_union_right hdisj_wake
    have hperm_u : (SstayAct.toList ++ Swake.toList).Perm SactK.toList := by
      apply (List.perm_ext_iff_of_nodup (List.nodup_append.mpr ⟨Finset.nodup_toList _, Finset.nodup_toList _,
        fun x hx y hy hxy => by subst hxy; exact Finset.disjoint_left.mp hdisj_sw (Finset.mem_toList.mp hx) (Finset.mem_toList.mp hy)⟩)
        (Finset.nodup_toList _)).mpr
      intro x
      have := Finset.ext_iff.mp hSactK_eq x
      simpa only [List.mem_append, Finset.mem_toList, Finset.mem_union] using this
    exact ((insSort_perm ins hi_nil hi_cons insSort hs_nil hs_cons _).append_right _).trans
      (by rw [← List.map_append]; exact hperm_u.map _)
  rw [hclK_eq] at hmem_addWake
  have hmemC : mkState k ∈ (let cs0 := (mkState (k - 1)).1; let cl0 := (mkState (k - 1)).2
      let initP := cs0.foldl (fun acc p => mulPoly acc (digList (md + 1) p)) (digList (md + 1) 1)
      let accA := cl0.foldl (fun acc v =>
        let dv := digList (md + 1) v
        acc.flatMap fun tr =>
          let cs := tr.1; let cl := tr.2.1; let cP := tr.2.2
          let baseP := mulPoly cP dv
          let bTerm :=
            if canTerm then
              let cand := v + D
              if (rev (k + 1) cand == cand) &&
                 ((k != 2) || short2.contains cand) &&
                 !cs.contains cand then
                let nP := addShift baseP cP 1
                if polyOk nP then [(ins cand cs, cl, nP)] else []
              else []
            else []
          let bCont :=
            (List.range 10).flatMap fun d =>
              if Nat.ble (cP.getD k 0 + d) 9 then
                let nv := v + d * D
                let nP := if d == 0 then baseP else addShift baseP cP d
                if polyOk nP then [(cs, ins nv cl, nP)] else []
              else []
          bTerm ++ bCont) [(cs0, [], initP)]
      let p10k1 := D + 1
      let accB := accA.flatMap fun tr =>
        let cs := tr.1; let cl := tr.2.1; let cP := tr.2.2
        let bAdd :=
          if canTerm && Nat.blt (cs.length + cl.length) r && !cs.contains p10k1 then
            let nP := addShift cP cP 1
            if polyOk nP then [(ins p10k1 cs, cl, nP)] else []
          else []
        tr :: bAdd
      accB.flatMap fun tr =>
        let cs := tr.1; let cl := tr.2.1; let cP := tr.2.2
        addWake (9 - cP.getD k 0) 1 (r - cs.length - cl.length) cs cl cP) := by
    rw [List.mem_flatMap]
    exact ⟨_, hmemB, hmem_addWake⟩
  -- Stage D: show checkWin (mkState k) = true
  have hwin_ok : checkWin (mkState k) = true := by
    let SlongK := S.filter (fun p => k < Nat.log 10 p)
    let SsleepK := S.filter (fun p => k < Nat.log 10 p ∧ p % 10 ^ (k + 1) = 1)
    have hSlongK_eq : SlongK = S.filter (fun p => ¬ Nat.log 10 p ≤ k) := by
      ext p; simp only [SlongK, Finset.mem_filter]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
    have hSlongK_even : SlongK = S.filter (fun p => 2 * m_idx ≤ Nat.log 10 p) := by
      ext p; simp only [SlongK, Finset.mem_filter]
      constructor
      · rintro ⟨hpS, hgt⟩
        have hev := even_log_of_ge (hS p hpS).1 (mem_pal_of_mem hS hPal hpS) (by omega)
        rw [Nat.even_iff] at hev
        exact ⟨hpS, by omega⟩
      · rintro ⟨hpS, hge⟩; exact ⟨hpS, by omega⟩
    have hC_bound : C_den * (∏ p ∈ SlongK, (p + 1)) ≤ C_num * (∏ p ∈ SlongK, p) := by
      rw [hSlongK_even]
      exact long_prod_bound_m hS hPal m_idx (by omega)
    have hSact_sleep : (∏ p ∈ SactK, p) * (∏ p ∈ SsleepK, p) = ∏ p ∈ SlongK, p := by
      have h1 : SactK = SlongK.filter (fun p => p % 10 ^ (k + 1) ≠ 1) := by
        ext p; simp [SactK, SlongK, and_assoc]
      have h2 : SsleepK = SlongK.filter (fun p => ¬ p % 10 ^ (k + 1) ≠ 1) := by
        ext p; simp [SsleepK, SlongK, and_assoc]
      rw [h1, h2]; exact Finset.prod_filter_mul_prod_filter_not SlongK _ _
    have hm_act_sleep : (∏ p ∈ SactK, (p + 1) / 2) * (∏ p ∈ SsleepK, (p + 1) / 2) =
        ∏ p ∈ SlongK, (p + 1) / 2 := by
      have h1 : SactK = SlongK.filter (fun p => p % 10 ^ (k + 1) ≠ 1) := by
        ext p; simp [SactK, SlongK, and_assoc]
      have h2 : SsleepK = SlongK.filter (fun p => ¬ p % 10 ^ (k + 1) ≠ 1) := by
        ext p; simp [SsleepK, SlongK, and_assoc]
      rw [h1, h2]; exact Finset.prod_filter_mul_prod_filter_not SlongK _ _
    have hsleep_u : (∏ p ∈ SsleepK, p) % (10 * D) = 1 := by
      have h10D : 10 * D = 10 ^ (k + 1) := (pow_succ' 10 k).symm
      rw [h10D]
      have h1 : ∀ T : Finset ℕ, (∀ p ∈ T, p % 10 ^ (k + 1) = 1) → (∏ p ∈ T, p) % 10 ^ (k + 1) = 1 := by
        intro T
        induction T using Finset.induction_on with
        | empty => intro _; rw [Finset.prod_empty]; exact Nat.mod_eq_of_lt (by have : 10 ≤ 10 ^ (k + 1) := Nat.le_self_pow (Nat.succ_ne_zero k) 10; omega)
        | @insert a s ha ih =>
          intro hT
          rw [Finset.prod_insert ha, Nat.mul_mod, hT a (mem_insert_self _ _),
              ih (fun x hx => hT x (mem_insert_of_mem hx)), one_mul]
          exact Nat.mod_eq_of_lt (by have : 10 ≤ 10 ^ (k + 1) := Nat.le_self_pow (Nat.succ_ne_zero k) 10; omega)
      exact h1 SsleepK (fun p hp => (Finset.mem_filter.mp hp).2.2)
    have hM5_gt1 : 1 < M5 := by unfold M5 D; have : 10 ≤ 10 ^ k := Nat.le_self_pow (by omega) 10; omega
    have h10D_gt1 : 1 < 10 * D := by unfold D; have : 10 ≤ 10 ^ k := Nat.le_self_pow (by omega) 10; omega
    have hsleep_m : (∏ p ∈ SsleepK, (p + 1) / 2) % M5 = 1 := by
      have h1 : ∀ T : Finset ℕ, (∀ p ∈ T, ((p + 1) / 2) % M5 = 1) → (∏ p ∈ T, (p + 1) / 2) % M5 = 1 := by
        intro T
        induction T using Finset.induction_on with
        | empty => intro _; exact Nat.mod_eq_of_lt hM5_gt1
        | @insert a s ha ih =>
          intro hT
          rw [Finset.prod_insert ha, Nat.mul_mod, hT a (mem_insert_self _ _),
              ih (fun x hx => hT x (mem_insert_of_mem hx)), one_mul]
          exact Nat.mod_eq_of_lt hM5_gt1
      apply h1 SsleepK
      intro p hp
      have hpS := (Finset.mem_filter.mp hp).1
      have hpmod := (Finset.mem_filter.mp hp).2.2
      rw [mod_half_cong (hS p hpS).2 hk, hpmod]
      exact Nat.mod_eq_of_lt hM5_gt1
    -- Identify sn, sd, cm, ul_mod on mkState k
    let cs2 := (mkState k).1
    let cl2 := (mkState k).2
    have hcs2_perm : cs2.Perm SshortK.toList := insSort_perm ins hi_nil hi_cons insSort hs_nil hs_cons _
    have hcl2_perm : cl2.Perm (SactK.toList.map (fun p => p % 10 ^ (k + 1))) :=
      insSort_perm ins hi_nil hi_cons insSort hs_nil hs_cons _
    have hsn_eq : (cs2.map (fun p => p + 1)).foldl (· * ·) 1 = ∏ p ∈ SshortK, (p + 1) := by
      rw [list_foldl_mul_eq_prod, one_mul, (hcs2_perm.map _).prod_eq, ← List.prod_toFinset _ (Finset.nodup_toList _)]
      simp
    have hsd_eq : (cs2.map (fun p => pow10Log k p)).foldl (· * ·) 1 = 10 ^ Nat.log 10 (∏ p ∈ SshortK, p) := by
      rw [list_foldl_mul_eq_prod, one_mul, (hcs2_perm.map _).prod_eq, ← List.prod_toFinset _ (Finset.nodup_toList _)]
      rw [log_prod_eq_sum hS hPal (Finset.filter_subset _ _), ← Finset.prod_pow_eq_pow_sum]
      have htf : SshortK.toList.toFinset = SshortK := by ext x; simp
      rw [htf]
      apply Finset.prod_congr rfl
      intro p hp
      have hpS := (Finset.mem_filter.mp hp).1
      exact pow10Log_eq pow10Log hp10_zero hp10_succ k p (hS p hpS).1.ne_zero (Finset.mem_filter.mp hp).2
    have hfold_gen : ∀ (l : List ℕ) (f : ℕ → ℕ) (M init : ℕ), init < M →
        l.foldl (fun acc x => (acc * f x) % M) init = (init * (l.map f).prod) % M := by
      intro l f M
      induction l with
      | nil => intro init hi; simp [Nat.mod_eq_of_lt hi]
      | cons a l ih =>
        intro init hi
        simp only [List.foldl_cons, List.map_cons, List.prod_cons]
        rw [ih ((init * f a) % M) (Nat.mod_lt _ (by omega)), Nat.mod_mul_mod, mul_assoc]
    have hcm_eq : cl2.foldl (fun acc v => (acc * ((v + 1) / 2)) % M5)
        (cs2.foldl (fun acc p => (acc * ((p + 1) / 2)) % M5) 1) = (∏ x ∈ S, (x + 1) / 2) % M5 := by
      rw [hfold_gen cs2 _ M5 1 hM5_gt1, hfold_gen cl2 _ M5 _ (Nat.mod_lt _ (by omega)), one_mul, Nat.mod_mul_mod]
      rw [(hcs2_perm.map _).prod_eq, (hcl2_perm.map _).prod_eq]
      have hcs_p : (SshortK.toList.map (fun p => (p + 1) / 2)).prod = ∏ p ∈ SshortK, (p + 1) / 2 := by
        rw [← List.prod_toFinset _ (Finset.nodup_toList SshortK)]; simp
      have hcl_p : ((SactK.toList.map (fun p => p % 10 ^ (k + 1))).map (fun v => (v + 1) / 2)).prod % M5 =
          (∏ p ∈ SactK, (p + 1) / 2) % M5 := by
        rw [List.map_map]
        dsimp only [Function.comp_def]
        have h1 : ∀ l : List ℕ, (∀ p ∈ l, p % 10 = 1) →
            (l.map (fun p => (p % 10 ^ (k + 1) + 1) / 2)).prod % M5 =
            (l.map (fun p => (p + 1) / 2)).prod % M5 := by
          intro l
          induction l with
          | nil => intro _; rfl
          | cons a l ih =>
            intro hl
            simp only [List.map_cons, List.prod_cons]
            rw [Nat.mul_mod, Nat.mul_mod ((a + 1) / 2),
                ← mod_half_cong (hl a (by simp)) hk, ih (fun x hx => hl x (by simp [hx]))]
        rw [h1 SactK.toList (fun p hp => (hS p (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).1).2)]
        congr 1
        rw [← List.prod_toFinset _ (Finset.nodup_toList SactK)]; simp
      rw [hcs_p, Nat.mul_mod, hcl_p]
      have hm_split : (∏ p ∈ SshortK, (p + 1) / 2) * (∏ p ∈ SlongK, (p + 1) / 2) = ∏ x ∈ S, (x + 1) / 2 := by
        rw [hSlongK_eq]; exact Finset.prod_filter_mul_prod_filter_not S _ _
      rw [← hm_split, ← hm_act_sleep, Nat.mul_mod (∏ p ∈ SshortK, (p + 1) / 2),
          Nat.mul_mod (∏ p ∈ SactK, (p + 1) / 2), hsleep_m, mul_one, Nat.mod_mod]
    have hul_mod_eq : cl2.foldl (fun acc v => (acc * v) % (10 * D)) 1 = (∏ p ∈ SlongK, p) % (10 * D) := by
      rw [hfold_gen cl2 _ (10 * D) 1 h10D_gt1, one_mul]
      rw [show (cl2.map (fun v => v)).prod = cl2.prod by simp, hcl2_perm.prod_eq]
      have h10D : 10 * D = 10 ^ (k + 1) := (pow_succ' 10 k).symm
      rw [h10D]
      have hmod_map : ∀ l : List ℕ, (l.map (fun p => p % 10 ^ (k + 1))).prod % 10 ^ (k + 1) = l.prod % 10 ^ (k + 1) := by
        intro l
        induction l with
        | nil => rfl
        | cons a l ih =>
          simp only [List.map_cons, List.prod_cons]
          rw [Nat.mul_mod, Nat.mul_mod a, Nat.mod_mod, ih]
      rw [hmod_map, ← h10D]
      have hact_p : SactK.toList.prod = ∏ p ∈ SactK, p := by
        have := List.prod_toFinset (f := id) (Finset.nodup_toList SactK)
        simp only [List.map_id, id_eq] at this
        rw [← this]
        apply Finset.prod_congr (by ext x; simp) (fun _ _ => rfl)
      rw [hact_p, ← hSact_sleep, Nat.mul_mod, hsleep_u, mul_one, Nat.mod_mod]
    -- Apply high_window to u_long and m at depth k
    let ul := ∏ p ∈ SlongK, p
    let m := ∏ x ∈ S, (x + 1) / 2
    have hul_ne : ul ≠ 0 := prod_ne_zero_of_mod_ten (fun x hx => (hS x (Finset.mem_filter.mp hx).1).2)
    have hul_pal : Pal ul := prod_pal_of_subset hS hPal (Finset.filter_subset _ _)
    have hul_win := high_window rev rz rs hul_ne hul_pal rfl k
    have hm_ne : m ≠ 0 := (Finset.prod_pos (fun x hx => by have := (hS x hx).1.two_le; omega)).ne'
    have hm_win := high_window rev rz rs hm_ne hmPal rfl k
    have hu_split : (∏ p ∈ SshortK, p) * ul = ∏ x ∈ S, x := by
      dsimp only [ul]; rw [hSlongK_eq]; exact Finset.prod_filter_mul_prod_filter_not S _ _
    have hp1_split : (∏ p ∈ SshortK, (p + 1)) * (∏ p ∈ SlongK, (p + 1)) = ∏ x ∈ S, (x + 1) := by
      rw [hSlongK_eq]; exact Finset.prod_filter_mul_prod_filter_not S _ _
    have hlog_split : Nat.log 10 (∏ p ∈ SshortK, p) + Nat.log 10 ul = Nat.log 10 (∏ x ∈ S, x) := by
      rw [← hu_split]
      exact (log_mul_units_one
        (prod_mod_ten_eq_one (fun x hx => (hS x (Finset.mem_filter.mp hx).1).2))
        (prod_mod_ten_eq_one (fun x hx => (hS x (Finset.mem_filter.mp hx).1).2))
        (prod_pal_of_subset hS hPal (Finset.filter_subset _ _)) hul_pal).symm
    have hscale_full : 10 ^ (Nat.log 10 m + r) =
        mult * 10 ^ Nat.log 10 (∏ p ∈ SshortK, p) * 10 ^ Nat.log 10 ul * P10L := by
      rw [hscale, ← hlog_split, pow_add, pow_add]
      unfold P10L; ring
    have h10m := prod_ten_mul_mean hS
    rw [hcard, ← hp1_split] at h10m
    change 10 ^ r * m = F5 * ((∏ p ∈ SshortK, (p + 1)) * (∏ p ∈ SlongK, (p + 1))) at h10m
    have hrev_ul : rev (k + 1) (ul % (10 * D)) = rev (k + 1) ul := by
      rw [show 10 * D = 10 ^ (k + 1) from (pow_succ' 10 k).symm]
      exact rev_mod rev rz rs (k + 1) ul
    have hrev_m : rev (k + 1) (m % (10 * D)) = rev (k + 1) m := by
      rw [show 10 * D = 10 ^ (k + 1) from (pow_succ' 10 k).symm]
      exact rev_mod rev rz rs (k + 1) m
    have hm_low_mem : m % (10 * D) ∈ [m % M5, m % M5 + M5] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      have h10M5 : 10 * D = 2 * M5 := by unfold M5; ring
      have hlt : m % (10 * D) < 2 * M5 := by rw [← h10M5]; exact Nat.mod_lt m (by positivity)
      have h5 : m % (10 * D) % M5 = m % M5 :=
        Nat.mod_mod_of_dvd m (show M5 ∣ 10 * D from ⟨2, by unfold M5; ring⟩)
      have hdm := Nat.mod_add_div (m % (10 * D)) M5
      rw [h5] at hdm
      have hq : m % (10 * D) / M5 < 2 :=
        (Nat.div_lt_iff_lt_mul (by omega : 0 < M5)).mpr (by omega)
      set q := m % (10 * D) / M5
      interval_cases q <;> omega
    have hm_tgt : (m % (10 * D)) % 10 = if odd_m then 1 else 6 := by
      rw [Nat.mod_mod_of_dvd m (show 10 ∣ 10 * D from dvd_mul_right 10 D)]
      have hm5 : m % 5 = 1 := prod_mean_mod_five (fun x hx => (hS x hx).2)
      cases ho : odd_m <;> rw [ho] at hpar <;> simp at hpar ⊢ <;> omega
    -- Show the two strict inequalities!
    have hsn_pos : 0 < ∏ p ∈ SshortK, (p + 1) := Finset.prod_pos (fun _ _ => by omega)
    have hpos_ul : 0 < 10 ^ Nat.log 10 ul := by positivity
    have hlo_ineq : F5 * (∏ p ∈ SshortK, (p + 1)) * rev (k + 1) ul <
        (rev (k + 1) m + 1) * (mult * P10L * 10 ^ Nat.log 10 (∏ p ∈ SshortK, p)) := by
      have h1 : D * (10 ^ r * m) <
          (rev (k + 1) m + 1) * (mult * P10L * 10 ^ Nat.log 10 (∏ p ∈ SshortK, p)) * 10 ^ Nat.log 10 ul := by
        calc D * (10 ^ r * m)
            = m * 10 ^ k * 10 ^ r := by unfold D; ring
          _ < (rev (k + 1) m + 1) * 10 ^ Nat.log 10 m * 10 ^ r :=
              Nat.mul_lt_mul_of_pos_right hm_win.2 (by positivity)
          _ = (rev (k + 1) m + 1) * 10 ^ (Nat.log 10 m + r) := by rw [pow_add]; ring
          _ = (rev (k + 1) m + 1) * (mult * P10L * 10 ^ Nat.log 10 (∏ p ∈ SshortK, p)) * 10 ^ Nat.log 10 ul := by
              rw [hscale_full]; ring
      rw [h10m] at h1
      have hpl : ul ≤ ∏ p ∈ SlongK, (p + 1) :=
        Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.le_succ _)
      have h2 : F5 * (∏ p ∈ SshortK, (p + 1)) * rev (k + 1) ul * 10 ^ Nat.log 10 ul ≤
          D * (F5 * ((∏ p ∈ SshortK, (p + 1)) * (∏ p ∈ SlongK, (p + 1)))) := by
        calc F5 * (∏ p ∈ SshortK, (p + 1)) * rev (k + 1) ul * 10 ^ Nat.log 10 ul
            = (F5 * ∏ p ∈ SshortK, (p + 1)) * (rev (k + 1) ul * 10 ^ Nat.log 10 ul) := by ring
          _ ≤ (F5 * ∏ p ∈ SshortK, (p + 1)) * (ul * 10 ^ k) :=
              Nat.mul_le_mul_left _ hul_win.1
          _ = (F5 * (∏ p ∈ SshortK, (p + 1)) * D) * ul := by unfold D; ring
          _ ≤ (F5 * (∏ p ∈ SshortK, (p + 1)) * D) * (∏ p ∈ SlongK, (p + 1)) :=
              Nat.mul_le_mul_left _ hpl
          _ = D * (F5 * ((∏ p ∈ SshortK, (p + 1)) * (∏ p ∈ SlongK, (p + 1)))) := by ring
      exact Nat.lt_of_mul_lt_mul_right (h2.trans_lt h1)
    have hhi_ineq : rev (k + 1) m * (mult * P10L * 10 ^ Nat.log 10 (∏ p ∈ SshortK, p) * C_den) <
        F5 * (∏ p ∈ SshortK, (p + 1)) * (rev (k + 1) ul + 1) * C_num := by
      have h1 : rev (k + 1) m * (mult * P10L * 10 ^ Nat.log 10 (∏ p ∈ SshortK, p) * C_den) * 10 ^ Nat.log 10 ul ≤
          (D * F5 * ∏ p ∈ SshortK, (p + 1)) * (C_den * ∏ p ∈ SlongK, (p + 1)) := by
        calc rev (k + 1) m * (mult * P10L * 10 ^ Nat.log 10 (∏ p ∈ SshortK, p) * C_den) * 10 ^ Nat.log 10 ul
            = C_den * (rev (k + 1) m * 10 ^ (Nat.log 10 m + r)) := by rw [hscale_full]; ring
          _ = C_den * (rev (k + 1) m * 10 ^ Nat.log 10 m * 10 ^ r) := by rw [pow_add]; ring
          _ ≤ C_den * (m * 10 ^ k * 10 ^ r) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hm_win.1)
          _ = C_den * (D * (10 ^ r * m)) := by unfold D; ring
          _ = (D * F5 * ∏ p ∈ SshortK, (p + 1)) * (C_den * ∏ p ∈ SlongK, (p + 1)) := by rw [h10m]; ring
      have h2 : (D * F5 * ∏ p ∈ SshortK, (p + 1)) * (C_den * ∏ p ∈ SlongK, (p + 1)) <
          F5 * (∏ p ∈ SshortK, (p + 1)) * (rev (k + 1) ul + 1) * C_num * 10 ^ Nat.log 10 ul := by
        calc (D * F5 * ∏ p ∈ SshortK, (p + 1)) * (C_den * ∏ p ∈ SlongK, (p + 1))
            ≤ (D * F5 * ∏ p ∈ SshortK, (p + 1)) * (C_num * ul) :=
              Nat.mul_le_mul_left _ hC_bound
          _ = (C_num * (F5 * ∏ p ∈ SshortK, (p + 1))) * (ul * 10 ^ k) := by unfold D; ring
          _ < (C_num * (F5 * ∏ p ∈ SshortK, (p + 1))) * ((rev (k + 1) ul + 1) * 10 ^ Nat.log 10 ul) :=
              Nat.mul_lt_mul_of_pos_left hul_win.2 (by unfold C_num F5; positivity)
          _ = F5 * (∏ p ∈ SshortK, (p + 1)) * (rev (k + 1) ul + 1) * C_num * 10 ^ Nat.log 10 ul := by ring
      exact Nat.lt_of_mul_lt_mul_right (h1.trans_lt h2)
    unfold checkWin
    dsimp only
    rw [hsn_eq, hsd_eq, hcm_eq, hul_mod_eq, hrev_ul]
    rw [List.any_eq_true]
    refine ⟨m % (10 * D), hm_low_mem, ?_⟩
    simp only [Bool.and_eq_true, beq_iff_eq, Nat.blt_eq, hrev_m]
    exact ⟨hm_tgt, hlo_ineq, hhi_ineq⟩
  exact List.mem_filter.mpr ⟨hmemC, hwin_ok⟩

private lemma advance_layer
    (rev : ℕ → ℕ → ℕ)
    (rz : ∀ n, rev 0 n = 0)
    (rs : ∀ h n, rev (h + 1) n = n % 10 * 10 ^ h + rev h (n / 10))
    (ins : ℕ → List ℕ → List ℕ)
    (hi_nil : ∀ x, ins x [] = [x])
    (hi_cons : ∀ x y ys, ins x (y :: ys) = if Nat.ble x y then x :: y :: ys else y :: ins x ys)
    (insSort : List ℕ → List ℕ)
    (hs_nil : insSort [] = [])
    (hs_cons : ∀ x xs, insSort (x :: xs) = ins x (insSort xs))
    (digList : ℕ → ℕ → List ℕ)
    (hd_zero : ∀ n, digList 0 n = [])
    (hd_succ : ∀ l n, digList (l + 1) n = (n % 10) :: digList l (n / 10))
    (pow10Log : ℕ → ℕ → ℕ)
    (hp10_zero : ∀ n, pow10Log 0 n = 1)
    (hp10_succ : ∀ l n, pow10Log (l + 1) n = if Nat.blt n 10 then 1 else 10 * pow10Log l (n / 10))
    {S : Finset ℕ} {r mult k : ℕ} {odd_m : Bool}
    (hcard : S.card = r) (hk : 1 ≤ k)
    (hS : ∀ x ∈ S, Nat.Prime x ∧ x % 10 = 1)
    (hPal : ∀ d ∈ (∏ x ∈ S, x).divisors, Pal d)
    (hmPal : Pal (∏ x ∈ S, (x + 1) / 2))
    (hpar : (∏ x ∈ S, (x + 1) / 2) % 2 = if odd_m then 1 else 0)
    (hscale : 10 ^ (Nat.log 10 (∏ x ∈ S, (x + 1) / 2) + r) =
      mult * 10 ^ (Nat.log 10 (∏ x ∈ S, x) + Nat.log 10 (5 ^ r)))
    {F5 P10L : ℕ} (hF5 : F5 = 5 ^ r) (hP10L : P10L = 10 ^ Nat.log 10 (5 ^ r))
    (stepFn : List ℕ × List ℕ → List (List ℕ × List ℕ))
    (hstep : stepFn = fun st =>
      let D := 10 ^ k; let M5 := 5 * D
      let m_idx := (k + 2) / 2; let C_num := 99 * 100 ^ (m_idx - 1); let C_den := C_num - 4
      let md := k + 3
      let zK := List.replicate k 0
      let addShift := fun (base shift : List ℕ) (c : ℕ) =>
        List.zipWith (fun a b => a + c * b) base (zK ++ shift)
      let mulPoly := fun (p q : List ℕ) =>
        (List.range (md + 1)).map fun i =>
          ((List.range (i + 1)).map fun j => p.getD j 0 * q.getD (i - j) 0).foldl (· + ·) 0
      let polyOk := fun (p : List ℕ) => p.all (fun c => Nat.ble c 9)
      let canTerm := ((k == 1) && !odd_m) || (Nat.ble 2 k && (k % 2 == 0))
      let short2 : List ℕ := if odd_m then [101, 181] else [101, 131, 151, 181, 191]
      let addWake : ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → List (List ℕ × List ℕ) :=
        Nat.rec (fun _ _ cs cl _ => [(cs, cl)])
          (fun _ ih minC slots cs cl cP =>
            (cs, cl) ::
            if slots == 0 then [] else
            let lim := 9 - cP.getD k 0
            ((List.range (lim + 1 - minC)).flatMap fun idx =>
              let c := minC + idx
              if (k == 1) && odd_m && (c % 2 == 1) then [] else
              let nP := addShift cP cP c
              if polyOk nP then ih c (slots - 1) cs (ins (1 + c * D) cl) nP else []))
      let checkWin := fun (st : List ℕ × List ℕ) =>
        let cs2 := st.1; let cl2 := st.2
        let sn := (cs2.map (fun p => p + 1)).foldl (· * ·) 1
        let sd := (cs2.map (fun p => pow10Log k p)).foldl (· * ·) 1
        let cm1 := cs2.foldl (fun acc p => (acc * ((p + 1) / 2)) % M5) 1
        let cm := cl2.foldl (fun acc v => (acc * ((v + 1) / 2)) % M5) cm1
        let ul_mod := cl2.foldl (fun acc v => (acc * v) % (10 * D)) 1
        let u_pref := rev (k + 1) ul_mod
        let lhs_lo := F5 * sn * u_pref
        let rhs_lo_base := mult * P10L * sd
        let lhs_hi := F5 * sn * (u_pref + 1) * C_num
        let rhs_hi_base := mult * P10L * sd * C_den
        let tgt_d := if odd_m then 1 else 6
        [cm, cm + M5].any fun m_low =>
          (m_low % 10 == tgt_d) &&
          let rm := rev (k + 1) m_low
          Nat.blt lhs_lo ((rm + 1) * rhs_lo_base) &&
          Nat.blt (rm * rhs_hi_base) lhs_hi
      let cs0 := st.1; let cl0 := st.2
      let initP := cs0.foldl (fun acc p => mulPoly acc (digList (md + 1) p)) (digList (md + 1) 1)
      let accA := cl0.foldl (fun acc v =>
        let dv := digList (md + 1) v
        acc.flatMap fun tr =>
          let cs := tr.1; let cl := tr.2.1; let cP := tr.2.2
          let baseP := mulPoly cP dv
          let bTerm :=
            if canTerm then
              let cand := v + D
              if (rev (k + 1) cand == cand) &&
                 ((k != 2) || short2.contains cand) &&
                 !cs.contains cand then
                let nP := addShift baseP cP 1
                if polyOk nP then [(ins cand cs, cl, nP)] else []
              else []
            else []
          let bCont :=
            (List.range 10).flatMap fun d =>
              if Nat.ble (cP.getD k 0 + d) 9 then
                let nv := v + d * D
                let nP := if d == 0 then baseP else addShift baseP cP d
                if polyOk nP then [(cs, ins nv cl, nP)] else []
              else []
          bTerm ++ bCont) [(cs0, [], initP)]
      let p10k1 := D + 1
      let accB := accA.flatMap fun tr =>
        let cs := tr.1; let cl := tr.2.1; let cP := tr.2.2
        let bAdd :=
          if canTerm && Nat.blt (cs.length + cl.length) r && !cs.contains p10k1 then
            let nP := addShift cP cP 1
            if polyOk nP then [(ins p10k1 cs, cl, nP)] else []
          else []
        tr :: bAdd
      let accC := accB.flatMap fun tr =>
        let cs := tr.1; let cl := tr.2.1; let cP := tr.2.2
        addWake (9 - cP.getD k 0) 1 (r - cs.length - cl.length) cs cl cP
      accC.filter checkWin)
    (rows nextRows : List (List ℕ × List ℕ))
    (hprev : (insSort (S.filter (fun p => Nat.log 10 p ≤ k - 1)).toList,
      insSort ((S.filter (fun p => k - 1 < Nat.log 10 p ∧ p % 10 ^ k ≠ 1)).toList.map
        (fun p => p % 10 ^ k))) ∈ rows)
    (htab : (rows.all fun st => (stepFn st).all fun st' => nextRows.contains st') = true) :
    (insSort (S.filter (fun p => Nat.log 10 p ≤ k)).toList,
      insSort ((S.filter (fun p => k < Nat.log 10 p ∧ p % 10 ^ (k + 1) ≠ 1)).toList.map
        (fun p => p % 10 ^ (k + 1)))) ∈ nextRows := by
  have hs := step_sound rev rz rs ins hi_nil hi_cons insSort hs_nil hs_cons digList hd_zero hd_succ
    pow10Log hp10_zero hp10_succ hcard hk hS hPal hmPal hpar hscale
  have hk' : k - 1 + 1 = k := by omega
  have hs' : (insSort (S.filter (fun p => Nat.log 10 p ≤ k)).toList,
      insSort ((S.filter (fun p => k < Nat.log 10 p ∧ p % 10 ^ (k + 1) ≠ 1)).toList.map
        (fun p => p % 10 ^ (k + 1)))) ∈
      stepFn (insSort (S.filter (fun p => Nat.log 10 p ≤ k - 1)).toList,
        insSort ((S.filter (fun p => k - 1 < Nat.log 10 p ∧ p % 10 ^ k ≠ 1)).toList.map
          (fun p => p % 10 ^ k))) := by
    rw [hstep, hF5, hP10L]
    dsimp only at hs
    simpa only [hk'] using hs
  have h1 := List.all_eq_true.mp htab _ hprev
  exact List.contains_iff_mem.mp (List.all_eq_true.mp h1 _ hs')

private lemma state_zero (insSort : List ℕ → List ℕ) (hs_nil : insSort [] = [])
    {S : Finset ℕ} (hS : ∀ x ∈ S, Nat.Prime x ∧ x % 10 = 1) :
    (insSort (S.filter (fun p => Nat.log 10 p ≤ 0)).toList,
      insSort ((S.filter (fun p => 0 < Nat.log 10 p ∧ p % 10 ^ 1 ≠ 1)).toList.map
        (fun p => p % 10 ^ 1))) = ([], []) := by
  have h1 : S.filter (fun p => Nat.log 10 p ≤ 0) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro p hp
    have h2 := (hS p hp).1.two_le
    have hp1 := (hS p hp).2
    have h10 : 10 ≤ p := by omega
    have := Nat.log_pos (by decide : 1 < 10) h10
    omega
  have h2 : S.filter (fun p => 0 < Nat.log 10 p ∧ p % 10 ^ 1 ≠ 1) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro p hp
    simp [(hS p hp).2]
  rw [h1, h2]
  simp [hs_nil]

/-! ### Section 5: Explicit fixed-cardinality eliminations (r = 7, 8, 13, 16, 17) -/

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private lemma no_r7 {S : Finset ℕ} (hcard : S.card = 7)
    (hS : ∀ x ∈ S, Nat.Prime x ∧ x % 10 = 1)
    (hPal : ∀ d ∈ (∏ x ∈ S, x).divisors, Pal d)
    (hmPal : Pal (∏ x ∈ S, (x + 1) / 2))
    (hpar : (∏ x ∈ S, (x + 1) / 2) % 2 = 1)
    (hlog : Nat.log 10 (∏ x ∈ S, (x + 1) / 2) + 7 = Nat.log 10 (∏ x ∈ S, x) + Nat.log 10 (5 ^ 7) + 1) : False := by
  let rev := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) (fun h f n => n % 10 * 10 ^ h + f (n / 10))
  let ins : ℕ → List ℕ → List ℕ := fun x => List.rec [x] (fun y ys ih => if Nat.ble x y then x :: y :: ys else y :: ih)
  let insSort : List ℕ → List ℕ := List.rec [] (fun x _ ih => ins x ih)
  let digList := Nat.rec (motive := fun _ => ℕ → List ℕ) (fun _ => []) (fun _ f n => (n % 10) :: f (n / 10))
  let pow10Log := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1) (fun _ f n => if Nat.blt n 10 then 1 else 10 * f (n / 10))
  have hscale : 10 ^ (Nat.log 10 (∏ x ∈ S, (x + 1) / 2) + 7) = 10 * 10 ^ (Nat.log 10 (∏ x ∈ S, x) + Nat.log 10 (5 ^ 7)) := by
    rw [hlog, pow_succ']
  have hL5 : Nat.log 10 (5 ^ 7) = 4 := Nat.log_eq_of_pow_le_of_lt_pow (by decide) (by decide)
  have hF5 : (78125 : ℕ) = 5 ^ 7 := by decide
  have hP10L : (10000 : ℕ) = 10 ^ Nat.log 10 (5 ^ 7) := by rw [hL5]; decide
  let stepOf := fun (k : ℕ) (st : List ℕ × List ℕ) =>
    let D := 10 ^ k; let M5 := 5 * D
    let m_idx := (k + 2) / 2; let C_num := 99 * 100 ^ (m_idx - 1); let C_den := C_num - 4
    let md := k + 3
    let zK := List.replicate k 0
    let addShift := fun (base shift : List ℕ) (c : ℕ) =>
      List.zipWith (fun a b => a + c * b) base (zK ++ shift)
    let mulPoly := fun (p q : List ℕ) =>
      (List.range (md + 1)).map fun i =>
        ((List.range (i + 1)).map fun j => p.getD j 0 * q.getD (i - j) 0).foldl (· + ·) 0
    let polyOk := fun (p : List ℕ) => p.all (fun c => Nat.ble c 9)
    let canTerm := ((k == 1) && !true) || (Nat.ble 2 k && (k % 2 == 0))
    let short2 : List ℕ := if true then [101, 181] else [101, 131, 151, 181, 191]
    let addWake : ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → List (List ℕ × List ℕ) :=
      Nat.rec (fun _ _ cs cl _ => [(cs, cl)])
        (fun _ ih minC slots cs cl cP =>
          (cs, cl) ::
          if slots == 0 then [] else
          let lim := 9 - cP.getD k 0
          ((List.range (lim + 1 - minC)).flatMap fun idx =>
            let c := minC + idx
            if (k == 1) && true && (c % 2 == 1) then [] else
            let nP := addShift cP cP c
            if polyOk nP then ih c (slots - 1) cs (ins (1 + c * D) cl) nP else []))
    let checkWin := fun (st : List ℕ × List ℕ) =>
      let cs2 := st.1; let cl2 := st.2
      let sn := (cs2.map (fun p => p + 1)).foldl (· * ·) 1
      let sd := (cs2.map (fun p => pow10Log k p)).foldl (· * ·) 1
      let cm1 := cs2.foldl (fun acc p => (acc * ((p + 1) / 2)) % M5) 1
      let cm := cl2.foldl (fun acc v => (acc * ((v + 1) / 2)) % M5) cm1
      let ul_mod := cl2.foldl (fun acc v => (acc * v) % (10 * D)) 1
      let u_pref := rev (k + 1) ul_mod
      let lhs_lo := 78125 * sn * u_pref
      let rhs_lo_base := 10 * 10000 * sd
      let lhs_hi := 78125 * sn * (u_pref + 1) * C_num
      let rhs_hi_base := 10 * 10000 * sd * C_den
      let tgt_d := if true then 1 else 6
      [cm, cm + M5].any fun m_low =>
        (m_low % 10 == tgt_d) &&
        let rm := rev (k + 1) m_low
        Nat.blt lhs_lo ((rm + 1) * rhs_lo_base) &&
        Nat.blt (rm * rhs_hi_base) lhs_hi
    let cs0 := st.1; let cl0 := st.2
    let initP := cs0.foldl (fun acc p => mulPoly acc (digList (md + 1) p)) (digList (md + 1) 1)
    let accA := cl0.foldl (fun acc v =>
      let dv := digList (md + 1) v
      acc.flatMap fun tr =>
        let cs := tr.1; let cl := tr.2.1; let cP := tr.2.2
        let baseP := mulPoly cP dv
        let bTerm :=
          if canTerm then
            let cand := v + D
            if (rev (k + 1) cand == cand) &&
               ((k != 2) || short2.contains cand) &&
               !cs.contains cand then
              let nP := addShift baseP cP 1
              if polyOk nP then [(ins cand cs, cl, nP)] else []
            else []
          else []
        let bCont :=
          (List.range 10).flatMap fun d =>
            if Nat.ble (cP.getD k 0 + d) 9 then
              let nv := v + d * D
              let nP := if d == 0 then baseP else addShift baseP cP d
              if polyOk nP then [(cs, ins nv cl, nP)] else []
            else []
        bTerm ++ bCont) [(cs0, [], initP)]
    let p10k1 := D + 1
    let accB := accA.flatMap fun tr =>
      let cs := tr.1; let cl := tr.2.1; let cP := tr.2.2
      let bAdd :=
        if canTerm && Nat.blt (cs.length + cl.length) 7 && !cs.contains p10k1 then
          let nP := addShift cP cP 1
          if polyOk nP then [(ins p10k1 cs, cl, nP)] else []
        else []
      tr :: bAdd
    let accC := accB.flatMap fun tr =>
      let cs := tr.1; let cl := tr.2.1; let cP := tr.2.2
      addWake (9 - cP.getD k 0) 1 (7 - cs.length - cl.length) cs cl cP
    accC.filter checkWin
  let t0 : List (List ℕ × List ℕ) := [([], [])]
  let t1 : List (List ℕ × List ℕ) := [([], [21, 21]), ([], [21, 41]), ([], [41]), ([], [61]), ([], [81])]
  let t2 : List (List ℕ × List ℕ) := [([], [21, 41]), ([], [81]), ([101], [581]), ([101], [781]), ([101, 181], [])]
  let t3 : List (List ℕ × List ℕ) := []
  have h0 : (insSort (S.filter (fun p => Nat.log 10 p ≤ 0)).toList,
      insSort ((S.filter (fun p => 0 < Nat.log 10 p ∧ p % 10 ^ 1 ≠ 1)).toList.map
        (fun p => p % 10 ^ 1))) ∈ t0 := by
    rw [state_zero insSort rfl hS]; simp [t0]
  have h1 := advance_layer rev (fun _ => rfl) (fun _ _ => rfl) ins (fun _ => rfl) (fun _ _ _ => rfl) insSort rfl (fun _ _ => rfl) digList (fun _ => rfl) (fun _ _ => rfl) pow10Log (fun _ => rfl) (fun _ _ => rfl) hcard (by decide : 1 ≤ 1) hS hPal hmPal (by simpa using hpar) hscale hF5 hP10L (stepOf 1) rfl t0 t1 h0 (by unfold stepOf rev ins digList pow10Log t0 t1; decide +kernel)
  have h2 := advance_layer rev (fun _ => rfl) (fun _ _ => rfl) ins (fun _ => rfl) (fun _ _ _ => rfl) insSort rfl (fun _ _ => rfl) digList (fun _ => rfl) (fun _ _ => rfl) pow10Log (fun _ => rfl) (fun _ _ => rfl) hcard (by decide : 1 ≤ 2) hS hPal hmPal (by simpa using hpar) hscale hF5 hP10L (stepOf 2) rfl t1 t2 h1 (by unfold stepOf rev ins digList pow10Log t1 t2; decide +kernel)
  have h3 := advance_layer rev (fun _ => rfl) (fun _ _ => rfl) ins (fun _ => rfl) (fun _ _ _ => rfl) insSort rfl (fun _ _ => rfl) digList (fun _ => rfl) (fun _ _ => rfl) pow10Log (fun _ => rfl) (fun _ _ => rfl) hcard (by decide : 1 ≤ 3) hS hPal hmPal (by simpa using hpar) hscale hF5 hP10L (stepOf 3) rfl t2 t3 h2 (by unfold stepOf rev ins digList pow10Log t2 t3; decide +kernel)
  exact List.not_mem_nil h3

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private lemma no_r8 {S : Finset ℕ} (hcard : S.card = 8)
    (hS : ∀ x ∈ S, Nat.Prime x ∧ x % 10 = 1)
    (hPal : ∀ d ∈ (∏ x ∈ S, x).divisors, Pal d)
    (hmPal : Pal (∏ x ∈ S, (x + 1) / 2))
    (hpar : (∏ x ∈ S, (x + 1) / 2) % 2 = 0)
    (hlog : Nat.log 10 (∏ x ∈ S, (x + 1) / 2) + 8 = Nat.log 10 (∏ x ∈ S, x) + Nat.log 10 (5 ^ 8)) : False := by
  let rev := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) (fun h f n => n % 10 * 10 ^ h + f (n / 10))
  let ins : ℕ → List ℕ → List ℕ := fun x => List.rec [x] (fun y ys ih => if Nat.ble x y then x :: y :: ys else y :: ih)
  let insSort : List ℕ → List ℕ := List.rec [] (fun x _ ih => ins x ih)
  let digList := Nat.rec (motive := fun _ => ℕ → List ℕ) (fun _ => []) (fun _ f n => (n % 10) :: f (n / 10))
  let pow10Log := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1) (fun _ f n => if Nat.blt n 10 then 1 else 10 * f (n / 10))
  have hscale : 10 ^ (Nat.log 10 (∏ x ∈ S, (x + 1) / 2) + 8) = 1 * 10 ^ (Nat.log 10 (∏ x ∈ S, x) + Nat.log 10 (5 ^ 8)) := by
    rw [hlog, one_mul]
  have hL5 : Nat.log 10 (5 ^ 8) = 5 := Nat.log_eq_of_pow_le_of_lt_pow (by decide) (by decide)
  have hF5 : (390625 : ℕ) = 5 ^ 8 := by decide
  have hP10L : (100000 : ℕ) = 10 ^ Nat.log 10 (5 ^ 8) := by rw [hL5]; decide
  let stepOf := fun (k : ℕ) (st : List ℕ × List ℕ) =>
    let D := 10 ^ k; let M5 := 5 * D
    let m_idx := (k + 2) / 2; let C_num := 99 * 100 ^ (m_idx - 1); let C_den := C_num - 4
    let md := k + 3
    let zK := List.replicate k 0
    let addShift := fun (base shift : List ℕ) (c : ℕ) =>
      List.zipWith (fun a b => a + c * b) base (zK ++ shift)
    let mulPoly := fun (p q : List ℕ) =>
      (List.range (md + 1)).map fun i =>
        ((List.range (i + 1)).map fun j => p.getD j 0 * q.getD (i - j) 0).foldl (· + ·) 0
    let polyOk := fun (p : List ℕ) => p.all (fun c => Nat.ble c 9)
    let canTerm := ((k == 1) && !false) || (Nat.ble 2 k && (k % 2 == 0))
    let short2 : List ℕ := if false then [101, 181] else [101, 131, 151, 181, 191]
    let addWake : ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → List (List ℕ × List ℕ) :=
      Nat.rec (fun _ _ cs cl _ => [(cs, cl)])
        (fun _ ih minC slots cs cl cP =>
          (cs, cl) ::
          if slots == 0 then [] else
          let lim := 9 - cP.getD k 0
          ((List.range (lim + 1 - minC)).flatMap fun idx =>
            let c := minC + idx
            if (k == 1) && false && (c % 2 == 1) then [] else
            let nP := addShift cP cP c
            if polyOk nP then ih c (slots - 1) cs (ins (1 + c * D) cl) nP else []))
    let checkWin := fun (st : List ℕ × List ℕ) =>
      let cs2 := st.1; let cl2 := st.2
      let sn := (cs2.map (fun p => p + 1)).foldl (· * ·) 1
      let sd := (cs2.map (fun p => pow10Log k p)).foldl (· * ·) 1
      let cm1 := cs2.foldl (fun acc p => (acc * ((p + 1) / 2)) % M5) 1
      let cm := cl2.foldl (fun acc v => (acc * ((v + 1) / 2)) % M5) cm1
      let ul_mod := cl2.foldl (fun acc v => (acc * v) % (10 * D)) 1
      let u_pref := rev (k + 1) ul_mod
      let lhs_lo := 390625 * sn * u_pref
      let rhs_lo_base := 1 * 100000 * sd
      let lhs_hi := 390625 * sn * (u_pref + 1) * C_num
      let rhs_hi_base := 1 * 100000 * sd * C_den
      let tgt_d := if false then 1 else 6
      [cm, cm + M5].any fun m_low =>
        (m_low % 10 == tgt_d) &&
        let rm := rev (k + 1) m_low
        Nat.blt lhs_lo ((rm + 1) * rhs_lo_base) &&
        Nat.blt (rm * rhs_hi_base) lhs_hi
    let cs0 := st.1; let cl0 := st.2
    let initP := cs0.foldl (fun acc p => mulPoly acc (digList (md + 1) p)) (digList (md + 1) 1)
    let accA := cl0.foldl (fun acc v =>
      let dv := digList (md + 1) v
      acc.flatMap fun tr =>
        let cs := tr.1; let cl := tr.2.1; let cP := tr.2.2
        let baseP := mulPoly cP dv
        let bTerm :=
          if canTerm then
            let cand := v + D
            if (rev (k + 1) cand == cand) &&
               ((k != 2) || short2.contains cand) &&
               !cs.contains cand then
              let nP := addShift baseP cP 1
              if polyOk nP then [(ins cand cs, cl, nP)] else []
            else []
          else []
        let bCont :=
          (List.range 10).flatMap fun d =>
            if Nat.ble (cP.getD k 0 + d) 9 then
              let nv := v + d * D
              let nP := if d == 0 then baseP else addShift baseP cP d
              if polyOk nP then [(cs, ins nv cl, nP)] else []
            else []
        bTerm ++ bCont) [(cs0, [], initP)]
    let p10k1 := D + 1
    let accB := accA.flatMap fun tr =>
      let cs := tr.1; let cl := tr.2.1; let cP := tr.2.2
      let bAdd :=
        if canTerm && Nat.blt (cs.length + cl.length) 8 && !cs.contains p10k1 then
          let nP := addShift cP cP 1
          if polyOk nP then [(ins p10k1 cs, cl, nP)] else []
        else []
      tr :: bAdd
    let accC := accB.flatMap fun tr =>
      let cs := tr.1; let cl := tr.2.1; let cP := tr.2.2
      addWake (9 - cP.getD k 0) 1 (8 - cs.length - cl.length) cs cl cP
    accC.filter checkWin
  let t0 : List (List ℕ × List ℕ) := [([], [])]
  let t1 : List (List ℕ × List ℕ) := [([], [11, 11, 11, 21]), ([], [11, 11, 31]), ([], [11, 11, 41]), ([], [11, 21, 21]), ([], [11, 41]), ([], [11, 51]), ([], [11, 61]), ([], [21, 31]), ([], [31, 31]), ([], [51]), ([], [71]), ([11], [11, 11]), ([11], [11, 11, 11]), ([11], [11, 11, 21]), ([11], [11, 21]), ([11], [11, 31]), ([11], [21]), ([11], [21, 21]), ([11], [31]), ([11], [41])]
  let t2 : List (List ℕ × List ℕ) := [([], [11, 21, 21, 101]), ([], [11, 21, 121]), ([], [11, 101, 151]), ([], [11, 101, 441]), ([], [11, 251]), ([], [11, 541]), ([], [21, 101, 131]), ([], [21, 331]), ([], [101, 851]), ([], [111, 151]), ([], [121, 131]), ([], [131, 221]), ([], [571]), ([11], [11, 31]), ([11], [11, 31, 101]), ([11], [11, 131]), ([11], [31, 111]), ([101], [11, 51]), ([101], [11, 241]), ([101], [11, 341]), ([101], [21, 131]), ([101], [171]), ([101], [371]), ([101], [651]), ([131], [21]), ([131], [21, 101]), ([131], [121]), ([151], [11])]
  let t3 : List (List ℕ × List ℕ) := [([], [21, 101, 131]), ([], [21, 1011, 1121]), ([], [121, 1011, 1021]), ([], [121, 2131]), ([], [131, 1001, 1121]), ([], [131, 2121]), ([], [1001, 7571]), ([], [1121, 2131]), ([], [9571]), ([101], [11, 3051]), ([101], [1371]), ([151], [11, 1001]), ([151], [1011])]
  let t4 : List (List ℕ × List ℕ) := [([], [21, 101, 10001, 10131]), ([], [21, 101, 10131]), ([], [21, 10101, 10131]), ([], [101, 10021, 10131]), ([], [10001, 69571]), ([], [10001, 89571]), ([], [89571]), ([101], [10001, 51371]), ([101], [51371]), ([101, 10001], [11371]), ([101, 10001], [31371]), ([10001], [49571]), ([17571], [1001])]
  let t5 : List (List ℕ × List ℕ) := [([], [10001, 169571]), ([], [100001, 489571]), ([], [489571]), ([], [689571]), ([101], [251371])]
  let t6 : List (List ℕ × List ℕ) := [([], [100001, 2489571]), ([], [1000001, 5689571]), ([], [1000001, 7689571]), ([], [7689571]), ([], [9689571]), ([101], [1000001, 2251371]), ([101], [4251371]), ([1000001], [8489571])]
  let t7 : List (List ℕ × List ℕ) := [([], [1000001, 15689571]), ([], [10000001, 19689571]), ([], [10000001, 39689571]), ([], [10000001, 47689571]), ([], [10000001, 67689571]), ([], [19689571]), ([], [39689571]), ([], [67689571]), ([], [87689571]), ([101], [1000001, 2251371]), ([101], [54251371]), ([101], [74251371])]
  let t8 : List (List ℕ × List ℕ) := [([], [1000001, 215689571]), ([], [1000001, 415689571]), ([], [10000001, 19689571]), ([], [100000001, 339689571]), ([], [100000001, 787689571]), ([], [100000001, 819689571]), ([], [339689571]), ([], [539689571]), ([], [987689571]), ([101], [474251371]), ([100000001], [139689571]), ([100000001], [419689571]), ([100000001], [587689571]), ([100000001], [619689571])]
  let t9 : List (List ℕ × List ℕ) := [([], [100000001, 2339689571]), ([], [987689571]), ([], [1000000001, 5539689571]), ([], [1000000001, 8339689571]), ([], [5539689571]), ([], [7539689571]), ([100000001], [139689571])]
  let t10 : List (List ℕ × List ℕ) := [([], [1000000001, 25539689571]), ([], [10000000001, 57539689571]), ([], [77539689571]), ([10000000001], [37539689571]), ([10000000001], [65539689571]), ([10000000001], [85539689571])]
  let t11 : List (List ℕ × List ℕ) := [([], [10000000001, 257539689571]), ([], [100000000001, 577539689571]), ([], [100000000001, 777539689571]), ([], [777539689571]), ([], [977539689571]), ([10000000001], [237539689571])]
  let t12 : List (List ℕ × List ℕ) := [([], [10000000001, 2257539689571]), ([], [100000000001, 2777539689571]), ([], [1000000000001, 5977539689571]), ([], [7977539689571]), ([10000000001], [237539689571]), ([1000000000001], [3977539689571]), ([1000000000001], [8777539689571])]
  let t13 : List (List ℕ × List ℕ) := [([], [100000000001, 12777539689571]), ([], [10000000000001, 77977539689571]), ([], [97977539689571]), ([1000000000001], [23977539689571])]
  let t14 : List (List ℕ × List ℕ) := [([], [100000000000001, 897977539689571]), ([100000000000001], [697977539689571])]
  let t15 : List (List ℕ × List ℕ) := []
  have h0 : (insSort (S.filter (fun p => Nat.log 10 p ≤ 0)).toList,
      insSort ((S.filter (fun p => 0 < Nat.log 10 p ∧ p % 10 ^ 1 ≠ 1)).toList.map
        (fun p => p % 10 ^ 1))) ∈ t0 := by
    rw [state_zero insSort rfl hS]; simp [t0]
  have h1 := advance_layer rev (fun _ => rfl) (fun _ _ => rfl) ins (fun _ => rfl) (fun _ _ _ => rfl) insSort rfl (fun _ _ => rfl) digList (fun _ => rfl) (fun _ _ => rfl) pow10Log (fun _ => rfl) (fun _ _ => rfl) hcard (by decide : 1 ≤ 1) hS hPal hmPal (by simpa using hpar) hscale hF5 hP10L (stepOf 1) rfl t0 t1 h0 (by unfold stepOf rev ins digList pow10Log t0 t1; decide +kernel)
  have h2 := advance_layer rev (fun _ => rfl) (fun _ _ => rfl) ins (fun _ => rfl) (fun _ _ _ => rfl) insSort rfl (fun _ _ => rfl) digList (fun _ => rfl) (fun _ _ => rfl) pow10Log (fun _ => rfl) (fun _ _ => rfl) hcard (by decide : 1 ≤ 2) hS hPal hmPal (by simpa using hpar) hscale hF5 hP10L (stepOf 2) rfl t1 t2 h1 (by unfold stepOf rev ins digList pow10Log t1 t2; decide +kernel)
  have h3 := advance_layer rev (fun _ => rfl) (fun _ _ => rfl) ins (fun _ => rfl) (fun _ _ _ => rfl) insSort rfl (fun _ _ => rfl) digList (fun _ => rfl) (fun _ _ => rfl) pow10Log (fun _ => rfl) (fun _ _ => rfl) hcard (by decide : 1 ≤ 3) hS hPal hmPal (by simpa using hpar) hscale hF5 hP10L (stepOf 3) rfl t2 t3 h2 (by unfold stepOf rev ins digList pow10Log t2 t3; decide +kernel)
  have h4 := advance_layer rev (fun _ => rfl) (fun _ _ => rfl) ins (fun _ => rfl) (fun _ _ _ => rfl) insSort rfl (fun _ _ => rfl) digList (fun _ => rfl) (fun _ _ => rfl) pow10Log (fun _ => rfl) (fun _ _ => rfl) hcard (by decide : 1 ≤ 4) hS hPal hmPal (by simpa using hpar) hscale hF5 hP10L (stepOf 4) rfl t3 t4 h3 (by unfold stepOf rev ins digList pow10Log t3 t4; decide +kernel)
  have h5 := advance_layer rev (fun _ => rfl) (fun _ _ => rfl) ins (fun _ => rfl) (fun _ _ _ => rfl) insSort rfl (fun _ _ => rfl) digList (fun _ => rfl) (fun _ _ => rfl) pow10Log (fun _ => rfl) (fun _ _ => rfl) hcard (by decide : 1 ≤ 5) hS hPal hmPal (by simpa using hpar) hscale hF5 hP10L (stepOf 5) rfl t4 t5 h4 (by unfold stepOf rev ins digList pow10Log t4 t5; decide +kernel)
  have h6 := advance_layer rev (fun _ => rfl) (fun _ _ => rfl) ins (fun _ => rfl) (fun _ _ _ => rfl) insSort rfl (fun _ _ => rfl) digList (fun _ => rfl) (fun _ _ => rfl) pow10Log (fun _ => rfl) (fun _ _ => rfl) hcard (by decide : 1 ≤ 6) hS hPal hmPal (by simpa using hpar) hscale hF5 hP10L (stepOf 6) rfl t5 t6 h5 (by unfold stepOf rev ins digList pow10Log t5 t6; decide +kernel)
  have h7 := advance_layer rev (fun _ => rfl) (fun _ _ => rfl) ins (fun _ => rfl) (fun _ _ _ => rfl) insSort rfl (fun _ _ => rfl) digList (fun _ => rfl) (fun _ _ => rfl) pow10Log (fun _ => rfl) (fun _ _ => rfl) hcard (by decide : 1 ≤ 7) hS hPal hmPal (by simpa using hpar) hscale hF5 hP10L (stepOf 7) rfl t6 t7 h6 (by unfold stepOf rev ins digList pow10Log t6 t7; decide +kernel)
  have h8 := advance_layer rev (fun _ => rfl) (fun _ _ => rfl) ins (fun _ => rfl) (fun _ _ _ => rfl) insSort rfl (fun _ _ => rfl) digList (fun _ => rfl) (fun _ _ => rfl) pow10Log (fun _ => rfl) (fun _ _ => rfl) hcard (by decide : 1 ≤ 8) hS hPal hmPal (by simpa using hpar) hscale hF5 hP10L (stepOf 8) rfl t7 t8 h7 (by unfold stepOf rev ins digList pow10Log t7 t8; decide +kernel)
  have h9 := advance_layer rev (fun _ => rfl) (fun _ _ => rfl) ins (fun _ => rfl) (fun _ _ _ => rfl) insSort rfl (fun _ _ => rfl) digList (fun _ => rfl) (fun _ _ => rfl) pow10Log (fun _ => rfl) (fun _ _ => rfl) hcard (by decide : 1 ≤ 9) hS hPal hmPal (by simpa using hpar) hscale hF5 hP10L (stepOf 9) rfl t8 t9 h8 (by unfold stepOf rev ins digList pow10Log t8 t9; decide +kernel)
  have h10 := advance_layer rev (fun _ => rfl) (fun _ _ => rfl) ins (fun _ => rfl) (fun _ _ _ => rfl) insSort rfl (fun _ _ => rfl) digList (fun _ => rfl) (fun _ _ => rfl) pow10Log (fun _ => rfl) (fun _ _ => rfl) hcard (by decide : 1 ≤ 10) hS hPal hmPal (by simpa using hpar) hscale hF5 hP10L (stepOf 10) rfl t9 t10 h9 (by unfold stepOf rev ins digList pow10Log t9 t10; decide +kernel)
  have h11 := advance_layer rev (fun _ => rfl) (fun _ _ => rfl) ins (fun _ => rfl) (fun _ _ _ => rfl) insSort rfl (fun _ _ => rfl) digList (fun _ => rfl) (fun _ _ => rfl) pow10Log (fun _ => rfl) (fun _ _ => rfl) hcard (by decide : 1 ≤ 11) hS hPal hmPal (by simpa using hpar) hscale hF5 hP10L (stepOf 11) rfl t10 t11 h10 (by unfold stepOf rev ins digList pow10Log t10 t11; decide +kernel)
  have h12 := advance_layer rev (fun _ => rfl) (fun _ _ => rfl) ins (fun _ => rfl) (fun _ _ _ => rfl) insSort rfl (fun _ _ => rfl) digList (fun _ => rfl) (fun _ _ => rfl) pow10Log (fun _ => rfl) (fun _ _ => rfl) hcard (by decide : 1 ≤ 12) hS hPal hmPal (by simpa using hpar) hscale hF5 hP10L (stepOf 12) rfl t11 t12 h11 (by unfold stepOf rev ins digList pow10Log t11 t12; decide +kernel)
  have h13 := advance_layer rev (fun _ => rfl) (fun _ _ => rfl) ins (fun _ => rfl) (fun _ _ _ => rfl) insSort rfl (fun _ _ => rfl) digList (fun _ => rfl) (fun _ _ => rfl) pow10Log (fun _ => rfl) (fun _ _ => rfl) hcard (by decide : 1 ≤ 13) hS hPal hmPal (by simpa using hpar) hscale hF5 hP10L (stepOf 13) rfl t12 t13 h12 (by unfold stepOf rev ins digList pow10Log t12 t13; decide +kernel)
  have h14 := advance_layer rev (fun _ => rfl) (fun _ _ => rfl) ins (fun _ => rfl) (fun _ _ _ => rfl) insSort rfl (fun _ _ => rfl) digList (fun _ => rfl) (fun _ _ => rfl) pow10Log (fun _ => rfl) (fun _ _ => rfl) hcard (by decide : 1 ≤ 14) hS hPal hmPal (by simpa using hpar) hscale hF5 hP10L (stepOf 14) rfl t13 t14 h13 (by unfold stepOf rev ins digList pow10Log t13 t14; decide +kernel)
  have h15 := advance_layer rev (fun _ => rfl) (fun _ _ => rfl) ins (fun _ => rfl) (fun _ _ _ => rfl) insSort rfl (fun _ _ => rfl) digList (fun _ => rfl) (fun _ _ => rfl) pow10Log (fun _ => rfl) (fun _ _ => rfl) hcard (by decide : 1 ≤ 15) hS hPal hmPal (by simpa using hpar) hscale hF5 hP10L (stepOf 15) rfl t14 t15 h14 (by unfold stepOf rev ins digList pow10Log t14 t15; decide +kernel)
  exact List.not_mem_nil h15

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private lemma no_r13 {S : Finset ℕ} (hcard : S.card = 13)
    (hS : ∀ x ∈ S, Nat.Prime x ∧ x % 10 = 1)
    (hPal : ∀ d ∈ (∏ x ∈ S, x).divisors, Pal d)
    (hmPal : Pal (∏ x ∈ S, (x + 1) / 2))
    (hpar : (∏ x ∈ S, (x + 1) / 2) % 2 = 1)
    (hlog : Nat.log 10 (∏ x ∈ S, (x + 1) / 2) + 13 = Nat.log 10 (∏ x ∈ S, x) + Nat.log 10 (5 ^ 13)) : False := by
  let rev := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) (fun h f n => n % 10 * 10 ^ h + f (n / 10))
  let ins : ℕ → List ℕ → List ℕ := fun x => List.rec [x] (fun y ys ih => if Nat.ble x y then x :: y :: ys else y :: ih)
  let insSort : List ℕ → List ℕ := List.rec [] (fun x _ ih => ins x ih)
  let digList := Nat.rec (motive := fun _ => ℕ → List ℕ) (fun _ => []) (fun _ f n => (n % 10) :: f (n / 10))
  let pow10Log := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1) (fun _ f n => if Nat.blt n 10 then 1 else 10 * f (n / 10))
  have hscale : 10 ^ (Nat.log 10 (∏ x ∈ S, (x + 1) / 2) + 13) = 1 * 10 ^ (Nat.log 10 (∏ x ∈ S, x) + Nat.log 10 (5 ^ 13)) := by
    rw [hlog, one_mul]
  have hL5 : Nat.log 10 (5 ^ 13) = 9 := Nat.log_eq_of_pow_le_of_lt_pow (by decide) (by decide)
  have hF5 : (1220703125 : ℕ) = 5 ^ 13 := by decide
  have hP10L : (1000000000 : ℕ) = 10 ^ Nat.log 10 (5 ^ 13) := by rw [hL5]; decide
  let stepOf := fun (k : ℕ) (st : List ℕ × List ℕ) =>
    let D := 10 ^ k; let M5 := 5 * D
    let m_idx := (k + 2) / 2; let C_num := 99 * 100 ^ (m_idx - 1); let C_den := C_num - 4
    let md := k + 3
    let zK := List.replicate k 0
    let addShift := fun (base shift : List ℕ) (c : ℕ) =>
      List.zipWith (fun a b => a + c * b) base (zK ++ shift)
    let mulPoly := fun (p q : List ℕ) =>
      (List.range (md + 1)).map fun i =>
        ((List.range (i + 1)).map fun j => p.getD j 0 * q.getD (i - j) 0).foldl (· + ·) 0
    let polyOk := fun (p : List ℕ) => p.all (fun c => Nat.ble c 9)
    let canTerm := ((k == 1) && !true) || (Nat.ble 2 k && (k % 2 == 0))
    let short2 : List ℕ := if true then [101, 181] else [101, 131, 151, 181, 191]
    let addWake : ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → List (List ℕ × List ℕ) :=
      Nat.rec (fun _ _ cs cl _ => [(cs, cl)])
        (fun _ ih minC slots cs cl cP =>
          (cs, cl) ::
          if slots == 0 then [] else
          let lim := 9 - cP.getD k 0
          ((List.range (lim + 1 - minC)).flatMap fun idx =>
            let c := minC + idx
            if (k == 1) && true && (c % 2 == 1) then [] else
            let nP := addShift cP cP c
            if polyOk nP then ih c (slots - 1) cs (ins (1 + c * D) cl) nP else []))
    let checkWin := fun (st : List ℕ × List ℕ) =>
      let cs2 := st.1; let cl2 := st.2
      let sn := (cs2.map (fun p => p + 1)).foldl (· * ·) 1
      let sd := (cs2.map (fun p => pow10Log k p)).foldl (· * ·) 1
      let cm1 := cs2.foldl (fun acc p => (acc * ((p + 1) / 2)) % M5) 1
      let cm := cl2.foldl (fun acc v => (acc * ((v + 1) / 2)) % M5) cm1
      let ul_mod := cl2.foldl (fun acc v => (acc * v) % (10 * D)) 1
      let u_pref := rev (k + 1) ul_mod
      let lhs_lo := 1220703125 * sn * u_pref
      let rhs_lo_base := 1 * 1000000000 * sd
      let lhs_hi := 1220703125 * sn * (u_pref + 1) * C_num
      let rhs_hi_base := 1 * 1000000000 * sd * C_den
      let tgt_d := if true then 1 else 6
      [cm, cm + M5].any fun m_low =>
        (m_low % 10 == tgt_d) &&
        let rm := rev (k + 1) m_low
        Nat.blt lhs_lo ((rm + 1) * rhs_lo_base) &&
        Nat.blt (rm * rhs_hi_base) lhs_hi
    let cs0 := st.1; let cl0 := st.2
    let initP := cs0.foldl (fun acc p => mulPoly acc (digList (md + 1) p)) (digList (md + 1) 1)
    let accA := cl0.foldl (fun acc v =>
      let dv := digList (md + 1) v
      acc.flatMap fun tr =>
        let cs := tr.1; let cl := tr.2.1; let cP := tr.2.2
        let baseP := mulPoly cP dv
        let bTerm :=
          if canTerm then
            let cand := v + D
            if (rev (k + 1) cand == cand) &&
               ((k != 2) || short2.contains cand) &&
               !cs.contains cand then
              let nP := addShift baseP cP 1
              if polyOk nP then [(ins cand cs, cl, nP)] else []
            else []
          else []
        let bCont :=
          (List.range 10).flatMap fun d =>
            if Nat.ble (cP.getD k 0 + d) 9 then
              let nv := v + d * D
              let nP := if d == 0 then baseP else addShift baseP cP d
              if polyOk nP then [(cs, ins nv cl, nP)] else []
            else []
        bTerm ++ bCont) [(cs0, [], initP)]
    let p10k1 := D + 1
    let accB := accA.flatMap fun tr =>
      let cs := tr.1; let cl := tr.2.1; let cP := tr.2.2
      let bAdd :=
        if canTerm && Nat.blt (cs.length + cl.length) 13 && !cs.contains p10k1 then
          let nP := addShift cP cP 1
          if polyOk nP then [(ins p10k1 cs, cl, nP)] else []
        else []
      tr :: bAdd
    let accC := accB.flatMap fun tr =>
      let cs := tr.1; let cl := tr.2.1; let cP := tr.2.2
      addWake (9 - cP.getD k 0) 1 (13 - cs.length - cl.length) cs cl cP
    accC.filter checkWin
  let t0 : List (List ℕ × List ℕ) := [([], [])]
  let t1 : List (List ℕ × List ℕ) := [([], [21]), ([], [21, 21]), ([], [41])]
  let t2 : List (List ℕ × List ℕ) := [([], [101, 101, 341]), ([], [101, 441]), ([], [201, 341]), ([], [541]), ([101], [41]), ([101], [101, 141]), ([101], [241])]
  let t3 : List (List ℕ × List ℕ) := [([], [101, 101, 341]), ([], [101, 441, 1001]), ([], [101, 1441]), ([], [441, 1101]), ([], [1001, 4541]), ([], [1001, 6541]), ([], [5541]), ([], [7541])]
  let t4 : List (List ℕ × List ℕ) := [([], [101, 10001, 11441]), ([], [101, 21441]), ([], [1001, 10001, 34541]), ([], [1001, 44541]), ([], [1441, 10001, 10101]), ([], [1441, 20101]), ([], [10101, 11441]), ([], [11001, 34541]), ([10001], [65541]), ([10001], [85541]), ([10001, 14541], [1001])]
  let t5 : List (List ℕ × List ℕ) := [([], [101, 10001, 311441]), ([], [101, 100001, 221441]), ([], [101, 100001, 421441]), ([], [101, 321441]), ([], [101, 521441]), ([], [10101, 11441]), ([], [10101, 100001, 111441]), ([], [10101, 211441]), ([], [100101, 221441]), ([], [100101, 421441]), ([], [110101, 111441])]
  let t6 : List (List ℕ × List ℕ) := [([], [101, 100001, 2221441]), ([], [10101, 211441, 1000001]), ([], [10101, 1211441]), ([], [100101, 1221441]), ([], [211441, 1010101]), ([1000001], [101, 3321441]), ([1010101], [2011441])]
  let t7 : List (List ℕ × List ℕ) := [([], [10101, 211441, 1000001]), ([], [10101, 41211441]), ([], [10101, 61211441]), ([], [211441, 1010101, 10000001]), ([], [211441, 11010101]), ([], [1010101, 10211441]), ([], [10010101, 31211441])]
  let t8 : List (List ℕ × List ℕ) := [([], [10010101, 231211441])]
  let t9 : List (List ℕ × List ℕ) := []
  have h0 : (insSort (S.filter (fun p => Nat.log 10 p ≤ 0)).toList,
      insSort ((S.filter (fun p => 0 < Nat.log 10 p ∧ p % 10 ^ 1 ≠ 1)).toList.map
        (fun p => p % 10 ^ 1))) ∈ t0 := by
    rw [state_zero insSort rfl hS]; simp [t0]
  have h1 := advance_layer rev (fun _ => rfl) (fun _ _ => rfl) ins (fun _ => rfl) (fun _ _ _ => rfl) insSort rfl (fun _ _ => rfl) digList (fun _ => rfl) (fun _ _ => rfl) pow10Log (fun _ => rfl) (fun _ _ => rfl) hcard (by decide : 1 ≤ 1) hS hPal hmPal (by simpa using hpar) hscale hF5 hP10L (stepOf 1) rfl t0 t1 h0 (by unfold stepOf rev ins digList pow10Log t0 t1; decide +kernel)
  have h2 := advance_layer rev (fun _ => rfl) (fun _ _ => rfl) ins (fun _ => rfl) (fun _ _ _ => rfl) insSort rfl (fun _ _ => rfl) digList (fun _ => rfl) (fun _ _ => rfl) pow10Log (fun _ => rfl) (fun _ _ => rfl) hcard (by decide : 1 ≤ 2) hS hPal hmPal (by simpa using hpar) hscale hF5 hP10L (stepOf 2) rfl t1 t2 h1 (by unfold stepOf rev ins digList pow10Log t1 t2; decide +kernel)
  have h3 := advance_layer rev (fun _ => rfl) (fun _ _ => rfl) ins (fun _ => rfl) (fun _ _ _ => rfl) insSort rfl (fun _ _ => rfl) digList (fun _ => rfl) (fun _ _ => rfl) pow10Log (fun _ => rfl) (fun _ _ => rfl) hcard (by decide : 1 ≤ 3) hS hPal hmPal (by simpa using hpar) hscale hF5 hP10L (stepOf 3) rfl t2 t3 h2 (by unfold stepOf rev ins digList pow10Log t2 t3; decide +kernel)
  have h4 := advance_layer rev (fun _ => rfl) (fun _ _ => rfl) ins (fun _ => rfl) (fun _ _ _ => rfl) insSort rfl (fun _ _ => rfl) digList (fun _ => rfl) (fun _ _ => rfl) pow10Log (fun _ => rfl) (fun _ _ => rfl) hcard (by decide : 1 ≤ 4) hS hPal hmPal (by simpa using hpar) hscale hF5 hP10L (stepOf 4) rfl t3 t4 h3 (by unfold stepOf rev ins digList pow10Log t3 t4; decide +kernel)
  have h5 := advance_layer rev (fun _ => rfl) (fun _ _ => rfl) ins (fun _ => rfl) (fun _ _ _ => rfl) insSort rfl (fun _ _ => rfl) digList (fun _ => rfl) (fun _ _ => rfl) pow10Log (fun _ => rfl) (fun _ _ => rfl) hcard (by decide : 1 ≤ 5) hS hPal hmPal (by simpa using hpar) hscale hF5 hP10L (stepOf 5) rfl t4 t5 h4 (by unfold stepOf rev ins digList pow10Log t4 t5; decide +kernel)
  have h6 := advance_layer rev (fun _ => rfl) (fun _ _ => rfl) ins (fun _ => rfl) (fun _ _ _ => rfl) insSort rfl (fun _ _ => rfl) digList (fun _ => rfl) (fun _ _ => rfl) pow10Log (fun _ => rfl) (fun _ _ => rfl) hcard (by decide : 1 ≤ 6) hS hPal hmPal (by simpa using hpar) hscale hF5 hP10L (stepOf 6) rfl t5 t6 h5 (by unfold stepOf rev ins digList pow10Log t5 t6; decide +kernel)
  have h7 := advance_layer rev (fun _ => rfl) (fun _ _ => rfl) ins (fun _ => rfl) (fun _ _ _ => rfl) insSort rfl (fun _ _ => rfl) digList (fun _ => rfl) (fun _ _ => rfl) pow10Log (fun _ => rfl) (fun _ _ => rfl) hcard (by decide : 1 ≤ 7) hS hPal hmPal (by simpa using hpar) hscale hF5 hP10L (stepOf 7) rfl t6 t7 h6 (by unfold stepOf rev ins digList pow10Log t6 t7; decide +kernel)
  have h8 := advance_layer rev (fun _ => rfl) (fun _ _ => rfl) ins (fun _ => rfl) (fun _ _ _ => rfl) insSort rfl (fun _ _ => rfl) digList (fun _ => rfl) (fun _ _ => rfl) pow10Log (fun _ => rfl) (fun _ _ => rfl) hcard (by decide : 1 ≤ 8) hS hPal hmPal (by simpa using hpar) hscale hF5 hP10L (stepOf 8) rfl t7 t8 h7 (by unfold stepOf rev ins digList pow10Log t7 t8; decide +kernel)
  have h9 := advance_layer rev (fun _ => rfl) (fun _ _ => rfl) ins (fun _ => rfl) (fun _ _ _ => rfl) insSort rfl (fun _ _ => rfl) digList (fun _ => rfl) (fun _ _ => rfl) pow10Log (fun _ => rfl) (fun _ _ => rfl) hcard (by decide : 1 ≤ 9) hS hPal hmPal (by simpa using hpar) hscale hF5 hP10L (stepOf 9) rfl t8 t9 h8 (by unfold stepOf rev ins digList pow10Log t8 t9; decide +kernel)
  exact List.not_mem_nil h9

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private lemma no_r16 {S : Finset ℕ} (hcard : S.card = 16)
    (hS : ∀ x ∈ S, Nat.Prime x ∧ x % 10 = 1)
    (hPal : ∀ d ∈ (∏ x ∈ S, x).divisors, Pal d)
    (hmPal : Pal (∏ x ∈ S, (x + 1) / 2))
    (hpar : (∏ x ∈ S, (x + 1) / 2) % 2 = 1)
    (hlog : Nat.log 10 (∏ x ∈ S, (x + 1) / 2) + 16 = Nat.log 10 (∏ x ∈ S, x) + Nat.log 10 (5 ^ 16)) : False := by
  let rev := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) (fun h f n => n % 10 * 10 ^ h + f (n / 10))
  let ins : ℕ → List ℕ → List ℕ := fun x => List.rec [x] (fun y ys ih => if Nat.ble x y then x :: y :: ys else y :: ih)
  let insSort : List ℕ → List ℕ := List.rec [] (fun x _ ih => ins x ih)
  let digList := Nat.rec (motive := fun _ => ℕ → List ℕ) (fun _ => []) (fun _ f n => (n % 10) :: f (n / 10))
  let pow10Log := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1) (fun _ f n => if Nat.blt n 10 then 1 else 10 * f (n / 10))
  have hscale : 10 ^ (Nat.log 10 (∏ x ∈ S, (x + 1) / 2) + 16) = 1 * 10 ^ (Nat.log 10 (∏ x ∈ S, x) + Nat.log 10 (5 ^ 16)) := by
    rw [hlog, one_mul]
  have hL5 : Nat.log 10 (5 ^ 16) = 11 := Nat.log_eq_of_pow_le_of_lt_pow (by decide) (by decide)
  have hF5 : (152587890625 : ℕ) = 5 ^ 16 := by decide
  have hP10L : (100000000000 : ℕ) = 10 ^ Nat.log 10 (5 ^ 16) := by rw [hL5]; decide
  let stepOf := fun (k : ℕ) (st : List ℕ × List ℕ) =>
    let D := 10 ^ k; let M5 := 5 * D
    let m_idx := (k + 2) / 2; let C_num := 99 * 100 ^ (m_idx - 1); let C_den := C_num - 4
    let md := k + 3
    let zK := List.replicate k 0
    let addShift := fun (base shift : List ℕ) (c : ℕ) =>
      List.zipWith (fun a b => a + c * b) base (zK ++ shift)
    let mulPoly := fun (p q : List ℕ) =>
      (List.range (md + 1)).map fun i =>
        ((List.range (i + 1)).map fun j => p.getD j 0 * q.getD (i - j) 0).foldl (· + ·) 0
    let polyOk := fun (p : List ℕ) => p.all (fun c => Nat.ble c 9)
    let canTerm := ((k == 1) && !true) || (Nat.ble 2 k && (k % 2 == 0))
    let short2 : List ℕ := if true then [101, 181] else [101, 131, 151, 181, 191]
    let addWake : ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → List (List ℕ × List ℕ) :=
      Nat.rec (fun _ _ cs cl _ => [(cs, cl)])
        (fun _ ih minC slots cs cl cP =>
          (cs, cl) ::
          if slots == 0 then [] else
          let lim := 9 - cP.getD k 0
          ((List.range (lim + 1 - minC)).flatMap fun idx =>
            let c := minC + idx
            if (k == 1) && true && (c % 2 == 1) then [] else
            let nP := addShift cP cP c
            if polyOk nP then ih c (slots - 1) cs (ins (1 + c * D) cl) nP else []))
    let checkWin := fun (st : List ℕ × List ℕ) =>
      let cs2 := st.1; let cl2 := st.2
      let sn := (cs2.map (fun p => p + 1)).foldl (· * ·) 1
      let sd := (cs2.map (fun p => pow10Log k p)).foldl (· * ·) 1
      let cm1 := cs2.foldl (fun acc p => (acc * ((p + 1) / 2)) % M5) 1
      let cm := cl2.foldl (fun acc v => (acc * ((v + 1) / 2)) % M5) cm1
      let ul_mod := cl2.foldl (fun acc v => (acc * v) % (10 * D)) 1
      let u_pref := rev (k + 1) ul_mod
      let lhs_lo := 152587890625 * sn * u_pref
      let rhs_lo_base := 1 * 100000000000 * sd
      let lhs_hi := 152587890625 * sn * (u_pref + 1) * C_num
      let rhs_hi_base := 1 * 100000000000 * sd * C_den
      let tgt_d := if true then 1 else 6
      [cm, cm + M5].any fun m_low =>
        (m_low % 10 == tgt_d) &&
        let rm := rev (k + 1) m_low
        Nat.blt lhs_lo ((rm + 1) * rhs_lo_base) &&
        Nat.blt (rm * rhs_hi_base) lhs_hi
    let cs0 := st.1; let cl0 := st.2
    let initP := cs0.foldl (fun acc p => mulPoly acc (digList (md + 1) p)) (digList (md + 1) 1)
    let accA := cl0.foldl (fun acc v =>
      let dv := digList (md + 1) v
      acc.flatMap fun tr =>
        let cs := tr.1; let cl := tr.2.1; let cP := tr.2.2
        let baseP := mulPoly cP dv
        let bTerm :=
          if canTerm then
            let cand := v + D
            if (rev (k + 1) cand == cand) &&
               ((k != 2) || short2.contains cand) &&
               !cs.contains cand then
              let nP := addShift baseP cP 1
              if polyOk nP then [(ins cand cs, cl, nP)] else []
            else []
          else []
        let bCont :=
          (List.range 10).flatMap fun d =>
            if Nat.ble (cP.getD k 0 + d) 9 then
              let nv := v + d * D
              let nP := if d == 0 then baseP else addShift baseP cP d
              if polyOk nP then [(cs, ins nv cl, nP)] else []
            else []
        bTerm ++ bCont) [(cs0, [], initP)]
    let p10k1 := D + 1
    let accB := accA.flatMap fun tr =>
      let cs := tr.1; let cl := tr.2.1; let cP := tr.2.2
      let bAdd :=
        if canTerm && Nat.blt (cs.length + cl.length) 16 && !cs.contains p10k1 then
          let nP := addShift cP cP 1
          if polyOk nP then [(ins p10k1 cs, cl, nP)] else []
        else []
      tr :: bAdd
    let accC := accB.flatMap fun tr =>
      let cs := tr.1; let cl := tr.2.1; let cP := tr.2.2
      addWake (9 - cP.getD k 0) 1 (16 - cs.length - cl.length) cs cl cP
    accC.filter checkWin
  let t0 : List (List ℕ × List ℕ) := [([], [])]
  let t1 : List (List ℕ × List ℕ) := [([], [])]
  let t2 : List (List ℕ × List ℕ) := [([], [101]), ([101], [])]
  let t3 : List (List ℕ × List ℕ) := [([], [101, 1001, 6001]), ([], [101, 1001, 8001]), ([], [101, 7001]), ([], [101, 9001]), ([], [1001, 6101]), ([], [1001, 8101]), ([], [1101, 6001]), ([], [1101, 8001]), ([], [7101]), ([], [9101])]
  let t4 : List (List ℕ × List ℕ) := [([], [101, 10001, 87001]), ([], [101, 97001]), ([], [1001, 96101]), ([], [10101, 87001]), ([10001], [101, 67001]), ([10101], [47001]), ([10101], [67001])]
  let t5 : List (List ℕ × List ℕ) := [([], [1001, 396101]), ([], [1001, 596101]), ([10101], [67001]), ([10101], [267001])]
  let t6 : List (List ℕ × List ℕ) := [([1000001], [1001, 2396101]), ([1001001], [2396101])]
  let t7 : List (List ℕ × List ℕ) := []
  have h0 : (insSort (S.filter (fun p => Nat.log 10 p ≤ 0)).toList,
      insSort ((S.filter (fun p => 0 < Nat.log 10 p ∧ p % 10 ^ 1 ≠ 1)).toList.map
        (fun p => p % 10 ^ 1))) ∈ t0 := by
    rw [state_zero insSort rfl hS]; simp [t0]
  have h1 := advance_layer rev (fun _ => rfl) (fun _ _ => rfl) ins (fun _ => rfl) (fun _ _ _ => rfl) insSort rfl (fun _ _ => rfl) digList (fun _ => rfl) (fun _ _ => rfl) pow10Log (fun _ => rfl) (fun _ _ => rfl) hcard (by decide : 1 ≤ 1) hS hPal hmPal (by simpa using hpar) hscale hF5 hP10L (stepOf 1) rfl t0 t1 h0 (by unfold stepOf rev ins digList pow10Log t0 t1; decide +kernel)
  have h2 := advance_layer rev (fun _ => rfl) (fun _ _ => rfl) ins (fun _ => rfl) (fun _ _ _ => rfl) insSort rfl (fun _ _ => rfl) digList (fun _ => rfl) (fun _ _ => rfl) pow10Log (fun _ => rfl) (fun _ _ => rfl) hcard (by decide : 1 ≤ 2) hS hPal hmPal (by simpa using hpar) hscale hF5 hP10L (stepOf 2) rfl t1 t2 h1 (by unfold stepOf rev ins digList pow10Log t1 t2; decide +kernel)
  have h3 := advance_layer rev (fun _ => rfl) (fun _ _ => rfl) ins (fun _ => rfl) (fun _ _ _ => rfl) insSort rfl (fun _ _ => rfl) digList (fun _ => rfl) (fun _ _ => rfl) pow10Log (fun _ => rfl) (fun _ _ => rfl) hcard (by decide : 1 ≤ 3) hS hPal hmPal (by simpa using hpar) hscale hF5 hP10L (stepOf 3) rfl t2 t3 h2 (by unfold stepOf rev ins digList pow10Log t2 t3; decide +kernel)
  have h4 := advance_layer rev (fun _ => rfl) (fun _ _ => rfl) ins (fun _ => rfl) (fun _ _ _ => rfl) insSort rfl (fun _ _ => rfl) digList (fun _ => rfl) (fun _ _ => rfl) pow10Log (fun _ => rfl) (fun _ _ => rfl) hcard (by decide : 1 ≤ 4) hS hPal hmPal (by simpa using hpar) hscale hF5 hP10L (stepOf 4) rfl t3 t4 h3 (by unfold stepOf rev ins digList pow10Log t3 t4; decide +kernel)
  have h5 := advance_layer rev (fun _ => rfl) (fun _ _ => rfl) ins (fun _ => rfl) (fun _ _ _ => rfl) insSort rfl (fun _ _ => rfl) digList (fun _ => rfl) (fun _ _ => rfl) pow10Log (fun _ => rfl) (fun _ _ => rfl) hcard (by decide : 1 ≤ 5) hS hPal hmPal (by simpa using hpar) hscale hF5 hP10L (stepOf 5) rfl t4 t5 h4 (by unfold stepOf rev ins digList pow10Log t4 t5; decide +kernel)
  have h6 := advance_layer rev (fun _ => rfl) (fun _ _ => rfl) ins (fun _ => rfl) (fun _ _ _ => rfl) insSort rfl (fun _ _ => rfl) digList (fun _ => rfl) (fun _ _ => rfl) pow10Log (fun _ => rfl) (fun _ _ => rfl) hcard (by decide : 1 ≤ 6) hS hPal hmPal (by simpa using hpar) hscale hF5 hP10L (stepOf 6) rfl t5 t6 h5 (by unfold stepOf rev ins digList pow10Log t5 t6; decide +kernel)
  have h7 := advance_layer rev (fun _ => rfl) (fun _ _ => rfl) ins (fun _ => rfl) (fun _ _ _ => rfl) insSort rfl (fun _ _ => rfl) digList (fun _ => rfl) (fun _ _ => rfl) pow10Log (fun _ => rfl) (fun _ _ => rfl) hcard (by decide : 1 ≤ 7) hS hPal hmPal (by simpa using hpar) hscale hF5 hP10L (stepOf 7) rfl t6 t7 h6 (by unfold stepOf rev ins digList pow10Log t6 t7; decide +kernel)
  exact List.not_mem_nil h7

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private lemma no_r17 {S : Finset ℕ} (hcard : S.card = 17)
    (hS : ∀ x ∈ S, Nat.Prime x ∧ x % 10 = 1)
    (hPal : ∀ d ∈ (∏ x ∈ S, x).divisors, Pal d)
    (hmPal : Pal (∏ x ∈ S, (x + 1) / 2))
    (hpar : (∏ x ∈ S, (x + 1) / 2) % 2 = 1)
    (hlog : Nat.log 10 (∏ x ∈ S, (x + 1) / 2) + 17 = Nat.log 10 (∏ x ∈ S, x) + Nat.log 10 (5 ^ 17) + 1) : False := by
  let rev := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) (fun h f n => n % 10 * 10 ^ h + f (n / 10))
  let ins : ℕ → List ℕ → List ℕ := fun x => List.rec [x] (fun y ys ih => if Nat.ble x y then x :: y :: ys else y :: ih)
  let insSort : List ℕ → List ℕ := List.rec [] (fun x _ ih => ins x ih)
  let digList := Nat.rec (motive := fun _ => ℕ → List ℕ) (fun _ => []) (fun _ f n => (n % 10) :: f (n / 10))
  let pow10Log := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1) (fun _ f n => if Nat.blt n 10 then 1 else 10 * f (n / 10))
  have hscale : 10 ^ (Nat.log 10 (∏ x ∈ S, (x + 1) / 2) + 17) = 10 * 10 ^ (Nat.log 10 (∏ x ∈ S, x) + Nat.log 10 (5 ^ 17)) := by
    rw [hlog, pow_succ']
  have hL5 : Nat.log 10 (5 ^ 17) = 11 := Nat.log_eq_of_pow_le_of_lt_pow (by decide) (by decide)
  have hF5 : (762939453125 : ℕ) = 5 ^ 17 := by decide
  have hP10L : (100000000000 : ℕ) = 10 ^ Nat.log 10 (5 ^ 17) := by rw [hL5]; decide
  let stepOf := fun (k : ℕ) (st : List ℕ × List ℕ) =>
    let D := 10 ^ k; let M5 := 5 * D
    let m_idx := (k + 2) / 2; let C_num := 99 * 100 ^ (m_idx - 1); let C_den := C_num - 4
    let md := k + 3
    let zK := List.replicate k 0
    let addShift := fun (base shift : List ℕ) (c : ℕ) =>
      List.zipWith (fun a b => a + c * b) base (zK ++ shift)
    let mulPoly := fun (p q : List ℕ) =>
      (List.range (md + 1)).map fun i =>
        ((List.range (i + 1)).map fun j => p.getD j 0 * q.getD (i - j) 0).foldl (· + ·) 0
    let polyOk := fun (p : List ℕ) => p.all (fun c => Nat.ble c 9)
    let canTerm := ((k == 1) && !true) || (Nat.ble 2 k && (k % 2 == 0))
    let short2 : List ℕ := if true then [101, 181] else [101, 131, 151, 181, 191]
    let addWake : ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → List (List ℕ × List ℕ) :=
      Nat.rec (fun _ _ cs cl _ => [(cs, cl)])
        (fun _ ih minC slots cs cl cP =>
          (cs, cl) ::
          if slots == 0 then [] else
          let lim := 9 - cP.getD k 0
          ((List.range (lim + 1 - minC)).flatMap fun idx =>
            let c := minC + idx
            if (k == 1) && true && (c % 2 == 1) then [] else
            let nP := addShift cP cP c
            if polyOk nP then ih c (slots - 1) cs (ins (1 + c * D) cl) nP else []))
    let checkWin := fun (st : List ℕ × List ℕ) =>
      let cs2 := st.1; let cl2 := st.2
      let sn := (cs2.map (fun p => p + 1)).foldl (· * ·) 1
      let sd := (cs2.map (fun p => pow10Log k p)).foldl (· * ·) 1
      let cm1 := cs2.foldl (fun acc p => (acc * ((p + 1) / 2)) % M5) 1
      let cm := cl2.foldl (fun acc v => (acc * ((v + 1) / 2)) % M5) cm1
      let ul_mod := cl2.foldl (fun acc v => (acc * v) % (10 * D)) 1
      let u_pref := rev (k + 1) ul_mod
      let lhs_lo := 762939453125 * sn * u_pref
      let rhs_lo_base := 10 * 100000000000 * sd
      let lhs_hi := 762939453125 * sn * (u_pref + 1) * C_num
      let rhs_hi_base := 10 * 100000000000 * sd * C_den
      let tgt_d := if true then 1 else 6
      [cm, cm + M5].any fun m_low =>
        (m_low % 10 == tgt_d) &&
        let rm := rev (k + 1) m_low
        Nat.blt lhs_lo ((rm + 1) * rhs_lo_base) &&
        Nat.blt (rm * rhs_hi_base) lhs_hi
    let cs0 := st.1; let cl0 := st.2
    let initP := cs0.foldl (fun acc p => mulPoly acc (digList (md + 1) p)) (digList (md + 1) 1)
    let accA := cl0.foldl (fun acc v =>
      let dv := digList (md + 1) v
      acc.flatMap fun tr =>
        let cs := tr.1; let cl := tr.2.1; let cP := tr.2.2
        let baseP := mulPoly cP dv
        let bTerm :=
          if canTerm then
            let cand := v + D
            if (rev (k + 1) cand == cand) &&
               ((k != 2) || short2.contains cand) &&
               !cs.contains cand then
              let nP := addShift baseP cP 1
              if polyOk nP then [(ins cand cs, cl, nP)] else []
            else []
          else []
        let bCont :=
          (List.range 10).flatMap fun d =>
            if Nat.ble (cP.getD k 0 + d) 9 then
              let nv := v + d * D
              let nP := if d == 0 then baseP else addShift baseP cP d
              if polyOk nP then [(cs, ins nv cl, nP)] else []
            else []
        bTerm ++ bCont) [(cs0, [], initP)]
    let p10k1 := D + 1
    let accB := accA.flatMap fun tr =>
      let cs := tr.1; let cl := tr.2.1; let cP := tr.2.2
      let bAdd :=
        if canTerm && Nat.blt (cs.length + cl.length) 17 && !cs.contains p10k1 then
          let nP := addShift cP cP 1
          if polyOk nP then [(ins p10k1 cs, cl, nP)] else []
        else []
      tr :: bAdd
    let accC := accB.flatMap fun tr =>
      let cs := tr.1; let cl := tr.2.1; let cP := tr.2.2
      addWake (9 - cP.getD k 0) 1 (17 - cs.length - cl.length) cs cl cP
    accC.filter checkWin
  let t0 : List (List ℕ × List ℕ) := [([], [])]
  let t1 : List (List ℕ × List ℕ) := [([], [21, 41]), ([], [61]), ([], [81])]
  let t2 : List (List ℕ × List ℕ) := [([], [101, 781]), ([], [881]), ([101], [181]), ([101], [381]), ([101], [581]), ([101, 181], []), ([181], [101])]
  let t3 : List (List ℕ × List ℕ) := [([101], [181, 1001]), ([101], [1181]), ([101], [1381])]
  let t4 : List (List ℕ × List ℕ) := [([101, 10001], [51381]), ([101, 10001], [71181])]
  let t5 : List (List ℕ × List ℕ) := []
  have h0 : (insSort (S.filter (fun p => Nat.log 10 p ≤ 0)).toList,
      insSort ((S.filter (fun p => 0 < Nat.log 10 p ∧ p % 10 ^ 1 ≠ 1)).toList.map
        (fun p => p % 10 ^ 1))) ∈ t0 := by
    rw [state_zero insSort rfl hS]; simp [t0]
  have h1 := advance_layer rev (fun _ => rfl) (fun _ _ => rfl) ins (fun _ => rfl) (fun _ _ _ => rfl) insSort rfl (fun _ _ => rfl) digList (fun _ => rfl) (fun _ _ => rfl) pow10Log (fun _ => rfl) (fun _ _ => rfl) hcard (by decide : 1 ≤ 1) hS hPal hmPal (by simpa using hpar) hscale hF5 hP10L (stepOf 1) rfl t0 t1 h0 (by unfold stepOf rev ins digList pow10Log t0 t1; decide +kernel)
  have h2 := advance_layer rev (fun _ => rfl) (fun _ _ => rfl) ins (fun _ => rfl) (fun _ _ _ => rfl) insSort rfl (fun _ _ => rfl) digList (fun _ => rfl) (fun _ _ => rfl) pow10Log (fun _ => rfl) (fun _ _ => rfl) hcard (by decide : 1 ≤ 2) hS hPal hmPal (by simpa using hpar) hscale hF5 hP10L (stepOf 2) rfl t1 t2 h1 (by unfold stepOf rev ins digList pow10Log t1 t2; decide +kernel)
  have h3 := advance_layer rev (fun _ => rfl) (fun _ _ => rfl) ins (fun _ => rfl) (fun _ _ _ => rfl) insSort rfl (fun _ _ => rfl) digList (fun _ => rfl) (fun _ _ => rfl) pow10Log (fun _ => rfl) (fun _ _ => rfl) hcard (by decide : 1 ≤ 3) hS hPal hmPal (by simpa using hpar) hscale hF5 hP10L (stepOf 3) rfl t2 t3 h2 (by unfold stepOf rev ins digList pow10Log t2 t3; decide +kernel)
  have h4 := advance_layer rev (fun _ => rfl) (fun _ _ => rfl) ins (fun _ => rfl) (fun _ _ _ => rfl) insSort rfl (fun _ _ => rfl) digList (fun _ => rfl) (fun _ _ => rfl) pow10Log (fun _ => rfl) (fun _ _ => rfl) hcard (by decide : 1 ≤ 4) hS hPal hmPal (by simpa using hpar) hscale hF5 hP10L (stepOf 4) rfl t3 t4 h3 (by unfold stepOf rev ins digList pow10Log t3 t4; decide +kernel)
  have h5 := advance_layer rev (fun _ => rfl) (fun _ _ => rfl) ins (fun _ => rfl) (fun _ _ _ => rfl) insSort rfl (fun _ _ => rfl) digList (fun _ => rfl) (fun _ _ => rfl) pow10Log (fun _ => rfl) (fun _ _ => rfl) hcard (by decide : 1 ≤ 5) hS hPal hmPal (by simpa using hpar) hscale hF5 hP10L (stepOf 5) rfl t4 t5 h4 (by unfold stepOf rev ins digList pow10Log t4 t5; decide +kernel)
  exact List.not_mem_nil h5

private lemma five_pow_window_small {r : ℕ} (hr1 : 4 ≤ r) (hr2 : r ≤ 22) :
    let L := Nat.log 10 (5 ^ r)
    (1000 * 5 ^ r < 1545 * 10 ^ L → r = 13 ∨ r = 16) ∧
    (r ≤ 19 → 7246 * 10 ^ L < 1000 * 5 ^ r → r = 7 ∨ r = 10 ∨ r = 17) ∧
    (r ≤ 10 → 2887 * 10 ^ L < 1000 * 5 ^ r → 1000 * 5 ^ r < 5910 * 10 ^ L →
      (1000 * 5 ^ r < 3030 * 10 ^ L ∨ 3151 * 10 ^ L < 1000 * 5 ^ r) → r = 8) := by
  intro L
  let logs : List ℕ := [0, 0, 1, 2, 2, 3, 4, 4, 5, 6, 6, 7, 8, 9, 9, 10, 11, 11, 12, 13, 13, 14, 15]
  have hL_tbl : (List.range 23).all (fun k =>
      let l := logs.getD k 0
      decide (10 ^ l ≤ 5 ^ k) && decide (5 ^ k < 10 ^ (l + 1))) = true := by
    unfold logs; decide +kernel
  have hL_pair := List.all_eq_true.mp hL_tbl r (List.mem_range.mpr (by omega))
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hL_pair
  have hL_eq : L = logs.getD r 0 := Nat.log_eq_of_pow_le_of_lt_pow hL_pair.1 hL_pair.2
  have hchk : (List.range 23).all (fun k =>
      let l := logs.getD k 0
      !decide (4 ≤ k) ||
      ((!decide (1000 * 5 ^ k < 1545 * 10 ^ l) || decide (k = 13) || decide (k = 16)) &&
       (!decide (k ≤ 19) || !decide (7246 * 10 ^ l < 1000 * 5 ^ k) ||
          decide (k = 7) || decide (k = 10) || decide (k = 17)) &&
       (!decide (k ≤ 10) || !decide (2887 * 10 ^ l < 1000 * 5 ^ k) ||
          !decide (1000 * 5 ^ k < 5910 * 10 ^ l) ||
          !(decide (1000 * 5 ^ k < 3030 * 10 ^ l) || decide (3151 * 10 ^ l < 1000 * 5 ^ k)) ||
          decide (k = 8)))) = true := by
    unfold logs; decide +kernel
  have h := List.all_eq_true.mp hchk r (List.mem_range.mpr (by omega))
  rw [hL_eq]
  simp only [hr1, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at h
  refine ⟨?_, ?_, ?_⟩
  · intro h1; rcases h.1.1 with (hno | rfl) | rfl
    · exact absurd h1 hno
    · exact Or.inl rfl
    · exact Or.inr rfl
  · intro h19 h2
    rcases h.1.2 with (((hno | hno2) | rfl) | rfl) | rfl
    · exact absurd h19 hno
    · exact absurd h2 hno2
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · intro h10 hlo hhi hgap
    rcases h.2 with ((((hno | hno2) | hno3) | hno4) | rfl)
    · exact absurd h10 hno
    · exact absurd hlo hno2
    · exact absurd hhi hno3
    · exfalso
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hno4
      rcases hgap with ha | hb
      · exact hno4.1 ha
      · exact hno4.2 hb
    · rfl

/-! ### Reduction hypotheses -/

-- Odd divisor mean in the low-mantissa window (no carry wraparound).
def H1 : Prop :=
  ∀ S : Finset ℕ, 23 ≤ S.card →
    (∀ x ∈ S, Nat.Prime x ∧ x % 10 = 1 ∧ (x / 10) % 2 = 0) →
    let u := ∏ x ∈ S, x
    let m := ∏ x ∈ S, (x + 1) / 2
    let r := S.card
    let L := Nat.log 10 (5 ^ r)
    1000 * 5 ^ r < 1545 * 10 ^ L →
    Nat.log 10 m + r = Nat.log 10 u + L →
    (∀ p ∈ S, p % 10 ^ (Nat.log 10 (∏ q ∈ S.erase p, (q + 1) / 2) + 3) ≠ 1) →
    (Nat.digits 10 u).sum = ∏ x ∈ S, (Nat.digits 10 x).sum →
    2 ^ r ≤ 9 * (Nat.log 10 u + 1) →
    (∀ d ∈ u.divisors, Pal d) →
    ¬ Pal m

-- Odd divisor mean in the high-mantissa window (leading-digit wraparound).
def H2 : Prop :=
  ∀ S : Finset ℕ, (S.card = 10 ∨ 20 ≤ S.card) →
    (∀ x ∈ S, Nat.Prime x ∧ x % 10 = 1 ∧ (x / 10) % 2 = 0) →
    let u := ∏ x ∈ S, x
    let m := ∏ x ∈ S, (x + 1) / 2
    let r := S.card
    let L := Nat.log 10 (5 ^ r)
    7246 * 10 ^ L < 1000 * 5 ^ r →
    Nat.log 10 m + r = Nat.log 10 u + L + 1 →
    (∀ p ∈ S, p % 10 ^ (Nat.log 10 (∏ q ∈ S.erase p, (q + 1) / 2) + 3) ≠ 1) →
    (Nat.digits 10 u).sum = ∏ x ∈ S, (Nat.digits 10 x).sum →
    2 ^ r ≤ 9 * (Nat.log 10 u + 1) →
    (∀ d ∈ u.divisors, Pal d) →
    ¬ Pal m

-- Even divisor mean (at least one prime with odd tens digit) in the split mid-mantissa window.
def H3 : Prop :=
  ∀ S : Finset ℕ, 11 ≤ S.card →
    (∀ x ∈ S, Nat.Prime x ∧ x % 10 = 1) →
    (∃ x ∈ S, (x / 10) % 2 = 1) →
    let u := ∏ x ∈ S, x
    let m := ∏ x ∈ S, (x + 1) / 2
    let r := S.card
    let L := Nat.log 10 (5 ^ r)
    2887 * 10 ^ L < 1000 * 5 ^ r →
    1000 * 5 ^ r < 5910 * 10 ^ L →
    (1000 * 5 ^ r < 3030 * 10 ^ L ∨ 3151 * 10 ^ L < 1000 * 5 ^ r) →
    Nat.log 10 m + r = Nat.log 10 u + L →
    (∀ p ∈ S, p % 10 ^ (Nat.log 10 (∏ q ∈ S.erase p, (q + 1) / 2) + 3) ≠ 1) →
    (Nat.digits 10 u).sum = ∏ x ∈ S, (Nat.digits 10 x).sum →
    2 ^ r ≤ 9 * (Nat.log 10 u + 1) →
    (∀ d ∈ u.divisors, Pal d) →
    ¬ Pal m

theorem main : H1 → H2 → H3 → OMA.R_oeis_a326929_R1_H1_R1_H2_R1.H1 := by
  intro h₁ h₂ h₃ S hcard hS
  dsimp only
  intro _hm5 hdig hlen hPal hmPal
  have hsparse : ∀ p ∈ S, p % 10 ^ (Nat.log 10 (∏ q ∈ S.erase p, (q + 1) / 2) + 3) ≠ 1 :=
    fun p hp => no_sparse_prime hcard hS hPal hmPal hp
  have hwin := depth2_windows hS hPal hmPal
  dsimp only at hwin
  rcases Nat.mod_two_eq_zero_or_one (∏ x ∈ S, (x + 1) / 2) with hev | hodd
  · obtain ⟨hlo, hhi, hgap, hlog⟩ := hwin.2 hev
    have hex : ∃ x ∈ S, (x / 10) % 2 = 1 := by
      by_contra hno
      have hall : ∀ x ∈ S, (x / 10) % 2 = 0 := fun x hx => by
        by_contra hne
        exact hno ⟨x, hx, by omega⟩
      have := (mean_parity_iff hS).mpr hall
      omega
    by_cases hr11 : 11 ≤ S.card
    · exact h₃ S hr11 hS hex hlo hhi hgap hlog hsparse hdig hlen hPal hmPal
    · have hr8 : S.card = 8 :=
        (five_pow_window_small hcard (by omega)).2.2 (by omega) hlo hhi hgap
      rw [hr8] at hlog
      exact no_r8 hr8 hS hPal hmPal hev hlog
  · have hS_even : ∀ x ∈ S, Nat.Prime x ∧ x % 10 = 1 ∧ (x / 10) % 2 = 0 := fun x hx =>
      ⟨(hS x hx).1, (hS x hx).2, (mean_parity_iff hS).mp hodd x hx⟩
    rcases hwin.1 hodd with ⟨hhi, hlog⟩ | ⟨hlo, hlog⟩
    · by_cases hr23 : 23 ≤ S.card
      · exact h₁ S hr23 hS_even hhi hlog hsparse hdig hlen hPal hmPal
      · rcases (five_pow_window_small hcard (by omega)).1 hhi with hr13 | hr16
        · rw [hr13] at hlog
          exact no_r13 hr13 hS hPal hmPal hodd hlog
        · rw [hr16] at hlog
          exact no_r16 hr16 hS hPal hmPal hodd hlog
    · by_cases hr20 : 20 ≤ S.card
      · exact h₂ S (Or.inr hr20) hS_even hlo hlog hsparse hdig hlen hPal hmPal
      · rcases (five_pow_window_small hcard (by omega)).2.1 (by omega) hlo with hr7 | hr10 | hr17
        · rw [hr7] at hlog
          exact no_r7 hr7 hS hPal hmPal hodd hlog
        · exact h₂ S (Or.inl hr10) hS_even hlo hlog hsparse hdig hlen hPal hmPal
        · rw [hr17] at hlog
          exact no_r17 hr17 hS hPal hmPal hodd hlog

end OMA.R_oeis_a326929_R1_H1_R1_H2_R1_H1_R1
