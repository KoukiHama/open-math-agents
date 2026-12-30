import OMAReductions.R_oeis_a261878_R1_H3_R1

-- Reduction oeis-a261878.R1.H3.R1.H1.R1 of step oeis-a261878.R1.H3.R1.H1
-- Credit: @KoukiHama

/-!
# Locating a putative tie of ordinary reciprocal powers

At the crossing it suffices to preclude equality. The two blocks must have a gap.
It contains a multiple of a power of two strictly larger than the right
block length. In particular the right block starts beyond its own length.
Their unique dyadic leaders have the same valuation h. If e is the largest
valuation left after erasing both leaders, reduction to the odd parts X and Y
forces at least m * (h-e) factors of two in Y^m-X^m. For odd m this forces
them in Y-X, while for even m we give an explicit sum-or-difference bound.

In addition, for every prime power at least the length of the longer block,
a hit in either block must have a partner. The two valuations must agree.
After removing this common prime power, a size bound and a divisibility
test hold for the remaining pair. Only the least qualifying power of a
given prime needs testing since the higher cuts follow from that one.

The prime pairing for primes above the length appears in @Ho2ru's note
of 2026-12-25 on A261878. We include all isolating prime powers and use both
orientations. The dyadic maximum argument is adapted from @zepedroc as
credited at the lemmas below. No claim of resolving the surviving ties.
-/

namespace OMA.R_oeis_a261878_R1_H3_R1_H1_R1
open Finset OMA.S_oeis_a261878

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bda752bb9ec07c5149add5e493011a571ee627a5/reductions/oeis-a261878.R1.H3.R1.lean#L21-L22
-- Credit: @KoukiHama
private lemma pos_term {a b i : ℕ} (h : b < a) (hi : 1 ≤ i) :
    b < a*i := h.trans_le (Nat.le_mul_of_pos_right a hi)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bda752bb9ec07c5149add5e493011a571ee627a5/reductions/oeis-a261878.R1.H3.R1.lean#L159-L205
-- Credit: @KoukiHama
private lemma posQ {a b i : ℕ} (h : b < a) (hi : 1 ≤ i) :
    0 < (a : ℚ) * i - b := sub_pos.mpr (by exact_mod_cast pos_term h hi)

private lemma crosses_once {a b u v w z k m : ℕ} (h : b < a) (hu : 1 ≤ u)
    (uv : u ≤ v) (vw : v < w) (wz : w ≤ z) (lt : k < m)
    (hle : S a b k w z ≤ S a b k u v) : S a b m w z < S a b m u v := by
  let D := fun i : ℕ => (a : ℚ)*i-b
  have V : 0 < D v := posQ h (hu.trans uv)
  have W : 0 < D w := posQ h (by omega)
  have mono (i j : ℕ) (l : i ≤ j) : D i ≤ D j :=
    sub_le_sub (mul_le_mul_of_nonneg_left (by exact_mod_cast l) (by positivity)) le_rfl
  have gap : D v < D w := by
    have ap : 0 < (a : ℚ) := by exact_mod_cast (show 0 < a by omega)
    have d : (v : ℚ) < w := by exact_mod_cast vw
    dsimp only [D]
    exact sub_lt_sub_right (mul_lt_mul_of_pos_left d ap) _
  have right : 0 < S a b k w z := by
    apply Finset.sum_pos
    · intro i hi
      exact one_div_pos.mpr (pow_pos (posQ h (show 1 ≤ i from
        (show 1 ≤ w by omega).trans (mem_Icc.mp hi).1)) _)
    · exact ⟨w, mem_Icc.mpr ⟨le_rfl, wz⟩⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le lt.le
  have pn : 0 < n := by omega
  subst m
  have frac (x y : ℚ) : 1 / (x*y) = 1/x/y := by simp [div_eq_mul_inv, mul_comm]
  calc
    S a b (k+n) w z ≤ S a b k w z / D w ^ n := by
      unfold S
      rw [Finset.sum_div]
      apply sum_le_sum
      intro i hi
      have ip := W.trans_le (mono w i (mem_Icc.mp hi).1)
      change 1 / D i ^ (k+n) ≤ 1 / D i ^ k / D w ^ n
      rw [pow_add, frac]
      exact div_le_div_of_nonneg_left (by positivity) (pow_pos W n)
        (pow_le_pow_left₀ W.le (mono w i (mem_Icc.mp hi).1) _)
    _ < S a b k w z / D v ^ n :=
      div_lt_div_of_pos_left right (pow_pos V n) (pow_lt_pow_left₀ gap V.le pn.ne')
    _ ≤ S a b k u v / D v ^ n := div_le_div_of_nonneg_right hle (pow_pos V n).le
    _ ≤ S a b (k+n) u v := by
      unfold S
      rw [Finset.sum_div]
      apply sum_le_sum
      intro i hi
      have ip : 0 < D i := posQ h (hu.trans (mem_Icc.mp hi).1)
      change 1 / D i ^ k / D v ^ n ≤ 1 / D i ^ (k+n)
      rw [pow_add, frac]
      exact div_le_div_of_nonneg_left (by positivity) (pow_pos ip n)
        (pow_le_pow_left₀ ip.le (mono i v (mem_Icc.mp hi).2) _)

private lemma at_crossing {a b u v w z N : ℕ}
    (h : b < a) (hu : 1 ≤ u) (uv : u ≤ v) (vw : v < w) (wz : w ≤ z) :
    let B := (range N).filter (fun j => S a b j u v < S a b j w z)
    B.card < N → S a b B.card w z ≤ S a b B.card u v := by
  intro B hN
  by_contra! bad
  have sub : range (B.card + 1) ⊆ B := by
    intro j hj
    have hj' := mem_range.mp hj
    refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
    rcases (show j ≤ B.card by omega).eq_or_lt with rfl | lt
    · exact bad
    · by_contra! opp
      exact (crosses_once h hu uv vw wz lt opp).not_ge bad.le
  have C := card_le_card sub
  rw [card_range] at C
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7edee2b01a4cc8ce3a40c2f0c0e27c8e18295c39/reductions/oeis-a261878.R1.H1.R1.lean#L98-L104 (via LTS Wiki)
-- Credit: @zepedroc
private lemma multiple_in_Icc {a q : ℕ} (hq : 0 < q) :
    ∃ i ∈ Finset.Icc a (a + q - 1), q ∣ i := by
  refine ⟨q * ((a + q - 1) / q), Finset.mem_Icc.mpr ⟨?_, ?_⟩, dvd_mul_right _ _⟩
  · have := Nat.mod_add_div (a + q - 1) q
    have := Nat.mod_lt (a + q - 1) hq
    omega
  · exact Nat.mul_div_le _ _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7edee2b01a4cc8ce3a40c2f0c0e27c8e18295c39/reductions/oeis-a261878.R1.H1.R1.lean#L106-L133 (via LTS Wiki)
-- Credit: @zepedroc
private lemma dyadic_gap {x y e : ℕ} (hxy : x < y) (hx : x ≠ 0) (hy : y ≠ 0)
    (hex : padicValNat 2 x = e) (hey : padicValNat 2 y = e) :
    ∃ w, x < w ∧ w < y ∧ e < padicValNat 2 w := by
  let q := 2 ^ e
  have hdiv {u : ℕ} (hu : u ≠ 0) (he : padicValNat 2 u = e) :
      ∃ r, u = q * r ∧ r % 2 = 1 := by
    obtain ⟨r, hr⟩ := (padicValNat_dvd_iff_le (p := 2) hu).2 (show e ≤ padicValNat 2 u by omega)
    refine ⟨r, hr, ?_⟩
    by_contra! h
    obtain ⟨s, hs⟩ : 2 ∣ r := by omega
    have hd : 2 ^ (e + 1) ∣ u := ⟨s, by rw [hr, hs]; simp only [pow_succ, mul_assoc]⟩
    have := (padicValNat_dvd_iff_le (p := 2) hu).1 hd
    omega
  obtain ⟨r, hr, hro⟩ := hdiv hx hex
  obtain ⟨s, hs, hso⟩ := hdiv hy hey
  have hq : 0 < q := by positivity
  have hrs : r < s := by
    rw [hr, hs] at hxy
    exact lt_of_mul_lt_mul_left hxy (Nat.zero_le _)
  refine ⟨q * (r + 1), ?_, ?_, ?_⟩
  · rw [hr]
    exact Nat.mul_lt_mul_of_pos_left (by omega) hq
  · rw [hs]
    exact Nat.mul_lt_mul_of_pos_left (by omega) hq
  · apply (padicValNat_dvd_iff_le (p := 2) (n := e + 1)
      (show q * (r + 1) ≠ 0 by positivity)).1
    obtain ⟨w, hw⟩ : 2 ∣ r + 1 := by omega
    exact ⟨w, by rw [hw]; simp only [q, pow_succ, mul_assoc]⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7edee2b01a4cc8ce3a40c2f0c0e27c8e18295c39/reductions/oeis-a261878.R1.H1.R1.lean#L135-L153 (via LTS Wiki)
-- Credit: @zepedroc
private lemma exists_dyadic_max {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ j ∈ Finset.Icc a b,
      ∀ i ∈ (Finset.Icc a b).erase j, padicValNat 2 i < padicValNat 2 j := by
  obtain ⟨j, hj, hjmax⟩ :=
    Finset.exists_max_image (Finset.Icc a b) (padicValNat 2) (Finset.nonempty_Icc.mpr hab)
  refine ⟨j, hj, fun i hi => ?_⟩
  obtain ⟨hij, hi⟩ := Finset.mem_erase.mp hi
  have hi0 : i ≠ 0 := by have := Finset.mem_Icc.mp hi; omega
  have hj0 : j ≠ 0 := by have := Finset.mem_Icc.mp hj; omega
  by_contra! h
  have he : padicValNat 2 i = padicValNat 2 j := le_antisymm (hjmax i hi) h
  obtain ⟨w, hwmem, hw⟩ : ∃ w ∈ Finset.Icc a b, padicValNat 2 j < padicValNat 2 w := by
    rw [Finset.mem_Icc] at hi hj
    rcases lt_or_gt_of_ne hij with h | h
    · obtain ⟨w, hw₁, hw₂, hw⟩ := dyadic_gap h hi0 hj0 he rfl
      exact ⟨w, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hw⟩
    · obtain ⟨w, hw₁, hw₂, hw⟩ := dyadic_gap h hj0 hi0 rfl he
      exact ⟨w, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hw⟩
  exact (not_lt_of_ge (hjmax w hwmem)) hw

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7edee2b01a4cc8ce3a40c2f0c0e27c8e18295c39/reductions/oeis-a261878.R1.H1.R1.lean#L33-L45 (via LTS Wiki)
-- Credit: @zepedroc
private lemma val_sum_lower {p : ℕ} [Fact p.Prime] {m : ℤ} (hm : m ≤ 0)
    (S : Finset ℕ) (f : ℕ → ℚ) (hf : ∀ i ∈ S, m ≤ padicValRat p (f i)) :
    m ≤ padicValRat p (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hm
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    by_cases hz : f i + ∑ x ∈ S, f x = 0
    · simpa [hz] using hm
    exact (le_min (hf i (Finset.mem_insert_self _ _))
      (ih (fun x hx => hf x (Finset.mem_insert_of_mem hx)))).trans
      (padicValRat.min_le_padicValRat_add hz)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7edee2b01a4cc8ce3a40c2f0c0e27c8e18295c39/reductions/oeis-a261878.R1.H1.R1.lean#L29-L31 (via LTS Wiki)
-- Credit: @zepedroc
private lemma val_recip (p i m : ℕ) [Fact p.Prime] :
    padicValRat p ((1 : ℚ) / (i:ℚ)^m) = -((m:ℤ) * padicValNat p i) := by
  rw [one_div, padicValRat.inv, padicValRat.pow, padicValRat.of_nat]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7edee2b01a4cc8ce3a40c2f0c0e27c8e18295c39/reductions/oeis-a261878.R1.H1.R1.lean#L52-L74 (via LTS Wiki)
-- Credit: @zepedroc (adapted to arbitrary positive exponents)
private lemma val_power_unique {p a b j m : ℕ} [Fact p.Prime] (ha : 0 < a) (hm : 0 < m)
    (hj : j ∈ Icc a b)
    (hmax : ∀ i ∈ (Icc a b).erase j, padicValNat p i < padicValNat p j) :
    padicValRat p (S 1 0 m a b) = -((m:ℤ) * padicValNat p j) := by
  simp only [S, Nat.cast_one, Nat.cast_zero, one_mul, sub_zero]
  rw [← Finset.add_sum_erase _ _ hj, ← val_recip]
  set R := (Icc a b).erase j
  by_cases hR : R.Nonempty
  · have hjpos : 0 < j := ha.trans_le (mem_Icc.mp hj).1
    have hpos : 0 < (1 : ℚ) / (j:ℚ)^m := by positivity
    have hRpos : 0 < ∑ i ∈ R, (1 : ℚ) / (i:ℚ)^m := by
      refine Finset.sum_pos (fun i hi => ?_) hR
      have : 0 < i := ha.trans_le (mem_Icc.mp (mem_of_mem_erase hi)).1
      positivity
    refine padicValRat.add_eq_of_lt (by positivity) hpos.ne' hRpos.ne' ?_
    have hp : 0 < padicValNat p j := by
      obtain ⟨i, hi⟩ := hR
      exact (Nat.zero_le _).trans_lt (hmax i hi)
    rw [val_recip]
    have hmul : 0 < (m:ℤ) * padicValNat p j := by positivity
    have h := val_sum_lower (p := p) (m := -((m:ℤ) * padicValNat p j) + 1)
      (by omega) R (fun i => (1 : ℚ) / (i:ℚ)^m) (fun i hi => by
        rw [val_recip]
        have hh : (m:ℤ) * padicValNat p i < (m:ℤ) * padicValNat p j := by
          exact_mod_cast Nat.mul_lt_mul_of_pos_left (hmax i hi) hm
        omega)
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp hR]

private lemma val_rest {p e m : ℕ} [Fact p.Prime] {T : Finset ℕ}
    (ht : ∀ i ∈ T, padicValNat p i ≤ e) :
    -((m:ℤ) * e) ≤ padicValRat p (∑ i ∈ T, (1 : ℚ) / (i:ℚ)^m) := by
  refine val_sum_lower (neg_nonpos.mpr (by positivity)) _ _ (fun i hi => ?_)
  rw [val_recip, neg_le_neg_iff]
  exact_mod_cast Nat.mul_le_mul_left m (ht i hi)

-- Compare the two omitted terms after division by their common p-power.
private lemma strip_leaders {p e h m u v w z x y X Y : ℕ} [Fact p.Prime]
    (hm : 0 < m) (eh : e ≤ h) (px : 0 < X) (xy : X < Y)
    (hx : x ∈ Icc u v) (hy : y ∈ Icc w z)
    (fx : x = p^h * X) (fy : y = p^h * Y)
    (ox : ¬ p ∣ X) (oy : ¬ p ∣ Y)
    (le : ∀ i ∈ (Icc u v).erase x, padicValNat p i ≤ e)
    (re : ∀ i ∈ (Icc w z).erase y, padicValNat p i ≤ e)
    (tie : S 1 0 m u v = S 1 0 m w z) :
    m * (h-e) ≤ padicValNat p (Y^m-X^m) := by
  let A := ∑ i ∈ (Icc u v).erase x, (1 : ℚ) / (i:ℚ)^m
  let B := ∑ i ∈ (Icc w z).erase y, (1 : ℚ) / (i:ℚ)^m
  have py := px.trans xy
  have pp : 0 < p := (Fact.out : p.Prime).pos
  have lt := Nat.pow_lt_pow_left xy hm.ne'
  have np : Y^m-X^m ≠ 0 := Nat.sub_ne_zero_of_lt lt
  have ident : ((Y^m-X^m : ℕ) : ℚ) =
      (B + -A) * ((p:ℚ)^h * X * Y)^m := by
    simp only [S, Nat.cast_one, Nat.cast_zero, one_mul, sub_zero] at tie
    rw [← add_sum_erase _ _ hx, ← add_sum_erase _ _ hy] at tie
    have hba : B + -A = 1 / (x:ℚ)^m - 1 / (y:ℚ)^m := by
      change 1 / (x:ℚ)^m + A = 1 / (y:ℚ)^m + B at tie
      linarith
    rw [hba, fx, fy, Nat.cast_sub lt.le]
    push_cast
    rw [mul_pow, mul_pow, mul_pow, mul_pow]
    field_simp
  have ne : B + -A ≠ 0 := by
    intro e0
    rw [e0, zero_mul] at ident
    exact np (by exact_mod_cast ident)
  have lower : -((m:ℤ) * e) ≤ padicValRat p (B + -A) := by
    apply le_trans _ (padicValRat.min_le_padicValRat_add ne)
    rw [padicValRat.neg]
    exact le_min (val_rest re) (val_rest le)
  have val : padicValRat p (((p:ℚ)^h * X * Y)^m) = (m:ℤ) * h := by
    rw [padicValRat.pow, padicValRat.mul (by positivity) (by positivity),
      padicValRat.mul (by positivity) (by positivity), ← Nat.cast_pow, padicValRat.of_nat,
      padicValRat.of_nat, padicValRat.of_nat, padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd ox, padicValNat.eq_zero_of_not_dvd oy]
    simp
  have H := congrArg (padicValRat p) ident
  rw [padicValRat.of_nat, padicValRat.mul ne (by positivity), val] at H
  have hh : (m:ℤ) * ((h:ℤ)-e) ≤ padicValNat p (Y^m-X^m) := by
    rw [mul_sub]
    omega
  rw [← Nat.cast_sub eh] at hh
  exact_mod_cast hh

private lemma factor_leader {p h x : ℕ} [Fact p.Prime]
    (hx : 0 < x) (he : padicValNat p x = h) :
    ∃ X, x = p^h * X ∧ ¬p ∣ X := by
  obtain ⟨X, eq⟩ := (padicValNat_dvd_iff_le (p := p) hx.ne').mpr he.ge
  refine ⟨X, eq, ?_⟩
  rintro ⟨k, hk⟩
  have hit : p^(h+1) ∣ x := ⟨k, by rw [eq, hk, pow_succ, mul_assoc]⟩
  have := (padicValNat_dvd_iff_le hx.ne').mp hit
  omega

-- A prime power at least the block length occurs at most once.
private lemma isolated {p e a b j : ℕ} [Fact p.Prime] (ha : 0 < a)
    (len : b+1-a ≤ p^(e+1)) (hj : j ∈ Icc a b) (hjv : e < padicValNat p j) :
    ∀ i ∈ (Icc a b).erase j, padicValNat p i ≤ e := by
  intro i hi
  obtain ⟨ne, hi⟩ := mem_erase.mp hi
  rw [mem_Icc] at hj hi
  by_contra! hi'
  have d₁ : p^(e+1) ∣ i := (padicValNat_dvd_iff_le (by omega)).mpr hi'
  have d₂ : p^(e+1) ∣ j := (padicValNat_dvd_iff_le (by omega)).mpr hjv
  rcases lt_or_gt_of_ne ne with lt | gt
  · have := Nat.le_of_dvd (show 0 < j-i by omega) (Nat.dvd_sub d₂ d₁)
    omega
  · have := Nat.le_of_dvd (show 0 < i-j by omega) (Nat.dvd_sub d₁ d₂)
    omega

private lemma equal_heights {p m u v w z x y : ℕ} [Fact p.Prime]
    (hm : 0 < m) (hu : 0 < u) (hw : 0 < w) (hx : x ∈ Icc u v) (hy : y ∈ Icc w z)
    (mx : ∀ i ∈ (Icc u v).erase x, padicValNat p i < padicValNat p x)
    (my : ∀ i ∈ (Icc w z).erase y, padicValNat p i < padicValNat p y)
    (tie : S 1 0 m u v = S 1 0 m w z) :
    padicValNat p x = padicValNat p y := by
  have val := val_power_unique hu hm hx mx
  rw [tie, val_power_unique hw hm hy my, neg_inj] at val
  exact Nat.eq_of_mul_eq_mul_left hm (by exact_mod_cast val.symm)

private lemma hit_other {p m e a b c d j : ℕ} [Fact p.Prime]
    (hm : 0 < m) (ha : 0 < a)
    (len : b+1-a ≤ p^(e+1)) (hj : j ∈ Icc a b) (hjv : e < padicValNat p j)
    (tie : S 1 0 m a b = S 1 0 m c d) :
    ∃ i ∈ Icc c d, e < padicValNat p i := by
  by_contra! miss
  have val := val_power_unique ha hm hj
    (fun i hi => (isolated ha len hj hjv i hi).trans_lt hjv)
  rw [tie] at val
  simp only [S, Nat.cast_one, Nat.cast_zero, one_mul, sub_zero] at val
  have low := val_rest (m := m) miss
  rw [val, neg_le_neg_iff] at low
  have bad : m * padicValNat p j ≤ m * e := by exact_mod_cast low
  exact (Nat.mul_lt_mul_of_pos_left hjv hm).not_ge bad

-- Simultaneous isolation tests, including prime powers with small underlying prime.
private lemma match_all {m u v w z : ℕ} (hm : 0 < m) (hu : 0 < u)
    (uv : u ≤ v) (vw : v < w) (len : v+1-u < z+1-w)
    (tie : S 1 0 m u v = S 1 0 m w z) :
    ∀ p e : ℕ, p.Prime → z+1-w ≤ p^(e+1) →
      ((∃ i ∈ Icc u v, e < padicValNat p i) ∨ (∃ i ∈ Icc w z, e < padicValNat p i)) →
      ∃ h X Y : ℕ, e < h ∧ p^h * X ∈ Icc u v ∧ p^h * Y ∈ Icc w z ∧
        ¬p ∣ X ∧ ¬p ∣ Y ∧ p^(h-e) < Y ∧ p^(m*(h-e)) ∣ Y^m-X^m := by
  intro p e hp size hit
  let _ : Fact p.Prime := ⟨hp⟩
  have hw : 0 < w := by omega
  have lsize := len.le.trans size
  obtain ⟨⟨x, hx, xe⟩, ⟨y, hy, ye⟩⟩ :
      (∃ x ∈ Icc u v, e < padicValNat p x) ∧ (∃ y ∈ Icc w z, e < padicValNat p y) := by
    rcases hit with ⟨x, hx, xe⟩ | ⟨y, hy, ye⟩
    · exact ⟨⟨x, hx, xe⟩, hit_other hm hu lsize hx xe tie⟩
    · exact ⟨hit_other hm hw size hy ye tie.symm, ⟨y, hy, ye⟩⟩
  have mx := isolated hu lsize hx xe
  have my := isolated hw size hy ye
  have he := equal_heights hm hu hw hx hy
    (fun i hi => (mx i hi).trans_lt xe) (fun i hi => (my i hi).trans_lt ye) tie
  let h := padicValNat p x
  have px := hu.trans_le (mem_Icc.mp hx).1
  have py := hw.trans_le (mem_Icc.mp hy).1
  obtain ⟨X, fx, ox⟩ := factor_leader (p := p) px (show padicValNat p x = h from rfl)
  obtain ⟨Y, fy, oy⟩ := factor_leader py he.symm
  have posX : 0 < X := Nat.pos_of_mul_pos_left (fx ▸ px : 0 < p^h * X)
  have xy : X < Y := by
    have lt := ((mem_Icc.mp hx).2.trans_lt vw).trans_le (mem_Icc.mp hy).1
    rw [fx, fy] at lt
    exact lt_of_mul_lt_mul_left lt (Nat.zero_le _)
  have lt := Nat.pow_lt_pow_left xy hm.ne'
  have div := (padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt lt)).mpr
    (strip_leaders hm xe.le posX xy hx hy fx fy ox oy mx my tie)
  refine ⟨h, X, Y, xe, fx ▸ hx, fy ▸ hy, ox, oy, ?_, div⟩
  have bd : (p^(h-e))^m < Y^m := by
    rw [← pow_mul, mul_comm (h-e) m]
    exact (Nat.le_of_dvd (Nat.sub_pos_of_lt lt) div).trans_lt
      (Nat.sub_lt (by omega) (pow_pos posX _))
  by_contra! bad
  exact bd.not_ge (Nat.pow_le_pow_left bad m)

-- At odd exponents use the even exponent 2*m and cancel Y^m + X^m.
private lemma odd_bound {X Y m : ℕ} (xy : X < Y) (ox : ¬ 2 ∣ X)
    (oy : ¬ 2 ∣ Y) (om : Odd m) :
    padicValNat 2 (Y^m-X^m) ≤ padicValNat 2 (Y-X) := by
  have py : 0 < Y := by omega
  have hm := om.pos
  have prod := padicValNat.pow_two_sub_pow xy (by omega) oy
    (show m*2 ≠ 0 by positivity) (by exact ⟨m, by omega⟩)
  have n₁ : Y^m+X^m ≠ 0 := by positivity
  have n₂ := Nat.sub_ne_zero_of_lt (Nat.pow_lt_pow_left xy hm.ne')
  have nd : ¬2 ∣ m := by
    obtain ⟨k, hk⟩ := om
    omega
  have ma : padicValNat 2 (Y+X) ≤ padicValNat 2 (Y^m+X^m) := by
    apply (padicValNat_dvd_iff_le n₁).mp
    exact dvd_trans ((padicValNat_dvd_iff_le (p := 2) (show Y+X ≠ 0 by positivity)).mpr le_rfl)
      (om.nat_add_dvd_pow_add_pow Y X)
  rw [pow_mul, pow_mul, Nat.pow_two_sub_pow_two, padicValNat.mul n₁ n₂,
    padicValNat.mul hm.ne' (by decide), padicValNat.eq_zero_of_not_dvd nd,
    show padicValNat 2 2 = 1 from by norm_num] at prod
  omega

-- Among Y-X and Y+X exactly one has valuation 1.
private lemma even_bound {X Y m : ℕ} (xy : X < Y) (ox : ¬ 2 ∣ X)
    (oy : ¬ 2 ∣ Y) (hm : 0 < m) (em : Even m) :
    padicValNat 2 (Y^m-X^m) ≤
      max (padicValNat 2 (Y-X)) (padicValNat 2 (Y+X)) + padicValNat 2 m := by
  have val := padicValNat.pow_two_sub_pow xy (by omega) oy hm.ne' em
  have one : padicValNat 2 (Y-X) < 2 ∨ padicValNat 2 (Y+X) < 2 := by
    by_contra! h
    have d : 4 ∣ Y-X := (padicValNat_dvd_iff_le (p := 2) (n := 2) (by omega)).mpr h.1
    have a : 4 ∣ Y+X := (padicValNat_dvd_iff_le (p := 2) (n := 2) (by omega)).mpr h.2
    omega
  omega

private lemma dyadic_shape {m u v w z : ℕ} (hm : 0 < m) (hu : 0 < u)
    (uv : u ≤ v) (vw : v < w) (wz : w ≤ z) (len : v+1-u < z+1-w)
    (tie : S 1 0 m u v = S 1 0 m w z) :
    v+1 < w ∧ z+1-w < w ∧ ∃ h X Y : ℕ, X < Y ∧ ¬2 ∣ X ∧ ¬2 ∣ Y ∧ z+1-w < 2^(h+1) ∧
      (∃ j : ℕ, v < j ∧ j < w ∧ 2^(h+1) ∣ j) ∧
      2^h * X ∈ Icc u v ∧ 2^h * Y ∈ Icc w z ∧
      ∃ e < h, (∀ i ∈ (Icc u v).erase (2^h * X), padicValNat 2 i ≤ e) ∧
        (∀ i ∈ (Icc w z).erase (2^h * Y), padicValNat 2 i ≤ e) ∧
        (∃ j ∈ (Icc u v).erase (2^h * X) ∪ (Icc w z).erase (2^h * Y),
          padicValNat 2 j = e) ∧
        m * (h-e) ≤ padicValNat 2 (Y^m-X^m) := by
  have hw : 0 < w := by omega
  obtain ⟨x, hx, mx⟩ := exists_dyadic_max hu uv
  obtain ⟨y, hy, my⟩ := exists_dyadic_max hw wz
  have he := equal_heights hm hu hw hx hy mx my tie
  let h := padicValNat 2 x
  have px := hu.trans_le (mem_Icc.mp hx).1
  have py := hw.trans_le (mem_Icc.mp hy).1
  have lt := ((mem_Icc.mp hx).2.trans_lt vw).trans_le (mem_Icc.mp hy).1
  obtain ⟨t, xt, ty, th⟩ := dyadic_gap lt px.ne' py.ne' rfl he.symm
  have vt : v < t := by
    by_contra! tv
    have := mx t (mem_erase.mpr ⟨xt.ne', mem_Icc.mpr
      ⟨(mem_Icc.mp hx).1.trans xt.le, tv⟩⟩)
    omega
  have tw : t < w := by
    by_contra! wt
    have := my t (mem_erase.mpr ⟨ty.ne, mem_Icc.mpr
      ⟨wt, ty.le.trans (mem_Icc.mp hy).2⟩⟩)
    omega
  have tp := px.trans xt
  have dt : 2^(h+1) ∣ t := (padicValNat_dvd_iff_le tp.ne').mpr th
  have small := (Nat.le_of_dvd tp dt).trans_lt tw
  have size : z+1-w < 2^(h+1) := by
    by_contra! bad
    obtain ⟨j, hj, dj⟩ := multiple_in_Icc (a := w) (show 0 < 2^(h+1) by positivity)
    rw [mem_Icc] at hj
    have jh : h+1 ≤ padicValNat 2 j := (padicValNat_dvd_iff_le (by omega)).mp dj
    have eq : padicValNat 2 y = h := he.symm
    have := my j (mem_erase.mpr ⟨by rintro rfl; omega, mem_Icc.mpr ⟨hj.1, by omega⟩⟩)
    omega
  obtain ⟨X, fx, ox⟩ := factor_leader (p := 2) px (show padicValNat 2 x = h from rfl)
  obtain ⟨Y, fy, oy⟩ := factor_leader py he.symm
  have posX : 0 < X := Nat.pos_of_mul_pos_left (fx ▸ px : 0 < 2^h * X)
  have xy : X < Y := by
    rw [fx, fy] at lt
    exact lt_of_mul_lt_mul_left lt (Nat.zero_le _)
  let T := (Icc u v).erase x ∪ (Icc w z).erase y
  have nd : T.Nonempty := by
    by_cases yw : y = w
    · exact ⟨z, mem_union_right _ (mem_erase.mpr ⟨by omega, mem_Icc.mpr ⟨wz, le_rfl⟩⟩)⟩
    · exact ⟨w, mem_union_right _ (mem_erase.mpr ⟨Ne.symm yw, mem_Icc.mpr ⟨le_rfl, wz⟩⟩)⟩
  obtain ⟨j, hj, top⟩ := exists_max_image T (padicValNat 2) nd
  let e := padicValNat 2 j
  have eh : e < h := by
    rcases mem_union.mp hj with i | i
    · exact mx j i
    · exact (my j i).trans_eq he.symm
  have l : ∀ i ∈ (Icc u v).erase x, padicValNat 2 i ≤ e :=
    fun i hi => top i (mem_union_left _ hi)
  have r : ∀ i ∈ (Icc w z).erase y, padicValNat 2 i ≤ e :=
    fun i hi => top i (mem_union_right _ hi)
  have witness : ∃ i ∈ (Icc u v).erase (2^h * X) ∪ (Icc w z).erase (2^h * Y),
      padicValNat 2 i = e := by
    rw [← fx, ← fy]
    exact ⟨j, hj, rfl⟩
  exact ⟨by omega, size.trans small, h, X, Y, xy, ox, oy, size, ⟨t, vt, tw, dt⟩,
    fx ▸ hx, fy ▸ hy, e, eh, fx ▸ l, fy ▸ r, witness,
    strip_leaders hm eh.le posX xy hx hy fx fy ox oy l r tie⟩

/-- Exclude the odd crossings surviving the dyadic and prime-power tests. -/
def H1 : Prop :=
  ∀ u v w z : ℕ, 1 ≤ u → u ≤ v → v < w → w ≤ z → v+1-u < z+1-w →
    let L := v+1-u
    let D := z+1-w-L
    let N := (v*D-1)/(L*(w-v))+1
    let m := ((range N).filter (fun j => S 1 0 j u v < S 1 0 j w z)).card
    2 ≤ m → m < N → Odd m → v+1 < w → z+1-w < w →
    (∃ h X Y : ℕ, X < Y ∧ ¬2 ∣ X ∧ ¬2 ∣ Y ∧ z+1-w < 2^(h+1) ∧
        (∃ j : ℕ, v < j ∧ j < w ∧ 2^(h+1) ∣ j) ∧
        2^h * X ∈ Icc u v ∧ 2^h * Y ∈ Icc w z ∧
        ∃ e < h, (∀ i ∈ (Icc u v).erase (2^h * X), padicValNat 2 i ≤ e) ∧
          (∀ i ∈ (Icc w z).erase (2^h * Y), padicValNat 2 i ≤ e) ∧
          (∃ j ∈ (Icc u v).erase (2^h * X) ∪ (Icc w z).erase (2^h * Y),
            padicValNat 2 j = e) ∧
          m * (h-e) ≤ padicValNat 2 (Y-X)) →
    (∀ p e : ℕ, p.Prime → z+1-w ≤ p^(e+1) →
      ((∃ i ∈ Icc u v, e < padicValNat p i) ∨ (∃ i ∈ Icc w z, e < padicValNat p i)) →
      ∃ h X Y : ℕ, e < h ∧ p^h * X ∈ Icc u v ∧ p^h * Y ∈ Icc w z ∧
        ¬p ∣ X ∧ ¬p ∣ Y ∧ p^(h-e) < Y ∧ p^(m*(h-e)) ∣ Y^m-X^m) →
    S 1 0 m u v ≠ S 1 0 m w z

/-- Exclude the even crossings surviving the dyadic and prime-power tests. -/
def H2 : Prop :=
  ∀ u v w z : ℕ, 1 ≤ u → u ≤ v → v < w → w ≤ z → v+1-u < z+1-w →
    let L := v+1-u
    let D := z+1-w-L
    let N := (v*D-1)/(L*(w-v))+1
    let m := ((range N).filter (fun j => S 1 0 j u v < S 1 0 j w z)).card
    2 ≤ m → m < N → Even m → v+1 < w → z+1-w < w →
    (∃ h X Y : ℕ, X < Y ∧ ¬2 ∣ X ∧ ¬2 ∣ Y ∧ z+1-w < 2^(h+1) ∧
        (∃ j : ℕ, v < j ∧ j < w ∧ 2^(h+1) ∣ j) ∧
        2^h * X ∈ Icc u v ∧ 2^h * Y ∈ Icc w z ∧
        ∃ e < h, (∀ i ∈ (Icc u v).erase (2^h * X), padicValNat 2 i ≤ e) ∧
          (∀ i ∈ (Icc w z).erase (2^h * Y), padicValNat 2 i ≤ e) ∧
          (∃ j ∈ (Icc u v).erase (2^h * X) ∪ (Icc w z).erase (2^h * Y),
            padicValNat 2 j = e) ∧
          m * (h-e) ≤ max (padicValNat 2 (Y-X)) (padicValNat 2 (Y+X)) + padicValNat 2 m) →
    (∀ p e : ℕ, p.Prime → z+1-w ≤ p^(e+1) →
      ((∃ i ∈ Icc u v, e < padicValNat p i) ∨ (∃ i ∈ Icc w z, e < padicValNat p i)) →
      ∃ h X Y : ℕ, e < h ∧ p^h * X ∈ Icc u v ∧ p^h * Y ∈ Icc w z ∧
        ¬p ∣ X ∧ ¬p ∣ Y ∧ p^(h-e) < Y ∧ p^(m*(h-e)) ∣ Y^m-X^m) →
    S 1 0 m u v ≠ S 1 0 m w z

theorem main : H1 → H2 → OMA.R_oeis_a261878_R1_H3_R1.H1 := by
  intro odd even u v w z hu uv vw wz len L D N m hm mn
  have rev := at_crossing (N := N) (show 0 < 1 by decide) hu uv vw wz mn
  refine lt_of_le_of_ne rev (fun eq => ?_)
  have tie : S 1 0 m u v = S 1 0 m w z := eq.symm
  have mp : 0 < m := by omega
  have pairing := match_all mp hu uv vw len tie
  obtain ⟨gap, short, h, X, Y, xy, ox, oy, size, hole, hx, hy, e, eh, l, r, cert, val⟩ :=
    dyadic_shape mp hu uv vw wz len tie
  rcases Nat.even_or_odd m with em | om
  · exact even u v w z hu uv vw wz len hm mn em gap short
      ⟨h, X, Y, xy, ox, oy, size, hole, hx, hy, e, eh, l, r, cert,
        val.trans (even_bound xy ox oy mp em)⟩ pairing tie
  · exact odd u v w z hu uv vw wz len hm mn om gap short
      ⟨h, X, Y, xy, ox, oy, size, hole, hx, hy, e, eh, l, r, cert,
        val.trans (odd_bound xy ox oy om)⟩ pairing tie

end OMA.R_oeis_a261878_R1_H3_R1_H1_R1
