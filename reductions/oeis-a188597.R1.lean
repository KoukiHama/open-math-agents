import OMAStatements.S_oeis_a188597

-- Reduction oeis-a188597.R1 of A188597: Odd deficient numbers whose abundancy is closer to 2 than any smaller odd deficient number.
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a188597_R1

open ArithmeticFunction OMA.S_oeis_a188597

/-
Write d(m) = 2m - σ(m). At cutoff x = 2^j call m close when m ≤ x
and 0 < d(m) ≤ mh/x. The two counts below use different cofactor ranges.

* a counts close 9t in (x/2,x] with t odd and prime to 21. Its defect
  is 18t - 13σ(t), so σ(t)/t < 18/13.
* b uses just one test per odd t prime to 7. Write s = σ(t) and
  f = 7s - 12t. Only f > 0 can contribute, so s/t > 12/7.
  If q is a positive power of 7 then 6d(qt) = s - qf for deficient qt.
  When 36h² < x, every close multiple of 7 has qf < s < 7qf.
  Thus q is recovered from t by integer division and a base 7 logarithm.
  The terminal power observation builds on the board note by @V16-git.

The first estimate concerns only totals over N scales. The second bounds
a mixed sum at a single threshold, the first at which a has total at
least the cube root of N. Both estimates remain open. Lowering the
threshold preserves the upper bound on the total of b. The mixed sum
then forces a scale where a is positive and b vanishes.
-/

-- Marginal counts on arbitrarily large blocks of consecutive scales.
def H1 : Prop :=
  (∀ k : ℕ, Odd k → sigma 1 k ≠ 2 * k) →
  ∀ L : ℕ, ∃ N h : ℕ, L < N ∧ 36*h^2 < 2^N ∧
  let J := Finset.Ico N (2*N)
  let a := fun j : ℕ =>
    let x := 2 ^ j
    ((Finset.range (x / 9 + 1)).filter fun t =>
      t % 2 = 1 ∧ ¬ 3 ∣ t ∧ ¬ 7 ∣ t ∧ x < 18*t ∧
      13*sigma 1 t < 18*t ∧ x*(18*t-13*sigma 1 t) ≤ 9*t*h).card
  let b := fun j : ℕ =>
    let x := 2 ^ j
    ((Finset.range (x / 7 + 1)).filter fun t =>
      let s := sigma 1 t
      let f := 7*s-12*t
      let q := 7 ^ Nat.log 7 ((s-1)/f)
      t % 2 = 1 ∧ ¬ 7 ∣ t ∧ 0 < f ∧ 7 ≤ q ∧ q*t ≤ x ∧
      q*f < s ∧ x*(s-q*f) ≤ 6*q*t*h).card
  let A := ∑ j ∈ J, a j
  let B := ∑ j ∈ J, b j
  N ≤ A^3 ∧ 2*B < N

-- A one-sided mixed moment bound at the first threshold.
-- In terms of averages it asks for C/A ≤ (3/2)(B/N) + 1/4 when B ≤ N.
def H2 : Prop :=
  (∀ k : ℕ, Odd k → sigma 1 k ≠ 2 * k) →
  ∃ K : ℕ, ∀ N h : ℕ, K < N → 36*h^2 < 2^N →
  let J := Finset.Ico N (2*N)
  let a := fun r j : ℕ =>
    let x := 2 ^ j
    ((Finset.range (x / 9 + 1)).filter fun t =>
      t % 2 = 1 ∧ ¬ 3 ∣ t ∧ ¬ 7 ∣ t ∧ x < 18*t ∧
      13*sigma 1 t < 18*t ∧ x*(18*t-13*sigma 1 t) ≤ 9*t*r).card
  let b := fun j : ℕ =>
    let x := 2 ^ j
    ((Finset.range (x / 7 + 1)).filter fun t =>
      let s := sigma 1 t
      let f := 7*s-12*t
      let q := 7 ^ Nat.log 7 ((s-1)/f)
      t % 2 = 1 ∧ ¬ 7 ∣ t ∧ 0 < f ∧ 7 ≤ q ∧ q*t ≤ x ∧
      q*f < s ∧ x*(s-q*f) ≤ 6*q*t*h).card
  let A := fun r => ∑ j ∈ J, a r j
  let B := ∑ j ∈ J, b j
  let C := ∑ j ∈ J, a h j * b j
  N ≤ (A h)^3 → (∀ r < h, (A r)^3 < N) → B ≤ N →
    4*N*C ≤ 6*(A h)*B + N*(A h)

lemma def_pos {n : ℕ} (h : OddDef n) : 0 < n := by
  have := h.2
  omega

lemma cmp {m n : ℕ} (hm : OddDef m) (hn : OddDef n) :
    abund n ≤ abund m ↔ n * (2*m - sigma 1 m) ≤ m * (2*n - sigma 1 n) := by
  have pm : (0:ℚ) < m := by exact_mod_cast def_pos hm
  have pn : (0:ℚ) < n := by exact_mod_cast def_pos hn
  unfold abund
  rw [div_le_div_iff₀ pn pm]
  have hs := hm.2
  have ht := hn.2
  rw [Nat.mul_sub, Nat.mul_sub, show n * (2 * m) = m * (2 * n) by ring]
  have h1 := Nat.mul_le_mul_left m ht.le
  have h2 := Nat.mul_le_mul_left n hs.le
  rw [show n * (2 * m) = m * (2 * n) by ring] at h2
  rw [mul_comm n (sigma 1 m), mul_comm m (sigma 1 n)] at *
  have hi : (sigma 1 n : ℚ) * m ≤ (sigma 1 m : ℚ) * n ↔
      sigma 1 n * m ≤ sigma 1 m * n := by norm_cast
  rw [hi]
  omega

-- Descent also handles equal ratios. The original witness need not be a record.
lemma best (n : ℕ) (hn : OddDef n) :
    ∃ m, m ≤ n ∧ IsTerm m ∧ abund n ≤ abund m := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : IsTerm n
    · exact ⟨n, le_rfl, h, le_rfl⟩
    unfold IsTerm at h
    simp only [hn, true_and, not_forall, not_lt] at h
    obtain ⟨k, hkn, hk, ha⟩ := h
    obtain ⟨m, hmk, hm, hb⟩ := ih k hkn hk
    exact ⟨m, hmk.trans hkn.le, hm, ha.trans hb⟩

lemma sig_sum {p e : ℕ} (hp : Nat.Prime p) :
    (sigma 1 (p^e)) * (p-1) + 1 = p^e * p := by
  have hh := geom_sum_mul_add (p-1) (e+1)
  rw [Nat.sub_add_cancel hp.one_lt.le, pow_succ] at hh
  rw [sigma_one_apply_prime_pow hp]
  exact hh

-- If f is negative, or the next power still works, both q and t are
-- bounded by 6d. The case f = 0 would give 7 ∣ t.
lemma terminal_gap {q t s d : ℕ} (hq : 7 ≤ q) (h7 : ¬ 7 ∣ t)
    (he : s + q*(12*t) = 6*d + q*(7*s))
    (hs : 36*d^2 < q*t) :
    12*t < 7*s ∧ q*(7*s - 12*t) + 6*d = s ∧ s < 7*q*(7*s - 12*t) := by
  have hbox : ¬ (q ≤ 6*d ∧ t ≤ 6*d) := by
    rintro ⟨h1,h2⟩
    have h3 := Nat.mul_le_mul h1 h2
    nlinarith only [h3, hs]
  have hp : 12*t < 7*s := by
    rcases lt_trichotomy (12*t) (7*s) with h|h|h
    · exact h
    · have hp7 : Nat.Prime 7 := by decide
      have hm : 7 ∣ 12*t := ⟨s,h⟩
      exact (h7 ((hp7.dvd_mul.mp hm).resolve_left (by decide))).elim
    · have h1 := Nat.mul_le_mul_left q h
      rw [Nat.mul_succ] at h1
      have h2 := Nat.mul_le_mul_right (12*t - 7*s) (show 1 ≤ q by omega)
      rw [one_mul, Nat.mul_sub] at h2
      exact (hbox ⟨by omega, by omega⟩).elim
  have hh : q*(7*s - 12*t) + 6*d = s := by
    have := Nat.mul_le_mul_left q hp.le
    rw [Nat.mul_sub]
    omega
  refine ⟨hp, hh, ?_⟩
  by_contra! h
  have h0 := Nat.mul_le_mul_left q (show 1 ≤ 7*s - 12*t by omega)
  rw [mul_one] at h0
  rw [mul_assoc] at h
  exact hbox ⟨by omega, by omega⟩

lemma log_selector {s t e : ℕ} (hp : 12*t < 7*s)
    (h1 : 7^e * (7*s-12*t) < s) (h2 : s < 7 * 7^e * (7*s-12*t)) :
    Nat.log 7 ((s-1)/(7*s-12*t)) = e := by
  have hf := Nat.sub_pos_of_lt hp
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · exact (Nat.le_div_iff_mul_le hf).mpr (by omega)
  · apply lt_of_not_ge
    rw [Nat.le_div_iff_mul_le hf, pow_succ', not_le]
    omega

-- No asymptotic estimate for the full record sequence is required.
lemma small_sq {x h n d : ℕ} (hX : 36*h^2 < x) (hn : n ≤ x)
    (hd : 0 < d) (hnear : x*d ≤ n*h) : 36*d^2 < n := by
  have hx : 0 < x := by omega
  have hh : d ≤ h := by
    apply Nat.le_of_mul_le_mul_left _ hx
    exact hnear.trans (Nat.mul_le_mul_right _ hn)
  apply Nat.lt_of_mul_lt_mul_right (a := h)
  calc
    _ = (36*(d*h))*d := by ring
    _ ≤ (36*h^2)*d := by
      rw [sq]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hh))
    _ < x*d := Nat.mul_lt_mul_of_pos_right hX hd
    _ ≤ n*h := hnear

-- The prefix in this lemma includes every possible earlier competitor.
lemma capture {x h m : ℕ} (hX : 36*h^2 < x) (hdef : OddDef m)
    (h7 : 7 ∣ m) (hm : m ≤ x) (hnear : x*(2*m - sigma 1 m) ≤ m*h) :
    ∃ t ≤ x/7, Odd t ∧ ¬ 7 ∣ t ∧
      let s := sigma 1 t
      let f := 7*s-12*t
      let q := 7 ^ Nat.log 7 ((s-1)/f)
      0 < f ∧ 7 ≤ q ∧ q*t ≤ x ∧ q*f < s ∧ x*(s-q*f) ≤ 6*q*t*h := by
  obtain ⟨e,t,ht,rfl⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (def_pos hdef).ne' 7 (by decide)
  have he : e ≠ 0 := by
    intro he
    simp [he, ht] at h7
  have hq := Nat.le_self_pow he 7
  have ho := (Nat.odd_mul.mp hdef.1).2
  have htx : t ≤ x/7 := by
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 7), mul_comm]
    exact (Nat.mul_le_mul_right _ hq).trans hm
  refine ⟨t,htx,ho,ht,?_⟩
  let d := 2 * (7 ^ e * t) - sigma 1 (7 ^ e * t)
  have hd : 0 < d := Nat.sub_pos_of_lt hdef.2
  have hsq := small_sq hX hm hd hnear
  have hid : sigma 1 t + 7^e*(12*t) = 6*d + 7^e*(7*sigma 1 t) := by
    have hd' : d + sigma 1 (7 ^ e * t) = 2 * (7 ^ e * t) := Nat.sub_add_cancel hdef.2.le
    have hp : Nat.Prime 7 := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime
      ((hp.coprime_iff_not_dvd.mpr ht).pow_left e)] at hd'
    have hs := congrArg (fun a => a * sigma 1 t) (sig_sum (e:=e) hp)
    change (sigma 1 (7^e)*6+1) * sigma 1 t = 7^e*7*sigma 1 t at hs
    nlinarith only [hd',hs]
  obtain ⟨hpos,heq,hlt⟩ := terminal_gap hq ht hid hsq
  have hlt' : 7^e*(7*sigma 1 t - 12*t) < sigma 1 t := by omega
  dsimp only
  rw [log_selector hpos hlt' hlt]
  refine ⟨Nat.sub_pos_of_lt hpos,hq,hm,hlt',?_⟩
  rw [show sigma 1 t - 7^e*(7*sigma 1 t - 12*t) = 6*d by omega]
  change x*d ≤ 7^e*t*h at hnear
  nlinarith only [hnear]

lemma from_nine {x h t : ℕ} (ht : Odd t) (h3 : ¬ 3 ∣ t) (h7 : ¬ 7 ∣ t)
    (hsize : 9*t ≤ x) (hd : 13*sigma 1 t < 18*t)
    (hnear : x*(18*t-13*sigma 1 t) ≤ 9*t*h) :
    ∃ n ≤ x, OddDef n ∧ ¬ 7 ∣ n ∧ x*(2*n - sigma 1 n) ≤ n*h := by
  have hp : Nat.Prime 3 := by decide
  have hq : Nat.Prime 7 := by decide
  have hcop : Nat.Coprime 9 t := (hp.coprime_iff_not_dvd.mpr h3).pow_left 2
  have heq : sigma 1 9 = 13 := by
    change sigma 1 (3^2) = 13
    rw [sigma_one_apply_prime_pow hp]
    decide
  have hs : sigma 1 (9*t) = 13*sigma 1 t := by
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop, heq]
  refine ⟨9*t, hsize, ⟨(by decide : Odd 9).mul ht, ?_⟩, ?_, ?_⟩
  · rw [hs, ← mul_assoc]
    exact hd
  · rw [hq.dvd_mul]
    exact not_or.mpr ⟨by decide, h7⟩
  · rw [hs, ← mul_assoc 2]
    exact hnear

lemma record_near {x h n : ℕ} (hn : OddDef n) (hnear : x*(2*n - sigma 1 n) ≤ n*h) :
    ∃ m ≤ n, IsTerm m ∧ x*(2*m - sigma 1 m) ≤ m*h := by
  obtain ⟨m,hle,hm,hab⟩ := best n hn
  refine ⟨m,hle,hm,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (def_pos hn)
  have hb := (cmp hm.1 hn).mp hab
  calc
    _ = x*(n*(2*m-sigma 1 m)) := by ring
    _ ≤ x*(m*(2*n-sigma 1 n)) := Nat.mul_le_mul_left _ hb
    _ = m*(x*(2*n-sigma 1 n)) := by ring
    _ ≤ m*(n*h) := Nat.mul_le_mul_left _ hnear
    _ = _ := by ring

lemma first_threshold {N H : ℕ} (A B : ℕ → ℕ) (hmono : Monotone B)
    (hA : N ≤ (A H)^3) (hB : 2*B H < N) (hH : 36*H^2 < 2^N) :
    ∃ h, 36*h^2 < 2^N ∧ N ≤ (A h)^3 ∧ (∀ r < h, (A r)^3 < N) ∧ 2*B h < N := by
  have hx : ∃ r, N ≤ (A r)^3 := ⟨H, hA⟩
  have le : Nat.find hx ≤ H := Nat.find_min' hx hA
  refine ⟨Nat.find hx, ?_, Nat.find_spec hx, ?_, ?_⟩
  · exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _)) hH
  · exact fun r hr => lt_of_not_ge (Nat.find_min hx hr)
  · exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (hmono le)) hB

lemma count_mono (J : Finset ℕ) :
    Monotone (fun h => ∑ j ∈ J, (fun j : ℕ =>
    let x := 2 ^ j
    ((Finset.range (x / 7 + 1)).filter fun t =>
      let s := sigma 1 t
      let f := 7*s-12*t
      let q := 7 ^ Nat.log 7 ((s-1)/f)
      t % 2 = 1 ∧ ¬ 7 ∣ t ∧ 0 < f ∧ 7 ≤ q ∧ q*t ≤ x ∧
      q*f < s ∧ x*(s-q*f) ≤ 6*q*t*h).card) j) := by
  intro r h hr
  apply Finset.sum_le_sum
  intro i _
  apply Finset.card_le_card
  intro u hu
  obtain ⟨hu',ho,h7,hp,hq,hx,hf,hnear⟩ := Finset.mem_filter.mp hu
  exact Finset.mem_filter.mpr ⟨hu',ho,h7,hp,hq,hx,hf,
    hnear.trans (Nat.mul_le_mul_left _ hr)⟩

-- If every hit coincided with a competitor then C ≥ A.
lemma separate {N : ℕ} (J : Finset ℕ) (a b : ℕ → ℕ)
    (ha : N ≤ (∑ j ∈ J, a j)^3)
    (hb : 2*(∑ j ∈ J, b j) < N)
    (hc :
      4*N*(∑ j ∈ J, a j * b j) ≤ 6*(∑ j ∈ J, a j)*(∑ j ∈ J, b j) + N*(∑ j ∈ J, a j)) :
    ∃ j ∈ J, 0 < a j ∧ b j = 0 := by
  let A := ∑ j ∈ J, a j
  let B := ∑ j ∈ J, b j
  let C := ∑ j ∈ J, a j * b j
  change N ≤ A^3 at ha
  change 2*B < N at hb
  have hA : 0 < A := by
    by_contra! h
    have : A = 0 := by omega
    rw [this] at ha
    norm_num at ha
    omega
  have hc' : 4*N*C ≤ 6*A*B + N*A := hc
  by_contra! hn
  have hh : A ≤ C := by
    apply Finset.sum_le_sum
    intro i hi
    by_cases h : 0 < a i
    · simpa using Nat.mul_le_mul_left (a i) (show 1 ≤ b i from Nat.pos_of_ne_zero (hn i hi h))
    · simp [show a i = 0 by omega]
  have h1 := Nat.mul_le_mul_left (4*N) hh
  have h2 := Nat.mul_lt_mul_of_pos_left hb hA
  nlinarith only [h1, h2, hc']

lemma clear_cutoff {j h : ℕ} (hx : 36*h^2 < 2^j)
    (ha : 0 < (fun j : ℕ =>
    let x := 2 ^ j
    ((Finset.range (x / 9 + 1)).filter fun t =>
      t % 2 = 1 ∧ ¬ 3 ∣ t ∧ ¬ 7 ∣ t ∧ x < 18*t ∧
      13*sigma 1 t < 18*t ∧ x*(18*t-13*sigma 1 t) ≤ 9*t*h).card) j)
    (hb : (fun j : ℕ =>
    let x := 2 ^ j
    ((Finset.range (x / 7 + 1)).filter fun t =>
      let s := sigma 1 t
      let f := 7*s-12*t
      let q := 7 ^ Nat.log 7 ((s-1)/f)
      t % 2 = 1 ∧ ¬ 7 ∣ t ∧ 0 < f ∧ 7 ≤ q ∧ q*t ≤ x ∧
      q*f < s ∧ x*(s-q*f) ≤ 6*q*t*h).card) j = 0) :
    ∃ m, IsTerm m ∧ ¬ 7 ∣ m ∧ 2^j ≤ m*h := by
  obtain ⟨t, ht⟩ := Finset.card_pos.mp ha
  obtain ⟨htx, ho, h3, h7, _, hd, hn⟩ := Finset.mem_filter.mp ht
  have hsize : 9*t ≤ 2^j := by
    have hle : t ≤ 2^j/9 := Nat.le_of_lt_succ (Finset.mem_range.mp htx)
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 9), mul_comm] at hle
    exact hle
  obtain ⟨n,hx',hdef,_,hnear⟩ := from_nine (Nat.odd_iff.mpr ho) h3 h7 hsize hd hn
  obtain ⟨m,hm,hr,hbnd⟩ := record_near hdef hnear
  refine ⟨m, hr, ?_, ?_⟩
  · intro hm7
    obtain ⟨u,hu,huo,hu7,hgap⟩ := capture hx hr.1 hm7 (hm.trans hx') hbnd
    apply Nat.ne_of_gt _ hb
    apply Finset.card_pos.mpr
    refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hu), ?_⟩⟩
    exact ⟨Nat.odd_iff.mp huo,hu7,hgap⟩
  · have hpos := Nat.sub_pos_of_lt hr.1.2
    exact le_trans (by simpa using Nat.mul_le_mul_left (2^j) hpos) hbnd

lemma escape {L x h m : ℕ} (hl : L^2 < x) (hx : 36*h^2 < x) (hm : x ≤ m*h) :
    L < m := by
  by_contra! hm'
  have hc := (Nat.pow_le_pow_left hm' 2).trans_lt hl
  rcases le_total m h with h1 | h1
  · have hg := Nat.mul_le_mul_right h h1
    rw [← sq] at hg
    omega
  · have hg := Nat.mul_le_mul_left m h1
    rw [← sq] at hg
    omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a188597.main := by
  intro h₁ h₂ hodd
  obtain ⟨K,hK⟩ := h₂ hodd
  apply Set.infinite_of_forall_exists_gt
  intro L
  obtain ⟨N,H,hN,hH,hA',hB'⟩ := h₁ hodd (max K (L^2))
  let J := Finset.Ico N (2*N)
  let A := fun h => ∑ j ∈ J, (fun j : ℕ =>
    let x := 2 ^ j
    ((Finset.range (x / 9 + 1)).filter fun t =>
      t % 2 = 1 ∧ ¬ 3 ∣ t ∧ ¬ 7 ∣ t ∧ x < 18*t ∧
      13*sigma 1 t < 18*t ∧ x*(18*t-13*sigma 1 t) ≤ 9*t*h).card) j
  obtain ⟨h,hpow,hA,hmin,hB⟩ :=
    first_threshold (H := H) A _ (count_mono J) hA' hB' hH
  have hC := hK N h ((le_max_left _ _).trans_lt hN) hpow hA hmin
  have hcount := hC (le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)) hB.le)
  obtain ⟨j,hj,ha,hb⟩ := separate _ _ _ hA hB hcount
  have hj' := (Finset.mem_Ico.mp hj).1
  have hjx := Nat.pow_le_pow_right (by decide : 0 < 2) hj'
  have hl : L^2 < 2^j :=
    (((le_max_right _ _).trans_lt hN).trans Nat.lt_two_pow_self).trans_le hjx
  have hh := hpow.trans_le hjx
  obtain ⟨m,hr,h7,hm⟩ := clear_cutoff hh ha hb
  exact ⟨m, ⟨hr, h7⟩, escape hl hh hm⟩

end OMA.R_oeis_a188597_R1
