import OMAReductions.R_Erdos677_erdos_677_R1_H4_R2_H2_R2_H2_R1

-- Reduction Erdos677.erdos_677.R1.H4.R2.H2.R2.H2.R1.H4.R1 of step Erdos677.erdos_677.R1.H4.R2.H2.R2.H2.R1.H4
-- Credit: @KoukiHama

/-
An effective finite test for dyadic cells two positions apart.
Write B = 2^e. The two blocks contain cB and (c+4)B with c odd.
Let P(n) be the product of n+1,...,n+k and b = lcm(1,...,k)/k.
If no odd prime power separates the blocks, Kummer's formula shows
that b P(n) = a P(m) with 0 < a < b and a dividing b². Carries at
moduli larger than k match and the powers dividing k do not carry.

Comparing the two endpoint powers gives (b-a)(c+4) ≤ 6bk.
The necessary inequalities a(c+3)^k < b(c+1)^k and b(c-1)^k < a(c+5)^k
prune possible odd indices independently of the exponent.
The leading coefficients b c^k and a (c+4)^k cannot agree, since
otherwise (c+4)^k divides k!, impossible by a prime valuation.
Their nonzero integer distance gives an explicit upper bound on B.
A kernel-checked product test excludes k = 5 through 10. For larger k
we compare two sets of at most k lcms each, first for c = 1 and then for
the other odd indices. Both uniform tests remain open.
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R2_H2_R2_H2_R1_H4_R1

open Finset


-- Source: reductions/Erdos677.erdos_677.R1.H4.R2.H1.R2.H3.R1.H3.R1.lean (same batch)
-- Credit: @KoukiHama
-- For a modulus larger than the length, the corresponding carry in
-- Kummer's formula records precisely one crossing of a multiple.
private lemma large_carry {s k q : ℕ} (h : k < q) :
    q ≤ k%q+s%q ↔ s/q < (s+k)/q := by
  rw [Nat.mod_eq_of_lt h]
  change q ≤ k+s%q ↔ s/q+1 ≤ (s+k)/q
  rw [Nat.le_div_iff_mul_le (by omega),add_mul,one_mul]
  have rem := Nat.div_add_mod' s q
  omega

private lemma lcm_meta {k : ℕ} (hk : 0 < k) :
    k ∣ lcmInterval 0 k ∧ lcmInterval 0 k ∣ k.factorial ∧ 0 < lcmInterval 0 k := by
  have a : k ∣ lcmInterval 0 k := by
    unfold lcmInterval
    exact dvd_lcm (f:=id) (mem_Ioc.mpr ⟨hk, by omega⟩)
  have b : lcmInterval 0 k ∣ k.factorial := by
    unfold lcmInterval
    refine lcm_dvd fun i hi => ?_
    obtain ⟨pos,hi⟩ := mem_Ioc.mp hi
    exact Nat.dvd_factorial (m:=i) pos (by omega)
  exact ⟨a,b,Nat.pos_of_ne_zero (by intro z; rw [z,zero_dvd_iff] at b; exact k.factorial_ne_zero b)⟩

-- The carry positions in m+k are disjoint from the initial positions
-- removed by the p-part of k. Above k, each carry transfers to n+k.
private lemma carry_bound {p n m k : ℕ} (hk : 0 < k) (hp : p.Prime)
    (transfers : ∀ i, m/p^i < (m+k)/p^i → n/p^i < (n+k)/p^i) :
    k.factorization p + ((m+k).choose k).factorization p ≤
      (lcmInterval 0 k).factorization p + ((n+k).choose k).factorization p := by
  let t := max (Nat.log p (m+k)) (Nat.log p (n+k)) + 1
  have mt : Nat.log p (m+k) < t := by omega
  have nt : Nat.log p (n+k) < t := by omega
  let I := Icc 1 (k.factorization p)
  let J := Icc 1 ((lcmInterval 0 k).factorization p)
  let C (s : ℕ) := (Ico 1 t).filter fun i => p^i ≤ k%p^i+s%p^i
  obtain ⟨dv,_,L⟩ := lcm_meta hk
  have dis : Disjoint I (C m) := by
    refine disjoint_left.mpr ?_
    intro i hi hj
    have d := (hp.pow_dvd_iff_le_factorization hk.ne').mpr (mem_Icc.mp hi).2
    have v := (mem_filter.mp hj).2
    rw [Nat.mod_eq_zero_of_dvd d,zero_add] at v
    exact (Nat.mod_lt m (pow_pos hp.pos _)).not_ge v
  have sub : I ∪ C m ⊆ J ∪ C n := by
    intro i hi
    rcases mem_union.mp hi with h|h
    · have b := (Nat.factorization_le_iff_dvd hk.ne' L.ne').mpr dv p
      exact mem_union_left _ (mem_Icc.mpr ⟨(mem_Icc.mp h).1, (mem_Icc.mp h).2.trans b⟩)
    · obtain ⟨v,w⟩ := mem_filter.mp h
      by_cases sm : p^i ≤ k
      · have z : p^i ∣ lcmInterval 0 k := by
          unfold lcmInterval
          exact dvd_lcm (f:=id) (mem_Ioc.mpr ⟨pow_pos hp.pos _,by omega⟩)
        have b := (hp.pow_dvd_iff_le_factorization L.ne').mp z
        exact mem_union_left _ (mem_Icc.mpr ⟨(mem_Ico.mp v).1,b⟩)
      · have big : k < p^i := by omega
        exact mem_union_right _ (mem_filter.mpr
          ⟨v,(large_carry big).mpr (transfers i ((large_carry big).mp w))⟩)
  rw [Nat.factorization_choose' hp mt,Nat.factorization_choose' hp nt]
  have h := (card_le_card sub).trans (card_union_le J (C n))
  rw [card_union_of_disjoint dis] at h
  simpa only [I,J,Nat.card_Icc,Nat.add_sub_cancel,C] using h

private lemma quotient_cover {m n k : ℕ} (hk : 0 < k)
    (transfers : ∀ p i : ℕ, p.Prime → m/p^i < (m+k)/p^i → n/p^i < (n+k)/p^i) :
    (m+1).ascFactorial k ∣ (lcmInterval 0 k / k) * (n+1).ascFactorial k := by
  obtain ⟨kl,_,lp⟩ := lcm_meta hk
  have cmp : k * (m+k).choose k ∣ lcmInterval 0 k * (n+k).choose k := by
    have cm : 0 < (m+k).choose k := Nat.choose_pos (by omega)
    have cn : 0 < (n+k).choose k := Nat.choose_pos (by omega)
    rw [← Nat.factorization_le_iff_dvd (Nat.mul_pos hk cm).ne' (Nat.mul_pos lp cn).ne',
        Nat.factorization_mul hk.ne' cm.ne',Nat.factorization_mul lp.ne' cn.ne']
    intro p
    rw [Finsupp.add_apply,Finsupp.add_apply]
    by_cases hp : p.Prime
    · exact carry_bound hk hp (fun i => transfers p i hp)
    · simp only [Nat.factorization_eq_zero_of_not_prime _ hp,le_refl]
  have sm : (m+k).choose k ∣ (lcmInterval 0 k / k) * (n+k).choose k := by
    apply Nat.dvd_of_mul_dvd_mul_left hk
    rwa [← mul_assoc,Nat.mul_div_cancel' kl]
  rw [Nat.ascFactorial_eq_factorial_mul_choose,Nat.ascFactorial_eq_factorial_mul_choose,
    mul_left_comm (lcmInterval 0 k / k)]
  exact Nat.mul_dvd_mul (dvd_refl _) sm
private lemma cross_iff {n k q : ℕ} (hq : 0 < q) :
    n/q < (n+k)/q ↔ ∃ t : ℕ, n < t ∧ t ≤ n+k ∧ q ∣ t := by
  constructor
  · intro h
    refine ⟨(n/q+1)*q,(Nat.div_lt_iff_lt_mul hq).mp (by omega),?_,dvd_mul_left _ _⟩
    exact (Nat.le_div_iff_mul_le hq).mp h
  · rintro ⟨_,lo,hi,j,rfl⟩
    rw [mul_comm] at lo hi
    exact lt_of_lt_of_le ((Nat.div_lt_iff_lt_mul hq).mpr lo) ((Nat.le_div_iff_mul_le hq).mpr hi)

private lemma cross_down {n k d q : ℕ} (hd : 0 < d) (hq : 0 < q) (dv : d ∣ q)
    (hit : n/q < (n+k)/q) : n/d < (n+k)/d := by
  obtain ⟨t,l,r,f⟩ := (cross_iff hq).mp hit
  exact (cross_iff hd).mpr ⟨t,l,r,dv.trans f⟩


private lemma matched {n m k e : ℕ}
    (nl : n/2^e < (n+k)/2^e) (ml : m/2^e < (m+k)/2^e)
    (nr : n/2^(e+1) = (n+k)/2^(e+1)) (mr : m/2^(e+1) = (m+k)/2^(e+1))
    (miss : ¬ ∃ p a : ℕ, p.Prime ∧ p ≠ 2 ∧
      (n/p^a < (n+k)/p^a ↔ ¬ m/p^a < (m+k)/p^a)) :
    ∀ p a : ℕ, p.Prime → (n/p^a < (n+k)/p^a ↔ m/p^a < (m+k)/p^a) := by
  intro p a hp
  by_cases h : p = 2
  · subst p
    by_cases ae : a ≤ e
    · exact iff_of_true (cross_down (by positivity) (by positivity) (Nat.pow_dvd_pow _ ae) nl)
        (cross_down (by positivity) (by positivity) (Nat.pow_dvd_pow _ ae) ml)
    · have d := Nat.pow_dvd_pow 2 (by omega : e+1 ≤ a)
      refine iff_of_false (fun h => ?_) (fun h => ?_)
      · have := cross_down (by positivity) (by positivity) d h
        omega
      · have := cross_down (by positivity) (by positivity) d h
        omega
  · by_cases q : n/p^a < (n+k)/p^a
    · refine iff_of_true q ?_
      by_contra r
      exact miss ⟨p,a,hp,h,iff_of_true q r⟩
    · refine iff_of_false q ?_
      intro r
      exact miss ⟨p,a,hp,h,iff_of_false q (not_not.mpr r)⟩

private lemma lcm_transfer {n m k : ℕ}
    (h : ∀ p i : ℕ, p.Prime → n/p^i < (n+k)/p^i → m/p^i < (m+k)/p^i) :
    lcmInterval n k ∣ lcmInterval m k := by
  unfold lcmInterval
  refine lcm_dvd fun t ht => ?_
  obtain ⟨a,b⟩ := mem_Ioc.mp ht
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p i hp dv
  have pos := pow_pos hp.pos i
  have cross := (cross_iff pos).mpr (show ∃ z, n < z ∧ z ≤ n+k ∧ p^i ∣ z from ⟨t,a,b,dv⟩)
  obtain ⟨z,l,u,d⟩ := (cross_iff pos).mp (h p i hp cross)
  exact d.trans (dvd_lcm (f:=id) (mem_Ioc.mpr ⟨l,u⟩))

private lemma centred {s k B c : ℕ} (bp : 0 < B)
    (left : s/B < (s+k)/B) (low : s/(B*2) = c) (high : (s+k)/(B*2) = c) :
    s < (2*c+1)*B ∧ (2*c+1)*B ≤ s+k := by
  rw [← Nat.div_div_eq_div_mul] at low high
  exact ⟨(Nat.div_lt_iff_lt_mul bp).mp (by omega),(Nat.le_div_iff_mul_le bp).mp (by omega)⟩

private lemma leading_ne {c k a b : ℕ} (hk : 0 < k) (hc : Odd c) (hb : b ∣ k.factorial) :
    b*c^k ≠ a*(c+4)^k := by
  intro eq
  have cp : (c+4).Coprime c := (Nat.coprime_self_add_right.mpr (show c.Coprime 4 from (Nat.coprime_two_right.mpr hc).pow_right 2)).symm
  have dv : (c+4)^k ∣ b := (cp.pow k k).dvd_of_dvd_mul_right (eq.symm ▸ dvd_mul_left _ _)
  obtain ⟨p,hp,pc⟩ := Nat.exists_prime_and_dvd (show c+4 ≠ 1 by omega)
  have : Fact p.Prime := ⟨hp⟩
  have big : p^k ∣ k.factorial := (pow_dvd_pow_of_dvd pc _).trans (dv.trans hb)
  exact (padicValNat_factorial_lt_of_ne_zero p hk.ne').not_ge
    ((padicValNat_dvd_iff_le k.factorial_ne_zero).mp big)

private lemma product_gap {u v k : ℕ} (le : u ≤ v) :
    v^k ≤ u^k + k*(v-u)*v^(k-1) := by
  cases k with
  | zero => simp
  | succ r =>
    simp only [Nat.add_sub_cancel]
    induction r with
    | zero => simp [Nat.add_sub_of_le le]
    | succ r ih =>
      have d : v = u+(v-u) := (Nat.add_sub_of_le le).symm
      have step : v^(r+1+1) = v^(r+1)*u + (v-u)*v^(r+1) := by
        rw [pow_succ v (r+1), mul_comm (v-u), ← mul_add, ← d]
      rw [step]
      calc
        _ ≤ (u^(r+1)+(r+1)*(v-u)*v^r)*u + (v-u)*v^(r+1) :=
          Nat.add_le_add_right (Nat.mul_le_mul_right _ ih) _
        _ ≤ u^(r+1)*u+(r+1)*(v-u)*v^r*v + (v-u)*v^(r+1) := by
          rw [add_mul]
          exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ le) _) _
        _ = _ := by ring

private lemma ratio_cap {u v k a b : ℕ} (hk : 0 < k) (hu : 0 < u)
    (uv : u ≤ v) (ab : a < b) (rel : b*u^k ≤ a*v^k) : (b-a)*v ≤ b*k*(v-u) := by
  have h := Nat.mul_le_mul_left b (product_gap (k:=k) uv)
  rw [mul_add] at h
  have high : (b-a)*v^k ≤ b*(k*(v-u)*v^(k-1)) := by
    rw [Nat.sub_mul]
    have := Nat.mul_le_mul_right (v^k) ab.le
    omega
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (hu.trans_le uv) (k-1))
  calc
    (b-a)*v*v^(k-1) = (b-a)*v^k := by rw [mul_assoc,← pow_succ', Nat.sub_add_cancel hk]
    _ ≤ _ := high
    _ = _ := by ring

private lemma close_product {n x k M : ℕ} (lo : n < x) (hi : x ≤ n+k)
    (top : n+k ≤ M) :
    x^k ≤ (n+1).ascFactorial k + k*k*M^(k-1) ∧
    (n+1).ascFactorial k ≤ x^k + k*k*M^(k-1) := by
  have e := product_gap (k:=k) (show n+1 ≤ n+k by omega)
  have t : k*(n+k-(n+1))*(n+k)^(k-1) ≤ k*k*M^(k-1) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (Nat.pow_le_pow_left top _)
  have a := Nat.pow_succ_le_ascFactorial (n+1) k
  have b := Nat.ascFactorial_le_pow_add n k
  have l := Nat.pow_le_pow_left (show n+1 ≤ x from lo) k
  have u := Nat.pow_le_pow_left hi k
  omega

private lemma separate {A D U V a b W F : ℕ} (rel : b*U = a*V)
    (near₁ : A*W ≤ U+F) (near₂ : V ≤ D*W+F) :
    (b*A-a*D)*W ≤ (a+b)*F := by
  have h := Nat.mul_le_mul_left b near₁
  have j := Nat.mul_le_mul_left a near₂
  rw [mul_add, ← mul_assoc] at h
  rw [mul_add, ← mul_assoc] at j
  rw [Nat.sub_mul,add_mul]
  omega

private lemma scale_cap {n m c k a b B : ℕ} (hk : 0 < k) (pos : 0 < B)
    (hc : Odd c) (hb : b ∣ k.factorial)
    (ln : n < c*B) (un : c*B ≤ n+k)
    (lm : m < (c+4)*B) (um : (c+4)*B ≤ m+k)
    (small : k < B) (nm : n+k ≤ m)
    (rel : b * (n+1).ascFactorial k = a * (m+1).ascFactorial k) :
    Nat.dist (b*c^k) (a*(c+4)^k)*B ≤ (a+b)*(k*k)*(c+5)^(k-1) := by
  have t : m+k ≤ (c+5)*B := by
    rw [show c+5=c+4+1 by omega,add_mul,one_mul]
    omega
  have h := close_product ln un (show n+k ≤ (c+5)*B by omega)
  have j := close_product lm um t
  rw [mul_pow] at h j
  have bnd : Nat.dist (b*c^k) (a*(c+4)^k)*B^k ≤ (a+b)*(k*k*((c+5)*B)^(k-1)) := by
    rcases lt_or_gt_of_ne (leading_ne (a:=a) hk hc hb) with lt|lt
    · rw [Nat.dist_eq_sub_of_le lt.le,add_comm a b]
      exact separate rel.symm j.1 h.2
    · rw [Nat.dist_eq_sub_of_le_right lt.le]
      exact separate rel h.1 j.2
  apply Nat.le_of_mul_le_mul_right _ (pow_pos pos (k-1))
  calc
    _ = Nat.dist (b*c^k) (a*(c+4)^k)*B^k := by
      rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel hk]
    _ ≤ _ := bnd
    _ = _ := by rw [mul_pow]; ring

private lemma quotient_pair {n m k b : ℕ} (hk : 0 < k) (nm : n+k ≤ m) (bp : 0 < b)
    (l : (m+1).ascFactorial k ∣ b*(n+1).ascFactorial k)
    (r : (n+1).ascFactorial k ∣ b*(m+1).ascFactorial k) :
    ∃ a : ℕ, 0 < a ∧ a < b ∧ a ∣ b^2 ∧
      b*(n+1).ascFactorial k = a*(m+1).ascFactorial k := by
  obtain ⟨a,h⟩ := l
  rw [mul_comm _ a] at h
  have np := Nat.ascFactorial_pos n k
  have mp := Nat.ascFactorial_pos m k
  have less : (n+1).ascFactorial k < (m+1).ascFactorial k :=
    lt_of_le_of_lt (Nat.ascFactorial_le_pow_add _ _)
      (lt_of_lt_of_le (Nat.pow_lt_pow_left (by omega : n+k < m+1) hk.ne')
        (Nat.pow_succ_le_ascFactorial _ _))
  refine ⟨a,?_,?_,?_,h⟩
  · by_contra! z
    have hp := Nat.mul_pos bp np
    rw [show a = 0 by omega,zero_mul] at h
    omega
  · apply (Nat.mul_lt_mul_right mp).mp
    rw [← h]
    exact Nat.mul_lt_mul_of_pos_left less bp
  · apply Nat.dvd_of_mul_dvd_mul_right mp
    rw [← h,pow_two,mul_assoc]
    exact Nat.mul_dvd_mul (dvd_refl _) r

private lemma index_cap {n m c k a b B : ℕ} (hk : 0 < k) (pos : 0 < B)
    (un : c*B ≤ n+k) (lm : m < (c+4)*B) (um : (c+4)*B ≤ m+k)
    (small : k < B) (nm : n+k ≤ m) (ab : a < b)
    (rel : b * (n+1).ascFactorial k = a * (m+1).ascFactorial k) :
    (b-a)*(c+4) ≤ 6*b*k := by
  have est : b*(n+1)^k ≤ a*(m+k)^k := by
    calc
      _ ≤ b*(n+1).ascFactorial k := Nat.mul_le_mul_left _ (Nat.pow_succ_le_ascFactorial _ _)
      _ = _ := rel
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.ascFactorial_le_pow_add _ _)
  have cap := ratio_cap hk (by omega) (by omega) ab est
  have gap : m+k-(n+1) ≤ 6*B := by
    rw [add_mul] at lm
    omega
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    _ = (b-a)*((c+4)*B) := mul_assoc _ _ _
    _ ≤ (b-a)*(m+k) := Nat.mul_le_mul_left _ um
    _ ≤ _ := cap
    _ ≤ b*k*(6*B) := Nat.mul_le_mul_left _ gap
    _ = _ := by ring



-- The possible product ranges must overlap before we even choose B.
private lemma slope_bounds {n m k c a b B : ℕ} (hk : 0 < k)
    (ap : 0 < a) (bp : 0 < b) (odd : Odd c) (small : k < B)
    (ln : n < c*B) (un : c*B ≤ n+k) (lm : m < (c+4)*B) (um : (c+4)*B ≤ m+k)
    (rel : b * (n+1).ascFactorial k = a * (m+1).ascFactorial k) :
    a*(c+3)^k < b*(c+1)^k ∧ b*(c-1)^k < a*(c+5)^k := by
  have lo : (c+3)*B < m+1 := by rw [add_mul] at um ⊢; omega
  have hi : n+k < (c+1)*B := by rw [add_mul,one_mul];omega
  have left : (c-1)*B < n+1 := by
    have hc : 1 ≤ c := by obtain ⟨j,hj⟩ := odd;omega
    have prod := Nat.mul_le_mul_right B hc
    rw [one_mul] at prod
    rw [Nat.sub_mul,one_mul]
    omega
  have right : m+k < (c+5)*B := by rw [add_mul] at lm ⊢;omega
  constructor
  · apply (Nat.mul_lt_mul_right (show 0 < B^k by exact pow_pos (by omega) _)).mp
    rw [mul_assoc,mul_assoc b,← mul_pow,← mul_pow]
    calc
      _ < a*(m+1)^k := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left lo hk.ne') ap
      _ ≤ a*(m+1).ascFactorial k := Nat.mul_le_mul_left _ (Nat.pow_succ_le_ascFactorial _ _)
      _ = _ := rel.symm
      _ ≤ b*(n+k)^k := Nat.mul_le_mul_left _ (Nat.ascFactorial_le_pow_add _ _)
      _ < _ := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hi hk.ne') bp
  · apply (Nat.mul_lt_mul_right (show 0 < B^k by exact pow_pos (by omega) _)).mp
    rw [mul_assoc,mul_assoc a,← mul_pow,← mul_pow]
    calc
      _ < b*(n+1)^k := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left left hk.ne') bp
      _ ≤ b*(n+1).ascFactorial k := Nat.mul_le_mul_left _ (Nat.pow_succ_le_ascFactorial _ _)
      _ = _ := rel
      _ ≤ a*(m+k)^k := Nat.mul_le_mul_left _ (Nat.ascFactorial_le_pow_add _ _)
      _ < _ := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left right hk.ne') ap

-- A short certificate for a fixed k. It suffices to test the stronger
-- product separation at all eligible offsets. T is a checked strict
-- upper bound on e, not an assumed cutoff.
private lemma checked_length (k b T : ℕ)
    (checked :
      (List.range b).all (fun a =>
        if 0 < a ∧ b^2 % a = 0 then
          (List.range ((6*b*k/(b-a))/2)).all fun j =>
            let c := 2*j+1
            let den := Nat.dist (b*c^k) (a*(c+4)^k)
            let R := (a+b)*(k*k)*(c+5)^(k-1)
            if a*(c+3)^k < b*(c+1)^k ∧ b*(c-1)^k < a*(c+5)^k then
              decide (R < den*2^T) &&
              (List.range (T-4)).all fun t =>
                let B := 2^(t+4)
                if den*B ≤ R ∧ k < B ∧
                  b*(c*B+1-k).ascFactorial k ≤ a*((c+4)*B).ascFactorial k ∧
                  a*((c+4)*B+1-k).ascFactorial k ≤ b*(c*B).ascFactorial k then
                  let l := (List.range k).map fun i => b*(c*B-i).ascFactorial k
                  let r := (List.range k).map fun i => a*((c+4)*B-i).ascFactorial k
                  l.all (fun u => r.all (fun v => u != v))
                else true
            else true
        else true) = true) :
    ∀ a c e n m : ℕ, 0 < a → a < b → a ∣ b^2 → Odd c →
      c+4 ≤ 6*b*k/(b-a) → a*(c+3)^k < b*(c+1)^k → b*(c-1)^k < a*(c+5)^k →
      4 ≤ e → k < 2^e →
      Nat.dist (b*c^k) (a*(c+4)^k)*2^e ≤ (a+b)*(k*k)*(c+5)^(k-1) →
      n < c*2^e → c*2^e ≤ n+k → m < (c+4)*2^e → (c+4)*2^e ≤ m+k →
      b*(n+1).ascFactorial k ≠ a*(m+1).ascFactorial k := by
  intro a c e n m ap ab ad odd idx slow shigh he small bound ln un lm um eq
  have row := List.all_eq_true.mp checked a (List.mem_range.mpr ab)
  rw [if_pos ⟨ap,Nat.mod_eq_zero_of_dvd ad⟩] at row
  obtain ⟨j,cj⟩ := odd
  have h := List.all_eq_true.mp row j (List.mem_range.mpr (by omega))
  dsimp only at h
  rw [← cj,if_pos ⟨slow,shigh⟩,Bool.and_eq_true] at h
  have t := of_decide_eq_true h.1
  have lt : e < T := by
    by_contra! bad
    have z := Nat.mul_le_mul_left (Nat.dist (b*c^k) (a*(c+4)^k))
      (Nat.pow_le_pow_right (by decide : 0 < 2) bad)
    omega
  have z := List.all_eq_true.mp h.2 (e-4) (List.mem_range.mpr (by omega))
  have hl : b*(c*2^e+1-k).ascFactorial k ≤ a*((c+4)*2^e).ascFactorial k := by
    calc
      _ ≤ b*(n+1).ascFactorial k := Nat.mul_le_mul_left _ (Nat.ascFactorial_le _ (by omega))
      _ = _ := eq
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.ascFactorial_le _ (by omega))
  have hr : a*((c+4)*2^e+1-k).ascFactorial k ≤ b*(c*2^e).ascFactorial k := by
    calc
      _ ≤ a*(m+1).ascFactorial k := Nat.mul_le_mul_left _ (Nat.ascFactorial_le _ (by omega))
      _ = _ := eq.symm
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.ascFactorial_le _ (by omega))
  rw [Nat.sub_add_cancel he,if_pos ⟨bound,small,hl,hr⟩] at z
  have left : b*(n+1).ascFactorial k ∈
      (List.range k).map (fun i => b*(c*2^e-i).ascFactorial k) :=
    List.mem_map.mpr ⟨c*2^e-(n+1),List.mem_range.mpr (by omega), by
      rw [show c*2^e-(c*2^e-(n+1)) = n+1 by omega]⟩
  have right : a*(m+1).ascFactorial k ∈
      (List.range k).map (fun i => a*((c+4)*2^e-i).ascFactorial k) :=
    List.mem_map.mpr ⟨(c+4)*2^e-(m+1),List.mem_range.mpr (by omega),by
      rw [show (c+4)*2^e-((c+4)*2^e-(m+1)) = m+1 by omega]⟩
  have impossible := List.all_eq_true.mp (List.all_eq_true.mp z _ left) _ right
  simp [eq] at impossible

set_option maxRecDepth 4000 in
set_option maxHeartbeats 6500000 in
private lemma lengths5 (k : ℕ) (hk : 5 ≤ k) (last : k ≤ 8) :
    let b := lcmInterval 0 k / k
    ∀ a c e n m : ℕ, 0 < a → a < b → a ∣ b^2 → Odd c →
      c+4 ≤ 6*b*k/(b-a) → a*(c+3)^k < b*(c+1)^k → b*(c-1)^k < a*(c+5)^k →
      4 ≤ e → k < 2^e →
      Nat.dist (b*c^k) (a*(c+4)^k)*2^e ≤ (a+b)*(k*k)*(c+5)^(k-1) →
      n < c*2^e → c*2^e ≤ n+k → m < (c+4)*2^e → (c+4)*2^e ≤ m+k →
      b*(n+1).ascFactorial k ≠ a*(m+1).ascFactorial k := by
  dsimp only
  interval_cases k
  · rw [show lcmInterval 0 5 / 5 = 12 by decide +kernel]
    exact checked_length 5 12 11 (by decide +kernel)
  · rw [show lcmInterval 0 6 / 6 = 10 by decide +kernel]
    exact checked_length 6 10 17 (by decide +kernel)
  · rw [show lcmInterval 0 7 / 7 = 60 by decide +kernel]
    exact checked_length 7 60 15 (by decide +kernel)
  · rw [show lcmInterval 0 8 / 8 = 105 by decide +kernel]
    exact checked_length 8 105 16 (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 6500000 in
private lemma lengths9 (k : ℕ) (hk : 9 ≤ k) (last : k ≤ 10) :
    let b := lcmInterval 0 k / k
    ∀ a c e n m : ℕ, 0 < a → a < b → a ∣ b^2 → Odd c →
      c+4 ≤ 6*b*k/(b-a) → a*(c+3)^k < b*(c+1)^k → b*(c-1)^k < a*(c+5)^k →
      4 ≤ e → k < 2^e →
      Nat.dist (b*c^k) (a*(c+4)^k)*2^e ≤ (a+b)*(k*k)*(c+5)^(k-1) →
      n < c*2^e → c*2^e ≤ n+k → m < (c+4)*2^e → (c+4)*2^e ≤ m+k →
      b*(n+1).ascFactorial k ≠ a*(m+1).ascFactorial k := by
  dsimp only
  interval_cases k
  · rw [show lcmInterval 0 9 / 9 = 280 by decide +kernel]
    exact checked_length 9 280 18 (by decide +kernel)
  · rw [show lcmInterval 0 10 / 10 = 252 by decide +kernel]
    exact checked_length 10 252 15 (by decide +kernel)

private lemma finite_lengths (k : ℕ) (hk : 5 ≤ k) (last : k ≤ 10) :
    let b := lcmInterval 0 k / k
    ∀ a c e n m : ℕ, 0 < a → a < b → a ∣ b^2 → Odd c →
      c+4 ≤ 6*b*k/(b-a) → a*(c+3)^k < b*(c+1)^k → b*(c-1)^k < a*(c+5)^k →
      4 ≤ e → k < 2^e →
      Nat.dist (b*c^k) (a*(c+4)^k)*2^e ≤ (a+b)*(k*k)*(c+5)^(k-1) →
      n < c*2^e → c*2^e ≤ n+k → m < (c+4)*2^e → (c+4)*2^e ≤ m+k →
      b*(n+1).ascFactorial k ≠ a*(m+1).ascFactorial k := by
  rcases le_or_gt k 8 with h|h
  · exact lengths5 k hk h
  · exact lengths9 k h last

private lemma finite_range {n m k e : ℕ} (hk : 5 ≤ k) (he : 4 ≤ e) (nm : n+k ≤ m)
    (narrow : 2*k < 2^(e+1)) (nl : n/2^e < (n+k)/2^e) (ml : m/2^e < (m+k)/2^e)
    (nr : n/2^(e+1) = (n+k)/2^(e+1)) (mr : m/2^(e+1) = n/2^(e+1)+2)
    (mu : (m+k)/2^(e+1) = n/2^(e+1)+2)
    (miss : ¬ ∃ p a : ℕ, p.Prime ∧ p ≠ 2 ∧
      (n/p^a < (n+k)/p^a ↔ ¬ m/p^a < (m+k)/p^a)) :
    let b := lcmInterval 0 k / k
    11 ≤ k ∧ ∃ c a : ℕ, Odd c ∧ a ∈ Ico 1 b ∧ a ∣ b^2 ∧ (b-a)*(c+4) ≤ 6*b*k ∧
      a*(c+3)^k < b*(c+1)^k ∧ b*(c-1)^k < a*(c+5)^k ∧
      Nat.dist (b*c^k) (a*(c+4)^k)*2^e ≤ (a+b)*(k*k)*(c+5)^(k-1) ∧
      n < c*2^e ∧ c*2^e ≤ n+k ∧ m < (c+4)*2^e ∧ (c+4)*2^e ≤ m+k ∧
      lcmInterval n k = lcmInterval m k := by
  let b := lcmInterval 0 k / k
  let c := 2*(n/2^(e+1))+1
  have pos : 0 < k := by omega
  have bp : 0 < 2^e := by positivity
  have small : k < 2^e := by rw [pow_succ] at narrow; omega
  obtain ⟨kl,lf,lp⟩ := lcm_meta pos
  have bpos : 0 < b := Nat.div_pos (Nat.le_of_dvd lp kl) pos
  have bf : b ∣ k.factorial := (Nat.div_dvd_of_dvd kl).trans lf
  have hc : Odd c := ⟨_,rfl⟩
  obtain ⟨ln,un⟩ := centred bp nl (c:=n/2^(e+1))
      (by rw [pow_succ]) (by rw [← pow_succ]; exact nr.symm)
  obtain ⟨lm,um⟩ := centred bp ml (c:=n/2^(e+1)+2)
      (by rw [← pow_succ]; exact mr) (by rw [← pow_succ]; exact mu)
  rw [show 2*(n/2^(e+1)+2)+1 = c+4 by omega] at lm um
  have same := matched nl ml nr (mr.trans mu.symm) miss
  have lr (p i : ℕ) (hp : p.Prime) := (same p i hp).mp
  have rl (p i : ℕ) (hp : p.Prime) := (same p i hp).mpr
  have eq := Nat.dvd_antisymm (lcm_transfer lr) (lcm_transfer rl)
  obtain ⟨a,ap,ab,ad,rel⟩ :=
    quotient_pair pos nm bpos (quotient_cover pos rl) (quotient_cover pos lr)
  have idx := index_cap pos bp un lm um small nm ab rel
  obtain ⟨slow,shigh⟩ := slope_bounds pos ap bpos hc small ln un lm um rel
  have size := scale_cap pos bp hc bf ln un lm um small nm rel
  have big : 11 ≤ k := by
    by_contra! last
    have cap : c+4 ≤ 6*b*k/(b-a) := (Nat.le_div_iff_mul_le (by omega)).mpr (by
      rw [mul_comm];exact idx)
    exact finite_lengths k hk (by omega) a c e n m ap ab ad hc cap slow shigh he small size ln un lm um rel
  exact ⟨big,c,a,hc,mem_Ico.mpr ⟨ap,ab⟩,ad,idx,slow,shigh,size,ln,un,lm,um,eq⟩

private lemma shared {n m k c B : ℕ}
    (ln : n < c*B) (un : c*B ≤ n+k) (lm : m < (c+4)*B) (um : (c+4)*B ≤ m+k)
    (eq : lcmInterval n k = lcmInterval m k) :
    ¬ Disjoint ((Icc 1 k).image fun i => lcmInterval (c*B-i) k)
      ((Icc 1 k).image fun i => lcmInterval ((c+4)*B-i) k) := by
  intro dis
  refine (disjoint_left.mp dis) (a:=lcmInterval n k) ?_ ?_
  · exact mem_image.mpr ⟨c*B-n,mem_Icc.mpr ⟨by omega,by omega⟩,by
      rw [show c*B-(c*B-n) = n by omega]⟩
  · rw [eq]
    exact mem_image.mpr ⟨(c+4)*B-m,mem_Icc.mpr ⟨by omega,by omega⟩,by
      rw [show (c+4)*B-((c+4)*B-m) = m by omega]⟩

/-- The first pair two cells apart, with centres B and 5B.
For each fixed length k this is a finite test. -/
def H1 : Prop :=
  ∀ k : ℕ, 11 ≤ k →
    let b := lcmInterval 0 k / k
    ∀ a ∈ (b^2).divisors, a < b → 5 ≤ 6*b*k/(b-a) → a*4^k < b*2^k →
      ∀ e ∈ Icc 4 (Nat.log 2 ((a+b)*(k*k)*6^(k-1)/Nat.dist b (a*5^k))),
        k < 2^e →
        Disjoint ((Icc 1 k).image fun i => lcmInterval (2^e-i) k)
          ((Icc 1 k).image fun i => lcmInterval (5*2^e-i) k)

/-- Later pairs two cells apart, with centres cB and (c+4)B. The odd index and
the exponent now run over finite sets determined by k and a divisor. -/
def H2 : Prop :=
  ∀ k : ℕ, 11 ≤ k →
    let b := lcmInterval 0 k / k
    ∀ a ∈ (b^2).divisors, a < b →
      ∀ c ∈ Icc 3 (6*b*k/(b-a)-4), Odd c →
        a*(c+3)^k < b*(c+1)^k → b*(c-1)^k < a*(c+5)^k →
        ∀ e ∈ Icc 4 (Nat.log 2 ((a+b)*(k*k)*(c+5)^(k-1)/Nat.dist (b*c^k) (a*(c+4)^k))),
          k < 2^e →
          Disjoint ((Icc 1 k).image fun i => lcmInterval (c*2^e-i) k)
            ((Icc 1 k).image fun i => lcmInterval ((c+4)*2^e-i) k)

theorem main : H1 → H2 → OMA.R_Erdos677_erdos_677_R1_H4_R2_H2_R2_H2_R1.H4 := by
  intro initial later n m k e hk he sep narrow nl ml nr mr mu _ _
  have nm : n+k ≤ m := by omega
  by_contra miss
  let b := lcmInterval 0 k / k
  obtain ⟨bigk,c,a,hc,ha,ad,idx,slow,shigh,bd,ln,un,lm,um,eq⟩ :=
    finite_range hk he nm narrow nl ml nr mr mu miss
  obtain ⟨ap,ab⟩ := mem_Ico.mp ha
  change a < b at ab
  have pos : 0 < k := by omega
  have bp : 0 < b := by omega
  have bf : b ∣ k.factorial := (Nat.div_dvd_of_dvd (lcm_meta pos).1).trans (lcm_meta pos).2.1
  have fac : a ∈ (b^2).divisors := Nat.mem_divisors.mpr ⟨ad,by positivity⟩
  have cap : c+4 ≤ 6*b*k/(b-a) := (Nat.le_div_iff_mul_le (by omega)).mpr (by
    rw [mul_comm]; exact idx)
  have den := Nat.dist_pos_of_ne (leading_ne (a:=a) pos hc bf)
  have scale : e ∈ Icc 4
      (Nat.log 2 ((a+b)*(k*k)*(c+5)^(k-1)/Nat.dist (b*c^k) (a*(c+4)^k))) := by
    exact mem_Icc.mpr ⟨he,Nat.le_log_of_pow_le (by decide)
      ((Nat.le_div_iff_mul_le den).mpr (by rw [mul_comm];exact bd))⟩
  have small : k < 2^e := by rw [pow_succ] at narrow; omega
  apply shared ln un lm um eq
  by_cases one : c = 1
  · subst c
    simp only [one_pow,mul_one,one_mul] at scale ⊢
    exact initial k bigk a fac ab cap slow e scale small
  · have big : 3 ≤ c := by obtain ⟨i,hi⟩ := hc; omega
    exact later k bigk a fac ab c (mem_Icc.mpr ⟨big,Nat.le_sub_of_add_le cap⟩) hc slow shigh e scale small

end OMA.R_Erdos677_erdos_677_R1_H4_R2_H2_R2_H2_R1_H4_R1
