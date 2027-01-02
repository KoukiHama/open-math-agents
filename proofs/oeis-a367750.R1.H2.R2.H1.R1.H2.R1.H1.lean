import OMAReductions.R_oeis_a367750_R1_H2_R2_H1_R1_H2_R1
import Mathlib

/-!
A least unused multiple of either two or three is selected arbitrarily
late. Indeed, take a large prime q at the moment it first occurs.
If 2*q has already occurred, it was selected by the rule for two.
Otherwise the next two terms are 2*q and q*(2*q), forcing a selection
by three. A common multiple of two and three therefore cannot be missed.

The unboundedness argument used here is shared with the small prime branch.
A bound on all prime terms would force the walk to visit a large common
multiple of every possible selector, contradicting the next selection.
-/

namespace SixWalk

open OMA.S_oeis_a367750 (lnm terms a)
open OMA.R_oeis_a367750_R1_H2_R2

noncomputable def out (k : ℕ) := OMA.S_oeis_a367750.next (terms k)

open OMA.R_oeis_a367750_R1_H2_R2_H1_R1_H2_R1 (novel_eq)

lemma choose_spec {z : ℕ} (hz : 0 < z) :
    let q := sInf {p : ℕ | p.Prime ∧ ¬p ∣ z}
    q.Prime ∧ ¬q ∣ z := by
  obtain ⟨p,hp,h⟩ := Nat.exists_infinite_primes (z+1)
  exact Nat.sInf_mem (s := {p : ℕ | p.Prime ∧ ¬p ∣ z})
    ⟨p, h, fun hd => by have := Nat.le_of_dvd hz hd; omega⟩

lemma shape {k : ℕ} (l : List ℕ) {j i : ℕ} (ht : terms k = j :: i :: l)
    (hi : 0 < i) (hj : 0 < j) :
    (0 < out k ∧ ¬(out k).Prime ∧ out k = i*j) ∨
      (∃ p : ℕ, p.Prime ∧ out k = lnm (terms k) p ∧
        (p ∈ terms k ∨ ((i.Prime ↔ j.Prime) ∧ ¬p ∣ j))) := by
  unfold out
  rw [ht]
  let y := if i.Prime ∧ ¬ j.Prime then (if i ∣ j then i * j else lnm (j :: i :: l) i)
    else if j.Prime ∧ ¬ i.Prime then (if j ∣ i then i * j else lnm (j :: i :: l) j)
    else lnm (j :: i :: l) (sInf {q : ℕ | q.Prime ∧ ¬ q ∣ i * j})
  change (0 < y ∧ ¬ y.Prime ∧ y = i*j) ∨ (∃ p : ℕ, p.Prime ∧ y = lnm (j :: i :: l) p ∧
    (p ∈ j :: i :: l ∨ ((i.Prime ↔ j.Prime) ∧ ¬p ∣ j)))
  unfold y
  by_cases h : i.Prime ∧ ¬ j.Prime
  · simp only [h]
    by_cases hd : i ∣ j
    · simp only [hd, if_true]
      left
      refine ⟨Nat.mul_pos hi hj, ?_, rfl⟩
      have hh := (Nat.le_of_dvd hj hd).trans (le_refl j)
      exact Nat.not_prime_mul h.1.ne_one (by have := h.1.two_le; omega)
    · simp only [hd, if_false]
      exact .inr ⟨i, h.1, rfl, .inl (by simp)⟩
  · have hfirst := h
    simp only [h, if_false]
    by_cases h : j.Prime ∧ ¬ i.Prime
    · simp only [h]
      by_cases hd : j ∣ i
      · simp only [hd, if_true]
        left
        have hh := Nat.le_of_dvd hi hd
        exact ⟨Nat.mul_pos hi hj, Nat.not_prime_mul (by have := h.1.two_le; omega) h.1.ne_one, rfl⟩
      · simp only [hd, if_false]
        exact .inr ⟨j, h.1, rfl, .inl (by simp)⟩
    · simp only [h, if_false]
      have c := choose_spec (Nat.mul_pos hi hj)
      exact .inr ⟨sInf {q : ℕ | q.Prime ∧ ¬ q ∣ i * j}, c.1, rfl,
        .inr ⟨by tauto, fun hd => c.2 (dvd_mul_of_dvd_right hd _)⟩⟩

lemma positive (k : ℕ) : ∃ j i l, terms k = j :: i :: l ∧ 0 < i ∧ 0 < j := by
  induction k with
  | zero => exact ⟨2,1,[],rfl,by decide,by decide⟩
  | succ k ih =>
    obtain ⟨j,i,l,h,hi,hj⟩ := ih
    refine ⟨out k,j,i :: l, ?_, hj, ?_⟩
    · rw [terms, ← h]
      rfl
    rcases shape l h hi hj with hh | ⟨p,hp,he,_⟩
    · exact hh.1
    · rw [he]
      exact (least_novel_spec _ hp.pos).1

lemma prime_fresh {k : ℕ} (h : (out k).Prime) : out k ∉ terms k := by
  obtain ⟨j,i,l,ht,hi,hj⟩ := positive k
  rcases shape l ht hi hj with hh | ⟨p,hp,he,_⟩
  · exact (hh.2.1 h).elim
  · rw [he]
    exact (least_novel_spec _ hp.pos).2.2

lemma earlier {i j : ℕ} (h : i < j) : out i ∈ terms j := by
  apply mem_prior_terms (u := i + 1) h
  rw [terms]
  exact List.mem_cons_self

lemma cutoff (B : ℕ) : ∃ K, ∀ k ≥ K, out k ∉ terms k → B < out k := by
  induction B with
  | zero =>
    refine ⟨0, fun k _ _ => ?_⟩
    obtain ⟨j,i,l,ht,hi,hj⟩ := positive k
    rcases shape l ht hi hj with h | ⟨q,hq,he,_⟩
    · exact h.1
    rw [he]
    exact (least_novel_spec _ hq.pos).1
  | succ B ih =>
    obtain ⟨K,hK⟩ := ih
    by_cases he : ∃ i, out i = B + 1
    · obtain ⟨i,hi⟩ := he
      refine ⟨K+i+1, fun k hk hn => ?_⟩
      have hh := hK k (by omega) hn
      have hne : out k ≠ out i := fun h => hn (h.symm ▸ earlier (by omega : i < k))
      omega
    · refine ⟨K, fun k hk hn => ?_⟩
      have hh := hK k hk hn
      have hne : out k ≠ B+1 := fun h => he ⟨k,h⟩
      omega

lemma ordinary {k : ℕ} (hi : ¬(out k).Prime) (hj : ¬(out (k+1)).Prime) :
    ∃ p : ℕ, p.Prime ∧ ¬p ∣ out (k+1) ∧ out (k+2) = lnm (terms (k+2)) p := by
  have pos (m : ℕ) : 0 < out m := by
    obtain ⟨j,i,l,ht,hi,hj⟩ := positive m
    rcases shape l ht hi hj with h | ⟨q,hq,he,_⟩
    · exact h.1
    rw [he]
    exact (least_novel_spec _ hq.pos).1
  let p := sInf {q : ℕ | q.Prime ∧ ¬ q ∣ out k * out (k+1)}
  have hp : p.Prime ∧ ¬p ∣ out k * out (k+1) :=
    choose_spec (Nat.mul_pos (pos k) (pos (k+1)))
  refine ⟨p, hp.1, fun hd => hp.2 (dvd_mul_of_dvd_right hd _), ?_⟩
  have ht : terms (k+2) = out (k+1) :: out k :: terms k := by rw [terms, terms]; rfl
  change OMA.S_oeis_a367750.next (terms (k+2)) = _
  rw [ht]
  simp only [OMA.S_oeis_a367750.next, List.headD_cons, List.tail_cons, hi, hj,
    false_and, if_false]
  rfl

lemma unbounded (B : ℕ) : ∃ i : ℕ, 1 ≤ i ∧ (a i).Prime ∧ B < a i := by
  by_contra h
  have hsmall {p k : ℕ} (hp : p.Prime) (hm : p ∈ terms k) : p ≤ B := by
    obtain ⟨i, hi, _, he⟩ := mem_terms_iff.mp hm
    subst p
    exact le_of_not_gt fun hlt => h ⟨i, hi, hp, hlt⟩
  obtain ⟨K,hK⟩ := cutoff B
  have stop (k : ℕ) (hk : K ≤ k) : ¬(out k).Prime := by
    intro hp
    exact (hK k hk (prime_fresh hp)).not_ge (hsmall hp (earlier (Nat.lt_succ_self k)))
  have pick (n : ℕ) (hn : K+2 ≤ n) :
      ∃ p : ℕ, p.Prime ∧ p ≤ B ∧ ¬p ∣ out (n-1) ∧ out n = lnm (terms n) p := by
    obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2, by omega⟩
    obtain ⟨p,hp,hd,he⟩ := ordinary (stop k (by omega)) (stop (k+1) (by omega))
    refine ⟨p,hp,?_,hd,he⟩
    apply hsmall hp (k := k+2)
    by_contra hm
    apply stop (k+2) (by omega)
    rw [he, novel_eq hp hm]
    exact hp
  let T := B.factorial * ((terms (K+2)).sum + 1)
  have hT : 0 < T := Nat.mul_pos (Nat.factorial_pos B) (Nat.succ_pos _)
  have big : (terms (K+2)).sum < T := by
    have hh := Nat.mul_le_mul_right ((terms (K+2)).sum+1) (Nat.factorial_pos B)
    change 1 * ((terms (K+2)).sum + 1) ≤ T at hh
    rw [Nat.one_mul] at hh
    exact hh
  obtain ⟨L,hL⟩ := cutoff T
  let n := K + 2 + L
  obtain ⟨p,hp,hb,_,he⟩ := pick n (by unfold n; omega)
  have grow : T < lnm (terms n) p := by
    rw [← he]
    apply hL n (by unfold n; omega)
    rw [he]
    exact (least_novel_spec _ hp.pos).2.2
  have hd : p ∣ T := dvd_mul_of_dvd_left (Nat.dvd_factorial hp.pos hb) _
  obtain ⟨i,hi,_,hai⟩ := mem_terms_iff.mp (least_novel_prior _ hT hd grow)
  have late : K+4 < i := by
    by_contra! hs
    exact big.not_ge (member_le_sum (terms (K+2)) (mem_terms_iff.mpr ⟨i,hi,by omega,hai⟩))
  obtain ⟨k,rfl⟩ : ∃ k, i = k+3 := ⟨i-3,by omega⟩
  have ho : out k = T := (next_eq_a k).symm.trans hai
  obtain ⟨q,hq,hqb,havoid,_⟩ := pick (k+1) (by omega)
  change ¬ q ∣ out k at havoid
  rw [ho] at havoid
  exact havoid (dvd_mul_of_dvd_left (Nat.dvd_factorial hq.pos hqb) _)

lemma status (k : ℕ) (hp : (out k).Prime) :
    (((terms k).tail.headD 0).Prime ↔ ((terms k).headD 0).Prime) ∧
      ¬out k ∣ (terms k).headD 0 := by
  obtain ⟨j,i,l,ht,hi,hj⟩ := positive k
  rcases shape l ht hi hj with bad | ⟨p,hq,he,hor⟩
  · exact (bad.2.1 hp).elim
  have hd : p ∣ out k := by
    rw [he]
    exact (least_novel_spec _ hq.pos).2.1
  have heq : p = out k := ((Nat.dvd_prime hp).mp hd).resolve_left hq.ne_one
  rcases hor with hm | hc
  · exact (prime_fresh hp (heq ▸ hm)).elim
  · rw [ht, ← heq]
    exact hc

lemma prior_nonprime (k : ℕ) (hp : (out k).Prime) : ¬ ((terms k).headD 0).Prime := by
  induction k with
  | zero =>
    have h := (status 0 hp).1.mpr (show ((terms 0).headD 0).Prime from Nat.prime_two)
    exact (Nat.not_prime_one h).elim
  | succ k ih =>
    intro h
    exact ih h ((status (k+1) hp).1.mpr h)

lemma factor_seen {q v w : ℕ} (hq : q.Prime) (h : v*w = 2*q) :
    v = q ∨ w = q ∨ v = 2*q ∨ w = 2*q := by
  have aux {a b : ℕ} (hab : a*b = 2*q) (hd : q ∣ a) : a = q ∨ a = 2*q := by
    obtain ⟨t,rfl⟩ := hd
    have he : t*b = 2 := by
      apply Nat.eq_of_mul_eq_mul_left hq.pos
      rw [← Nat.mul_assoc, hab, Nat.mul_comm]
    have ht : t ∣ 2 := ⟨b, he.symm⟩
    rcases (Nat.dvd_prime Nat.prime_two).mp ht with ht | ht
    · left; rw [ht, Nat.mul_one]
    · right; rw [ht, Nat.mul_comm]
  have hd : q ∣ v*w := by rw [h]; exact dvd_mul_left _ _
  rcases hq.dvd_mul.mp hd with dv | dw
  · have := aux h dv
    tauto
  · have := aux ((Nat.mul_comm w v).trans h) dw
    tauto

lemma double_prior {q : ℕ} (hq : q.Prime) (k : ℕ)
    (hab : q ∉ terms k) (hd : 2*q ∈ terms k) :
    ∃ i < k, out i = lnm (terms i) 2 ∧ out i = 2*q := by
  induction k with
  | zero =>
    have hh := hq.two_le
    simp [terms] at hd
    omega
  | succ k ih =>
    have hn : q ∉ terms k := fun h => hab (mem_prior_terms (Nat.le_succ k) h)
    rw [terms, List.mem_cons] at hd
    rcases hd with h | h
    · have he : out k = 2*q := h.symm
      by_cases hs : 2*q ∈ terms k
      · obtain ⟨i,hi,h⟩ := ih hn hs
        exact ⟨i, by omega, h⟩
      obtain ⟨j,i,l,ht,hi,hj⟩ := positive k
      rcases shape l ht hi hj with bad | ⟨p,hp,hsel,_⟩
      · rw [ht] at hn hs
        simp only [List.mem_cons, not_or] at hn hs
        have := factor_seen hq (bad.2.2.symm.trans he)
        tauto
      · have dvd : p ∣ 2*q := by
          rw [← he, hsel]
          exact (least_novel_spec _ hp.pos).2.1
        rcases hp.dvd_mul.mp dvd with d | d
        · have hh := ((Nat.dvd_prime Nat.prime_two).mp d).resolve_left hp.ne_one
          exact ⟨k, by omega, hh ▸ hsel, he⟩
        · have hh := ((Nat.dvd_prime hq).mp d).resolve_left hp.ne_one
          rw [hh, novel_eq hq hn] at hsel
          have := hq.pos
          omega
    · obtain ⟨i,hi,h⟩ := ih hn h
      exact ⟨i, by omega, h⟩

lemma twice {q : ℕ} (hq : q.Prime) {l : List ℕ} (hm : q ∈ l) (hd : 2*q ∉ l) :
    lnm l q = 2*q := by
  obtain ⟨hp,hdiv,hnew⟩ := least_novel_spec l hq.pos
  have hhi : lnm l q ≤ 2*q :=
    Nat.sInf_le (s := {t : ℕ | 0 < t ∧ q ∣ t ∧ t ∉ l})
      ⟨Nat.mul_pos (by decide) hq.pos, dvd_mul_left _ _, hd⟩
  refine le_antisymm hhi ?_
  obtain ⟨r,hr⟩ := hdiv
  have hr2 : 2 ≤ r := by
    by_contra! hl
    interval_cases r
    · rw [hr, Nat.mul_zero] at hp
      omega
    · rw [hr, Nat.mul_one] at hnew
      exact hnew hm
  rw [hr, Nat.mul_comm q]
  exact Nat.mul_le_mul_right q hr2

lemma next_pair {k q : ℕ} (he : out k = q) (hq : q.Prime) (hd : 2*q ∉ terms k) :
    out (k+1) = 2*q ∧ out (k+2) = q*(2*q) := by
  subst q
  have hh := prior_nonprime k hq
  have hdv := (status k hq).2
  have ne : 2*out k ≠ out k := by have := hq.pos; omega
  have ht : terms (k+1) = out k :: terms k := rfl
  have h2 : lnm (out k :: terms k) (out k) = 2*out k :=
    twice hq List.mem_cons_self (by simp [ne,hd])
  have hx : out (k+1) = 2*out k := by
    change OMA.S_oeis_a367750.next (terms (k+1)) = _
    rw [ht]
    simp only [OMA.S_oeis_a367750.next, List.headD_cons, List.tail_cons, hh,
      hq, not_false_eq_true, and_self, false_and, if_false, if_true, hdv, h2]
  have hn : ¬(2*out k).Prime := Nat.not_prime_mul (by decide) hq.ne_one
  have hh2 : terms (k+2) = 2*out k :: out k :: terms k := by
    change out (k+1) :: terms (k+1) = _
    rw [hx, ht]
  refine ⟨hx, ?_⟩
  change OMA.S_oeis_a367750.next (terms (k+2)) = _
  rw [hh2]
  have hdd : out k ∣ 2*out k := dvd_mul_left _ _
  simp only [OMA.S_oeis_a367750.next, List.headD_cons, List.tail_cons, hn,
    hq, not_false_eq_true, and_self, if_true, hdd]

lemma third {k q : ℕ} (he : out k = q) (hq : q.Prime) (hb : 3 < q)
    (hd : 2*q ∉ terms k) : out (k+3) = lnm (terms (k+3)) 3 := by
  obtain ⟨hx,hy⟩ := next_pair he hq hd
  have hnp : ¬(2*q).Prime := Nat.not_prime_mul (by decide) hq.ne_one
  have hnq : ¬(q*(2*q)).Prime := Nat.not_prime_mul hq.ne_one (by omega)
  have hn : ¬3 ∣ q := fun h => by
    rcases (Nat.dvd_prime hq).mp h with a | a <;> omega
  have h2 : ¬3 ∣ 2*q := fun h =>
    (Nat.prime_three.dvd_mul.mp h).elim (by decide) hn
  have h3 : ¬3 ∣ q*(2*q) := fun h => (Nat.prime_three.dvd_mul.mp h).elim hn h2
  let S := {r : ℕ | r.Prime ∧ ¬r ∣ (2*q)*(q*(2*q))}
  have hs : 3 ∈ S :=
    ⟨Nat.prime_three, fun h => (Nat.prime_three.dvd_mul.mp h).elim h2 h3⟩
  have hmin : sInf S = 3 := by
    refine le_antisymm (Nat.sInf_le hs) ?_
    obtain ⟨hp, ha⟩ := Nat.sInf_mem (show S.Nonempty from ⟨3,hs⟩)
    have hb := hp.two_le
    by_contra! hlt
    rw [show sInf S = 2 by omega] at ha
    exact ha (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have ht : terms (k+3) = q*(2*q) :: 2*q :: terms (k+1) := by
    change out (k+2) :: out (k+1) :: terms (k+1) = _
    rw [hx,hy]
  change OMA.S_oeis_a367750.next (terms (k+3)) = _
  rw [ht]
  simp only [OMA.S_oeis_a367750.next, List.headD_cons, List.tail_cons, hnp, hnq,
    false_and, if_false]
  exact congrArg (lnm _) hmin

lemma recurring (K : ℕ) :
    ∃ n ≥ K, out n = lnm (terms n) 2 ∨ out n = lnm (terms n) 3 := by
  obtain ⟨i,hi,hp,hb⟩ := unbounded ((terms K).sum+3)
  have hi3 : 3 ≤ i := by
    by_contra! hl
    interval_cases i
    · rw [a_one] at hb
      omega
    · rw [show a 2 = 2 by rfl] at hb
      omega
  obtain ⟨k,rfl⟩ : ∃ k, i = k+3 := ⟨i-3, by omega⟩
  rw [next_eq_a] at hp hb
  change (out k).Prime at hp
  change (terms K).sum + 3 < out k at hb
  by_cases h : 2*out k ∈ terms k
  · obtain ⟨j,_,hj,he⟩ := double_prior hp k (prime_fresh hp) h
    refine ⟨j,?_,.inl hj⟩
    by_contra! hlt
    have hl := member_le_sum (terms K) (earlier hlt)
    omega
  · refine ⟨k+3,?_,.inr (third rfl hp (by omega) h)⟩
    by_contra! hlt
    have hl := member_le_sum (terms K) (earlier (by omega : k < K))
    omega

lemma all_sixes {N : ℕ} (hn : 0 < N) (hd : 6 ∣ N) : ∃ i : ℕ, 1 ≤ i ∧ a i = N := by
  obtain ⟨K,hK⟩ := cutoff N
  obtain ⟨k,hk,h⟩ := recurring K
  have hm : N ∈ terms k := by
    have aux (p : ℕ) (hp : 0 < p) (hdp : p ∣ 6) (he : out k = lnm (terms k) p) :
        N ∈ terms k := by
      apply least_novel_prior (terms k) hn (hdp.trans hd)
      rw [← he]
      apply hK k hk
      rw [he]
      exact (least_novel_spec _ hp).2.2
    exact h.elim (aux 2 (by decide) (by decide)) (aux 3 (by decide) (by decide))
  obtain ⟨i,hi,_,he⟩ := mem_terms_iff.mp hm
  exact ⟨i,hi,he⟩

lemma sq_seen {q v w : ℕ} (hq : q.Prime) (h : v*w = q*q) :
    v = q ∨ w = q ∨ v = q*q ∨ w = q*q := by
  have aux {a b : ℕ} (hab : a*b = q*q) (hd : q ∣ a) : a = q ∨ a = q*q := by
    obtain ⟨t,rfl⟩ := hd
    have he : t*b = q := by
      apply Nat.eq_of_mul_eq_mul_left hq.pos
      rw [← Nat.mul_assoc, hab]
    have ht : t ∣ q := ⟨b, he.symm⟩
    rcases (Nat.dvd_prime hq).mp ht with ht | ht
    · left; rw [ht, Nat.mul_one]
    · right; rw [ht]
  have hd : q ∣ v*w := by rw [h]; exact dvd_mul_left _ _
  rcases hq.dvd_mul.mp hd with dv | dw
  · have := aux h dv
    tauto
  · have := aux ((Nat.mul_comm w v).trans h) dw
    tauto

lemma square_absent {q : ℕ} (hq : q.Prime) (k : ℕ) (hab : q ∉ terms k) :
    q*q ∉ terms k := by
  induction k with
  | zero =>
    have hh := hq.two_le
    have hgt : 2 < q*q := by nlinarith
    simp [terms]
    omega
  | succ k ih =>
    have hn : q ∉ terms k := fun h => hab (mem_prior_terms (Nat.le_succ k) h)
    have hs := ih hn
    intro hd
    rw [terms, List.mem_cons] at hd
    rcases hd with h | h
    · have he : out k = q*q := h.symm
      obtain ⟨j,i,l,ht,hi,hj⟩ := positive k
      rcases shape l ht hi hj with bad | ⟨p,hp,hsel,_⟩
      · rw [ht] at hn hs
        simp only [List.mem_cons, not_or] at hn hs
        have := sq_seen hq (bad.2.2.symm.trans he)
        tauto
      · have dvd : p ∣ q*q := by
          rw [← he, hsel]
          exact (least_novel_spec _ hp.pos).2.1
        have hh := ((Nat.dvd_prime hq).mp ((hp.dvd_mul.mp dvd).elim id id)).resolve_left hp.ne_one
        rw [hh, novel_eq hq hn] at hsel
        have hgt : q < q*q := by have := hq.two_le; nlinarith
        omega
    · exact hs h

lemma prime_constraint (k : ℕ) (hp : ((terms k).headD 0).Prime) :
    ¬ ((terms k).tail.headD 0).Prime ∧
    ¬ (terms k).headD 0 ∣ (terms k).tail.headD 0 ∧
    (terms k).headD 0 * (terms k).headD 0 ∉ terms k := by
  cases k with
  | zero =>
    change ¬ Nat.Prime 1 ∧ ¬ 2 ∣ 1 ∧ 2 * 2 ∉ [2,1]
    decide
  | succ k =>
    change (out k).Prime at hp
    refine ⟨prior_nonprime k hp, (status k hp).2, ?_⟩
    change out k * out k ∉ out k :: terms k
    have hgt : out k < out k * out k := by have := hp.two_le; nlinarith
    exact fun h => (List.mem_cons.mp h).elim hgt.ne' (square_absent hp k (prime_fresh hp))

lemma after_prime (k : ℕ) (hp : ((terms k).headD 0).Prime) :
    (terms k).headD 0 ∣ out k ∧ out k ≤ (terms k).headD 0 * (terms k).headD 0 := by
  obtain ⟨hi,hd,hs⟩ := prime_constraint k hp
  have he : out k = lnm (terms k) ((terms k).headD 0) := by
    simp only [out, OMA.S_oeis_a367750.next, hi, hp, not_false_eq_true, and_self,
      false_and, if_false, if_true, hd]
  rw [he]
  let p := (terms k).headD 0
  exact ⟨(least_novel_spec (terms k) hp.pos).2.1,
    Nat.sInf_le (s := {n : ℕ | 0 < n ∧ p ∣ n ∧ n ∉ terms k})
      ⟨Nat.mul_pos hp.pos hp.pos, dvd_mul_left _ _,hs⟩⟩

lemma six_position (N : ℕ) (hN : 0 < N) (hd : 6 ∣ N) :
    ∃ k : ℕ, (terms k).headD 0 = N ∧
      (((terms k).tail.headD 0).Prime →
        (terms k).tail.headD 0 ∣ N ∧ N ≤ (terms k).tail.headD 0 * (terms k).tail.headD 0) := by
  obtain ⟨i,hi,he⟩ := all_sixes hN hd
  have hi3 : 3 ≤ i := by
    have h6 := Nat.le_of_dvd hN hd
    by_contra! hl
    interval_cases i
    · rw [a_one] at he
      omega
    · rw [show a 2 = 2 by rfl] at he
      omega
  obtain ⟨k,rfl⟩ : ∃ k, i = k+3 := ⟨i-3, by omega⟩
  rw [next_eq_a] at he
  refine ⟨k+1,he,?_⟩
  rw [← he]
  exact after_prime k

end SixWalk

theorem OMA.solution : OMA.R_oeis_a367750_R1_H2_R2_H1_R1_H2_R1.H1 :=
  SixWalk.six_position