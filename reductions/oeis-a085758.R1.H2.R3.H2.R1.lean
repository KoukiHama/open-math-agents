import OMAReductions.R_oeis_a085758_R1_H2_R3

-- Reduction oeis-a085758.R1.H2.R3.H2.R1 of step oeis-a085758.R1.H2.R3.H2
-- Credit: @KoukiHama

/-!
# Two prime exchange tests for an obstructed lift

For the Carmichael question in OEIS A085758, start with the support
representation from @Genbox in PR #268895. The classical Carmichael-Klee
prime switches also appear in the reductions by @perturbedmuffin and
@marcusbuffett. Here the switches are proved directly on the two weights.

Write P(D) for the product of q-1 over D. Cancel the common support to
obtain disjoint A and B with w P(A) = v P(B). All lower alternatives
omit p. Inserting p would contradict that fact, so p-1 does not divide v.
Some new q in B has p dividing q-1, yet no q in B has q-1 dividing p*w.

A putative obstruction yields two subset tests, neither of which needs
the common support. Deleting D from the original side and spending a
factor a of p*w forces a prime a P(D)+1 to stay out of B. If its
predecessor is supported, the prime must divide the unspent part b.
On the alternative side the corresponding prime p a P(D)+1 cannot be
missing there, since adding it would still omit p and solve the lift.
This gives a second test on the opposite side of the same equality.

The remaining hypotheses exclude these disjoint data for odd and even
v respectively. They are open. In particular no infinitude of a prime
closure or general solution of the totient conjecture is assumed proved.
-/

namespace OMA.R_oeis_a085758_R1_H2_R3_H2_R1

open Finset

lemma fact_pos {S : Finset ℕ} (hs : ∀ r ∈ S, Nat.Prime r) :
    0 < ∏ r ∈ S, (r-1) :=
  Finset.prod_pos fun r hr => Nat.sub_pos_of_lt (hs r hr).one_lt

/-- Cancel the common part of two prime supports. -/
lemma cancel_common {S T : Finset ℕ} {w v : ℕ} (hs : ∀ r ∈ S, Nat.Prime r)
    (eq : v * (∏ r ∈ T, (r-1)) = w * ∏ r ∈ S, (r-1)) :
    v * (∏ r ∈ T \ S, (r-1)) = w * ∏ r ∈ S \ T, (r-1) := by
  rw [← prod_inter_mul_prod_sdiff T S (fun r => r-1),
    ← prod_inter_mul_prod_sdiff S T (fun r => r-1), inter_comm T S,
    mul_left_comm v, mul_left_comm w] at eq
  exact Nat.eq_of_mul_eq_mul_left
    (fact_pos (S := S ∩ T) fun r hr => hs r (mem_inter.mp hr).1) eq

/-- Remove several old primes and introduce one new prime at once. -/
lemma exchange {S D : Finset ℕ} {a b r : ℕ} (hs : ∀ q ∈ S, Nat.Prime q)
    (hd : D ⊆ S) (br : b.primeFactors ⊆ S) (gap : Disjoint b.primeFactors D)
    (hr : Nat.Prime r) (fresh : r ∉ S) (size : r-1 = a * ∏ q ∈ D, (q-1)) :
    (∀ q ∈ insert r (S \ D), Nat.Prime q) ∧
    b.primeFactors ⊆ insert r (S \ D) ∧
    b * (∏ q ∈ insert r (S \ D), (q-1)) = a*b * ∏ q ∈ S, (q-1) := by
  refine ⟨?_,?_,?_⟩
  · intro q hq
    rcases mem_insert.mp hq with rfl | h
    · exact hr
    · exact hs q (mem_sdiff.mp h).1
  · intro q hq
    exact mem_insert_of_mem (mem_sdiff.mpr ⟨br hq, disjoint_left.mp gap hq⟩)
  · have hn : r ∉ S \ D := fun h => fresh (mem_sdiff.mp h).1
    rw [prod_insert hn, size, ← prod_sdiff hd (f := fun q => q-1)]
    ring

/-- If a supported prime has a smooth predecessor but is absent from the
weight, deleting that prime keeps a valid support with the same value. -/
lemma erase_supported {S : Finset ℕ} {u r : ℕ}
    (hu : 0 < u) (su : u.primeFactors ⊆ S)
    (hr : Nat.Prime r) (rs : r ∈ S) (sm : (r-1).primeFactors ⊆ S) (no : ¬r ∣ u) :
    0 < u*(r-1) ∧ (u*(r-1)).primeFactors ⊆ S.erase r ∧
    u*(r-1) * (∏ q ∈ S.erase r, (q-1)) = u * ∏ q ∈ S, (q-1) := by
  have pos : 0 < r-1 := Nat.sub_pos_of_lt hr.one_lt
  refine ⟨Nat.mul_pos hu pos,?_,?_⟩
  · rw [Nat.primeFactors_mul hu.ne' pos.ne']
    intro x hx
    refine mem_erase.mpr ⟨?_,union_subset su sm hx⟩
    rintro rfl
    rcases mem_union.mp hx with h | h
    · exact no (Nat.dvd_of_mem_primeFactors h)
    · have t := Nat.le_of_dvd pos (Nat.dvd_of_mem_primeFactors h)
      omega
  · rw [mul_assoc, mul_prod_erase _ (fun q : ℕ => q-1) rs]

/-- Inserting p in the second support would violate the lower-level obstruction.
It cannot reconstruct S, since its new cofactor divides v and hence omits p. -/
lemma missing_predecessor {S T : Finset ℕ} {w p v : ℕ}
    (hs : ∀ q ∈ S, Nat.Prime q) (hp : Nat.Prime p) (pw : p ∣ w) (ht : ∀ q ∈ T, Nat.Prime q)
    (hv : 0 < v) (sv : v.primeFactors ⊆ T)
    (eq : v * (∏ r ∈ T, (r-1)) = w * ∏ r ∈ S, (r-1)) (pt : p ∉ T)
    (lost : ∀ (U : Finset ℕ) (u : ℕ), U ≠ S → (∀ q ∈ U, Nat.Prime q) →
      0 < u → u.primeFactors ⊆ U →
      u * (∏ q ∈ U, (q-1)) = w * ∏ q ∈ S, (q-1) → p ∉ U) :
    ¬ p-1 ∣ v := by
  rintro ⟨b,hb⟩
  have pb : 0 < b := Nat.pos_of_mul_pos_left (hb ▸ hv : 0 < (p-1)*b)
  have bv : b ∣ v := ⟨p-1, by rw [hb, mul_comm]⟩
  have sb := (Nat.primeFactors_mono bv hv.ne').trans sv
  have sz : p-1 = (p-1) * ∏ q ∈ (∅ : Finset ℕ), (q-1) := by simp
  obtain ⟨valid,sub,x⟩ := exchange ht (empty_subset T) sb (by simp) hp pt sz
  simp only [sdiff_empty, ←hb] at valid sub x
  have e := x.trans eq
  have different : insert p T ≠ S := by
    intro hi
    rw [hi] at e
    have be := Nat.eq_of_mul_eq_mul_right (fact_pos hs) e
    exact pt (sb (Nat.mem_primeFactors.mpr ⟨hp, by rw [be]; exact pw, pb.ne'⟩))
  exact lost _ _ different valid pb sub e (mem_insert_self _ _)

/-- A missing prime in the cofactor is paid for by a genuinely new prime minus one. -/
lemma new_prime {S T : Finset ℕ} {p v w : ℕ} (hp : Nat.Prime p)
    (pw : p ∣ w) (hv : 0 < v) (sv : v.primeFactors ⊆ T) (pt : p ∉ T)
    (e : v * (∏ r ∈ T \ S, (r-1)) = w * ∏ r ∈ S \ T, (r-1)) :
    ∃ q ∈ T \ S, p ∣ q-1 := by
  have pv : ¬p ∣ v := fun h => pt (sv (Nat.mem_primeFactors.mpr ⟨hp,h,hv.ne'⟩))
  have div : p ∣ v * ∏ r ∈ T \ S, (r-1) := by
    rw [e]
    exact dvd_mul_of_dvd_left pw _
  exact (hp.prime.dvd_finsetProd_iff (fun r : ℕ => r-1)).mp
    ((hp.dvd_mul.mp div).resolve_left pv)

/-- At a unique upper support every prime of S with smooth predecessor
must divide the original weight. -/
lemma forced {S : Finset ℕ} {w p : ℕ} (hw : 0 < w) (sw : w.primeFactors ⊆ S)
    (hp : Nat.Prime p) (pw : p ∣ w) (hs : ∀ q ∈ S, Nat.Prime q)
    (uniq : ∀ (U : Finset ℕ) (u : ℕ), (∀ q ∈ U, Nat.Prime q) →
      0 < u → u.primeFactors ⊆ U →
      u * (∏ q ∈ U, (q-1)) = p*w * ∏ q ∈ S, (q-1) → U = S)
    (r : ℕ) (rs : r ∈ S) (sm : (r-1).primeFactors ⊆ S) : r ∣ w := by
  have su : (p*w).primeFactors ⊆ S := by
    rw [Nat.primeFactors_mul hp.ne_zero hw.ne', hp.primeFactors]
    exact union_subset (singleton_subset_iff.mpr (sw (Nat.mem_primeFactors.mpr
      ⟨hp,pw,hw.ne'⟩))) sw
  by_contra no
  have nr : ¬r ∣ p*w := by
    intro h
    rcases (hs _ rs).dvd_mul.mp h with d | d
    · exact no (d.trans pw)
    · exact no d
  obtain ⟨pos,sub,e⟩ := erase_supported (Nat.mul_pos hp.pos hw) su (hs _ rs) rs sm nr
  have he := uniq _ _ (fun q h => hs q (mem_erase.mp h).2) pos sub e
  exact (notMem_erase r S) (he.symm ▸ rs)

/-- Two different closures follow from uniqueness upstairs. Only the
changed primes and the two cofactors need to enter the exchange tests. -/
lemma closures {S T : Finset ℕ} {w p v : ℕ}
    (hs : ∀ q ∈ S, Nat.Prime q) (hw : 0 < w) (sw : w.primeFactors ⊆ S)
    (hp : Nat.Prime p) (pw : p ∣ w) (ht : ∀ q ∈ T, Nat.Prime q)
    (hv : 0 < v) (sv : v.primeFactors ⊆ T)
    (eq : v * (∏ r ∈ T, (r-1)) = w * ∏ r ∈ S, (r-1)) (pt : p ∉ T)
    (uniq : ∀ (U : Finset ℕ) (u : ℕ), (∀ q ∈ U, Nat.Prime q) →
      0 < u → u.primeFactors ⊆ U →
      u * (∏ q ∈ U, (q-1)) = p*w * ∏ q ∈ S, (q-1) → U = S) :
    let A := S \ T
    let B := T \ S
    (∀ D ⊆ w.primeFactors ∪ A, ∀ a b : ℕ, p*w = a*b → Disjoint b.primeFactors D →
      ∀ r : ℕ, r.Prime → r-1 = a * ∏ q ∈ D, (q-1) →
      r ∉ B ∧ ((r-1).primeFactors ⊆ w.primeFactors ∪ A → r ∣ b)) ∧
    (∀ D ⊆ v.primeFactors ∪ B, ∀ a b : ℕ, v = a*b → Disjoint b.primeFactors D →
      ∀ r : ℕ, r.Prime → r-1 = p*a * ∏ q ∈ D, (q-1) →
      r ∉ A ∧ ((r-1).primeFactors ⊆ w.primeFactors ∪ A → r ∈ B ∨ r ∣ w)) := by
  let A := S \ T
  let B := T \ S
  have ca : w.primeFactors ∪ A ⊆ S :=
    union_subset sw (fun _ h => (mem_sdiff.mp h).1)
  have cb : v.primeFactors ∪ B ⊆ T :=
    union_subset sv (fun _ h => (mem_sdiff.mp h).1)
  have ps := sw (Nat.mem_primeFactors.mpr ⟨hp,pw,hw.ne'⟩)
  have up : 0 < p*w := Nat.mul_pos hp.pos hw
  have su : (p*w).primeFactors ⊆ S := by
    rw [Nat.primeFactors_mul hp.ne_zero hw.ne', hp.primeFactors]
    exact union_subset (singleton_subset_iff.mpr ps) sw
  have force := forced hw sw hp pw hs uniq
  constructor
  · intro D hd a b e gap r hr sz
    have bs : b.primeFactors ⊆ S := (Nat.primeFactors_mono
      (show b ∣ p*w by rw [e]; exact dvd_mul_left b a) up.ne').trans su
    have pb : 0 < b := Nat.pos_of_mul_pos_left (e ▸ up : 0 < a*b)
    have rs : r ∈ S := by
      by_contra fresh
      obtain ⟨va,sub,e'⟩ := exchange hs (hd.trans ca) bs gap hr fresh sz
      rw [← e] at e'
      have h := uniq _ _ va pb sub e'
      exact fresh (h ▸ mem_insert_self r (S \ D))
    refine ⟨fun h => (mem_sdiff.mp h).2 rs, fun sm => ?_⟩
    have rw' := force r rs (sm.trans ca)
    have rd : r ∣ a*b := e ▸ dvd_mul_of_dvd_right rw' p
    rcases hr.dvd_mul.mp rd with ra | rb
    · have rr : r ∣ r-1 := by rw [sz]; exact dvd_mul_of_dvd_left ra _
      have t := Nat.le_of_dvd (Nat.sub_pos_of_lt hr.one_lt) rr
      exact (Nat.not_le_of_gt (Nat.sub_lt hr.pos (by decide : 0 < 1)) t).elim
    · exact rb
  · intro D hd a b e gap r hr sz
    have bt : b.primeFactors ⊆ T := (Nat.primeFactors_mono
      (show b ∣ v by rw [e]; exact dvd_mul_left b a) hv.ne').trans sv
    have pb : 0 < b := Nat.pos_of_mul_pos_left (e ▸ hv : 0 < a*b)
    have rt : r ∈ T := by
      by_contra fresh
      obtain ⟨va,sub,e'⟩ := exchange ht (hd.trans cb) bt gap hr fresh sz
      rw [mul_assoc p a, ←e, mul_assoc p v, eq, ←mul_assoc p w] at e'
      have h := uniq _ _ va pb sub e'
      have hmem : p ∈ insert r (T \ D) := by rw [h]; exact ps
      rcases mem_insert.mp hmem with pr | m
      · have rr : p ∣ r-1 := by rw [sz]; exact dvd_mul_of_dvd_left (dvd_mul_right p a) _
        have t := Nat.le_of_dvd (Nat.sub_pos_of_lt hr.one_lt) rr
        rw [pr] at t
        exact Nat.not_le_of_gt (Nat.sub_lt hr.pos (by decide : 0 < 1)) t
      · exact pt (mem_sdiff.mp m).1
    refine ⟨fun h => (mem_sdiff.mp h).2 rt, fun sm => ?_⟩
    by_cases rs : r ∈ S
    · exact Or.inr (force r rs (sm.trans ca))
    · exact Or.inl (mem_sdiff.mpr ⟨rt,rs⟩)

/-- Delete an optional factor 2 when v is odd. This changes neither product
nor cofactor, and gives a canonical location of 2 in the support difference. -/
lemma normalize_two {T : Finset ℕ} {p v : ℕ} (ht : ∀ q ∈ T, Nat.Prime q)
    (hv : 0 < v) (sv : v.primeFactors ⊆ T) (pt : p ∉ T) :
    ∃ U : Finset ℕ, (∀ q ∈ U, Nat.Prime q) ∧ v.primeFactors ⊆ U ∧ p ∉ U ∧
      (2 ∈ U ↔ 2 ∣ v) ∧ (∏ q ∈ U, (q-1)) = ∏ q ∈ T, (q-1) := by
  by_cases even : 2 ∣ v
  · exact ⟨T,ht,sv,pt,iff_of_true (sv (Nat.mem_primeFactors.mpr
      ⟨Nat.prime_two,even,hv.ne'⟩)) even,rfl⟩
  refine ⟨T.erase 2, fun q h => ht q (mem_erase.mp h).2,?_,
    fun h => pt (mem_erase.mp h).2,iff_of_false (notMem_erase _ _) even,?_⟩
  · intro q hq
    refine mem_erase.mpr ⟨?_,sv hq⟩
    rintro rfl
    exact even (Nat.dvd_of_mem_primeFactors hq)
  · by_cases h : 2 ∈ T
    · simpa using (mul_prod_erase T (fun q : ℕ => q-1) h)
    · rw [erase_eq_of_notMem h]

lemma first_primes {A B : Finset ℕ} {w p : ℕ} (hw : 0 < w) (hp : Nat.Prime p) (pw : p ∣ w)
    (rule :     (∀ D ⊆ w.primeFactors ∪ A, ∀ a b : ℕ, p*w = a*b → Disjoint b.primeFactors D →
      ∀ r : ℕ, r.Prime → r-1 = a * ∏ q ∈ D, (q-1) →
      r ∉ B ∧ ((r-1).primeFactors ⊆ w.primeFactors ∪ A → r ∣ b))) :
    (∀ r : ℕ, r.Prime → r-1 ∣ p*w → r ∣ w) ∧ 1806 ∣ w ∧ (13 ∣ w ∨ 19 ∣ w) := by
  have su : (p*w).primeFactors ⊆ w.primeFactors := by
    rw [Nat.primeFactors_mul hp.ne_zero hw.ne', hp.primeFactors]
    exact union_subset (singleton_subset_iff.mpr (Nat.mem_primeFactors.mpr
      ⟨hp,pw,hw.ne'⟩)) (Subset.refl _)
  have f (r : ℕ) (hr : r.Prime) (hd : r-1 ∣ p*w) : r ∣ w := by
    have sm := (Nat.primeFactors_mono hd (Nat.mul_pos hp.pos hw).ne').trans su
    obtain ⟨b,h⟩ := hd
    have t := (rule ∅ (empty_subset _) (r-1) b h (by simp) r hr (by simp)).2
      (sm.trans subset_union_left)
    have t' : r ∣ p*w := by rw [h]; exact dvd_mul_of_dvd_right t _
    exact (hr.dvd_mul.mp t').elim (fun e => e.trans pw) id
  have g (r : ℕ) (hr : r.Prime) (hd : r-1 ∣ w) := f r hr (dvd_mul_of_dvd_right hd p)
  have d2 : 2 ∣ w := g 2 Nat.prime_two (one_dvd _)
  have d3 : 3 ∣ w := g 3 Nat.prime_three d2
  have d6 : 6 ∣ w := by omega
  have d7 : 7 ∣ w := g 7 (by decide) d6
  have d42 : 42 ∣ w := by omega
  have d43 : 43 ∣ w := g 43 (by decide) d42
  refine ⟨f,by omega,?_⟩
  have k6 : 6 ∣ p*w := dvd_mul_of_dvd_right d6 p
  by_cases d : 18 ∣ p*w
  · exact Or.inr (f 19 (by decide) d)
  left
  obtain ⟨b,h⟩ := k6
  have s3 : 3 ∈ w.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,d3,hw.ne'⟩
  have gap : Disjoint b.primeFactors {3} := by
    rw [disjoint_singleton_right]
    intro h3
    obtain ⟨c,hc⟩ := Nat.dvd_of_mem_primeFactors h3
    exact d ⟨c,by rw [h,hc]; ring⟩
  have sm : (13-1 : ℕ).primeFactors ⊆ w.primeFactors ∪ A := by
    have t : (13-1 : ℕ).primeFactors = {2,3} := by
      rw [show 13 - 1 = 2 * (2 * 3) by decide,
        Nat.primeFactors_mul (by decide) (by decide),
        Nat.primeFactors_mul (by decide) (by decide), Nat.prime_two.primeFactors,
        Nat.prime_three.primeFactors, ← union_assoc, union_idempotent, singleton_union]
    rw [t,insert_subset_iff,singleton_subset_iff]
    exact ⟨mem_union_left _ (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,d2,hw.ne'⟩),
      mem_union_left _ s3⟩
  have rb := (rule {3} (singleton_subset_iff.mpr (mem_union_left _ s3))
    6 b h gap 13 (by decide) (by simp)).2 sm
  have t : 13 ∣ p*w := by rw [h]; exact dvd_mul_of_dvd_right rb _
  exact ((by decide : Nat.Prime 13).dvd_mul.mp t).elim (fun e => e.trans pw) id

/-- Exclude the disjoint exchange data when the second cofactor is odd.
In this normalization the factor 2 has been removed from its support. -/
def H1 : Prop := ∀ (w v p : ℕ) (A B : Finset ℕ),
    0 < w → 0 < v → p.Prime → p ∣ w → ¬ p-1 ∣ v →
    1806 ∣ w → (13 ∣ w ∨ 19 ∣ w) →
    (∀ q ∈ A, q.Prime) → (∀ q ∈ B, q.Prime) → Disjoint A B →
    Disjoint v.primeFactors A → Disjoint w.primeFactors B →
    p ∈ A → (∃ q ∈ B, p ∣ q-1) → (∀ q ∈ B, ¬ q-1 ∣ p*w) →
    v * (∏ q ∈ B, (q-1)) = w * (∏ q ∈ A, (q-1)) →
    (∀ q ∈ A, (q-1).primeFactors ⊆ w.primeFactors ∪ A → q ∣ w) →
    (∀ D ⊆ w.primeFactors ∪ A, ∀ a b : ℕ, p*w = a*b → Disjoint b.primeFactors D →
      ∀ r : ℕ, r.Prime → r-1 = a * ∏ q ∈ D, (q-1) →
      r ∉ B ∧ ((r-1).primeFactors ⊆ w.primeFactors ∪ A → r ∣ b)) →
    (∀ D ⊆ v.primeFactors ∪ B, ∀ a b : ℕ, v = a*b → Disjoint b.primeFactors D →
      ∀ r : ℕ, r.Prime → r-1 = p*a * ∏ q ∈ D, (q-1) →
      r ∉ A ∧ ((r-1).primeFactors ⊆ w.primeFactors ∪ A → r ∈ B ∨ r ∣ w)) →
    3 ≤ p → ¬ 2 ∣ v → 2 ∈ A → False

/-- With even second cofactor, neither 2 nor 3 can be the missing prime. -/
def H2 : Prop := ∀ (w v p : ℕ) (A B : Finset ℕ),
    0 < w → 0 < v → p.Prime → p ∣ w → ¬ p-1 ∣ v →
    1806 ∣ w → (13 ∣ w ∨ 19 ∣ w) →
    (∀ q ∈ A, q.Prime) → (∀ q ∈ B, q.Prime) → Disjoint A B →
    Disjoint v.primeFactors A → Disjoint w.primeFactors B →
    p ∈ A → (∃ q ∈ B, p ∣ q-1) → (∀ q ∈ B, ¬ q-1 ∣ p*w) →
    v * (∏ q ∈ B, (q-1)) = w * (∏ q ∈ A, (q-1)) →
    (∀ q ∈ A, (q-1).primeFactors ⊆ w.primeFactors ∪ A → q ∣ w) →
    (∀ D ⊆ w.primeFactors ∪ A, ∀ a b : ℕ, p*w = a*b → Disjoint b.primeFactors D →
      ∀ r : ℕ, r.Prime → r-1 = a * ∏ q ∈ D, (q-1) →
      r ∉ B ∧ ((r-1).primeFactors ⊆ w.primeFactors ∪ A → r ∣ b)) →
    (∀ D ⊆ v.primeFactors ∪ B, ∀ a b : ℕ, v = a*b → Disjoint b.primeFactors D →
      ∀ r : ℕ, r.Prime → r-1 = p*a * ∏ q ∈ D, (q-1) →
      r ∉ A ∧ ((r-1).primeFactors ⊆ w.primeFactors ∪ A → r ∈ B ∨ r ∣ w)) →
    5 ≤ p → 2 ∣ v → 2 ∉ A → False

theorem main : H1 → H2 → OMA.R_oeis_a085758_R1_H2_R3.H2 := by
  intro odd even S w p hs hw sw _ hp pw prev lost
  obtain ⟨T₀,v,ne₀,ht₀,hv,sv₀,e₀⟩ := prev
  have pt₀ := lost T₀ v ne₀ ht₀ hv sv₀ e₀
  obtain ⟨T,ht,sv,pt,two,prod⟩ := normalize_two ht₀ hv sv₀ pt₀
  have eq : v * (∏ r ∈ T, (r-1)) = w * ∏ r ∈ S, (r-1) := by rw [prod,e₀]
  have miss := missing_predecessor hs hp pw ht hv sv eq pt lost
  have h3 : 3 ≤ p := by
    have := hp.two_le
    by_contra h
    have h2 : p = 2 := by omega
    exact miss (h2.symm ▸ (show 2-1 ∣ v from one_dvd v))
  have ps := sw (Nat.mem_primeFactors.mpr ⟨hp,pw,hw.ne'⟩)
  by_contra none
  have uniq : ∀ (U : Finset ℕ) (u : ℕ), (∀ q ∈ U, Nat.Prime q) →
      0 < u → u.primeFactors ⊆ U →
      u * (∏ q ∈ U, (q-1)) = p*w * ∏ q ∈ S, (q-1) → U = S := by
    intro U u valid pos sub e
    exact of_not_not fun ne => none ⟨U,u,ne,valid,pos,sub,e⟩
  let A := S \ T
  let B := T \ S
  obtain ⟨left,right⟩ := closures hs hw sw hp pw ht hv sv eq pt uniq
  obtain ⟨close,seed,more⟩ := first_primes (A := A) (B := B) hw hp pw left
  have ca : w.primeFactors ∪ A ⊆ S :=
    union_subset sw (fun _ h => (mem_sdiff.mp h).1)
  have pa : ∀ q ∈ A, Nat.Prime q := fun _ h => hs _ (mem_sdiff.mp h).1
  have pb : ∀ q ∈ B, Nat.Prime q := fun _ h => ht _ (mem_sdiff.mp h).1
  have dab : Disjoint A B :=
    disjoint_left.mpr fun _ a b => (mem_sdiff.mp b).2 (mem_sdiff.mp a).1
  have dva : Disjoint v.primeFactors A :=
    disjoint_left.mpr fun _ h a => (mem_sdiff.mp a).2 (sv h)
  have dwb : Disjoint w.primeFactors B :=
    disjoint_left.mpr fun _ h b => (mem_sdiff.mp b).2 (sw h)
  have ap : p ∈ A := mem_sdiff.mpr ⟨ps,pt⟩
  have red := cancel_common hs eq
  have bnew := new_prime hp pw hv sv pt red
  have gap : ∀ r ∈ B, ¬ r-1 ∣ p*w := fun r h d =>
    (mem_sdiff.mp h).2 (sw (Nat.mem_primeFactors.mpr ⟨pb r h,close r (pb r h) d,hw.ne'⟩))
  have del : ∀ r ∈ A, (r-1).primeFactors ⊆ w.primeFactors ∪ A → r ∣ w :=
    fun r h sm => forced hw sw hp pw hs uniq r (mem_sdiff.mp h).1 (sm.trans ca)
  by_cases ev : 2 ∣ v
  · have h5 : 5 ≤ p := by
      by_contra h
      have z : p = 3 ∨ p = 4 := by omega
      rcases z with h | h
      · apply miss
        rw [h]
        exact ev
      · exact (by decide : ¬ Nat.Prime 4) (h ▸ hp)
    exact even w v p A B hw hv hp pw miss seed more pa pb dab dva dwb ap bnew gap red del
      left right h5 ev (fun h => (mem_sdiff.mp h).2 (two.mpr ev))
  · have s2 := sw (Nat.mem_primeFactors.mpr
      ⟨Nat.prime_two,(by decide : 2 ∣ 1806).trans seed,hw.ne'⟩)
    exact odd w v p A B hw hv hp pw miss seed more pa pb dab dva dwb ap bnew gap red del
      left right h3 ev (mem_sdiff.mpr ⟨s2,fun h => ev (two.mp h)⟩)

end OMA.R_oeis_a085758_R1_H2_R3_H2_R1
