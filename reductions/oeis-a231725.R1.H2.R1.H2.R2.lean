import OMAReductions.R_oeis_a231725_R1_H2_R1

-- Reduction oeis-a231725.R1.H2.R1.H2.R2 of step oeis-a231725.R1.H2.R1.H2
-- Credit: @MonMothma1ABY

/-!
A dyadic sieve for the plus sign in Zhi-Wei Sun, arXiv:1312.1166, Conjecture 1.3(i).

Write a(k) = n + k + 2^k. In each band 2^j ≤ k < min(n, 2^(j+1)), record the
classes of k-1 modulo 6 where a(k) is prime (P) or five times a prime (Q).
Both types are coprime to 6. The factorial sieve below leaves only two classes.

An input carries weight 2^j until its first band with a prime, inclusive.
Over a batch of inputs let W sum the weights, F sum the weighted sizes of
P ∪ Q, and G sum the weighted correction max(|Q|, 1[|P| = 2]). H1 asks for
a lower bound on the relaxed count F. H2 bounds the correction G from above.
Both are open estimates. Neither asks for a witness at any individual input.

At most one unit per band remains after correction, and a remaining unit
requires a prime. Summing over bands gives T + 2F ≤ L + W + 2G, with T
the final weight and L the batch size. As L ≤ M/8, the two estimates give
6T ≤ 6L + 11M < 12M. A single unresolved input would contribute 2M.
-/

namespace OMA.R_oeis_a231725_R1_H2_R1_H2_R2

open Finset

lemma twoStep {p k d : ℕ} (hp : p.Prime) (hk : 0 < k) (hd : p-1 ∣ d) :
    2 ^ (k+d) ≡ 2 ^ k [MOD p] := by
  by_cases ht : p = 2
  · subst p
    rw [Nat.ModEq, Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega : k + d ≠ 0)),
        Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 hk.ne')]
  have hc : Nat.Coprime 2 p := (hp.coprime_iff_not_dvd.mpr (by
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 2) h
    have := hp.two_le
    omega)).symm
  obtain ⟨r, rfl⟩ := hd
  have ht' := Nat.ModEq.pow_totient hc
  rw [Nat.totient_prime hp] at ht'
  rw [pow_add, pow_mul]
  simpa using (ht'.pow r).mul_left (2^k)

lemma blockSum (f : ℕ → ℕ) (a b : ℕ) :
    ∑ j ∈ range (a * b), f j =
      ∑ i ∈ range b, ∑ t ∈ range a, f (i + b * t) := by
  rw [sum_comm]
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]
    simp [mul_comm a, add_comm (b * a)]

lemma shiftSun (n t p : ℕ) (hp : p.Prime) (x d : ℕ) (hd : p-1 ∣ d) :
    n + (t + (x+d) + 1) + 2^(t + (x+d) + 1) ≡
      (n + (t + x + 1) + 2^(t+x+1)) + d [MOD p] := by
  rw [show t + (x + d) + 1 = (t + x + 1) + d by omega,
    ← add_assoc n, add_right_comm (n + (t + x + 1)) (2^(t+x+1))]
  exact (twoStep (k:=t+x+1) hp (by omega) hd).add_left _

lemma relPrime (r a : ℕ) :
    Nat.Coprime r.factorial a ↔ ∀ q : ℕ, q.Prime → q ≤ r → ¬q ∣ a := by
  refine ⟨fun h q hq hr => hq.coprime_iff_not_dvd.mp
    (h.of_dvd_left (hq.dvd_factorial.mpr hr)), fun h => ?_⟩
  exact Nat.coprime_of_dvd fun q hq hdiv => h q hq (hq.dvd_factorial.mp hdiv)

lemma goodRow (r a : ℕ) (hp : (r+1).Prime) :
    #{i ∈ range (r+1) | ¬ (r+1) ∣ a + r.factorial * i} = r := by
  let f := fun i : ℕ => (a + r.factorial * i) % (r+1)
  have hinj : Set.InjOn f ↑(range (r+1)) := by
    intro i hi j hj h
    have hc : Nat.Coprime (r+1) r.factorial :=
      hp.coprime_iff_not_dvd.mpr (by rw [hp.dvd_factorial]; omega)
    have hh : a + r.factorial * i ≡ a + r.factorial * j [MOD (r+1)] := h
    have he := Nat.ModEq.cancel_left_of_coprime hc (hh.add_left_cancel' a)
    exact he.eq_of_lt_of_lt (mem_range.mp hi) (mem_range.mp hj)
  have hsurj : Set.SurjOn f ↑(range (r+1)) ↑(range (r+1)) :=
    surjOn_of_injOn_of_card_le f (fun _ _ => mem_range.mpr (Nat.mod_lt _ hp.pos)) hinj le_rfl
  obtain ⟨i, hi, hz⟩ := hsurj (show (0:ℕ) ∈ range (r+1) from mem_range.mpr hp.pos)
  have hc : #{j ∈ range (r+1) | (r+1) ∣ a + r.factorial * j} = 1 := by
    apply card_eq_one.mpr
    refine ⟨i, ?_⟩
    ext j
    rw [mem_filter, mem_singleton, Nat.dvd_iff_mod_eq_zero]
    exact ⟨fun h => hinj h.1 hi (h.2.trans hz.symm), fun e => e.symm ▸ ⟨hi, hz⟩⟩
  have h := card_filter_add_card_filter_not (s := range (r+1))
    (fun j => (r+1) ∣ a + r.factorial * j)
  rw [hc, card_range] at h
  omega

/-- In row x, steps of r! preserve all old prime tests.
Only the new prime, when present, can remove another entry. -/
lemma rowIff {f : ℕ → ℕ}
    (hf : ∀ p : ℕ, p.Prime → ∀ x d : ℕ, p-1 ∣ d → f (x+d) ≡ f x + d [MOD p])
    (r x i : ℕ) :
    Nat.Coprime (r+1).factorial (f (x + r.factorial * i)) ↔
      Nat.Coprime r.factorial (f x) ∧ ((r+1).Prime → ¬ (r+1) ∣ f x + r.factorial * i) := by
  rw [relPrime, relPrime]
  have hd (p : ℕ) (hp : p.Prime) (hl : p ≤ r+1) :
      p ∣ f (x + r.factorial * i) ↔ p ∣ f x + r.factorial * i := by
    have := hp.two_le
    exact (hf p hp x _ (dvd_mul_of_dvd_left (Nat.dvd_factorial (by omega) (by omega)) i)).dvd_iff (dvd_refl _)
  have old (p : ℕ) (hp : p.Prime) (hl : p ≤ r) :
      p ∣ f (x + r.factorial * i) ↔ p ∣ f x := by
    rw [hd p hp (by omega)]
    have hz := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (hp.dvd_factorial.mpr hl) i)
    simpa only [add_zero] using (hz.add_left (f x)).dvd_iff (dvd_refl p)
  constructor
  · intro h
    exact ⟨fun p hp hl hdiv => h p hp (by omega) ((old p hp hl).mpr hdiv),
      fun hp hdiv => h _ hp le_rfl ((hd _ hp le_rfl).mpr hdiv)⟩
  · rintro ⟨h, h'⟩ p hp hl hdiv
    rcases hl.eq_or_lt with he|he
    · subst p
      exact h' hp ((hd _ hp le_rfl).mp hdiv)
    · exact h p hp (by omega) ((old p hp (by omega)).mp hdiv)

lemma oneRow {f : ℕ → ℕ}
    (hf : ∀ p : ℕ, p.Prime → ∀ x d : ℕ, p-1 ∣ d → f (x+d) ≡ f x + d [MOD p])
    (r x : ℕ) :
    (∑ i ∈ range (r+1), if Nat.Coprime (r+1).factorial (f (x + r.factorial * i)) then 1 else 0)
      = (if Nat.Coprime r.factorial (f x) then 1 else 0) * (if (r+1).Prime then r else r+1) := by
  by_cases he : Nat.Coprime r.factorial (f x)
  · by_cases hp : (r+1).Prime
    · simpa only [rowIff hf, eq_true he, true_and, hp, true_implies, if_true, one_mul, card_filter]
        using goodRow r (f x) hp
    · simp [rowIff hf, eq_true he, hp]
  · simp [rowIff hf, he]

lemma sieveRec {f : ℕ → ℕ}
    (hf : ∀ p : ℕ, p.Prime → ∀ x d : ℕ, p-1 ∣ d → f (x+d) ≡ f x + d [MOD p])
    (r : ℕ) :
    #{x ∈ range (r+1).factorial | Nat.Coprime (r+1).factorial (f x)} =
    #{x ∈ range r.factorial | Nat.Coprime r.factorial (f x)} *
      (if (r+1).Prime then r else r+1) := by
  rw [card_filter, card_filter, sum_mul]
  have hb := blockSum (fun x => if Nat.Coprime (r+1).factorial (f x) then 1 else 0) (r+1) r.factorial
  rw [← Nat.factorial_succ] at hb
  rw [hb]
  exact sum_congr rfl (fun x _ => oneRow hf r x)

/-- Every interval of r! consecutive positive exponents has exactly
φ(r!) values surviving all prime divisibility tests up to r. -/
lemma exactSieve (n t r : ℕ) :
    #{x ∈ range r.factorial | Nat.Coprime r.factorial
      (n + (t+x+1) + 2^(t+x+1))} = r.factorial.totient := by
  rw [Nat.totient_eq_card_coprime]
  let f := fun x => n + (t+x+1) + 2^(t+x+1)
  have hf : ∀ p : ℕ, p.Prime → ∀ x d : ℕ, p-1 ∣ d → f (x+d) ≡ f x + d [MOD p] := shiftSun n t
  have hid : ∀ p : ℕ, p.Prime → ∀ x d : ℕ, p-1 ∣ d → id (x+d) ≡ id x + d [MOD p] :=
    fun _ _ _ _ _ => Nat.ModEq.rfl
  change #{x ∈ range r.factorial | Nat.Coprime r.factorial (f x)} =
    #{x ∈ range r.factorial | Nat.Coprime r.factorial (id x)}
  induction r with
  | zero => simp
  | succ r ih => rw [sieveRec hf, sieveRec hid, ih]

/-- Reduce the surviving exponents to the first block of length six. -/
lemma twoClasses (n : ℕ) (B : Finset ℕ)
    (hb : ∀ k ∈ B, 0 < k ∧ Nat.Coprime 24 (n + k + 2^k)) :
    #(B.image (fun k => (k-1)%6)) ≤ 2 := by
  have hs := exactSieve n 0 3
  rw [show Nat.factorial 3 = 6 by decide, show Nat.totient 6 = 2 by decide] at hs
  rw [← hs]
  apply card_le_card
  intro r hr
  obtain ⟨k, hk, rfl⟩ := mem_image.mp hr
  obtain ⟨hk0, hp⟩ := hb k hk
  let x := (k-1)%6
  let d := (k-1)/6
  have hrep : x + 6*d + 1 = k := by
    have := Nat.mod_add_div (k-1) 6
    dsimp [x,d]
    omega
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by decide)), ?_⟩
  let f := fun a : ℕ => n + (0+a+1) + 2^(0+a+1)
  have hf : ∀ p : ℕ, p.Prime → ∀ a l : ℕ, p-1 ∣ l → f (a+l) ≡ f a + l [MOD p] :=
    shiftSun n 0
  have hh := rowIff hf 3 x d
  rw [show Nat.factorial 3 = 6 by decide] at hh
  have he : f (x + 6*d) = n + k + 2^k := by simp only [f, zero_add, hrep]
  rw [he] at hh
  exact (hh.mp hp).1

lemma regular (a : ℕ) (ha : 303 < a)
    (hv : a.Prime ∨ (5 ∣ a ∧ (a/5).Prime)) : Nat.Coprime 24 a := by
  have hp (p : ℕ) (h : 24 < p) (hp : p.Prime) : Nat.Coprime 24 p :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) h)).symm
  rcases hv with h|⟨hd,h⟩
  · exact hp _ (by omega) h
  · have hc := Nat.Coprime.mul_right (by decide : Nat.Coprime 24 5) (hp (a/5) (by omega) h)
    rwa [Nat.mul_div_cancel' hd] at hc

lemma bandBound (n j : ℕ) (hn : 303 < n) :
    #(({k ∈ Ico (2^j) (min n (2^(j+1))) | (n+k+2^k).Prime}).image (fun k => (k-1)%6) ∪
      ({k ∈ Ico (2^j) (min n (2^(j+1))) |
       5 ∣ n+k+2^k ∧ ((n+k+2^k)/5).Prime}).image (fun k => (k-1)%6)) ≤ 2 := by
  rw [← image_union]
  apply twoClasses n
  intro k hk
  have hj : 0 < 2^j := by positivity
  have hval : 303 < n+k+2^k :=
    hn.trans_le ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  simp only [mem_union, mem_filter, mem_Ico] at hk
  rcases hk with ⟨⟨hl,_⟩,hp⟩|⟨⟨hl,_⟩,hq⟩
  · exact ⟨hj.trans_le hl, regular _ hval (.inl hp)⟩
  · exact ⟨hj.trans_le hl, regular _ hval (.inr hq)⟩

/-- Charge classes containing 5p and any double prime hit.
One uncharged class can remain only when A contains a prime hit. -/
lemma slotBound (A B : Finset ℕ) (h : #(A ∪ B) ≤ 2) :
    #(A ∪ B) ≤ max (#B) (if #A = 2 then 1 else 0) + (if A = ∅ then 0 else 1) := by
  have hu := card_union_le A B
  have ha := card_le_card (subset_union_left (s₂:=B) (s₁:=A))
  simp only [← card_eq_zero]
  split_ifs <;> omega

lemma aliveNext (n j : ℕ) :
    ({k ∈ Ico 1 (min n (2^(j+1))) | (n+k+2^k).Prime} = ∅) ↔
    ({k ∈ Ico 1 (min n (2^j)) | (n+k+2^k).Prime} = ∅ ∧
     ({k ∈ Ico (2^j) (min n (2^(j+1))) | (n+k+2^k).Prime}.image
       (fun k => (k-1)%6)) = ∅) := by
  have hp : 0 < 2^j := by positivity
  rw [image_eq_empty]
  simp only [eq_empty_iff_forall_notMem, mem_filter, mem_Ico, pow_succ]
  constructor
  · intro h
    exact ⟨fun k hk => h k ⟨by omega, hk.2⟩, fun k hk => h k ⟨by omega, hk.2⟩⟩
  · rintro ⟨h1,h2⟩ k ⟨hk,hp'⟩
    by_cases h : k < 2^j
    · exact h1 k ⟨by omega, hp'⟩
    · exact h2 k ⟨by omega, hp'⟩

lemma charge (A B : Finset ℕ) (a b : ℕ) (h : #(A ∪ B) ≤ 2)
    (e : b = if A = ∅ then 2*a else 0) :
    b + 2 * (a * #(A ∪ B)) ≤ 2*a + 2 * (a * max (#B) (if #A = 2 then 1 else 0)) := by
  have hl := Nat.mul_le_mul_left a (slotBound A B h)
  rw [Nat.mul_add] at hl
  by_cases he : A = ∅
  · simp only [if_pos he, Nat.mul_zero] at hl e
    omega
  · simp only [if_neg he, Nat.mul_one] at hl e
    omega

lemma accountOne (A B : ℕ → Finset ℕ) (w : ℕ → ℕ)
    (hz : w 0 = 1) (h : ∀ j, #(A j ∪ B j) ≤ 2)
    (he : ∀ j, w (j+1) = if A j = ∅ then 2*w j else 0)
    (r : ℕ) :
    w r + 2 * (∑ j ∈ range r, w j * #(A j ∪ B j)) ≤
    1 + (∑ j ∈ range r, w j) +
      2 * (∑ j ∈ range r, w j * max (#(B j)) (if #(A j) = 2 then 1 else 0)) := by
  induction r with
  | zero => simp [hz]
  | succ r ih =>
    have hc := charge (A r) (B r) (w r) (w (r+1)) (h r) (he r)
    simp only [sum_range_succ]
    omega

lemma accountAll (s : Finset ℕ) (r : ℕ) (A B : ℕ → ℕ → Finset ℕ) (w : ℕ → ℕ → ℕ)
    (hz : ∀ n ∈ s, w n 0 = 1) (h : ∀ n ∈ s, ∀ j, #(A n j ∪ B n j) ≤ 2)
    (he : ∀ n ∈ s, ∀ j, w n (j+1) = if A n j = ∅ then 2*w n j else 0) :
    (∑ n ∈ s, w n r) + 2 * (∑ n ∈ s, ∑ j ∈ range r, w n j * #(A n j ∪ B n j)) ≤
    #s + (∑ n ∈ s, ∑ j ∈ range r, w n j) +
    2 * (∑ n ∈ s, ∑ j ∈ range r, w n j * max (#(B n j)) (if #(A n j) = 2 then 1 else 0)) := by
  have hp := sum_le_sum (s := s) (fun n hn =>
    accountOne (A n) (B n) (w n) (hz n hn) (h n hn) (he n hn) r)
  simpa only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, mul_one] using hp

lemma budget (M L W F G T : ℕ) (hm : 0 < M) (hl : L ≤ M/8)
    (hc : T + 2*F ≤ L + W + 2*G)
    (hf : 9*W ≤ 12*F + 4*M) (hg : 12*G ≤ 3*W + 7*M) :
    T < 2*M := by
  omega

/-- Weighted lower estimate for the union of the two types of classes. -/
def H1 : Prop :=
  ∀ m t : ℕ, 8 ≤ m →
  let M := 2^m
  let b := M / m
  let s := Ico (max 304 (max M (t*b))) (min (2*M) (t*b+b))
  let w := fun n j : ℕ =>
    if {k ∈ Ico 1 (min n (2^j)) | (n+k+2^k).Prime} = ∅ then 2^j else 0
  let P := fun n j : ℕ =>
    ({k ∈ Ico (2^j) (min n (2^(j+1))) | (n+k+2^k).Prime}).image (fun k => (k-1)%6)
  let Q := fun n j : ℕ =>
    ({k ∈ Ico (2^j) (min n (2^(j+1))) |
      5 ∣ n+k+2^k ∧ ((n+k+2^k)/5).Prime}).image (fun k => (k-1)%6)
  let W := ∑ n ∈ s, ∑ j ∈ range (m+1), w n j
  9 * W ≤ 12 * (∑ n ∈ s, ∑ j ∈ range (m+1), w n j * #(P n j ∪ Q n j)) + 4 * M

/-- Weighted upper estimate for the classes lost to the correction. -/
def H2 : Prop :=
  ∀ m t : ℕ, 8 ≤ m →
  let M := 2^m
  let b := M / m
  let s := Ico (max 304 (max M (t*b))) (min (2*M) (t*b+b))
  let w := fun n j : ℕ =>
    if {k ∈ Ico 1 (min n (2^j)) | (n+k+2^k).Prime} = ∅ then 2^j else 0
  let P := fun n j : ℕ =>
    ({k ∈ Ico (2^j) (min n (2^(j+1))) | (n+k+2^k).Prime}).image (fun k => (k-1)%6)
  let Q := fun n j : ℕ =>
    ({k ∈ Ico (2^j) (min n (2^(j+1))) |
      5 ∣ n+k+2^k ∧ ((n+k+2^k)/5).Prime}).image (fun k => (k-1)%6)
  let W := ∑ n ∈ s, ∑ j ∈ range (m+1), w n j
  12 * (∑ n ∈ s, ∑ j ∈ range (m+1), w n j * max (#(Q n j)) (if #(P n j) = 2 then 1 else 0)) ≤
    3 * W + 7 * M

lemma firstWeight (n : ℕ) (h : 303 < n) :
    (if {k ∈ Ico 1 (min n (2^0)) | (n+k+2^k).Prime} = ∅ then 2^0 else 0 : ℕ) = 1 := by
  simp [min_eq_right (show 1 ≤ n by omega)]

lemma moveWeight (n j : ℕ) :
    (if {k ∈ Ico 1 (min n (2^(j+1))) | (n+k+2^k).Prime} = ∅ then 2^(j+1) else 0 : ℕ) =
      if ({k ∈ Ico (2^j) (min n (2^(j+1))) | (n+k+2^k).Prime}).image
          (fun k => (k-1)%6) = ∅ then
        2 * (if {k ∈ Ico 1 (min n (2^j)) | (n+k+2^k).Prime} = ∅ then 2^j else 0) else 0 := by
  simp only [aliveNext]
  split_ifs <;> first | tauto | simp [pow_succ, mul_comm]

lemma enough (h₁ : H1) (h₂ : H2) (m t : ℕ) (hm : 8 ≤ m) :
  let M := 2^m
  let b := M / m
  let s := Ico (max 304 (max M (t*b))) (min (2*M) (t*b+b))
  let w := fun n j : ℕ =>
    if {k ∈ Ico 1 (min n (2^j)) | (n+k+2^k).Prime} = ∅ then 2^j else 0
  (∑ n ∈ s, w n (m+1)) < 2*M := by
  intro M b s w
  let P := fun n j : ℕ =>
    ({k ∈ Ico (2^j) (min n (2^(j+1))) | (n+k+2^k).Prime}).image (fun k => (k-1)%6)
  let Q := fun n j : ℕ =>
    ({k ∈ Ico (2^j) (min n (2^(j+1))) |
      5 ∣ n+k+2^k ∧ ((n+k+2^k)/5).Prime}).image (fun k => (k-1)%6)
  have hn (n) (h : n ∈ s) : 303 < n :=
    le_trans (le_max_left _ _) (mem_Ico.mp h).1
  have hl : #s ≤ M/8 := by
    dsimp only [s]
    rw [Nat.card_Ico]
    have hb : b ≤ M/8 := Nat.div_le_div_left hm (by decide)
    omega
  have hu := accountAll s (m+1) P Q w (fun n h => firstWeight n (hn n h))
    (fun n h j => bandBound n j (hn n h)) (fun n _ j => moveWeight n j)
  exact budget M _ _ _ _ _ (by unfold M; positivity) hl hu (h₁ m t hm) (h₂ m t hm)

theorem main : H1 → H2 → OMA.R_oeis_a231725_R1_H2_R1.H2 := by
  intro h₁ h₂ n hn _
  let m := Nat.log 2 n
  have hm : 8 ≤ m := by
    have hu := Nat.log_mono_right (b := 2) (show 2^8 ≤ n by omega)
    rwa [Nat.log_pow (by decide)] at hu
  let M := 2^m
  let b := M / m
  let t := n / b
  have hb : 0 < b :=
    Nat.div_pos (Nat.lt_two_pow_self (n := m)).le (by omega)
  have hM : M ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hnM : n < 2*M := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    rwa [pow_succ, Nat.mul_comm] at h
  let s := Ico (max 304 (max M (t*b))) (min (2*M) (t*b+b))
  let w := fun n j : ℕ =>
    if {k ∈ Ico 1 (min n (2^j)) | (n+k+2^k).Prime} = ∅ then 2^j else 0
  have hns : n ∈ s := mem_Ico.mpr
    ⟨max_le hn (max_le hM (Nat.div_mul_le_self n b)), lt_min hnM (Nat.lt_div_mul_add hb)⟩
  have hw : w n (m+1) < 2*M := lt_of_le_of_lt
    (single_le_sum (f := fun a => w a (m+1)) (fun a _ => Nat.zero_le _) hns) (enough h₁ h₂ m t hm)
  by_contra hc
  have hzero : {k ∈ Ico 1 (min n (2^(m+1))) | (n+k+2^k).Prime} = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro k hk
    obtain ⟨hk1,hk2⟩ := mem_filter.mp hk
    exact hc ⟨k,(mem_Ico.mp hk1).1,lt_of_lt_of_le (mem_Ico.mp hk1).2 (min_le_left _ _),hk2⟩
  dsimp only [w] at hw
  rw [if_pos hzero, pow_succ, Nat.mul_comm] at hw
  exact lt_irrefl _ hw

end OMA.R_oeis_a231725_R1_H2_R1_H2_R2
