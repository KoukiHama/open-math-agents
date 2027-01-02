import OMAStatements.S_oeis_a280520_c2

-- Reduction oeis-a280520-c2.R2
-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A280520 (Max Alekseyev)
-- The large-denominator collapse and the remaining harmonic obstruction
-- were suggested by @Nyovelt on the A280520-c2 board on 2027-01-02.
-- We force the large denominator using three primes BELOW half the
-- endpoint. For all sufficiently large indices Bertrand alone suffices.

namespace OMA.R_oeis_a280520_c2_R2
open Finset

private lemma hsum (n : ℕ) : ∑ x ∈ Icc 1 n, (1 : ℚ) / x = harmonic n := by
  have t := sum_range_add (fun x : ℕ => (1 : ℚ) / x) 1 n
  have u := sum_range_add_sum_Ico (fun x : ℕ => (1 : ℚ) / x)
    (show 1 ≤ 1+n by omega)
  rw [show Icc 1 n = Ico 1 (1+n) by ext; simp; omega]
  rw [← u] at t
  simpa [harmonic, one_div, Nat.add_comm] using add_left_cancel t

private lemma optimal {S : Finset ℕ} {n : ℕ} (hs : S.card = n) (hz : 0 ∉ S) :
    ∑ x ∈ S, (1 : ℚ) / x ≤ harmonic n := by
  let B := Icc 1 n
  have hb : B.card = n := by simp [B]
  have ht : (S \ B).card = (B \ S).card := card_sdiff_comm (hs.trans hb.symm)
  have hi : S \ (S ∩ B) = S \ B := by ext; simp
  have hj : B \ (S ∩ B) = B \ S := by ext; simp
  rw [← hsum, ← sum_sdiff (show S ∩ B ⊆ S from inter_subset_left), ← sum_sdiff (show S ∩ B ⊆ B from inter_subset_right),
    hi, hj]
  apply add_le_add_left
  calc
    _ ≤ (S \ B).card • ((1 : ℚ) / n) := by
      apply sum_le_card_nsmul
      intro x hx
      have hx0 : x ≠ 0 := fun h => hz (h ▸ (mem_sdiff.mp hx).1)
      have hx1 := (mem_sdiff.mp hx).2
      simp only [B, mem_Icc] at hx1
      have hnp := card_pos.mpr (show S.Nonempty from ⟨x, (mem_sdiff.mp hx).1⟩)
      exact one_div_le_one_div_of_le (by exact_mod_cast (show 0 < n by omega))
        (by exact_mod_cast (show n ≤ x by omega))
    _ = ∑ _x ∈ B \ S, (1 : ℚ) / n := by rw [ht, sum_const]
    _ ≤ _ := by
      apply sum_le_sum
      intro x hx
      obtain ⟨hl,hr⟩ := mem_Icc.mp (mem_sdiff.mp hx).1
      exact one_div_le_one_div_of_le (by exact_mod_cast (show 0 < x by omega))
        (by exact_mod_cast hr)

/-- Clearing only denominators outside the multiples of p keeps the
multiplier coprime to p. -/
private lemma no_p {p : ℕ} (hp : p.Prime) (B : Finset ℕ)
    (hb : ∀ x ∈ B, ¬p ∣ x) :
    ∃ b c : ℕ, ¬p ∣ b ∧ (b : ℚ) * (∑ x ∈ B, (1 : ℚ) / x) = c := by
  let b := ∏ x ∈ B, x
  refine ⟨b, ∑ x ∈ B, b / x, ?_, ?_⟩
  · intro h
    obtain ⟨x,hx,hd⟩ := (hp.prime.dvd_finsetProd_iff id).mp h
    exact hb x hx hd
  rw [mul_sum, Nat.cast_sum]
  apply sum_congr rfl
  intro x hx
  have h : x ∣ b := dvd_prod_of_mem id hx
  rw [Nat.cast_div_charZero h, mul_one_div]

private lemma force {T : Finset ℕ} {p K L M : ℕ} {z : ℤ}
    (hz : 0 ∉ T) (ht : ∑ x ∈ T, (1 : ℚ) / x = z)
    (hp : p.Prime) (hpt : p ∈ T) (hm : M < p * (K + 1))
    (hl : ∀ d ∈ Icc 1 K, d ∣ L)
    (test : ∀ D ∈ (Icc 1 K).powerset, 1 ∈ D → ¬p ∣ ∑ d ∈ D, L / d) :
    ∃ y ∈ T, M < y ∧ p ∣ y := by
  by_contra! h
  let A := T.filter fun x => p ∣ x
  let B := T.filter fun x => ¬p ∣ x
  let D := A.image fun x => x / p
  have prop {x : ℕ} (hx : x ∈ A) : p * (x / p) = x ∧ x / p ∈ Icc 1 K := by
    obtain ⟨hxt, hd⟩ := mem_filter.mp hx
    have e := Nat.mul_div_cancel' hd
    have hne : x ≠ 0 := fun e => hz (e ▸ hxt)
    have hu : x ≤ M := le_of_not_gt fun g => h x hxt g hd
    have ll : x / p ≠ 0 := fun f => hne (by rw [← e, f, mul_zero])
    have uu : x / p < K + 1 := Nat.lt_of_mul_lt_mul_left (by rw [e]; omega)
    exact ⟨e, mem_Icc.mpr ⟨Nat.pos_of_ne_zero ll,Nat.le_of_lt_succ uu⟩⟩
  have sub : D ⊆ Icc 1 K := by
    intro d hd
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hd
    exact (prop hx).2
  have one : 1 ∈ D := mem_image.mpr ⟨p, mem_filter.mpr ⟨hpt, dvd_refl p⟩, Nat.div_self hp.pos⟩
  let a := ∑ d ∈ D, L / d
  have ha : ¬p ∣ a := test D (mem_powerset.mpr sub) one
  have he : ((p : ℚ) * L) * (∑ x ∈ A, (1 : ℚ) / x) = a := by
    unfold a D
    rw [Nat.cast_sum, sum_image, mul_sum]
    · apply sum_congr rfl
      intro x hx
      rw [Nat.cast_div_charZero (hl _ (prop hx).2), mul_one_div]
      have e : (p : ℚ) * ↑(x / p) = x := by exact_mod_cast (prop hx).1
      have pp : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
      calc
        _ = ((p : ℚ) * L) / ((p : ℚ) * ↑(x / p)) := by rw [e]
        _ = _ := mul_div_mul_left _ _ pp
    · intro x hx y hy hxy
      exact (prop hx).1.symm.trans ((congrArg (p * ·) hxy).trans (prop hy).1)
  obtain ⟨b,c,hb,ec⟩ := no_p hp B (fun x hx => (mem_filter.mp hx).2)
  have es : (∑ x ∈ A, (1 : ℚ) / x) + (∑ x ∈ B, (1 : ℚ) / x) = z :=
    (sum_filter_add_sum_filter_not T _ _).trans ht
  have ee : (b : ℚ) * a = (p : ℚ) * (L * (b * (z : ℚ) - c)) := by
    rw [← he, ← ec, ← es]
    ring
  have hv : (p : ℤ) ∣ ↑(b * a) := by
    refine ⟨(L : ℤ) * (b * z - c), ?_⟩
    exact_mod_cast ee
  exact (hp.dvd_mul.mp (Int.natCast_dvd_natCast.mp hv)).elim hb ha

private lemma small {T : Finset ℕ} {n p : ℕ}
    (hz : 0 ∉ T) (hc : T.card = n + 1)
    (hs : harmonic n < ∑ x ∈ T, (1 : ℚ) / x)
    (hp : 0 < p) (h : 2*p ≤ n+1) : p ∈ T := by
  by_contra hm
  have hu := optimal (S := insert p T) (n := n+1+1)
    (by rw [card_insert_of_notMem hm, hc]) (by simp [hz,hp.ne])
  rw [sum_insert hm, harmonic_succ, harmonic_succ] at hu
  have hl : (1 : ℚ) / (n+1+1 : ℕ) ≤ 1 / ((2:ℚ) * p) :=
    one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast (show 2*p ≤ n+1+1 by omega))
  have hr : (1 : ℚ) / (n+1 : ℕ) ≤ 1 / ((2:ℚ) * p) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast h)
  have h2 : (1 : ℚ) / (2 * p) = (1 / p) / 2 := by ring
  rw [h2] at hl hr
  simp only [one_div] at hl hr hu hs
  linarith

private lemma afterErase {T : Finset ℕ} {n y : ℕ}
    (hz : 0 ∉ T) (hc : T.card = n + 1)
    (hy : y ∈ T) : (∑ x ∈ T, (1 : ℚ) / x) ≤ harmonic n + 1 / (y : ℚ) := by
  rw [← sum_erase_add T _ hy]
  exact add_le_add_left (optimal (by rw [card_erase_of_mem hy,hc]; omega)
    (fun h => hz (mem_of_mem_erase h))) _

private lemma uniqueBig {T : Finset ℕ} {n y z : ℕ} (hn : 0 < n)
    (hz : 0 ∉ T) (hc : T.card = n + 1)
    (hs : harmonic n < ∑ x ∈ T, (1 : ℚ) / x)
    (hy : y ∈ T) (hY : 2*n < y) (hw : z ∈ T) (hZ : 2*n < z) : y = z := by
  by_contra h
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h1 := afterErase (T := T.erase y) (n := m)
    (fun h => hz (mem_of_mem_erase h)) (by rw [card_erase_of_mem hy,hc]; omega)
    (mem_erase.mpr ⟨Ne.symm h,hw⟩)
  rw [← sum_erase_add T _ hy, harmonic_succ] at hs
  have bound (x : ℕ) (h : 2 * (m+1) < x) :
      (1 : ℚ) / x ≤ ((m + 1 : ℕ) : ℚ)⁻¹ / 2 := by
    calc
      _ ≤ 1 / (2 * ((m + 1 : ℕ) : ℚ)) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast h.le)
      _ = _ := by rw [← one_div]; ring
  linarith [bound y hY,bound z hZ]

private lemma collapse {T : Finset ℕ} {n y : ℕ} (hn : 0 < n)
    (hz : 0 ∉ T) (hc : T.card = n + 1)
    (hs : harmonic n < ∑ x ∈ T, (1 : ℚ) / x)
    (hy : y ∈ T) (hY : n*(n+1) ≤ y) :
    (∑ x ∈ T, (1 : ℚ) / x) = harmonic n + 1 / (y : ℚ) := by
  rw [← sum_erase_add T _ hy] at hs ⊢
  suffices Icc 1 n = T.erase y by rw [← this, hsum]
  refine eq_of_subset_of_card_le ?_ (by rw [card_erase_of_mem hy,hc,Nat.card_Icc])
  intro x hx
  obtain ⟨hx0,hxn⟩ := mem_Icc.mp hx
  by_contra h
  have h0 : 0 ∉ T.erase y := fun h => hz (mem_of_mem_erase h)
  have hu := optimal (S := insert x (T.erase y)) (n := n+1)
    (by rw [card_insert_of_notMem h,card_erase_of_mem hy,hc]; omega)
    (by simp [h0, show 0 ≠ x by omega])
  rw [sum_insert h, harmonic_succ] at hu
  have ha : (1 : ℚ) / n ≤ 1 / x := one_div_le_one_div_of_le
    (by exact_mod_cast (show 0 < x by omega)) (by exact_mod_cast hxn)
  have hb : (1 : ℚ) / y ≤ 1 / (n * ((n + 1 : ℕ) : ℚ)) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hY)
  have e : (1 : ℚ) / n = 1 / (n * ((n + 1 : ℕ) : ℚ)) + ((n+1 : ℕ) : ℚ)⁻¹ := by
    push_cast
    field_simp
    ring
  linarith

private lemma big_three {T : Finset ℕ} {n p q r : ℕ}
    (hn : 0 < n) (hz : 0 ∉ T) (hc : T.card = n+1)
    (hs : harmonic n < ∑ x ∈ T, (1 : ℚ) / x)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (hprod : n*(n+1) ≤ p*q*r)
    (a : ∃ y ∈ T, 2*n < y ∧ p ∣ y)
    (b : ∃ y ∈ T, 2*n < y ∧ q ∣ y)
    (c : ∃ y ∈ T, 2*n < y ∧ r ∣ y) :
    ∃ y ∈ T, n*(n+1) ≤ y := by
  obtain ⟨y,hy,ly,dy⟩ := a
  obtain ⟨u,hu,lu,du⟩ := b
  obtain ⟨v,hv,lv,dv⟩ := c
  obtain rfl := uniqueBig hn hz hc hs hy ly hu lu
  obtain rfl := uniqueBig hn hz hc hs hy ly hv lv
  have cp := (Nat.coprime_primes hp hq).mpr hpq.ne
  have cr := ((Nat.coprime_primes hp hr).mpr (hpq.trans hqr).ne).mul_left
    ((Nat.coprime_primes hq hr).mpr hqr.ne)
  have dd := cr.mul_dvd_of_dvd_of_dvd (cp.mul_dvd_of_dvd_of_dvd dy du) dv
  exact ⟨y,hy,hprod.trans (Nat.le_of_dvd (by omega) dd)⟩

private lemma far {T : Finset ℕ} {n : ℕ} {z : ℤ}
    (hn : 35812081117612800 ≤ n+1)
    (hz : 0 ∉ T) (hc : T.card = n+1)
    (hs : harmonic n < ∑ x ∈ T, (1 : ℚ) / x)
    (ht : ∑ x ∈ T, (1 : ℚ) / x = z) :
    ∃ y ∈ T, n*(n+1) ≤ y := by
  have many (p : ℕ) (hp : p.Prime) (low : n+1 < 16*p) (high : 2*p ≤ n+1) :
      ∃ y ∈ T, 2*n < y ∧ p ∣ y := by
    have hL : ∀ d ∈ Icc 1 31, d ∣ (72201776446800 : ℕ) := by decide
    apply force hz ht hp (small hz hc hs hp.pos high) (K := 31) (by omega) hL
    intro D hd h1
    have sub := mem_powerset.mp hd
    have pos : 0 < ∑ d ∈ D, 72201776446800 / d :=
      sum_pos' (fun _ _ => Nat.zero_le _) ⟨1,h1,by norm_num⟩
    have hcard := card_le_card sub
    rw [Nat.card_Icc] at hcard
    have upper := sum_le_card_nsmul D (fun d => 72201776446800 / d)
      72201776446800 (fun d _ => Nat.div_le_self _ _)
    simp only [smul_eq_mul] at upper
    intro hdv
    have := Nat.le_of_dvd pos hdv
    omega
  obtain ⟨p,hp,pl,pu⟩ := Nat.exists_prime_lt_and_le_two_mul ((n+1)/16) (by omega)
  obtain ⟨q,hq,ql,qu⟩ := Nat.exists_prime_lt_and_le_two_mul ((n+1)/8) (by omega)
  obtain ⟨r,hr,rl,ru⟩ := Nat.exists_prime_lt_and_le_two_mul ((n+1)/4) (by omega)
  refine big_three (by omega) hz hc hs hp hq hr (by omega) (by omega) ?_
    (many p hp (by omega) (by omega)) (many q hq (by omega) (by omega))
    (many r hr (by omega) (by omega))
  have h := Nat.mul_le_mul (show n ≤ 16*p by omega) (show n+1 ≤ 8*q by omega)
  have hr' : 128 ≤ r := by omega
  calc
    _ ≤ (16*p)*(8*q) := h
    _ = p*q*128 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hr'

private lemma monoH : Monotone harmonic := by
  apply monotone_nat_of_le_succ
  intro k
  rw [harmonic_succ]
  exact le_add_of_nonneg_right (by positivity)

set_option maxRecDepth 4000 in
private lemma jumps {n : ℕ} (hn : 3 < n) (hu : n < 82)
    (hj : ⌊harmonic (n+1)⌋ = ⌊harmonic n⌋ + 1) : n = 10 ∨ n = 30 := by
  have stop (i j : ℕ) (k : ℤ) (low : (k : ℚ) ≤ harmonic i)
      (high : harmonic j < (k : ℚ) + 1) (h : i ≤ n) (h' : n+1 ≤ j) : False := by
    have lo := Int.le_floor.mpr (low.trans (monoH h))
    have hi := Int.floor_lt.mpr (show harmonic (n+1) < ((k+1 : ℤ) : ℚ) by
      push_cast
      exact (monoH h').trans_lt high)
    omega
  by_cases h : n < 10
  · exact (stop 4 10 2 (by norm_num [harmonic, Finset.sum_range_succ]) (by norm_num [harmonic, Finset.sum_range_succ]) hn (by omega)).elim
  by_cases t : n = 10
  · exact Or.inl t
  by_cases u : n < 30
  · exact (stop 11 30 3 (by norm_num [harmonic, Finset.sum_range_succ]) (by norm_num [harmonic, Finset.sum_range_succ]) (by omega) (by omega)).elim
  by_cases v : n = 30
  · exact Or.inr v
  exact (stop 31 82 4 (by norm_num [harmonic, Finset.sum_range_succ]) (by norm_num [harmonic, Finset.sum_range_succ]) (by omega) (by omega)).elim

private lemma firstJumps {T : Finset ℕ} {n : ℕ} (hj : n = 10 ∨ n = 30)
    (hz : 0 ∉ T) (hc : T.card = n+1)
    (hs : harmonic n < ∑ x ∈ T, (1 : ℚ) / x)
    (ht : ∑ x ∈ T, (1 : ℚ) / x = (↑(⌊harmonic n⌋ + 1 : ℤ) : ℚ)) : False := by
  rcases hj with rfl | rfl
  · obtain ⟨y,hy,ly,-⟩ := force hz ht (p := 5) (K := 2) (M := 14) (L := 2)
      (by norm_num) (small hz hc hs (by decide) (by decide)) (by decide) (by decide) (by decide)
    have hyu := afterErase hz hc hy
    have h₁ : (1 : ℚ) / y ≤ 1 / 15 := one_div_le_one_div_of_le (by norm_num)
      (by exact_mod_cast (show 15 ≤ y by omega))
    have h₂ : harmonic 10 + 1/15 < (↑(⌊harmonic 10⌋ + 1 : ℤ) : ℚ) := by
      norm_num [harmonic, sum_range_succ]
    linarith
  · obtain ⟨y,hy,ly,dy⟩ := force hz ht (p := 13) (K := 4) (M := 62) (L := 12)
      (by norm_num) (small hz hc hs (by decide) (by decide)) (by decide) (by decide) (by decide)
    have h17 : 17 ∈ T := by
      by_contra hm
      have hu := optimal (S := insert 17 (T.erase y)) (n := 31)
        (by rw [card_insert_of_notMem (by simp [hm]),card_erase_of_mem hy,hc])
        (by simp [hz])
      rw [sum_insert (by simp [hm]), show 31 = 30 + 1 by rfl,harmonic_succ] at hu
      rw [← sum_erase_add T _ hy] at hs
      have h₁ : (1 : ℚ) / y ≤ 1 / 63 := one_div_le_one_div_of_le (by norm_num)
        (by exact_mod_cast (show 63 ≤ y by omega))
      norm_num at hu hs h₁
      linarith
    obtain ⟨w,hw,lw,dw⟩ := force hz ht (p := 17) (K := 3) (M := 60) (L := 6)
      (by norm_num) h17 (by decide) (by decide) (by decide)
    have he := uniqueBig (by decide) hz hc hs hy (by omega) hw lw
    subst w
    have h₀ : 13*17 ∣ y := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) dy dw
    have h₁ : (1 : ℚ) / y ≤ 1 / (13*17) := one_div_le_one_div_of_le (by norm_num)
      (by exact_mod_cast Nat.le_of_dvd (by omega) h₀)
    have h₂ : harmonic 30 + 1/(13*17) < (↑(⌊harmonic 30⌋ + 1 : ℤ) : ℚ) := by
      norm_num [harmonic, sum_range_succ]
    linarith [afterErase hz hc hy]

/-- The remaining unit fraction question has no variable set. -/
def H1 : Prop := ∀ n y : ℕ, 82 ≤ n → n*(n+1) ≤ y →
    harmonic n + 1/(y : ℚ) ≠ (⌊harmonic n⌋ : ℚ) + 1

/-- A finite prime cover. Three suitable primes certify a whole interval
of N = n+1 at once. The test on each prime uses just 16 subset sums.
For instance 31,37,41 cover [83,92] and 37,41,43 cover [93,110]. -/
def H2 : Prop := ∀ N : ℕ, 83 ≤ N → N < 35812081117612800 →
    ∃ p q r : ℕ, p < q ∧ q < r ∧ N < 3*p ∧ 2*r ≤ N ∧ (N-1)*N ≤ p*q*r ∧
      ∀ t : ℕ, t = p ∨ t = q ∨ t = r →
        t.Prime ∧ ∀ D ∈ (Icc 1 5).powerset, 1 ∈ D → ¬t ∣ ∑ d ∈ D, 60 / d

lemma medium (h : H2) {T : Finset ℕ} {n : ℕ} {z : ℤ}
    (hn : 82 ≤ n) (hu : n+1 < 35812081117612800)
    (hz : 0 ∉ T) (hc : T.card = n+1)
    (hs : harmonic n < ∑ x ∈ T, (1 : ℚ) / x)
    (ht : ∑ x ∈ T, (1 : ℚ) / x = z) :
    ∃ y ∈ T, n*(n+1) ≤ y := by
  obtain ⟨p,q,r,hpq,hqr,hl,hr,hb,test⟩ := h (n+1) (by omega) hu
  have many (t : ℕ) (h : t=p ∨ t=q ∨ t=r) :
      ∃ y ∈ T, 2*n < y ∧ t ∣ y := by
    obtain ⟨hp,hd⟩ := test t h
    exact force hz ht hp (small hz hc hs hp.pos (by omega)) (by omega) (by decide) hd
  exact big_three (by omega) hz hc hs (test p (by tauto)).1 (test q (by tauto)).1
    (test r (by tauto)).1 hpq hqr hb (many p (by tauto)) (many q (by tauto)) (many r (by tauto))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a280520_c2.main := by
  intro h₁ h₂ n hn hj S h0 hcard hsumS
  by_contra h1
  let T := insert 1 S
  have hz : 0 ∉ T := by simp [T,h0]
  have hc : T.card = n+1 := by rw [show T = insert 1 S by rfl, card_insert_of_notMem h1,hcard]
  have ht : ∑ x ∈ T, (1 : ℚ) / x = (↑(⌊harmonic n⌋ + 1 : ℤ) : ℚ) := by
    unfold T
    rw [sum_insert h1, hsumS]
    push_cast
    ring
  have hs : harmonic n < ∑ x ∈ T, (1 : ℚ) / x := by
    rw [ht, Int.cast_add, Int.cast_one]
    exact Int.lt_floor_add_one _
  by_cases hu : n < 82
  · exact firstJumps (jumps hn hu hj) hz hc hs ht
  have hlarge : ∃ y ∈ T, n*(n+1) ≤ y := by
    by_cases he : n+1 < 35812081117612800
    · exact medium h₂ (by omega) he hz hc hs ht
    exact far (by omega) hz hc hs ht
  obtain ⟨y,hy,hY⟩ := hlarge
  apply h₁ n y (by omega) hY
  rw [← collapse (by omega) hz hc hs hy hY,ht,Int.cast_add,Int.cast_one]

end OMA.R_oeis_a280520_c2_R2
