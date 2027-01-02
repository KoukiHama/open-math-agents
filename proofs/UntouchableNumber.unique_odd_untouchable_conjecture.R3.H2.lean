import OMAReductions.R_UntouchableNumber_unique_odd_untouchable_conjecture_R3

/-
Proof of H2 of UntouchableNumber.unique_odd_untouchable_conjecture.R3:
Complete gap-free resolution of ALL 2,499 odd integers m < 5000 other than 5:
- m = 1, 3, 7 via `not_isUntouchable_mersenne` (`2^1 - 1`, `2^2 - 1`, `2^3 - 1`);
- all 2,496 odd integers `9 ≤ m < 5000` via explicit distinct-prime Goldbach witnesses
  `m = p + q + 1` (`p < q`, `max p = 103`), certified in pure kernel `rfl` via logarithmic-depth
  `noDivBin` and `R3.not_isUntouchable_of_distinct_prime_mul`.
-/

open OMA.R_UntouchableNumber_unique_odd_untouchable_conjecture_R3

private def noDivBin (N : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, lo, hi => Nat.ble hi lo
  | fuel + 1, lo, hi =>
    if Nat.ble hi lo then true
    else if hi == lo + 1 then
      let d := 3 + 2 * lo
      Nat.blt N (d * d) || (N % d != 0)
    else
      let mid := (lo + hi) / 2
      noDivBin N fuel lo mid && noDivBin N fuel mid hi

private lemma noDivBin_sound (N : ℕ) : ∀ (fuel lo hi : ℕ), noDivBin N fuel lo hi = true →
    ∀ t : ℕ, lo ≤ t → t < hi → (3 + 2 * t) * (3 + 2 * t) ≤ N → ¬ (3 + 2 * t) ∣ N
  | 0, lo, hi, h, t, hlo, hhi, _ => by
    unfold noDivBin at h
    rw [Nat.ble_eq] at h
    omega
  | fuel + 1, lo, hi, h, t, hlo, hhi, hsq => by
    unfold noDivBin at h
    by_cases hle : hi ≤ lo
    · omega
    · have hble : Nat.ble hi lo = false := by
        cases hb : Nat.ble hi lo
        · rfl
        · exact absurd (Nat.ble_eq.mp hb) hle
      rw [hble] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      by_cases hone : hi = lo + 1
      · have hbe : (hi == lo + 1) = true := beq_iff_eq.mpr hone
        rw [hbe] at h; simp only [↓reduceIte, Bool.or_eq_true, Nat.blt_eq, bne_iff_ne, ne_eq] at h
        have ht : t = lo := by omega
        subst ht
        rcases h with hlt | hmod
        · omega
        · intro hdvd; exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
      · have hbe : (hi == lo + 1) = false := beq_false_of_ne hone
        rw [hbe] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
        rcases h with ⟨hleft, hright⟩
        by_cases hmid : t < (lo + hi) / 2
        · exact noDivBin_sound N fuel lo ((lo + hi) / 2) hleft t hlo hmid hsq
        · exact noDivBin_sound N fuel ((lo + hi) / 2) hi hright t (by omega) hhi hsq

private def isOddPrimeBound (fuel s n : ℕ) : Bool :=
  Nat.ble 3 n && (n % 2 == 1) && Nat.blt n ((3 + 2 * s) * (3 + 2 * s)) && noDivBin n fuel 0 s

private lemma prime_of_isOddPrimeBound {fuel s n : ℕ} (h : isOddPrimeBound fuel s n = true) :
    n.Prime := by
  unfold isOddPrimeBound at h
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨hn3, hnodd⟩, hs_gt⟩, hnodiv⟩
  by_contra hnp
  set p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpdvd : p ∣ n := Nat.minFac_dvd n
  have hp2_le : p * p ≤ n := by
    rw [← sq]
    exact Nat.minFac_sq_le_self (by omega) hnp
  have hp_lt : p < 3 + 2 * s := by nlinarith
  have hp_odd : p % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one p with h0 | h1
    · have h2p : 2 ∣ p := Nat.dvd_of_mod_eq_zero h0
      have h2n : 2 ∣ n := dvd_trans h2p hpdvd
      omega
    · exact h1
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  set t := (p - 3) / 2
  have hp_eq : 3 + 2 * t = p := by omega
  have ht_lt : t < s := by omega
  exact noDivBin_sound n fuel 0 s hnodiv t (Nat.zero_le t) ht_lt (by rw [hp_eq]; exact hp2_le)
    (hp_eq.symm ▸ hpdvd)

private def goldbachOk (m p : ℕ) : Bool :=
  let q := m - 1 - p
  Nat.blt p q && (p + q + 1 == m) && isOddPrimeBound 3 4 p && isOddPrimeBound 7 34 q

private lemma not_isUntouchable_of_goldbachOk {m p : ℕ} (h : goldbachOk m p = true) :
    ¬ m.IsUntouchable := by
  unfold goldbachOk at h
  simp only [Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨hlt, heq⟩, hp_ok⟩, hq_ok⟩
  have hp : p.Prime := prime_of_isOddPrimeBound hp_ok
  have hq : (m - 1 - p).Prime := prime_of_isOddPrimeBound hq_ok
  rw [← heq]
  exact not_isUntouchable_of_distinct_prime_mul hp hq (by omega)

private def checkOddGoldbach : ℕ → List ℕ → Bool
  | _, [] => true
  | m, p :: rest => goldbachOk m p && checkOddGoldbach (m + 2) rest

private lemma forall_odd_not_isUntouchable_of_checkOddGoldbach :
    ∀ (ps : List ℕ) (start : ℕ), checkOddGoldbach start ps = true →
      ∀ m : ℕ, start ≤ m → m < start + 2 * ps.length → m % 2 = start % 2 →
        ¬ m.IsUntouchable
  | [], start, _, m, hlo, hhi, _ => by simp at hhi; omega
  | p :: rest, start, hok, m, hlo, hhi, hpar => by
    unfold checkOddGoldbach at hok
    simp only [Bool.and_eq_true] at hok
    rcases hok with ⟨hcert, hrest⟩
    by_cases hmeq : m = start
    · subst hmeq
      exact not_isUntouchable_of_goldbachOk hcert
    · have hm_ge : start + 2 ≤ m := by omega
      have hhi' : m < (start + 2) + 2 * rest.length := by
        simp only [List.length_cons] at hhi; omega
      have hpar' : m % 2 = (start + 2) % 2 := by omega
      exact forall_odd_not_isUntouchable_of_checkOddGoldbach rest (start + 2) hrest m hm_ge hhi' hpar'

private def checkOddBlocks : ℕ → List (List ℕ) → Bool
  | _, [] => true
  | start, blk :: rest =>
      checkOddGoldbach start blk && checkOddBlocks (start + 2 * blk.length) rest

private def totalLen : List (List ℕ) → ℕ
  | [] => 0
  | blk :: rest => blk.length + totalLen rest

private lemma forall_odd_not_isUntouchable_of_checkOddBlocks :
    ∀ (blks : List (List ℕ)) (start : ℕ), checkOddBlocks start blks = true →
      ∀ m : ℕ, start ≤ m → m < start + 2 * totalLen blks → m % 2 = start % 2 →
        ¬ m.IsUntouchable
  | [], start, _, m, hlo, hhi, _ => by simp [totalLen] at hhi; omega
  | blk :: rest, start, hok, m, hlo, hhi, hpar => by
    unfold checkOddBlocks at hok
    simp only [Bool.and_eq_true] at hok
    rcases hok with ⟨hblk, hrest⟩
    by_cases hlt : m < start + 2 * blk.length
    · exact forall_odd_not_isUntouchable_of_checkOddGoldbach blk start hblk m hlo hlt hpar
    · have hhi' : m < (start + 2 * blk.length) + 2 * totalLen rest := by
        simp only [totalLen] at hhi; omega
      have hpar' : m % 2 = (start + 2 * blk.length) % 2 := by omega
      exact forall_odd_not_isUntouchable_of_checkOddBlocks rest (start + 2 * blk.length) hrest m
        (by omega) hhi' hpar'

private def super_0 : List (List ℕ) := [
  [3, 3, 5, 3, 3, 5, 3, 3, 5, 3, 5, 7, 3, 3, 5, 7, 3, 5, 3, 3, 5, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 3, 5, 3, 3, 5, 7, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 3, 3],
  [5, 3, 3, 5, 3, 5, 7, 13, 11, 13, 19, 3, 5, 3, 5, 7, 3, 3, 5, 7, 11, 11, 3, 3, 5, 7, 3, 5, 7, 3, 5, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 11, 11, 3, 3, 5, 3, 3, 5, 7],
  [11, 11, 13, 3, 5, 7, 23, 11, 13, 3, 5, 3, 3, 5, 3, 5, 7, 3, 3, 5, 7, 11, 11, 3, 5, 7, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 3, 5, 3, 3, 5, 7, 11, 11, 3, 5, 7, 19, 11, 13],
  [31, 3, 5, 3, 3, 5, 3, 5, 7, 13, 11, 13, 19, 3, 5, 7, 3, 5, 7, 29, 11, 3, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 7, 3, 5, 7, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 3, 5],
  [7, 13, 3, 5, 7, 17, 11, 3, 3, 5, 7, 11, 11, 3, 3, 5, 7, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 3, 3, 5, 3, 5, 7, 13, 11, 13, 3, 5, 7, 31, 3, 5, 3, 5, 7, 13, 3, 5, 3],
  [5, 7, 3, 5, 7, 19, 11, 13, 3, 3, 5, 7, 11, 11, 13, 17, 17, 19, 3, 5, 7, 3, 5, 7, 47, 11, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 3, 5, 7, 17, 11, 3, 5, 7, 3, 5, 7, 3, 3, 5],
  [7, 3, 5, 7, 3, 5, 3, 3, 5, 7, 11, 11, 13, 3, 5, 7, 23, 11, 3, 3, 5, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 11, 11, 13, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 7, 17, 11, 3, 5],
  [7, 19, 3, 5, 7, 17, 11, 3, 5, 7, 19, 3, 5, 7, 3, 5, 7, 3, 5, 3, 5, 7, 13, 3, 5, 7, 3, 5, 3, 5, 7, 13, 3, 5, 3, 5, 7, 13, 11, 13, 19, 3, 5, 7, 23, 11, 3, 5, 7, 19],
  [11, 13, 3, 3, 5, 7, 11, 11, 3, 3, 5, 3, 3, 5, 7, 11, 11, 3, 5, 7, 19, 11, 13, 31, 3, 5, 3, 3, 5, 3, 5, 7, 13, 11, 13, 19, 3, 5, 3, 3, 5, 3, 5, 7, 13, 11, 13, 19, 17, 19],
  [31, 3, 5, 3, 5, 7, 13, 3, 5, 7, 17, 11, 3, 5, 7, 19, 3, 5, 3, 5, 7, 3, 5, 7, 3, 5, 7, 43, 11, 13, 31, 3, 5, 3, 5, 7, 3, 5, 7, 3, 5, 7, 73, 3, 5, 7, 3, 5, 7, 23]
]

private lemma super_ok_0 : checkOddBlocks 9 super_0 = true := rfl

private lemma super_len_0 : totalLen super_0 = 500 := rfl

private def super_1 : List (List ℕ) := [
  [11, 13, 3, 5, 3, 5, 7, 3, 3, 5, 7, 11, 11, 3, 3, 5, 7, 3, 5, 7, 17, 11, 3, 3, 5, 7, 11, 11, 3, 3, 5, 7, 3, 5, 7, 17, 11, 13, 23, 17, 19, 3, 5, 3, 3, 5, 3, 5, 7, 3],
  [5, 7, 3, 5, 7, 31, 3, 5, 7, 3, 5, 7, 3, 5, 7, 29, 11, 13, 41, 17, 19, 41, 23, 3, 3, 5, 7, 11, 11, 3, 5, 7, 19, 3, 5, 7, 17, 11, 3, 5, 7, 3, 5, 7, 3, 5, 7, 31, 3, 5],
  [7, 17, 11, 13, 3, 5, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 3, 5, 7, 17, 11, 13, 3, 5, 7, 29, 11, 3, 5, 7, 19, 11, 13, 37, 17, 19, 3, 3, 5, 3, 5, 7, 3, 3, 5, 7, 3, 5, 3, 3],
  [5, 3, 5, 7, 13, 11, 13, 3, 3, 5, 7, 3, 5, 7, 17, 11, 13, 23, 17, 19, 29, 23, 31, 47, 29, 31, 41, 41, 3, 5, 7, 3, 5, 7, 3, 5, 7, 61, 3, 5, 7, 17, 11, 13, 23, 17, 19, 3, 5, 7],
  [41, 11, 3, 5, 7, 19, 11, 13, 43, 3, 5, 3, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 3, 3, 5, 7, 3, 5, 7, 17, 11, 13, 3, 5, 7, 29, 11, 3, 3, 5, 3, 3, 5, 3, 5, 7, 3, 5, 7],
  [19, 11, 13, 3, 5, 7, 31, 11, 13, 3, 5, 7, 43, 3, 5, 7, 17, 11, 13, 3, 5, 7, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 3, 5, 7, 13, 3, 5, 3, 5, 7, 13, 11, 13, 19, 3, 5, 3, 5],
  [7, 3, 3, 5, 3, 5, 7, 3, 3, 5, 7, 3, 5, 7, 17, 11, 3, 5, 7, 19, 11, 13, 31, 17, 19, 31, 3, 5, 7, 3, 5, 3, 3, 5, 7, 11, 11, 13, 17, 17, 19, 23, 23, 31, 3, 5, 3, 3, 5, 7],
  [11, 11, 3, 5, 7, 19, 11, 13, 3, 3, 5, 7, 11, 11, 3, 5, 7, 19, 3, 5, 7, 3, 5, 7, 3, 5, 7, 3, 5, 7, 47, 11, 13, 41, 17, 19, 3, 5, 7, 3, 5, 3, 3, 5, 7, 11, 11, 13, 3, 5],
  [7, 23, 11, 3, 5, 7, 19, 11, 13, 3, 5, 7, 31, 3, 5, 7, 17, 11, 13, 23, 17, 3, 5, 7, 67, 11, 13, 31, 3, 5, 7, 3, 5, 3, 3, 5, 3, 3, 5, 7, 11, 11, 3, 5, 7, 19, 11, 13, 3, 5],
  [7, 3, 5, 7, 3, 5, 7, 43, 11, 13, 61, 17, 19, 3, 3, 5, 7, 11, 11, 13, 17, 17, 3, 3, 5, 7, 11, 11, 13, 17, 17, 19, 23, 23, 3, 5, 7, 3, 5, 7, 37, 3, 5, 7, 3, 5, 3, 3, 5, 3]
]

private lemma super_ok_1 : checkOddBlocks 1009 super_1 = true := rfl

private lemma super_len_1 : totalLen super_1 = 500 := rfl

private def super_2 : List (List ℕ) := [
  [5, 7, 13, 3, 5, 7, 3, 5, 7, 23, 11, 3, 3, 5, 7, 11, 11, 3, 5, 7, 19, 11, 13, 37, 3, 5, 7, 23, 11, 3, 5, 7, 3, 5, 7, 61, 11, 13, 3, 3, 5, 3, 3, 5, 7, 11, 11, 3, 5, 7],
  [19, 11, 13, 3, 3, 5, 7, 11, 11, 13, 17, 17, 3, 3, 5, 7, 3, 5, 3, 3, 5, 7, 11, 11, 3, 5, 7, 19, 3, 5, 7, 17, 11, 13, 23, 17, 19, 3, 5, 7, 47, 11, 13, 41, 17, 19, 47, 23, 43, 3],
  [5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 7, 17, 11, 13, 23, 17, 3, 3, 5, 3, 5, 7, 13, 3, 5, 7, 17, 11, 13, 23, 17, 3, 3, 5, 3, 5, 7, 13, 3, 5, 7, 3, 5, 7, 3, 5, 3, 5, 7, 13],
  [11, 13, 3, 3, 5, 7, 11, 11, 13, 17, 17, 19, 23, 23, 3, 5, 7, 3, 3, 5, 7, 3, 5, 3, 5, 7, 3, 5, 7, 19, 11, 13, 31, 3, 5, 7, 3, 5, 3, 3, 5, 7, 3, 5, 3, 5, 7, 3, 5, 7],
  [19, 11, 13, 3, 5, 7, 3, 5, 7, 3, 5, 7, 43, 11, 13, 61, 3, 5, 3, 5, 7, 3, 5, 7, 19, 11, 13, 3, 5, 7, 31, 3, 5, 7, 3, 5, 3, 5, 7, 13, 11, 13, 19, 17, 19, 31, 23, 29, 31, 3],
  [5, 7, 53, 11, 13, 41, 17, 19, 3, 5, 7, 53, 11, 3, 5, 7, 19, 3, 5, 3, 5, 7, 3, 3, 5, 7, 3, 5, 7, 17, 11, 13, 23, 17, 19, 29, 23, 3, 5, 7, 31, 11, 13, 3, 3, 5, 7, 11, 11, 13],
  [17, 17, 3, 5, 7, 61, 3, 5, 3, 5, 7, 13, 11, 13, 3, 5, 7, 103, 11, 13, 31, 3, 5, 7, 23, 11, 3, 3, 5, 3, 5, 7, 13, 3, 5, 7, 3, 5, 7, 3, 5, 3, 3, 5, 3, 5, 7, 3, 5, 7],
  [19, 3, 5, 3, 3, 5, 7, 3, 5, 7, 17, 11, 3, 3, 5, 7, 11, 11, 3, 5, 7, 19, 3, 5, 3, 5, 7, 13, 11, 13, 19, 3, 5, 7, 23, 11, 3, 5, 7, 19, 11, 13, 3, 3, 5, 7, 3, 5, 3, 3],
  [5, 7, 11, 11, 13, 17, 17, 3, 5, 7, 31, 11, 13, 31, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 7, 3, 5, 3, 5, 7, 13, 11, 13, 19, 17, 19, 3, 5, 7, 31, 3, 5, 7, 17, 11, 3, 5, 7, 3],
  [5, 7, 3, 5, 7, 31, 3, 5, 7, 17, 11, 3, 5, 7, 19, 11, 13, 3, 5, 7, 31, 11, 13, 37, 3, 5, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 11, 11, 13, 17, 17, 19, 23, 23, 43, 29, 29, 3, 3, 5]
]

private lemma super_ok_2 : checkOddBlocks 2009 super_2 = true := rfl

private lemma super_len_2 : totalLen super_2 = 500 := rfl

private def super_3 : List (List ℕ) := [
  [7, 11, 11, 3, 5, 7, 19, 3, 5, 3, 5, 7, 13, 11, 13, 19, 3, 5, 3, 5, 7, 13, 3, 5, 7, 17, 11, 13, 3, 5, 7, 3, 5, 7, 53, 11, 13, 3, 5, 3, 5, 7, 3, 5, 7, 19, 11, 13, 37, 17],
  [19, 31, 3, 5, 7, 29, 11, 3, 3, 5, 7, 11, 11, 13, 17, 17, 3, 5, 7, 37, 11, 13, 31, 17, 19, 37, 23, 41, 43, 3, 5, 3, 3, 5, 7, 11, 11, 13, 3, 5, 7, 3, 5, 3, 5, 7, 13, 11, 13, 3],
  [5, 7, 3, 5, 7, 31, 3, 5, 3, 5, 7, 13, 3, 5, 7, 17, 11, 13, 23, 17, 19, 29, 23, 3, 3, 5, 3, 3, 5, 7, 11, 11, 13, 3, 5, 7, 23, 11, 13, 29, 17, 19, 41, 23, 37, 41, 29, 3, 3, 5],
  [7, 3, 5, 7, 3, 5, 7, 3, 5, 3, 5, 7, 3, 3, 5, 7, 11, 11, 13, 3, 5, 3, 5, 7, 13, 11, 13, 3, 3, 5, 7, 11, 11, 3, 3, 5, 7, 11, 11, 13, 17, 17, 3, 3, 5, 7, 11, 11, 13, 17],
  [17, 3, 5, 7, 3, 5, 7, 31, 11, 13, 37, 17, 19, 43, 3, 5, 7, 29, 11, 13, 41, 17, 3, 5, 7, 67, 3, 5, 3, 3, 5, 3, 3, 5, 7, 11, 11, 13, 17, 17, 19, 23, 23, 3, 5, 7, 31, 3, 5, 7],
  [17, 11, 13, 3, 5, 7, 3, 5, 7, 59, 11, 3, 3, 5, 3, 5, 7, 3, 3, 5, 7, 3, 5, 7, 17, 11, 3, 3, 5, 7, 11, 11, 13, 3, 5, 7, 23, 11, 3, 3, 5, 7, 11, 11, 3, 5, 7, 19, 11, 13],
  [37, 3, 5, 7, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 7, 3, 5, 7, 3, 5, 7, 29, 11, 13, 41, 17, 3, 5, 7, 31, 11, 13, 3, 3, 5, 3, 5, 7, 13, 11, 13, 19, 3, 5, 7, 3, 5, 3, 5],
  [7, 13, 3, 5, 7, 17, 11, 3, 5, 7, 19, 3, 5, 7, 3, 5, 7, 3, 5, 7, 29, 11, 13, 53, 17, 19, 41, 23, 3, 5, 7, 3, 3, 5, 7, 11, 11, 3, 5, 7, 19, 11, 13, 61, 3, 5, 3, 5, 7, 3],
  [5, 7, 19, 11, 13, 79, 17, 19, 3, 3, 5, 7, 11, 11, 3, 5, 7, 19, 11, 13, 79, 3, 5, 3, 3, 5, 7, 11, 11, 3, 5, 7, 19, 11, 13, 31, 3, 5, 3, 5, 7, 13, 3, 5, 7, 17, 11, 13, 23, 17],
  [19, 3, 5, 3, 5, 7, 3, 3, 5, 3, 5, 7, 3, 3, 5, 7, 11, 11, 13, 3, 5, 3, 5, 7, 13, 11, 13, 19, 17, 19, 37, 3, 5, 7, 29, 11, 13, 53, 17, 19, 41, 23, 3, 5, 7, 31, 11, 13, 3, 3]
]

private lemma super_ok_3 : checkOddBlocks 3009 super_3 = true := rfl

private lemma super_len_3 : totalLen super_3 = 500 := rfl

private def super_4 : List (List ℕ) := [
  [5, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 3, 5, 7, 17, 11, 13, 23, 17, 19, 29, 23, 3, 3, 5, 7, 3, 5, 7, 17, 11, 13, 23, 17, 3, 5, 7, 3, 5, 7, 31, 11, 13, 3, 3, 5, 7, 3, 5, 7],
  [17, 11, 13, 3, 5, 7, 29, 11, 13, 47, 17, 3, 3, 5, 3, 5, 7, 3, 5, 7, 19, 11, 13, 43, 3, 5, 3, 3, 5, 7, 11, 11, 13, 17, 17, 19, 3, 5, 7, 29, 11, 13, 53, 17, 19, 41, 23, 43, 3, 5],
  [7, 53, 11, 3, 5, 7, 3, 3, 5, 7, 11, 11, 3, 3, 5, 7, 11, 11, 3, 3, 5, 7, 11, 11, 3, 5, 7, 3, 3, 5, 7, 11, 11, 3, 3, 5, 7, 11, 11, 3, 5, 7, 3, 5, 7, 37, 3, 5, 7, 17],
  [11, 13, 23, 17, 19, 29, 23, 61, 41, 29, 31, 3, 5, 7, 47, 11, 3, 3, 5, 7, 11, 11, 3, 5, 7, 19, 3, 5, 7, 3, 5, 7, 23, 11, 3, 5, 7, 19, 11, 13, 31, 17, 19, 3, 5, 7, 3, 5, 7, 43],
  [11, 13, 3, 5, 7, 61, 11, 13, 3, 3, 5, 7, 11, 11, 13, 17, 17, 19, 3, 5, 7, 3, 5, 3, 5, 7, 3, 5, 7, 3, 5, 7, 31, 11, 13, 31, 17, 19, 3, 3, 5, 7, 11, 11, 3, 5, 7, 19, 11, 13],
  [61, 3, 5, 7, 3, 5, 3, 3, 5, 3, 5, 7, 13, 11, 13, 19, 17, 19, 31, 23, 29, 3, 3, 5, 7, 11, 11, 13, 3, 5, 7, 3, 5, 7, 29, 11, 13, 59, 17, 3, 5, 7, 31, 3, 5, 7, 3, 5, 7, 3],
  [5, 7, 29, 11, 13, 71, 17, 19, 3, 5, 7, 47, 11, 13, 53, 17, 3, 3, 5, 3, 5, 7, 3, 3, 5, 7, 3, 5, 7, 3, 5, 7, 23, 11, 3, 5, 7, 3, 5, 7, 31, 11, 13, 3, 5, 7, 37, 11, 13, 3],
  [5, 7, 61, 11, 13, 61, 17, 19, 3, 3, 5, 7, 3, 5, 3, 5, 7, 13, 11, 13, 19, 17, 19, 3, 5, 7, 31, 3, 5, 7, 17, 11, 13, 23, 17, 19, 29, 23, 61, 3, 5, 3, 3, 5, 3, 5, 7, 3, 3, 5],
  [7, 11, 11, 13, 3, 5, 3, 5, 7, 13, 11, 13, 19, 3, 5, 7, 23, 11, 13, 29, 17, 19, 53, 23, 43, 41, 29, 31, 3, 5, 7, 53, 11, 3, 5, 7, 3, 5, 7, 73, 11, 13, 3, 5, 7, 37, 11, 13, 43, 3],
  [5, 7, 3, 5, 7, 29, 11, 3, 5, 7, 19, 11, 13, 3, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 7, 3, 5, 7, 23, 11, 3, 3, 5, 3, 5, 7, 13, 11, 13, 19, 3, 5, 7, 3, 5]
]

private lemma super_ok_4 : checkOddBlocks 4009 super_4 = true := rfl

private lemma super_len_4 : totalLen super_4 = 496 := rfl

theorem OMA.solution : OMA.R_UntouchableNumber_unique_odd_untouchable_conjecture_R3.H2 := by
  intro m hodd hm5000 hne5
  have hmod : m % 2 = 1 := by rcases hodd with ⟨t, rfl⟩; omega
  by_cases hm9 : m < 9
  · have hcases : m = 1 ∨ m = 3 ∨ m = 7 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact not_isUntouchable_mersenne (a := 1) (by decide)
    · exact not_isUntouchable_mersenne (a := 2) (by decide)
    · exact not_isUntouchable_mersenne (a := 3) (by decide)
  ·
    by_cases h0 : m < 1009
    · exact forall_odd_not_isUntouchable_of_checkOddBlocks super_0 9 super_ok_0 m (by omega) (by rw [super_len_0]; omega) (by omega)
    ·
      by_cases h1 : m < 2009
      · exact forall_odd_not_isUntouchable_of_checkOddBlocks super_1 1009 super_ok_1 m (by omega) (by rw [super_len_1]; omega) (by omega)
      ·
        by_cases h2 : m < 3009
        · exact forall_odd_not_isUntouchable_of_checkOddBlocks super_2 2009 super_ok_2 m (by omega) (by rw [super_len_2]; omega) (by omega)
        ·
          by_cases h3 : m < 4009
          · exact forall_odd_not_isUntouchable_of_checkOddBlocks super_3 3009 super_ok_3 m (by omega) (by rw [super_len_3]; omega) (by omega)
          ·
            exact forall_odd_not_isUntouchable_of_checkOddBlocks super_4 4009 super_ok_4 m (by omega) (by rw [super_len_4]; omega) (by omega)
