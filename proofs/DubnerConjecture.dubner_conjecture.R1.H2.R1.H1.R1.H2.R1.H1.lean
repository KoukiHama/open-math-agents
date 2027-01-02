-- Credit: @CainMinami
import OMAReductions.R_DubnerConjecture_dubner_conjecture_R1_H2_R1_H1_R1_H2_R1

namespace OMA.P_DubnerConjecture_dubner_conjecture_R1_H2_R1_H1_R1_H2_R1_H1

private def primorial139 : ℕ :=
  10014646650599190067509233131649940057366334653200433090

private def gcdFuel : ℕ → ℕ → ℕ → ℕ
  | 0, a, _ => a
  | k + 1, a, b => if b == 0 then a else gcdFuel k b (a % b)

private theorem dvd_gcdFuel {k a b d : ℕ} (ha : d ∣ a) (hb : d ∣ b) :
    d ∣ gcdFuel k a b := by
  induction k generalizing a b with
  | zero => exact ha
  | succ k ih =>
    simp only [gcdFuel]
    split
    · exact ha
    · exact ih hb ((Nat.dvd_mod_iff hb).mpr ha)

private theorem prime_dvd_primorial139 {d : ℕ} (hd : d.Prime) (hlt : d < 149) :
    d ∣ primorial139 := by
  have hdec : ∀ x : Fin 149, 2 ≤ x.val →
      ([2, 3, 5, 7, 11].all fun r => decide (x.val ≤ r) || decide (x.val % r ≠ 0)) = true →
      primorial139 % x.val = 0 := by
    decide
  apply Nat.dvd_of_mod_eq_zero
  apply hdec ⟨d, hlt⟩ hd.two_le
  simp only [List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  intro r hr
  by_cases hle : d ≤ r
  · exact Or.inl hle
  · right
    intro hmod
    have hdvd : r ∣ d := Nat.dvd_of_mod_eq_zero hmod
    have hr2 : 2 ≤ r := by
      simp at hr
      omega
    rcases hd.eq_one_or_self_of_dvd r hdvd with rfl | rfl <;> omega

private theorem prime_of_dvd_coprime {m a fuel : ℕ} (hm1 : 149 ≤ m) (hm2 : m < 22201)
    (hdvd_a : m ∣ a) (hcop : gcdFuel fuel a (primorial139 % a) = 1) : m.Prime := by
  by_contra hnp
  have hm1' : m ≠ 1 := by omega
  have hd_prime : m.minFac.Prime := Nat.minFac_prime hm1'
  have hd_dvd : m.minFac ∣ m := Nat.minFac_dvd m
  have hd_ne : m.minFac ≠ m := fun heq => hnp (heq ▸ hd_prime)
  have hd_sq : m.minFac * m.minFac ≤ m := by
    have hq_dvd : m / m.minFac ∣ m := Nat.div_dvd_of_dvd hd_dvd
    have hq_mul : m.minFac * (m / m.minFac) = m := Nat.mul_div_cancel' hd_dvd
    have hq_pos : 0 < m / m.minFac :=
      Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd) hd_prime.pos
    have hq_ne1 : m / m.minFac ≠ 1 := by
      intro h1
      rw [h1, Nat.mul_one] at hq_mul
      exact hd_ne hq_mul
    have hle : m.minFac ≤ m / m.minFac := Nat.minFac_le_of_dvd (by omega) hq_dvd
    calc m.minFac * m.minFac ≤ m.minFac * (m / m.minFac) := Nat.mul_le_mul_left _ hle
      _ = m := hq_mul
  have hd_lt : m.minFac < 149 := by
    by_contra hge
    have h149 : 149 ≤ m.minFac := by omega
    have hsq : 149 * 149 ≤ m.minFac * m.minFac := Nat.mul_le_mul h149 h149
    omega
  have hd_P : m.minFac ∣ primorial139 := prime_dvd_primorial139 hd_prime hd_lt
  have hd_a : m.minFac ∣ a := dvd_trans hd_dvd hdvd_a
  have hd_mod : m.minFac ∣ primorial139 % a := (Nat.dvd_mod_iff hd_a).mpr hd_P
  have hd_1 : m.minFac ∣ 1 := hcop ▸ dvd_gcdFuel hd_a hd_mod
  exact hd_prime.ne_one (Nat.dvd_one.mp hd_1)

private def isSmallTwinP (p : ℕ) : Bool :=
  p == 29 || p == 41 || p == 59 || p == 71 || p == 101 || p == 107 || p == 137

private theorem smallTwinP_spec {p : ℕ} (h : isSmallTwinP p = true) :
    p.Prime ∧ (p + 2).Prime := by
  simp only [isSmallTwinP, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl <;>
    exact ⟨by decide, by decide⟩

private def checkPair (n p : ℕ) : Bool :=
  decide (29 ≤ p) && decide (p % 6 = 5) && decide (p + 151 ≤ n) &&
  if isSmallTwinP p then
    let q := n - p
    let prod := q * (q - 2)
    gcdFuel 29 prod (primorial139 % prod) == 1
  else
    let q := n - p
    let prod := p * (p + 2) * q * (q - 2)
    decide (149 ≤ p) && (gcdFuel 46 prod (primorial139 % prod) == 1)

private theorem checkPair_spec {n p : ℕ} (hle : n ≤ 22000) (hmod : n % 6 = 0)
    (hc : checkPair n p = true) :
    p.Prime ∧ (p + 2).Prime ∧ (n - p).Prime ∧ (n - p - 2).Prime ∧
      29 ≤ p ∧ 31 ≤ n - p ∧ p % 6 = 5 ∧ (n - p) % 6 = 1 ∧ p + (n - p) = n := by
  simp only [checkPair, Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hc with ⟨⟨⟨hp29, hpmod⟩, hple⟩, hprime⟩
  have hq31 : 31 ≤ n - p := by omega
  have hqmod : (n - p) % 6 = 1 := by omega
  have hsum : p + (n - p) = n := by omega
  split at hprime
  · rename_i hsmall
    have hcop : gcdFuel 29 ((n - p) * (n - p - 2)) (primorial139 % ((n - p) * (n - p - 2))) = 1 := by
      simpa using hprime
    rcases smallTwinP_spec hsmall with ⟨hpp, hpp2⟩
    have hqp : (n - p).Prime :=
      prime_of_dvd_coprime (by omega) (by omega) (dvd_mul_right _ _) hcop
    have hqp2 : (n - p - 2).Prime :=
      prime_of_dvd_coprime (by omega) (by omega) (dvd_mul_left _ _) hcop
    exact ⟨hpp, hpp2, hqp, hqp2, hp29, hq31, hpmod, hqmod, hsum⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hprime
    rcases hprime with ⟨hp149, hcop⟩
    have hpp : p.Prime :=
      prime_of_dvd_coprime hp149 (by omega)
        (dvd_trans (dvd_mul_right p (p + 2)) (dvd_trans (dvd_mul_right _ (n - p)) (dvd_mul_right _ (n - p - 2)))) hcop
    have hpp2 : (p + 2).Prime :=
      prime_of_dvd_coprime (by omega) (by omega)
        (dvd_trans (dvd_mul_left (p + 2) p) (dvd_trans (dvd_mul_right _ (n - p)) (dvd_mul_right _ (n - p - 2)))) hcop
    have hqp : (n - p).Prime :=
      prime_of_dvd_coprime (by omega) (by omega)
        (dvd_trans (dvd_mul_left (n - p) (p * (p + 2))) (dvd_mul_right _ (n - p - 2))) hcop
    have hqp2 : (n - p - 2).Prime :=
      prime_of_dvd_coprime (by omega) (by omega) (dvd_mul_left _ _) hcop
    exact ⟨hpp, hpp2, hqp, hqp2, hp29, hq31, hpmod, hqmod, hsum⟩

private def checkListLen (n : ℕ) : ℕ → List ℕ → Bool
  | 0, [] => true
  | m + 1, p :: ps => checkPair n p && checkListLen (n + 6) m ps
  | _, _ => false

private theorem exists_of_checkListLen {m : ℕ} {ws : List ℕ} {base k : ℕ}
    (hchk : checkListLen base m ws = true) (hk : k < m) :
    ∃ p, checkPair (base + 6 * k) p = true := by
  induction m generalizing base k ws with
  | zero => omega
  | succ m ih =>
    cases ws with
    | nil => simp [checkListLen] at hchk
    | cons p ps =>
      simp only [checkListLen, Bool.and_eq_true] at hchk
      cases k with
      | zero => exact ⟨p, by simpa using hchk.1⟩
      | succ k =>
        rcases ih (k := k) hchk.2 (by omega) with ⟨p', hp'⟩
        exact ⟨p', by rwa [show base + 6 + 6 * k = base + 6 * (k + 1) by omega] at hp'⟩

private theorem exists_of_block {base len : ℕ} {ws : List ℕ}
    (h : checkListLen base len ws = true) {n : ℕ}
    (hlo : base ≤ n) (hhi : n < base + 6 * len) (hmod : n % 6 = 0) (hb : base % 6 = 0) :
    ∃ p, checkPair n p = true := by
  have hk : (n - base) / 6 < len := by omega
  have heq : base + 6 * ((n - base) / 6) = n := by omega
  rcases exists_of_checkListLen h hk with ⟨p, hp⟩
  exact ⟨p, heq ▸ hp⟩

private def chunk0 : List ℕ := [
  1721, 71, 3257, 311, 137, 2801, 101, 107, 191, 197,
  1721, 179, 137, 191, 29, 821, 29, 1427, 41, 59,
  821, 59, 197, 71, 29, 821, 41, 107, 101, 59,
  881, 29, 137, 29, 137, 41, 59, 107, 59, 179,
  71, 179, 137, 101, 107, 101, 107, 227, 431, 137,
  1031, 137, 197, 149, 269, 1031, 179, 227, 179, 197,
  191, 197, 1607, 29, 227, 41, 227, 347, 59, 347,
  71, 269, 1427, 269, 1019, 101, 107, 347, 311, 419,
  311, 137, 1427, 149, 347, 2081, 29, 1487, 41, 419,
  191, 59, 617, 71, 857, 1301, 29, 4127, 41, 107
]

private theorem check_chunk0 : checkListLen 11004 100 chunk0 = true := by
  decide

private def chunk1 : List ℕ := [
  431, 59, 1607, 71, 137, 281, 149, 1607, 101, 107,
  311, 179, 617, 191, 137, 521, 149, 1277, 641, 227,
  1451, 29, 617, 41, 29, 1451, 41, 827, 71, 59,
  431, 71, 857, 101, 29, 461, 41, 107, 281, 59,
  2381, 71, 137, 29, 149, 41, 101, 107, 59, 179,
  71, 191, 137, 431, 149, 101, 107, 227, 461, 179,
  1871, 29, 197, 41, 269, 641, 29, 227, 41, 239,
  191, 59, 1607, 71, 107, 881, 227, 347, 29, 107,
  41, 149, 1667, 29, 137, 41, 149, 347, 59, 29,
  71, 41, 1697, 191, 59, 101, 71, 3557, 29, 227
]

private theorem check_chunk1 : checkListLen 11604 100 chunk1 = true := by
  decide

private def chunk2 : List ℕ := [
  41, 101, 107, 59, 1289, 71, 197, 137, 179, 149,
  101, 29, 2237, 29, 179, 41, 59, 197, 59, 347,
  71, 1619, 227, 101, 107, 101, 107, 1427, 431, 137,
  311, 137, 617, 149, 29, 1061, 41, 1487, 179, 59,
  191, 71, 347, 419, 227, 311, 101, 107, 239, 1427,
  431, 269, 137, 269, 149, 281, 431, 827, 311, 179,
  311, 29, 197, 41, 347, 431, 59, 227, 71, 239,
  461, 521, 857, 29, 107, 41, 281, 1607, 59, 137,
  71, 149, 2237, 461, 599, 101, 107, 347, 191, 197,
  3461, 137, 1697, 149, 227, 521, 239, 1667, 179, 419
]

private theorem check_chunk2 : checkListLen 12204 100 chunk2 = true := by
  decide

private def chunk3 : List ℕ := [
  191, 197, 1697, 281, 857, 1481, 227, 1787, 29, 617,
  41, 617, 4337, 59, 347, 71, 521, 1787, 659, 809,
  101, 107, 827, 1451, 29, 881, 41, 857, 149, 59,
  821, 71, 617, 179, 1229, 191, 101, 107, 29, 29,
  41, 41, 137, 59, 59, 71, 71, 2027, 269, 179,
  101, 101, 107, 881, 1019, 311, 137, 137, 149, 149,
  1091, 347, 2237, 179, 179, 191, 191, 197, 599, 1277,
  1061, 227, 227, 239, 29, 431, 41, 347, 269, 59,
  281, 71, 2237, 1049, 1607, 311, 101, 107, 1091, 419,
  521, 347, 137, 821, 29, 1301, 41, 1277, 569, 59
]

private theorem check_chunk3 : checkListLen 12804 100 chunk3 = true := by
  decide

private def chunk4 : List ℕ := [
  1151, 71, 197, 419, 29, 431, 41, 107, 1289, 59,
  461, 71, 137, 659, 149, 881, 101, 107, 2339, 179,
  521, 191, 137, 1289, 149, 1301, 641, 227, 569, 179,
  3251, 191, 197, 599, 269, 1451, 281, 227, 809, 239,
  641, 311, 1277, 659, 269, 1061, 281, 347, 1151, 1319,
  881, 29, 1607, 29, 809, 41, 29, 347, 29, 419,
  41, 59, 857, 59, 29, 71, 41, 1427, 101, 59,
  101, 71, 617, 149, 137, 1031, 29, 107, 41, 197,
  191, 59, 137, 71, 29, 191, 41, 3467, 29, 59,
  41, 71, 197, 29, 137, 41, 101, 107, 59, 239
]

private theorem check_chunk4 : checkListLen 13404 100 chunk4 = true := by
  decide

private def chunk5 : List ℕ := [
  71, 107, 137, 191, 29, 101, 29, 827, 41, 59,
  1061, 59, 197, 71, 2309, 191, 101, 107, 29, 107,
  41, 197, 137, 59, 137, 71, 149, 827, 239, 179,
  101, 107, 197, 191, 197, 281, 137, 227, 149, 227,
  311, 239, 857, 179, 269, 191, 29, 1277, 41, 419,
  1301, 59, 3257, 71, 569, 431, 461, 347, 29, 107,
  41, 659, 617, 59, 137, 71, 149, 1487, 1871, 29,
  101, 41, 1427, 191, 59, 521, 71, 2087, 149, 29,
  1481, 41, 107, 179, 59, 191, 71, 137, 281, 149,
  461, 101, 107, 239, 179, 641, 29, 137, 29, 149
]

private theorem check_chunk5 : checkListLen 14004 100 chunk5 = true := by
  decide

private def chunk6 : List ℕ := [
  41, 59, 227, 29, 179, 41, 191, 197, 59, 29,
  71, 41, 227, 431, 59, 101, 71, 827, 149, 269,
  641, 101, 107, 149, 197, 191, 197, 137, 179, 149,
  191, 197, 347, 239, 179, 881, 191, 197, 239, 827,
  281, 461, 227, 269, 239, 281, 431, 1487, 569, 29,
  311, 41, 1697, 599, 59, 1031, 71, 1607, 1019, 569,
  641, 101, 107, 419, 599, 431, 1277, 137, 419, 149,
  431, 641, 1277, 1031, 179, 461, 191, 197, 521, 827,
  521, 461, 227, 1019, 239, 521, 569, 1787, 569, 269,
  821, 281, 1277, 569, 29, 1091, 41, 1427, 599, 59
]

private theorem check_chunk6 : checkListLen 14604 100 chunk6 = true := by
  decide

private def chunk7 : List ℕ := [
  641, 71, 347, 659, 599, 641, 101, 107, 659, 809,
  4091, 641, 137, 1031, 149, 3251, 29, 857, 41, 29,
  2711, 41, 197, 71, 59, 1031, 29, 227, 41, 107,
  821, 29, 107, 41, 137, 821, 59, 137, 71, 107,
  881, 179, 827, 101, 107, 881, 149, 197, 1481, 137,
  3251, 149, 227, 191, 197, 1451, 179, 1667, 191, 197,
  1481, 239, 1697, 311, 227, 1031, 239, 1607, 29, 347,
  41, 269, 347, 59, 1019, 71, 521, 1277, 29, 29,
  41, 41, 827, 59, 59, 71, 71, 857, 149, 599,
  101, 101, 107, 29, 29, 41, 41, 137, 59, 59
]

private theorem check_chunk7 : checkListLen 15204 100 chunk7 = true := by
  decide

private def chunk8 : List ℕ := [
  71, 71, 1427, 179, 179, 101, 101, 107, 269, 569,
  281, 137, 137, 149, 149, 311, 569, 617, 179, 29,
  191, 41, 197, 1619, 59, 311, 71, 227, 239, 239,
  2081, 101, 107, 29, 269, 41, 281, 137, 59, 149,
  71, 311, 1427, 419, 179, 101, 107, 197, 29, 29,
  41, 41, 227, 59, 59, 71, 71, 857, 179, 269,
  101, 29, 107, 41, 827, 461, 59, 137, 71, 29,
  641, 41, 347, 101, 59, 191, 29, 197, 41, 137,
  311, 59, 107, 71, 239, 1721, 179, 137, 101, 107,
  281, 281, 617, 1031, 137, 311, 149, 197, 29, 659
]

private theorem check_chunk8 : checkListLen 15804 100 chunk8 = true := by
  decide

private def chunk9 : List ℕ := [
  41, 179, 227, 59, 197, 71, 857, 1997, 311, 227,
  101, 107, 827, 29, 347, 41, 137, 617, 59, 1229,
  71, 461, 347, 179, 659, 101, 107, 827, 431, 347,
  521, 137, 857, 149, 419, 641, 431, 1487, 179, 569,
  191, 197, 1787, 29, 599, 41, 29, 617, 41, 809,
  71, 59, 827, 29, 659, 41, 107, 857, 59, 107,
  71, 137, 1487, 149, 137, 101, 107, 617, 179, 1487,
  191, 137, 1697, 149, 197, 881, 29, 1997, 41, 227,
  191, 59, 827, 71, 1019, 281, 227, 857, 29, 107,
  41, 809, 1667, 59, 137, 71, 149, 1697, 1019, 347
]

private theorem check_chunk9 : checkListLen 16404 100 chunk9 = true := by
  decide

private def chunk10 : List ℕ := [
  101, 29, 827, 41, 197, 1061, 59, 857, 71, 29,
  431, 41, 1427, 101, 59, 191, 71, 2237, 281, 137,
  431, 101, 107, 239, 1787, 461, 179, 137, 191, 149,
  281, 827, 5417, 569, 179, 311, 29, 197, 41, 29,
  881, 41, 227, 71, 59, 641, 71, 1997, 101, 107,
  1721, 101, 107, 29, 137, 41, 149, 137, 59, 149,
  71, 179, 347, 191, 179, 101, 107, 197, 431, 29,
  521, 41, 227, 149, 29, 821, 41, 1277, 179, 59,
  191, 71, 107, 311, 857, 821, 29, 107, 41, 149,
  641, 59, 137, 71, 149, 281, 191, 197, 101, 107
]

private theorem check_chunk10 : checkListLen 17004 100 chunk10 = true := by
  decide

private def chunk11 : List ℕ := [
  311, 29, 197, 41, 29, 5021, 41, 227, 71, 59,
  1031, 71, 1487, 101, 29, 1061, 41, 107, 29, 59,
  41, 71, 137, 59, 149, 71, 101, 107, 191, 29,
  101, 41, 137, 311, 59, 521, 29, 227, 41, 179,
  1151, 59, 107, 71, 29, 191, 41, 137, 101, 59,
  1451, 71, 2027, 239, 137, 641, 29, 107, 29, 569,
  41, 59, 137, 59, 29, 71, 41, 347, 101, 29,
  101, 41, 197, 461, 59, 1151, 71, 107, 29, 29,
  41, 29, 107, 41, 59, 71, 59, 137, 71, 149,
  101, 29, 107, 29, 107, 41, 59, 137, 59, 137
]

private theorem check_chunk11 : checkListLen 17604 100 chunk11 = true := by
  decide

private def chunk12 : List ℕ := [
  71, 149, 227, 101, 107, 101, 107, 197, 191, 137,
  3671, 137, 227, 29, 227, 41, 179, 347, 59, 29,
  71, 41, 347, 29, 59, 41, 71, 617, 59, 419,
  71, 101, 107, 149, 347, 101, 107, 137, 179, 149,
  191, 137, 617, 149, 179, 431, 191, 197, 179, 659,
  191, 197, 227, 269, 239, 281, 227, 2657, 29, 269,
  41, 29, 617, 41, 599, 71, 59, 617, 71, 569,
  101, 107, 347, 101, 107, 521, 137, 617, 149, 137,
  431, 149, 857, 179, 419, 191, 179, 1697, 191, 197,
  431, 227, 2687, 239, 227, 461, 239, 827, 269, 809
]

private theorem check_chunk12 : checkListLen 18204 100 chunk12 = true := by
  decide

private def chunk13 : List ℕ := [
  281, 269, 827, 281, 1229, 311, 881, 857, 311, 569,
  821, 347, 827, 569, 347, 641, 857, 617, 599, 857,
  881, 617, 1277, 29, 29, 41, 41, 4337, 59, 59,
  71, 71, 1607, 461, 1019, 101, 101, 107, 1451, 1049,
  521, 137, 137, 149, 149, 821, 827, 1427, 179, 179,
  191, 29, 197, 41, 1289, 821, 59, 227, 71, 239,
  641, 29, 1427, 41, 107, 281, 59, 1607, 29, 137,
  41, 149, 1277, 29, 107, 41, 179, 347, 59, 137,
  71, 107, 1697, 1049, 227, 101, 107, 1277, 149, 197,
  431, 137, 1607, 149, 227, 191, 197, 1427, 179, 857
]

private theorem check_chunk13 : checkListLen 18804 100 chunk13 = true := by
  decide

private def chunk14 : List ℕ := [
  191, 29, 1427, 41, 347, 521, 59, 1487, 29, 29,
  41, 41, 1427, 59, 59, 71, 29, 1667, 41, 137,
  101, 59, 107, 71, 1427, 641, 137, 137, 29, 107,
  41, 1049, 1607, 59, 137, 71, 149, 197, 419, 2657,
  101, 107, 227, 191, 197, 461, 137, 1697, 149, 227,
  281, 239, 1427, 179, 29, 191, 41, 827, 281, 59,
  1451, 71, 347, 29, 1667, 41, 101, 107, 59, 347,
  71, 617, 137, 419, 149, 101, 107, 1877, 29, 179,
  41, 137, 197, 59, 827, 71, 29, 227, 41, 239,
  101, 59, 1667, 71, 269, 431, 137, 1697, 29, 107
]

private theorem check_chunk14 : checkListLen 19404 100 chunk14 = true := by
  decide

private def chunk15 : List ℕ := [
  41, 311, 2027, 29, 137, 41, 149, 347, 29, 1997,
  41, 107, 1787, 59, 197, 71, 107, 2267, 149, 227,
  101, 107, 2087, 149, 1229, 191, 137, 1877, 149, 29,
  191, 41, 1277, 179, 59, 191, 71, 2237, 239, 347,
  281, 101, 107, 29, 569, 41, 809, 137, 59, 149,
  71, 347, 617, 431, 179, 101, 107, 197, 461, 659,
  521, 137, 227, 149, 29, 431, 41, 1487, 179, 59,
  191, 71, 2687, 419, 1019, 431, 101, 107, 29, 1049,
  41, 599, 137, 59, 29, 71, 41, 827, 569, 29,
  101, 41, 197, 569, 59, 821, 29, 107, 41, 239
]

private theorem check_chunk15 : checkListLen 20004 100 chunk15 = true := by
  decide

private def chunk16 : List ℕ := [
  641, 59, 107, 71, 149, 191, 197, 137, 101, 107,
  431, 29, 197, 41, 137, 461, 59, 197, 71, 239,
  281, 179, 227, 101, 29, 311, 41, 617, 809, 29,
  821, 41, 1877, 29, 59, 41, 71, 107, 59, 29,
  71, 41, 107, 311, 59, 101, 71, 137, 659, 149,
  461, 101, 107, 149, 29, 1091, 41, 137, 179, 59,
  191, 71, 227, 431, 179, 1031, 101, 107, 29, 269,
  41, 281, 137, 29, 29, 41, 41, 347, 59, 59,
  71, 29, 197, 41, 599, 101, 59, 107, 71, 239,
  1151, 137, 137, 101, 107, 191, 197, 827, 179, 137
]

private theorem check_chunk16 : checkListLen 20604 100 chunk16 = true := by
  decide

private def chunk17 : List ℕ := [
  191, 149, 197, 29, 419, 41, 179, 227, 59, 197,
  71, 461, 3527, 269, 227, 101, 107, 827, 1289, 419,
  311, 137, 617, 149, 29, 1931, 41, 347, 179, 59,
  191, 71, 1697, 419, 29, 431, 41, 107, 239, 59,
  431, 71, 137, 269, 149, 281, 101, 107, 431, 179,
  311, 191, 137, 29, 149, 41, 347, 227, 29, 179,
  41, 191, 197, 59, 29, 71, 41, 227, 419, 29,
  101, 29, 617, 29, 59, 41, 59, 107, 59, 29,
  71, 41, 107, 101, 59, 101, 71, 137, 239, 137,
  1301, 101, 107, 149, 29, 281, 41, 137, 179, 59
]

private theorem check_chunk17 : checkListLen 21204 100 chunk17 = true := by
  decide

private def chunk18 : List ℕ := [
  191, 71, 227, 809, 179, 311, 101, 107, 239, 269,
  881, 29, 137, 41, 149, 281, 59, 347, 71, 179,
  311, 191, 197, 101, 107, 431, 311, 227, 1949, 137,
  461, 149, 347
]

private theorem check_chunk18 : checkListLen 21804 33 chunk18 = true := by
  decide

private theorem exists_checkPair {n : ℕ} (hgt : 11000 < n) (hle : n ≤ 22000) (hmod : n % 6 = 0) :
    ∃ p, checkPair n p = true := by
  match h : (n - 11004) / 600 with
  | 0 => exact exists_of_block check_chunk0 (by omega) (by omega) hmod (by omega)
  | 1 => exact exists_of_block check_chunk1 (by omega) (by omega) hmod (by omega)
  | 2 => exact exists_of_block check_chunk2 (by omega) (by omega) hmod (by omega)
  | 3 => exact exists_of_block check_chunk3 (by omega) (by omega) hmod (by omega)
  | 4 => exact exists_of_block check_chunk4 (by omega) (by omega) hmod (by omega)
  | 5 => exact exists_of_block check_chunk5 (by omega) (by omega) hmod (by omega)
  | 6 => exact exists_of_block check_chunk6 (by omega) (by omega) hmod (by omega)
  | 7 => exact exists_of_block check_chunk7 (by omega) (by omega) hmod (by omega)
  | 8 => exact exists_of_block check_chunk8 (by omega) (by omega) hmod (by omega)
  | 9 => exact exists_of_block check_chunk9 (by omega) (by omega) hmod (by omega)
  | 10 => exact exists_of_block check_chunk10 (by omega) (by omega) hmod (by omega)
  | 11 => exact exists_of_block check_chunk11 (by omega) (by omega) hmod (by omega)
  | 12 => exact exists_of_block check_chunk12 (by omega) (by omega) hmod (by omega)
  | 13 => exact exists_of_block check_chunk13 (by omega) (by omega) hmod (by omega)
  | 14 => exact exists_of_block check_chunk14 (by omega) (by omega) hmod (by omega)
  | 15 => exact exists_of_block check_chunk15 (by omega) (by omega) hmod (by omega)
  | 16 => exact exists_of_block check_chunk16 (by omega) (by omega) hmod (by omega)
  | 17 => exact exists_of_block check_chunk17 (by omega) (by omega) hmod (by omega)
  | 18 => exact exists_of_block check_chunk18 (by omega) (by omega) hmod (by omega)
  | _ + 19 => omega

end OMA.P_DubnerConjecture_dubner_conjecture_R1_H2_R1_H1_R1_H2_R1_H1

theorem OMA.solution : OMA.R_DubnerConjecture_dubner_conjecture_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n hgt hle hmod _ _ _ _ _ _ _
  rcases OMA.P_DubnerConjecture_dubner_conjecture_R1_H2_R1_H1_R1_H2_R1_H1.exists_checkPair hgt hle hmod with ⟨p, hp⟩
  exact ⟨p, n - p, OMA.P_DubnerConjecture_dubner_conjecture_R1_H2_R1_H1_R1_H2_R1_H1.checkPair_spec hle hmod hp⟩
