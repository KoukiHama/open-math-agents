-- Credit: @CainMinami
import OMAReductions.R_DubnerConjecture_dubner_conjecture_R1_H2_R1_H2_R1

namespace OMA.P_DubnerConjecture_dubner_conjecture_R1_H2_R1_H2_R1_H1

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101]

private def isPrimeFast (m : ℕ) : Bool :=
  decide (2 ≤ m) && decide (m < 10609) &&
    smallPrimes.all (fun r => decide (r = m) || decide (m % r ≠ 0))

private theorem mem_smallPrimes_of_prime {d : ℕ} (hd : d.Prime) (hlt : d < 103) :
    d ∈ smallPrimes := by
  have hdec : ∀ x : Fin 103, 2 ≤ x.val →
      ([2, 3, 5, 7].all fun r => decide (x.val ≤ r) || decide (x.val % r ≠ 0)) = true →
      x.val ∈ smallPrimes := by
    decide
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

private theorem isPrime_of_fast {m : ℕ} (h : isPrimeFast m = true) : m.Prime := by
  simp only [isPrimeFast, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true] at h
  rcases h with ⟨⟨hm2, hmlt⟩, hall⟩
  by_contra hnp
  have hm1 : m ≠ 1 := by omega
  have hd_prime : m.minFac.Prime := Nat.minFac_prime hm1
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
  have hd_lt : m.minFac < 103 := by
    by_contra hge
    have h103 : 103 ≤ m.minFac := by omega
    have hsq : 103 * 103 ≤ m.minFac * m.minFac := Nat.mul_le_mul h103 h103
    omega
  have hd_mem : m.minFac ∈ smallPrimes := mem_smallPrimes_of_prime hd_prime hd_lt
  rcases hall m.minFac hd_mem with heq | hmod
  · exact hd_ne heq
  · exact hmod (Nat.mod_eq_zero_of_dvd hd_dvd)

private def witnessList : List ℕ :=
  [73, 151, 1153, 601, 349, 103, 31, 1033, 43, 199,
   433, 31, 643, 43, 229, 463, 31, 643, 43, 109,
   31, 61, 43, 73, 109, 61, 151, 73, 31, 109,
   43, 151, 103, 61, 139, 73, 151, 883, 139, 199,
   103, 109, 823, 193, 199, 181, 139, 193, 151, 229]

private def checkOne (k : ℕ) : Bool :=
  let n := 10004 + 6 * k
  let p := witnessList.getD k 0
  let q := n - p
  decide (31 ≤ p) && decide (31 ≤ q) &&
  decide (p % 6 = 1) && decide (q % 6 = 1) &&
  decide (p + q = n) &&
  isPrimeFast p && isPrimeFast (p - 2) &&
  isPrimeFast q && isPrimeFast (q - 2)

private def checkRange : ℕ → Bool
  | 0 => true
  | k + 1 => checkOne k && checkRange k

private theorem checkRange_spec {m k : ℕ} (h : checkRange m = true) (hk : k < m) :
    checkOne k = true := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [checkRange, Bool.and_eq_true] at h
    by_cases heq : k = m
    · exact heq ▸ h.1
    · exact ih h.2 (by omega)

private theorem checkRange_50 : checkRange 50 = true := by
  decide

end OMA.P_DubnerConjecture_dubner_conjecture_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_DubnerConjecture_dubner_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro n hgt hle hmod _ _ _ _ _ _ _
  have hk_lt : (n - 10004) / 6 < 50 := by omega
  have hn_eq : 10004 + 6 * ((n - 10004) / 6) = n := by omega
  have hc := OMA.P_DubnerConjecture_dubner_conjecture_R1_H2_R1_H2_R1_H1.checkRange_spec
    OMA.P_DubnerConjecture_dubner_conjecture_R1_H2_R1_H2_R1_H1.checkRange_50 hk_lt
  simp only [OMA.P_DubnerConjecture_dubner_conjecture_R1_H2_R1_H2_R1_H1.checkOne,
    Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨hp31, hq31⟩, hpmod⟩, hqmod⟩, hsum⟩, hpp⟩, hpp2⟩, hqp⟩, hqp2⟩
  refine ⟨_, _,
    OMA.P_DubnerConjecture_dubner_conjecture_R1_H2_R1_H2_R1_H1.isPrime_of_fast hpp,
    OMA.P_DubnerConjecture_dubner_conjecture_R1_H2_R1_H2_R1_H1.isPrime_of_fast hpp2,
    OMA.P_DubnerConjecture_dubner_conjecture_R1_H2_R1_H2_R1_H1.isPrime_of_fast hqp,
    OMA.P_DubnerConjecture_dubner_conjecture_R1_H2_R1_H2_R1_H1.isPrime_of_fast hqp2,
    hp31, hq31, hpmod, hqmod, ?_⟩
  omega
