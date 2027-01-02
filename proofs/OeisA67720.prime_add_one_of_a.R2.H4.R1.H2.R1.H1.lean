-- Credit: @CainMinami
import OMAReductions.R_OeisA67720_prime_add_one_of_a_R2_H4_R1_H2_R1

/-
For `303 < k ≤ 606`, we have `k^2 + 1 ≤ 367237 < 607^2`.
We implement a verified trial-division totient evaluator `totientFast` (handling factor `2`
and then odd trial divisors `d = 3, 5, ..., 607`) and certify via `decide +kernel` that for every
`k ∈ [304, 606]`, either `φ(k + 1) = k` (forcing `k + 1` to be prime) or
`φ(k^2 + 1) ≠ k * φ(k + 1)`.
-/

namespace OMA.Proof_OeisA67720_R2_H4_R1_H2_R1_H1

private def stripPow (p m acc : ℕ) : ℕ → ℕ × ℕ
  | 0 => (m, acc)
  | fuel + 1 =>
    if m % p == 0 then stripPow p (m / p) (acc * p) fuel
    else (m, acc)

private lemma stripPow_spec {p m acc fuel : ℕ} (hp : 2 ≤ p) (hm : 0 < m)
    (hlt : m < 2 ^ fuel) :
    ∃ e : ℕ, m = p ^ e * (stripPow p m acc fuel).1 ∧
      (stripPow p m acc fuel).2 = acc * p ^ e ∧
      ¬ p ∣ (stripPow p m acc fuel).1 ∧
      0 < (stripPow p m acc fuel).1 ∧
      (stripPow p m acc fuel).1 ≤ m := by
  induction fuel generalizing m acc with
  | zero => simp at hlt; omega
  | succ fuel ih =>
    rw [stripPow]
    by_cases hd : m % p == 0
    · rw [if_pos hd]
      have hdvd : p ∣ m := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hd)
      have hm' : 0 < m / p := Nat.div_pos (Nat.le_of_dvd hm hdvd) (by omega)
      have hlt' : m / p < 2 ^ fuel := by
        rw [pow_succ'] at hlt
        have := Nat.mul_div_cancel' hdvd
        nlinarith
      obtain ⟨e, he1, he2, hnd, hpos, hle⟩ := ih hm' hlt'
      refine ⟨e + 1, ?_, ?_, hnd, hpos, le_trans hle (Nat.div_le_self m p)⟩
      · have := Nat.mul_div_cancel' hdvd
        calc m = p * (m / p) := this.symm
          _ = p * (p ^ e * (stripPow p (m / p) (acc * p) fuel).1) := by rw [← he1]
          _ = p ^ (e + 1) * (stripPow p (m / p) (acc * p) fuel).1 := by ring
      · rw [he2]; ring
    · rw [if_neg hd]
      have hnd : ¬ p ∣ m := fun h => hd (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd h))
      exact ⟨0, by simp, by simp, hnd, hm, le_refl m⟩

private lemma prime_of_min_factor_ge {d m : ℕ} (hm : 2 ≤ m) (hsq : m < d * d)
    (hmin : ∀ q : ℕ, q.Prime → q ∣ m → d ≤ q) : m.Prime := by
  rw [Nat.prime_def_lt']
  refine ⟨hm, fun k hk2 hklt hkdvd => ?_⟩
  let q := m.minFac
  have hqp : q.Prime := Nat.minFac_prime (by omega)
  have hqd : q ∣ m := Nat.minFac_dvd m
  have hdq : d ≤ q := hmin q hqp hqd
  have hqk : q ≤ k := Nat.minFac_le_of_dvd hk2 hkdvd
  have hmd : m / k ∣ m := Nat.div_dvd_of_dvd hkdvd
  have hmd2 : 2 ≤ m / k := by
    have := Nat.div_mul_cancel hkdvd
    nlinarith
  have hqmd : q ≤ m / k := Nat.minFac_le_of_dvd hmd2 hmd
  have hmul := Nat.div_mul_cancel hkdvd
  nlinarith

private def totientOdd (d m : ℕ) : ℕ → ℕ
  | 0 => if m ≤ 1 then 1 else m - 1
  | fuel + 1 =>
    if m ≤ 1 then 1
    else if m < d * d then m - 1
    else if m % d == 0 then
      let r := stripPow d (m / d) 1 19
      (d - 1) * r.2 * totientOdd (d + 2) r.1 fuel
    else
      totientOdd (d + 2) m fuel

private lemma totientOdd_eq (fuel d m : ℕ) (hd : 3 ≤ d) (hodd : d % 2 = 1)
    (hm : 0 < m) (hm_lt : m < 2 ^ 19) (hbound : m < (d + 2 * fuel) * (d + 2 * fuel))
    (hmin : ∀ q : ℕ, q.Prime → q ∣ m → d ≤ q) :
    totientOdd d m fuel = m.totient := by
  induction fuel generalizing d m with
  | zero =>
    rw [totientOdd]
    by_cases h1 : m ≤ 1
    · rw [if_pos h1]
      have hm1 : m = 1 := by omega
      subst hm1; simp
    · rw [if_neg h1]
      have hsq : m < d * d := by simpa using hbound
      exact (Nat.totient_prime (prime_of_min_factor_ge (by omega) hsq hmin)).symm
  | succ fuel ih =>
    rw [totientOdd]
    by_cases h1 : m ≤ 1
    · rw [if_pos h1]
      have hm1 : m = 1 := by omega
      subst hm1; simp
    · rw [if_neg h1]
      by_cases hsq : m < d * d
      · rw [if_pos hsq]
        exact (Nat.totient_prime (prime_of_min_factor_ge (by omega) hsq hmin)).symm
      · rw [if_neg hsq]
        by_cases hdvd_b : m % d == 0
        · rw [if_pos hdvd_b]
          have hdvd : d ∣ m := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hdvd_b)
          have hdp : d.Prime := by
            let q := d.minFac
            have hqp : q.Prime := Nat.minFac_prime (by omega)
            have hqd : q ∣ d := Nat.minFac_dvd d
            have hle1 : d ≤ q := hmin q hqp (dvd_trans hqd hdvd)
            have hle2 : q ≤ d := Nat.le_of_dvd (by omega) hqd
            have hqe : q = d := by omega
            exact hqe ▸ hqp
          have hm_div_pos : 0 < m / d := Nat.div_pos (Nat.le_of_dvd hm hdvd) (by omega)
          have hm_div_lt : m / d < 2 ^ 19 := lt_of_le_of_lt (Nat.div_le_self m d) hm_lt
          obtain ⟨e, he1, he2, hnd, hr_pos, hr_le⟩ :=
            stripPow_spec (p := d) (by omega) hm_div_pos hm_div_lt
          set r := stripPow d (m / d) 1 19
          have hm_eq : m = d ^ (e + 1) * r.1 := by
            have := Nat.mul_div_cancel' hdvd
            calc m = d * (m / d) := this.symm
              _ = d * (d ^ e * r.1) := by rw [← he1]
              _ = d ^ (e + 1) * r.1 := by ring
          have hr_le_m : r.1 ≤ m := le_trans hr_le (Nat.div_le_self m d)
          have hr_bound : r.1 < (d + 2 + 2 * fuel) * (d + 2 + 2 * fuel) := by
            have : d + 2 + 2 * fuel = d + 2 * (fuel + 1) := by omega
            rw [this]
            exact lt_of_le_of_lt hr_le_m hbound
          have hr_min : ∀ q : ℕ, q.Prime → q ∣ r.1 → d + 2 ≤ q := by
            intro q hq hqr
            have hqm : q ∣ m := by rw [hm_eq]; exact dvd_mul_of_dvd_right hqr _
            have hdq : d ≤ q := hmin q hq hqm
            have hne : q ≠ d := fun h => hnd (h ▸ hqr)
            rcases hq.eq_two_or_odd with rfl | hqodd
            · omega
            · omega
          have hih := ih (d + 2) r.1 (by omega) (by omega) hr_pos
            (lt_of_le_of_lt hr_le_m hm_lt) hr_bound hr_min
          dsimp only
          rw [hih, he2, one_mul]
          have hcop : (d ^ (e + 1)).Coprime r.1 :=
            Nat.Coprime.pow_left (e + 1) (hdp.coprime_iff_not_dvd.mpr hnd)
          rw [hm_eq, Nat.totient_mul hcop, Nat.totient_prime_pow_succ hdp e]
          ring
        · rw [if_neg hdvd_b]
          have hnd : ¬ d ∣ m := fun h => hdvd_b (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd h))
          have hbound' : m < (d + 2 + 2 * fuel) * (d + 2 + 2 * fuel) := by
            have : d + 2 + 2 * fuel = d + 2 * (fuel + 1) := by omega
            rw [this]
            exact hbound
          have hmin' : ∀ q : ℕ, q.Prime → q ∣ m → d + 2 ≤ q := by
            intro q hq hqm
            have hdq : d ≤ q := hmin q hq hqm
            have hne : q ≠ d := fun h => hnd (h ▸ hqm)
            rcases hq.eq_two_or_odd with rfl | hqodd
            · omega
            · omega
          exact ih (d + 2) m (by omega) (by omega) hm hm_lt hbound' hmin'

private def totientFast (m : ℕ) : ℕ :=
  if m % 2 == 0 then
    let r := stripPow 2 (m / 2) 1 19
    r.2 * totientOdd 3 r.1 302
  else
    totientOdd 3 m 302

private lemma totientFast_eq {m : ℕ} (hm : 0 < m) (hlt : m < 368449) :
    totientFast m = m.totient := by
  rw [totientFast]
  by_cases h2 : m % 2 == 0
  · rw [if_pos h2]
    have hdvd : 2 ∣ m := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2)
    have hm_div_pos : 0 < m / 2 := Nat.div_pos (Nat.le_of_dvd hm hdvd) (by omega)
    have hm_div_lt : m / 2 < 2 ^ 19 := by
      have := Nat.div_le_self m 2
      omega
    obtain ⟨e, he1, he2, hnd, hr_pos, hr_le⟩ :=
      stripPow_spec (p := 2) (le_refl 2) hm_div_pos hm_div_lt
    set r := stripPow 2 (m / 2) 1 19
    have hm_eq : m = 2 ^ (e + 1) * r.1 := by
      have := Nat.mul_div_cancel' hdvd
      calc m = 2 * (m / 2) := this.symm
        _ = 2 * (2 ^ e * r.1) := by rw [← he1]
        _ = 2 ^ (e + 1) * r.1 := by ring
    have hr_le_m : r.1 ≤ m := le_trans hr_le (Nat.div_le_self m 2)
    have hih := totientOdd_eq 302 3 r.1 (by omega) (by omega) hr_pos (by omega) (by omega)
      (fun q hq hqr => by
        have hne : q ≠ 2 := fun h => hnd (h ▸ hqr)
        have h2le := hq.two_le
        omega)
    dsimp only
    rw [hih, he2, one_mul]
    have hcop : (2 ^ (e + 1)).Coprime r.1 :=
      Nat.Coprime.pow_left (e + 1) (Nat.prime_two.coprime_iff_not_dvd.mpr hnd)
    rw [hm_eq, Nat.totient_mul hcop, Nat.totient_prime_pow_succ Nat.prime_two e]
    ring
  · rw [if_neg h2]
    have hnd : ¬ 2 ∣ m := fun h => h2 (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd h))
    exact totientOdd_eq 302 3 m (by omega) (by omega) hm (by omega) (by omega)
      (fun q hq hqm => by
        have hne : q ≠ 2 := fun h => hnd (h ▸ hqm)
        have h2le := hq.two_le
        omega)

private def checkOffset (i : ℕ) : Bool :=
  let k := 304 + i
  let phi1 := totientFast (k + 1)
  (phi1 == k) || (totientFast (k * k + 1) != k * phi1)

private lemma all_ok : (List.range 303).all checkOffset = true := by
  decide +kernel

end OMA.Proof_OeisA67720_R2_H4_R1_H2_R1_H1

open OMA.Proof_OeisA67720_R2_H4_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_OeisA67720_prime_add_one_of_a_R2_H4_R1_H2_R1.H1 := by
  intro k hlo hhi hphi hnp _ _ _ _ _ _ _
  have hok := List.all_eq_true.mp all_ok (k - 304) (List.mem_range.mpr (by omega))
  unfold checkOffset at hok
  have hk_eq : 304 + (k - 304) = k := by omega
  rw [hk_eq] at hok
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hok
  have hphi1 : totientFast (k + 1) = (k + 1).totient := totientFast_eq (by omega) (by omega)
  rw [hphi1] at hok
  rcases hok with hprime_phi | hne
  · exact hnp ((Nat.totient_eq_iff_prime (by omega)).mp (by simpa using hprime_phi))
  · have hphi2 : totientFast (k * k + 1) = (k ^ 2 + 1).totient := by
      rw [show k * k + 1 = k ^ 2 + 1 by ring]
      exact totientFast_eq (by positivity) (by nlinarith)
    rw [hphi2] at hne
    exact hne hphi
