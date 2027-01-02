import OMAReductions.R_oeis_a292083_R2_H1_R1

theorem OMA.solution : OMA.R_oeis_a292083_R2_H1_R1.H2 := by
  unfold OMA.R_oeis_a292083_R2_H1_R1.H2
  intro n b hn hnb hcoprime
  by_contra hnp
  -- If n > 1 and not prime, it has a prime factor p <= sqrt(n)
  have h_pos : 0 < n := Nat.lt_trans (by decide) hn
  have hp_val : Nat.Prime (Nat.minFac n) := Nat.minFac_prime (Nat.ne_of_gt hn)
  have hpd : Nat.minFac n ∣ n := Nat.minFac_dvd n
  
  -- Nat.minFac_sq_le_self takes (0 < n) and (¬ n.Prime)
  have hple_sq : (Nat.minFac n) ^ 2 ≤ n := Nat.minFac_sq_le_self h_pos hnp
  
  -- Since n < (b+1)^2, p*p <= n < (b+1)^2 implies p < b+1, so p <= b
  have h_p_le_b : Nat.minFac n ≤ b := by
    have hsq : (Nat.minFac n) ^ 2 < (b + 1) ^ 2 := lt_of_le_of_lt hple_sq (by rw [pow_two]; exact hnb)
    have := (Nat.pow_lt_pow_iff_left (n := 2) (by decide)).mp hsq
    exact Nat.le_of_lt_succ this
  
  -- p divides b! because p <= b
  have h_p_dvd_fact : Nat.minFac n ∣ Nat.factorial b := Nat.dvd_factorial hp_val.pos h_p_le_b
  
  -- p divides gcd(b!, n)
  have h_p_dvd_gcd : Nat.minFac n ∣ Nat.gcd (Nat.factorial b) n := Nat.dvd_gcd h_p_dvd_fact hpd
  
  -- gcd(b!, n) = 1, so p ∣ 1, contradiction
  rw [Nat.Coprime] at hcoprime
  have h_one : Nat.gcd (Nat.factorial b) n = 1 := hcoprime
  rw [h_one] at h_p_dvd_gcd
  have h_p_eq_one : Nat.minFac n = 1 := Nat.dvd_one.mp h_p_dvd_gcd
  exact Nat.not_prime_one (h_p_eq_one ▸ hp_val)
