import OMAReductions.R_oeis_a175424_R1_H2_R1_H2_R1_H1_R1

-- Credit: @vavo

private theorem factors (l : List ℕ) :
    2 ^ (l.filter (fun x => x % 2 == 0)).length * 5 ^ l.count 5 ∣ l.prod := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    by_cases h : x = 5
    · subst x
      simp [List.filter, pow_succ]
      rw [← mul_assoc, mul_comm _ 5]
      exact Nat.mul_dvd_mul_left 5 ih
    by_cases he : x % 2 = 0
    · simp [List.filter, h, he, pow_succ]
      rw [mul_comm _ 2, mul_assoc]
      exact Nat.mul_dvd_mul (Nat.dvd_of_mod_eq_zero he) ih
    · have hx : x % 2 = 1 := by omega
      simp [List.filter, h, hx]
      exact dvd_mul_of_dvd_right ih x

private theorem residue (b : ℕ) (hb : b = 2 ∨ b = 4 ∨ b = 6 ∨ b = 8) (k : ℕ) :
    (b ^ 2500) ^ (k+1) % 100000 = 9376 := by
  have h : b ^ 2500 % 100000 = 9376 := by
    rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
  induction k with
  | zero => simpa using h
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih, h]

private theorem hasZero (m : ℕ) (hm : 10000 ≤ m) (h : m % 100000 = 9376) :
    0 ∈ Nat.digits 10 m := by
  have step (x : ℕ) (hx : 0 < x) (h : 0 ∈ Nat.digits 10 (x/10)) :
      0 ∈ Nat.digits 10 x := by
    rw [Nat.digits_eq_cons_digits_div (by decide) hx.ne']
    exact List.mem_cons_of_mem _ h
  apply step _ (by omega)
  apply step _ (by omega)
  apply step _ (by omega)
  apply step _ (by omega)
  rw [Nat.digits_eq_cons_digits_div (by decide) (by omega), List.mem_cons]
  left
  omega

theorem OMA.solution : OMA.R_oeis_a175424_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro n hn l he hf
  have hd : 2500 ∣ l.prod :=
    dvd_trans (Nat.mul_dvd_mul (Nat.pow_dvd_pow 2 he) (Nat.pow_dvd_pow 5 hf)) (factors l)
  obtain ⟨k, hk⟩ := hd
  rw [hk]
  cases k with
  | zero => simp
  | succ k =>
    by_cases hz : n % 10 = 0
    · left
      rw [hz, zero_pow (by positivity)]
      decide
    right
    have hb : n % 10 = 2 ∨ n % 10 = 4 ∨ n % 10 = 6 ∨ n % 10 = 8 := by omega
    apply hasZero
    · have := Nat.pow_le_pow_left (show 2 ≤ n % 10 by omega) 14
      exact le_trans (by decide : 10000 ≤ 2 ^ 14)
        (this.trans (Nat.pow_le_pow_right (by omega) (by omega)))
    · rw [pow_mul]
      exact residue _ hb k
