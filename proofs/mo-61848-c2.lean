import OMAStatements.S_mo_61848_c2

open scoped ArithmeticFunction.sigma
open Finset

private def geom (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => 1 + p * geom p n

private theorem geom_sigma {p : ℕ} (hp : p.Prime) (n : ℕ) :
    σ 1 (p ^ n) = geom p n := by
  rw [ArithmeticFunction.sigma_apply_prime_pow hp]
  simp only [Nat.mul_one]
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    rw [geom, ← ih, Finset.sum_range_succ']
    simp only [pow_zero, pow_succ', Finset.mul_sum]
    omega

private theorem geom_pos (p n : ℕ) : 0 < geom p n := by
  cases n <;> simp [geom]

private theorem geom_exp {p : ℕ} (hp : 0 < p) : StrictMono (geom p) := by
  apply strictMono_nat_of_lt_succ
  intro n
  change geom p n < 1 + p * geom p n
  have := Nat.mul_le_mul_right (geom p n) hp
  omega

private theorem geom_base {p q : ℕ} (hpq : p ≤ q) (n : ℕ) :
    geom p n ≤ geom q n := by
  induction n with
  | zero => rfl
  | succ n ih => exact Nat.add_le_add_left (Nat.mul_le_mul hpq ih) 1

private theorem geom_base_strict {p q n : ℕ} (hpq : p < q) (hn : 1 ≤ n) :
    geom p n < geom q n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  change 1 + p * geom p k < 1 + q * geom q k
  exact Nat.add_lt_add_left
    (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hpq (geom_pos p k))
      (Nat.mul_le_mul_left q (geom_base hpq.le k))) 1

private theorem geom_parity {p : ℕ} (hp : p % 2 = 1) (n : ℕ) :
    geom p n % 2 = (n + 1) % 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [geom, Nat.add_mod, Nat.mul_mod, hp, one_mul, ih]
    omega

private theorem geom_two (p : ℕ) : geom p 2 = 1 + p + p^2 := by
  simp only [geom]
  ring

private theorem geom_four (p : ℕ) :
    geom p 4 = 1 + p * (p + 1) * (p^2 + 1) := by
  simp only [geom]
  ring

private theorem geom_six (p : ℕ) :
    geom p 6 = 1 + p * (p + 1) * ((p^2 + p + 1) * (p^2 + 1 - p)) := by
  have h : p ≤ p^2 + 1 := by
    rw [pow_two]
    cases p with
    | zero => simp
    | succ p => nlinarith
  have h' := Nat.sub_add_cancel h
  simp only [geom]
  nlinarith [congrArg (fun x : ℕ => p * (p + 1) * (p^2 + p + 1) * x) h']

private theorem factor_bound {p : ℕ} (hp : 3 ≤ p) : p^2 + p + 1 < p^3 := by
  have h₁ : p < p^2 := by nlinarith [Nat.mul_le_mul_right p hp]
  have h₂ : 3 * p^2 ≤ p^3 := by
    calc
      3 * p^2 ≤ p * p^2 := Nat.mul_le_mul_right (p^2) hp
      _ = p^3 := by ring
  omega

theorem OMA.solution : type_of% @OMA.S_mo_61848_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro p q n m hp hq hp2 hq2 hn hm heq
    rw [geom_sigma hp, geom_sigma hq] at heq
    obtain ⟨a, ha⟩ := hp.odd_of_ne_two hp2
    obtain ⟨b, hb⟩ := hq.odd_of_ne_two hq2
    have hpodd : p % 2 = 1 := by omega
    have hqodd : q % 2 = 1 := by omega
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hpar : n % 2 = m % 2 := by
      have h := congrArg (fun x : ℕ => x % 2) heq
      rw [geom_parity hpodd, geom_parity hqodd] at h
      omega
    refine ⟨hpar, ⟨?_, ?_⟩, ?_⟩
    · rintro rfl
      exact (geom_exp hp.pos).injective heq
    · rintro rfl
      rcases lt_trichotomy p q with h | h | h
      · exact False.elim ((geom_base_strict h hn).ne heq)
      · exact h
      · exact False.elim ((geom_base_strict h hn).ne heq.symm)
    · intro hpq
      have hstep : m < n := by
        by_contra! h
        exact ((geom_exp hp.pos).monotone h |>.trans_lt (geom_base_strict hpq hm)).ne heq
      have hq1 : p + 1 < q := by omega
      have hqndvd : ∀ {x : ℕ}, 0 < x → x < q → ¬ q ∣ x :=
        fun hx hlt hd => (Nat.not_le_of_lt hlt) (Nat.le_of_dvd hx hd)
      refine ⟨?_, by omega, ?_⟩
      · by_contra! hm₂
        have : m = 1 := by omega
        subst m
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        change 1 + p * geom p k = 1 + q * 1 at heq
        have hd : p ∣ q := ⟨geom p k, by omega⟩
        rcases (Nat.dvd_prime hq).mp hd with h | h
        · omega
        · omega
      · intro hm₂
        subst m
        by_contra! hn₈
        have hc : n = 4 ∨ n = 6 := by omega
        rcases hc with rfl | rfl
        · have hc : geom (p^2) 2 < geom p 4 := by
            rw [geom_two, geom_four]
            nlinarith [hp.pos, (Nat.pow_pos hp.pos : 0 < p^3)]
          have hqgt : p^2 < q := by
            by_contra! h
            exact hc.not_ge (heq.le.trans (geom_base h 2))
          rw [geom_four, geom_two] at heq
          have hd : q ∣ p * (p + 1) * (p^2 + 1) := ⟨q+1, by
            have h := Nat.add_left_cancel (show 1 + p*(p+1)*(p^2+1) = 1 + q*(q+1) by
              calc
                _ = 1 + q + q^2 := heq
                _ = _ := by ring)
            exact h⟩
          rcases (hq.dvd_mul.mp hd) with hd | hd
          · rcases hq.dvd_mul.mp hd with hd | hd
            · exact hqndvd hp.pos hpq hd
            · exact hqndvd (by omega) hq1 hd
          · have he := Nat.le_of_dvd (by omega : 0 < p^2 + 1) hd
            have hqeq : q = p^2 + 1 := by omega
            have hp4 : p^2 % 2 = 1 := by rw [pow_two, Nat.mul_mod, hpodd]
            omega
        · have hc : geom (p^3) 2 < geom p 6 := by
            norm_num only [geom]
            nlinarith [hp.pos, (Nat.pow_pos hp.pos : 0 < p^2), (Nat.pow_pos hp.pos : 0 < p^4),
              (Nat.pow_pos hp.pos : 0 < p^5)]
          have hqgt : p^3 < q := by
            by_contra! h
            exact hc.not_ge (heq.le.trans (geom_base h 2))
          rw [geom_six, geom_two] at heq
          have hd : q ∣ p * (p + 1) * ((p^2 + p + 1) * (p^2 + 1 - p)) :=
            ⟨q+1, Nat.add_left_cancel (heq.trans (by ring))⟩
          rcases hq.dvd_mul.mp hd with hd | hd
          · rcases hq.dvd_mul.mp hd with hd | hd
            · exact hqndvd hp.pos hpq hd
            · exact hqndvd (by omega) hq1 hd
          · have hf := (factor_bound hp3).trans hqgt
            rcases hq.dvd_mul.mp hd with hd | hd
            · exact hqndvd (by omega) hf hd
            · have hpp : p < p^2 := by nlinarith [Nat.mul_le_mul_right p hp3]
              exact hqndvd (by omega) (by omega) hd
  · rw [geom_sigma Nat.prime_two]
    rfl
  · rw [geom_sigma Nat.prime_five]
    rfl
