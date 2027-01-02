import OMAReductions.R_mo_314392_R2

-- Step mo-314392.R2.H1: hypothesis H1 of reduction mo-314392.R2
-- Credit: @granaria
-- Elementary proof via Brun's pure sieve, CRT periodicity on prime subsets,
-- and Chebyshev/Mertens elementary prime-reciprocal upper bound.

open Finset

namespace OMA.P_mo_314392_R2_H1

/-! ### Section 1: Elementary Chebyshev–Mertens upper bound on ∑_{p ≤ 2^t} 1/p -/

private lemma prod_Icc_one_eq_factorial (n : ℕ) :
    ∏ x ∈ Finset.Icc 1 n, x = n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by
      ext x; simp only [mem_Icc, mem_insert]; omega]
    rw [prod_insert (by simp), ih, Nat.factorial_succ]

private lemma pow_div_dvd_factorial {n p : ℕ} (hp : p.Prime) :
    p ^ (n / p) ∣ n.factorial := by
  let S : Finset ℕ := (Finset.Icc 1 (n / p)).image (fun j => j * p)
  have hcard : S.card = n / p := by
    rw [card_image_of_injective _ (fun a b h => mul_right_cancel₀ hp.ne_zero h)]
    simp
  have hsub : S ⊆ Finset.Icc 1 n := by
    intro x hx
    rcases mem_image.mp hx with ⟨j, hj, rfl⟩
    rw [mem_Icc] at hj ⊢
    refine ⟨Nat.mul_pos hj.1 hp.pos, ?_⟩
    calc j * p ≤ (n / p) * p := Nat.mul_le_mul_right p hj.2
      _ ≤ n := Nat.div_mul_le_self n p
  have hdvd1 : p ^ (n / p) ∣ ∏ x ∈ S, x := by
    rw [← hcard, ← prod_const]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun x hx => ?_
    rcases mem_image.mp hx with ⟨j, _, rfl⟩
    exact dvd_mul_left p j
  have hdvd2 : (∏ x ∈ S, x) ∣ ∏ x ∈ Finset.Icc 1 n, x :=
    Finset.prod_dvd_prod_of_subset S (Finset.Icc 1 n) id hsub
  rw [prod_Icc_one_eq_factorial] at hdvd2
  exact hdvd1.trans hdvd2

private lemma nat_prod_dvd_of_coprime {S : Finset ℕ} {f : ℕ → ℕ} {M : ℕ}
    (hcop : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → Nat.Coprime (f p) (f q))
    (hdvd : ∀ p ∈ S, f p ∣ M) : (∏ p ∈ S, f p) ∣ M := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    rw [Finset.prod_insert hps]
    refine Nat.Coprime.mul_dvd_of_dvd_of_dvd ?_ (hdvd p (mem_insert_self p s))
      (ih (fun a ha b hb hab => hcop a (mem_insert_of_mem ha) b (mem_insert_of_mem hb) hab)
          (fun a ha => hdvd a (mem_insert_of_mem ha)))
    exact Nat.Coprime.prod_right fun q hq =>
      hcop p (mem_insert_self p s) q (mem_insert_of_mem hq) (fun h => hps (h ▸ hq))

private lemma prod_pow_div_le_factorial (n : ℕ) :
    (∏ p ∈ Nat.primesLE n, p ^ (n / p)) ≤ n.factorial := by
  have hdvd : (∏ p ∈ Nat.primesLE n, p ^ (n / p)) ∣ n.factorial := by
    refine nat_prod_dvd_of_coprime ?_ fun p hp =>
      pow_div_dvd_factorial (Nat.prime_of_mem_primesLE hp)
    intro p hp q hq hpq
    exact (((Nat.coprime_primes (Nat.prime_of_mem_primesLE hp)
      (Nat.prime_of_mem_primesLE hq)).mpr hpq).pow_left _).pow_right _
  exact Nat.le_of_dvd (Nat.factorial_pos n) hdvd

private lemma sum_log_div_primesLE_le (n : ℕ) (hn : 1 ≤ n) :
    ∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / (p : ℝ) ≤ Real.log (n : ℝ) + 2 * Real.log 2 := by
  have hprod_le : ((∏ p ∈ Nat.primesLE n, p ^ (n / p) : ℕ) : ℝ) ≤ (n : ℝ) ^ n := by
    exact_mod_cast (prod_pow_div_le_factorial n).trans (Nat.factorial_le_pow n)
  have hprod_pos : (0 : ℝ) < ((∏ p ∈ Nat.primesLE n, p ^ (n / p) : ℕ) : ℝ) := by
    exact_mod_cast Finset.prod_pos fun p hp =>
      pow_pos (Nat.prime_of_mem_primesLE hp).pos _
  have hlog : Real.log ((∏ p ∈ Nat.primesLE n, p ^ (n / p) : ℕ) : ℝ) ≤
      Real.log ((n : ℝ) ^ n) := Real.log_le_log hprod_pos hprod_le
  have hlog_lhs : Real.log ((∏ p ∈ Nat.primesLE n, p ^ (n / p) : ℕ) : ℝ) =
      ∑ p ∈ Nat.primesLE n, ((n / p : ℕ) : ℝ) * Real.log (p : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod]
    · refine sum_congr rfl fun p _ => ?_
      rw [Nat.cast_pow, Real.log_pow]
    · intro p hp
      exact_mod_cast (pow_pos (Nat.prime_of_mem_primesLE hp).pos _).ne'
  rw [hlog_lhs, Real.log_pow] at hlog
  have hsub :
      (n : ℝ) * (∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / (p : ℝ)) -
        ∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) ≤
      ∑ p ∈ Nat.primesLE n, ((n / p : ℕ) : ℝ) * Real.log (p : ℝ) := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun p hp => ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primesLE hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
    have hlog_nonneg : 0 ≤ Real.log (p : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hp_prime.one_le)
    have hdiv : (n : ℝ) / (p : ℝ) - 1 ≤ ((n / p : ℕ) : ℝ) := by
      have hnat : n ≤ p * (n / p) + p := by
        have h1 := Nat.div_add_mod n p
        have h2 := Nat.mod_lt n hp_prime.pos
        omega
      have hreal : (n : ℝ) ≤ (p : ℝ) * ((n / p : ℕ) : ℝ) + (p : ℝ) := by exact_mod_cast hnat
      rw [sub_le_iff_le_add, div_le_iff₀ hp_pos]
      linarith
    calc (n : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) - Real.log (p : ℝ)
        = ((n : ℝ) / (p : ℝ) - 1) * Real.log (p : ℝ) := by ring
      _ ≤ ((n / p : ℕ) : ℝ) * Real.log (p : ℝ) :=
        mul_le_mul_of_nonneg_right hdiv hlog_nonneg
  have htheta : ∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) ≤ (2 * Real.log 2) * (n : ℝ) := by
    have h1 := Chebyshev.theta_le_log4_mul_x (x := (n : ℝ)) (Nat.cast_nonneg n)
    rw [Chebyshev.theta_eq_sum_primesLE_log] at h1
    have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
      norm_num
    rw [h4] at h1
    exact h1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hcomb : (n : ℝ) * (∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / (p : ℝ)) ≤
      (n : ℝ) * (Real.log (n : ℝ) + 2 * Real.log 2) := by
    linarith
  exact le_of_mul_le_mul_left hcomb hn_pos

private lemma abel_dyadic_sum (f : ℕ → ℝ) (t : ℕ) (ht : 2 ≤ t) :
    ∑ m ∈ Finset.Icc 2 t, (f m - f (m - 1)) / ((m - 1 : ℕ) : ℝ) =
      f t / ((t - 1 : ℕ) : ℝ) - f 1 +
        ∑ m ∈ Finset.Icc 2 (t - 1),
          f m * (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) := by
  induction t, ht using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    have hIcc1 : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    have hIcc2 : Finset.Icc 2 k = insert k (Finset.Icc 2 (k - 1)) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc1, sum_insert (by simp), ih, Nat.add_sub_cancel]
    rw [hIcc2, sum_insert (by simp; omega)]
    ring

private lemma harmonic_le_one_add_log (m : ℕ) (hm : 1 ≤ m) :
    ∑ j ∈ Finset.Icc 1 m, (1 : ℝ) / (j : ℝ) ≤ 1 + Real.log (m : ℝ) := by
  induction m, hm using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc, sum_insert (by simp)]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      have hexp : 1 - (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.exp (-(1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
        have h1 := Real.add_one_le_exp (-(1 : ℝ) / ((k + 1 : ℕ) : ℝ))
        have h2 : -(1 : ℝ) / ((k + 1 : ℕ) : ℝ) = -((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := neg_div _ _
        linarith
      have hfrac : 1 - (1 : ℝ) / ((k + 1 : ℕ) : ℝ) = (k : ℝ) / ((k + 1 : ℕ) : ℝ) := by
        field_simp
        push_cast
        ring
      rw [hfrac] at hexp
      have hlog := Real.log_le_log (div_pos hk_pos hk1_pos) hexp
      rw [Real.log_div hk_pos.ne' hk1_pos.ne', Real.log_exp, neg_div] at hlog
      linarith
    linarith

private lemma sum_inv_primes_pow_two_le (t : ℕ) (ht : 2 ≤ t) :
    ∑ p ∈ Nat.primesLE (2 ^ t), (1 : ℝ) / (p : ℝ) ≤ Real.log (t : ℝ) + 8 := by
  let A : ℕ → ℝ := fun m => ∑ p ∈ Nat.primesLE (2 ^ m), Real.log (p : ℝ) / (p : ℝ)
  let B : ℕ → Finset ℕ := fun m => Nat.primesLE (2 ^ m) \ Nat.primesLE (2 ^ (m - 1))
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hA_nonneg : ∀ m, 0 ≤ A m := fun m =>
    sum_nonneg fun p hp => div_nonneg
      (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le))
      (Nat.cast_nonneg p)
  have hA_bound : ∀ m, A m ≤ ((m : ℝ) + 2) * Real.log 2 := by
    intro m
    have h1 := sum_log_div_primesLE_le (2 ^ m) (Nat.one_le_pow m 2 (by norm_num))
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h1
    linarith
  have hsplit : ∑ p ∈ Nat.primesLE (2 ^ t), (1 : ℝ) / (p : ℝ) =
      (∑ p ∈ Nat.primesLE 2, (1 : ℝ) / (p : ℝ)) +
        ∑ m ∈ Finset.Icc 2 t, ∑ p ∈ B m, (1 : ℝ) / (p : ℝ) := by
    induction t, ht using Nat.le_induction with
    | base =>
      have hsub : Nat.primesLE 2 ⊆ Nat.primesLE (2 ^ 2) := by
        intro p hp
        simp only [Nat.mem_primesLE] at hp ⊢
        exact ⟨by omega, hp.2⟩
      rw [show Finset.Icc 2 2 = {2} by rfl, sum_singleton]
      simp only [B, show 2 - 1 = 1 by rfl, pow_one]
      rw [← sum_union disjoint_sdiff, Finset.union_sdiff_of_subset hsub]
    | succ k hk ih =>
      have hsub : Nat.primesLE (2 ^ k) ⊆ Nat.primesLE (2 ^ (k + 1)) := by
        intro p hp
        simp only [Nat.mem_primesLE] at hp ⊢
        exact ⟨hp.1.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)), hp.2⟩
      have hIcc : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      rw [hIcc, sum_insert (by simp), add_left_comm, ← ih]
      dsimp only [B]
      rw [Nat.add_sub_cancel]
      exact (Finset.sum_sdiff hsub).symm
  have hbase : ∑ p ∈ Nat.primesLE 2, (1 : ℝ) / (p : ℝ) ≤ 1 := by
    have h2 : Nat.primesLE 2 = {2} := by decide
    rw [h2, sum_singleton]
    norm_num
  have hB_le : ∀ m ∈ Finset.Icc 2 t,
      ∑ p ∈ B m, (1 : ℝ) / (p : ℝ) ≤
        (A m - A (m - 1)) / (((m - 1 : ℕ) : ℝ) * Real.log 2) := by
    intro m hm
    rw [mem_Icc] at hm
    have hsub : Nat.primesLE (2 ^ (m - 1)) ⊆ Nat.primesLE (2 ^ m) := by
      intro p hp
      simp only [Nat.mem_primesLE] at hp ⊢
      exact ⟨hp.1.trans (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le m 1)), hp.2⟩
    have hAdiff : A m - A (m - 1) = ∑ p ∈ B m, Real.log (p : ℝ) / (p : ℝ) := by
      dsimp only [A, B]
      rw [← Finset.sum_sdiff hsub]
      ring
    rw [hAdiff, sum_div]
    refine sum_le_sum fun p hp => ?_
    rw [Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE] at hp
    have hp_gt : 2 ^ (m - 1) < p := by
      by_contra hle
      exact hp.2 ⟨by omega, hp.1.2⟩
    have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < m - 1 by omega)
    have hdenom_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) * Real.log 2 := mul_pos hm1_pos hlog2_pos
    have hlogp : ((m - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (p : ℝ) := by
      have h1 : Real.log ((2 ^ (m - 1) : ℕ) : ℝ) ≤ Real.log (p : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast hp_gt.le)
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h1
      exact h1
    rw [le_div_iff₀ hdenom_pos]
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.1.2.pos
    calc (1 : ℝ) / (p : ℝ) * (((m - 1 : ℕ) : ℝ) * Real.log 2)
        = (((m - 1 : ℕ) : ℝ) * Real.log 2) / (p : ℝ) := by ring
      _ ≤ Real.log (p : ℝ) / (p : ℝ) := div_le_div_of_nonneg_right hlogp hp_pos.le
  let f : ℕ → ℝ := fun m => A m / Real.log 2
  have hf_bound : ∀ m, f m ≤ (m : ℝ) + 2 := fun m => by
    dsimp only [f]
    rw [div_le_iff₀ hlog2_pos]
    exact hA_bound m
  have hf1_nonneg : 0 ≤ f 1 := div_nonneg (hA_nonneg 1) hlog2_pos.le
  have hsum_B : ∑ m ∈ Finset.Icc 2 t, ∑ p ∈ B m, (1 : ℝ) / (p : ℝ) ≤
      f t / ((t - 1 : ℕ) : ℝ) - f 1 +
        ∑ m ∈ Finset.Icc 2 (t - 1), f m * (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) := by
    calc ∑ m ∈ Finset.Icc 2 t, ∑ p ∈ B m, (1 : ℝ) / (p : ℝ)
        ≤ ∑ m ∈ Finset.Icc 2 t, (A m - A (m - 1)) / (((m - 1 : ℕ) : ℝ) * Real.log 2) :=
          sum_le_sum hB_le
      _ = ∑ m ∈ Finset.Icc 2 t, (f m - f (m - 1)) / ((m - 1 : ℕ) : ℝ) := by
          refine sum_congr rfl fun m _ => ?_
          dsimp only [f]
          field_simp [hlog2_pos.ne']
      _ = _ := abel_dyadic_sum f t ht
  have hft : f t / ((t - 1 : ℕ) : ℝ) ≤ 4 := by
    have ht1_pos : (0 : ℝ) < ((t - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < t - 1 by omega)
    rw [div_le_iff₀ ht1_pos]
    have h1 := hf_bound t
    have h2 : (t : ℝ) + 2 ≤ 4 * ((t - 1 : ℕ) : ℝ) := by
      have : t + 2 ≤ 4 * (t - 1) := by omega
      exact_mod_cast this
    linarith
  have htail : ∑ m ∈ Finset.Icc 2 (t - 1), f m * (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) ≤
      Real.log (t : ℝ) + 3 := by
    have hterm : ∀ m ∈ Finset.Icc 2 (t - 1),
        f m * (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) ≤
          (1 : ℝ) / ((m - 1 : ℕ) : ℝ) + 2 * (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) := by
      intro m hm
      rw [mem_Icc] at hm
      have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m - 1 by omega)
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
      have hdiff_nonneg : 0 ≤ 1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ) := by
        rw [sub_nonneg]
        apply one_div_le_one_div_of_le hm1_pos
        exact_mod_cast Nat.sub_le m 1
      have h1 : f m * (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) ≤
          ((m : ℝ) + 2) * (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) :=
        mul_le_mul_of_nonneg_right (hf_bound m) hdiff_nonneg
      have hid : ((m : ℝ) + 2) * (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) =
          (1 : ℝ) / ((m - 1 : ℕ) : ℝ) + 2 * (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) := by
        have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        rw [hcast]
        have hm1_ne : (m : ℝ) - 1 ≠ 0 := by linarith
        field_simp [hm_pos.ne', hm1_ne]
        ring
      linarith
    calc ∑ m ∈ Finset.Icc 2 (t - 1), f m * (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ))
        ≤ ∑ m ∈ Finset.Icc 2 (t - 1),
            ((1 : ℝ) / ((m - 1 : ℕ) : ℝ) + 2 * (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ))) :=
          sum_le_sum hterm
      _ = (∑ m ∈ Finset.Icc 2 (t - 1), (1 : ℝ) / ((m - 1 : ℕ) : ℝ)) +
            2 * ∑ m ∈ Finset.Icc 2 (t - 1), (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) := by
          rw [sum_add_distrib, ← mul_sum]
      _ ≤ (1 + Real.log (t : ℝ)) + 2 * 1 := by
          refine add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ (by norm_num))
          · by_cases ht2 : t = 2
            · subst ht2
              simp
              have : (0 : ℝ) ≤ Real.log 2 := hlog2_pos.le
              linarith
            · have hreindex : ∑ m ∈ Finset.Icc 2 (t - 1), (1 : ℝ) / ((m - 1 : ℕ) : ℝ) =
                  ∑ j ∈ Finset.Icc 1 (t - 2), (1 : ℝ) / (j : ℝ) := by
                refine sum_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
                · intro m hm; rw [mem_Icc] at hm ⊢; omega
                · intro m₁ hm₁ m₂ hm₂ heq; rw [mem_Icc] at hm₁ hm₂; omega
                · intro j hj; rw [mem_Icc] at hj
                  exact ⟨j + 1, by rw [mem_Icc]; omega, by omega⟩
                · intro m _; rfl
              rw [hreindex]
              have hharm := harmonic_le_one_add_log (t - 2) (by omega)
              have hlog_le : Real.log ((t - 2 : ℕ) : ℝ) ≤ Real.log (t : ℝ) :=
                Real.log_le_log (by exact_mod_cast (show 0 < t - 2 by omega))
                  (by exact_mod_cast Nat.sub_le t 2)
              linarith
          · have htele : ∀ n : ℕ,
                ∑ m ∈ Finset.Icc 2 n, (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) ≤ 1 := by
              intro n
              by_cases hn : n < 2
              · have : Finset.Icc 2 n = ∅ := Finset.Icc_eq_empty (by omega)
                rw [this, sum_empty]; norm_num
              · have hsum_eq : ∀ k : ℕ, 1 ≤ k →
                    ∑ m ∈ Finset.Icc 2 k, (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) =
                      1 - 1 / (k : ℝ) := by
                  intro k hk
                  induction k, hk using Nat.le_induction with
                  | base => simp
                  | succ r hr ihr =>
                    have hI : Finset.Icc 2 (r + 1) = insert (r + 1) (Finset.Icc 2 r) := by
                      ext x; simp only [mem_Icc, mem_insert]; omega
                    rw [hI, sum_insert (by simp), ihr, Nat.add_sub_cancel]
                    ring
                rw [hsum_eq n (by omega)]
                have : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
                linarith
            exact htele (t - 1)
      _ = Real.log (t : ℝ) + 3 := by ring
  linarith

/-! ### Section 2: Bonferroni lower bound & elementary tail bounds -/

private lemma alt_sum_choose (n r : ℕ) :
    ∑ j ∈ Finset.range (r + 1), (-1 : ℝ) ^ j * (((n + 1).choose j : ℕ) : ℝ) =
      (-1 : ℝ) ^ r * ((n.choose r : ℕ) : ℝ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, Nat.cast_add]
    ring

private lemma bonferroni_lower (B : Finset ℕ) (m : ℕ) :
    ∑ S ∈ B.powerset.filter (fun S => S.card ≤ 2 * m + 1), (-1 : ℝ) ^ S.card ≤
      if B = ∅ then (1 : ℝ) else 0 := by
  by_cases hB : B = ∅
  · subst hB
    have hfilt : (∅ : Finset ℕ).powerset.filter (fun S => S.card ≤ 2 * m + 1) = {∅} := by
      ext S
      simp only [mem_filter, mem_powerset, subset_empty, mem_singleton]
      exact ⟨fun h => h.1, fun h => ⟨h, by subst h; simp⟩⟩
    rw [hfilt, if_pos rfl, sum_singleton]
    simp
  · rw [if_neg hB]
    have hpos : 0 < B.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hB)
    obtain ⟨n, hn⟩ : ∃ n, B.card = n + 1 := ⟨B.card - 1, by omega⟩
    have hfiber :
        ∑ S ∈ B.powerset.filter (fun S => S.card ≤ 2 * m + 1), (-1 : ℝ) ^ S.card =
          ∑ j ∈ Finset.range (2 * m + 2),
            ∑ S ∈ (B.powerset.filter (fun S => S.card ≤ 2 * m + 1)).filter
              (fun S => S.card = j), (-1 : ℝ) ^ S.card := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (2 * m + 2))]
      intro S hS
      rw [mem_filter] at hS
      rw [mem_range]; omega
    rw [hfiber]
    have heq :
        ∑ j ∈ Finset.range (2 * m + 2),
          ∑ S ∈ (B.powerset.filter (fun S => S.card ≤ 2 * m + 1)).filter
            (fun S => S.card = j), (-1 : ℝ) ^ S.card =
        ∑ j ∈ Finset.range (2 * m + 2), (-1 : ℝ) ^ j * (((n + 1).choose j : ℕ) : ℝ) := by
      refine sum_congr rfl fun j hj => ?_
      rw [mem_range] at hj
      have hset : (B.powerset.filter (fun S => S.card ≤ 2 * m + 1)).filter
          (fun S => S.card = j) = B.powersetCard j := by
        ext S
        simp only [mem_filter, mem_powerset, mem_powersetCard]
        constructor
        · rintro ⟨⟨hsub, _⟩, rfl⟩; exact ⟨hsub, rfl⟩
        · rintro ⟨hsub, rfl⟩; exact ⟨⟨hsub, by omega⟩, rfl⟩
      rw [hset]
      have hconst : ∑ S ∈ B.powersetCard j, (-1 : ℝ) ^ S.card =
          ∑ _S ∈ B.powersetCard j, (-1 : ℝ) ^ j :=
        sum_congr rfl fun S hS => by rw [(mem_powersetCard.mp hS).2]
      rw [hconst, sum_const, nsmul_eq_mul, Finset.card_powersetCard, hn, mul_comm]
    rw [heq, alt_sum_choose n (2 * m + 1)]
    have hodd : (-1 : ℝ) ^ (2 * m + 1) = -1 := by
      rw [pow_succ, pow_mul]
      norm_num
    rw [hodd]
    have hnonneg : (0 : ℝ) ≤ ((n.choose (2 * m + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith

private lemma exp_neg_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-(x + x ^ 2)) ≤ 1 - x := by
  have h1 : 1 + x + x ^ 2 / 2 ≤ Real.exp x := by
    have hsum := Real.sum_le_exp_of_nonneg hx0 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hsum
    linarith
  have h2 : 1 + x ^ 2 ≤ Real.exp (x ^ 2) := by
    linarith [Real.add_one_le_exp (x ^ 2)]
  have hprod : (1 + x + x ^ 2 / 2) * (1 + x ^ 2) ≤ Real.exp (x + x ^ 2) := by
    rw [Real.exp_add]
    exact mul_le_mul h1 h2 (by nlinarith) (Real.exp_pos _).le
  have hpoly : 1 ≤ (1 - x) * ((1 + x + x ^ 2 / 2) * (1 + x ^ 2)) := by
    have hdiff : (1 - x) * ((1 + x + x ^ 2 / 2) * (1 + x ^ 2)) - 1 =
        (x ^ 2 / 2) * (1 - x - x ^ 2 - x ^ 3) := by ring
    have hpos_fac : 0 ≤ 1 - x - x ^ 2 - x ^ 3 := by
      have hx2 : x ^ 2 ≤ 1 / 4 := by nlinarith
      have hx3 : x ^ 3 ≤ 1 / 8 := by nlinarith
      linarith
    have hnonneg : 0 ≤ (x ^ 2 / 2) * (1 - x - x ^ 2 - x ^ 3) :=
      mul_nonneg (by positivity) hpos_fac
    linarith
  have hmul : 1 ≤ (1 - x) * Real.exp (x + x ^ 2) :=
    hpoly.trans (mul_le_mul_of_nonneg_left hprod (by linarith))
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  linarith

private lemma sum_prod_powersetCard_le {ι : Type*} [DecidableEq ι] (P : Finset ι)
    (w : ι → ℝ) (hw : ∀ q ∈ P, 0 ≤ w q) (j : ℕ) :
    ∑ S ∈ P.powersetCard j, ∏ q ∈ S, w q ≤ (∑ q ∈ P, w q) ^ j / (j.factorial : ℝ) := by
  induction j with
  | zero =>
    simp
  | succ j ih =>
    have hW_nonneg : 0 ≤ ∑ q ∈ P, w q := sum_nonneg hw
    have hdouble :
        ((j + 1 : ℕ) : ℝ) * ∑ S ∈ P.powersetCard (j + 1), ∏ q ∈ S, w q =
          ∑ T ∈ P.powersetCard j, (∏ p ∈ T, w p) * ∑ q ∈ P \ T, w q := by
      rw [mul_sum]
      have hlhs : ∑ S ∈ P.powersetCard (j + 1), ((j + 1 : ℕ) : ℝ) * ∏ q ∈ S, w q =
          ∑ S ∈ P.powersetCard (j + 1), ∑ q ∈ S, w q * ∏ p ∈ S.erase q, w p := by
        refine sum_congr rfl fun S hS => ?_
        have hcard : S.card = j + 1 := (mem_powersetCard.mp hS).2
        have hterm : ∑ q ∈ S, w q * ∏ p ∈ S.erase q, w p = ∑ _q ∈ S, ∏ p ∈ S, w p :=
          sum_congr rfl fun q hq => Finset.mul_prod_erase S w hq
        rw [hterm, sum_const, nsmul_eq_mul, hcard]
      rw [hlhs]
      have hbi :
          ∑ S ∈ P.powersetCard (j + 1), ∑ q ∈ S, w q * ∏ p ∈ S.erase q, w p =
            ∑ x ∈ (P.powersetCard (j + 1)).sigma (fun S => S),
              w x.2 * ∏ p ∈ x.1.erase x.2, w p := by
        rw [Finset.sum_sigma']
      have hbi2 :
          ∑ T ∈ P.powersetCard j, (∏ p ∈ T, w p) * ∑ q ∈ P \ T, w q =
            ∑ y ∈ (P.powersetCard j).sigma (fun T => P \ T),
              w y.2 * ∏ p ∈ y.1, w p := by
        calc ∑ T ∈ P.powersetCard j, (∏ p ∈ T, w p) * ∑ q ∈ P \ T, w q
            = ∑ T ∈ P.powersetCard j, ∑ q ∈ P \ T, w q * ∏ p ∈ T, w p := by
              refine sum_congr rfl fun T _ => by
                rw [mul_sum]
                exact sum_congr rfl fun q _ => mul_comm _ _
          _ = ∑ y ∈ (P.powersetCard j).sigma (fun T => P \ T), w y.2 * ∏ p ∈ y.1, w p := by
              rw [Finset.sum_sigma']
      rw [hbi, hbi2]
      refine Finset.sum_bij (fun x _ => ⟨x.1.erase x.2, x.2⟩) ?_ ?_ ?_ ?_
      · intro x hx
        rcases Finset.mem_sigma.mp hx with ⟨hS, hqS⟩
        rcases mem_powersetCard.mp hS with ⟨hSP, hScard⟩
        rw [Finset.mem_sigma, mem_powersetCard, Finset.mem_sdiff]
        refine ⟨⟨(erase_subset x.2 x.1).trans hSP, ?_⟩, hSP hqS, notMem_erase x.2 x.1⟩
        rw [card_erase_of_mem hqS, hScard]; omega
      · intro x₁ hx₁ x₂ hx₂ heq
        rcases Finset.mem_sigma.mp hx₁ with ⟨_, hq1⟩
        rcases Finset.mem_sigma.mp hx₂ with ⟨_, hq2⟩
        have hfst : x₁.1.erase x₁.2 = x₂.1.erase x₂.2 := congrArg Sigma.fst heq
        have hsnd : x₁.2 = x₂.2 := congrArg Sigma.snd heq
        refine Sigma.ext ?_ (heq_of_eq hsnd)
        rw [← insert_erase hq1, ← insert_erase hq2, hfst, hsnd]
      · intro y hy
        rcases Finset.mem_sigma.mp hy with ⟨hT, hq⟩
        rcases mem_powersetCard.mp hT with ⟨hTP, hTcard⟩
        rcases Finset.mem_sdiff.mp hq with ⟨hqP, hqnotT⟩
        refine ⟨⟨insert y.2 y.1, y.2⟩, ?_, ?_⟩
        · rw [Finset.mem_sigma, mem_powersetCard]
          exact ⟨⟨insert_subset_iff.mpr ⟨hqP, hTP⟩,
            by rw [card_insert_of_notMem hqnotT, hTcard]⟩, mem_insert_self _ _⟩
        · exact Sigma.ext (erase_insert hqnotT) (heq_of_eq rfl)
      · intro _ _; rfl
    have hstep :
        ∑ T ∈ P.powersetCard j, (∏ p ∈ T, w p) * ∑ q ∈ P \ T, w q ≤
          (∑ T ∈ P.powersetCard j, ∏ p ∈ T, w p) * ∑ q ∈ P, w q := by
      rw [sum_mul]
      refine sum_le_sum fun T hT => ?_
      have hTP : T ⊆ P := (mem_powersetCard.mp hT).1
      refine mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun q hq _ => hw q hq))
        (prod_nonneg fun p hp => hw p (hTP hp))
    have hcomb :
        ((j + 1 : ℕ) : ℝ) * ∑ S ∈ P.powersetCard (j + 1), ∏ q ∈ S, w q ≤
          ((∑ q ∈ P, w q) ^ j / (j.factorial : ℝ)) * ∑ q ∈ P, w q := by
      calc _ = _ := hdouble
        _ ≤ _ := hstep
        _ ≤ _ := mul_le_mul_of_nonneg_right ih hW_nonneg
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < ((j + 1).factorial : ℝ))]
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
    have hfac_pos : (0 : ℝ) < (j.factorial : ℝ) := by positivity
    have hcomb' := mul_le_mul_of_nonneg_left hcomb hfac_pos.le
    have hcancel : (j.factorial : ℝ) * (((∑ q ∈ P, w q) ^ j / (j.factorial : ℝ)) *
        ∑ q ∈ P, w q) = (∑ q ∈ P, w q) ^ j * ∑ q ∈ P, w q := by
      field_simp [hfac_pos.ne']
    linarith

private lemma pow_le_two_mul_factorial (m : ℕ) :
    (m + 1) ^ (m + 1) ≤ (2 * m + 2).factorial := by
  have h1 : (m + 1) ^ (m + 1) = ∏ _i ∈ Finset.Icc (m + 2) (2 * m + 2), (m + 1) := by
    rw [prod_const, Nat.card_Icc]
    congr 1; omega
  have h2 : (∏ _i ∈ Finset.Icc (m + 2) (2 * m + 2), (m + 1)) ≤
      ∏ i ∈ Finset.Icc (m + 2) (2 * m + 2), i :=
    Finset.prod_le_prod' fun i hi => by rw [mem_Icc] at hi; omega
  have h3 : (∏ i ∈ Finset.Icc (m + 2) (2 * m + 2), i) ≤
      ∏ i ∈ Finset.Icc 1 (2 * m + 2), i :=
    Finset.prod_le_prod_of_subset_of_one_le'
      (fun i hi => by rw [mem_Icc] at hi ⊢; omega)
      (fun i hi _ => by rw [mem_Icc] at hi; omega)
  rw [prod_Icc_one_eq_factorial] at h3
  exact h1.le.trans (h2.trans h3)

private lemma sum_tail_powerset_le {ι : Type*} [DecidableEq ι] (P : Finset ι)
    (w : ι → ℝ) (hw : ∀ q ∈ P, 0 ≤ w q) (m : ℕ)
    (hW : 2 * (∑ q ∈ P, w q) ≤ (2 * m + 2 : ℝ))
    (hW2 : (∑ q ∈ P, w q) ^ 2 ≤ ((m + 1 : ℕ) : ℝ) / 2) :
    ∑ S ∈ P.powerset.filter (fun S => 2 * m + 2 ≤ S.card), ∏ q ∈ S, w q ≤
      (1 / 2 : ℝ) ^ m := by
  let W : ℝ := ∑ q ∈ P, w q
  let r : ℕ := 2 * m + 2
  have hW_nonneg : 0 ≤ W := sum_nonneg hw
  have hfiber :
      ∑ S ∈ P.powerset.filter (fun S => r ≤ S.card), ∏ q ∈ S, w q =
        ∑ j ∈ Finset.Icc r P.card, ∑ S ∈ P.powersetCard j, ∏ q ∈ S, w q := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.Icc r P.card)]
    · refine sum_congr rfl fun j hj => ?_
      rw [mem_Icc] at hj
      have hset : (P.powerset.filter (fun S => r ≤ S.card)).filter (fun S => S.card = j) =
          P.powersetCard j := by
        ext S; simp only [mem_filter, mem_powerset, mem_powersetCard]
        constructor
        · rintro ⟨⟨hsub, _⟩, rfl⟩; exact ⟨hsub, rfl⟩
        · rintro ⟨hsub, rfl⟩; exact ⟨⟨hsub, hj.1⟩, rfl⟩
      rw [hset]
    · intro S hS
      rw [mem_filter, mem_powerset] at hS
      rw [mem_Icc]
      exact ⟨hS.2, Finset.card_le_card hS.1⟩
  rw [hfiber]
  have h1 : ∑ j ∈ Finset.Icc r P.card, ∑ S ∈ P.powersetCard j, ∏ q ∈ S, w q ≤
      ∑ j ∈ Finset.Icc r P.card, W ^ j / (j.factorial : ℝ) :=
    sum_le_sum fun j _ => sum_prod_powersetCard_le P w hw j
  have hratio : ∀ d : ℕ, W ^ (r + d) / ((r + d).factorial : ℝ) ≤
      (W ^ r / (r.factorial : ℝ)) * (1 / 2 : ℝ) ^ d := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← add_assoc, pow_succ, pow_succ, Nat.factorial_succ, Nat.cast_mul]
      have hrd_pos : (0 : ℝ) < ((r + d + 1 : ℕ) : ℝ) := by positivity
      have hstep : W / ((r + d + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hrd_pos (by norm_num : (0 : ℝ) < 2)]
        have : (2 * m + 2 : ℝ) ≤ ((r + d + 1 : ℕ) : ℝ) := by
          dsimp only [r]; push_cast; linarith
        linarith
      calc W ^ (r + d) * W / (((r + d + 1 : ℕ) : ℝ) * ((r + d).factorial : ℝ))
          = (W ^ (r + d) / ((r + d).factorial : ℝ)) * (W / ((r + d + 1 : ℕ) : ℝ)) := by ring
        _ ≤ ((W ^ r / (r.factorial : ℝ)) * (1 / 2 : ℝ) ^ d) * (1 / 2) :=
          mul_le_mul ih hstep (div_nonneg hW_nonneg hrd_pos.le) (by positivity)
        _ = (W ^ r / (r.factorial : ℝ)) * ((1 / 2 : ℝ) ^ d * (1 / 2)) := by ring
  have h2 : ∑ j ∈ Finset.Icc r P.card, W ^ j / (j.factorial : ℝ) ≤
      2 * (W ^ r / (r.factorial : ℝ)) := by
    by_cases hlt : P.card < r
    · have hemp : Finset.Icc r P.card = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hemp, sum_empty]
      positivity
    · have hreindex : ∑ j ∈ Finset.Icc r P.card, W ^ j / (j.factorial : ℝ) =
          ∑ d ∈ Finset.range (P.card - r + 1), W ^ (r + d) / ((r + d).factorial : ℝ) := by
        refine sum_bij (fun j _ => j - r) ?_ ?_ ?_ ?_
        · intro j hj; rw [mem_Icc] at hj; rw [mem_range]; omega
        · intro j₁ hj₁ j₂ hj₂ heq; rw [mem_Icc] at hj₁ hj₂; omega
        · intro d hd; rw [mem_range] at hd
          exact ⟨r + d, by rw [mem_Icc]; omega, by omega⟩
        · intro j hj; rw [mem_Icc] at hj
          rw [Nat.add_sub_cancel' hj.1]
      rw [hreindex]
      calc ∑ d ∈ Finset.range (P.card - r + 1), W ^ (r + d) / ((r + d).factorial : ℝ)
          ≤ ∑ d ∈ Finset.range (P.card - r + 1), (W ^ r / (r.factorial : ℝ)) * (1 / 2 : ℝ) ^ d :=
            sum_le_sum fun d _ => hratio d
        _ = (W ^ r / (r.factorial : ℝ)) * ∑ d ∈ Finset.range (P.card - r + 1), (1 / 2 : ℝ) ^ d :=
            (mul_sum _ _ _).symm
        _ ≤ (W ^ r / (r.factorial : ℝ)) * 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
            have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (P.card - r + 1) := by positivity
            have hgeom : ((1 / 2 : ℝ) ^ (P.card - r + 1) - 1) / (1 / 2 - 1) =
                2 * (1 - (1 / 2 : ℝ) ^ (P.card - r + 1)) := by ring
            linarith
        _ = 2 * (W ^ r / (r.factorial : ℝ)) := by ring
  have h3 : 2 * (W ^ r / (r.factorial : ℝ)) ≤ (1 / 2 : ℝ) ^ m := by
    have hfac : (((m + 1 : ℕ) : ℝ) ^ (m + 1)) ≤ (r.factorial : ℝ) := by
      exact_mod_cast pow_le_two_mul_factorial m
    have hbase_le : W ^ r / (r.factorial : ℝ) ≤ (1 / 2 : ℝ) ^ (m + 1) := by
      calc W ^ r / (r.factorial : ℝ)
          ≤ W ^ (2 * (m + 1)) / (((m + 1 : ℕ) : ℝ) ^ (m + 1)) := by
            have hr_eq : r = 2 * (m + 1) := by dsimp only [r]; omega
            rw [hr_eq]
            exact div_le_div_of_nonneg_left (pow_nonneg hW_nonneg _) (by positivity) hfac
        _ = (W ^ 2 / ((m + 1 : ℕ) : ℝ)) ^ (m + 1) := by
            rw [pow_mul, div_pow]
        _ ≤ (1 / 2 : ℝ) ^ (m + 1) := by
            refine pow_le_pow_left₀ (by positivity) ?_ (m + 1)
            rw [div_le_iff₀ (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ))]
            linarith
    calc 2 * (W ^ r / (r.factorial : ℝ))
        ≤ 2 * (1 / 2 : ℝ) ^ (m + 1) := by linarith
      _ = (1 / 2 : ℝ) ^ m := by rw [pow_succ]; ring
  exact h1.trans (h2.trans h3)

/-! ### Section 3: CRT periodicity & local density ω(q) -/

section AffineSieve

variable {k : ℕ} (c m : Fin (k + 1) → ℕ)

private def Pval (z : ℕ × ℕ) : ℕ :=
  ∏ j : Fin (k + 1), (c j + m j * (z.1 + j.val * z.2))

private def D (S : Finset ℕ) : ℕ := ∏ q ∈ S, q

private def badSet (S : Finset ℕ) (N : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range N ×ˢ Finset.range N).filter (fun z => ∀ q ∈ S, q ∣ Pval c m z)

private def rho (S : Finset ℕ) : ℕ := (badSet c m S (D S)).card

private noncomputable def omega (q : ℕ) : ℝ := (rho c m {q} : ℝ) / ((q : ℝ) ^ 2)

private lemma D_pos {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) : 0 < D S :=
  Finset.prod_pos fun q hq => (hS q hq).pos

private lemma Pval_modEq {q u₁ u₂ v₁ v₂ : ℕ}
    (hu : u₁ ≡ u₂ [MOD q]) (hv : v₁ ≡ v₂ [MOD q]) :
    Pval c m (u₁, v₁) ≡ Pval c m (u₂, v₂) [MOD q] := by
  dsimp only [Pval]
  induction (Finset.univ : Finset (Fin (k + 1))) using Finset.induction_on with
  | empty => simp [Nat.ModEq.rfl]
  | @insert j s hj ih =>
    rw [prod_insert hj, prod_insert hj]
    refine Nat.ModEq.mul ?_ ih
    exact (Nat.ModEq.add_left (c j) (Nat.ModEq.mul_left (m j)
      (Nat.ModEq.add hu (Nat.ModEq.mul_left j.val hv))))

private lemma dvd_Pval_iff_of_modEq {q u₁ u₂ v₁ v₂ : ℕ}
    (hu : u₁ ≡ u₂ [MOD q]) (hv : v₁ ≡ v₂ [MOD q]) :
    q ∣ Pval c m (u₁, v₁) ↔ q ∣ Pval c m (u₂, v₂) :=
  (Pval_modEq c m hu hv).dvd_iff (dvd_refl q)

private lemma bad_iff_mod {S : Finset ℕ} {d : ℕ} (hd : ∀ q ∈ S, q ∣ d) (z : ℕ × ℕ) :
    (∀ q ∈ S, q ∣ Pval c m z) ↔ (∀ q ∈ S, q ∣ Pval c m (z.1 % d, z.2 % d)) := by
  refine forall₂_congr fun q hq => ?_
  have hu : z.1 ≡ z.1 % d [MOD q] := (Nat.mod_modEq z.1 d).symm.of_dvd (hd q hq)
  have hv : z.2 ≡ z.2 % d [MOD q] := (Nat.mod_modEq z.2 d).symm.of_dvd (hd q hq)
  exact dvd_Pval_iff_of_modEq c m hu hv

private lemma card_badSet_mul {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) (Q : ℕ) :
    (badSet c m S (Q * D S)).card = Q * Q * rho c m S := by
  let d := D S
  have hd_pos : 0 < d := D_pos hS
  have hd_dvd : ∀ q ∈ S, q ∣ d := fun q hq => Finset.dvd_prod_of_mem _ hq
  dsimp only [rho]
  have hcard :
      (badSet c m S (Q * d)).card =
        ((Finset.range Q ×ˢ Finset.range Q) ×ˢ badSet c m S d).card := by
    refine Finset.card_bij
      (fun z _ => ((z.1 / d, z.2 / d), (z.1 % d, z.2 % d))) ?_ ?_ ?_
    · intro z hz
      rw [badSet, mem_filter, mem_product, mem_range, mem_range] at hz
      rw [mem_product, mem_product, mem_range, mem_range, badSet, mem_filter,
        mem_product, mem_range, mem_range]
      refine ⟨⟨Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hz.1.1),
               Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hz.1.2)⟩,
              ⟨Nat.mod_lt _ hd_pos, Nat.mod_lt _ hd_pos⟩,
              (bad_iff_mod c m hd_dvd z).mp hz.2⟩
    · intro z₁ _ z₂ _ heq
      have h1 : z₁.1 / d = z₂.1 / d := congrArg (fun x => x.1.1) heq
      have h2 : z₁.2 / d = z₂.2 / d := congrArg (fun x => x.1.2) heq
      have h3 : z₁.1 % d = z₂.1 % d := congrArg (fun x => x.2.1) heq
      have h4 : z₁.2 % d = z₂.2 % d := congrArg (fun x => x.2.2) heq
      ext
      · rw [← Nat.div_add_mod z₁.1 d, ← Nat.div_add_mod z₂.1 d, h1, h3]
      · rw [← Nat.div_add_mod z₁.2 d, ← Nat.div_add_mod z₂.2 d, h2, h4]
    · intro w hw
      rw [mem_product, mem_product, mem_range, mem_range, badSet, mem_filter,
        mem_product, mem_range, mem_range] at hw
      refine ⟨(w.1.1 * d + w.2.1, w.1.2 * d + w.2.2), ?_, ?_⟩
      · rw [badSet, mem_filter, mem_product, mem_range, mem_range]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · calc w.1.1 * d + w.2.1 < w.1.1 * d + d := Nat.add_lt_add_left hw.2.1.1 _
            _ = (w.1.1 + 1) * d := by ring
            _ ≤ Q * d := Nat.mul_le_mul_right d hw.1.1
        · calc w.1.2 * d + w.2.2 < w.1.2 * d + d := Nat.add_lt_add_left hw.2.1.2 _
            _ = (w.1.2 + 1) * d := by ring
            _ ≤ Q * d := Nat.mul_le_mul_right d hw.1.2
        · rw [bad_iff_mod c m hd_dvd]
          have hm1 : (w.1.1 * d + w.2.1) % d = w.2.1 := by
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hw.2.1.1]
          have hm2 : (w.1.2 * d + w.2.2) % d = w.2.2 := by
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hw.2.1.2]
          simpa only [hm1, hm2] using hw.2.2
      · have hd1 : (w.1.1 * d + w.2.1) / d = w.1.1 := by
          rw [mul_comm, Nat.mul_add_div hd_pos, Nat.div_eq_of_lt hw.2.1.1, add_zero]
        have hd2 : (w.1.2 * d + w.2.2) / d = w.1.2 := by
          rw [mul_comm, Nat.mul_add_div hd_pos, Nat.div_eq_of_lt hw.2.1.2, add_zero]
        have hm1 : (w.1.1 * d + w.2.1) % d = w.2.1 := by
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hw.2.1.1]
        have hm2 : (w.1.2 * d + w.2.2) % d = w.2.2 := by
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hw.2.1.2]
        simp only [hd1, hd2, hm1, hm2]
  rw [hcard, Finset.card_product, Finset.card_product, Finset.card_range]

private lemma abs_card_badSet_sub_le {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) (N : ℕ) :
    |((badSet c m S N).card : ℝ) -
        (rho c m S : ℝ) / ((D S : ℝ) ^ 2) * (N : ℝ) ^ 2| ≤
      2 * (N : ℝ) * (D S : ℝ) := by
  let d := D S
  let Q := N / d
  let M := Q * d
  have hd_pos : 0 < d := D_pos hS
  have hd_pos_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hM_le : M ≤ N := Nat.div_mul_le_self N d
  have hsub_rect : Finset.range M ×ˢ Finset.range M ⊆ Finset.range N ×ˢ Finset.range N :=
    Finset.product_subset_product (Finset.range_mono hM_le) (Finset.range_mono hM_le)
  have hsub_bad : badSet c m S M ⊆ badSet c m S N :=
    Finset.filter_subset_filter _ hsub_rect
  have hcard_M : (badSet c m S M).card = Q * Q * rho c m S := card_badSet_mul c m hS Q
  have hlow_nat : Q * Q * rho c m S ≤ (badSet c m S N).card := by
    rw [← hcard_M]
    exact Finset.card_le_card hsub_bad
  have hhi_nat : (badSet c m S N).card ≤ Q * Q * rho c m S + (N * N - M * M) := by
    have hsplit : (badSet c m S N).card =
        (badSet c m S M).card + (badSet c m S N \ badSet c m S M).card := by
      rw [← Finset.card_union_of_disjoint disjoint_sdiff, Finset.union_sdiff_of_subset hsub_bad]
    have hdiff_sub : badSet c m S N \ badSet c m S M ⊆
        (Finset.range N ×ˢ Finset.range N) \ (Finset.range M ×ˢ Finset.range M) := by
      intro z hz
      rw [Finset.mem_sdiff, badSet, badSet, mem_filter, mem_filter] at hz
      rw [Finset.mem_sdiff]
      exact ⟨hz.1.1, fun h => hz.2 ⟨h, hz.1.2⟩⟩
    have hdiff_card : (badSet c m S N \ badSet c m S M).card ≤ N * N - M * M := by
      calc (badSet c m S N \ badSet c m S M).card
          ≤ ((Finset.range N ×ˢ Finset.range N) \ (Finset.range M ×ˢ Finset.range M)).card :=
            Finset.card_le_card hdiff_sub
        _ = (Finset.range N ×ˢ Finset.range N).card -
            (Finset.range M ×ˢ Finset.range M).card := Finset.card_sdiff_of_subset hsub_rect
        _ = N * N - M * M := by simp
    omega
  have hrho_le : (rho c m S : ℝ) ≤ (d : ℝ) ^ 2 := by
    have : rho c m S ≤ (Finset.range d ×ˢ Finset.range d).card := Finset.card_filter_le _ _
    simp only [Finset.card_product, Finset.card_range] at this
    have : (rho c m S : ℝ) ≤ (d : ℝ) * (d : ℝ) := by exact_mod_cast this
    linarith [sq (d : ℝ)]
  have hM2_le : (M : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by
    have : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast hM_le
    nlinarith
  have hgap_le : (N : ℝ) ^ 2 - (M : ℝ) ^ 2 ≤ 2 * (N : ℝ) * (d : ℝ) := by
    have hrem : N - M < d := by
      have h1 := Nat.div_add_mod N d
      have h2 := Nat.mod_lt N hd_pos
      have hM_eq : M = d * (N / d) := mul_comm _ _
      omega
    have hrem_r : (N : ℝ) - (M : ℝ) ≤ (d : ℝ) := by
      have : (N : ℝ) - (M : ℝ) = ((N - M : ℕ) : ℝ) := (Nat.cast_sub hM_le).symm
      rw [this]
      exact_mod_cast hrem.le
    have hsum_r : (N : ℝ) + (M : ℝ) ≤ 2 * (N : ℝ) := by
      have : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast hM_le
      linarith
    nlinarith [show (0 : ℝ) ≤ (N : ℝ) - (M : ℝ) by linarith]
  have hmain_eq : ((Q * Q * rho c m S : ℕ) : ℝ) =
      (rho c m S : ℝ) / ((d : ℝ) ^ 2) * (M : ℝ) ^ 2 := by
    have hMc : (M : ℝ) = (Q : ℝ) * (d : ℝ) := by exact_mod_cast rfl
    rw [hMc]
    push_cast
    field_simp [hd_pos_r.ne']
  have hratio_le : (rho c m S : ℝ) / ((d : ℝ) ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact hrho_le
  have hratio_nonneg : 0 ≤ (rho c m S : ℝ) / ((d : ℝ) ^ 2) := by positivity
  have hmain_low : ((Q * Q * rho c m S : ℕ) : ℝ) ≤
      (rho c m S : ℝ) / ((d : ℝ) ^ 2) * (N : ℝ) ^ 2 := by
    rw [hmain_eq]
    exact mul_le_mul_of_nonneg_left hM2_le hratio_nonneg
  have hmain_hi : (rho c m S : ℝ) / ((d : ℝ) ^ 2) * (N : ℝ) ^ 2 ≤
      ((Q * Q * rho c m S : ℕ) : ℝ) + ((N : ℝ) ^ 2 - (M : ℝ) ^ 2) := by
    rw [hmain_eq]
    nlinarith
  have hlow_r : ((Q * Q * rho c m S : ℕ) : ℝ) ≤ ((badSet c m S N).card : ℝ) := by
    exact_mod_cast hlow_nat
  have hhi_r : ((badSet c m S N).card : ℝ) ≤
      ((Q * Q * rho c m S : ℕ) : ℝ) + ((N : ℝ) ^ 2 - (M : ℝ) ^ 2) := by
    have hsub_cast : ((N * N - M * M : ℕ) : ℝ) = (N : ℝ) ^ 2 - (M : ℝ) ^ 2 := by
      rw [Nat.cast_sub (Nat.mul_le_mul hM_le hM_le)]
      push_cast; ring
    have h1 : ((badSet c m S N).card : ℝ) ≤
        ((Q * Q * rho c m S : ℕ) : ℝ) + ((N * N - M * M : ℕ) : ℝ) := by
      exact_mod_cast hhi_nat
    linarith
  rw [abs_le]
  constructor <;> linarith

private lemma rho_insert {q : ℕ} {S : Finset ℕ} (hq : q.Prime) (hS : ∀ p ∈ S, p.Prime)
    (hqS : q ∉ S) : rho c m (insert q S) = rho c m {q} * rho c m S := by
  let d := D S
  have hd_pos : 0 < d := D_pos hS
  have hq_pos : 0 < q := hq.pos
  have hcop : Nat.Coprime q d := by
    refine Nat.Coprime.prod_right fun p hp => ?_
    exact (Nat.coprime_primes hq (hS p hp)).mpr (fun heq => hqS (heq ▸ hp))
  have hD_ins : D (insert q S) = q * d := by
    dsimp only [D, d]; rw [Finset.prod_insert hqS]
  have hD_sing : D {q} = q := by dsimp only [D]; simp
  dsimp only [rho]
  rw [hD_ins, hD_sing, ← Finset.card_product]
  refine Finset.card_bij
    (fun z _ => ((z.1 % q, z.2 % q), (z.1 % d, z.2 % d))) ?_ ?_ ?_
  · intro z hz
    rw [badSet, mem_filter, mem_product, mem_range, mem_range] at hz
    rw [mem_product, badSet, badSet, mem_filter, mem_filter, mem_product, mem_product,
      mem_range, mem_range, mem_range, mem_range]
    refine ⟨⟨⟨Nat.mod_lt _ hq_pos, Nat.mod_lt _ hq_pos⟩, ?_⟩,
            ⟨⟨Nat.mod_lt _ hd_pos, Nat.mod_lt _ hd_pos⟩, ?_⟩⟩
    · intro p hp
      rcases mem_singleton.mp hp with rfl
      exact (dvd_Pval_iff_of_modEq c m (Nat.mod_modEq z.1 p).symm
        (Nat.mod_modEq z.2 p).symm).mp (hz.2 p (mem_insert_self p S))
    · intro p hp
      have hpd : p ∣ d := Finset.dvd_prod_of_mem _ hp
      exact (dvd_Pval_iff_of_modEq c m ((Nat.mod_modEq z.1 d).symm.of_dvd hpd)
        ((Nat.mod_modEq z.2 d).symm.of_dvd hpd)).mp (hz.2 p (mem_insert_of_mem hp))
  · intro z₁ hz₁ z₂ hz₂ heq
    rw [badSet, mem_filter, mem_product, mem_range, mem_range] at hz₁ hz₂
    have h1q : z₁.1 % q = z₂.1 % q := congrArg (fun x => x.1.1) heq
    have h1d : z₁.1 % d = z₂.1 % d := congrArg (fun x => x.2.1) heq
    have h2q : z₁.2 % q = z₂.2 % q := congrArg (fun x => x.1.2) heq
    have h2d : z₁.2 % d = z₂.2 % d := congrArg (fun x => x.2.2) heq
    have h1qd : z₁.1 ≡ z₂.1 [MOD q * d] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h1q, h1d⟩
    have h2qd : z₁.2 ≡ z₂.2 [MOD q * d] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h2q, h2d⟩
    ext
    · exact h1qd.eq_of_lt_of_lt hz₁.1.1 hz₂.1.1
    · exact h2qd.eq_of_lt_of_lt hz₁.1.2 hz₂.1.2
  · intro w hw
    rw [mem_product, badSet, badSet, mem_filter, mem_filter, mem_product, mem_product,
      mem_range, mem_range, mem_range, mem_range] at hw
    let cu := Nat.chineseRemainder hcop w.1.1 w.2.1
    let cv := Nat.chineseRemainder hcop w.1.2 w.2.2
    let u := cu.val % (q * d)
    let v := cv.val % (q * d)
    have huq : u ≡ w.1.1 [MOD q] :=
      ((Nat.mod_modEq cu.val (q * d)).of_dvd (dvd_mul_right q d)).trans cu.property.1
    have hud : u ≡ w.2.1 [MOD d] :=
      ((Nat.mod_modEq cu.val (q * d)).of_dvd (dvd_mul_left d q)).trans cu.property.2
    have hvq : v ≡ w.1.2 [MOD q] :=
      ((Nat.mod_modEq cv.val (q * d)).of_dvd (dvd_mul_right q d)).trans cv.property.1
    have hvd : v ≡ w.2.2 [MOD d] :=
      ((Nat.mod_modEq cv.val (q * d)).of_dvd (dvd_mul_left d q)).trans cv.property.2
    refine ⟨(u, v), ?_, ?_⟩
    · rw [badSet, mem_filter, mem_product, mem_range, mem_range]
      refine ⟨⟨Nat.mod_lt _ (Nat.mul_pos hq_pos hd_pos),
               Nat.mod_lt _ (Nat.mul_pos hq_pos hd_pos)⟩, ?_⟩
      intro p hp
      rcases mem_insert.mp hp with hpq | hpS
      · rw [hpq]
        exact (dvd_Pval_iff_of_modEq c m huq hvq).mpr (hw.1.2 q (mem_singleton_self q))
      · have hpd : p ∣ d := Finset.dvd_prod_of_mem _ hpS
        exact (dvd_Pval_iff_of_modEq c m (hud.of_dvd hpd) (hvd.of_dvd hpd)).mpr (hw.2.2 p hpS)
    · have hm1 : u % q = w.1.1 := by
        change u ≡ w.1.1 [MOD q] at huq
        rwa [Nat.ModEq, Nat.mod_eq_of_lt hw.1.1.1] at huq
      have hm2 : v % q = w.1.2 := by
        change v ≡ w.1.2 [MOD q] at hvq
        rwa [Nat.ModEq, Nat.mod_eq_of_lt hw.1.1.2] at hvq
      have hm3 : u % d = w.2.1 := by
        change u ≡ w.2.1 [MOD d] at hud
        rwa [Nat.ModEq, Nat.mod_eq_of_lt hw.2.1.1] at hud
      have hm4 : v % d = w.2.2 := by
        change v ≡ w.2.2 [MOD d] at hvd
        rwa [Nat.ModEq, Nat.mod_eq_of_lt hw.2.1.2] at hvd
      simp only [hm1, hm2, hm3, hm4]

private lemma rho_div_D_sq_eq_prod {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) :
    (rho c m S : ℝ) / ((D S : ℝ) ^ 2) = ∏ q ∈ S, omega c m q := by
  induction S using Finset.induction_on with
  | empty =>
    have hD : D ∅ = 1 := rfl
    have hrho : rho c m ∅ = 1 := by
      dsimp only [rho, badSet]
      rw [hD]
      have : ((Finset.range 1 ×ˢ Finset.range 1).filter
          (fun z => ∀ q ∈ (∅ : Finset ℕ), q ∣ Pval c m z)) = {(0, 0)} := by
        ext ⟨a, b⟩; simp only [mem_filter, mem_product, mem_range, notMem_empty,
          IsEmpty.forall_iff, implies_true, and_true, mem_singleton, Prod.mk.injEq]; omega
      rw [this, card_singleton]
    rw [hD, hrho]
    simp
  | @insert q S hqS ih =>
    have hq : q.Prime := hS q (mem_insert_self q S)
    have hS' : ∀ p ∈ S, p.Prime := fun p hp => hS p (mem_insert_of_mem hp)
    rw [rho_insert c m hq hS' hqS, Finset.prod_insert hqS, ← ih hS']
    have hD : D (insert q S) = q * D S := by dsimp only [D]; rw [Finset.prod_insert hqS]
    rw [hD]
    dsimp only [omega]
    push_cast
    ring

private lemma omega_nonneg (q : ℕ) : 0 ≤ omega c m q := by
  dsimp only [omega]; positivity

private lemma omega_le_one {q : ℕ} (hq : q.Prime) : omega c m q ≤ 1 := by
  dsimp only [omega, rho]
  have hD : D {q} = q := by dsimp only [D]; simp
  rw [hD]
  have hle : (badSet c m {q} q).card ≤ q * q := by
    calc (badSet c m {q} q).card ≤ (Finset.range q ×ˢ Finset.range q).card :=
          Finset.card_filter_le _ _
      _ = q * q := by simp
  have hle_r : ((badSet c m {q} q).card : ℝ) ≤ (q : ℝ) ^ 2 := by
    have : ((badSet c m {q} q).card : ℝ) ≤ (q : ℝ) * (q : ℝ) := by exact_mod_cast hle
    linarith [sq (q : ℝ)]
  rw [div_le_one (by exact_mod_cast pow_pos hq.pos 2)]
  exact hle_r

private lemma inv_sq_le_one_sub_omega {q : ℕ} (hq : q.Prime)
    (hadm : ∃ u v : ℕ, ∀ j : Fin (k + 1), ¬ q ∣ c j + m j * (u + j.val * v)) :
    1 / (q : ℝ) ^ 2 ≤ 1 - omega c m q := by
  rcases hadm with ⟨u, v, huv⟩
  let z0 : ℕ × ℕ := (u % q, v % q)
  have hz0_in : z0 ∈ Finset.range q ×ˢ Finset.range q := by
    rw [mem_product, mem_range, mem_range]
    exact ⟨Nat.mod_lt u hq.pos, Nat.mod_lt v hq.pos⟩
  have hz0_not : z0 ∉ badSet c m {q} q := by
    intro hmem
    rw [badSet, mem_filter] at hmem
    have hdvd_z0 : q ∣ Pval c m z0 := hmem.2 q (mem_singleton_self q)
    have hdvd_uv : q ∣ Pval c m (u, v) :=
      (dvd_Pval_iff_of_modEq c m (Nat.mod_modEq u q).symm (Nat.mod_modEq v q).symm).mpr hdvd_z0
    rw [Pval, hq.prime.dvd_finsetProd_iff] at hdvd_uv
    rcases hdvd_uv with ⟨j, _, hj⟩
    exact huv j hj
  have hsub : badSet c m {q} q ⊆ (Finset.range q ×ˢ Finset.range q).erase z0 := by
    intro z hz
    rw [mem_erase]
    exact ⟨fun heq => hz0_not (heq ▸ hz), (mem_filter.mp hz).1⟩
  have hcard_le : (badSet c m {q} q).card + 1 ≤ q * q := by
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hz0_in, Finset.card_product, Finset.card_range] at h1
    have hq2_pos : 1 ≤ q * q := Nat.mul_pos hq.pos hq.pos
    omega
  have hD : D {q} = q := by dsimp only [D]; simp
  dsimp only [omega, rho]
  rw [hD]
  have hq2_pos : (0 : ℝ) < (q : ℝ) ^ 2 := by exact_mod_cast pow_pos hq.pos 2
  have hcard_r : ((badSet c m {q} q).card : ℝ) + 1 ≤ (q : ℝ) ^ 2 := by
    have : ((badSet c m {q} q).card : ℝ) + 1 ≤ (q : ℝ) * (q : ℝ) := by exact_mod_cast hcard_le
    linarith [sq (q : ℝ)]
  rw [le_sub_iff_add_le, ← add_div, div_le_one hq2_pos]
  linarith

private lemma dvd_diff_mul_aux {q a b u₁ u₂ : ℕ} (hq : q.Prime) (hb : 0 < b) (hblt : b < q)
    (hu₁ : u₁ < q) (hu₂ : u₂ < q) (h1 : q ∣ a + b * u₁) (h2 : q ∣ a + b * u₂) :
    u₁ = u₂ := by
  have hnotdvd : ¬ q ∣ b := Nat.not_dvd_of_pos_of_lt hb hblt
  rcases le_total u₁ u₂ with hle | hle
  · have hsub_dvd : q ∣ b * (u₂ - u₁) := by
      have hdiff : (a + b * u₂) - (a + b * u₁) = b * (u₂ - u₁) := by
        rw [Nat.add_sub_add_left, ← Nat.mul_sub]
      rw [← hdiff]
      exact Nat.dvd_sub h2 h1
    have hdvd_diff : q ∣ u₂ - u₁ := (hq.dvd_mul.mp hsub_dvd).resolve_left hnotdvd
    have hzero : u₂ - u₁ = 0 := by
      by_contra hne
      exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd_diff).not_gt (by omega)
    omega
  · have hsub_dvd : q ∣ b * (u₁ - u₂) := by
      have hdiff : (a + b * u₁) - (a + b * u₂) = b * (u₁ - u₂) := by
        rw [Nat.add_sub_add_left, ← Nat.mul_sub]
      rw [← hdiff]
      exact Nat.dvd_sub h1 h2
    have hdvd_diff : q ∣ u₁ - u₂ := (hq.dvd_mul.mp hsub_dvd).resolve_left hnotdvd
    have hzero : u₁ - u₂ = 0 := by
      by_contra hne
      exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd_diff).not_gt (by omega)
    omega

private lemma omega_le_div {q : ℕ} (hq : q.Prime) (hm : ∀ j, 0 < m j)
    (hbig : ∀ j, m j < q) :
    omega c m q ≤ ((k + 1 : ℕ) : ℝ) / (q : ℝ) := by
  have hD : D {q} = q := by dsimp only [D]; simp
  dsimp only [omega, rho]
  rw [hD]
  let slice : Fin (k + 1) → Finset (ℕ × ℕ) := fun j =>
    (Finset.range q ×ˢ Finset.range q).filter (fun z => q ∣ c j + m j * (z.1 + j.val * z.2))
  have hsub : badSet c m {q} q ⊆ Finset.univ.biUnion slice := by
    intro z hz
    rw [badSet, mem_filter] at hz
    have hdvd : q ∣ Pval c m z := hz.2 q (mem_singleton_self q)
    rw [Pval, hq.prime.dvd_finsetProd_iff] at hdvd
    rcases hdvd with ⟨j, _, hj⟩
    rw [mem_biUnion]
    exact ⟨j, mem_univ j, by rw [mem_filter]; exact ⟨hz.1, hj⟩⟩
  have hslice_card : ∀ j : Fin (k + 1), (slice j).card ≤ q := by
    intro j
    have hinj : ∀ z₁ ∈ slice j, ∀ z₂ ∈ slice j, z₁.2 = z₂.2 → z₁ = z₂ := by
      intro z₁ hz₁ z₂ hz₂ hv
      rw [mem_filter, mem_product, mem_range, mem_range] at hz₁ hz₂
      have h1 : q ∣ (c j + m j * (j.val * z₂.2)) + m j * z₁.1 := by
        convert hz₁.2 using 1; rw [hv]; ring
      have h2 : q ∣ (c j + m j * (j.val * z₂.2)) + m j * z₂.1 := by
        convert hz₂.2 using 1; ring
      exact Prod.ext (dvd_diff_mul_aux hq (hm j) (hbig j) hz₁.1.1 hz₂.1.1 h1 h2) hv
    calc (slice j).card = ((slice j).image Prod.snd).card :=
          (Finset.card_image_of_injOn fun z₁ hz₁ z₂ hz₂ h => hinj z₁ hz₁ z₂ hz₂ h).symm
      _ ≤ (Finset.range q).card := Finset.card_le_card (by
          intro v hv
          rcases mem_image.mp hv with ⟨z, hz, rfl⟩
          exact (mem_product.mp (mem_filter.mp hz).1).2)
      _ = q := Finset.card_range q
  have hcard : (badSet c m {q} q).card ≤ (k + 1) * q := by
    calc (badSet c m {q} q).card
        ≤ (Finset.univ.biUnion slice).card := Finset.card_le_card hsub
      _ ≤ ∑ j : Fin (k + 1), (slice j).card := Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin (k + 1), q := sum_le_sum fun j _ => hslice_card j
      _ = (k + 1) * q := by simp
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq.pos
  have hcard_r : ((badSet c m {q} q).card : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * (q : ℝ) := by
    exact_mod_cast hcard
  rw [div_le_div_iff₀ (by positivity) hq_pos]
  nlinarith

/-! ### Section 4: Modular sieve bounds and asymptotic closure -/

private lemma coprime_factorial_iff_forall_primesLE (x y : ℕ) :
    Nat.Coprime x (Nat.factorial y) ↔ ∀ q ∈ Nat.primesLE y, ¬ q ∣ x := by
  constructor
  · intro hcop q hq hqx
    rw [Nat.mem_primesLE] at hq
    have hqfac : q ∣ y.factorial := hq.2.dvd_factorial.mpr hq.1
    exact hq.2.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hqx hqfac)
  · intro h
    by_contra hncop
    have hgt : 1 < Nat.gcd x y.factorial := by
      have hpos : 0 < Nat.gcd x y.factorial := Nat.gcd_pos_of_pos_right x (Nat.factorial_pos y)
      rw [Nat.Coprime] at hncop
      omega
    let q := (Nat.gcd x y.factorial).minFac
    have hq_prime : q.Prime := Nat.minFac_prime (by omega)
    have hq_dvd_gcd : q ∣ Nat.gcd x y.factorial := Nat.minFac_dvd _
    have hqx : q ∣ x := hq_dvd_gcd.trans (Nat.gcd_dvd_left _ _)
    have hqfac : q ∣ y.factorial := hq_dvd_gcd.trans (Nat.gcd_dvd_right _ _)
    have hqy : q ≤ y := hq_prime.dvd_factorial.mp hqfac
    exact h q (Nat.mem_primesLE.mpr ⟨hqy, hq_prime⟩) hqx

private lemma sum_inv_sq_le_one (M : ℕ) :
    ∑ n ∈ Finset.Icc 2 M, (1 : ℝ) / ((n : ℝ) ^ 2) ≤ 1 := by
  have h1 : ∑ n ∈ Finset.Icc 2 M, (1 : ℝ) / ((n : ℝ) ^ 2) ≤
      ∑ n ∈ Finset.Icc 2 M, (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) := by
    refine sum_le_sum fun n hn => ?_
    rw [mem_Icc] at hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hcast]
    have hn1_ne : (n : ℝ) - 1 ≠ 0 := by linarith
    have heq : 1 / ((n : ℝ) - 1) - 1 / (n : ℝ) = 1 / (((n : ℝ) - 1) * (n : ℝ)) := by
      field_simp [hn_pos.ne', hn1_ne]; ring
    rw [heq]
    refine one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
  have h2 : ∑ n ∈ Finset.Icc 2 M, (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) ≤ 1 := by
    by_cases hM : M < 2
    · have : Finset.Icc 2 M = ∅ := Finset.Icc_eq_empty (by omega)
      rw [this, sum_empty]; norm_num
    · have htele : ∀ r : ℕ, 1 ≤ r →
          ∑ n ∈ Finset.Icc 2 r, (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) = 1 - 1 / (r : ℝ) := by
        intro r hr
        induction r, hr using Nat.le_induction with
        | base => simp
        | succ r hr ihr =>
          have hI : Finset.Icc 2 (r + 1) = insert (r + 1) (Finset.Icc 2 r) := by
            ext x; simp only [mem_Icc, mem_insert]; omega
          rw [hI, sum_insert (by simp), ihr, Nat.add_sub_cancel]; ring
      rw [htele M (by omega)]
      have : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
      linarith
  exact h1.trans h2

private lemma sieve_W_upper (hm : ∀ j, 0 < m j) (Q0 : ℕ) (hQ0_ge : ∀ j, m j ≤ Q0)
    (t : ℕ) (ht2 : 2 ≤ t) :
    ∑ q ∈ Nat.primesLE (2 ^ t), omega c m q ≤
      ((Q0 : ℝ) + 8 * ((k + 1 : ℕ) : ℝ)) + ((k + 1 : ℕ) : ℝ) * Real.log (t : ℝ) := by
  let P := Nat.primesLE (2 ^ t)
  have hP_prime : ∀ q ∈ P, q.Prime := fun q hq => Nat.prime_of_mem_primesLE hq
  let P_lo := P.filter (fun q => q ≤ Q0)
  let P_hi := P.filter (fun q => Q0 < q)
  have hP_split : (∑ q ∈ P, omega c m q) =
      (∑ q ∈ P_lo, omega c m q) + ∑ q ∈ P_hi, omega c m q := by
    dsimp only [P_lo, P_hi]
    have h1 := Finset.sum_filter_add_sum_filter_not P (fun q => q ≤ Q0) (omega c m)
    have heq : P.filter (fun q => ¬ q ≤ Q0) = P.filter (fun q => Q0 < q) := by
      ext q; simp only [mem_filter, not_le]
    rw [heq] at h1
    exact h1.symm
  have hlo : ∑ q ∈ P_lo, omega c m q ≤ (Q0 : ℝ) := by
    calc ∑ q ∈ P_lo, omega c m q
        ≤ ∑ _q ∈ P_lo, (1 : ℝ) := sum_le_sum fun q hq =>
          omega_le_one c m (hP_prime q (mem_filter.mp hq).1)
      _ = (P_lo.card : ℝ) := by simp
      _ ≤ (Q0 : ℝ) := by
          have hsub : P_lo ⊆ Finset.Icc 1 Q0 := fun q hq => by
            rw [mem_filter] at hq
            exact mem_Icc.mpr ⟨(hP_prime q hq.1).one_le, hq.2⟩
          have hcard : P_lo.card ≤ Q0 :=
            (Finset.card_le_card hsub).trans (by simp)
          exact_mod_cast hcard
  have hhi : ∑ q ∈ P_hi, omega c m q ≤ ((k + 1 : ℕ) : ℝ) * (Real.log (t : ℝ) + 8) := by
    calc ∑ q ∈ P_hi, omega c m q
        ≤ ∑ q ∈ P_hi, ((k + 1 : ℕ) : ℝ) / (q : ℝ) := sum_le_sum fun q hq => by
          rw [mem_filter] at hq
          exact omega_le_div c m (hP_prime q hq.1) hm (fun j => lt_of_le_of_lt (hQ0_ge j) hq.2)
      _ = ((k + 1 : ℕ) : ℝ) * ∑ q ∈ P_hi, (1 : ℝ) / (q : ℝ) := by
          rw [mul_sum]; refine sum_congr rfl fun q _ => by ring
      _ ≤ ((k + 1 : ℕ) : ℝ) * ∑ q ∈ P, (1 : ℝ) / (q : ℝ) :=
          mul_le_mul_of_nonneg_left
            (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity)
            (by positivity)
      _ ≤ ((k + 1 : ℕ) : ℝ) * (Real.log (t : ℝ) + 8) :=
          mul_le_mul_of_nonneg_left (sum_inv_primes_pow_two_le t ht2) (by positivity)
  linarith

private lemma sieve_main_prod_lower (hm : ∀ j, 0 < m j)
    (hadm : ∀ q : ℕ, q.Prime → ∃ u v : ℕ, ∀ j, ¬ q ∣ c j + m j * (u + j.val * v))
    (Q0 : ℕ) (hQ0_ge : ∀ j, m j ≤ Q0) (hQ0_k : 2 * (k + 1) ≤ Q0)
    (t : ℕ) (ht2 : 2 ≤ t) :
    (∏ q ∈ Nat.primesLE Q0, (1 : ℝ) / ((q : ℝ) ^ 2)) *
        Real.exp (-(8 * ((k + 1 : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ) ^ 2)) / (t : ℝ) ^ (k + 1) ≤
      ∏ q ∈ Nat.primesLE (2 ^ t), (1 - omega c m q) := by
  let P := Nat.primesLE (2 ^ t)
  have hP_prime : ∀ q ∈ P, q.Prime := fun q hq => Nat.prime_of_mem_primesLE hq
  let P_lo := P.filter (fun q => q ≤ Q0)
  let P_hi := P.filter (fun q => Q0 < q)
  have hdisj : Disjoint P_lo P_hi := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    have := (mem_filter.mp h1).2
    have := (mem_filter.mp h2).2
    omega
  have hunion : P = P_lo ∪ P_hi := by
    ext q; simp only [P_lo, P_hi, mem_union, mem_filter]
    constructor
    · intro h; by_cases hle : q ≤ Q0
      · exact Or.inl ⟨h, hle⟩
      · exact Or.inr ⟨h, by omega⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  change _ ≤ ∏ q ∈ P, (1 - omega c m q)
  rw [hunion, Finset.prod_union hdisj]
  let C0 : ℝ := ∏ q ∈ Nat.primesLE Q0, (1 : ℝ) / ((q : ℝ) ^ 2)
  have hC0_pos : 0 < C0 := Finset.prod_pos fun q hq => by
    have : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesLE hq).pos
    positivity
  have hlo_ge : C0 ≤ ∏ q ∈ P_lo, (1 - omega c m q) := by
    have hsub : P_lo ⊆ Nat.primesLE Q0 := fun q hq => by
      rw [mem_filter] at hq
      exact Nat.mem_primesLE.mpr ⟨hq.2, hP_prime q hq.1⟩
    calc C0 = ∏ q ∈ Nat.primesLE Q0, (1 : ℝ) / ((q : ℝ) ^ 2) := rfl
      _ ≤ ∏ q ∈ P_lo, (1 : ℝ) / ((q : ℝ) ^ 2) := by
          have h1 : ∏ q ∈ Nat.primesLE Q0, (1 : ℝ) / ((q : ℝ) ^ 2) =
              (∏ q ∈ P_lo, (1 : ℝ) / ((q : ℝ) ^ 2)) *
                ∏ q ∈ Nat.primesLE Q0 \ P_lo, (1 : ℝ) / ((q : ℝ) ^ 2) := by
            rw [← Finset.prod_union disjoint_sdiff, Finset.union_sdiff_of_subset hsub]
          rw [h1]
          have hle1 : ∏ q ∈ Nat.primesLE Q0 \ P_lo, (1 : ℝ) / ((q : ℝ) ^ 2) ≤ 1 :=
            Finset.prod_le_one (fun _ _ => by positivity) fun q hq => by
              have hqp := Nat.prime_of_mem_primesLE (Finset.mem_sdiff.mp hq).1
              rw [div_le_one (by exact_mod_cast pow_pos hqp.pos 2)]
              have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqp.one_le
              nlinarith
          have hnn : 0 ≤ ∏ q ∈ P_lo, (1 : ℝ) / ((q : ℝ) ^ 2) :=
            prod_nonneg fun _ _ => by positivity
          nlinarith
      _ ≤ ∏ q ∈ P_lo, (1 - omega c m q) :=
          Finset.prod_le_prod (fun _ _ => by positivity) fun q hq => by
            have hqp := hP_prime q (mem_filter.mp hq).1
            exact inv_sq_le_one_sub_omega c m hqp (hadm q hqp)
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  have hhi_ge :
      Real.exp (-(8 * ((k + 1 : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ) ^ 2)) / (t : ℝ) ^ (k + 1) ≤
        ∏ q ∈ P_hi, (1 - omega c m q) := by
    have hterm : ∀ q ∈ P_hi,
        Real.exp (-(omega c m q + (omega c m q) ^ 2)) ≤ 1 - omega c m q := by
      intro q hq
      rw [mem_filter] at hq
      have hqp := hP_prime q hq.1
      have hle_div := omega_le_div c m hqp hm (fun j => lt_of_le_of_lt (hQ0_ge j) hq.2)
      have hle_half : omega c m q ≤ 1 / 2 := by
        have hq_ge : 2 * (k + 1) ≤ q := hQ0_k.trans hq.2.le
        have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqp.pos
        have hq_r : 2 * ((k + 1 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_ge
        calc omega c m q ≤ ((k + 1 : ℕ) : ℝ) / (q : ℝ) := hle_div
          _ ≤ 1 / 2 := by rw [div_le_div_iff₀ hq_pos (by norm_num)]; linarith
      exact exp_neg_le_one_sub (omega_nonneg c m q) hle_half
    have hsum1 : ∑ q ∈ P_hi, omega c m q ≤ ((k + 1 : ℕ) : ℝ) * (Real.log (t : ℝ) + 8) := by
      calc ∑ q ∈ P_hi, omega c m q
          ≤ ∑ q ∈ P_hi, ((k + 1 : ℕ) : ℝ) / (q : ℝ) := sum_le_sum fun q hq => by
            rw [mem_filter] at hq
            exact omega_le_div c m (hP_prime q hq.1) hm (fun j => lt_of_le_of_lt (hQ0_ge j) hq.2)
        _ = ((k + 1 : ℕ) : ℝ) * ∑ q ∈ P_hi, (1 : ℝ) / (q : ℝ) := by
            rw [mul_sum]; refine sum_congr rfl fun q _ => by ring
        _ ≤ ((k + 1 : ℕ) : ℝ) * ∑ q ∈ P, (1 : ℝ) / (q : ℝ) :=
            mul_le_mul_of_nonneg_left
              (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity)
              (by positivity)
        _ ≤ ((k + 1 : ℕ) : ℝ) * (Real.log (t : ℝ) + 8) :=
            mul_le_mul_of_nonneg_left (sum_inv_primes_pow_two_le t ht2) (by positivity)
    have hsum2 : ∑ q ∈ P_hi, (omega c m q) ^ 2 ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by
      calc ∑ q ∈ P_hi, (omega c m q) ^ 2
          ≤ ∑ q ∈ P_hi, (((k + 1 : ℕ) : ℝ) / (q : ℝ)) ^ 2 := sum_le_sum fun q hq => by
            rw [mem_filter] at hq
            exact pow_le_pow_left₀ (omega_nonneg c m q)
              (omega_le_div c m (hP_prime q hq.1) hm (fun j => lt_of_le_of_lt (hQ0_ge j) hq.2)) 2
        _ = ((k + 1 : ℕ) : ℝ) ^ 2 * ∑ q ∈ P_hi, (1 : ℝ) / ((q : ℝ) ^ 2) := by
            rw [mul_sum]; refine sum_congr rfl fun q _ => by ring
        _ ≤ ((k + 1 : ℕ) : ℝ) ^ 2 * ∑ n ∈ Finset.Icc (2 : ℕ) (2 ^ t), (1 : ℝ) / ((n : ℝ) ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
            intro q hq
            have hqP := (mem_filter.mp hq).1
            rw [Nat.mem_primesLE] at hqP
            exact mem_Icc.mpr ⟨hqP.2.two_le, hqP.1⟩
        _ ≤ ((k + 1 : ℕ) : ℝ) ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left (sum_inv_sq_le_one (2 ^ t)) (by positivity)
        _ = ((k + 1 : ℕ) : ℝ) ^ 2 := mul_one _
    have hexp_eq :
        Real.exp (-(8 * ((k + 1 : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ) ^ 2)) / (t : ℝ) ^ (k + 1) =
          Real.exp (-(((k + 1 : ℕ) : ℝ) * (Real.log (t : ℝ) + 8) + ((k + 1 : ℕ) : ℝ) ^ 2)) := by
      rw [div_eq_mul_inv]
      have hpow : ((t : ℝ) ^ (k + 1))⁻¹ = Real.exp (-(((k + 1 : ℕ) : ℝ) * Real.log (t : ℝ))) := by
        rw [Real.exp_neg, ← Real.log_pow, Real.exp_log (by positivity)]
      rw [hpow, ← Real.exp_add]
      congr 1; ring
    rw [hexp_eq]
    calc Real.exp (-(((k + 1 : ℕ) : ℝ) * (Real.log (t : ℝ) + 8) + ((k + 1 : ℕ) : ℝ) ^ 2))
        ≤ Real.exp (-(∑ q ∈ P_hi, (omega c m q + (omega c m q) ^ 2))) := by
          rw [Real.exp_le_exp, sum_add_distrib]
          linarith
      _ = ∏ q ∈ P_hi, Real.exp (-(omega c m q + (omega c m q) ^ 2)) := by
          rw [← Real.exp_sum, ← Finset.sum_neg_distrib]
      _ ≤ ∏ q ∈ P_hi, (1 - omega c m q) :=
          Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le) hterm
  calc C0 * Real.exp (-(8 * ((k + 1 : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ) ^ 2)) / (t : ℝ) ^ (k + 1)
      = C0 * (Real.exp (-(8 * ((k + 1 : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ) ^ 2)) / (t : ℝ) ^ (k + 1)) := by
        ring
    _ ≤ (∏ q ∈ P_lo, (1 - omega c m q)) * (∏ q ∈ P_hi, (1 - omega c m q)) :=
        mul_le_mul hlo_ge hhi_ge (by positivity) (hC0_pos.le.trans hlo_ge)

private lemma sieve_crt_err_upper (t : ℕ) (ht12 : 12 ≤ t) :
    let N : ℕ := 2 ^ (t ^ 10)
    let ms : ℕ := t ^ 2
    let F : Finset (Finset ℕ) := (Nat.primesLE (2 ^ t)).powerset.filter (fun S => S.card ≤ 2 * ms + 1)
    ∑ S ∈ F, 2 * (N : ℝ) * (D S : ℝ) ≤ (N : ℝ) ^ 2 * (1 / 2 : ℝ) ^ ms := by
  intro N ms F
  let P := Nat.primesLE (2 ^ t)
  have hD_le : ∀ S ∈ F, D S ≤ 2 ^ (t * (2 * ms + 1)) := by
    intro S hS
    have hsub := mem_powerset.mp (mem_filter.mp hS).1
    have hcard := (mem_filter.mp hS).2
    calc D S = ∏ q ∈ S, q := rfl
      _ ≤ ∏ _q ∈ S, (2 ^ t) := Finset.prod_le_prod' fun q hq =>
          (Nat.mem_primesLE.mp (hsub hq)).1
      _ = (2 ^ t) ^ S.card := prod_const _
      _ ≤ (2 ^ t) ^ (2 * ms + 1) := Nat.pow_le_pow_right (by positivity) hcard
      _ = 2 ^ (t * (2 * ms + 1)) := (pow_mul 2 t _).symm
  have hF_card : F.card ≤ (2 * ms + 2) * 2 ^ (t * (2 * ms + 1)) := by
    have hF_eq : F = (Finset.range (2 * ms + 2)).biUnion (fun j => P.powersetCard j) := by
      ext S
      simp only [F, P, mem_filter, mem_powerset, mem_biUnion, mem_range, mem_powersetCard]
      constructor
      · rintro ⟨hsub, hcard⟩; exact ⟨S.card, by omega, hsub, rfl⟩
      · rintro ⟨j, hj, hsub, rfl⟩; exact ⟨hsub, by omega⟩
    rw [hF_eq]
    have hP_card : P.card ≤ 2 ^ t := by
      have hsub : P ⊆ Finset.Icc 1 (2 ^ t) := fun q hq =>
        mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hq).one_le, (Nat.mem_primesLE.mp hq).1⟩
      exact (Finset.card_le_card hsub).trans (by simp)
    calc ((Finset.range (2 * ms + 2)).biUnion (fun j => P.powersetCard j)).card
        ≤ ∑ j ∈ Finset.range (2 * ms + 2), (P.powersetCard j).card := Finset.card_biUnion_le
      _ = ∑ j ∈ Finset.range (2 * ms + 2), P.card.choose j :=
          sum_congr rfl fun j _ => Finset.card_powersetCard j P
      _ ≤ ∑ j ∈ Finset.range (2 * ms + 2), (2 ^ t) ^ (2 * ms + 1) := sum_le_sum fun j hj => by
          rw [mem_range] at hj
          calc P.card.choose j
              ≤ P.card.descFactorial j := by
                rw [Nat.choose_eq_descFactorial_div_factorial]
                exact Nat.div_le_self _ _
            _ ≤ P.card ^ j := Nat.descFactorial_le_pow P.card j
            _ ≤ (2 ^ t) ^ j := Nat.pow_le_pow_left hP_card j
            _ ≤ (2 ^ t) ^ (2 * ms + 1) := Nat.pow_le_pow_right (by positivity) (by omega)
      _ = (2 * ms + 2) * (2 ^ t) ^ (2 * ms + 1) := by simp
      _ = (2 * ms + 2) * 2 ^ (t * (2 * ms + 1)) := by rw [← pow_mul]
  have hsum_nat :
      ∑ S ∈ F, 2 * (N : ℝ) * (D S : ℝ) ≤
        2 * (N : ℝ) * ((2 * ms + 2 : ℕ) : ℝ) * ((2 ^ (2 * (t * (2 * ms + 1))) : ℕ) : ℝ) := by
    calc ∑ S ∈ F, 2 * (N : ℝ) * (D S : ℝ)
        ≤ ∑ _S ∈ F, 2 * (N : ℝ) * ((2 ^ (t * (2 * ms + 1)) : ℕ) : ℝ) :=
          sum_le_sum fun S hS => mul_le_mul_of_nonneg_left (by exact_mod_cast hD_le S hS) (by positivity)
      _ = (F.card : ℝ) * (2 * (N : ℝ) * ((2 ^ (t * (2 * ms + 1)) : ℕ) : ℝ)) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (((2 * ms + 2) * 2 ^ (t * (2 * ms + 1)) : ℕ) : ℝ) *
            (2 * (N : ℝ) * ((2 ^ (t * (2 * ms + 1)) : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hF_card) (by positivity)
      _ = 2 * (N : ℝ) * ((2 * ms + 2 : ℕ) : ℝ) * ((2 ^ (2 * (t * (2 * ms + 1))) : ℕ) : ℝ) := by
          push_cast
          rw [show 2 * (t * (2 * ms + 1)) = t * (2 * ms + 1) + t * (2 * ms + 1) by ring, pow_add]
          ring
  have hexp_nat : 2 * (2 * ms + 2) * 2 ^ (2 * (t * (2 * ms + 1)) + ms) ≤ N := by
    have hfac : 2 * (2 * ms + 2) ≤ 2 ^ (2 * t + 3) := by
      have ht_pow : t ≤ 2 ^ t := Nat.lt_two_pow_self.le
      have ht2_le : t ^ 2 ≤ 2 ^ (2 * t) := by
        rw [two_mul, pow_add, sq]
        exact Nat.mul_le_mul ht_pow ht_pow
      calc 2 * (2 * ms + 2) = 4 * t ^ 2 + 4 := by dsimp only [ms]; ring
        _ ≤ 8 * t ^ 2 := by nlinarith
        _ ≤ 8 * 2 ^ (2 * t) := Nat.mul_le_mul_left 8 ht2_le
        _ = 2 ^ (2 * t + 3) := by rw [pow_add]; norm_num; ring
    have htot_exp : (2 * t + 3) + (2 * (t * (2 * ms + 1)) + ms) ≤ t ^ 10 := by
      dsimp only [ms]
      have h1 : (2 * t + 3) + (2 * (t * (2 * t ^ 2 + 1)) + t ^ 2) =
          4 * t ^ 3 + t ^ 2 + 4 * t + 3 := by ring
      rw [h1]
      have ht3 : 4 * t ^ 3 + t ^ 2 + 4 * t + 3 ≤ 12 * t ^ 3 := by nlinarith
      have ht4 : 12 * t ^ 3 ≤ t ^ 4 := by
        have : 12 * t ^ 3 ≤ t * t ^ 3 := Nat.mul_le_mul_right (t ^ 3) ht12
        linarith [show t * t ^ 3 = t ^ 4 by ring]
      have ht10 : t ^ 4 ≤ t ^ 10 := Nat.pow_le_pow_right (by omega) (by norm_num)
      exact ht3.trans (ht4.trans ht10)
    calc 2 * (2 * ms + 2) * 2 ^ (2 * (t * (2 * ms + 1)) + ms)
        ≤ 2 ^ (2 * t + 3) * 2 ^ (2 * (t * (2 * ms + 1)) + ms) :=
          Nat.mul_le_mul_right _ hfac
      _ = 2 ^ ((2 * t + 3) + (2 * (t * (2 * ms + 1)) + ms)) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ (t ^ 10) := Nat.pow_le_pow_right (by norm_num) htot_exp
  have hexp_real :
      2 * ((2 * ms + 2 : ℕ) : ℝ) * ((2 ^ (2 * (t * (2 * ms + 1))) : ℕ) : ℝ) ≤
        (N : ℝ) * (1 / 2 : ℝ) ^ ms := by
    have h1 : (2 : ℝ) * ((2 * ms + 2 : ℕ) : ℝ) *
        ((2 ^ (2 * (t * (2 * ms + 1))) : ℕ) : ℝ) * (2 : ℝ) ^ ms ≤ (N : ℝ) := by
      have h2 : ((2 * (2 * ms + 2) * 2 ^ (2 * (t * (2 * ms + 1)) + ms) : ℕ) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast hexp_nat
      push_cast [pow_add] at h2 ⊢
      linarith
    rw [one_div_pow, mul_one_div, le_div_iff₀ (by positivity)]
    linarith
  calc ∑ S ∈ F, 2 * (N : ℝ) * (D S : ℝ)
      ≤ 2 * (N : ℝ) * ((2 * ms + 2 : ℕ) : ℝ) * ((2 ^ (2 * (t * (2 * ms + 1))) : ℕ) : ℝ) :=
        hsum_nat
    _ = (N : ℝ) * (2 * ((2 * ms + 2 : ℕ) : ℝ) * ((2 ^ (2 * (t * (2 * ms + 1))) : ℕ) : ℝ)) := by
        ring
    _ ≤ (N : ℝ) * ((N : ℝ) * (1 / 2 : ℝ) ^ ms) :=
        mul_le_mul_of_nonneg_left hexp_real (Nat.cast_nonneg N)
    _ = (N : ℝ) ^ 2 * (1 / 2 : ℝ) ^ ms := by ring

private lemma sieve_bonf_crt_lower (N t : ℕ) :
    let P := Nat.primesLE (2 ^ t)
    let ms := t ^ 2
    let F := P.powerset.filter (fun S => S.card ≤ 2 * ms + 1)
    let surv := (Finset.range N ×ˢ Finset.range N).filter (fun z => ∀ q ∈ P, ¬ q ∣ Pval c m z)
    (N : ℝ) ^ 2 * ((∏ q ∈ P, (1 - omega c m q)) -
        ∑ S ∈ P.powerset.filter (fun S => 2 * ms + 2 ≤ S.card), ∏ q ∈ S, omega c m q) -
      ∑ S ∈ F, 2 * (N : ℝ) * (D S : ℝ) ≤ (surv.card : ℝ) := by
  intro P ms F surv
  have hP_prime : ∀ q ∈ P, q.Prime := fun q hq => Nat.prime_of_mem_primesLE hq
  have hbonf :
      (∑ S ∈ F, (-1 : ℝ) ^ S.card * ((badSet c m S N).card : ℝ)) ≤ (surv.card : ℝ) := by
    have hpoint : ∀ z ∈ Finset.range N ×ˢ Finset.range N,
        ∑ S ∈ F.filter (fun S => ∀ q ∈ S, q ∣ Pval c m z), (-1 : ℝ) ^ S.card ≤
          if ∀ q ∈ P, ¬ q ∣ Pval c m z then (1 : ℝ) else 0 := by
      intro z _
      let Bz : Finset ℕ := P.filter (fun q => q ∣ Pval c m z)
      have hset : F.filter (fun S => ∀ q ∈ S, q ∣ Pval c m z) =
          Bz.powerset.filter (fun S => S.card ≤ 2 * ms + 1) := by
        ext S
        simp only [F, Bz, mem_filter, mem_powerset]
        constructor
        · rintro ⟨⟨hSP, hcard⟩, hdvd⟩
          exact ⟨fun q hq => mem_filter.mpr ⟨hSP hq, hdvd q hq⟩, hcard⟩
        · rintro ⟨hSB, hcard⟩
          exact ⟨⟨fun q hq => (mem_filter.mp (hSB hq)).1, hcard⟩,
            fun q hq => (mem_filter.mp (hSB hq)).2⟩
      have hiff : (∀ q ∈ P, ¬ q ∣ Pval c m z) ↔ Bz = ∅ := by
        simp only [Bz, Finset.eq_empty_iff_forall_notMem, mem_filter, not_and]
      rw [hset]
      have h1 := bonferroni_lower Bz ms
      by_cases h : Bz = ∅
      · rw [if_pos h] at h1; rw [if_pos (hiff.mpr h)]; exact h1
      · rw [if_neg h] at h1; rw [if_neg (mt hiff.mp h)]; exact h1
    have hsum_point := sum_le_sum hpoint
    have hrhs_card : (∑ z ∈ Finset.range N ×ˢ Finset.range N,
        if ∀ q ∈ P, ¬ q ∣ Pval c m z then (1 : ℝ) else 0) = (surv.card : ℝ) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hrhs_card] at hsum_point
    have hswap :
        (∑ z ∈ Finset.range N ×ˢ Finset.range N,
          ∑ S ∈ F.filter (fun S => ∀ q ∈ S, q ∣ Pval c m z), (-1 : ℝ) ^ S.card) =
        ∑ S ∈ F, (-1 : ℝ) ^ S.card * ((badSet c m S N).card : ℝ) := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun S _ => ?_
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
      rfl
    linarith
  have hcrt_split :
      (N : ℝ) ^ 2 * (∑ S ∈ F, (-1 : ℝ) ^ S.card * ∏ q ∈ S, omega c m q) -
        ∑ S ∈ F, 2 * (N : ℝ) * (D S : ℝ) ≤
      ∑ S ∈ F, (-1 : ℝ) ^ S.card * ((badSet c m S N).card : ℝ) := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun S hS => ?_
    have hS_sub : S ⊆ P := mem_powerset.mp (mem_filter.mp hS).1
    have hS_prime : ∀ q ∈ S, q.Prime := fun q hq => hP_prime q (hS_sub hq)
    have habs := abs_card_badSet_sub_le c m hS_prime N
    rw [rho_div_D_sq_eq_prod c m hS_prime] at habs
    have hsign : |(-1 : ℝ) ^ S.card| = 1 := by
      rw [abs_pow, abs_neg, abs_one, one_pow]
    have hdiff : |(-1 : ℝ) ^ S.card * ((badSet c m S N).card : ℝ) -
        (-1 : ℝ) ^ S.card * ((∏ q ∈ S, omega c m q) * (N : ℝ) ^ 2)| ≤
        2 * (N : ℝ) * (D S : ℝ) := by
      rw [← mul_sub, abs_mul, hsign, one_mul]
      exact habs
    rw [abs_le] at hdiff
    linarith
  have hprod_expand :
      ∏ q ∈ P, (1 - omega c m q) =
        ∑ S ∈ P.powerset, (-1 : ℝ) ^ S.card * ∏ q ∈ S, omega c m q := by
    have h1 : ∏ q ∈ P, (1 - omega c m q) = ∏ q ∈ P, ((-omega c m q) + 1) :=
      prod_congr rfl fun _ _ => by ring
    rw [h1, Finset.prod_add_one]
    refine sum_congr rfl fun S _ => ?_
    rw [Finset.prod_neg]
  have hmain_tail :
      (∏ q ∈ P, (1 - omega c m q)) -
        (∑ S ∈ P.powerset.filter (fun S => 2 * ms + 2 ≤ S.card), ∏ q ∈ S, omega c m q) ≤
      ∑ S ∈ F, (-1 : ℝ) ^ S.card * ∏ q ∈ S, omega c m q := by
    let Tset := P.powerset.filter (fun S => 2 * ms + 2 ≤ S.card)
    have hpart : P.powerset = F ∪ Tset := by
      ext S
      simp only [F, Tset, mem_union, mem_filter, mem_powerset]
      constructor
      · intro h; by_cases hc : S.card ≤ 2 * ms + 1
        · exact Or.inl ⟨h, hc⟩
        · exact Or.inr ⟨h, by omega⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hdisj : Disjoint F Tset := by
      rw [Finset.disjoint_left]
      intro S h1 h2
      have := (mem_filter.mp h1).2
      have := (mem_filter.mp h2).2
      omega
    have hsum_split :
        ∏ q ∈ P, (1 - omega c m q) =
          (∑ S ∈ F, (-1 : ℝ) ^ S.card * ∏ q ∈ S, omega c m q) +
            ∑ S ∈ Tset, (-1 : ℝ) ^ S.card * ∏ q ∈ S, omega c m q := by
      rw [hprod_expand, hpart, Finset.sum_union hdisj]
    have htail_le :
        (∑ S ∈ Tset, (-1 : ℝ) ^ S.card * ∏ q ∈ S, omega c m q) ≤
          ∑ S ∈ Tset, ∏ q ∈ S, omega c m q := by
      refine sum_le_sum fun S _ => ?_
      have hprod_nn : 0 ≤ ∏ q ∈ S, omega c m q :=
        prod_nonneg fun q _ => omega_nonneg c m q
      have hle1 : (-1 : ℝ) ^ S.card ≤ 1 := by
        rcases Nat.even_or_odd S.card with ⟨r, hr⟩ | ⟨r, hr⟩
        · rw [hr, ← two_mul, pow_mul]; norm_num
        · rw [hr, pow_succ, pow_mul]; norm_num
      nlinarith
    change ∏ q ∈ P, (1 - omega c m q) - ∑ S ∈ Tset, ∏ q ∈ S, omega c m q ≤ _
    linarith
  have hN2_nn : (0 : ℝ) ≤ (N : ℝ) ^ 2 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hmain_tail hN2_nn
  linarith

private lemma tail_conditions_of_large {A B W : ℝ} {t : ℕ}
    (ht12 : 12 ≤ t) (hA : 0 ≤ A) (hB : 0 ≤ B) (hW_nn : 0 ≤ W)
    (hW_le : W ≤ A + B * Real.log (t : ℝ))
    (ht_big : 4 * A ^ 2 + 16 * B ^ 2 + 4 * A + 8 * B + 4 < (t : ℝ)) :
    2 * W ≤ (2 * (t ^ 2) + 2 : ℝ) ∧ W ^ 2 ≤ (((t ^ 2) + 1 : ℕ) : ℝ) / 2 := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  have ht_r : (12 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht12
  have hlog_le_t : Real.log (t : ℝ) ≤ (t : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos ht_pos]
  have hlog_sq : (Real.log (t : ℝ)) ^ 2 ≤ 4 * (t : ℝ) := by
    have hsqrt_pos : 0 < Real.sqrt (t : ℝ) := Real.sqrt_pos.mpr ht_pos
    have h1 : Real.log (t : ℝ) = 2 * Real.log (Real.sqrt (t : ℝ)) := by
      conv_lhs => rw [← Real.sq_sqrt ht_pos.le, Real.log_pow]
      norm_num
    have h2 : Real.log (Real.sqrt (t : ℝ)) ≤ Real.sqrt (t : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos hsqrt_pos]
    have hlog_nn : 0 ≤ Real.log (t : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ t by omega))
    have h3 : Real.log (t : ℝ) ≤ 2 * Real.sqrt (t : ℝ) := by linarith
    calc (Real.log (t : ℝ)) ^ 2 ≤ (2 * Real.sqrt (t : ℝ)) ^ 2 := by nlinarith
      _ = 4 * (Real.sqrt (t : ℝ)) ^ 2 := by ring
      _ = 4 * (t : ℝ) := by rw [Real.sq_sqrt ht_pos.le]
  constructor
  · have hBt : B * Real.log (t : ℝ) ≤ B * (t : ℝ) := mul_le_mul_of_nonneg_left hlog_le_t hB
    have hB_le : 8 * B ≤ (t : ℝ) := by nlinarith [sq_nonneg A, sq_nonneg B]
    have hA_le : 4 * A ≤ (t : ℝ) := by nlinarith [sq_nonneg A, sq_nonneg B]
    nlinarith
  · have hsq_le : (A + B * Real.log (t : ℝ)) ^ 2 ≤
        2 * A ^ 2 + 2 * B ^ 2 * (Real.log (t : ℝ)) ^ 2 := by
      nlinarith [sq_nonneg (A - B * Real.log (t : ℝ))]
    have hWsq : W ^ 2 ≤ 2 * A ^ 2 + 8 * B ^ 2 * (t : ℝ) := by
      have h1 : W ^ 2 ≤ (A + B * Real.log (t : ℝ)) ^ 2 := by nlinarith
      have h2 : 2 * B ^ 2 * (Real.log (t : ℝ)) ^ 2 ≤ 8 * B ^ 2 * (t : ℝ) := by
        nlinarith [sq_nonneg B]
      linarith
    have hA2_le : 4 * A ^ 2 ≤ (t : ℝ) := by nlinarith [sq_nonneg B]
    have hB2_le : 16 * B ^ 2 ≤ (t : ℝ) := by nlinarith [sq_nonneg A]
    have hcast : (((t ^ 2) + 1 : ℕ) : ℝ) = (t : ℝ) ^ 2 + 1 := by push_cast; ring
    rw [hcast]
    nlinarith

end AffineSieve

end OMA.P_mo_314392_R2_H1

open OMA.P_mo_314392_R2_H1 in
theorem OMA.solution : OMA.R_mo_314392_R2.H1 := by
  intro k c m hm hadm
  let Mmax : ℕ := Finset.univ.sup m
  let Q0 : ℕ := max (2 * (k + 1)) Mmax
  have hQ0_ge : ∀ j, m j ≤ Q0 := fun j => (Finset.le_sup (mem_univ j)).trans (le_max_right _ _)
  have hQ0_k : 2 * (k + 1) ≤ Q0 := le_max_left _ _
  let C0 : ℝ := ∏ q ∈ Nat.primesLE Q0, (1 : ℝ) / ((q : ℝ) ^ 2)
  have hC0_pos : 0 < C0 := Finset.prod_pos fun q hq => by
    have : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesLE hq).pos
    positivity
  let C1 : ℝ := C0 * Real.exp (-(8 * ((k + 1 : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ) ^ 2))
  have hC1_pos : 0 < C1 := mul_pos hC0_pos (Real.exp_pos _)
  let A_const : ℝ := (Q0 : ℝ) + 8 * ((k + 1 : ℕ) : ℝ)
  let B_const : ℝ := ((k + 1 : ℕ) : ℝ)
  obtain ⟨K1, hK1⟩ := exists_nat_gt (4 / C1)
  obtain ⟨T_W, hT_W⟩ := exists_nat_gt (4 * A_const ^ 2 + 16 * B_const ^ 2 + 4 * A_const + 8 * B_const + 4)
  obtain ⟨T_fin, hT_fin⟩ := exists_nat_gt (2 * ((k + 1 : ℕ) : ℝ) / C1)
  let T0 : ℕ := max (max 12 (k + 2 + K1)) (max T_W T_fin)
  rw [Filter.eventually_atTop]
  refine ⟨T0, fun t ht => ?_⟩
  have ht12 : 12 ≤ t := ((le_max_left _ _).trans (le_max_left _ _)).trans ht
  have htK : k + 2 + K1 ≤ t := ((le_max_right _ _).trans (le_max_left _ _)).trans ht
  have htW : T_W ≤ t := ((le_max_left _ _).trans (le_max_right _ _)).trans ht
  have htFin : T_fin ≤ t := ((le_max_right _ _).trans (le_max_right _ _)).trans ht
  have ht2 : 2 ≤ t := by omega
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  set N : ℕ := 2 ^ (t ^ 10)
  set P : Finset ℕ := Nat.primesLE (2 ^ t)
  set surv : Finset (ℕ × ℕ) :=
    (Finset.range N ×ˢ Finset.range N).filter (fun z => ∀ q ∈ P, ¬ q ∣ Pval c m z)
  have hP_prime : ∀ q ∈ P, q.Prime := fun q hq => Nat.prime_of_mem_primesLE hq
  change ((k + 1 : ℕ) : ℝ) * ((N : ℝ) ^ 2 / (t : ℝ) ^ (12 * (k + 1))) <
    ∑ z ∈ Finset.range N ×ˢ Finset.range N, ∏ j : Fin (k + 1),
      if Nat.Coprime (c j + m j * (z.1 + j.val * z.2)) (Nat.factorial (2 ^ t))
      then (1 : ℝ) / (t : ℝ) ^ 10 else 0
  have hrhs_eq :
      (∑ z ∈ Finset.range N ×ˢ Finset.range N, ∏ j : Fin (k + 1),
        if Nat.Coprime (c j + m j * (z.1 + j.val * z.2)) (Nat.factorial (2 ^ t))
        then (1 : ℝ) / (t : ℝ) ^ 10 else 0) =
      (surv.card : ℝ) / (t : ℝ) ^ (10 * (k + 1)) := by
    have hterm : ∀ z ∈ Finset.range N ×ˢ Finset.range N,
        (∏ j : Fin (k + 1),
          if Nat.Coprime (c j + m j * (z.1 + j.val * z.2)) (Nat.factorial (2 ^ t))
          then (1 : ℝ) / (t : ℝ) ^ 10 else 0) =
        if ∀ q ∈ P, ¬ q ∣ Pval c m z then (1 : ℝ) / (t : ℝ) ^ (10 * (k + 1)) else 0 := by
      intro z _
      by_cases hall : ∀ j : Fin (k + 1),
          Nat.Coprime (c j + m j * (z.1 + j.val * z.2)) (Nat.factorial (2 ^ t))
      · have hP_ok : ∀ q ∈ P, ¬ q ∣ Pval c m z := by
          intro q hq hdvd
          rw [Pval, (hP_prime q hq).prime.dvd_finsetProd_iff] at hdvd
          rcases hdvd with ⟨j, _, hj⟩
          exact (coprime_factorial_iff_forall_primesLE _ _).mp (hall j) q hq hj
        rw [if_pos hP_ok]
        have hprod : (∏ j : Fin (k + 1),
            if Nat.Coprime (c j + m j * (z.1 + j.val * z.2)) (Nat.factorial (2 ^ t))
            then (1 : ℝ) / (t : ℝ) ^ 10 else 0) =
            ∏ _j : Fin (k + 1), (1 : ℝ) / (t : ℝ) ^ 10 :=
          prod_congr rfl fun j _ => if_pos (hall j)
        rw [hprod, prod_const, card_univ, Fintype.card_fin, div_pow, one_pow, ← pow_mul]
      · push Not at hall
        rcases hall with ⟨j0, hj0⟩
        have hnot : ¬ ∀ q ∈ P, ¬ q ∣ Pval c m z := by
          intro hok
          apply hj0
          change Nat.Coprime (c j0 + m j0 * (z.1 + j0.val * z.2)) (Nat.factorial (2 ^ t))
          rw [coprime_factorial_iff_forall_primesLE]
          intro q hq hdvd
          exact hok q hq (hdvd.trans (Finset.dvd_prod_of_mem _ (mem_univ j0)))
        rw [if_neg hnot]
        exact Finset.prod_eq_zero (mem_univ j0) (if_neg hj0)
    rw [sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hrhs_eq]
  suffices hgoal : ((k + 1 : ℕ) : ℝ) * (N : ℝ) ^ 2 / (t : ℝ) ^ (2 * (k + 1)) < (surv.card : ℝ) by
    have hpow_pos : (0 : ℝ) < (t : ℝ) ^ (10 * (k + 1)) := by positivity
    rw [lt_div_iff₀ hpow_pos]
    calc ((k + 1 : ℕ) : ℝ) * ((N : ℝ) ^ 2 / (t : ℝ) ^ (12 * (k + 1))) *
          (t : ℝ) ^ (10 * (k + 1))
        = ((k + 1 : ℕ) : ℝ) * (N : ℝ) ^ 2 / (t : ℝ) ^ (2 * (k + 1)) := by
          rw [show 12 * (k + 1) = 2 * (k + 1) + 10 * (k + 1) by ring, pow_add]
          field_simp [ht_pos.ne']
      _ < (surv.card : ℝ) := hgoal
  have hprod_lower : C1 / (t : ℝ) ^ (k + 1) ≤ ∏ q ∈ P, (1 - omega c m q) :=
    sieve_main_prod_lower c m hm hadm Q0 hQ0_ge hQ0_k t ht2
  have hW_le : ∑ q ∈ P, omega c m q ≤ A_const + B_const * Real.log (t : ℝ) :=
    sieve_W_upper c m hm Q0 hQ0_ge t ht2
  have hcond := tail_conditions_of_large ht12 (by dsimp only [A_const]; positivity)
    (by dsimp only [B_const]; positivity) (sum_nonneg fun q _ => omega_nonneg c m q)
    hW_le (hT_W.trans_le (by exact_mod_cast htW))
  have htail_bound :
      ∑ S ∈ P.powerset.filter (fun S => 2 * (t ^ 2) + 2 ≤ S.card), ∏ q ∈ S, omega c m q ≤
        (1 / 2 : ℝ) ^ (t ^ 2) :=
    sum_tail_powerset_le P (omega c m) (fun q _ => omega_nonneg c m q) (t ^ 2)
      (by simpa using hcond.1) hcond.2
  have hhalf_small : (1 / 2 : ℝ) ^ (t ^ 2) ≤ C1 / (4 * (t : ℝ) ^ (k + 1)) := by
    have hnat_pow : K1 * t ^ (k + 1) ≤ 2 ^ (t ^ 2) := by
      have hK_le : K1 ≤ 2 ^ t := (show K1 ≤ t by omega).trans Nat.lt_two_pow_self.le
      have ht_pow : t ^ (k + 1) ≤ 2 ^ (t * (k + 1)) := by
        rw [pow_mul]
        exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le (k + 1)
      calc K1 * t ^ (k + 1) ≤ 2 ^ t * 2 ^ (t * (k + 1)) := Nat.mul_le_mul hK_le ht_pow
        _ = 2 ^ (t + t * (k + 1)) := (pow_add 2 _ _).symm
        _ ≤ 2 ^ (t * t) := Nat.pow_le_pow_right (by norm_num) (by
            have : 1 + (k + 1) ≤ t := by omega
            nlinarith)
        _ = 2 ^ (t ^ 2) := by rw [sq]
    have hreal_pow : (K1 : ℝ) * (t : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ (t ^ 2) := by exact_mod_cast hnat_pow
    have h4_le : 4 * (t : ℝ) ^ (k + 1) ≤ C1 * (2 : ℝ) ^ (t ^ 2) := by
      have h4_C1 : 4 < C1 * (K1 : ℝ) := by
        rw [mul_comm]
        exact (div_lt_iff₀ hC1_pos).mp hK1
      calc 4 * (t : ℝ) ^ (k + 1)
          ≤ (C1 * (K1 : ℝ)) * (t : ℝ) ^ (k + 1) :=
            mul_le_mul_of_nonneg_right h4_C1.le (by positivity)
        _ = C1 * ((K1 : ℝ) * (t : ℝ) ^ (k + 1)) := by ring
        _ ≤ C1 * (2 : ℝ) ^ (t ^ 2) := mul_le_mul_of_nonneg_left hreal_pow hC1_pos.le
    rw [one_div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hcrt_err := sieve_crt_err_upper t ht12
  have hbonf_crt := sieve_bonf_crt_lower c m N t
  have hN_pos : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
  have hmain_comb : (N : ℝ) ^ 2 * (C1 / (2 * (t : ℝ) ^ (k + 1))) ≤ (surv.card : ℝ) := by
    have hdiff_ge : C1 / (2 * (t : ℝ) ^ (k + 1)) ≤
        (∏ q ∈ P, (1 - omega c m q)) -
          (∑ S ∈ P.powerset.filter (fun S => 2 * (t ^ 2) + 2 ≤ S.card), ∏ q ∈ S, omega c m q) -
          (1 / 2 : ℝ) ^ (t ^ 2) := by
      have hC1_eq : C1 / (t : ℝ) ^ (k + 1) - C1 / (4 * (t : ℝ) ^ (k + 1)) -
          C1 / (4 * (t : ℝ) ^ (k + 1)) = C1 / (2 * (t : ℝ) ^ (k + 1)) := by ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left hdiff_ge hN_pos.le
    have hring : (N : ℝ) ^ 2 * ((∏ q ∈ P, (1 - omega c m q)) -
          (∑ S ∈ P.powerset.filter (fun S => 2 * (t ^ 2) + 2 ≤ S.card), ∏ q ∈ S, omega c m q) -
          (1 / 2 : ℝ) ^ (t ^ 2)) =
        (N : ℝ) ^ 2 * ((∏ q ∈ P, (1 - omega c m q)) -
          ∑ S ∈ P.powerset.filter (fun S => 2 * (t ^ 2) + 2 ≤ S.card), ∏ q ∈ S, omega c m q) -
        (N : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (t ^ 2) := by ring
    linarith [hbonf_crt, hcrt_err]
  have hfinal_ratio :
      ((k + 1 : ℕ) : ℝ) / (t : ℝ) ^ (2 * (k + 1)) < C1 / (2 * (t : ℝ) ^ (k + 1)) := by
    have ht_ge_fin : 2 * ((k + 1 : ℕ) : ℝ) / C1 < (t : ℝ) :=
      hT_fin.trans_le (by exact_mod_cast htFin)
    have ht_pow_ge : (t : ℝ) ≤ (t : ℝ) ^ (k + 1) := by
      have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (show 1 ≤ t by omega)
      calc (t : ℝ) = (t : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (t : ℝ) ^ (k + 1) := pow_le_pow_right₀ ht1 (Nat.succ_pos k)
    have hstrict : 2 * ((k + 1 : ℕ) : ℝ) < C1 * (t : ℝ) ^ (k + 1) := by
      have h1 : 2 * ((k + 1 : ℕ) : ℝ) < C1 * (t : ℝ) := by
        have h1' := (div_lt_iff₀ hC1_pos).mp ht_ge_fin
        linarith
      have h2 : C1 * (t : ℝ) ≤ C1 * (t : ℝ) ^ (k + 1) :=
        mul_le_mul_of_nonneg_left ht_pow_ge hC1_pos.le
      linarith
    have h2pow : (t : ℝ) ^ (2 * (k + 1)) = (t : ℝ) ^ (k + 1) * (t : ℝ) ^ (k + 1) := by
      rw [two_mul, pow_add]
    rw [div_lt_div_iff₀ (by positivity) (by positivity), h2pow]
    have hpow_pos : (0 : ℝ) < (t : ℝ) ^ (k + 1) := by positivity
    nlinarith
  calc ((k + 1 : ℕ) : ℝ) * (N : ℝ) ^ 2 / (t : ℝ) ^ (2 * (k + 1))
      = (N : ℝ) ^ 2 * (((k + 1 : ℕ) : ℝ) / (t : ℝ) ^ (2 * (k + 1))) := by ring
    _ < (N : ℝ) ^ 2 * (C1 / (2 * (t : ℝ) ^ (k + 1))) :=
        mul_lt_mul_of_pos_left hfinal_ratio hN_pos
    _ ≤ (surv.card : ℝ) := hmain_comb
