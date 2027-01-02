import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R1_H2_R1

-- Credit: @Oceanswave

/-!
Proof of `PerfectNumbers.odd_perfect_number_conjecture.R2.H2.R1.H2.R1.H1` (Euler 1747)

Since `σ(n) = ∏ q, σ(q^a) = 2n` with `n` odd, exactly one prime `p` has `σ(p^a) ≡ 2 (mod 4)` and
every other `σ(q^a)` is odd, which gives the Euler factorization.
-/

private lemma geomSum_mod {q d : ℕ} (hq : q % d = 1) (a : ℕ) :
    (∑ k ∈ Finset.range (a + 1), q ^ k) % d = (a + 1) % d := by
  rw [Finset.sum_nat_mod]
  simp [Nat.pow_mod, hq]

theorem OMA.solution :
    OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R1_H2_R1.H1 := by
  intro n hn hodd
  have hn0 := hn.2.ne'
  have hprod : ∏ q ∈ n.primeFactors,
      ∑ k ∈ Finset.range (n.factorization q + 1), q ^ k = 2 * n := by
    rw [← Nat.sum_divisors hn0]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hn.2).mp hn
  obtain ⟨p, hpS, c, hc⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff _).mp ⟨n, hprod⟩
  have hp := Nat.prime_of_mem_primeFactors hpS
  rw [← Finset.mul_prod_erase _ _ hpS, hc, mul_assoc] at hprod
  obtain ⟨hc1, hR⟩ := Nat.odd_mul.mp (Nat.eq_of_mul_eq_mul_left two_pos hprod ▸ hodd)
  rw [Nat.odd_iff] at hc1
  have hp4 : p % 4 = 1 := by
    by_contra h3
    have := Nat.odd_iff.mp (hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hpS))
    have hp1 : (p : ZMod 4) = -1 := (ZMod.natCast_eq_natCast_iff' p 3 4).mpr (by omega)
    have h := (ZMod.natCast_eq_natCast_iff' (∑ k ∈ Finset.range (n.factorization p + 1), p ^ k)
      2 4).mpr (by omega)
    simp only [Nat.cast_sum, Nat.cast_pow, hp1, neg_one_geom_sum] at h
    split_ifs at h <;> contradiction
  have h4 := geomSum_mod hp4 (n.factorization p)
  let m := ∏ q ∈ n.primeFactors.erase p, q ^ (n.factorization q / 2)
  have hn_eq : n = p ^ n.factorization p * m ^ 2 := by
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn0, ← Finset.mul_prod_erase _ _ hpS]
    simp only [m, ← Finset.prod_pow, ← pow_mul]
    refine congr_arg _ (Finset.prod_congr rfl fun q hq => ?_)
    have hq' := Nat.odd_iff.mp
      (hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase hq)))
    have hs := Nat.odd_iff.mp (hR.of_dvd_nat (Finset.dvd_prod_of_mem _ hq))
    rw [geomSum_mod hq'] at hs
    rw [show n.factorization q / 2 * 2 = n.factorization q by omega]
  have hm : Odd m := hodd.of_dvd_nat ⟨p ^ n.factorization p * m, by linarith⟩
  refine ⟨p, _, m, hp, hp4, by omega, hm, ?_, fun h => ?_, hn_eq⟩
  · have : m ≠ 1 := fun h => by
      rw [h, one_pow, mul_one] at hn_eq
      exact (hn_eq ▸ hp.deficient_pow : Nat.Deficient n).ne hn.1
    have := hm.pos
    omega
  · obtain ⟨q, hq, h⟩ := hp.prime.exists_mem_finset_dvd h
    obtain ⟨hne, hq⟩ := Finset.mem_erase.mp hq
    exact hne ((Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors hq)).mp
      (hp.dvd_of_dvd_pow h)).symm
