import OMAStatements.S_mo_438524_c2
import Mathlib

namespace X6_438524

theorem count (a y : ℕ) (ha : 2 ≤ a) : ∃ T : Finset ℕ,
    (∀ p, p ∈ T ↔ p.Prime ∧ ∃ k, 1 ≤ k ∧ k ≤ y ∧ p ∣ a ^ k - 1) ∧ 2 ^ T.card ≤ a ^ (y * y) := by
  set N := ∏ k ∈ Finset.Icc 1 y, (a ^ k - 1) with hN
  have hpos : ∀ k, 1 ≤ k → 1 ≤ a ^ k - 1 := by
    intro k hk
    have : 2 ≤ a ^ k := le_trans ha (Nat.le_self_pow (by omega) a)
    omega
  have hN0 : N ≠ 0 := by
    rw [hN, Finset.prod_ne_zero_iff]
    intro k hk
    have := hpos k (Finset.mem_Icc.mp hk).1
    omega
  refine ⟨N.primeFactors, ?_, ?_⟩
  · intro p
    rw [Nat.mem_primeFactors]
    constructor
    · rintro ⟨hp, hd, -⟩
      obtain ⟨k, hk, hdk⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hd
      exact ⟨hp, k, (Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2, hdk⟩
    · rintro ⟨hp, k, hk1, hky, hdk⟩
      refine ⟨hp, ?_, hN0⟩
      exact dvd_trans hdk (Finset.dvd_prod_of_mem _ (Finset.mem_Icc.mpr ⟨hk1, hky⟩))
  · calc 2 ^ N.primeFactors.card ≤ ∏ p ∈ N.primeFactors, p :=
          Finset.pow_card_le_prod _ _ _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
      _ ≤ N := Nat.le_of_dvd (Nat.pos_of_ne_zero hN0) (Nat.prod_primeFactors_dvd N)
      _ ≤ (a ^ y) ^ (Finset.Icc 1 y).card := by
          apply Finset.prod_le_pow_card
          intro k hk
          have := Nat.pow_le_pow_right (by omega : 0 < a) (Finset.mem_Icc.mp hk).2
          omega
      _ = a ^ (y * y) := by rw [Nat.card_Icc, ← pow_mul]; congr 2

end X6_438524

open X6_438524 in
theorem OMA.solution : type_of% @OMA.S_mo_438524_c2.main := by
  refine ⟨count, ?_⟩
  intro p hp
  have := Fact.mk hp
  exact IsCyclic.exists_generator
