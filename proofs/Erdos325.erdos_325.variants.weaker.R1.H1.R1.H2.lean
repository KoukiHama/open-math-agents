import OMAReductions.R_Erdos325_erdos_325_variants_weaker_R1_H1_R1
import Mathlib

-- Shared-coordinate collisions: nine position pairs, B common values, and the divisor bound for a^k + b^k = c^k + d^k

namespace OMA.P_E325Shared

open Finset

theorem div_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ m : ℕ, m ≠ 0 → (m.divisors.card : ℝ) ≤ K * (m : ℝ) ^ ε := by
  obtain ⟨a, ha⟩ : ∃ a : ℝ, 1 + a = 2 ^ ε := ⟨_, add_sub_cancel _ _⟩
  have ha0 : 0 < a := by linarith [Real.one_lt_rpow one_lt_two hε]
  have hC : (1 : ℝ) ≤ 1 + 1 / a := le_add_of_nonneg_right (by positivity)
  refine ⟨(1 + 1 / a) ^ ⌈(2 : ℝ) ^ ε⁻¹⌉₊, by positivity, fun m hm => ?_⟩
  have key : ∀ p ∈ m.primeFactors, (m.factorization p : ℝ) + 1 ≤
      (if (p : ℝ) ^ ε < 2 then 1 + 1 / a else 1) * ((p : ℝ) ^ m.factorization p) ^ ε := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    rw [← Real.rpow_pow_comm p.cast_nonneg]
    generalize m.factorization p = e
    split_ifs with h
    · have h1 := (one_add_mul_le_pow (show -2 ≤ a by linarith) e).trans_eq (by rw [ha])
      calc (e : ℝ) + 1 ≤ (1 + 1 / a) * (1 + e * a) := by
            field_simp
            nlinarith [mul_nonneg (mul_nonneg e.cast_nonneg ha0.le) ha0.le]
        _ ≤ _ := by gcongr; exact h1.trans (by gcongr)
    · rw [one_mul]
      calc (e : ℝ) + 1 ≤ 2 ^ e := mod_cast e.lt_two_pow_self
        _ ≤ _ := pow_le_pow_left₀ two_pos.le (not_lt.1 h) e
  have hm' : ∏ p ∈ m.primeFactors, (p : ℝ) ^ m.factorization p = m :=
    mod_cast Nat.prod_factorization_pow_eq_self hm
  rw [Nat.card_divisors hm]
  push_cast
  refine (prod_le_prod (fun _ _ => by positivity) key).trans ?_
  rw [prod_mul_distrib, ← prod_filter, prod_const,
    Real.finsetProd_rpow _ _ fun _ _ => by positivity, hm']
  gcongr
  exact (card_le_card fun p hp => mem_range.2 <| Nat.lt_ceil.2 <|
    (Real.lt_rpow_inv_iff_of_pos p.cast_nonneg two_pos.le hε).2 (mem_filter.1 hp).2).trans_eq
      (card_range _)

theorem gap (k t : ℕ) (hk : 2 ≤ k) (ht : 0 < t) : StrictMono fun x : ℕ => (x + t) ^ k - x ^ k := by
  intro x y h
  have := sum_lt_sum (s := range k) (f := fun j => x ^ j * t ^ (k - j) * k.choose j)
    (g := fun j => y ^ j * t ^ (k - j) * k.choose j) (fun j _ => by gcongr)
    ⟨1, mem_range.2 hk, by
      have := Nat.choose_pos (show 1 ≤ k by omega)
      gcongr⟩
  simpa [add_pow, sum_range_succ _ k] using this

def T (k B a c : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 B ×ˢ Icc 1 B).filter fun q => a ^ k + q.1 ^ k = c ^ k + q.2 ^ k

theorem T_lt (k B a c : ℕ) (hk : 2 ≤ k) (hca : c < a) :
    (T k B a c).card ≤ (a ^ k - c ^ k).divisors.card := by
  have hk0 : k ≠ 0 := by omega
  have hpow := Nat.pow_lt_pow_left hca hk0
  have hord : ∀ q ∈ T k B a c, q.1 < q.2 ∧ a ^ k + q.1 ^ k = c ^ k + q.2 ^ k := fun q hq => by
    have he := (mem_filter.1 hq).2
    exact ⟨(Nat.pow_lt_pow_iff_left hk0).1 (by omega), he⟩
  apply card_le_card_of_injOn (fun q => q.2 - q.1)
  · intro q hq
    obtain ⟨hlt, he⟩ := hord q hq
    refine Nat.mem_divisors.2 ⟨?_, by omega⟩
    rw [show a ^ k - c ^ k = q.2 ^ k - q.1 ^ k by omega]
    exact Nat.sub_dvd_pow_sub_pow _ _ _
  · intro q hq q' hq' (heq : q.2 - q.1 = q'.2 - q'.1)
    obtain ⟨hlt, he⟩ := hord q hq
    obtain ⟨hlt', he'⟩ := hord q' hq'
    have hx : q.1 = q'.1 := (gap k (q.2 - q.1) hk (by omega)).injective (by
      rw [Nat.add_sub_of_le hlt.le, heq, Nat.add_sub_of_le hlt'.le]
      omega)
    exact Prod.ext hx (by omega)

def F (x a b : ℕ) : Finset (ℕ × ℕ × ℕ) := {(x, a, b), (a, x, b), (a, b, x)}

theorem split3 {k B x : ℕ} (t : ℕ × ℕ × ℕ) (ht : t ∈ Icc 1 B ×ˢ Icc 1 B ×ˢ Icc 1 B)
    (hx : x ∈ ({t.1, t.2.1, t.2.2} : Finset ℕ)) : x ∈ Icc 1 B ∧ ∃ u ∈ Icc 1 B, ∃ v ∈ Icc 1 B,
      t ∈ F x u v ∧ t.1 ^ k + t.2.1 ^ k + t.2.2 ^ k = x ^ k + u ^ k + v ^ k := by
  obtain ⟨a, b, c⟩ := t
  simp only [mem_product, mem_insert, mem_singleton] at ht hx
  obtain ⟨ha, hb, hc⟩ := ht
  rcases hx with rfl | rfl | rfl
  exacts [⟨ha, b, hb, c, hc, by simp [F], rfl⟩, ⟨hb, a, ha, c, hc, by simp [F], by ring⟩,
    ⟨hc, a, ha, b, hb, by simp [F], by ring⟩]

theorem h2_core : OMA.R_Erdos325_erdos_325_variants_weaker_R1_H1_R1.H2 := by
  intro δ hδ k hk3 _
  have hk : 2 ≤ k := by omega
  have hk0 : k ≠ 0 := by omega
  obtain ⟨K, hK0, hK⟩ := div_bound (δ / k) (by positivity)
  refine ⟨9 * (1 + K), by positivity, fun B hB => ?_⟩
  dsimp only
  have hBδ : (1 : ℝ) ≤ (B : ℝ) ^ δ := Real.one_le_rpow (mod_cast hB) hδ.le
  have hX : ∀ m : ℕ, m ≠ 0 → m ≤ B ^ k → (m.divisors.card : ℝ) ≤ K * (B : ℝ) ^ δ := fun m hm h => by
    have : ((B : ℝ) ^ k) ^ (δ / k) = (B : ℝ) ^ δ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul B.cast_nonneg,
        mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hk0)]
    rw [← this]
    exact (hK m hm).trans (by gcongr; exact_mod_cast h)
  have key : ∀ x y : ℕ, y < x → x ≤ B → ((T k B x y).card : ℝ) ≤ K * (B : ℝ) ^ δ := fun x y h hx =>
    (Nat.cast_le.2 (T_lt k B x y hk h)).trans (hX _
      (Nat.sub_ne_zero_of_lt (Nat.pow_lt_pow_left h hk0))
      ((Nat.sub_le _ _).trans (Nat.pow_le_pow_left hx k)))
  have hT : ∀ z ∈ Icc 1 B ×ˢ Icc 1 B, ((T k B z.1 z.2).card : ℝ) ≤
      (if z.1 = z.2 then (B : ℝ) else 0) + K * (B : ℝ) ^ δ := by
    rintro ⟨a, c⟩ hz
    rw [mem_product, mem_Icc, mem_Icc] at hz
    dsimp only
    rcases lt_trichotomy a c with h | rfl | h
    · rw [if_neg h.ne, zero_add]
      exact (Nat.cast_le.2 (card_le_card_of_injOn Prod.swap
        (fun q hq => by simp [T] at hq ⊢; omega) Prod.swap_injective.injOn)).trans (key c a h hz.2.2)
    · rw [if_pos rfl]
      refine le_add_of_le_of_nonneg (Nat.cast_le.2 <|
        (card_le_card (t := (Icc 1 B).image fun b => (b, b)) fun q hq => ?_).trans
          (card_image_le.trans_eq (by simp))) (by positivity)
      simp only [T, mem_filter, mem_product] at hq
      exact mem_image.2 ⟨q.1, hq.1.1,
        Prod.ext rfl (Nat.pow_left_injective hk0 (Nat.add_left_cancel hq.2))⟩
    · rw [if_neg h.ne', zero_add]
      exact key a c h hz.1.2
  have hS : (((Icc 1 B ×ˢ Icc 1 B).sigma fun z => T k B z.1 z.2).card : ℝ) ≤
      (B : ℝ) ^ 2 * (1 + K * (B : ℝ) ^ δ) := by
    rw [card_sigma, Nat.cast_sum]
    refine (sum_le_sum hT).trans_eq ?_
    rw [sum_add_distrib, sum_product]
    simp [-mem_Icc]
    ring
  refine (Nat.cast_le.2 ((card_le_card (t := (Icc 1 B ×ˢ
      (Icc 1 B ×ˢ Icc 1 B).sigma fun z => T k B z.1 z.2).biUnion
      fun q => F q.1 q.2.1.1 q.2.2.1 ×ˢ F q.1 q.2.1.2 q.2.2.2) fun p hp => ?_).trans
      (card_biUnion_le_card_mul _ _ 9 fun q _ => ?_))).trans ?_
  · rw [mem_filter, mem_filter, mem_product] at hp
    obtain ⟨⟨⟨h1, h2⟩, he⟩, hnd⟩ := hp
    obtain ⟨x, hx1, hx2⟩ := not_disjoint_iff.1 hnd
    obtain ⟨hx, a, ha, b, hb, m1, e1⟩ := split3 (k := k) p.1 h1 hx1
    obtain ⟨-, c, hc, d, hd, m2, e2⟩ := split3 (k := k) p.2 h2 hx2
    exact mem_biUnion.2 ⟨(x, ⟨(a, c), (b, d)⟩), mem_product.2 ⟨hx, mem_sigma.2
      ⟨mem_product.2 ⟨ha, hc⟩, mem_filter.2 ⟨mem_product.2 ⟨hb, hd⟩, by dsimp only; omega⟩⟩⟩,
      mem_product.2 ⟨m1, m2⟩⟩
  · rw [card_product]
    exact Nat.mul_le_mul card_le_three card_le_three
  · rw [card_product, Nat.card_Icc, Nat.add_sub_cancel]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hS (Nat.cast_nonneg (α := ℝ) B),
      mul_le_mul_of_nonneg_left hBδ (pow_nonneg (Nat.cast_nonneg (α := ℝ) B) 3)]

end OMA.P_E325Shared

theorem OMA.solution : OMA.R_Erdos325_erdos_325_variants_weaker_R1_H1_R1.H2 := OMA.P_E325Shared.h2_core
