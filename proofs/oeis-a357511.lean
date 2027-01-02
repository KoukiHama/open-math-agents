import OMAStatements.S_oeis_a357511
import Mathlib

open Finset Nat

/-!
# OEIS A357511: `a(p-1) == 0 (mod p^4)` for every prime `p >= 7` (conjecture of Peter Bala, 2022)

Proof. Put `A_k = C(p-1,k) * C(p-1+k,k-1)`, so that `C(p-1,k) * C(p-1+k,k) * k = p * A_k` and, with
`D = (p-1)!`, `s(p-1) * D^3 = p^2 * sum (D/k)^3 * A_k^2`. In `ZMod (p^2)` one has
`A_k^2 = 1 - 2p/k`. The reflection `k -> p-k` turns twice `sum (1/k^3 - 2p/k^4)` into
`-7p * sum 1/k^4`, which vanishes as `sum_{x in ZMod p} x^4 = 0`.
-/

private lemma unit_p2 {p k : ℕ} (hp : p.Prime) (h : ¬ p ∣ k) : IsUnit (k : ZMod (p ^ 2)) :=
  (ZMod.isUnit_iff_coprime _ _).2 ((hp.coprime_iff_not_dvd.2 h).symm.pow_right 2)

/-- `C(p-1,m) * C(p+m,m)` is a square root of `1` modulo `p^2` for `m < p`. -/
private lemma key {p : ℕ} (hp : p.Prime) (m : ℕ) (hm : m < p) :
    (((p - 1).choose m : ZMod (p ^ 2)) * (p + m).choose m) ^ 2 = 1 := by
  have h0 : (p : ZMod (p ^ 2)) ^ 2 = 0 := by exact_mod_cast ZMod.natCast_self (p ^ 2)
  induction m with
  | zero => simp
  | succ m ih =>
    have u := unit_p2 hp (not_dvd_of_pos_of_lt m.succ_pos hm)
    have h1 := congrArg (Nat.cast (R := ZMod (p ^ 2))) (choose_succ_right_eq (p - 1) m)
    have h2 := congrArg (Nat.cast (R := ZMod (p ^ 2))) (add_one_mul_choose_eq (p + m) m)
    rw [Nat.sub_sub] at h1
    push_cast [cast_sub (show 1 + m ≤ p by omega)] at h1 h2 u
    apply (u.pow 4).mul_left_cancel
    rw [← add_assoc]
    specialize ih (by omega)
    grind

private lemma sum_zero {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    ∑ k ∈ Ico 1 p, (((k : ZMod (p ^ 2))⁻¹) ^ 3 - 2 * p * ((k : ZMod (p ^ 2))⁻¹) ^ 4) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have h0 : (p : ZMod (p ^ 2)) ^ 2 = 0 := by exact_mod_cast ZMod.natCast_self (p ^ 2)
  have hi : ∀ k ∈ Ico 1 p, (k : ZMod (p ^ 2)) * (k : ZMod (p ^ 2))⁻¹ = 1 := fun k hk => by
    rw [mem_Ico] at hk
    exact ZMod.mul_inv_of_unit _ (unit_p2 hp (not_dvd_of_pos_of_lt hk.1 hk.2))
  have h4 : (p : ZMod (p ^ 2)) * ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 2))⁻¹) ^ 4 = 0 := by
    have h : ∑ k ∈ range p, ((k : ZMod p)⁻¹) ^ 4 = 0 := by
      rw [← FiniteField.sum_pow_lt_card_sub_one (ZMod p) 4 (by rw [ZMod.card]; omega),
        ← Equiv.sum_comp (Equiv.inv _) (· ^ 4)]
      exact sum_nbij' Nat.cast ZMod.val (by simp) (by simp [ZMod.val_lt])
        (fun a ha => ZMod.val_natCast_of_lt (mem_range.1 ha)) (by simp) (by simp)
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot hp.pos] at h
    simp at h
    let f := ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)
    obtain ⟨t, ht⟩ : p ∣ (∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 2))⁻¹) ^ 4).val := by
      rw [← ZMod.natCast_eq_zero_iff, ← ZMod.cast_eq_val, ← ZMod.castHom_apply
        (h := dvd_pow_self p two_ne_zero), map_sum, ← h]
      refine sum_congr rfl fun k hk => ?_
      rw [map_pow, eq_inv_of_mul_eq_one_right
        (show (k : ZMod p) * f (k : ZMod (p ^ 2))⁻¹ = 1 by
          rw [← map_natCast f, ← map_mul, hi k hk, map_one]), inv_pow]
    rw [← ZMod.natCast_zmod_val (∑ k ∈ Ico 1 p, _), ht, cast_mul, ← mul_assoc, ← sq, h0, zero_mul]
  refine (unit_p2 hp (not_dvd_of_pos_of_lt two_pos (by omega))).mul_left_cancel ?_
  have hr := sum_Ico_reflect (fun k : ℕ => ((k : ZMod (p ^ 2))⁻¹) ^ 3 -
    2 * p * ((k : ZMod (p ^ 2))⁻¹) ^ 4) 1 p.le_succ
  rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel] at hr
  rw [Nat.cast_two, two_mul, mul_zero]
  nth_rw 2 [← hr]
  rw [← sum_add_distrib, sum_congr rfl (g := fun k : ℕ => -7 * (p * ((k : ZMod (p ^ 2))⁻¹) ^ 4)),
    ← mul_sum, ← mul_sum, h4, mul_zero]
  intro k hk
  have h1 := hi k hk
  rw [mem_Ico] at hk
  rw [ZMod.inv_eq_of_mul_eq_one _ ((p - k : ℕ) : ZMod (p ^ 2))
    (-(k : ZMod (p ^ 2))⁻¹ - p * (k : ZMod (p ^ 2))⁻¹ ^ 2)]
  · grind
  · rw [cast_sub (by omega)]
    grind

theorem OMA.solution : type_of% @OMA.S_oeis_a357511.main := by
  intro p hp hp7
  set D := (p - 1)! with hDdef
  have e : Icc 1 (p - 1) = Ico 1 p := by
    ext
    simp
    omega
  have hD : ∀ k ∈ Ico 1 p, k * (D / k) = D := fun k hk => by
    rw [mem_Ico] at hk
    exact Nat.mul_div_cancel' (dvd_factorial hk.1 (by omega))
  have hcop : ¬ p ∣ D := by
    rw [hDdef, hp.dvd_factorial]
    omega
  obtain ⟨N, hN⟩ : p ^ 2 ∣
      ∑ k ∈ Ico 1 p, (D / k) ^ 3 * ((p - 1).choose k * (p - 1 + k).choose (k - 1)) ^ 2 := by
    rw [← ZMod.natCast_eq_zero_iff, cast_sum]
    trans ∑ k ∈ Ico 1 p, (D : ZMod (p ^ 2)) ^ 3 *
      (((k : ZMod (p ^ 2))⁻¹) ^ 3 - 2 * p * ((k : ZMod (p ^ 2))⁻¹) ^ 4)
    · refine sum_congr rfl fun k hk => ?_
      have h1 := congrArg (Nat.cast (R := ZMod (p ^ 2))) (hD k hk)
      rw [mem_Ico] at hk
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      have h2 := ZMod.mul_inv_of_unit _ (unit_p2 hp (not_dvd_of_pos_of_lt m.succ_pos hk.2))
      have h3 := congrArg (Nat.cast (R := ZMod (p ^ 2))) (choose_succ_right_eq (p - 1) m)
      have h4 := key hp m (by omega)
      have h0 : (p : ZMod (p ^ 2)) ^ 2 = 0 := by exact_mod_cast ZMod.natCast_self (p ^ 2)
      rw [Nat.sub_sub] at h3
      rw [show p - 1 + (m + 1) = p + m by omega, Nat.add_sub_cancel]
      push_cast [cast_sub (show 1 + m ≤ p by omega)] at h1 h2 h3 ⊢
      grind
    · rw [← mul_sum, sum_zero hp hp7, mul_zero]
  have hs : OMA.S_oeis_a357511.s (p - 1) * (D : ℚ) ^ 3 = (p : ℚ) ^ 4 * N := by
    trans (p : ℚ) ^ 2 * ((∑ k ∈ Ico 1 p,
      (D / k) ^ 3 * ((p - 1).choose k * (p - 1 + k).choose (k - 1)) ^ 2 : ℕ) : ℚ)
    · unfold OMA.S_oeis_a357511.s
      rw [e, sum_mul, cast_sum, mul_sum]
      refine sum_congr rfl fun k hk => ?_
      have h1 := congrArg (Nat.cast (R := ℚ)) (hD k hk)
      rw [mem_Ico] at hk
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      have h3 := congrArg (Nat.cast (R := ℚ)) (choose_succ_right_eq (p + m) m)
      rw [show p + m - m = p by omega] at h3
      rw [show p - 1 + (m + 1) = p + m by omega, Nat.add_sub_cancel]
      push_cast at h1 h3 ⊢
      rw [← h1]
      field_simp
      grind
    · rw [hN]
      push_cast
      ring
  have h := Rat.mul_den_eq_num (OMA.S_oeis_a357511.s (p - 1))
  have hc : IsCoprime (p : ℤ) D := Nat.isCoprime_iff_coprime.2 (hp.coprime_iff_not_dvd.2 hcop)
  refine (hc.pow (m := 4) (n := 3)).dvd_of_dvd_mul_right
    ⟨N * (OMA.S_oeis_a357511.s (p - 1)).den, ?_⟩
  have : ((OMA.S_oeis_a357511.s (p - 1)).num : ℚ) * D ^ 3 =
      p ^ 4 * (N * (OMA.S_oeis_a357511.s (p - 1)).den) := by
    rw [← h]
    linear_combination ((OMA.S_oeis_a357511.s (p - 1)).den : ℚ) * hs
  exact_mod_cast this
