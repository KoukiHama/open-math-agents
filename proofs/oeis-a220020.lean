import OMAStatements.S_oeis_a220020
import Mathlib

namespace OMAOrbit

open Finset

theorem card_orbits {N : ℕ} [NeZero N] (hc : Nat.Coprime 9 N) :
    Nat.card (MulAction.orbitRel.Quotient (Subgroup.zpowers (ZMod.unitOfCoprime 9 hc)) (ZMod N))
      = ∑ m ∈ N.divisors, m.totient / orderOf (9 : ZMod m) := by
  classical
  set u := ZMod.unitOfCoprime 9 hc with hu
  have horb (x : ZMod N) : orderOf (9 : ZMod (addOrderOf x))
      = Nat.card (MulAction.orbit (Subgroup.zpowers u) x) := by
    rw [Nat.card_congr (MulAction.orbitZPowersEquiv u x), Nat.card_zmod]
    refine Nat.dvd_right_iff_eq.mp fun k => ?_
    rw [← MulAction.pow_smul_eq_iff_minimalPeriod_dvd, orderOf_dvd_iff_pow_eq_one]
    have h := (ZMod.natCast_eq_zero_iff (9 ^ k - 1) _).trans
      (addOrderOf_dvd_iff_nsmul_eq_zero (x := x))
    have hk : 1 ≤ 9 ^ k := Nat.one_le_pow _ _ (by norm_num)
    rw [nsmul_eq_mul, Nat.cast_sub hk, Nat.cast_sub hk] at h
    simpa [Units.smul_def, hu, sub_mul, sub_eq_zero] using h
  have key : ∑ x : ZMod N, (orderOf (9 : ZMod (addOrderOf x)) : ℚ)⁻¹
      = Nat.card (MulAction.orbitRel.Quotient (Subgroup.zpowers u) (ZMod N)) := by
    simp only [horb]
    rw [← (MulAction.selfEquivSigmaOrbits (Subgroup.zpowers u) (ZMod N)).symm.sum_comp,
      Fintype.sum_sigma, Nat.card_eq_fintype_card, Fintype.card_eq_sum_ones, Nat.cast_sum]
    refine sum_congr rfl fun ω _ => (sum_eq_card_nsmul
      (b := (Nat.card (MulAction.orbit (Subgroup.zpowers u) ω.out) : ℚ)⁻¹) fun y _ => ?_).trans ?_
    · exact congrArg (fun s : Set (ZMod N) => (Nat.card s : ℚ)⁻¹) (MulAction.orbit_eq_iff.2 y.2)
    · rw [card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul,
        mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Nat.card_ne_zero.2
        ⟨(MulAction.nonempty_orbit _).to_subtype, inferInstance⟩)), Nat.cast_one]
  rw [← Nat.cast_inj (R := ℚ), ← key, Nat.cast_sum,
    ← sum_fiberwise_of_maps_to (t := N.divisors) (g := addOrderOf)
      fun x _ => Nat.mem_divisors.2 ⟨by simpa using addOrderOf_dvd_card (x := x), NeZero.ne N⟩]
  refine sum_congr rfl fun m hm => ?_
  have hm' := Nat.dvd_of_mem_divisors hm
  rw [sum_congr rfl fun x hx => by rw [(mem_filter.1 hx).2], sum_const,
    IsAddCyclic.card_addOrderOf_eq_totient (by simpa), nsmul_eq_mul, Nat.cast_div_charZero,
    div_eq_mul_inv]
  exact orderOf_dvd_of_pow_eq_one (by
    exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).2 (Nat.ModEq.pow_totient (hc.coprime_dvd_right hm')))

theorem ord_two : ∀ i, orderOf (9 : ZMod (2 ^ i)) = 2 ^ (i - 3)
  | 0 | 1 | 2 => orderOf_eq_one_iff.2 rfl
  | k + 3 => by
    convert ZMod.orderOf_one_add_mul_prime_pow Nat.prime_two 3 (by norm_num) (by norm_num) 1
      (by norm_num) k
    all_goals norm_num

theorem ord_five (l : ℕ) : orderOf (9 : ZMod (5 ^ (l + 1))) = 2 * 5 ^ l := by
  have : Fact (2 < 5 ^ (l + 1)) := ⟨by have := Nat.le_self_pow l.succ_ne_zero 5; omega⟩
  have h := ZMod.orderOf_one_add_mul_prime Nat.prime_five (by norm_num) (-2) (by norm_num) l
  have h1 : orderOf (-1 : ZMod (5 ^ (l + 1))) = 2 := orderOf_eq_prime neg_one_sq ZMod.neg_one_ne_one
  norm_num at h
  rw [show (9 : ZMod (5 ^ (l + 1))) = -1 * -9 by ring,
    (Commute.all _ _).orderOf_mul_eq_mul_orderOf_of_coprime, h1, h]
  rw [h1, h]
  exact Nat.Coprime.pow_right _ (by norm_num)

theorem term (i l : ℕ) : (2 ^ i * 5 ^ (l + 1)).totient / orderOf (9 : ZMod (2 ^ i * 5 ^ (l + 1)))
    = (2 ^ i).totient * 4 / 2 ^ (i - 4 + 1) := by
  have h : (2 ^ i).Coprime (5 ^ (l + 1)) := Nat.Coprime.pow _ _ (by norm_num)
  have e : Nat.lcm (2 ^ (i - 3)) (2 * 5 ^ l) = 2 ^ (i - 4 + 1) * 5 ^ l := by
    rcases le_or_gt i 3 with hi | hi
    · simp [show i - 3 = 0 by omega, show i - 4 = 0 by omega]
    · rw [show i - 3 = i - 4 + 1 by omega, pow_succ', Nat.lcm_mul_left,
        (Nat.Coprime.pow _ _ (by norm_num : Nat.Coprime 2 5)).lcm_eq_mul, mul_assoc]
  rw [← (ZMod.chineseRemainder h).toMulEquiv.orderOf_eq,
    show (ZMod.chineseRemainder h).toMulEquiv 9 = 9 from map_ofNat (ZMod.chineseRemainder h) 9,
    Prod.orderOf, Prod.fst_ofNat, Prod.snd_ofNat, ord_two, ord_five, Nat.totient_mul h,
    Nat.totient_prime_pow_succ Nat.prime_five, e, show 5 - 1 = 4 from rfl, mul_comm (5 ^ l),
    ← mul_assoc, Nat.mul_div_mul_right _ _ (by positivity : 0 < 5 ^ l)]

theorem a_eq (n : ℕ) : OMA.S_oeis_a220020.a n = ((∑ i ∈ range (n + 1), ((2 ^ i).totient / 2 ^ (i - 3)
    + n * ((2 ^ i).totient * 4 / 2 ^ (i - 4 + 1))) : ℕ) : ℤ) := by
  have : NeZero (10 ^ n) := ⟨by positivity⟩
  unfold OMA.S_oeis_a220020.a
  rw [card_orbits, show (10 : ℕ) ^ n = 2 ^ n * 5 ^ n by rw [← mul_pow]; norm_num, Nat.divisors_mul,
    mul_def, sum_image (Nat.Coprime.pow _ _ (by norm_num : Nat.Coprime 2 5)).mul_injOn_divisors,
    sum_product]
  simp only [Nat.sum_divisors_prime_pow Nat.prime_two, Nat.sum_divisors_prime_pow Nat.prime_five]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [sum_range_succ', pow_zero, mul_one, ord_two, add_comm]
  simp [term]

theorem a_closed (m : ℕ) : OMA.S_oeis_a220020.a (m + 3) = 16 * (m : ℤ) ^ 2 + 68 * m + 56 := by
  have h (t) : (2 ^ (t + 4)).totient / 2 ^ (t + 4 - 3)
      + (m + 3) * ((2 ^ (t + 4)).totient * 4 / 2 ^ (t + 4 - 4 + 1)) = 4 + (m + 3) * 16 := by
    have e : 2 ^ (t + 3) / 2 ^ (t + 1) = 4 := Nat.div_eq_of_eq_mul_left (by positivity) (by ring)
    rw [Nat.totient_prime_pow_succ Nat.prime_two, Nat.add_sub_cancel,
      show t + 4 - 3 = t + 1 by omega, show 2 - 1 = 1 from rfl, mul_one,
      Nat.mul_div_right_comm (pow_dvd_pow 2 (by omega)), e]
  rw [a_eq, show m + 3 + 1 = 4 + m by omega, sum_range_add]
  simp only [add_comm 4, h]
  simp [sum_range_succ, ↓Nat.totient_prime_pow_succ Nat.prime_two]
  ring

end OMAOrbit

open OMAOrbit in
theorem OMA.solution : type_of% @OMA.S_oeis_a220020.main := by
  refine ⟨fun n hn => ?_, fun n hn => ?_, ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    rw [a_closed]
    push_cast
    ring
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 6 := ⟨n - 6, by omega⟩
    simp [a_closed]
    ring
  · refine PowerSeries.ext fun k => ?_
    rw [← map_ofNat PowerSeries.C 2, ← map_ofNat PowerSeries.C 3, ← map_ofNat PowerSeries.C 7,
      ← map_ofNat PowerSeries.C 8, ← map_ofNat PowerSeries.C 13]
    rcases k with _|_|_|_|_|_|k <;>
      simp only [pow_succ, pow_zero, one_mul, mul_assoc, sub_mul, mul_sub, map_sub,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_C, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_zero_X_mul] <;>
      simp [PowerSeries.coeff_X, OMA.S_oeis_a220020.series, a_closed,
        show OMA.S_oeis_a220020.a 1 = 6 from a_eq 1, show OMA.S_oeis_a220020.a 2 = 20 from a_eq 2] <;>
      ring
