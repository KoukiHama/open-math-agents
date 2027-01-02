import OMAStatements.S_oeis_a216371
import Mathlib

section
open OMA.S_oeis_a216371

theorem OMA.oddPart_two_pow_mul (k x : ℕ) (hx : Odd x) : oddPart (2 ^ k * x) = x := by
  unfold oddPart
  have h1 := Nat.ordCompl_self_pow_mul x k Nat.prime_two
  have h0 : x.factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (Nat.two_dvd_ne_zero.mpr (Nat.odd_iff.mp hx))
  have h2 : x / 2 ^ (x.factorization 2) = x := by rw [h0]; simp
  rw [h1, h2]

theorem OMA.step_spec (b x : ℕ) (hb : Odd b) (hx : Odd x) (hxb : x < b) :
    ∃ k : ℕ, 1 ≤ k ∧ 2 ^ k * step b x = b - x ∧ Odd (step b x) := by
  have hy : b - x ≠ 0 := by omega
  have h2 : 2 ∣ b - x := by
    obtain ⟨c, hc⟩ := hb
    obtain ⟨d, hd⟩ := hx
    omega
  refine ⟨(b - x).factorization 2, ?_, ?_, ?_⟩
  · exact Nat.Prime.factorization_pos_of_dvd Nat.prime_two hy h2
  · exact Nat.ordProj_mul_ordCompl_eq_self (b - x) 2
  · have h3 := Nat.not_dvd_ordCompl Nat.prime_two hy
    rw [Nat.two_dvd_ne_zero] at h3
    exact Nat.odd_iff.mpr h3

theorem OMA.step_mem (b x : ℕ) (hb : Odd b) (hx : Odd x) (hxb : x < b) :
    Odd (step b x) ∧ 2 * step b x < b := by
  obtain ⟨k, hk, he, ho⟩ := OMA.step_spec b x hb hx hxb
  refine ⟨ho, ?_⟩
  have h1 : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have h2 : 2 * step b x ≤ 2 ^ k * step b x := Nat.mul_le_mul_right _ (by simpa using h1)
  have hx0 : 0 < x := hx.pos
  omega

theorem OMA.pred (b x : ℕ) (hb : Odd b) (hx : Odd x) (hx2 : 2 * x < b) :
    ∃ k y : ℕ, 1 ≤ k ∧ Odd y ∧ 2 * y < b ∧ y + 2 ^ k * x = b ∧ step b y = x := by
  have hx0 : 0 < x := hx.pos
  have hex : ∃ j : ℕ, b ≤ 2 ^ j * x := ⟨b, by
    calc b ≤ 2 ^ b := (Nat.lt_two_pow_self).le
      _ ≤ 2 ^ b * x := Nat.le_mul_of_pos_right _ hx0⟩
  have hj := Nat.find_spec hex
  have hmin : ∀ i, i < Nat.find hex → ¬ b ≤ 2 ^ i * x := fun i hi => Nat.find_min hex hi
  generalize Nat.find hex = j at hj hmin
  rcases j with _ | _ | k
  · simp only [pow_zero, one_mul] at hj; omega
  · simp only [zero_add, pow_one] at hj; omega
  · have h1 : ¬ b ≤ 2 ^ (k + 1) * x := hmin (k + 1) (by omega)
    have h2 : 2 ^ (k + 1 + 1) * x = 2 * (2 ^ (k + 1) * x) := by ring
    have h3 : 2 ^ (k + 1) * x = 2 * (2 ^ k * x) := by ring
    rw [h2] at hj
    obtain ⟨c, hc⟩ := hb
    refine ⟨k + 1, b - 2 ^ (k + 1) * x, by omega, ?_, by omega, by omega, ?_⟩
    · rw [Nat.odd_iff]; omega
    · have h4 : b - (b - 2 ^ (k + 1) * x) = 2 ^ (k + 1) * x := by omega
      unfold step
      rw [h4]
      exact OMA.oddPart_two_pow_mul _ _ hx

theorem OMA.orbit_of_pow (b : ℕ) (hb : Odd b) (hb3 : 3 ≤ b) :
    ∀ s x : ℕ, Odd x → 2 * x < b →
      ((x : ZMod b) * 2 ^ s = 1 ∨ (x : ZMod b) * 2 ^ s = -1) → ∃ i : ℕ, (step b)^[i] 1 = x := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro x hx hx2 hs
    by_cases hx1 : x = 1
    · exact ⟨0, by simp [hx1]⟩
    obtain ⟨k, y, hk, hy, hy2, hyx, hstep⟩ := OMA.pred b x hb hx hx2
    have hy0 : 0 < y := hy.pos
    have hks : k ≤ s := by
      by_contra hlt
      rw [Nat.not_le] at hlt
      have h1 : 2 * (x * 2 ^ s) ≤ 2 ^ k * x := by
        have h0 : 2 ^ (s + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hlt
        calc 2 * (x * 2 ^ s) = 2 ^ (s + 1) * x := by ring
          _ ≤ 2 ^ k * x := Nat.mul_le_mul_right _ h0
      have hlt' : x * 2 ^ s + 1 < b := by omega
      rcases hs with hs | hs
      · have h2 : ((x * 2 ^ s : ℕ) : ZMod b) = ((1 : ℕ) : ZMod b) := by push_cast; exact hs
        rw [ZMod.natCast_eq_natCast_iff] at h2
        have h3 : x * 2 ^ s = 1 := Nat.ModEq.eq_of_lt_of_lt h2 (by omega) (by omega)
        exact hx1 (Nat.eq_one_of_mul_eq_one_right h3)
      · have h2 : ((x * 2 ^ s + 1 : ℕ) : ZMod b) = 0 := by push_cast; rw [hs]; ring
        rw [ZMod.natCast_eq_zero_iff] at h2
        have h3 := Nat.le_of_dvd (by omega) h2
        omega
    obtain ⟨s', rfl⟩ := Nat.exists_eq_add_of_le hks
    have hyz : (y : ZMod b) = -(2 ^ k * (x : ZMod b)) := by
      have h5 : ((y + 2 ^ k * x : ℕ) : ZMod b) = 0 := by rw [hyx]; exact ZMod.natCast_self b
      push_cast at h5
      linear_combination h5
    have hys : (y : ZMod b) * 2 ^ s' = 1 ∨ (y : ZMod b) * 2 ^ s' = -1 := by
      rcases hs with hs | hs
      · right; rw [hyz]; linear_combination (-1 : ZMod b) * hs
      · left; rw [hyz]; linear_combination (-1 : ZMod b) * hs
    obtain ⟨i, hi⟩ := ih s' (by omega) y hy hy2 hys
    exact ⟨i + 1, by rw [Function.iterate_succ_apply', hi, hstep]⟩

theorem OMA.orbit_mem (b : ℕ) (hb : Odd b) (hb3 : 3 ≤ b) :
    ∀ i : ℕ, Odd ((step b)^[i] 1) ∧ 2 * (step b)^[i] 1 < b ∧
      ∃ s : ℕ, (((step b)^[i] 1 : ℕ) : ZMod b) * 2 ^ s = 1 ∨
        (((step b)^[i] 1 : ℕ) : ZMod b) * 2 ^ s = -1 := by
  intro i
  induction i with
  | zero => exact ⟨by simp, by simpa using (by omega : 2 < b), 0, by simp⟩
  | succ i ih =>
    obtain ⟨ho, hlt, s, hs⟩ := ih
    rw [Function.iterate_succ_apply']
    generalize (step b)^[i] 1 = x at ho hlt hs
    obtain ⟨k, hk, he, ho'⟩ := OMA.step_spec b x hb ho (by omega)
    have hm := OMA.step_mem b x hb ho (by omega)
    refine ⟨hm.1, hm.2, k + s, ?_⟩
    have hz : (2 : ZMod b) ^ k * (step b x : ZMod b) + (x : ZMod b) = 0 := by
      have h5 : ((2 ^ k * step b x + x : ℕ) : ZMod b) = 0 := by
        rw [he, Nat.sub_add_cancel (by omega)]; exact ZMod.natCast_self b
      push_cast at h5
      exact h5
    rcases hs with hs | hs
    · right
      linear_combination (2 : ZMod b) ^ s * hz - hs
    · left
      linear_combination (2 : ZMod b) ^ s * hz - hs

def OMA.QQ (b : ℕ) : Prop := ∀ x : ℕ, Odd x → 2 * x < b →
  ∃ s : ℕ, (x : ZMod b) * 2 ^ s = 1 ∨ (x : ZMod b) * 2 ^ s = -1

theorem OMA.mem_L (b x : ℕ) (hb : Odd b) :
    x ∈ (List.range ((b + 1) / 4)).map (fun i => 2 * i + 1) ↔ Odd x ∧ 2 * x < b := by
  simp only [List.mem_map, List.mem_range]
  obtain ⟨c, hc⟩ := hb
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i, rfl⟩, by omega⟩
  · rintro ⟨⟨d, hd⟩, h2⟩
    exact ⟨d, by omega, by omega⟩

theorem OMA.rhs_iff (b : ℕ) (hb : Odd b) (hb3 : 3 ≤ b) :
    (topRow b).Perm ((List.range ((b + 1) / 4)).map (fun i => 2 * i + 1)) ↔ OMA.QQ b := by
  constructor
  · intro hperm x hx hx2
    have hxL : x ∈ (List.range ((b + 1) / 4)).map (fun i => 2 * i + 1) :=
      (OMA.mem_L b x hb).2 ⟨hx, hx2⟩
    have hxT : x ∈ topRow b := hperm.mem_iff.2 hxL
    unfold topRow at hxT
    simp only [List.mem_map, List.mem_range] at hxT
    obtain ⟨i, -, rfl⟩ := hxT
    exact (OMA.orbit_mem b hb hb3 i).2.2
  · intro hQ
    have hper : 0 < Function.minimalPeriod (step b) 1 := by
      obtain ⟨k, y, hk, hy, hy2, hyx, hstep⟩ := OMA.pred b 1 hb (by simp) (by omega)
      obtain ⟨s, hs⟩ := hQ y hy hy2
      obtain ⟨i, hi⟩ := OMA.orbit_of_pow b hb hb3 s y hy hy2 hs
      refine Function.IsPeriodicPt.minimalPeriod_pos (Nat.succ_pos i) ?_
      show (step b)^[i + 1] 1 = 1
      rw [Function.iterate_succ_apply', hi, hstep]
    refine (List.perm_ext_iff_of_nodup ?_ ?_).2 ?_
    · unfold topRow
      refine List.Nodup.map_on ?_ List.nodup_range
      intro i hi j hj hij
      exact Function.iterate_injOn_Iio_minimalPeriod (List.mem_range.1 hi) (List.mem_range.1 hj) hij
    · refine List.Nodup.map ?_ List.nodup_range
      intro i j hij
      simp only at hij
      omega
    · intro x
      rw [OMA.mem_L b x hb]
      unfold topRow
      simp only [List.mem_map, List.mem_range]
      constructor
      · rintro ⟨i, -, rfl⟩
        exact ⟨(OMA.orbit_mem b hb hb3 i).1, (OMA.orbit_mem b hb hb3 i).2.1⟩
      · rintro ⟨hx, hx2⟩
        obtain ⟨s, hs⟩ := hQ x hx hx2
        obtain ⟨i, hi⟩ := OMA.orbit_of_pow b hb hb3 s x hx hx2 hs
        exact ⟨i % Function.minimalPeriod (step b) 1, Nat.mod_lt _ hper, by
          rw [Function.iterate_mod_minimalPeriod_eq, hi]⟩

theorem OMA.prime_of_QQ (b : ℕ) (hb : Odd b) (hb3 : 3 ≤ b) (hQ : OMA.QQ b) : b.Prime := by
  by_contra hnp
  have hpp : (b.minFac).Prime := Nat.minFac_prime (by omega)
  have hpd : b.minFac ∣ b := Nat.minFac_dvd b
  have hsq : b.minFac ^ 2 ≤ b := Nat.minFac_sq_le_self (by omega) hnp
  generalize b.minFac = p at hpp hpd hsq
  have hpodd : Odd p := by
    rcases hpp.eq_two_or_odd' with h2 | h2
    · exfalso
      rw [h2] at hpd
      obtain ⟨c, hc⟩ := hb
      omega
    · exact h2
  have hp3 : 3 ≤ p := by
    have h2 := hpp.two_le
    obtain ⟨c, hc⟩ := hpodd
    omega
  have h2p : 2 * p < b := by
    rw [sq] at hsq
    nlinarith [Nat.mul_le_mul_right p hp3]
  obtain ⟨s, hs⟩ := hQ p hpodd h2p
  have : Fact (1 < p) := ⟨by omega⟩
  have h0 : (ZMod.castHom hpd (ZMod p)) (p : ZMod b) = 0 := by
    rw [map_natCast]; exact ZMod.natCast_self p
  rcases hs with hs | hs
  · have h1 := congrArg (ZMod.castHom hpd (ZMod p)) hs
    rw [map_mul, h0, zero_mul, map_one] at h1
    exact zero_ne_one h1
  · have h1 := congrArg (ZMod.castHom hpd (ZMod p)) hs
    rw [map_mul, h0, zero_mul, map_neg, map_one] at h1
    have h2 : (1 : ZMod p) = 0 := neg_eq_zero.mp h1.symm
    exact one_ne_zero h2

theorem OMA.lhs_iff (p : ℕ) [Fact p.Prime] (hodd : Odd p) :
    A135303 ((p - 1) / 2) = 1 ↔ OMA.QQ p := by
  have hp := (Fact.out : p.Prime)
  have hp2 := hp.two_le
  obtain ⟨c, hc⟩ := hodd
  have hp' : 2 * ((p - 1) / 2) + 1 = p := by omega
  have h20 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; omega)
  let u := Units.mk0 _ h20
  have sq : ∀ (v : (ZMod p)ˣ) s, v ^ 2 * (u ^ 2) ^ s = 1 ↔
      (v : ZMod p) * 2 ^ s = 1 ∨ (v : ZMod p) * 2 ^ s = -1 := fun v s => by
    rw [pow_right_comm, ← mul_pow, ← sq_eq_one_iff, Units.ext_iff]
    rfl
  have hA : A003558 ((p - 1) / 2) = orderOf (u ^ 2) := by
    rw [orderOf, Function.minimalPeriod_eq_sInf_n_pos_IsPeriodicPt, A003558, hp']
    congr 1
    ext m
    have h := sq 1 m
    simp only [one_pow, one_mul, Units.val_one] at h
    simp only [Set.mem_ofPred_eq, isPeriodicPt_mul_iff_pow_eq_one, h, ← ZMod.natCast_eq_natCast_iff,
      ← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, add_eq_zero_iff_eq_neg]
  have hle : Subgroup.zpowers (u ^ 2) ≤ (powMonoidHom 2).range := Subgroup.zpowers_le.2 ⟨u, rfl⟩
  have key : OMA.QQ p ↔ (powMonoidHom 2).range ≤ Subgroup.zpowers (u ^ 2) := by
    constructor
    · intro hQ
      have main : ∀ a : ℕ, ∀ v : (ZMod p)ˣ, (v : ZMod p) = a → a < p → v ^ 2 ∈ Subgroup.zpowers (u ^ 2) := by
        intro a
        induction a using Nat.strong_induction_on with
        | _ a ih =>
          intro v hv hap
          have ha0 : a ≠ 0 := by rintro rfl; simp at hv
          rcases Nat.even_or_odd a with ⟨b, hb⟩ | ho
          · have h := ih b (by omega) (u⁻¹ * v) (by
              rw [Units.val_mul, Units.inv_mul_eq_iff_eq_mul, hv, hb, Nat.cast_add]
              exact (two_mul _).symm) (by omega)
            have := mul_mem (Subgroup.mem_zpowers (u ^ 2)) h
            rwa [← mul_pow, mul_inv_cancel_left] at this
          by_cases h : 2 * a < p
          · obtain ⟨s, hs⟩ := hQ a ho h
            rw [← hv, ← sq] at hs
            rw [eq_inv_of_mul_eq_one_left hs]
            exact inv_mem (pow_mem (Subgroup.mem_zpowers _) _)
          rw [← neg_sq v]
          exact ih (p - a) (by omega) (-v)
            (by rw [Units.val_neg, hv, Nat.cast_sub hap.le, ZMod.natCast_self, zero_sub]) (by omega)
      rintro _ ⟨v, rfl⟩
      exact main _ v (ZMod.natCast_zmod_val _).symm (ZMod.val_lt _)
    · intro h x hx hx2
      have hx0 : (x : ZMod p) ≠ 0 := fun h => by
        rw [ZMod.natCast_eq_zero_iff] at h
        have := Nat.le_of_dvd hx.pos h
        omega
      obtain ⟨s, hs⟩ := mem_powers_iff_mem_zpowers.2 (inv_mem (h ⟨Units.mk0 _ hx0, rfl⟩))
      exact ⟨s, (sq (Units.mk0 _ hx0) s).1 (mul_eq_one_iff_inv_eq.2 hs.symm)⟩
  rw [key, A135303, hA, hp', Nat.totient_prime hp, ← Nat.div_div_eq_div_mul, ← Nat.card_zpowers]
  have hcard : Nat.card (powMonoidHom 2 : (ZMod p)ˣ →* _).range = (p - 1) / 2 := by
    rw [IsCyclic.card_powMonoidHom_range, Nat.card_eq_fintype_card, ZMod.card_units,
      Nat.gcd_eq_right (by omega : 2 ∣ p - 1)]
  rw [← hcard]
  constructor
  · intro h
    exact (Subgroup.eq_of_le_of_card_ge hle (Nat.eq_of_dvd_of_div_eq_one (Subgroup.card_dvd_of_le hle) h).ge).ge
  · intro h
    rw [le_antisymm hle h]
    exact Nat.div_self Nat.card_pos

theorem OMA.solution : type_of% @OMA.S_oeis_a216371.main := by
  intro b hb hb3
  rw [OMA.rhs_iff b hb hb3]
  constructor
  · rintro ⟨hp, -, h⟩
    have : Fact b.Prime := ⟨hp⟩
    exact (OMA.lhs_iff b hb).1 h
  · intro hQ
    have hp := OMA.prime_of_QQ b hb hb3 hQ
    have : Fact b.Prime := ⟨hp⟩
    exact ⟨hp, hb, (OMA.lhs_iff b hb).2 hQ⟩

end
