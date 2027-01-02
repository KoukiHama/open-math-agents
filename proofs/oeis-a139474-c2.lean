import OMAStatements.S_oeis_a139474_c2
import Mathlib

namespace A139474
open OMA.S_oeis_a139474_c2

lemma lucas {R : Type*} [CommRing R] (s : R) (hs : 2 = s * s) :
    ∀ k, (b k : R) * (4 * s) = (3 + 2 * s) ^ k - (3 - 2 * s) ^ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => simp [b]
    | 1 => simp [b]; ring
    | k + 2 =>
      have h1 := ih (k + 1) (by omega)
      have h0 := ih k (by omega)
      simp only [b, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
      linear_combination 6 * h1 - h0 + (4 * (3 + 2 * s) ^ k - 4 * (3 - 2 * s) ^ k) * hs

lemma mersenne (p : ℕ) (hp3 : 3 ≤ p) (hq : (2 ^ p - 1).Prime) :
    ((2 ^ p - 1 : ℕ) : ℤ) ∣ A p := by
  set q := 2 ^ p - 1 with hqdef
  have := Fact.mk hq
  have h8 : 2 ^ p = 8 * 2 ^ (p - 3) := by
    rw [show p = 3 + (p - 3) by omega, pow_add]; simp
  have h1 := Nat.one_le_two_pow (n := p - 3)
  have hq7 : q % 8 = 7 := by omega
  have hq2 : q ≠ 2 := by omega
  obtain ⟨s, hs⟩ := (ZMod.exists_sq_eq_two_iff hq2).mpr (Or.inr hq7)
  have hl := lucas s hs (2 ^ (p - 1) - 1)
  have hab : (3 + 2 * s) * (3 - 2 * s) = 1 := by linear_combination 4 * hs
  have ha0 : (3 + 2 * s) ≠ 0 := fun h => by rw [h, zero_mul] at hab; exact zero_ne_one hab
  have hf := ZMod.pow_card_sub_one_eq_one ha0
  have hk : q - 1 = 2 * (2 ^ (p - 1) - 1) := by
    have : 2 ^ p = 2 * 2 ^ (p - 1) := by
      rw [← pow_succ']; congr 1; omega
    omega
  rw [hk, pow_mul', sq] at hf
  set x := (3 + 2 * s) ^ (2 ^ (p - 1) - 1)
  set y := (3 - 2 * s) ^ (2 ^ (p - 1) - 1)
  have hxy : x * y = 1 := by rw [← mul_pow, hab, one_pow]
  have hxy' : x - y = 0 := by linear_combination y * hf - x * hxy
  rw [hxy'] at hl
  have hs0 : s ≠ 0 := by
    rintro rfl
    have : ((2 : ℕ) : ZMod q) = 0 := by simpa using hs
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have h40 : (4 : ZMod q) ≠ 0 := by
    intro h
    have : ((4 : ℕ) : ZMod q) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by norm_num) this
    have : 8 ≤ 2 ^ p := by rw [h8]; have := Nat.one_le_two_pow (n := p - 3); omega
    omega
  have hb : ((b (2 ^ (p - 1) - 1) : ℤ) : ZMod q) = 0 := by
    rcases mul_eq_zero.mp hl with h | h
    · exact h
    · exact absurd h (mul_ne_zero h40 hs0)
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hb
  exact hb

end A139474

theorem OMA.solution : type_of% @OMA.S_oeis_a139474_c2.main := by
  refine ⟨⟨rfl, rfl, rfl, by decide⟩, fun p _ hp3 hq => A139474.mersenne p hp3 hq⟩
