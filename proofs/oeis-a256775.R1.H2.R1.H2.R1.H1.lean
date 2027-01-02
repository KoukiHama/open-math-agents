import OMAReductions.R_oeis_a256775_R1_H2_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a256775_R1_H2_R1_H2_R1.H1 := by
  intro q hq h41 hmod
  haveI : Fact q.Prime := ⟨hq⟩
  have hne3 : q % 4 ≠ 3 := by omega
  obtain ⟨i, hi⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := q)).2 hne3
  have hi2 : i ^ 2 = -1 := by
    rw [pow_two]
    exact hi.symm
  let a : ZMod q := 9 * i
  have ha : a ^ 2 = -81 := by
    calc
      a ^ 2 = (9 * i) ^ 2 := by rfl
      _ = 81 * i ^ 2 := by ring
      _ = 81 * (-1 : ZMod q) := by rw [hi2]
      _ = -81 := by ring
  have ha0 : a ≠ 0 := by
    intro h0
    have hzero : (0 : ZMod q) = -81 := by
      rw [← ha, h0]
      simp
    have h81 : (81 : ZMod q) = 0 := neg_eq_zero.mp hzero.symm
    have hdvd : q ∣ 81 := (ZMod.natCast_eq_zero_iff 81 q).1 h81
    have hpow : 81 = 3 ^ 4 := by norm_num
    rw [hpow] at hdvd
    have hd3 : q ∣ 3 := hq.dvd_of_dvd_pow hdvd
    have : q ≤ 3 := Nat.le_of_dvd (by decide) hd3
    omega
  let r := a.val
  have hrlt : r < q := ZMod.val_lt a
  have hr0 : r ≠ 0 := by
    intro h
    exact ha0 ((ZMod.val_eq_zero a).1 h)
  have hnegval : (-a).val = q - r := by
    rw [ZMod.neg_val, if_neg ha0]
  have hqodd : Odd q := hq.odd_of_ne_two (by omega)
  have hdivr : q ∣ r ^ 2 + 81 := by
    rw [← ZMod.natCast_eq_zero_iff]
    simp only [Nat.cast_add, Nat.cast_pow]
    rw [show (r : ZMod q) = a from ZMod.natCast_zmod_val a, ha]
    ring
  have hdivs : q ∣ (q - r) ^ 2 + 81 := by
    rw [← ZMod.natCast_eq_zero_iff]
    simp only [Nat.cast_add, Nat.cast_pow]
    have hc : ((q - r : ℕ) : ZMod q) = -a := by
      rw [← hnegval]
      exact ZMod.natCast_zmod_val (-a)
    rw [hc, neg_sq, ha]
    ring
  have hclass : ∀ m : ℕ, m < q → q ∣ m ^ 2 + 81 → (m : ZMod q) = a ∨ (m : ZMod q) = -a := by
    intro m hmlt hmd
    have hsq : (m : ZMod q) ^ 2 = a ^ 2 := by
      have h0 : ((m ^ 2 + 81 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).2 hmd
      have : (m : ZMod q) ^ 2 + (81 : ZMod q) = 0 := by
        simpa [Nat.cast_add, Nat.cast_pow] using h0
      have : (m : ZMod q) ^ 2 = -81 := (eq_neg_iff_add_eq_zero).2 this
      rw [← ha] at this
      exact this
    exact eq_or_eq_neg_of_sq_eq_sq _ _ hsq
  have hid : ∀ m : ℕ, m < q → (m : ZMod q) = a → m = r := by
    intro m hmlt h
    have hv : (m : ZMod q).val = a.val := by rw [h]
    have : m % q = r := by simpa [ZMod.val_natCast] using hv
    rwa [Nat.mod_eq_of_lt hmlt] at this
  have hnegid : ∀ m : ℕ, m < q → (m : ZMod q) = -a → m = q - r := by
    intro m hmlt h
    have hv : (m : ZMod q).val = (-a).val := by rw [h]
    have : m % q = (-a).val := by simpa [ZMod.val_natCast] using hv
    rw [Nat.mod_eq_of_lt hmlt] at this
    rw [this, hnegval]
  by_cases he : Even r
  · refine ⟨r, ⟨hrlt, Nat.even_iff.mp he, hdivr⟩, ?_⟩
    intro m hm
    obtain ⟨hmlt, hm2, hmd⟩ := hm
    rcases hclass m hmlt hmd with h | h
    · exact hid m hmlt h
    · have hmval : m = q - r := hnegid m hmlt h
      have hodd : Odd (q - r) := Nat.Odd.sub_even (le_of_lt hrlt) hqodd he
      exact ((Nat.not_even_iff_odd.mpr hodd) (by rw [← hmval]; exact Nat.even_iff.mpr hm2)).elim
  · have ho : Odd r := Nat.not_even_iff_odd.mp he
    have he2 : Even (q - r) := Nat.Odd.sub_odd hqodd ho
    have hlt2 : q - r < q := Nat.sub_lt hq.pos (Nat.pos_of_ne_zero hr0)
    refine ⟨q - r, ⟨hlt2, Nat.even_iff.mp he2, hdivs⟩, ?_⟩
    intro m hm
    obtain ⟨hmlt, hm2, hmd⟩ := hm
    rcases hclass m hmlt hmd with h | h
    · have hmval : m = r := hid m hmlt h
      exact ((Nat.not_even_iff_odd.mpr ho) (by rw [← hmval]; exact Nat.even_iff.mpr hm2)).elim
    · exact hnegid m hmlt h
