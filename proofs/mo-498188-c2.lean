import OMAStatements.S_mo_498188_c2

import Mathlib.Data.Finset.NatDivisors
import Mathlib.Data.Nat.Prime.Nth


open OMA.S_mo_498188_c2
open scoped BigOperators

private theorem step (k : ℕ) (a : ℝ) :
    f (k + 1) a = f k a - f k (Nat.nth Nat.Prime k * a) := by
  let p := Nat.nth Nat.Prime k
  have hp : p.Prime := Nat.prime_nth_prime k
  have hc : (N k).Coprime p := by
    unfold N
    apply Nat.Coprime.prod_left
    intro i hi
    have hq := Nat.prime_nth_prime i
    apply hq.coprime_iff_not_dvd.mpr
    intro h
    have e := (Nat.dvd_prime hp).mp h
    rcases e with e | e
    · exact hq.ne_one e
    · exact (ne_of_lt (Finset.mem_range.mp hi)) (Nat.nth_injective Nat.infinite_setOf_prime e)
  have hn : N (k + 1) = N k * p := Finset.prod_range_succ _ _
  unfold f
  rw [hn, Nat.divisors_mul, Finset.mul_def, Finset.sum_image hc.mul_injOn_divisors,
    Finset.sum_product, hp.divisors, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n hmem
  have hnp := hc.coprime_dvd_left (Nat.dvd_of_mem_divisors hmem)
  rw [Finset.sum_pair (Ne.symm hp.ne_one), Nat.mul_one,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hnp,
    ArithmeticFunction.moebius_apply_prime hp]
  push_cast
  have hx : a * ((n : ℝ) * (p : ℝ)) = (p : ℝ) * a * n := by ring
  rw [hx]
  ring

private theorem floor_cell (a : ℝ) (j : ℤ) (d q : ℕ)
    (hq : 0 < q) (hd : d * q = 2310)
    (hl : (j : ℝ) ≤ a * 2310) (hu : a * 2310 < (j : ℝ) + 1) :
    ⌊a * d⌋ = j / (q : ℤ) := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hd' : (d : ℝ) * q = 2310 := by exact_mod_cast hd
  have he : (a * d) * q = a * 2310 := by rw [mul_assoc, hd']
  have hqi : (0 : ℤ) < q := by exact_mod_cast hq
  have h₁ : j / (q : ℤ) * q ≤ j := by
    have := Int.emod_nonneg j (ne_of_gt hqi)
    have := Int.emod_add_ediv_mul j (q : ℤ)
    linarith
  have h₂ : j + 1 ≤ (j / (q : ℤ) + 1) * q := by
    have := Int.add_one_le_iff.mpr (Int.emod_lt_of_pos j hqi)
    have := Int.emod_add_ediv_mul j (q : ℤ)
    linarith
  apply Int.floor_eq_iff.mpr
  constructor
  · apply (le_of_mul_le_mul_right _ hqr)
    rw [he]
    exact (by exact_mod_cast h₁ : ((j / (q : ℤ) : ℤ) : ℝ) * q ≤ j).trans hl
  · apply (lt_of_mul_lt_mul_right _ hqr.le)
    rw [he]
    exact hu.trans_le (by exact_mod_cast h₂)

private def g (j : ℤ) : ℤ :=
    j / 2310 - j / 1155 - j / 770 - j / 462 + j / 385 - j / 330 + j / 231 - j / 210 + j / 165 + j / 154 + j / 110 + j / 105 - j / 77 + j / 70 + j / 66 - j / 55 + j / 42 - j / 35 - j / 33 + j / 30 - j / 22 - j / 21 - j / 15 - j / 14 + j / 11 - j / 10 + j / 7 - j / 6 + j / 5 + j / 3 + j / 2 - j / 1

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem base_expr (a : ℝ) (j : ℤ)
    (hl : (j : ℝ) ≤ a * 2310) (hu : a * 2310 < (j : ℝ) + 1) :
    f 5 a = -480 * a - g j := by
  have hN : N 5 = 2310 := by
    norm_num [N, Finset.prod_range_succ, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
      Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven, Nat.nth_prime_four_eq_eleven]
  have hd : (2310 : ℕ).divisors = {1, 2, 3, 5, 6, 7, 10, 11, 14, 15, 21, 22, 30, 33, 35, 42, 55, 66, 70, 77, 105, 110, 154, 165, 210, 231, 330, 385, 462, 770, 1155, 2310} := by decide
  unfold f
  rw [hN, hd]
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton, ψ]
  have m1 : ArithmeticFunction.moebius 1 = (1 : ℤ) := ArithmeticFunction.moebius_apply_one
  have m2 : ArithmeticFunction.moebius 2 = (-1 : ℤ) := ArithmeticFunction.moebius_apply_prime (by decide)
  have m3 : ArithmeticFunction.moebius 3 = (-1 : ℤ) := ArithmeticFunction.moebius_apply_prime (by decide)
  have m5 : ArithmeticFunction.moebius 5 = (-1 : ℤ) := ArithmeticFunction.moebius_apply_prime (by decide)
  have m6 : ArithmeticFunction.moebius 6 = (1 : ℤ) := by
    rw [show 6 = 2 * 3 by rfl,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (show Nat.Coprime 2 3 by decide),
      m2, m3]
    decide
  have m7 : ArithmeticFunction.moebius 7 = (-1 : ℤ) := ArithmeticFunction.moebius_apply_prime (by decide)
  have m10 : ArithmeticFunction.moebius 10 = (1 : ℤ) := by
    rw [show 10 = 2 * 5 by rfl,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (show Nat.Coprime 2 5 by decide),
      m2, m5]
    decide
  have m11 : ArithmeticFunction.moebius 11 = (-1 : ℤ) := ArithmeticFunction.moebius_apply_prime (by decide)
  have m14 : ArithmeticFunction.moebius 14 = (1 : ℤ) := by
    rw [show 14 = 2 * 7 by rfl,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (show Nat.Coprime 2 7 by decide),
      m2, m7]
    decide
  have m15 : ArithmeticFunction.moebius 15 = (1 : ℤ) := by
    rw [show 15 = 3 * 5 by rfl,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (show Nat.Coprime 3 5 by decide),
      m3, m5]
    decide
  have m21 : ArithmeticFunction.moebius 21 = (1 : ℤ) := by
    rw [show 21 = 3 * 7 by rfl,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (show Nat.Coprime 3 7 by decide),
      m3, m7]
    decide
  have m22 : ArithmeticFunction.moebius 22 = (1 : ℤ) := by
    rw [show 22 = 2 * 11 by rfl,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (show Nat.Coprime 2 11 by decide),
      m2, m11]
    decide
  have m30 : ArithmeticFunction.moebius 30 = (-1 : ℤ) := by
    rw [show 30 = 6 * 5 by rfl,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (show Nat.Coprime 6 5 by decide),
      m6, m5]
    decide
  have m33 : ArithmeticFunction.moebius 33 = (1 : ℤ) := by
    rw [show 33 = 3 * 11 by rfl,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (show Nat.Coprime 3 11 by decide),
      m3, m11]
    decide
  have m35 : ArithmeticFunction.moebius 35 = (1 : ℤ) := by
    rw [show 35 = 5 * 7 by rfl,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (show Nat.Coprime 5 7 by decide),
      m5, m7]
    decide
  have m42 : ArithmeticFunction.moebius 42 = (-1 : ℤ) := by
    rw [show 42 = 6 * 7 by rfl,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (show Nat.Coprime 6 7 by decide),
      m6, m7]
    decide
  have m55 : ArithmeticFunction.moebius 55 = (1 : ℤ) := by
    rw [show 55 = 5 * 11 by rfl,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (show Nat.Coprime 5 11 by decide),
      m5, m11]
    decide
  have m66 : ArithmeticFunction.moebius 66 = (-1 : ℤ) := by
    rw [show 66 = 6 * 11 by rfl,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (show Nat.Coprime 6 11 by decide),
      m6, m11]
    decide
  have m70 : ArithmeticFunction.moebius 70 = (-1 : ℤ) := by
    rw [show 70 = 10 * 7 by rfl,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (show Nat.Coprime 10 7 by decide),
      m10, m7]
    decide
  have m77 : ArithmeticFunction.moebius 77 = (1 : ℤ) := by
    rw [show 77 = 7 * 11 by rfl,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (show Nat.Coprime 7 11 by decide),
      m7, m11]
    decide
  have m105 : ArithmeticFunction.moebius 105 = (-1 : ℤ) := by
    rw [show 105 = 15 * 7 by rfl,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (show Nat.Coprime 15 7 by decide),
      m15, m7]
    decide
  have m110 : ArithmeticFunction.moebius 110 = (-1 : ℤ) := by
    rw [show 110 = 10 * 11 by rfl,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (show Nat.Coprime 10 11 by decide),
      m10, m11]
    decide
  have m154 : ArithmeticFunction.moebius 154 = (-1 : ℤ) := by
    rw [show 154 = 14 * 11 by rfl,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (show Nat.Coprime 14 11 by decide),
      m14, m11]
    decide
  have m165 : ArithmeticFunction.moebius 165 = (-1 : ℤ) := by
    rw [show 165 = 15 * 11 by rfl,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (show Nat.Coprime 15 11 by decide),
      m15, m11]
    decide
  have m210 : ArithmeticFunction.moebius 210 = (1 : ℤ) := by
    rw [show 210 = 30 * 7 by rfl,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (show Nat.Coprime 30 7 by decide),
      m30, m7]
    decide
  have m231 : ArithmeticFunction.moebius 231 = (-1 : ℤ) := by
    rw [show 231 = 21 * 11 by rfl,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (show Nat.Coprime 21 11 by decide),
      m21, m11]
    decide
  have m330 : ArithmeticFunction.moebius 330 = (1 : ℤ) := by
    rw [show 330 = 30 * 11 by rfl,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (show Nat.Coprime 30 11 by decide),
      m30, m11]
    decide
  have m385 : ArithmeticFunction.moebius 385 = (-1 : ℤ) := by
    rw [show 385 = 35 * 11 by rfl,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (show Nat.Coprime 35 11 by decide),
      m35, m11]
    decide
  have m462 : ArithmeticFunction.moebius 462 = (1 : ℤ) := by
    rw [show 462 = 42 * 11 by rfl,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (show Nat.Coprime 42 11 by decide),
      m42, m11]
    decide
  have m770 : ArithmeticFunction.moebius 770 = (1 : ℤ) := by
    rw [show 770 = 70 * 11 by rfl,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (show Nat.Coprime 70 11 by decide),
      m70, m11]
    decide
  have m1155 : ArithmeticFunction.moebius 1155 = (1 : ℤ) := by
    rw [show 1155 = 105 * 11 by rfl,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (show Nat.Coprime 105 11 by decide),
      m105, m11]
    decide
  have m2310 : ArithmeticFunction.moebius 2310 = (-1 : ℤ) := by
    rw [show 2310 = 210 * 11 by rfl,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (show Nat.Coprime 210 11 by decide),
      m210, m11]
    decide
  simp only [m1, m2, m3, m5, m6, m7, m10, m11, m14, m15, m21, m22, m30, m33, m35, m42, m55, m66, m70, m77, m105, m110, m154, m165, m210, m231, m330, m385, m462, m770, m1155, m2310, Int.cast_one, Int.cast_neg]
  simp only [floor_cell a j 1 2310 (by decide) (by decide) hl hu,
    floor_cell a j 2 1155 (by decide) (by decide) hl hu,
    floor_cell a j 3 770 (by decide) (by decide) hl hu,
    floor_cell a j 5 462 (by decide) (by decide) hl hu,
    floor_cell a j 6 385 (by decide) (by decide) hl hu,
    floor_cell a j 7 330 (by decide) (by decide) hl hu,
    floor_cell a j 10 231 (by decide) (by decide) hl hu,
    floor_cell a j 11 210 (by decide) (by decide) hl hu,
    floor_cell a j 14 165 (by decide) (by decide) hl hu,
    floor_cell a j 15 154 (by decide) (by decide) hl hu,
    floor_cell a j 21 110 (by decide) (by decide) hl hu,
    floor_cell a j 22 105 (by decide) (by decide) hl hu,
    floor_cell a j 30 77 (by decide) (by decide) hl hu,
    floor_cell a j 33 70 (by decide) (by decide) hl hu,
    floor_cell a j 35 66 (by decide) (by decide) hl hu,
    floor_cell a j 42 55 (by decide) (by decide) hl hu,
    floor_cell a j 55 42 (by decide) (by decide) hl hu,
    floor_cell a j 66 35 (by decide) (by decide) hl hu,
    floor_cell a j 70 33 (by decide) (by decide) hl hu,
    floor_cell a j 77 30 (by decide) (by decide) hl hu,
    floor_cell a j 105 22 (by decide) (by decide) hl hu,
    floor_cell a j 110 21 (by decide) (by decide) hl hu,
    floor_cell a j 154 15 (by decide) (by decide) hl hu,
    floor_cell a j 165 14 (by decide) (by decide) hl hu,
    floor_cell a j 210 11 (by decide) (by decide) hl hu,
    floor_cell a j 231 10 (by decide) (by decide) hl hu,
    floor_cell a j 330 7 (by decide) (by decide) hl hu,
    floor_cell a j 385 6 (by decide) (by decide) hl hu,
    floor_cell a j 462 5 (by decide) (by decide) hl hu,
    floor_cell a j 770 3 (by decide) (by decide) hl hu,
    floor_cell a j 1155 2 (by decide) (by decide) hl hu,
    floor_cell a j 2310 1 (by decide) (by decide) hl hu]
  simp only [g, Int.cast_add, Int.cast_sub]
  push_cast
  ring

private theorem periodic (a : ℝ) (z : ℤ) : f 5 (a + z) = f 5 a := by
  unfold f
  apply Finset.sum_congr rfl
  intro d _
  congr 1
  have h : (a + (z : ℝ)) * d = a * d + ((z * (d : ℤ) : ℤ) : ℝ) := by
    push_cast
    ring
  rw [h]
  change Int.fract (a * d + ((z * (d : ℤ) : ℤ) : ℝ)) - 1 / 2 = Int.fract (a * d) - 1 / 2
  rw [Int.fract_add_intCast]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem grid : ∀ i : Fin 2310,
    -5820 ≤ -480 * (i.val : ℤ) - 2310 * g i.val - 480 ∧
    -480 * (i.val : ℤ) - 2310 * g i.val ≤ 5820 := by
  decide

private theorem base (a : ℝ) : |f 5 a| ≤ 194 / 77 := by
  let b := Int.fract a
  have hb₀ : 0 ≤ b := Int.fract_nonneg a
  have hb₁ : b < 1 := Int.fract_lt_one a
  have eq : b + (⌊a⌋ : ℝ) = a := Int.fract_add_floor a
  rw [← eq, periodic]
  let j := ⌊b * 2310⌋
  have hl : (j : ℝ) ≤ b * 2310 := Int.floor_le _
  have hu : b * 2310 < (j : ℝ) + 1 := Int.lt_floor_add_one _
  have hj₀ : 0 ≤ j := Int.floor_nonneg.mpr (by positivity)
  have hj₁ : j < 2310 := by exact_mod_cast (show (j : ℝ) < 2310 by linarith)
  let i : Fin 2310 := ⟨j.toNat, by omega⟩
  have hi : (i.val : ℤ) = j := Int.toNat_of_nonneg hj₀
  obtain ⟨h₁, h₂⟩ := grid i
  rw [hi] at h₁ h₂
  have h₁' : (-5820 : ℝ) ≤ -480 * (j : ℝ) - 2310 * (g j : ℝ) - 480 := by exact_mod_cast h₁
  have h₂' : -480 * (j : ℝ) - 2310 * (g j : ℝ) ≤ 5820 := by exact_mod_cast h₂
  rw [base_expr b j hl hu, abs_le]
  constructor <;> linarith

theorem OMA.solution : type_of% @OMA.S_mo_498188_c2.main := by
  refine ⟨?_, step, ?_⟩
  · intro k a hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    clear hk
    induction m generalizing a with
    | zero => simpa using base a
    | succ m ih =>
      rw [show 5 + (m + 1) = (5 + m) + 1 by omega, step]
      have h₁ := ih a
      have h₂ := ih ((Nat.nth Nat.Prime (5 + m) : ℝ) * a)
      simp only [show 5 + m - 5 = m by omega] at h₁ h₂
      rw [show (5 + m + 1) - 5 = m + 1 by omega, pow_succ]
      linarith [abs_sub (f (5 + m) a) (f (5 + m) ((Nat.nth Nat.Prime (5 + m) : ℝ) * a))]
  · rw [base_expr _ 113 (by norm_num) (by norm_num)]
    norm_num [g]
