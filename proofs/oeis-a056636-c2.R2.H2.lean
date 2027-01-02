import OMAReductions.R_oeis_a056636_c2_R2
import Mathlib

open OMA.S_oeis_a056636_c2 Finset ArithmeticFunction

theorem OMA.solution : OMA.R_oeis_a056636_c2_R2.H2 := by
  intro m hm
  have L : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
  have le (p : ℕ) (hp : 1 ≤ p) (hp' : p ≤ m) : vonMangoldt p ≤ Real.log m :=
    vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast (by omega : 0 < p))
      (Nat.cast_le.mpr hp'))
  rw [r, ← nsmul_eq_mul, ← sum_const, sum_filter, ← sum_add_distrib, sum_mul,
    ← sum_add_distrib]
  apply sum_le_sum
  intro p hp
  have ⟨lo,hi⟩ := mem_Icc.mp hp
  have a := le p lo (by omega)
  have b := le (m-p) (by omega) (by omega)
  have nn : 0 ≤ vonMangoldt p := vonMangoldt_nonneg
  have nn' : 0 ≤ vonMangoldt (m-p) := vonMangoldt_nonneg
  by_cases x : p.Prime
  · by_cases y : (m-p).Prime
    · simpa [x,y,pow_two] using mul_le_mul a b nn' L
    · simpa [x,y,mul_comm (Real.log m)] using mul_le_mul_of_nonneg_right a nn'
  · simp only [x, false_and, if_false,zero_add]
    exact (mul_le_mul_of_nonneg_left b nn).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by split <;> simp [nn'])) L)
