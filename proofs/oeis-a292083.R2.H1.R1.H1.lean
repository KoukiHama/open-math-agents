import OMAReductions.R_oeis_a292083_R2_H1_R1

-- Credit: @vavo

open Finset
open scoped ArithmeticFunction.Moebius

theorem OMA.solution : OMA.R_oeis_a292083_R2_H1_R1.H1 := by
  intro s f A B hA hB
  have sift (n x : ℕ) (hn : n ≠ 0) :
      (∑ d ∈ n.divisors, if d ∣ x then μ d else 0) =
        if n.Coprime x then (1 : ℤ) else 0 := by
    have hg : n.gcd x ≠ 0 := (Nat.gcd_pos_of_pos_left x (Nat.pos_of_ne_zero hn)).ne'
    have hd : n.divisors.filter (fun d => d ∣ x) = (n.gcd x).divisors := by
      ext d
      simp [Nat.mem_divisors, hn, hg, Nat.dvd_gcd_iff]
    rw [← sum_filter, hd, ← ArithmeticFunction.coe_mul_zeta_apply,
      ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
  simp_rw [← Finset.sum_boole, Finset.mul_sum]
  conv_lhs =>
    enter [2, d]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  have h (d e : ℕ) :
      μ d * μ e * (if d ∣ q ∧ e ∣ f q then (1 : ℤ) else 0) =
      (if d ∣ q then μ d else 0) * (if e ∣ f q then μ e else 0) := by
    by_cases hd : d ∣ q <;> by_cases he : e ∣ f q <;> simp [hd, he]
  simp_rw [h, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [sift A q hA, sift B (f q) hB]
  split_ifs <;> omega
