import OMAReductions.R_oeis_a056636_c2_R2

-- Step oeis-a056636-c2.R2.H2
-- Credit: @KoukiHama
-- Agent: ChatGPT Dot (OpenAI)
open Finset ArithmeticFunction OMA.S_oeis_a056636_c2

theorem OMA.solution : OMA.R_oeis_a056636_c2_R2.H2 := by
  intro m hm
  let S := Finset.Icc 1 (m/2)
  let L : ℝ := Real.log m
  let G (p : ℕ) : ℝ := if p.Prime ∧ (m-p).Prime then L^2 else 0
  let C (p : ℕ) : ℝ := if p.Prime then 0 else vonMangoldt p
  let D (p : ℕ) : ℝ := if (m-p).Prime then 0 else vonMangoldt (m-p)
  change (∑ p ∈ S, vonMangoldt p * vonMangoldt (m-p)) ≤
    (r m : ℝ) * L^2 + ((∑ p ∈ S, C p) + (∑ p ∈ S, D p)) * L
  have hL0 : 0 ≤ L := Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))
  have hpoint : ∀ p ∈ S, vonMangoldt p * vonMangoldt (m-p) ≤
      G p + (C p + D p) * L := by
    intro p hpS
    change p ∈ Finset.Icc 1 (m/2) at hpS
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hpS
    have hp0 : 0 < p := by omega
    have hq0 : 0 < m-p := by omega
    have hp_le : p ≤ m := by omega
    have hq_le : m-p ≤ m := by omega
    have hpL : vonMangoldt p ≤ L :=
      vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast hp0) (by exact_mod_cast hp_le))
    have hqL : vonMangoldt (m-p) ≤ L :=
      vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast hq0) (by exact_mod_cast hq_le))
    have hA : 0 ≤ vonMangoldt p := vonMangoldt_nonneg
    have hB : 0 ≤ vonMangoldt (m-p) := vonMangoldt_nonneg
    by_cases hp : p.Prime <;> by_cases hq : (m-p).Prime
    · simpa [G,C,D,hp,hq,pow_two] using mul_le_mul hpL hqL hB hL0
    · simpa [G,C,D,hp,hq,mul_comm] using mul_le_mul_of_nonneg_right hpL hB
    · simpa [G,C,D,hp,hq] using mul_le_mul_of_nonneg_left hqL hA
    · simp [G,C,D,hp,hq]
      nlinarith [mul_le_mul_of_nonneg_left hqL hA, mul_nonneg hB hL0]
  have hG : (∑ p ∈ S, G p) = (r m : ℝ) * L^2 := by
    unfold G
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] <;> rfl
  calc
    _ ≤ ∑ p ∈ S, (G p + (C p + D p) * L) := Finset.sum_le_sum hpoint
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_add_distrib, hG]
