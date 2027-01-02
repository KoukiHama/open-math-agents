import OMAStatements.S_mo_92122

namespace OMA.S_mo_92122.Proof

open OMA.S_mo_92122 Finset

private noncomputable def g (b d : ℝ) (n : ℕ) : ℝ :=
  ∏ i ∈ range n, (b + i) / ((d + i) * (i + 1))

private lemma g_succ (b : ℝ) {d : ℝ} (hd : 0 < d) (n : ℕ) :
    g b d (n + 1) * ((d + n) * (n + 1)) = g b d n * (b + n) := by
  rw [g, prod_range_succ, mul_assoc, div_mul_cancel₀ _ (by positivity)]; rfl

private lemma g_nonneg {b d : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (n : ℕ) : 0 ≤ g b d n :=
  prod_nonneg fun _ _ => by positivity

private lemma main_proof : ∀ (m : ℕ) (a c μ : ℝ), 1 / 2 ≤ c → c ≤ a → 0 ≤ μ →
    0 ≤ ∑ k ∈ Finset.range (m + 1),
      rf a k * rf (a + μ) (m - k) / (rf c k * rf (c + μ) (m - k)) * (m.choose k : ℝ) *
        ((m : ℝ) - 2 * k + μ) := by
  intro m a c μ hc hca hμ
  have hc0 : 0 < c := by linarith
  have ha : 0 < a := by linarith
  have hcμ : 0 < c + μ := by linarith
  have haμ : 0 ≤ a + μ := by linarith
  have key : 0 ≤ ∑ p ∈ antidiagonal m, g a c p.1 * g (a + μ) (c + μ) p.2 * (p.2 - p.1 + μ) := by
    induction m with
    | zero => simp [g, hμ]
    | succ m ih =>
      have tail : 0 ≤ ∑ p ∈ antidiagonal (m + 1),
          g a c p.1 * g (a + μ) (c + μ) p.2 * (p.1 + c - 1) := by
        rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ', sum_range_succ', add_assoc]
        refine add_nonneg (sum_nonneg fun k _ => mul_nonneg
          (mul_nonneg (g_nonneg ha.le hc0.le _) (g_nonneg haμ hcμ.le _)) ?_) ?_
        · push_cast; linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
        have hr : (a + μ + m) / ((c + μ + m) * (m + 1)) ≤ 2 * a := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith [show 0 ≤ a * (c + μ + m) * m by positivity, show (0 : ℝ) ≤ m by positivity]
        refine (mul_nonneg (g_nonneg haμ hcμ.le m)
          (show 0 ≤ a + (a + μ + m) / ((c + μ + m) * (m + 1)) * (c - 1) by
            nlinarith [show 0 ≤ (a + μ + m) / ((c + μ + m) * (m + 1)) by positivity])).trans_eq ?_
        simp [g, prod_range_succ]; field_simp
      refine nonneg_of_mul_nonneg_right (a := (m : ℝ) + c) ?_ (by positivity)
      refine (add_nonneg ih (mul_nonneg hμ tail)).trans_eq ?_
      rw [← eq_sub_iff_add_eq, mul_sum, mul_sum, ← sum_sub_distrib]
      trans ∑ p ∈ antidiagonal (m + 1), (g a c p.1 * g (a + μ) (c + μ) p.2 * p.2 * (c + μ + p.2 - 1) -
        g a c p.1 * g (a + μ) (c + μ) p.2 * p.1 * (c + p.1 - 1))
      · rw [sum_sub_distrib, Nat.sum_antidiagonal_succ', Nat.sum_antidiagonal_succ]
        simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add, ← sum_sub_distrib]
        refine sum_congr rfl fun p _ => ?_
        push_cast
        linear_combination g (a + μ) (c + μ) p.2 * g_succ a hc0 p.1 -
          g a c p.1 * g_succ (a + μ) hcμ p.2
      · refine sum_congr rfl fun p hp => ?_
        have : (p.1 : ℝ) + p.2 = m + 1 := mod_cast mem_antidiagonal.mp hp
        linear_combination (g a c p.1 * g (a + μ) (c + μ) p.2 * (p.2 - p.1 + μ)) * this
  have h : ∀ b d n, g b d n = rf b n / (rf d n * n.factorial) := fun b d n => by
    rw [g, prod_div_distrib, prod_mul_distrib, ← prod_range_add_one_eq_factorial]; push_cast; rfl
  refine (mul_nonneg (Nat.cast_nonneg m.factorial) key).trans_eq ?_
  rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hk := mem_range_succ_iff.mp hk
  dsimp only
  rw [h, h, Nat.cast_choose ℝ hk, Nat.cast_sub hk]
  ring

end OMA.S_mo_92122.Proof

theorem OMA.solution : type_of% @OMA.S_mo_92122.main :=
  OMA.S_mo_92122.Proof.main_proof
