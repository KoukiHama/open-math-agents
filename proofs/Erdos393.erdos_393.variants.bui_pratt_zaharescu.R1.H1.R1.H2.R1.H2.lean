import OMAReductions.R_Erdos393_erdos_393_variants_bui_pratt_zaharescu_R1_H1_R1_H2_R1

/-!
Proof of `Erdos393.erdos_393.variants.bui_pratt_zaharescu.R1.H1.R1.H2.R1.H2`
(BPZ Lemma 5.4: algebraic nonvanishing of the 3x3 twisted Wronskian).

Using the 2x2 Wronskian reduction identity
`p 0 * det(table p) = W01 * step_v(W02) - W02 * step_u(W01)`,
the 3x3 nonvanishing reduces to three applications of a single 2x2 nonvanishing lemma.
For that lemma write the equation as `(X - a) * U * W(p, q) = B * p * q` at the simple pole
`a = 1/k`, and peel common factors `X - a` off `p` or `q` by induction on the degrees.
The ratio `r * B(a) / U(a)` stays in `1 + r ℤ`, so it never vanishes.
-/

section

open Finset Polynomial

lemma erdos393_wronskian_descent (r : ℕ) (a : ℚ) (U p q B : ℚ[X]) (n : ℤ) (hn : ¬ (r:ℤ) ∣ n)
    (hp : p ≠ 0) (hq : q ≠ 0) (hU : U.eval a ≠ 0) (hB : r * B.eval a = n * U.eval a)
    (h : (X - C a) * U * (p * derivative q - q * derivative p) = B * p * q) : False := by
  by_cases h₁ : p.eval a = 0
  · obtain ⟨s, rfl⟩ := dvd_iff_isRoot.mpr h₁
    refine erdos393_wronskian_descent r a U s q (B + U) (n + r) (mt dvd_add_self_right.mp hn)
      (right_ne_zero_of_mul hp) hq hU (by simp; linear_combination hB)
      (mul_left_cancel₀ (X_sub_C_ne_zero a) ?_)
    simp at h
    linear_combination h
  by_cases h₂ : q.eval a = 0
  · obtain ⟨s, rfl⟩ := dvd_iff_isRoot.mpr h₂
    refine erdos393_wronskian_descent r a U p s (B - U) (n - r) (mt (dvd_sub_left dvd_rfl).mp hn) hp
      (right_ne_zero_of_mul hq) hU (by simp; linear_combination hB)
      (mul_left_cancel₀ (X_sub_C_ne_zero a) ?_)
    simp at h
    linear_combination h
  replace h := congrArg (eval a) h
  simp [h₁, h₂] at h
  simp [h, hU] at hB
  simp [hB] at hn
termination_by p.natDegree + q.natDegree
decreasing_by all_goals (subst_vars; rw [natDegree_mul (X_sub_C_ne_zero a), natDegree_X_sub_C]; omega; apply right_ne_zero_of_mul; assumption)

theorem OMA.solution :
    OMA.R_Erdos393_erdos_393_variants_bui_pratt_zaharescu_R1_H1_R1_H2_R1.H2 := by
  intro r M u v hr hu huv hv hru hrv T β step table p hp hdet
  let A := fun b : ℕ => ∑ l ∈ Ico 1 b, C (l:ℚ) * ∏ h ∈ (Icc 1 M).erase l, (1 - C (h:ℚ)*X)
  have key : ∀ b c, b < c → 1 < c → c ≤ M → ∀ f g : ℚ[X], f ≠ 0 → g ≠ 0 →
      f * (T * derivative g + A c * g) - g * (T * derivative f + A b * f) ≠ 0 := by
    intro b c hb hc hM f g hf hg h
    obtain _ | k := c
    · omega
    have hk : k ∈ Icc 1 M := by simp; omega
    have hk0 : (k:ℚ) ≠ 0 := by simp; omega
    let U := ∏ h ∈ (Icc 1 M).erase k, (1 - C (h:ℚ)*X)
    have z : ∀ l ≠ k, (C (l:ℚ) * ∏ h ∈ (Icc 1 M).erase l, (1 - C (h:ℚ)*X)).eval (k:ℚ)⁻¹ = 0 :=
      fun l hl => by
        rw [eval_mul, eval_prod, prod_eq_zero (mem_erase.mpr ⟨hl.symm, hk⟩), mul_zero]
        simp [hk0]
    have hU : U.eval (k:ℚ)⁻¹ ≠ 0 := by
      rw [eval_prod, prod_ne_zero_iff]
      intro l hl
      simpa [sub_eq_zero, eq_mul_inv_iff_mul_eq₀ hk0] using (mem_erase.mp hl).1.symm
    have hA : ∀ b ≤ k, (A b).eval (k:ℚ)⁻¹ = 0 := fun b hb =>
      (eval_finsetSum ..).trans (sum_eq_zero fun l hl => z l (by simp at hl; omega))
    have e : (X - C (k:ℚ)⁻¹) * C (-(k:ℚ)) = 1 - C (k:ℚ) * X := by
      rw [sub_mul, ← C_mul, mul_neg, inv_mul_cancel₀ hk0]; simp; ring
    have hT : T = (X - C (k:ℚ)⁻¹) * (C (-(k:ℚ)) * C (r:ℚ) * U) := by
      change C (r:ℚ) * ∏ h ∈ Icc 1 M, (1 - C (h:ℚ)*X) = _
      rw [← mul_prod_erase _ _ hk, ← e]; ring
    apply erdos393_wronskian_descent r (k:ℚ)⁻¹ (C (-(k:ℚ)) * C (r:ℚ) * U) f g (A b - A (k+1)) 1
      (mt (Int.le_of_dvd one_pos) (by omega)) hf hg
    · simp [hk0, hU, show r ≠ 0 by omega]
    · rw [eval_sub, hA b (by omega), show A (k+1) = A k + C (k:ℚ) * U from
        sum_Ico_succ_top (by omega) _, eval_add, hA k le_rfl]
      simp; ring
    · rw [hT] at h; linear_combination h
  have := Nat.le_of_dvd hu hru
  refine key u v huv (by omega) hv _ _ (key 0 u hu (by omega) (by omega) _ _ (hp 0) (hp 1))
    (key 0 v (by omega) (by omega) hv _ _ (hp 0) (hp 2)) ?_
  rw [← mul_zero (p 0), ← hdet, Matrix.det_fin_three]
  simp [table, step, β, A, derivative_mul]
  ring

end
