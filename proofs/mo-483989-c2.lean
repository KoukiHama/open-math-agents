import OMAStatements.S_mo_483989_c2

open OMA.S_mo_483989_c2

private lemma mode_iter (r : ℝ) (hr : 0 < r) (n : ℕ) (j : ℤ) :
    ((centeredStep r)^[n] (fun k : ℤ => (-Complex.I) ^ k)) j =
      ((1 + 1 / r : ℝ) : ℂ) ^ n * (-Complex.I) ^ j := by
  have hI : -Complex.I ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  induction n generalizing j with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    rw [centeredStep]
    rw [ih, ih, ih, zpow_add₀ hI, zpow_sub₀ hI, zpow_one,
      div_eq_mul_inv _ (-Complex.I), inv_neg, Complex.inv_I, neg_neg, pow_succ]
    push_cast
    field_simp
    ring_nf
    simp [Complex.I_sq]

private lemma affine_iter (r : ℝ) (hr : 0 < r) (a b : ℂ) (x d : ℝ) (k : ℕ) (j : ℤ) :
    ((centeredStep r)^[k] (fun l : ℤ => a * ((x + (l : ℝ) * (r * d) : ℝ) : ℂ) + b)) j =
      a * ((x : ℂ) + j * (r * (d : ℂ)) + k * (d : ℂ) * Complex.I) + b := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    rw [centeredStep]
    rw [ih, ih, ih]
    push_cast
    field_simp
    ring

theorem OMA.solution : type_of% @OMA.S_mo_483989_c2.main := by
  intro r hr
  refine ⟨mode_iter r hr, ?_, ?_⟩
  · rintro ⟨C, hC⟩
    have hg : 1 < 1 + 1 / r := lt_add_of_pos_right _ (by positivity)
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C hg
    have hb := hC n (fun j : ℤ => (-Complex.I) ^ j) (by intro j; simp [norm_zpow])
    rw [mode_iter r hr, zpow_zero, mul_one, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity)] at hb
    exact hn.not_ge hb
  · intro a b x y n
    unfold march
    rw [affine_iter r hr]
    have hn : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    rw [Complex.ofReal_div, Complex.ofReal_natCast, Int.cast_zero, zero_mul,
      add_zero, mul_div_cancel₀ _ hn]
