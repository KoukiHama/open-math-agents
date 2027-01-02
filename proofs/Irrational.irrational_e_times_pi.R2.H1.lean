import OMAReductions.R_Irrational_irrational_e_times_pi_R2

theorem OMA.solution : OMA.R_Irrational_irrational_e_times_pi_R2.H1 := by
  intro hind
  rintro ⟨q, hq⟩
  let m : Fin 2 →₀ ℕ := Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1
  let P : MvPolynomial (Fin 2) ℚ :=
    MvPolynomial.monomial m 1 - MvPolynomial.C q
  have hval : MvPolynomial.aeval (![Real.exp 1, Real.pi] : Fin 2 → ℝ) P = 0 := by
    simp only [P, map_sub, MvPolynomial.aeval_monomial, MvPolynomial.aeval_C, map_one, one_mul,
      eq_ratCast]
    have hprod : (Finsupp.prod m fun i k => (![Real.exp 1, Real.pi] : Fin 2 → ℝ) i ^ k) =
        Real.exp 1 * Real.pi := by
      have h0 : m 0 = 1 := by simp [m]
      have h1 : m 1 = 1 := by simp [m]
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, h0, h1]
      simp
    rw [hprod, hq, sub_self]
  have hP0 : P = 0 := (algebraicIndependent_iff.mp hind) P hval
  have hcoeff := congrArg (MvPolynomial.coeff m) hP0
  have hm0 : (0 : Fin 2 →₀ ℕ) ≠ m := by
    intro h
    have := congrArg (fun f => f (0 : Fin 2)) h
    simp [m] at this
  simp [P, MvPolynomial.coeff_monomial, MvPolynomial.coeff_C, hm0] at hcoeff
