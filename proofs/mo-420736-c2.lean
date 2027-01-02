import OMAStatements.S_mo_420736_c2

open OMA.S_mo_420736_c2

private noncomputable def psi (r : ℝ) : ℝ := r ^ 3 * ((2 + r ^ 2) / (1 + r ^ 2))

private noncomputable def psi1 (r : ℝ) : ℝ :=
  r ^ 2 * (3 * r ^ 4 + 7 * r ^ 2 + 6) / (1 + r ^ 2) ^ 2

private noncomputable def psi2 (r : ℝ) : ℝ :=
  2 * r * (3 * r ^ 6 + 9 * r ^ 4 + 8 * r ^ 2 + 6) / (1 + r ^ 2) ^ 3

private lemma hasDerivAt_psi (r : ℝ) : HasDerivAt psi (psi1 r) r := by
  have hden : 1 + r ^ 2 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun t : ℝ => t ^ 3) (3 * r ^ 2) r := by
    simpa using hasDerivAt_pow 3 r
  have hnum : HasDerivAt (fun t : ℝ => 2 + t ^ 2) (2 * r) r := by
    simpa using (hasDerivAt_pow 2 r).const_add (2 : ℝ)
  have hden' : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * r) r := by
    simpa using (hasDerivAt_pow 2 r).const_add (1 : ℝ)
  have hq : HasDerivAt (fun t : ℝ => (2 + t ^ 2) / (1 + t ^ 2))
      ((2 * r * (1 + r ^ 2) - (2 + r ^ 2) * (2 * r)) / (1 + r ^ 2) ^ 2) r :=
    hnum.div hden' hden
  refine (h1.mul hq).congr_deriv ?_
  simp only [psi1]
  field_simp
  ring

private lemma hasDerivAt_psi1 (r : ℝ) : HasDerivAt psi1 (psi2 r) r := by
  have hden : (1 + r ^ 2) ^ 2 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * r) r := by
    simpa using hasDerivAt_pow 2 r
  have h2 : HasDerivAt (fun t : ℝ => 3 * t ^ 4 + 7 * t ^ 2 + 6) (12 * r ^ 3 + 14 * r) r := by
    have ha : HasDerivAt (fun t : ℝ => 3 * t ^ 4) (3 * (4 * r ^ 3)) r :=
      (hasDerivAt_pow 4 r).const_mul 3
    have hb : HasDerivAt (fun t : ℝ => 7 * t ^ 2) (7 * (2 * r)) r := by
      simpa using (hasDerivAt_pow 2 r).const_mul 7
    refine ((ha.add hb).add_const (6 : ℝ)).congr_deriv ?_
    ring
  have hnum : HasDerivAt (fun t : ℝ => t ^ 2 * (3 * t ^ 4 + 7 * t ^ 2 + 6))
      (2 * r * (3 * r ^ 4 + 7 * r ^ 2 + 6) + r ^ 2 * (12 * r ^ 3 + 14 * r)) r :=
    h1.mul h2
  have hden_inner : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * r) r := by
    simpa using (hasDerivAt_pow 2 r).const_add (1 : ℝ)
  have hden' := hden_inner.pow 2
  refine (hnum.div hden' hden).congr_deriv ?_
  simp only [psi2, Pi.pow_apply]
  have hden1 : 1 + r ^ 2 ≠ 0 := by positivity
  field_simp
  ring

private lemma deriv_metricB_r (r θ : ℝ) :
    deriv (fun t => metricB t θ) r = Real.sin θ + psi1 r * Real.sin θ ^ 3 := by
  have h1 : HasDerivAt (fun t => t * Real.sin θ) (Real.sin θ) r := by
    simpa using (hasDerivAt_id r).mul_const (Real.sin θ)
  have h2 : HasDerivAt (fun t => psi t * Real.sin θ ^ 3) (psi1 r * Real.sin θ ^ 3) r :=
    (hasDerivAt_psi r).mul_const (Real.sin θ ^ 3)
  exact (h1.add h2).deriv

private lemma deriv2_metricB_rr (r θ : ℝ) :
    deriv (fun s => deriv (fun t => metricB t θ) s) r = psi2 r * Real.sin θ ^ 3 := by
  have heq : (fun s => deriv (fun t => metricB t θ) s) =
      (fun s => Real.sin θ + psi1 s * Real.sin θ ^ 3) := by
    ext s; exact deriv_metricB_r s θ
  rw [heq]
  have h := ((hasDerivAt_psi1 r).mul_const (Real.sin θ ^ 3)).const_add (Real.sin θ)
  exact h.deriv

private lemma deriv_metricB_t (r θ : ℝ) :
    deriv (fun β => metricB r β) θ =
      r * Real.cos θ + psi r * (3 * Real.sin θ ^ 2 * Real.cos θ) := by
  have h1 : HasDerivAt (fun β => r * Real.sin β) (r * Real.cos θ) θ :=
    (Real.hasDerivAt_sin θ).const_mul r
  have hsin3 := (Real.hasDerivAt_sin θ).pow 3
  have h2 := hsin3.const_mul (psi r)
  refine ((h1.add h2).congr_deriv ?_).deriv
  ring

private lemma deriv2_metricB_tt (r θ : ℝ) :
    deriv (fun α => deriv (fun β => metricB r β) α) θ =
      -(r * Real.sin θ) + psi r * (6 * Real.sin θ * Real.cos θ ^ 2 - 3 * Real.sin θ ^ 3) := by
  have heq : (fun α => deriv (fun β => metricB r β) α) =
      (fun α => r * Real.cos α + psi r * (3 * Real.sin α ^ 2 * Real.cos α)) := by
    ext α; exact deriv_metricB_t r α
  rw [heq]
  have h1 : HasDerivAt (fun α => r * Real.cos α) (-(r * Real.sin θ)) θ := by
    simpa [mul_neg] using (Real.hasDerivAt_cos θ).const_mul r
  have hsin2 := ((Real.hasDerivAt_sin θ).pow 2).const_mul 3
  have hprod := hsin2.mul (Real.hasDerivAt_cos θ)
  refine ((h1.add (hprod.const_mul (psi r))).congr_deriv ?_).deriv
  simp only [Pi.pow_apply]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_420736_c2.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f hf hf0 hdf0 hfpos hkrad
    have hderiv_c1 : ContDiff ℝ 1 (deriv f) :=
      contDiffOn_univ.mp ((contDiffOn_univ.mpr hf).deriv_of_isOpen isOpen_univ (by norm_num))
    have hderiv_cont : Continuous (deriv f) := hderiv_c1.continuous
    have hderiv_diff : Differentiable ℝ (deriv f) := hderiv_c1.differentiable (by norm_num)
    have hf''_nn : ∀ r : ℝ, 0 < r → 0 ≤ deriv (deriv f) r := by
      intro r hr
      have h1 := hkrad r hr
      have hpos := hfpos r hr
      have h2 := mul_nonpos_of_nonpos_of_nonneg h1 hpos.le
      rw [div_mul_cancel₀ _ hpos.ne'] at h2
      linarith
    have hmono : MonotoneOn (deriv f) (Set.Ici (0 : ℝ)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hderiv_cont.continuousOn
        hderiv_diff.differentiableOn ?_
      intro x hx
      rw [interior_Ici] at hx
      exact hf''_nn x hx
    have hge1 : ∀ r : ℝ, 0 ≤ r → 1 ≤ deriv f r := by
      intro r hr
      rw [← hdf0]
      exact hmono (le_refl (0 : ℝ)) hr hr
    refine ⟨hge1, ?_⟩
    intro r hr
    have h1 := hge1 r hr.le
    have hnum : 1 - deriv f r ^ 2 ≤ 0 := by nlinarith
    exact div_nonpos_of_nonpos_of_nonneg hnum (sq_nonneg _)
  · intro r θ
    have hden : 0 < 1 + r ^ 2 := by positivity
    have h1 : 0 ≤ (2 + r ^ 2) / (1 + r ^ 2) := by positivity
    have h2 : metricB r θ ^ 2 - (r * Real.sin θ) ^ 2 =
        r ^ 4 * Real.sin θ ^ 4 * ((2 + r ^ 2) / (1 + r ^ 2)) *
          (2 + r ^ 2 * Real.sin θ ^ 2 * ((2 + r ^ 2) / (1 + r ^ 2))) := by
      simp only [metricB]
      ring
    rw [h2]
    positivity
  · intro r θ u v hr hsin huv
    have hBpos : 0 < metricB r θ := by
      simp only [metricB]
      positivity
    have hpsi2 : 0 ≤ psi2 r := by
      simp only [psi2]
      positivity
    refine ⟨hBpos, ?_⟩
    simp only [radialK, deriv2_metricB_rr]
    have hden : 0 ≤ u ^ 2 * r ^ 2 + v ^ 2 * metricB r θ ^ 2 := by positivity
    have hnum : -(v ^ 2 * metricB r θ * (psi2 r * Real.sin θ ^ 3)) ≤ 0 := by
      have : 0 ≤ v ^ 2 * metricB r θ * (psi2 r * Real.sin θ ^ 3) := by positivity
      linarith
    exact div_nonpos_of_nonpos_of_nonneg hnum hden
  · intro r hr
    have hEq : tangentialK r (Real.pi / 2) =
        2 * r ^ 2 / ((r ^ 2 + 1) * (r ^ 4 + 3 * r ^ 2 + 1)) := by
      rw [tangentialK, deriv2_metricB_tt, deriv_metricB_r]
      simp only [metricB, psi, psi1, Real.sin_pi_div_two, Real.cos_pi_div_two]
      have h1 : 1 + r ^ 2 ≠ 0 := by positivity
      have h2 : r ^ 2 + 1 ≠ 0 := by positivity
      have h3 : r ^ 4 + 3 * r ^ 2 + 1 ≠ 0 := by positivity
      have h4 : r ≠ 0 := hr.ne'
      have h5 : r * 1 + r ^ 3 * ((2 + r ^ 2) / (1 + r ^ 2)) * 1 ^ 3 ≠ 0 := by positivity
      field_simp
      ring
    refine ⟨hEq, ?_⟩
    rw [hEq]
    positivity
