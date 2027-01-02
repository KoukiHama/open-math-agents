-- Credit: @CainMinami
import OMAReductions.R_atoms_bind_at_most_one_extra_electron_R2

open BigOperators MeasureTheory
open OMA.S_atoms_bind_at_most_one_extra_electron

section ScalingHelpers

private lemma coulomb_zero_scale {N M : ℕ} (Z : Fin M → ℝ) (x : Fin N → E3)
    {t : ℝ} (ht : 0 < t) :
    coulomb Z (fun _ => 0) x = t * coulomb Z (fun _ => 0) (t • x) := by
  have hdist : ∀ u v : E3, dist (t • u) (t • v) = t * dist u v := by
    intro u v
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  have hdiv : ∀ a d : ℝ, t * (a / (t * d)) = a / d := by
    intro a d
    rw [div_mul_eq_div_div_swap, mul_div_cancel₀ _ ht.ne']
  unfold coulomb
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have h0 : dist ((t • x) i) (0 : E3) = t * dist (x i) 0 := by
      simpa [smul_zero] using hdist (x i) 0
    rw [h0, mul_neg, hdiv]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · have hij : dist ((t • x) i) ((t • x) j) = t * dist (x i) (x j) := hdist (x i) (x j)
      rw [hij, hdiv]
    · simp

private lemma integral_smul_eq {N : ℕ} {t : ℝ} (ht : 0 < t) (f : (Fin N → E3) → ℝ) :
    ∫ x, f (t • x) = |t ^ Module.finrank ℝ (Fin N → E3)|⁻¹ * ∫ x, f x := by
  simpa [smul_eq_mul, abs_pow, abs_of_pos ht] using
    MeasureTheory.Measure.integral_comp_smul (volume : Measure (Fin N → E3)) f t

end ScalingHelpers

theorem OMA.solution : OMA.R_atoms_bind_at_most_one_extra_electron_R2.H1 := by
  intro Z N _ _ A T V ψ hψ t ht
  obtain ⟨hAdm, hNorm⟩ := hψ
  let φ : (Fin N → Fin 2) → (Fin N → E3) → ℂ := fun s x => ψ s (t • x)
  let c : ℝ := |t ^ Module.finrank ℝ (Fin N → E3)|⁻¹
  have hc : 0 < c := by positivity
  have hAdmφ : Admissible φ := by
    refine ⟨fun s => ⟨?_, ?_⟩, fun σ s x => ?_⟩
    · exact (hAdm.1 s).1.comp (contDiff_id.const_smul t)
    · exact (hAdm.1 s).2.comp_homeomorph (Homeomorph.smulOfNeZero t ht.ne')
    · exact hAdm.2 σ s (t • x)
  have hNormEq : normSq φ = c * normSq ψ := by
    unfold normSq
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    exact integral_smul_eq ht (fun x => ‖ψ s x‖ ^ 2)
  have hNormφ : normSq φ ≠ 0 := by
    rw [hNormEq]
    exact mul_ne_zero hc.ne' hNorm
  have hKinEq : kinetic φ = c * (t ^ 2 * kinetic ψ) := by
    unfold kinetic
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hdiff : Differentiable ℝ (ψ s) := (hAdm.1 s).1.differentiable (by simp)
    have hfderiv : ∀ x v,
        fderiv ℝ (φ s) x v = t • fderiv ℝ (ψ s) (t • x) v := by
      intro x v
      have h1 : HasFDerivAt (ψ s) (fderiv ℝ (ψ s) (t • x)) (t • x) :=
        (hdiff (t • x)).hasFDerivAt
      have h2 : HasFDerivAt (fun y : Fin N → E3 => t • y)
          (t • ContinuousLinearMap.id ℝ (Fin N → E3)) x := by
        simpa using (t • ContinuousLinearMap.id ℝ (Fin N → E3)).hasFDerivAt (x := x)
      have h3 : HasFDerivAt (φ s)
          ((fderiv ℝ (ψ s) (t • x)).comp (t • ContinuousLinearMap.id ℝ (Fin N → E3))) x :=
        h1.comp x h2
      rw [h3.fderiv]
      simp
    have hfun : (fun x : Fin N → E3 =>
        (1 / 2 : ℝ) * ∑ i, ∑ a : Fin 3,
          ‖fderiv ℝ (φ s) x (Pi.single i (EuclideanSpace.single a (1 : ℝ)))‖ ^ 2) =
        (fun x : Fin N → E3 =>
          t ^ 2 * ((1 / 2 : ℝ) * ∑ i, ∑ a : Fin 3,
            ‖fderiv ℝ (ψ s) (t • x) (Pi.single i (EuclideanSpace.single a (1 : ℝ)))‖ ^ 2)) := by
      funext x
      simp_rw [hfderiv, norm_smul, Real.norm_eq_abs, abs_of_pos ht, mul_pow,
        ← Finset.mul_sum]
      ring
    rw [hfun, integral_const_mul,
      integral_smul_eq ht (fun x => (1 / 2 : ℝ) * ∑ i, ∑ a : Fin 3,
        ‖fderiv ℝ (ψ s) x (Pi.single i (EuclideanSpace.single a (1 : ℝ)))‖ ^ 2)]
    ring
  have hPotEq :
      potential (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) φ =
      c * (t * potential (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) ψ) := by
    unfold potential
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hfun : (fun x : Fin N → E3 =>
        coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x * ‖φ s x‖ ^ 2) =
        (fun x : Fin N → E3 =>
          t * (coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) (t • x) * ‖ψ s (t • x)‖ ^ 2)) := by
      funext x
      change coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x * ‖ψ s (t • x)‖ ^ 2 = _
      rw [coulomb_zero_scale (fun _ : Fin 1 => (Z : ℝ)) x ht, mul_assoc]
    rw [hfun, integral_const_mul,
      integral_smul_eq ht (fun x =>
        coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x * ‖ψ s x‖ ^ 2)]
    ring
  refine ⟨φ, ⟨hAdmφ, hNormφ⟩, ?_⟩
  change kinetic φ / normSq φ +
      potential (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) φ / normSq φ =
    t ^ 2 * (kinetic ψ / normSq ψ) +
      t * (potential (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) ψ / normSq ψ)
  rw [hKinEq, hPotEq, hNormEq]
  have hc0 : c ≠ 0 := hc.ne'
  field_simp [hc0, hNorm]
