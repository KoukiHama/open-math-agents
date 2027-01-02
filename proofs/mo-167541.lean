import OMAStatements.S_mo_167541
import Mathlib

section
open OMA.S_mo_167541 ComplexConjugate

theorem OMA.W227.contTube : Continuous tube := by
  unfold tube
  fun_prop

theorem OMA.W227.unitaryStar (u : unitary C(X, Mat)) (x : X) : star (u.1 x) * u.1 x = 1 :=
  congrArg (· x) (Unitary.coe_star_mul_self u)

theorem OMA.W227.noSection (s1 s2 : X → ℂ) (h1c : Continuous s1) (h2c : Continuous s2)
    (hnz : ∀ x, s1 x ≠ 0 ∨ s2 x ≠ 0) (e1 : ∀ x : X, conj x.1.2 * s2 x = (1 - x.1.1) * s1 x)
    (e2 : ∀ x : X, x.1.2 * s1 x = x.1.1 * s2 x) : False := by
  let pt (r : unitInterval) (θ : ℝ) : X := Set.rangeFactorization tube (r, Circle.exp θ)
  have ptc : Continuous fun p : unitInterval × ℝ => pt p.1 p.2 :=
    contTube.rangeFactorization.comp (by fun_prop)
  let h (r : unitInterval) (θ : ℝ) : ℂ := Complex.exp (θ * Complex.I) * s1 (pt r θ) + s2 (pt r θ)
  have hne : ∀ r θ, h r θ ≠ 0 := by
    intro r θ h0
    change _ + _ = 0 at h0
    have x1 : s1 (pt r θ) = 0 := by
      have key : (Real.sqrt (r * (1 - r)) + r : ℂ) * (Complex.exp (θ * Complex.I) * s1 (pt r θ)) = 0 := by
        have := e2 (pt r θ)
        change (Real.sqrt (r * (1 - r)) * Complex.exp (θ * Complex.I)) * _ = (r : ℂ) * _ at this
        linear_combination this + (r : ℂ) * h0
      rcases mul_eq_zero.1 key with k | k
      · have : Real.sqrt (r * (1 - r)) + (r : ℝ) = 0 := by exact_mod_cast k
        have hr : (r : ℝ) = 0 := by linarith [Real.sqrt_nonneg (r * (1 - r) : ℝ), r.2.1]
        have := e1 (pt r θ)
        simp [pt, tube, hr] at this
        exact this.symm
      · simpa using k
    exact (hnz (pt r θ)).elim (· x1) (· (by simpa [x1] using h0))
  have p0 (θ) : pt 0 θ = pt 0 0 := Subtype.ext (by simp [pt, tube])
  have p1 (θ) : pt 1 θ = pt 1 0 := Subtype.ext (by simp [pt, tube])
  have z0 : s1 (pt 0 0) = 0 := by
    simpa [show (pt 0 0).1 = 0 by simp [pt, tube]] using (e1 (pt 0 0)).symm
  have z1 : s2 (pt 1 0) = 0 := by
    simpa [show (pt 1 0).1 = (1, 0) by simp [pt, tube]] using (e2 (pt 1 0)).symm
  have cov := Complex.isCoveringMap_exp
  let H : C(unitInterval × ℝ, {z : ℂ // z ≠ 0}) :=
    ⟨fun p => ⟨h p.1 p.2, hne _ _⟩, by dsimp only [h]; fun_prop⟩
  let f : C(ℝ, ℂ) := .const _ (Complex.log (h 0 0))
  have H0 : ∀ θ, H (0, θ) = ⟨_, Complex.exp_ne_zero (f θ)⟩ := fun θ => Subtype.ext (by
    show h 0 θ = Complex.exp (Complex.log (h 0 0))
    rw [Complex.exp_log (hne 0 0)]
    simp [h, p0 θ, z0])
  let L := cov.liftHomotopy H f H0
  have eL (r θ) : Complex.exp (L (r, θ)) = h r θ :=
    congrArg Subtype.val (congrFun (cov.liftHomotopy_lifts H f H0) (r, θ))
  have L0 (θ) : L (0, θ) = f θ := cov.liftHomotopy_zero ..
  have w0 := cov.eq_of_comp_eq (g₁ := fun r => L (r, 2 * Real.pi)) (g₂ := fun r => L (r, 0))
    (by fun_prop) (by fun_prop) (funext fun r => Subtype.ext (by simp [eL, h, pt])) 0 (by simp [L0, f])
  have w1 := cov.eq_of_comp_eq (g₁ := fun θ : ℝ => L (1, θ)) (g₂ := fun θ : ℝ => L (1, 0) + θ * Complex.I)
    (by fun_prop) (by fun_prop)
    (funext fun θ => Subtype.ext (by simp [Complex.exp_add, eL, h, p1 θ, z1, mul_comm])) 0 (by simp)
  have := (congrFun w1 (2 * Real.pi)).symm.trans (congrFun w0 1)
  simp [Real.pi_ne_zero, Complex.I_ne_zero] at this

theorem OMA.W227.conjST {r p q : C(X, Mat)} (h1 : ConjEq r p) (h2 : ConjEq r q) : ConjEq p q := by
  obtain ⟨u, rfl⟩ := h1
  obtain ⟨v, rfl⟩ := h2
  refine ⟨v * star u, ?_⟩
  have h (a) : star u.1 * (u.1 * a) = a := by rw [← mul_assoc, Unitary.coe_star_mul_self, one_mul]
  simp [mul_assoc, h]

noncomputable def OMA.W227.Pm : C(X, Mat) :=
  ⟨fun x => !![(x.1.1 : ℂ), conj x.1.2; x.1.2, 1 - x.1.1], by fun_prop⟩

theorem OMA.W227.Pm_proj : IsStarProjection Pm := by
  have h (x : X) : conj x.1.2 * x.1.2 = x.1.1 * (1 - x.1.1) := by
    obtain ⟨⟨r, z⟩, hx⟩ := x.2
    rw [← hx, ← Complex.normSq_eq_conj_mul_self]
    simp [tube, Real.mul_self_sqrt (mul_nonneg r.2.1 (sub_nonneg.2 r.2.2))]
  constructor <;> refine ContinuousMap.ext fun x => ?_ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Pm, Matrix.mul_apply] <;> first | linear_combination h x | ring

noncomputable def OMA.W227.Em : Mat := !![1, 0; 0, 0]

theorem OMA.W227.Em_proj : IsStarProjection Em := by
  constructor <;> change _ = _ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [Em, Matrix.mul_apply]

theorem OMA.W227.matClasses : AtMostClasses Mat 3 := by
  refine ⟨![0, 1, Em], fun i => ?_, fun p hp => ?_⟩
  · fin_cases i
    exacts [.zero _, .one _, Em_proj]
  · have hA : p.IsHermitian := hp.isSelfAdjoint
    have h01 (i) : hA.eigenvalues i = 0 ∨ hA.eigenvalues i = 1 := by
      simpa using hp.isIdempotentElem.spectrum_subset ℝ (hA.eigenvalues_mem_spectrum_real i)
    obtain ⟨i, V, e⟩ : ∃ i, ∃ V : unitary Mat, Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) =
        (V : Mat) * ![0, 1, Em] i * star (V : Mat) := by
      let S : unitary Mat := ⟨!![0, 1; 1, 0], Matrix.mem_unitaryGroup_iff.2
        (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply])⟩
      rw [Matrix.diagonal_fin_two]
      rcases h01 0 with h0 | h0 <;> rcases h01 1 with h1 | h1 <;>
        [refine ⟨0, 1, ?_⟩; refine ⟨2, S, ?_⟩; refine ⟨2, 1, ?_⟩; refine ⟨1, 1, ?_⟩] <;>
        ext i j <;> fin_cases i <;> fin_cases j <;> simp [h0, h1, Em, S, Matrix.mul_apply]
    have hs := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, e] at hs
    exact ⟨i, hA.eigenvectorUnitary * V, hs.trans (by simp [mul_assoc])⟩

theorem OMA.W227.scalarClasses [ConnectedSpace X] : AtMostClasses C(X, ℂ) 2 := by
  refine ⟨![0, 1], fun i => ?_, fun p hp => ?_⟩
  · fin_cases i
    exacts [.zero _, .one _]
  · have h01 (x) : p x = 0 ∨ p x = 1 :=
      IsIdempotentElem.iff_eq_zero_or_one.1 (DFunLike.congr_fun hp.isIdempotentElem x)
    obtain ⟨x0⟩ : Nonempty X := inferInstance
    have hc (x) : p x = p x0 := isPreconnected_univ.constant_of_mapsTo (Set.toFinite {(0 : ℂ), 1}).isDiscrete
      p.continuous.continuousOn (fun y _ => h01 y) trivial trivial
    rcases h01 x0 with h | h
    exacts [⟨0, 1, by ext x; simp [hc x, h]⟩, ⟨1, 1, by ext x; simp [hc x, h]⟩]

theorem OMA.W227.notConjEP : ¬ ConjEq (ContinuousMap.const X Em) Pm := by
  rintro ⟨u, hu⟩
  have key (x : X) : Pm x * u.1 x = u.1 x * Em := by
    have : Pm * u.1 = u.1 * ContinuousMap.const X Em := by
      rw [hu, mul_assoc, Unitary.coe_star_mul_self, mul_one]
    exact congrArg (· x) this
  refine noSection (u.1 · 0 0) (u.1 · 1 0) (by fun_prop) (by fun_prop) (fun x => ?_) (fun x => ?_) (fun x => ?_)
  · by_contra! h
    simpa [Matrix.mul_apply, h] using congrFun₂ (unitaryStar u x) 0 0
  · have := congrFun₂ (key x) 0 0
    simp [Pm, Em, Matrix.mul_apply] at this
    linear_combination this
  · have := congrFun₂ (key x) 1 0
    simp [Pm, Em, Matrix.mul_apply] at this
    linear_combination this

theorem OMA.solution : type_of% @OMA.S_mo_167541.main := by
  have hcomp : CompactSpace X := isCompact_iff_compactSpace.1 (isCompact_range OMA.W227.contTube)
  have hconn : ConnectedSpace X := isConnected_iff_connectedSpace.1 (isConnected_range OMA.W227.contTube)
  refine ⟨inferInstance, hcomp, hconn, OMA.W227.scalarClasses, OMA.W227.matClasses, fun ⟨reps, _, h⟩ => ?_⟩
  let c : Fin 4 → C(X, Mat) := ![0, 1, .const X OMA.W227.Em, OMA.W227.Pm]
  have hc (j) : IsStarProjection (c j) := by
    fin_cases j
    exacts [.zero _, .one _, ⟨ContinuousMap.ext fun _ => OMA.W227.Em_proj.1,
      ContinuousMap.ext fun _ => OMA.W227.Em_proj.2⟩, OMA.W227.Pm_proj]
  choose f hf using fun j => h (c j) (hc j)
  obtain ⟨x⟩ := hconn.toNonempty
  have tr (j) : (c j x).trace = (reps (f j) x).trace := by
    obtain ⟨u, hu⟩ := hf j
    rw [hu]
    show (u.1 x * reps (f j) x * star (u.1 x)).trace = _
    rw [Matrix.trace_mul_cycle, OMA.W227.unitaryStar, one_mul]
  have inj : Function.Injective f := fun j k e => by
    have t := (tr j).trans (e ▸ (tr k).symm)
    have h23 : f 2 ≠ f 3 := fun e => OMA.W227.notConjEP (OMA.W227.conjST (hf 2) (e ▸ hf 3))
    fin_cases j <;> fin_cases k <;> first
      | rfl
      | exact (h23 e).elim
      | exact (h23 e.symm).elim
      | simp [c, OMA.W227.Pm, OMA.W227.Em] at t
  simpa using Fintype.card_le_of_injective f inj

end
