import OMAStatements.S_mo_203584

-- Problem: mo-203584 (statement written in this run, statements/mo-203584.lean)
-- Credit: @julianibarz

namespace OMA.Mo203584

open ContinuousLinearMap ComplexStarModule
open scoped InnerProductSpace

-- The Hilbert norm gives the same topology as the ordinary product.
abbrev Pair (H : Type*) := WithLp 2 (H × H)

section Pair

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

noncomputable instance : SMul ℂ (Pair H) :=
  ⟨fun z x => WithLp.toLp 2
    (z.re • x.fst - z.im • x.snd, z.im • x.fst + z.re • x.snd)⟩

lemma pair_smul (z : ℂ) (x : Pair H) :
    z • x = WithLp.toLp 2
      (z.re • x.fst - z.im • x.snd, z.im • x.fst + z.re • x.snd) := rfl

noncomputable instance : Module ℂ (Pair H) where
  one_smul x := by
    apply WithLp.ofLp_injective
    apply Prod.ext <;> simp [pair_smul]
  mul_smul z w x := by
    apply WithLp.ofLp_injective
    apply Prod.ext <;> simp [pair_smul] <;> module
  smul_zero z := by simp [pair_smul]
  smul_add z x y := by
    apply WithLp.ofLp_injective
    apply Prod.ext <;> simp [pair_smul] <;> module
  add_smul z w x := by
    apply WithLp.ofLp_injective
    apply Prod.ext <;> simp [pair_smul] <;> module
  zero_smul x := by simp [pair_smul]

noncomputable def pairInner (x y : Pair H) : ℂ :=
  ⟨⟪x.fst, y.fst⟫_ℝ + ⟪x.snd, y.snd⟫_ℝ, ⟪x.fst, y.snd⟫_ℝ - ⟪x.snd, y.fst⟫_ℝ⟩

noncomputable instance : InnerProductSpace ℂ (Pair H) where
  inner := pairInner
  norm_sq_eq_re_inner x := by
    change ‖x‖ ^ 2 = (pairInner x x).re
    simp [pairInner, WithLp.prod_norm_sq_eq_of_L2]
  conj_inner_symm x y := by
    apply Complex.ext <;> simp [pairInner, real_inner_comm]
  add_left x y z := by
    apply Complex.ext <;> simp [pairInner, inner_add_left] <;> ring
  smul_left x y z := by
    apply Complex.ext <;> simp [pairInner, pair_smul, inner_add_left, inner_sub_left,
      real_inner_smul_left] <;> ring
  norm_smul_le z x := by
    apply le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
    simp only [mul_pow, Complex.sq_norm, Complex.normSq_apply, WithLp.prod_norm_sq_eq_of_L2,
      pair_smul, WithLp.toLp_fst, WithLp.toLp_snd, norm_add_sq_real, norm_sub_sq_real,
      norm_smul, real_inner_smul_left, real_inner_smul_right, Real.norm_eq_abs, sq_abs]
    apply le_of_eq
    ring

lemma pair_I (x : Pair H) :
    Complex.I • x = WithLp.toLp 2 (-x.snd, x.fst) := by
  simp [pair_smul]

end Pair

section Model

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

noncomputable instance : IsScalarTower ℝ ℂ (Pair H) where
  smul_assoc a z x := by
    rw [Complex.real_smul, mul_smul, pair_smul (a : ℂ)]
    simp
    rfl

noncomputable def pairLift (T : H →L[ℝ] H) : Pair H →L[ℂ] Pair H where
  toFun x := WithLp.toLp 2 (T x.fst, T x.snd)
  map_add' x y := WithLp.ofLp_injective 2 (by simp)
  map_smul' z x := by simp [pair_smul]
  cont := by fun_prop

noncomputable def pairIso (u : H ≃ₗᵢ[ℝ] H) : Pair H ≃ₗᵢ[ℂ] Pair H where
  __ := LinearIsometryEquiv.withLpProdCongr 2 u u
  map_smul' := (pairLift (u : H →L[ℝ] H)).map_smul

@[simp] lemma pairIso_apply (u : H ≃ₗᵢ[ℝ] H) (x : Pair H) :
    pairIso u x = WithLp.toLp 2 (u x.fst, u x.snd) := rfl

def complexView (W : Submodule ℝ (H × H))
    (hJ : ∀ p ∈ W, (-p.2, p.1) ∈ W) : Submodule ℂ (Pair H) where
  carrier := {x | WithLp.ofLp x ∈ W}
  zero_mem' := W.zero_mem
  add_mem' := W.add_mem
  smul_mem' z x hx := by
    change (z • x).ofLp ∈ W
    convert W.add_mem (W.smul_mem z.re (x := x.ofLp) hx) (W.smul_mem z.im (hJ x.ofLp hx)) using 1
    apply Prod.ext <;> simp [pair_smul, sub_eq_add_neg, add_comm]

variable {G : Type*} [Group G]

lemma irreducible_pair (ρ : G →* (H ≃ₗᵢ[ℝ] H)) :
    (∀ W : Submodule ℝ (H × H), IsClosed (W : Set (H × H)) →
      (∀ p ∈ W, (-p.2, p.1) ∈ W) →
      (∀ g : G, ∀ p ∈ W, (ρ g p.1, ρ g p.2) ∈ W) → W = ⊥ ∨ W = ⊤) ↔
    (∀ W : Submodule ℂ (Pair H), IsClosed (W : Set (Pair H)) →
      (∀ g p, p ∈ W → pairIso (ρ g) p ∈ W) → W = ⊥ ∨ W = ⊤) := by
  constructor
  · intro h W hc hW
    let V : Submodule ℝ (H × H) :=
      (W.restrictScalars ℝ).comap (WithLp.linearEquiv 2 ℝ (H × H)).symm.toLinearMap
    rcases h V (hc.preimage (WithLp.prod_continuous_toLp 2 H H))
      (fun p hp => show WithLp.toLp 2 (-p.2, p.1) ∈ W by
        simpa only [pair_I, WithLp.toLp_fst, WithLp.toLp_snd] using
          W.smul_mem Complex.I (x := .toLp 2 p) hp)
      (fun g p hp => hW g (.toLp 2 p) hp) with hV | hV
    · exact .inl <| (Submodule.eq_bot_iff _).2 fun x hx =>
        WithLp.ofLp_injective 2 ((Submodule.eq_bot_iff _).1 hV x.ofLp hx)
    · exact .inr <| Submodule.eq_top_iff'.2 fun x => Submodule.eq_top_iff'.1 hV x.ofLp
  · intro h W hc hJ hG
    rcases h (complexView W hJ) (hc.preimage (WithLp.prod_continuous_ofLp 2 H H))
      (fun g x hx => hG g _ hx) with hV | hV
    · exact .inl <| (Submodule.eq_bot_iff _).2 fun p hp =>
        WithLp.toLp_injective 2 ((Submodule.eq_bot_iff _).1 hV (.toLp 2 p) hp)
    · exact .inr <| Submodule.eq_top_iff'.2 fun p => Submodule.eq_top_iff'.1 hV (.toLp 2 p)

end Model

lemma selfAdjoint_scalar {E I : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (U : I → E →L[ℂ] E)
    (hirr : ∀ W : Submodule ℂ E, IsClosed (W : Set E) →
      (∀ i x, x ∈ W → U i x ∈ W) → W = ⊥ ∨ W = ⊤)
    (T : E →L[ℂ] E) (hT : IsSelfAdjoint T) (hcomm : ∀ i, Commute T (U i)) :
    ∃ a : ℝ, T = a • ContinuousLinearMap.id ℂ E := by
  -- Opposite spectral cutoffs give nonzero operators whose product vanishes.
  have key : ∀ s ∈ spectrum ℝ T, ∀ t ∈ spectrum ℝ T, ¬ s < t := by
    intro s hs t ht hlt
    let f : ℝ → ℝ := fun x => max 0 (x - (s + t) / 2)
    let g : ℝ → ℝ := fun x => max 0 ((s + t) / 2 - x)
    have hf : Continuous f := by fun_prop
    have hg : Continuous g := by fun_prop
    have hnon (k : ℝ → ℝ) (hk : Continuous k) (x : ℝ) (hx : x ∈ spectrum ℝ T)
        (hkx : 0 < k x) : cfc k T ≠ 0 := fun hz =>
      hkx.ne' (eqOn_of_cfc_eq_cfc (hz.trans (cfc_const_zero ℝ T).symm) hk.continuousOn
        continuousOn_const hT hx)
    have hFG : cfc f T * cfc g T = 0 := by
      rw [← cfc_mul f g T hf.continuousOn hg.continuousOn, ← cfc_const_zero ℝ T]
      apply cfc_congr
      intro x _
      simp [f, g, le_total]
    rcases hirr (cfc f T).ker (cfc f T).isClosed_ker (fun i x (hx : cfc f T x = 0) => by
        change cfc f T (U i x) = 0
        have he := DFunLike.congr_fun ((hcomm i).cfc_real f).eq x
        simpa only [mul_apply_eq_comp, hx, map_zero] using he) with h | h
    · refine hnon g hg s hs (lt_max_of_lt_right (by linarith))
        (ContinuousLinearMap.ext fun x => ?_)
      have hm : cfc g T x ∈ (cfc f T).ker := DFunLike.congr_fun hFG x
      simpa [h] using hm
    · exact hnon f hf t ht (lt_max_of_lt_right (by linarith))
        (ContinuousLinearMap.ext fun x => show x ∈ (cfc f T).ker by simp [h])
  have hsub : (spectrum ℝ T).Subsingleton := fun a ha b hb => by
    by_contra hn
    exact (lt_or_gt_of_ne hn).elim (key a ha b hb) (key b hb a ha)
  obtain ⟨a, ha⟩ : ∃ a : ℝ, spectrum ℝ T ⊆ {a} := by
    rcases hsub.eq_empty_or_singleton with h | ⟨a, h⟩
    exacts [⟨0, by simp [h]⟩, ⟨a, h.le⟩]
  exact ⟨a, by simpa [Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.one_def] using
    CFC.eq_algebraMap_of_spectrum_subset_singleton T a ha hT⟩

section Schur

variable {G E : Type*} [Group G] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E]
  (U : G → E ≃ₗᵢ[ℂ] E)

lemma complex_schur (hinv : ∀ g, U g⁻¹ = (U g).symm) :
    (∀ W : Submodule ℂ E, IsClosed (W : Set E) →
      (∀ g x, x ∈ W → U g x ∈ W) → W = ⊥ ∨ W = ⊤) ↔
    (∀ T : E →L[ℂ] E, (∀ g x, T (U g x) = U g (T x)) →
      ∃ c : ℂ, T = c • ContinuousLinearMap.id ℂ E) := by
  constructor
  · intro hirr T hT
    let A (g : G) : E →L[ℂ] E := U g
    have hcomm (g : G) : Commute T (A g) := ContinuousLinearMap.ext (hT g)
    have hadj (g : G) : Commute (star T) (A g) := by
      have h := (hcomm g⁻¹).star_star
      rwa [show star (A g⁻¹) = A g by
        simp only [A, hinv]
        exact (U g).symm.adjoint_eq_symm] at h
    obtain ⟨a, ha⟩ := selfAdjoint_scalar A hirr (ℜ T : E →L[ℂ] E) (ℜ T).2 fun g => by
      rw [realPart_apply_coe]
      exact ((hcomm g).add_left (hadj g)).smul_left _
    obtain ⟨b, hb⟩ := selfAdjoint_scalar A hirr (ℑ T : E →L[ℂ] E) (ℑ T).2 fun g => by
      rw [imaginaryPart_apply_coe]
      exact (((hcomm g).sub_left (hadj g)).smul_left _).smul_left _
    refine ⟨a + b * Complex.I, ?_⟩
    rw [← realPart_add_I_smul_imaginaryPart T, ha, hb]
    module
  · intro hscalar W hc hW
    let : CompleteSpace W := hc.completeSpace_coe
    have hmap (g : G) : W.map (U g).toLinearEquiv.toLinearMap = W :=
      le_antisymm (Submodule.map_le_iff_le_comap.2 (hW g)) fun x hx =>
        ⟨_, hW g⁻¹ x hx, by simp [hinv]⟩
    obtain ⟨c, hp⟩ := hscalar W.starProjection fun g x => by
      simpa [hmap] using Submodule.starProjection_map_apply (U g) W (U g x)
    by_cases hz : c = 0
    · left
      simpa [hp, hz] using W.range_starProjection.symm
    · exact .inr <| Submodule.eq_top_iff'.2 fun x =>
        (W.smul_mem_iff hz).1 (by simpa [hp] using W.starProjection_apply_mem x)

end Schur

lemma commutant_pair {G H : Type*} [Group G] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (ρ : G →* (H ≃ₗᵢ[ℝ] H)) :
    (∀ T : Pair H →L[ℂ] Pair H, (∀ g x, T (pairIso (ρ g) x) = pairIso (ρ g) (T x)) →
      ∃ c : ℂ, T = c • ContinuousLinearMap.id ℂ (Pair H)) ↔
    (∀ T : H →L[ℝ] H, (∀ g x, T (ρ g x) = ρ g (T x)) →
      ∃ c : ℝ, T = c • ContinuousLinearMap.id ℝ H) := by
  constructor
  · intro h T hT
    obtain ⟨c, hc⟩ := h (pairLift T) fun g x =>
      WithLp.ofLp_injective 2 (Prod.ext (hT g _) (hT g _))
    refine ⟨c.re, ContinuousLinearMap.ext fun x => ?_⟩
    exact (congrArg WithLp.fst (DFunLike.congr_fun hc (.toLp 2 (x, 0)))).trans
      (show _ = c.re • x by simp [pair_smul])
  · intro h T hT
    -- Complex linearity determines the operator from its first column.
    let C : H →L[ℝ] Pair H := (T.restrictScalars ℝ).comp
      ((WithLp.prodContinuousLinearEquiv 2 ℝ H H).symm.toContinuousLinearMap.comp (inl ℝ H H))
    have hcol (g : G) (x : H) : C (ρ g x) = pairIso (ρ g) (C x) := by
      simpa [C] using hT g (.toLp 2 (x, 0))
    obtain ⟨a, ha⟩ := h ((WithLp.fstL 2 ℝ H H).comp C) fun g x => congrArg WithLp.fst (hcol g x)
    obtain ⟨b, hb⟩ := h ((WithLp.sndL 2 ℝ H H).comp C) fun g x => congrArg WithLp.snd (hcol g x)
    have hfirst (x : H) : T (.toLp 2 (x, 0)) = (⟨a, b⟩ : ℂ) • .toLp 2 (x, 0) := by
      apply WithLp.ofLp_injective
      apply Prod.ext <;> simp [pair_smul]
      exacts [DFunLike.congr_fun ha x, DFunLike.congr_fun hb x]
    refine ⟨⟨a, b⟩, ContinuousLinearMap.ext fun p => ?_⟩
    have hp : p = .toLp 2 (p.fst, 0) + Complex.I • .toLp 2 (p.snd, 0) :=
      WithLp.ofLp_injective 2 (by simp [pair_I]; rfl)
    change T p = (⟨a, b⟩ : ℂ) • p
    conv_lhs => rw [hp]
    rw [map_add, map_smul, hfirst, hfirst, smul_comm, ← smul_add, ← hp]

end OMA.Mo203584

theorem OMA.solution : type_of% @OMA.S_mo_203584.main := by
  intro G H _ _ _ _ ρ _
  exact (OMA.Mo203584.irreducible_pair ρ).trans
    ((OMA.Mo203584.complex_schur (fun g => OMA.Mo203584.pairIso (ρ g))
      fun g => by rw [map_inv]; rfl).trans (OMA.Mo203584.commutant_pair ρ))
