import OMAStatements.S_mo_467112

section

open scoped ContDiff RealInnerProductSpace Topology
open Filter

namespace OMA.S_mo_467112

private lemma deriv_zero {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {φ : E → ℝ} {φ' : E →L[ℝ] ℝ} {g : E → G}
    {g' : E →L[ℝ] G} {x v : E} (hs : HasStrictFDerivAt φ φ' x) (hreg : φ' ≠ 0) (hv : φ' v = 0)
    (hg : HasFDerivAt g g' x) (h0 : ∀ᶠ y in 𝓝 x, φ y = φ x → g y = 0) : g' v = 0 := by
  have hr : φ'.range = ⊤ := Module.Dual.range_eq_top_of_ne_zero (mod_cast hreg)
  have ht := hs.tendsto_implicitFunction hr (g₁ := fun _ => φ x) tendsto_const_nhds tendsto_id
  rw [← hs.implicitFunction_apply_image hr] at hg
  have h := (hg.comp 0 (hs.to_implicitFunction hr).hasFDerivAt).unique
    ((hasFDerivAt_const (0 : G) _).congr_of_eventuallyEq (by
      filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
        (hs.map_implicitFunction_eq hr), ht.eventually h0] with t a b
      exact b a))
  exact congr($h ⟨v, hv⟩)

end OMA.S_mo_467112

open OMA.S_mo_467112 in
theorem OMA.solution : type_of% @OMA.S_mo_467112.main := by
  intro n _ U hU φ hφ M _ _ hreg k lam m _ _ _ _ i X Y hX hY hXE hYE x hxM
  by_cases h : X x = 0 ∧ Y x = 0
  · simp [lieBracket, h.1, h.2]
  obtain ⟨V, hV, hVE, hVx⟩ : ∃ V, ContDiffOn ℝ ∞ V U ∧
      (∀ y ∈ M, V y ∈ eigenspace φ (lam i y) y) ∧ V x ≠ 0 :=
    (not_and_or.1 h).elim (⟨X, hX, hXE, ·⟩) (⟨Y, hY, hYE, ·⟩)
  have hUx := hU.mem_nhds hxM.1
  have hd : ∀ {W : type_of% X}, ContDiffOn ℝ ∞ W U → HasFDerivAt W (fderiv ℝ W x) x := fun h =>
    ((h.contDiffAt hUx).differentiableAt (by simp)).hasFDerivAt
  have hφx := hφ.contDiffAt hUx
  have hs := hφx.hasStrictFDerivAt (by simp)
  have hDφ : ContDiffAt ℝ ∞ (fderiv ℝ φ) x := hφx.fderiv_right le_rfl
  have hg : ContDiffAt ℝ ∞ (grad φ) x :=
    (InnerProductSpace.toDual ℝ _).symm.contDiff.contDiffAt.comp x hDφ
  have hg0 : grad φ x ≠ 0 := by simpa [grad] using hreg x hxM
  have hc := (hg.norm ℝ hg0).inv (norm_ne_zero_iff.2 hg0)
  have hN : ContDiffAt ℝ ∞ (unitNormal φ) x := hc.smul hg
  have h2 : minSmoothness ℝ 2 ≤ ∞ := by simp [ENat.LEInfty.out]
  have hsym := hφx.isSymmSndFDerivAt h2
  have hS : ∀ a, ∀ b ∈ tangentSpace φ x,
      ⟪shapeOp φ x a, b⟫ = -(‖grad φ x‖⁻¹ * fderiv ℝ (fderiv ℝ φ) x a b) := by
    intro a b hb
    have h0 : ⟪grad φ x, b⟫ = 0 := InnerProductSpace.toDual_symm_apply.trans hb
    have hdg : ⟪fderiv ℝ (grad φ) x a, b⟫ = fderiv ℝ (fderiv ℝ φ) x a b := by
      rw [show grad φ = (InnerProductSpace.toDual ℝ _).symm ∘ fderiv ℝ φ from rfl,
        LinearIsometryEquiv.comp_fderiv]
      exact InnerProductSpace.toDual_symm_apply
    simp [shapeOp, show unitNormal φ = (fun y => ‖grad φ y‖)⁻¹ • grad φ from rfl,
      fderiv_smul (hc.differentiableAt (by simp)) (hg.differentiableAt (by simp)),
      inner_add_left, real_inner_smul_left, h0, hdg]
  have hT : ∀ Z W : type_of% X, ContDiffOn ℝ ∞ W U → (∀ y ∈ M, W y ∈ eigenspace φ (lam i y) y) →
      Z x ∈ tangentSpace φ x →
      fderiv ℝ φ x (fderiv ℝ W x (Z x)) + fderiv ℝ (fderiv ℝ φ) x (Z x) (W x) = 0 :=
    fun Z W hWs hW hZ =>
      (deriv_zero hs (hreg x hxM) hZ ((hDφ.differentiableAt (by simp)).hasFDerivAt.clm_apply (hd hWs))
        (by
          filter_upwards [hUx] with y a b
          exact (hW y ⟨a, b.trans hxM.2⟩).1) :)
  have hDN := ((hN.fderiv_right (m := ∞) le_rfl).differentiableAt (by simp)).hasFDerivAt
  let μ := fun y => ⟪shapeOp φ y (V y), V y⟫ * ⟪V y, V y⟫⁻¹
  have hμ : DifferentiableAt ℝ μ x :=
    ((hDN.clm_apply (hd hV)).neg.differentiableAt.inner ℝ (hd hV).differentiableAt).mul
      (((hd hV).differentiableAt.inner ℝ (hd hV).differentiableAt).inv (inner_self_ne_zero.2 hVx))
  have hμeq : ∀ᶠ y in 𝓝 x, y ∈ M → μ y = lam i y := by
    filter_upwards [(hd hV).continuousAt.eventually_ne hVx] with y h a
    simp [μ, show shapeOp φ y (V y) = lam i y • V y from sub_eq_zero.1 (hVE y a).2,
      real_inner_smul_left, h]
  have hE : ∀ Z W : type_of% X, ContDiffOn ℝ ∞ W U → (∀ y ∈ M, W y ∈ eigenspace φ (lam i y) y) →
      Z x ∈ tangentSpace φ x →
      -(fderiv ℝ (unitNormal φ) x (fderiv ℝ W x (Z x))
          + fderiv ℝ (fderiv ℝ (unitNormal φ)) x (Z x) (W x))
        - (μ x • fderiv ℝ W x (Z x) + fderiv ℝ μ x (Z x) • W x) = 0 :=
    fun Z W hWs hW hZ =>
      (deriv_zero hs (hreg x hxM) hZ
        ((hDN.clm_apply (hd hWs)).neg.sub (hμ.hasFDerivAt.smul (hd hWs))) (by
          filter_upwards [hUx, hμeq] with y a c b
          have hy : y ∈ M := ⟨a, b.trans hxM.2⟩
          show -(fderiv ℝ (unitNormal φ) y (W y)) - μ y • W y = 0
          rw [c hy]
          exact (hW y hy).2) :)
  have hXT := (hXE x hxM).1
  have hYT := (hYE x hxM).1
  have eY := hE X Y hY hYE hXT
  have eX := hE Y X hX hXE hYT
  have hZT : lieBracket X Y x ∈ tangentSpace φ x := by
    show fderiv ℝ φ x (_ - _) = 0
    rw [map_sub]
    linarith [hT X Y hY hYE hXT, hT Y X hX hXE hYT, hsym (X x) (Y x)]
  have hW : shapeOp φ x (lieBracket X Y x) - lam i x • lieBracket X Y x
      ∈ eigenspace φ (lam i x) x := by
    rw [show shapeOp φ x (lieBracket X Y x) - lam i x • lieBracket X Y x
        = fderiv ℝ μ x (X x) • Y x - fderiv ℝ μ x (Y x) • X x by
      rw [hN.isSymmSndFDerivAt h2 (X x)] at eY
      simp only [shapeOp, lieBracket, map_sub, ← hμeq.self_of_nhds hxM]
      linear_combination (norm := module) eY - eX]
    exact sub_mem (Submodule.smul_mem _ _ (hYE x hxM)) (Submodule.smul_mem _ _ (hXE x hxM))
  refine ⟨hZT, show shapeOp φ x _ - lam i x • lieBracket X Y x = 0 from (inner_self_eq_zero (𝕜 := ℝ)).1 ?_⟩
  rw [inner_sub_left, hS _ _ hW.1, hsym (lieBracket X Y x), ← hS _ _ hZT,
    (sub_eq_zero.1 hW.2 : shapeOp φ x _ = _)]
  simp [real_inner_smul_left, real_inner_smul_right, real_inner_comm]

end
