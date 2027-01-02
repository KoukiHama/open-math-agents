import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R4_H2_R2_H1_R2
import Mathlib

/-!
# Orbit-Counting Uniformity Lemma (`R1.H2.R1.H2.R4.H2.R2.H1.R2.H2`)

Proves that a uniformly random permutation `π ∈ Equiv.Perm (Fin (2*k))` maps any fixed
`k`-subset `S₀ ⊆ Fin (2*k)` uniformly onto `F = (Finset.Ico 2 (2*k+2)).powersetCard k`.
-/

namespace R1H2R1H2R4H2R2H1R2H2Proof

open Finset

private lemma exists_perm_image {α : Type*} [Fintype α] [DecidableEq α]
    (U V : Finset α) (hcard : U.card = V.card) :
    ∃ σ : Equiv.Perm α, U.image σ = V := by
  have hc : Uᶜ.card = Vᶜ.card := by
    simp [Finset.card_compl, hcard]
  have e1 : ↥U ≃ ↥V := Fintype.equivOfCardEq (by simp only [Fintype.card_coe, hcard])
  have e2 : ↥Uᶜ ≃ ↥Vᶜ := Fintype.equivOfCardEq (by simp only [Fintype.card_coe, hc])
  let f : α → α := fun x =>
    if hx : x ∈ U then (e1 ⟨x, hx⟩).val
    else (e2 ⟨x, Finset.mem_compl.mpr hx⟩).val
  let g : α → α := fun y =>
    if hy : y ∈ V then (e1.symm ⟨y, hy⟩).val
    else (e2.symm ⟨y, Finset.mem_compl.mpr hy⟩).val
  have hfg : Function.LeftInverse g f := by
    intro x
    by_cases hx : x ∈ U
    · simp only [f, dif_pos hx]
      have hmem : (e1 ⟨x, hx⟩).val ∈ V := (e1 ⟨x, hx⟩).prop
      simp only [g, dif_pos hmem, Subtype.coe_eta, Equiv.symm_apply_apply]
    · simp only [f, dif_neg hx]
      have hmem : (e2 ⟨x, Finset.mem_compl.mpr hx⟩).val ∉ V :=
        Finset.mem_compl.mp (e2 ⟨x, Finset.mem_compl.mpr hx⟩).prop
      simp only [g, dif_neg hmem, Subtype.coe_eta, Equiv.symm_apply_apply]
  have hgf : Function.RightInverse g f := by
    intro y
    by_cases hy : y ∈ V
    · simp only [g, dif_pos hy]
      have hmem : (e1.symm ⟨y, hy⟩).val ∈ U := (e1.symm ⟨y, hy⟩).prop
      simp only [f, dif_pos hmem, Subtype.coe_eta, Equiv.apply_symm_apply]
    · simp only [g, dif_neg hy]
      have hmem : (e2.symm ⟨y, Finset.mem_compl.mpr hy⟩).val ∉ U :=
        Finset.mem_compl.mp (e2.symm ⟨y, Finset.mem_compl.mpr hy⟩).prop
      simp only [f, dif_neg hmem, Subtype.coe_eta, Equiv.apply_symm_apply]
  refine ⟨⟨f, g, hfg, hgf⟩, ?_⟩
  ext y
  simp only [Finset.mem_image, Equiv.coe_fn_mk]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simp only [f, dif_pos hx]
    exact (e1 ⟨x, hx⟩).prop
  · intro hy
    refine ⟨(e1.symm ⟨y, hy⟩).val, (e1.symm ⟨y, hy⟩).prop, ?_⟩
    simp only [f, dif_pos (e1.symm ⟨y, hy⟩).prop, Subtype.coe_eta, Equiv.apply_symm_apply]

private lemma fiber_card_eq (k : ℕ) (S₀ : Finset (Fin (2 * k))) (hS₀ : S₀.card = k)
    (T₁ T₂ : Finset ℕ)
    (hT₁ : T₁ ∈ (Finset.Ico 2 (2 * k + 2)).powersetCard k)
    (hT₂ : T₂ ∈ (Finset.Ico 2 (2 * k + 2)).powersetCard k) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin (2 * k)) =>
      S₀.image (fun u => (π u).val + 2) = T₁).card =
    (Finset.univ.filter fun π : Equiv.Perm (Fin (2 * k)) =>
      S₀.image (fun u => (π u).val + 2) = T₂).card := by
  let emb : Fin (2 * k) → ℕ := fun u => u.val + 2
  have hemb_inj : Function.Injective emb := fun a b h => Fin.ext (by dsimp only [emb] at h; omega)
  let U₁ : Finset (Fin (2 * k)) := Finset.univ.filter (fun u => emb u ∈ T₁)
  let U₂ : Finset (Fin (2 * k)) := Finset.univ.filter (fun u => emb u ∈ T₂)
  have hU₁_img : U₁.image emb = T₁ := by
    ext x
    simp only [U₁, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact hu
    · intro hx
      have hxb := Finset.mem_Ico.mp ((Finset.mem_powersetCard.mp hT₁).1 hx)
      exact ⟨⟨x - 2, by omega⟩, by simpa [emb, Nat.sub_add_cancel hxb.1] using hx,
        by dsimp only [emb]; omega⟩
  have hU₂_img : U₂.image emb = T₂ := by
    ext x
    simp only [U₂, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact hu
    · intro hx
      have hxb := Finset.mem_Ico.mp ((Finset.mem_powersetCard.mp hT₂).1 hx)
      exact ⟨⟨x - 2, by omega⟩, by simpa [emb, Nat.sub_add_cancel hxb.1] using hx,
        by dsimp only [emb]; omega⟩
  have hU₁_card : U₁.card = k := by
    rw [← Finset.card_image_of_injective U₁ hemb_inj, hU₁_img]
    exact (Finset.mem_powersetCard.mp hT₁).2
  have hU₂_card : U₂.card = k := by
    rw [← Finset.card_image_of_injective U₂ hemb_inj, hU₂_img]
    exact (Finset.mem_powersetCard.mp hT₂).2
  obtain ⟨σ, hσ⟩ := exists_perm_image U₁ U₂ (hU₁_card.trans hU₂_card.symm)
  refine Finset.card_bij (fun π _ => σ * π) ?_ ?_ ?_
  · intro π hπ
    rw [Finset.mem_filter] at hπ ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have h1 : (S₀.image π).image emb = T₁ := by
      simpa [Finset.image_image, Function.comp_def, emb] using hπ.2
    have h2 : S₀.image π = U₁ := by
      apply Finset.image_injective hemb_inj
      rw [h1, hU₁_img]
    have h3 : S₀.image (σ * π) = U₂ := by
      have : S₀.image (σ * π) = (S₀.image π).image σ := by
        rw [Finset.image_image]; rfl
      rw [this, h2, hσ]
    have h4 : (S₀.image (σ * π)).image emb = T₂ := by rw [h3, hU₂_img]
    simpa [Finset.image_image, Function.comp_def, emb] using h4
  · intro π₁ _ π₂ _ h; exact mul_left_cancel h
  · intro τ hτ
    refine ⟨σ⁻¹ * τ, ?_, mul_inv_cancel_left σ τ⟩
    rw [Finset.mem_filter] at hτ ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have h1 : (S₀.image τ).image emb = T₂ := by
      simpa [Finset.image_image, Function.comp_def, emb] using hτ.2
    have h2 : S₀.image τ = U₂ := by
      apply Finset.image_injective hemb_inj
      rw [h1, hU₂_img]
    have h3 : S₀.image (σ⁻¹ * τ) = U₁ := by
      have : S₀.image (σ⁻¹ * τ) = (S₀.image τ).image (σ⁻¹ : Equiv.Perm (Fin (2 * k))) := by
        rw [Finset.image_image]; rfl
      rw [this, h2, ← hσ, Finset.image_image]
      simp
    have h4 : (S₀.image (σ⁻¹ * τ)).image emb = T₁ := by rw [h3, hU₁_img]
    simpa [Finset.image_image, Function.comp_def, emb] using h4

theorem h2_main : OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R4_H2_R2_H1_R2.H2 := by
  intro k hk F A hAF S₀ hS₀
  let img : Equiv.Perm (Fin (2 * k)) → Finset ℕ := fun π => S₀.image (fun u => (π u).val + 2)
  have himg_mem : ∀ π : Equiv.Perm (Fin (2 * k)), img π ∈ F := by
    intro π
    rw [Finset.mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
      rw [Finset.mem_Ico]; exact ⟨by omega, by have := (π u).isLt; omega⟩
    · rw [Finset.card_image_of_injective _ (fun a b h => π.injective (Fin.ext (by omega))), hS₀]
  have hT₀ : Finset.Ico 2 (k + 2) ∈ F := by
    rw [Finset.mem_powersetCard]; exact ⟨Finset.Ico_subset_Ico_right (by omega), by simp⟩
  let c := (Finset.univ.filter fun π : Equiv.Perm (Fin (2 * k)) => img π = Finset.Ico 2 (k + 2)).card
  have hfib : ∀ T ∈ F, (Finset.univ.filter fun π : Equiv.Perm (Fin (2 * k)) => img π = T).card = c :=
    fun T hT => fiber_card_eq k S₀ hS₀ T (Finset.Ico 2 (k + 2)) hT hT₀
  have hsum_F : F.card * c = Fintype.card (Equiv.Perm (Fin (2 * k))) := by
    have h1 := Finset.card_eq_sum_card_fiberwise (f := img) (s := (Finset.univ : Finset (Equiv.Perm (Fin (2 * k)))))
      (t := F) (fun π _ => himg_mem π)
    rw [Finset.card_univ] at h1
    rw [h1, Finset.sum_congr rfl fun T hT => hfib T hT, Finset.sum_const, smul_eq_mul]
  have hsum_A : (Finset.univ.filter fun π : Equiv.Perm (Fin (2 * k)) => img π ∈ A).card = A.card * c := by
    have h1 := Finset.card_eq_sum_card_fiberwise (f := img)
      (s := Finset.univ.filter fun π : Equiv.Perm (Fin (2 * k)) => img π ∈ A)
      (t := A) (fun π hπ => (Finset.mem_filter.mp hπ).2)
    rw [h1]
    have hcongr : ∀ T ∈ A,
        ((Finset.univ.filter fun π : Equiv.Perm (Fin (2 * k)) => img π ∈ A).filter fun π => img π = T).card = c := by
      intro T hT
      have hfeq : ((Finset.univ.filter fun π : Equiv.Perm (Fin (2 * k)) => img π ∈ A).filter fun π => img π = T) =
          (Finset.univ.filter fun π : Equiv.Perm (Fin (2 * k)) => img π = T) := by
        ext π
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨h.symm ▸ hT, h⟩⟩
      rw [hfeq]
      exact hfib T (hAF hT)
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul]
  change (Finset.univ.filter fun π : Equiv.Perm (Fin (2 * k)) => img π ∈ A).card * F.card =
    Fintype.card (Equiv.Perm (Fin (2 * k))) * A.card
  rw [hsum_A, ← hsum_F]
  ring

end R1H2R1H2R4H2R2H1R2H2Proof

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R4_H2_R2_H1_R2.H2 :=
  R1H2R1H2R4H2R2H1R2H2Proof.h2_main
