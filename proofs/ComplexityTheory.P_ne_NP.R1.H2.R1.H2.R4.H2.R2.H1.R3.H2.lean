import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R4_H2_R2_H1_R3
import Mathlib

/-!
# Adleman (1978) Probabilistic Covering Lemma (`R1.H2.R1.H2.R4.H2.R2.H1.R3.H2`)

Proves that any majority subset `A ⊆ (Finset.Ico 2 (2*k+2)).powersetCard k` (`F.card < 2 * A.card`)
is hit by at least one of `2 * k` fixed permutations `adv : Fin (2 * k) → Equiv.Perm (Fin (2 * k))`
for every `k`-subset `S₀ ⊆ Fin (2 * k)`.
-/

namespace R1H2R1H2R4H2R2H1R3H2Proof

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
      have : S₀.image (σ * π) = (S₀.image π).image σ := by rw [Finset.image_image]; rfl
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

private lemma orbit_count (k : ℕ) (hk : 2 ≤ k) (A : Finset (Finset ℕ))
    (hAF : A ⊆ (Finset.Ico 2 (2 * k + 2)).powersetCard k)
    (S₀ : Finset (Fin (2 * k))) (hS₀ : S₀.card = k) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin (2 * k)) =>
      S₀.image (fun u => (π u).val + 2) ∈ A).card *
      ((Finset.Ico 2 (2 * k + 2)).powersetCard k).card =
      Fintype.card (Equiv.Perm (Fin (2 * k))) * A.card := by
  let F := (Finset.Ico 2 (2 * k + 2)).powersetCard k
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

theorem h2_main : OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R4_H2_R2_H1_R3.H2 := by
  intro k hk F A hAF hMaj
  let G := Equiv.Perm (Fin (2 * k))
  let P := Fintype.card G
  have hP_pos : 0 < P := Fintype.card_pos
  have hF_pos : 0 < F.card := by
    have : Finset.Ico 2 (k + 2) ∈ F := by
      rw [Finset.mem_powersetCard]; exact ⟨Finset.Ico_subset_Ico_right (by omega), by simp⟩
    exact Finset.card_pos.mpr ⟨_, this⟩
  let KSets : Finset (Finset (Fin (2 * k))) := (Finset.univ : Finset (Fin (2 * k))).powersetCard k
  let Miss : Finset (Fin (2 * k)) → Finset G := fun S₀ =>
    Finset.univ.filter fun π : G => S₀.image (fun u => (π u).val + 2) ∉ A
  let Bad : Finset (Fin (2 * k)) → Finset (Fin (2 * k) → G) := fun S₀ =>
    Fintype.piFinset (fun _ : Fin (2 * k) => Miss S₀)
  let AllBad : Finset (Fin (2 * k) → G) := KSets.biUnion Bad
  have hMiss_lt : ∀ S₀ ∈ KSets, 2 * (Miss S₀).card < P := by
    intro S₀ hS₀
    have hcard := (Finset.mem_powersetCard.mp hS₀).2
    let Hit := Finset.univ.filter fun π : G => S₀.image (fun u => (π u).val + 2) ∈ A
    have hpart : Hit.card + (Miss S₀).card = P := by
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset G))
        (p := fun π : G => S₀.image (fun u => (π u).val + 2) ∈ A)
      simpa [Hit, Miss, P] using h
    have horb := orbit_count k hk A hAF S₀ hcard
    have hmul : P * F.card < 2 * Hit.card * F.card := by
      rw [mul_assoc, horb]
      have : P * F.card < P * (2 * A.card) := Nat.mul_lt_mul_of_pos_left hMaj hP_pos
      linarith
    have hlt : P < 2 * Hit.card := Nat.lt_of_mul_lt_mul_right hmul
    omega
  have hBad_lt : ∀ S₀ ∈ KSets, 2 ^ (2 * k) * (Bad S₀).card < P ^ (2 * k) := by
    intro S₀ hS₀
    have hB : (Bad S₀).card = (Miss S₀).card ^ (2 * k) := by
      simp [Bad, Fintype.card_piFinset]
    rw [hB, ← Nat.mul_pow]
    exact Nat.pow_lt_pow_left (hMiss_lt S₀ hS₀) (by omega)
  have hKSets_card : KSets.card ≤ 2 ^ (2 * k) := by
    have hsub : KSets ⊆ (Finset.univ : Finset (Fin (2 * k))).powerset :=
      fun s hs => Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hs).1
    calc KSets.card ≤ (Finset.univ : Finset (Fin (2 * k))).powerset.card := Finset.card_le_card hsub
      _ = 2 ^ (2 * k) := by simp
  have hAllBad_lt : AllBad.card < (Finset.univ : Finset (Fin (2 * k) → G)).card := by
    have hU : (Finset.univ : Finset (Fin (2 * k) → G)).card = P ^ (2 * k) := by
      simp [P, Fintype.card_fun]
    rw [hU]
    have hKSets_ne : KSets.Nonempty := by
      let S₀ : Finset (Fin (2 * k)) := Finset.univ.filter fun u : Fin (2 * k) => u.val < k
      have hcard : S₀.card = k := by
        have himg : S₀.image Fin.val = Finset.range k := by
          ext x
          simp only [S₀, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
          exact ⟨fun ⟨u, hu, hux⟩ => hux ▸ hu, fun hx => ⟨⟨x, by omega⟩, hx, rfl⟩⟩
        rw [← Finset.card_image_of_injective S₀ Fin.val_injective, himg, Finset.card_range]
      exact ⟨S₀, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩⟩
    have hsum_lt : (∑ S₀ ∈ KSets, 2 ^ (2 * k) * (Bad S₀).card) < ∑ _S₀ ∈ KSets, P ^ (2 * k) :=
      Finset.sum_lt_sum_of_nonempty hKSets_ne hBad_lt
    rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul] at hsum_lt
    have hstep1 : 2 ^ (2 * k) * AllBad.card ≤ 2 ^ (2 * k) * ∑ S₀ ∈ KSets, (Bad S₀).card :=
      Nat.mul_le_mul_left _ Finset.card_biUnion_le
    have hstep2 : KSets.card * P ^ (2 * k) ≤ 2 ^ (2 * k) * P ^ (2 * k) :=
      Nat.mul_le_mul_right _ hKSets_card
    have hlt_mul : 2 ^ (2 * k) * AllBad.card < 2 ^ (2 * k) * P ^ (2 * k) :=
      lt_of_le_of_lt hstep1 (lt_of_lt_of_le hsum_lt hstep2)
    exact Nat.lt_of_mul_lt_mul_left hlt_mul
  obtain ⟨adv, _, hadv⟩ := Finset.exists_mem_notMem_of_card_lt_card hAllBad_lt
  refine ⟨adv, fun S₀ hS₀ => ?_⟩
  have hmem : S₀ ∈ KSets := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS₀⟩
  have hnotBad : adv ∉ Bad S₀ := fun hb => hadv (Finset.mem_biUnion.mpr ⟨S₀, hmem, hb⟩)
  by_contra hno
  push Not at hno
  apply hnotBad
  rw [Fintype.mem_piFinset]
  intro r
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hno r⟩

end R1H2R1H2R4H2R2H1R3H2Proof

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R4_H2_R2_H1_R3.H2 :=
  R1H2R1H2R4H2R2H1R3H2Proof.h2_main
