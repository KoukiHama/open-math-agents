-- Credit: @CainMinami

import OMAReductions.R_mo_499295_R2

namespace OMA.P_mo_499295_R2_H2

open scoped BigOperators Classical

/-! ### Section 1: General position, 0-or-2 zero facets, and parity lemmas -/

private lemma exists_not_mem_biUnion_submodule {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : Finset (Submodule ℝ E)) (hS : ∀ W ∈ S, W ≠ ⊤) :
    ∃ v : E, ∀ W ∈ S, v ∉ W := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert W S' _ ih =>
    obtain ⟨v, hv⟩ := ih (fun U hU => hS U (Finset.mem_insert_of_mem hU))
    by_cases hvW : v ∈ W
    · have hWtop : W ≠ ⊤ := hS W (Finset.mem_insert_self W S')
      have ⟨u, hu⟩ : ∃ u : E, u ∉ W := by
        by_contra h
        push Not at h
        exact hWtop (eq_top_iff.mpr fun x _ => h x)
      have hfin : (⋃ U ∈ S', {t : ℝ | v + t • u ∈ U}).Finite := by
        refine Set.Finite.biUnion S'.finite_toSet fun U hU => ?_
        apply Set.Subsingleton.finite
        intro t₁ ht₁ t₂ ht₂
        by_contra hne
        have hdiff : (t₁ - t₂) • u ∈ U := by
          have : (v + t₁ • u) - (v + t₂ • u) = (t₁ - t₂) • u := by
            rw [sub_smul]; abel
          rw [← this]
          exact U.sub_mem ht₁ ht₂
        have huU : u ∈ U := by
          have h1 : (t₁ - t₂)⁻¹ • ((t₁ - t₂) • u) ∈ U := U.smul_mem _ hdiff
          rwa [inv_smul_smul₀ (sub_ne_zero.mpr hne)] at h1
        have hvU : v ∈ U := by
          have : v = (v + t₁ • u) - t₁ • u := by abel
          rw [this]
          exact U.sub_mem ht₁ (U.smul_mem t₁ huU)
        exact hv U hU hvU
      have hfin' : ({(0 : ℝ)} ∪ ⋃ U ∈ S', {t : ℝ | v + t • u ∈ U}).Finite :=
        (Set.finite_singleton 0).union hfin
      obtain ⟨t, ht⟩ := (Set.infinite_univ.sdiff hfin').nonempty
      simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_union, Set.mem_singleton_iff,
        Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists] at ht
      refine ⟨v + t • u, fun U hU => ?_⟩
      rcases Finset.mem_insert.mp hU with rfl | hU'
      · intro hmem
        have htu : t • u ∈ U := by
          have : t • u = (v + t • u) - v := by abel
          rw [this]
          exact U.sub_mem hmem hvW
        have huU : u ∈ U := by
          have h1 := U.smul_mem t⁻¹ htu
          rwa [inv_smul_smul₀ ht.1] at h1
        exact hu huU
      · exact ht.2 U hU'
    · refine ⟨v, fun U hU => ?_⟩
      rcases Finset.mem_insert.mp hU with rfl | hU'
      · exact hvW
      · exact hv U hU'

private lemma exists_mem_ball_not_mem_biUnion_submodule {D : ℕ}
    (x : Fin D → ℝ) {ε : ℝ} (hε : 0 < ε)
    (S : Finset (Submodule ℝ (Fin D → ℝ))) (hS : ∀ W ∈ S, W ≠ ⊤) :
    ∃ y : Fin D → ℝ, ‖y - x‖ < ε ∧ ∀ W ∈ S, y ∉ W := by
  by_cases hSne : S.Nonempty
  · obtain ⟨v, hv⟩ := exists_not_mem_biUnion_submodule S hS
    have hv0 : v ≠ 0 := by
      intro h0
      obtain ⟨W, hW⟩ := hSne
      exact hv W hW (h0 ▸ W.zero_mem)
    have hvnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    have hfin : (⋃ W ∈ S, {t : ℝ | x + t • v ∈ W}).Finite := by
      refine Set.Finite.biUnion S.finite_toSet fun W hW => ?_
      apply Set.Subsingleton.finite
      intro t₁ ht₁ t₂ ht₂
      by_contra hne
      have hdiff : (t₁ - t₂) • v ∈ W := by
        have : (x + t₁ • v) - (x + t₂ • v) = (t₁ - t₂) • v := by
          rw [sub_smul]; abel
        rw [← this]
        exact W.sub_mem ht₁ ht₂
      have hvW : v ∈ W := by
        have h1 := W.smul_mem (t₁ - t₂)⁻¹ hdiff
        rwa [inv_smul_smul₀ (sub_ne_zero.mpr hne)] at h1
      exact hv W hW hvW
    have hinf : (Set.Ioo (0 : ℝ) (ε / ‖v‖)).Infinite :=
      Set.Ioo_infinite (div_pos hε hvnorm)
    obtain ⟨t, ht⟩ := (hinf.sdiff hfin).nonempty
    simp only [Set.mem_sdiff, Set.mem_Ioo, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists] at ht
    refine ⟨x + t • v, ?_, fun W hW => ht.2 W hW⟩
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.1.le]
    exact (lt_div_iff₀ hvnorm).mp ht.1.2
  · rw [Finset.not_nonempty_iff_eq_empty] at hSne
    subst hSne
    exact ⟨x, by simpa using hε, by simp⟩

private def InGeneralPosition {D : ℕ} {ι : Type*} (g : ι → (Fin D → ℝ)) (A : Finset ι) : Prop :=
  ∀ s : Finset ι, s ⊆ A → s.card ≤ D → LinearIndependent ℝ (fun i : s => g i.val)

private lemma exists_general_position_extend {D : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Finset ι) (f : ι → (Fin D → ℝ)) (hA : InGeneralPosition f A)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ι → (Fin D → ℝ),
      (∀ i ∈ A, g i = f i) ∧
      (∀ i, ‖g i - f i‖ < ε) ∧
      InGeneralPosition g Finset.univ := by
  suffices ∀ C : Finset ι, Disjoint A C →
      ∃ g : ι → (Fin D → ℝ),
        (∀ i ∈ A, g i = f i) ∧
        (∀ i, ‖g i - f i‖ < ε) ∧
        InGeneralPosition g (A ∪ C) by
    obtain ⟨g, h1, h2, h3⟩ := this (Finset.univ \ A) Finset.disjoint_sdiff
    refine ⟨g, h1, h2, ?_⟩
    rwa [Finset.union_sdiff_of_subset (Finset.subset_univ A)] at h3
  intro C
  induction C using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨f, fun _ _ => rfl, fun _ => by simpa using hε, by simpa using hA⟩
  | @insert a C' haC ih =>
    intro hdisj
    have haA : a ∉ A := (Finset.disjoint_insert_right.mp hdisj).1
    have hdisj' : Disjoint A C' := (Finset.disjoint_insert_right.mp hdisj).2
    obtain ⟨g, hgA, hgε, hgp⟩ := ih hdisj'
    let B := A ∪ C'
    let badSets : Finset (Finset ι) := B.powerset.filter (fun t => t.card < D)
    let spanOf : Finset ι → Submodule ℝ (Fin D → ℝ) :=
      fun t => Submodule.span ℝ (g '' (t : Set ι))
    let S : Finset (Submodule ℝ (Fin D → ℝ)) := badSets.image spanOf
    have hS : ∀ W ∈ S, W ≠ ⊤ := by
      intro W hW
      rcases Finset.mem_image.mp hW with ⟨t, ht, rfl⟩
      have htcard : t.card < D := (Finset.mem_filter.mp ht).2
      intro htop
      have hrank : Module.finrank ℝ (spanOf t) ≤ t.card := by
        calc Module.finrank ℝ (spanOf t)
            ≤ (t.image g).card := by
              change Module.finrank ℝ (Submodule.span ℝ (g '' (t : Set ι))) ≤ _
              rw [← Finset.coe_image]
              simpa using finrank_span_le_card (R := ℝ) (t.image g : Set (Fin D → ℝ))
          _ ≤ t.card := Finset.card_image_le
      rw [htop, finrank_top, Module.finrank_pi, Fintype.card_fin] at hrank
      omega
    obtain ⟨w, hwε, hwS⟩ := exists_mem_ball_not_mem_biUnion_submodule (f a) hε S hS
    let g' := Function.update g a w
    refine ⟨g', ?_, ?_, ?_⟩
    · intro i hi
      have hne : i ≠ a := fun h => haA (h ▸ hi)
      simp [g', hne, hgA i hi]
    · intro i
      by_cases hia : i = a
      · subst hia; simpa [g'] using hwε
      · simp [g', hia, hgε i]
    · intro s hs hcard
      rw [Finset.union_insert] at hs
      by_cases has : a ∈ s
      · let t := s.erase a
        have htB : t ⊆ B := by
          intro x hx
          have hxs := Finset.mem_of_mem_erase hx
          have hxa := Finset.ne_of_mem_erase hx
          rcases Finset.mem_insert.mp (hs hxs) with rfl | hxB
          · exact (hxa rfl).elim
          · exact hxB
        have htcard : t.card < D := by
          have : t.card + 1 = s.card := Finset.card_erase_add_one has
          omega
        have ht_bad : t ∈ badSets :=
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr htB, htcard⟩
        have hw_notin : w ∉ spanOf t :=
          hwS _ (Finset.mem_image_of_mem spanOf ht_bad)
        have hli_t : LinearIndependent ℝ (fun i : t => g i.val) :=
          hgp t htB (Nat.le_of_lt htcard)
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have hc_split : c ⟨a, has⟩ • w +
            ∑ i : t, c ⟨i.val, Finset.mem_of_mem_erase i.property⟩ • g i.val = 0 := by
          have hsum : ∑ i : s, c i • g' i.val =
              c ⟨a, has⟩ • g' a +
              ∑ i ∈ Finset.univ.erase (⟨a, has⟩ : s), c i • g' i.val :=
            (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm
          rw [hsum] at hc
          have hga : g' a = w := Function.update_self a w g
          rw [hga] at hc
          have hsum2 : ∑ i ∈ Finset.univ.erase (⟨a, has⟩ : s), c i • g' i.val =
              ∑ i : t, c ⟨i.val, Finset.mem_of_mem_erase i.property⟩ • g i.val := by
            refine Finset.sum_bij
              (fun i hi => (⟨i.val, Finset.mem_erase.mpr
                ⟨fun h => (Finset.mem_erase.mp hi).1 (Subtype.ext h), i.property⟩⟩ : t))
              (fun _ _ => Finset.mem_univ _)
              (fun i₁ _ i₂ _ h => Subtype.ext (congrArg (Subtype.val : t → ι) h))
              (fun j _ => ⟨⟨j.val, Finset.mem_of_mem_erase j.property⟩,
                Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp j.property).1
                  (congrArg Subtype.val h), Finset.mem_univ _⟩,
                Subtype.ext rfl⟩)
              (fun i hi => by
                have hne : i.val ≠ a := fun h => (Finset.mem_erase.mp hi).1 (Subtype.ext h)
                simp [g', hne])
          rw [hsum2] at hc
          exact hc
        have hca : c ⟨a, has⟩ = 0 := by
          by_contra hca0
          have hw_eq : w = -(c ⟨a, has⟩)⁻¹ •
              ∑ i : t, c ⟨i.val, Finset.mem_of_mem_erase i.property⟩ • g i.val := by
            have h1 : c ⟨a, has⟩ • w =
                -∑ i : t, c ⟨i.val, Finset.mem_of_mem_erase i.property⟩ • g i.val :=
              eq_neg_of_add_eq_zero_left hc_split
            calc w = (c ⟨a, has⟩)⁻¹ • (c ⟨a, has⟩ • w) := by rw [inv_smul_smul₀ hca0]
              _ = (c ⟨a, has⟩)⁻¹ •
                    (-∑ i : t, c ⟨i.val, Finset.mem_of_mem_erase i.property⟩ • g i.val) := by
                rw [h1]
              _ = -(c ⟨a, has⟩)⁻¹ •
                    ∑ i : t, c ⟨i.val, Finset.mem_of_mem_erase i.property⟩ • g i.val := by
                rw [smul_neg, neg_smul]
          apply hw_notin
          rw [hw_eq]
          apply Submodule.smul_mem
          apply Submodule.sum_mem
          intro i _
          apply Submodule.smul_mem
          exact Submodule.subset_span ⟨i.val, i.property, rfl⟩
        rw [hca, zero_smul, zero_add] at hc_split
        have hct := Fintype.linearIndependent_iff.mp hli_t
          (fun i : t => c ⟨i.val, Finset.mem_of_mem_erase i.property⟩) hc_split
        intro i
        by_cases hia : i.val = a
        · have : i = ⟨a, has⟩ := Subtype.ext hia
          rw [this]; exact hca
        · exact hct ⟨i.val, Finset.mem_erase.mpr ⟨hia, i.property⟩⟩
      · have hsB : s ⊆ B := by
          intro x hx
          rcases Finset.mem_insert.mp (hs hx) with rfl | hxB
          · exact (has hx).elim
          · exact hxB
        have heq : (fun i : s => g' i.val) = (fun i : s => g i.val) := by
          funext i
          have hne : i.val ≠ a := fun h => has (h ▸ i.property)
          simp [g', hne]
        rw [heq]
        exact hgp s hsB hcard

private def HasZeroSimplex {D : ℕ} (v : Fin (D + 1) → (Fin D → ℝ)) : Prop :=
  ∃ c : Fin (D + 1) → ℝ, (∀ j, 0 ≤ c j) ∧ (∑ j, c j = 1) ∧ (∑ j, c j • v j = 0)

private def HasZeroFacet {D : ℕ} (w : Fin (D + 2) → (Fin D → ℝ)) (i : Fin (D + 2)) : Prop :=
  ∃ c : Fin (D + 2) → ℝ, c i = 0 ∧ (∀ j, 0 ≤ c j) ∧ (∑ j, c j = 1) ∧ (∑ j, c j • w j = 0)

private lemma hasZeroFacet_iff_hasZeroSimplex {D : ℕ}
    (w : Fin (D + 2) → (Fin D → ℝ)) (i : Fin (D + 2)) :
    HasZeroFacet w i ↔ HasZeroSimplex (w ∘ i.succAbove) := by
  constructor
  · rintro ⟨c, hci, hc0, hcsum, hcw⟩
    refine ⟨c ∘ i.succAbove, fun j => hc0 _, ?_, ?_⟩
    · have := Fin.sum_univ_succAbove c i
      rw [hci, zero_add] at this
      exact this.symm.trans hcsum
    · have := Fin.sum_univ_succAbove (fun j => c j • w j) i
      rw [hci, zero_smul, zero_add] at this
      exact this.symm.trans hcw
  · rintro ⟨c, hc0, hcsum, hcw⟩
    let c' : Fin (D + 2) → ℝ := Fin.insertNth (α := fun _ => ℝ) i 0 c
    refine ⟨c', Fin.insertNth_apply_same (α := fun _ => ℝ) i 0 c, ?_, ?_, ?_⟩
    · intro j
      exact i.succAboveCases (by simp [c']) (fun k => by simp [c', hc0 k]) j
    · rw [Fin.sum_univ_succAbove c' i]
      simp [c', hcsum]
    · rw [Fin.sum_univ_succAbove (fun j => c' j • w j) i]
      simp only [c', Fin.insertNth_apply_same, zero_smul, zero_add, Fin.insertNth_apply_succAbove]
      exact hcw

private lemma hasZeroSimplex_perm {D : ℕ} (v : Fin (D + 1) → (Fin D → ℝ))
    (e : Equiv.Perm (Fin (D + 1))) :
    HasZeroSimplex (v ∘ e) ↔ HasZeroSimplex v := by
  constructor
  · rintro ⟨c, hc0, hcsum, hcv⟩
    refine ⟨c ∘ e.symm, fun j => hc0 _, ?_, ?_⟩
    · simpa [Function.comp_def] using (Equiv.sum_comp e.symm c).trans hcsum
    · have h1 := Equiv.sum_comp e.symm (fun j => c j • v (e j))
      simp only [Equiv.apply_symm_apply] at h1
      exact h1.trans hcv
  · rintro ⟨c, hc0, hcsum, hcv⟩
    refine ⟨c ∘ e, fun j => hc0 _, ?_, ?_⟩
    · exact (Equiv.sum_comp e c).trans hcsum
    · exact (Equiv.sum_comp e (fun j => c j • v j)).trans hcv

private lemma hasZeroSimplex_neg {D : ℕ} (v : Fin (D + 1) → (Fin D → ℝ)) :
    HasZeroSimplex (fun j => -v j) ↔ HasZeroSimplex v := by
  constructor <;> rintro ⟨c, hc0, hcsum, hcv⟩ <;> refine ⟨c, hc0, hcsum, ?_⟩
  · have : -∑ j, c j • v j = 0 := by simpa [smul_neg, Finset.sum_neg_distrib] using hcv
    exact neg_eq_zero.mp this
  · simp [smul_neg, Finset.sum_neg_distrib, hcv]

private lemma sum_subtype_two_zeros {D : ℕ} {E : Type*} [AddCommMonoid E]
    (f : Fin (D + 2) → E) {i j : Fin (D + 2)} (hi : f i = 0) (hj : f j = 0) :
    ∑ k : {k : Fin (D + 2) // k ≠ i ∧ k ≠ j}, f k.val = ∑ k, f k := by
  let S : Finset (Fin (D + 2)) := Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j)
  calc ∑ k : {k : Fin (D + 2) // k ≠ i ∧ k ≠ j}, f k.val
      = ∑ k ∈ S, f k := by
        refine Finset.sum_bij (fun k _ => k.val)
          (fun k _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.property⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun k hk => ⟨⟨k, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
    _ = ∑ k ∈ Finset.univ, f k := by
        refine Finset.sum_subset (Finset.subset_univ S) fun k _ hk => ?_
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_not] at hk
        rcases hk with rfl | rfl
        · exact hi
        · exact hj

private lemma even_card_hasZeroFacet {D : ℕ} (w : Fin (D + 2) → (Fin D → ℝ))
    (hgp : ∀ i j : Fin (D + 2), i ≠ j →
      LinearIndependent ℝ (fun k : {k : Fin (D + 2) // k ≠ i ∧ k ≠ j} => w k.val)) :
    Even (Finset.univ.filter (HasZeroFacet w)).card := by
  have hpos : ∀ (i : Fin (D + 2)) (c : Fin (D + 2) → ℝ),
      c i = 0 → (∀ j, 0 ≤ c j) → (∑ j, c j = 1) → (∑ j, c j • w j = 0) →
      ∀ j, j ≠ i → 0 < c j := by
    intro i c hci hc0 hcsum hcw j hji
    by_contra hle
    have hcj : c j = 0 := le_antisymm (not_lt.mp hle) (hc0 j)
    have hsum_w : ∑ k : {k : Fin (D + 2) // k ≠ i ∧ k ≠ j}, c k.val • w k.val = 0 := by
      rw [sum_subtype_two_zeros (fun k => c k • w k) (by simp [hci]) (by simp [hcj]), hcw]
    have hcT := Fintype.linearIndependent_iff.mp (hgp i j hji.symm)
      (fun k : {k : Fin (D + 2) // k ≠ i ∧ k ≠ j} => c k.val) hsum_w
    have hsum0 : ∑ k, c k = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hki : k = i
      · rw [hki, hci]
      · by_cases hkj : k = j
        · rw [hkj, hcj]
        · exact hcT ⟨k, hki, hkj⟩
    linarith
  by_cases hex : ∃ i, HasZeroFacet w i
  · obtain ⟨i₀, c₀, hci₀, hc₀0, hc₀sum, hc₀w⟩ := hex
    let L : (Fin (D + 2) → ℝ) →ₗ[ℝ] (ℝ × (Fin D → ℝ)) :=
      { toFun := fun c => (∑ j, c j, ∑ j, c j • w j)
        map_add' := fun a b => by
          ext
          · simp [Finset.sum_add_distrib]
          · simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun r a => by
          ext
          · simp [Finset.mul_sum]
          · simp [mul_smul, Finset.smul_sum] }
    have hker_zero : ∀ d ∈ LinearMap.ker L, d i₀ = 0 → d = 0 := by
      intro d hd hdi₀
      by_contra hd0
      have ⟨j₁, hj₁⟩ : ∃ j₁, d j₁ ≠ 0 := by
        by_contra h; push Not at h; exact hd0 (funext h)
      have hj₁i₀ : j₁ ≠ i₀ := fun h => hj₁ (h ▸ hdi₀)
      let c' : Fin (D + 2) → ℝ := fun k => c₀ k - (c₀ j₁ / d j₁) * d k
      have hdsum : ∑ k, d k = 0 := congrArg Prod.fst (LinearMap.mem_ker.mp hd)
      have hdw : ∑ k, d k • w k = 0 := congrArg Prod.snd (LinearMap.mem_ker.mp hd)
      have hc'i₀ : c' i₀ = 0 := by simp [c', hci₀, hdi₀]
      have hc'j₁ : c' j₁ = 0 := by simp [c', div_mul_cancel₀ _ hj₁]
      have hc'sum : ∑ k, c' k = 1 := by
        simp [c', Finset.sum_sub_distrib, ← Finset.mul_sum, hc₀sum, hdsum]
      have hc'w : ∑ k, c' k • w k = 0 := by
        have : ∑ k, c' k • w k =
            (∑ k, c₀ k • w k) - (c₀ j₁ / d j₁) • (∑ k, d k • w k) := by
          simp [c', sub_smul, mul_smul, Finset.sum_sub_distrib, Finset.smul_sum]
        rw [this, hc₀w, hdw, smul_zero, sub_zero]
      have hsum_w : ∑ k : {k : Fin (D + 2) // k ≠ i₀ ∧ k ≠ j₁}, c' k.val • w k.val = 0 := by
        rw [sum_subtype_two_zeros (fun k => c' k • w k) (by simp [hc'i₀]) (by simp [hc'j₁]), hc'w]
      have hc'T := Fintype.linearIndependent_iff.mp (hgp i₀ j₁ hj₁i₀.symm)
        (fun k : {k : Fin (D + 2) // k ≠ i₀ ∧ k ≠ j₁} => c' k.val) hsum_w
      have hsum0 : ∑ k, c' k = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases h1 : k = i₀
        · rw [h1, hc'i₀]
        · by_cases h2 : k = j₁
          · rw [h2, hc'j₁]
          · exact hc'T ⟨k, h1, h2⟩
      linarith
    have hker_nontriv : ∃ d₀ ∈ LinearMap.ker L, d₀ ≠ 0 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker L
      have hdom : Module.finrank ℝ (Fin (D + 2) → ℝ) = D + 2 := by simp
      have hcod : Module.finrank ℝ (LinearMap.range L) ≤ D + 1 := by
        calc Module.finrank ℝ (LinearMap.range L)
            ≤ Module.finrank ℝ (ℝ × (Fin D → ℝ)) := Submodule.finrank_le _
          _ = D + 1 := by simp [Module.finrank_prod]; omega
      have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker L) := by omega
      obtain ⟨⟨d₀, hd₀⟩, hd₀ne⟩ := (Module.finrank_pos_iff_exists_ne_zero).mp hker_pos
      exact ⟨d₀, hd₀, fun h => hd₀ne (Subtype.ext h)⟩
    obtain ⟨d₀, hd₀ker, hd₀ne⟩ := hker_nontriv
    have hd₀i₀ : d₀ i₀ ≠ 0 := fun h => hd₀ne (hker_zero d₀ hd₀ker h)
    let d : Fin (D + 2) → ℝ := (d₀ i₀)⁻¹ • d₀
    have hdker : d ∈ LinearMap.ker L := Submodule.smul_mem _ _ hd₀ker
    have hdi₀ : d i₀ = 1 := inv_mul_cancel₀ hd₀i₀
    have hdsum : ∑ j, d j = 0 := congrArg Prod.fst (LinearMap.mem_ker.mp hdker)
    have hdw : ∑ j, d j • w j = 0 := congrArg Prod.snd (LinearMap.mem_ker.mp hdker)
    have hker_span : ∀ u ∈ LinearMap.ker L, u = u i₀ • d := by
      intro u hu
      have hsub : u - u i₀ • d ∈ LinearMap.ker L :=
        Submodule.sub_mem _ hu (Submodule.smul_mem _ _ hdker)
      have h0 : (u - u i₀ • d) i₀ = 0 := by simp [hdi₀]
      exact sub_eq_zero.mp (hker_zero _ hsub h0)
    let negSet : Finset (Fin (D + 2)) := Finset.univ.filter (fun j => d j < 0)
    have hneg_ne : negSet.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hge : ∀ j, 0 ≤ d j := by
        intro j
        by_contra hlt
        have : j ∈ negSet := Finset.mem_filter.mpr ⟨Finset.mem_univ j, not_le.mp hlt⟩
        rw [hempty] at this
        exact Finset.notMem_empty j this
      have hpos_sum : 0 < ∑ j, d j :=
        Finset.sum_pos' (fun j _ => hge j) ⟨i₀, Finset.mem_univ i₀, by linarith⟩
      linarith
    obtain ⟨i₁, hi₁neg, hi₁min⟩ := Finset.exists_min_image negSet (fun j => -c₀ j / d j) hneg_ne
    have hdi₁ : d i₁ < 0 := (Finset.mem_filter.mp hi₁neg).2
    have hi₁i₀ : i₁ ≠ i₀ := fun h => by linarith [h ▸ hdi₁]
    let tstar : ℝ := -c₀ i₁ / d i₁
    have htstar_pos : 0 < tstar := by
      have hc₀i₁ : 0 < c₀ i₁ := hpos i₀ c₀ hci₀ hc₀0 hc₀sum hc₀w i₁ hi₁i₀
      exact div_pos_of_neg_of_neg (neg_lt_zero.mpr hc₀i₁) hdi₁
    let c₁ : Fin (D + 2) → ℝ := fun j => c₀ j + tstar * d j
    have hc₁i₁ : c₁ i₁ = 0 := by
      simp only [c₁, tstar]
      rw [div_mul_cancel₀ _ hdi₁.ne]
      ring
    have hc₁0 : ∀ j, 0 ≤ c₁ j := by
      intro j
      simp only [c₁]
      by_cases hdj : d j < 0
      · have hjneg : j ∈ negSet := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hdj⟩
        have hle : tstar ≤ -c₀ j / d j := hi₁min j hjneg
        have hmul : (-c₀ j / d j) * d j ≤ tstar * d j :=
          mul_le_mul_of_nonpos_right hle hdj.le
        rw [div_mul_cancel₀ _ hdj.ne] at hmul
        linarith
      · have hdj' : 0 ≤ d j := not_lt.mp hdj
        nlinarith [hc₀0 j]
    have hc₁sum : ∑ j, c₁ j = 1 := by
      simp [c₁, Finset.sum_add_distrib, ← Finset.mul_sum, hc₀sum, hdsum]
    have hc₁w : ∑ j, c₁ j • w j = 0 := by
      have : ∑ j, c₁ j • w j = (∑ j, c₀ j • w j) + tstar • (∑ j, d j • w j) := by
        simp [c₁, add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
      rw [this, hc₀w, hdw, smul_zero, add_zero]
    have hset : Finset.univ.filter (HasZeroFacet w) = {i₀, i₁} := by
      ext i₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hi₂
        by_cases h0 : i₂ = i₀
        · exact Or.inl h0
        · right
          obtain ⟨c₂, hci₂, hc₂0, hc₂sum, hc₂w⟩ := hi₂
          have hsub_ker : c₂ - c₀ ∈ LinearMap.ker L := by
            rw [LinearMap.mem_ker, map_sub]
            ext
            · simp [L, hc₂sum, hc₀sum]
            · simp [L, hc₂w, hc₀w]
          have hdiff := hker_span (c₂ - c₀) hsub_ker
          have ht_eq : ∀ j, c₂ j = c₀ j + c₂ i₀ * d j := by
            intro j
            have hj := congrFun hdiff j
            simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hci₀, sub_zero] at hj
            linarith
          have ht_pos : 0 < c₂ i₀ := hpos i₂ c₂ hci₂ hc₂0 hc₂sum hc₂w i₀ (Ne.symm h0)
          have ht_le : c₂ i₀ ≤ tstar := by
            have h1 := hc₂0 i₁
            rw [ht_eq i₁] at h1
            have : tstar * d i₁ = -c₀ i₁ := by
              simp only [tstar]; exact div_mul_cancel₀ _ hdi₁.ne
            nlinarith
          have hdi₂ : d i₂ < 0 := by
            have h1 := hci₂
            rw [ht_eq i₂] at h1
            have hc₀i₂ : 0 < c₀ i₂ := hpos i₀ c₀ hci₀ hc₀0 hc₀sum hc₀w i₂ h0
            nlinarith
          have ht_ge : tstar ≤ c₂ i₀ := by
            have hle := hi₁min i₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ i₂, hdi₂⟩)
            have h1 := hci₂
            rw [ht_eq i₂] at h1
            have h2 : c₂ i₀ = -c₀ i₂ / d i₂ := by
              rw [eq_div_iff hdi₂.ne]; linarith
            linarith
          have ht_eq_star : c₂ i₀ = tstar := le_antisymm ht_le ht_ge
          have hc₂i₁ : c₂ i₁ = 0 := by
            rw [ht_eq i₁, ht_eq_star]
            exact hc₁i₁
          by_contra hne
          exact (hpos i₂ c₂ hci₂ hc₂0 hc₂sum hc₂w i₁ (Ne.symm hne)).ne' hc₂i₁
      · rintro (rfl | rfl)
        · exact ⟨c₀, hci₀, hc₀0, hc₀sum, hc₀w⟩
        · exact ⟨c₁, hc₁i₁, hc₁0, hc₁sum, hc₁w⟩
    rw [hset, Finset.card_pair hi₁i₀.symm]
    exact even_two
  · push Not at hex
    have : Finset.univ.filter (HasZeroFacet w) = ∅ := by
      ext i; simp [hex i]
    rw [this, Finset.card_empty]
    exact Even.zero

private lemma not_hasZeroSimplex_of_close {D : ℕ}
    (v v' : Fin (D + 1) → (Fin D → ℝ)) {δ : ℝ}
    (hv : ∀ c : Fin (D + 1) → ℝ, (∀ j, 0 ≤ c j) → (∑ j, c j = 1) → δ ≤ ‖∑ j, c j • v j‖)
    (hclose : ∀ j, ‖v' j - v j‖ < δ) :
    ¬ HasZeroSimplex v' := by
  rintro ⟨c, hc0, hcsum, hcv'⟩
  have h1 : δ ≤ ‖∑ j, c j • v j‖ := hv c hc0 hcsum
  have hdiff : ∑ j, c j • v' j - ∑ j, c j • v j = ∑ j, c j • (v' j - v j) := by
    simp [smul_sub, Finset.sum_sub_distrib]
  have h2 : ‖∑ j, c j • v j‖ = ‖∑ j, c j • (v' j - v j)‖ := by
    rw [← hdiff, hcv', zero_sub, norm_neg]
  have h3 : ‖∑ j, c j • (v' j - v j)‖ < δ := by
    calc ‖∑ j, c j • (v' j - v j)‖
        ≤ ∑ j, ‖c j • (v' j - v j)‖ := norm_sum_le _ _
      _ = ∑ j, c j * ‖v' j - v j‖ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [norm_smul, Real.norm_of_nonneg (hc0 j)]
      _ < ∑ j, c j * δ := by
          have ⟨j₀, hj₀⟩ : ∃ j₀, 0 < c j₀ := by
            by_contra h
            push Not at h
            have : ∑ j, c j = 0 := Finset.sum_eq_zero fun j _ => le_antisymm (h j) (hc0 j)
            linarith
          exact Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hclose j).le (hc0 j))
            ⟨j₀, Finset.mem_univ j₀, mul_lt_mul_of_pos_left (hclose j₀) hj₀⟩
      _ = δ := by rw [← Finset.sum_mul, hcsum, one_mul]
  linarith

private lemma hasZeroSimplex_of_interior_close {D : ℕ}
    (v : Fin (D + 1) → (Fin D → ℝ))
    (c : Fin (D + 1) → ℝ) (hc_pos : ∀ j, 0 < c j) (hcsum : ∑ j, c j = 1)
    (hcv : ∑ j, c j • v j = 0)
    (haff : ∀ a : Fin (D + 1) → ℝ, (∑ j, a j = 0) → (∑ j, a j • v j = 0) → a = 0) :
    ∃ ε > 0, ∀ v' : Fin (D + 1) → (Fin D → ℝ),
      (∀ j, ‖v' j - v j‖ < ε) → HasZeroSimplex v' := by
  let mkMat : (Fin (D + 1) → (Fin D → ℝ)) → Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ :=
    fun u i j => Fin.cases (1 : ℝ) (fun k => u j k) i
  have hmulVec : ∀ (u : Fin (D + 1) → (Fin D → ℝ)) (a : Fin (D + 1) → ℝ),
      (mkMat u).mulVec a = Fin.cons (∑ j, a j) (∑ j, a j • u j) := by
    intro u a
    ext i
    refine Fin.cases ?_ ?_ i
    · simp [mkMat, Matrix.mulVec, dotProduct]
    · intro k
      simp [mkMat, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have hinj : Function.Injective (mkMat v).mulVecLin := by
    intro a b hab
    have hsub : (mkMat v).mulVec (a - b) = 0 := by
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec_sub] using sub_eq_zero.mpr hab
    rw [hmulVec] at hsub
    have h1 : ∑ j, (a - b) j = 0 := by simpa using congrFun hsub 0
    have h2 : ∑ j, (a - b) j • v j = 0 := by
      ext k
      simpa using congrFun hsub k.succ
    exact sub_eq_zero.mp (haff (a - b) h1 h2)
  have hdet_ne : (mkMat v).det ≠ 0 := by
    have hbij : Function.Bijective (mkMat v).mulVecLin :=
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    let e := LinearEquiv.ofBijective (mkMat v).mulVecLin hbij
    let M_inv := LinearMap.toMatrix' e.symm.toLinearMap
    have hmul : mkMat v * M_inv = 1 := by
      apply Matrix.toLin'.injective
      apply LinearMap.ext
      intro x
      have hx := e.apply_symm_apply x
      simp [M_inv, e, Matrix.toLin'_apply']
    have hdet1 : (mkMat v).det * M_inv.det = 1 := by
      rw [← Matrix.det_mul, hmul, Matrix.det_one]
    exact left_ne_zero_of_mul_eq_one hdet1
  let e0 : Fin (D + 1) → ℝ := Fin.cons 1 (0 : Fin D → ℝ)
  have hAv_c : (mkMat v).mulVec c = e0 := by
    rw [hmulVec, hcsum, hcv]
  let sol : (Fin (D + 1) → (Fin D → ℝ)) → (Fin (D + 1) → ℝ) :=
    fun u => (mkMat u).det⁻¹ • (mkMat u).cramer e0
  have hsol_v : sol v = c := by
    have hcr : (mkMat v).mulVec ((mkMat v).cramer e0) = (mkMat v).det • e0 :=
      Matrix.mulVec_cramer (mkMat v) e0
    have hmul_sol : (mkMat v).mulVec (sol v) = e0 := by
      simp only [sol, Matrix.mulVec_smul, hcr, smul_smul, inv_mul_cancel₀ hdet_ne, one_smul]
    exact hinj (by simpa [Matrix.mulVecLin_apply, hAv_c] using hmul_sol)
  have hcont_entry : ∀ i j, Continuous (fun u => mkMat u i j) := by
    intro i j
    refine Fin.cases continuous_const (fun k => ?_) i
    exact (continuous_apply k).comp (continuous_apply j)
  have hcont_det : Continuous (fun u => (mkMat u).det) := by
    simp only [Matrix.det_apply]
    refine continuous_finsetSum _ fun σ _ => Continuous.smul continuous_const ?_
    exact continuous_finsetProd _ fun i _ => hcont_entry (σ i) i
  have hcont_cramer : ∀ j, Continuous (fun u => (mkMat u).cramer e0 j) := by
    intro j
    simp only [Matrix.cramer_apply, Matrix.det_apply]
    refine continuous_finsetSum _ fun σ _ => Continuous.smul continuous_const ?_
    refine continuous_finsetProd _ fun i _ => ?_
    by_cases hij : i = j
    · subst hij; simp [Matrix.updateCol_self]; exact continuous_const
    · simp [Matrix.updateCol_ne hij]; exact hcont_entry (σ i) i
  have hcont_sol : ∀ j, ContinuousAt (fun u => sol u j) v := by
    intro j
    change ContinuousAt (fun u => (mkMat u).det⁻¹ * (mkMat u).cramer e0 j) v
    exact (hcont_det.continuousAt.inv₀ hdet_ne).mul (hcont_cramer j).continuousAt
  have hnhds1 : {u | (mkMat u).det ≠ 0} ∈ nhds v :=
    (isOpen_ne.preimage hcont_det).mem_nhds hdet_ne
  have hnhds2 : {u | ∀ j, 0 < sol u j} ∈ nhds v := by
    have : {u | ∀ j, 0 < sol u j} = ⋂ j ∈ (Finset.univ : Finset (Fin (D + 1))), {u | 0 < sol u j} := by
      ext u; simp
    rw [this]
    refine (Filter.biInter_finset_mem Finset.univ).mpr fun j _ => ?_
    exact (hcont_sol j) (isOpen_Ioi.mem_nhds (show 0 < sol v j by rw [hsol_v]; exact hc_pos j))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hnhds1 hnhds2)
  refine ⟨ε, hε, fun v' hv' => ?_⟩
  have hmem : v' ∈ Metric.ball v ε := by
    rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hε]
    exact hv'
  obtain ⟨hdet', hc'pos⟩ := hball hmem
  have hmul' : (mkMat v').mulVec (sol v') = e0 := by
    simp only [sol, Matrix.mulVec_smul, Matrix.mulVec_cramer, smul_smul,
      inv_mul_cancel₀ hdet', one_smul]
  rw [hmulVec] at hmul'
  refine ⟨sol v', fun j => (hc'pos j).le, ?_, ?_⟩
  · simpa [e0] using congrFun hmul' 0
  · ext k; simpa [e0] using congrFun hmul' k.succ

private lemma even_card_of_fpf_involution {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → α)
    (hmem : ∀ x ∈ s, f x ∈ s) (hinv : ∀ x ∈ s, f (f x) = x) (hfpf : ∀ x ∈ s, f x ≠ x) :
    Even s.card := by
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | h m ih =>
    by_cases hne : s.Nonempty
    · obtain ⟨x, hx⟩ := hne
      have hfx : f x ∈ s := hmem x hx
      have hne_fx : f x ≠ x := hfpf x hx
      let s' := (s.erase x).erase (f x)
      have hcard_s' : s'.card + 2 = s.card := by
        have h1 : f x ∈ s.erase x := Finset.mem_erase.mpr ⟨hne_fx, hfx⟩
        have h2 : s'.card + 1 = (s.erase x).card := Finset.card_erase_add_one h1
        have h3 : (s.erase x).card + 1 = s.card := Finset.card_erase_add_one hx
        omega
      have heven' : Even s'.card := by
        refine ih s'.card (by omega) s' ?_ ?_ ?_ rfl
        · intro y hy
          have hy1 := Finset.mem_erase.mp hy
          have hy2 := Finset.mem_erase.mp hy1.2
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hmem y hy2.2⟩⟩
          · intro h
            have := congrArg f h
            rw [hinv y hy2.2, hinv x hx] at this
            exact hy2.1 this
          · intro h
            have := congrArg f h
            rw [hinv y hy2.2] at this
            exact hy1.1 this
        · intro y hy
          exact hinv y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy))
        · intro y hy
          exact hfpf y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy))
      rw [← hn, ← hcard_s']
      exact heven'.add even_two
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [← hn, hne, Finset.card_empty]
      exact Even.zero



/-! ### Section 2: Kuhn triangulation, global prism parity modulo G, and local box parity -/

private lemma card_dvd_of_free_action {G α : Type*} [Group G] [Fintype G] [DecidableEq G]
    [DecidableEq α] (act : G → α → α)
    (h1 : ∀ x, act 1 x = x) (hmul : ∀ g h x, act (g * h) x = act g (act h x))
    (s : Finset α) (hinv : ∀ g, ∀ x ∈ s, act g x ∈ s)
    (hfree : ∀ g h, ∀ x ∈ s, act g x = act h x → g = h) :
    Fintype.card G ∣ s.card := by
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | h m ih =>
    by_cases hne : s.Nonempty
    · obtain ⟨x, hx⟩ := hne
      let orb : Finset α := Finset.univ.image (fun g : G => act g x)
      have horb_sub : orb ⊆ s := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨g, _, rfl⟩
        exact hinv g x hx
      have horb_card : orb.card = Fintype.card G := by
        rw [Finset.card_image_of_injective _ (fun g₁ g₂ h => hfree g₁ g₂ x hx h), Finset.card_univ]
      let s' := s \ orb
      have hs'_inv : ∀ g, ∀ y ∈ s', act g y ∈ s' := by
        intro g y hy
        rw [Finset.mem_sdiff] at hy ⊢
        refine ⟨hinv g y hy.1, fun hmem => hy.2 ?_⟩
        rcases Finset.mem_image.mp hmem with ⟨k, _, hk⟩
        refine Finset.mem_image.mpr ⟨g⁻¹ * k, Finset.mem_univ _, ?_⟩
        rw [hmul, hk, ← hmul, inv_mul_cancel, h1]
      have hs'_free : ∀ g h, ∀ y ∈ s', act g y = act h y → g = h :=
        fun g h y hy => hfree g h y (Finset.mem_sdiff.mp hy).1
      have hcard_add : s'.card + orb.card = s.card := Finset.card_sdiff_add_card_eq_card horb_sub
      have hGpos : 0 < Fintype.card G := Fintype.card_pos_iff.mpr ⟨1⟩
      have hdvd' : Fintype.card G ∣ s'.card :=
        ih s'.card (by omega) s' hs'_inv hs'_free rfl
      rw [← hn, ← hcard_add, horb_card]
      exact dvd_add hdvd' (dvd_refl _)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [← hn, hne, Finset.card_empty]
      exact dvd_zero _

private lemma two_mul_card_dvd_of_fpf_equivariant_involution {G α : Type*}
    [Group G] [Fintype G] [DecidableEq G] [DecidableEq α]
    (act : G → α → α)
    (h1 : ∀ x, act 1 x = x) (hmul : ∀ g h x, act (g * h) x = act g (act h x))
    (s : Finset α) (hinv : ∀ g, ∀ x ∈ s, act g x ∈ s)
    (hfree : ∀ g h, ∀ x ∈ s, act g x = act h x → g = h)
    (f : α → α)
    (hf_mem : ∀ x ∈ s, f x ∈ s)
    (hf_inv : ∀ x ∈ s, f (f x) = x)
    (hf_eq : ∀ g, ∀ x ∈ s, f (act g x) = act g (f x))
    (hf_no_orb : ∀ x ∈ s, ∀ g : G, f x ≠ act g x) :
    2 * Fintype.card G ∣ s.card := by
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | h m ih =>
    by_cases hne : s.Nonempty
    · obtain ⟨x, hx⟩ := hne
      let orb1 : Finset α := Finset.univ.image (fun g : G => act g x)
      let orb2 : Finset α := Finset.univ.image (fun g : G => act g (f x))
      have horb1_sub : orb1 ⊆ s := by
        intro y hy; rcases Finset.mem_image.mp hy with ⟨g, _, rfl⟩; exact hinv g x hx
      have horb2_sub : orb2 ⊆ s := by
        intro y hy; rcases Finset.mem_image.mp hy with ⟨g, _, rfl⟩; exact hinv g (f x) (hf_mem x hx)
      have horb1_card : orb1.card = Fintype.card G := by
        rw [Finset.card_image_of_injective _ (fun g₁ g₂ h => hfree g₁ g₂ x hx h), Finset.card_univ]
      have horb2_card : orb2.card = Fintype.card G := by
        rw [Finset.card_image_of_injective _ (fun g₁ g₂ h => hfree g₁ g₂ (f x) (hf_mem x hx) h),
          Finset.card_univ]
      have hdisj : Disjoint orb1 orb2 := by
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        rcases Finset.mem_image.mp hy1 with ⟨g₁, _, rfl⟩
        rcases Finset.mem_image.mp hy2 with ⟨g₂, _, hg⟩
        have : f x = act (g₂⁻¹ * g₁) x := by
          rw [hmul, ← hg, ← hmul, inv_mul_cancel, h1]
        exact hf_no_orb x hx (g₂⁻¹ * g₁) this
      let pairOrb := orb1 ∪ orb2
      have hpair_sub : pairOrb ⊆ s := Finset.union_subset horb1_sub horb2_sub
      have hpair_card : pairOrb.card = 2 * Fintype.card G := by
        rw [Finset.card_union_of_disjoint hdisj, horb1_card, horb2_card, two_mul]
      let s' := s \ pairOrb
      have hs'_inv : ∀ g, ∀ y ∈ s', act g y ∈ s' := by
        intro g y hy
        rw [Finset.mem_sdiff] at hy ⊢
        refine ⟨hinv g y hy.1, fun hmem => hy.2 ?_⟩
        rcases Finset.mem_union.mp hmem with h | h
        · rcases Finset.mem_image.mp h with ⟨k, _, hk⟩
          refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨g⁻¹ * k, Finset.mem_univ _, ?_⟩)
          rw [hmul, hk, ← hmul, inv_mul_cancel, h1]
        · rcases Finset.mem_image.mp h with ⟨k, _, hk⟩
          refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨g⁻¹ * k, Finset.mem_univ _, ?_⟩)
          rw [hmul, hk, ← hmul, inv_mul_cancel, h1]
      have hs'_fmem : ∀ y ∈ s', f y ∈ s' := by
        intro y hy
        rw [Finset.mem_sdiff] at hy ⊢
        refine ⟨hf_mem y hy.1, fun hmem => hy.2 ?_⟩
        rcases Finset.mem_union.mp hmem with h | h
        · rcases Finset.mem_image.mp h with ⟨k, _, hk⟩
          refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, ?_⟩)
          rw [← hf_eq k x hx, hk, hf_inv y hy.1]
        · rcases Finset.mem_image.mp h with ⟨k, _, hk⟩
          refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, ?_⟩)
          have hfx := hf_eq k (f x) (hf_mem x hx)
          rw [hf_inv x hx] at hfx
          rw [← hfx, hk, hf_inv y hy.1]
      have hcard_add : s'.card + pairOrb.card = s.card :=
        Finset.card_sdiff_add_card_eq_card hpair_sub
      have hGpos : 0 < Fintype.card G := Fintype.card_pos_iff.mpr ⟨1⟩
      have hdvd' : 2 * Fintype.card G ∣ s'.card :=
        ih s'.card (by omega) s' hs'_inv
          (fun g h y hy => hfree g h y (Finset.mem_sdiff.mp hy).1)
          hs'_fmem
          (fun y hy => hf_inv y (Finset.mem_sdiff.mp hy).1)
          (fun g y hy => hf_eq g y (Finset.mem_sdiff.mp hy).1)
          (fun y hy => hf_no_orb y (Finset.mem_sdiff.mp hy).1)
          rfl
      rw [← hn, ← hcard_add, hpair_card]
      exact dvd_add hdvd' (dvd_refl _)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [← hn, hne, Finset.card_empty]
      exact dvd_zero _

private lemma two_mul_card_dvd_sum_even_of_free_action {G α : Type*}
    [Group G] [Fintype G] [DecidableEq G] [DecidableEq α]
    (act : G → α → α)
    (h1 : ∀ x, act 1 x = x) (hmul : ∀ g h x, act (g * h) x = act g (act h x))
    (s : Finset α) (hinv : ∀ g, ∀ x ∈ s, act g x ∈ s)
    (hfree : ∀ g h, ∀ x ∈ s, act g x = act h x → g = h)
    (w : α → ℕ)
    (hw_inv : ∀ g, ∀ x ∈ s, w (act g x) = w x)
    (hw_even : ∀ x ∈ s, Even (w x)) :
    2 * Fintype.card G ∣ ∑ x ∈ s, w x := by
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | h m ih =>
    by_cases hne : s.Nonempty
    · obtain ⟨x, hx⟩ := hne
      let orb : Finset α := Finset.univ.image (fun g : G => act g x)
      have horb_sub : orb ⊆ s := by
        intro y hy; rcases Finset.mem_image.mp hy with ⟨g, _, rfl⟩; exact hinv g x hx
      have horb_sum : ∑ y ∈ orb, w y = Fintype.card G * w x := by
        rw [Finset.sum_image (fun g₁ _ g₂ _ h => hfree g₁ g₂ x hx h)]
        have : ∑ g : G, w (act g x) = ∑ _g : G, w x :=
          Finset.sum_congr rfl fun g _ => hw_inv g x hx
        rw [this, Finset.sum_const, Finset.card_univ, smul_eq_mul]
      have horb_dvd : 2 * Fintype.card G ∣ ∑ y ∈ orb, w y := by
        rw [horb_sum]
        obtain ⟨k, hk⟩ := hw_even x hx
        refine ⟨k, ?_⟩
        rw [hk]; ring
      let s' := s \ orb
      have hs'_inv : ∀ g, ∀ y ∈ s', act g y ∈ s' := by
        intro g y hy
        rw [Finset.mem_sdiff] at hy ⊢
        refine ⟨hinv g y hy.1, fun hmem => hy.2 ?_⟩
        rcases Finset.mem_image.mp hmem with ⟨k, _, hk⟩
        refine Finset.mem_image.mpr ⟨g⁻¹ * k, Finset.mem_univ _, ?_⟩
        rw [hmul, hk, ← hmul, inv_mul_cancel, h1]
      have horb_card : orb.card = Fintype.card G := by
        rw [Finset.card_image_of_injective _ (fun g₁ g₂ h => hfree g₁ g₂ x hx h), Finset.card_univ]
      have hcard_add : s'.card + orb.card = s.card := Finset.card_sdiff_add_card_eq_card horb_sub
      have hGpos : 0 < Fintype.card G := Fintype.card_pos_iff.mpr ⟨1⟩
      have hdvd' : 2 * Fintype.card G ∣ ∑ y ∈ s', w y :=
        ih s'.card (by omega) s' hs'_inv
          (fun g h y hy => hfree g h y (Finset.mem_sdiff.mp hy).1)
          (fun g y hy => hw_inv g y (Finset.mem_sdiff.mp hy).1)
          (fun y hy => hw_even y (Finset.mem_sdiff.mp hy).1) rfl
      have hsplit : ∑ y ∈ s, w y = (∑ y ∈ s', w y) + ∑ y ∈ orb, w y := by
        rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset horb_sub]
      rw [hsplit]
      exact dvd_add hdvd' horb_dvd
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.sum_empty]
      exact dvd_zero _

section KuhnBasic

private abbrev Coord (J : Type*) (m : J → ℕ) := Σ a : J, Fin (m a)
private abbrev SCoord (J : Type*) (m : J → ℕ) := Σ a : J, Fin (m a - 1)

private def signVal (b : Bool) : ℝ := if b then -1 else 1

private lemma signVal_false : signVal false = 1 := rfl
private lemma signVal_true : signVal true = -1 := rfl

private lemma signVal_not (b : Bool) : signVal (!b) = -signVal b := by
  cases b <;> simp [signVal]

private lemma signVal_xor (a b : Bool) : signVal (xor a b) = signVal a * signVal b := by
  cases a <;> cases b <;> simp [signVal]

private lemma abs_signVal (b : Bool) : |signVal b| = 1 := by
  cases b <;> simp [signVal]

private abbrev HatY (J : Type*) (m : J → ℕ) :=
  { x : Coord J m → ℝ // ∀ a : J, ∑ r : Fin (m a), |x ⟨a, r⟩| = 1 }

private lemma hatY_compact {J : Type*} [Fintype J] {m : J → ℕ} : CompactSpace (HatY J m) := by
  apply isCompact_iff_compactSpace.mp
  have hclosed : IsClosed {x : Coord J m → ℝ | ∀ a : J, ∑ r : Fin (m a), |x ⟨a, r⟩| = 1} := by
    have : {x : Coord J m → ℝ | ∀ a : J, ∑ r : Fin (m a), |x ⟨a, r⟩| = 1} =
        ⋂ a : J, {x : Coord J m → ℝ | ∑ r : Fin (m a), |x ⟨a, r⟩| = 1} := by
      ext x; simp
    rw [this]
    refine isClosed_iInter fun a => isClosed_eq ?_ continuous_const
    exact continuous_finsetSum _ fun r _ => continuous_abs.comp (continuous_apply (⟨a, r⟩ : Coord J m))
  have hbdd : Bornology.IsBounded {x : Coord J m → ℝ | ∀ a : J, ∑ r : Fin (m a), |x ⟨a, r⟩| = 1} := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun x hx => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro ⟨a, r⟩
    have h1 := hx a
    have hle : |x ⟨a, r⟩| ≤ ∑ r' : Fin (m a), |x ⟨a, r'⟩| :=
      Finset.single_le_sum (f := fun r' : Fin (m a) => |x ⟨a, r'⟩|)
        (fun r' _ => abs_nonneg _) (Finset.mem_univ r)
    simpa [Real.norm_eq_abs] using hle.trans_eq h1
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

private def sExt {J : Type*} {m : J → ℕ} (M : ℕ) (s : SCoord J m → ℤ) (a : J) (k : ℕ) : ℤ :=
  if k = 0 then 0
  else if h : k - 1 < m a - 1 then s ⟨a, ⟨k - 1, h⟩⟩
  else (M : ℤ)

private lemma sExt_zero {J : Type*} {m : J → ℕ} (M : ℕ) (s : SCoord J m → ℤ) (a : J) :
    sExt M s a 0 = 0 := by
  simp [sExt]

private lemma sExt_top {J : Type*} {m : J → ℕ} (M : ℕ) (s : SCoord J m → ℤ) (a : J)
    (hm : 1 ≤ m a) : sExt M s a (m a) = M := by
  have hne : m a ≠ 0 := by omega
  simp [sExt, hne]

private noncomputable def yVal {J : Type*} {m : J → ℕ}
    (M : ℕ) (s : SCoord J m → ℤ) (c : Coord J m) : ℝ :=
  ((sExt M s c.1 (c.2.val + 1) - sExt M s c.1 c.2.val : ℤ) : ℝ) / (M : ℝ)

private lemma yVal_nonneg {J : Type*} {m : J → ℕ} {M : ℕ} {s : SCoord J m → ℤ} {c : Coord J m}
    (h : sExt M s c.1 c.2.val ≤ sExt M s c.1 (c.2.val + 1)) :
    0 ≤ yVal M s c := by
  unfold yVal
  apply div_nonneg
  · exact_mod_cast sub_nonneg.mpr h
  · exact Nat.cast_nonneg M

private lemma sum_yVal {J : Type*} {m : J → ℕ} (M : ℕ) (hM : 0 < M) (hm : ∀ a, 1 ≤ m a)
    (s : SCoord J m → ℤ) (a : J) :
    ∑ r : Fin (m a), yVal M s ⟨a, r⟩ = 1 := by
  unfold yVal
  rw [← Finset.sum_div]
  have htel : ∑ r : Fin (m a), ((sExt M s a (r.val + 1) - sExt M s a r.val : ℤ) : ℝ) =
      ((sExt M s a (m a) - sExt M s a 0 : ℤ) : ℝ) := by
    have hZ : ∑ r : Fin (m a), (sExt M s a (r.val + 1) - sExt M s a r.val) =
        sExt M s a (m a) - sExt M s a 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun k => sExt M s a (k + 1) - sExt M s a k)]
      exact Finset.sum_range_sub (fun k => sExt M s a k) (m a)
    exact_mod_cast hZ
  rw [htel, sExt_top M s a (hm a), sExt_zero, sub_zero]
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  simp [hM']

private lemma sExt_eq_sum_yVal {J : Type*} {m : J → ℕ} (M : ℕ) (hM : 0 < M)
    (s : SCoord J m → ℤ) (a : J) (k : ℕ) (hk : k ≤ m a) :
    (sExt M s a k : ℝ) = (M : ℝ) * ∑ r ∈ Finset.range k,
      if hr : r < m a then yVal M s ⟨a, ⟨r, hr⟩⟩ else 0 := by
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hsum : ∑ r ∈ Finset.range k, (if hr : r < m a then yVal M s ⟨a, ⟨r, hr⟩⟩ else 0) =
      ∑ r ∈ Finset.range k, (((sExt M s a (r + 1) - sExt M s a r : ℤ) : ℝ) / (M : ℝ)) := by
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrm : r < m a := lt_of_lt_of_le (Finset.mem_range.mp hr) hk
    simp [hrm, yVal]
  rw [hsum, ← Finset.sum_div]
  have htel : ∑ r ∈ Finset.range k, ((sExt M s a (r + 1) - sExt M s a r : ℤ) : ℝ) =
      ((sExt M s a k - sExt M s a 0 : ℤ) : ℝ) := by
    have hZ := Finset.sum_range_sub (fun r => sExt M s a r) k
    exact_mod_cast hZ
  rw [htel, sExt_zero, sub_zero, mul_div_cancel₀ _ hM']

private lemma yVal_injective {J : Type*} {m : J → ℕ} (M : ℕ) (hM : 0 < M)
    {s₁ s₂ : SCoord J m → ℤ} (h : yVal M s₁ = yVal M s₂) : s₁ = s₂ := by
  funext ⟨a, r⟩
  have h1 := sExt_eq_sum_yVal M hM s₁ a (r.val + 1) (by omega)
  have h2 := sExt_eq_sum_yVal M hM s₂ a (r.val + 1) (by omega)
  have heq : (sExt M s₁ a (r.val + 1) : ℝ) = (sExt M s₂ a (r.val + 1) : ℝ) := by
    rw [h1, h2, h]
  have hZ : sExt M s₁ a (r.val + 1) = sExt M s₂ a (r.val + 1) := Int.cast_injective heq
  simpa [sExt, r.isLt] using hZ

private noncomputable def gridPtVal {J : Type*} {m : J → ℕ}
    (M : ℕ) (σ : Coord J m → Bool) (s : SCoord J m → ℤ) : Coord J m → ℝ :=
  fun c => signVal (σ c) * yVal M s c

private lemma abs_gridPtVal {J : Type*} {m : J → ℕ} {M : ℕ}
    {σ : Coord J m → Bool} {s : SCoord J m → ℤ}
    (hmono : ∀ a : J, ∀ r : Fin (m a), sExt M s a r.val ≤ sExt M s a (r.val + 1))
    (c : Coord J m) :
    |gridPtVal M σ s c| = yVal M s c := by
  simp only [gridPtVal, abs_mul, abs_signVal, one_mul]
  exact abs_of_nonneg (yVal_nonneg (hmono c.1 c.2))

private lemma gridPtVal_mem_hatY {J : Type*} {m : J → ℕ} {M : ℕ} (hM : 0 < M) (hm : ∀ a, 1 ≤ m a)
    (σ : Coord J m → Bool) (s : SCoord J m → ℤ)
    (hmono : ∀ a : J, ∀ r : Fin (m a), sExt M s a r.val ≤ sExt M s a (r.val + 1)) :
    ∀ a : J, ∑ r : Fin (m a), |gridPtVal M σ s ⟨a, r⟩| = 1 := by
  intro a
  calc ∑ r : Fin (m a), |gridPtVal M σ s ⟨a, r⟩|
      = ∑ r : Fin (m a), yVal M s ⟨a, r⟩ :=
        Finset.sum_congr rfl fun r _ => abs_gridPtVal hmono ⟨a, r⟩
    _ = 1 := sum_yVal M hM hm s a

private def kuhnVert {S : Type*} {D : ℕ} (q : S → ℤ) (π : Fin D ≃ S)
    (t : Fin (D + 1)) (c : S) : ℤ :=
  q c + if (π.symm c).val < t.val then 1 else 0

private def prismVert {S : Type*} {D : ℕ} (q : S → ℤ)
    (π : Fin (D + 1) ≃ Option S) (k : Fin (D + 2)) : Bool × (S → ℤ) :=
  (decide ((π.symm none).val < k.val),
   fun c => q c + if (π.symm (some c)).val < k.val then 1 else 0)

private def ValidKuhn {J : Type*} {m : J → ℕ} {D : ℕ} (M : ℕ)
    (q : SCoord J m → ℤ) (π : Fin D ≃ SCoord J m) : Prop :=
  ∀ (t : Fin (D + 1)) (a : J) (r : Fin (m a)),
    sExt M (kuhnVert q π t) a r.val ≤ sExt M (kuhnVert q π t) a (r.val + 1)

private def ValidPrism {J : Type*} {m : J → ℕ} {D : ℕ} (M : ℕ)
    (q : SCoord J m → ℤ) (π : Fin (D + 1) ≃ Option (SCoord J m)) : Prop :=
  ∀ (k : Fin (D + 2)) (a : J) (r : Fin (m a)),
    sExt M (prismVert q π k).2 a r.val ≤ sExt M (prismVert q π k).2 a (r.val + 1)

private lemma validKuhn_bounds {J : Type*} {m : J → ℕ} {D : ℕ} {M : ℕ}
    {q : SCoord J m → ℤ} {π : Fin D ≃ SCoord J m}
    (hv : ValidKuhn M q π) (c : SCoord J m) :
    0 ≤ q c ∧ q c < M := by
  rcases c with ⟨a, r⟩
  have hrlt : r.val < m a - 1 := r.isLt
  have hma : 1 ≤ m a := by omega
  have h0 : ∀ j : ℕ, j ≤ r.val + 1 → 0 ≤ sExt M (kuhnVert q π 0) a j := by
    intro j hj
    induction j with
    | zero => simp [sExt]
    | succ j ih =>
      have hjm : j < m a := by omega
      exact (ih (by omega)).trans (hv 0 a ⟨j, hjm⟩)
  have h1 : ∀ j : ℕ, r.val + 1 ≤ j → j ≤ m a →
      sExt M (kuhnVert q π (Fin.last D)) a (r.val + 1) ≤
        sExt M (kuhnVert q π (Fin.last D)) a j := by
    intro j hge hle
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases heq : r.val + 1 = j + 1
      · rw [heq]
      · have hjm : j < m a := by omega
        exact (ih (by omega) (by omega)).trans (hv (Fin.last D) a ⟨j, hjm⟩)
  have hlo := h0 (r.val + 1) le_rfl
  have hhi := h1 (m a) (by omega) le_rfl
  rw [sExt_top M _ a hma] at hhi
  have hs0 : sExt M (kuhnVert q π 0) a (r.val + 1) = q ⟨a, r⟩ := by
    simp [sExt, hrlt, kuhnVert]
  have hs1 : sExt M (kuhnVert q π (Fin.last D)) a (r.val + 1) = q ⟨a, r⟩ + 1 := by
    have hltD : (π.symm ⟨a, r⟩).val < D := (π.symm ⟨a, r⟩).isLt
    simp [sExt, hrlt, kuhnVert, hltD]
  omega

private lemma validPrism_bounds {J : Type*} {m : J → ℕ} {D : ℕ} {M : ℕ}
    {q : SCoord J m → ℤ} {π : Fin (D + 1) ≃ Option (SCoord J m)}
    (hv : ValidPrism M q π) (c : SCoord J m) :
    0 ≤ q c ∧ q c < M := by
  rcases c with ⟨a, r⟩
  have hrlt : r.val < m a - 1 := r.isLt
  have hma : 1 ≤ m a := by omega
  have h0 : ∀ j : ℕ, j ≤ r.val + 1 → 0 ≤ sExt M (prismVert q π 0).2 a j := by
    intro j hj
    induction j with
    | zero => simp [sExt]
    | succ j ih =>
      have hjm : j < m a := by omega
      exact (ih (by omega)).trans (hv 0 a ⟨j, hjm⟩)
  have h1 : ∀ j : ℕ, r.val + 1 ≤ j → j ≤ m a →
      sExt M (prismVert q π (Fin.last (D + 1))).2 a (r.val + 1) ≤
        sExt M (prismVert q π (Fin.last (D + 1))).2 a j := by
    intro j hge hle
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases heq : r.val + 1 = j + 1
      · rw [heq]
      · have hjm : j < m a := by omega
        exact (ih (by omega) (by omega)).trans (hv (Fin.last (D + 1)) a ⟨j, hjm⟩)
  have hlo := h0 (r.val + 1) le_rfl
  have hhi := h1 (m a) (by omega) le_rfl
  rw [sExt_top M _ a hma] at hhi
  have hs0 : sExt M (prismVert q π 0).2 a (r.val + 1) = q ⟨a, r⟩ := by
    simp [sExt, hrlt, prismVert]
  have hs1 : sExt M (prismVert q π (Fin.last (D + 1))).2 a (r.val + 1) = q ⟨a, r⟩ + 1 := by
    have hleD : (π.symm (some ⟨a, r⟩)).val ≤ D := Nat.le_of_lt_succ (π.symm (some ⟨a, r⟩)).isLt
    simp [sExt, hrlt, prismVert, hleD]
  omega

/-- Cyclic shift on `Fin (n + 1)`: `0 → 1 → ... → n → 0`. -/
private def rotShift (n : ℕ) : Equiv.Perm (Fin (n + 1)) where
  toFun j := if h : j.val < n then ⟨j.val + 1, by omega⟩ else ⟨0, Nat.succ_pos n⟩
  invFun j := if h : j.val = 0 then ⟨n, Nat.lt_succ_self n⟩ else ⟨j.val - 1, by omega⟩
  left_inv j := by
    by_cases h : j.val < n
    · simp [h]
    · have hj : j.val = n := by omega
      ext; simp [hj]
  right_inv j := by
    by_cases h : j.val = 0
    · ext; simp [h]
    · have hlt : j.val - 1 < n := by omega
      ext; simp [h, hlt]; omega

private lemma rotShift_apply_lt {n : ℕ} (j : Fin (n + 1)) (h : j.val < n) :
    (rotShift n j).val = j.val + 1 := by
  simp [rotShift, h]

private lemma rotShift_apply_last {n : ℕ} : rotShift n (Fin.last n) = 0 := by
  ext; simp [rotShift]

private lemma rotShift_symm_zero {n : ℕ} : (rotShift n).symm 0 = Fin.last n := by
  ext; simp [rotShift]

private lemma rotShift_symm_pos {n : ℕ} (j : Fin (n + 1)) (h : j.val ≠ 0) :
    ((rotShift n).symm j).val = j.val - 1 := by
  have hne : j ≠ 0 := fun hj => h (congrArg Fin.val hj)
  simp [rotShift, hne]

/-- Raw Kuhn pivot on `(q, π, p)` when `(π, p)` is NOT a top/bottom boundary facet. -/
private def rawPrismPivot {S : Type*} [DecidableEq S] {D : ℕ}
    (q : S → ℤ) (π : Fin (D + 1) ≃ Option S) (p : Fin (D + 2)) :
    (S → ℤ) × (Fin (D + 1) ≃ Option S) × Fin (D + 2) :=
  if h0 : p.val = 0 then
    match π 0 with
    | some c => (Function.update q c (q c + 1), (rotShift D).trans π, Fin.last (D + 1))
    | none => (q, π, p)
  else if hlast : p.val = D + 1 then
    match π (Fin.last D) with
    | some c => (Function.update q c (q c - 1), (rotShift D).symm.trans π, 0)
    | none => (q, π, p)
  else
    let i₁ : Fin (D + 1) := ⟨p.val - 1, by omega⟩
    let i₂ : Fin (D + 1) := ⟨p.val, by omega⟩
    (q, (Equiv.swap i₁ i₂).trans π, p)

private lemma rawPrismPivot_involutive {S : Type*} [DecidableEq S] {D : ℕ}
    (q : S → ℤ) (π : Fin (D + 1) ≃ Option S) (p : Fin (D + 2))
    (htop : ¬ (p.val = 0 ∧ π 0 = none))
    (hbot : ¬ (p.val = D + 1 ∧ π (Fin.last D) = none)) :
    let r := rawPrismPivot q π p
    rawPrismPivot r.1 r.2.1 r.2.2 = (q, π, p) := by
  by_cases h0 : p.val = 0
  · cases hπ : π 0 with
    | none => exact (htop ⟨h0, hπ⟩).elim
    | some c =>
      have hr : rawPrismPivot q π p =
          (Function.update q c (q c + 1), (rotShift D).trans π, Fin.last (D + 1)) := by
        simp [rawPrismPivot, h0, hπ]
      dsimp only
      rw [hr]
      have hrot_last : ((rotShift D).trans π) (Fin.last D) = some c := by
        simp [rotShift_apply_last, hπ]
      have hr2 : rawPrismPivot (Function.update q c (q c + 1)) ((rotShift D).trans π)
          (Fin.last (D + 1)) =
          (Function.update (Function.update q c (q c + 1)) c (Function.update q c (q c + 1) c - 1),
           (rotShift D).symm.trans ((rotShift D).trans π), 0) := by
        simp [rawPrismPivot, hrot_last]
      rw [hr2]
      have hp0 : p = 0 := Fin.ext h0
      refine Prod.ext ?_ (Prod.ext ?_ hp0.symm)
      · funext x
        by_cases hxc : x = c <;> simp [Function.update, hxc]
      · ext j; simp
  · by_cases hlast : p.val = D + 1
    · cases hπ : π (Fin.last D) with
      | none => exact (hbot ⟨hlast, hπ⟩).elim
      | some c =>
        have hr : rawPrismPivot q π p =
            (Function.update q c (q c - 1), (rotShift D).symm.trans π, 0) := by
          simp [rawPrismPivot, hlast, hπ]
        dsimp only
        rw [hr]
        have hrot0 : ((rotShift D).symm.trans π) 0 = some c := by
          simp [rotShift_symm_zero, hπ]
        have hr2 : rawPrismPivot (Function.update q c (q c - 1)) ((rotShift D).symm.trans π) 0 =
            (Function.update (Function.update q c (q c - 1)) c (Function.update q c (q c - 1) c + 1),
             (rotShift D).trans ((rotShift D).symm.trans π), Fin.last (D + 1)) := by
          simp [rawPrismPivot, hrot0]
        rw [hr2]
        have hplast : p = Fin.last (D + 1) := Fin.ext hlast
        refine Prod.ext ?_ (Prod.ext ?_ hplast.symm)
        · funext x
          by_cases hxc : x = c <;> simp [Function.update, hxc]
        · ext j; simp
    · let i₁ : Fin (D + 1) := ⟨p.val - 1, by omega⟩
      let i₂ : Fin (D + 1) := ⟨p.val, by omega⟩
      have hr : rawPrismPivot q π p = (q, (Equiv.swap i₁ i₂).trans π, p) := by
        simp [rawPrismPivot, h0, hlast, i₁, i₂]
      dsimp only
      rw [hr]
      have hr2 : rawPrismPivot q ((Equiv.swap i₁ i₂).trans π) p =
          (q, (Equiv.swap i₁ i₂).trans ((Equiv.swap i₁ i₂).trans π), p) := by
        simp [rawPrismPivot, h0, hlast, i₁, i₂]
      rw [hr2]
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      ext j; simp [Equiv.trans_apply, Equiv.swap_apply_self]

private lemma rawPrismPivot_ne_self {S : Type*} [DecidableEq S] {D : ℕ}
    (q : S → ℤ) (π : Fin (D + 1) ≃ Option S) (p : Fin (D + 2))
    (htop : ¬ (p.val = 0 ∧ π 0 = none))
    (hbot : ¬ (p.val = D + 1 ∧ π (Fin.last D) = none)) :
    rawPrismPivot q π p ≠ (q, π, p) := by
  intro heq
  by_cases h0 : p.val = 0
  · cases hπ : π 0 with
    | none => exact htop ⟨h0, hπ⟩
    | some c =>
      simp [rawPrismPivot, h0, hπ] at heq
  · by_cases hlast : p.val = D + 1
    · cases hπ : π (Fin.last D) with
      | none => exact hbot ⟨hlast, hπ⟩
      | some c =>
        simp [rawPrismPivot, hlast, hπ] at heq
    · let i₁ : Fin (D + 1) := ⟨p.val - 1, by omega⟩
      let i₂ : Fin (D + 1) := ⟨p.val, by omega⟩
      simp [rawPrismPivot, h0, hlast] at heq
      change (Equiv.swap i₁ i₂).trans π = π at heq
      have h1 := Equiv.congr_fun heq i₁
      simp only [Equiv.trans_apply, Equiv.swap_apply_left] at h1
      have h2 := π.injective h1
      have h3 := congrArg Fin.val h2
      dsimp only [i₁, i₂] at h3
      omega

private lemma rawPrismPivot_not_boundary {S : Type*} [DecidableEq S] {D : ℕ}
    (q : S → ℤ) (π : Fin (D + 1) ≃ Option S) (p : Fin (D + 2))
    (htop : ¬ (p.val = 0 ∧ π 0 = none))
    (hbot : ¬ (p.val = D + 1 ∧ π (Fin.last D) = none)) :
    let r := rawPrismPivot q π p
    ¬ (r.2.2.val = 0 ∧ r.2.1 0 = none) ∧
    ¬ (r.2.2.val = D + 1 ∧ r.2.1 (Fin.last D) = none) := by
  by_cases h0 : p.val = 0
  · cases hπ : π 0 with
    | none => exact (htop ⟨h0, hπ⟩).elim
    | some c =>
      have hr : rawPrismPivot q π p =
          (Function.update q c (q c + 1), (rotShift D).trans π, Fin.last (D + 1)) := by
        simp [rawPrismPivot, h0, hπ]
      dsimp only; rw [hr]
      constructor
      · rintro ⟨h, _⟩; simp at h
      · rintro ⟨_, h⟩; simp [rotShift_apply_last, hπ] at h
  · by_cases hlast : p.val = D + 1
    · cases hπ : π (Fin.last D) with
      | none => exact (hbot ⟨hlast, hπ⟩).elim
      | some c =>
        have hr : rawPrismPivot q π p =
            (Function.update q c (q c - 1), (rotShift D).symm.trans π, 0) := by
          simp [rawPrismPivot, hlast, hπ]
        dsimp only; rw [hr]
        constructor
        · rintro ⟨_, h⟩; simp [rotShift_symm_zero, hπ] at h
        · rintro ⟨h, _⟩; simp at h
    · let i₁ : Fin (D + 1) := ⟨p.val - 1, by omega⟩
      let i₂ : Fin (D + 1) := ⟨p.val, by omega⟩
      have hr : rawPrismPivot q π p = (q, (Equiv.swap i₁ i₂).trans π, p) := by
        simp [rawPrismPivot, h0, hlast, i₁, i₂]
      dsimp only; rw [hr]
      constructor
      · rintro ⟨h, _⟩; exact h0 h
      · rintro ⟨h, _⟩; exact hlast h

private lemma rawPrismPivot_facet_eq {S : Type*} [DecidableEq S] {D : ℕ}
    (q : S → ℤ) (π : Fin (D + 1) ≃ Option S) (p : Fin (D + 2))
    (htop : ¬ (p.val = 0 ∧ π 0 = none))
    (hbot : ¬ (p.val = D + 1 ∧ π (Fin.last D) = none))
    (j : Fin (D + 1)) :
    let r := rawPrismPivot q π p
    prismVert r.1 r.2.1 (r.2.2.succAbove j) = prismVert q π (p.succAbove j) := by
  by_cases h0 : p.val = 0
  · have hp0 : p = 0 := Fin.ext h0
    subst hp0
    cases hπ : π 0 with
    | none => exact (htop ⟨rfl, hπ⟩).elim
    | some c =>
      have hr : rawPrismPivot q π 0 =
          (Function.update q c (q c + 1), (rotShift D).trans π, Fin.last (D + 1)) := by
        simp [rawPrismPivot, hπ]
      dsimp only
      rw [hr]
      dsimp only [prismVert]
      rw [Fin.succAbove_last, Fin.succAbove_zero]
      refine Prod.ext (decide_eq_decide.mpr ?_) (funext fun x => ?_)
      · have hne0 : (π.symm none).val ≠ 0 := by
          intro h
          have : π.symm none = 0 := Fin.ext h
          have := congrArg π this
          simp [hπ] at this
        change ((rotShift D).symm (π.symm none)).val < j.castSucc.val ↔ _
        rw [rotShift_symm_pos _ hne0]
        simp only [Fin.val_castSucc, Fin.val_succ]; omega
      · change Function.update q c (q c + 1) x +
            (if ((rotShift D).symm (π.symm (some x))).val < j.castSucc.val then 1 else 0) =
            q x + (if (π.symm (some x)).val < j.succ.val then 1 else 0)
        by_cases hxc : x = c
        · subst hxc
          have hπc : π.symm (some x) = 0 := by
            apply π.injective; simpa using hπ.symm
          rw [hπc, rotShift_symm_zero, Function.update_self]
          have h1 : ¬ ((Fin.last D : Fin (D + 1)).val < j.castSucc.val) := by
            have := j.isLt; simp only [Fin.val_last, Fin.val_castSucc]; omega
          have h2 : (0 : Fin (D + 1)).val < j.succ.val := by simp
          rw [if_neg h1, if_pos h2, add_zero]
        · have hne0 : (π.symm (some x)).val ≠ 0 := by
            intro h
            have : π.symm (some x) = 0 := Fin.ext h
            have := congrArg π this
            simp [hπ, hxc] at this
          rw [Function.update_of_ne hxc, rotShift_symm_pos _ hne0]
          have hiff : (π.symm (some x)).val - 1 < j.castSucc.val ↔
              (π.symm (some x)).val < j.succ.val := by
            simp only [Fin.val_castSucc, Fin.val_succ]; omega
          simp only [hiff]
  · by_cases hlast : p.val = D + 1
    · have hpl : p = Fin.last (D + 1) := Fin.ext hlast
      subst hpl
      cases hπ : π (Fin.last D) with
      | none => exact (hbot ⟨by simp, hπ⟩).elim
      | some c =>
        have hr : rawPrismPivot q π (Fin.last (D + 1)) =
            (Function.update q c (q c - 1), (rotShift D).symm.trans π, 0) := by
          simp [rawPrismPivot, hπ]
        dsimp only
        rw [hr]
        dsimp only [prismVert]
        rw [Fin.succAbove_zero, Fin.succAbove_last]
        refine Prod.ext (decide_eq_decide.mpr ?_) (funext fun x => ?_)
        · have hlt : (π.symm none).val < D := by
            have hle := (π.symm none).isLt
            have hne : π.symm none ≠ Fin.last D := by
              intro h
              have := congrArg π h
              simp [hπ] at this
            have : (π.symm none).val ≠ D := fun h => hne (Fin.ext h)
            omega
          change (rotShift D (π.symm none)).val < j.succ.val ↔ _
          rw [rotShift_apply_lt _ hlt]
          simp only [Fin.val_succ, Fin.val_castSucc]; omega
        · change Function.update q c (q c - 1) x +
              (if (rotShift D (π.symm (some x))).val < j.succ.val then 1 else 0) =
              q x + (if (π.symm (some x)).val < j.castSucc.val then 1 else 0)
          by_cases hxc : x = c
          · subst hxc
            have hπc : π.symm (some x) = Fin.last D := by
              apply π.injective; simpa using hπ.symm
            rw [hπc, rotShift_apply_last, Function.update_self]
            have h1 : (0 : Fin (D + 1)).val < j.succ.val := by simp
            have h2 : ¬ ((Fin.last D : Fin (D + 1)).val < j.castSucc.val) := by
              have := j.isLt; simp only [Fin.val_last, Fin.val_castSucc]; omega
            rw [if_pos h1, if_neg h2]; ring
          · have hlt : (π.symm (some x)).val < D := by
              have hle := (π.symm (some x)).isLt
              have hne : π.symm (some x) ≠ Fin.last D := by
                intro h
                have := congrArg π h
                simp [hπ, hxc] at this
              have : (π.symm (some x)).val ≠ D := fun h => hne (Fin.ext h)
              omega
            rw [Function.update_of_ne hxc, rotShift_apply_lt _ hlt]
            have hiff : (π.symm (some x)).val + 1 < j.succ.val ↔
                (π.symm (some x)).val < j.castSucc.val := by
              simp only [Fin.val_succ, Fin.val_castSucc]; omega
            simp only [hiff]
    · let i₁ : Fin (D + 1) := ⟨p.val - 1, by omega⟩
      let i₂ : Fin (D + 1) := ⟨p.val, by omega⟩
      have hr : rawPrismPivot q π p = (q, (Equiv.swap i₁ i₂).trans π, p) := by
        simp [rawPrismPivot, h0, hlast, i₁, i₂]
      dsimp only
      rw [hr]
      dsimp only [prismVert]
      have hne_p : (p.succAbove j).val ≠ p.val := fun h => (Fin.succAbove_ne p j) (Fin.ext h)
      have hswap_lt : ∀ a : Fin (D + 1),
          (Equiv.swap i₁ i₂ a).val < (p.succAbove j).val ↔ a.val < (p.succAbove j).val := by
        intro a
        by_cases ha1 : a = i₁
        · subst ha1; rw [Equiv.swap_apply_left]; simp only [i₁, i₂]; omega
        · by_cases ha2 : a = i₂
          · subst ha2; rw [Equiv.swap_apply_right]; simp only [i₁, i₂]; omega
          · rw [Equiv.swap_apply_of_ne_of_ne ha1 ha2]
      refine Prod.ext (decide_eq_decide.mpr ?_) (funext fun x => ?_)
      · exact hswap_lt (π.symm none)
      · change q x + (if (Equiv.swap i₁ i₂ (π.symm (some x))).val < (p.succAbove j).val then 1 else 0) = _
        simp only [hswap_lt (π.symm (some x))]

/-- The unique coordinate whose `yVal` vanishes on the facet when `rawPrismPivot` exits `ValidPrism`. -/
private def boundaryFlipCoord {J : Type*} {m : J → ℕ} {D : ℕ}
    (π : Fin (D + 1) ≃ Option (SCoord J m)) (p : Fin (D + 2)) : Option (Coord J m) :=
  if h0 : p.val = 0 then
    match π 0 with
    | some ⟨a, r⟩ => some ⟨a, ⟨r.val + 1, by have := r.isLt; omega⟩⟩
    | none => none
  else if hlast : p.val = D + 1 then
    match π (Fin.last D) with
    | some ⟨a, r⟩ => some ⟨a, ⟨0, by have := r.isLt; omega⟩⟩
    | none => none
  else
    match π ⟨p.val - 1, by omega⟩ with
    | some ⟨a, r⟩ => some ⟨a, ⟨r.val, by have := r.isLt; omega⟩⟩
    | none => none

private lemma rawPrismPivot_not_valid_zero_coord {J : Type*} [DecidableEq J] {m : J → ℕ} {D M : ℕ}
    {q : SCoord J m → ℤ} {π : Fin (D + 1) ≃ Option (SCoord J m)} {p : Fin (D + 2)}
    (hv : ValidPrism M q π)
    (htop : ¬ (p.val = 0 ∧ π 0 = none))
    (hbot : ¬ (p.val = D + 1 ∧ π (Fin.last D) = none))
    (hnv : ¬ ValidPrism M (rawPrismPivot q π p).1 (rawPrismPivot q π p).2.1) :
    ∃ c₀ : Coord J m, boundaryFlipCoord π p = some c₀ ∧
      ∀ j : Fin (D + 1), yVal M (prismVert q π (p.succAbove j)).2 c₀ = 0 := by
  have hnot_all : ∃ (k : Fin (D + 2)) (a : J) (r : Fin (m a)),
      sExt M (prismVert (rawPrismPivot q π p).1 (rawPrismPivot q π p).2.1 k).2 a (r.val + 1) <
        sExt M (prismVert (rawPrismPivot q π p).1 (rawPrismPivot q π p).2.1 k).2 a r.val := by
    unfold ValidPrism at hnv
    push Not at hnv
    exact hnv
  obtain ⟨k, a, r, hlt⟩ := hnot_all
  -- Note: k MUST equal (rawPrismPivot q π p).2.2, because all other vertices coincide with those of (q, π)!
  have hk_eq : k = (rawPrismPivot q π p).2.2 := by
    by_contra hne
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
    have heq := rawPrismPivot_facet_eq q π p htop hbot j
    rw [heq] at hlt
    exact (hv (p.succAbove j) a r).not_gt hlt
  subst hk_eq
  by_cases h0 : p.val = 0
  · have hp0 : p = 0 := Fin.ext h0
    subst hp0
    cases hπ : π 0 with
    | none => exact (htop ⟨rfl, hπ⟩).elim
    | some c =>
      rcases c with ⟨ac, rc⟩
      have hr : rawPrismPivot q π 0 =
          (Function.update q ⟨ac, rc⟩ (q ⟨ac, rc⟩ + 1), (rotShift D).trans π, Fin.last (D + 1)) := by
        simp [rawPrismPivot, hπ]
      rw [hr] at hlt
      dsimp only at hlt
      -- At k = Fin.last (D + 1), prismVert r = q' + 1 = (q + 1) + e_{⟨ac, rc⟩}
      have hv_last : ∀ x : SCoord J m,
          (prismVert (Function.update q ⟨ac, rc⟩ (q ⟨ac, rc⟩ + 1)) ((rotShift D).trans π)
            (Fin.last (D + 1))).2 x =
          (prismVert q π (Fin.last (D + 1))).2 x + if x = ⟨ac, rc⟩ then 1 else 0 := by
        intro x
        simp only [prismVert, Fin.val_last]
        have h1 : (((rotShift D).trans π).symm (some x)).val < D + 1 :=
          (((rotShift D).trans π).symm (some x)).isLt
        have h2 : (π.symm (some x)).val < D + 1 := (π.symm (some x)).isLt
        rw [if_pos h1, if_pos h2]
        by_cases hx : x = ⟨ac, rc⟩
        · subst hx; simp [Function.update]
        · simp [Function.update, hx]
      -- Compare sExt at a, r vs a, r+1 with hv (Fin.last (D + 1)) a r
      have hbase := hv (Fin.last (D + 1)) a r
      -- The only way sExt at r exceeds sExt at r+1 is if sExt at r increased by 1, meaning a = ac and r.val = rc.val + 1!
      have hsExt_inc : ∀ b i,
          sExt M (prismVert (Function.update q ⟨ac, rc⟩ (q ⟨ac, rc⟩ + 1)) ((rotShift D).trans π)
            (Fin.last (D + 1))).2 b i =
          sExt M (prismVert q π (Fin.last (D + 1))).2 b i +
            if b = ac ∧ i = rc.val + 1 then 1 else 0 := by
        intro b i
        unfold sExt
        by_cases hi0 : i = 0
        · simp [hi0]
        · simp only [hi0, ↓reduceIte]
          by_cases hlt' : i - 1 < m b - 1
          · simp only [hlt', ↓reduceDIte, hv_last]
            have hiff : (⟨b, ⟨i - 1, hlt'⟩⟩ : SCoord J m) = ⟨ac, rc⟩ ↔ b = ac ∧ i = rc.val + 1 := by
              constructor
              · intro h
                have hb : b = ac := congrArg Sigma.fst h
                subst hb
                have hr' : (⟨i - 1, hlt'⟩ : Fin (m b - 1)) = rc := eq_of_heq (Sigma.mk.inj h).2
                have hv' : i - 1 = rc.val := congrArg Fin.val hr'
                exact ⟨rfl, by omega⟩
              · rintro ⟨rfl, hi⟩
                congr 1; exact Fin.ext (by simp [hi])
            simp only [hiff]
          · simp only [hlt', ↓reduceDIte]
            have hnot : ¬ (b = ac ∧ i = rc.val + 1) := by
              rintro ⟨rfl, rfl⟩
              exact hlt' (by simp [rc.isLt])
            simp [hnot]
      rw [hsExt_inc, hsExt_inc] at hlt
      have hac : a = ac ∧ r.val = rc.val + 1 := by
        by_contra hnot
        simp only [hnot, ↓reduceIte, add_zero] at hlt
        split_ifs at hlt <;> omega
      rcases hac with ⟨rfl, hr_eq⟩
      -- Also we must have r.val + 1 = m a (otherwise q⟨a, rc⟩ + 1 ≤ q⟨a, rc + 1⟩ from vertex 1!)
      have hrm : rc.val + 1 = m a - 1 := by
        by_contra hne
        have hlt_rc : rc.val + 1 < m a - 1 := by have := rc.isLt; omega
        have hv1 := hv 1 a ⟨rc.val + 1, by omega⟩
        have hπc : π.symm (some ⟨a, rc⟩) = 0 := by apply π.injective; simpa using hπ.symm
        have hne_next : (⟨a, ⟨rc.val + 1, hlt_rc⟩⟩ : SCoord J m) ≠ ⟨a, rc⟩ := by
          intro h; have := congrArg (fun z : SCoord J m => z.2.val) h; simp at this
        have hne0 : π.symm (some ⟨a, ⟨rc.val + 1, hlt_rc⟩⟩) ≠ 0 := by
          intro h0'
          have := congrArg π h0'
          simp [hπ] at this
          exact hne_next (congrArg (Sigma.mk a) this)
        have hs1 : sExt M (prismVert q π 1).2 a (rc.val + 1) = q ⟨a, rc⟩ + 1 := by
          simp [sExt, rc.isLt, prismVert, hπc]
        have hs2 : sExt M (prismVert q π 1).2 a (rc.val + 2) = q ⟨a, ⟨rc.val + 1, hlt_rc⟩⟩ := by
          simp [sExt, hlt_rc, prismVert, hne0]
        rw [hs1, hs2] at hv1
        have hs3 : sExt M (prismVert q π (Fin.last (D + 1))).2 a (rc.val + 1) = q ⟨a, rc⟩ + 1 := by
          have hleD : (π.symm (some ⟨a, rc⟩)).val ≤ D := Nat.le_of_lt_succ (π.symm _).isLt
          simp [sExt, rc.isLt, prismVert, hleD]
        have hs4 : sExt M (prismVert q π (Fin.last (D + 1))).2 a (rc.val + 2) =
            q ⟨a, ⟨rc.val + 1, hlt_rc⟩⟩ + 1 := by
          have hleD : (π.symm (some ⟨a, ⟨rc.val + 1, hlt_rc⟩⟩)).val ≤ D :=
            Nat.le_of_lt_succ (π.symm _).isLt
          simp [sExt, hlt_rc, prismVert, hleD]
        rw [hr_eq, hs3, hs4] at hlt
        simp at hlt
        omega
      -- Now we know q ⟨a, rc⟩ + 1 = M!
      have hqM : q ⟨a, rc⟩ + 1 = (M : ℤ) := by
        have hleD : (π.symm (some ⟨a, rc⟩)).val ≤ D := Nat.le_of_lt_succ (π.symm _).isLt
        have hs3 : sExt M (prismVert q π (Fin.last (D + 1))).2 a (rc.val + 1) = q ⟨a, rc⟩ + 1 := by
          simp [sExt, rc.isLt, prismVert, hleD]
        have hs4 : sExt M (prismVert q π (Fin.last (D + 1))).2 a (rc.val + 2) = (M : ℤ) := by
          have : rc.val + 2 = m a := by have := rc.isLt; omega
          rw [this]; exact sExt_top M _ a (by have := rc.isLt; omega)
        rw [hr_eq, hs3, hs4] at hbase hlt
        simp at hlt
        omega
      refine ⟨⟨a, ⟨rc.val + 1, by have := rc.isLt; omega⟩⟩, by simp [boundaryFlipCoord, hπ], fun j => ?_⟩
      unfold yVal
      have hπc : π.symm (some ⟨a, rc⟩) = 0 := by apply π.injective; simpa using hπ.symm
      have hsL : sExt M (prismVert q π ((0 : Fin (D + 2)).succAbove j)).2 a (rc.val + 1) =
          q ⟨a, rc⟩ + 1 := by
        simp [sExt, rc.isLt, prismVert, hπc]
      have hsR : sExt M (prismVert q π ((0 : Fin (D + 2)).succAbove j)).2 a (rc.val + 2) = (M : ℤ) := by
        have : rc.val + 2 = m a := by have := rc.isLt; omega
        rw [this]; exact sExt_top M _ a (by have := rc.isLt; omega)
      simp only [hsL, hsR, hqM, sub_self, Int.cast_zero, zero_div]
  · by_cases hlast : p.val = D + 1
    · have hpl : p = Fin.last (D + 1) := Fin.ext hlast
      subst hpl
      cases hπ : π (Fin.last D) with
      | none => exact (hbot ⟨by simp, hπ⟩).elim
      | some c =>
        rcases c with ⟨ac, rc⟩
        have hr : rawPrismPivot q π (Fin.last (D + 1)) =
            (Function.update q ⟨ac, rc⟩ (q ⟨ac, rc⟩ - 1), (rotShift D).symm.trans π, 0) := by
          simp [rawPrismPivot, hπ]
        rw [hr] at hlt
        dsimp only at hlt
        have hv_zero : ∀ x : SCoord J m,
            (prismVert (Function.update q ⟨ac, rc⟩ (q ⟨ac, rc⟩ - 1)) ((rotShift D).symm.trans π) 0).2 x =
            (prismVert q π 0).2 x - if x = ⟨ac, rc⟩ then 1 else 0 := by
          intro x
          simp only [prismVert, Fin.val_zero, Nat.not_lt_zero, ↓reduceIte, add_zero]
          by_cases hx : x = ⟨ac, rc⟩
          · subst hx; simp [Function.update]
          · simp [Function.update, hx]
        have hsExt_dec : ∀ b i,
            sExt M (prismVert (Function.update q ⟨ac, rc⟩ (q ⟨ac, rc⟩ - 1))
              ((rotShift D).symm.trans π) 0).2 b i =
            sExt M (prismVert q π 0).2 b i - if b = ac ∧ i = rc.val + 1 then 1 else 0 := by
          intro b i
          unfold sExt
          by_cases hi0 : i = 0
          · simp [hi0]
          · simp only [hi0, ↓reduceIte]
            by_cases hlt' : i - 1 < m b - 1
            · simp only [hlt', ↓reduceDIte, hv_zero]
              have hiff : (⟨b, ⟨i - 1, hlt'⟩⟩ : SCoord J m) = ⟨ac, rc⟩ ↔ b = ac ∧ i = rc.val + 1 := by
                constructor
                · intro h
                  have hb : b = ac := congrArg Sigma.fst h
                  subst hb
                  have hr' : (⟨i - 1, hlt'⟩ : Fin (m b - 1)) = rc := eq_of_heq (Sigma.mk.inj h).2
                  have hv' : i - 1 = rc.val := congrArg Fin.val hr'
                  exact ⟨rfl, by omega⟩
                · rintro ⟨rfl, hi⟩; congr 1; exact Fin.ext (by simp [hi])
              simp only [hiff]
            · simp only [hlt', ↓reduceDIte]
              have hnot : ¬ (b = ac ∧ i = rc.val + 1) := by
                rintro ⟨rfl, rfl⟩; exact hlt' (by simp [rc.isLt])
              simp [hnot]
        have hbase := hv 0 a r
        rw [hsExt_dec, hsExt_dec] at hlt
        have hac : a = ac ∧ r.val + 1 = rc.val + 1 := by
          by_contra hnot
          simp only [hnot, ↓reduceIte, sub_zero] at hlt
          split_ifs at hlt <;> omega
        rcases hac with ⟨rfl, hr_eq⟩
        have hr_eq' : r.val = rc.val := by omega
        -- Must have rc.val = 0 (otherwise at vertex D, ⟨a, rc - 1⟩ is incremented while ⟨a, rc⟩ is not!)
        have hrc0 : rc.val = 0 := by
          by_contra hne
          have hlt_prev : rc.val - 1 < m a - 1 := by have := rc.isLt; omega
          have hvD := hv ⟨D, by omega⟩ a ⟨rc.val, by have := rc.isLt; omega⟩
          have hπc : π.symm (some ⟨a, rc⟩) = Fin.last D := by
            apply π.injective; simpa using hπ.symm
          have hne_prev : (⟨a, ⟨rc.val - 1, hlt_prev⟩⟩ : SCoord J m) ≠ ⟨a, rc⟩ := by
            intro h; have := congrArg (fun z : SCoord J m => z.2.val) h; simp at this; omega
          have hltD_prev : (π.symm (some ⟨a, ⟨rc.val - 1, hlt_prev⟩⟩)).val < D := by
            have hle := (π.symm (some ⟨a, ⟨rc.val - 1, hlt_prev⟩⟩)).isLt
            have hne' : π.symm (some ⟨a, ⟨rc.val - 1, hlt_prev⟩⟩) ≠ Fin.last D := by
              intro h; have := congrArg π h; simp [hπ] at this; exact hne_prev (congrArg (Sigma.mk a) this)
            have : (π.symm (some ⟨a, ⟨rc.val - 1, hlt_prev⟩⟩)).val ≠ D := fun h => hne' (Fin.ext h)
            omega
          have hs1 : sExt M (prismVert q π ⟨D, by omega⟩).2 a rc.val =
              q ⟨a, ⟨rc.val - 1, hlt_prev⟩⟩ + 1 := by
            simp [sExt, hne, hlt_prev, prismVert, hltD_prev]
          have hs2 : sExt M (prismVert q π ⟨D, by omega⟩).2 a (rc.val + 1) = q ⟨a, rc⟩ := by
            simp [sExt, rc.isLt, prismVert, hπc]
          rw [hs1, hs2] at hvD
          have hs3 : sExt M (prismVert q π 0).2 a rc.val = q ⟨a, ⟨rc.val - 1, hlt_prev⟩⟩ := by
            simp [sExt, hne, hlt_prev, prismVert]
          have hs4 : sExt M (prismVert q π 0).2 a (rc.val + 1) = q ⟨a, rc⟩ := by
            simp [sExt, rc.isLt, prismVert]
          rw [hr_eq', hs3, hs4] at hlt
          simp at hlt
          omega
        have hq0 : q ⟨a, rc⟩ = 0 := by
          have hs3 : sExt M (prismVert q π 0).2 a 0 = 0 := sExt_zero M _ a
          have hs4 : sExt M (prismVert q π 0).2 a 1 = q ⟨a, rc⟩ := by
            have h1 : (0 : ℕ) < m a - 1 := by have := rc.isLt; omega
            have hrc_eq : rc = ⟨0, h1⟩ := Fin.ext hrc0
            simp [sExt, h1, ← hrc_eq, prismVert]
          rw [hr_eq', hrc0, hs3, hs4] at hbase hlt
          simp at hlt
          omega
        refine ⟨⟨a, ⟨0, by have := rc.isLt; omega⟩⟩, by simp [boundaryFlipCoord, hπ], fun j => ?_⟩
        unfold yVal
        have hπc : π.symm (some ⟨a, rc⟩) = Fin.last D := by
          apply π.injective; simpa using hπ.symm
        have h1 : (0 : ℕ) < m a - 1 := by have := rc.isLt; omega
        have hrc_eq : rc = ⟨0, h1⟩ := Fin.ext hrc0
        have hsL : sExt M (prismVert q π ((Fin.last (D + 1)).succAbove j)).2 a 0 = 0 := sExt_zero M _ a
        have hsR : sExt M (prismVert q π ((Fin.last (D + 1)).succAbove j)).2 a 1 = 0 := by
          simp [sExt, h1, ← hrc_eq, prismVert, Fin.succAbove_last, hπc, hq0, Fin.le_last]
        simp only [hsL, hsR, sub_self, Int.cast_zero, zero_div]
    · -- Interior swap: 0 < p.val < D + 1
      let i₁ : Fin (D + 1) := ⟨p.val - 1, by omega⟩
      let i₂ : Fin (D + 1) := ⟨p.val, by omega⟩
      have hr : rawPrismPivot q π p = (q, (Equiv.swap i₁ i₂).trans π, p) := by
        simp [rawPrismPivot, h0, hlast, i₁, i₂]
      rw [hr] at hlt
      dsimp only at hlt
      -- At k = p, compare prismVert q π' p with prismVert q π 0 (= q)
      have h0_le : sExt M (prismVert q π 0).2 a r.val ≤ sExt M (prismVert q π 0).2 a (r.val + 1) :=
        hv 0 a r
      have hsExt_bound : ∀ (π' : Fin (D + 1) ≃ Option (SCoord J m)) (kk : Fin (D + 2)) (i : ℕ),
          sExt M (prismVert q π 0).2 a i ≤ sExt M (prismVert q π' kk).2 a i ∧
          sExt M (prismVert q π' kk).2 a i ≤ sExt M (prismVert q π 0).2 a i + 1 := by
        intro π' kk i
        unfold sExt
        by_cases hi0 : i = 0
        · simp [hi0]
        · simp only [hi0, ↓reduceIte]
          by_cases hlt' : i - 1 < m a - 1
          · simp only [hlt', ↓reduceDIte, prismVert, Fin.val_zero, Nat.not_lt_zero, ↓reduceIte, add_zero]
            split_ifs <;> omega
          · simp [hlt']
      have hb1 := hsExt_bound ((Equiv.swap i₁ i₂).trans π) p r.val
      have hb2 := hsExt_bound ((Equiv.swap i₁ i₂).trans π) p (r.val + 1)
      -- Therefore sExt(q, r) = sExt(q, r+1), sExt(v'_p, r) = sExt(q, r) + 1, sExt(v'_p, r+1) = sExt(q, r+1)!
      have heq_q : sExt M (prismVert q π 0).2 a r.val = sExt M (prismVert q π 0).2 a (r.val + 1) := by
        omega
      have hinc_L : sExt M (prismVert q ((Equiv.swap i₁ i₂).trans π) p).2 a r.val =
          sExt M (prismVert q π 0).2 a r.val + 1 := by omega
      have hno_R : sExt M (prismVert q ((Equiv.swap i₁ i₂).trans π) p).2 a (r.val + 1) =
          sExt M (prismVert q π 0).2 a (r.val + 1) := by omega
      -- Since sExt at r increased, r.val ≠ 0 and r.val - 1 < m a - 1
      have hr_pos : r.val ≠ 0 := by
        intro h; rw [h, sExt_zero, sExt_zero] at hinc_L; omega
      have hr_lt_prev : r.val - 1 < m a - 1 := by have := r.isLt; omega
      -- Also r.val < m a - 1! (Otherwise sExt at r+1 is M, so sExt(q, r) = M, contradicting validPrism_bounds!)
      have hr_lt : r.val < m a - 1 := by
        by_contra hge
        have htop_eq : sExt M (prismVert q π 0).2 a (r.val + 1) = (M : ℤ) := by
          simp [sExt, hge]
        have hL_eq : sExt M (prismVert q π 0).2 a r.val = q ⟨a, ⟨r.val - 1, hr_lt_prev⟩⟩ := by
          simp [sExt, hr_pos, hr_lt_prev, prismVert]
        have hbnd := (validPrism_bounds hv ⟨a, ⟨r.val - 1, hr_lt_prev⟩⟩).2
        omega
      -- Let c_prev = ⟨a, r-1⟩ and c_curr = ⟨a, r⟩.
      let c_prev : SCoord J m := ⟨a, ⟨r.val - 1, hr_lt_prev⟩⟩
      let c_curr : SCoord J m := ⟨a, ⟨r.val, hr_lt⟩⟩
      have hq_eq : q c_prev = q c_curr := by
        have h1 : sExt M (prismVert q π 0).2 a r.val = q c_prev := by
          simp [sExt, hr_pos, hr_lt_prev, prismVert, c_prev]
        have h2 : sExt M (prismVert q π 0).2 a (r.val + 1) = q c_curr := by
          simp [sExt, hr_lt, prismVert, c_curr]
        omega
      -- From hinc_L and hno_R: in π' = swap i₁ i₂ ∘ π, idx'(c_prev) < p and p ≤ idx'(c_curr)
      have hidx'_prev : (Equiv.swap i₁ i₂ (π.symm (some c_prev))).val < p.val := by
        by_contra hge
        have h1 : sExt M (prismVert q ((Equiv.swap i₁ i₂).trans π) p).2 a r.val = q c_prev := by
          simp [sExt, hr_pos, hr_lt_prev, prismVert, c_prev, hge]
        have h2 : sExt M (prismVert q π 0).2 a r.val = q c_prev := by
          simp [sExt, hr_pos, hr_lt_prev, prismVert, c_prev]
        omega
      have hidx'_curr : ¬ ((Equiv.swap i₁ i₂ (π.symm (some c_curr))).val < p.val) := by
        intro hlt'
        have h1 : sExt M (prismVert q ((Equiv.swap i₁ i₂).trans π) p).2 a (r.val + 1) = q c_curr + 1 := by
          simp [sExt, hr_lt, prismVert, c_curr, hlt']
        have h2 : sExt M (prismVert q π 0).2 a (r.val + 1) = q c_curr := by
          simp [sExt, hr_lt, prismVert, c_curr]
        omega
      -- Meanwhile in π (which is ValidPrism!), for EVERY kk : Fin (D + 2), we CANNOT have idx(c_prev) < kk ≤ idx(c_curr)!
      -- Therefore idx(c_curr) < idx(c_prev)!
      have hidx_ord : (π.symm (some c_curr)).val < (π.symm (some c_prev)).val := by
        by_contra hge
        have hne : π.symm (some c_curr) ≠ π.symm (some c_prev) := by
          intro h
          have := congrArg (fun z : Option (SCoord J m) => z) (π.symm.injective h)
          have h2 : c_curr = c_prev := Option.some.inj this
          have h3 := congrArg (fun z : SCoord J m => z.2.val) h2
          simp [c_curr, c_prev] at h3; omega
        have hlt_orig : (π.symm (some c_prev)).val < (π.symm (some c_curr)).val := by
          have : (π.symm (some c_curr)).val ≠ (π.symm (some c_prev)).val :=
            fun h => hne (Fin.ext h)
          omega
        let kk : Fin (D + 2) := ⟨(π.symm (some c_prev)).val + 1, by
          have := (π.symm (some c_prev)).isLt; omega⟩
        have hvk := hv kk a r
        have h1 : sExt M (prismVert q π kk).2 a r.val = q c_prev + 1 := by
          have hlt1 : (π.symm (some c_prev)).val < kk.val := by simp [kk]
          simp [sExt, hr_pos, hr_lt_prev, prismVert, c_prev, hlt1]
        have h2 : sExt M (prismVert q π kk).2 a (r.val + 1) = q c_curr := by
          have hnot2 : ¬ ((π.symm (some c_curr)).val < kk.val) := by simp [kk]; omega
          simp [sExt, hr_lt, prismVert, c_curr, hnot2]
        omega
      -- Now swap i₁ i₂ ONLY moves i₁ (val = p-1) and i₂ (val = p)!
      -- Since idx(c_curr) < idx(c_prev), and after swap i₁ i₂ we have idx'(c_prev) < p ≤ idx'(c_curr):
      -- we MUST have π.symm (some c_curr) = i₁ and π.symm (some c_prev) = i₂!
      have hcurr_eq : π.symm (some c_curr) = i₁ := by
        by_contra hne1
        have hi1 : i₁.val = p.val - 1 := rfl
        have hi2 : i₂.val = p.val := rfl
        by_cases hne2 : π.symm (some c_curr) = i₂
        · rw [hne2, Equiv.swap_apply_right] at hidx'_curr
          exact hidx'_curr (by omega)
        · rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2] at hidx'_curr
          have hp_ne1 : π.symm (some c_prev) ≠ i₁ := by
            intro h; rw [h, hi1] at hidx_ord; omega
          have hp_ne2 : π.symm (some c_prev) ≠ i₂ := by
            intro h; rw [h, hi2] at hidx_ord; omega
          rw [Equiv.swap_apply_of_ne_of_ne hp_ne1 hp_ne2] at hidx'_prev
          omega
      have hprev_eq : π.symm (some c_prev) = i₂ := by
        by_contra hne2
        have hne1 : π.symm (some c_prev) ≠ i₁ := by
          intro h; rw [h, hcurr_eq] at hidx_ord; exact lt_irrefl _ hidx_ord
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2] at hidx'_prev
        rw [hcurr_eq] at hidx_ord
        have h1 : i₁.val = p.val - 1 := rfl
        rw [h1] at hidx_ord
        have : (π.symm (some c_prev)).val ≠ p.val := fun h => hne2 (Fin.ext h)
        omega
      have hπi₁ : π i₁ = some c_curr := by rw [← hcurr_eq, Equiv.apply_symm_apply]
      refine ⟨⟨a, r⟩, ?_, fun j => ?_⟩
      · have hbf : boundaryFlipCoord π p = some ⟨a, ⟨r.val, by have := r.isLt; omega⟩⟩ := by
          simp [boundaryFlipCoord, h0, hlast, i₁, hπi₁, c_curr]
        exact hbf
      · unfold yVal
        have hne_p : (p.succAbove j).val ≠ p.val := fun h => (Fin.succAbove_ne p j) (Fin.ext h)
        have hiff : (π.symm (some c_prev)).val < (p.succAbove j).val ↔
            (π.symm (some c_curr)).val < (p.succAbove j).val := by
          rw [hprev_eq, hcurr_eq]; simp only [i₁, i₂]; omega
        have hs1 : sExt M (prismVert q π (p.succAbove j)).2 a r.val =
            q c_prev + if (π.symm (some c_prev)).val < (p.succAbove j).val then 1 else 0 := by
          simp [sExt, hr_pos, hr_lt_prev, prismVert, c_prev]
        have hs2 : sExt M (prismVert q π (p.succAbove j)).2 a (r.val + 1) =
            q c_curr + if (π.symm (some c_curr)).val < (p.succAbove j).val then 1 else 0 := by
          simp [sExt, hr_lt, prismVert, c_curr]
        simp only [hs1, hs2, hq_eq, hiff, sub_self, Int.cast_zero, zero_div]


/-- Embed `Fin D ≃ S` into `Fin (D + 1) ≃ Option S` by placing `none` at `0`. -/
private def addNoneZero {S : Type*} {D : ℕ} (π : Fin D ≃ S) : Fin (D + 1) ≃ Option S where
  toFun := Fin.cases none (fun j => some (π j))
  invFun o := match o with | none => 0 | some c => (π.symm c).succ
  left_inv k := by refine Fin.cases ?_ ?_ k <;> simp
  right_inv o := by cases o <;> simp

/-- Embed `Fin D ≃ S` into `Fin (D + 1) ≃ Option S` by placing `none` at `Fin.last D`. -/
private def addNoneLast {S : Type*} {D : ℕ} (π : Fin D ≃ S) : Fin (D + 1) ≃ Option S where
  toFun := Fin.lastCases none (fun j => some (π j))
  invFun o := match o with | none => Fin.last D | some c => (π.symm c).castSucc
  left_inv k := by refine Fin.lastCases ?_ ?_ k <;> simp
  right_inv o := by cases o <;> simp

private lemma addNoneZero_apply_zero {S : Type*} {D : ℕ} (π : Fin D ≃ S) :
    addNoneZero π 0 = none := rfl

private lemma addNoneLast_apply_last {S : Type*} {D : ℕ} (π : Fin D ≃ S) :
    addNoneLast π (Fin.last D) = none := by
  simp [addNoneLast]

private lemma addNoneZero_injective {S : Type*} {D : ℕ} :
    Function.Injective (addNoneZero (S := S) (D := D)) := by
  intro π₁ π₂ h
  ext j
  have := Equiv.congr_fun h j.succ
  simpa [addNoneZero] using this

private lemma addNoneLast_injective {S : Type*} {D : ℕ} :
    Function.Injective (addNoneLast (S := S) (D := D)) := by
  intro π₁ π₂ h
  ext j
  have := Equiv.congr_fun h j.castSucc
  simpa [addNoneLast] using this

private lemma exists_addNoneZero {S : Type*} {D : ℕ} (π : Fin (D + 1) ≃ Option S)
    (h0 : π 0 = none) : ∃ π₀ : Fin D ≃ S, addNoneZero π₀ = π := by
  have hne : ∀ j : Fin D, π j.succ ≠ none := by
    intro j h
    have := π.injective (h.trans h0.symm)
    exact Fin.succ_ne_zero j this
  let toF : Fin D → S := fun j => (π j.succ).get (Option.isSome_iff_ne_none.mpr (hne j))
  have htoF : ∀ j : Fin D, some (toF j) = π j.succ := fun j => Option.some_get _
  have hsymm_ne0 : ∀ c : S, π.symm (some c) ≠ 0 := by
    intro c h
    have := congrArg π h
    simp [h0] at this
  let invF : S → Fin D := fun c => (π.symm (some c)).pred (hsymm_ne0 c)
  refine ⟨⟨toF, invF, ?_, ?_⟩, ?_⟩
  · intro j
    apply Fin.succ_injective
    simp only [invF, Fin.succ_pred, htoF, Equiv.symm_apply_apply]
  · intro c
    apply Option.some.inj
    rw [htoF]
    simp only [invF, Fin.succ_pred, Equiv.apply_symm_apply]
  · ext k
    refine Fin.cases ?_ ?_ k
    · simp [addNoneZero, h0]
    · intro j; simp [addNoneZero, htoF]

private lemma exists_addNoneLast {S : Type*} {D : ℕ} (π : Fin (D + 1) ≃ Option S)
    (hl : π (Fin.last D) = none) : ∃ π₀ : Fin D ≃ S, addNoneLast π₀ = π := by
  have hne : ∀ j : Fin D, π j.castSucc ≠ none := by
    intro j h
    have := π.injective (h.trans hl.symm)
    exact (Fin.castSucc_lt_last j).ne this
  let toF : Fin D → S := fun j => (π j.castSucc).get (Option.isSome_iff_ne_none.mpr (hne j))
  have htoF : ∀ j : Fin D, some (toF j) = π j.castSucc := fun j => Option.some_get _
  have hsymm_nel : ∀ c : S, π.symm (some c) ≠ Fin.last D := by
    intro c h
    have := congrArg π h
    simp [hl] at this
  let invF : S → Fin D := fun c => (π.symm (some c)).castPred (hsymm_nel c)
  refine ⟨⟨toF, invF, ?_, ?_⟩, ?_⟩
  · intro j
    apply Fin.castSucc_injective
    simp only [invF, Fin.castSucc_castPred, htoF, Equiv.symm_apply_apply]
  · intro c
    apply Option.some.inj
    rw [htoF]
    simp only [invF, Fin.castSucc_castPred, Equiv.apply_symm_apply]
  · ext k
    refine Fin.lastCases ?_ ?_ k
    · simp [addNoneLast, hl]
    · intro j; simp [addNoneLast, htoF]

private lemma prismVert_addNoneZero {S : Type*} {D : ℕ} (q : S → ℤ) (π₀ : Fin D ≃ S)
    (j : Fin (D + 1)) :
    prismVert q (addNoneZero π₀) ((0 : Fin (D + 2)).succAbove j) = (true, kuhnVert q π₀ j) := by
  refine Prod.ext ?_ (funext fun c => ?_)
  · simp [prismVert, addNoneZero]
  · simp only [prismVert, kuhnVert, Fin.succAbove_zero]
    have hsymm : (addNoneZero π₀).symm (some c) = (π₀.symm c).succ := rfl
    rw [hsymm]
    simp only [Fin.val_succ, add_lt_add_iff_right]

private lemma prismVert_addNoneLast {S : Type*} {D : ℕ} (q : S → ℤ) (π₀ : Fin D ≃ S)
    (j : Fin (D + 1)) :
    prismVert q (addNoneLast π₀) ((Fin.last (D + 1)).succAbove j) = (false, kuhnVert q π₀ j) := by
  refine Prod.ext ?_ (funext fun c => ?_)
  · simp only [prismVert, Fin.succAbove_last]
    have hsymm : (addNoneLast π₀).symm none = Fin.last D := rfl
    rw [hsymm]
    have := j.isLt; simp only [Fin.val_last, Fin.val_castSucc, decide_eq_false_iff_not]; omega
  · simp only [prismVert, kuhnVert, Fin.succAbove_last]
    have hsymm : (addNoneLast π₀).symm (some c) = (π₀.symm c).castSucc := rfl
    rw [hsymm]
    simp only [Fin.val_castSucc]

private lemma validPrism_addNoneZero_iff {J : Type*} {m : J → ℕ} {D M : ℕ}
    (q : SCoord J m → ℤ) (π₀ : Fin D ≃ SCoord J m) :
    ValidPrism M q (addNoneZero π₀) ↔ ValidKuhn M q π₀ := by
  constructor
  · intro hv t a r
    have h1 := hv ((0 : Fin (D + 2)).succAbove t) a r
    rw [prismVert_addNoneZero] at h1
    exact h1
  · intro hv k a r
    refine Fin.cases ?_ ?_ k
    · have h0 := hv 0 a r
      have heq : (prismVert q (addNoneZero π₀) 0).2 = kuhnVert q π₀ 0 := by
        funext c; simp [prismVert, kuhnVert]
      rw [heq]; exact h0
    · intro j
      have h1 : (prismVert q (addNoneZero π₀) j.succ).2 = kuhnVert q π₀ j := by
        have := prismVert_addNoneZero q π₀ j
        rw [Fin.succAbove_zero] at this
        exact congrArg Prod.snd this
      rw [h1]; exact hv j a r

private lemma validPrism_addNoneLast_iff {J : Type*} {m : J → ℕ} {D M : ℕ}
    (q : SCoord J m → ℤ) (π₀ : Fin D ≃ SCoord J m) :
    ValidPrism M q (addNoneLast π₀) ↔ ValidKuhn M q π₀ := by
  constructor
  · intro hv t a r
    have h1 := hv ((Fin.last (D + 1)).succAbove t) a r
    rw [prismVert_addNoneLast] at h1
    exact h1
  · intro hv k a r
    refine Fin.lastCases ?_ ?_ k
    · have hl := hv (Fin.last D) a r
      have heq : (prismVert q (addNoneLast π₀) (Fin.last (D + 1))).2 = kuhnVert q π₀ (Fin.last D) := by
        funext c
        simp only [prismVert, kuhnVert, Fin.val_last]
        have h1 : ((addNoneLast π₀).symm (some c)).val < D + 1 :=
          ((addNoneLast π₀).symm (some c)).isLt
        have h2 : (π₀.symm c).val < D := (π₀.symm c).isLt
        rw [if_pos h1, if_pos h2]
      rw [heq]; exact hl
    · intro j
      have h1 : (prismVert q (addNoneLast π₀) j.castSucc).2 = kuhnVert q π₀ j := by
        have := prismVert_addNoneLast q π₀ j
        rw [Fin.succAbove_last] at this
        exact congrArg Prod.snd this
      rw [h1]; exact hv j a r

/-- Theorem 2A: Global prism parity modulo a free sign-flip group `G` of minimum weight `≥ 2`. -/
private theorem globalPrism_bottom_dvd {J : Type*} [Fintype J] [DecidableEq J]
    {m : J → ℕ} {D M : ℕ}
    {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (mask : G → Coord J m → Bool)
    (hmask1 : ∀ c, mask 1 c = false)
    (hmask_mul : ∀ g h c, mask (g * h) c = xor (mask g c) (mask h c))
    (hmask_wt : ∀ g : G, g ≠ 1 → 2 ≤ (Finset.univ.filter (fun c => mask g c = true)).card)
    (η : G → Bool)
    (f : Bool → (Coord J m → ℝ) → (Fin D → ℝ))
    (heq : ∀ t g x, f t (fun c => signVal (mask g c) * x c) = signVal (η g) • f t x)
    (hgp : ∀ (σ : Coord J m → Bool) (q : SCoord J m → Fin M)
        (π : Fin (D + 1) ≃ Option (SCoord J m)),
        ValidPrism M (fun c => (q c : ℤ)) π →
        ∀ i j : Fin (D + 2), i ≠ j →
          LinearIndependent ℝ (fun k : {k : Fin (D + 2) // k ≠ i ∧ k ≠ j} =>
            let v := prismVert (fun c => (q c : ℤ)) π k.val
            f v.1 (gridPtVal M σ v.2)))
    (htop_empty : ∀ (σ : Coord J m → Bool) (q : SCoord J m → Fin M) (π : Fin D ≃ SCoord J m),
        ValidKuhn M (fun c => (q c : ℤ)) π →
        ¬ HasZeroSimplex (fun t => f true (gridPtVal M σ (kuhnVert (fun c => (q c : ℤ)) π t)))) :
    2 * Fintype.card G ∣
      (Finset.univ.filter (fun s : (Coord J m → Bool) × (SCoord J m → Fin M) × (Fin D ≃ SCoord J m) =>
        ValidKuhn M (fun c => (s.2.1 c : ℤ)) s.2.2 ∧
        HasZeroSimplex (fun t => f false (gridPtVal M s.1 (kuhnVert (fun c => (s.2.1 c : ℤ)) s.2.2 t))))).card := by
  let qZ : (SCoord J m → Fin M) → (SCoord J m → ℤ) := fun q c => (q c : ℤ)
  let actSign : G → (Coord J m → Bool) → (Coord J m → Bool) :=
    fun g σ c => xor (mask g c) (σ c)
  have hactSign1 : ∀ σ, actSign 1 σ = σ := by
    intro σ; funext c; simp [actSign, hmask1]
  have hactSign_mul : ∀ g h σ, actSign (g * h) σ = actSign g (actSign h σ) := by
    intro g h σ; funext c; simp [actSign, hmask_mul]
  have hactSign_free : ∀ g h σ, actSign g σ = actSign h σ → g = h := by
    intro g h σ hgh
    by_contra hne
    have hne1 : g⁻¹ * h ≠ 1 := by
      intro heq1; exact hne (inv_mul_eq_one.mp heq1)
    have hwt := hmask_wt (g⁻¹ * h) hne1
    have hall_false : ∀ c, mask (g⁻¹ * h) c = false := by
      intro c
      have hc := congrFun hgh c
      have hsame : mask g c = mask h c := by
        dsimp only [actSign] at hc
        revert hc; cases mask g c <;> cases mask h c <;> cases σ c <;> decide
      have hinv : mask g⁻¹ c = mask g c := by
        have h1 := hmask_mul g⁻¹ g c
        rw [inv_mul_cancel, hmask1] at h1
        revert h1; cases mask g⁻¹ c <;> cases mask g c <;> decide
      rw [hmask_mul, hinv, hsame]
      cases mask h c <;> rfl
    have hempty : Finset.univ.filter (fun c => mask (g⁻¹ * h) c = true) = ∅ := by
      ext c; simp [hall_false c]
    rw [hempty, Finset.card_empty] at hwt
    omega
  have hf_actSign : ∀ t g σ s,
      f t (gridPtVal M (actSign g σ) s) = signVal (η g) • f t (gridPtVal M σ s) := by
    intro t g σ s
    have hgrid : gridPtVal M (actSign g σ) s =
        fun c => signVal (mask g c) * gridPtVal M σ s c := by
      funext c; simp [gridPtVal, actSign, signVal_xor, mul_assoc]
    rw [hgrid, heq]
  have hhasZeroFacet_actSign : ∀ g σ q π p,
      HasZeroFacet (fun k => let v := prismVert (qZ q) π k; f v.1 (gridPtVal M (actSign g σ) v.2)) p ↔
      HasZeroFacet (fun k => let v := prismVert (qZ q) π k; f v.1 (gridPtVal M σ v.2)) p := by
    intro g σ q π p
    simp only [hf_actSign]
    cases hη : η g
    · simp [signVal_false]
    · simp only [signVal_true, neg_one_smul]
      rw [hasZeroFacet_iff_hasZeroSimplex, hasZeroFacet_iff_hasZeroSimplex]
      exact hasZeroSimplex_neg _
  -- Define types of PrismSimplex and PrismPair
  let PSimp := (Coord J m → Bool) × (SCoord J m → Fin M) × (Fin (D + 1) ≃ Option (SCoord J m))
  let PPair := PSimp × Fin (D + 2)
  let actPSimp : G → PSimp → PSimp := fun g s => (actSign g s.1, s.2)
  let actPPair : G → PPair → PPair := fun g x => (actPSimp g x.1, x.2)
  let validP : Finset PSimp := Finset.univ.filter (fun s => ValidPrism M (qZ s.2.1) s.2.2)
  let wP : PSimp → ℕ := fun s =>
    (Finset.univ.filter (HasZeroFacet (fun k =>
      let v := prismVert (qZ s.2.1) s.2.2 k; f v.1 (gridPtVal M s.1 v.2)))).card
  -- Total count of zero facets across all valid prism simplices is divisible by 2 * |G|!
  let allZeroPairs : Finset PPair :=
    Finset.univ.filter (fun x : PPair =>
      ValidPrism M (qZ x.1.2.1) x.1.2.2 ∧
      HasZeroFacet (fun k => let v := prismVert (qZ x.1.2.1) x.1.2.2 k;
        f v.1 (gridPtVal M x.1.1 v.2)) x.2)
  have hall_eq_sum : allZeroPairs.card = ∑ s ∈ validP, wP s := by
    calc allZeroPairs.card
        = ∑ s : PSimp, (Finset.univ.filter (fun p : Fin (D + 2) =>
            ValidPrism M (qZ s.2.1) s.2.2 ∧
            HasZeroFacet (fun k => let v := prismVert (qZ s.2.1) s.2.2 k;
              f v.1 (gridPtVal M s.1 v.2)) p)).card := by
          rw [show allZeroPairs.card = ∑ x : PPair, if x ∈ allZeroPairs then 1 else 0 by
            simp]
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun s _ => ?_
          simp [allZeroPairs, Finset.sum_boole]
      _ = ∑ s ∈ validP, wP s := by
          rw [← Finset.sum_subset (Finset.subset_univ validP)]
          · refine Finset.sum_congr rfl fun s hs => ?_
            have hvs : ValidPrism M (qZ s.2.1) s.2.2 := (Finset.mem_filter.mp hs).2
            simp [wP, hvs]
          · intro s _ hs
            have hnv : ¬ ValidPrism M (qZ s.2.1) s.2.2 := by simpa [validP] using hs
            simp [hnv]
  have hdvd_total : 2 * Fintype.card G ∣ allZeroPairs.card := by
    rw [hall_eq_sum]
    refine two_mul_card_dvd_sum_even_of_free_action actPSimp
      (fun s => Prod.ext (hactSign1 s.1) rfl)
      (fun g h s => Prod.ext (hactSign_mul g h s.1) rfl)
      validP
      (fun g s hs => by simpa [validP, actPSimp] using hs)
      (fun g h s _ hgh => hactSign_free g h s.1 (congrArg Prod.fst hgh))
      wP
      (fun g s _ => by
        dsimp only [wP, actPSimp]
        congr 1; ext p; simp [hhasZeroFacet_actSign])
      (fun s hs => even_card_hasZeroFacet _ (hgp s.1 s.2.1 s.2.2 (Finset.mem_filter.mp hs).2))
  -- Split allZeroPairs into bottom boundary and interior (top boundary is empty!)
  let isBot : PPair → Prop := fun x => x.2.val = D + 1 ∧ x.1.2.2 (Fin.last D) = none
  let isTop : PPair → Prop := fun x => x.2.val = 0 ∧ x.1.2.2 0 = none
  have hno_top : ∀ x ∈ allZeroPairs, ¬ isTop x := by
    intro ⟨⟨σ, q, π⟩, p⟩ hx ⟨hp0, hπ0⟩
    have hv := (Finset.mem_filter.mp hx).2.1
    have hz := (Finset.mem_filter.mp hx).2.2
    obtain ⟨π₀, rfl⟩ := exists_addNoneZero π hπ0
    have hp0' : p = 0 := Fin.ext hp0
    subst hp0'
    rw [hasZeroFacet_iff_hasZeroSimplex] at hz
    have hsimp : (fun t => let v := prismVert (qZ q) (addNoneZero π₀) ((0 : Fin (D + 2)).succAbove t);
        f v.1 (gridPtVal M σ v.2)) =
        (fun t => f true (gridPtVal M σ (kuhnVert (qZ q) π₀ t))) := by
      funext t; dsimp only; rw [prismVert_addNoneZero]
    rw [Function.comp_def] at hz
    rw [hsimp] at hz
    exact htop_empty σ q π₀ ((validPrism_addNoneZero_iff (qZ q) π₀).mp hv) hz
  let botPairs := allZeroPairs.filter isBot
  let intPairs := allZeroPairs.filter (fun x => ¬ isBot x)
  have hcard_split : allZeroPairs.card = botPairs.card + intPairs.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext x; simp only [botPairs, intPairs, Finset.mem_union, Finset.mem_filter]; tauto
    · rw [Finset.disjoint_left]; intro x h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  -- Define the involution on intPairs!
  let pivotPair : PPair → PPair := fun x =>
    let σ := x.1.1
    let q := x.1.2.1
    let π := x.1.2.2
    let p := x.2
    let r := rawPrismPivot (qZ q) π p
    if hv' : ValidPrism M r.1 r.2.1 then
      let q' : SCoord J m → Fin M := fun c =>
        ⟨(r.1 c).toNat, by
          have hb := validPrism_bounds hv' c
          omega⟩
      ((σ, q', r.2.1), r.2.2)
    else
      match boundaryFlipCoord π p with
      | some c₀ => ((Function.update σ c₀ (!σ c₀), q, π), p)
      | none => x
  have hqZ_toFin : ∀ {r1 : SCoord J m → ℤ} {π' : Fin (D + 1) ≃ Option (SCoord J m)}
      (hv' : ValidPrism M r1 π'),
      qZ (fun c => ⟨(r1 c).toNat, by have := validPrism_bounds hv' c; omega⟩) = r1 := by
    intro r1 π' hv'
    funext c
    have hb := validPrism_bounds hv' c
    simp only [qZ]; omega
  have hpivot_mem_inv : ∀ x ∈ intPairs,
      pivotPair x ∈ intPairs ∧ pivotPair (pivotPair x) = x := by
    intro ⟨⟨σ, q, π⟩, p⟩ hx
    have hx_all : ((σ, q, π), p) ∈ allZeroPairs := (Finset.mem_filter.mp hx).1
    have hnot_bot : ¬ isBot ((σ, q, π), p) := (Finset.mem_filter.mp hx).2
    have hnot_top : ¬ isTop ((σ, q, π), p) := hno_top _ hx_all
    have hv : ValidPrism M (qZ q) π := (Finset.mem_filter.mp hx_all).2.1
    have hz : HasZeroFacet (fun k => let v := prismVert (qZ q) π k;
        f v.1 (gridPtVal M σ v.2)) p := (Finset.mem_filter.mp hx_all).2.2
    set r := rawPrismPivot (qZ q) π p with hr_def
    by_cases hv' : ValidPrism M r.1 r.2.1
    · let q' : SCoord J m → Fin M := fun c => ⟨(r.1 c).toNat, by have := validPrism_bounds hv' c; omega⟩
      have hq'Z : qZ q' = r.1 := hqZ_toFin hv'
      have hpiv : pivotPair ((σ, q, π), p) = ((σ, q', r.2.1), r.2.2) := by
        simp [pivotPair, ← hr_def, hv', q']
      have hnb := rawPrismPivot_not_boundary (qZ q) π p hnot_top hnot_bot
      have hz' : HasZeroFacet (fun k => let v := prismVert (qZ q') r.2.1 k;
          f v.1 (gridPtVal M σ v.2)) r.2.2 := by
        rw [hasZeroFacet_iff_hasZeroSimplex] at hz ⊢
        have hfeq : (fun j => let v := prismVert (qZ q') r.2.1 (r.2.2.succAbove j);
            f v.1 (gridPtVal M σ v.2)) =
            (fun j => let v := prismVert (qZ q) π (p.succAbove j);
            f v.1 (gridPtVal M σ v.2)) := by
          funext j
          rw [hq'Z, hr_def, rawPrismPivot_facet_eq (qZ q) π p hnot_top hnot_bot j]
        change HasZeroSimplex (fun j => let v := prismVert (qZ q') r.2.1 (r.2.2.succAbove j);
          f v.1 (gridPtVal M σ v.2))
        rw [hfeq]; exact hz
      have hmem : ((σ, q', r.2.1), r.2.2) ∈ intPairs := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hz'⟩, ?_⟩
        · rw [hq'Z]; exact hv'
        · exact hnb.2
      have hinv_raw : rawPrismPivot (qZ q') r.2.1 r.2.2 = (qZ q, π, p) := by
        rw [hq'Z]; exact rawPrismPivot_involutive (qZ q) π p hnot_top hnot_bot
      have hback : pivotPair ((σ, q', r.2.1), r.2.2) = ((σ, q, π), p) := by
        have hv_back : ValidPrism M (rawPrismPivot (qZ q') r.2.1 r.2.2).1
            (rawPrismPivot (qZ q') r.2.1 r.2.2).2.1 := by
          rw [hinv_raw]; exact hv
        simp only [pivotPair, hv_back, ↓reduceDIte]
        refine Prod.ext (Prod.ext rfl (Prod.ext ?_ ?_)) ?_
        · funext c
          apply Fin.ext
          simp only [hinv_raw, qZ]
          omega
        · simp [hinv_raw]
        · simp [hinv_raw]
      rw [hpiv]
      exact ⟨hmem, hback⟩
    · obtain ⟨c₀, hbc, hzero⟩ := rawPrismPivot_not_valid_zero_coord hv hnot_top hnot_bot hv'
      have hpiv : pivotPair ((σ, q, π), p) = ((Function.update σ c₀ (!σ c₀), q, π), p) := by
        simp [pivotPair, ← hr_def, hv', hbc]
      have hz' : HasZeroFacet (fun k => let v := prismVert (qZ q) π k;
          f v.1 (gridPtVal M (Function.update σ c₀ (!σ c₀)) v.2)) p := by
        rw [hasZeroFacet_iff_hasZeroSimplex] at hz ⊢
        have hfeq : (fun j => let v := prismVert (qZ q) π (p.succAbove j);
            f v.1 (gridPtVal M (Function.update σ c₀ (!σ c₀)) v.2)) =
            (fun j => let v := prismVert (qZ q) π (p.succAbove j);
            f v.1 (gridPtVal M σ v.2)) := by
          funext j
          refine congrArg (f (prismVert (qZ q) π (p.succAbove j)).1) (funext fun c => ?_)
          by_cases hcc : c = c₀
          · subst hcc
            simp [gridPtVal, hzero j]
          · simp [gridPtVal, Function.update, hcc]
        change HasZeroSimplex (fun j => let v := prismVert (qZ q) π (p.succAbove j);
          f v.1 (gridPtVal M (Function.update σ c₀ (!σ c₀)) v.2))
        rw [hfeq]; exact hz
      have hmem : ((Function.update σ c₀ (!σ c₀), q, π), p) ∈ intPairs :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, hz'⟩, hnot_bot⟩
      have hback : pivotPair ((Function.update σ c₀ (!σ c₀), q, π), p) = ((σ, q, π), p) := by
        simp only [pivotPair, ← hr_def, hv', ↓reduceDIte, hbc]
        refine Prod.ext (Prod.ext ?_ rfl) rfl
        funext c
        by_cases hcc : c = c₀
        · subst hcc; simp [Function.update]
        · simp [Function.update, hcc]
      rw [hpiv]
      exact ⟨hmem, hback⟩
  have hdvd_int : 2 * Fintype.card G ∣ intPairs.card := by
    refine two_mul_card_dvd_of_fpf_equivariant_involution actPPair
      (fun x => Prod.ext (Prod.ext (hactSign1 x.1.1) rfl) rfl)
      (fun g h x => Prod.ext (Prod.ext (hactSign_mul g h x.1.1) rfl) rfl)
      intPairs
      (fun g x hx => by
        rcases x with ⟨⟨σ, q, π⟩, p⟩
        simp only [intPairs, allZeroPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact ⟨⟨hx.1.1, (hhasZeroFacet_actSign g σ q π p).mpr hx.1.2⟩, hx.2⟩)
      (fun g h x _ hgh => hactSign_free g h x.1.1 (congrArg (fun y : PPair => y.1.1) hgh))
      pivotPair
      (fun x hx => (hpivot_mem_inv x hx).1)
      (fun x hx => (hpivot_mem_inv x hx).2)
      (fun g x _ => by
        rcases x with ⟨⟨σ, q, π⟩, p⟩
        dsimp only [pivotPair, actPPair, actPSimp]
        split_ifs with hv'
        · rfl
        · cases hbc : boundaryFlipCoord π p with
          | none => rfl
          | some c₀ =>
            refine Prod.ext (Prod.ext ?_ rfl) rfl
            funext c
            by_cases hcc : c = c₀
            · subst hcc
              simp only [Function.update_self, actSign]
              cases mask g c <;> cases σ c <;> rfl
            · simp [Function.update_of_ne hcc, actSign])
      (fun x hx g hgx => by
        rcases x with ⟨⟨σ, q, π⟩, p⟩
        have hx_all : ((σ, q, π), p) ∈ allZeroPairs := (Finset.mem_filter.mp hx).1
        have hnot_bot : ¬ isBot ((σ, q, π), p) := (Finset.mem_filter.mp hx).2
        have hnot_top : ¬ isTop ((σ, q, π), p) := hno_top _ hx_all
        have hv : ValidPrism M (qZ q) π := (Finset.mem_filter.mp hx_all).2.1
        dsimp only [pivotPair, actPPair, actPSimp] at hgx
        split_ifs at hgx with hv'
        · have hne := rawPrismPivot_ne_self (qZ q) π p hnot_top hnot_bot
          have hq'Z := hqZ_toFin hv'
          have h1 : (rawPrismPivot (qZ q) π p).1 = qZ q := by
            have := congrArg (fun y : PPair => qZ y.1.2.1) hgx
            dsimp only at this
            rwa [hq'Z] at this
          have h2 : (rawPrismPivot (qZ q) π p).2.1 = π :=
            congrArg (fun y : PPair => y.1.2.2) hgx
          have h3 : (rawPrismPivot (qZ q) π p).2.2 = p :=
            congrArg Prod.snd hgx
          exact hne (Prod.ext h1 (Prod.ext h2 h3))
        · obtain ⟨c₀, hbc, _⟩ := rawPrismPivot_not_valid_zero_coord hv hnot_top hnot_bot hv'
          rw [hbc] at hgx
          have hσ : Function.update σ c₀ (!σ c₀) = actSign g σ :=
            congrArg (fun y : PPair => y.1.1) hgx
          have hmask_c₀ : mask g c₀ = true := by
            have h1 := congrFun hσ c₀
            simp only [Function.update_self, actSign] at h1
            revert h1; cases mask g c₀ <;> cases σ c₀ <;> decide
          have hgne1 : g ≠ 1 := by
            intro h1; rw [h1, hmask1] at hmask_c₀; exact Bool.false_ne_true hmask_c₀
          have hmask_ne : ∀ c, c ≠ c₀ → mask g c = false := by
            intro c hne
            have h1 := congrFun hσ c
            simp only [Function.update_of_ne hne, actSign] at h1
            revert h1; cases mask g c <;> cases σ c <;> decide
          have hfilt : Finset.univ.filter (fun c => mask g c = true) = {c₀} := by
            ext c
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · intro h; by_contra hne; rw [hmask_ne c hne] at h; exact Bool.false_ne_true h
            · rintro rfl; exact hmask_c₀
          have hwt := hmask_wt g hgne1
          rw [hfilt, Finset.card_singleton] at hwt
          omega)
  have hdvd_bot : 2 * Fintype.card G ∣ botPairs.card :=
    (Nat.dvd_add_left hdvd_int).mp (hcard_split ▸ hdvd_total)
  -- Finally, botPairs is in bijection with the target bottom-layer Kuhn zero-simplices!
  have hbot_card : botPairs.card =
      (Finset.univ.filter (fun s : (Coord J m → Bool) × (SCoord J m → Fin M) × (Fin D ≃ SCoord J m) =>
        ValidKuhn M (qZ s.2.1) s.2.2 ∧
        HasZeroSimplex (fun t => f false (gridPtVal M s.1 (kuhnVert (qZ s.2.1) s.2.2 t))))).card := by
    symm
    refine Finset.card_bij
      (fun s _ => ((s.1, s.2.1, addNoneLast s.2.2), Fin.last (D + 1)))
      ?_ ?_ ?_
    · intro ⟨σ, q, π₀⟩ hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
      · exact (validPrism_addNoneLast_iff (qZ q) π₀).mpr hs.1
      · rw [hasZeroFacet_iff_hasZeroSimplex]
        have hfeq : (fun j => let v := prismVert (qZ q) (addNoneLast π₀) ((Fin.last (D + 1)).succAbove j);
            f v.1 (gridPtVal M σ v.2)) =
            (fun t => f false (gridPtVal M σ (kuhnVert (qZ q) π₀ t))) := by
          funext t; dsimp only; rw [prismVert_addNoneLast]
        change HasZeroSimplex (fun j => let v := prismVert (qZ q) (addNoneLast π₀) ((Fin.last (D + 1)).succAbove j);
          f v.1 (gridPtVal M σ v.2))
        rw [hfeq]; exact hs.2
      · exact ⟨by simp, addNoneLast_apply_last π₀⟩
    · intro ⟨σ₁, q₁, π₁⟩ _ ⟨σ₂, q₂, π₂⟩ _ h
      have h1 : σ₁ = σ₂ := congrArg (fun y : PPair => y.1.1) h
      have h2 : q₁ = q₂ := congrArg (fun y : PPair => y.1.2.1) h
      have h3 : π₁ = π₂ := addNoneLast_injective (congrArg (fun y : PPair => y.1.2.2) h)
      exact Prod.ext h1 (Prod.ext h2 h3)
    · intro ⟨⟨σ, q, π⟩, p⟩ hx
      simp only [botPairs, allZeroPairs, isBot, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      obtain ⟨⟨hv, hz⟩, hp, hπ⟩ := hx
      obtain ⟨π₀, rfl⟩ := exists_addNoneLast π hπ
      have hp' : p = Fin.last (D + 1) := Fin.ext hp
      subst hp'
      refine ⟨(σ, q, π₀), ?_, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (validPrism_addNoneLast_iff (qZ q) π₀).mp hv, ?_⟩
      rw [hasZeroFacet_iff_hasZeroSimplex] at hz
      have hfeq : (fun j => let v := prismVert (qZ q) (addNoneLast π₀) ((Fin.last (D + 1)).succAbove j);
          f v.1 (gridPtVal M σ v.2)) =
          (fun t => f false (gridPtVal M σ (kuhnVert (qZ q) π₀ t))) := by
        funext t; dsimp only; rw [prismVert_addNoneLast]
      change HasZeroSimplex (fun j => let v := prismVert (qZ q) (addNoneLast π₀) ((Fin.last (D + 1)).succAbove j);
        f v.1 (gridPtVal M σ v.2)) at hz
      rwa [hfeq] at hz
  rwa [← hbot_card]


/-- Theorem 2B: Local box prism parity (top and bottom zero-simplex counts have the same parity). -/
private theorem localBoxPrism_parity {S : Type*} [Fintype S] [DecidableEq S] {D M : ℕ}
    (lo hi : S → ℤ) (hlo0 : ∀ c, 0 ≤ lo c) (hhiM : ∀ c, hi c ≤ M)
    (f : Bool → (S → ℤ) → (Fin D → ℝ))
    (hgp : ∀ (q : S → Fin M) (π : Fin (D + 1) ≃ Option S),
        (∀ c, lo c ≤ (q c : ℤ) ∧ (q c : ℤ) < hi c) →
        ∀ i j : Fin (D + 2), i ≠ j →
          LinearIndependent ℝ (fun k : {k : Fin (D + 2) // k ≠ i ∧ k ≠ j} =>
            let v := prismVert (fun c => (q c : ℤ)) π k.val
            f v.1 v.2))
    (hlat : ∀ (q : S → Fin M) (π : Fin (D + 1) ≃ Option S) (p : Fin (D + 2)),
        (∀ c, lo c ≤ (q c : ℤ) ∧ (q c : ℤ) < hi c) →
        (∃ c, (∀ j : Fin (D + 1), (prismVert (fun c => (q c : ℤ)) π (p.succAbove j)).2 c = lo c) ∨
              (∀ j : Fin (D + 1), (prismVert (fun c => (q c : ℤ)) π (p.succAbove j)).2 c = hi c)) →
        ¬ HasZeroFacet (fun k => let v := prismVert (fun c => (q c : ℤ)) π k; f v.1 v.2) p) :
    Even (
      (Finset.univ.filter (fun s : (S → Fin M) × (Fin D ≃ S) =>
        (∀ c, lo c ≤ (s.1 c : ℤ) ∧ (s.1 c : ℤ) < hi c) ∧
        HasZeroSimplex (fun t => f true (kuhnVert (fun c => (s.1 c : ℤ)) s.2 t)))).card +
      (Finset.univ.filter (fun s : (S → Fin M) × (Fin D ≃ S) =>
        (∀ c, lo c ≤ (s.1 c : ℤ) ∧ (s.1 c : ℤ) < hi c) ∧
        HasZeroSimplex (fun t => f false (kuhnVert (fun c => (s.1 c : ℤ)) s.2 t)))).card) := by
  let qZ : (S → Fin M) → (S → ℤ) := fun q c => (q c : ℤ)
  let inBox : (S → ℤ) → Prop := fun q => ∀ c, lo c ≤ q c ∧ q c < hi c
  let BSimp := (S → Fin M) × (Fin (D + 1) ≃ Option S)
  let BPair := BSimp × Fin (D + 2)
  let allPairs : Finset BPair :=
    Finset.univ.filter (fun x : BPair =>
      inBox (qZ x.1.1) ∧
      HasZeroFacet (fun k => let v := prismVert (qZ x.1.1) x.1.2 k; f v.1 v.2) x.2)
  have heven_all : Even allPairs.card := by
    have hsum : allPairs.card = ∑ s : BSimp,
        (Finset.univ.filter (fun p : Fin (D + 2) =>
          inBox (qZ s.1) ∧
          HasZeroFacet (fun k => let v := prismVert (qZ s.1) s.2 k; f v.1 v.2) p)).card := by
      rw [show allPairs.card = ∑ x : BPair, if x ∈ allPairs then 1 else 0 by simp]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp [allPairs, Finset.card_filter]
    rw [hsum]
    refine Finset.even_sum _ fun s _ => ?_
    by_cases hb : inBox (qZ s.1)
    · have : Finset.univ.filter (fun p : Fin (D + 2) =>
          inBox (qZ s.1) ∧
          HasZeroFacet (fun k => let v := prismVert (qZ s.1) s.2 k; f v.1 v.2) p) =
          Finset.univ.filter (HasZeroFacet (fun k =>
            let v := prismVert (qZ s.1) s.2 k; f v.1 v.2)) := by
        ext p; simp [hb]
      rw [this]
      exact even_card_hasZeroFacet _ (hgp s.1 s.2 hb)
    · have : Finset.univ.filter (fun p : Fin (D + 2) =>
          inBox (qZ s.1) ∧
          HasZeroFacet (fun k => let v := prismVert (qZ s.1) s.2 k; f v.1 v.2) p) = ∅ := by
        ext p; simp [hb]
      rw [this, Finset.card_empty]
      exact Even.zero
  let isTop : BPair → Prop := fun x => x.2.val = 0 ∧ x.1.2 0 = none
  let isBot : BPair → Prop := fun x => x.2.val = D + 1 ∧ x.1.2 (Fin.last D) = none
  let topPairs := allPairs.filter isTop
  let botPairs := allPairs.filter isBot
  let intPairs := allPairs.filter (fun x => ¬ isTop x ∧ ¬ isBot x)
  have hdisj_tb : Disjoint topPairs botPairs := by
    rw [Finset.disjoint_left]; intro x h1 h2
    have ht := (Finset.mem_filter.mp h1).2.1
    have hb := (Finset.mem_filter.mp h2).2.1
    omega
  have hdisj_tbi : Disjoint (topPairs ∪ botPairs) intPairs := by
    rw [Finset.disjoint_left]; intro x h1 h2
    have hi := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h1 with h | h
    · exact hi.1 (Finset.mem_filter.mp h).2
    · exact hi.2 (Finset.mem_filter.mp h).2
  have hcard_split : allPairs.card = (topPairs.card + botPairs.card) + intPairs.card := by
    rw [← Finset.card_union_of_disjoint hdisj_tb, ← Finset.card_union_of_disjoint hdisj_tbi]
    congr 1; ext x
    simp only [topPairs, botPairs, intPairs, Finset.mem_union, Finset.mem_filter]
    tauto
  -- On intPairs, rawPrismPivot ALWAYS stays inside inBox (otherwise it lies on lateral boundary, contradicting hlat!)
  have hint_inBox : ∀ x ∈ intPairs,
      inBox (rawPrismPivot (qZ x.1.1) x.1.2 x.2).1 := by
    intro ⟨⟨q, π⟩, p⟩ hx
    have hx_all := (Finset.mem_filter.mp hx).1
    have hnt := (Finset.mem_filter.mp hx).2.1
    have hnb := (Finset.mem_filter.mp hx).2.2
    have hbox : inBox (qZ q) := (Finset.mem_filter.mp hx_all).2.1
    have hz : HasZeroFacet (fun k => let v := prismVert (qZ q) π k; f v.1 v.2) p :=
      (Finset.mem_filter.mp hx_all).2.2
    by_cases h0 : p.val = 0
    · have hp0 : p = 0 := Fin.ext h0
      subst hp0
      cases hπ : π 0 with
      | none => exact (hnt ⟨rfl, hπ⟩).elim
      | some c =>
        have hr : (rawPrismPivot (qZ q) π 0).1 = Function.update (qZ q) c (qZ q c + 1) := by
          simp [rawPrismPivot, hπ]
        rw [hr]
        intro x
        by_cases hxc : x = c
        · subst hxc
          simp only [Function.update_self]
          have hbc := hbox x
          refine ⟨by omega, ?_⟩
          by_contra hge
          have htop_c : qZ q x + 1 = hi x := by omega
          apply hlat q π 0 hbox ⟨x, Or.inr fun j => ?_⟩ hz
          have hπx : π.symm (some x) = 0 := by apply π.injective; simpa using hπ.symm
          have hlt0 : (0 : Fin (D + 1)).val < ((0 : Fin (D + 2)).succAbove j).val := by
            simp
          simp only [prismVert, hπx, hlt0, ↓reduceIte]
          exact htop_c
        · simp [Function.update_of_ne hxc, hbox x]
    · by_cases hlast : p.val = D + 1
      · have hpl : p = Fin.last (D + 1) := Fin.ext hlast
        subst hpl
        cases hπ : π (Fin.last D) with
        | none => exact (hnb ⟨by simp, hπ⟩).elim
        | some c =>
          have hr : (rawPrismPivot (qZ q) π (Fin.last (D + 1))).1 =
              Function.update (qZ q) c (qZ q c - 1) := by
            simp [rawPrismPivot, hπ]
          rw [hr]
          intro x
          by_cases hxc : x = c
          · subst hxc
            simp only [Function.update_self]
            have hbc := hbox x
            refine ⟨?_, by omega⟩
            by_contra hlt
            have hbot_c : qZ q x = lo x := by omega
            apply hlat q π (Fin.last (D + 1)) hbox ⟨x, Or.inl fun j => ?_⟩ hz
            have hπx : π.symm (some x) = Fin.last D := by apply π.injective; simpa using hπ.symm
            have hnot : ¬ ((Fin.last D : Fin (D + 1)).val < ((Fin.last (D + 1)).succAbove j).val) := by
              have := j.isLt; simp only [Fin.succAbove_last, Fin.val_last, Fin.val_castSucc]; omega
            simp only [prismVert, hπx, hnot, ↓reduceIte, add_zero]
            exact hbot_c
          · simp [Function.update_of_ne hxc, hbox x]
      · have hr : (rawPrismPivot (qZ q) π p).1 = qZ q := by
          simp [rawPrismPivot, h0, hlast]
        rw [hr]; exact hbox
  let bpiv : BPair → BPair := fun x =>
    let r := rawPrismPivot (qZ x.1.1) x.1.2 x.2
    if hb : inBox r.1 then
      let q' : S → Fin M := fun c => ⟨(r.1 c).toNat, by
        have h1 := hb c; have h2 := hlo0 c; have h3 := hhiM c; omega⟩
      ((q', r.2.1), r.2.2)
    else x
  have heven_int : Even intPairs.card := by
    refine even_card_of_fpf_involution intPairs bpiv ?_ ?_ ?_
    · intro ⟨⟨q, π⟩, p⟩ hx
      have hx_all := (Finset.mem_filter.mp hx).1
      have hnt := (Finset.mem_filter.mp hx).2.1
      have hnb := (Finset.mem_filter.mp hx).2.2
      have hbox' := hint_inBox _ hx
      have hz := (Finset.mem_filter.mp hx_all).2.2
      set r := rawPrismPivot (qZ q) π p with hr_def
      let q' : S → Fin M := fun c => ⟨(r.1 c).toNat, by
        have h1 := hbox' c; have h2 := hlo0 c; have h3 := hhiM c; omega⟩
      have hq'Z : qZ q' = r.1 := by
        funext c; have h1 := hbox' c; have h2 := hlo0 c; simp only [qZ, q']; omega
      have hbp : bpiv ((q, π), p) = ((q', r.2.1), r.2.2) := by
        simp [bpiv, ← hr_def, hbox', q']
      rw [hbp]
      have hnb' := rawPrismPivot_not_boundary (qZ q) π p hnt hnb
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, hnb'⟩
      · rw [hq'Z]; exact hbox'
      · rw [hasZeroFacet_iff_hasZeroSimplex] at hz ⊢
        have hfeq : (fun j => let v := prismVert (qZ q') r.2.1 (r.2.2.succAbove j); f v.1 v.2) =
            (fun j => let v := prismVert (qZ q) π (p.succAbove j); f v.1 v.2) := by
          funext j
          rw [hq'Z, hr_def, rawPrismPivot_facet_eq (qZ q) π p hnt hnb j]
        change HasZeroSimplex (fun j => let v := prismVert (qZ q') r.2.1 (r.2.2.succAbove j); f v.1 v.2)
        rw [hfeq]; exact hz
    · intro ⟨⟨q, π⟩, p⟩ hx
      have hx_all := (Finset.mem_filter.mp hx).1
      have hnt := (Finset.mem_filter.mp hx).2.1
      have hnb := (Finset.mem_filter.mp hx).2.2
      have hbox := (Finset.mem_filter.mp hx_all).2.1
      have hbox' := hint_inBox _ hx
      set r := rawPrismPivot (qZ q) π p with hr_def
      let q' : S → Fin M := fun c => ⟨(r.1 c).toNat, by
        have h1 := hbox' c; have h2 := hlo0 c; have h3 := hhiM c; omega⟩
      have hq'Z : qZ q' = r.1 := by
        funext c; have h1 := hbox' c; have h2 := hlo0 c; simp only [qZ, q']; omega
      have hbp : bpiv ((q, π), p) = ((q', r.2.1), r.2.2) := by
        simp [bpiv, ← hr_def, hbox', q']
      rw [hbp]
      have hinv_raw : rawPrismPivot (qZ q') r.2.1 r.2.2 = (qZ q, π, p) := by
        rw [hq'Z]; exact rawPrismPivot_involutive (qZ q) π p hnt hnb
      have hb_back : inBox (rawPrismPivot (qZ q') r.2.1 r.2.2).1 := by rw [hinv_raw]; exact hbox
      simp only [bpiv, hb_back, ↓reduceDIte]
      refine Prod.ext (Prod.ext ?_ ?_) ?_
      · funext c; apply Fin.ext; simp only [hinv_raw, qZ]; omega
      · simp [hinv_raw]
      · simp [hinv_raw]
    · intro ⟨⟨q, π⟩, p⟩ hx heq
      have hnt := (Finset.mem_filter.mp hx).2.1
      have hnb := (Finset.mem_filter.mp hx).2.2
      have hbox' : inBox (rawPrismPivot (qZ q) π p).1 := hint_inBox _ hx
      dsimp only [bpiv] at heq
      rw [dif_pos hbox'] at heq
      have hq'Z : qZ (fun c => ⟨((rawPrismPivot (qZ q) π p).1 c).toNat, by
          have h1 := hbox' c; have h2 := hlo0 c; have h3 := hhiM c; omega⟩) =
          (rawPrismPivot (qZ q) π p).1 := by
        funext c
        have h1 := hbox' c
        have h2 := hlo0 c
        change (((rawPrismPivot (qZ q) π p).1 c).toNat : ℤ) = (rawPrismPivot (qZ q) π p).1 c
        omega
      have h1 : (rawPrismPivot (qZ q) π p).1 = qZ q := by
        have := congrArg (fun y : BPair => qZ y.1.1) heq
        dsimp only at this; rwa [hq'Z] at this
      have h2 : (rawPrismPivot (qZ q) π p).2.1 = π := congrArg (fun y : BPair => y.1.2) heq
      have h3 : (rawPrismPivot (qZ q) π p).2.2 = p := congrArg Prod.snd heq
      exact rawPrismPivot_ne_self (qZ q) π p hnt hnb (Prod.ext h1 (Prod.ext h2 h3))
  have heven_tb : Even (topPairs.card + botPairs.card) := by
    rw [hcard_split] at heven_all
    exact (Nat.even_add.mp heven_all).mpr heven_int
  have htop_card : topPairs.card =
      (Finset.univ.filter (fun s : (S → Fin M) × (Fin D ≃ S) =>
        inBox (qZ s.1) ∧ HasZeroSimplex (fun t => f true (kuhnVert (qZ s.1) s.2 t)))).card := by
    symm
    refine Finset.card_bij (fun s _ => ((s.1, addNoneZero s.2), 0)) ?_ ?_ ?_
    · intro ⟨q, π₀⟩ hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.1, ?_⟩,
        ⟨rfl, addNoneZero_apply_zero π₀⟩⟩
      rw [hasZeroFacet_iff_hasZeroSimplex]
      change HasZeroSimplex (fun j => let v := prismVert (qZ q) (addNoneZero π₀) ((0 : Fin (D + 2)).succAbove j);
        f v.1 v.2)
      have hfeq : (fun j => let v := prismVert (qZ q) (addNoneZero π₀) ((0 : Fin (D + 2)).succAbove j);
          f v.1 v.2) = (fun t => f true (kuhnVert (qZ q) π₀ t)) := by
        funext t; dsimp only; rw [prismVert_addNoneZero]
      rw [hfeq]; exact hs.2
    · intro ⟨q₁, π₁⟩ _ ⟨q₂, π₂⟩ _ h
      exact Prod.ext (congrArg (fun y : BPair => y.1.1) h)
        (addNoneZero_injective (congrArg (fun y : BPair => y.1.2) h))
    · intro ⟨⟨q, π⟩, p⟩ hx
      simp only [topPairs, allPairs, isTop, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      obtain ⟨⟨hb, hz⟩, hp0, hπ0⟩ := hx
      obtain ⟨π₀, rfl⟩ := exists_addNoneZero π hπ0
      have hp' : p = 0 := Fin.ext hp0
      subst hp'
      refine ⟨(q, π₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb, ?_⟩, rfl⟩
      rw [hasZeroFacet_iff_hasZeroSimplex] at hz
      change HasZeroSimplex (fun j => let v := prismVert (qZ q) (addNoneZero π₀) ((0 : Fin (D + 2)).succAbove j);
        f v.1 v.2) at hz
      have hfeq : (fun j => let v := prismVert (qZ q) (addNoneZero π₀) ((0 : Fin (D + 2)).succAbove j);
          f v.1 v.2) = (fun t => f true (kuhnVert (qZ q) π₀ t)) := by
        funext t; dsimp only; rw [prismVert_addNoneZero]
      rwa [hfeq] at hz
  have hbot_card : botPairs.card =
      (Finset.univ.filter (fun s : (S → Fin M) × (Fin D ≃ S) =>
        inBox (qZ s.1) ∧ HasZeroSimplex (fun t => f false (kuhnVert (qZ s.1) s.2 t)))).card := by
    symm
    refine Finset.card_bij (fun s _ => ((s.1, addNoneLast s.2), Fin.last (D + 1))) ?_ ?_ ?_
    · intro ⟨q, π₀⟩ hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.1, ?_⟩,
        ⟨by simp, addNoneLast_apply_last π₀⟩⟩
      rw [hasZeroFacet_iff_hasZeroSimplex]
      change HasZeroSimplex (fun j => let v := prismVert (qZ q) (addNoneLast π₀) ((Fin.last (D + 1)).succAbove j);
        f v.1 v.2)
      have hfeq : (fun j => let v := prismVert (qZ q) (addNoneLast π₀) ((Fin.last (D + 1)).succAbove j);
          f v.1 v.2) = (fun t => f false (kuhnVert (qZ q) π₀ t)) := by
        funext t; dsimp only; rw [prismVert_addNoneLast]
      rw [hfeq]; exact hs.2
    · intro ⟨q₁, π₁⟩ _ ⟨q₂, π₂⟩ _ h
      exact Prod.ext (congrArg (fun y : BPair => y.1.1) h)
        (addNoneLast_injective (congrArg (fun y : BPair => y.1.2) h))
    · intro ⟨⟨q, π⟩, p⟩ hx
      simp only [botPairs, allPairs, isBot, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      obtain ⟨⟨hb, hz⟩, hpl, hπl⟩ := hx
      obtain ⟨π₀, rfl⟩ := exists_addNoneLast π hπl
      have hp' : p = Fin.last (D + 1) := Fin.ext hpl
      subst hp'
      refine ⟨(q, π₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb, ?_⟩, rfl⟩
      rw [hasZeroFacet_iff_hasZeroSimplex] at hz
      change HasZeroSimplex (fun j => let v := prismVert (qZ q) (addNoneLast π₀) ((Fin.last (D + 1)).succAbove j);
        f v.1 v.2) at hz
      have hfeq : (fun j => let v := prismVert (qZ q) (addNoneLast π₀) ((Fin.last (D + 1)).succAbove j);
          f v.1 v.2) = (fun t => f false (kuhnVert (qZ q) π₀ t)) := by
        funext t; dsimp only; rw [prismVert_addNoneLast]
      rwa [hfeq] at hz
  rw [← htop_card, ← hbot_card]
  exact heven_tb

/-- Pick a generic point near `x₀` inside `(lo, hi)` with non-integer, pairwise distinct fractional parts. -/
private lemma exists_generic_close_pt {S : Type*} [Fintype S] [DecidableEq S]
    (lo hi : S → ℤ) (x₀ : S → ℝ) (hopen : ∀ c, (lo c : ℝ) < x₀ c ∧ x₀ c < (hi c : ℝ))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ x : S → ℝ,
      (∀ c, (lo c : ℝ) < x c ∧ x c < (hi c : ℝ)) ∧
      (∀ c, |x c - x₀ c| < δ) ∧
      (∀ c, Int.fract (x c) ≠ 0) ∧
      Function.Injective (fun c => Int.fract (x c)) := by
  suffices ∀ A : Finset S,
      ∃ x : S → ℝ,
        (∀ c ∈ A, (lo c : ℝ) < x c ∧ x c < (hi c : ℝ)) ∧
        (∀ c ∈ A, |x c - x₀ c| < δ) ∧
        (∀ c ∈ A, Int.fract (x c) ≠ 0) ∧
        (∀ c₁ ∈ A, ∀ c₂ ∈ A, Int.fract (x c₁) = Int.fract (x c₂) → c₁ = c₂) by
    obtain ⟨x, h1, h2, h3, h4⟩ := this Finset.univ
    exact ⟨x, fun c => h1 c (Finset.mem_univ c), fun c => h2 c (Finset.mem_univ c),
      fun c => h3 c (Finset.mem_univ c), fun c₁ c₂ h => h4 c₁ (Finset.mem_univ _) c₂ (Finset.mem_univ _) h⟩
  intro A
  induction A using Finset.induction_on with
  | empty => exact ⟨x₀, by simp, by simp, by simp, by simp⟩
  | @insert a A' ha ih =>
    obtain ⟨x, h1, h2, h3, h4⟩ := ih
    let lb := max (lo a : ℝ) (x₀ a - δ)
    let ub := min (hi a : ℝ) (x₀ a + δ)
    have hlu : lb < ub := by
      simp only [lb, ub, lt_min_iff, max_lt_iff]
      exact ⟨⟨by linarith [(hopen a).1, (hopen a).2], by linarith [(hopen a).2]⟩,
             ⟨by linarith [(hopen a).1], by linarith⟩⟩
    -- Pick a subinterval of length < 1 inside (lb, ub) so Int.fract is injective on it (except at most one integer)!
    let mid := (lb + ub) / 2
    let r := min ((ub - lb) / 2) (1 / 4 : ℝ)
    have hr : 0 < r := lt_min (by linarith) (by norm_num)
    let I := Set.Ioo (mid - r) (mid + r)
    have hI_inf : I.Infinite := Set.Ioo_infinite (by linarith)
    let badFracts : Finset ℝ := insert 0 (A'.image (fun c => Int.fract (x c)))
    -- On I of length ≤ 1/2, each fractional part value occurs at most ONCE!
    have hbad_fin : (⋃ f ∈ badFracts, {y ∈ I | Int.fract y = f}).Finite := by
      refine Set.Finite.biUnion badFracts.finite_toSet fun f _ => ?_
      apply Set.Subsingleton.finite
      intro y₁ hy₁ y₂ hy₂
      have hdiff_int : ∃ k : ℤ, y₁ - y₂ = k := by
        refine ⟨⌊y₁⌋ - ⌊y₂⌋, ?_⟩
        have h1' := hy₁.2
        have h2' := hy₂.2
        simp only [Int.fract] at h1' h2'
        push_cast; linarith
      obtain ⟨k, hk⟩ := hdiff_int
      have habs : |y₁ - y₂| < 1 := by
        have h1' : mid - r < y₁ ∧ y₁ < mid + r := hy₁.1
        have h2' : mid - r < y₂ ∧ y₂ < mid + r := hy₂.1
        have hrle : r ≤ 1 / 4 := min_le_right _ _
        rw [abs_lt]; constructor <;> linarith
      rw [hk] at habs
      have hk0 : k = 0 := by
        have h1' : (|k| : ℝ) < 1 := by simpa using habs
        have h2' : |k| < 1 := by exact_mod_cast h1'
        have h3' := abs_lt.mp h2'
        omega
      rw [hk0, Int.cast_zero] at hk
      linarith
    obtain ⟨y, hyI, hybad⟩ := (hI_inf.sdiff hbad_fin).nonempty
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_and] at hybad
    have hy_bounds : lb < y ∧ y < ub := by
      have hy1 : mid - r < y := hyI.1
      have hy2 : y < mid + r := hyI.2
      have hmid : mid = (lb + ub) / 2 := rfl
      have hrle : r ≤ (ub - lb) / 2 := min_le_left _ _
      exact ⟨by linarith, by linarith⟩
    refine ⟨Function.update x a y, ?_, ?_, ?_, ?_⟩
    · intro c hc
      rcases Finset.mem_insert.mp hc with rfl | hc'
      · simp only [Function.update_self]
        exact ⟨lt_of_le_of_lt (le_max_left _ _) hy_bounds.1,
               lt_of_lt_of_le hy_bounds.2 (min_le_left _ _)⟩
      · have hne : c ≠ a := fun h => ha (h ▸ hc')
        simp [Function.update_of_ne hne, h1 c hc']
    · intro c hc
      rcases Finset.mem_insert.mp hc with rfl | hc'
      · simp only [Function.update_self, abs_lt]
        have hlo' : x₀ c - δ < y := lt_of_le_of_lt (le_max_right _ _) hy_bounds.1
        have hhi' : y < x₀ c + δ := lt_of_lt_of_le hy_bounds.2 (min_le_right _ _)
        exact ⟨by linarith, by linarith⟩
      · have hne : c ≠ a := fun h => ha (h ▸ hc')
        simp [Function.update_of_ne hne, h2 c hc']
    · intro c hc
      rcases Finset.mem_insert.mp hc with rfl | hc'
      · simp only [Function.update_self]
        exact hybad 0 (Finset.mem_insert_self 0 _) hyI
      · have hne : c ≠ a := fun h => ha (h ▸ hc')
        simp [Function.update_of_ne hne, h3 c hc']
    · intro c₁ hc₁ c₂ hc₂ heq
      rcases Finset.mem_insert.mp hc₁ with rfl | hc₁' <;>
      rcases Finset.mem_insert.mp hc₂ with rfl | hc₂'
      · rfl
      · have hne2 : c₂ ≠ c₁ := fun h => ha (h ▸ hc₂')
        simp only [Function.update_self, Function.update_of_ne hne2] at heq
        exact (hybad (Int.fract (x c₂))
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hc₂')) hyI heq).elim
      · have hne1 : c₁ ≠ c₂ := fun h => ha (h ▸ hc₁')
        simp only [Function.update_self, Function.update_of_ne hne1] at heq
        exact (hybad (Int.fract (x c₁))
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hc₁')) hyI heq.symm).elim
      · have hne1 : c₁ ≠ a := fun h => ha (h ▸ hc₁')
        have hne2 : c₂ ≠ a := fun h => ha (h ▸ hc₂')
        simp only [Function.update_of_ne hne1, Function.update_of_ne hne2] at heq
        exact h4 c₁ hc₁' c₂ hc₂' heq

/-- Lemma 2C: Perturbation of an invertible linear map around a generic interior point
has `HasZeroSimplex` on a UNIQUE Kuhn simplex in the box! -/
private theorem exists_unique_kuhn_of_generic {S : Type*} [Fintype S] [DecidableEq S]
    {D M : ℕ} (hD : Fintype.card S = D)
    (lo hi : S → ℤ) (hlo0 : ∀ c, 0 ≤ lo c) (hhiM : ∀ c, hi c ≤ M)
    (x : S → ℝ)
    (hopen : ∀ c, (lo c : ℝ) < x c ∧ x c < (hi c : ℝ))
    (hfrac0 : ∀ c, Int.fract (x c) ≠ 0)
    (hfrac_inj : Function.Injective (fun c => Int.fract (x c)))
    (L : (S → ℝ) ≃ₗ[ℝ] (Fin D → ℝ)) :
    ∃ ε > 0, ∀ g : (S → ℤ) → (Fin D → ℝ),
      (∀ s : S → ℤ, (∀ c, lo c ≤ s c ∧ s c ≤ hi c) →
        ‖g s - L (fun c => (s c : ℝ) - x c)‖ < ε) →
      (Finset.univ.filter (fun s : (S → Fin M) × (Fin D ≃ S) =>
        (∀ c, lo c ≤ (s.1 c : ℤ) ∧ (s.1 c : ℤ) < hi c) ∧
        HasZeroSimplex (fun t => g (kuhnVert (fun c => (s.1 c : ℤ)) s.2 t)))).card = 1 := by
  let qZ : (S → Fin M) → (S → ℤ) := fun q c => (q c : ℤ)
  let linVal : (S → ℤ) → (Fin D → ℝ) := fun s => L (fun c => (s c : ℝ) - x c)
  -- Construct the unique simplex (q*, π*)!
  let qstar : S → Fin M := fun c =>
    ⟨⌊x c⌋.toNat, by
      have h1 : lo c ≤ ⌊x c⌋ := Int.le_floor.mpr (hopen c).1.le
      have h2 : ⌊x c⌋ < hi c := Int.floor_lt.mpr (hopen c).2
      have h3 := hlo0 c; have h4 := hhiM c
      omega⟩
  have hqstar_eq : ∀ c, (qstar c : ℤ) = ⌊x c⌋ := by
    intro c
    have h1 : lo c ≤ ⌊x c⌋ := Int.le_floor.mpr (hopen c).1.le
    have h3 := hlo0 c
    simp only [qstar]; omega
  have hqstar_box : ∀ c, lo c ≤ (qstar c : ℤ) ∧ (qstar c : ℤ) < hi c := by
    intro c; rw [hqstar_eq c]
    exact ⟨Int.le_floor.mpr (hopen c).1.le, Int.floor_lt.mpr (hopen c).2⟩
  -- Sort S by strictly decreasing Int.fract (x c) using Fintype.card (S.filter (Int.fract (x ·) > Int.fract (x c)))!
  let rank : S → Fin D := fun c =>
    ⟨(Finset.univ.filter (fun c' : S => Int.fract (x c) < Int.fract (x c'))).card, by
      have hnot : c ∉ Finset.univ.filter (fun c' : S => Int.fract (x c) < Int.fract (x c')) := by simp
      have hlt : (Finset.univ.filter (fun c' : S => Int.fract (x c) < Int.fract (x c'))).card <
          (Finset.univ : Finset S).card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.filter_subset _ _, fun h => hnot (h.symm ▸ Finset.mem_univ c)⟩)
      simpa [hD] using hlt⟩
  have hrank_anti : ∀ c₁ c₂ : S, Int.fract (x c₂) < Int.fract (x c₁) → (rank c₁).val < (rank c₂).val := by
    intro c₁ c₂ hlt
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro c' hc'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc' ⊢
      exact lt_trans hlt hc'
    · intro h
      have hmem : c₁ ∈ Finset.univ.filter (fun c' : S => Int.fract (x c₂) < Int.fract (x c')) := by
        simp [hlt]
      rw [← h] at hmem
      simp at hmem
  have hrank_inj : Function.Injective rank := by
    intro c₁ c₂ h
    by_contra hne
    have hne_f : Int.fract (x c₁) ≠ Int.fract (x c₂) := fun hf => hne (hfrac_inj hf)
    rcases lt_or_gt_of_ne hne_f with hlt | hgt
    · exact (hrank_anti c₂ c₁ hlt).ne' (congrArg Fin.val h)
    · exact (hrank_anti c₁ c₂ hgt).ne (congrArg Fin.val h)
  have hrank_bij : Function.Bijective rank :=
    (Fintype.bijective_iff_injective_and_card rank).mpr ⟨hrank_inj, by simp [hD]⟩
  let πstar : Fin D ≃ S := (Equiv.ofBijective rank hrank_bij).symm
  have hπstar_symm : ∀ c, πstar.symm c = rank c := fun _ => rfl
  have hπstar_anti : ∀ i j : Fin D, i < j → Int.fract (x (πstar j)) < Int.fract (x (πstar i)) := by
    intro i j hij
    by_contra hle
    have hle' : Int.fract (x (πstar i)) ≤ Int.fract (x (πstar j)) := not_lt.mp hle
    have hne : πstar i ≠ πstar j := fun h => hij.ne (πstar.injective h)
    have hlt : Int.fract (x (πstar i)) < Int.fract (x (πstar j)) :=
      lt_of_le_of_ne hle' (fun h => hne (hfrac_inj h))
    have := hrank_anti (πstar j) (πstar i) hlt
    rw [← hπstar_symm, ← hπstar_symm, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at this
    exact (lt_asymm hij this).elim
  -- For (q*, π*), construct strictly positive barycentric weights!
  let tailVal : Fin (D + 1) → ℝ := fun t =>
    if h : t.val = 0 then 1
    else Int.fract (x (πstar ⟨t.val - 1, by omega⟩))
  let wstar : Fin (D + 1) → ℝ := fun t =>
    if h : t.val = D then tailVal t
    else tailVal t - tailVal ⟨t.val + 1, by omega⟩
  have hfract_pos : ∀ c, 0 < Int.fract (x c) := fun c =>
    lt_of_le_of_ne (Int.fract_nonneg (x c)) (hfrac0 c).symm
  have hfract_lt1 : ∀ c, Int.fract (x c) < 1 := fun c => Int.fract_lt_one (x c)
  have hwstar_pos : ∀ t : Fin (D + 1), 0 < wstar t := by
    intro t
    by_cases hD0 : D = 0
    · subst hD0
      simp [wstar, tailVal]
    · by_cases htl : t.val = D
      · simp only [wstar, htl, ↓reduceDIte, tailVal, hD0, ↓reduceDIte]
        exact hfract_pos _
      · simp only [wstar, htl, ↓reduceDIte]
        by_cases ht0 : t.val = 0
        · simp only [tailVal, ht0, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
          linarith [hfract_lt1 (πstar ⟨0, by omega⟩)]
        · have hne1 : t.val + 1 ≠ 0 := by omega
          simp only [tailVal, ht0, hne1, ↓reduceDIte]
          have hlt : (⟨t.val - 1, by omega⟩ : Fin D) < ⟨t.val, by omega⟩ := by
            show t.val - 1 < t.val; omega
          have hanti := hπstar_anti ⟨t.val - 1, by omega⟩ ⟨t.val, by omega⟩ hlt
          simpa using sub_pos.mpr hanti
  have hwstar_tail : ∀ k : Fin (D + 1),
      ∑ t : Fin (D + 1), (if k.val ≤ t.val then wstar t else 0) = tailVal k := by
    intro k
    -- Reverse induction from k = D down to 0
    suffices ∀ n : ℕ, (hn : n ≤ D) →
        ∑ t : Fin (D + 1), (if D - n ≤ t.val then wstar t else 0) =
          tailVal ⟨D - n, by omega⟩ by
      have h1 := this (D - k.val) (by omega)
      have h2 : D - (D - k.val) = k.val := by omega
      simpa [h2] using h1
    intro n
    induction n with
    | zero =>
      intro _
      have hsingle : ∀ t : Fin (D + 1), (if D ≤ t.val then wstar t else 0) =
          if t = Fin.last D then wstar (Fin.last D) else 0 := by
        intro t
        by_cases h : t = Fin.last D
        · subst h; simp
        · have hlt : t.val < D := by have := t.isLt; have : t.val ≠ D := fun h' => h (Fin.ext h'); omega
          have hnot : ¬ (D ≤ t.val) := by omega
          simp [h, hnot]
      simp only [Nat.sub_zero, hsingle, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, wstar,
        Fin.val_last, ↓reduceDIte]
      rfl
    | succ n ih =>
      intro hn
      let k0 : Fin (D + 1) := ⟨D - (n + 1), by omega⟩
      have hk0_lt : k0.val < D := by simp [k0]; omega
      have hsplit : ∀ t : Fin (D + 1),
          (if D - (n + 1) ≤ t.val then wstar t else 0) =
          (if t = k0 then wstar k0 else 0) + (if D - n ≤ t.val then wstar t else 0) := by
        intro t
        by_cases ht : t = k0
        · subst ht
          have h1 : D - (n + 1) ≤ k0.val := by simp [k0]
          have h2 : ¬ (D - n ≤ k0.val) := by simp [k0]; omega
          simp [h1, h2]
        · have hne : t.val ≠ D - (n + 1) := fun h => ht (Fin.ext h)
          have hiff : D - (n + 1) ≤ t.val ↔ D - n ≤ t.val := by omega
          simp [ht, hiff]
      simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [ih (by omega)]
      simp only [wstar, k0, hk0_lt.ne, ↓reduceDIte]
      have hnext : (⟨D - (n + 1) + 1, by omega⟩ : Fin (D + 1)) = ⟨D - n, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hnext]; ring
  have hwstar_sum : ∑ t : Fin (D + 1), wstar t = 1 := by
    have h := hwstar_tail 0
    simp only [Fin.val_zero, Nat.zero_le, ↓reduceIte, tailVal] at h
    exact h
  have hwstar_pt : ∑ t : Fin (D + 1), wstar t • (fun c => ((kuhnVert (qZ qstar) πstar t c : ℤ) : ℝ) - x c) = 0 := by
    funext c
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have hterm : ∀ t : Fin (D + 1),
        wstar t * (((kuhnVert (qZ qstar) πstar t c : ℤ) : ℝ) - x c) =
        wstar t * (-Int.fract (x c)) + if (πstar.symm c).val + 1 ≤ t.val then wstar t else 0 := by
      intro t
      simp only [kuhnVert, qZ, hqstar_eq c, Int.fract]
      have hiff : (πstar.symm c).val < t.val ↔ (πstar.symm c).val + 1 ≤ t.val := by omega
      by_cases h : (πstar.symm c).val < t.val
      · have h' : (πstar.symm c).val + 1 ≤ t.val := hiff.mp h
        simp only [h, h', ↓reduceIte, Int.cast_add, Int.cast_one]
        ring
      · have h' : ¬ ((πstar.symm c).val + 1 ≤ t.val) := fun h'' => h (hiff.mpr h'')
        simp only [h, h', ↓reduceIte, add_zero]
        ring
    simp only [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hwstar_sum, one_mul]
    let k : Fin (D + 1) := ⟨(πstar.symm c).val + 1, by have := (πstar.symm c).isLt; omega⟩
    have ht := hwstar_tail k
    have htk : tailVal k = Int.fract (x c) := by
      simp only [tailVal, k, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
        Nat.add_sub_cancel]
      have : (⟨(πstar.symm c).val, by exact (πstar.symm c).isLt⟩ : Fin D) = πstar.symm c := Fin.ext rfl
      rw [this, Equiv.apply_symm_apply]
    rw [htk] at ht
    change -Int.fract (x c) + ∑ t : Fin (D + 1), (if k.val ≤ t.val then wstar t else 0) = 0
    rw [ht]; ring
  have hwstar_lin : ∑ t : Fin (D + 1), wstar t • linVal (kuhnVert (qZ qstar) πstar t) = 0 := by
    simp only [linVal, ← map_smul, ← map_sum, hwstar_pt, map_zero]
  -- Affine independence of kuhnVert q* π* (and hence of linVal ∘ kuhnVert q* π*)
  have haff_star : ∀ a : Fin (D + 1) → ℝ, (∑ t, a t = 0) →
      (∑ t, a t • linVal (kuhnVert (qZ qstar) πstar t) = 0) → a = 0 := by
    intro a hasum halin
    have hpt : ∑ t : Fin (D + 1), a t • (fun c => ((kuhnVert (qZ qstar) πstar t c : ℤ) : ℝ) - x c) = 0 := by
      apply L.injective
      simpa [linVal, map_sum, map_smul] using halin
    -- For each r : Fin D, coordinate c = πstar r gives ∑_{t > r} a t = 0!
    have htail0 : ∀ r : Fin D, ∑ t : Fin (D + 1), (if r.val < t.val then a t else 0) = 0 := by
      intro r
      have hc := congrFun hpt (πstar r)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hc
      have hterm : ∀ t : Fin (D + 1),
          a t * (((kuhnVert (qZ qstar) πstar t (πstar r) : ℤ) : ℝ) - x (πstar r)) =
          a t * ((qZ qstar (πstar r) : ℝ) - x (πstar r)) + if r.val < t.val then a t else 0 := by
        intro t
        simp only [kuhnVert, Equiv.symm_apply_apply]
        split_ifs <;> push_cast <;> ring
      simp only [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hasum, zero_mul, zero_add] at hc
      exact hc
    -- Recover a t = 0 from last down to 0!
    have ha_tail : ∀ k : Fin (D + 1), ∑ t : Fin (D + 1), (if k.val ≤ t.val then a t else 0) = 0 := by
      intro k
      by_cases hk0 : k.val = 0
      · simpa [hk0] using hasum
      · have h1 := htail0 ⟨k.val - 1, by omega⟩
        have hiff : ∀ t : Fin (D + 1), k.val - 1 < t.val ↔ k.val ≤ t.val := fun t => by omega
        simpa [hiff] using h1
    funext t
    by_cases htl : t.val = D
    · have h1 := ha_tail (Fin.last D)
      have hsingle : ∀ u : Fin (D + 1), (if D ≤ u.val then a u else 0) =
          if u = Fin.last D then a (Fin.last D) else 0 := by
        intro u
        by_cases hu : u = Fin.last D
        · subst hu; simp
        · have : u.val ≠ D := fun h => hu (Fin.ext h)
          have := u.isLt
          have hnot : ¬ (D ≤ u.val) := by omega
          simp [hu, hnot]
      have ht_eq : t = Fin.last D := Fin.ext htl
      rw [ht_eq]
      simpa [hsingle] using h1
    · have h1 := ha_tail t
      have h2 := ha_tail ⟨t.val + 1, by omega⟩
      have hsub : (∑ u : Fin (D + 1), (if t.val ≤ u.val then a u else 0)) -
          (∑ u : Fin (D + 1), (if t.val + 1 ≤ u.val then a u else 0)) = a t := by
        rw [← Finset.sum_sub_distrib]
        have hpt' : ∀ u : Fin (D + 1),
            (if t.val ≤ u.val then a u else 0) - (if t.val + 1 ≤ u.val then a u else 0) =
            if u = t then a t else 0 := by
          intro u
          by_cases hu : u = t
          · subst hu; simp
          · have : u.val ≠ t.val := fun h => hu (Fin.ext h)
            have hiff : t.val ≤ u.val ↔ t.val + 1 ≤ u.val := by omega
            simp [hu, hiff]
        simp only [hpt', Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      dsimp only at h2
      change a t = 0
      linarith
  -- Get ε* > 0 for (q*, π*) from hasZeroSimplex_of_interior_close!
  obtain ⟨ε_star, hε_star, hstar_close⟩ :=
    hasZeroSimplex_of_interior_close (fun t => linVal (kuhnVert (qZ qstar) πstar t))
      wstar hwstar_pos hwstar_sum hwstar_lin haff_star
  -- For every OTHER simplex (q, π) ≠ (q*, π*) in the box, prove ¬ HasZeroSimplex (linVal ∘ kuhnVert)!
  have hother_no_zero : ∀ (q : S → Fin M) (π : Fin D ≃ S),
      (∀ c, lo c ≤ (q c : ℤ) ∧ (q c : ℤ) < hi c) →
      (q, π) ≠ (qstar, πstar) →
      ¬ HasZeroSimplex (fun t => linVal (kuhnVert (qZ q) π t)) := by
    intro q π _ hne ⟨w, hw0, hwsum, hwlin⟩
    have hpt : ∑ t : Fin (D + 1), w t • (fun c => ((kuhnVert (qZ q) π t c : ℤ) : ℝ) - x c) = 0 := by
      apply L.injective
      simpa [linVal, map_sum, map_smul] using hwlin
    -- For every c : S, x c = q c + ∑_{t > π.symm c} w t!
    have hcoord : ∀ c : S, x c = (qZ q c : ℝ) + ∑ t : Fin (D + 1),
        (if (π.symm c).val < t.val then w t else 0) := by
      intro c
      have hc := congrFun hpt c
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hc
      have hterm : ∀ t : Fin (D + 1),
          w t * (((kuhnVert (qZ q) π t c : ℤ) : ℝ) - x c) =
          w t * ((qZ q c : ℝ) - x c) + if (π.symm c).val < t.val then w t else 0 := by
        intro t
        simp only [kuhnVert]
        split_ifs <;> push_cast <;> ring
      simp only [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hwsum, one_mul] at hc
      linarith
    -- Tail sum is in [0, 1], and since Int.fract (x c) ≠ 0, it's in (0, 1), forcing qZ q c = ⌊x c⌋!
    have htail_bounds : ∀ c : S,
        0 ≤ ∑ t : Fin (D + 1), (if (π.symm c).val < t.val then w t else 0) ∧
        ∑ t : Fin (D + 1), (if (π.symm c).val < t.val then w t else 0) ≤ 1 := by
      intro c
      refine ⟨Finset.sum_nonneg fun t _ => by split_ifs; exact hw0 t; exact le_rfl, ?_⟩
      calc ∑ t : Fin (D + 1), (if (π.symm c).val < t.val then w t else 0)
          ≤ ∑ t : Fin (D + 1), w t := Finset.sum_le_sum fun t _ => by split_ifs; exact le_rfl; exact hw0 t
        _ = 1 := hwsum
    have hq_eq : q = qstar := by
      funext c
      have h1 := hcoord c
      have h2 := htail_bounds c
      have hlt1 : ∑ t : Fin (D + 1), (if (π.symm c).val < t.val then w t else 0) < 1 := by
        refine lt_of_le_of_ne h2.2 fun heq1 => hfrac0 c ?_
        rw [h1, heq1]
        have : ((qZ q c : ℝ) + 1) = ((qZ q c + 1 : ℤ) : ℝ) := by push_cast; ring
        rw [this]; exact Int.fract_intCast _
      have hfl : ⌊x c⌋ = qZ q c := by
        rw [h1]
        exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
      apply Fin.ext
      have h3 := hqstar_eq c
      simp only [qZ] at hfl
      omega
    have hfract_eq : ∀ c : S, Int.fract (x c) =
        ∑ t : Fin (D + 1), (if (π.symm c).val < t.val then w t else 0) := by
      intro c
      have h1 := hcoord c
      have hfl : ⌊x c⌋ = qZ q c := by rw [hq_eq]; exact (hqstar_eq c).symm
      rw [Int.fract, hfl, h1]
      ring
    -- Tail sum is antitone in (π.symm c).val!
    have hπ_eq : π = πstar := by
      have hanti : ∀ i j : Fin D, i < j → Int.fract (x (π j)) < Int.fract (x (π i)) := by
        intro i j hij
        have hle : Int.fract (x (π j)) ≤ Int.fract (x (π i)) := by
          rw [hfract_eq (π j), hfract_eq (π i), Equiv.symm_apply_apply, Equiv.symm_apply_apply]
          refine Finset.sum_le_sum fun t _ => ?_
          by_cases h1 : j.val < t.val
          · have h2 : i.val < t.val := lt_trans hij h1
            simp [h1, h2]
          · split_ifs
            · exact hw0 t
            · exact le_rfl
        exact lt_of_le_of_ne hle (fun h => hij.ne (π.injective (hfrac_inj h)).symm)
      -- Therefore π.symm c = rank c = πstar.symm c for every c!
      apply Equiv.symm_bijective.injective
      ext c
      change (π.symm c).val = (rank c).val
      have hset : Finset.univ.filter (fun c' : S => Int.fract (x c) < Int.fract (x c')) =
          (Finset.univ.filter (fun i : Fin D => i.val < (π.symm c).val)).image π := by
        ext c'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hlt
          refine ⟨π.symm c', ?_, Equiv.apply_symm_apply π c'⟩
          by_contra hge
          have hge' : (π.symm c).val ≤ (π.symm c').val := not_lt.mp hge
          rcases eq_or_lt_of_le hge' with heq | hgt
          · have : c = c' := π.symm.injective (Fin.ext heq)
            rw [this] at hlt; exact lt_irrefl _ hlt
          · have := hanti (π.symm c) (π.symm c') hgt
            simp only [Equiv.apply_symm_apply] at this
            exact lt_asymm hlt this
        · rintro ⟨i, hi, rfl⟩
          have := hanti i (π.symm c) hi
          simpa [Equiv.apply_symm_apply] using this
      simp only [rank, hset, Finset.card_image_of_injective _ π.injective]
      have hcard_lt : (Finset.univ.filter (fun i : Fin D => i.val < (π.symm c).val)).card =
          (π.symm c).val := by
        trans (Finset.range (π.symm c).val).card
        · refine Finset.card_bij (fun i _ => i.val)
            (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
            (fun _ _ _ _ h => Fin.ext h)
            (fun k hk => ⟨⟨k, lt_trans (Finset.mem_range.mp hk) (π.symm c).isLt⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
        · exact Finset.card_range _
      exact hcard_lt.symm
    exact hne (Prod.ext hq_eq hπ_eq)
  -- For each OTHER simplex s ≠ (q*, π*), compactness of the standard simplex gives δ_s > 0!
  let stdSimplex : Set (Fin (D + 1) → ℝ) := {w | (∀ t, 0 ≤ w t) ∧ ∑ t, w t = 1}
  have hstd_compact : IsCompact stdSimplex := by
    have hclosed : IsClosed stdSimplex := by
      have : stdSimplex = (⋂ t : Fin (D + 1), {w : Fin (D + 1) → ℝ | 0 ≤ w t}) ∩
          {w : Fin (D + 1) → ℝ | ∑ t, w t = 1} := by ext w; simp [stdSimplex]
      rw [this]
      refine IsClosed.inter (isClosed_iInter fun t => isClosed_le continuous_const (continuous_apply t))
        (isClosed_eq (continuous_finsetSum _ fun t _ => continuous_apply t) continuous_const)
    have hbdd : Bornology.IsBounded stdSimplex := by
      rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨1, fun w hw => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro t
      have hle : w t ≤ ∑ u, w u := Finset.single_le_sum (fun u _ => hw.1 u) (Finset.mem_univ t)
      rw [Real.norm_of_nonneg (hw.1 t)]; linarith [hw.2]
    exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  have hstd_ne : stdSimplex.Nonempty :=
    ⟨fun t => if t = 0 then 1 else 0, fun t => by dsimp only; split_ifs <;> norm_num, by simp⟩
  let otherSet : Finset ((S → Fin M) × (Fin D ≃ S)) :=
    Finset.univ.filter (fun s => (∀ c, lo c ≤ (s.1 c : ℤ) ∧ (s.1 c : ℤ) < hi c) ∧ s ≠ (qstar, πstar))
  have hother_gap : ∀ s ∈ otherSet,
      ∃ δ > 0, ∀ w : Fin (D + 1) → ℝ, (∀ t, 0 ≤ w t) → (∑ t, w t = 1) →
        δ ≤ ‖∑ t, w t • linVal (kuhnVert (qZ s.1) s.2 t)‖ := by
    intro s hs
    have hcont : Continuous (fun w : Fin (D + 1) → ℝ =>
        ‖∑ t : Fin (D + 1), w t • linVal (kuhnVert (qZ s.1) s.2 t)‖) := by
      refine Continuous.norm (continuous_finsetSum _ fun t _ => ?_)
      exact (continuous_apply t).smul continuous_const
    obtain ⟨w₀, hw₀mem, hw₀min⟩ := hstd_compact.exists_isMinOn hstd_ne hcont.continuousOn
    have hpos : 0 < ‖∑ t, w₀ t • linVal (kuhnVert (qZ s.1) s.2 t)‖ := by
      rw [norm_pos_iff]
      intro h0
      have hs' := Finset.mem_filter.mp hs
      exact hother_no_zero s.1 s.2 hs'.2.1 hs'.2.2 ⟨w₀, hw₀mem.1, hw₀mem.2, h0⟩
    exact ⟨‖∑ t, w₀ t • linVal (kuhnVert (qZ s.1) s.2 t)‖, hpos,
      fun w hw0 hwsum => hw₀min ⟨hw0, hwsum⟩⟩
  choose δOf hδOf_pos hδOf_le using hother_gap
  -- Take ε = min of ε_star and all δOf s!
  let epsSet : Finset ℝ := insert ε_star (otherSet.attach.image (fun s => δOf s.1 s.2))
  have heps_ne : epsSet.Nonempty := Finset.insert_nonempty _ _
  let ε := epsSet.min' heps_ne
  have hε_pos : 0 < ε := by
    rw [Finset.lt_min'_iff]
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr'
    · exact hε_star
    · rcases Finset.mem_image.mp hr' with ⟨s, _, rfl⟩
      exact hδOf_pos s.1 s.2
  have hε_le_star : ε ≤ ε_star := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  have hε_le_other : ∀ s (hs : s ∈ otherSet), ε ≤ δOf s hs := fun s hs =>
    Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨s, hs⟩, Finset.mem_attach _ _, rfl⟩))
  refine ⟨ε, hε_pos, fun g hg => ?_⟩
  have hvert_inBox : ∀ (q : S → Fin M) (π : Fin D ≃ S),
      (∀ c, lo c ≤ (q c : ℤ) ∧ (q c : ℤ) < hi c) →
      ∀ t : Fin (D + 1), ∀ c : S, lo c ≤ kuhnVert (qZ q) π t c ∧ kuhnVert (qZ q) π t c ≤ hi c := by
    intro q π hq t c
    have hbc := hq c
    simp only [kuhnVert, qZ]
    split_ifs <;> omega
  have hfilt_eq : Finset.univ.filter (fun s : (S → Fin M) × (Fin D ≃ S) =>
      (∀ c, lo c ≤ (s.1 c : ℤ) ∧ (s.1 c : ℤ) < hi c) ∧
      HasZeroSimplex (fun t => g (kuhnVert (qZ s.1) s.2 t))) = {(qstar, πstar)} := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hsbox, hsz⟩
      by_contra hne
      have hs_other : s ∈ otherSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsbox, hne⟩
      have hno := not_hasZeroSimplex_of_close
        (fun t => linVal (kuhnVert (qZ s.1) s.2 t))
        (fun t => g (kuhnVert (qZ s.1) s.2 t))
        (hδOf_le s hs_other)
        (fun t => lt_of_lt_of_le (hg _ (hvert_inBox s.1 s.2 hsbox t)) (hε_le_other s hs_other))
      exact hno hsz
    · rintro rfl
      refine ⟨hqstar_box, hstar_close _ fun t => ?_⟩
      exact lt_of_lt_of_le (hg _ (hvert_inBox qstar πstar hqstar_box t)) hε_le_star
  rw [hfilt_eq, Finset.card_singleton]

end KuhnBasic

/-! ### Section 3: Binary digits, SignGroup, and the polynomial multiplication map G₀ -/

private lemma testBit_lt_self {n j : ℕ} (h : n.testBit j = true) : j < n := by
  have h1 : 2 ^ j ≤ n := by
    by_contra hlt
    have hgt : n < 2 ^ j := not_le.mp hlt
    rw [Nat.testBit_eq_false_of_lt hgt] at h
    exact Bool.false_ne_true h
  exact lt_of_lt_of_le Nat.lt_two_pow_self h1

private abbrev BitIdx (n : ℕ) := {j : ℕ // n.testBit j = true}

private noncomputable instance instFintypeBitIdx (n : ℕ) : Fintype (BitIdx n) :=
  Fintype.ofFinset ((Finset.range n).filter (fun j => n.testBit j = true)) (fun j => by
    simp only [Finset.mem_filter, Finset.mem_range]
    change j < n ∧ n.testBit j = true ↔ n.testBit j = true
    exact ⟨And.right, fun h => ⟨testBit_lt_self h, h⟩⟩)

private lemma bitIdx_card_and_sum (n : ℕ) :
    Fintype.card (BitIdx n) = (Nat.digits 2 n).count 1 ∧
    ∑ i : BitIdx n, 2 ^ i.val = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn0 : n = 0
    · subst hn0
      have hemp : IsEmpty (BitIdx 0) := ⟨fun ⟨j, hj⟩ => by simp at hj⟩
      simp [Fintype.card_eq_zero]
    · have hlt : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn0) (by omega)
      obtain ⟨hcard, hsum⟩ := ih (n / 2) hlt
      rw [Nat.digits_def' (by omega : 1 < 2) (Nat.pos_of_ne_zero hn0)]
      have htb_s : ∀ j : ℕ, n.testBit (j + 1) = (n / 2).testBit j := fun j =>
        Nat.testBit_succ n j
      have htb0 : n.testBit 0 = decide (n % 2 = 1) := by
        rw [Nat.testBit_zero]
      by_cases hodd : n % 2 = 1
      · have h0 : n.testBit 0 = true := by rw [htb0, hodd]; rfl
        let e : Option (BitIdx (n / 2)) ≃ BitIdx n :=
          { toFun := fun o => match o with
              | none => ⟨0, h0⟩
              | some ⟨j, hj⟩ => ⟨j + 1, by rw [htb_s]; exact hj⟩
            invFun := fun ⟨k, hk⟩ => match k with
              | 0 => none
              | j + 1 => some ⟨j, by rw [← htb_s]; exact hk⟩
            left_inv := fun o => by cases o <;> rfl
            right_inv := fun ⟨k, hk⟩ => by cases k <;> rfl }
        constructor
        · rw [← Fintype.card_congr e, Fintype.card_option, hcard, List.count_cons]
          simp [hodd]
        · rw [← Equiv.sum_comp e, Fintype.sum_option]
          simp only [e, Equiv.coe_fn_mk, pow_zero, pow_succ', ← Finset.mul_sum, hsum]
          omega
      · have heven : n % 2 = 0 := by omega
        have h0 : n.testBit 0 = false := by rw [htb0, heven]; rfl
        let e : BitIdx (n / 2) ≃ BitIdx n :=
          { toFun := fun ⟨j, hj⟩ => ⟨j + 1, by rw [htb_s]; exact hj⟩
            invFun := fun ⟨k, hk⟩ => match k with
              | 0 => (Bool.false_ne_true (h0.symm.trans hk)).elim
              | j + 1 => ⟨j, by rw [← htb_s]; exact hk⟩
            left_inv := fun ⟨j, hj⟩ => rfl
            right_inv := fun ⟨k, hk⟩ => by
              cases k with
              | zero => exact (Bool.false_ne_true (h0.symm.trans hk)).elim
              | succ j => rfl }
        constructor
        · rw [← Fintype.card_congr e, hcard, List.count_cons]
          simp [heven]
        · rw [← Equiv.sum_comp e]
          simp only [e, Equiv.coe_fn_mk, pow_succ', ← Finset.mul_sum, hsum]
          omega

private lemma odd_choose_two_pow_sub_one (m k : ℕ) (hk : k ≤ 2 ^ m - 1) :
    Odd (Nat.choose (2 ^ m - 1) k) := by
  let X := (Polynomial.X : Polynomial (ZMod 2))
  have hpow : (1 + X) ^ (2 ^ m) = 1 + X ^ (2 ^ m) := by
    have h := add_pow_char_pow (R := Polynomial (ZMod 2)) (1 : Polynomial (ZMod 2)) X 2 m
    simpa using h
  have hneg1 : (-1 : Polynomial (ZMod 2)) = 1 := by
    have : (1 : Polynomial (ZMod 2)) + 1 = 0 := by
      simpa using (CharTwo.add_self_eq_zero (1 : Polynomial (ZMod 2)))
    exact (eq_neg_of_add_eq_zero_left this).symm
  have hgeom : (1 + X) * ∑ j ∈ Finset.range (2 ^ m), X ^ j = 1 + X ^ (2 ^ m) := by
    have h1 := geom_sum_mul X (2 ^ m)
    have hneg : X - 1 = 1 + X := by rw [sub_eq_add_neg, hneg1, add_comm]
    have hneg2 : X ^ (2 ^ m) - 1 = 1 + X ^ (2 ^ m) := by rw [sub_eq_add_neg, hneg1, add_comm]
    rw [mul_comm, ← hneg, h1, hneg2]
  have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hpow_split : (1 + X) ^ (2 ^ m) = (1 + X) * (1 + X) ^ (2 ^ m - 1) := by
    conv_lhs => rw [show 2 ^ m = (2 ^ m - 1) + 1 by omega, pow_succ, mul_comm]
  have h1X_ne : (1 + X : Polynomial (ZMod 2)) ≠ 0 := by
    intro h
    have h1 := congrArg (fun p : Polynomial (ZMod 2) => p.coeff 0) h
    simp [X] at h1
  have heq : (1 + X) ^ (2 ^ m - 1) = ∑ j ∈ Finset.range (2 ^ m), X ^ j := by
    apply mul_left_cancel₀ h1X_ne
    rw [← hpow_split, hpow, hgeom]
  have hcoeff := congrArg (fun p : Polynomial (ZMod 2) => p.coeff k) heq
  have hlhs : ((1 + X) ^ (2 ^ m - 1)).coeff k = ((Nat.choose (2 ^ m - 1) k : ℕ) : ZMod 2) := by
    rw [add_comm, add_pow, Polynomial.finsetSum_coeff]
    have hterm : ∀ j ∈ Finset.range (2 ^ m - 1 + 1),
        (X ^ j * 1 ^ (2 ^ m - 1 - j) * ((Nat.choose (2 ^ m - 1) j : ℕ) : Polynomial (ZMod 2))).coeff k =
        if j = k then ((Nat.choose (2 ^ m - 1) j : ℕ) : ZMod 2) else 0 := by
      intro j _
      rw [one_pow, mul_one, mul_comm, ← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul_X_pow]
      by_cases hjk : k = j
      · subst hjk; simp
      · have hne : j ≠ k := Ne.symm hjk
        simp [hjk, hne]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    have hlt : k ∈ Finset.range (2 ^ m - 1 + 1) := Finset.mem_range.mpr (by omega)
    simp [hlt]
  have hrhs : (∑ j ∈ Finset.range (2 ^ m), X ^ j).coeff k = (1 : ZMod 2) := by
    rw [Polynomial.finsetSum_coeff]
    have hterm : ∀ j ∈ Finset.range (2 ^ m), (X ^ j).coeff k = if j = k then (1 : ZMod 2) else 0 := by
      intro j _
      rw [Polynomial.coeff_X_pow]
      by_cases hjk : k = j
      · subst hjk; simp
      · simp [hjk, Ne.symm hjk]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    have hlt : k ∈ Finset.range (2 ^ m) := Finset.mem_range.mpr (by omega)
    simp [hlt]
  rw [hlhs, hrhs] at hcoeff
  have hmod : Nat.choose (2 ^ m - 1) k % 2 = 1 := by
    have := congrArg ZMod.val hcoeff
    simpa [ZMod.val_natCast, ZMod.val_one] using this
  exact Nat.odd_iff.mpr hmod

/-- The sign-flip group `G = (I → Bool) × Bool` under coordinatewise XOR. -/
private structure SignGroup (I : Type*) where
  eps : I → Bool
  eta : Bool

private instance instGroupSignGroup (I : Type*) : Group (SignGroup I) where
  mul g h := ⟨fun i => xor (g.eps i) (h.eps i), xor g.eta h.eta⟩
  one := ⟨fun _ => false, false⟩
  inv g := g
  mul_assoc a b c := by
    cases a; cases b; cases c
    show SignGroup.mk _ _ = SignGroup.mk _ _
    congr 1
    · funext i; exact Bool.xor_assoc _ _ _
    · exact Bool.xor_assoc _ _ _
  one_mul a := by
    cases a; show SignGroup.mk _ _ = SignGroup.mk _ _; congr 1
    · funext i; exact Bool.false_xor _
    · exact Bool.false_xor _
  mul_one a := by
    cases a; show SignGroup.mk _ _ = SignGroup.mk _ _; congr 1
    · funext i; exact Bool.xor_false _
    · exact Bool.xor_false _
  inv_mul_cancel a := by
    cases a; show SignGroup.mk _ _ = SignGroup.mk _ _; congr 1
    · funext i; exact Bool.xor_self _
    · exact Bool.xor_self _

private noncomputable instance instFintypeSignGroup (I : Type*) [Fintype I] :
    Fintype (SignGroup I) :=
  Fintype.ofEquiv ((I → Bool) × Bool)
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun g => (g.eps, g.eta)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

private lemma linFactor_eq_sub (r : ℕ) :
    (Polynomial.X + Polynomial.C ((r + 1 : ℕ) : ℝ)) =
    (Polynomial.X - Polynomial.C (-((r + 1 : ℕ) : ℝ))) := by
  rw [map_neg, sub_neg_eq_add]

private lemma neg_nat_succ_ne {a b : ℕ} (h : a ≠ b) :
    -((a + 1 : ℕ) : ℝ) ≠ -((b + 1 : ℕ) : ℝ) := by
  intro heq
  have h1 : ((a + 1 : ℕ) : ℝ) = ((b + 1 : ℕ) : ℝ) := neg_inj.mp heq
  have h2 : a + 1 = b + 1 := Nat.cast_injective h1
  exact h (Nat.succ.inj h2)

private lemma coeff_prod_X_add_pos (s : Finset ℕ) :
    (∀ k ≤ s.card, 0 < (∏ r ∈ s, (Polynomial.X + Polynomial.C ((r + 1 : ℕ) : ℝ))).coeff k) ∧
    (∀ k > s.card, (∏ r ∈ s, (Polynomial.X + Polynomial.C ((r + 1 : ℕ) : ℝ))).coeff k = 0) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty]
    constructor
    · intro k hk
      have hk0 : k = 0 := by omega
      subst hk0; simp
    · intro k hk
      simp [Polynomial.coeff_one, Nat.ne_of_gt hk]
  | @insert r s' hr ih =>
    rw [Finset.prod_insert hr, Finset.card_insert_of_notMem hr]
    set P := ∏ a ∈ s', (Polynomial.X + Polynomial.C ((a + 1 : ℕ) : ℝ))
    have hmul : ∀ k, ((Polynomial.X + Polynomial.C ((r + 1 : ℕ) : ℝ)) * P).coeff k =
        (if k = 0 then 0 else P.coeff (k - 1)) + ((r + 1 : ℕ) : ℝ) * P.coeff k := by
      intro k
      rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul]
      congr 1
      cases k with
      | zero => simp
      | succ j => simp [Polynomial.coeff_X_mul]
    have hrpos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
    constructor
    · intro k hk
      rw [hmul]
      by_cases hk0 : k = 0
      · subst hk0
        simp only [↓reduceIte, zero_add]
        exact mul_pos hrpos (ih.1 0 (Nat.zero_le _))
      · simp only [hk0, ↓reduceIte]
        have h1 : 0 < P.coeff (k - 1) := ih.1 (k - 1) (by omega)
        by_cases hkle : k ≤ s'.card
        · have h2 : 0 < P.coeff k := ih.1 k hkle
          linarith [mul_pos hrpos h2]
        · have h2 : P.coeff k = 0 := ih.2 k (by omega)
          rw [h2, mul_zero, add_zero]; exact h1
    · intro k hk
      rw [hmul]
      have hk0 : k ≠ 0 := by omega
      simp only [hk0, ↓reduceIte, ih.2 (k - 1) (by omega), ih.2 k (by omega), mul_zero, add_zero]

private lemma prod_X_add_monic (s : Finset ℕ) :
    (∏ r ∈ s, (Polynomial.X + Polynomial.C ((r + 1 : ℕ) : ℝ))).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_add_C _

private lemma prod_X_add_natDegree (s : Finset ℕ) :
    (∏ r ∈ s, (Polynomial.X + Polynomial.C ((r + 1 : ℕ) : ℝ))).natDegree = s.card := by
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_add_C _)]
  rw [Finset.sum_congr rfl fun r _ => Polynomial.natDegree_X_add_C ((r + 1 : ℕ) : ℝ)]
  simp

private lemma prod_X_add_isCoprime {s t : Finset ℕ} (hdisj : Disjoint s t) :
    IsCoprime
      (∏ r ∈ s, (Polynomial.X + Polynomial.C ((r + 1 : ℕ) : ℝ)))
      (∏ r ∈ t, (Polynomial.X + Polynomial.C ((r + 1 : ℕ) : ℝ))) := by
  refine IsCoprime.prod_left fun a ha => IsCoprime.prod_right fun b hb => ?_
  have hne : a ≠ b := fun h => Finset.disjoint_left.mp hdisj ha (h ▸ hb)
  rw [linFactor_eq_sub a, linFactor_eq_sub b]
  exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
    (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (neg_nat_succ_ne hne)))

/-- Factoring `P * Q = C λ * ∏_{r ∈ s} (X + r + 1)` with degree bounds `deg P ≤ d - 1, deg Q ≤ d`. -/
private lemma factor_prod_X_add {d : ℕ} (hd : 1 ≤ d)
    {P Q : Polynomial ℝ} {lam : ℝ} (hlam : lam ≠ 0)
    (hPdeg : ∀ k ≥ d, P.coeff k = 0)
    (hQdeg : ∀ k ≥ d + 1, Q.coeff k = 0)
    (hmul : P * Q = Polynomial.C lam *
      ∏ r ∈ Finset.range (2 * d - 1), (Polynomial.X + Polynomial.C ((r + 1 : ℕ) : ℝ))) :
    ∃ (t : Finset ℕ) (α β : ℝ),
      t ⊆ Finset.range (2 * d - 1) ∧ t.card = d - 1 ∧
      α ≠ 0 ∧ β ≠ 0 ∧ α * β = lam ∧
      P = Polynomial.C α * ∏ r ∈ t, (Polynomial.X + Polynomial.C ((r + 1 : ℕ) : ℝ)) ∧
      Q = Polynomial.C β * ∏ r ∈ (Finset.range (2 * d - 1) \ t),
        (Polynomial.X + Polynomial.C ((r + 1 : ℕ) : ℝ)) := by
  let S := Finset.range (2 * d - 1)
  let t := S.filter (fun r => P.IsRoot (-((r + 1 : ℕ) : ℝ)))
  have htS : t ⊆ S := Finset.filter_subset _ _
  let Pt := ∏ r ∈ t, (Polynomial.X + Polynomial.C ((r + 1 : ℕ) : ℝ))
  let Qt := ∏ r ∈ (S \ t), (Polynomial.X + Polynomial.C ((r + 1 : ℕ) : ℝ))
  have hPt_dvd : Pt ∣ P := by
    refine Finset.prod_dvd_of_coprime ?_ fun r hr => ?_
    · intro a _ b _ hab
      change IsCoprime (Polynomial.X + Polynomial.C ((a + 1 : ℕ) : ℝ))
        (Polynomial.X + Polynomial.C ((b + 1 : ℕ) : ℝ))
      rw [linFactor_eq_sub a, linFactor_eq_sub b]
      exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (neg_nat_succ_ne hab)))
    · have hrt : P.IsRoot (-((r + 1 : ℕ) : ℝ)) := (Finset.mem_filter.mp hr).2
      rw [linFactor_eq_sub r]
      exact Polynomial.dvd_iff_isRoot.mpr hrt
  have hQt_dvd : Qt ∣ Q := by
    refine Finset.prod_dvd_of_coprime ?_ fun r hr => ?_
    · intro a _ b _ hab
      change IsCoprime (Polynomial.X + Polynomial.C ((a + 1 : ℕ) : ℝ))
        (Polynomial.X + Polynomial.C ((b + 1 : ℕ) : ℝ))
      rw [linFactor_eq_sub a, linFactor_eq_sub b]
      exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (neg_nat_succ_ne hab)))
    · have hrS : r ∈ S := (Finset.mem_sdiff.mp hr).1
      have hrnt : ¬ P.IsRoot (-((r + 1 : ℕ) : ℝ)) := by
        intro hroot
        exact (Finset.mem_sdiff.mp hr).2 (Finset.mem_filter.mpr ⟨hrS, hroot⟩)
      have heval : (P * Q).eval (-((r + 1 : ℕ) : ℝ)) = 0 := by
        rw [hmul, Polynomial.eval_mul, Polynomial.eval_prod]
        have h0 : ∏ a ∈ S, (Polynomial.X + Polynomial.C ((a + 1 : ℕ) : ℝ)).eval (-((r + 1 : ℕ) : ℝ)) = 0 :=
          Finset.prod_eq_zero hrS (by simp)
        rw [h0, mul_zero]
      rw [Polynomial.eval_mul] at heval
      have hQrt : Q.IsRoot (-((r + 1 : ℕ) : ℝ)) :=
        (mul_eq_zero.mp heval).resolve_left hrnt
      rw [linFactor_eq_sub r]
      exact Polynomial.dvd_iff_isRoot.mpr hQrt
  obtain ⟨A, hPA⟩ := hPt_dvd
  obtain ⟨B, hQB⟩ := hQt_dvd
  have hPtQt : Pt * Qt = ∏ r ∈ S, (Polynomial.X + Polynomial.C ((r + 1 : ℕ) : ℝ)) := by
    rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset htS]
  have hPtQt_ne : Pt * Qt ≠ 0 := by
    rw [hPtQt]; exact (prod_X_add_monic S).ne_zero
  have hAB : A * B = Polynomial.C lam := by
    apply mul_left_cancel₀ hPtQt_ne
    calc (Pt * Qt) * (A * B) = (Pt * A) * (Qt * B) := by ring
      _ = P * Q := by rw [← hPA, ← hQB]
      _ = Polynomial.C lam * (Pt * Qt) := by rw [hmul, hPtQt]
      _ = (Pt * Qt) * Polynomial.C lam := by ring
  have hA_ne : A ≠ 0 := fun h => by
    rw [h, zero_mul] at hAB
    exact hlam (Polynomial.C_eq_zero.mp hAB.symm)
  have hB_ne : B ≠ 0 := fun h => by
    rw [h, mul_zero] at hAB
    exact hlam (Polynomial.C_eq_zero.mp hAB.symm)
  have hdeg_AB : A.natDegree + B.natDegree = 0 := by
    rw [← Polynomial.natDegree_mul hA_ne hB_ne, hAB, Polynomial.natDegree_C]
  have hA_deg0 : A.natDegree = 0 := by omega
  have hB_deg0 : B.natDegree = 0 := by omega
  let α := A.coeff 0
  let β := B.coeff 0
  have hA_eq : A = Polynomial.C α := Polynomial.eq_C_of_natDegree_eq_zero hA_deg0
  have hB_eq : B = Polynomial.C β := Polynomial.eq_C_of_natDegree_eq_zero hB_deg0
  have hαβ : α * β = lam := by
    rw [hA_eq, hB_eq, ← Polynomial.C_mul] at hAB
    exact Polynomial.C_inj.mp hAB
  have hα_ne : α ≠ 0 := left_ne_zero_of_mul (hαβ.symm ▸ hlam)
  have hβ_ne : β ≠ 0 := right_ne_zero_of_mul (hαβ.symm ▸ hlam)
  have hP_eq : P = Polynomial.C α * Pt := by rw [hPA, hA_eq, mul_comm]
  have hQ_eq : Q = Polynomial.C β * Qt := by rw [hQB, hB_eq, mul_comm]
  have hPt_deg : P.natDegree = t.card := by
    rw [hP_eq, Polynomial.natDegree_C_mul hα_ne, prod_X_add_natDegree]
  have hQt_deg : Q.natDegree = (S \ t).card := by
    rw [hQ_eq, Polynomial.natDegree_C_mul hβ_ne, prod_X_add_natDegree]
  have hP_ne : P ≠ 0 := by
    rw [hP_eq]; exact mul_ne_zero (Polynomial.C_ne_zero.mpr hα_ne) (prod_X_add_monic t).ne_zero
  have hQ_ne : Q ≠ 0 := by
    rw [hQ_eq]; exact mul_ne_zero (Polynomial.C_ne_zero.mpr hβ_ne) (prod_X_add_monic (S \ t)).ne_zero
  have ht_le : t.card ≤ d - 1 := by
    by_contra hgt
    have hge : P.natDegree ≥ d := by omega
    exact Polynomial.leadingCoeff_ne_zero.mpr hP_ne (hPdeg P.natDegree hge)
  have hSt_le : (S \ t).card ≤ d := by
    by_contra hgt
    have hge : Q.natDegree ≥ d + 1 := by omega
    exact Polynomial.leadingCoeff_ne_zero.mpr hQ_ne (hQdeg Q.natDegree hge)
  have hcard_sum : (S \ t).card + t.card = 2 * d - 1 := by
    rw [Finset.card_sdiff_add_card_eq_card htS, Finset.card_range]
  have ht_eq : t.card = d - 1 := by omega
  exact ⟨t, α, β, htS, ht_eq, hα_ne, hβ_ne, hαβ, hP_eq, hQ_eq⟩

/-! Continuous simplex coordinates and linear/quadratic expansion for bilinear maps on `HatY`. -/

private def sExtReal {J : Type*} {m : J → ℕ} (s : SCoord J m → ℝ) (a : J) (k : ℕ) : ℝ :=
  if k = 0 then 0
  else if h : k - 1 < m a - 1 then s ⟨a, ⟨k - 1, h⟩⟩
  else 1

private def sExtLin {J : Type*} {m : J → ℕ} (h : SCoord J m → ℝ) (a : J) (k : ℕ) : ℝ :=
  if k = 0 then 0
  else if hk : k - 1 < m a - 1 then h ⟨a, ⟨k - 1, hk⟩⟩
  else 0

private def yReal {J : Type*} {m : J → ℕ} (s : SCoord J m → ℝ) (c : Coord J m) : ℝ :=
  sExtReal s c.1 (c.2.val + 1) - sExtReal s c.1 c.2.val

private def yLin {J : Type*} {m : J → ℕ} : (SCoord J m → ℝ) →ₗ[ℝ] (Coord J m → ℝ) where
  toFun h c := sExtLin h c.1 (c.2.val + 1) - sExtLin h c.1 c.2.val
  map_add' h₁ h₂ := by
    funext ⟨a, r⟩
    simp only [Pi.add_apply]
    have hadd : ∀ k, sExtLin (h₁ + h₂) a k = sExtLin h₁ a k + sExtLin h₂ a k := fun k => by
      unfold sExtLin; split_ifs <;> simp
    rw [hadd, hadd]; ring
  map_smul' t h := by
    funext ⟨a, r⟩
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    have hsm : ∀ k, sExtLin (t • h) a k = t * sExtLin h a k := fun k => by
      unfold sExtLin; split_ifs <;> simp
    rw [hsm, hsm]; ring

private lemma yReal_add {J : Type*} {m : J → ℕ} (s h : SCoord J m → ℝ) :
    yReal (s + h) = yReal s + yLin h := by
  funext ⟨a, r⟩
  simp only [yReal, yLin, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply]
  have hstep : ∀ k, sExtReal (s + h) a k = sExtReal s a k + sExtLin h a k := fun k => by
    unfold sExtReal sExtLin; split_ifs <;> simp
  rw [hstep, hstep]; ring

private lemma yVal_eq_yReal {J : Type*} {m : J → ℕ} {M : ℕ} (hM : 0 < M)
    (s : SCoord J m → ℤ) :
    yVal M s = yReal (fun c => (s c : ℝ) / (M : ℝ)) := by
  funext ⟨a, r⟩
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hstep : ∀ k, ((sExt M s a k : ℤ) : ℝ) / (M : ℝ) =
      sExtReal (fun c => (s c : ℝ) / (M : ℝ)) a k := fun k => by
    unfold sExt sExtReal
    split_ifs <;> simp [div_self hM']
  simp only [yVal, yReal, Int.cast_sub, sub_div, hstep]

private lemma yLin_sum_zero {J : Type*} {m : J → ℕ} (hm : ∀ a, 1 ≤ m a)
    (h : SCoord J m → ℝ) (a : J) :
    ∑ r : Fin (m a), yLin h ⟨a, r⟩ = 0 := by
  simp only [yLin, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Fin.sum_univ_eq_sum_range (fun k => sExtLin h a (k + 1) - sExtLin h a k)]
  rw [Finset.sum_range_sub (fun k => sExtLin h a k) (m a)]
  have h0 : sExtLin h a 0 = 0 := by simp [sExtLin]
  have hm0 : m a ≠ 0 := by have := hm a; omega
  have htop : sExtLin h a (m a) = 0 := by simp [sExtLin, hm0]
  rw [h0, htop, sub_self]

private lemma yLin_injective {J : Type*} {m : J → ℕ} :
    Function.Injective (yLin (J := J) (m := m)) := by
  rw [injective_iff_map_eq_zero]
  intro h hh
  funext ⟨a, r⟩
  have htel : ∀ k ≤ m a, sExtLin h a k = 0 := by
    intro k hk
    induction k with
    | zero => simp [sExtLin]
    | succ k ih =>
      have hk_lt : k < m a := by omega
      have h0 : yLin h ⟨a, ⟨k, hk_lt⟩⟩ = 0 := congrFun hh ⟨a, ⟨k, hk_lt⟩⟩
      simp only [yLin, LinearMap.coe_mk, AddHom.coe_mk] at h0
      linarith [ih (by omega)]
  have h1 := htel (r.val + 1) (by have := r.isLt; omega)
  simpa [sExtLin, r.isLt] using h1

private lemma norm_yLin_le {J : Type*} [Fintype J] {m : J → ℕ}
    (h : SCoord J m → ℝ) (c : Coord J m) :
    |yLin h c| ≤ 2 * ‖h‖ := by
  rcases c with ⟨a, r⟩
  simp only [yLin, LinearMap.coe_mk, AddHom.coe_mk]
  have hb : ∀ k, |sExtLin h a k| ≤ ‖h‖ := fun k => by
    unfold sExtLin
    split_ifs with h1 h2
    · simp
    · simpa [Real.norm_eq_abs] using norm_le_pi_norm h ⟨a, ⟨k - 1, h2⟩⟩
    · simp
  calc |sExtLin h a (r.val + 1) - sExtLin h a r.val|
      ≤ |sExtLin h a (r.val + 1)| + |sExtLin h a r.val| := abs_sub _ _
    _ ≤ ‖h‖ + ‖h‖ := add_le_add (hb _) (hb _)
    _ = 2 * ‖h‖ := by ring

private lemma yReal_of_pos_coords {J : Type*} {m : J → ℕ} (hm : ∀ a, 1 ≤ m a)
    (x : Coord J m → ℝ) (hpos : ∀ c, 0 < x c) (hsum : ∀ a, ∑ r : Fin (m a), x ⟨a, r⟩ = 1) :
    ∃ s : SCoord J m → ℝ,
      yReal s = x ∧
      (∀ a : J, ∀ r : Fin (m a), sExtReal s a r.val < sExtReal s a (r.val + 1)) := by
  let s : SCoord J m → ℝ := fun ⟨a, r⟩ =>
    ∑ j ∈ Finset.range (r.val + 1), if hj : j < m a then x ⟨a, ⟨j, hj⟩⟩ else 0
  have hsExt : ∀ (a : J) (k : ℕ), k ≤ m a →
      sExtReal s a k = ∑ j ∈ Finset.range k, if hj : j < m a then x ⟨a, ⟨j, hj⟩⟩ else 0 := by
    intro a k hk
    unfold sExtReal
    by_cases hk0 : k = 0
    · simp [hk0]
    · simp only [hk0, ↓reduceIte]
      by_cases hlt : k - 1 < m a - 1
      · simp only [hlt, ↓reduceDIte, s]
        have : k - 1 + 1 = k := by omega
        rw [this]
      · simp only [hlt, ↓reduceDIte]
        have hkm : k = m a := by have := hm a; omega
        subst hkm
        rw [← hsum a, ← Fin.sum_univ_eq_sum_range (fun j => if hj : j < m a then x ⟨a, ⟨j, hj⟩⟩ else 0)]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [j.isLt]
  have hy : yReal s = x := by
    funext ⟨a, r⟩
    simp only [yReal, hsExt a (r.val + 1) (by omega), hsExt a r.val (by omega),
      Finset.sum_range_succ, add_sub_cancel_left, r.isLt, ↓reduceDIte]
  refine ⟨s, hy, fun a r => ?_⟩
  have h1 : yReal s ⟨a, r⟩ = x ⟨a, r⟩ := congrFun hy ⟨a, r⟩
  have h2 := hpos ⟨a, r⟩
  simp only [yReal] at h1
  linarith


section PolyMapSetup

variable {n : ℕ}

private abbrev JIdx (n : ℕ) := Option (BitIdx n)
private abbrev dPow {n : ℕ} (i : BitIdx n) : ℕ := 2 ^ i.val
private abbrev ZIdx (n : ℕ) := Σ i : BitIdx n, Fin (dPow i + 1)
private abbrev BIdx (n : ℕ) := Σ i : BitIdx n, Fin (2 * dPow i)

private noncomputable abbrev mBlock (n : ℕ) : JIdx n → ℕ
  | some i => dPow i
  | none => Fintype.card (ZIdx n)

private lemma nonempty_bitIdx (hn : 2 ≤ n) : Nonempty (BitIdx n) := by
  have hsum := (bitIdx_card_and_sum n).2
  by_contra hempty
  have : IsEmpty (BitIdx n) := not_nonempty_iff.mp hempty
  simp at hsum; omega

private lemma mBlock_pos (hn : 2 ≤ n) (a : JIdx n) : 1 ≤ mBlock n a := by
  cases a with
  | some i => exact Nat.one_le_two_pow
  | none =>
    obtain ⟨i₀⟩ := nonempty_bitIdx hn
    have hpos : 0 < Fintype.card (ZIdx n) := Fintype.card_pos_iff.mpr ⟨⟨i₀, 0⟩⟩
    exact hpos

private lemma card_ZIdx (n : ℕ) :
    Fintype.card (ZIdx n) = n + Fintype.card (BitIdx n) := by
  simp only [ZIdx, Fintype.card_sigma, Fintype.card_fin, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  rw [(bitIdx_card_and_sum n).2]

private lemma card_BIdx (n : ℕ) :
    Fintype.card (BIdx n) = 2 * n := by
  simp only [BIdx, Fintype.card_sigma, Fintype.card_fin, ← Finset.mul_sum]
  rw [(bitIdx_card_and_sum n).2]

private lemma card_SCoord_eq (hn : 2 ≤ n) :
    Fintype.card (SCoord (JIdx n) (mBlock n)) = 2 * n - 1 := by
  have hsum_s : Fintype.card (SCoord (JIdx n) (mBlock n)) =
      (Fintype.card (ZIdx n) - 1) + ∑ i : BitIdx n, (dPow i - 1) := by
    simp only [SCoord, Fintype.card_sigma, Fintype.card_fin, Fintype.sum_option, mBlock]
  have h1 : ∑ i : BitIdx n, (dPow i - 1) + Fintype.card (BitIdx n) = n := by
    have hadd : ∑ i : BitIdx n, (dPow i - 1) + ∑ _i : BitIdx n, 1 = ∑ i : BitIdx n, dPow i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : 1 ≤ dPow i := Nat.one_le_two_pow
      omega
    simpa [Finset.sum_const, (bitIdx_card_and_sum n).2] using hadd
  have h2 := card_ZIdx n
  have hpos : 1 ≤ Fintype.card (ZIdx n) := mBlock_pos hn none
  omega

private noncomputable def eZ (n : ℕ) : ZIdx n ≃ Fin (mBlock n none) :=
  Fintype.equivFin (ZIdx n)

private noncomputable def maskG (n : ℕ) (g : SignGroup (BitIdx n)) :
    Coord (JIdx n) (mBlock n) → Bool
  | ⟨some i, _⟩ => g.eps i
  | ⟨none, r⟩ => xor g.eta (g.eps ((eZ n).symm r).1)

private lemma maskG_one (n : ℕ) (c : Coord (JIdx n) (mBlock n)) : maskG n 1 c = false := by
  rcases c with ⟨a, r⟩
  cases a <;> rfl

private lemma maskG_mul (n : ℕ) (g h : SignGroup (BitIdx n)) (c : Coord (JIdx n) (mBlock n)) :
    maskG n (g * h) c = xor (maskG n g c) (maskG n h c) := by
  rcases c with ⟨a, r⟩
  cases a with
  | some i => rfl
  | none =>
    simp only [maskG]
    show xor (xor g.eta h.eta) (xor (g.eps _) (h.eps _)) =
      xor (xor g.eta (g.eps _)) (xor h.eta (h.eps _))
    cases g.eta <;> cases h.eta <;> cases g.eps ((eZ n).symm r).1 <;> cases h.eps ((eZ n).symm r).1 <;> rfl

private lemma maskG_weight (hn : 2 ≤ n) (g : SignGroup (BitIdx n)) (hg : g ≠ 1) :
    2 ≤ (Finset.univ.filter (fun c : Coord (JIdx n) (mBlock n) => maskG n g c = true)).card := by
  have hpair : ∀ c₁ c₂ : Coord (JIdx n) (mBlock n),
      c₁ ≠ c₂ → maskG n g c₁ = true → maskG n g c₂ = true →
      2 ≤ (Finset.univ.filter (fun c => maskG n g c = true)).card := by
    intro c₁ c₂ hne h1 h2
    have hsub : ({c₁, c₂} : Finset (Coord (JIdx n) (mBlock n))) ⊆
        Finset.univ.filter (fun c => maskG n g c = true) := by
      intro c hc
      rcases Finset.mem_insert.mp hc with rfl | hc'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
      · rcases Finset.mem_singleton.mp hc' with rfl
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
    calc 2 = ({c₁, c₂} : Finset _).card := (Finset.card_pair hne).symm
      _ ≤ _ := Finset.card_le_card hsub
  have hzPair : ∀ i : BitIdx n, xor g.eta (g.eps i) = true →
      2 ≤ (Finset.univ.filter (fun c => maskG n g c = true)).card := by
    intro i hi
    have hdi1 : 1 ≤ dPow i := Nat.one_le_two_pow
    let c₁ : Coord (JIdx n) (mBlock n) := ⟨none, eZ n ⟨i, ⟨0, Nat.succ_pos _⟩⟩⟩
    let c₂ : Coord (JIdx n) (mBlock n) := ⟨none, eZ n ⟨i, ⟨1, by omega⟩⟩⟩
    refine hpair c₁ c₂ ?_ (by simp [c₁, maskG, hi]) (by simp [c₂, maskG, hi])
    intro h
    have h1 : eZ n ⟨i, ⟨0, _⟩⟩ = eZ n ⟨i, ⟨1, _⟩⟩ := eq_of_heq (Sigma.mk.inj h).2
    have h2 := (eZ n).injective h1
    have h3 : (⟨0, Nat.succ_pos _⟩ : Fin (dPow i + 1)) = ⟨1, by omega⟩ := eq_of_heq (Sigma.mk.inj h2).2
    have h4 := congrArg Fin.val h3
    simp at h4
  by_cases heps : ∃ i : BitIdx n, g.eps i = true
  · obtain ⟨i, hi⟩ := heps
    by_cases hxi : xor g.eta (g.eps i) = true
    · exact hzPair i hxi
    · have heta : g.eta = true := by
        revert hxi; rw [hi]; cases g.eta <;> decide
      by_cases hdi : 2 ≤ dPow i
      · let c₁ : Coord (JIdx n) (mBlock n) := ⟨some i, (⟨0, by omega⟩ : Fin (dPow i))⟩
        let c₂ : Coord (JIdx n) (mBlock n) := ⟨some i, (⟨1, by omega⟩ : Fin (dPow i))⟩
        refine hpair c₁ c₂ ?_ (by simp [c₁, maskG, hi]) (by simp [c₂, maskG, hi])
        intro h
        have h1 : (⟨0, by omega⟩ : Fin (dPow i)) = ⟨1, by omega⟩ := eq_of_heq (Sigma.mk.inj h).2
        have h2 := congrArg Fin.val h1
        simp at h2
      · have hdi1 : dPow i = 1 := by have : 1 ≤ dPow i := Nat.one_le_two_pow; omega
        have hsum := (bitIdx_card_and_sum n).2
        have ⟨j, hji⟩ : ∃ j : BitIdx n, j ≠ i := by
          by_contra hall
          push Not at hall
          have h1 : ∑ k : BitIdx n, dPow k = dPow i := by
            have : (Finset.univ : Finset (BitIdx n)) = {i} := by
              ext k; simp [hall k]
            rw [this, Finset.sum_singleton]
          have hsum' : ∑ k : BitIdx n, dPow k = n := hsum
          omega
        have hdj : 2 ≤ dPow j := by
          have hi0 : i.val = 0 := by
            by_contra h0
            have hle : 2 ^ 1 ≤ 2 ^ i.val := Nat.pow_le_pow_right (by omega) (by omega)
            have : 2 ≤ dPow i := by simpa [dPow] using hle
            omega
          have hj0 : j.val ≠ 0 := fun h0 => hji (Subtype.ext (h0.trans hi0.symm))
          have hle : 2 ^ 1 ≤ 2 ^ j.val := Nat.pow_le_pow_right (by omega) (by omega)
          simpa [dPow] using hle
        by_cases hj_eps : g.eps j = true
        · let c₁ : Coord (JIdx n) (mBlock n) := ⟨some j, (⟨0, by omega⟩ : Fin (dPow j))⟩
          let c₂ : Coord (JIdx n) (mBlock n) := ⟨some j, (⟨1, by omega⟩ : Fin (dPow j))⟩
          refine hpair c₁ c₂ ?_ (by simp [c₁, maskG, hj_eps]) (by simp [c₂, maskG, hj_eps])
          intro h
          have h1 : (⟨0, by omega⟩ : Fin (dPow j)) = ⟨1, by omega⟩ := eq_of_heq (Sigma.mk.inj h).2
          have h2 := congrArg Fin.val h1
          simp at h2
        · have hjf : g.eps j = false := Bool.eq_false_iff.mpr hj_eps
          exact hzPair j (by rw [heta, hjf]; rfl)
  · push Not at heps
    have hall_f : ∀ i : BitIdx n, g.eps i = false := fun i => Bool.eq_false_iff.mpr (heps i)
    have heta : g.eta = true := by
      by_contra h
      have hf : g.eta = false := Bool.eq_false_iff.mpr h
      apply hg
      cases g with | mk eps eta =>
      show SignGroup.mk eps eta = SignGroup.mk (fun _ => false) false
      congr 1
      funext i; exact hall_f i
    obtain ⟨i₀⟩ := nonempty_bitIdx hn
    exact hzPair i₀ (by rw [heta, hall_f i₀]; rfl)

private noncomputable def polyU (x : Coord (JIdx n) (mBlock n) → ℝ) (i : BitIdx n) : Polynomial ℝ :=
  ∑ a : Fin (dPow i), Polynomial.C (x ⟨some i, a⟩) * Polynomial.X ^ a.val

private noncomputable def polyZ (x : Coord (JIdx n) (mBlock n) → ℝ) (i : BitIdx n) : Polynomial ℝ :=
  ∑ b : Fin (dPow i + 1), Polynomial.C (x ⟨none, eZ n ⟨i, b⟩⟩) * Polynomial.X ^ b.val

private lemma polyU_coeff (x : Coord (JIdx n) (mBlock n) → ℝ) (i : BitIdx n) (k : ℕ) :
    (polyU x i).coeff k = if hk : k < dPow i then x ⟨some i, ⟨k, hk⟩⟩ else 0 := by
  unfold polyU
  rw [Polynomial.finsetSum_coeff]
  have hterm : ∀ a : Fin (dPow i),
      (Polynomial.C (x ⟨some i, a⟩) * Polynomial.X ^ a.val).coeff k =
      if a.val = k then x ⟨some i, a⟩ else 0 := by
    intro a
    rw [Polynomial.coeff_C_mul_X_pow]
    by_cases h : k = a.val
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [Finset.sum_congr rfl fun a _ => hterm a]
  by_cases hk : k < dPow i
  · simp only [hk, ↓reduceDIte]
    have hiff : ∀ a : Fin (dPow i), a.val = k ↔ a = ⟨k, hk⟩ := fun a =>
      ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    simp [hiff]
  · simp only [hk, ↓reduceDIte]
    refine Finset.sum_eq_zero fun a _ => ?_
    have hne : a.val ≠ k := fun h => hk (h ▸ a.isLt)
    simp [hne]

private lemma polyZ_coeff (x : Coord (JIdx n) (mBlock n) → ℝ) (i : BitIdx n) (k : ℕ) :
    (polyZ x i).coeff k = if hk : k < dPow i + 1 then x ⟨none, eZ n ⟨i, ⟨k, hk⟩⟩⟩ else 0 := by
  unfold polyZ
  rw [Polynomial.finsetSum_coeff]
  have hterm : ∀ b : Fin (dPow i + 1),
      (Polynomial.C (x ⟨none, eZ n ⟨i, b⟩⟩) * Polynomial.X ^ b.val).coeff k =
      if b.val = k then x ⟨none, eZ n ⟨i, b⟩⟩ else 0 := by
    intro b
    rw [Polynomial.coeff_C_mul_X_pow]
    by_cases h : k = b.val
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [Finset.sum_congr rfl fun b _ => hterm b]
  by_cases hk : k < dPow i + 1
  · simp only [hk, ↓reduceDIte]
    have hiff : ∀ b : Fin (dPow i + 1), b.val = k ↔ b = ⟨k, hk⟩ := fun b =>
      ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    simp [hiff]
  · simp only [hk, ↓reduceDIte]
    refine Finset.sum_eq_zero fun b _ => ?_
    have hne : b.val ≠ k := fun h => hk (h ▸ b.isLt)
    simp [hne]

private lemma polyU_eval_one (x : Coord (JIdx n) (mBlock n) → ℝ) (i : BitIdx n) :
    (polyU x i).eval 1 = ∑ a : Fin (dPow i), x ⟨some i, a⟩ := by
  simp [polyU, Polynomial.eval_finsetSum]

private lemma polyZ_eval_one (x : Coord (JIdx n) (mBlock n) → ℝ) (i : BitIdx n) :
    (polyZ x i).eval 1 = ∑ b : Fin (dPow i + 1), x ⟨none, eZ n ⟨i, b⟩⟩ := by
  simp [polyZ, Polynomial.eval_finsetSum]

private lemma polyU_add (x y : Coord (JIdx n) (mBlock n) → ℝ) (i : BitIdx n) :
    polyU (x + y) i = polyU x i + polyU y i := by
  ext k; simp only [Polynomial.coeff_add, polyU_coeff, Pi.add_apply]; split_ifs <;> simp

private lemma polyZ_add (x y : Coord (JIdx n) (mBlock n) → ℝ) (i : BitIdx n) :
    polyZ (x + y) i = polyZ x i + polyZ y i := by
  ext k; simp only [Polynomial.coeff_add, polyZ_coeff, Pi.add_apply]; split_ifs <;> simp

private lemma polyU_smul (r : ℝ) (x : Coord (JIdx n) (mBlock n) → ℝ) (i : BitIdx n) :
    polyU (r • x) i = Polynomial.C r * polyU x i := by
  ext k; simp only [Polynomial.coeff_C_mul, polyU_coeff, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp

private lemma polyZ_smul (r : ℝ) (x : Coord (JIdx n) (mBlock n) → ℝ) (i : BitIdx n) :
    polyZ (r • x) i = Polynomial.C r * polyZ x i := by
  ext k; simp only [Polynomial.coeff_C_mul, polyZ_coeff, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp

private noncomputable def targetPoly (i : BitIdx n) : Polynomial ℝ :=
  ∏ r ∈ Finset.range (2 * dPow i - 1), (Polynomial.X + Polynomial.C ((r + 1 : ℕ) : ℝ))

private noncomputable def bilB (x y : Coord (JIdx n) (mBlock n) → ℝ) : BIdx n → ℝ :=
  fun ⟨i, k⟩ => (polyU x i * polyZ y i).coeff k.val

private lemma bilB_coeff_formula (x y : Coord (JIdx n) (mBlock n) → ℝ)
    (i : BitIdx n) (k : Fin (2 * dPow i)) :
    bilB x y ⟨i, k⟩ = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k.val,
      (if h1 : p.1 < dPow i then x ⟨some i, ⟨p.1, h1⟩⟩ else 0) *
      (if h2 : p.2 < dPow i + 1 then y ⟨none, eZ n ⟨i, ⟨p.2, h2⟩⟩⟩ else 0) := by
  simp only [bilB, Polynomial.coeff_mul, polyU_coeff, polyZ_coeff]

private lemma bilB_continuous :
    Continuous (fun x : Coord (JIdx n) (mBlock n) → ℝ => bilB x x) := by
  apply continuous_pi; intro ⟨i, k⟩
  have heq : (fun x => bilB x x ⟨i, k⟩) = fun x =>
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k.val,
        (if h1 : p.1 < dPow i then x ⟨some i, ⟨p.1, h1⟩⟩ else 0) *
        (if h2 : p.2 < dPow i + 1 then x ⟨none, eZ n ⟨i, ⟨p.2, h2⟩⟩⟩ else 0) :=
    funext fun x => bilB_coeff_formula x x i k
  rw [heq]
  refine continuous_finsetSum _ fun p _ => Continuous.mul ?_ ?_
  · split_ifs with h1
    · exact continuous_apply (⟨some i, ⟨p.1, h1⟩⟩ : Coord (JIdx n) (mBlock n))
    · exact continuous_const
  · split_ifs with h2
    · exact continuous_apply (⟨none, eZ n ⟨i, ⟨p.2, h2⟩⟩⟩ : Coord (JIdx n) (mBlock n))
    · exact continuous_const

private lemma bilB_actG (g : SignGroup (BitIdx n)) (x : Coord (JIdx n) (mBlock n) → ℝ) :
    bilB (fun c => signVal (maskG n g c) * x c) (fun c => signVal (maskG n g c) * x c) =
    signVal g.eta • bilB x x := by
  funext ⟨i, k⟩
  simp only [bilB, Pi.smul_apply, smul_eq_mul]
  have hU : polyU (fun c => signVal (maskG n g c) * x c) i =
      Polynomial.C (signVal (g.eps i)) * polyU x i := by
    ext r; simp only [Polynomial.coeff_C_mul, polyU_coeff, maskG]; split_ifs <;> simp
  have hZ : polyZ (fun c => signVal (maskG n g c) * x c) i =
      Polynomial.C (signVal g.eta * signVal (g.eps i)) * polyZ x i := by
    ext r
    simp only [polyZ_coeff, maskG, Equiv.symm_apply_apply, Polynomial.coeff_C_mul]
    split_ifs <;> simp [signVal_xor]
  rw [hU, hZ]
  have hsq : signVal (g.eps i) * signVal (g.eps i) = 1 := by
    cases g.eps i <;> simp [signVal]
  have hprod : (Polynomial.C (signVal (g.eps i)) * polyU x i) *
      (Polynomial.C (signVal g.eta * signVal (g.eps i)) * polyZ x i) =
      Polynomial.C (signVal g.eta) * (polyU x i * polyZ x i) := by
    calc (Polynomial.C (signVal (g.eps i)) * polyU x i) *
          (Polynomial.C (signVal g.eta * signVal (g.eps i)) * polyZ x i)
        = (Polynomial.C (signVal (g.eps i)) * Polynomial.C (signVal g.eta * signVal (g.eps i))) *
          (polyU x i * polyZ x i) := by ring
      _ = Polynomial.C (signVal g.eta * (signVal (g.eps i) * signVal (g.eps i))) *
          (polyU x i * polyZ x i) := by rw [← Polynomial.C_mul]; congr 2; ring
      _ = Polynomial.C (signVal g.eta) * (polyU x i * polyZ x i) := by rw [hsq, mul_one]
  rw [hprod, Polynomial.coeff_C_mul]

/-- The choice type indexing the positive-orthant zeros of `G₀`. -/
private abbrev ZeroChoice (n : ℕ) :=
  (i : BitIdx n) → ↥(Finset.powersetCard (dPow i - 1) (Finset.range (2 * dPow i - 1)))

private lemma zeroChoice_sub {n : ℕ} (ch : ZeroChoice n) (i : BitIdx n) :
    (ch i).val ⊆ Finset.range (2 * dPow i - 1) :=
  (Finset.mem_powersetCard.mp (ch i).property).1

private lemma zeroChoice_card {n : ℕ} (ch : ZeroChoice n) (i : BitIdx n) :
    (ch i).val.card = dPow i - 1 :=
  (Finset.mem_powersetCard.mp (ch i).property).2

private lemma odd_card_zeroChoice (n : ℕ) : Odd (Fintype.card (ZeroChoice n)) := by
  have hcard : Fintype.card (ZeroChoice n) =
      ∏ i : BitIdx n, Nat.choose (2 * dPow i - 1) (dPow i - 1) := by
    rw [Fintype.card_pi]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_range]
  rw [hcard]
  have hprod_odd : ∀ (S : Finset (BitIdx n)),
      Odd (∏ i ∈ S, Nat.choose (2 * dPow i - 1) (dPow i - 1)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S' ha ih =>
      rw [Finset.prod_insert ha]
      have ha_odd : Odd (Nat.choose (2 * dPow a - 1) (dPow a - 1)) := by
        have h1 : 2 * dPow a = 2 ^ (a.val + 1) := by simp [dPow, pow_succ']
        rw [h1]
        exact odd_choose_two_pow_sub_one (a.val + 1) (dPow a - 1) (by
          have : 1 ≤ dPow a := Nat.one_le_two_pow
          simp [dPow, pow_succ']; omega)
      exact ha_odd.mul ih
  exact hprod_odd Finset.univ

private noncomputable def choiceP {n : ℕ} (ch : ZeroChoice n) (i : BitIdx n) : Polynomial ℝ :=
  ∏ r ∈ (ch i).val, (Polynomial.X + Polynomial.C ((r + 1 : ℕ) : ℝ))

private noncomputable def choiceQ {n : ℕ} (ch : ZeroChoice n) (i : BitIdx n) : Polynomial ℝ :=
  ∏ r ∈ (Finset.range (2 * dPow i - 1) \ (ch i).val), (Polynomial.X + Polynomial.C ((r + 1 : ℕ) : ℝ))

private lemma choiceP_mul_choiceQ {n : ℕ} (ch : ZeroChoice n) (i : BitIdx n) :
    choiceP ch i * choiceQ ch i = targetPoly i := by
  unfold choiceP choiceQ targetPoly
  rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (zeroChoice_sub ch i)]

private lemma choiceP_eval_one_pos {n : ℕ} (ch : ZeroChoice n) (i : BitIdx n) :
    0 < (choiceP ch i).eval 1 := by
  unfold choiceP
  rw [Polynomial.eval_prod]
  refine Finset.prod_pos fun r _ => ?_
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  positivity

private lemma choiceQ_eval_one_pos {n : ℕ} (ch : ZeroChoice n) (i : BitIdx n) :
    0 < (choiceQ ch i).eval 1 := by
  unfold choiceQ
  rw [Polynomial.eval_prod]
  refine Finset.prod_pos fun r _ => ?_
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  positivity

private noncomputable def choiceScale {n : ℕ} (ch : ZeroChoice n) : ℝ :=
  ∑ i : BitIdx n, (choiceP ch i).eval 1 * (choiceQ ch i).eval 1

private lemma choiceScale_pos (hn : 2 ≤ n) (ch : ZeroChoice n) : 0 < choiceScale ch := by
  obtain ⟨i₀⟩ := nonempty_bitIdx hn
  exact Finset.sum_pos' (fun i _ => (mul_pos (choiceP_eval_one_pos ch i) (choiceQ_eval_one_pos ch i)).le)
    ⟨i₀, Finset.mem_univ i₀, mul_pos (choiceP_eval_one_pos ch i₀) (choiceQ_eval_one_pos ch i₀)⟩

private noncomputable def zeroPt {n : ℕ} (ch : ZeroChoice n) : Coord (JIdx n) (mBlock n) → ℝ
  | ⟨some i, a⟩ => (choiceP ch i).coeff a.val / (choiceP ch i).eval 1
  | ⟨none, r⟩ =>
    let p := (eZ n).symm r
    ((choiceP ch p.1).eval 1 * (choiceQ ch p.1).coeff p.2.val) / choiceScale ch

private lemma zeroPt_pos (hn : 2 ≤ n) (ch : ZeroChoice n) (c : Coord (JIdx n) (mBlock n)) :
    0 < zeroPt ch c := by
  rcases c with ⟨a, r⟩
  cases a with
  | some i =>
    simp only [zeroPt]
    have hlt : r.val < dPow i := r.isLt
    have hc : r.val ≤ (ch i).val.card := by rw [zeroChoice_card]; omega
    exact div_pos ((coeff_prod_X_add_pos (ch i).val).1 r.val hc) (choiceP_eval_one_pos ch i)
  | none =>
    simp only [zeroPt]
    set p := (eZ n).symm r
    have hcard : (Finset.range (2 * dPow p.1 - 1) \ (ch p.1).val).card = dPow p.1 := by
      have h1 := Finset.card_sdiff_add_card_eq_card (zeroChoice_sub ch p.1)
      rw [Finset.card_range, zeroChoice_card] at h1
      have : 1 ≤ dPow p.1 := Nat.one_le_two_pow
      omega
    have hc : p.2.val ≤ (Finset.range (2 * dPow p.1 - 1) \ (ch p.1).val).card := by
      rw [hcard]; have := p.2.isLt; omega
    exact div_pos (mul_pos (choiceP_eval_one_pos ch p.1)
      ((coeff_prod_X_add_pos _).1 p.2.val hc)) (choiceScale_pos hn ch)

private lemma polyU_zeroPt {n : ℕ} (ch : ZeroChoice n) (i : BitIdx n) :
    polyU (zeroPt ch) i = Polynomial.C ((choiceP ch i).eval 1)⁻¹ * choiceP ch i := by
  ext k
  rw [polyU_coeff, Polynomial.coeff_C_mul]
  by_cases hk : k < dPow i
  · simp only [hk, ↓reduceDIte, zeroPt, div_eq_inv_mul]
  · simp only [hk, ↓reduceDIte]
    have hdi1 : 1 ≤ dPow i := Nat.one_le_two_pow
    have hgt : k > (ch i).val.card := by rw [zeroChoice_card]; omega
    change 0 = ((choiceP ch i).eval 1)⁻¹ * (∏ r ∈ (ch i).val, (Polynomial.X + Polynomial.C ((r + 1 : ℕ) : ℝ))).coeff k
    rw [(coeff_prod_X_add_pos (ch i).val).2 k hgt, mul_zero]

private lemma polyZ_zeroPt {n : ℕ} (ch : ZeroChoice n) (i : BitIdx n) :
    polyZ (zeroPt ch) i = Polynomial.C ((choiceP ch i).eval 1 / choiceScale ch) * choiceQ ch i := by
  ext k
  rw [polyZ_coeff, Polynomial.coeff_C_mul]
  by_cases hk : k < dPow i + 1
  · simp only [hk, ↓reduceDIte, zeroPt]
    rw [Equiv.symm_apply_apply]
    ring
  · simp only [hk, ↓reduceDIte]
    have hcard : (Finset.range (2 * dPow i - 1) \ (ch i).val).card = dPow i := by
      have h1 := Finset.card_sdiff_add_card_eq_card (zeroChoice_sub ch i)
      rw [Finset.card_range, zeroChoice_card] at h1
      have : 1 ≤ dPow i := Nat.one_le_two_pow
      omega
    have hgt : k > (Finset.range (2 * dPow i - 1) \ (ch i).val).card := by rw [hcard]; omega
    change 0 = ((choiceP ch i).eval 1 / choiceScale ch) *
      (∏ r ∈ (Finset.range (2 * dPow i - 1) \ (ch i).val), (Polynomial.X + Polynomial.C ((r + 1 : ℕ) : ℝ))).coeff k
    rw [(coeff_prod_X_add_pos _).2 k hgt, mul_zero]

private lemma zeroPt_sum_one (hn : 2 ≤ n) (ch : ZeroChoice n) (a : JIdx n) :
    ∑ r : Fin (mBlock n a), zeroPt ch ⟨a, r⟩ = 1 := by
  cases a with
  | some i =>
    have h1 := polyU_eval_one (zeroPt ch) i
    rw [polyU_zeroPt, Polynomial.eval_mul, Polynomial.eval_C,
      inv_mul_cancel₀ (choiceP_eval_one_pos ch i).ne'] at h1
    exact h1.symm
  | none =>
    rw [← Equiv.sum_comp (eZ n)]
    change ∑ p : ZIdx n, zeroPt ch ⟨none, eZ n p⟩ = 1
    rw [Fintype.sum_sigma]
    have hinner : ∀ i : BitIdx n, ∑ b : Fin (dPow i + 1), zeroPt ch ⟨none, eZ n ⟨i, b⟩⟩ =
        (choiceP ch i).eval 1 * (choiceQ ch i).eval 1 / choiceScale ch := by
      intro i
      have h1 := polyZ_eval_one (zeroPt ch) i
      rw [polyZ_zeroPt, Polynomial.eval_mul, Polynomial.eval_C] at h1
      rw [← h1]; ring
    simp only [hinner, ← Finset.sum_div]
    exact div_self (choiceScale_pos hn ch).ne'

private lemma zeroPt_injective : Function.Injective (zeroPt (n := n)) := by
  intro ch₁ ch₂ h
  funext i
  apply Subtype.ext
  ext r
  have hU : polyU (zeroPt ch₁) i = polyU (zeroPt ch₂) i := by rw [h]
  rw [polyU_zeroPt, polyU_zeroPt] at hU
  have hr_iff : ∀ ch : ZeroChoice n, r ∈ (ch i).val ↔
      r ∈ Finset.range (2 * dPow i - 1) ∧ (choiceP ch i).IsRoot (-((r + 1 : ℕ) : ℝ)) := by
    intro ch
    constructor
    · intro hr
      refine ⟨zeroChoice_sub ch i hr, ?_⟩
      simp only [Polynomial.IsRoot, choiceP, Polynomial.eval_prod]
      exact Finset.prod_eq_zero hr (by simp)
    · rintro ⟨_, hroot⟩
      simp only [Polynomial.IsRoot, choiceP, Polynomial.eval_prod] at hroot
      obtain ⟨a, ha, ha0⟩ := Finset.prod_eq_zero_iff.mp hroot
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at ha0
      have har : a = r := by
        have h1 : ((a + 1 : ℕ) : ℝ) = ((r + 1 : ℕ) : ℝ) := by linarith
        exact Nat.succ.inj (Nat.cast_injective h1)
      rwa [← har]
  have hroot_iff : (choiceP ch₁ i).IsRoot (-((r + 1 : ℕ) : ℝ)) ↔
      (choiceP ch₂ i).IsRoot (-((r + 1 : ℕ) : ℝ)) := by
    have hev := congrArg (fun p : Polynomial ℝ => p.eval (-((r + 1 : ℕ) : ℝ))) hU
    simp only [Polynomial.IsRoot, Polynomial.eval_mul, Polynomial.eval_C] at hev ⊢
    have h1 : ((choiceP ch₁ i).eval 1)⁻¹ ≠ 0 := inv_ne_zero (choiceP_eval_one_pos ch₁ i).ne'
    have h2 : ((choiceP ch₂ i).eval 1)⁻¹ ≠ 0 := inv_ne_zero (choiceP_eval_one_pos ch₂ i).ne'
    constructor <;> intro hz
    · rw [hz, mul_zero] at hev
      exact (mul_eq_zero.mp hev.symm).resolve_left h2
    · rw [hz, mul_zero] at hev
      exact (mul_eq_zero.mp hev).resolve_left h1
  rw [hr_iff ch₁, hr_iff ch₂, hroot_iff]

private lemma targetPoly_lead (i : BitIdx n) :
    (targetPoly i).coeff (2 * dPow i - 1) = 1 := by
  have hmon := prod_X_add_monic (Finset.range (2 * dPow i - 1))
  have hdeg := prod_X_add_natDegree (Finset.range (2 * dPow i - 1))
  rw [Finset.card_range] at hdeg
  have h1 := hmon.coeff_natDegree
  rw [hdeg] at h1
  exact h1

private lemma polyU_mul_polyZ_zeroPt {n : ℕ} (ch : ZeroChoice n) (i : BitIdx n) :
    polyU (zeroPt ch) i * polyZ (zeroPt ch) i =
    Polynomial.C (choiceScale ch)⁻¹ * targetPoly i := by
  rw [polyU_zeroPt, polyZ_zeroPt]
  have hne := (choiceP_eval_one_pos ch i).ne'
  calc (Polynomial.C ((choiceP ch i).eval 1)⁻¹ * choiceP ch i) *
        (Polynomial.C ((choiceP ch i).eval 1 / choiceScale ch) * choiceQ ch i)
      = Polynomial.C (((choiceP ch i).eval 1)⁻¹ * ((choiceP ch i).eval 1 / choiceScale ch)) *
        (choiceP ch i * choiceQ ch i) := by rw [Polynomial.C_mul]; ring
    _ = Polynomial.C (choiceScale ch)⁻¹ * targetPoly i := by
        rw [choiceP_mul_choiceQ]; congr 2; field_simp [hne]

private lemma zeros_complete_of_poly_eq (_hn : 2 ≤ n)
    {x : HatY (JIdx n) (mBlock n)} {lam : ℝ}
    (hpoly : ∀ i : BitIdx n, polyU x.val i * polyZ x.val i = Polynomial.C lam * targetPoly i) :
    ∃ (g : SignGroup (BitIdx n)) (ch : ZeroChoice n),
      (fun c => signVal (maskG n g c) * x.val c) = zeroPt ch := by
  have hlam_ne : lam ≠ 0 := by
    intro h0
    have hall0 : ∀ i : BitIdx n, polyU x.val i * polyZ x.val i = 0 := by
      intro i; rw [hpoly i, h0, map_zero, zero_mul]
    have hU_ne : ∀ i : BitIdx n, polyU x.val i ≠ 0 := by
      intro i hU0
      have hsum1 := x.property (some i)
      have hzero : ∑ r : Fin (dPow i), |x.val ⟨some i, r⟩| = 0 := by
        refine Finset.sum_eq_zero fun r _ => ?_
        have hc := congrArg (fun p : Polynomial ℝ => p.coeff r.val) hU0
        rw [polyU_coeff, dif_pos r.isLt, Polynomial.coeff_zero] at hc
        simp [hc]
      linarith
    have hZ0 : ∀ i : BitIdx n, polyZ x.val i = 0 := fun i =>
      (mul_eq_zero.mp (hall0 i)).resolve_left (hU_ne i)
    have hsum1 := x.property none
    have hzero : ∑ r : Fin (mBlock n none), |x.val ⟨none, r⟩| = 0 := by
      refine Finset.sum_eq_zero fun r _ => ?_
      set p := (eZ n).symm r
      have hr_eq : r = eZ n p := (Equiv.apply_symm_apply (eZ n) r).symm
      have hc := congrArg (fun q : Polynomial ℝ => q.coeff p.2.val) (hZ0 p.1)
      rw [polyZ_coeff, dif_pos p.2.isLt, ← hr_eq, Polynomial.coeff_zero] at hc
      simp [hc]
    linarith
  have hfac : ∀ i : BitIdx n,
      ∃ (t : Finset ℕ) (α β : ℝ),
        t ⊆ Finset.range (2 * dPow i - 1) ∧ t.card = dPow i - 1 ∧
        α ≠ 0 ∧ β ≠ 0 ∧ α * β = lam ∧
        polyU x.val i = Polynomial.C α * ∏ r ∈ t, (Polynomial.X + Polynomial.C ((r + 1 : ℕ) : ℝ)) ∧
        polyZ x.val i = Polynomial.C β * ∏ r ∈ (Finset.range (2 * dPow i - 1) \ t),
          (Polynomial.X + Polynomial.C ((r + 1 : ℕ) : ℝ)) := by
    intro i
    refine factor_prod_X_add (d := dPow i) Nat.one_le_two_pow hlam_ne ?_ ?_ (hpoly i)
    · intro k hk; rw [polyU_coeff, dif_neg (by omega)]
    · intro k hk; rw [polyZ_coeff, dif_neg (by omega)]
  choose t α β htS htcard hα hβ hαβ hPU hQZ using hfac
  let ch : ZeroChoice n := fun i => ⟨t i, Finset.mem_powersetCard.mpr ⟨htS i, htcard i⟩⟩
  let g : SignGroup (BitIdx n) := ⟨fun i => decide (α i < 0), decide (lam < 0)⟩
  have hα_pos : ∀ i : BitIdx n, signVal (g.eps i) * α i = |α i| := by
    intro i; simp only [g, signVal]
    by_cases h : α i < 0
    · simp [h, abs_of_neg h]
    · simp [h, abs_of_nonneg (not_lt.mp h)]
  have hlam_pos : signVal g.eta * lam = |lam| := by
    simp only [g, signVal]
    by_cases h : lam < 0
    · simp [h, abs_of_neg h]
    · simp [h, abs_of_nonneg (not_lt.mp h)]
  have hβ_pos : ∀ i : BitIdx n, signVal (xor g.eta (g.eps i)) * β i = |β i| := by
    intro i
    have h1 : (signVal (g.eps i) * α i) * (signVal (xor g.eta (g.eps i)) * β i) =
        signVal g.eta * lam := by
      rw [signVal_xor, ← hαβ i]
      have hsq : signVal (g.eps i) * signVal (g.eps i) = 1 := by cases g.eps i <;> simp [signVal]
      calc _ = (signVal (g.eps i) * signVal (g.eps i)) * (signVal g.eta * (α i * β i)) := by ring
        _ = signVal g.eta * (α i * β i) := by rw [hsq, one_mul]
    rw [hα_pos i, hlam_pos, ← hαβ i, abs_mul] at h1
    exact mul_left_cancel₀ (abs_pos.mpr (hα i)).ne' h1
  have hα_abs : ∀ i : BitIdx n, |α i| = ((choiceP ch i).eval 1)⁻¹ := by
    intro i
    have hsum1 := x.property (some i)
    have hcoeff_abs : ∀ a : Fin (dPow i), |x.val ⟨some i, a⟩| = |α i| * (choiceP ch i).coeff a.val := by
      intro a
      have hc := congrArg (fun p : Polynomial ℝ => p.coeff a.val) (hPU i)
      rw [polyU_coeff, dif_pos a.isLt, Polynomial.coeff_C_mul] at hc
      rw [hc, abs_mul]
      congr 1
      have hle : a.val ≤ (ch i).val.card := by rw [zeroChoice_card]; have := a.isLt; omega
      exact abs_of_pos ((coeff_prod_X_add_pos (ch i).val).1 a.val hle)
    have hsum_coeff : ∑ a : Fin (dPow i), (choiceP ch i).coeff a.val = (choiceP ch i).eval 1 := by
      have h1 : choiceP ch i = ∑ a : Fin (dPow i), Polynomial.C ((choiceP ch i).coeff a.val) * Polynomial.X ^ a.val := by
        ext k
        rw [Polynomial.finsetSum_coeff]
        have hterm : ∀ a : Fin (dPow i),
            (Polynomial.C ((choiceP ch i).coeff a.val) * Polynomial.X ^ a.val).coeff k =
            if a.val = k then (choiceP ch i).coeff a.val else 0 := by
          intro a; rw [Polynomial.coeff_C_mul_X_pow]
          by_cases h : k = a.val
          · subst h; simp
          · simp [h, Ne.symm h]
        rw [Finset.sum_congr rfl fun a _ => hterm a]
        by_cases hk : k < dPow i
        · have hiff : ∀ a : Fin (dPow i), a.val = k ↔ a = ⟨k, hk⟩ := fun a =>
            ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
          simp [hiff]
        · have hdi1 : 1 ≤ dPow i := Nat.one_le_two_pow
          have hgt : k > (ch i).val.card := by rw [zeroChoice_card]; omega
          change (∏ r ∈ (ch i).val, (Polynomial.X + Polynomial.C ((r + 1 : ℕ) : ℝ))).coeff k = _
          rw [(coeff_prod_X_add_pos (ch i).val).2 k hgt]
          symm
          refine Finset.sum_eq_zero fun a _ => ?_
          have : a.val ≠ k := fun h => hk (h ▸ a.isLt)
          simp [this]
      conv_rhs => rw [h1]
      simp [Polynomial.eval_finsetSum]
    simp only [mBlock, hcoeff_abs, ← Finset.mul_sum, hsum_coeff] at hsum1
    exact eq_inv_of_mul_eq_one_left hsum1
  have hlam_abs : |lam| = (choiceScale ch)⁻¹ := by
    have hsum1 := x.property none
    rw [← Equiv.sum_comp (eZ n)] at hsum1
    change ∑ p : ZIdx n, |x.val ⟨none, eZ n p⟩| = 1 at hsum1
    rw [Fintype.sum_sigma] at hsum1
    have hinner : ∀ i : BitIdx n, ∑ b : Fin (dPow i + 1), |x.val ⟨none, eZ n ⟨i, b⟩⟩| =
        |β i| * (choiceQ ch i).eval 1 := by
      intro i
      have hcard : (Finset.range (2 * dPow i - 1) \ (ch i).val).card = dPow i := by
        have h1 := Finset.card_sdiff_add_card_eq_card (zeroChoice_sub ch i)
        rw [Finset.card_range, zeroChoice_card] at h1
        have : 1 ≤ dPow i := Nat.one_le_two_pow; omega
      have hcoeff_abs : ∀ b : Fin (dPow i + 1),
          |x.val ⟨none, eZ n ⟨i, b⟩⟩| = |β i| * (choiceQ ch i).coeff b.val := by
        intro b
        have hc := congrArg (fun p : Polynomial ℝ => p.coeff b.val) (hQZ i)
        rw [polyZ_coeff, dif_pos b.isLt, Polynomial.coeff_C_mul] at hc
        rw [hc, abs_mul]
        congr 1
        have hle : b.val ≤ (Finset.range (2 * dPow i - 1) \ (ch i).val).card := by
          rw [hcard]; have := b.isLt; omega
        exact abs_of_pos ((coeff_prod_X_add_pos _).1 b.val hle)
      have hsum_coeff : ∑ b : Fin (dPow i + 1), (choiceQ ch i).coeff b.val = (choiceQ ch i).eval 1 := by
        have h1 : choiceQ ch i =
            ∑ b : Fin (dPow i + 1), Polynomial.C ((choiceQ ch i).coeff b.val) * Polynomial.X ^ b.val := by
          ext k
          rw [Polynomial.finsetSum_coeff]
          have hterm : ∀ b : Fin (dPow i + 1),
              (Polynomial.C ((choiceQ ch i).coeff b.val) * Polynomial.X ^ b.val).coeff k =
              if b.val = k then (choiceQ ch i).coeff b.val else 0 := by
            intro b; rw [Polynomial.coeff_C_mul_X_pow]
            by_cases h : k = b.val
            · subst h; simp
            · simp [h, Ne.symm h]
          rw [Finset.sum_congr rfl fun b _ => hterm b]
          by_cases hk : k < dPow i + 1
          · have hiff : ∀ b : Fin (dPow i + 1), b.val = k ↔ b = ⟨k, hk⟩ := fun b =>
              ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
            simp [hiff]
          · have hgt : k > (Finset.range (2 * dPow i - 1) \ (ch i).val).card := by rw [hcard]; omega
            change (∏ r ∈ (Finset.range (2 * dPow i - 1) \ (ch i).val),
              (Polynomial.X + Polynomial.C ((r + 1 : ℕ) : ℝ))).coeff k = _
            rw [(coeff_prod_X_add_pos _).2 k hgt]
            symm
            refine Finset.sum_eq_zero fun b _ => ?_
            have : b.val ≠ k := fun h => hk (h ▸ b.isLt)
            simp [this]
        conv_rhs => rw [h1]
        simp [Polynomial.eval_finsetSum]
      simp only [hcoeff_abs, ← Finset.mul_sum, hsum_coeff]
    have hβ_abs : ∀ i : BitIdx n, |β i| = |lam| * (choiceP ch i).eval 1 := by
      intro i
      have h1 : |α i| * |β i| = |lam| := by rw [← abs_mul, hαβ i]
      rw [hα_abs i] at h1
      have hne := (choiceP_eval_one_pos ch i).ne'
      calc |β i| = (choiceP ch i).eval 1 * (((choiceP ch i).eval 1)⁻¹ * |β i|) := by
            rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
        _ = (choiceP ch i).eval 1 * |lam| := by rw [h1]
        _ = |lam| * (choiceP ch i).eval 1 := mul_comm _ _
    have hsum2 : ∑ i : BitIdx n, |β i| * (choiceQ ch i).eval 1 = |lam| * choiceScale ch := by
      simp only [hβ_abs, choiceScale, Finset.mul_sum, mul_assoc]
    simp only [hinner] at hsum1
    rw [hsum2] at hsum1
    exact eq_inv_of_mul_eq_one_left hsum1
  refine ⟨g, ch, ?_⟩
  funext c
  rcases c with ⟨a, r⟩
  cases a with
  | some i =>
    have hc := congrArg (fun p : Polynomial ℝ => p.coeff r.val) (hPU i)
    rw [polyU_coeff, dif_pos r.isLt, Polynomial.coeff_C_mul] at hc
    simp only [maskG, hc, ← mul_assoc, hα_pos i, hα_abs i, zeroPt, div_eq_inv_mul]
    rfl
  | none =>
    set p := (eZ n).symm r
    have hr_eq : r = eZ n p := (Equiv.apply_symm_apply (eZ n) r).symm
    have hc := congrArg (fun q : Polynomial ℝ => q.coeff p.2.val) (hQZ p.1)
    rw [polyZ_coeff, dif_pos p.2.isLt, Polynomial.coeff_C_mul, ← hr_eq] at hc
    have hβ_val : |β p.1| = (choiceP ch p.1).eval 1 / choiceScale ch := by
      have h1 : |α p.1| * |β p.1| = |lam| := by rw [← abs_mul, hαβ p.1]
      rw [hα_abs p.1, hlam_abs] at h1
      have hne := (choiceP_eval_one_pos ch p.1).ne'
      calc |β p.1| = (choiceP ch p.1).eval 1 * (((choiceP ch p.1).eval 1)⁻¹ * |β p.1|) := by
            rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
        _ = (choiceP ch p.1).eval 1 * (choiceScale ch)⁻¹ := by rw [h1]
        _ = (choiceP ch p.1).eval 1 / choiceScale ch := by rw [div_eq_mul_inv]
    simp only [maskG, hc, ← mul_assoc, hβ_pos p.1, hβ_val, zeroPt, p]
    change (choiceP ch p.1).eval 1 / choiceScale ch * (choiceQ ch p.1).coeff p.2.val =
      (choiceP ch p.1).eval 1 * (choiceQ ch p.1).coeff p.2.val / choiceScale ch
    ring

private lemma deriv_inj_at_zeroPt (hn : 2 ≤ n) (ch : ZeroChoice n)
    {h : SCoord (JIdx n) (mBlock n) → ℝ} {mu : ℝ}
    (hpoly_eq : ∀ i : BitIdx n,
      polyU (zeroPt ch) i * polyZ (yLin h) i + polyU (yLin h) i * polyZ (zeroPt ch) i =
      Polynomial.C mu * targetPoly i) :
    h = 0 := by
  set dx := yLin h
  have hU_dx_zero : ∀ i : BitIdx n, polyU dx i = 0 := by
    intro i
    have heq := hpoly_eq i
    rw [polyU_zeroPt, polyZ_zeroPt, ← choiceP_mul_choiceQ ch i] at heq
    have hdvd_mul : choiceP ch i ∣ polyU dx i * choiceQ ch i := by
      let K := Polynomial.C mu * choiceQ ch i -
        Polynomial.C ((choiceP ch i).eval 1)⁻¹ * polyZ dx i
      have hscale_ne : (choiceP ch i).eval 1 / choiceScale ch ≠ 0 :=
        div_ne_zero (choiceP_eval_one_pos ch i).ne' (choiceScale_pos hn ch).ne'
      refine ⟨Polynomial.C ((choiceP ch i).eval 1 / choiceScale ch)⁻¹ * K, ?_⟩
      have h1 : Polynomial.C ((choiceP ch i).eval 1 / choiceScale ch) * (polyU dx i * choiceQ ch i) =
          choiceP ch i * K := by
        have hmul := eq_sub_of_add_eq' heq
        calc Polynomial.C ((choiceP ch i).eval 1 / choiceScale ch) * (polyU dx i * choiceQ ch i)
            = polyU dx i * (Polynomial.C ((choiceP ch i).eval 1 / choiceScale ch) * choiceQ ch i) := by ring
          _ = Polynomial.C mu * (choiceP ch i * choiceQ ch i) -
              Polynomial.C ((choiceP ch i).eval 1)⁻¹ * choiceP ch i * polyZ dx i := hmul
          _ = choiceP ch i * K := by simp only [K]; ring
      calc polyU dx i * choiceQ ch i
          = Polynomial.C ((choiceP ch i).eval 1 / choiceScale ch)⁻¹ *
            (Polynomial.C ((choiceP ch i).eval 1 / choiceScale ch) * (polyU dx i * choiceQ ch i)) := by
              rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hscale_ne, map_one, one_mul]
        _ = Polynomial.C ((choiceP ch i).eval 1 / choiceScale ch)⁻¹ * (choiceP ch i * K) := by rw [h1]
        _ = choiceP ch i * (Polynomial.C ((choiceP ch i).eval 1 / choiceScale ch)⁻¹ * K) := by ring
    have hcop : IsCoprime (choiceP ch i) (choiceQ ch i) :=
      prod_X_add_isCoprime Finset.disjoint_sdiff
    obtain ⟨A, hA⟩ := hcop.dvd_of_dvd_mul_right hdvd_mul
    by_cases hA0 : A = 0
    · rw [hA, hA0, mul_zero]
    · have hdegP : (choiceP ch i).natDegree = dPow i - 1 := by
        rw [choiceP, prod_X_add_natDegree, zeroChoice_card]
      have hPne : choiceP ch i ≠ 0 := (prod_X_add_monic (ch i).val).ne_zero
      have hU_ne : polyU dx i ≠ 0 := by rw [hA]; exact mul_ne_zero hPne hA0
      have hdeg_le : (polyU dx i).natDegree ≤ dPow i - 1 := by
        by_contra hgt
        have hge : (polyU dx i).natDegree ≥ dPow i := by omega
        have h0 : (polyU dx i).coeff (polyU dx i).natDegree = 0 := by
          rw [polyU_coeff, dif_neg (by omega)]
        exact Polynomial.leadingCoeff_ne_zero.mpr hU_ne h0
      have hdeg_sum : (choiceP ch i).natDegree + A.natDegree = (polyU dx i).natDegree := by
        rw [hA, Polynomial.natDegree_mul hPne hA0]
      have hA_deg0 : A.natDegree = 0 := by omega
      have hA_C : A = Polynomial.C (A.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hA_deg0
      have hev1 : (polyU dx i).eval 1 = 0 := by
        rw [polyU_eval_one]; exact yLin_sum_zero (mBlock_pos hn) h (some i)
      rw [hA, hA_C, Polynomial.eval_mul, Polynomial.eval_C] at hev1
      have hA0' : A.coeff 0 = 0 :=
        (mul_eq_zero.mp hev1).resolve_left (choiceP_eval_one_pos ch i).ne'
      rw [hA, hA_C, hA0', map_zero, mul_zero]
  have hZ_dx_eq : ∀ i : BitIdx n,
      polyZ dx i = Polynomial.C (mu * (choiceP ch i).eval 1) * choiceQ ch i := by
    intro i
    have heq := hpoly_eq i
    rw [hU_dx_zero i, zero_mul, add_zero, polyU_zeroPt, ← choiceP_mul_choiceQ ch i] at heq
    have hPne : choiceP ch i ≠ 0 := (prod_X_add_monic (ch i).val).ne_zero
    have hne1 : ((choiceP ch i).eval 1)⁻¹ ≠ 0 := inv_ne_zero (choiceP_eval_one_pos ch i).ne'
    have hCne : Polynomial.C ((choiceP ch i).eval 1)⁻¹ * choiceP ch i ≠ 0 :=
      mul_ne_zero (Polynomial.C_ne_zero.mpr hne1) hPne
    apply mul_left_cancel₀ hCne
    rw [heq]
    calc Polynomial.C mu * (choiceP ch i * choiceQ ch i)
        = Polynomial.C (((choiceP ch i).eval 1)⁻¹ * (mu * (choiceP ch i).eval 1)) *
          (choiceP ch i * choiceQ ch i) := by
            congr 2; field_simp [(choiceP_eval_one_pos ch i).ne']
      _ = Polynomial.C ((choiceP ch i).eval 1)⁻¹ * choiceP ch i *
          (Polynomial.C (mu * (choiceP ch i).eval 1) * choiceQ ch i) := by
            rw [Polynomial.C_mul]; ring
  have hmu0 : mu = 0 := by
    have hsum0 : ∑ r : Fin (mBlock n none), dx ⟨none, r⟩ = 0 := yLin_sum_zero (mBlock_pos hn) h none
    rw [← Equiv.sum_comp (eZ n)] at hsum0
    change ∑ p : ZIdx n, dx ⟨none, eZ n p⟩ = 0 at hsum0
    rw [Fintype.sum_sigma] at hsum0
    have hinner : ∀ i : BitIdx n, ∑ b : Fin (dPow i + 1), dx ⟨none, eZ n ⟨i, b⟩⟩ =
        mu * ((choiceP ch i).eval 1 * (choiceQ ch i).eval 1) := by
      intro i
      rw [← polyZ_eval_one, hZ_dx_eq i, Polynomial.eval_mul, Polynomial.eval_C]
      ring
    simp only [hinner, ← Finset.mul_sum] at hsum0
    exact (mul_eq_zero.mp hsum0).resolve_right (choiceScale_pos hn ch).ne'
  have hdx0 : dx = 0 := by
    funext ⟨a, r⟩
    cases a with
    | some i =>
      have hc := congrArg (fun p : Polynomial ℝ => p.coeff r.val) (hU_dx_zero i)
      rw [polyU_coeff, dif_pos r.isLt, Polynomial.coeff_zero] at hc
      exact hc
    | none =>
      set p := (eZ n).symm r
      have hr_eq : r = eZ n p := (Equiv.apply_symm_apply (eZ n) r).symm
      have hZ0 : polyZ dx p.1 = 0 := by rw [hZ_dx_eq p.1, hmu0, zero_mul, map_zero, zero_mul]
      have hc := congrArg (fun q : Polynomial ℝ => q.coeff p.2.val) hZ0
      rw [polyZ_coeff, dif_pos p.2.isLt, ← hr_eq, Polynomial.coeff_zero] at hc
      exact hc
  exact yLin_injective (by simpa [dx] using hdx0)

/-- Package of the polynomial map `G₀`, its zeros, invertible derivatives, and quadratic bound. -/
private theorem polyMap_package (hn : 2 ≤ n) :
    ∃ (G0 : (Coord (JIdx n) (mBlock n) → ℝ) → (Fin (2 * n - 1) → ℝ))
      (CQ : ℝ),
      0 ≤ CQ ∧
      Continuous G0 ∧
      (∀ (g : SignGroup (BitIdx n)) (x : Coord (JIdx n) (mBlock n) → ℝ),
        G0 (fun c => signVal (maskG n g c) * x c) = signVal g.eta • G0 x) ∧
      (∀ ch : ZeroChoice n, G0 (zeroPt ch) = 0) ∧
      (∀ x : HatY (JIdx n) (mBlock n), G0 x.val = 0 →
        ∃ (g : SignGroup (BitIdx n)) (ch : ZeroChoice n),
          (fun c => signVal (maskG n g c) * x.val c) = zeroPt ch) ∧
      (∀ ch : ZeroChoice n,
        ∃ (s0 : SCoord (JIdx n) (mBlock n) → ℝ)
          (L : (SCoord (JIdx n) (mBlock n) → ℝ) ≃ₗ[ℝ] (Fin (2 * n - 1) → ℝ)),
          yReal s0 = zeroPt ch ∧
          (∀ a : JIdx n, ∀ r : Fin (mBlock n a), sExtReal s0 a r.val < sExtReal s0 a (r.val + 1)) ∧
          (∀ h : SCoord (JIdx n) (mBlock n) → ℝ, G0 (yReal (s0 + h)) = L h + G0 (yLin h)) ∧
          (∀ h : SCoord (JIdx n) (mBlock n) → ℝ, ‖G0 (yLin h)‖ ≤ CQ * ‖h‖ ^ 2)) := by
  have hsum := (bitIdx_card_and_sum n).2
  obtain ⟨i₀⟩ := nonempty_bitIdx hn
  let c₀ : BIdx n := ⟨i₀, ⟨2 * dPow i₀ - 1, by have : 1 ≤ dPow i₀ := Nat.one_le_two_pow; omega⟩⟩
  have hcard_compl : Fintype.card {c : BIdx n // c ≠ c₀} = 2 * n - 1 := by
    have h1 : Fintype.card {c : BIdx n // c ≠ c₀} = (Finset.univ.erase c₀).card := by
      rw [Fintype.card_subtype]
      congr 1; ext c; simp
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ c₀), Finset.card_univ, card_BIdx]
  let eB : Fin (2 * n - 1) ≃ {c : BIdx n // c ≠ c₀} :=
    (Fintype.equivFinOfCardEq hcard_compl).symm
  let G0 : (Coord (JIdx n) (mBlock n) → ℝ) → (Fin (2 * n - 1) → ℝ) := fun x t =>
    let c := (eB t).val
    bilB x x c - (targetPoly c.1).coeff c.2.val * bilB x x c₀
  have hG0_zero_iff : ∀ x : Coord (JIdx n) (mBlock n) → ℝ,
      G0 x = 0 ↔ ∀ i : BitIdx n, polyU x i * polyZ x i = Polynomial.C (bilB x x c₀) * targetPoly i := by
    intro x
    constructor
    · intro h0 i
      ext k
      rw [Polynomial.coeff_C_mul]
      by_cases hk : k < 2 * dPow i
      · let c : BIdx n := ⟨i, ⟨k, hk⟩⟩
        by_cases hcc : c = c₀
        · have hi : i = i₀ := congrArg Sigma.fst hcc
          subst hi
          have hk' : (⟨k, hk⟩ : Fin (2 * dPow i)) = ⟨2 * dPow i - 1, _⟩ := eq_of_heq (Sigma.mk.inj hcc).2
          have hkval : k = 2 * dPow i - 1 := congrArg Fin.val hk'
          subst hkval
          rw [targetPoly_lead, mul_one]; rfl
        · have ht := congrFun h0 (eB.symm ⟨c, hcc⟩)
          have heB_eq : eB (eB.symm ⟨c, hcc⟩) = ⟨c, hcc⟩ := eB.apply_symm_apply ⟨c, hcc⟩
          dsimp only [G0] at ht
          rw [heB_eq] at ht
          change bilB x x c = bilB x x c₀ * (targetPoly i).coeff k
          change bilB x x c - (targetPoly i).coeff k * bilB x x c₀ = 0 at ht
          linarith
      · have hlhs : (polyU x i * polyZ x i).coeff k = 0 := by
          rw [Polynomial.coeff_mul]
          refine Finset.sum_eq_zero fun p hp => ?_
          have hsum_p := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
          rw [polyU_coeff, polyZ_coeff]
          by_cases h1 : p.1 < dPow i
          · have h2 : ¬ (p.2 < dPow i + 1) := by omega
            simp [h1, h2]
          · simp [h1]
        have hrhs : (targetPoly i).coeff k = 0 := by
          apply (coeff_prod_X_add_pos (Finset.range (2 * dPow i - 1))).2
          rw [Finset.card_range]; have : 1 ≤ dPow i := Nat.one_le_two_pow; omega
        rw [hlhs, hrhs, mul_zero]
    · intro hpoly
      funext t
      let c := (eB t).val
      change bilB x x c - (targetPoly c.1).coeff c.2.val * bilB x x c₀ = 0
      have hc := congrArg (fun p : Polynomial ℝ => p.coeff c.2.val) (hpoly c.1)
      rw [Polynomial.coeff_C_mul] at hc
      change (polyU x c.1 * polyZ x c.1).coeff c.2.val - _ = 0
      rw [hc]; ring
  let maxTarget : ℝ := 1 + ∑ c : BIdx n, |(targetPoly c.1).coeff c.2.val|
  let CQ : ℝ := (2 * maxTarget) * (4 * (2 * n : ℝ))
  have hCQ_nonneg : 0 ≤ CQ := by
    have hmt : 0 ≤ maxTarget := add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    positivity
  have hbilB_bound : ∀ (x y : Coord (JIdx n) (mBlock n) → ℝ) (M1 M2 : ℝ),
      0 ≤ M1 → 0 ≤ M2 →
      (∀ c, |x c| ≤ M1) → (∀ c, |y c| ≤ M2) →
      ∀ c : BIdx n, |bilB x y c| ≤ (2 * n : ℝ) * (M1 * M2) := by
    intro x y M1 M2 hM1 hM2 hx hy ⟨i, k⟩
    rw [bilB_coeff_formula]
    calc |∑ p ∈ Finset.HasAntidiagonal.antidiagonal k.val,
            (if h1 : p.1 < dPow i then x ⟨some i, ⟨p.1, h1⟩⟩ else 0) *
            (if h2 : p.2 < dPow i + 1 then y ⟨none, eZ n ⟨i, ⟨p.2, h2⟩⟩⟩ else 0)|
        ≤ ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k.val,
            |(if h1 : p.1 < dPow i then x ⟨some i, ⟨p.1, h1⟩⟩ else 0) *
             (if h2 : p.2 < dPow i + 1 then y ⟨none, eZ n ⟨i, ⟨p.2, h2⟩⟩⟩ else 0)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ Finset.HasAntidiagonal.antidiagonal k.val, (M1 * M2) := by
          refine Finset.sum_le_sum fun p _ => ?_
          rw [abs_mul]
          refine mul_le_mul ?_ ?_ (abs_nonneg _) hM1
          · split_ifs; exact hx _; simpa using hM1
          · split_ifs; exact hy _; simpa using hM2
      _ = ((Finset.HasAntidiagonal.antidiagonal k.val).card : ℝ) * (M1 * M2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * n : ℝ) * (M1 * M2) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hM1 hM2)
          rw [Finset.Nat.card_antidiagonal]
          have hdi : dPow i ≤ n := by
            have hle : dPow i ≤ ∑ j : BitIdx n, dPow j :=
              Finset.single_le_sum (f := fun j : BitIdx n => dPow j)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
            have hsum' : ∑ j : BitIdx n, dPow j = n := hsum
            omega
          have hkle : k.val + 1 ≤ 2 * n := by have := k.isLt; omega
          exact_mod_cast hkle
  have hG0_quad : ∀ h : SCoord (JIdx n) (mBlock n) → ℝ, ‖G0 (yLin h)‖ ≤ CQ * ‖h‖ ^ 2 := by
    intro h
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hCQ_nonneg (sq_nonneg _))]
    intro t
    rw [Real.norm_eq_abs]
    let c := (eB t).val
    have hb := hbilB_bound (yLin h) (yLin h) (2 * ‖h‖) (2 * ‖h‖)
      (by positivity) (by positivity) (norm_yLin_le h) (norm_yLin_le h)
    have hcoeff_le : |(targetPoly c.1).coeff c.2.val| ≤ maxTarget := by
      have h1 : |(targetPoly c.1).coeff c.2.val| ≤ ∑ c' : BIdx n, |(targetPoly c'.1).coeff c'.2.val| :=
        Finset.single_le_sum (f := fun c' : BIdx n => |(targetPoly c'.1).coeff c'.2.val|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ c)
      linarith
    have hmt_ge1 : 1 ≤ maxTarget := by
      have : 0 ≤ ∑ c' : BIdx n, |(targetPoly c'.1).coeff c'.2.val| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
    have hsub : |G0 (yLin h) t| ≤ |bilB (yLin h) (yLin h) c| +
        |(targetPoly c.1).coeff c.2.val| * |bilB (yLin h) (yLin h) c₀| := by
      simpa [G0, c, abs_mul] using abs_sub (bilB (yLin h) (yLin h) c)
        ((targetPoly c.1).coeff c.2.val * bilB (yLin h) (yLin h) c₀)
    have h1 := hb c
    have h2 := hb c₀
    have hprod_nn : 0 ≤ (2 * n : ℝ) * (2 * ‖h‖ * (2 * ‖h‖)) := by positivity
    calc |G0 (yLin h) t|
        ≤ (2 * n : ℝ) * (2 * ‖h‖ * (2 * ‖h‖)) + maxTarget * ((2 * n : ℝ) * (2 * ‖h‖ * (2 * ‖h‖))) := by
          have hmul : |(targetPoly c.1).coeff c.2.val| * |bilB (yLin h) (yLin h) c₀| ≤
              maxTarget * ((2 * n : ℝ) * (2 * ‖h‖ * (2 * ‖h‖))) :=
            mul_le_mul hcoeff_le h2 (abs_nonneg _) (by linarith)
          linarith
      _ ≤ (2 * maxTarget) * ((2 * n : ℝ) * (2 * ‖h‖ * (2 * ‖h‖))) := by nlinarith
      _ = CQ * ‖h‖ ^ 2 := by simp only [CQ]; ring
  have hG0_zeroPt : ∀ ch : ZeroChoice n, G0 (zeroPt ch) = 0 := by
    intro ch
    rw [hG0_zero_iff]
    have hc₀_val : bilB (zeroPt ch) (zeroPt ch) c₀ = (choiceScale ch)⁻¹ := by
      change (polyU (zeroPt ch) i₀ * polyZ (zeroPt ch) i₀).coeff (2 * dPow i₀ - 1) = _
      rw [polyU_mul_polyZ_zeroPt ch i₀, Polynomial.coeff_C_mul, targetPoly_lead, mul_one]
    rw [hc₀_val]
    exact polyU_mul_polyZ_zeroPt ch
  refine ⟨G0, CQ, hCQ_nonneg, ?_, ?_, hG0_zeroPt, ?_, ?_⟩
  · apply continuous_pi; intro t
    exact ((continuous_apply (eB t).val).comp bilB_continuous).sub
      (continuous_const.mul ((continuous_apply c₀).comp bilB_continuous))
  · intro g x; funext t; simp only [G0, bilB_actG, Pi.smul_apply, smul_eq_mul]; ring
  · intro x hx
    exact zeros_complete_of_poly_eq hn ((hG0_zero_iff x.val).mp hx)
  · intro ch
    obtain ⟨s0, hs0_y, hs0_strict⟩ :=
      yReal_of_pos_coords (mBlock_pos hn) (zeroPt ch) (zeroPt_pos hn ch) (zeroPt_sum_one hn ch)
    let x0 := zeroPt ch
    let dB : (Coord (JIdx n) (mBlock n) → ℝ) →ₗ[ℝ] (BIdx n → ℝ) :=
      { toFun := fun dx c => bilB x0 dx c + bilB dx x0 c
        map_add' := fun dx₁ dx₂ => by
          funext ⟨i, k⟩
          simp only [bilB, polyU_add, polyZ_add, mul_add, add_mul, Polynomial.coeff_add, Pi.add_apply]
          ring
        map_smul' := fun r dx => by
          funext ⟨i, k⟩
          simp only [bilB, polyU_smul, polyZ_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          rw [mul_left_comm (polyU x0 i) (Polynomial.C r), mul_assoc (Polynomial.C r),
            Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
          ring }
    let Lmap : (SCoord (JIdx n) (mBlock n) → ℝ) →ₗ[ℝ] (Fin (2 * n - 1) → ℝ) :=
      { toFun := fun h t =>
          let c := (eB t).val
          dB (yLin h) c - (targetPoly c.1).coeff c.2.val * dB (yLin h) c₀
        map_add' := fun h₁ h₂ => by
          funext t; simp only [map_add, Pi.add_apply]; ring
        map_smul' := fun r h => by
          funext t; simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
    have hLinj : Function.Injective Lmap := by
      rw [injective_iff_map_eq_zero]
      intro h hLh
      refine deriv_inj_at_zeroPt hn ch (mu := dB (yLin h) c₀) ?_
      intro i
      ext k
      rw [Polynomial.coeff_add, Polynomial.coeff_C_mul]
      by_cases hk : k < 2 * dPow i
      · let c : BIdx n := ⟨i, ⟨k, hk⟩⟩
        by_cases hcc : c = c₀
        · have hi : i = i₀ := congrArg Sigma.fst hcc
          subst hi
          have hk' : (⟨k, hk⟩ : Fin (2 * dPow i)) = ⟨2 * dPow i - 1, _⟩ :=
            eq_of_heq (Sigma.mk.inj hcc).2
          have hkval : k = 2 * dPow i - 1 := congrArg Fin.val hk'
          subst hkval
          rw [targetPoly_lead, mul_one]; rfl
        · have ht := congrFun hLh (eB.symm ⟨c, hcc⟩)
          have heB_eq : eB (eB.symm ⟨c, hcc⟩) = ⟨c, hcc⟩ := eB.apply_symm_apply ⟨c, hcc⟩
          dsimp only [Lmap, LinearMap.coe_mk, AddHom.coe_mk] at ht
          rw [heB_eq] at ht
          change dB (yLin h) c = dB (yLin h) c₀ * (targetPoly i).coeff k
          change dB (yLin h) c - (targetPoly i).coeff k * dB (yLin h) c₀ = 0 at ht
          linarith
      · have hlhs1 : (polyU x0 i * polyZ (yLin h) i).coeff k = 0 := by
          rw [Polynomial.coeff_mul]
          refine Finset.sum_eq_zero fun p hp => ?_
          have hsum_p := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
          rw [polyU_coeff, polyZ_coeff]
          by_cases h1 : p.1 < dPow i
          · have h2 : ¬ (p.2 < dPow i + 1) := by omega
            simp [h1, h2]
          · simp [h1]
        have hlhs2 : (polyU (yLin h) i * polyZ x0 i).coeff k = 0 := by
          rw [Polynomial.coeff_mul]
          refine Finset.sum_eq_zero fun p hp => ?_
          have hsum_p := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
          rw [polyU_coeff, polyZ_coeff]
          by_cases h1 : p.1 < dPow i
          · have h2 : ¬ (p.2 < dPow i + 1) := by omega
            simp [h1, h2]
          · simp [h1]
        have hrhs : (targetPoly i).coeff k = 0 := by
          apply (coeff_prod_X_add_pos (Finset.range (2 * dPow i - 1))).2
          rw [Finset.card_range]; have : 1 ≤ dPow i := Nat.one_le_two_pow; omega
        rw [hlhs1, hlhs2, hrhs, add_zero, mul_zero]
    have hLbij : Function.Bijective Lmap := by
      have hfr : Module.finrank ℝ (SCoord (JIdx n) (mBlock n) → ℝ) =
          Module.finrank ℝ (Fin (2 * n - 1) → ℝ) := by
        simp [card_SCoord_eq hn]
      exact ⟨hLinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).mp hLinj⟩
    let L : (SCoord (JIdx n) (mBlock n) → ℝ) ≃ₗ[ℝ] (Fin (2 * n - 1) → ℝ) :=
      LinearEquiv.ofBijective Lmap hLbij
    refine ⟨s0, L, hs0_y, hs0_strict, ?_, hG0_quad⟩
    intro h
    funext t
    rw [yReal_add, hs0_y]
    have hbil_add : ∀ c : BIdx n,
        bilB (x0 + yLin h) (x0 + yLin h) c =
        bilB x0 x0 c + dB (yLin h) c + bilB (yLin h) (yLin h) c := by
      intro ⟨i, k⟩
      simp only [bilB, dB, LinearMap.coe_mk, AddHom.coe_mk, polyU_add, polyZ_add,
        mul_add, add_mul, Polynomial.coeff_add]
      ring
    have hx0_zero : G0 x0 t = 0 := congrFun (hG0_zeroPt ch) t
    change G0 (x0 + yLin h) t = L h t + G0 (yLin h) t
    simp only [G0, L, LinearEquiv.ofBijective_apply, Lmap, LinearMap.coe_mk, AddHom.coe_mk] at hx0_zero ⊢
    rw [hbil_add (eB t).val, hbil_add c₀]
    linarith

end PolyMapSetup

/-! ### Section 4: Canonical G-orbit representatives, equivariant perturbation, and main theorem -/

section FinalAssembly

private noncomputable def canonEps {n : ℕ}
    (x : Coord (JIdx n) (mBlock n) → ℝ) (i : BitIdx n) : Bool :=
  let nz := Finset.univ.filter (fun a : Fin (dPow i) => x ⟨some i, a⟩ ≠ 0)
  if h : nz.Nonempty then decide (x ⟨some i, nz.min' h⟩ < 0) else false

private noncomputable def canonEta {n : ℕ}
    (x : Coord (JIdx n) (mBlock n) → ℝ) : Bool :=
  let nzZ := Finset.univ.filter (fun r : Fin (mBlock n none) => x ⟨none, r⟩ ≠ 0)
  if h : nzZ.Nonempty then
    let r := nzZ.min' h
    xor (canonEps x ((eZ n).symm r).1) (decide (x ⟨none, r⟩ < 0))
  else false

private noncomputable def canonSign {n : ℕ}
    (x : Coord (JIdx n) (mBlock n) → ℝ) : SignGroup (BitIdx n) :=
  ⟨canonEps x, canonEta x⟩

private noncomputable def canonPt {n : ℕ}
    (x : Coord (JIdx n) (mBlock n) → ℝ) : Coord (JIdx n) (mBlock n) → ℝ :=
  fun c => signVal (maskG n (canonSign x) c) * x c

private lemma decide_signVal_mul_lt_zero (b : Bool) {v : ℝ} (hv : v ≠ 0) :
    decide (signVal b * v < 0) = xor b (decide (v < 0)) := by
  cases b
  · simp [signVal]
  · simp only [signVal, Bool.true_xor]
    by_cases h : v < 0
    · simp [h, h.le]
    · have hpos : 0 < v := lt_of_le_of_ne (not_lt.mp h) hv.symm
      simp [h, hpos]

private lemma canonSign_actG {n : ℕ} (g : SignGroup (BitIdx n))
    (x : HatY (JIdx n) (mBlock n)) :
    canonSign (fun c => signVal (maskG n g c) * x.val c) = g * canonSign x.val := by
  let gx : Coord (JIdx n) (mBlock n) → ℝ := fun c => signVal (maskG n g c) * x.val c
  have hnzU : ∀ i : BitIdx n, (Finset.univ.filter (fun a : Fin (dPow i) => x.val ⟨some i, a⟩ ≠ 0)).Nonempty := by
    intro i; by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hall0 : ∀ a : Fin (dPow i), x.val ⟨some i, a⟩ = 0 := by
      intro a; by_contra hne
      have : a ∈ Finset.univ.filter (fun a : Fin (dPow i) => x.val ⟨some i, a⟩ ≠ 0) := by simp [hne]
      rw [h] at this; exact Finset.notMem_empty a this
    have hsum1 := x.property (some i)
    have hsum0 : ∑ a : Fin (dPow i), |x.val ⟨some i, a⟩| = 0 := by simp [hall0]
    linarith
  have hnzZ : (Finset.univ.filter (fun r : Fin (mBlock n none) => x.val ⟨none, r⟩ ≠ 0)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hall0 : ∀ r : Fin (mBlock n none), x.val ⟨none, r⟩ = 0 := by
      intro r; by_contra hne
      have : r ∈ Finset.univ.filter (fun r : Fin (mBlock n none) => x.val ⟨none, r⟩ ≠ 0) := by simp [hne]
      rw [h] at this; exact Finset.notMem_empty r this
    have hsum1 := x.property none
    have hsum0 : ∑ r : Fin (mBlock n none), |x.val ⟨none, r⟩| = 0 := by simp [hall0]
    linarith
  have hsign_ne : ∀ b : Bool, signVal b ≠ 0 := fun b => by cases b <;> norm_num [signVal]
  have hfiltU : ∀ i : BitIdx n,
      Finset.univ.filter (fun a : Fin (dPow i) => gx ⟨some i, a⟩ ≠ 0) =
      Finset.univ.filter (fun a : Fin (dPow i) => x.val ⟨some i, a⟩ ≠ 0) := by
    intro i; ext a; simp [gx, hsign_ne]
  have hfiltZ :
      Finset.univ.filter (fun r : Fin (mBlock n none) => gx ⟨none, r⟩ ≠ 0) =
      Finset.univ.filter (fun r : Fin (mBlock n none) => x.val ⟨none, r⟩ ≠ 0) := by
    ext r; simp [gx, hsign_ne]
  have heps_eq : ∀ i : BitIdx n, canonEps gx i = xor (g.eps i) (canonEps x.val i) := by
    intro i
    simp only [canonEps, hfiltU i, hnzU i, ↓reduceDIte]
    have hne : x.val ⟨some i, (Finset.univ.filter (fun a : Fin (dPow i) => x.val ⟨some i, a⟩ ≠ 0)).min' (hnzU i)⟩ ≠ 0 :=
      (Finset.mem_filter.mp (Finset.min'_mem _ (hnzU i))).2
    exact decide_signVal_mul_lt_zero (g.eps i) hne
  have heta_eq : canonEta gx = xor g.eta (canonEta x.val) := by
    simp only [canonEta, hfiltZ, hnzZ, ↓reduceDIte]
    set r₀ := (Finset.univ.filter (fun r : Fin (mBlock n none) => x.val ⟨none, r⟩ ≠ 0)).min' hnzZ
    have hne : x.val ⟨none, r₀⟩ ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem _ hnzZ)).2
    rw [heps_eq ((eZ n).symm r₀).1]
    change xor (xor (g.eps ((eZ n).symm r₀).1) (canonEps x.val ((eZ n).symm r₀).1))
        (decide (signVal (maskG n g ⟨none, r₀⟩) * x.val ⟨none, r₀⟩ < 0)) = _
    rw [decide_signVal_mul_lt_zero _ hne]
    simp only [maskG]
    cases g.eta <;> cases g.eps ((eZ n).symm r₀).1 <;>
      cases canonEps x.val ((eZ n).symm r₀).1 <;>
      cases decide (x.val ⟨none, r₀⟩ < 0) <;> rfl
  show SignGroup.mk (canonEps gx) (canonEta gx) = SignGroup.mk _ _
  congr 1
  funext i; exact heps_eq i

private lemma canonPt_actG {n : ℕ} (g : SignGroup (BitIdx n))
    (x : HatY (JIdx n) (mBlock n)) :
    canonPt (fun c => signVal (maskG n g c) * x.val c) = canonPt x.val := by
  funext c
  simp only [canonPt, canonSign_actG g x, maskG_mul, signVal_xor]
  have hsq : signVal (maskG n g c) * signVal (maskG n g c) = 1 := by
    cases maskG n g c <;> simp [signVal]
  calc signVal (maskG n g c) * signVal (maskG n (canonSign x.val) c) *
        (signVal (maskG n g c) * x.val c)
      = (signVal (maskG n g c) * signVal (maskG n g c)) *
        (signVal (maskG n (canonSign x.val) c) * x.val c) := by ring
    _ = signVal (maskG n (canonSign x.val) c) * x.val c := by rw [hsq, one_mul]

private lemma canonSign_nonneg {n : ℕ}
    {x : Coord (JIdx n) (mBlock n) → ℝ} (hnn : ∀ c, 0 ≤ x c) :
    canonSign x = 1 := by
  have heps : ∀ i : BitIdx n, canonEps x i = false := by
    intro i; simp only [canonEps]
    split_ifs with h
    · exact decide_eq_false (not_lt.mpr (hnn _))
    · rfl
  have heta : canonEta x = false := by
    simp only [canonEta]
    split_ifs with h
    · simp only [heps, Bool.false_xor]
      exact decide_eq_false (not_lt.mpr (hnn _))
    · rfl
  show SignGroup.mk (canonEps x) (canonEta x) = SignGroup.mk (fun _ => false) false
  congr 1
  funext i; exact heps i

private lemma abs_canonPt {n : ℕ} (x : Coord (JIdx n) (mBlock n) → ℝ)
    (c : Coord (JIdx n) (mBlock n)) :
    |canonPt x c| = |x c| := by
  simp [canonPt, abs_mul, abs_signVal]

/-- Lemma 4A: Equivariant general-position perturbation on all mesh-`1/M` grid points! -/
private lemma exists_equivariant_gp {n M : ℕ} (hn : 2 ≤ n) (hM : 0 < M)
    (base : Bool → (Coord (JIdx n) (mBlock n) → ℝ) → (Fin (2 * n - 1) → ℝ))
    (hbase_eq : ∀ t g x, base t (fun c => signVal (maskG n g c) * x c) = signVal g.eta • base t x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ f : Bool → (Coord (JIdx n) (mBlock n) → ℝ) → (Fin (2 * n - 1) → ℝ),
      (∀ t g x, f t (fun c => signVal (maskG n g c) * x c) = signVal g.eta • f t x) ∧
      (∀ t σ (s : SCoord (JIdx n) (mBlock n) → ℤ),
        (∀ (a : JIdx n) (r : Fin (mBlock n a)), sExt M s a r.val ≤ sExt M s a (r.val + 1)) →
        ‖f t (gridPtVal M σ s) - base t (gridPtVal M σ s)‖ < ε) ∧
      (∀ (σ : Coord (JIdx n) (mBlock n) → Bool)
        (q : SCoord (JIdx n) (mBlock n) → Fin M)
        (π : Fin ((2 * n - 1) + 1) ≃ Option (SCoord (JIdx n) (mBlock n))),
        ValidPrism M (fun c => (q c : ℤ)) π →
        ∀ i j : Fin ((2 * n - 1) + 2), i ≠ j →
          LinearIndependent ℝ (fun k : {k : Fin ((2 * n - 1) + 2) // k ≠ i ∧ k ≠ j} =>
            let v := prismVert (fun c => (q c : ℤ)) π k.val
            f v.1 (gridPtVal M σ v.2))) ∧
      (∀ (Spos : Finset (SCoord (JIdx n) (mBlock n) → ℤ)),
        (∀ s ∈ Spos, ∀ (a : JIdx n) (r : Fin (mBlock n a)), sExt M s a r.val ≤ sExt M s a (r.val + 1)) →
        InGeneralPosition (fun s => f false (gridPtVal M (fun _ => false) s)) Spos) := by
  -- Finite domain of all grid coordinates `Fin (M + 1)`
  let GVert := Bool × (Coord (JIdx n) (mBlock n) → Bool) × (SCoord (JIdx n) (mBlock n) → Fin (M + 1))
  let toPt : GVert → Bool × (Coord (JIdx n) (mBlock n) → ℝ) :=
    fun v => (v.1, canonPt (gridPtVal M v.2.1 (fun c => (v.2.2 c : ℤ))))
  let Reps : Finset (Bool × (Coord (JIdx n) (mBlock n) → ℝ)) := Finset.univ.image toPt
  have hgp_empty : InGeneralPosition (fun r : ↥Reps => base r.val.1 r.val.2) (∅ : Finset ↥Reps) := by
    intro s hs _
    have hs0 : s = ∅ := Finset.subset_empty.mp hs
    subst hs0; exact linearIndependent_empty_type
  obtain ⟨hpert, _, hpert_close, hpert_gp⟩ :=
    exists_general_position_extend (∅ : Finset ↥Reps) (fun r : ↥Reps => base r.val.1 r.val.2) hgp_empty hε
  let hExt : Bool × (Coord (JIdx n) (mBlock n) → ℝ) → (Fin (2 * n - 1) → ℝ) :=
    fun p => if hp : p ∈ Reps then hpert ⟨p, hp⟩ else base p.1 p.2
  let f : Bool → (Coord (JIdx n) (mBlock n) → ℝ) → (Fin (2 * n - 1) → ℝ) :=
    fun t x =>
      if hx : ∀ a : JIdx n, ∑ r : Fin (mBlock n a), |x ⟨a, r⟩| = 1 then
        signVal (canonSign x).eta • hExt (t, canonPt x)
      else
        base t x
  have hmem_Reps : ∀ (t : Bool) (σ : Coord (JIdx n) (mBlock n) → Bool)
      (s : SCoord (JIdx n) (mBlock n) → ℤ),
      (∀ (a : JIdx n) (r : Fin (mBlock n a)), sExt M s a r.val ≤ sExt M s a (r.val + 1)) →
      (t, canonPt (gridPtVal M σ s)) ∈ Reps := by
    intro t σ s hmono
    have hbnd : ∀ c : SCoord (JIdx n) (mBlock n), 0 ≤ s c ∧ s c ≤ M := by
      intro ⟨a, r⟩
      have hrlt : r.val < mBlock n a - 1 := r.isLt
      have hma : 1 ≤ mBlock n a := mBlock_pos hn a
      have h0 : ∀ j ≤ r.val + 1, 0 ≤ sExt M s a j := by
        intro j hj; induction j with
        | zero => simp [sExt]
        | succ j ih => exact (ih (by omega)).trans (hmono a ⟨j, by omega⟩)
      have h1 : ∀ j, r.val + 1 ≤ j → j ≤ mBlock n a → sExt M s a (r.val + 1) ≤ sExt M s a j := by
        intro j hge hle; induction j with
        | zero => omega
        | succ j ih =>
          by_cases heq : r.val + 1 = j + 1
          · rw [heq]
          · exact (ih (by omega) (by omega)).trans (hmono a ⟨j, by omega⟩)
      have hlo := h0 (r.val + 1) le_rfl
      have hhi := h1 (mBlock n a) (by omega) le_rfl
      rw [sExt_top M s a hma] at hhi
      have hseq : sExt M s a (r.val + 1) = s ⟨a, r⟩ := by simp [sExt, hrlt]
      omega
    let sFin : SCoord (JIdx n) (mBlock n) → Fin (M + 1) :=
      fun c => ⟨(s c).toNat, by have := hbnd c; omega⟩
    have hs_eq : (fun c => (sFin c : ℤ)) = s := by
      funext c; have := hbnd c; simp only [sFin]; omega
    exact Finset.mem_image.mpr ⟨(t, σ, sFin), Finset.mem_univ _, by simp [toPt, hs_eq]⟩
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · -- Equivariance of f
    intro t g x
    have hiff_hatY : (∀ a : JIdx n, ∑ r : Fin (mBlock n a), |signVal (maskG n g ⟨a, r⟩) * x ⟨a, r⟩| = 1) ↔
        (∀ a : JIdx n, ∑ r : Fin (mBlock n a), |x ⟨a, r⟩| = 1) := by
      simp only [abs_mul, abs_signVal, one_mul]
    by_cases hx : ∀ a : JIdx n, ∑ r : Fin (mBlock n a), |x ⟨a, r⟩| = 1
    · have hxg : ∀ a : JIdx n, ∑ r : Fin (mBlock n a), |signVal (maskG n g ⟨a, r⟩) * x ⟨a, r⟩| = 1 :=
        hiff_hatY.mpr hx
      dsimp only [f]
      rw [dif_pos hxg, dif_pos hx]
      have hcs := canonSign_actG g ⟨x, hx⟩
      have hcp := canonPt_actG g ⟨x, hx⟩
      dsimp only at hcs hcp
      rw [hcs, hcp]
      change signVal (xor g.eta (canonSign x).eta) • hExt (t, canonPt x) = _
      rw [signVal_xor, mul_smul]
    · have hxg : ¬ (∀ a : JIdx n, ∑ r : Fin (mBlock n a), |signVal (maskG n g ⟨a, r⟩) * x ⟨a, r⟩| = 1) :=
        fun h => hx (hiff_hatY.mp h)
      dsimp only [f]
      rw [dif_neg hxg, dif_neg hx]
      exact hbase_eq t g x
  · -- Closeness on all monotone grid points
    intro t σ s hmono
    have hx : ∀ a : JIdx n, ∑ r : Fin (mBlock n a), |gridPtVal M σ s ⟨a, r⟩| = 1 :=
      gridPtVal_mem_hatY hM (mBlock_pos hn) σ s hmono
    have hrep : (t, canonPt (gridPtVal M σ s)) ∈ Reps := hmem_Reps t σ s hmono
    have hf_eq : f t (gridPtVal M σ s) =
        signVal (canonSign (gridPtVal M σ s)).eta • hpert ⟨(t, canonPt (gridPtVal M σ s)), hrep⟩ := by
      simp [f, hx, hExt, hrep]
    have hbase_canon : base t (canonPt (gridPtVal M σ s)) =
        signVal (canonSign (gridPtVal M σ s)).eta • base t (gridPtVal M σ s) :=
      hbase_eq t (canonSign (gridPtVal M σ s)) (gridPtVal M σ s)
    have hbase_back : base t (gridPtVal M σ s) =
        signVal (canonSign (gridPtVal M σ s)).eta • base t (canonPt (gridPtVal M σ s)) := by
      rw [hbase_canon, smul_smul]
      have hsq : signVal (canonSign (gridPtVal M σ s)).eta *
          signVal (canonSign (gridPtVal M σ s)).eta = 1 := by
        cases (canonSign (gridPtVal M σ s)).eta <;> simp [signVal]
      rw [hsq, one_smul]
    rw [hf_eq, hbase_back, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_signVal, one_mul]
    exact hpert_close ⟨(t, canonPt (gridPtVal M σ s)), hrep⟩
  · -- General position on every valid prism simplex
    intro σ q π hv i j hij
    let T := {k : Fin ((2 * n - 1) + 2) // k ≠ i ∧ k ≠ j}
    let toRep : T → ↥Reps := fun k =>
      let v := prismVert (fun c => (q c : ℤ)) π k.val
      ⟨(v.1, canonPt (gridPtVal M σ v.2)), hmem_Reps v.1 σ v.2 (hv k.val)⟩
    have htoRep_inj : Function.Injective toRep := by
      intro k₁ k₂ heq
      have hpair : (prismVert (fun c => (q c : ℤ)) π k₁.val).1 =
          (prismVert (fun c => (q c : ℤ)) π k₂.val).1 ∧
          canonPt (gridPtVal M σ (prismVert (fun c => (q c : ℤ)) π k₁.val).2) =
          canonPt (gridPtVal M σ (prismVert (fun c => (q c : ℤ)) π k₂.val).2) := by
        have h1 := congrArg Subtype.val heq
        exact Prod.mk.inj h1
      have hy_eq : yVal M (prismVert (fun c => (q c : ℤ)) π k₁.val).2 =
          yVal M (prismVert (fun c => (q c : ℤ)) π k₂.val).2 := by
        funext c
        calc yVal M (prismVert (fun c => (q c : ℤ)) π k₁.val).2 c
            = |gridPtVal M σ (prismVert (fun c => (q c : ℤ)) π k₁.val).2 c| := (abs_gridPtVal (hv k₁.val) c).symm
          _ = |canonPt (gridPtVal M σ (prismVert (fun c => (q c : ℤ)) π k₁.val).2) c| := (abs_canonPt _ c).symm
          _ = |canonPt (gridPtVal M σ (prismVert (fun c => (q c : ℤ)) π k₂.val).2) c| := by rw [hpair.2]
          _ = |gridPtVal M σ (prismVert (fun c => (q c : ℤ)) π k₂.val).2 c| := abs_canonPt _ c
          _ = yVal M (prismVert (fun c => (q c : ℤ)) π k₂.val).2 c := abs_gridPtVal (hv k₂.val) c
      have hs_eq : (prismVert (fun c => (q c : ℤ)) π k₁.val).2 =
          (prismVert (fun c => (q c : ℤ)) π k₂.val).2 := yVal_injective M hM hy_eq
      have hne_lt : ∀ a b : Fin ((2 * n - 1) + 2), a.val < b.val →
          prismVert (fun c => (q c : ℤ)) π a = prismVert (fun c => (q c : ℤ)) π b → False := by
        intro a b hlt hveq
        let idx : Fin ((2 * n - 1) + 1) := ⟨a.val, by have := b.isLt; omega⟩
        cases hπ : π idx with
        | none =>
          have hsymm : π.symm none = idx := by rw [← hπ, Equiv.symm_apply_apply]
          have h1 := congrArg Prod.fst hveq
          simp only [prismVert, hsymm] at h1
          have h1' : decide (a.val < a.val) = decide (a.val < b.val) := h1
          simp [hlt] at h1'
        | some c =>
          have hsymm : π.symm (some c) = idx := by rw [← hπ, Equiv.symm_apply_apply]
          have h1 := congrFun (congrArg Prod.snd hveq) c
          simp only [prismVert, hsymm] at h1
          have h1' : (q c : ℤ) + (if a.val < a.val then 1 else 0) =
              (q c : ℤ) + (if a.val < b.val then 1 else 0) := h1
          simp [hlt] at h1'
      apply Subtype.ext; apply Fin.ext
      by_contra hne
      have hveq : prismVert (fun c => (q c : ℤ)) π k₁.val = prismVert (fun c => (q c : ℤ)) π k₂.val :=
        Prod.ext hpair.1 hs_eq
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact hne_lt k₁.val k₂.val hlt hveq
      · exact hne_lt k₂.val k₁.val hlt hveq.symm
    let imgSet : Finset ↥Reps := Finset.univ.image toRep
    have himg_card : imgSet.card ≤ 2 * n - 1 := by
      rw [Finset.card_image_of_injective _ htoRep_inj, Finset.card_univ]
      have hcardT : Fintype.card T = (2 * n - 1) := by
        have h1 : Fintype.card T = ((Finset.univ.erase i).erase j).card := by
          rw [Fintype.card_subtype]
          congr 1; ext k; simp [and_comm]
        have hj_mem : j ∈ (Finset.univ : Finset (Fin ((2 * n - 1) + 2))).erase i :=
          Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
        rw [h1, Finset.card_erase_of_mem hj_mem, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin]
        omega
      omega
    have hli_img := hpert_gp imgSet (Finset.subset_univ _) himg_card
    rw [Fintype.linearIndependent_iff] at hli_img ⊢
    intro c hc
    -- Pull back via toRep and nonzero signVal factors!
    let coeff : ↥imgSet → ℝ := fun r =>
      let k := (Finset.mem_image.mp r.property).choose
      c k * signVal (canonSign (gridPtVal M σ (prismVert (fun x => (q x : ℤ)) π k.val).2)).eta
    have hchoose_eq : ∀ k : T, (Finset.mem_image.mp (Finset.mem_image_of_mem toRep (Finset.mem_univ k))).choose = k :=
      fun k => htoRep_inj (Finset.mem_image.mp (Finset.mem_image_of_mem toRep (Finset.mem_univ k))).choose_spec.2
    have hsum_eq : ∑ r : ↥imgSet, coeff r • hpert r.val =
        ∑ k : T, c k • (let v := prismVert (fun x => (q x : ℤ)) π k.val; f v.1 (gridPtVal M σ v.2)) := by
      symm
      refine Finset.sum_bij (fun k _ => (⟨toRep k, Finset.mem_image_of_mem toRep (Finset.mem_univ k)⟩ : ↥imgSet))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => htoRep_inj (congrArg Subtype.val h))
        (fun r _ => by
          obtain ⟨k, _, hk⟩ := Finset.mem_image.mp r.property
          exact ⟨k, Finset.mem_univ k, Subtype.ext hk⟩)
        (fun k _ => ?_)
      have hxk : ∀ a : JIdx n, ∑ r : Fin (mBlock n a),
          |gridPtVal M σ (prismVert (fun x => (q x : ℤ)) π k.val).2 ⟨a, r⟩| = 1 :=
        gridPtVal_mem_hatY hM (mBlock_pos hn) σ _ (hv k.val)
      have hrepk := hmem_Reps (prismVert (fun x => (q x : ℤ)) π k.val).1 σ
        (prismVert (fun x => (q x : ℤ)) π k.val).2 (hv k.val)
      dsimp only [coeff, f, hExt, toRep]
      rw [hchoose_eq k, dif_pos hxk, dif_pos hrepk, mul_smul]
    have hall0 := hli_img coeff (by rw [hsum_eq]; exact hc)
    intro k
    have hk0 := hall0 ⟨toRep k, Finset.mem_image_of_mem toRep (Finset.mem_univ k)⟩
    dsimp only [coeff] at hk0
    rw [hchoose_eq k] at hk0
    have hsign_ne : signVal (canonSign (gridPtVal M σ (prismVert (fun x => (q x : ℤ)) π k.val).2)).eta ≠ 0 := by
      cases (canonSign _).eta <;> norm_num [signVal]
    exact (mul_eq_zero.mp hk0).resolve_right hsign_ne
  · -- General position on positive-orthant grid points Spos
    intro Spos hSpos s hs hcard
    let toRep : ↥s → ↥Reps := fun x =>
      ⟨(false, canonPt (gridPtVal M (fun _ => false) x.val)),
       hmem_Reps false (fun _ => false) x.val (hSpos x.val (hs x.property))⟩
    have htoRep_inj : Function.Injective toRep := by
      intro x₁ x₂ heq
      have hpt : canonPt (gridPtVal M (fun _ => false) x₁.val) =
          canonPt (gridPtVal M (fun _ => false) x₂.val) :=
        (Prod.mk.inj (congrArg Subtype.val heq)).2
      have hy_eq : yVal M x₁.val = yVal M x₂.val := by
        funext c
        calc yVal M x₁.val c
            = |gridPtVal M (fun _ => false) x₁.val c| := (abs_gridPtVal (hSpos x₁.val (hs x₁.property)) c).symm
          _ = |canonPt (gridPtVal M (fun _ => false) x₁.val) c| := (abs_canonPt _ c).symm
          _ = |canonPt (gridPtVal M (fun _ => false) x₂.val) c| := by rw [hpt]
          _ = |gridPtVal M (fun _ => false) x₂.val c| := abs_canonPt _ c
          _ = yVal M x₂.val c := abs_gridPtVal (hSpos x₂.val (hs x₂.property)) c
      exact Subtype.ext (yVal_injective M hM hy_eq)
    let imgSet : Finset ↥Reps := Finset.univ.image toRep
    have himg_card : imgSet.card ≤ 2 * n - 1 := by
      rw [Finset.card_image_of_injective _ htoRep_inj, Finset.card_univ, Fintype.card_coe]
      exact hcard
    have hli_img := hpert_gp imgSet (Finset.subset_univ _) himg_card
    rw [Fintype.linearIndependent_iff] at hli_img ⊢
    intro c hc
    let coeff : ↥imgSet → ℝ := fun r => c (Finset.mem_image.mp r.property).choose
    have hchoose_eq : ∀ x : ↥s, (Finset.mem_image.mp (Finset.mem_image_of_mem toRep (Finset.mem_univ x))).choose = x :=
      fun x => htoRep_inj (Finset.mem_image.mp (Finset.mem_image_of_mem toRep (Finset.mem_univ x))).choose_spec.2
    have hsum_eq : ∑ r : ↥imgSet, coeff r • hpert r.val =
        ∑ x : ↥s, c x • f false (gridPtVal M (fun _ => false) x.val) := by
      symm
      refine Finset.sum_bij (fun x _ => (⟨toRep x, Finset.mem_image_of_mem toRep (Finset.mem_univ x)⟩ : ↥imgSet))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => htoRep_inj (congrArg Subtype.val h))
        (fun r _ => by
          obtain ⟨x, _, hx⟩ := Finset.mem_image.mp r.property
          exact ⟨x, Finset.mem_univ x, Subtype.ext hx⟩)
        (fun x _ => ?_)
      have hmono := hSpos x.val (hs x.property)
      have hxk := gridPtVal_mem_hatY hM (mBlock_pos hn) (fun _ => false) x.val hmono
      have hnn : ∀ cc, 0 ≤ gridPtVal M (fun _ => false) x.val cc := fun cc => by
        simp only [gridPtVal, signVal_false, one_mul]; exact yVal_nonneg (hmono cc.1 cc.2)
      have hcs1 : canonSign (gridPtVal M (fun _ => false) x.val) = 1 := canonSign_nonneg hnn
      have hrepx := hmem_Reps false (fun _ => false) x.val hmono
      dsimp only [coeff, f, hExt, toRep]
      rw [hchoose_eq x, dif_pos hxk, dif_pos hrepx, hcs1]
      change c x • (signVal false • hpert _) = c x • hpert _
      simp [signVal_false]
    have hall0 := hli_img coeff (by rw [hsum_eq]; exact hc)
    intro x
    have hx0 := hall0 ⟨toRep x, Finset.mem_image_of_mem toRep (Finset.mem_univ x)⟩
    dsimp only [coeff] at hx0
    rwa [hchoose_eq x] at hx0

/-- Lemma 4C: Reduction of `OMA.R_mo_499295_R2.H2` to the sphere-product zero theorem on `HatY`. -/
private lemma H2_of_hatY_zero
    (hhatY : ∀ (n : ℕ) (_hn : 2 ≤ n)
      (Ftilde : HatY (JIdx n) (mBlock n) → (Fin (2 * n - 1) → ℝ)),
      Continuous Ftilde →
      (∀ (g : SignGroup (BitIdx n)) (y : HatY (JIdx n) (mBlock n)),
        Ftilde ⟨fun c => signVal (maskG n g c) * y.val c, fun a => by
          simpa [abs_mul, abs_signVal] using y.property a⟩ =
        signVal g.eta • Ftilde y) →
      ∃ y : HatY (JIdx n) (mBlock n), Ftilde y = 0) :
    OMA.R_mo_499295_R2.H2 := by
  intro n hn D X k F hFcont hFsym hFodd
  open Metric NormedSpace RealInnerProductSpace in
  let uRaw : HatY (JIdx n) (mBlock n) → (i : BitIdx n) → EuclideanSpace ℝ (Fin (dPow i + 1)) :=
    fun y i => (EuclideanSpace.equiv (Fin (dPow i + 1)) ℝ).symm
      (fun a => if ha : a.val < dPow i then y.val ⟨some i, ⟨a.val, ha⟩⟩ else 0)
  have huRaw_ne : ∀ y i, uRaw y i ≠ 0 := by
    intro y i h0
    have hsum1 := y.property (some i)
    have hsum0 : ∑ a : Fin (dPow i), |y.val ⟨some i, a⟩| = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      have hc := congrFun (congrArg (EuclideanSpace.equiv (Fin (dPow i + 1)) ℝ) h0) ⟨a.val, by omega⟩
      simp [uRaw, a.isLt] at hc
      simp [hc]
    linarith
  let zRaw : HatY (JIdx n) (mBlock n) → (i : BitIdx n) → EuclideanSpace ℝ (Fin (dPow i + 1)) :=
    fun y i => (EuclideanSpace.equiv (Fin (dPow i + 1)) ℝ).symm
      (fun b => y.val ⟨none, eZ n ⟨i, b⟩⟩)
  let zSq : HatY (JIdx n) (mBlock n) → ℝ := fun y => ∑ i : BitIdx n, ‖zRaw y i‖ ^ 2
  have hzSq_pos : ∀ y, 0 < zSq y := by
    intro y
    have hsum1 := y.property none
    have hne : ∃ r : Fin (mBlock n none), y.val ⟨none, r⟩ ≠ 0 := by
      by_contra hall; push Not at hall
      have h0 : ∑ r : Fin (mBlock n none), |y.val ⟨none, r⟩| = 0 := by simp [hall]
      linarith
    obtain ⟨r, hr⟩ := hne
    set p := (eZ n).symm r
    have hr_eq : r = eZ n p := (Equiv.apply_symm_apply (eZ n) r).symm
    have hzp_ne : zRaw y p.1 ≠ 0 := by
      intro h0
      have hc := congrFun (congrArg (EuclideanSpace.equiv (Fin (dPow p.1 + 1)) ℝ) h0) p.2
      simp [zRaw, ← hr_eq] at hc
      exact hr hc
    exact Finset.sum_pos' (fun i _ => sq_nonneg _)
      ⟨p.1, Finset.mem_univ p.1, sq_pos_of_pos (norm_pos_iff.mpr hzp_ne)⟩
  let uVec : HatY (JIdx n) (mBlock n) → (i : BitIdx n) → sphere (0 : EuclideanSpace ℝ (Fin (dPow i + 1))) 1 :=
    fun y i => ⟨NormedSpace.normalize (uRaw y i),
      mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize (huRaw_ne y i))⟩
  let vTil : HatY (JIdx n) (mBlock n) → (i : BitIdx n) → EuclideanSpace ℝ (Fin (dPow i + 1)) :=
    fun y i => (Real.sqrt (zSq y))⁻¹ • zRaw y i
  have hvTil_sum_sq : ∀ y, ∑ i : BitIdx n, ‖vTil y i‖ ^ 2 = 1 := by
    intro y
    have hpos := hzSq_pos y
    have hsq_sqrt : Real.sqrt (zSq y) ^ 2 = zSq y := Real.sq_sqrt hpos.le
    have hterm : ∀ i : BitIdx n, ‖vTil y i‖ ^ 2 = (zSq y)⁻¹ * ‖zRaw y i‖ ^ 2 := by
      intro i
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, inv_pow, hsq_sqrt]
    simp only [hterm, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hpos.ne'
  let vVec : HatY (JIdx n) (mBlock n) → (i : BitIdx n) → EuclideanSpace ℝ (Fin (dPow i + 1)) :=
    fun y i => vTil y i - (inner ℝ (vTil y i) (uVec y i).val) • (uVec y i).val
  have hvVec_orth : ∀ y i, inner ℝ (vVec y i) (uVec y i).val = 0 := by
    intro y i
    simp only [vVec, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      mem_sphere_zero_iff_norm.mp (uVec y i).property, one_pow, mul_one, sub_self]
  have hvVec_ball : ∀ y i, vVec y i ∈ closedBall (0 : EuclideanSpace ℝ (Fin (dPow i + 1))) 1 := by
    intro y i
    rw [mem_closedBall_zero_iff]
    have hnorm_u : ‖(uVec y i).val‖ = 1 := mem_sphere_zero_iff_norm.mp (uVec y i).property
    have hpyth : ‖vVec y i‖ ^ 2 + (inner ℝ (vTil y i) (uVec y i).val) ^ 2 = ‖vTil y i‖ ^ 2 := by
      have h1 : vTil y i = vVec y i + (inner ℝ (vTil y i) (uVec y i).val) • (uVec y i).val := by
        simp [vVec]
      conv_rhs => rw [h1]
      rw [norm_add_sq_real, real_inner_smul_right, hvVec_orth y i, mul_zero, mul_zero, add_zero,
        norm_smul, hnorm_u, mul_one, Real.norm_eq_abs, sq_abs]
    have hvtil_le : ‖vTil y i‖ ^ 2 ≤ 1 := by
      have hle : ‖vTil y i‖ ^ 2 ≤ ∑ j : BitIdx n, ‖vTil y j‖ ^ 2 :=
        Finset.single_le_sum (f := fun j : BitIdx n => ‖vTil y j‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      linarith [hvTil_sum_sq y]
    have hsq_le : ‖vVec y i‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg (inner ℝ (vTil y i) (uVec y i).val)]
    nlinarith [norm_nonneg (vVec y i)]
  let πY : HatY (JIdx n) (mBlock n) → X := fun y i => ⟨((uVec y i), ⟨vVec y i, hvVec_ball y i⟩), hvVec_orth y i⟩
  -- Continuity of uRaw, zRaw, uVec, vTil, vVec, πY
  have huRaw_cont : ∀ i, Continuous (fun y => uRaw y i) := by
    intro i
    refine (EuclideanSpace.equiv (Fin (dPow i + 1)) ℝ).symm.continuous.comp ?_
    apply continuous_pi; intro a
    split_ifs with ha
    · exact (continuous_apply (⟨some i, ⟨a.val, ha⟩⟩ : Coord (JIdx n) (mBlock n))).comp continuous_subtype_val
    · exact continuous_const
  have hzRaw_cont : ∀ i, Continuous (fun y => zRaw y i) := by
    intro i
    refine (EuclideanSpace.equiv (Fin (dPow i + 1)) ℝ).symm.continuous.comp ?_
    apply continuous_pi; intro b
    exact (continuous_apply (⟨none, eZ n ⟨i, b⟩⟩ : Coord (JIdx n) (mBlock n))).comp continuous_subtype_val
  have hzSq_cont : Continuous zSq :=
    continuous_finsetSum _ fun i _ => ((hzRaw_cont i).norm).pow 2
  have huVec_cont : ∀ i, Continuous (fun y => uVec y i) := fun i =>
    (((huRaw_cont i).norm.inv₀ fun y => norm_ne_zero_iff.mpr (huRaw_ne y i)).smul (huRaw_cont i)).subtype_mk _
  have hvTil_cont : ∀ i, Continuous (fun y => vTil y i) := fun i =>
    ((hzSq_cont.sqrt.inv₀ fun y => (Real.sqrt_pos.mpr (hzSq_pos y)).ne').smul (hzRaw_cont i))
  have hvVec_cont : ∀ i, Continuous (fun y => vVec y i) := fun i => by
    dsimp only [vVec]
    exact (hvTil_cont i).sub
      ((Continuous.inner (𝕜 := ℝ) (hvTil_cont i) (continuous_subtype_val.comp (huVec_cont i))).smul
        (continuous_subtype_val.comp (huVec_cont i)))
  have hπY_cont : Continuous πY := by
    apply continuous_pi; intro i
    exact ((huVec_cont i).prodMk ((hvVec_cont i).subtype_mk _)).subtype_mk _
  -- Index equivalence Fin (2 * n - 1) ≃ Fin k ⊕ BitIdx n
  have hα_le : Fintype.card (BitIdx n) ≤ n := by
    have h1 : ∑ _i : BitIdx n, 1 ≤ ∑ i : BitIdx n, dPow i :=
      Finset.sum_le_sum fun i _ => Nat.one_le_two_pow
    simpa [(bitIdx_card_and_sum n).2] using h1
  have hk_add : k + Fintype.card (BitIdx n) = 2 * n - 1 := by
    have hc := (bitIdx_card_and_sum n).1
    dsimp only [k]
    omega
  have hcard_sum : Fintype.card (Fin k ⊕ BitIdx n) = 2 * n - 1 := by
    rw [Fintype.card_sum, Fintype.card_fin, hk_add]
  let eF : Fin (2 * n - 1) ≃ Fin k ⊕ BitIdx n := (Fintype.equivFinOfCardEq hcard_sum).symm
  let Ftilde : HatY (JIdx n) (mBlock n) → (Fin (2 * n - 1) → ℝ) := fun y t =>
    match eF t with
    | Sum.inl r => (F (πY y)).ofLp r
    | Sum.inr i => inner ℝ (vTil y i) (uVec y i).val
  have hFtilde_cont : Continuous Ftilde := by
    apply continuous_pi; intro t
    dsimp only [Ftilde]
    cases eF t with
    | inl r =>
      exact ((continuous_apply r).comp
        ((EuclideanSpace.equiv (Fin k) ℝ).continuous.comp (hFcont.comp hπY_cont)))
    | inr i =>
      exact (hvTil_cont i).inner (continuous_subtype_val.comp (huVec_cont i))
  have hFtilde_eq : ∀ (g : SignGroup (BitIdx n)) (y : HatY (JIdx n) (mBlock n)),
      Ftilde ⟨fun c => signVal (maskG n g c) * y.val c, fun a => by
        simpa [abs_mul, abs_signVal] using y.property a⟩ =
      signVal g.eta • Ftilde y := by
    intro g y
    let gy : HatY (JIdx n) (mBlock n) := ⟨fun c => signVal (maskG n g c) * y.val c, fun a => by
      simpa [abs_mul, abs_signVal] using y.property a⟩
    have huRaw_g : ∀ i, uRaw gy i = signVal (g.eps i) • uRaw y i := by
      intro i; apply (EuclideanSpace.equiv (Fin (dPow i + 1)) ℝ).injective; funext a
      dsimp only [uRaw, gy]
      rw [map_smul, ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
      simp only [Pi.smul_apply, smul_eq_mul]
      split_ifs <;> simp [maskG]
    have hzRaw_g : ∀ i, zRaw gy i = signVal (xor g.eta (g.eps i)) • zRaw y i := by
      intro i; apply (EuclideanSpace.equiv (Fin (dPow i + 1)) ℝ).injective; funext b
      dsimp only [zRaw, gy]
      rw [map_smul, ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
      simp only [Pi.smul_apply, smul_eq_mul, maskG, Equiv.symm_apply_apply]
    have hzSq_g : zSq gy = zSq y := by
      simp only [zSq, hzRaw_g, norm_smul, Real.norm_eq_abs, abs_signVal, one_mul]
    have huVec_g : ∀ i, (uVec gy i).val = signVal (g.eps i) • (uVec y i).val := by
      intro i
      dsimp only [uVec]
      simp only [huRaw_g, NormedSpace.normalize, norm_smul, Real.norm_eq_abs, abs_signVal, one_mul]
      rw [smul_comm]
    have hvTil_g : ∀ i, vTil gy i = signVal (xor g.eta (g.eps i)) • vTil y i := by
      intro i
      dsimp only [vTil]
      rw [hzRaw_g, hzSq_g, smul_comm]
    have hinner_g : ∀ i, inner ℝ (vTil gy i) (uVec gy i).val =
        signVal g.eta * inner ℝ (vTil y i) (uVec y i).val := by
      intro i
      rw [hvTil_g, huVec_g, real_inner_smul_left, real_inner_smul_right, signVal_xor]
      have hsq : signVal (g.eps i) * signVal (g.eps i) = 1 := by cases g.eps i <;> simp [signVal]
      calc signVal g.eta * signVal (g.eps i) * (signVal (g.eps i) * inner ℝ (vTil y i) (uVec y i).val)
          = (signVal (g.eps i) * signVal (g.eps i)) * (signVal g.eta * inner ℝ (vTil y i) (uVec y i).val) := by ring
        _ = signVal g.eta * inner ℝ (vTil y i) (uVec y i).val := by rw [hsq, one_mul]
    have hvVec_g : ∀ i, vVec gy i = signVal (xor g.eta (g.eps i)) • vVec y i := by
      intro i
      dsimp only [vVec]
      rw [hinner_g, hvTil_g, huVec_g, signVal_xor]
      simp only [smul_sub, smul_smul]
      congr 1; congr 1; ring
    -- Apply hFsym and hFodd to relate F (πY gy) and F (πY y)!
    have hF_g : F (πY gy) = signVal g.eta • F (πY y) := by
      -- Intermediate point y_mid: flip ONLY velocities by g.eta
      let xMid : X := fun i =>
        ⟨((uVec y i), ⟨signVal g.eta • vVec y i, by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_signVal, one_mul]
          exact mem_closedBall_zero_iff.mp (hvVec_ball y i)⟩),
         by rw [real_inner_smul_left, hvVec_orth y i, mul_zero]⟩
      have h1 : F (πY gy) = F xMid := by
        apply hFsym xMid (πY gy)
        intro i
        cases hgi : g.eps i
        · left
          apply Subtype.ext; apply Prod.ext
          · apply Subtype.ext; simp [πY, xMid, huVec_g, hgi, signVal_false]
          · apply Subtype.ext; simp [πY, xMid, hvVec_g, hgi]
        · right
          constructor
          · simp [πY, xMid, huVec_g, hgi, signVal_true]
          · simp only [πY, xMid, hvVec_g, hgi, signVal_xor, signVal_true, mul_neg_one, neg_smul]
      have h2 : F xMid = signVal g.eta • F (πY y) := by
        cases hge : g.eta
        · simp only [signVal_false, one_smul]
          congr 1; funext i; apply Subtype.ext; apply Prod.ext
          · rfl
          · apply Subtype.ext; simp [xMid, πY, hge, signVal_false]
        · simp only [signVal_true, neg_one_smul]
          apply hFodd (πY y) xMid
          intro i
          exact ⟨rfl, by simp [xMid, πY, hge, signVal_true]⟩
      exact h1.trans h2
    funext t
    simp only [Ftilde, Pi.smul_apply, smul_eq_mul]
    cases eF t with
    | inl r =>
      change (F (πY gy)).ofLp r = signVal g.eta * (F (πY y)).ofLp r
      rw [hF_g]; rfl
    | inr i => exact hinner_g i
  -- Apply hhatY to get a zero y of Ftilde!
  obtain ⟨y, hy0⟩ := hhatY n hn Ftilde hFtilde_cont hFtilde_eq
  have hF0 : F (πY y) = 0 := by
    apply (EuclideanSpace.equiv (Fin k) ℝ).injective
    funext r
    have ht := congrFun hy0 (eF.symm (Sum.inl r))
    simp only [Ftilde, Equiv.apply_symm_apply, Pi.zero_apply] at ht
    simpa using ht
  have horth0 : ∀ i : BitIdx n, inner ℝ (vTil y i) (uVec y i).val = 0 := by
    intro i
    have ht := congrFun hy0 (eF.symm (Sum.inr i))
    simpa [Ftilde] using ht
  have hne_v : ∃ i : BitIdx n, ((πY y) i).val.2.val ≠ 0 := by
    by_contra hall0
    push Not at hall0
    have hvtil0 : ∀ i : BitIdx n, vTil y i = 0 := by
      intro i
      have h1 : vVec y i = 0 := hall0 i
      simp only [vVec, horth0 i, zero_smul, sub_zero] at h1
      exact h1
    have hsum1 := hvTil_sum_sq y
    have hsum0 : ∑ i : BitIdx n, ‖vTil y i‖ ^ 2 = 0 := by simp [hvtil0]
    linarith
  exact ⟨πY y, hF0, hne_v⟩


/-- Helper: Any nonzero linear equivalence on a finite-dimensional normed space has positive lower & upper norm bounds. -/
private lemma linearEquiv_norm_bounds {S : Type*} [Fintype S] [Nonempty S] {D : ℕ}
    (L : (S → ℝ) ≃ₗ[ℝ] (Fin D → ℝ)) :
    ∃ (cL CL : ℝ), 0 < cL ∧ 0 < CL ∧
      (∀ h : S → ℝ, cL * ‖h‖ ≤ ‖L h‖ ∧ ‖L h‖ ≤ CL * ‖h‖) := by
  let sph : Set (S → ℝ) := {h | ‖h‖ = 1}
  have hsph_compact : IsCompact sph := by
    have hcl : IsClosed sph := isClosed_eq continuous_norm continuous_const
    have hbd : Bornology.IsBounded sph := by
      rw [Metric.isBounded_iff_subset_closedBall 0]
      exact ⟨1, fun h hh => by rw [Metric.mem_closedBall, dist_zero_right]; exact hh.le⟩
    exact Metric.isCompact_of_isClosed_isBounded hcl hbd
  obtain ⟨c₀⟩ := ‹Nonempty S›
  have hsph_ne : sph.Nonempty := by
    refine ⟨fun c => if c = c₀ then 1 else 0, ?_⟩
    change ‖fun c : S => if c = c₀ then (1 : ℝ) else 0‖ = 1
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro c; split_ifs <;> simp
    · have := norm_le_pi_norm (fun c : S => if c = c₀ then (1 : ℝ) else 0) c₀
      simpa using this
  have hLcont : Continuous (fun h : S → ℝ => ‖L h‖) :=
    continuous_norm.comp L.toLinearMap.continuous_of_finiteDimensional
  obtain ⟨hmin, hmin_mem, hmin_le⟩ := hsph_compact.exists_isMinOn hsph_ne hLcont.continuousOn
  obtain ⟨hmax, hmax_mem, hmax_ge⟩ := hsph_compact.exists_isMaxOn hsph_ne hLcont.continuousOn
  have hcL_pos : 0 < ‖L hmin‖ := by
    rw [norm_pos_iff]
    intro h0
    have hm0 : hmin = 0 := L.injective (by simpa using h0)
    have h1 : ‖hmin‖ = 1 := hmin_mem
    rw [hm0, norm_zero] at h1; norm_num at h1
  have hCL_pos : 0 < ‖L hmax‖ := lt_of_lt_of_le hcL_pos (hmax_ge hmin_mem)
  refine ⟨‖L hmin‖, ‖L hmax‖, hcL_pos, hCL_pos, fun h => ?_⟩
  by_cases hh0 : h = 0
  · subst hh0; simp
  · have hn_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh0
    let u : S → ℝ := ‖h‖⁻¹ • h
    have hu_mem : u ∈ sph := by
      change ‖‖h‖⁻¹ • h‖ = 1
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le), inv_mul_cancel₀ hn_pos.ne']
    have hLu : ‖L u‖ = ‖h‖⁻¹ * ‖L h‖ := by
      simp only [u, map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
    have h1 : ‖L hmin‖ ≤ ‖h‖⁻¹ * ‖L h‖ := hLu ▸ hmin_le hu_mem
    have h2 : ‖h‖⁻¹ * ‖L h‖ ≤ ‖L hmax‖ := hLu ▸ hmax_ge hu_mem
    constructor
    · calc ‖L hmin‖ * ‖h‖ ≤ (‖h‖⁻¹ * ‖L h‖) * ‖h‖ := mul_le_mul_of_nonneg_right h1 hn_pos.le
        _ = ‖L h‖ := by field_simp [hn_pos.ne']
    · calc ‖L h‖ = (‖h‖⁻¹ * ‖L h‖) * ‖h‖ := by field_simp [hn_pos.ne']
        _ ≤ ‖L hmax‖ * ‖h‖ := mul_le_mul_of_nonneg_right h2 hn_pos.le

/-- Helper: Local box parity shows an ODD number of bottom zero-simplices inside each box `B_{ch, M}`. -/
private lemma localBox_odd_zeros {n M : ℕ} (hn : 2 ≤ n) (hM : 0 < M)
    (G0 : (Coord (JIdx n) (mBlock n) → ℝ) → (Fin (2 * n - 1) → ℝ))
    (f0 : (Coord (JIdx n) (mBlock n) → ℝ) → (Fin (2 * n - 1) → ℝ))
    (s0 : SCoord (JIdx n) (mBlock n) → ℝ)
    (L : (SCoord (JIdx n) (mBlock n) → ℝ) ≃ₗ[ℝ] (Fin (2 * n - 1) → ℝ))
    {cL CL CQ ρ : ℝ} (hcL : 0 < cL) (hCL : 0 < CL) (_hCQ : 0 ≤ CQ) (hρ : 0 < ρ)
    (hL_bnds : ∀ h, cL * ‖h‖ ≤ ‖L h‖ ∧ ‖L h‖ ≤ CL * ‖h‖)
    (hG0_exp : ∀ h, G0 (yReal (s0 + h)) = L h + G0 (yLin h))
    (hG0_quad : ∀ h, ‖G0 (yLin h)‖ ≤ CQ * ‖h‖ ^ 2)
    (hCQρ : CQ * (2 * ρ) ≤ cL / 4)
    (hMρ : 4 / (M : ℝ) < ρ)
    (hMCL : CL / (M : ℝ) < cL * ρ / 16)
    (lo hi : SCoord (JIdx n) (mBlock n) → ℤ)
    (hlo_def : ∀ c, lo c = ⌊(M : ℝ) * (s0 c - ρ)⌋)
    (hhi_def : ∀ c, hi c = ⌈(M : ℝ) * (s0 c + ρ)⌉)
    (hlo0 : ∀ c, 0 ≤ lo c) (hhiM : ∀ c, hi c ≤ M)
    (hclose_f0 : ∀ s : SCoord (JIdx n) (mBlock n) → ℤ,
      (∀ c, lo c ≤ s c ∧ s c ≤ hi c) →
      ‖f0 (gridPtVal M (fun _ => false) s) - G0 (gridPtVal M (fun _ => false) s)‖ < cL * ρ / 16)
    (hosc_G0 : ∀ s₁ s₂ : SCoord (JIdx n) (mBlock n) → ℤ,
      (∀ c, lo c ≤ s₁ c ∧ s₁ c ≤ hi c) →
      (∀ c, lo c ≤ s₂ c ∧ s₂ c ≤ hi c) →
      (∀ c, |s₁ c - s₂ c| ≤ 1) →
      ‖G0 (gridPtVal M (fun _ => false) s₁) - G0 (gridPtVal M (fun _ => false) s₂)‖ < cL * ρ / 16)
    (hgp_top : InGeneralPosition (fun s : SCoord (JIdx n) (mBlock n) → Fin (M + 1) =>
        f0 (gridPtVal M (fun _ => false) (fun c => (s c : ℤ))))
      (Finset.univ.filter (fun s : SCoord (JIdx n) (mBlock n) → Fin (M + 1) =>
        ∀ c, lo c ≤ (s c : ℤ) ∧ (s c : ℤ) ≤ hi c))) :
    Odd (Finset.univ.filter (fun s : (SCoord (JIdx n) (mBlock n) → Fin M) ×
          (Fin (2 * n - 1) ≃ SCoord (JIdx n) (mBlock n)) =>
        (∀ c, lo c ≤ (s.1 c : ℤ) ∧ (s.1 c : ℤ) < hi c) ∧
        HasZeroSimplex (fun t => f0 (gridPtVal M (fun _ => false)
          (kuhnVert (fun c => (s.1 c : ℤ)) s.2 t))))).card := by
  let S := SCoord (JIdx n) (mBlock n)
  let D := 2 * n - 1
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  -- Box coordinate bounds in real scale: for lo c ≤ s c ≤ hi c, |s c / M - s0 c| ≤ 2 * ρ!
  have hbox_real_le : ∀ (s : S → ℤ), (∀ c, lo c ≤ s c ∧ s c ≤ hi c) →
      ‖fun c => (s c : ℝ) / (M : ℝ) - s0 c‖ ≤ 2 * ρ := by
    intro s hs
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro c
    rw [Real.norm_eq_abs, abs_le]
    have hlo_c : (M : ℝ) * (s0 c - ρ) - 1 < (lo c : ℝ) := by
      rw [hlo_def c]; linarith [Int.sub_one_lt_floor ((M : ℝ) * (s0 c - ρ))]
    have hhi_c : (hi c : ℝ) < (M : ℝ) * (s0 c + ρ) + 1 := by
      rw [hhi_def c]; linarith [Int.ceil_lt_add_one ((M : ℝ) * (s0 c + ρ))]
    have hs1 : (lo c : ℝ) ≤ (s c : ℝ) := by exact_mod_cast (hs c).1
    have hs2 : (s c : ℝ) ≤ (hi c : ℝ) := by exact_mod_cast (hs c).2
    have h1M : 1 / (M : ℝ) < ρ := by
      have : (1 : ℝ) / (M : ℝ) < 4 / (M : ℝ) := by
        apply div_lt_div_of_pos_right (by norm_num) hM_pos
      linarith
    constructor
    · have : (M : ℝ) * (s0 c - ρ) - 1 ≤ (s c : ℝ) := by linarith
      have hdiv : ((M : ℝ) * (s0 c - ρ) - 1) / (M : ℝ) ≤ (s c : ℝ) / (M : ℝ) :=
        div_le_div_of_nonneg_right this hM_pos.le
      rw [sub_div, mul_div_cancel_left₀ _ hM_pos.ne'] at hdiv
      linarith
    · have : (s c : ℝ) ≤ (M : ℝ) * (s0 c + ρ) + 1 := by linarith
      have hdiv : (s c : ℝ) / (M : ℝ) ≤ ((M : ℝ) * (s0 c + ρ) + 1) / (M : ℝ) :=
        div_le_div_of_nonneg_right this hM_pos.le
      rw [add_div, mul_div_cancel_left₀ _ hM_pos.ne'] at hdiv
      linarith
  -- Boundary distance lower bound: if s c = lo c or s c = hi c, then ρ / 2 ≤ |s c / M - s0 c|!
  have hbdry_ge : ∀ (s : S → ℤ) (c : S), (s c = lo c ∨ s c = hi c) →
      ρ / 2 ≤ ‖fun c' => (s c' : ℝ) / (M : ℝ) - s0 c'‖ := by
    intro s c hbc
    have hle := norm_le_pi_norm (fun c' => (s c' : ℝ) / (M : ℝ) - s0 c') c
    rw [Real.norm_eq_abs] at hle
    refine le_trans ?_ hle
    rcases hbc with h | h
    · rw [h, hlo_def c]
      have hfl : (⌊(M : ℝ) * (s0 c - ρ)⌋ : ℝ) ≤ (M : ℝ) * (s0 c - ρ) := Int.floor_le _
      have hdiv : (⌊(M : ℝ) * (s0 c - ρ)⌋ : ℝ) / (M : ℝ) ≤ s0 c - ρ := by
        rw [div_le_iff₀ hM_pos]; linarith
      rw [abs_of_nonpos (by linarith)]; linarith
    · rw [h, hhi_def c]
      have hcl : (M : ℝ) * (s0 c + ρ) ≤ (⌈(M : ℝ) * (s0 c + ρ)⌉ : ℝ) := Int.le_ceil _
      have hdiv : s0 c + ρ ≤ (⌈(M : ℝ) * (s0 c + ρ)⌉ : ℝ) / (M : ℝ) := by
        rw [le_div_iff₀ hM_pos]; linarith
      rw [abs_of_nonneg (by linarith)]; linarith
  -- Scaled linear equiv L_sc h = L (fun c => h c / M)
  let Lsc : (S → ℝ) ≃ₗ[ℝ] (Fin D → ℝ) :=
    { toFun := fun v => L (fun c => v c / (M : ℝ))
      invFun := fun w c => (M : ℝ) * L.symm w c
      map_add' := fun u v => by
        have h : (fun c => (u + v) c / (M : ℝ)) =
            (fun c => u c / (M : ℝ)) + (fun c => v c / (M : ℝ)) := by
          funext c; simp [add_div]
        rw [h, map_add]
      map_smul' := fun r v => by
        have h : (fun c => (r • v) c / (M : ℝ)) = r • (fun c => v c / (M : ℝ)) := by
          funext c; simp [mul_div_assoc]
        rw [h, map_smul]; rfl
      left_inv := fun v => by
        have h : L.symm (L (fun c => v c / (M : ℝ))) = (fun c => v c / (M : ℝ)) :=
          L.symm_apply_apply _
        funext c; simp [h, mul_div_cancel₀ _ hM_pos.ne']
      right_inv := fun w => by
        dsimp only
        have h : (fun c => (M : ℝ) * L.symm w c / (M : ℝ)) = L.symm w := by
          funext c; exact mul_div_cancel_left₀ _ hM_pos.ne'
        rw [h, L.apply_symm_apply] }
  have hLsc_apply : ∀ v : S → ℝ, Lsc v = L (fun c => v c / (M : ℝ)) := fun _ => rfl
  -- Pick generic point x near M • s0 inside open box (lo, hi)!
  have hopen_Ms0 : ∀ c : S, (lo c : ℝ) < (M : ℝ) * s0 c ∧ (M : ℝ) * s0 c < (hi c : ℝ) := by
    intro c
    constructor
    · rw [hlo_def c]
      have h1 : (⌊(M : ℝ) * (s0 c - ρ)⌋ : ℝ) ≤ (M : ℝ) * (s0 c - ρ) := Int.floor_le _
      nlinarith
    · rw [hhi_def c]
      have h1 : (M : ℝ) * (s0 c + ρ) ≤ (⌈(M : ℝ) * (s0 c + ρ)⌉ : ℝ) := Int.le_ceil _
      nlinarith
  let δx : ℝ := min 1 ((M : ℝ) * (cL * ρ / (16 * CL)))
  have hδx_pos : 0 < δx := lt_min zero_lt_one (by positivity)
  obtain ⟨x, hx_open, hx_close, hx_frac0, hx_frac_inj⟩ :=
    exists_generic_close_pt lo hi (fun c => (M : ℝ) * s0 c) hopen_Ms0 hδx_pos
  -- Get ε_loc from Lemma 2C (exists_unique_kuhn_of_generic) for Lsc at x!
  obtain ⟨ε_u, hε_u, huniq⟩ :=
    exists_unique_kuhn_of_generic (M := M) (card_SCoord_eq hn) lo hi hlo0 hhiM
      x hx_open hx_frac0 hx_frac_inj Lsc
  let ε_loc := min ε_u (cL * ρ / 16)
  have hε_loc : 0 < ε_loc := lt_min hε_u (by positivity)
  -- Extend general position from top layer `{true} × BoxVerts` to `Bool × BoxVerts`!
  let BoxFin := S → Fin (M + 1)
  let inBoxFin : BoxFin → Prop := fun s => ∀ c, lo c ≤ (s c : ℤ) ∧ (s c : ℤ) ≤ hi c
  let topA : Finset (Bool × BoxFin) := Finset.univ.filter (fun p => p.1 = true ∧ inBoxFin p.2)
  let baseLoc : Bool × BoxFin → (Fin D → ℝ) := fun p =>
    if p.1 then f0 (gridPtVal M (fun _ => false) (fun c => (p.2 c : ℤ)))
    else Lsc (fun c => ((p.2 c : ℤ) : ℝ) - x c)
  have hgp_topA : InGeneralPosition baseLoc topA := by
    intro s hs hcard
    let proj : ↥s → BoxFin := fun p => p.val.2
    have hproj_inj : Function.Injective proj := by
      intro p₁ p₂ hp
      apply Subtype.ext; apply Prod.ext
      · have h1 := (Finset.mem_filter.mp (hs p₁.property)).2.1
        have h2 := (Finset.mem_filter.mp (hs p₂.property)).2.1
        exact h1.trans h2.symm
      · exact hp
    let s2 : Finset BoxFin := s.image Prod.snd
    have hs2_sub : s2 ⊆ Finset.univ.filter inBoxFin := by
      intro b hb
      rcases Finset.mem_image.mp hb with ⟨p, hp, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (hs hp)).2.2⟩
    have hs2_card : s2.card ≤ D := (Finset.card_image_le).trans hcard
    have hli2 := hgp_top s2 hs2_sub hs2_card
    let e : ↥s → ↥s2 := fun p => ⟨p.val.2, Finset.mem_image_of_mem Prod.snd p.property⟩
    have he_inj : Function.Injective e := fun p₁ p₂ h => hproj_inj (congrArg Subtype.val h)
    have hcomp : (fun p : ↥s => baseLoc p.val) = (fun b : ↥s2 => f0 (gridPtVal M (fun _ => false) (fun c => (b.val c : ℤ)))) ∘ e := by
      funext p
      have htrue : p.val.1 = true := (Finset.mem_filter.mp (hs p.property)).2.1
      simp [baseLoc, htrue, e]
    rw [hcomp]
    exact hli2.comp e he_inj
  obtain ⟨gLoc, hgLoc_top, hgLoc_close, hgLoc_gp⟩ :=
    exists_general_position_extend topA baseLoc hgp_topA hε_loc
  -- Lift gLoc to Bool → (S → ℤ) → (Fin D → ℝ)
  let fLoc : Bool → (S → ℤ) → (Fin D → ℝ) := fun t s =>
    if hb : ∀ c, 0 ≤ s c ∧ s c ≤ M then
      gLoc (t, fun c => ⟨(s c).toNat, by have := hb c; omega⟩)
    else 0
  have hfLoc_box : ∀ (t : Bool) (s : S → ℤ) (hs : ∀ c, lo c ≤ s c ∧ s c ≤ hi c),
      let sf : BoxFin := fun c => ⟨(s c).toNat, by have := hs c; have := hlo0 c; have := hhiM c; omega⟩
      fLoc t s = gLoc (t, sf) ∧ (fun c => (sf c : ℤ)) = s := by
    intro t s hs
    have hb : ∀ c, 0 ≤ s c ∧ s c ≤ M := fun c => by have := hs c; have := hlo0 c; have := hhiM c; omega
    refine ⟨by simp [fLoc, hb], ?_⟩
    funext c; dsimp only; have := hb c; omega
  have hfLoc_true : ∀ (s : S → ℤ), (∀ c, lo c ≤ s c ∧ s c ≤ hi c) →
      fLoc true s = f0 (gridPtVal M (fun _ => false) s) := by
    intro s hs
    obtain ⟨heq1, heq2⟩ := hfLoc_box true s hs
    rw [heq1]
    set sf : BoxFin := fun c => ⟨(s c).toNat, by have := hs c; have := hlo0 c; have := hhiM c; omega⟩
    have hsf : (fun c => (sf c : ℤ)) = s := heq2
    have hmem : (true, sf) ∈ topA := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, fun c => ?_⟩
      rw [congrFun hsf c]; exact hs c
    rw [hgLoc_top _ hmem]
    dsimp only [baseLoc]
    rw [if_pos rfl, hsf]
  have hfLoc_false_close : ∀ (s : S → ℤ), (∀ c, lo c ≤ s c ∧ s c ≤ hi c) →
      ‖fLoc false s - Lsc (fun c => (s c : ℝ) - x c)‖ < ε_loc := by
    intro s hs
    obtain ⟨hf_eq, _⟩ := hfLoc_box false s hs
    rw [hf_eq]
    let sf : BoxFin := fun c => ⟨(s c).toNat, by have := hs c; have := hlo0 c; have := hhiM c; omega⟩
    have hcl := hgLoc_close (false, sf)
    have hbase : baseLoc (false, sf) = Lsc (fun c => (s c : ℝ) - x c) := by
      dsimp only [baseLoc, sf]
      rw [if_neg Bool.false_ne_true]
      congr 1; funext c
      have h1 : 0 ≤ s c := by have := hs c; have := hlo0 c; omega
      have h2 : ((s c).toNat : ℤ) = s c := Int.toNat_of_nonneg h1
      have h3 : (((s c).toNat : ℤ) : ℝ) = (s c : ℝ) := by rw [h2]
      exact congrArg (fun z : ℝ => z - x c) h3
    rwa [hbase] at hcl
  -- Apply Theorem 2B (localBoxPrism_parity) to fLoc!
  have hparity : Even (
      (Finset.univ.filter (fun s : (S → Fin M) × (Fin D ≃ S) =>
        (∀ c, lo c ≤ (s.1 c : ℤ) ∧ (s.1 c : ℤ) < hi c) ∧
        HasZeroSimplex (fun t => fLoc true (kuhnVert (fun c => (s.1 c : ℤ)) s.2 t)))).card +
      (Finset.univ.filter (fun s : (S → Fin M) × (Fin D ≃ S) =>
        (∀ c, lo c ≤ (s.1 c : ℤ) ∧ (s.1 c : ℤ) < hi c) ∧
        HasZeroSimplex (fun t => fLoc false (kuhnVert (fun c => (s.1 c : ℤ)) s.2 t)))).card) := by
    refine localBoxPrism_parity lo hi hlo0 hhiM fLoc ?_ ?_
    · -- General position on every BoxPrism simplex!
      intro q π hq i j hij
      let T := {k : Fin (D + 2) // k ≠ i ∧ k ≠ j}
      have hv_in : ∀ k : Fin (D + 2), ∀ c : S,
          lo c ≤ (prismVert (fun c => (q c : ℤ)) π k).2 c ∧
          (prismVert (fun c => (q c : ℤ)) π k).2 c ≤ hi c := by
        intro k c; have := hq c; simp only [prismVert]; split_ifs <;> omega
      let toDom : T → Bool × BoxFin := fun k =>
        let v := prismVert (fun c => (q c : ℤ)) π k.val
        (v.1, fun c => ⟨(v.2 c).toNat, by
          have h1 : lo c ≤ v.2 c ∧ v.2 c ≤ hi c := hv_in k.val c
          have := hlo0 c; have := hhiM c; omega⟩)
      have htoDom_inj : Function.Injective toDom := by
        intro k₁ k₂ h
        have h1 : (prismVert (fun c => (q c : ℤ)) π k₁.val).1 = (prismVert (fun c => (q c : ℤ)) π k₂.val).1 := by
          simpa [toDom] using congrArg Prod.fst h
        have h2 : (prismVert (fun c => (q c : ℤ)) π k₁.val).2 = (prismVert (fun c => (q c : ℤ)) π k₂.val).2 := by
          funext c
          have hsf := congrFun (congrArg Prod.snd h) c
          have hv1 := congrArg Fin.val hsf
          have hb1 := hv_in k₁.val c; have hb2 := hv_in k₂.val c; have := hlo0 c
          dsimp only [toDom] at hv1; omega
        have hne_lt : ∀ a b : Fin (D + 2), a.val < b.val →
            prismVert (fun c => (q c : ℤ)) π a = prismVert (fun c => (q c : ℤ)) π b → False := by
          intro a b hlt hveq
          let idx : Fin (D + 1) := ⟨a.val, by have := b.isLt; omega⟩
          cases hπ : π idx with
          | none =>
            have hsymm : π.symm none = idx := by rw [← hπ, Equiv.symm_apply_apply]
            have h' := congrArg Prod.fst hveq
            simp only [prismVert, hsymm] at h'
            have h'' : decide (a.val < a.val) = decide (a.val < b.val) := h'
            simp [hlt] at h''
          | some c =>
            have hsymm : π.symm (some c) = idx := by rw [← hπ, Equiv.symm_apply_apply]
            have h' := congrFun (congrArg Prod.snd hveq) c
            simp only [prismVert, hsymm] at h'
            have h'' : (q c : ℤ) + (if a.val < a.val then 1 else 0) =
                (q c : ℤ) + (if a.val < b.val then 1 else 0) := h'
            simp [hlt] at h''
        apply Subtype.ext; apply Fin.ext
        by_contra hne
        have hveq := Prod.ext h1 h2
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · exact hne_lt k₁.val k₂.val hlt hveq
        · exact hne_lt k₂.val k₁.val hlt hveq.symm
      let img := Finset.univ.image toDom
      have himg_card : img.card ≤ D := by
        rw [Finset.card_image_of_injective _ htoDom_inj, Finset.card_univ]
        have hcardT : Fintype.card T = D := by
          have h1 : Fintype.card T = ((Finset.univ.erase i).erase j).card := by
            rw [Fintype.card_subtype]; congr 1; ext k; simp [and_comm]
          have hj_mem : j ∈ (Finset.univ : Finset (Fin (D + 2))).erase i :=
            Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
          rw [h1, Finset.card_erase_of_mem hj_mem, Finset.card_erase_of_mem (Finset.mem_univ i),
            Finset.card_univ, Fintype.card_fin]
          omega
        omega
      have hli := hgLoc_gp img (Finset.subset_univ _) himg_card
      let e : T → ↥img := fun k => ⟨toDom k, Finset.mem_image_of_mem toDom (Finset.mem_univ k)⟩
      have he_inj : Function.Injective e := fun k₁ k₂ h => htoDom_inj (congrArg Subtype.val h)
      have hcomp : (fun k : T => let v := prismVert (fun c => (q c : ℤ)) π k.val; fLoc v.1 v.2) =
          (fun p : ↥img => gLoc p.val) ∘ e := by
        funext k
        exact (hfLoc_box _ _ (hv_in k.val)).1
      rw [hcomp]
      exact hli.comp e he_inj
    · -- Lateral boundary facets have NO zeros!
      intro q π p hq ⟨cb, hcb⟩
      rw [hasZeroFacet_iff_hasZeroSimplex]
      have hv_in : ∀ j : Fin (D + 1), ∀ c : S,
          lo c ≤ (prismVert (fun c => (q c : ℤ)) π (p.succAbove j)).2 c ∧
          (prismVert (fun c => (q c : ℤ)) π (p.succAbove j)).2 c ≤ hi c := by
        intro j c; have := hq c; simp only [prismVert]; split_ifs <;> omega
      let sstar : S → ℤ := (prismVert (fun c => (q c : ℤ)) π (p.succAbove 0)).2
      let hstar : S → ℝ := fun c => (sstar c : ℝ) / (M : ℝ) - s0 c
      have hhstar_ge : ρ / 2 ≤ ‖hstar‖ := by
        refine hbdry_ge sstar cb ?_
        rcases hcb with h | h
        · exact Or.inl (h 0)
        · exact Or.inr (h 0)
      have hhstar_le : ‖hstar‖ ≤ 2 * ρ := hbox_real_le sstar (hv_in 0)
      have hLstar_ge : cL * ‖hstar‖ ≤ ‖L hstar‖ := (hL_bnds hstar).1
      have hcLρ_pos : 0 < cL * ρ := mul_pos hcL hρ
      have hcLh_nn : 0 ≤ cL * ‖hstar‖ := mul_nonneg hcL.le (norm_nonneg _)
      -- Show every vertex j of the facet is within distance < ‖L hstar‖ of L hstar!
      refine not_hasZeroSimplex_of_close (fun _ => L hstar)
        (fun j => let v := prismVert (fun c => (q c : ℤ)) π (p.succAbove j); fLoc v.1 v.2)
        (δ := ‖L hstar‖) ?_ ?_
      · intro w _ hwsum
        rw [← Finset.sum_smul, hwsum, one_smul]
      · intro j
        set vj := prismVert (fun c => (q c : ℤ)) π (p.succAbove j)
        have hdiff_int : ∀ c : S, |vj.2 c - sstar c| ≤ 1 := by
          intro c; rw [abs_le]; simp only [vj, sstar, prismVert]; split_ifs <;> constructor <;> omega
        have hdist_h : ‖(fun c => (vj.2 c : ℝ) / (M : ℝ)) - (fun c => (sstar c : ℝ) / (M : ℝ))‖ ≤ 1 / (M : ℝ) := by
          rw [pi_norm_le_iff_of_nonneg (by positivity)]
          intro c
          simp only [Pi.sub_apply, Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos hM_pos]
          refine div_le_div_of_nonneg_right ?_ hM_pos.le
          have h1 : (|vj.2 c - sstar c| : ℝ) ≤ 1 := by exact_mod_cast hdiff_int c
          simpa [Int.cast_abs, Int.cast_sub] using h1
        have hlt_half : cL * ρ / 4 + cL * ‖hstar‖ / 4 < ‖L hstar‖ := by nlinarith
        cases hvt : vj.1
        · -- Layer false: near Lsc (vj.2 - x) = L (vj.2 / M - x / M)
          have h1 : ‖fLoc false vj.2 - Lsc (fun c => (vj.2 c : ℝ) - x c)‖ < cL * ρ / 16 :=
            lt_of_lt_of_le (hfLoc_false_close vj.2 (hv_in j)) (min_le_right _ _)
          have h2 : ‖Lsc (fun c => (vj.2 c : ℝ) - x c) - L hstar‖ ≤
              CL * (1 / (M : ℝ)) + CL * (δx / (M : ℝ)) := by
            rw [hLsc_apply, ← map_sub]
            have hsplit : (fun c => ((vj.2 c : ℝ) - x c) / (M : ℝ)) - hstar =
                ((fun c => (vj.2 c : ℝ) / (M : ℝ)) - (fun c => (sstar c : ℝ) / (M : ℝ))) +
                (fun c => s0 c - x c / (M : ℝ)) := by
              funext c; simp only [hstar, Pi.sub_apply, Pi.add_apply]; ring
            rw [hsplit, map_add]
            have h2a : ‖L ((fun c => (vj.2 c : ℝ) / (M : ℝ)) - (fun c => (sstar c : ℝ) / (M : ℝ)))‖ ≤
                CL * (1 / (M : ℝ)) :=
              ((hL_bnds _).2).trans (mul_le_mul_of_nonneg_left hdist_h hCL.le)
            have h2b_norm : ‖fun c => s0 c - x c / (M : ℝ)‖ ≤ δx / (M : ℝ) := by
              rw [pi_norm_le_iff_of_nonneg (by positivity)]
              intro c
              rw [Real.norm_eq_abs]
              have hxc : |x c - (M : ℝ) * s0 c| < δx := hx_close c
              have heq : s0 c - x c / (M : ℝ) = -(x c - (M : ℝ) * s0 c) / (M : ℝ) := by
                field_simp [hM_pos.ne']; ring
              rw [heq, abs_div, abs_neg, abs_of_pos hM_pos]
              exact div_le_div_of_nonneg_right hxc.le hM_pos.le
            have h2b : ‖L (fun c => s0 c - x c / (M : ℝ))‖ ≤ CL * (δx / (M : ℝ)) :=
              ((hL_bnds _).2).trans (mul_le_mul_of_nonneg_left h2b_norm hCL.le)
            exact (norm_add_le _ _).trans (add_le_add h2a h2b)
          have hCL_δx : CL * (δx / (M : ℝ)) ≤ cL * ρ / 16 := by
            have hle : δx ≤ (M : ℝ) * (cL * ρ / (16 * CL)) := min_le_right _ _
            have h1' : δx / (M : ℝ) ≤ cL * ρ / (16 * CL) := by
              rw [div_le_iff₀ hM_pos]; linarith
            calc CL * (δx / (M : ℝ)) ≤ CL * (cL * ρ / (16 * CL)) := mul_le_mul_of_nonneg_left h1' hCL.le
              _ = cL * ρ / 16 := by field_simp [hCL.ne']
          have hCL_M : CL * (1 / (M : ℝ)) < cL * ρ / 16 := by
            rw [mul_one_div]; exact hMCL
          have htri : ‖fLoc false vj.2 - L hstar‖ ≤
              ‖fLoc false vj.2 - Lsc (fun c => (vj.2 c : ℝ) - x c)‖ +
              ‖Lsc (fun c => (vj.2 c : ℝ) - x c) - L hstar‖ := by
            have : fLoc false vj.2 - L hstar =
                (fLoc false vj.2 - Lsc (fun c => (vj.2 c : ℝ) - x c)) +
                (Lsc (fun c => (vj.2 c : ℝ) - x c) - L hstar) := by abel
            rw [this]; exact norm_add_le _ _
          rw [show (let v := prismVert (fun c => (q c : ℤ)) π (p.succAbove j); fLoc v.1 v.2) =
              fLoc false vj.2 by dsimp only [vj] at hvt ⊢; rw [hvt]]
          linarith
        · -- Layer true: fLoc true vj.2 = f0 (gridPtVal M false vj.2), near G0(sstar) = L hstar + G0(yLin hstar)!
          rw [show (let v := prismVert (fun c => (q c : ℤ)) π (p.succAbove j); fLoc v.1 v.2) =
              fLoc true vj.2 by dsimp only [vj] at hvt ⊢; rw [hvt]]
          rw [hfLoc_true vj.2 (hv_in j)]
          have h1 := hclose_f0 vj.2 (hv_in j)
          have h2 := hosc_G0 vj.2 sstar (hv_in j) (hv_in 0) hdiff_int
          have hgrid_sstar : gridPtVal M (fun _ => false) sstar = yReal (s0 + hstar) := by
            have h1' : gridPtVal M (fun _ => false) sstar = yVal M sstar := by
              funext c; simp [gridPtVal, signVal_false]
            rw [h1', yVal_eq_yReal hM]
            congr 1; funext c; simp only [hstar, Pi.add_apply]; ring
          have h3 : ‖G0 (gridPtVal M (fun _ => false) sstar) - L hstar‖ ≤ cL * ‖hstar‖ / 4 := by
            rw [hgrid_sstar, hG0_exp hstar, add_sub_cancel_left]
            calc ‖G0 (yLin hstar)‖ ≤ CQ * ‖hstar‖ ^ 2 := hG0_quad hstar
              _ = (CQ * ‖hstar‖) * ‖hstar‖ := by ring
              _ ≤ (CQ * (2 * ρ)) * ‖hstar‖ := by
                refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhstar_le _hCQ) (norm_nonneg _)
              _ ≤ (cL / 4) * ‖hstar‖ := mul_le_mul_of_nonneg_right hCQρ (norm_nonneg _)
              _ = cL * ‖hstar‖ / 4 := by ring
          have htri : ‖f0 (gridPtVal M (fun _ => false) vj.2) - L hstar‖ ≤
              ‖f0 (gridPtVal M (fun _ => false) vj.2) - G0 (gridPtVal M (fun _ => false) vj.2)‖ +
              ‖G0 (gridPtVal M (fun _ => false) vj.2) - G0 (gridPtVal M (fun _ => false) sstar)‖ +
              ‖G0 (gridPtVal M (fun _ => false) sstar) - L hstar‖ := by
            have : f0 (gridPtVal M (fun _ => false) vj.2) - L hstar =
                (f0 (gridPtVal M (fun _ => false) vj.2) - G0 (gridPtVal M (fun _ => false) vj.2)) +
                ((G0 (gridPtVal M (fun _ => false) vj.2) - G0 (gridPtVal M (fun _ => false) sstar)) +
                 (G0 (gridPtVal M (fun _ => false) sstar) - L hstar)) := by abel
            rw [this]
            calc _ ≤ ‖f0 (gridPtVal M (fun _ => false) vj.2) - G0 (gridPtVal M (fun _ => false) vj.2)‖ +
                     ‖(G0 (gridPtVal M (fun _ => false) vj.2) - G0 (gridPtVal M (fun _ => false) sstar)) +
                      (G0 (gridPtVal M (fun _ => false) sstar) - L hstar)‖ := norm_add_le _ _
              _ ≤ _ := by
                have hna := norm_add_le
                  (G0 (gridPtVal M (fun _ => false) vj.2) - G0 (gridPtVal M (fun _ => false) sstar))
                  (G0 (gridPtVal M (fun _ => false) sstar) - L hstar)
                linarith
          linarith
  -- Bottom layer has cardinality EXACTLY 1 (from Lemma 2C huniq)!
  have hbot_one : (Finset.univ.filter (fun s : (S → Fin M) × (Fin D ≃ S) =>
      (∀ c, lo c ≤ (s.1 c : ℤ) ∧ (s.1 c : ℤ) < hi c) ∧
      HasZeroSimplex (fun t => fLoc false (kuhnVert (fun c => (s.1 c : ℤ)) s.2 t)))).card = 1 :=
    huniq (fLoc false) fun s hs => lt_of_lt_of_le (hfLoc_false_close s hs) (min_le_left _ _)
  -- Top layer coincides with f0!
  have htop_eq : (Finset.univ.filter (fun s : (S → Fin M) × (Fin D ≃ S) =>
      (∀ c, lo c ≤ (s.1 c : ℤ) ∧ (s.1 c : ℤ) < hi c) ∧
      HasZeroSimplex (fun t => fLoc true (kuhnVert (fun c => (s.1 c : ℤ)) s.2 t)))).card =
      (Finset.univ.filter (fun s : (S → Fin M) × (Fin D ≃ S) =>
      (∀ c, lo c ≤ (s.1 c : ℤ) ∧ (s.1 c : ℤ) < hi c) ∧
      HasZeroSimplex (fun t => f0 (gridPtVal M (fun _ => false)
        (kuhnVert (fun c => (s.1 c : ℤ)) s.2 t))))).card := by
    have hfun : ∀ (q : S → Fin M) (π : Fin D ≃ S),
        (∀ c, lo c ≤ (q c : ℤ) ∧ (q c : ℤ) < hi c) →
        (fun t => fLoc true (kuhnVert (fun c => (q c : ℤ)) π t)) =
        (fun t => f0 (gridPtVal M (fun _ => false) (kuhnVert (fun c => (q c : ℤ)) π t))) := by
      intro q π hq; funext t
      refine hfLoc_true _ fun c => ?_
      have := hq c; simp only [kuhnVert]; split_ifs <;> omega
    refine Finset.card_bij (fun x _ => x) ?_ ?_ ?_
    · rintro ⟨q, π⟩ hmem
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem ⊢
      refine ⟨hmem.1, ?_⟩
      rw [← hfun q π hmem.1]; exact hmem.2
    · intro a _ b _ h; exact h
    · rintro ⟨q, π⟩ hmem
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      refine ⟨⟨q, π⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem.1, ?_⟩, rfl⟩
      rw [hfun q π hmem.1]; exact hmem.2
  rw [htop_eq, hbot_one] at hparity
  obtain ⟨k, hk⟩ := hparity
  dsimp only [S, D] at hk
  exact ⟨k - 1, by omega⟩

/-- Cumulative-sum inverse map `sOfY` on the positive orthant of `HatY`. -/
private noncomputable def sOfY (n : ℕ) (x : Coord (JIdx n) (mBlock n) → ℝ) : SCoord (JIdx n) (mBlock n) → ℝ :=
  fun ⟨a, r⟩ =>
    ∑ j ∈ Finset.range (r.val + 1), if hj : j < mBlock n a then x ⟨a, ⟨j, hj⟩⟩ else 0

private lemma sOfY_continuous (n : ℕ) : Continuous (sOfY n) := by
  apply continuous_pi; intro ⟨a, r⟩
  refine continuous_finsetSum _ fun j _ => ?_
  split_ifs with hj
  · exact continuous_apply (⟨a, ⟨j, hj⟩⟩ : Coord (JIdx n) (mBlock n))
  · exact continuous_const

private lemma sOfY_yReal {n : ℕ} (s : SCoord (JIdx n) (mBlock n) → ℝ) :
    sOfY n (yReal s) = s := by
  funext ⟨a, r⟩
  simp only [sOfY]
  have hterm : ∀ j ∈ Finset.range (r.val + 1),
      (if hj : j < mBlock n a then yReal s ⟨a, ⟨j, hj⟩⟩ else 0) =
      sExtReal s a (j + 1) - sExtReal s a j := fun j hj => by
    have hjlt : j < mBlock n a := by have := r.isLt; have := Finset.mem_range.mp hj; omega
    simp [hjlt, yReal]
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub (fun j => sExtReal s a j) (r.val + 1)]
  have h0 : sExtReal s a 0 = 0 := by simp [sExtReal]
  rw [h0, sub_zero]
  simp [sExtReal, r.isLt]

/-- Distance between adjacent grid points in the same orthant is at most `2 / M`. -/
private lemma gridPtVal_dist_le {n M : ℕ} (hM : 0 < M)
    (σ : Coord (JIdx n) (mBlock n) → Bool)
    (s₁ s₂ : SCoord (JIdx n) (mBlock n) → ℤ)
    (hdiff : ∀ c, |s₁ c - s₂ c| ≤ 1) :
    ‖gridPtVal M σ s₁ - gridPtVal M σ s₂‖ ≤ 2 / (M : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro ⟨a, r⟩
  simp only [Pi.sub_apply, Real.norm_eq_abs, gridPtVal, ← mul_sub, abs_mul, abs_signVal, one_mul,
    yVal, ← sub_div, abs_div, abs_of_pos hM_pos]
  refine div_le_div_of_nonneg_right ?_ hM_pos.le
  have hsExt_diff : ∀ k, |sExt M s₁ a k - sExt M s₂ a k| ≤ 1 := fun k => by
    unfold sExt
    split_ifs
    · simp
    · exact hdiff _
    · simp
  have hZ : |((sExt M s₁ a (r.val + 1) - sExt M s₁ a r.val) -
              (sExt M s₂ a (r.val + 1) - sExt M s₂ a r.val))| ≤ 2 := by
    have h1 := abs_le.mp (hsExt_diff (r.val + 1))
    have h2 := abs_le.mp (hsExt_diff r.val)
    rw [abs_le]; constructor <;> omega
  exact_mod_cast hZ

/-- Box interior monotonicity and coordinate bounds from the `8 * ρ` gap condition. -/
private lemma box_bounds_of_gap {n M : ℕ} (hn : 2 ≤ n) (hM : 0 < M)
    (s0 : SCoord (JIdx n) (mBlock n) → ℝ)
    {ρ : ℝ} (hρ_pos : 0 < ρ) (hMρ : 4 / (M : ℝ) < ρ)
    (hs0_strict : ∀ (a : JIdx n) (r : Fin (mBlock n a)),
      sExtReal s0 a r.val < sExtReal s0 a (r.val + 1))
    (hρ_gap : ∀ (a : JIdx n) (r : Fin (mBlock n a)),
      8 * ρ ≤ sExtReal s0 a (r.val + 1) - sExtReal s0 a r.val) :
    let lo : SCoord (JIdx n) (mBlock n) → ℤ := fun c => ⌊(M : ℝ) * (s0 c - ρ)⌋
    let hi : SCoord (JIdx n) (mBlock n) → ℤ := fun c => ⌈(M : ℝ) * (s0 c + ρ)⌉
    (∀ s : SCoord (JIdx n) (mBlock n) → ℤ, (∀ c, lo c ≤ s c ∧ s c ≤ hi c) →
      ∀ (a : JIdx n) (r : Fin (mBlock n a)), sExt M s a r.val < sExt M s a (r.val + 1)) ∧
    (∀ c, 0 ≤ lo c) ∧
    (∀ c, hi c ≤ M) ∧
    (∀ s : SCoord (JIdx n) (mBlock n) → ℤ, (∀ c, lo c ≤ s c ∧ s c ≤ hi c) →
      ‖(fun c => (s c : ℝ) / (M : ℝ)) - s0‖ ≤ 2 * ρ) := by
  intro lo hi
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have h1M : 1 / (M : ℝ) < ρ := lt_trans (div_lt_div_of_pos_right (by norm_num) hM_pos) hMρ
  have hreal : ∀ s : SCoord (JIdx n) (mBlock n) → ℤ, (∀ c, lo c ≤ s c ∧ s c ≤ hi c) →
      ‖(fun c => (s c : ℝ) / (M : ℝ)) - s0‖ ≤ 2 * ρ := by
    intro s hs
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro c
    have hs1 : (lo c : ℝ) ≤ (s c : ℝ) := by exact_mod_cast (hs c).1
    have hs2 : (s c : ℝ) ≤ (hi c : ℝ) := by exact_mod_cast (hs c).2
    have hlo_c : (M : ℝ) * (s0 c - ρ) - 1 < (lo c : ℝ) := by
      dsimp only [lo]; linarith [Int.sub_one_lt_floor ((M : ℝ) * (s0 c - ρ))]
    have hhi_c : (hi c : ℝ) < (M : ℝ) * (s0 c + ρ) + 1 := by
      dsimp only [hi]; linarith [Int.ceil_lt_add_one ((M : ℝ) * (s0 c + ρ))]
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
    constructor
    · have hdiv := div_le_div_of_nonneg_right
        (show (M : ℝ) * (s0 c - ρ) - 1 ≤ (s c : ℝ) by linarith) hM_pos.le
      rw [sub_div, mul_div_cancel_left₀ _ hM_pos.ne'] at hdiv; linarith
    · have hdiv := div_le_div_of_nonneg_right
        (show (s c : ℝ) ≤ (M : ℝ) * (s0 c + ρ) + 1 by linarith) hM_pos.le
      rw [add_div, mul_div_cancel_left₀ _ hM_pos.ne'] at hdiv; linarith
  refine ⟨?_, ?_, ?_, hreal⟩
  · intro s hs a r
    have hsExt_close : ∀ k, |(sExt M s a k : ℝ) / (M : ℝ) - sExtReal s0 a k| ≤ 2 * ρ := by
      intro k
      unfold sExt sExtReal
      split_ifs with h1 h2
      · simp; positivity
      · have hle := norm_le_pi_norm ((fun c => (s c : ℝ) / (M : ℝ)) - s0) ⟨a, ⟨k - 1, h2⟩⟩
        rw [Pi.sub_apply, Real.norm_eq_abs] at hle
        exact hle.trans (hreal s hs)
      · rw [Int.cast_natCast, div_self hM_pos.ne', sub_self, abs_zero]; positivity
    have hgap := hρ_gap a r
    have hL := abs_le.mp (hsExt_close r.val)
    have hR := abs_le.mp (hsExt_close (r.val + 1))
    have hreal_lt : (sExt M s a r.val : ℝ) / (M : ℝ) < (sExt M s a (r.val + 1) : ℝ) / (M : ℝ) := by
      linarith
    have hreal_lt2 : (sExt M s a r.val : ℝ) < (sExt M s a (r.val + 1) : ℝ) :=
      (div_lt_div_iff_of_pos_right hM_pos).mp hreal_lt
    exact_mod_cast hreal_lt2
  · intro ⟨a, r⟩
    have h0 : 0 < s0 ⟨a, r⟩ - ρ := by
      have hgap := hρ_gap a ⟨0, mBlock_pos hn a⟩
      have hmono : ∀ j : ℕ, 1 ≤ j → j ≤ r.val + 1 → sExtReal s0 a 1 ≤ sExtReal s0 a j := by
        intro j hge hle
        induction j with
        | zero => omega
        | succ j ih =>
          by_cases hj : j = 0
          · subst hj; exact le_rfl
          · exact (ih (by omega) (by omega)).trans (hs0_strict a ⟨j, by have := r.isLt; omega⟩).le
      have hge1 := hmono (r.val + 1) (by omega) le_rfl
      have hs_eq : sExtReal s0 a (r.val + 1) = s0 ⟨a, r⟩ := by simp [sExtReal, r.isLt]
      have hs0 : sExtReal s0 a 0 = 0 := by simp [sExtReal]
      linarith
    exact Int.floor_nonneg.mpr (mul_nonneg hM_pos.le h0.le)
  · intro ⟨a, r⟩
    have hlt1 : s0 ⟨a, r⟩ + ρ ≤ 1 := by
      have hma : 1 ≤ mBlock n a := mBlock_pos hn a
      have hgap := hρ_gap a ⟨mBlock n a - 1, by omega⟩
      have hmono : ∀ j : ℕ, r.val + 1 ≤ j → j ≤ mBlock n a - 1 →
          sExtReal s0 a (r.val + 1) ≤ sExtReal s0 a j := by
        intro j hge hle
        induction j with
        | zero => omega
        | succ j ih =>
          by_cases heq : r.val + 1 = j + 1
          · rw [heq]
          · exact (ih (by omega) (by omega)).trans (hs0_strict a ⟨j, by omega⟩).le
      have hle_last := hmono (mBlock n a - 1) (by have := r.isLt; omega) le_rfl
      have hs_eq : sExtReal s0 a (r.val + 1) = s0 ⟨a, r⟩ := by simp [sExtReal, r.isLt]
      have htop : sExtReal s0 a (mBlock n a) = 1 := by
        have hm0 : mBlock n a ≠ 0 := by omega
        simp [sExtReal, hm0]
      have hsub : mBlock n a - 1 + 1 = mBlock n a := by omega
      rw [hsub, htop] at hgap
      linarith
    exact Int.ceil_le.mpr (by rw [Int.cast_natCast]; nlinarith)

/-- Bijection between all bottom zero-simplices `allBot` and `Σ g ch, BoxZeros ch`. -/
private lemma allBot_card_eq_mul_sum_boxZeros {n M : ℕ} (hn : 2 ≤ n) (hM : 0 < M)
    (G0 f0 : (Coord (JIdx n) (mBlock n) → ℝ) → (Fin (2 * n - 1) → ℝ))
    (s0 : ZeroChoice n → SCoord (JIdx n) (mBlock n) → ℝ)
    {ρ cOut : ℝ} (hρ_pos : 0 < ρ) (hcOut_pos : 0 < cOut)
    (hρ_sep : ∀ ch₁ ch₂ : ZeroChoice n, ch₁ ≠ ch₂ → 8 * ρ ≤ ‖s0 ch₁ - s0 ch₂‖)
    (lo hi : ZeroChoice n → SCoord (JIdx n) (mBlock n) → ℤ)
    (hlo_def : ∀ ch c, lo ch c = ⌊(M : ℝ) * (s0 ch c - ρ)⌋)
    (hhi_def : ∀ ch c, hi ch c = ⌈(M : ℝ) * (s0 ch c + ρ)⌉)
    (hbox_strict : ∀ ch (s : SCoord (JIdx n) (mBlock n) → ℤ),
      (∀ c, lo ch c ≤ s c ∧ s c ≤ hi ch c) →
      ∀ (a : JIdx n) (r : Fin (mBlock n a)), sExt M s a r.val < sExt M s a (r.val + 1))
    (hbox_real : ∀ ch (s : SCoord (JIdx n) (mBlock n) → ℤ),
      (∀ c, lo ch c ≤ s c ∧ s c ≤ hi ch c) →
      ‖(fun c => (s c : ℝ) / (M : ℝ)) - s0 ch‖ ≤ 2 * ρ)
    (hf0_eq : ∀ g x, f0 (fun c => signVal (maskG n g c) * x c) = signVal g.eta • f0 x)
    (hf0_close_out : ∀ σ (s : SCoord (JIdx n) (mBlock n) → ℤ),
      (∀ (a : JIdx n) (r : Fin (mBlock n a)), sExt M s a r.val ≤ sExt M s a (r.val + 1)) →
      ‖f0 (gridPtVal M σ s) - G0 (gridPtVal M σ s)‖ < cOut / 4)
    (hG0_osc_out : ∀ σ (s₁ s₂ : SCoord (JIdx n) (mBlock n) → ℤ),
      (∀ (a : JIdx n) (r : Fin (mBlock n a)), sExt M s₁ a r.val ≤ sExt M s₁ a (r.val + 1)) →
      (∀ (a : JIdx n) (r : Fin (mBlock n a)), sExt M s₂ a r.val ≤ sExt M s₂ a (r.val + 1)) →
      (∀ c, |s₁ c - s₂ c| ≤ 1) →
      ‖G0 (gridPtVal M σ s₁) - G0 (gridPtVal M σ s₂)‖ < cOut / 4)
    (hcOut_le : ∀ y : HatY (JIdx n) (mBlock n),
      (¬ ∃ (g : SignGroup (BitIdx n)) (ch : ZeroChoice n),
        (∀ c, 0 < signVal (maskG n g c) * y.val c) ∧
        (∀ c : SCoord (JIdx n) (mBlock n),
          |sOfY n (fun c' => signVal (maskG n g c') * y.val c') c - s0 ch c| < ρ / 2)) →
      cOut ≤ ‖G0 y.val‖) :
    (Finset.univ.filter
      (fun s : (Coord (JIdx n) (mBlock n) → Bool) × (SCoord (JIdx n) (mBlock n) → Fin M) ×
          (Fin (2 * n - 1) ≃ SCoord (JIdx n) (mBlock n)) =>
        ValidKuhn M (fun c => (s.2.1 c : ℤ)) s.2.2 ∧
        HasZeroSimplex (fun t => f0 (gridPtVal M s.1 (kuhnVert (fun c => (s.2.1 c : ℤ)) s.2.2 t))))).card =
    Fintype.card (SignGroup (BitIdx n)) *
      ∑ ch : ZeroChoice n,
        (Finset.univ.filter (fun s : (SCoord (JIdx n) (mBlock n) → Fin M) ×
            (Fin (2 * n - 1) ≃ SCoord (JIdx n) (mBlock n)) =>
          (∀ c, lo ch c ≤ (s.1 c : ℤ) ∧ (s.1 c : ℤ) < hi ch c) ∧
          HasZeroSimplex (fun t => f0 (gridPtVal M (fun _ => false)
            (kuhnVert (fun c => (s.1 c : ℤ)) s.2 t))))).card := by
  let S := SCoord (JIdx n) (mBlock n)
  let D := 2 * n - 1
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  let BoxZeros : ZeroChoice n → Finset ((S → Fin M) × (Fin D ≃ S)) := fun ch =>
    Finset.univ.filter (fun s : (S → Fin M) × (Fin D ≃ S) =>
      (∀ c, lo ch c ≤ (s.1 c : ℤ) ∧ (s.1 c : ℤ) < hi ch c) ∧
      HasZeroSimplex (fun t => f0 (gridPtVal M (fun _ => false)
        (kuhnVert (fun c => (s.1 c : ℤ)) s.2 t))))
  let T := Σ (g : SignGroup (BitIdx n)) (ch : ZeroChoice n), ↥(BoxZeros ch)
  have hcardT : Fintype.card T =
      Fintype.card (SignGroup (BitIdx n)) * ∑ ch : ZeroChoice n, (BoxZeros ch).card := by
    simp [T, Fintype.card_sigma, Finset.mul_sum]
  rw [← hcardT, ← Finset.card_univ]
  symm
  refine Finset.card_bij (fun x _ => (maskG n x.1, x.2.2.val.1, x.2.2.val.2)) ?_ ?_ ?_
  · -- Maps into allBot
    rintro ⟨g, ch, ⟨⟨q, π⟩, hqπ⟩⟩ _
    simp only [BoxZeros, Finset.mem_filter, Finset.mem_univ, true_and] at hqπ
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro t a r
      refine (hbox_strict ch (kuhnVert (fun c => (q c : ℤ)) π t) (fun c => ?_) a r).le
      have := hqπ.1 c; simp only [kuhnVert]; split_ifs <;> omega
    · have hact : (fun t => f0 (gridPtVal M (maskG n g) (kuhnVert (fun c => (q c : ℤ)) π t))) =
          (fun t => signVal g.eta • f0 (gridPtVal M (fun _ => false)
            (kuhnVert (fun c => (q c : ℤ)) π t))) := by
        funext t
        have hgrid : gridPtVal M (maskG n g) (kuhnVert (fun c => (q c : ℤ)) π t) =
            fun c => signVal (maskG n g c) * gridPtVal M (fun _ => false)
              (kuhnVert (fun c => (q c : ℤ)) π t) c := by
          funext c; simp [gridPtVal, signVal_false]
        rw [hgrid, hf0_eq]
      rw [hact]
      cases hη : g.eta
      · simpa [signVal_false] using hqπ.2
      · simpa [signVal_true] using (hasZeroSimplex_neg _).mpr hqπ.2
  · -- Injective
    rintro ⟨g₁, ch₁, ⟨⟨q₁, π₁⟩, h₁⟩⟩ _ ⟨g₂, ch₂, ⟨⟨q₂, π₂⟩, h₂⟩⟩ _ heq
    have hmask_eq : maskG n g₁ = maskG n g₂ := congrArg Prod.fst heq
    have hq_eq : q₁ = q₂ := congrArg (fun x => x.2.1) heq
    have hπ_eq : π₁ = π₂ := congrArg (fun x => x.2.2) heq
    have hg_eq : g₁ = g₂ := by
      by_contra hne
      have hne1 : g₁⁻¹ * g₂ ≠ 1 := fun h => hne (inv_mul_eq_one.mp h)
      have hwt := maskG_weight hn (g₁⁻¹ * g₂) hne1
      have hall_f : ∀ c, maskG n (g₁⁻¹ * g₂) c = false := by
        intro c
        have hc := congrFun hmask_eq c
        have hinv : maskG n g₁⁻¹ c = maskG n g₁ c := by
          have h1 := maskG_mul n g₁⁻¹ g₁ c
          rw [inv_mul_cancel, maskG_one] at h1
          revert h1; cases maskG n g₁⁻¹ c <;> cases maskG n g₁ c <;> decide
        rw [maskG_mul, hinv, hc]; cases maskG n g₂ c <;> rfl
      have hempty : Finset.univ.filter (fun c => maskG n (g₁⁻¹ * g₂) c = true) = ∅ := by
        ext c; simp [hall_f c]
      rw [hempty, Finset.card_empty] at hwt; omega
    subst hg_eq; subst hq_eq; subst hπ_eq
    have hch_eq : ch₁ = ch₂ := by
      by_contra hne
      have hsep := hρ_sep ch₁ ch₂ hne
      have h1' := (Finset.mem_filter.mp h₁).2.1
      have h2' := (Finset.mem_filter.mp h₂).2.1
      have hd1 := hbox_real ch₁ (fun c => (q₁ c : ℤ)) (fun c => ⟨(h1' c).1, (h1' c).2.le⟩)
      have hd2 := hbox_real ch₂ (fun c => (q₁ c : ℤ)) (fun c => ⟨(h2' c).1, (h2' c).2.le⟩)
      have htri : ‖s0 ch₁ - s0 ch₂‖ ≤ ‖(fun c => ((q₁ c : ℤ) : ℝ) / (M : ℝ)) - s0 ch₁‖ +
          ‖(fun c => ((q₁ c : ℤ) : ℝ) / (M : ℝ)) - s0 ch₂‖ := by
        have : s0 ch₁ - s0 ch₂ =
            -((fun c => ((q₁ c : ℤ) : ℝ) / (M : ℝ)) - s0 ch₁) +
            ((fun c => ((q₁ c : ℤ) : ℝ) / (M : ℝ)) - s0 ch₂) := by abel
        rw [this]; exact (norm_add_le _ _).trans (by rw [norm_neg])
      linarith
    subst hch_eq; rfl
  · -- Surjective onto allBot!
    rintro ⟨σ, q, π⟩ hmem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    obtain ⟨hv, hzero⟩ := hmem
    let v0 : HatY (JIdx n) (mBlock n) :=
      ⟨gridPtVal M σ (kuhnVert (fun c => (q c : ℤ)) π 0),
       gridPtVal_mem_hatY hM (mBlock_pos hn) σ _ (hv 0)⟩
    have hv0_in_U : ∃ (g : SignGroup (BitIdx n)) (ch : ZeroChoice n),
        (∀ c, 0 < signVal (maskG n g c) * v0.val c) ∧
        (∀ c : S, |sOfY n (fun c' => signVal (maskG n g c') * v0.val c') c - s0 ch c| < ρ / 2) := by
      by_contra hnot
      have hcOut_v0 := hcOut_le v0 hnot
      apply not_hasZeroSimplex_of_close (fun _ => G0 v0.val)
        (fun t => f0 (gridPtVal M σ (kuhnVert (fun c => (q c : ℤ)) π t)))
        (δ := ‖G0 v0.val‖) (fun w _ hwsum => by rw [← Finset.sum_smul, hwsum, one_smul])
        (fun t => ?_) hzero
      have h1 : ‖f0 (gridPtVal M σ (kuhnVert (fun c => (q c : ℤ)) π t)) -
          G0 (gridPtVal M σ (kuhnVert (fun c => (q c : ℤ)) π t))‖ < cOut / 4 :=
        hf0_close_out σ _ (hv t)
      have h2 : ‖G0 (gridPtVal M σ (kuhnVert (fun c => (q c : ℤ)) π t)) - G0 v0.val‖ < cOut / 4 := by
        refine hG0_osc_out σ _ _ (hv t) (hv 0) fun c => ?_
        rw [abs_le]; simp only [kuhnVert]; split_ifs <;> constructor <;> omega
      have htri : ‖f0 (gridPtVal M σ (kuhnVert (fun c => (q c : ℤ)) π t)) - G0 v0.val‖ ≤
          ‖f0 (gridPtVal M σ (kuhnVert (fun c => (q c : ℤ)) π t)) -
            G0 (gridPtVal M σ (kuhnVert (fun c => (q c : ℤ)) π t))‖ +
          ‖G0 (gridPtVal M σ (kuhnVert (fun c => (q c : ℤ)) π t)) - G0 v0.val‖ := by
        have : f0 (gridPtVal M σ (kuhnVert (fun c => (q c : ℤ)) π t)) - G0 v0.val =
            (f0 (gridPtVal M σ (kuhnVert (fun c => (q c : ℤ)) π t)) -
              G0 (gridPtVal M σ (kuhnVert (fun c => (q c : ℤ)) π t))) +
            (G0 (gridPtVal M σ (kuhnVert (fun c => (q c : ℤ)) π t)) - G0 v0.val) := by abel
        rw [this]; exact norm_add_le _ _
      linarith
    rcases hv0_in_U with ⟨g, ch, hpos_c, hclose_s⟩
    have hk0 : kuhnVert (fun c => (q c : ℤ)) π 0 = (fun c => (q c : ℤ)) := by
      funext c; simp [kuhnVert]
    have hσ_eq : σ = maskG n g := by
      funext c
      have hc := hpos_c c
      dsimp only [v0] at hc
      rw [hk0] at hc
      simp only [gridPtVal] at hc
      have hy_nn : 0 ≤ yVal M (fun c => (q c : ℤ)) c := by
        have h0 := hv 0 c.1 c.2; rw [hk0] at h0; exact yVal_nonneg h0
      have hmul_pos : 0 < signVal (maskG n g c) * signVal (σ c) := by
        by_contra hle
        have hle' : signVal (maskG n g c) * signVal (σ c) ≤ 0 := not_lt.mp hle
        have : signVal (maskG n g c) * (signVal (σ c) * yVal M (fun c => (q c : ℤ)) c) ≤ 0 := by
          rw [← mul_assoc]; exact mul_nonpos_of_nonpos_of_nonneg hle' hy_nn
        linarith
      revert hmul_pos
      cases σ c <;> cases maskG n g c <;> norm_num [signVal]
    have hq_inBox : ∀ c : S, lo ch c ≤ (q c : ℤ) ∧ (q c : ℤ) < hi ch c := by
      intro c
      have hc := hclose_s c
      dsimp only [v0] at hc
      rw [hk0, hσ_eq] at hc
      have hgy : (fun c' => signVal (maskG n g c') * gridPtVal M (maskG n g) (fun c => (q c : ℤ)) c') =
          yReal (fun c' => ((q c' : ℤ) : ℝ) / (M : ℝ)) := by
        rw [← yVal_eq_yReal hM]
        funext c'
        simp only [gridPtVal, ← mul_assoc]
        have hsq : signVal (maskG n g c') * signVal (maskG n g c') = 1 := by
          cases maskG n g c' <;> simp [signVal]
        rw [hsq, one_mul]
      rw [hgy, sOfY_yReal] at hc
      have habs := abs_lt.mp hc
      have h1 : (lo ch c : ℝ) < ((q c : ℤ) : ℝ) := by
        have hfl : (lo ch c : ℝ) ≤ (M : ℝ) * (s0 ch c - ρ) := by
          rw [hlo_def ch c]; exact Int.floor_le _
        have hlt : (M : ℝ) * (s0 ch c - ρ / 2) < ((q c : ℤ) : ℝ) := by
          have := (lt_div_iff₀ hM_pos).mp (by linarith : s0 ch c - ρ / 2 < ((q c : ℤ) : ℝ) / (M : ℝ))
          linarith
        nlinarith
      have h2 : ((q c : ℤ) : ℝ) < (hi ch c : ℝ) := by
        have hcl : (M : ℝ) * (s0 ch c + ρ) ≤ (hi ch c : ℝ) := by
          rw [hhi_def ch c]; exact Int.le_ceil _
        have hlt : ((q c : ℤ) : ℝ) < (M : ℝ) * (s0 ch c + ρ / 2) := by
          have := (div_lt_iff₀ hM_pos).mp (by linarith : ((q c : ℤ) : ℝ) / (M : ℝ) < s0 ch c + ρ / 2)
          linarith
        nlinarith
      exact ⟨by exact_mod_cast h1.le, by exact_mod_cast h2⟩
    have hzero_pos : HasZeroSimplex (fun t => f0 (gridPtVal M (fun _ => false)
        (kuhnVert (fun c => (q c : ℤ)) π t))) := by
      rw [hσ_eq] at hzero
      have hact : (fun t => f0 (gridPtVal M (maskG n g) (kuhnVert (fun c => (q c : ℤ)) π t))) =
          (fun t => signVal g.eta • f0 (gridPtVal M (fun _ => false)
            (kuhnVert (fun c => (q c : ℤ)) π t))) := by
        funext t
        have hgrid : gridPtVal M (maskG n g) (kuhnVert (fun c => (q c : ℤ)) π t) =
            fun c => signVal (maskG n g c) * gridPtVal M (fun _ => false)
              (kuhnVert (fun c => (q c : ℤ)) π t) c := by
          funext c; simp [gridPtVal, signVal_false]
        rw [hgrid, hf0_eq]
      rw [hact] at hzero
      cases hη : g.eta
      · simpa [hη, signVal_false] using hzero
      · simpa [hη, signVal_true] using (hasZeroSimplex_neg _).mp (by simpa [hη, signVal_true] using hzero)
    refine ⟨⟨g, ch, ⟨(q, π), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq_inBox, hzero_pos⟩⟩⟩,
      Finset.mem_univ _, ?_⟩
    simp [hσ_eq]

/-- Bundled compactness and uniform-continuity scale parameters for the homotopy between `G0` and `Ftilde`. -/
private structure PolyMapScales (n : ℕ)
    (Ftilde : HatY (JIdx n) (mBlock n) → (Fin (2 * n - 1) → ℝ)) where
  G0 : (Coord (JIdx n) (mBlock n) → ℝ) → (Fin (2 * n - 1) → ℝ)
  CQ : ℝ
  s0 : ZeroChoice n → SCoord (JIdx n) (mBlock n) → ℝ
  L : ZeroChoice n → ((SCoord (JIdx n) (mBlock n) → ℝ) ≃ₗ[ℝ] (Fin (2 * n - 1) → ℝ))
  cL : ZeroChoice n → ℝ
  CL : ZeroChoice n → ℝ
  cL_min : ℝ
  CL_max : ℝ
  ρ : ℝ
  cF : ℝ
  cOut : ℝ
  ηF : ℝ
  ηG : ℝ
  M : ℕ
  hCQ : 0 ≤ CQ
  hG0_eq : ∀ (g : SignGroup (BitIdx n)) (x : Coord (JIdx n) (mBlock n) → ℝ),
    G0 (fun c => signVal (maskG n g c) * x c) = signVal g.eta • G0 x
  hs0_strict : ∀ ch, ∀ (a : JIdx n) (r : Fin (mBlock n a)),
    sExtReal (s0 ch) a r.val < sExtReal (s0 ch) a (r.val + 1)
  hG0_exp : ∀ ch h, G0 (yReal (s0 ch + h)) = L ch h + G0 (yLin h)
  hG0_quad : ∀ h, ‖G0 (yLin h)‖ ≤ CQ * ‖h‖ ^ 2
  hcL_pos : ∀ ch, 0 < cL ch
  hCL_pos : ∀ ch, 0 < CL ch
  hcL_min_le : ∀ ch, cL_min ≤ cL ch
  hCL_le_max : ∀ ch, CL ch ≤ CL_max
  hL_bnds : ∀ ch h, cL ch * ‖h‖ ≤ ‖L ch h‖ ∧ ‖L ch h‖ ≤ CL ch * ‖h‖
  hcL_min_pos : 0 < cL_min
  hCL_max_pos : 0 < CL_max
  hρ_pos : 0 < ρ
  hcF_pos : 0 < cF
  hcOut_pos : 0 < cOut
  hM_pos : 0 < M
  hρ_CQ : ∀ ch, CQ * (2 * ρ) ≤ cL ch / 4
  hρ_gap : ∀ ch (a : JIdx n) (r : Fin (mBlock n a)),
    8 * ρ ≤ sExtReal (s0 ch) a (r.val + 1) - sExtReal (s0 ch) a r.val
  hρ_sep : ∀ ch₁ ch₂, ch₁ ≠ ch₂ → 8 * ρ ≤ ‖s0 ch₁ - s0 ch₂‖
  hcF_le : ∀ y : HatY (JIdx n) (mBlock n), cF ≤ ‖Ftilde y‖
  hcOut_le : ∀ y : HatY (JIdx n) (mBlock n),
    (¬ ∃ (g : SignGroup (BitIdx n)) (ch : ZeroChoice n),
      (∀ c, 0 < signVal (maskG n g c) * y.val c) ∧
      (∀ c : SCoord (JIdx n) (mBlock n),
        |sOfY n (fun c' => signVal (maskG n g c') * y.val c') c - s0 ch c| < ρ / 2)) →
    cOut ≤ ‖G0 y.val‖
  hMρ : 4 / (M : ℝ) < ρ
  hMCL : CL_max / (M : ℝ) < cL_min * ρ / 16
  h2M_ηF : 2 / (M : ℝ) < ηF
  h2M_ηG : 2 / (M : ℝ) < ηG
  hηF : ∀ y₁ y₂ : HatY (JIdx n) (mBlock n), dist y₁ y₂ < ηF → ‖Ftilde y₁ - Ftilde y₂‖ < cF / 4
  hηG : ∀ y₁ y₂ : HatY (JIdx n) (mBlock n), dist y₁ y₂ < ηG →
    ‖G0 y₁.val - G0 y₂.val‖ < min (cOut / 4) (cL_min * ρ / 16)

private lemma exists_rho_param {n : ℕ}
    (s0 : ZeroChoice n → SCoord (JIdx n) (mBlock n) → ℝ)
    (cL : ZeroChoice n → ℝ) {CQ cL_min : ℝ}
    (hCQ : 0 ≤ CQ) (hcL_min_pos : 0 < cL_min) (hcL_min_le : ∀ ch, cL_min ≤ cL ch)
    (hs0_y : ∀ ch, yReal (s0 ch) = zeroPt ch)
    (hs0_strict : ∀ ch (a : JIdx n) (r : Fin (mBlock n a)),
      sExtReal (s0 ch) a r.val < sExtReal (s0 ch) a (r.val + 1)) :
    ∃ ρ : ℝ, 0 < ρ ∧
      (∀ ch, CQ * (2 * ρ) ≤ cL ch / 4) ∧
      (∀ ch (a : JIdx n) (r : Fin (mBlock n a)),
        8 * ρ ≤ sExtReal (s0 ch) a (r.val + 1) - sExtReal (s0 ch) a r.val) ∧
      (∀ ch₁ ch₂, ch₁ ≠ ch₂ → 8 * ρ ≤ ‖s0 ch₁ - s0 ch₂‖) := by
  have hgap_pos : ∀ ch : ZeroChoice n, ∀ c : Coord (JIdx n) (mBlock n),
      0 < (sExtReal (s0 ch) c.1 (c.2.val + 1) - sExtReal (s0 ch) c.1 c.2.val) / 8 := fun ch c =>
    div_pos (sub_pos.mpr (hs0_strict ch c.1 c.2)) (by norm_num)
  have hsep_pos : ∀ ch₁ ch₂ : ZeroChoice n, ch₁ ≠ ch₂ → 0 < ‖s0 ch₁ - s0 ch₂‖ / 8 := by
    intro ch₁ ch₂ hne
    refine div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr fun heq => hne ?_)) (by norm_num)
    exact zeroPt_injective (by rw [← hs0_y ch₁, ← hs0_y ch₂, heq])
  let pairSet : Finset (ZeroChoice n × ZeroChoice n) := Finset.univ.filter (fun p => p.1 ≠ p.2)
  let rhoSet : Finset ℝ :=
    insert (cL_min / (8 * (CQ + 1)))
      (((Finset.univ : Finset (ZeroChoice n × Coord (JIdx n) (mBlock n))).image
          (fun p => (sExtReal (s0 p.1) p.2.1 (p.2.2.val + 1) - sExtReal (s0 p.1) p.2.1 p.2.2.val) / 8)) ∪
       (pairSet.image (fun p => ‖s0 p.1 - s0 p.2‖ / 8)))
  refine ⟨rhoSet.min' (Finset.insert_nonempty _ _), ?_, ?_, ?_, ?_⟩
  · rw [Finset.lt_min'_iff]; intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr'
    · positivity
    · rcases Finset.mem_union.mp hr' with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨p, _, rfl⟩; exact hgap_pos p.1 p.2
      · rcases Finset.mem_image.mp h2 with ⟨p, hp, rfl⟩
        exact hsep_pos p.1 p.2 (Finset.mem_filter.mp hp).2
  · intro ch
    have h1 : rhoSet.min' (Finset.insert_nonempty _ _) ≤ cL_min / (8 * (CQ + 1)) :=
      Finset.min'_le _ _ (Finset.mem_insert_self _ _)
    have h2 : cL_min ≤ cL ch := hcL_min_le ch
    have h3 : CQ * (2 * rhoSet.min' (Finset.insert_nonempty _ _)) ≤ CQ * (2 * (cL_min / (8 * (CQ + 1)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by norm_num)) hCQ
    have h4 : CQ / (CQ + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have h5 : CQ * (2 * (cL_min / (8 * (CQ + 1)))) = (CQ / (CQ + 1)) * (cL_min / 4) := by
      field_simp [show CQ + 1 ≠ 0 by linarith]; ring
    nlinarith
  · intro ch a r
    have h1 : rhoSet.min' (Finset.insert_nonempty _ _) ≤
        (sExtReal (s0 ch) a (r.val + 1) - sExtReal (s0 ch) a r.val) / 8 :=
      Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨((ch, ⟨a, r⟩) : ZeroChoice n × Coord (JIdx n) (mBlock n)),
          Finset.mem_univ _, rfl⟩)))
    linarith
  · intro ch₁ ch₂ hne
    have h1 : rhoSet.min' (Finset.insert_nonempty _ _) ≤ ‖s0 ch₁ - s0 ch₂‖ / 8 :=
      Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(ch₁, ch₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, rfl⟩)))
    linarith

private lemma isOpen_U_piece {n : ℕ}
    (s0 : ZeroChoice n → SCoord (JIdx n) (mBlock n) → ℝ) (ρ : ℝ)
    (g : SignGroup (BitIdx n)) (ch : ZeroChoice n) :
    IsOpen {y : HatY (JIdx n) (mBlock n) |
      (∀ c, 0 < signVal (maskG n g c) * y.val c) ∧
      ∀ c : SCoord (JIdx n) (mBlock n),
        |sOfY n (fun c' => signVal (maskG n g c') * y.val c') c - s0 ch c| < ρ / 2} := by
  have hact_cont : Continuous (fun y : HatY (JIdx n) (mBlock n) =>
      fun c : Coord (JIdx n) (mBlock n) => signVal (maskG n g c) * y.val c) := by
    apply continuous_pi; intro c
    exact continuous_const.mul ((continuous_apply c).comp continuous_subtype_val)
  have h1 : IsOpen {y : HatY (JIdx n) (mBlock n) | ∀ c, 0 < signVal (maskG n g c) * y.val c} := by
    have : {y : HatY (JIdx n) (mBlock n) | ∀ c, 0 < signVal (maskG n g c) * y.val c} =
        ⋂ c : Coord (JIdx n) (mBlock n), {y | 0 < signVal (maskG n g c) * y.val c} := by
      ext y; simp
    rw [this]
    exact isOpen_iInter_of_finite fun c =>
      isOpen_lt continuous_const (continuous_const.mul ((continuous_apply c).comp continuous_subtype_val))
  have h2 : IsOpen {y : HatY (JIdx n) (mBlock n) |
      ∀ c : SCoord (JIdx n) (mBlock n),
        |sOfY n (fun c' => signVal (maskG n g c') * y.val c') c - s0 ch c| < ρ / 2} := by
    have : {y : HatY (JIdx n) (mBlock n) |
        ∀ c : SCoord (JIdx n) (mBlock n),
          |sOfY n (fun c' => signVal (maskG n g c') * y.val c') c - s0 ch c| < ρ / 2} =
        ⋂ c : SCoord (JIdx n) (mBlock n),
          {y | |sOfY n (fun c' => signVal (maskG n g c') * y.val c') c - s0 ch c| < ρ / 2} := by
      ext y; simp
    rw [this]
    exact isOpen_iInter_of_finite fun c =>
      isOpen_lt (continuous_abs.comp (((continuous_apply c).comp ((sOfY_continuous n).comp hact_cont)).sub continuous_const))
        continuous_const
  exact h1.inter h2

private lemma exists_cOut_param {n : ℕ} (hn : 2 ≤ n)
    (G0 : (Coord (JIdx n) (mBlock n) → ℝ) → (Fin (2 * n - 1) → ℝ))
    (s0 : ZeroChoice n → SCoord (JIdx n) (mBlock n) → ℝ)
    {ρ : ℝ} (hρ_pos : 0 < ρ)
    (hG0_cont : Continuous G0)
    (hs0_y : ∀ ch, yReal (s0 ch) = zeroPt ch)
    (hG0_complete : ∀ x : HatY (JIdx n) (mBlock n), G0 x.val = 0 →
      ∃ (g : SignGroup (BitIdx n)) (ch : ZeroChoice n),
        (fun c => signVal (maskG n g c) * x.val c) = zeroPt ch) :
    ∃ cOut > 0, ∀ y : HatY (JIdx n) (mBlock n),
      (¬ ∃ (g : SignGroup (BitIdx n)) (ch : ZeroChoice n),
        (∀ c, 0 < signVal (maskG n g c) * y.val c) ∧
        (∀ c : SCoord (JIdx n) (mBlock n),
          |sOfY n (fun c' => signVal (maskG n g c') * y.val c') c - s0 ch c| < ρ / 2)) →
      cOut ≤ ‖G0 y.val‖ := by
  have : CompactSpace (HatY (JIdx n) (mBlock n)) := hatY_compact
  let S := SCoord (JIdx n) (mBlock n)
  let U_piece : SignGroup (BitIdx n) → ZeroChoice n → Set (HatY (JIdx n) (mBlock n)) := fun g ch =>
    {y | (∀ c, 0 < signVal (maskG n g c) * y.val c) ∧
         ∀ c : S, |sOfY n (fun c' => signVal (maskG n g c') * y.val c') c - s0 ch c| < ρ / 2}
  have hU_open : ∀ g ch, IsOpen (U_piece g ch) := isOpen_U_piece s0 ρ
  let Uall : Set (HatY (JIdx n) (mBlock n)) :=
    ⋃ p : SignGroup (BitIdx n) × ZeroChoice n, U_piece p.1 p.2
  have hUall_open : IsOpen Uall := isOpen_iUnion fun p => hU_open p.1 p.2
  let Kout : Set (HatY (JIdx n) (mBlock n)) := Uallᶜ
  have hKout_compact : IsCompact Kout := hUall_open.isClosed_compl.isCompact
  have hKout_nozero : ∀ y ∈ Kout, G0 y.val ≠ 0 := by
    intro y hy hG0y
    obtain ⟨g, ch, hgx⟩ := hG0_complete y hG0y
    have hmem : y ∈ U_piece g ch := ⟨
      fun c => by rw [congrFun hgx c]; exact zeroPt_pos hn ch c,
      fun c => by rw [hgx, ← hs0_y ch, sOfY_yReal]; simp [hρ_pos]⟩
    exact hy (Set.mem_iUnion.mpr ⟨(g, ch), hmem⟩)
  have hKout_mem : ∀ y : HatY (JIdx n) (mBlock n),
      (¬ ∃ (g : SignGroup (BitIdx n)) (ch : ZeroChoice n),
        (∀ c, 0 < signVal (maskG n g c) * y.val c) ∧
        (∀ c : S, |sOfY n (fun c' => signVal (maskG n g c') * y.val c') c - s0 ch c| < ρ / 2)) →
      y ∈ Kout := fun y hnot hy => hnot (by rcases Set.mem_iUnion.mp hy with ⟨⟨g, ch⟩, h⟩; exact ⟨g, ch, h⟩)
  by_cases hne : Kout.Nonempty
  · obtain ⟨y0, hy0, hy0_min⟩ :=
      hKout_compact.exists_isMinOn hne (continuous_norm.comp (hG0_cont.comp continuous_subtype_val)).continuousOn
    exact ⟨‖G0 y0.val‖, norm_pos_iff.mpr (hKout_nozero y0 hy0), fun y hnot => hy0_min (hKout_mem y hnot)⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact ⟨1, zero_lt_one, fun y hnot => (hne ▸ hKout_mem y hnot).elim⟩

private lemma exists_polyMapScales (n : ℕ) (hn : 2 ≤ n)
    (Ftilde : HatY (JIdx n) (mBlock n) → (Fin (2 * n - 1) → ℝ))
    (hFcont : Continuous Ftilde)
    (hnozero : ∀ y : HatY (JIdx n) (mBlock n), Ftilde y ≠ 0) :
    Nonempty (PolyMapScales n Ftilde) := by
  let S := SCoord (JIdx n) (mBlock n)
  have : CompactSpace (HatY (JIdx n) (mBlock n)) := hatY_compact
  have hS_ne : Nonempty S := by
    have hcard : Fintype.card S = 2 * n - 1 := card_SCoord_eq hn
    exact Fintype.card_pos_iff.mp (by omega)
  obtain ⟨G0, CQ, hCQ, hG0_cont, hG0_eq, _hG0_zpt, hG0_complete, hG0_lin⟩ := polyMap_package hn
  choose s0 L hs0_y hs0_strict hG0_exp hG0_quad_ch using hG0_lin
  have hch_ne : Nonempty (ZeroChoice n) :=
    Fintype.card_pos_iff.mp (Odd.pos (odd_card_zeroChoice n))
  obtain ⟨ch₀⟩ := hch_ne
  have : Nonempty (ZeroChoice n) := ⟨ch₀⟩
  have hG0_quad : ∀ h, ‖G0 (yLin h)‖ ≤ CQ * ‖h‖ ^ 2 := hG0_quad_ch ch₀
  have hL_bnds_ex : ∀ ch : ZeroChoice n, ∃ cL CL, 0 < cL ∧ 0 < CL ∧
      (∀ h, cL * ‖h‖ ≤ ‖L ch h‖ ∧ ‖L ch h‖ ≤ CL * ‖h‖) :=
    fun ch => linearEquiv_norm_bounds (L ch)
  choose cL CL hcL_pos hCL_pos hL_bnds using hL_bnds_ex
  have ⟨cL_min, hcL_min_pos, hcL_min_le⟩ : ∃ m : ℝ, 0 < m ∧ ∀ ch, m ≤ cL ch := by
    refine ⟨(Finset.univ.image cL).min' (Finset.univ_nonempty.image cL), ?_, fun ch =>
      Finset.min'_le _ _ (Finset.mem_image_of_mem cL (Finset.mem_univ ch))⟩
    rw [Finset.lt_min'_iff]; rintro r hr; rcases Finset.mem_image.mp hr with ⟨ch, _, rfl⟩; exact hcL_pos ch
  have ⟨CL_max, hCL_max_pos, hCL_le_max⟩ : ∃ M0 : ℝ, 0 < M0 ∧ ∀ ch, CL ch ≤ M0 := by
    refine ⟨(Finset.univ.image CL).max' (Finset.univ_nonempty.image CL), ?_, fun ch =>
      Finset.le_max' _ _ (Finset.mem_image_of_mem CL (Finset.mem_univ ch))⟩
    exact lt_of_lt_of_le (hCL_pos ch₀) (Finset.le_max' _ _ (Finset.mem_image_of_mem CL (Finset.mem_univ ch₀)))
  obtain ⟨ρ, hρ_pos, hρ_CQ, hρ_gap, hρ_sep⟩ :=
    exists_rho_param s0 cL hCQ hcL_min_pos hcL_min_le hs0_y hs0_strict
  have ⟨cF, hcF_pos, hcF_le⟩ : ∃ cF > 0, ∀ y : HatY (JIdx n) (mBlock n), cF ≤ ‖Ftilde y‖ := by
    have hy₀_mem : ∀ a : JIdx n, ∑ r : Fin (mBlock n a), |zeroPt ch₀ ⟨a, r⟩| = 1 := fun a => by
      have h1 : ∀ r : Fin (mBlock n a), |zeroPt ch₀ ⟨a, r⟩| = zeroPt ch₀ ⟨a, r⟩ :=
        fun r => abs_of_pos (zeroPt_pos hn ch₀ ⟨a, r⟩)
      simp only [h1]; exact zeroPt_sum_one hn ch₀ a
    obtain ⟨yFmin, _, hyFmin⟩ :=
      isCompact_univ.exists_isMinOn ⟨⟨zeroPt ch₀, hy₀_mem⟩, trivial⟩ (continuous_norm.comp hFcont).continuousOn
    exact ⟨‖Ftilde yFmin‖, norm_pos_iff.mpr (hnozero yFmin), fun y => hyFmin trivial⟩
  obtain ⟨cOut, hcOut_pos, hcOut_le⟩ :=
    exists_cOut_param hn G0 s0 hρ_pos hG0_cont hs0_y hG0_complete
  have hF_uc : UniformContinuous Ftilde := CompactSpace.uniformContinuous_of_continuous hFcont
  have hG0_uc : UniformContinuous (fun y : HatY (JIdx n) (mBlock n) => G0 y.val) :=
    CompactSpace.uniformContinuous_of_continuous (hG0_cont.comp continuous_subtype_val)
  let δG : ℝ := min (cOut / 4) (cL_min * ρ / 16)
  have hδG_pos : 0 < δG := lt_min (by positivity) (by positivity)
  obtain ⟨ηF, hηF_pos, hηF⟩ := Metric.uniformContinuous_iff.mp hF_uc (cF / 4) (by positivity)
  obtain ⟨ηG, hηG_pos, hηG⟩ := Metric.uniformContinuous_iff.mp hG0_uc δG hδG_pos
  let Mbound : ℝ := max (max (4 / ρ) (16 * CL_max / (cL_min * ρ))) (max (2 / ηF) (2 / ηG))
  obtain ⟨M, hM_gt⟩ := exists_nat_gt (max 1 Mbound)
  have hM_pos_nat : 0 < M := by
    have : (1 : ℝ) < (M : ℝ) := lt_of_le_of_lt (le_max_left _ _) hM_gt
    exact_mod_cast (lt_trans zero_lt_one this)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos_nat
  have hM_gt_mb : Mbound < (M : ℝ) := lt_of_le_of_lt (le_max_right _ _) hM_gt
  have hMρ : 4 / (M : ℝ) < ρ := by
    have h1 : 4 / ρ < (M : ℝ) := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hM_gt_mb
    rw [div_lt_iff₀ hM_pos]; rw [div_lt_iff₀ hρ_pos] at h1; linarith
  have hMCL : CL_max / (M : ℝ) < cL_min * ρ / 16 := by
    have h1 : 16 * CL_max / (cL_min * ρ) < (M : ℝ) :=
      lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hM_gt_mb
    rw [div_lt_iff₀ (mul_pos hcL_min_pos hρ_pos)] at h1
    rw [div_lt_div_iff₀ hM_pos (by norm_num : (0 : ℝ) < 16)]; linarith
  have h2M_ηF : 2 / (M : ℝ) < ηF := by
    have h1 : 2 / ηF < (M : ℝ) := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hM_gt_mb
    rw [div_lt_iff₀ hM_pos]; rw [div_lt_iff₀ hηF_pos] at h1; linarith
  have h2M_ηG : 2 / (M : ℝ) < ηG := by
    have h1 : 2 / ηG < (M : ℝ) := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hM_gt_mb
    rw [div_lt_iff₀ hM_pos]; rw [div_lt_iff₀ hηG_pos] at h1; linarith
  exact ⟨{
    G0 := G0, CQ := CQ, s0 := s0, L := L, cL := cL, CL := CL,
    cL_min := cL_min, CL_max := CL_max, ρ := ρ, cF := cF, cOut := cOut,
    ηF := ηF, ηG := ηG, M := M,
    hCQ := hCQ, hG0_eq := hG0_eq, hs0_strict := hs0_strict,
    hG0_exp := hG0_exp, hG0_quad := hG0_quad,
    hcL_pos := hcL_pos, hCL_pos := hCL_pos,
    hcL_min_le := hcL_min_le, hCL_le_max := hCL_le_max, hL_bnds := hL_bnds,
    hcL_min_pos := hcL_min_pos, hCL_max_pos := hCL_max_pos,
    hρ_pos := hρ_pos, hcF_pos := hcF_pos, hcOut_pos := hcOut_pos, hM_pos := hM_pos_nat,
    hρ_CQ := hρ_CQ, hρ_gap := hρ_gap, hρ_sep := hρ_sep,
    hcF_le := hcF_le, hcOut_le := hcOut_le,
    hMρ := hMρ, hMCL := hMCL, h2M_ηF := h2M_ηF, h2M_ηG := h2M_ηG,
    hηF := fun y₁ y₂ hd => by simpa [dist_eq_norm] using hηF hd,
    hηG := fun y₁ y₂ hd => by simpa only [dist_eq_norm] using hηG hd
  }⟩

/-- Main sphere-product zero theorem on `HatY`: every continuous `(SignGroup, eta)`-equivariant
map `HatY → ℝ^{2n - 1}` has a zero! -/
private theorem hatY_zero_of_equivariant (n : ℕ) (hn : 2 ≤ n)
    (Ftilde : HatY (JIdx n) (mBlock n) → (Fin (2 * n - 1) → ℝ))
    (hFcont : Continuous Ftilde)
    (hFeq : ∀ (g : SignGroup (BitIdx n)) (y : HatY (JIdx n) (mBlock n)),
      Ftilde ⟨fun c => signVal (maskG n g c) * y.val c, fun a => by
        simpa [abs_mul, abs_signVal] using y.property a⟩ =
      signVal g.eta • Ftilde y) :
    ∃ y : HatY (JIdx n) (mBlock n), Ftilde y = 0 := by
  by_contra hnozero
  push Not at hnozero
  let S := SCoord (JIdx n) (mBlock n)
  let D := 2 * n - 1
  obtain ⟨ps⟩ := exists_polyMapScales n hn Ftilde hFcont hnozero
  have hM_pos : (0 : ℝ) < (ps.M : ℝ) := Nat.cast_pos.mpr ps.hM_pos
  let δG : ℝ := min (ps.cOut / 4) (ps.cL_min * ps.ρ / 16)
  have hδG_pos : 0 < δG := lt_min (div_pos ps.hcOut_pos (by norm_num))
    (div_pos (mul_pos ps.hcL_min_pos ps.hρ_pos) (by norm_num))
  -- Construct equivariant base map `base` and perturb via Lemma 4A!
  let base : Bool → (Coord (JIdx n) (mBlock n) → ℝ) → (Fin D → ℝ) := fun t x =>
    if t then
      if hx : ∀ a : JIdx n, ∑ r : Fin (mBlock n a), |x ⟨a, r⟩| = 1 then Ftilde ⟨x, hx⟩ else 0
    else ps.G0 x
  have hbase_eq : ∀ t g x, base t (fun c => signVal (maskG n g c) * x c) = signVal g.eta • base t x := by
    intro t g x
    cases t
    · exact ps.hG0_eq g x
    · have hiff : (∀ a : JIdx n, ∑ r : Fin (mBlock n a), |signVal (maskG n g ⟨a, r⟩) * x ⟨a, r⟩| = 1) ↔
          (∀ a : JIdx n, ∑ r : Fin (mBlock n a), |x ⟨a, r⟩| = 1) := by
        simp only [abs_mul, abs_signVal, one_mul]
      by_cases hx : ∀ a : JIdx n, ∑ r : Fin (mBlock n a), |x ⟨a, r⟩| = 1
      · have hxg := hiff.mpr hx
        dsimp only [base]; rw [if_pos rfl, if_pos rfl, dif_pos hxg, dif_pos hx]
        exact hFeq g ⟨x, hx⟩
      · have hxg : ¬ (∀ a : JIdx n, ∑ r : Fin (mBlock n a), |signVal (maskG n g ⟨a, r⟩) * x ⟨a, r⟩| = 1) :=
          fun h => hx (hiff.mp h)
        dsimp only [base]; rw [if_pos rfl, if_pos rfl, dif_neg hxg, dif_neg hx, smul_zero]
  let ε_glob : ℝ := min (ps.cF / 4) δG
  have hε_glob : 0 < ε_glob := lt_min (div_pos ps.hcF_pos (by norm_num)) hδG_pos
  obtain ⟨f, hf_eq, hf_close, hf_gp_prism, hf_gp_pos⟩ :=
    exists_equivariant_gp hn ps.hM_pos base hbase_eq hε_glob
  -- Top layer (t = true) has ZERO zero-simplices!
  have htop_empty : ∀ (σ : Coord (JIdx n) (mBlock n) → Bool) (q : S → Fin ps.M) (π : Fin D ≃ S),
      ValidKuhn ps.M (fun c => (q c : ℤ)) π →
      ¬ HasZeroSimplex (fun t => f true (gridPtVal ps.M σ (kuhnVert (fun c => (q c : ℤ)) π t))) := by
    intro σ q π hv
    let v0 : HatY (JIdx n) (mBlock n) :=
      ⟨gridPtVal ps.M σ (kuhnVert (fun c => (q c : ℤ)) π 0),
       gridPtVal_mem_hatY ps.hM_pos (mBlock_pos hn) σ _ (hv 0)⟩
    refine not_hasZeroSimplex_of_close (fun _ => Ftilde v0)
      (fun t => f true (gridPtVal ps.M σ (kuhnVert (fun c => (q c : ℤ)) π t)))
      (δ := ‖Ftilde v0‖) (fun w _ hwsum => by rw [← Finset.sum_smul, hwsum, one_smul]) fun t => ?_
    let vt : HatY (JIdx n) (mBlock n) :=
      ⟨gridPtVal ps.M σ (kuhnVert (fun c => (q c : ℤ)) π t),
       gridPtVal_mem_hatY ps.hM_pos (mBlock_pos hn) σ _ (hv t)⟩
    have h1 : ‖f true vt.val - Ftilde vt‖ < ps.cF / 4 := by
      have hcl := hf_close true σ (kuhnVert (fun c => (q c : ℤ)) π t) (hv t)
      have hb : base true vt.val = Ftilde vt := by
        dsimp only [base]; rw [if_pos rfl, dif_pos vt.property]
      rw [hb] at hcl
      exact lt_of_lt_of_le hcl (min_le_left _ _)
    have h2 : ‖Ftilde vt - Ftilde v0‖ < ps.cF / 4 := by
      have hd : dist vt v0 < ps.ηF := by
        change ‖vt.val - v0.val‖ < ps.ηF
        refine lt_of_le_of_lt (gridPtVal_dist_le ps.hM_pos σ _ _ fun c => ?_) ps.h2M_ηF
        rw [abs_le]; simp only [kuhnVert]; split_ifs <;> constructor <;> omega
      exact ps.hηF vt v0 hd
    have htri : ‖f true vt.val - Ftilde v0‖ ≤ ‖f true vt.val - Ftilde vt‖ + ‖Ftilde vt - Ftilde v0‖ := by
      have : f true vt.val - Ftilde v0 = (f true vt.val - Ftilde vt) + (Ftilde vt - Ftilde v0) := by abel
      rw [this]; exact norm_add_le _ _
    change ‖f true vt.val - Ftilde v0‖ < ‖Ftilde v0‖
    linarith [ps.hcF_le v0, ps.hcF_pos]
  -- Apply Theorem 2A (globalPrism_bottom_dvd)!
  have hdvd_allBot : 2 * Fintype.card (SignGroup (BitIdx n)) ∣
      (Finset.univ.filter
        (fun s : (Coord (JIdx n) (mBlock n) → Bool) × (S → Fin ps.M) × (Fin D ≃ S) =>
          ValidKuhn ps.M (fun c => (s.2.1 c : ℤ)) s.2.2 ∧
          HasZeroSimplex (fun t => f false (gridPtVal ps.M s.1 (kuhnVert (fun c => (s.2.1 c : ℤ)) s.2.2 t))))).card :=
    globalPrism_bottom_dvd (maskG n) (maskG_one n) (maskG_mul n) (maskG_weight hn)
      (fun g => g.eta) f hf_eq hf_gp_prism htop_empty
  -- Integer boxes and their bounds from box_bounds_of_gap!
  let lo : ZeroChoice n → S → ℤ := fun ch c => ⌊(ps.M : ℝ) * (ps.s0 ch c - ps.ρ)⌋
  let hi : ZeroChoice n → S → ℤ := fun ch c => ⌈(ps.M : ℝ) * (ps.s0 ch c + ps.ρ)⌉
  have hbox_all := fun ch => box_bounds_of_gap hn ps.hM_pos (ps.s0 ch) ps.hρ_pos ps.hMρ (ps.hs0_strict ch) (ps.hρ_gap ch)
  have hbox_strict : ∀ ch (s : S → ℤ), (∀ c, lo ch c ≤ s c ∧ s c ≤ hi ch c) →
      ∀ (a : JIdx n) (r : Fin (mBlock n a)), sExt ps.M s a r.val < sExt ps.M s a (r.val + 1) :=
    fun ch => (hbox_all ch).1
  have hlo0 : ∀ ch c, 0 ≤ lo ch c := fun ch => (hbox_all ch).2.1
  have hhiM : ∀ ch c, hi ch c ≤ ps.M := fun ch => (hbox_all ch).2.2.1
  have hbox_real : ∀ ch (s : S → ℤ), (∀ c, lo ch c ≤ s c ∧ s c ≤ hi ch c) →
      ‖(fun c => (s c : ℝ) / (ps.M : ℝ)) - ps.s0 ch‖ ≤ 2 * ps.ρ :=
    fun ch => (hbox_all ch).2.2.2
  let BoxZeros : ZeroChoice n → Finset ((S → Fin ps.M) × (Fin D ≃ S)) := fun ch =>
    Finset.univ.filter (fun s : (S → Fin ps.M) × (Fin D ≃ S) =>
      (∀ c, lo ch c ≤ (s.1 c : ℤ) ∧ (s.1 c : ℤ) < hi ch c) ∧
      HasZeroSimplex (fun t => f false (gridPtVal ps.M (fun _ => false)
        (kuhnVert (fun c => (s.1 c : ℤ)) s.2 t))))
  -- Each BoxZeros ch has ODD cardinality via localBox_odd_zeros!
  have hbox_odd : ∀ ch : ZeroChoice n, Odd (BoxZeros ch).card := by
    intro ch
    have hcL_ge := ps.hcL_min_le ch
    have hCL_le := ps.hCL_le_max ch
    have hρ_p := ps.hρ_pos
    refine localBox_odd_zeros hn ps.hM_pos ps.G0 (f false) (ps.s0 ch) (ps.L ch)
      (ps.hcL_pos ch) (ps.hCL_pos ch) ps.hCQ ps.hρ_pos (ps.hL_bnds ch) (ps.hG0_exp ch) ps.hG0_quad
      (ps.hρ_CQ ch) ps.hMρ ?_ (lo ch) (hi ch) (fun _ => rfl) (fun _ => rfl) (hlo0 ch) (hhiM ch) ?_ ?_ ?_
    · calc ps.CL ch / (ps.M : ℝ) ≤ ps.CL_max / (ps.M : ℝ) := div_le_div_of_nonneg_right hCL_le hM_pos.le
        _ < ps.cL_min * ps.ρ / 16 := ps.hMCL
        _ ≤ ps.cL ch * ps.ρ / 16 := by nlinarith
    · intro s hs
      have hcl := hf_close false (fun _ => false) s (fun a r => (hbox_strict ch s hs a r).le)
      have hle : ε_glob ≤ ps.cL ch * ps.ρ / 16 :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (by nlinarith))
      exact lt_of_lt_of_le hcl hle
    · intro s₁ s₂ hs₁ hs₂ hdiff
      let y₁ : HatY (JIdx n) (mBlock n) :=
        ⟨gridPtVal ps.M (fun _ => false) s₁,
         gridPtVal_mem_hatY ps.hM_pos (mBlock_pos hn) _ _ (fun a r => (hbox_strict ch s₁ hs₁ a r).le)⟩
      let y₂ : HatY (JIdx n) (mBlock n) :=
        ⟨gridPtVal ps.M (fun _ => false) s₂,
         gridPtVal_mem_hatY ps.hM_pos (mBlock_pos hn) _ _ (fun a r => (hbox_strict ch s₂ hs₂ a r).le)⟩
      have hd : dist y₁ y₂ < ps.ηG := lt_of_le_of_lt (gridPtVal_dist_le ps.hM_pos _ s₁ s₂ hdiff) ps.h2M_ηG
      exact lt_of_lt_of_le (ps.hηG y₁ y₂ hd) ((min_le_right _ _).trans (by nlinarith))
    · let Sfin := Finset.univ.filter (fun s : S → Fin (ps.M + 1) => ∀ c, lo ch c ≤ (s c : ℤ) ∧ (s c : ℤ) ≤ hi ch c)
      let toInt : (S → Fin (ps.M + 1)) → (S → ℤ) := fun s c => (s c : ℤ)
      have htoInt_inj : Function.Injective toInt := fun s₁ s₂ h => by
        funext c; apply Fin.ext; have := congrFun h c; simp [toInt] at this; exact this
      let Spos : Finset (S → ℤ) := Sfin.image toInt
      have hgp_int := hf_gp_pos Spos (fun s hs a r => by
        rcases Finset.mem_image.mp hs with ⟨sf, hsf, rfl⟩
        exact (hbox_strict ch (toInt sf) (Finset.mem_filter.mp hsf).2 a r).le)
      intro s hs hcard
      let e : ↥s → ↥(s.image toInt) := fun x => ⟨toInt x.val, Finset.mem_image_of_mem toInt x.property⟩
      have he_inj : Function.Injective e := fun x₁ x₂ h => Subtype.ext (htoInt_inj (congrArg Subtype.val h))
      have hli := hgp_int (s.image toInt) (Finset.image_subset_image hs) ((Finset.card_image_le).trans hcard)
      exact hli.comp e he_inj
  -- Bijection between allBot and Σ g ch, BoxZeros ch!
  have hallBot_card :
      (Finset.univ.filter
        (fun s : (Coord (JIdx n) (mBlock n) → Bool) × (S → Fin ps.M) × (Fin D ≃ S) =>
          ValidKuhn ps.M (fun c => (s.2.1 c : ℤ)) s.2.2 ∧
          HasZeroSimplex (fun t => f false (gridPtVal ps.M s.1 (kuhnVert (fun c => (s.2.1 c : ℤ)) s.2.2 t))))).card =
      Fintype.card (SignGroup (BitIdx n)) * ∑ ch : ZeroChoice n, (BoxZeros ch).card := by
    refine allBot_card_eq_mul_sum_boxZeros hn ps.hM_pos ps.G0 (f false) ps.s0 ps.hρ_pos ps.hcOut_pos ps.hρ_sep
      lo hi (fun _ _ => rfl) (fun _ _ => rfl) hbox_strict hbox_real (hf_eq false) ?_ ?_ ps.hcOut_le
    · intro σ s hs
      exact lt_of_lt_of_le (hf_close false σ s hs) ((min_le_right _ _).trans (min_le_left _ _))
    · intro σ s₁ s₂ hs₁ hs₂ hdiff
      let y₁ : HatY (JIdx n) (mBlock n) :=
        ⟨gridPtVal ps.M σ s₁, gridPtVal_mem_hatY ps.hM_pos (mBlock_pos hn) σ _ hs₁⟩
      let y₂ : HatY (JIdx n) (mBlock n) :=
        ⟨gridPtVal ps.M σ s₂, gridPtVal_mem_hatY ps.hM_pos (mBlock_pos hn) σ _ hs₂⟩
      have hd : dist y₁ y₂ < ps.ηG := lt_of_le_of_lt (gridPtVal_dist_le ps.hM_pos σ s₁ s₂ hdiff) ps.h2M_ηG
      exact lt_of_lt_of_le (ps.hηG y₁ y₂ hd) (min_le_left _ _)
  -- Sum of Odd (BoxZeros ch).card over Odd-cardinality ZeroChoice n is ODD!
  have hsum_odd : Odd (∑ ch : ZeroChoice n, (BoxZeros ch).card) := by
    have hmod2 : (∑ ch : ZeroChoice n, (BoxZeros ch).card) % 2 = 1 := by
      have h1 : (∑ ch : ZeroChoice n, (BoxZeros ch).card) % 2 =
          (∑ ch : ZeroChoice n, (BoxZeros ch).card % 2) % 2 := Finset.sum_nat_mod _ _ _
      have h2 : ∀ ch : ZeroChoice n, (BoxZeros ch).card % 2 = 1 :=
        fun ch => Nat.odd_iff.mp (hbox_odd ch)
      rw [h1]
      simp only [h2, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
      exact Nat.odd_iff.mp (odd_card_zeroChoice n)
    exact Nat.odd_iff.mpr hmod2
  -- Contradiction: 2 * |G| ∣ |G| * (odd number)!
  rw [hallBot_card] at hdvd_allBot
  have hGpos : 0 < Fintype.card (SignGroup (BitIdx n)) := Fintype.card_pos_iff.mpr ⟨1⟩
  have h2dvd : 2 ∣ ∑ ch : ZeroChoice n, (BoxZeros ch).card := by
    obtain ⟨m, hm⟩ := hdvd_allBot
    refine ⟨m, ?_⟩
    have : Fintype.card (SignGroup (BitIdx n)) * (∑ ch : ZeroChoice n, (BoxZeros ch).card) =
        Fintype.card (SignGroup (BitIdx n)) * (2 * m) := by linarith
    exact Nat.eq_of_mul_eq_mul_left hGpos this
  obtain ⟨r, hr⟩ := hsum_odd
  obtain ⟨m, hm⟩ := h2dvd
  omega

end FinalAssembly

end OMA.P_mo_499295_R2_H2

theorem OMA.solution : OMA.R_mo_499295_R2.H2 :=
  OMA.P_mo_499295_R2_H2.H2_of_hatY_zero OMA.P_mo_499295_R2_H2.hatY_zero_of_equivariant
