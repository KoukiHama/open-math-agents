import OMAReductions.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R1_H4_R1_H1_R1_H2_R1_H1_R1

open Finset

theorem OMA.solution : OMA.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
  unfold OMA.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2
  intro n l a s t
  classical
  induction t using Finset.induction_on with
  | empty =>
    intro _ _
    simp
  | insert x t hx ih =>
    intro hdisj hcond
    have hxs : x ∉ s := fun h => (disjoint_left.mp hdisj) h (mem_insert_self x t)
    have hdisj' : Disjoint s t := hdisj.mono_right (subset_insert x t)
    have hcond' : ∀ p ⊆ s, ∀ q ⊆ s, ∀ r ⊆ t, r.Nonempty →
        (∑ i ∈ p, a i) + (∑ i ∈ r, a i) ≠ ∑ i ∈ q, a i := by
      intro p hp q hq r hr hrn
      exact hcond p hp q hq r (hr.trans (subset_insert x t)) hrn
    have ih' := ih hdisj' hcond'
    let A := s.powerset.image fun I => ∑ i ∈ I, a i
    let U := (s ∪ t).powerset.image fun I => ∑ i ∈ I, a i
    let V := (s ∪ insert x t).powerset.image fun I => ∑ i ∈ I, a i
    let g : ZMod n × ZMod n := (∑ i ∈ insert x t, a i)
    have hUV : U ⊆ V := by
      intro z hz
      obtain ⟨I, hI, rfl⟩ := mem_image.mp hz
      refine mem_image.mpr ⟨I, mem_powerset.mpr ((mem_powerset.mp hI).trans (union_subset subset_union_left ((subset_insert x t).trans subset_union_right))), rfl⟩
    have hshift : A.image (fun z => z + g) ⊆ V := by
      intro z hz
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hz
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hu
      have hp' : p ⊆ s := mem_powerset.mp hp
      have hdis : Disjoint p (insert x t) := disjoint_left.mpr (fun y hy hy2 => (disjoint_left.mp hdisj) (hp' hy) hy2)
      refine mem_image.mpr ⟨p ∪ insert x t, mem_powerset.mpr (union_subset (hp'.trans subset_union_left) subset_union_right), ?_⟩
      rw [sum_union hdis]
    have hsep : Disjoint U (A.image fun z => z + g) := by
      refine disjoint_left.mpr ?_
      intro z hzU hzA
      obtain ⟨I, hI, hIz⟩ := mem_image.mp hzU
      obtain ⟨u, hu, huz⟩ := mem_image.mp hzA
      obtain ⟨p, hp, hpu⟩ := mem_image.mp hu
      have hI' : I ⊆ s ∪ t := mem_powerset.mp hI
      have hp' : p ⊆ s := mem_powerset.mp hp
      let r := insert x t \ I
      have hrsub : r ⊆ insert x t := sdiff_subset
      have hxr : x ∈ r := by
        refine mem_sdiff.mpr ⟨mem_insert_self x t, ?_⟩
        intro hxI
        have : x ∈ s ∪ t := hI' hxI
        rcases mem_union.mp this with hs | ht
        · exact hxs hs
        · exact hx ht
      have hrn : r.Nonempty := ⟨x, hxr⟩
      let q := I ∩ s
      have hq : q ⊆ s := inter_subset_right
      have hsumI : (∑ i ∈ I, a i) = (∑ i ∈ q, a i) + (∑ i ∈ I ∩ t, a i) := by
        have hsplit : I = q ∪ (I ∩ t) := by
          ext y
          constructor
          · intro hy
            have hy' := hI' hy
            rcases mem_union.mp hy' with hs | ht
            · exact mem_union.mpr (Or.inl (mem_inter.mpr ⟨hy, hs⟩))
            · exact mem_union.mpr (Or.inr (mem_inter.mpr ⟨hy, ht⟩))
          · intro hy
            rcases mem_union.mp hy with h | h
            · exact (mem_inter.mp h).1
            · exact (mem_inter.mp h).1
        have hdis : Disjoint q (I ∩ t) := disjoint_left.mpr (fun y hy hy2 =>
          (disjoint_left.mp hdisj') (mem_inter.mp hy).2 (inter_subset_right hy2))
        nth_rw 1 [hsplit]
        rw [sum_union hdis]
      have hr_eq : r = insert x (t \ I) := by
        ext y
        constructor
        · intro hy
          have hy' := mem_sdiff.mp hy
          rcases mem_insert.mp hy'.1 with rfl | hyt
          · exact mem_insert_self _ _
          · exact mem_insert_of_mem (mem_sdiff.mpr ⟨hyt, hy'.2⟩)
        · intro hy
          rcases mem_insert.mp hy with rfl | hy2
          · exact hxr
          · have hy2' := mem_sdiff.mp hy2
            exact mem_sdiff.mpr ⟨mem_insert_of_mem hy2'.1, hy2'.2⟩
      have hsum_r : (∑ i ∈ r, a i) + (∑ i ∈ I ∩ t, a i) = ∑ i ∈ insert x t, a i := by
        have hIt : I ∩ t = t ∩ I := inter_comm _ _
        have hunion : (t \ I) ∪ (t ∩ I) = t := sdiff_union_inter t I
        have hdis : Disjoint (t \ I) (t ∩ I) := disjoint_sdiff_inter t I
        have hx_tI : x ∉ t \ I := fun h => hx (sdiff_subset h)
        rw [hr_eq, sum_insert hx_tI, hIt]
        have : (∑ i ∈ t \ I, a i) + (∑ i ∈ t ∩ I, a i) = ∑ i ∈ t, a i := by
          rw [← sum_union hdis, hunion]
        rw [sum_insert hx]
        -- g = sum insert x t = a x + sum t
        calc a x + ∑ i ∈ t \ I, a i + ∑ i ∈ t ∩ I, a i
            = a x + ((∑ i ∈ t \ I, a i) + ∑ i ∈ t ∩ I, a i) := by abel
          _ = a x + ∑ i ∈ t, a i := by rw [this]
      have heq : (∑ i ∈ p, a i) + (∑ i ∈ r, a i) = ∑ i ∈ q, a i := by
        have hz1 : z = (∑ i ∈ I, a i) := hIz.symm
        have hz2 : z = (∑ i ∈ p, a i) + g := by
          calc z = u + g := huz.symm
            _ = (∑ i ∈ p, a i) + g := by rw [hpu]
        have : (∑ i ∈ q, a i) + (∑ i ∈ I ∩ t, a i) = (∑ i ∈ p, a i) + g := by
          rw [← hsumI, ← hz1, hz2]
        have hg : g = ∑ i ∈ insert x t, a i := rfl
        have hkey : (∑ i ∈ p, a i) + (∑ i ∈ r, a i) + (∑ i ∈ I ∩ t, a i)
            = (∑ i ∈ q, a i) + (∑ i ∈ I ∩ t, a i) := by
          calc (∑ i ∈ p, a i) + (∑ i ∈ r, a i) + (∑ i ∈ I ∩ t, a i)
              = (∑ i ∈ p, a i) + ((∑ i ∈ r, a i) + (∑ i ∈ I ∩ t, a i)) := by abel
            _ = (∑ i ∈ p, a i) + g := by rw [hsum_r]
            _ = (∑ i ∈ q, a i) + (∑ i ∈ I ∩ t, a i) := this.symm
        exact add_right_cancel hkey
      exact hcond p hp' q hq r hrsub hrn heq
    have hcardA : (A.image fun z => z + g).card = A.card :=
      card_image_of_injective _ (add_left_injective g)
    have hunion : U ∪ A.image (fun z => z + g) ⊆ V := union_subset hUV hshift
    have hcards := card_le_card hunion
    rw [card_union_of_disjoint hsep, hcardA] at hcards
    have hcardins : (insert x t).card = t.card + 1 := card_insert_of_notMem hx
    change ((insert x t).card + 1) * A.card ≤ V.card
    have : (t.card + 1) * A.card ≤ U.card := ih'
    rw [hcardins]
    nlinarith
