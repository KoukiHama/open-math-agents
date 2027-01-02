import OMAReductions.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R1_H4_R1_H1_R1_H2_R1_H1_R1

open Finset
open OMA.S_opg_limiting_subsequence_sums_in_z_n_x_z_n
open OMA.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R1 (mem_subseqSums)

theorem OMA.solution : OMA.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
  unfold OMA.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1
  intro n l a h0 s
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h : ((∅ : Finset (Fin l)).powerset.image fun I => ∑ i ∈ I, a i) = {0} := by
      simp
    simp [h]
  | insert x s hx ih =>
    let S := s.powerset.image fun I => ∑ i ∈ I, a i
    let T := (insert x s).powerset.image fun I => ∑ i ∈ I, a i
    have hS0 : (0 : ZMod n × ZMod n) ∈ S := by
      refine mem_image.mpr ⟨∅, empty_mem_powerset _, ?_⟩
      simp
    have hST : S ⊆ T := by
      intro g hg
      obtain ⟨I, hI, rfl⟩ := mem_image.mp hg
      refine mem_image.mpr ⟨I, mem_powerset.mpr ((mem_powerset.mp hI).trans (subset_insert _ _)), rfl⟩
    have hshift : S.image (fun g => g + a x) ⊆ T := by
      intro g hg
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hg
      obtain ⟨I, hI, rfl⟩ := mem_image.mp hu
      have hxI : x ∉ I := fun h => hx ((mem_powerset.mp hI) h)
      refine mem_image.mpr ⟨insert x I, mem_powerset.mpr (insert_subset_insert _ (mem_powerset.mp hI)), ?_⟩
      rw [sum_insert hxI, add_comm]
    by_cases hcont : S.image (fun g => g + a x) ⊆ S
    · have hcard : (S.image (fun g => g + a x)).card = S.card :=
        card_image_of_injective _ (add_left_injective (a x))
      have heq : S.image (fun g => g + a x) = S :=
        eq_of_subset_of_card_le hcont (by omega)
      have hgx : a x ∈ S := by
        have : (0 : ZMod n × ZMod n) + a x ∈ S.image (fun g => g + a x) :=
          mem_image.mpr ⟨0, hS0, rfl⟩
        simpa [heq] using this
      have hneg : -(a x) ∈ S := by
        have : (0 : ZMod n × ZMod n) ∈ S.image (fun g => g + a x) := by
          simpa [heq] using hS0
        obtain ⟨u, hu, hsum⟩ := mem_image.mp this
        have : u = -(a x) := by
          rw [eq_neg_iff_add_eq_zero]
          exact hsum
        simpa [this] using hu
      obtain ⟨J, hJ, hJsum⟩ := mem_image.mp hneg
      have hxJ : x ∉ J := fun h => hx ((mem_powerset.mp hJ) h)
      have hzero : (0 : ZMod n × ZMod n) ∈ subseqSums a := by
        rw [mem_subseqSums]
        refine ⟨insert x J, insert_nonempty _ _, ?_⟩
        rw [sum_insert hxJ, hJsum, add_neg_cancel]
      exact (h0 hzero).elim
    · have hnot : ¬ T ⊆ S := by
        intro hTS
        exact hcont (hshift.trans hTS)
      have hstrict : S ⊂ T := ⟨hST, fun hTS => hnot hTS⟩
      have hlt : S.card < T.card := card_lt_card hstrict
      have : s.card + 1 ≤ S.card := ih
      have hcardins : (insert x s).card = s.card + 1 := card_insert_of_notMem hx
      change (insert x s).card + 1 ≤ T.card
      omega
