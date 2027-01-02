import OMAReductions.R_erdos_132_R1_H2_R2

-- Step erdos-132.R1.H2.R2.H1: hypothesis H1 of reduction erdos-132.R1.H2.R2
-- Credit: @Pampasgras
-- Route: peel the two ends of each collinear sample (cut down to B) L times.
-- Apart from at most 2*L exceptional points per sample, a point sees from
-- any q at least L distinct larger distances. Call a distance d good if every
-- point of B at distance d from a point of A is exceptional. The largest bad
-- distance would have L larger good ones, so there are at least L good ones:
-- they form T. A circle meets a collinear sample at most twice, which bounds
-- the pairs with an endpoint in the core.

section
open Finset
open scoped Classical

/-- Peeling the two ends `L` times: outside a set of at most `2 * L` points,
every point of a collinear sample sees, from any `y`, at least `L` distinct
larger distances to points of the sample. -/
lemma deep_points (L : ℕ) {S : Finset (EuclideanSpace ℝ (Fin 2))} (hS : Collinear ℝ {z | z ∈ S}) :
    ∃ E : Finset _, E.card ≤ 2 * L ∧
      ∀ x ∈ S, x ∉ E → ∀ y, L ≤ ((S.image (dist · y)).filter (dist x y < ·)).card := by
  induction L with
  | zero => exact ⟨∅, by simp, by simp⟩
  | succ L ih =>
    obtain ⟨E, hEc, hE⟩ := ih
    rcases (S \ E).eq_empty_or_nonempty with h0 | hne
    · exact ⟨E, by omega, fun x hx hxE => absurd (sdiff_eq_empty_iff_subset.1 h0 hx) hxE⟩
    obtain ⟨⟨a, b⟩, hab, hmax⟩ := exists_max_image _ (fun p => dist p.1 p.2) (hne.product hne)
    rw [mem_product] at hab
    refine ⟨insert a (insert b E), (card_insert_le _ _).trans
      (by have := card_insert_le b E; omega), fun x hx hxE y => ?_⟩
    simp at hxE
    obtain ⟨z, hz, hlt⟩ : ∃ z ∈ S \ E, dist x y < dist z y := by
      have hx' := mem_sdiff.2 ⟨hx, hxE.2.2⟩
      rcases (hS.subset (by
          simp [Set.insert_subset_iff, (mem_sdiff.1 hab.1).1, (mem_sdiff.1 hab.2).1, hx]) :
            Collinear ℝ {a, x, b}).wbtw_or_wbtw_or_wbtw with h | h | h
      · rcases lt_max_iff.1 (Sbtw.dist_lt_max_dist y ⟨h, hxE.1, hxE.2.1⟩) with h1 | h1
        exacts [⟨a, hab.1, h1⟩, ⟨b, hab.2, h1⟩]
      all_goals
        linarith [h.dist_add_dist, hmax (x, a) (mem_product.2 ⟨hx', hab.1⟩),
          hmax (b, x) (mem_product.2 ⟨hab.2, hx'⟩), dist_pos.2 hxE.1, dist_pos.2 hxE.2.1,
          dist_comm a b, dist_comm a x]
    obtain ⟨hzS, hzE⟩ := mem_sdiff.1 hz
    exact (hE z hzS hzE y).trans_lt (card_lt_card ((ssubset_iff_of_subset
      (monotone_filter_right _ fun _ _ => hlt.trans)).2
        ⟨_, mem_filter.2 ⟨mem_image_of_mem _ hzS, hlt⟩, by simp⟩))

theorem OMA.solution : OMA.R_erdos_132_R1_H2_R2.H1 := by
  intro A B C hBA _hC hcov hcol L hL
  choose! EL hELc hELdeep using fun l (hl : l ∈ C) =>
    deep_points L (S := l ∩ B) ((hcol l hl).subset fun _ h => (mem_inter.1 h).1)
  obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq (n := L)
    (s := (A.offDiag.image (fun p => dist p.1 p.2)).filter
      fun d => ∀ p ∈ B, ∀ q ∈ A, dist p q = d → p ∈ C.biUnion EL) (by
    by_contra! h
    obtain ⟨d, hd, hmax⟩ := exists_max_image _ id (sdiff_nonempty_of_card_lt_card (h.trans_le hL))
    obtain ⟨hdD, hbad⟩ := mem_sdiff.1 hd
    refine hbad (mem_filter.2 ⟨hdD, fun p hpB q hqA hpd => ?_⟩)
    obtain ⟨l, hl, hpl⟩ := mem_biUnion.1 (hcov hpB)
    by_contra hpE
    refine h.not_ge ((hELdeep l hl p (mem_inter.2 ⟨hpl, hpB⟩)
      (fun h => hpE (mem_biUnion.2 ⟨l, hl, h⟩)) q).trans (card_le_card fun r hr => ?_))
    obtain ⟨hr, hdr⟩ := mem_filter.1 hr
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hr
    by_contra hzG
    refine (hmax _ (mem_sdiff.2 ⟨mem_image.2 ⟨(z, q), mem_offDiag.2
      ⟨hBA (mem_inter.1 hz).2, hqA, fun h => ?_⟩, rfl⟩, hzG⟩)).not_gt (hpd ▸ hdr)
    exact (hdr.trans_eq (by simp [show z = q from h])).not_ge dist_nonneg)
  refine ⟨T, hT.trans (filter_subset _ _), hTc, fun d hd => ?_⟩
  have pairs (U : Finset (EuclideanSpace ℝ (Fin 2))) :
      ((U ×ˢ B).filter (fun p => dist p.1 p.2 = d)).card ≤ U.card * (C.card * 2) := by
    rw [card_filter, sum_product]
    refine sum_le_card_nsmul _ _ _ fun u _ => ?_
    rw [← card_filter]
    refine (card_le_card ((filter_subset_filter _ hcov).trans_eq (filter_biUnion ..))).trans
      (card_biUnion_le_card_mul _ _ _ fun l hl => ?_)
    by_contra! hgt
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := two_lt_card.1 hgt
    simp at ha hb hc
    have : EuclideanGeometry.Cospherical {a, b, c} :=
      ⟨u, d, by simp [dist_comm _ u, ha.2, hb.2, hc.2]⟩
    exact affineIndependent_iff_not_collinear_set.1 (this.affineIndependent_of_ne hab hac hbc)
      ((hcol l hl).subset (by simp [Set.insert_subset_iff, ha.1, hb.1, hc.1]))
  have hcover : A.offDiag.filter (fun p => dist p.1 p.2 = d) ⊆
      ((C.biUnion EL ∪ A \ B) ×ˢ B).filter (fun p => dist p.1 p.2 = d) ∪
        (((A \ B) ×ˢ B).filter (fun p => dist p.1 p.2 = d)).image Prod.swap ∪
        (A \ B).offDiag.filter (fun p => dist p.1 p.2 = d) := by
    rintro ⟨x, y⟩ hp
    obtain ⟨hpo, hpd⟩ := mem_filter.1 hp
    obtain ⟨h1, h2, hne⟩ := mem_offDiag.1 hpo
    have := fun h => (mem_filter.1 (hT hd)).2 x h y h2 hpd
    by_cases hb1 : x ∈ B <;> by_cases hb2 : y ∈ B <;> simp_all [dist_comm]
  have h1 := (card_le_card hcover).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  have h2 := Nat.mul_le_mul_right (C.card * 2) ((card_union_le (C.biUnion EL) (A \ B)).trans
    (Nat.add_le_add_right (card_biUnion_le_card_mul _ _ _ hELc) _))
  have h3 := (card_image_le (f := Prod.swap)).trans (pairs (A \ B))
  linarith [pairs (C.biUnion EL ∪ A \ B)]

end
