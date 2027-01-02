import OMAReductions.R_Erdos567_erdos_567_parts_iii_R1_H2_R1
import Mathlib

/-! Take `B = 512`. In a `C₄`-free graph, different vertices have disjoint sets of ordered pairs of
distinct neighbours, so at most half of the `N` vertices have degree at least `D = ⌊√(2N)⌋ + 2`.
Embed `H` greedily into the low-degree vertices, always removing a vertex of least degree `δ` inside
the current set, so `δ² ≤ 2 e`. When it is added back it has to avoid the images already used, the
host neighbours of the images of its neighbours (at most `δ D` of them) and the high-degree
vertices, which together do not exhaust the host. -/

open SimpleGraph Finset Function in
open scoped Classical in
theorem OMA.solution : OMA.R_Erdos567_erdos_567_parts_iii_R1_H2_R1.H1 := by
  refine ⟨512, by norm_num, fun n H hH V _ C hN hC => ?_⟩
  have hn := OMA.R_Erdos567_erdos_567_parts_iii_R1_H2_R1.vertices_twice H hH
  set P := univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)
  rcases n.eq_zero_or_pos with rfl | hn0
  · exact ⟨isEmptyElim, isEmptyElim, isEmptyElim⟩
  set N := Fintype.card V
  obtain ⟨D, hD1, hD2⟩ : ∃ D, 2 * N < (D - 1) * (D - 1) ∧ D * D ≤ 16 * N :=
    ⟨Nat.sqrt (2 * N) + 2, Nat.lt_succ_sqrt _,
      by nlinarith [Nat.sqrt_le (2 * N), Nat.sqrt_le_self (2 * N)]⟩
  set B := univ.filter (fun v => D ≤ C.degree v)
  have hB : 2 * B.card ≤ N := by
    have h1 : (B.biUnion fun v => (C.neighborFinset v).offDiag).card ≤ N * N :=
      (card_le_univ _).trans_eq (Fintype.card_prod _ _)
    rw [card_biUnion] at h1
    · have h2 := (card_nsmul_le_sum B (fun v => (C.neighborFinset v).offDiag.card) (2 * N)
        fun v hv => by
          have := (mem_filter.1 hv).2
          rw [offDiag_card, card_neighborFinset_eq_degree, ← Nat.mul_sub_one]
          exact hD1.le.trans (Nat.mul_le_mul (by omega) (by omega))).trans h1
      exact Nat.le_of_mul_le_mul_right (c := N) (by simp at h2; linarith) (by omega)
    · intro a _ b _ hab
      refine disjoint_left.2 fun p ha hb => ?_
      simp at ha hb
      obtain ⟨h1, h2, h3⟩ := ha
      refine hC ⟨![p.1, a, p.2, b], List.nodup_ofFn.1 ?_, h1.symm, h2, hb.2.1.symm, hb.1⟩
      simp [*, h1.ne', hb.1.ne', h2.ne, hb.2.1.ne']
  have key : ∀ δ, δ * δ ≤ 2 * P.card → 4 * (δ * D) ≤ N := fun δ hδ =>
    Nat.mul_self_le_mul_self_iff.1 <| by
      nlinarith [Nat.mul_le_mul hδ hD2, Nat.mul_le_mul_right N hN]
  obtain ⟨v0, -, hv0⟩ := exists_mem_notMem_of_card_lt_card (s := B) (t := univ)
    (by simp; omega)
  have claim : ∀ S : Finset (Fin n), ∃ g : Fin n → V, (∀ a, g a ∉ B) ∧
      Set.Pairwise ↑S fun a b => g a ≠ g b ∧ (H.Adj a b → ¬ C.Adj (g a) (g b)) := by
    refine Finset.strongInduction fun S ih => ?_
    rcases S.eq_empty_or_nonempty with rfl | hS
    · exact ⟨fun _ => v0, fun _ => hv0, by simp⟩
    obtain ⟨u, hu, hmin⟩ := S.exists_min_image (fun u => (S.filter (H.Adj u)).card) hS
    obtain ⟨g, hg, hp⟩ := ih _ (erase_ssubset hu)
    set T := S.filter (H.Adj u)
    have hδ : T.card * T.card ≤ 2 * P.card := calc
      _ ≤ S.card * T.card := Nat.mul_le_mul_right _ (card_filter_le _ _)
      _ ≤ ∑ w ∈ S, (S.filter (H.Adj w)).card := card_nsmul_le_sum _ _ _ hmin
      _ = ((S ×ˢ S).filter fun p => H.Adj p.1 p.2).card := by
          simp only [card_filter, sum_product]
      _ ≤ (P ∪ P.image Prod.swap).card := card_le_card fun p hp => by
          have h := (mem_filter.1 hp).2
          simpa [P, h, h.symm, Prod.swap_eq_iff_eq_swap] using h.ne.lt_or_gt
      _ ≤ 2 * P.card := (card_union_le _ _).trans
          (by linarith [card_image_le (s := P) (f := Prod.swap)])
    obtain ⟨y, -, hy⟩ := exists_mem_notMem_of_card_lt_card
      (s := (S.erase u).image g ∪ T.biUnion (fun w => C.neighborFinset (g w)) ∪ B) (t := univ) (by
        refine ((card_union_le _ _).trans
          (Nat.add_le_add_right (card_union_le _ _) _)).trans_lt ?_
        have h1 : ((S.erase u).image g).card ≤ n := card_image_le.trans (card_finset_fin_le _)
        have h2 := card_biUnion_le_card_mul T (fun w => C.neighborFinset (g w)) D
          fun w _ => by simp [B] at hg; exact (hg w).le
        have := key _ hδ
        rw [card_univ]
        omega)
    simp only [mem_union, not_or] at hy
    obtain ⟨⟨hy1, hy2⟩, hy3⟩ := hy
    refine ⟨update g u y, (forall_update_iff g fun _ v => v ∉ B).2 ⟨hy3, fun a _ => hg a⟩, ?_⟩
    have e : ∀ a ∈ S.erase u, update g u y a = g a := fun a ha =>
      update_of_ne (ne_of_mem_erase ha) _ _
    rw [← insert_erase hu, coe_insert, Set.pairwise_insert]
    refine ⟨fun a ha b hb h => ?_, fun b hb _ => ?_⟩
    · simp only [e a ha, e b hb]
      exact hp ha hb h
    · have h1 : g b ≠ y := fun h => hy1 (h ▸ mem_image_of_mem g hb)
      have h2 : H.Adj u b → ¬ C.Adj (g b) y := fun h c =>
        hy2 (mem_biUnion.2 ⟨b, mem_filter.2 ⟨mem_of_mem_erase hb, h⟩,
          by simpa⟩)
      rw [update_self, e b hb]
      exact ⟨⟨h1.symm, fun h c => h2 h c.symm⟩, h1, fun h => h2 h.symm⟩
  obtain ⟨g, -, hp⟩ := claim univ
  exact ⟨g, fun a b h => by_contra fun c => (hp (mem_univ a) (mem_univ b) c).1 h,
    fun u v h => (hp (mem_univ u) (mem_univ v) h.ne).2 h⟩
