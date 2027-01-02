import OMAStatements.S_arxiv_2607_14837_c2
import Mathlib

section

open OMA.S_arxiv_2607_14837_c2

def emap (k : ℕ) : Option (Fin k ⊕ Fin k) → Sym2 (Fin (k + 2))
  | none => s(0, 1)
  | some (.inl a) => s(0, a.succ.succ)
  | some (.inr a) => s(1, a.succ.succ)

theorem emap_prop (k : ℕ) (i j) : emap k i ∈ (book k).edgeSet ∧ (emap k i = emap k j → i = j) ∧
    ((∃ x, x ∈ emap k i ∧ x ∈ emap k j) ∨ InKite (book k) (emap k i) (emap k j)) := by
  rcases i with _ | a | a <;> rcases j with _ | b | b <;>
    refine ⟨by simp [emap, book, Fin.ext_iff], by simp [emap, Fin.ext_iff],
      or_iff_not_imp_left.2 fun h => ?_⟩ <;>
    simp [emap] at h
  all_goals exact ⟨0, 1, a.succ.succ, b.succ.succ, by simp_all,
    by simp [book, kiteEdges, emap, Fin.ext_iff]⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_14837_c2.main :=
  ⟨fun n G _ Δ hΔ hdeg hkf => by
    obtain ⟨c, hc⟩ : ∃ c : Sym2 (Fin n) → Fin (2 * Δ - 1),
        ∀ e ∈ G.edgeFinset, ∀ f ∈ G.edgeFinset, e ≠ f → ∀ y ∈ e, y ∈ f → c e ≠ c f := by
      refine Finset.induction_on' G.edgeFinset ⟨fun _ => ⟨0, by omega⟩, by simp⟩
        fun a s ha hs has ⟨c, hc⟩ => ?_
      induction a with | h u v =>
      simp at ha
      obtain ⟨x, -, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card (t := Finset.univ)
        (s := ((G.incidenceFinset u).erase s(u, v) ∪ (G.incidenceFinset v).erase s(u, v)).image c)
        (Finset.card_image_le.trans_lt <| (Finset.card_union_le _ _).trans_lt <| by
          simp [ha, SimpleGraph.incidenceSet]; have := hdeg u; have := hdeg v; omega)
      have key : ∀ f ∈ s, ∀ y ∈ s(u, v), y ∈ f → c f ≠ x := by
        rintro f hf y hy hyf rfl
        refine hx (Finset.mem_image_of_mem c ?_)
        have := hs hf
        rcases Sym2.mem_iff.1 hy with rfl | rfl <;>
          simp_all [SimpleGraph.incidenceSet, ne_of_mem_of_not_mem hf has]
      refine ⟨Function.update c s(u, v) x, fun e he f hf hef y hye hyf => ?_⟩
      rcases Finset.mem_insert.1 he with rfl | he <;> rcases Finset.mem_insert.1 hf with rfl | hf
      · exact absurd rfl hef
      · simpa [hef.symm] using (key f hf y hye hyf).symm
      · simpa [hef] using key e he y hyf hye
      · simpa [ne_of_mem_of_not_mem he has, ne_of_mem_of_not_mem hf has] using
          hc e he f hf hef y hye hyf
    exact ⟨c, fun e he f hf hef h => h.elim
      (fun ⟨y, h1, h2⟩ => hc e (by simpa) f (by simpa) hef y h1 h2)
      fun ⟨a, b, c', d, hcd, h1, h2, h3, h4, h5, _⟩ => (hkf a b c' d hcd h1 h2 h3 h4 h5).elim⟩,
  fun k => by
    have h : ∀ v : Fin (k + 2), ({v}ᶜ : Set _).ncard = k + 1 := fun v => by rw [Set.ncard_compl]; simp
    refine ⟨fun v => h v ▸ Set.ncard_le_ncard fun w hw => ((book k).ne_of_adj hw).symm, ?_,
      fun c hc => ?_⟩
    · rw [← h 0]; congr 1; ext w; simp [book, eq_comm]
    · have := Fintype.card_le_of_injective (fun i => c (emap k i)) fun i j hij => by
        by_contra hne
        exact hc _ (emap_prop k i j).1 _ (emap_prop k j i).1 (mt (emap_prop k i j).2.1 hne)
          (emap_prop k i j).2.2 hij
      simp at this
      omega⟩

end
