import OMAReductions.R_LovaszConjecture_lovasz_conjecture_R5
import Mathlib.Tactic

-- Proof of LovaszConjecture.lovasz_conjecture.R5.H2:
-- Dirac (1952) dense Hamiltonian-path theorem: every connected graph on Fin n (3 <= n)
-- with n <= 2 * G.degree v for all v has a Hamiltonian path, via maximum-length chain
-- rotation and cycle-extension.

open SimpleGraph Finset in
open scoped Classical in
theorem OMA.solution : OMA.R_LovaszConjecture_lovasz_conjecture_R5.H2 := by
  intro n G hn hconn _ hdirac
  -- a longest chain without repetition
  obtain ⟨L, ⟨hnd, hch⟩, hmax⟩ := Set.exists_max_image
    {L : List (Fin n) | L.Nodup ∧ L.IsChain G.Adj} List.length
    ((List.finite_length_le (Fin n) n).subset fun L h => by simpa using h.1.length_le_card)
    ⟨[], by simp⟩
  have hne : L ≠ [] := by
    rintro rfl
    simpa using hmax [⟨0, by omega⟩] (by simp)
  by_cases hall : ∀ v, v ∈ L
  · exact ⟨_, _, Walk.ofSupport L hne hch, fun v => by
      simpa using List.count_eq_one_of_mem hnd (hall v)⟩
  push Not at hall
  obtain ⟨z, hz⟩ := hall
  exfalso
  have hm : L.length < n := by simpa using (List.nodup_cons.2 ⟨hz, hnd⟩).length_le_card
  have hrev : ∀ M : List (Fin n), M.IsChain G.Adj → M.reverse.IsChain G.Adj := fun M h =>
    List.isChain_reverse.2 (h.imp fun _ _ h => h.symm)
  -- the neighbours of an end of a longest chain lie on it
  have hend : ∀ (M : List (Fin n)) (h : M ≠ []), M.length = L.length → M.Nodup →
      M.IsChain G.Adj → ∀ w, G.Adj (M.head h) w → w ∈ M := fun M h hl hnd' hch' w hw => by
    by_contra hwM
    have := hmax (w :: M) ⟨List.nodup_cons.2 ⟨hwM, hnd'⟩, hch'.cons_of_ne_nil h hw.symm⟩
    simp [hl] at this
  have count : ∀ (v : Fin n) (f : Fin (L.length - 1) → Fin n), (∀ w, G.Adj v w → ∃ i, f i = w) →
      G.degree v ≤ #{i | G.Adj v (f i)} := fun v f h => by
    rw [← card_neighborFinset_eq_degree]
    refine (card_le_card fun w hw => ?_).trans (card_image_le (f := f))
    rw [mem_neighborFinset] at hw
    obtain ⟨i, rfl⟩ := h w hw
    exact mem_image_of_mem f (mem_filter.2 ⟨mem_univ i, hw⟩)
  have hA := count (L.head hne) (fun i => L[i.1 + 1]) fun w hw => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (hend L hne rfl hnd hch w hw)
    cases j with
    | zero => simp [List.head_eq_getElem] at hw
    | succ j => exact ⟨⟨j, by omega⟩, rfl⟩
  have hB := count (L.getLast hne) (fun i => L[i.1]) fun w hw => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_reverse.1 (hend L.reverse (by simpa)
      (by simp) (List.nodup_reverse.2 hnd) (hrev L hch) w (by simpa)))
    refine ⟨⟨j, ?_⟩, rfl⟩
    by_contra h
    obtain rfl : j = L.length - 1 := by omega
    simp [List.getLast_eq_getElem] at hw
  obtain ⟨i, hi⟩ := inter_nonempty_of_card_lt_card_add_card (subset_univ _) (subset_univ _)
    ((add_le_add hA hB).trans_lt' (by
      have := hdirac (L.head hne); have := hdirac (L.getLast hne); simp; omega))
  simp only [mem_inter, mem_filter, mem_univ, true_and] at hi
  have hi' : i.1 + 1 < L.length := by omega
  -- close the chain into a cycle and open it next to a vertex outside
  let C := L.take (i.1 + 1) ++ (L.drop (i.1 + 1)).reverse
  have hC : C.IsChain G.Adj := (hch.take _).append (hrev _ (hch.drop _)) (by
    simp [List.getLast?_take, List.getLast?_drop, List.getLast?_eq_some_getLast hne, hi'.not_ge,
      List.getElem?_eq_getElem (Nat.lt_of_succ_lt hi'), hi.2.symm])
  have hCC : (C ++ C).IsChain G.Adj := hC.append hC (by
    simp [C, List.getLast?_append, List.head?_take, List.head?_eq_some_head hne,
      List.getElem?_eq_getElem hi', hi.1.symm])
  have hP : C.Perm L :=
    ((List.reverse_perm _).append_left _).trans (.of_eq (L.take_append_drop _))
  obtain ⟨p⟩ := hconn (L.head hne) z
  obtain ⟨d, -, h1, h2⟩ := p.exists_boundary_dart {v | v ∈ C} (hP.mem_iff.2 (L.head_mem hne))
    (hz ∘ hP.mem_iff.1)
  obtain ⟨j, hj, hx⟩ := List.getElem_of_mem h1
  have := hmax (d.snd :: C.rotate j) ⟨List.nodup_cons.2 ⟨by simpa using h2,
    by simpa using hP.nodup_iff.2 hnd⟩, by
    rw [List.rotate_eq_drop_append_take hj.le]
    refine List.IsChain.cons ((show (C.take j ++ (C.drop j ++ C.take j) ++ C.drop j).IsChain G.Adj by
      rw [List.append_assoc, List.append_assoc, List.take_append_drop, ← List.append_assoc,
        List.take_append_drop]; exact hCC).left_of_append.right_of_append) fun y hy => ?_
    simp [List.getElem?_eq_getElem hj, hx] at hy
    exact hy ▸ d.adj.symm⟩
  simp [hP.length_eq] at this
