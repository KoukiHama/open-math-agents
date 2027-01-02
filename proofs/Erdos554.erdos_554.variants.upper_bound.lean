import FormalConjectures.ErdosProblems.«554»

-- Credit: @Asad-Iqbal407, proof written by Claude Opus 5.6 (first solve: @senamakel)
-- Shortens the accepted proof: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos554.erdos_554.variants.upper_bound.lean

/-!
Shorter proof of the upper bound `2 * n * (k + 2)!` of Erdős and Graham [ErGr75] for odd cycles.

As in the accepted proof: without a monochromatic cycle of length `2 * n + 1`, every nonempty set of neighbours of a
vertex in one colour has a vertex with few neighbours of this colour inside the set, as otherwise a path in the set closes
to such a cycle (`P`). So this colour has few edges there (`Q`), and one goes to the neighbours in one of the remaining
colours, by induction on their number (`R`).
-/

open Finset SimpleGraph Nat
open scoped Classical

theorem P {V} [Fintype V] (G : SimpleGraph V) {m} (f : ¬cycleGraph (2 * (m + 1) + 1) ⊑ G) v (X : Finset V) (h : ∀ x ∈ X, G.Adj v x) (n : X.Nonempty) : ∃ x ∈ X, #{y ∈ X | G.Adj x y} ≤ 2 * m := by
  by_contra! d
  have k l (hl : l ≤ 2 * m + 1) : ∃ u ∈ X, ∃ p : G.Walk u v, p.IsPath ∧ p.length = l + 1 := by
    induction l with
    | zero =>
      have ⟨x, hx⟩ := n
      exact ⟨x, hx, (h x hx).symm.toWalk, by simp [(h x hx).ne'], rfl⟩
    | succ l i =>
      obtain ⟨u, hu, p, a, b⟩ := i (by omega)
      have ⟨x, hx, hp⟩ : ∃ x ∈ ({y ∈ X | G.Adj u y} : Finset V), x ∉ p.support := by
        by_contra! e
        have j := card_le_card (by simp [insert_subset_iff, subset_iff] at *; exact e : insert u (insert v {y ∈ X | G.Adj u y}) ⊆ p.support.toFinset)
        rw [card_insert_of_notMem (by simp [(h u hu).ne']), card_insert_of_notMem (by simpa using fun q => (G.irrefl (h v q)).elim)] at j
        have := p.support.toFinset_card_le
        have := d u hu
        simp [b] at *
        omega
      simp at hx
      exact ⟨x, hx.1, .cons hx.2.symm p, a.cons hp, by simp [b]⟩
  obtain ⟨u, hu, p, a, b⟩ := k _ le_rfl
  refine f ((cycleGraph_isContained_iff (by omega)).2 ⟨v, .cons (h u hu) p, (Walk.cons_isCycle_iff ..).2 ⟨a, fun e => ?_⟩, by simp [b]; omega⟩)
  have := a.length_eq_one_of_mem_edges (Sym2.eq_swap ▸ e)
  omega

theorem Q {V} [Fintype V] (G : SimpleGraph V) q (U : Finset V) (d : ∀ X ⊆ U, X.Nonempty → ∃ x ∈ X, #{y ∈ X | G.Adj x y} ≤ q) : ∑ x ∈ U, #{y ∈ U | G.Adj x y} ≤ 2 * q * #U := by
  induction U using Finset.strongInduction with | H U i =>
  obtain rfl | n := U.eq_empty_or_nonempty
  · simp
  obtain ⟨x, hx, e⟩ := d U subset_rfl n
  obtain ⟨T, t, rfl⟩ : ∃ T, x ∉ T ∧ insert x T = U := ⟨U.erase x, by simp, insert_erase hx⟩
  have := i T (ssubset_insert t) fun X h => d X (h.trans (subset_insert ..))
  simp only [card_filter, sum_insert t, G.irrefl, if_false, zero_add, sum_add_distrib, G.adj_comm _ x, card_insert_of_notMem t] at *
  linarith

theorem R {V K} [Fintype V] [Nonempty V] (G : Fin K → SimpleGraph V) m (f : ∀ c, ¬cycleGraph (2 * (m + 1) + 1) ⊑ G c) (g : ∀ x y, x ≠ y → ∃ c, (G c).Adj x y) a : ∀ (A : Finset (Fin K)) (U : Finset V), #A = a → (∀ c ∉ A, ∀ X ⊆ U, X.Nonempty → ∃ x ∈ X, #{y ∈ X | (G c).Adj x y} ≤ 2 * m) → #U + (1 + 4 * m * K) * (1 + (1 - a)) ≤ 3 * (1 + 4 * m * K) * a ! := by
  induction a using Nat.strong_induction_on with | _ a i =>
  intro A U h d
  have ⟨v, s⟩ : ∃ v, #U ≤ 1 + 4 * m * K + ∑ c ∈ A, #{y ∈ U | (G c).Adj v y} := by
    obtain rfl | n := U.eq_empty_or_nonempty
    · exact ⟨Classical.arbitrary V, by simp⟩
    have ⟨v, _, l⟩ := exists_le_of_sum_le n (f := fun x => ∑ c ∈ Aᶜ, #{y ∈ U | (G c).Adj x y}) (g := fun _ => 4 * m * K) (by
      rw [sum_comm]
      refine (sum_le_sum fun c hc => Q _ _ _ (d c (mem_compl.1 hc))).trans ?_
      simp [card_compl]
      linarith [Nat.mul_le_mul_right (4 * m * #U) (Nat.sub_le K #A)])
    have := card_le_card (fun y hy => by
      simp only [mem_insert, mem_biUnion, mem_filter, mem_univ, true_and, hy]
      exact or_iff_not_imp_left.2 fun e => g v y (Ne.symm e) : U ⊆ insert v (univ.biUnion fun c => {y ∈ U | (G c).Adj v y}))
    have := this.trans (card_insert_le ..)
    have := card_biUnion_le (s := univ) (t := fun c => ({y ∈ U | (G c).Adj v y} : Finset V))
    rw [← sum_add_sum_compl A] at this
    exact ⟨v, by omega⟩
  obtain _ | a := a
  · simp_all
    linarith
  have := sum_le_sum (s := A) fun c hc => i a (by omega) (A.erase c) {y ∈ U | (G c).Adj v y} (by simp [hc, h]) fun e he X hX n => by
    by_cases q : e = c
    · exact q ▸ P _ (f c) v X (fun x hx => (mem_filter.1 (hX hx)).2) n
    · exact d e (by simp_all) X (hX.trans (filter_subset ..)) n
  have : 2 * (1 + 4 * m * K) ≤ (a + 1) * ((1 + 4 * m * K) * (1 + (1 - a))) := by
    obtain _ | a := a <;> simp <;> nlinarith
  simp [sum_add_distrib, h, factorial_succ] at *
  linarith

theorem OMA.solution : type_of% @Erdos554.erdos_554.variants.upper_bound := by
  intro n hn k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  refine Nat.sInf_le fun C => ?_
  by_contra! f
  have : NeZero (2 * (m + 1) * (j + 1 + 2)!) := ⟨by positivity⟩
  have a := (Nat.add_le_add_right (Finset.card_fin _).ge _).trans (R C.labelGraph m (fun i => not_nonempty_iff.2 (f i)) (fun x y h => ⟨C.get x y h, by simp [h]⟩) (j + 1) univ univ (by simp) (by simp))
  have b : 3 * (1 + 4 * m * (j + 1)) ≤ 2 * (m + 1) * ((j + 3) * (j + 2)) := by nlinarith [Nat.mul_le_mul_left m (Nat.le_mul_self j)]
  have b := Nat.mul_le_mul_right (j + 1)! b
  have : 0 < (1 + 4 * m * (j + 1)) * (1 + (1 - (j + 1))) := by positivity
  simp only [factorial_succ] at a b
  linarith
