-- Credit: @CainMinami
import OMAReductions.R_Erdos583_erdos_583_R2_H1_R1

/-! Rooted parity-matching Bonamy-Perrett path decomposition for graphs with maximum degree at most 5. -/

namespace OMA.BonamyPerrett

open SimpleGraph

/- ## Section 1: Core PathPiece Infrastructure -/

private structure PathPiece {V : Type*} (G : SimpleGraph V) where
  fst : V
  snd : V
  walk : G.Walk fst snd
  isPath : walk.IsPath
  ne_ends : fst ≠ snd

private def PathPiece.reverse {V : Type*} {G : SimpleGraph V} (P : PathPiece G) : PathPiece G where
  fst := P.snd
  snd := P.fst
  walk := P.walk.reverse
  isPath := P.isPath.reverse
  ne_ends := P.ne_ends.symm

@[simp]
private lemma PathPiece.reverse_edgeSet {V : Type*} {G : SimpleGraph V} (P : PathPiece G) :
    P.reverse.walk.toSubgraph.edgeSet = P.walk.toSubgraph.edgeSet := by
  simp [PathPiece.reverse, Walk.toSubgraph_reverse]

@[simp]
private lemma PathPiece.reverse_support {V : Type*} {G : SimpleGraph V} (P : PathPiece G) :
    P.reverse.walk.support = P.walk.support.reverse := by
  simp [PathPiece.reverse, Walk.support_reverse]

private def PathPiece.map {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (f : G →g G') (hf : Function.Injective f) (P : PathPiece G) : PathPiece G' where
  fst := f P.fst
  snd := f P.snd
  walk := P.walk.map f
  isPath := P.isPath.map hf
  ne_ends := hf.ne P.ne_ends

private lemma sym2_map_injective {α β : Type*} {f : α → β} (hf : Function.Injective f) :
    Function.Injective (Sym2.map f) := by
  intro e₁ e₂ h
  induction e₁ using Sym2.ind with | _ a b =>
  induction e₂ using Sym2.ind with | _ c d =>
  simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h ⊢
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨hf h1, hf h2⟩
  · exact Or.inr ⟨hf h1, hf h2⟩

private lemma PathPiece.map_edgeSet {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (f : G →g G') (hf : Function.Injective f) (P : PathPiece G) :
    (P.map f hf).walk.toSubgraph.edgeSet = Sym2.map f '' P.walk.toSubgraph.edgeSet := by
  change (P.walk.map f).toSubgraph.edgeSet = _
  rw [Walk.toSubgraph_map, Subgraph.edgeSet_map]

private lemma PathPiece.map_support {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (f : G →g G') (hf : Function.Injective f) (P : PathPiece G) :
    (P.map f hf).walk.support = P.walk.support.map f := by
  simp [PathPiece.map, Walk.support_map]

private def endCount {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (L : List (PathPiece G)) (v : V) : ℕ :=
  L.countP (fun P => decide (v = P.fst ∨ v = P.snd))

@[simp]
private lemma endCount_nil {V : Type*} [DecidableEq V] {G : SimpleGraph V} (v : V) :
    endCount ([] : List (PathPiece G)) v = 0 := rfl

private lemma endCount_cons {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) (L : List (PathPiece G)) (v : V) :
    endCount (P :: L) v = (if v = P.fst ∨ v = P.snd then 1 else 0) + endCount L v := by
  by_cases h : v = P.fst ∨ v = P.snd <;> simp [endCount, h, Nat.add_comm]

private lemma endCount_append {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (L₁ L₂ : List (PathPiece G)) (v : V) :
    endCount (L₁ ++ L₂) v = endCount L₁ v + endCount L₂ v := by
  simp [endCount, List.countP_append]

private lemma sum_endCount_eq_two_mul_length {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (L : List (PathPiece G)) :
    (∑ v : V, endCount L v) = 2 * L.length := by
  induction L with
  | nil => simp
  | cons P L ih =>
    simp only [endCount_cons, Finset.sum_add_distrib, ih, List.length_cons]
    have hP : (∑ v : V, if v = P.fst ∨ v = P.snd then (1 : ℕ) else 0) = 2 := by
      have hset : (Finset.univ.filter (fun v : V => v = P.fst ∨ v = P.snd)) = {P.fst, P.snd} := by
        ext v; simp
      rw [← Finset.card_filter, hset, Finset.card_pair P.ne_ends]
    omega

private lemma endCount_map_apply {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {G' : SimpleGraph W}
    (f : G →g G') (hf : Function.Injective f) (L : List (PathPiece G)) (v : V) :
    endCount (L.map (PathPiece.map f hf)) (f v) = endCount L v := by
  induction L with
  | nil => rfl
  | cons P L ih =>
    simp only [List.map_cons, endCount_cons, PathPiece.map, ih]
    have hiff : (f v = f P.fst ∨ f v = f P.snd) ↔ (v = P.fst ∨ v = P.snd) := by
      simp [hf.eq_iff]
    simp [hiff]

private def edgeUnion {V : Type*} {G : SimpleGraph V} (L : List (PathPiece G)) : Set (Sym2 V) :=
  ⋃ P ∈ L, P.walk.toSubgraph.edgeSet

@[simp]
private lemma edgeUnion_nil {V : Type*} {G : SimpleGraph V} :
    edgeUnion ([] : List (PathPiece G)) = ∅ := by simp [edgeUnion]

private lemma edgeUnion_cons {V : Type*} {G : SimpleGraph V} (P : PathPiece G) (L : List (PathPiece G)) :
    edgeUnion (P :: L) = P.walk.toSubgraph.edgeSet ∪ edgeUnion L := by
  ext e; simp [edgeUnion]

private lemma edgeUnion_append {V : Type*} {G : SimpleGraph V} (L₁ L₂ : List (PathPiece G)) :
    edgeUnion (L₁ ++ L₂) = edgeUnion L₁ ∪ edgeUnion L₂ := by
  ext e
  simp only [edgeUnion, Set.mem_iUnion, List.mem_append, Set.mem_union]
  constructor
  · rintro ⟨P, h1 | h2, he⟩
    · exact Or.inl ⟨P, h1, he⟩
    · exact Or.inr ⟨P, h2, he⟩
  · rintro (⟨P, h1, he⟩ | ⟨P, h2, he⟩)
    · exact ⟨P, Or.inl h1, he⟩
    · exact ⟨P, Or.inr h2, he⟩

private def PairwiseEdgeDisj {V : Type*} {G : SimpleGraph V} (L : List (PathPiece G)) : Prop :=
  L.Pairwise (fun P Q => Disjoint P.walk.toSubgraph.edgeSet Q.walk.toSubgraph.edgeSet)

private def IsPathListDecomp {V : Type*} (G : SimpleGraph V) (L : List (PathPiece G)) : Prop :=
  PairwiseEdgeDisj L ∧ edgeUnion L = G.edgeSet

private lemma PairwiseEdgeDisj.map {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (f : G →g G') (hf : Function.Injective f) {L : List (PathPiece G)}
    (hL : PairwiseEdgeDisj L) :
    PairwiseEdgeDisj (L.map (PathPiece.map f hf)) := by
  rw [PairwiseEdgeDisj, List.pairwise_map]
  refine hL.imp (fun {P Q} hd => ?_)
  simpa only [PathPiece.map_edgeSet] using Set.disjoint_image_of_injective (sym2_map_injective hf) hd

private lemma edgeUnion_map {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (f : G →g G') (hf : Function.Injective f) (L : List (PathPiece G)) :
    edgeUnion (L.map (PathPiece.map f hf)) = Sym2.map f '' edgeUnion L := by
  ext e
  simp only [edgeUnion, Set.mem_iUnion, List.mem_map, Set.mem_image, exists_prop]
  constructor
  · rintro ⟨_, ⟨P, hPL, rfl⟩, he⟩
    rw [PathPiece.map_edgeSet] at he
    rcases he with ⟨e₀, he₀, rfl⟩
    exact ⟨e₀, ⟨P, hPL, he₀⟩, rfl⟩
  · rintro ⟨e₀, ⟨P, hPL, he₀⟩, rfl⟩
    refine ⟨P.map f hf, ⟨P, hPL, rfl⟩, ?_⟩
    rw [PathPiece.map_edgeSet]
    exact ⟨e₀, he₀, rfl⟩

private lemma isPath_append_of_disjoint {V : Type*} {G : SimpleGraph V} {u v w : V}
    {p : G.Walk u v} {q : G.Walk v w}
    (hp : p.IsPath) (hq : q.IsPath)
    (hd : p.support.Disjoint q.support.tail) :
    (p.append q).IsPath := by
  rw [Walk.isPath_def, Walk.support_append]
  refine List.nodup_append.mpr ⟨hp.support_nodup, hq.support_nodup.tail, ?_⟩
  intro a ha b hb hab
  exact hd ha (hab ▸ hb)

private lemma isPath_concat_of_notMem {V : Type*} {G : SimpleGraph V} {u v w : V}
    {p : G.Walk u v} (hp : p.IsPath) (h : G.Adj v w) (hw : w ∉ p.support) :
    (p.concat h).IsPath := by
  rw [Walk.concat_eq_append]
  apply isPath_append_of_disjoint hp (Walk.IsPath.cons Walk.IsPath.nil (by simp [h.ne]))
  intro x hxp hxq
  simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_singleton] at hxq
  subst hxq
  exact hw hxp

private lemma extend_path_by_fresh_vertex {V : Type*} {G : SimpleGraph V} {u v z : V}
    (p : G.Walk u v) (hp : p.IsPath) (h : G.Adj v z) (hz : z ∉ p.support) :
    (p.concat h).IsPath ∧
    s(v, z) ∉ p.toSubgraph.edgeSet ∧
    (p.concat h).toSubgraph.edgeSet = insert s(v, z) p.toSubgraph.edgeSet := by
  refine ⟨isPath_concat_of_notMem hp h hz, ?_, ?_⟩
  · intro hmem
    rw [Walk.mem_edges_toSubgraph] at hmem
    exact hz (Walk.snd_mem_support_of_mem_edges p hmem)
  · ext e
    simp only [Walk.mem_edges_toSubgraph, Walk.edges_concat, List.concat_eq_append,
      List.mem_append, List.mem_singleton, Set.mem_insert_iff]
    tauto

/- ## Section 2: Incident Edges, Parity, Edge Deletion, List Mutation -/

private noncomputable def incEdges {V : Type*} [Fintype V] {G : SimpleGraph V}
    (H : G.Subgraph) (v : V) : Finset (Sym2 V) := by
  classical
  exact Finset.univ.filter (fun e => e ∈ H.edgeSet ∧ v ∈ e)

private noncomputable def graphIncEdges {V : Type*} [Fintype V]
    (G : SimpleGraph V) (v : V) : Finset (Sym2 V) := by
  classical
  exact Finset.univ.filter (fun e => e ∈ G.edgeSet ∧ v ∈ e)

private lemma card_incEdges_eq_ncard_neighborSet {V : Type*} [Fintype V] {G : SimpleGraph V}
    (H : G.Subgraph) (v : V) :
    (incEdges H v).card = (H.neighborSet v).ncard := by
  classical
  rw [← Set.ncard_coe_finset]
  have hEq : (incEdges H v : Set (Sym2 V)) = (fun w => s(v, w)) '' H.neighborSet v := by
    ext e
    induction e using Sym2.ind with | _ a b =>
    simp only [incEdges, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      Subgraph.mem_edgeSet, Sym2.mem_iff, Set.mem_image, Subgraph.mem_neighborSet]
    constructor
    · rintro ⟨hab, rfl | rfl⟩
      · exact ⟨b, hab, rfl⟩
      · exact ⟨a, hab.symm, Sym2.eq_swap⟩
    · rintro ⟨w, hvw, hsw⟩
      simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hsw
      rcases hsw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hvw, Or.inl rfl⟩
      · exact ⟨hvw.symm, Or.inr rfl⟩
  rw [hEq, Set.ncard_image_of_injective]
  intro w₁ w₂ h
  simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
  rcases h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

private lemma card_graphIncEdges_eq_degree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (graphIncEdges G v).card = G.degree v := by
  classical
  rw [← G.card_neighborFinset_eq_degree]
  refine (Finset.card_bij (fun w _ => s(v, w)) ?_ ?_ ?_).symm
  · intro w hw
    simp only [graphIncEdges, Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_edgeSet]
    exact ⟨(mem_neighborFinset G v w).mp hw, Sym2.mem_mk_left v w⟩
  · intro w₁ _ w₂ _ h
    simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
    rcases h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  · intro e he
    induction e using Sym2.ind with | _ a b =>
    simp only [graphIncEdges, Finset.mem_filter, Finset.mem_univ, true_and,
      SimpleGraph.mem_edgeSet, Sym2.mem_iff] at he
    rcases he with ⟨hab, rfl | rfl⟩
    · exact ⟨b, (mem_neighborFinset G v b).mpr hab, rfl⟩
    · exact ⟨a, (mem_neighborFinset G v a).mpr hab.symm, Sym2.eq_swap⟩

private lemma even_incEdges_of_isCycle {V : Type*} [Fintype V] {G : SimpleGraph V}
    {u : V} {c : G.Walk u u} (hc : c.IsCycle) (v : V) :
    Even (incEdges c.toSubgraph v).card := by
  classical
  rw [card_incEdges_eq_ncard_neighborSet]
  by_cases hv : v ∈ c.support
  · let c' := c.rotate v hv
    have hc' : c'.IsCycle := hc.rotate hv
    have hsub : c'.toSubgraph = c.toSubgraph := Walk.toSubgraph_rotate c hv
    rw [← hsub, hc'.neighborSet_toSubgraph_endpoint, Set.ncard_pair hc'.snd_ne_penultimate]
    exact ⟨1, rfl⟩
  · have hemp : c.toSubgraph.neighborSet v = ∅ := by
      ext w
      simp only [Subgraph.mem_neighborSet, Set.mem_empty_iff_false, iff_false]
      intro hadj
      exact hv (Walk.mem_support_of_adj_toSubgraph hadj)
    rw [hemp, Set.ncard_empty]
    exact ⟨0, rfl⟩

private lemma card_incEdges_isPath_endpoint {V : Type*} [Fintype V] {G : SimpleGraph V}
    {u w : V} {p : G.Walk u w} (hp : p.IsPath) (huw : u ≠ w) :
    (incEdges p.toSubgraph u).card = 1 ∧ (incEdges p.toSubgraph w).card = 1 := by
  have h1 : (incEdges p.toSubgraph u).card = 1 := by
    rw [card_incEdges_eq_ncard_neighborSet]
    have hnil : ¬p.Nil := fun h => huw (Walk.Nil.eq h)
    rw [hp.neighborSet_toSubgraph_startpoint hnil, Set.ncard_singleton]
  have h2 : (incEdges p.toSubgraph w).card = 1 := by
    rw [← Walk.toSubgraph_reverse p, card_incEdges_eq_ncard_neighborSet]
    have hnil : ¬p.reverse.Nil := fun h => huw.symm (Walk.Nil.eq h)
    rw [hp.reverse.neighborSet_toSubgraph_startpoint hnil, Set.ncard_singleton]
  exact ⟨h1, h2⟩

private lemma even_incEdges_of_isPath_of_ne_endpoints {V : Type*} [Fintype V] {G : SimpleGraph V}
    {u w : V} {p : G.Walk u w} (hp : p.IsPath) {v : V} (hvu : v ≠ u) (hvw : v ≠ w) :
    Even (incEdges p.toSubgraph v).card := by
  classical
  rw [card_incEdges_eq_ncard_neighborSet]
  by_cases hv : v ∈ p.support
  · rw [Walk.mem_support_iff_exists_getVert] at hv
    rcases hv with ⟨i, rfl, hi⟩
    have hi0 : i ≠ 0 := by intro h0; subst h0; simp at hvu
    have hil : i ≠ p.length := by intro hl; subst hl; simp at hvw
    rw [hp.ncard_neighborSet_toSubgraph_internal_eq_two hi0 (lt_of_le_of_ne hi hil)]
    exact ⟨1, rfl⟩
  · have hemp : p.toSubgraph.neighborSet v = ∅ := by
      ext x
      simp only [Subgraph.mem_neighborSet, Set.mem_empty_iff_false, iff_false]
      intro hadj
      exact hv (Walk.mem_support_of_adj_toSubgraph hadj)
    rw [hemp, Set.ncard_empty]
    exact ⟨0, rfl⟩

private lemma incEdges_card_mod_two_pathPiece {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (P : PathPiece G) (v : V) :
    (incEdges P.walk.toSubgraph v).card % 2 = if v = P.fst ∨ v = P.snd then 1 else 0 := by
  by_cases hv : v = P.fst ∨ v = P.snd
  · simp only [hv, ↓reduceIte]
    rcases hv with rfl | rfl
    · rw [(card_incEdges_isPath_endpoint P.isPath P.ne_ends).1]
    · rw [(card_incEdges_isPath_endpoint P.isPath P.ne_ends).2]
  · simp only [hv, ↓reduceIte]
    push Not at hv
    exact Nat.even_iff.mp (even_incEdges_of_isPath_of_ne_endpoints P.isPath hv.1 hv.2)

private lemma degree_mod_two_eq_endCount_mod_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {L : List (PathPiece G)}
    (hL : IsPathListDecomp G L) (v : V) :
    G.degree v % 2 = endCount L v % 2 := by
  classical
  have hsum_deg : ∀ (M : List (PathPiece G)), PairwiseEdgeDisj M →
      (Finset.univ.filter (fun e : Sym2 V => e ∈ edgeUnion M ∧ v ∈ e)).card =
      (M.map (fun P => (incEdges P.walk.toSubgraph v).card)).sum := by
    intro M
    induction M with
    | nil =>
      intro _; simp
    | cons P M ih =>
      intro hpd
      rw [PairwiseEdgeDisj, List.pairwise_cons] at hpd
      let A := incEdges P.walk.toSubgraph v
      let B := Finset.univ.filter (fun e : Sym2 V => e ∈ edgeUnion M ∧ v ∈ e)
      have hunion : Finset.univ.filter (fun e : Sym2 V => e ∈ edgeUnion (P :: M) ∧ v ∈ e) = A ∪ B := by
        ext e
        simp only [A, B, incEdges, edgeUnion_cons, Finset.mem_union, Finset.mem_filter,
          Finset.mem_univ, true_and, Set.mem_union]
        tauto
      have hdisj : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro e heA heB
        simp only [A, B, incEdges, edgeUnion, Finset.mem_filter, Finset.mem_univ, true_and,
          Set.mem_iUnion] at heA heB
        rcases heB.1 with ⟨Q, hQM, heQ⟩
        exact Set.disjoint_left.mp (hpd.1 Q hQM) heA.1 heQ
      rw [hunion, Finset.card_union_of_disjoint hdisj, List.map_cons, List.sum_cons, ih hpd.2]
  have hdeg : G.degree v = (L.map (fun P => (incEdges P.walk.toSubgraph v).card)).sum := by
    rw [← card_graphIncEdges_eq_degree G v]
    have hEq : graphIncEdges G v = Finset.univ.filter (fun e : Sym2 V => e ∈ edgeUnion L ∧ v ∈ e) := by
      ext e; simp [graphIncEdges, hL.2]
    rw [hEq, hsum_deg L hL.1]
  rw [hdeg]
  clear hdeg hsum_deg hL
  induction L with
  | nil => simp
  | cons P L ih =>
    rw [List.map_cons, List.sum_cons, endCount_cons, Nat.add_mod,
      incEdges_card_mod_two_pathPiece P v, ih]
    split_ifs <;> omega

private lemma one_le_endCount_of_odd {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {L : List (PathPiece G)}
    (hL : IsPathListDecomp G L) {v : V} (hodd : Odd (G.degree v)) :
    1 ≤ endCount L v := by
  have hm := degree_mod_two_eq_endCount_mod_two hL v
  have ho := Nat.odd_iff.mp hodd
  omega

private def delEdges {V : Type*} (G : SimpleGraph V) (E : Set (Sym2 V)) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ s(a, b) ∉ E
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun h' => h.2 (by rwa [Sym2.eq_swap] at h')⟩⟩
  loopless := ⟨fun a h => G.loopless.irrefl a h.1⟩

private def homLe {V : Type*} {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) : G₁ →g G₂ where
  toFun := id
  map_rel' hab := h hab

private lemma homLe_injective {V : Type*} {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) :
    Function.Injective (homLe h) := Function.injective_id

private lemma delEdges_le {V : Type*} (G : SimpleGraph V) (E : Set (Sym2 V)) :
    delEdges G E ≤ G := fun _ _ h => h.1

private lemma delEdges_edgeSet {V : Type*} (G : SimpleGraph V) (E : Set (Sym2 V)) :
    (delEdges G E).edgeSet = G.edgeSet \ E := by
  ext e; induction e using Sym2.ind with | _ a b => rfl

private lemma delEdges_isAcyclic {V : Type*} {G : SimpleGraph V} (h : G.IsAcyclic) (E : Set (Sym2 V)) :
    (delEdges G E).IsAcyclic := by
  intro v c hc
  exact h (c.map (homLe (delEdges_le G E))) (hc.map (homLe_injective (delEdges_le G E)))

private lemma degree_delEdges_subgraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : G.Subgraph)
    [DecidableRel (delEdges G H.edgeSet).Adj] (v : V) :
    (delEdges G H.edgeSet).degree v + (incEdges H v).card = G.degree v := by
  classical
  rw [← card_graphIncEdges_eq_degree (delEdges G H.edgeSet) v, ← card_graphIncEdges_eq_degree G v]
  have hdisj : Disjoint (graphIncEdges (delEdges G H.edgeSet) v) (incEdges H v) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [graphIncEdges, incEdges, Finset.mem_filter, Finset.mem_univ, true_and,
      delEdges_edgeSet, Set.mem_sdiff] at h1 h2
    exact h1.1.2 h2.1
  have hunion : graphIncEdges (delEdges G H.edgeSet) v ∪ incEdges H v = graphIncEdges G v := by
    ext e
    simp only [Finset.mem_union, graphIncEdges, incEdges, Finset.mem_filter, Finset.mem_univ,
      true_and, delEdges_edgeSet, Set.mem_sdiff]
    constructor
    · rintro (⟨⟨heG, _⟩, hv⟩ | ⟨heH, hv⟩)
      · exact ⟨heG, hv⟩
      · exact ⟨H.edgeSet_subset heH, hv⟩
    · rintro ⟨heG, hv⟩
      by_cases heH : e ∈ H.edgeSet
      · exact Or.inr ⟨heH, hv⟩
      · exact Or.inl ⟨⟨heG, heH⟩, hv⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

private lemma card_edgeFinset_delEdges_lt {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (E : Set (Sym2 V))
    [DecidableRel (delEdges G E).Adj] {e : Sym2 V} (heG : e ∈ G.edgeSet) (heE : e ∈ E) :
    (delEdges G E).edgeFinset.card < G.edgeFinset.card := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
  · intro x hx
    rw [mem_edgeFinset, delEdges_edgeSet] at hx
    exact mem_edgeFinset.mpr hx.1
  · intro hEq
    have : e ∈ (delEdges G E).edgeFinset := by rw [hEq]; exact mem_edgeFinset.mpr heG
    rw [mem_edgeFinset, delEdges_edgeSet] at this
    exact this.2 heE

private lemma endCount_set {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (L : List (PathPiece G)) (i : Fin L.length) (Q' : PathPiece G) (v : V) :
    endCount (L.set i.val Q') v + (if v = (L[i.val]).fst ∨ v = (L[i.val]).snd then 1 else 0) =
      endCount L v + (if v = Q'.fst ∨ v = Q'.snd then 1 else 0) := by
  induction L with
  | nil => exact Fin.elim0 i
  | cons P L' ih =>
    rcases i with ⟨idx, hidx⟩
    cases idx with
    | zero => simp only [List.set_cons_zero, endCount_cons, List.getElem_cons_zero]; omega
    | succ k =>
      simp only [List.set_cons_succ, endCount_cons, List.getElem_cons_succ]
      have hsub := ih ⟨k, Nat.lt_of_succ_lt_succ hidx⟩
      dsimp only at hsub; omega

private lemma pairwiseEdgeDisj_set {V : Type*} {G : SimpleGraph V}
    {L : List (PathPiece G)} (hL : PairwiseEdgeDisj L) (i : Fin L.length) (Q' : PathPiece G)
    (hdisj : ∀ (j : Fin L.length), j ≠ i →
      Disjoint Q'.walk.toSubgraph.edgeSet (L[j.val]).walk.toSubgraph.edgeSet) :
    PairwiseEdgeDisj (L.set i.val Q') := by
  rw [PairwiseEdgeDisj, List.pairwise_iff_getElem] at hL ⊢
  intro a b ha hb hab
  simp only [List.length_set] at ha hb
  by_cases hai : a = i.val
  · subst hai
    have hbi : b ≠ i.val := Nat.ne_of_gt hab
    rw [List.getElem_set_self, List.getElem_set_ne (Ne.symm hbi)]
    exact hdisj ⟨b, hb⟩ (fun h => hbi (congrArg Fin.val h))
  · by_cases hbi : b = i.val
    · subst hbi
      rw [List.getElem_set_ne (Ne.symm hai), List.getElem_set_self]
      exact (hdisj ⟨a, ha⟩ (fun h => hai (congrArg Fin.val h))).symm
    · rw [List.getElem_set_ne (Ne.symm hai), List.getElem_set_ne (Ne.symm hbi)]
      exact hL a b ha hb hab

private lemma edgeUnion_set {V : Type*} {G : SimpleGraph V}
    (L : List (PathPiece G)) (i : Fin L.length) (Q' : PathPiece G)
    (hL : PairwiseEdgeDisj L) :
    edgeUnion (L.set i.val Q') =
      Q'.walk.toSubgraph.edgeSet ∪ (edgeUnion L \ (L[i.val]).walk.toSubgraph.edgeSet) := by
  ext e
  simp only [edgeUnion, Set.mem_iUnion, Set.mem_union, Set.mem_sdiff, exists_prop]
  constructor
  · rintro ⟨P, hP, he⟩
    rw [List.mem_iff_getElem] at hP
    rcases hP with ⟨j, hj, rfl⟩
    simp only [List.length_set] at hj
    by_cases hji : j = i.val
    · subst hji; rw [List.getElem_set_self] at he; exact Or.inl he
    · rw [List.getElem_set_ne (Ne.symm hji)] at he
      right
      refine ⟨⟨L[j], List.getElem_mem hj, he⟩, ?_⟩
      intro hei
      have hd : Disjoint (L[j]).walk.toSubgraph.edgeSet (L[i.val]).walk.toSubgraph.edgeSet := by
        rcases lt_or_gt_of_ne hji with hlt | hgt
        · exact List.pairwise_iff_getElem.mp hL j i.val hj i.isLt hlt
        · exact (List.pairwise_iff_getElem.mp hL i.val j i.isLt hj hgt).symm
      exact Set.disjoint_left.mp hd he hei
  · rintro (heQ | ⟨⟨P, hP, heP⟩, heNot⟩)
    · refine ⟨Q', ?_, heQ⟩
      rw [List.mem_iff_getElem]; exact ⟨i.val, by simp, by simp⟩
    · rw [List.mem_iff_getElem] at hP
      rcases hP with ⟨j, hj, rfl⟩
      have hji : j ≠ i.val := by intro h; subst h; exact heNot heP
      refine ⟨L[j], ?_, heP⟩
      rw [List.mem_iff_getElem]
      exact ⟨j, by simpa using hj, by rw [List.getElem_set_ne (Ne.symm hji)]⟩

private lemma getElem_edges_eq_mk {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (w : G.Walk u v) (i : ℕ) (hi : i < w.edges.length),
      w.edges[i] = s(w.getVert i, w.getVert (i + 1))
  | _, _, Walk.nil, _, hi => by simp at hi
  | _, _, Walk.cons h w', 0, _ => by simp
  | _, _, Walk.cons h w', i + 1, hi => by
    simp only [Walk.edges_cons, List.getElem_cons_succ, Walk.getVert_cons_succ]
    exact getElem_edges_eq_mk w' i (Nat.lt_of_succ_lt_succ hi)

private lemma map_homLe_edgeUnion {V : Type*} {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂)
    (L : List (PathPiece G₁)) :
    edgeUnion (L.map (PathPiece.map (homLe h) (homLe_injective h))) = edgeUnion L := by
  rw [edgeUnion_map]
  ext e
  simp only [Set.mem_image]
  constructor
  · rintro ⟨e₀, he₀, rfl⟩
    have : Sym2.map (homLe h) e₀ = e₀ := by induction e₀ using Sym2.ind with | _ a b => rfl
    rwa [this]
  · intro he
    exact ⟨e, he, by induction e using Sym2.ind with | _ a b => rfl⟩

private lemma map_homLe_endCount {V : Type*} [DecidableEq V] {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂)
    (L : List (PathPiece G₁)) (v : V) :
    endCount (L.map (PathPiece.map (homLe h) (homLe_injective h))) v = endCount L v :=
  endCount_map_apply (homLe h) (homLe_injective h) L v

/- ## Section 3: Forest Path Decomposition -/

private def oddVerts {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  Finset.univ.filter (fun v => Odd (G.degree v))

/-- Every non-empty finite acyclic graph has a simple path whose both endpoints have degree 1. -/
private lemma exists_leaf_to_leaf_path {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [DecidableRel F.Adj] (hacyc : F.IsAcyclic)
    (hne : F.edgeFinset.Nonempty) :
    ∃ (a b : V) (p : F.Walk a b), p.IsPath ∧ a ≠ b ∧ F.degree a = 1 ∧ F.degree b = 1 := by
  classical
  -- Maximal length of a simple path in F (bounded by Fintype.card V)
  have hex_len : ∃ k : ℕ, ∃ (a b : V) (p : F.Walk a b), p.IsPath ∧ p.length = k := by
    obtain ⟨e, he⟩ := hne
    induction e using Sym2.ind with | _ u v =>
    rw [mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
    exact ⟨1, u, v, Walk.cons he Walk.nil, Walk.IsPath.cons Walk.IsPath.nil (by simp [he.ne]), rfl⟩
  have hbound : ∀ k, (∃ (a b : V) (p : F.Walk a b), p.IsPath ∧ p.length = k) → k ≤ Fintype.card V := by
    rintro k ⟨a, b, p, hp, rfl⟩
    have h1 := hp.support_nodup.length_le_card
    have h2 := Walk.length_support p
    omega
  let S : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter
    (fun k => ∃ (a b : V) (p : F.Walk a b), p.IsPath ∧ p.length = k)
  have hSne : S.Nonempty := by
    rcases hex_len with ⟨k, hk⟩
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hbound k hk; omega), hk⟩⟩
  let M := S.max' hSne
  have hM_mem : M ∈ S := Finset.max'_mem S hSne
  obtain ⟨a, b, p, hp, hp_len⟩ := (Finset.mem_filter.mp hM_mem).2
  have hM_pos : 1 ≤ M := by
    obtain ⟨e, he⟩ := hne
    induction e using Sym2.ind with | _ u v =>
    rw [mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
    have h1_mem : 1 ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, u, v, Walk.cons he Walk.nil,
        Walk.IsPath.cons Walk.IsPath.nil (by simp [he.ne]), rfl⟩
      have hcard : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨u, v, he.ne⟩
      omega
    exact Finset.le_max' S 1 h1_mem
  have hmax : ∀ {x y : V} (q : F.Walk x y), q.IsPath → q.length ≤ p.length := by
    intro x y q hq
    rw [hp_len]
    have hq_mem : q.length ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hbound q.length ⟨x, y, q, hq, rfl⟩; omega),
        x, y, q, hq, rfl⟩
    exact Finset.le_max' S q.length hq_mem
  have hab : a ≠ b := by
    intro h; subst h
    cases p with
    | nil => simp at hp_len; omega
    | cons hadj rest => exact ((Walk.cons_isPath_iff hadj rest).mp hp).2 (Walk.end_mem_support rest)
  have hdeg_start : ∀ {x y : V} (q : F.Walk x y), q.IsPath → 1 ≤ q.length →
      (∀ {u v : V} (r : F.Walk u v), r.IsPath → r.length ≤ q.length) → F.degree x = 1 := by
    intro x y q hq hq1 hqmax
    cases q with
    | nil => simp at hq1
    | @cons _ w _ hxw q' =>
      have hiff := (Walk.cons_isPath_iff hxw q').mp hq
      rw [← F.card_neighborFinset_eq_degree]
      have hset : F.neighborFinset x = {w} := by
        ext z
        simp only [mem_neighborFinset, Finset.mem_singleton]
        constructor
        · intro hxz
          by_contra hzw
          by_cases hz : z ∈ (Walk.cons hxw q').support
          · have hz_q' : z ∈ q'.support := by
              simp only [Walk.support_cons, List.mem_cons] at hz
              exact hz.resolve_left hxz.ne.symm
            let seg := q'.takeUntil z hz_q'
            have hseg_path : seg.IsPath := hiff.1.takeUntil hz_q'
            have hstep_path : (Walk.cons hxw seg).IsPath := by
              rw [Walk.cons_isPath_iff]
              exact ⟨hseg_path, fun hx => hiff.2 (Walk.support_takeUntil_subset_support q' hz_q' hx)⟩
            have hcyc : (Walk.cons hxz.symm (Walk.cons hxw seg)).IsCycle := by
              rw [Walk.cons_isCycle_iff]
              refine ⟨hstep_path, ?_⟩
              rw [Walk.edges_cons, List.mem_cons]
              rintro (heq | hmem)
              · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
                rcases heq with ⟨h, _⟩ | ⟨h, _⟩
                · exact hxz.ne.symm h
                · exact hzw h
              · exact hiff.2 (Walk.support_takeUntil_subset_support q' hz_q'
                  (Walk.snd_mem_support_of_mem_edges seg hmem))
            exact hacyc _ hcyc
          · have hbig : (Walk.cons hxz.symm (Walk.cons hxw q')).IsPath :=
              Walk.IsPath.cons hq hz
            have hle := hqmax _ hbig
            simp at hle
        · rintro rfl; exact hxw
      rw [hset, Finset.card_singleton]
  refine ⟨a, b, p, hp, hab, ?_, ?_⟩
  · exact hdeg_start p hp (by omega) hmax
  · exact hdeg_start p.reverse hp.reverse (by simp; omega)
      (fun r hr => by simpa using hmax r hr)

private theorem forest_path_decomp {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [DecidableRel F.Adj] (hacyc : F.IsAcyclic) :
    ∃ L : List (PathPiece F),
      IsPathListDecomp F L ∧
      (∀ v : V, endCount L v = if Odd (F.degree v) then 1 else 0) ∧
      L.length = (oddVerts F).card / 2 := by
  classical
  have hlen_of : ∀ (F : SimpleGraph V) [DecidableRel F.Adj] (L : List (PathPiece F)),
      (∀ v : V, endCount L v = if Odd (F.degree v) then 1 else 0) →
      L.length = (oddVerts F).card / 2 := by
    intro F _ L hend
    have hsum := sum_endCount_eq_two_mul_length L
    have hrhs : (∑ v : V, endCount L v) = (oddVerts F).card := by
      simp_rw [hend]; rw [Finset.sum_boole]; simp [oddVerts]
    omega
  suffices ∀ (m : ℕ) (F : SimpleGraph V) [DecidableRel F.Adj],
      F.edgeFinset.card = m → F.IsAcyclic →
      ∃ L : List (PathPiece F),
        IsPathListDecomp F L ∧
        (∀ v : V, endCount L v = if Odd (F.degree v) then 1 else 0) by
    obtain ⟨L, hL, hend⟩ := this F.edgeFinset.card F rfl hacyc
    exact ⟨L, hL, hend, hlen_of F L hend⟩
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro F _ hm hacyc
    by_cases hempty : F.edgeFinset = ∅
    · refine ⟨[], ⟨List.Pairwise.nil, ?_⟩, ?_⟩
      · ext e
        simp only [edgeUnion_nil, Set.mem_empty_iff_false, false_iff]
        intro he
        have : e ∈ F.edgeFinset := mem_edgeFinset.mpr he
        rw [hempty] at this; exact Finset.notMem_empty e this
      · intro v
        have hdeg0 : F.degree v = 0 := by
          rw [← F.card_neighborFinset_eq_degree, Finset.card_eq_zero]
          ext w
          simp only [mem_neighborFinset, Finset.notMem_empty, iff_false]
          intro hvw
          have : s(v, w) ∈ F.edgeFinset := mem_edgeFinset.mpr hvw
          rw [hempty] at this; exact Finset.notMem_empty _ this
        simp [hdeg0]
    · have hne : F.edgeFinset.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
      obtain ⟨a, b, p, hp, hab, hdega, hdegb⟩ := exists_leaf_to_leaf_path F hacyc hne
      let F' := delEdges F p.toSubgraph.edgeSet
      have hF'_le : F' ≤ F := delEdges_le F _
      have hF'_acyc : F'.IsAcyclic := delEdges_isAcyclic hacyc _
      have hp_not_nil : ¬p.Nil := fun h => hab (Walk.Nil.eq h)
      have hF'_lt : F'.edgeFinset.card < m := by
        rw [← hm]
        exact card_edgeFinset_delEdges_lt F p.toSubgraph.edgeSet (e := s(a, p.snd))
          (p.adj_snd hp_not_nil) (p.toSubgraph_adj_snd hp_not_nil)
      obtain ⟨L', hL', hend'⟩ := ih F'.edgeFinset.card hF'_lt F' rfl hF'_acyc
      let P : PathPiece F := ⟨a, b, p, hp, hab⟩
      let M : List (PathPiece F) := L'.map (PathPiece.map (homLe hF'_le) (homLe_injective hF'_le))
      have hM_disj : PairwiseEdgeDisj M := hL'.1.map _ _
      have hM_union : edgeUnion M = F.edgeSet \ p.toSubgraph.edgeSet := by
        rw [map_homLe_edgeUnion, hL'.2, delEdges_edgeSet]
      refine ⟨P :: M, ⟨?_, ?_⟩, ?_⟩
      · rw [PairwiseEdgeDisj, List.pairwise_cons]
        refine ⟨fun Q hQ => ?_, hM_disj⟩
        rw [Set.disjoint_left]
        intro e heP heQ
        have heM : e ∈ edgeUnion M := Set.mem_iUnion₂.mpr ⟨Q, hQ, heQ⟩
        rw [hM_union] at heM
        exact heM.2 heP
      · rw [edgeUnion_cons, hM_union]
        ext e
        simp only [Set.mem_union, Set.mem_sdiff]
        exact ⟨fun h => h.elim (fun hp' => p.toSubgraph.edgeSet_subset hp') (fun h' => h'.1),
          fun hF => by by_cases hp' : e ∈ p.toSubgraph.edgeSet; exact Or.inl hp'; exact Or.inr ⟨hF, hp'⟩⟩
      · intro v
        rw [endCount_cons, map_homLe_endCount, hend' v]
        have hrel := degree_delEdges_subgraph F p.toSubgraph v
        change F'.degree v + (incEdges p.toSubgraph v).card = F.degree v at hrel
        by_cases hva : v = a
        · subst hva
          have h1 := (card_incEdges_isPath_endpoint hp hab).1
          have hdeg0 : F'.degree v = 0 := by omega
          simp [P, hdeg0, hdega]
        · by_cases hvb : v = b
          · subst hvb
            have h2 := (card_incEdges_isPath_endpoint hp hab).2
            have hdeg0 : F'.degree v = 0 := by omega
            simp [P, hdeg0, hdegb]
          · have hev := even_incEdges_of_isPath_of_ne_endpoints hp hva hvb
            have hiff : Odd (F'.degree v) ↔ Odd (F.degree v) := by
              rcases hev with ⟨k, hk⟩
              constructor <;> rintro ⟨t, ht⟩
              · exact ⟨t + k, by omega⟩
              · exact ⟨t - k, by omega⟩
            simp [P, hva, hvb, hiff]

/- ## Section 4: Pivot Flip, Chain Absorption, and Generalized Fan Absorption -/

private def IsFirstStepFrom {V : Type*} {G : SimpleGraph V}
    (Q : PathPiece G) (p y w₁ : V) : Prop :=
  ∃ (z : V) (qL : G.Walk z p) (h : G.Adj p w₁) (qR' : G.Walk w₁ y),
    (qL.append (Walk.cons h qR')).IsPath ∧
    ((Q.fst = z ∧ Q.snd = y) ∨ (Q.fst = y ∧ Q.snd = z)) ∧
    Q.walk.toSubgraph.edgeSet = (qL.append (Walk.cons h qR')).toSubgraph.edgeSet ∧
    ∀ u, u ∈ Q.walk.support ↔ u ∈ (qL.append (Walk.cons h qR')).support

private lemma isFirstStepFrom_edge_mem {V : Type*} {G : SimpleGraph V}
    {Q : PathPiece G} {p y w₁ : V} (h : IsFirstStepFrom Q p y w₁) :
    s(p, w₁) ∈ Q.walk.toSubgraph.edgeSet := by
  rcases h with ⟨_, qL, hadj, qR', _, _, hE, _⟩
  rw [hE, Walk.mem_edges_toSubgraph, Walk.edges_append, Walk.edges_cons, List.mem_append]
  exact Or.inr List.mem_cons_self

private lemma isFirstStepFrom_ne {V : Type*} {G : SimpleGraph V}
    {Q : PathPiece G} {p y w₁ : V} (h : IsFirstStepFrom Q p y w₁) :
    p ≠ w₁ ∧ p ≠ y := by
  rcases h with ⟨_, qL, hadj, qR', hpath, _, _, _⟩
  have hdrop : (Walk.cons hadj qR').IsPath :=
    (Walk.isPath_def _).mpr ((List.nodup_append.mp (by rwa [Walk.isPath_def, Walk.support_append] at hpath)).2.1 |>
      fun _ => by
        rw [Walk.isPath_def, Walk.support_append] at hpath
        have h1 : (Walk.cons hadj qR').support = p :: qR'.support := rfl
        rw [h1, List.nodup_cons]
        have hnd := List.nodup_append.mp hpath
        refine ⟨fun hp_mem => hnd.2.2 p (Walk.end_mem_support qL) p hp_mem rfl, ?_⟩
        simpa [Walk.support_cons] using hnd.2.1)
  have hpy : p ≠ y := by
    intro heq; subst heq
    exact ((Walk.cons_isPath_iff hadj qR').mp hdrop).2 (Walk.end_mem_support qR')
  exact ⟨hadj.ne, hpy⟩

private lemma exists_isFirstStepFrom {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (Q : PathPiece G) {p y : V}
    (hy : y = Q.fst ∨ y = Q.snd) (hp : p ∈ Q.walk.support) (hpy : p ≠ y) :
    ∃ w₁ : V, IsFirstStepFrom Q p y w₁ := by
  have horient : ∃ (z : V) (q : G.Walk z y),
      q.IsPath ∧ ((Q.fst = z ∧ Q.snd = y) ∨ (Q.fst = y ∧ Q.snd = z)) ∧
      Q.walk.toSubgraph.edgeSet = q.toSubgraph.edgeSet ∧
      (∀ u, u ∈ Q.walk.support ↔ u ∈ q.support) := by
    rcases hy with rfl | rfl
    · exact ⟨Q.snd, Q.walk.reverse, Q.isPath.reverse, Or.inr ⟨rfl, rfl⟩,
        congrArg Subgraph.edgeSet (Walk.toSubgraph_reverse Q.walk).symm,
        fun u => by simp [Walk.support_reverse]⟩
    · exact ⟨Q.fst, Q.walk, Q.isPath, Or.inl ⟨rfl, rfl⟩, rfl, fun _ => Iff.rfl⟩
  rcases horient with ⟨z, q, hq, hends, hE, hS⟩
  have hpq : p ∈ q.support := (hS p).mp hp
  let qL := q.takeUntil p hpq
  let qR := q.dropUntil p hpq
  have hspec : qL.append qR = q := q.take_spec hpq
  cases hqR : qR with
  | nil => exact absurd (Walk.Nil.eq (hqR ▸ Walk.Nil.nil)) hpy
  | @cons _ w₁ _ hadj qR' =>
    refine ⟨w₁, z, qL, hadj, qR', ?_, hends, ?_, ?_⟩
    · rw [← hqR, hspec]; exact hq
    · rw [← hqR, hspec]; exact hE
    · intro u; rw [← hqR, hspec]; exact hS u

private lemma isFirstStepFrom_same_path_eq {V : Type*} {G : SimpleGraph V}
    {Q : PathPiece G} {p y₁ y₂ w : V}
    (h1 : IsFirstStepFrom Q p y₁ w) (h2 : IsFirstStepFrom Q p y₂ w) :
    y₁ = y₂ := by
  classical
  by_contra hne
  rcases h1 with ⟨z₁, qL₁, hadj₁, qR₁', hpath₁, hends₁, hE₁, _⟩
  rcases h2 with ⟨z₂, qL₂, hadj₂, qR₂', hpath₂, hends₂, hE₂, _⟩
  have hswap : z₁ = y₂ ∧ z₂ = y₁ := by
    rcases hends₁ with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ <;> rcases hends₂ with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩
    · exact absurd (hb1.symm.trans hb2) hne
    · exact ⟨ha1.symm.trans ha2, hb2.symm.trans hb1⟩
    · exact ⟨hb1.symm.trans hb2, ha2.symm.trans ha1⟩
    · exact absurd (ha1.symm.trans ha2) hne
  rcases hswap with ⟨rfl, rfl⟩
  have hmem : s(p, w) ∈ (qL₁.append (Walk.cons hadj₁ qR₁')).edges := by
    rw [Walk.edges_append, Walk.edges_cons, List.mem_append]; exact Or.inr List.mem_cons_self
  have hmem₂ : s(p, w) ∈ (qL₂.append (Walk.cons hadj₂ qR₂')).edges := by
    rw [← Walk.mem_edges_toSubgraph, ← hE₂, hE₁, Walk.mem_edges_toSubgraph]; exact hmem
  -- Actually `qL₂.append (Walk.cons hadj₂ qR₂')` has the same edge set as `(qL₁.append ...).reverse`
  -- and both are simple paths between `y₁` and `y₂`! So they are equal walks!
  -- Wait: simpler! In a simple path, `s(p, w)` determines the direction from `p` to `w`:
  -- Wait: `w` is in `qR₁'.support` (on the `y₁`-side of `p`), AND in `qR₂'.support` (on the `y₂`-side of `p`).
  -- Since `p` has only 2 edges in `Q`, wait: `w` can't be on BOTH sides of `p`!
  -- Prove directly: every edge of `qL₁` is in `Q`, so `(qL₁.reverse)` is a path from `p` to `y₂` avoiding `qR₁'`;
  -- in fact `Q.walk` has support nodup, and `s(p, w)` appears in `qR₁` (after `p` toward `y₁`) and in `qR₂` (after `p` toward `y₂`).
  -- Cleanest: prove two paths with the SAME endpoints `a → b` and SAME edgeSet have the SAME walk!
  have hwalk_eq : ∀ {a b : V} (r₁ r₂ : G.Walk a b), r₁.IsPath → r₂.IsPath →
      r₁.toSubgraph.edgeSet = r₂.toSubgraph.edgeSet → r₁ = r₂ := by
    intro a b r₁
    induction r₁ with
    | @nil u =>
      intro r₂ hr₁ hr₂ hEq
      cases r₂ with
      | nil => rfl
      | @cons _ d _ h r₂' =>
        exfalso
        have hm : s(u, d) ∈ (Walk.cons h r₂').toSubgraph.edgeSet := by
          rw [Walk.mem_edges_toSubgraph, Walk.edges_cons]; exact List.mem_cons_self
        rw [← hEq, Walk.mem_edges_toSubgraph] at hm; simp at hm
    | @cons a c b h₁ r₁' ih =>
      intro r₂ hr₁ hr₂ hEq
      have hiff₁ := (Walk.cons_isPath_iff h₁ r₁').mp hr₁
      cases r₂ with
      | nil =>
        exfalso
        have hm : s(a, c) ∈ (Walk.cons h₁ r₁').toSubgraph.edgeSet := by
          rw [Walk.mem_edges_toSubgraph, Walk.edges_cons]; exact List.mem_cons_self
        rw [hEq, Walk.mem_edges_toSubgraph] at hm; simp at hm
      | @cons _ d _ h₂ r₂' =>
        have hiff₂ := (Walk.cons_isPath_iff h₂ r₂').mp hr₂
        have hcd : c = d := by
          have hm : s(a, c) ∈ (Walk.cons h₂ r₂').toSubgraph.edgeSet := by
            rw [← hEq, Walk.mem_edges_toSubgraph, Walk.edges_cons]; exact List.mem_cons_self
          rw [Walk.mem_edges_toSubgraph, Walk.edges_cons, List.mem_cons] at hm
          rcases hm with heq | hmem
          · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
            rcases heq with ⟨_, h⟩ | ⟨_, h⟩
            · exact h
            · exact absurd h h₁.ne.symm
          · exfalso; exact hiff₂.2 (Walk.fst_mem_support_of_mem_edges r₂' hmem)
        subst hcd
        congr 1
        apply ih r₂' hiff₁.1 hiff₂.1
        ext e
        have h1not : s(a, c) ∉ r₁'.toSubgraph.edgeSet := by
          rw [Walk.mem_edges_toSubgraph]; intro hm; exact hiff₁.2 (Walk.fst_mem_support_of_mem_edges r₁' hm)
        have h2not : s(a, c) ∉ r₂'.toSubgraph.edgeSet := by
          rw [Walk.mem_edges_toSubgraph]; intro hm; exact hiff₂.2 (Walk.fst_mem_support_of_mem_edges r₂' hm)
        have hEq' : e ∈ (Walk.cons h₁ r₁').toSubgraph.edgeSet ↔ e ∈ (Walk.cons h₂ r₂').toSubgraph.edgeSet := by
          rw [hEq]
        simp only [Walk.mem_edges_toSubgraph, Walk.edges_cons, List.mem_cons] at hEq'
        by_cases he : e = s(a, c)
        · subst he; exact ⟨fun h => absurd h h1not, fun h => absurd h h2not⟩
        · simpa [Walk.mem_edges_toSubgraph, he] using hEq'
  have hrev_eq : (qL₁.append (Walk.cons hadj₁ qR₁')).reverse = qL₂.append (Walk.cons hadj₂ qR₂') := by
    apply hwalk_eq _ _ hpath₁.reverse hpath₂
    rw [Walk.toSubgraph_reverse, ← hE₁, hE₂]
  -- Look at the position of `w` relative to `p` in `qL₂.append (cons hadj₂ qR₂')`!
  -- On RHS, `s(p, w)` is the FIRST edge of `cons hadj₂ qR₂'`, so `w ∉ qL₂.support` (except `w ≠ p`).
  -- Actually in `hrev_eq`, `(qL₁.append (cons hadj₁ qR₁')).reverse = (cons hadj₁ qR₁').reverse.append qL₁.reverse`.
  -- So `w` appears BEFORE `p` on LHS, and AFTER `p` on RHS!
  -- Even simpler: compare `takeUntil p` on both sides of `hrev_eq`!
  -- Wait: on LHS = `(qR₁'.reverse.concat hadj₁.symm).append qL₁.reverse`, `w` is in `qR₁'.reverse.support`,
  -- and `p ∉ qR₁'.support`, so `w` is in `(LHS).takeUntil p`!
  -- On RHS = `qL₂.append (cons hadj₂ qR₂')`, `(RHS).takeUntil p = qL₂`, and `w ∉ qL₂.support`!
  have hnd₁ := hpath₁.support_nodup
  rw [Walk.support_append, Walk.support_cons, List.tail_cons, List.nodup_append] at hnd₁
  have hnd₂ := hpath₂.support_nodup
  rw [Walk.support_append, Walk.support_cons, List.tail_cons, List.nodup_append] at hnd₂
  have hp_not_qR₁' : p ∉ qR₁'.support := fun hp => hnd₁.2.2 p (Walk.end_mem_support qL₁) p hp rfl
  have hw_not_qL₂ : w ∉ qL₂.support := fun hw => hnd₂.2.2 w hw w (Walk.start_mem_support qR₂') rfl
  -- Prove `takeUntil p` of `a.append b` when `a.IsPath` is `a`:
  have htake : ∀ {u w₀ v : V} (r : G.Walk u w₀) (s : G.Walk w₀ v), r.IsPath →
      ∀ hm : w₀ ∈ (r.append s).support, (r.append s).takeUntil w₀ hm = r := by
    intro u w₀ v r
    induction r with
    | nil => intro _ _ _; simp
    | @cons x y w₁ h r' ih =>
      intro s hr hm
      have hiff := (Walk.cons_isPath_iff h r').mp hr
      have hxp : x ≠ w₁ := fun heq => hiff.2 (heq ▸ Walk.end_mem_support r')
      simp only [Walk.cons_append, Walk.takeUntil, dif_neg hxp]
      exact congrArg (Walk.cons h) (ih s hiff.1 _)
  have hqL₂_path : qL₂.IsPath := by
    rw [Walk.isPath_def]; exact hnd₂.1
  have hqR₁_rev_path : (Walk.cons hadj₁ qR₁').reverse.IsPath := by
    apply Walk.IsPath.reverse
    rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
    exact ⟨hp_not_qR₁', hnd₁.2.1⟩
  have hm_lhs : p ∈ ((Walk.cons hadj₁ qR₁').reverse.append qL₁.reverse).support := by
    rw [Walk.support_append, List.mem_append]; exact Or.inl (Walk.end_mem_support _)
  have hrev_lhs : (qL₁.append (Walk.cons hadj₁ qR₁')).reverse =
      (Walk.cons hadj₁ qR₁').reverse.append qL₁.reverse := Walk.reverse_append _ _
  have hm_rhs : p ∈ (qL₂.append (Walk.cons hadj₂ qR₂')).support := by
    rw [Walk.support_append, List.mem_append]; exact Or.inl (Walk.end_mem_support _)
  have htake_eq : (Walk.cons hadj₁ qR₁').reverse = qL₂ := by
    have h1 := htake (Walk.cons hadj₁ qR₁').reverse qL₁.reverse hqR₁_rev_path hm_lhs
    have h2 := htake qL₂ (Walk.cons hadj₂ qR₂') hqL₂_path hm_rhs
    have hEq' : (Walk.cons hadj₁ qR₁').reverse.append qL₁.reverse = qL₂.append (Walk.cons hadj₂ qR₂') := by
      rw [← hrev_lhs, hrev_eq]
    have hcongr : ∀ {a b : V} {w₁ w₂ : G.Walk a b} (m₁ : p ∈ w₁.support) (m₂ : p ∈ w₂.support),
        w₁ = w₂ → w₁.takeUntil p m₁ = w₂.takeUntil p m₂ := by
      rintro _ _ w₁ _ _ _ rfl; rfl
    exact h1.symm.trans ((hcongr hm_lhs hm_rhs hEq').trans h2)
  have hw_in_qL₂ : w ∈ qL₂.support := by
    rw [← htake_eq, Walk.support_reverse, List.mem_reverse, Walk.support_cons]
    exact List.mem_cons_of_mem p (Walk.start_mem_support qR₁')
  exact hw_not_qL₂ hw_in_qL₂

private lemma flip_half_path {V : Type*} {G : SimpleGraph V}
    (Q : PathPiece G) {p y w₁ : V}
    (hstep : IsFirstStepFrom Q p y w₁)
    (hpy : G.Adj p y) (hnot : s(p, y) ∉ Q.walk.toSubgraph.edgeSet) :
    ∃ (z : V) (Q' : PathPiece G),
      ((Q.fst = z ∧ Q.snd = y) ∨ (Q.fst = y ∧ Q.snd = z)) ∧
      Q'.fst = z ∧ Q'.snd = w₁ ∧
      (∀ u, u ∈ Q'.walk.support ↔ u ∈ Q.walk.support) ∧
      Q'.walk.toSubgraph.edgeSet = insert s(p, y) (Q.walk.toSubgraph.edgeSet \ {s(p, w₁)}) ∧
      (∀ w₂, IsFirstStepFrom Q p z w₂ → IsFirstStepFrom Q' p z w₂) := by
  rcases hstep with ⟨z, qL, h_pw₁, qR', hpath, hends, hE, hS⟩
  have hnd := hpath.support_nodup
  rw [Walk.support_append, Walk.support_cons, List.tail_cons, List.nodup_append] at hnd
  have hqL_path : qL.IsPath := (Walk.isPath_def _).mpr hnd.1
  have hqR'_path : qR'.IsPath := (Walk.isPath_def _).mpr hnd.2.1
  have hp_not_qR' : p ∉ qR'.support := fun hp => hnd.2.2 p (Walk.end_mem_support qL) p hp rfl
  let qR_flip : G.Walk p w₁ := Walk.cons hpy qR'.reverse
  have hqR_flip_path : qR_flip.IsPath :=
    Walk.IsPath.cons hqR'_path.reverse (by simpa [Walk.support_reverse] using hp_not_qR')
  have hdisj_sup : qL.support.Disjoint qR_flip.support.tail := by
    intro u huL huR
    simp only [qR_flip, Walk.support_cons, List.tail_cons, Walk.support_reverse, List.mem_reverse] at huR
    exact hnd.2.2 u huL u huR rfl
  let q' : G.Walk z w₁ := qL.append qR_flip
  have hq'_path : q'.IsPath := isPath_append_of_disjoint hqL_path hqR_flip_path hdisj_sup
  have hzw₁ : z ≠ w₁ := by
    intro h; subst h
    have hw1_in_tail : z ∈ qR_flip.support.tail := by
      simp only [qR_flip, Walk.support_cons, List.tail_cons, Walk.support_reverse, List.mem_reverse]
      exact Walk.start_mem_support qR'
    exact hdisj_sup (Walk.start_mem_support qL) hw1_in_tail
  let Q' : PathPiece G := ⟨z, w₁, q', hq'_path, hzw₁⟩
  have hq'_edges : q'.toSubgraph.edgeSet = insert s(p, y) (Q.walk.toSubgraph.edgeSet \ {s(p, w₁)}) := by
    have hnd_e := hpath.isTrail.edges_nodup
    rw [Walk.edges_append, Walk.edges_cons, List.nodup_append] at hnd_e
    have hpw1_not_qL : s(p, w₁) ∉ qL.edges :=
      fun hm => hnd_e.2.2 _ hm _ List.mem_cons_self rfl
    have hpw1_not_qR' : s(p, w₁) ∉ qR'.edges := (List.nodup_cons.mp hnd_e.2.1).1
    ext e
    rw [hE]
    simp only [q', qR_flip, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff,
      Walk.mem_edges_toSubgraph, Walk.edges_append, Walk.edges_cons, Walk.edges_reverse,
      List.mem_append, List.mem_cons, List.mem_reverse]
    constructor
    · rintro (hL | rfl | hR)
      · exact Or.inr ⟨Or.inl hL, fun heq => hpw1_not_qL (heq ▸ hL)⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨Or.inr (Or.inr hR), fun heq => hpw1_not_qR' (heq ▸ hR)⟩
    · rintro (rfl | ⟨hL | rfl | hR, hne⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl hL
      · exact absurd rfl hne
      · exact Or.inr (Or.inr hR)
  have hq'_sup : ∀ u, u ∈ q'.support ↔ u ∈ Q.walk.support := by
    intro u
    rw [hS u]
    simp only [q', qR_flip, Walk.support_append, Walk.support_cons, List.tail_cons,
      Walk.support_reverse, List.mem_append, List.mem_reverse]
  refine ⟨z, Q', hends, rfl, rfl, hq'_sup, hq'_edges, ?_⟩
  intro w₂ hstep2
  have hpz : p ≠ z := (isFirstStepFrom_ne hstep2).2
  cases hqLr : qL.reverse with
  | nil => exact absurd (Walk.Nil.eq (hqLr ▸ Walk.Nil.nil)) hpz
  | @cons _ z₁ _ h_pz₁ qL' =>
    have hrev_orig : (qL.append (Walk.cons h_pw₁ qR')).reverse =
        (Walk.cons h_pw₁ qR').reverse.append (Walk.cons h_pz₁ qL') := by
      rw [Walk.reverse_append, hqLr]
    have hrev_new : q'.reverse = qR_flip.reverse.append (Walk.cons h_pz₁ qL') := by
      dsimp only [q']; rw [Walk.reverse_append, hqLr]
    have hw2_eq : w₂ = z₁ := by
      have hm2 := isFirstStepFrom_edge_mem hstep2
      rw [hE, Walk.mem_edges_toSubgraph, ← List.mem_reverse, ← Walk.edges_reverse, hrev_orig] at hm2
      have hne_yz : y ≠ z := by
        rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Q.ne_ends.symm
        · exact Q.ne_ends
      have hw2_ne_w1 : w₂ ≠ w₁ := by
        intro heq; subst heq
        have hstep1 : IsFirstStepFrom Q p y w₂ := ⟨z, qL, h_pw₁, qR', hpath, hends, hE, hS⟩
        exact hne_yz (isFirstStepFrom_same_path_eq hstep1 hstep2)
      rw [Walk.edges_append, Walk.edges_reverse, List.mem_append, List.mem_reverse,
        Walk.edges_cons, Walk.edges_cons, List.mem_cons, List.mem_cons] at hm2
      rcases hm2 with (heq | hm_qR') | (heq | hm_qL')
      · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
        rcases heq with ⟨_, h⟩ | ⟨h, _⟩
        · exact absurd h hw2_ne_w1
        · exact absurd h h_pw₁.ne
      · exfalso; exact hp_not_qR' (Walk.fst_mem_support_of_mem_edges qR' hm_qR')
      · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
        rcases heq with ⟨_, h⟩ | ⟨h, _⟩
        · exact h
        · exact absurd h h_pz₁.ne
      · exfalso
        have hqL_rev_path : (Walk.cons h_pz₁ qL').IsPath := hqLr ▸ hqL_path.reverse
        exact ((Walk.cons_isPath_iff h_pz₁ qL').mp hqL_rev_path).2
          (Walk.fst_mem_support_of_mem_edges qL' hm_qL')
    subst hw2_eq
    refine ⟨w₁, qR_flip.reverse, h_pz₁, qL', ?_, Or.inr ⟨rfl, rfl⟩, ?_, ?_⟩
    · rw [← hrev_new]; exact hq'_path.reverse
    · change q'.toSubgraph.edgeSet = _; rw [← hrev_new, Walk.toSubgraph_reverse]
    · intro u; change u ∈ q'.support ↔ _; rw [← hrev_new, Walk.support_reverse, List.mem_reverse]

private theorem absorb_chain {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (m : ℕ) :
    ∀ (L : List (PathPiece G)) (_hL : PairwiseEdgeDisj L)
      (p : V) (w : Fin (m + 1) → V) (idx : Fin (m + 1) → Fin L.length),
      Function.Injective w →
      (∀ i, w i ≠ p) →
      G.Adj p (w 0) →
      s(p, w 0) ∉ edgeUnion L →
      (∀ i : Fin (m + 1), w i = (L[idx i]).fst ∨ w i = (L[idx i]).snd) →
      (∀ (i : Fin m), IsFirstStepFrom (L[idx i.castSucc]) p (w i.castSucc) (w i.succ)) →
      p ∉ (L[idx (Fin.last m)]).walk.support →
      ∃ L' : List (PathPiece G),
        L'.length = L.length ∧
        PairwiseEdgeDisj L' ∧
        edgeUnion L' = insert s(p, w 0) (edgeUnion L) ∧
        endCount L' p = endCount L p + 1 ∧
        endCount L' (w 0) + 1 = endCount L (w 0) ∧
        (∀ v : V, v ≠ p → v ≠ w 0 → endCount L' v = endCount L v) := by
  induction m with
  | zero =>
    intro L hL p w idx _ hne_p hadj hnot hends _ hp_not
    let i0 : Fin L.length := idx 0
    let Q : PathPiece G := L[i0.val]
    have hQ_end : w 0 = Q.fst ∨ w 0 = Q.snd := hends 0
    have horient : ∃ (z : V) (q : G.Walk z (w 0)),
        q.IsPath ∧ ((Q.fst = z ∧ Q.snd = w 0) ∨ (Q.fst = w 0 ∧ Q.snd = z)) ∧
        Q.walk.toSubgraph.edgeSet = q.toSubgraph.edgeSet ∧ p ∉ q.support := by
      rcases hQ_end with h | h
      · exact ⟨Q.snd, Q.walk.reverse.copy rfl h.symm, by simpa using Q.isPath.reverse,
          Or.inr ⟨h.symm, rfl⟩, by simp,
          by simpa [Walk.support_reverse] using hp_not⟩
      · exact ⟨Q.fst, Q.walk.copy rfl h.symm, by simpa using Q.isPath,
          Or.inl ⟨rfl, h.symm⟩, by simp, by simpa using hp_not⟩
    rcases horient with ⟨z, q, hq, hQ_ends, hQ_edge, hp_not_q⟩
    have hext := extend_path_by_fresh_vertex q hq hadj.symm hp_not_q
    have hzp : z ≠ p := fun h => hp_not_q (h ▸ Walk.start_mem_support q)
    let Q' : PathPiece G := ⟨z, p, q.concat hadj.symm, hext.1, hzp⟩
    have hQ'_edge : Q'.walk.toSubgraph.edgeSet = insert s(p, w 0) Q.walk.toSubgraph.edgeSet := by
      change (q.concat hadj.symm).toSubgraph.edgeSet = _
      rw [hext.2.2, ← hQ_edge, Sym2.eq_swap]
    let L' := L.set i0.val Q'
    have hL'_disj : PairwiseEdgeDisj L' := by
      apply pairwiseEdgeDisj_set hL i0 Q'
      intro j hji
      rw [hQ'_edge, Set.disjoint_insert_left]
      refine ⟨fun hm => hnot (Set.mem_iUnion₂.mpr ⟨L[j.val], List.getElem_mem j.isLt, hm⟩), ?_⟩
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hji.symm) with hlt | hgt
      · exact List.pairwise_iff_getElem.mp hL i0.val j.val i0.isLt j.isLt hlt
      · exact (List.pairwise_iff_getElem.mp hL j.val i0.val j.isLt i0.isLt hgt).symm
    have hL'_union : edgeUnion L' = insert s(p, w 0) (edgeUnion L) := by
      rw [edgeUnion_set L i0 Q' hL, hQ'_edge]
      ext e
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_sdiff]
      have hQ_sub : Q.walk.toSubgraph.edgeSet ⊆ edgeUnion L :=
        fun x hx => Set.mem_iUnion₂.mpr ⟨Q, List.getElem_mem i0.isLt, hx⟩
      by_cases heQ : e ∈ Q.walk.toSubgraph.edgeSet
      · have heL := hQ_sub heQ; tauto
      · tauto
    have hQ_iff : ∀ v : V, (v = Q.fst ∨ v = Q.snd) ↔ (v = z ∨ v = w 0) := by
      intro v; rcases hQ_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2]; exact or_comm
    have hne_zw0 : z ≠ w 0 := by
      rcases hQ_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h1, ← h2]; exact Q.ne_ends
      · rw [← h1, ← h2]; exact Q.ne_ends.symm
    refine ⟨L', List.length_set, hL'_disj, hL'_union, ?_, ?_, ?_⟩
    · have hc := endCount_set L i0 Q' p
      have h1 : ¬(p = Q.fst ∨ p = Q.snd) := by rw [hQ_iff]; push Not; exact ⟨hzp.symm, (hne_p 0).symm⟩
      have h2 : p = Q'.fst ∨ p = Q'.snd := Or.inr rfl
      change endCount L' p + (if p = Q.fst ∨ p = Q.snd then 1 else 0) =
        endCount L p + (if p = Q'.fst ∨ p = Q'.snd then 1 else 0) at hc
      simp only [h1, h2, ↓reduceIte] at hc; omega
    · have hc := endCount_set L i0 Q' (w 0)
      have h1 : w 0 = Q.fst ∨ w 0 = Q.snd := (hQ_iff _).mpr (Or.inr rfl)
      have h2 : ¬(w 0 = Q'.fst ∨ w 0 = Q'.snd) := by push Not; exact ⟨hne_zw0.symm, hne_p 0⟩
      change endCount L' (w 0) + (if w 0 = Q.fst ∨ w 0 = Q.snd then 1 else 0) =
        endCount L (w 0) + (if w 0 = Q'.fst ∨ w 0 = Q'.snd then 1 else 0) at hc
      simp only [h1, h2, ↓reduceIte] at hc; omega
    · intro v hvp hvw0
      have hc := endCount_set L i0 Q' v
      have hiff : (v = Q.fst ∨ v = Q.snd) ↔ (v = Q'.fst ∨ v = Q'.snd) := by
        rw [hQ_iff]; simp only [Q', hvw0, hvp, or_false]
      change endCount L' v + (if v = Q.fst ∨ v = Q.snd then 1 else 0) =
        endCount L v + (if v = Q'.fst ∨ v = Q'.snd then 1 else 0) at hc
      by_cases hvz : v = Q.fst ∨ v = Q.snd
      · have hvz' := hiff.mp hvz; simp only [hvz, hvz', ↓reduceIte] at hc; omega
      · have hvz' : ¬(v = Q'.fst ∨ v = Q'.snd) := fun h => hvz (hiff.mpr h)
        simp only [hvz, hvz', ↓reduceIte] at hc; omega
  | succ m ih =>
    intro L hL p w idx hw_inj hne_p hadj hnot hends hsteps hp_not
    let i0 : Fin L.length := idx 0
    let Q₀ : PathPiece G := L[i0.val]
    have h01_fin : (0 : Fin (m + 2)) ≠ 1 := by intro h; have := congrArg Fin.val h; simp at this
    have hne_01 : w 0 ≠ w 1 := fun h => h01_fin (hw_inj h)
    have hstep0 : IsFirstStepFrom Q₀ p (w 0) (w 1) := hsteps 0
    have hnot_Q0 : s(p, w 0) ∉ Q₀.walk.toSubgraph.edgeSet :=
      fun hm => hnot (Set.mem_iUnion₂.mpr ⟨Q₀, List.getElem_mem i0.isLt, hm⟩)
    obtain ⟨z, Q₀', hQ0_ends, hQ0'_fst, hQ0'_snd, hQ0'_sup, hQ0'_edge, hQ0'_other⟩ :=
      flip_half_path Q₀ hstep0 hadj hnot_Q0
    let L₁ : List (PathPiece G) := L.set i0.val Q₀'
    have hL₁_len : L₁.length = L.length := List.length_set
    have hpw1_in_Q0 : s(p, w 1) ∈ Q₀.walk.toSubgraph.edgeSet := isFirstStepFrom_edge_mem hstep0
    have hL₁_disj : PairwiseEdgeDisj L₁ := by
      apply pairwiseEdgeDisj_set hL i0 Q₀'
      intro j hji
      rw [hQ0'_edge, Set.disjoint_insert_left]
      refine ⟨fun hm => hnot (Set.mem_iUnion₂.mpr ⟨L[j.val], List.getElem_mem j.isLt, hm⟩), ?_⟩
      have hd : Disjoint Q₀.walk.toSubgraph.edgeSet (L[j.val]).walk.toSubgraph.edgeSet := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hji.symm) with hlt | hgt
        · exact List.pairwise_iff_getElem.mp hL i0.val j.val i0.isLt j.isLt hlt
        · exact (List.pairwise_iff_getElem.mp hL j.val i0.val j.isLt i0.isLt hgt).symm
      exact hd.mono_left Set.sdiff_subset
    have hne_edge_10 : s(p, w 1) ≠ s(p, w 0) := by
      intro h
      simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
      rcases h with ⟨_, h'⟩ | ⟨h', _⟩
      · exact hne_01 h'.symm
      · exact absurd h' (hne_p 0).symm
    have hL₁_union : edgeUnion L₁ = insert s(p, w 0) (edgeUnion L \ {s(p, w 1)}) := by
      rw [edgeUnion_set L i0 Q₀' hL, hQ0'_edge]
      ext e
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
      have hQ0_sub : Q₀.walk.toSubgraph.edgeSet ⊆ edgeUnion L :=
        fun x hx => Set.mem_iUnion₂.mpr ⟨Q₀, List.getElem_mem i0.isLt, hx⟩
      by_cases heQ0 : e ∈ Q₀.walk.toSubgraph.edgeSet
      · have heL := hQ0_sub heQ0
        by_cases he1 : e = s(p, w 1)
        · subst he1
          constructor
          · rintro ((h0 | ⟨_, hne⟩) | ⟨_, hnq⟩)
            · exact absurd h0 hne_edge_10
            · exact absurd rfl hne
            · exact absurd heQ0 hnq
          · rintro (h0 | ⟨_, hne⟩)
            · exact absurd h0 hne_edge_10
            · exact absurd rfl hne
        · exact ⟨fun _ => Or.inr ⟨heL, he1⟩, fun _ => Or.inl (Or.inr ⟨heQ0, he1⟩)⟩
      · by_cases he1 : e = s(p, w 1)
        · subst he1; exact absurd hpw1_in_Q0 heQ0
        · constructor
          · rintro ((h0 | ⟨hQ, _⟩) | ⟨hL', _⟩)
            · exact Or.inl h0
            · exact absurd hQ heQ0
            · exact Or.inr ⟨hL', he1⟩
          · rintro (h0 | ⟨hL', _⟩)
            · exact Or.inl (Or.inl h0)
            · exact Or.inr ⟨hL', heQ0⟩
    have hpw1_adj : G.Adj p (w 1) := Q₀.walk.toSubgraph.adj_sub hpw1_in_Q0
    have hpw1_not_L1 : s(p, w 1) ∉ edgeUnion L₁ := by
      rw [hL₁_union, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
      rintro (heq | ⟨_, hne⟩)
      · exact hne_edge_10 heq
      · exact hne rfl
    let idx' : Fin (m + 1) → Fin L₁.length := fun i => ⟨(idx i.succ).val, by rw [hL₁_len]; exact (idx i.succ).isLt⟩
    let w' : Fin (m + 1) → V := fun i => w i.succ
    have hne_w0_w : ∀ i : Fin (m + 1), w i.succ ≠ w 0 :=
      fun i h => absurd (hw_inj h) (Fin.succ_ne_zero i)
    have hget_fin : ∀ {a b : Fin L.length}, a = b → L[a] = L[b] := by
      intro a b h; cases h; rfl
    have hidx'_get : ∀ i : Fin (m + 1),
        (idx i.succ = i0 ∧ L₁[idx' i] = Q₀' ∧ w i.succ = z) ∨
        (idx i.succ ≠ i0 ∧ L₁[idx' i] = L[idx i.succ]) := by
      intro i
      by_cases hi : idx i.succ = i0
      · left
        have hval : (idx i.succ).val = i0.val := congrArg Fin.val hi
        have hget : L₁[idx' i] = Q₀' := by
          change (L.set i0.val Q₀')[(idx i.succ).val]'(by rw [List.length_set]; exact (idx i.succ).isLt) = Q₀'
          simp [hval]
        have hwz : w i.succ = z := by
          have hend := hends i.succ
          rw [hget_fin hi] at hend
          change w i.succ = Q₀.fst ∨ w i.succ = Q₀.snd at hend
          rcases hQ0_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2] at hend; exact hend.resolve_right (hne_w0_w i)
          · rw [h1, h2] at hend; exact hend.resolve_left (hne_w0_w i)
        exact ⟨hi, hget, hwz⟩
      · right
        refine ⟨hi, ?_⟩
        change (L.set i0.val Q₀')[(idx i.succ).val]'(by rw [List.length_set]; exact (idx i.succ).isLt) =
          L[(idx i.succ).val]
        exact List.getElem_set_ne (Fin.val_ne_of_ne hi).symm _
    have h_ih_ends : ∀ i : Fin (m + 1), w' i = (L₁[idx' i]).fst ∨ w' i = (L₁[idx' i]).snd := by
      intro i
      rcases hidx'_get i with ⟨_, hget, hwz⟩ | ⟨_, hget⟩
      · rw [hget, hQ0'_fst]; exact Or.inl hwz
      · rw [hget]; exact hends i.succ
    have h_ih_steps : ∀ i : Fin m,
        IsFirstStepFrom (L₁[idx' i.castSucc]) p (w' i.castSucc) (w' i.succ) := by
      intro i
      have hstep_i := hsteps i.succ
      have hcs : i.castSucc.succ = i.succ.castSucc := (Fin.succ_castSucc i).symm
      have hL_cs : L[idx i.castSucc.succ] = L[idx i.succ.castSucc] := hget_fin (congrArg idx hcs)
      have hw_cs : w i.castSucc.succ = w i.succ.castSucc := congrArg w hcs
      rcases hidx'_get i.castSucc with ⟨hi, hget, hwz⟩ | ⟨_, hget⟩
      · rw [hget]; change IsFirstStepFrom Q₀' p (w i.castSucc.succ) (w i.succ.succ)
        rw [hwz]; apply hQ0'_other; rw [← hwz]
        have hgetL : L[idx i.succ.castSucc] = Q₀ := hL_cs.symm.trans (hget_fin hi)
        rw [hgetL, ← hw_cs] at hstep_i; exact hstep_i
      · rw [hget]; change IsFirstStepFrom (L[idx i.castSucc.succ]) p (w i.castSucc.succ) (w i.succ.succ)
        rw [hL_cs, hw_cs]; exact hstep_i
    have h_ih_not : p ∉ (L₁[idx' (Fin.last m)]).walk.support := by
      have hlast : (Fin.last m).succ = Fin.last (m + 1) := Fin.succ_last m
      have hL_last : L[idx (Fin.last m).succ] = L[idx (Fin.last (m + 1))] := hget_fin (congrArg idx hlast)
      rcases hidx'_get (Fin.last m) with ⟨hi, hget, _⟩ | ⟨_, hget⟩
      · rw [hget]; intro hm
        have hm0 := (hQ0'_sup p).mp hm
        have hgetL : L[idx (Fin.last (m + 1))] = Q₀ := hL_last.symm.trans (hget_fin hi)
        rw [← hgetL] at hm0; exact hp_not hm0
      · rw [hget]; change p ∉ (L[idx (Fin.last m).succ]).walk.support
        rw [hL_last]; exact hp_not
    obtain ⟨L₂, hL₂_len, hL₂_disj, hL₂_union, hL₂_p, hL₂_w1, hL₂_other⟩ :=
      ih L₁ hL₁_disj p w' idx' (fun a b h => Fin.succ_injective _ (hw_inj h))
        (fun i => hne_p i.succ) hpw1_adj hpw1_not_L1 h_ih_ends h_ih_steps h_ih_not
    have hQ0_iff : ∀ v : V, (v = Q₀.fst ∨ v = Q₀.snd) ↔ (v = z ∨ v = w 0) := by
      intro v; rcases hQ0_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2]; exact or_comm
    have hQ0'_iff : ∀ v : V, (v = Q₀'.fst ∨ v = Q₀'.snd) ↔ (v = z ∨ v = w 1) := by
      intro v; rw [hQ0'_fst, hQ0'_snd]
    have hne_zw0 : z ≠ w 0 := by
      rcases hQ0_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h1, ← h2]; exact Q₀.ne_ends
      · rw [← h1, ← h2]; exact Q₀.ne_ends.symm
    have hne_zw1 : z ≠ w 1 := by rw [← hQ0'_fst, ← hQ0'_snd]; exact Q₀'.ne_ends
    have hend1_w0 : endCount L₁ (w 0) + 1 = endCount L (w 0) := by
      have hc := endCount_set L i0 Q₀' (w 0)
      have h1 : w 0 = Q₀.fst ∨ w 0 = Q₀.snd := (hQ0_iff _).mpr (Or.inr rfl)
      have h2 : ¬(w 0 = Q₀'.fst ∨ w 0 = Q₀'.snd) := by rw [hQ0'_iff]; push Not; exact ⟨hne_zw0.symm, hne_01⟩
      change endCount L₁ (w 0) + (if w 0 = Q₀.fst ∨ w 0 = Q₀.snd then 1 else 0) =
        endCount L (w 0) + (if w 0 = Q₀'.fst ∨ w 0 = Q₀'.snd then 1 else 0) at hc
      simp only [h1, h2, ↓reduceIte] at hc; omega
    have hend1_w1 : endCount L₁ (w 1) = endCount L (w 1) + 1 := by
      have hc := endCount_set L i0 Q₀' (w 1)
      have h1 : ¬(w 1 = Q₀.fst ∨ w 1 = Q₀.snd) := by rw [hQ0_iff]; push Not; exact ⟨hne_zw1.symm, hne_01.symm⟩
      have h2 : w 1 = Q₀'.fst ∨ w 1 = Q₀'.snd := (hQ0'_iff _).mpr (Or.inr rfl)
      change endCount L₁ (w 1) + (if w 1 = Q₀.fst ∨ w 1 = Q₀.snd then 1 else 0) =
        endCount L (w 1) + (if w 1 = Q₀'.fst ∨ w 1 = Q₀'.snd then 1 else 0) at hc
      simp only [h1, h2, ↓reduceIte] at hc; omega
    have hend1_other : ∀ v : V, v ≠ w 0 → v ≠ w 1 → endCount L₁ v = endCount L v := by
      intro v hv0 hv1
      have hc := endCount_set L i0 Q₀' v
      have hiff : (v = Q₀.fst ∨ v = Q₀.snd) ↔ (v = Q₀'.fst ∨ v = Q₀'.snd) := by
        rw [hQ0_iff, hQ0'_iff]; simp [hv0, hv1]
      change endCount L₁ v + (if v = Q₀.fst ∨ v = Q₀.snd then 1 else 0) =
        endCount L v + (if v = Q₀'.fst ∨ v = Q₀'.snd then 1 else 0) at hc
      by_cases hv : v = Q₀.fst ∨ v = Q₀.snd
      · have hv' := hiff.mp hv; simp only [hv, hv', ↓reduceIte] at hc; omega
      · have hv' : ¬(v = Q₀'.fst ∨ v = Q₀'.snd) := fun h => hv (hiff.mpr h)
        simp only [hv, hv', ↓reduceIte] at hc; omega
    refine ⟨L₂, hL₂_len.trans hL₁_len, hL₂_disj, ?_, ?_, ?_, ?_⟩
    · rw [hL₂_union, hL₁_union]
      ext e
      simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
      have hpw1_in_L : s(p, w 1) ∈ edgeUnion L :=
        Set.mem_iUnion₂.mpr ⟨Q₀, List.getElem_mem i0.isLt, hpw1_in_Q0⟩
      by_cases he : e = s(p, w 1)
      · subst he; exact ⟨fun _ => Or.inr hpw1_in_L, fun _ => Or.inl rfl⟩
      · constructor
        · rintro (h1 | h0 | ⟨hL', _⟩)
          · exact absurd h1 he
          · exact Or.inl h0
          · exact Or.inr hL'
        · rintro (h0 | hL')
          · exact Or.inr (Or.inl h0)
          · exact Or.inr (Or.inr ⟨hL', he⟩)
    · rw [hL₂_p, hend1_other p (hne_p 0).symm (hne_p 1).symm]
    · rw [hL₂_other (w 0) (hne_p 0) hne_01, hend1_w0]
    · intro v hvp hv0
      by_cases hv1 : v = w 1
      · rw [hv1]
        have h1 : endCount L₂ (w 1) + 1 = endCount L₁ (w 1) := hL₂_w1
        omega
      · rw [hL₂_other v hvp hv1, hend1_other v hv0 hv1]

/-- **Generalized Fan Absorption (`absorb_one_of_gt_passing`)**:
If `S` is a finset of uncovered neighbors of `u` all having `endCount L x ≥ 1`, and the number of
passing neighbors of `u` in `L` is strictly less than `S.card`, then SOME `x ∈ S` can be absorbed
towards `u` without increasing `L.length`. -/
private theorem absorb_one_of_gt_passing {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (L : List (PathPiece G)) (hL : PairwiseEdgeDisj L) (u : V)
    (S P : Finset V)
    (hS_adj : ∀ x ∈ S, G.Adj u x)
    (hS_not : ∀ x ∈ S, s(u, x) ∉ edgeUnion L)
    (hS_pos : ∀ x ∈ S, 1 ≤ endCount L x)
    (hP_cov : ∀ w : V, s(u, w) ∈ edgeUnion L → endCount L w = 0 → w ∈ P)
    (hcard : P.card < S.card) :
    ∃ x ∈ S, ∃ L' : List (PathPiece G),
      L'.length = L.length ∧
      PairwiseEdgeDisj L' ∧
      edgeUnion L' = insert s(u, x) (edgeUnion L) ∧
      endCount L' u = endCount L u + 1 ∧
      endCount L' x + 1 = endCount L x ∧
      (∀ v : V, v ≠ u → v ≠ x → endCount L' v = endCount L v) := by
  classical
  let Dom := {v : V // v ≠ u ∧ 1 ≤ endCount L v}
  have hex_idx : ∀ v : Dom, ∃ i : Fin L.length, v.val = (L[i.val]).fst ∨ v.val = (L[i.val]).snd := by
    intro v
    have hpos : 0 < L.countP (fun Q => decide (v.val = Q.fst ∨ v.val = Q.snd)) := by
      have := v.property.2; unfold endCount at this; omega
    obtain ⟨Q, hQL, hQv⟩ := List.countP_pos_iff.mp hpos
    rw [List.mem_iff_getElem] at hQL
    rcases hQL with ⟨i, hi, rfl⟩
    exact ⟨⟨i, hi⟩, of_decide_eq_true hQv⟩
  choose idx hidx using hex_idx
  have hex_step : ∀ v : Dom, ∃ o : Option V,
      (o = none ∧ u ∉ (L[idx v]).walk.support) ∨
      (∃ w : V, o = some w ∧ IsFirstStepFrom (L[idx v]) u v.val w) := by
    intro v
    by_cases hu : u ∈ (L[idx v]).walk.support
    · obtain ⟨w, hw⟩ := exists_isFirstStepFrom (L[idx v]) (hidx v) hu v.property.1.symm
      exact ⟨some w, Or.inr ⟨w, rfl, hw⟩⟩
    · exact ⟨none, Or.inl ⟨rfl, hu⟩⟩
  choose step hstep using hex_step
  have hstep_inj : ∀ v₁ v₂ : Dom, ∀ w : V, step v₁ = some w → step v₂ = some w → v₁ = v₂ := by
    intro v₁ v₂ w h1 h2
    rcases hstep v₁ with ⟨hn, _⟩ | ⟨w₁, hs1, hfs1⟩
    · rw [hn] at h1; cases h1
    · rcases hstep v₂ with ⟨hn, _⟩ | ⟨w₂, hs2, hfs2⟩
      · rw [hn] at h2; cases h2
      · rw [hs1] at h1; rw [hs2] at h2
        have hw1 : w₁ = w := Option.some.inj h1
        have hw2 : w₂ = w := Option.some.inj h2
        subst hw1; subst hw2
        by_cases hidx_eq : idx v₁ = idx v₂
        · have hget : L[idx v₁] = L[idx v₂] := by
            have : ∀ {a b : Fin L.length}, a = b → L[a.val] = L[b.val] := by
              intro a b hab; cases hab; rfl
            exact this hidx_eq
          rw [hget] at hfs1
          exact Subtype.ext (isFirstStepFrom_same_path_eq hfs1 hfs2)
        · exfalso
          have hm1 := isFirstStepFrom_edge_mem hfs1
          have hm2 := isFirstStepFrom_edge_mem hfs2
          have hd : Disjoint (L[idx v₁]).walk.toSubgraph.edgeSet (L[idx v₂]).walk.toSubgraph.edgeSet := by
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hidx_eq) with hlt | hgt
            · exact List.pairwise_iff_getElem.mp hL (idx v₁).val (idx v₂).val (idx v₁).isLt (idx v₂).isLt hlt
            · exact (List.pairwise_iff_getElem.mp hL (idx v₂).val (idx v₁).val (idx v₂).isLt (idx v₁).isLt hgt).symm
          exact Set.disjoint_left.mp hd hm1 hm2
  have hstep_edge : ∀ v : Dom, ∀ w : V, step v = some w → s(u, w) ∈ edgeUnion L ∧ w ≠ u := by
    intro v w hw
    rcases hstep v with ⟨hn, _⟩ | ⟨w₁, hs, hfs⟩
    · rw [hn] at hw; cases hw
    · rw [hs] at hw; have := Option.some.inj hw; subst this
      exact ⟨Set.mem_iUnion₂.mpr ⟨L[idx v], List.getElem_mem (idx v).isLt, isFirstStepFrom_edge_mem hfs⟩,
        (isFirstStepFrom_ne hfs).1.symm⟩
  have hS_not_range : ∀ x ∈ S, ∀ v : Dom, step v ≠ some x := by
    intro x hx v hv
    exact hS_not x hx (hstep_edge v x hv).1
  -- Advance function: Sum.inl nextDom | Sum.inr none (success!) | Sum.inr (some w) (stuck at w ∈ P)
  let advance (v : Dom) : Sum Dom (Option V) :=
    match h : step v with
    | none => Sum.inr none
    | some w =>
      if hp : 1 ≤ endCount L w then
        Sum.inl ⟨w, (hstep_edge v w h).2, hp⟩
      else
        Sum.inr (some w)
  have hadv_inl : ∀ v v' : Dom, advance v = Sum.inl v' → step v = some v'.val := by
    intro v v' h
    dsimp only [advance] at h
    split at h
    · cases h
    · rename_i w hw
      split at h
      · have h' := Sum.inl.inj h
        rw [← h']; exact hw
      · cases h
  have hadv_some : ∀ v : Dom, ∀ w : V, advance v = Sum.inr (some w) → step v = some w ∧ w ∈ P := by
    intro v w h
    dsimp only [advance] at h
    split at h
    · cases h
    · rename_i w' hw'
      split at h
      · cases h
      · rename_i h0
        have hw_eq : w' = w := Option.some.inj (Sum.inr.inj h)
        subst hw_eq
        refine ⟨hw', hP_cov w' (hstep_edge v w' hw').1 (by omega)⟩
  have hadv_none : ∀ v : Dom, advance v = Sum.inr none → u ∉ (L[idx v]).walk.support := by
    intro v h
    dsimp only [advance] at h
    split at h
    · rename_i hn
      rcases hstep v with ⟨_, hnot⟩ | ⟨w, hs, _⟩
      · exact hnot
      · rw [hs] at hn; cases hn
    · split at h <;> cases h
  -- Iterate `advance` from any `x₀ : Dom`
  let trace (x₀ : Dom) : ℕ → Sum Dom (Option V) :=
    fun k => Nat.rec (Sum.inl x₀) (fun _ acc => match acc with | Sum.inl v => advance v | Sum.inr r => Sum.inr r) k
  have htrace_inj_same : ∀ (x₁ x₂ : Dom), x₁.val ∈ S → x₂.val ∈ S →
      ∀ (a b : ℕ) (v : Dom), trace x₁ a = Sum.inl v → trace x₂ b = Sum.inl v → a = b ∧ x₁ = x₂ := by
    intro x₁ x₂ hx₁ hx₂ a
    induction a with
    | zero =>
      intro b v ha hb
      have hv : x₁ = v := Sum.inl.inj ha
      subst hv
      cases b with
      | zero => exact ⟨rfl, Sum.inl.inj hb.symm⟩
      | succ b' =>
        exfalso
        change (match trace x₂ b' with | Sum.inl u' => advance u' | Sum.inr r => Sum.inr r) = Sum.inl x₁ at hb
        cases hprev : trace x₂ b' with
        | inr r => rw [hprev] at hb; cases hb
        | inl u' =>
          rw [hprev] at hb
          exact hS_not_range x₁.val hx₁ u' (hadv_inl u' x₁ hb)
    | succ a' ih =>
      intro b v ha hb
      cases b with
      | zero =>
        exfalso
        have hv : x₂ = v := Sum.inl.inj hb
        subst hv
        change (match trace x₁ a' with | Sum.inl u' => advance u' | Sum.inr r => Sum.inr r) = Sum.inl x₂ at ha
        cases hprev : trace x₁ a' with
        | inr r => rw [hprev] at ha; cases ha
        | inl u' =>
          rw [hprev] at ha
          exact hS_not_range x₂.val hx₂ u' (hadv_inl u' x₂ ha)
      | succ b' =>
        change (match trace x₁ a' with | Sum.inl u' => advance u' | Sum.inr r => Sum.inr r) = Sum.inl v at ha
        change (match trace x₂ b' with | Sum.inl u' => advance u' | Sum.inr r => Sum.inr r) = Sum.inl v at hb
        cases h1 : trace x₁ a' with
        | inr r => rw [h1] at ha; cases ha
        | inl u₁ =>
          cases h2 : trace x₂ b' with
          | inr r => rw [h2] at hb; cases hb
          | inl u₂ =>
            rw [h1] at ha; rw [h2] at hb
            have hu : u₁ = u₂ := hstep_inj u₁ u₂ v.val (hadv_inl u₁ v ha) (hadv_inl u₂ v hb)
            subst hu
            obtain ⟨hab, hx⟩ := ih b' u₁ h1 h2
            exact ⟨congrArg Nat.succ hab, hx⟩
  -- Every x ∈ S terminates in finite steps
  let mkDom : ∀ x ∈ S, Dom := fun x hx => ⟨x, (hS_adj x hx).ne.symm, hS_pos x hx⟩
  have hterm : ∀ (x : {x : V // x ∈ S}), ∃ k : ℕ, ∃ r : Option V, trace (mkDom x.val x.property) k = Sum.inr r := by
    intro x
    by_contra hall
    push Not at hall
    have hinl : ∀ k : ℕ, ∃ v : Dom, trace (mkDom x.val x.property) k = Sum.inl v := by
      intro k
      cases h : trace (mkDom x.val x.property) k with
      | inl v => exact ⟨v, rfl⟩
      | inr r => exact absurd h (hall k r)
    choose val hval using hinl
    let N := Fintype.card Dom
    have hlt : Fintype.card Dom < Fintype.card (Fin (N + 1)) := by simp [N]
    obtain ⟨a, b, hab, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (N + 1) => val i.val) hlt
    have := (htrace_inj_same (mkDom x.val x.property) (mkDom x.val x.property) x.property x.property
      a.val b.val (val a.val) (hval a.val) (heq ▸ hval b.val)).1
    exact hab (Fin.ext this)
  -- For each x ∈ S, take minimal stopping time kmin x and its result res x
  let kmin (x : {x : V // x ∈ S}) : ℕ :=
    @Nat.find (fun k => ∃ r, trace (mkDom x.val x.property) k = Sum.inr r) (Classical.decPred _) (hterm x)
  have hkmin_spec (x : {x : V // x ∈ S}) : ∃ r, trace (mkDom x.val x.property) (kmin x) = Sum.inr r :=
    @Nat.find_spec (fun k => ∃ r, trace (mkDom x.val x.property) k = Sum.inr r) (Classical.decPred _) (hterm x)
  have hkmin_pos (x : {x : V // x ∈ S}) : 0 < kmin x := by
    by_contra h0
    have hk0 : kmin x = 0 := by omega
    rcases hkmin_spec x with ⟨r, hr⟩
    rw [hk0] at hr; cases hr
  have hkmin_before (x : {x : V // x ∈ S}) (i : ℕ) (hi : i < kmin x) :
      ∃ v : Dom, trace (mkDom x.val x.property) i = Sum.inl v := by
    have hnot := @Nat.find_min (fun k => ∃ r, trace (mkDom x.val x.property) k = Sum.inr r)
      (Classical.decPred _) (hterm x) i hi
    cases h : trace (mkDom x.val x.property) i with
    | inl v => exact ⟨v, rfl⟩
    | inr r => exact absurd ⟨r, h⟩ hnot
  -- Show not all x ∈ S terminate at `some w` (else injection S → P contradicts P.card < S.card)
  have hex_none : ∃ x : {x : V // x ∈ S}, trace (mkDom x.val x.property) (kmin x) = Sum.inr none := by
    by_contra hnone
    push Not at hnone
    have hall_some : ∀ x : {x : V // x ∈ S}, ∃ w : V,
        trace (mkDom x.val x.property) (kmin x) = Sum.inr (some w) ∧ w ∈ P := by
      intro x
      rcases hkmin_spec x with ⟨r, hr⟩
      cases r with
      | none => exact absurd hr (hnone x)
      | some w =>
        obtain ⟨v, hv⟩ := hkmin_before x (kmin x - 1) (by have := hkmin_pos x; omega)
        have hstep_last : advance v = Sum.inr (some w) := by
          have hk : kmin x = (kmin x - 1) + 1 := by have := hkmin_pos x; omega
          rw [hk] at hr
          change (match trace (mkDom x.val x.property) (kmin x - 1) with
            | Sum.inl u' => advance u' | Sum.inr r' => Sum.inr r') = Sum.inr (some w) at hr
          rwa [hv] at hr
        exact ⟨w, hr, (hadv_some v w hstep_last).2⟩
    choose f hf using hall_some
    have hfinj : Function.Injective (fun x : {x : V // x ∈ S} => (⟨f x, (hf x).2⟩ : {w : V // w ∈ P})) := by
      intro x₁ x₂ hEq
      have hfw : f x₁ = f x₂ := congrArg Subtype.val hEq
      obtain ⟨v₁, hv₁⟩ := hkmin_before x₁ (kmin x₁ - 1) (by have := hkmin_pos x₁; omega)
      obtain ⟨v₂, hv₂⟩ := hkmin_before x₂ (kmin x₂ - 1) (by have := hkmin_pos x₂; omega)
      have ha1 : advance v₁ = Sum.inr (some (f x₁)) := by
        have hk : kmin x₁ = (kmin x₁ - 1) + 1 := by have := hkmin_pos x₁; omega
        have hr := (hf x₁).1; rw [hk] at hr
        change (match trace (mkDom x₁.val x₁.property) (kmin x₁ - 1) with
          | Sum.inl u' => advance u' | Sum.inr r' => Sum.inr r') = Sum.inr (some (f x₁)) at hr
        rwa [hv₁] at hr
      have ha2 : advance v₂ = Sum.inr (some (f x₁)) := by
        have hk : kmin x₂ = (kmin x₂ - 1) + 1 := by have := hkmin_pos x₂; omega
        have hr := (hf x₂).1; rw [hk, ← hfw] at hr
        change (match trace (mkDom x₂.val x₂.property) (kmin x₂ - 1) with
          | Sum.inl u' => advance u' | Sum.inr r' => Sum.inr r') = Sum.inr (some (f x₁)) at hr
        rwa [hv₂] at hr
      have hv_eq : v₁ = v₂ := hstep_inj v₁ v₂ (f x₁) (hadv_some v₁ _ ha1).1 (hadv_some v₂ _ ha2).1
      subst hv_eq
      have hdom := (htrace_inj_same (mkDom x₁.val x₁.property) (mkDom x₂.val x₂.property)
        x₁.property x₂.property (kmin x₁ - 1) (kmin x₂ - 1) v₁ hv₁ hv₂).2
      exact Subtype.ext (congrArg (fun d : Dom => d.val) hdom)
    have hle : Fintype.card {x : V // x ∈ S} ≤ Fintype.card {w : V // w ∈ P} :=
      Fintype.card_le_of_injective _ hfinj
    simp only [Fintype.card_coe] at hle
    omega
  -- Extract winning x ∈ S and feed chain into `absorb_chain`!
  rcases hex_none with ⟨x, hx_none⟩
  let m := kmin x - 1
  have hm_succ : m + 1 = kmin x := by have := hkmin_pos x; omega
  have hchain_ex : ∀ i : Fin (m + 1), ∃ v : Dom, trace (mkDom x.val x.property) i.val = Sum.inl v :=
    fun i => hkmin_before x i.val (by omega)
  choose chain hchain using hchain_ex
  have hchain0 : (chain 0).val = x.val := by
    have h0 := hchain 0
    have : chain 0 = mkDom x.val x.property := (Sum.inl.inj h0).symm
    exact congrArg Subtype.val this
  have habs := absorb_chain m L hL u (fun i => (chain i).val) (fun i => idx (chain i))
    (fun a b h => Fin.ext (htrace_inj_same (mkDom x.val x.property) (mkDom x.val x.property)
      x.property x.property a.val b.val (chain a) (hchain a) (Subtype.ext h ▸ hchain b)).1)
    (fun i => (chain i).property.1)
    (hchain0.symm ▸ hS_adj x.val x.property)
    (hchain0.symm ▸ hS_not x.val x.property)
    (fun i => hidx (chain i))
    (by
      intro i
      have h1 := hchain i.castSucc
      have h2 := hchain i.succ
      have hadv : advance (chain i.castSucc) = Sum.inl (chain i.succ) := by
        change (match trace (mkDom x.val x.property) i.val with
          | Sum.inl u' => advance u' | Sum.inr r' => Sum.inr r') = Sum.inl (chain i.succ) at h2
        rw [Fin.val_castSucc] at h1
        rwa [h1] at h2
      have hst := hadv_inl (chain i.castSucc) (chain i.succ) hadv
      rcases hstep (chain i.castSucc) with ⟨hn, _⟩ | ⟨w, hs, hfs⟩
      · rw [hn] at hst; cases hst
      · rw [hs] at hst; rw [Option.some.inj hst] at hfs; exact hfs)
    (by
      have hm_eq := hchain (Fin.last m)
      rw [Fin.val_last] at hm_eq
      have hadv : advance (chain (Fin.last m)) = Sum.inr none := by
        rw [← hm_succ] at hx_none
        change (match trace (mkDom x.val x.property) m with
          | Sum.inl u' => advance u' | Sum.inr r' => Sum.inr r') = Sum.inr none at hx_none
        rwa [hm_eq] at hx_none
      exact hadv_none (chain (Fin.last m)) hadv)
  rw [hchain0] at habs
  exact ⟨x.val, x.property, habs⟩

/-- Corollary 1 (Fan Lemma 3.4 with 0 passing neighbors): absorb a single uncovered edge `s(u, y)`
towards `u` when `1 ≤ endCount L y` and every neighbor `w` of `u` in `edgeUnion L` has `1 ≤ endCount L w`. -/
private theorem absorb_edge_zero_passing {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (L : List (PathPiece G)) (hL : PairwiseEdgeDisj L) (u y : V)
    (huy : G.Adj u y) (hnot : s(u, y) ∉ edgeUnion L)
    (hy_pos : 1 ≤ endCount L y)
    (hno_pass : ∀ w : V, s(u, w) ∈ edgeUnion L → 1 ≤ endCount L w) :
    ∃ L' : List (PathPiece G),
      L'.length = L.length ∧
      PairwiseEdgeDisj L' ∧
      edgeUnion L' = insert s(u, y) (edgeUnion L) ∧
      endCount L' u = endCount L u + 1 ∧
      endCount L' y + 1 = endCount L y ∧
      (∀ v : V, v ≠ u → v ≠ y → endCount L' v = endCount L v) := by
  classical
  obtain ⟨x, hx, hres⟩ := absorb_one_of_gt_passing L hL u {y} ∅
    (by simp [huy]) (by simp [hnot]) (by simp [hy_pos])
    (fun w hw h0 => by have := hno_pass w hw; omega)
    (by simp)
  rw [Finset.mem_singleton] at hx
  subst hx
  exact hres

/-- Corollary 2 (Fan Lemma 3.6): Given `B : Finset V` of uncovered neighbors of `u` in `L`,
where every neighbor `w` of `u` in `edgeUnion L` and every `x ∈ B` has `1 ≤ endCount L`,
we can absorb a subset `A ⊆ B` with `2 * A.card ≥ B.card` towards `u` without increasing `L.length`. -/
private theorem absorb_half_star {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (L₀ : List (PathPiece G)) (hL₀ : PairwiseEdgeDisj L₀) (u : V)
    (B : Finset V)
    (hB_adj : ∀ x ∈ B, G.Adj u x)
    (hB_not : ∀ x ∈ B, s(u, x) ∉ edgeUnion L₀)
    (hB_pos : ∀ x ∈ B, 1 ≤ endCount L₀ x)
    (hN_pos : ∀ w : V, s(u, w) ∈ edgeUnion L₀ → 1 ≤ endCount L₀ w) :
    ∃ (A : Finset V) (L : List (PathPiece G)),
      A ⊆ B ∧ B.card ≤ 2 * A.card ∧
      L.length = L₀.length ∧
      PairwiseEdgeDisj L ∧
      edgeUnion L = edgeUnion L₀ ∪ {e | ∃ x ∈ A, e = s(u, x)} ∧
      endCount L u = endCount L₀ u + A.card ∧
      (∀ v : V, v ≠ u → v ∉ A → endCount L v = endCount L₀ v) := by
  classical
  -- Induct on `k` up to `(B.card + 1) / 2`!
  have hstep : ∀ k : ℕ, k ≤ (B.card + 1) / 2 →
      ∃ (A : Finset V) (L : List (PathPiece G)),
        A ⊆ B ∧ A.card = k ∧
        L.length = L₀.length ∧
        PairwiseEdgeDisj L ∧
        edgeUnion L = edgeUnion L₀ ∪ {e | ∃ x ∈ A, e = s(u, x)} ∧
        endCount L u = endCount L₀ u + k ∧
        (∀ v : V, v ≠ u → v ∉ A → endCount L v = endCount L₀ v) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨∅, L₀, Finset.empty_subset B, rfl, rfl, hL₀, by simp, by simp, fun _ _ _ => rfl⟩
    | succ k ih =>
      intro hk
      obtain ⟨A, L, hAB, hAcard, hLlen, hLdisj, hLunion, hLu, hLother⟩ := ih (by omega)
      let S := B \ A
      have hScard : S.card = B.card - k := by
        rw [Finset.card_sdiff_of_subset hAB, hAcard]
      have hPcov : ∀ w : V, s(u, w) ∈ edgeUnion L → endCount L w = 0 → w ∈ A := by
        intro w hwL hw0
        by_contra hwA
        rw [hLunion, Set.mem_union] at hwL
        rcases hwL with hw0' | ⟨x, hxA, hEq⟩
        · have hwu : w ≠ u := by
            intro h; subst h
            rcases Set.mem_iUnion₂.mp hw0' with ⟨Q, _, heQ⟩
            exact (Q.walk.toSubgraph.adj_sub heQ).ne rfl
          have := hLother w hwu hwA
          have := hN_pos w hw0'
          omega
        · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hEq
          rcases hEq with ⟨_, hwx⟩ | ⟨hux, _⟩
          · exact hwA (hwx ▸ hxA)
          · exact (hB_adj x (hAB hxA)).ne hux
      have hPcard : A.card < S.card := by omega
      have hS_adj : ∀ x ∈ S, G.Adj u x := fun x hx => hB_adj x (Finset.mem_sdiff.mp hx).1
      have hS_not : ∀ x ∈ S, s(u, x) ∉ edgeUnion L := by
        intro x hx hm
        rcases Finset.mem_sdiff.mp hx with ⟨hxB, hxA⟩
        rw [hLunion, Set.mem_union] at hm
        rcases hm with h1 | ⟨y, hyA, hEq⟩
        · exact hB_not x hxB h1
        · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hEq
          rcases hEq with ⟨_, hxy⟩ | ⟨huy, _⟩
          · exact hxA (hxy ▸ hyA)
          · exact (hB_adj y (hAB hyA)).ne huy
      have hS_pos : ∀ x ∈ S, 1 ≤ endCount L x := by
        intro x hx
        rcases Finset.mem_sdiff.mp hx with ⟨hxB, hxA⟩
        rw [hLother x (hB_adj x hxB).ne.symm hxA]
        exact hB_pos x hxB
      obtain ⟨x, hxS, L', hL'len, hL'disj, hL'union, hL'u, _, hL'other⟩ :=
        absorb_one_of_gt_passing L hLdisj u S A hS_adj hS_not hS_pos hPcov hPcard
      rcases Finset.mem_sdiff.mp hxS with ⟨hxB, hxA⟩
      refine ⟨insert x A, L', Finset.insert_subset_iff.mpr ⟨hxB, hAB⟩, ?_,
        hL'len.trans hLlen, hL'disj, ?_, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hxA, hAcard]
      · rw [hL'union, hLunion]
        ext e
        simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_ofPred_eq, Finset.mem_insert]
        constructor
        · rintro (rfl | h0 | ⟨y, hyA, rfl⟩)
          · exact Or.inr ⟨x, Or.inl rfl, rfl⟩
          · exact Or.inl h0
          · exact Or.inr ⟨y, Or.inr hyA, rfl⟩
        · rintro (h0 | ⟨y, rfl | hyA, rfl⟩)
          · exact Or.inr (Or.inl h0)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr ⟨y, hyA, rfl⟩)
      · omega
      · intro v hvu hvIns
        simp only [Finset.mem_insert, not_or] at hvIns
        rw [hL'other v hvu hvIns.1, hLother v hvu hvIns.2]
  obtain ⟨A, L, hAB, hAcard, h1, h2, h3, h4, h5⟩ := hstep ((B.card + 1) / 2) le_rfl
  exact ⟨A, L, hAB, by omega, h1, h2, h3, by rw [hAcard]; exact h4, h5⟩

/- ## Section 5: Lovász All-Odd Theorem & Pyber's Forest Theorem -/

private theorem lovasz_all_odd_list {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hodd : ∀ v : V, Odd (G.degree v)) :
    ∃ L : List (PathPiece G),
      IsPathListDecomp G L ∧
      L.length = Fintype.card V / 2 ∧
      (∀ v : V, endCount L v = 1) := by
  classical
  suffices ∀ (m : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj],
      G.edgeFinset.card = m → (∀ v : V, Odd (G.degree v)) →
      ∃ L : List (PathPiece G),
        IsPathListDecomp G L ∧ L.length = Fintype.card V / 2 ∧ (∀ v : V, endCount L v = 1) from
    this G.edgeFinset.card G rfl hodd
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro G _ hm hodd
    by_cases hacyc : G.IsAcyclic
    · obtain ⟨L, hL, hend, hlen⟩ := forest_path_decomp G hacyc
      have hodd_all : oddVerts G = Finset.univ := by ext v; simp [oddVerts, hodd v]
      refine ⟨L, hL, ?_, fun v => by simp [hend v, hodd v]⟩
      rw [hlen, hodd_all, Finset.card_univ]
    · rw [SimpleGraph.IsAcyclic] at hacyc
      push Not at hacyc
      rcases hacyc with ⟨v₀, c, hc⟩
      let G' := delEdges G c.toSubgraph.edgeSet
      have hG'_le : G' ≤ G := delEdges_le G _
      have hG'_odd : ∀ v : V, Odd (G'.degree v) := by
        intro v
        have hrel := degree_delEdges_subgraph G c.toSubgraph v
        have hev := even_incEdges_of_isCycle hc v
        rcases hodd v with ⟨a, ha⟩; rcases hev with ⟨b, hb⟩
        change G'.degree v + (incEdges c.toSubgraph v).card = G.degree v at hrel
        exact ⟨a - b, by omega⟩
      have hG'_lt : G'.edgeFinset.card < m := by
        rw [← hm]
        exact card_edgeFinset_delEdges_lt G c.toSubgraph.edgeSet (e := s(v₀, c.snd))
          (c.adj_snd hc.not_nil) (c.toSubgraph_adj_snd hc.not_nil)
      obtain ⟨L₀', hL₀'_dec, hL₀'_len, hL₀'_end⟩ := ih G'.edgeFinset.card hG'_lt G' rfl hG'_odd
      let L₀ : List (PathPiece G) := L₀'.map (PathPiece.map (homLe hG'_le) (homLe_injective hG'_le))
      have hL₀_len : L₀.length = Fintype.card V / 2 := by simp [L₀, hL₀'_len]
      have hL₀_disj : PairwiseEdgeDisj L₀ := hL₀'_dec.1.map _ _
      have hL₀_union : edgeUnion L₀ = G.edgeSet \ c.toSubgraph.edgeSet := by
        rw [map_homLe_edgeUnion, hL₀'_dec.2, delEdges_edgeSet]
      have hL₀_end : ∀ v : V, endCount L₀ v = 1 := fun v => (map_homLe_endCount hG'_le L₀' v).trans (hL₀'_end v)
      let r := c.length
      have hr3 : 3 ≤ r := hc.three_le_length
      have hce_distinct : ∀ i j : ℕ, i < r → j < r → i ≠ j →
          s(c.getVert i, c.getVert (i + 1)) ≠ s(c.getVert j, c.getVert (j + 1)) := by
        intro i j hi hj hij
        have hnd := hc.isTrail.edges_nodup
        have hlen_e : c.edges.length = r := Walk.length_edges c
        rw [← getElem_edges_eq_mk c i (by omega), ← getElem_edges_eq_mk c j (by omega)]
        exact fun h => hij ((List.Nodup.getElem_inj_iff hnd).mp h)
      have hstep_loop : ∀ k : ℕ, k ≤ r →
          ∃ L : List (PathPiece G),
            L.length = Fintype.card V / 2 ∧
            PairwiseEdgeDisj L ∧
            edgeUnion L = (G.edgeSet \ c.toSubgraph.edgeSet) ∪
              {e : Sym2 V | ∃ i < k, e = s(c.getVert i, c.getVert (i + 1))} ∧
            (if k = 0 ∨ k = r then (∀ v : V, endCount L v = 1)
             else endCount L v₀ = 2 ∧ endCount L (c.getVert k) = 0 ∧
               ∀ v : V, v ≠ v₀ → v ≠ c.getVert k → endCount L v = 1) := by
        intro k
        induction k with
        | zero =>
          intro _
          exact ⟨L₀, hL₀_len, hL₀_disj, by rw [hL₀_union]; ext e; simp, by simp [hL₀_end]⟩
        | succ k ihk =>
          intro hk_le
          obtain ⟨Lk, hLk_len, hLk_disj, hLk_union, hLk_end⟩ := ihk (by omega)
          have hk_lt : k < r := by omega
          have hadj_k : G.Adj (c.getVert k) (c.getVert (k + 1)) := c.adj_getVert_succ hk_lt
          have hnot_k : s(c.getVert k, c.getVert (k + 1)) ∉ edgeUnion Lk := by
            rw [hLk_union, Set.mem_union]
            rintro (⟨_, hnotc⟩ | ⟨i, hi, heq⟩)
            · exact hnotc (c.toSubgraph_adj_getVert hk_lt)
            · exact hce_distinct k i hk_lt (by omega) (by omega) heq
          have hend_pos : ∀ v : V, v ≠ c.getVert k → 1 ≤ endCount Lk v := by
            intro v hvk
            by_cases hk0 : k = 0
            · simp only [hk0, true_or, ↓reduceIte] at hLk_end; rw [hLk_end v]
            · have hkr : k ≠ r := by omega
              simp only [hk0, hkr, or_self, ↓reduceIte] at hLk_end
              by_cases hv0 : v = v₀
              · rw [hv0, hLk_end.1]; omega
              · rw [hLk_end.2.2 v hv0 hvk]
          obtain ⟨Lk', hLk'_len, hLk'_disj, hLk'_union, hLk'_p, hLk'_y, hLk'_other⟩ :=
            absorb_edge_zero_passing Lk hLk_disj (c.getVert k) (c.getVert (k + 1))
              hadj_k hnot_k (hend_pos _ hadj_k.ne.symm)
              (fun w hw => hend_pos w (by
                intro h; subst h
                rcases Set.mem_iUnion₂.mp hw with ⟨Q, _, heQ⟩
                exact (Q.walk.toSubgraph.adj_sub heQ).ne rfl))
          refine ⟨Lk', hLk'_len.trans hLk_len, hLk'_disj, ?_, ?_⟩
          · rw [hLk'_union, hLk_union]
            ext e
            simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_ofPred_eq]
            constructor
            · rintro (rfl | hdiff | ⟨i, hi, rfl⟩)
              · exact Or.inr ⟨k, Nat.lt_succ_self k, rfl⟩
              · exact Or.inl hdiff
              · exact Or.inr ⟨i, Nat.lt_succ_of_lt hi, rfl⟩
            · rintro (hdiff | ⟨i, hi, rfl⟩)
              · exact Or.inr (Or.inl hdiff)
              · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
                · exact Or.inr (Or.inr ⟨i, hlt, rfl⟩)
                · exact Or.inl rfl
          · by_cases hk_last : k + 1 = r
            · simp only [hk_last, or_true, ↓reduceIte]
              have hk0 : k ≠ 0 := by omega
              have hkr : k ≠ r := by omega
              simp only [hk0, hkr, or_self, ↓reduceIte] at hLk_end
              have hgv_end : c.getVert (k + 1) = v₀ := by rw [hk_last]; exact c.getVert_length
              intro v
              by_cases hvk : v = c.getVert k
              · rw [hvk, hLk'_p, hLk_end.2.1]
              · by_cases hv0 : v = v₀
                · subst hv0
                  have h1 := hLk'_y; rw [hgv_end, hLk_end.1] at h1; omega
                · rw [hLk'_other v hvk (fun h => hv0 (h.trans hgv_end)), hLk_end.2.2 v hv0 hvk]
            · simp only [Nat.succ_ne_zero, hk_last, or_self, ↓reduceIte]
              have hne_k1_v0 : c.getVert (k + 1) ≠ v₀ := by
                intro heq; have := (hc.getVert_endpoint_iff (by omega)).mp heq; omega
              by_cases hk0 : k = 0
              · subst hk0
                simp only [true_or, ↓reduceIte] at hLk_end
                have hgv0 : c.getVert 0 = v₀ := Walk.getVert_zero c
                rw [hgv0] at hLk'_p hLk'_other
                refine ⟨by rw [hLk'_p, hLk_end v₀], ?_, ?_⟩
                · have h1 := hLk'_y; rw [hLk_end (c.getVert 1)] at h1; omega
                · intro v hv0 hv1; rw [hLk'_other v hv0 hv1, hLk_end v]
              · have hkr : k ≠ r := by omega
                simp only [hk0, hkr, or_self, ↓reduceIte] at hLk_end
                have hne_k_v0 : c.getVert k ≠ v₀ := by
                  intro heq; have := (hc.getVert_endpoint_iff (by omega)).mp heq; omega
                refine ⟨by rw [hLk'_other v₀ hne_k_v0.symm hne_k1_v0.symm, hLk_end.1], ?_, ?_⟩
                · have h1 := hLk'_y
                  rw [hLk_end.2.2 (c.getVert (k + 1)) hne_k1_v0 hadj_k.ne.symm] at h1; omega
                · intro v hv0 hv1
                  by_cases hvk : v = c.getVert k
                  · rw [hvk, hLk'_p, hLk_end.2.1]
                  · rw [hLk'_other v hvk hv1, hLk_end.2.2 v hv0 hvk]
      obtain ⟨L, hL_len, hL_disj, hL_union, hL_end⟩ := hstep_loop r le_rfl
      simp only [or_true, ↓reduceIte] at hL_end
      refine ⟨L, ⟨hL_disj, ?_⟩, hL_len, hL_end⟩
      rw [hL_union]
      ext e
      simp only [Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq]
      constructor
      · rintro (⟨heG, _⟩ | ⟨i, hi, rfl⟩)
        · exact heG
        · exact c.adj_getVert_succ hi
      · intro heG
        by_cases hec : e ∈ c.toSubgraph.edgeSet
        · right
          induction e using Sym2.ind with | _ a b =>
          rw [Subgraph.mem_edgeSet, Walk.toSubgraph_adj_iff] at hec
          rcases hec with ⟨i, heq, hi⟩
          exact ⟨i, hi, heq.symm⟩
        · exact Or.inl ⟨heG, hec⟩

/-- The subgraph of `G` induced by the vertices of even degree. -/
private abbrev evenSubgraph {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    SimpleGraph {v : V // Even (G.degree v)} :=
  G.induce {v : V | Even (G.degree v)}

private lemma degree_delEdges_single {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) (huv : G.Adj u v)
    [DecidableRel (delEdges G {s(u, v)}).Adj] (x : V) :
    (delEdges G {s(u, v)}).degree x + (if x = u ∨ x = v then 1 else 0) = G.degree x := by
  classical
  rw [← card_graphIncEdges_eq_degree (delEdges G {s(u, v)}) x, ← card_graphIncEdges_eq_degree G x]
  by_cases hx : x = u ∨ x = v
  · simp only [hx, ↓reduceIte]
    have hmem : s(u, v) ∈ graphIncEdges G x := by
      simp only [graphIncEdges, Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_edgeSet, Sym2.mem_iff]
      exact ⟨huv, hx⟩
    have hEq : graphIncEdges (delEdges G {s(u, v)}) x = (graphIncEdges G x).erase s(u, v) := by
      ext e
      simp only [graphIncEdges, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
        delEdges_edgeSet, Set.mem_sdiff, Set.mem_singleton_iff]
      tauto
    rw [hEq, Finset.card_erase_add_one hmem]
  · simp only [hx, ↓reduceIte, add_zero]
    have hEq : graphIncEdges (delEdges G {s(u, v)}) x = graphIncEdges G x := by
      ext e
      simp only [graphIncEdges, Finset.mem_filter, Finset.mem_univ, true_and,
        delEdges_edgeSet, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨heG, _⟩, hxe⟩; exact ⟨heG, hxe⟩
      · rintro ⟨heG, hxe⟩
        refine ⟨⟨heG, ?_⟩, hxe⟩
        rintro rfl
        exact hx (Sym2.mem_iff.mp hxe)
    rw [hEq]

private lemma degree_delEdges_star {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) (B : Finset V)
    (hB : ∀ w ∈ B, G.Adj u w)
    [DecidableRel (delEdges G {e | ∃ w ∈ B, e = s(u, w)}).Adj] (x : V) :
    (delEdges G {e | ∃ w ∈ B, e = s(u, w)}).degree x +
      (if x = u then B.card else if x ∈ B then 1 else 0) = G.degree x := by
  classical
  let E : Set (Sym2 V) := {e | ∃ w ∈ B, e = s(u, w)}
  rw [← card_graphIncEdges_eq_degree (delEdges G E) x, ← card_graphIncEdges_eq_degree G x]
  let Rm : Finset (Sym2 V) := Finset.univ.filter (fun e => e ∈ E ∧ x ∈ e)
  have hdisj : Disjoint (graphIncEdges (delEdges G E) x) Rm := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [graphIncEdges, Rm, Finset.mem_filter, Finset.mem_univ, true_and,
      delEdges_edgeSet, Set.mem_sdiff] at h1 h2
    exact h1.1.2 h2.1
  have hunion : graphIncEdges (delEdges G E) x ∪ Rm = graphIncEdges G x := by
    ext e
    simp only [Finset.mem_union, graphIncEdges, Rm, Finset.mem_filter, Finset.mem_univ, true_and,
      delEdges_edgeSet, Set.mem_sdiff]
    constructor
    · rintro (⟨⟨heG, _⟩, hx⟩ | ⟨⟨w, hwB, rfl⟩, hx⟩)
      · exact ⟨heG, hx⟩
      · exact ⟨hB w hwB, hx⟩
    · rintro ⟨heG, hx⟩
      by_cases heE : e ∈ E
      · exact Or.inr ⟨heE, hx⟩
      · exact Or.inl ⟨⟨heG, heE⟩, hx⟩
  have hcard_eq : (graphIncEdges (delEdges G E) x).card + Rm.card = (graphIncEdges G x).card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hRm : Rm.card = if x = u then B.card else if x ∈ B then 1 else 0 := by
    by_cases hxu : x = u
    · subst hxu
      simp only [↓reduceIte]
      refine (Finset.card_bij (fun w _ => s(x, w)) ?_ ?_ ?_).symm
      · intro w hw
        simp only [Rm, E, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
        exact ⟨⟨w, hw, rfl⟩, Sym2.mem_mk_left x w⟩
      · intro w₁ _ w₂ _ h
        simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
        rcases h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
      · intro e he
        simp only [Rm, E, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at he
        rcases he.1 with ⟨w, hwB, rfl⟩
        exact ⟨w, hwB, rfl⟩
    · simp only [hxu, ↓reduceIte]
      by_cases hxB : x ∈ B
      · simp only [hxB, ↓reduceIte]
        have hEq : Rm = {s(u, x)} := by
          ext e
          simp only [Rm, E, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
            Finset.mem_singleton]
          constructor
          · rintro ⟨⟨w, hwB, rfl⟩, hx⟩
            simp only [Sym2.mem_iff] at hx
            rcases hx with rfl | rfl
            · exact absurd rfl hxu
            · rfl
          · rintro rfl
            exact ⟨⟨x, hxB, rfl⟩, Sym2.mem_mk_right u x⟩
        rw [hEq, Finset.card_singleton]
      · simp only [hxB, ↓reduceIte]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro e _ ⟨⟨w, hwB, heq⟩, hxe⟩
        rw [heq, Sym2.mem_iff] at hxe
        rcases hxe with rfl | rfl
        · exact hxu rfl
        · exact hxB hwB
  omega

/-- **Pyber's Theorem (1996)**:
If the subgraph induced by the even-degree vertices of `G` is acyclic (a forest),
then `G` decomposes into at most `Fintype.card V / 2` edge-disjoint simple paths! -/
private theorem pyber_forest {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hfor : (evenSubgraph G).IsAcyclic) :
    ∃ L : List (PathPiece G),
      IsPathListDecomp G L ∧ 2 * L.length ≤ Fintype.card V := by
  classical
  suffices ∀ (m : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj],
      G.edgeFinset.card = m → (evenSubgraph G).IsAcyclic →
      ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ 2 * L.length ≤ Fintype.card V from
    this G.edgeFinset.card G rfl hfor
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro G _ hm hfor
    -- Case 1: Some vertex `u` has EXACTLY ONE even neighbor `v` in `G`!
    by_cases hcase1 : ∃ u v : V, G.Adj u v ∧ Even (G.degree v) ∧
        ∀ w : V, G.Adj u w → Even (G.degree w) → w = v
    · rcases hcase1 with ⟨u, v, huv, hv_even, hv_uniq⟩
      let G' := delEdges G {s(u, v)}
      have hG'_le : G' ≤ G := delEdges_le G _
      have hG'_lt : G'.edgeFinset.card < m := by
        rw [← hm]
        exact card_edgeFinset_delEdges_lt G {s(u, v)} huv (Set.mem_singleton _)
      have hv_odd' : Odd (G'.degree v) := by
        have hd : G'.degree v + (if v = u ∨ v = v then 1 else 0) = G.degree v :=
          degree_delEdges_single G u v huv v
        simp only [or_true, ↓reduceIte] at hd
        rcases hv_even with ⟨k, hk⟩
        have hpos : 0 < G.degree v := by
          rw [← G.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨u, (mem_neighborFinset G v u).mpr huv.symm⟩
        exact ⟨k - 1, by omega⟩
      have hother_deg : ∀ x : V, x ≠ u → x ≠ v → G'.degree x = G.degree x := by
        intro x hxu hxv
        have hd := degree_delEdges_single G u v huv x
        simp only [hxu, hxv, or_self, ↓reduceIte, add_zero] at hd
        exact hd
      have hG'_for : (evenSubgraph G').IsAcyclic := by
        intro a c hc
        -- No vertex on `c` can be `u`, because every neighbor of `u` in `G'` is odd in `G'`!
        have hu_no_even_nbr : ∀ w : V, G'.Adj u w → ¬ Even (G'.degree w) := by
          intro w huw hew
          have hwv : w ≠ v := by
            intro h; subst h; exact huw.2 (Set.mem_singleton _)
          have hwu : w ≠ u := huw.1.ne.symm
          rw [hother_deg w hwu hwv] at hew
          exact hwv (hv_uniq w huw.1 hew)
        have hu_not_on_c : ∀ x ∈ c.support, x.val ≠ u := by
          intro x hx heq
          let c' := c.rotate x hx
          have hc' : c'.IsCycle := hc.rotate hx
          have hadj : (evenSubgraph G').Adj x c'.snd := c'.adj_snd hc'.not_nil
          change G'.Adj x.val c'.snd.val at hadj
          rw [heq] at hadj
          exact hu_no_even_nbr c'.snd.val hadj c'.snd.property
        have hv_not_on_c : ∀ x ∈ c.support, x.val ≠ v := by
          intro x _ heq
          have hx_even : Even (G'.degree x.val) := x.property
          rw [heq] at hx_even
          exact Nat.not_even_iff_odd.mpr hv_odd' hx_even
        -- Lift `c` into `evenSubgraph G`!
        let f : {x : {w : V // Even (G'.degree w)} // x.val ≠ u ∧ x.val ≠ v} → {w : V // Even (G.degree w)} :=
          fun x => ⟨x.val.val, by rw [← hother_deg x.val.val x.property.1 x.property.2]; exact x.val.property⟩
        have hfinj : Function.Injective f := fun x₁ x₂ h =>
          Subtype.ext (Subtype.ext (congrArg (fun z : {w : V // Even (G.degree w)} => z.val) h))
        let emb : (evenSubgraph G').induce {x | x.val ≠ u ∧ x.val ≠ v} →g evenSubgraph G :=
          { toFun := f
            map_rel' := fun h => h.1 }
        have hsupp : ∀ x ∈ c.support, x ∈ {x : {w : V // Even (G'.degree w)} | x.val ≠ u ∧ x.val ≠ v} :=
          fun x hx => ⟨hu_not_on_c x hx, hv_not_on_c x hx⟩
        let c_ind := c.induce _ hsupp
        have hc_ind : c_ind.IsCycle := by
          have hm_c : c_ind.map (SimpleGraph.Embedding.induce _).toHom = c := Walk.map_induce c hsupp
          exact Walk.IsCycle.of_map (hm_c.symm ▸ hc)
        exact hfor (c_ind.map emb) (hc_ind.map hfinj)
      obtain ⟨L', hL'_dec, hL'_len⟩ := ih G'.edgeFinset.card hG'_lt G' rfl hG'_for
      let L₀ : List (PathPiece G) := L'.map (PathPiece.map (homLe hG'_le) (homLe_injective hG'_le))
      have hL₀_disj : PairwiseEdgeDisj L₀ := hL'_dec.1.map _ _
      have hL₀_union : edgeUnion L₀ = G.edgeSet \ {s(u, v)} := by
        rw [map_homLe_edgeUnion, hL'_dec.2, delEdges_edgeSet]
      have hnot : s(u, v) ∉ edgeUnion L₀ := by rw [hL₀_union]; simp
      have hv_pos : 1 ≤ endCount L₀ v := by
        rw [map_homLe_endCount]
        exact one_le_endCount_of_odd hL'_dec hv_odd'
      have hno_pass : ∀ w : V, s(u, w) ∈ edgeUnion L₀ → 1 ≤ endCount L₀ w := by
        intro w hw
        rw [hL₀_union, Set.mem_sdiff, SimpleGraph.mem_edgeSet, Set.mem_singleton_iff] at hw
        have hwu : w ≠ u := hw.1.ne.symm
        have hwv : w ≠ v := by
          intro h; subst h; exact hw.2 rfl
        have hw_odd : Odd (G.degree w) := Nat.not_even_iff_odd.mp fun he => hwv (hv_uniq w hw.1 he)
        have hw_odd' : Odd (G'.degree w) := by rwa [hother_deg w hwu hwv]
        rw [map_homLe_endCount]
        exact one_le_endCount_of_odd hL'_dec hw_odd'
      obtain ⟨L, hL_len, hL_disj, hL_union, _, _, _⟩ :=
        absorb_edge_zero_passing L₀ hL₀_disj u v huv hnot hv_pos hno_pass
      refine ⟨L, ⟨hL_disj, ?_⟩, ?_⟩
      · rw [hL_union, hL₀_union, Set.insert_sdiff_singleton,
          Set.insert_eq_of_mem (show s(u, v) ∈ G.edgeSet from huv)]
      · simp only [L₀, List.length_map] at hL_len; omega
    · -- Now NO vertex `u` has exactly one even neighbor in `G`!
      -- In particular, `evenSubgraph G` has NO edges (else a leaf-to-leaf path gives a degree-1 vertex in `evenSubgraph G`)!
      have heven_indep : ∀ a b : V, G.Adj a b → Even (G.degree a) → Even (G.degree b) → False := by
        intro a b hab ha hb
        have hne : (evenSubgraph G).edgeFinset.Nonempty :=
          ⟨s(⟨a, ha⟩, ⟨b, hb⟩), mem_edgeFinset.mpr hab⟩
        obtain ⟨x, _, _, _, _, hdegx, _⟩ := exists_leaf_to_leaf_path (evenSubgraph G) hfor hne
        rw [← (evenSubgraph G).card_neighborFinset_eq_degree] at hdegx
        obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hdegx
        have hxy : (evenSubgraph G).Adj x y :=
          (mem_neighborFinset (evenSubgraph G) x y).mp (hy_eq ▸ Finset.mem_singleton_self y)
        apply hcase1
        refine ⟨x.val, y.val, hxy, y.property, fun w hxw hw_ev => ?_⟩
        have hw_mem : (⟨w, hw_ev⟩ : {z : V // Even (G.degree z)}) ∈ (evenSubgraph G).neighborFinset x :=
          (mem_neighborFinset _ _ _).mpr hxw
        rw [hy_eq, Finset.mem_singleton] at hw_mem
        exact congrArg Subtype.val hw_mem
      -- Case 2: Some odd vertex `u` has at least one (hence ≥ 2!) even neighbor!
      by_cases hcase2 : ∃ u v : V, Odd (G.degree u) ∧ G.Adj u v ∧ Even (G.degree v)
      · rcases hcase2 with ⟨u, v₀, hu_odd, huv₀, hv₀_ev⟩
        let B : Finset V := (G.neighborFinset u).filter (fun w => Even (G.degree w))
        have hB_adj : ∀ w ∈ B, G.Adj u w := fun w hw => (mem_neighborFinset G u w).mp (Finset.mem_filter.mp hw).1
        have hB_ev : ∀ w ∈ B, Even (G.degree w) := fun w hw => (Finset.mem_filter.mp hw).2
        have hv₀_B : v₀ ∈ B := Finset.mem_filter.mpr ⟨(mem_neighborFinset G u v₀).mpr huv₀, hv₀_ev⟩
        let E_B : Set (Sym2 V) := {e | ∃ w ∈ B, e = s(u, w)}
        let G' := delEdges G E_B
        have hG'_le : G' ≤ G := delEdges_le G E_B
        have hG'_lt : G'.edgeFinset.card < m := by
          rw [← hm]
          exact card_edgeFinset_delEdges_lt G E_B huv₀ ⟨v₀, hv₀_B, rfl⟩
        have hdeg' : ∀ x : V, G'.degree x + (if x = u then B.card else if x ∈ B then 1 else 0) = G.degree x :=
          degree_delEdges_star G u B hB_adj
        have hB_odd' : ∀ w ∈ B, Odd (G'.degree w) := by
          intro w hwB
          have hwu : w ≠ u := (hB_adj w hwB).ne.symm
          have hd := hdeg' w
          simp only [hwu, hwB, ↓reduceIte] at hd
          rcases hB_ev w hwB with ⟨k, hk⟩
          have hpos : 0 < G.degree w := by
            rw [← G.card_neighborFinset_eq_degree]
            exact Finset.card_pos.mpr ⟨u, (mem_neighborFinset G w u).mpr (hB_adj w hwB).symm⟩
          exact ⟨k - 1, by omega⟩
        have hother_deg' : ∀ x : V, x ≠ u → x ∉ B → G'.degree x = G.degree x := by
          intro x hxu hxB
          have hd := hdeg' x
          simp only [hxu, hxB, ↓reduceIte, add_zero] at hd
          exact hd
        -- Show `evenSubgraph G'` has NO edges at all, hence is acyclic!
        have hG'_for : (evenSubgraph G').IsAcyclic := by
          intro a c hc
          have hadj : (evenSubgraph G').Adj a c.snd := c.adj_snd hc.not_nil
          change G'.Adj a.val c.snd.val at hadj
          have ha_notB : a.val ∉ B := fun h => Nat.not_even_iff_odd.mpr (hB_odd' a.val h) a.property
          have hb_notB : c.snd.val ∉ B := fun h => Nat.not_even_iff_odd.mpr (hB_odd' c.snd.val h) c.snd.property
          by_cases hau : a.val = u
          · have hbu : c.snd.val ≠ u := by rw [← hau]; exact hadj.1.ne.symm
            have hb_ev : Even (G.degree c.snd.val) := by
              rw [← hother_deg' c.snd.val hbu hb_notB]; exact c.snd.property
            exact hb_notB (Finset.mem_filter.mpr ⟨(mem_neighborFinset G u c.snd.val).mpr (hau ▸ hadj.1), hb_ev⟩)
          · by_cases hbu : c.snd.val = u
            · have ha_ev : Even (G.degree a.val) := by
                rw [← hother_deg' a.val hau ha_notB]; exact a.property
              exact ha_notB (Finset.mem_filter.mpr ⟨(mem_neighborFinset G u a.val).mpr (hbu ▸ hadj.1.symm), ha_ev⟩)
            · have ha_ev : Even (G.degree a.val) := by
                rw [← hother_deg' a.val hau ha_notB]; exact a.property
              have hb_ev : Even (G.degree c.snd.val) := by
                rw [← hother_deg' c.snd.val hbu hb_notB]; exact c.snd.property
              exact heven_indep a.val c.snd.val hadj.1 ha_ev hb_ev
        obtain ⟨L', hL'_dec, hL'_len⟩ := ih G'.edgeFinset.card hG'_lt G' rfl hG'_for
        let L₀ : List (PathPiece G) := L'.map (PathPiece.map (homLe hG'_le) (homLe_injective hG'_le))
        have hL₀_disj : PairwiseEdgeDisj L₀ := hL'_dec.1.map _ _
        have hL₀_union : edgeUnion L₀ = G.edgeSet \ E_B := by
          rw [map_homLe_edgeUnion, hL'_dec.2, delEdges_edgeSet]
        have hB_not : ∀ x ∈ B, s(u, x) ∉ edgeUnion L₀ := fun x hx hm => by
          rw [hL₀_union] at hm; exact hm.2 ⟨x, hx, rfl⟩
        have hB_pos : ∀ x ∈ B, 1 ≤ endCount L₀ x := fun x hx => by
          rw [map_homLe_endCount]; exact one_le_endCount_of_odd hL'_dec (hB_odd' x hx)
        have hN_pos : ∀ w : V, s(u, w) ∈ edgeUnion L₀ → 1 ≤ endCount L₀ w := by
          intro w hw
          rw [hL₀_union, Set.mem_sdiff, SimpleGraph.mem_edgeSet] at hw
          have hwu : w ≠ u := hw.1.ne.symm
          have hw_notB : w ∉ B := fun hm => hw.2 ⟨w, hm, rfl⟩
          have hw_odd : Odd (G.degree w) := Nat.not_even_iff_odd.mp fun he =>
            hw_notB (Finset.mem_filter.mpr ⟨(mem_neighborFinset G u w).mpr hw.1, he⟩)
          rw [map_homLe_endCount]
          exact one_le_endCount_of_odd hL'_dec (by rwa [hother_deg' w hwu hw_notB])
        -- Absorb `A ⊆ B` with `2 * A.card ≥ B.card` towards `u`!
        obtain ⟨A, L₁, hAB, hA_half, hL₁_len, hL₁_disj, hL₁_union, hL₁_u, hL₁_other⟩ :=
          absorb_half_star L₀ hL₀_disj u B hB_adj hB_not hB_pos hN_pos
        -- Check `endCount L₁ u > (B \ A).card`!
        have hLu_gt : (B \ A).card < endCount L₁ u := by
          have hrem : (B \ A).card = B.card - A.card := Finset.card_sdiff_of_subset hAB
          have hdu := hdeg' u
          simp only [↓reduceIte] at hdu
          by_cases hBeven : Even B.card
          · have hu_odd' : Odd (G'.degree u) := by
              rcases hu_odd with ⟨a, ha⟩; rcases hBeven with ⟨b, hb⟩; exact ⟨a - b, by omega⟩
            have hu_pos : 1 ≤ endCount L₀ u := by
              rw [map_homLe_endCount]; exact one_le_endCount_of_odd hL'_dec hu_odd'
            omega
          · have hBodd : Odd B.card := Nat.not_even_iff_odd.mp hBeven
            rcases hBodd with ⟨b, hb⟩
            omega
        -- Now absorb every remaining edge `s(u, w)` (`w ∈ B \ A`) TOWARDS `w` (outwards `u`)!
        -- Notice EVERY neighbor `z` of `w ∈ B \ A` in `G` has ODD degree in `G` (by `heven_indep`),
        -- so if `z ≠ u`, then `z ∉ B`, hence `endCount L z = endCount L₀ z ≥ 1`!
        have habs_rest : ∀ (R : Finset V), R ⊆ B \ A →
            ∃ L : List (PathPiece G),
              L.length = L₁.length ∧
              PairwiseEdgeDisj L ∧
              edgeUnion L = edgeUnion L₁ ∪ {e | ∃ w ∈ R, e = s(u, w)} ∧
              endCount L u + R.card = endCount L₁ u ∧
              (∀ z : V, z ≠ u → z ∉ B → endCount L z = endCount L₁ z) := by
          intro R
          induction R using Finset.induction_on with
          | empty =>
            intro _
            exact ⟨L₁, rfl, hL₁_disj, by simp, by simp, fun _ _ _ => rfl⟩
          | @insert w R hwR ihR =>
            intro hsub
            have hwBA : w ∈ B \ A := hsub (Finset.mem_insert_self w R)
            have hRsub : R ⊆ B \ A := fun x hx => hsub (Finset.mem_insert_of_mem hx)
            obtain ⟨Lk, hLk_len, hLk_disj, hLk_union, hLk_u, hLk_other⟩ := ihR hRsub
            have hwB : w ∈ B := (Finset.mem_sdiff.mp hwBA).1
            have hwA : w ∉ A := (Finset.mem_sdiff.mp hwBA).2
            have huw : G.Adj w u := (hB_adj w hwB).symm
            have hnot_w : s(w, u) ∉ edgeUnion Lk := by
              rw [Sym2.eq_swap, hLk_union, hL₁_union, Set.mem_union, Set.mem_union]
              rintro ((h0 | ⟨x, hxA, hEq⟩) | ⟨x, hxR, hEq⟩)
              · exact hB_not w hwB h0
              · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hEq
                rcases hEq with ⟨_, hwx⟩ | ⟨hux, _⟩
                · exact hwA (hwx ▸ hxA)
                · exact (hB_adj x (hAB hxA)).ne hux
              · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hEq
                rcases hEq with ⟨_, hwx⟩ | ⟨hux, _⟩
                · exact hwR (hwx ▸ hxR)
                · exact (hB_adj x (Finset.mem_sdiff.mp (hRsub hxR)).1).ne hux
            have hu_pos_k : 1 ≤ endCount Lk u := by
              have hRle : R.card < (B \ A).card := by
                have h1 : (insert w R).card ≤ (B \ A).card := Finset.card_le_card hsub
                rw [Finset.card_insert_of_notMem hwR] at h1; omega
              omega
            have hno_pass_w : ∀ z : V, s(w, z) ∈ edgeUnion Lk → 1 ≤ endCount Lk z := by
              intro z hz
              have hzu : z ≠ u := by
                intro h; subst h; exact hnot_w hz
              have hwz : G.Adj w z := by
                rcases Set.mem_iUnion₂.mp hz with ⟨Q, _, heQ⟩
                exact Q.walk.toSubgraph.adj_sub heQ
              have hz_odd : Odd (G.degree z) :=
                Nat.not_even_iff_odd.mp fun he => heven_indep w z hwz (hB_ev w hwB) he
              have hz_notB : z ∉ B := fun hm => Nat.not_even_iff_odd.mpr hz_odd (hB_ev z hm)
              have hz_notA : z ∉ A := fun hm => hz_notB (hAB hm)
              rw [hLk_other z hzu hz_notB, hL₁_other z hzu hz_notA, map_homLe_endCount]
              exact one_le_endCount_of_odd hL'_dec (by rwa [hother_deg' z hzu hz_notB])
            obtain ⟨Lk', hLk'_len, hLk'_disj, hLk'_union, _, hLk'_u, hLk'_other⟩ :=
              absorb_edge_zero_passing Lk hLk_disj w u huw hnot_w hu_pos_k hno_pass_w
            refine ⟨Lk', hLk'_len.trans hLk_len, hLk'_disj, ?_, ?_, ?_⟩
            · rw [hLk'_union, Sym2.eq_swap, hLk_union]
              ext e
              simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_ofPred_eq, Finset.mem_insert]
              constructor
              · rintro (rfl | h1 | ⟨x, hxR, rfl⟩)
                · exact Or.inr ⟨w, Or.inl rfl, rfl⟩
                · exact Or.inl h1
                · exact Or.inr ⟨x, Or.inr hxR, rfl⟩
              · rintro (h1 | ⟨x, rfl | hxR, rfl⟩)
                · exact Or.inr (Or.inl h1)
                · exact Or.inl rfl
                · exact Or.inr (Or.inr ⟨x, hxR, rfl⟩)
            · rw [Finset.card_insert_of_notMem hwR]; omega
            · intro z hzu hz_notB
              have hzw : z ≠ w := fun h => hz_notB (h ▸ hwB)
              rw [hLk'_other z hzw hzu, hLk_other z hzu hz_notB]
        obtain ⟨L, hL_len, hL_disj, hL_union, _, _⟩ := habs_rest (B \ A) (Finset.Subset.refl _)
        refine ⟨L, ⟨hL_disj, ?_⟩, ?_⟩
        · rw [hL_union, hL₁_union, hL₀_union]
          ext e
          simp only [Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq, E_B, Finset.mem_sdiff]
          constructor
          · rintro ((⟨heG, _⟩ | ⟨x, hxA, rfl⟩) | ⟨x, ⟨hxB, _⟩, rfl⟩)
            · exact heG
            · exact hB_adj x (hAB hxA)
            · exact hB_adj x hxB
          · intro heG
            by_cases heB : ∃ x ∈ B, e = s(u, x)
            · rcases heB with ⟨x, hxB, rfl⟩
              by_cases hxA : x ∈ A
              · exact Or.inl (Or.inr ⟨x, hxA, rfl⟩)
              · exact Or.inr ⟨x, ⟨hxB, hxA⟩, rfl⟩
            · exact Or.inl (Or.inl ⟨heG, heB⟩)
        · simp only [L₀, List.length_map] at hL₁_len; omega
      · -- Case 3: Every even vertex has NO neighbors at all (degree 0)!
        -- Restrict `G` to odd-degree vertices and apply `lovasz_all_odd_list`!
        let OddSet : Set V := {v : V | Odd (G.degree v)}
        let Go : SimpleGraph OddSet := G.induce OddSet
        have hno_ev_edge : ∀ a b : V, G.Adj a b → Odd (G.degree a) ∧ Odd (G.degree b) := by
          intro a b hab
          constructor
          · refine Nat.not_even_iff_odd.mp fun ha => ?_
            by_cases hb : Even (G.degree b)
            · exact heven_indep a b hab ha hb
            · exact hcase2 ⟨b, a, Nat.not_even_iff_odd.mp hb, hab.symm, ha⟩
          · refine Nat.not_even_iff_odd.mp fun hb => ?_
            by_cases ha : Even (G.degree a)
            · exact heven_indep a b hab ha hb
            · exact hcase2 ⟨a, b, Nat.not_even_iff_odd.mp ha, hab, hb⟩
        have hGo_odd : ∀ x : OddSet, Odd (Go.degree x) := by
          intro x
          have hdeg_eq : Go.degree x = G.degree x.val := by
            rw [← Go.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
            refine Finset.card_bij (fun y _ => y.val) ?_ ?_ ?_
            · intro y hy
              exact (mem_neighborFinset G x.val y.val).mpr ((mem_neighborFinset Go x y).mp hy)
            · intro y₁ _ y₂ _ h; exact Subtype.ext h
            · intro w hw
              have hxw : G.Adj x.val w := (mem_neighborFinset G x.val w).mp hw
              exact ⟨⟨w, (hno_ev_edge x.val w hxw).2⟩, (mem_neighborFinset Go x _).mpr hxw, rfl⟩
          rw [hdeg_eq]; exact x.property
        obtain ⟨Lo, hLo_dec, hLo_len, _⟩ := lovasz_all_odd_list Go hGo_odd
        let indHom : Go →g G := { toFun := Subtype.val, map_rel' := fun h => h }
        let L := Lo.map (PathPiece.map indHom Subtype.val_injective)
        refine ⟨L, ⟨hLo_dec.1.map _ _, ?_⟩, ?_⟩
        · rw [edgeUnion_map, hLo_dec.2]
          ext e
          induction e using Sym2.ind with | _ a b =>
          simp only [Set.mem_image, SimpleGraph.mem_edgeSet]
          constructor
          · rintro ⟨e₀, he₀, hEq⟩
            induction e₀ using Sym2.ind with | _ x y =>
            simp only [SimpleGraph.mem_edgeSet] at he₀
            simp only [Sym2.map_mk, indHom, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
              Prod.swap_prod_mk] at hEq
            rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact he₀
            · exact he₀.symm
          · intro hab
            obtain ⟨ha, hb⟩ := hno_ev_edge a b hab
            exact ⟨s(⟨a, ha⟩, ⟨b, hb⟩), hab, rfl⟩
        · have hcard : Fintype.card OddSet ≤ Fintype.card V := Fintype.card_subtype_le _
          simp only [L, List.length_map]
          omega



/- ## Section 6: Universal Path Surgery Engine -/

/-- A graph `G` is 'good' if it decomposes into at most `(n + 1) / 2` paths (i.e. `2 * |L| ≤ n + 1`). -/
private def IsGoodGraph {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ 2 * L.length ≤ Fintype.card V + 1

/-- Induction hypothesis: every smaller connected graph with max degree ≤ 5 is good. -/
private def SmallerGood (n : ℕ) : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
    Fintype.card W < n → H.Connected → (∀ v, H.degree v ≤ 5) → IsGoodGraph H

/-- Transfer a `PathPiece` from `G₁` to `G₂` when all edges of the walk lie in `G₂`. -/
private def PathPiece.transfer {V : Type*} {G₁ G₂ : SimpleGraph V}
    (P : PathPiece G₁) (h : ∀ e ∈ P.walk.edges, e ∈ G₂.edgeSet) : PathPiece G₂ where
  fst := P.fst
  snd := P.snd
  walk := P.walk.transfer G₂ (fun e he => h e he)
  isPath := by
    rw [Walk.isPath_def, Walk.support_transfer]
    exact P.isPath.support_nodup
  ne_ends := P.ne_ends

private lemma PathPiece.transfer_edgeSet {V : Type*} {G₁ G₂ : SimpleGraph V}
    (P : PathPiece G₁) (h : ∀ e ∈ P.walk.edges, e ∈ G₂.edgeSet) :
    (P.transfer h).walk.toSubgraph.edgeSet = P.walk.toSubgraph.edgeSet := by
  ext e
  simp only [PathPiece.transfer, Walk.mem_edges_toSubgraph, Walk.edges_transfer]

/-- Cast a `PairwiseEdgeDisj` list in `G₁` whose `edgeUnion` equals `G₂.edgeSet` into `G₂`. -/
private lemma cast_decomp_of_edgeUnion_eq {V : Type*} {G₁ G₂ : SimpleGraph V}
    (L : List (PathPiece G₁)) (hpd : PairwiseEdgeDisj L) (hU : edgeUnion L = G₂.edgeSet) :
    ∃ L₂ : List (PathPiece G₂), IsPathListDecomp G₂ L₂ ∧ L₂.length = L.length := by
  have hall : ∀ (M : List (PathPiece G₁)), PairwiseEdgeDisj M → edgeUnion M ⊆ G₂.edgeSet →
      ∃ M₂ : List (PathPiece G₂), PairwiseEdgeDisj M₂ ∧ edgeUnion M₂ = edgeUnion M ∧ M₂.length = M.length := by
    intro M
    induction M with
    | nil => intro _ _; exact ⟨[], List.Pairwise.nil, by simp, rfl⟩
    | cons P M ih =>
      intro hpdM hsubM
      rw [PairwiseEdgeDisj, List.pairwise_cons] at hpdM
      rw [edgeUnion_cons] at hsubM
      have hP : ∀ e ∈ P.walk.edges, e ∈ G₂.edgeSet := fun e he =>
        hsubM (Or.inl ((Walk.mem_edges_toSubgraph P.walk).mpr he))
      obtain ⟨M₂, hpd₂, hU₂, hlen₂⟩ := ih hpdM.2 (Set.Subset.trans Set.subset_union_right hsubM)
      refine ⟨P.transfer hP :: M₂, ?_, ?_, by simp [hlen₂]⟩
      · rw [PairwiseEdgeDisj, List.pairwise_cons]
        refine ⟨fun Q hQ => ?_, hpd₂⟩
        rw [P.transfer_edgeSet, Set.disjoint_left]
        intro e heP heQ
        have heM : e ∈ edgeUnion M := by rw [← hU₂]; exact Set.mem_iUnion₂.mpr ⟨Q, hQ, heQ⟩
        rcases Set.mem_iUnion₂.mp heM with ⟨R, hRM, heR⟩
        exact Set.disjoint_left.mp (hpdM.1 R hRM) heP heR
      · rw [edgeUnion_cons, P.transfer_edgeSet, hU₂, edgeUnion_cons]
  obtain ⟨L₂, hpd₂, hU₂, hlen₂⟩ := hall L hpd (hU ▸ Set.Subset.refl _)
  exact ⟨L₂, ⟨hpd₂, hU₂.trans hU⟩, hlen₂⟩

/-- Lift a decomposition of a graph `H` on `S : Set V` into any supergraph `Gplus` on `V`. -/
private lemma lift_induced_decomp {V : Type*} [DecidableEq V] {S : Set V}
    {H : SimpleGraph S} {Gplus : SimpleGraph V}
    (hmap : ∀ x y : S, H.Adj x y → Gplus.Adj x.val y.val)
    {L : List (PathPiece H)} (hL : IsPathListDecomp H L) :
    ∃ M : List (PathPiece Gplus),
      M.length = L.length ∧
      PairwiseEdgeDisj M ∧
      edgeUnion M = Sym2.map Subtype.val '' H.edgeSet ∧
      (∀ P ∈ M, ∀ v ∈ P.walk.support, v ∈ S) ∧
      (∀ x : S, endCount M x.val = endCount L x) := by
  let f : H →g Gplus := { toFun := Subtype.val, map_rel' := fun h => hmap _ _ h }
  let M := L.map (PathPiece.map f Subtype.val_injective)
  refine ⟨M, List.length_map _, hL.1.map f Subtype.val_injective, ?_, ?_, ?_⟩
  · rw [edgeUnion_map, hL.2]; rfl
  · intro P hP v hv
    rcases List.mem_map.mp hP with ⟨P₀, _, rfl⟩
    rw [PathPiece.map_support, List.mem_map] at hv
    rcases hv with ⟨x, _, rfl⟩
    exact x.property
  · intro x; exact endCount_map_apply f Subtype.val_injective L x

/-- Split a simple path `p` at any edge `s(a, b) ∈ p.toSubgraph.edgeSet`. -/
private lemma split_walk_at_edge {V : Type*} {G : SimpleGraph V} {u w a b : V}
    (p : G.Walk u w) (hp : p.IsPath) (he : s(a, b) ∈ p.toSubgraph.edgeSet) :
    ∃ (a' b' : V) (p₁ : G.Walk u a') (h : G.Adj a' b') (p₂ : G.Walk b' w),
      ((a' = a ∧ b' = b) ∨ (a' = b ∧ b' = a)) ∧
      p = p₁.append (Walk.cons h p₂) ∧
      p₁.IsPath ∧ p₂.IsPath ∧
      p₁.support.Disjoint p₂.support ∧
      s(a, b) ∉ p₁.toSubgraph.edgeSet ∧
      s(a, b) ∉ p₂.toSubgraph.edgeSet ∧
      Disjoint p₁.toSubgraph.edgeSet p₂.toSubgraph.edgeSet ∧
      p.toSubgraph.edgeSet = insert s(a, b) (p₁.toSubgraph.edgeSet ∪ p₂.toSubgraph.edgeSet) ∧
      (∀ z, z ∈ p.support ↔ z ∈ p₁.support ∨ z ∈ p₂.support) := by
  induction p with
  | nil => rw [Walk.mem_edges_toSubgraph] at he; simp at he
  | @cons x y w hadj rest ih =>
    have hiff := (Walk.cons_isPath_iff hadj rest).mp hp
    rw [Walk.mem_edges_toSubgraph, Walk.edges_cons, List.mem_cons] at he
    rcases he with hEq | hrest
    · have hor : (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
        simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hEq
        rcases hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h1.symm, h2.symm⟩
        · exact Or.inr ⟨h2.symm, h1.symm⟩
      refine ⟨x, y, Walk.nil, hadj, rest, hor, rfl, Walk.IsPath.nil, hiff.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro z hz1 hz2
        simp only [Walk.support_nil, List.mem_singleton] at hz1
        subst hz1; exact hiff.2 hz2
      · simp
      · intro hm
        rw [Walk.mem_edges_toSubgraph, hEq] at hm
        exact hiff.2 (Walk.fst_mem_support_of_mem_edges rest hm)
      · rw [Set.disjoint_left]; intro e h1 _; simp at h1
      · ext e
        simp only [Walk.mem_edges_toSubgraph, Walk.edges_cons, List.mem_cons, Set.mem_insert_iff,
          Set.mem_union, Walk.edges_nil, List.not_mem_nil, false_or, hEq]
      · intro z; simp [Walk.support_cons]
    · obtain ⟨a', b', p₁, h', p₂, hor, hpeq, hp1, hp2, hdisj, hnot1, hnot2, hed, hunion, hsupp⟩ :=
        ih hiff.1 ((Walk.mem_edges_toSubgraph rest).mpr hrest)
      have hx_not_p1 : x ∉ p₁.support := fun hm => hiff.2 ((hsupp x).mpr (Or.inl hm))
      have hx_not_p2 : x ∉ p₂.support := fun hm => hiff.2 ((hsupp x).mpr (Or.inr hm))
      have hne_xy_ab : s(x, y) ≠ s(a, b) := by
        intro hEq
        rw [← hEq] at hrest
        exact hiff.2 (Walk.fst_mem_support_of_mem_edges rest hrest)
      refine ⟨a', b', Walk.cons hadj p₁, h', p₂, hor, by rw [hpeq]; rfl,
        Walk.IsPath.cons hp1 hx_not_p1, hp2, ?_, ?_, hnot2, ?_, ?_, ?_⟩
      · intro z hz1 hz2
        simp only [Walk.support_cons, List.mem_cons] at hz1
        rcases hz1 with rfl | hz1'
        · exact hx_not_p2 hz2
        · exact hdisj hz1' hz2
      · rw [Walk.mem_edges_toSubgraph, Walk.edges_cons, List.mem_cons]
        rintro (hEq | hm)
        · exact hne_xy_ab hEq.symm
        · exact hnot1 ((Walk.mem_edges_toSubgraph p₁).mpr hm)
      · rw [Set.disjoint_left]
        intro e he1 he2
        rw [Walk.mem_edges_toSubgraph, Walk.edges_cons, List.mem_cons] at he1
        rcases he1 with rfl | hm
        · rw [Walk.mem_edges_toSubgraph] at he2
          exact hx_not_p2 (Walk.fst_mem_support_of_mem_edges p₂ he2)
        · exact Set.disjoint_left.mp hed ((Walk.mem_edges_toSubgraph p₁).mpr hm) he2
      · ext e
        have hEq_rest : e ∈ rest.edges ↔ e = s(a, b) ∨ e ∈ p₁.edges ∨ e ∈ p₂.edges := by
          simpa only [Walk.mem_edges_toSubgraph, Set.mem_insert_iff, Set.mem_union] using
            (Iff.of_eq (congrArg (e ∈ ·) hunion))
        simp only [Walk.mem_edges_toSubgraph, Walk.edges_cons, List.mem_cons, Set.mem_insert_iff,
          Set.mem_union]
        constructor
        · rintro (rfl | hr)
          · exact Or.inr (Or.inl (Or.inl rfl))
          · rcases hEq_rest.mp hr with h1 | h2 | h3
            · exact Or.inl h1
            · exact Or.inr (Or.inl (Or.inr h2))
            · exact Or.inr (Or.inr h3)
        · rintro (h1 | (rfl | h2) | h3)
          · exact Or.inr (hEq_rest.mpr (Or.inl h1))
          · exact Or.inl rfl
          · exact Or.inr (hEq_rest.mpr (Or.inr (Or.inl h2)))
          · exact Or.inr (hEq_rest.mpr (Or.inr (Or.inr h3)))
      · intro z
        simp only [Walk.support_cons, List.mem_cons, hsupp z]
        tauto

/-- Replace edge `s(a, b)` inside simple path `p` by a simple path `r : G.Walk a b` whose internal
vertices are disjoint from `p.support`. -/
private lemma replace_edge_in_walk {V : Type*} {G : SimpleGraph V} {u w a b : V}
    (p : G.Walk u w) (hp : p.IsPath) (he : s(a, b) ∈ p.toSubgraph.edgeSet)
    (r : G.Walk a b) (hr : r.IsPath)
    (hfresh : ∀ z ∈ r.support, z ≠ a → z ≠ b → z ∉ p.support) :
    ∃ p' : G.Walk u w,
      p'.IsPath ∧
      p'.toSubgraph.edgeSet = r.toSubgraph.edgeSet ∪ (p.toSubgraph.edgeSet \ {s(a, b)}) ∧
      (∀ z, z ∈ p'.support → z ∈ p.support ∨ z ∈ r.support) := by
  obtain ⟨a', b', p₁, h, p₂, hor, hpeq, hp1, hp2, hdisj, hnot1, hnot2, _, hunion, hsupp⟩ :=
    split_walk_at_edge p hp he
  have hr' : ∃ r' : G.Walk a' b', r'.IsPath ∧
      r'.toSubgraph.edgeSet = r.toSubgraph.edgeSet ∧
      (∀ z, z ∈ r'.support ↔ z ∈ r.support) := by
    rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨r, hr, rfl, fun _ => Iff.rfl⟩
    · exact ⟨r.reverse, hr.reverse, congrArg Subgraph.edgeSet (Walk.toSubgraph_reverse r),
        fun z => by simp [Walk.support_reverse]⟩
  rcases hr' with ⟨r', hr'_path, hr'_edge, hr'_supp⟩
  have hfresh' : ∀ z ∈ r'.support, z ≠ a' → z ≠ b' → z ∉ p.support := by
    intro z hz ha' hb'
    apply hfresh z ((hr'_supp z).mp hz)
    · rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    · rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have ha'_not_tail : a' ∉ r'.support.tail := by
    cases r' with
    | nil => simp
    | cons _ _ =>
      have hnd := hr'_path.support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnd
      simpa [Walk.support_cons] using hnd.1
  have hdisj1 : p₁.support.Disjoint r'.support.tail := by
    intro z hz1 hzr
    have hz_r : z ∈ r'.support := List.mem_of_mem_tail hzr
    have hza : z ≠ a' := fun hEq => ha'_not_tail (hEq ▸ hzr)
    have hzb : z ≠ b' := fun hEq => hdisj hz1 (hEq ▸ Walk.start_mem_support p₂)
    exact hfresh' z hz_r hza hzb ((hsupp z).mpr (Or.inl hz1))
  have hp1r : (p₁.append r').IsPath := isPath_append_of_disjoint hp1 hr'_path hdisj1
  have hb'_not_tail : b' ∉ p₂.support.tail := by
    cases p₂ with
    | nil => simp
    | cons _ _ =>
      have hnd := hp2.support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnd
      simpa [Walk.support_cons] using hnd.1
  have hdisj2 : (p₁.append r').support.Disjoint p₂.support.tail := by
    intro z hz12 hz2
    have hz_p2 : z ∈ p₂.support := List.mem_of_mem_tail hz2
    have hzb : z ≠ b' := fun hEq => hb'_not_tail (hEq ▸ hz2)
    rw [Walk.support_append, List.mem_append] at hz12
    rcases hz12 with hz1 | hzr
    · exact hdisj hz1 hz_p2
    · have hz_r : z ∈ r'.support := List.mem_of_mem_tail hzr
      have hza : z ≠ a' := fun hEq => ha'_not_tail (hEq ▸ hzr)
      exact hfresh' z hz_r hza hzb ((hsupp z).mpr (Or.inr hz_p2))
  refine ⟨(p₁.append r').append p₂, isPath_append_of_disjoint hp1r hp2 hdisj2, ?_, ?_⟩
  · ext e
    rw [hunion]
    simp only [Walk.mem_edges_toSubgraph, Walk.edges_append, List.mem_append, Set.mem_union,
      Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    have hr'_e : e ∈ r'.edges ↔ e ∈ r.edges := by
      simpa only [Walk.mem_edges_toSubgraph] using (Iff.of_eq (congrArg (e ∈ ·) hr'_edge))
    rw [hr'_e]
    have h1 : s(a, b) ∉ p₁.toSubgraph.edgeSet := hnot1
    have h2 : s(a, b) ∉ p₂.toSubgraph.edgeSet := hnot2
    simp only [Walk.mem_edges_toSubgraph] at h1 h2
    by_cases hEq : e = s(a, b)
    · subst hEq
      constructor
      · rintro ((hm | hm) | hm)
        · exact absurd hm h1
        · exact Or.inl hm
        · exact absurd hm h2
      · rintro (hm | ⟨_, hne⟩)
        · exact Or.inl (Or.inr hm)
        · exact absurd rfl hne
    · tauto
  · intro z hz
    rw [Walk.support_append, Walk.support_append, List.mem_append, List.mem_append] at hz
    rcases hz with (hz1 | hzr) | hz2
    · exact Or.inl ((hsupp z).mpr (Or.inl hz1))
    · exact Or.inr ((hr'_supp z).mp (List.mem_of_mem_tail hzr))
    · exact Or.inl ((hsupp z).mpr (Or.inr (List.mem_of_mem_tail hz2)))

/-- Replace edge `s(a, b)` inside a pairwise edge-disjoint list `L` by a simple path `r : G.Walk a b`
whose internal vertices lie outside `S` (a set containing all supports in `L`). -/
private lemma replace_edge_in_list {V : Type*} {G : SimpleGraph V}
    (L : List (PathPiece G)) (hpd : PairwiseEdgeDisj L)
    (S : Set V) (hsupp : ∀ P ∈ L, ∀ z ∈ P.walk.support, z ∈ S)
    {a b : V} (he : s(a, b) ∈ edgeUnion L)
    (r : G.Walk a b) (hr : r.IsPath)
    (hfresh : ∀ z ∈ r.support, z ≠ a → z ≠ b → z ∉ S)
    (hr_disj : Disjoint r.toSubgraph.edgeSet (edgeUnion L \ {s(a, b)})) :
    ∃ L' : List (PathPiece G),
      L'.length = L.length ∧
      PairwiseEdgeDisj L' ∧
      edgeUnion L' = r.toSubgraph.edgeSet ∪ (edgeUnion L \ {s(a, b)}) ∧
      (∀ P ∈ L', ∀ z ∈ P.walk.support, z ∈ S ∪ {z | z ∈ r.support}) := by
  rcases Set.mem_iUnion₂.mp he with ⟨Q, hQL, heQ⟩
  rw [List.mem_iff_getElem] at hQL
  rcases hQL with ⟨i, hi, rfl⟩
  let fi : Fin L.length := ⟨i, hi⟩
  obtain ⟨q', hq'_path, hq'_edge, hq'_supp⟩ :=
    replace_edge_in_walk (L[i]).walk (L[i]).isPath heQ r hr
      (fun z hz ha hb hp => hfresh z hz ha hb (hsupp L[i] (List.getElem_mem hi) z hp))
  let Q' : PathPiece G := ⟨(L[i]).fst, (L[i]).snd, q', hq'_path, (L[i]).ne_ends⟩
  let L' := L.set i Q'
  have hdisj_other : ∀ j : Fin L.length, j ≠ fi →
      Disjoint Q'.walk.toSubgraph.edgeSet (L[j.val]).walk.toSubgraph.edgeSet := by
    intro j hji
    change Disjoint q'.toSubgraph.edgeSet (L[j.val]).walk.toSubgraph.edgeSet
    rw [hq'_edge]
    have hdj : Disjoint (L[i]).walk.toSubgraph.edgeSet (L[j.val]).walk.toSubgraph.edgeSet := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hji.symm) with hlt | hgt
      · exact List.pairwise_iff_getElem.mp hpd i j.val hi j.isLt hlt
      · exact (List.pairwise_iff_getElem.mp hpd j.val i j.isLt hi hgt).symm
    have hsub : (L[j.val]).walk.toSubgraph.edgeSet ⊆ edgeUnion L \ {s(a, b)} := by
      intro e hej
      refine ⟨Set.mem_iUnion₂.mpr ⟨L[j.val], List.getElem_mem j.isLt, hej⟩, ?_⟩
      rintro rfl
      exact Set.disjoint_left.mp hdj heQ hej
    exact Disjoint.union_left (hr_disj.mono_right hsub) (hdj.mono_left Set.sdiff_subset)
  refine ⟨L', List.length_set, pairwiseEdgeDisj_set hpd fi Q' hdisj_other, ?_, ?_⟩
  · rw [edgeUnion_set L fi Q' hpd]
    change q'.toSubgraph.edgeSet ∪ (edgeUnion L \ (L[i]).walk.toSubgraph.edgeSet) = _
    rw [hq'_edge]
    have hQi_sub : (L[i]).walk.toSubgraph.edgeSet ⊆ edgeUnion L :=
      fun e hm => Set.mem_iUnion₂.mpr ⟨L[i], List.getElem_mem hi, hm⟩
    ext e
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
    by_cases hm : e ∈ (L[i]).walk.toSubgraph.edgeSet
    · have hL' := hQi_sub hm
      by_cases hEq : e = s(a, b)
      · subst hEq; tauto
      · tauto
    · by_cases hEq : e = s(a, b)
      · subst hEq; exact absurd heQ hm
      · tauto
  · intro P hP z hz
    rw [List.mem_iff_getElem] at hP
    rcases hP with ⟨j, hj, rfl⟩
    simp only [L', List.length_set] at hj
    by_cases hji : j = i
    · subst hji
      dsimp only [L'] at hz
      rw [List.getElem_set_self] at hz
      rcases hq'_supp z hz with hp | hr'
      · exact Or.inl (hsupp L[j] (List.getElem_mem hi) z hp)
      · exact Or.inr hr'
    · dsimp only [L'] at hz
      rw [List.getElem_set_ne (Ne.symm hji)] at hz
      exact Or.inl (hsupp L[j] (List.getElem_mem hj) z hz)

/-- Extract the unique piece containing edge `e ∈ edgeUnion L`. -/
private lemma extract_piece_with_edge {V : Type*} {G : SimpleGraph V}
    (L : List (PathPiece G)) (hpd : PairwiseEdgeDisj L) {e : Sym2 V} (he : e ∈ edgeUnion L) :
    ∃ (P : PathPiece G) (L' : List (PathPiece G)),
      e ∈ P.walk.toSubgraph.edgeSet ∧
      P ∈ L ∧ (∀ Q ∈ L', Q ∈ L) ∧
      L.length = L'.length + 1 ∧
      PairwiseEdgeDisj L' ∧
      Disjoint P.walk.toSubgraph.edgeSet (edgeUnion L') ∧
      edgeUnion L = P.walk.toSubgraph.edgeSet ∪ edgeUnion L' := by
  induction L with
  | nil => simp at he
  | cons A L ih =>
    rw [PairwiseEdgeDisj, List.pairwise_cons] at hpd
    rw [edgeUnion_cons, Set.mem_union] at he
    by_cases heA : e ∈ A.walk.toSubgraph.edgeSet
    · refine ⟨A, L, heA, List.mem_cons_self, fun Q hQ => List.mem_cons_of_mem A hQ, rfl, hpd.2, ?_,
        edgeUnion_cons A L⟩
      rw [Set.disjoint_left]
      intro x hxA hxL
      rcases Set.mem_iUnion₂.mp hxL with ⟨Q, hQL, hxQ⟩
      exact Set.disjoint_left.mp (hpd.1 Q hQL) hxA hxQ
    · obtain ⟨P, L', heP, hPL, hsub, hlen, hpd', hdisj', hunion'⟩ := ih hpd.2 (he.resolve_left heA)
      refine ⟨P, A :: L', heP, List.mem_cons_of_mem A hPL, ?_, by simp [hlen], ?_, ?_, ?_⟩
      · intro Q hQ
        rcases List.mem_cons.mp hQ with rfl | hQ'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem A (hsub Q hQ')
      · rw [PairwiseEdgeDisj, List.pairwise_cons]
        exact ⟨fun Q hQ => hpd.1 Q (hsub Q hQ), hpd'⟩
      · rw [edgeUnion_cons]
        exact Disjoint.union_right (hpd.1 P hPL).symm hdisj'
      · rw [edgeUnion_cons, edgeUnion_cons, hunion']
        ext x; simp only [Set.mem_union]; tauto

/-- Extract a piece ending at `v` (oriented so `P.snd = v`) whenever `1 ≤ endCount L v`. -/
private lemma extract_piece_with_end {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (L : List (PathPiece G)) (hpd : PairwiseEdgeDisj L) (v : V) (hpos : 1 ≤ endCount L v) :
    ∃ (P : PathPiece G) (L' : List (PathPiece G)),
      P.snd = v ∧
      (∀ z ∈ P.walk.support, ∃ Q ∈ L, z ∈ Q.walk.support) ∧
      (∀ Q ∈ L', Q ∈ L) ∧
      L.length = L'.length + 1 ∧
      PairwiseEdgeDisj L' ∧
      Disjoint P.walk.toSubgraph.edgeSet (edgeUnion L') ∧
      edgeUnion L = P.walk.toSubgraph.edgeSet ∪ edgeUnion L' := by
  induction L with
  | nil => simp at hpos
  | cons A L ih =>
    rw [PairwiseEdgeDisj, List.pairwise_cons] at hpd
    rw [endCount_cons] at hpos
    by_cases hvA : v = A.fst ∨ v = A.snd
    · have hor : ∃ P : PathPiece G, P.snd = v ∧
          P.walk.toSubgraph.edgeSet = A.walk.toSubgraph.edgeSet ∧
          (∀ z ∈ P.walk.support, z ∈ A.walk.support) := by
        rcases hvA with rfl | rfl
        · exact ⟨A.reverse, rfl, A.reverse_edgeSet, fun z hz => by simpa using hz⟩
        · exact ⟨A, rfl, rfl, fun _ hz => hz⟩
      rcases hor with ⟨P, hPsnd, hPedge, hPsupp⟩
      refine ⟨P, L, hPsnd, fun z hz => ⟨A, List.mem_cons_self, hPsupp z hz⟩,
        fun Q hQ => List.mem_cons_of_mem A hQ, rfl, hpd.2, ?_, ?_⟩
      · rw [hPedge, Set.disjoint_left]
        intro x hxA hxL
        rcases Set.mem_iUnion₂.mp hxL with ⟨Q, hQL, hxQ⟩
        exact Set.disjoint_left.mp (hpd.1 Q hQL) hxA hxQ
      · rw [edgeUnion_cons, hPedge]
    · simp only [hvA, ↓reduceIte, zero_add] at hpos
      obtain ⟨P, L', hPsnd, hPsupp, hsub, hlen, hpd', hdisj', hunion'⟩ := ih hpd.2 hpos
      refine ⟨P, A :: L', hPsnd, fun z hz => by
          rcases hPsupp z hz with ⟨Q, hQL, hzQ⟩; exact ⟨Q, List.mem_cons_of_mem A hQL, hzQ⟩,
        fun Q hQ => by rcases List.mem_cons.mp hQ with rfl | hQ'; exact List.mem_cons_self; exact List.mem_cons_of_mem A (hsub Q hQ'),
        by simp [hlen], ?_, ?_, ?_⟩
      · rw [PairwiseEdgeDisj, List.pairwise_cons]
        exact ⟨fun Q hQ => hpd.1 Q (hsub Q hQ), hpd'⟩
      · rw [edgeUnion_cons]
        refine Disjoint.union_right ?_ hdisj'
        rw [Set.disjoint_left]
        intro e heP heA
        have heL : e ∈ edgeUnion L := by rw [hunion']; exact Or.inl heP
        rcases Set.mem_iUnion₂.mp heL with ⟨Q, hQL, heQ⟩
        exact Set.disjoint_left.mp (hpd.1 Q hQL) heA heQ
      · rw [edgeUnion_cons, edgeUnion_cons, hunion']
        ext x; simp only [Set.mem_union]; tauto

private lemma pairwiseEdgeDisj_cons_of_disjoint {V : Type*} {G : SimpleGraph V}
    {P : PathPiece G} {L : List (PathPiece G)}
    (hpd : PairwiseEdgeDisj L) (hd : Disjoint P.walk.toSubgraph.edgeSet (edgeUnion L)) :
    PairwiseEdgeDisj (P :: L) := by
  rw [PairwiseEdgeDisj, List.pairwise_cons]
  exact ⟨fun Q hQ => hd.mono_right (fun e he => Set.mem_iUnion₂.mpr ⟨Q, hQ, he⟩), hpd⟩

private lemma pairwiseEdgeDisj_append_of_disjoint {V : Type*} {G : SimpleGraph V}
    {L₁ L₂ : List (PathPiece G)} (h1 : PairwiseEdgeDisj L₁) (h2 : PairwiseEdgeDisj L₂)
    (hd : Disjoint (edgeUnion L₁) (edgeUnion L₂)) :
    PairwiseEdgeDisj (L₁ ++ L₂) := by
  rw [PairwiseEdgeDisj, List.pairwise_append]
  exact ⟨h1, h2, fun P hP Q hQ => hd.mono
    (fun e he => Set.mem_iUnion₂.mpr ⟨P, hP, he⟩)
    (fun e he => Set.mem_iUnion₂.mpr ⟨Q, hQ, he⟩)⟩

/-- **Universal Connectivity Lemma (`connected_of_anchors`)**:
If `G` is connected, `H` on `S : Set V` contains `G.induce S`, and `B ⊆ S` is a nonempty set of
anchors that are mutually reachable in `H` and contain every `x ∈ S` adjacent in `G` to `V \ S`,
then `H` is connected! -/
private lemma connected_of_anchors {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    {S : Set V} {H : SimpleGraph S}
    (hsub : ∀ x y : S, G.Adj x.val y.val → H.Adj x y)
    {B : Set S} (hBne : B.Nonempty)
    (hB_reach : ∀ b₁ ∈ B, ∀ b₂ ∈ B, H.Reachable b₁ b₂)
    (hB_bdry : ∀ x : S, ∀ z : V, z ∉ S → G.Adj x.val z → x ∈ B) :
    H.Connected := by
  rcases hBne with ⟨b₀, hb₀⟩
  haveI : Nonempty S := ⟨b₀⟩
  have hto_b0 : ∀ x : S, H.Reachable x b₀ := by
    intro x
    obtain ⟨w⟩ := hG x.val b₀.val
    have hwalk : ∀ {a b : V} (p : G.Walk a b), (ha : a ∈ S) → b = b₀.val →
        H.Reachable ⟨a, ha⟩ b₀ := by
      intro a b p
      induction p with
      | nil =>
        intro ha hEq
        have hs : (⟨_, ha⟩ : S) = b₀ := Subtype.ext hEq
        rw [hs]
      | @cons a c b hadj rest ih =>
        intro ha hEq
        by_cases hc : c ∈ S
        · exact (Adj.reachable (hsub ⟨a, ha⟩ ⟨c, hc⟩ hadj)).trans (ih hc hEq)
        · exact hB_reach ⟨a, ha⟩ (hB_bdry ⟨a, ha⟩ c hc hadj) b₀ hb₀
    exact hwalk w x.property rfl
  exact ⟨fun x y => (hto_b0 x).trans (hto_b0 y).symm⟩

/-- **Universal Degree Bound (`degree_induce_add_le`)**:
If `H` on `S : Set V` agrees with `G` on `G`-edges inside `S`, then for any `x : S`,
`H.degree x + lost.card ≤ G.degree x.val + gained.card`. -/
private lemma degree_induce_add_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Set V} [Fintype S] (H : SimpleGraph S) [DecidableRel H.Adj]
    (x : S) (L_out : Finset V) (G_in : Finset S)
    (hL : ∀ w ∈ L_out, G.Adj x.val w ∧ w ∉ S)
    (hG : ∀ y : S, H.Adj x y → ¬ G.Adj x.val y.val → y ∈ G_in) :
    H.degree x + L_out.card ≤ G.degree x.val + G_in.card := by
  classical
  rw [← H.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
  let Old := (H.neighborFinset x).filter (fun y : S => G.Adj x.val y.val)
  let New := (H.neighborFinset x).filter (fun y : S => ¬ G.Adj x.val y.val)
  have hpart : (H.neighborFinset x).card = Old.card + New.card := by
    have hu : Old ∪ New = H.neighborFinset x := by
      ext y; simp only [Old, New, Finset.mem_union, Finset.mem_filter]; tauto
    have hd : Disjoint Old New := by
      rw [Finset.disjoint_left]; intro y h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    rw [← hu, Finset.card_union_of_disjoint hd]
  have hNew : New.card ≤ G_in.card := Finset.card_le_card fun y hy => by
    rcases Finset.mem_filter.mp hy with ⟨hyH, hnot⟩
    exact hG y ((mem_neighborFinset H x y).mp hyH) hnot
  let OldImg := Old.image Subtype.val
  have hOldCard : OldImg.card = Old.card := Finset.card_image_of_injective Old Subtype.val_injective
  have hdisj : Disjoint OldImg L_out := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    rcases Finset.mem_image.mp hw1 with ⟨y, _, rfl⟩
    exact (hL y.val hw2).2 y.property
  have hsub : OldImg ∪ L_out ⊆ G.neighborFinset x.val := by
    intro w hw
    rcases Finset.mem_union.mp hw with hw1 | hw2
    · rcases Finset.mem_image.mp hw1 with ⟨y, hy, rfl⟩
      exact (mem_neighborFinset G x.val y.val).mpr (Finset.mem_filter.mp hy).2
    · exact (mem_neighborFinset G x.val w).mpr (hL w hw2).1
  have hcard_le := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, hOldCard] at hcard_le
  omega

/-- Connectedness of an induced connected component. -/
private lemma connected_induce_component {V : Type*} {H : SimpleGraph V}
    (c : H.ConnectedComponent) : (H.induce c.supp).Connected := by
  classical
  rcases c.nonempty_supp with ⟨x₀, hx₀⟩
  have : Nonempty c.supp := ⟨⟨x₀, hx₀⟩⟩
  refine ⟨fun a b => ?_⟩
  have hreach : H.Reachable a.val b.val := by
    have ha : H.connectedComponentMk a.val = c := a.property
    have hb : H.connectedComponentMk b.val = c := b.property
    exact ConnectedComponent.exact (ha.trans hb.symm)
  obtain ⟨w⟩ := hreach
  have hsupp : ∀ z ∈ w.support, z ∈ c.supp := by
    intro z hz
    have hrz : H.Reachable a.val z := Walk.reachable (w.takeUntil z hz)
    have hmk : H.connectedComponentMk a.val = H.connectedComponentMk z :=
      ConnectedComponent.sound hrz
    change H.connectedComponentMk z = c
    rw [← hmk]; exact a.property
  exact ⟨w.induce c.supp hsupp⟩

/-- Explicit short simple path constructors (length 1 to 5). -/
private def walk1 {V : Type*} {G : SimpleGraph V} {a b : V} (h : G.Adj a b) : G.Walk a b :=
  Walk.cons h Walk.nil

private lemma walk1_isPath {V : Type*} {G : SimpleGraph V} {a b : V} (h : G.Adj a b) :
    (walk1 h).IsPath := Walk.IsPath.cons Walk.IsPath.nil (by simp [h.ne])

private lemma walk1_edgeSet {V : Type*} {G : SimpleGraph V} {a b : V} (h : G.Adj a b) :
    (walk1 h).toSubgraph.edgeSet = {s(a, b)} := by
  ext e; simp [walk1]

private def walk2 {V : Type*} {G : SimpleGraph V} {a b c : V} (h1 : G.Adj a b) (h2 : G.Adj b c) :
    G.Walk a c := Walk.cons h1 (Walk.cons h2 Walk.nil)

private lemma walk2_isPath {V : Type*} {G : SimpleGraph V} {a b c : V}
    (h1 : G.Adj a b) (h2 : G.Adj b c) (hac : a ≠ c) : (walk2 h1 h2).IsPath :=
  Walk.IsPath.cons (walk1_isPath h2) (by simp [walk1, h1.ne, hac])

private lemma walk2_edgeSet {V : Type*} {G : SimpleGraph V} {a b c : V}
    (h1 : G.Adj a b) (h2 : G.Adj b c) :
    (walk2 h1 h2).toSubgraph.edgeSet = {s(a, b), s(b, c)} := by
  ext e; simp [walk2, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

private def walk3 {V : Type*} {G : SimpleGraph V} {a b c d : V}
    (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c d) : G.Walk a d :=
  Walk.cons h1 (walk2 h2 h3)

private lemma walk3_isPath {V : Type*} {G : SimpleGraph V} {a b c d : V}
    (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c d)
    (hac : a ≠ c) (had : a ≠ d) (hbd : b ≠ d) : (walk3 h1 h2 h3).IsPath :=
  Walk.IsPath.cons (walk2_isPath h2 h3 hbd) (by simp [walk2, h1.ne, hac, had])

private lemma walk3_edgeSet {V : Type*} {G : SimpleGraph V} {a b c d : V}
    (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c d) :
    (walk3 h1 h2 h3).toSubgraph.edgeSet = {s(a, b), s(b, c), s(c, d)} := by
  ext e; simp [walk3, walk2, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

private def walk4 {V : Type*} {G : SimpleGraph V} {a b c d e : V}
    (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c d) (h4 : G.Adj d e) : G.Walk a e :=
  Walk.cons h1 (walk3 h2 h3 h4)

private lemma walk4_isPath {V : Type*} {G : SimpleGraph V} {a b c d e : V}
    (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c d) (h4 : G.Adj d e)
    (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (hbd : b ≠ d) (hbe : b ≠ e) (hce : c ≠ e) :
    (walk4 h1 h2 h3 h4).IsPath :=
  Walk.IsPath.cons (walk3_isPath h2 h3 h4 hbd hbe hce) (by simp [walk3, walk2, h1.ne, hac, had, hae])

private lemma walk4_edgeSet {V : Type*} {G : SimpleGraph V} {a b c d e : V}
    (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c d) (h4 : G.Adj d e) :
    (walk4 h1 h2 h3 h4).toSubgraph.edgeSet = {s(a, b), s(b, c), s(c, d), s(d, e)} := by
  ext x; simp [walk4, walk3, walk2, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

private def walk5 {V : Type*} {G : SimpleGraph V} {a b c d e f : V}
    (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c d) (h4 : G.Adj d e) (h5 : G.Adj e f) :
    G.Walk a f := Walk.cons h1 (walk4 h2 h3 h4 h5)

private lemma walk5_isPath {V : Type*} {G : SimpleGraph V} {a b c d e f : V}
    (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c d) (h4 : G.Adj d e) (h5 : G.Adj e f)
    (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (haf : a ≠ f)
    (hbd : b ≠ d) (hbe : b ≠ e) (hbf : b ≠ f) (hce : c ≠ e) (hcf : c ≠ f) (hdf : d ≠ f) :
    (walk5 h1 h2 h3 h4 h5).IsPath :=
  Walk.IsPath.cons (walk4_isPath h2 h3 h4 h5 hbd hbe hbf hce hcf hdf)
    (by simp [walk4, walk3, walk2, h1.ne, hac, had, hae, haf])

private lemma walk5_edgeSet {V : Type*} {G : SimpleGraph V} {a b c d e f : V}
    (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c d) (h4 : G.Adj d e) (h5 : G.Adj e f) :
    (walk5 h1 h2 h3 h4 h5).toSubgraph.edgeSet = {s(a, b), s(b, c), s(c, d), s(d, e), s(e, f)} := by
  ext x; simp [walk5, walk4, walk3, walk2, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

/-- Helper: build a graph on `S : Set V` by adding a set of extra edges `E : Set (Sym2 V)` to `G.induce S`. -/
private def induceAdd {V : Type*} (G : SimpleGraph V) (S : Set V) (E : Set (Sym2 V)) : SimpleGraph S where
  Adj x y := x ≠ y ∧ (G.Adj x.val y.val ∨ s(x.val, y.val) ∈ E)
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, h.elim (fun h1 => Or.inl h1.symm) (fun h2 => Or.inr (Sym2.eq_swap ▸ h2))⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Helper: supergraph `G ⊔ fromEdgeSet E` on `V`. -/
private def addEdges {V : Type*} (G : SimpleGraph V) (E : Set (Sym2 V)) : SimpleGraph V where
  Adj x y := x ≠ y ∧ (G.Adj x y ∨ s(x, y) ∈ E)
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, h.elim (fun h1 => Or.inl h1.symm) (fun h2 => Or.inr (Sym2.eq_swap ▸ h2))⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma le_addEdges {V : Type*} (G : SimpleGraph V) (E : Set (Sym2 V)) : G ≤ addEdges G E :=
  fun _ _ h => ⟨h.ne, Or.inl h⟩

private lemma induceAdd_map_addEdges {V : Type*} (G : SimpleGraph V) (S : Set V) (E : Set (Sym2 V)) :
    ∀ x y : S, (induceAdd G S E).Adj x y → (addEdges G E).Adj x.val y.val :=
  fun _ _ ⟨hne, h⟩ => ⟨Subtype.val_injective.ne hne, h⟩

private lemma card_subtype_ne {V : Type*} [Fintype V] [DecidableEq V] (u : V) :
    Fintype.card {x : V // x ≠ u} + 1 = Fintype.card V := by
  classical
  have h1 : Fintype.card {x : V // x ≠ u} = (Finset.univ.erase u).card :=
    Fintype.card_of_subtype (Finset.univ.erase u) (by simp)
  rw [h1, Finset.card_erase_add_one (Finset.mem_univ u), Finset.card_univ]

private lemma card_subtype_ne2 {V : Type*} [Fintype V] [DecidableEq V] {u v : V} (huv : u ≠ v) :
    Fintype.card {x : V // x ≠ u ∧ x ≠ v} + 2 = Fintype.card V := by
  classical
  let s : Finset V := {u, v}
  have h1 : Fintype.card {x : V // x ≠ u ∧ x ≠ v} = (Finset.univ \ s).card := by
    rw [Fintype.card_of_subtype (Finset.univ \ s)]
    intro x; simp [s]
  rw [h1, Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ, Finset.card_pair huv]
  have h2 : 2 ≤ Fintype.card V := by
    have := Finset.card_le_univ s; rw [Finset.card_pair huv] at this; exact this
  omega

private lemma card_subtype_ne3 {V : Type*} [Fintype V] [DecidableEq V] {u v w : V}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    Fintype.card {x : V // x ≠ u ∧ x ≠ v ∧ x ≠ w} + 3 = Fintype.card V := by
  classical
  let s : Finset V := {u, v, w}
  have hscard : s.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [huv, huw]), Finset.card_pair hvw]
  have h1 : Fintype.card {x : V // x ≠ u ∧ x ≠ v ∧ x ≠ w} = (Finset.univ \ s).card := by
    rw [Fintype.card_of_subtype (Finset.univ \ s)]
    intro x; simp [s]
  rw [h1, Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ, hscard]
  have h3 : 3 ≤ Fintype.card V := by
    have := Finset.card_le_univ s; rw [hscard] at this; exact this
  omega


/- ## Section 6.5: Floor-Bound Infrastructure, Exc5 Exclusions, K₅/K₅-e Extraction, Base n=5, and Rooted Bridge -/

/-- A graph `G` satisfies the floor bound if it decomposes into at most `⌊|V|/2⌋` paths. -/
private def IsFloorGood {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ 2 * L.length ≤ Fintype.card V

/-- The three odd semi-cliques with `Δ(G) ≤ 5`: `K₃`, `K₅`, and `K₅ - e`. -/
private noncomputable def IsExc5 {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  (Fintype.card V = 3 ∧ G.edgeSet.ncard = 3) ∨
  (Fintype.card V = 5 ∧ 9 ≤ G.edgeSet.ncard)

/-- Floor bound outside `{K₃, K₅, K₅ - e}`, and `IsGoodGraph G` always. -/
private def IsFloorOrExc {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  IsFloorGood G ∨ (IsExc5 G ∧ IsGoodGraph G)

/-- Strong induction hypothesis for `floor_bonamy_perrett`. -/
private def SmallerFloor (n : ℕ) : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
    Fintype.card W < n → H.Connected → (∀ v, H.degree v ≤ 5) → IsFloorOrExc H

private lemma edgeSet_ncard_eq_card_edgeFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.edgeSet.ncard = G.edgeFinset.card := by
  rw [← Set.ncard_coe_finset G.edgeFinset]
  congr 1
  ext e
  simp

private lemma isExc5_iff_card {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsExc5 G ↔ (Fintype.card V = 3 ∧ G.edgeFinset.card = 3) ∨
      (Fintype.card V = 5 ∧ 9 ≤ G.edgeFinset.card) := by
  simp only [IsExc5, edgeSet_ncard_eq_card_edgeFinset]

private lemma isFloorOrExc_of_isFloorGood {V : Type*} [Fintype V] {G : SimpleGraph V}
    (h : IsFloorGood G) : IsFloorOrExc G := Or.inl h

private lemma isFloorGood_of_isFloorOrExc {V : Type*} [Fintype V] {G : SimpleGraph V}
    (h : IsFloorOrExc G) (hne : ¬ IsExc5 G) : IsFloorGood G :=
  h.resolve_right fun h' => hne h'.1

private lemma isGoodGraph_of_isFloorOrExc {V : Type*} [Fintype V] {G : SimpleGraph V}
    (h : IsFloorOrExc G) : IsGoodGraph G := by
  rcases h with ⟨L, hL, hlen⟩ | ⟨_, hG⟩
  · exact ⟨L, hL, by omega⟩
  · exact hG

private lemma not_isExc5_of_card_ne {V : Type*} [Fintype V] (G : SimpleGraph V)
    (h3 : Fintype.card V ≠ 3) (h5 : Fintype.card V ≠ 5) : ¬ IsExc5 G := by
  rintro (⟨h, _⟩ | ⟨h, _⟩)
  · exact h3 h
  · exact h5 h

private lemma not_isExc5_of_card_ge_6 {V : Type*} [Fintype V] (G : SimpleGraph V)
    (h6 : 6 ≤ Fintype.card V) : ¬ IsExc5 G :=
  not_isExc5_of_card_ne G (by omega) (by omega)

private lemma degree_le_card_sub_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    G.degree v + 1 ≤ Fintype.card V := by
  have hsub : G.neighborFinset v ⊆ Finset.univ.erase v := by
    intro w hw
    rw [Finset.mem_erase]
    exact ⟨((mem_neighborFinset G v w).mp hw).ne.symm, Finset.mem_univ w⟩
  have hle := Finset.card_le_card hsub
  rw [G.card_neighborFinset_eq_degree, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ] at hle
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  omega

private lemma sum_degrees_le_of_card {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * G.edgeFinset.card ≤ Fintype.card V * (Fintype.card V - 1) := by
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges G]
  calc ∑ v : V, G.degree v
      ≤ ∑ _v : V, (Fintype.card V - 1) := by
        apply Finset.sum_le_sum
        intro v _
        have := degree_le_card_sub_one G v
        omega
    _ = Fintype.card V * (Fintype.card V - 1) := by simp

private lemma card_edges_le_of_card5 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : Fintype.card V = 5) :
    G.edgeFinset.card ≤ 10 := by
  have h := sum_degrees_le_of_card G
  rw [hc] at h
  omega

private lemma adj_all_of_card5_eq10 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : Fintype.card V = 5) (he : G.edgeFinset.card = 10)
    {x y : V} (hxy : x ≠ y) : G.Adj x y := by
  have hdeg4 : ∀ v : V, G.degree v = 4 := by
    have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges G
    rw [he] at hsum
    have hle : ∀ v : V, G.degree v ≤ 4 := fun v => by
      have := degree_le_card_sub_one G v; omega
    by_contra h
    push Not at h
    obtain ⟨v₀, hv₀⟩ := h
    have hv₀_lt : G.degree v₀ ≤ 3 := by have := hle v₀; omega
    have h1 : ∑ v : V, G.degree v = G.degree v₀ + ∑ v ∈ Finset.univ.erase v₀, G.degree v :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ v₀)).symm
    have h2 : ∑ v ∈ Finset.univ.erase v₀, G.degree v ≤ 4 * (Finset.univ.erase v₀).card := by
      calc ∑ v ∈ Finset.univ.erase v₀, G.degree v
          ≤ ∑ _v ∈ Finset.univ.erase v₀, 4 := Finset.sum_le_sum fun v _ => hle v
        _ = 4 * (Finset.univ.erase v₀).card := by simp [mul_comm]
    have h3 : (Finset.univ.erase v₀).card = 4 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ, hc]
    omega
  have hsub : G.neighborFinset x ⊆ Finset.univ.erase x := by
    intro w hw; exact Finset.mem_erase.mpr ⟨((mem_neighborFinset G x w).mp hw).ne.symm, Finset.mem_univ w⟩
  have hEq : G.neighborFinset x = Finset.univ.erase x :=
    Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, hc,
          G.card_neighborFinset_eq_degree, hdeg4 x])
  have hy : y ∈ G.neighborFinset x := by rw [hEq]; exact Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩
  exact (mem_neighborFinset G x y).mp hy

private lemma card_edges_le_of_not_connected {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] [Nonempty V] (hnc : ¬ H.Connected) :
    ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ a + b = Fintype.card V ∧
      2 * H.edgeFinset.card ≤ a * (a - 1) + b * (b - 1) := by
  classical
  have hex : ∃ u v : V, ¬ H.Reachable u v := by
    by_contra h
    push Not at h
    exact hnc ⟨h⟩
  obtain ⟨u, v, huv⟩ := hex
  let A : Finset V := Finset.univ.filter (fun z => H.Reachable u z)
  let B : Finset V := Finset.univ.filter (fun z => ¬ H.Reachable u z)
  have huA : u ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ u, SimpleGraph.Reachable.rfl⟩
  have hvB : v ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ v, huv⟩
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun z h1 h2 =>
    (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hunion : A ∪ B = Finset.univ := by
    ext z
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact iff_true_intro (em _)
  have hsum_card : A.card + B.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have hdegA : ∀ x ∈ A, H.degree x ≤ A.card - 1 := by
    intro x hx
    have hsub : H.neighborFinset x ⊆ A.erase x := by
      intro w hw
      have hxw : H.Adj x w := (mem_neighborFinset H x w).mp hw
      refine Finset.mem_erase.mpr ⟨hxw.ne.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩⟩
      exact (Finset.mem_filter.mp hx).2.trans hxw.reachable
    have hle := Finset.card_le_card hsub
    rw [H.card_neighborFinset_eq_degree, Finset.card_erase_of_mem hx] at hle
    exact hle
  have hdegB : ∀ x ∈ B, H.degree x ≤ B.card - 1 := by
    intro x hx
    have hsub : H.neighborFinset x ⊆ B.erase x := by
      intro w hw
      have hxw : H.Adj x w := (mem_neighborFinset H x w).mp hw
      refine Finset.mem_erase.mpr ⟨hxw.ne.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩⟩
      intro hru
      exact (Finset.mem_filter.mp hx).2 (hru.trans hxw.symm.reachable)
    have hle := Finset.card_le_card hsub
    rw [H.card_neighborFinset_eq_degree, Finset.card_erase_of_mem hx] at hle
    exact hle
  refine ⟨A.card, B.card, Finset.card_pos.mpr ⟨u, huA⟩, Finset.card_pos.mpr ⟨v, hvB⟩, hsum_card, ?_⟩
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges H, ← hunion, Finset.sum_union hdisj]
  have sA : ∑ x ∈ A, H.degree x ≤ A.card * (A.card - 1) := by
    calc ∑ x ∈ A, H.degree x ≤ ∑ _x ∈ A, (A.card - 1) := Finset.sum_le_sum hdegA
      _ = A.card * (A.card - 1) := by simp
  have sB : ∑ x ∈ B, H.degree x ≤ B.card * (B.card - 1) := by
    calc ∑ x ∈ B, H.degree x ≤ ∑ _x ∈ B, (B.card - 1) := Finset.sum_le_sum hdegB
      _ = B.card * (B.card - 1) := by simp
  omega

private lemma connected_of_card5_ge7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hc : Fintype.card V = 5) (he : 7 ≤ H.edgeFinset.card) : H.Connected := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  by_contra hnc
  obtain ⟨a, b, ha, hb, hab, hle⟩ := @card_edges_le_of_not_connected V _ _ H _ hne hnc
  rw [hc] at hab
  have h12 : a * (a - 1) + b * (b - 1) ≤ 12 := by
    have hcases : (a = 1 ∧ b = 4) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) ∨ (a = 4 ∧ b = 1) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  omega

private lemma card_edgeFinset_delEdges_single {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {a b : V} (hab : G.Adj a b)
    [DecidableRel (delEdges G {s(a, b)}).Adj] :
    (delEdges G {s(a, b)}).edgeFinset.card + 1 = G.edgeFinset.card := by
  have hmem : s(a, b) ∈ G.edgeFinset := mem_edgeFinset.mpr hab
  have hEq : (delEdges G {s(a, b)}).edgeFinset = G.edgeFinset.erase s(a, b) := by
    ext e
    simp only [mem_edgeFinset, delEdges_edgeSet, Set.mem_sdiff, Set.mem_singleton_iff,
      Finset.mem_erase, and_comm]
  rw [hEq, Finset.card_erase_of_mem hmem]
  have hpos := Finset.card_pos.mpr ⟨s(a, b), hmem⟩
  omega

private lemma card_edgeFinset_delEdges_pair {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {e₁ e₂ : Sym2 V}
    (h1 : e₁ ∈ G.edgeSet) (h2 : e₂ ∈ G.edgeSet) (hne : e₁ ≠ e₂)
    [DecidableRel (delEdges G {e₁, e₂}).Adj] :
    (delEdges G {e₁, e₂}).edgeFinset.card + 2 = G.edgeFinset.card := by
  have hm1 : e₁ ∈ G.edgeFinset := mem_edgeFinset.mpr h1
  have hm2 : e₂ ∈ G.edgeFinset := mem_edgeFinset.mpr h2
  have hsub : ({e₁, e₂} : Finset (Sym2 V)) ⊆ G.edgeFinset := by
    intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl; exact hm1; exact hm2
  have hEq : (delEdges G {e₁, e₂}).edgeFinset = G.edgeFinset \ {e₁, e₂} := by
    ext e
    simp only [mem_edgeFinset, delEdges_edgeSet, Set.mem_sdiff, Set.mem_insert_iff,
      Set.mem_singleton_iff, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
  rw [hEq, Finset.card_sdiff_of_subset hsub, Finset.card_pair hne]
  have hge2 : 2 ≤ G.edgeFinset.card := by
    rw [← Finset.card_pair hne]; exact Finset.card_le_card hsub
  omega

private lemma not_isExc5_of_cut_edge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {a b : V} (hab : G.Adj a b)
    (hcut : ¬ (delEdges G {s(a, b)}).Connected) : ¬ IsExc5 G := by
  classical
  rw [isExc5_iff_card]
  have hdel := card_edgeFinset_delEdges_single G hab
  have hne : Nonempty V := ⟨a⟩
  obtain ⟨p, q, hp, hq, hpq, hle⟩ := @card_edges_le_of_not_connected V _ _ (delEdges G {s(a, b)}) _ hne hcut
  rintro (⟨hc, he⟩ | ⟨hc, he⟩)
  · rw [hc] at hpq
    have h2 : p * (p - 1) + q * (q - 1) ≤ 2 := by
      have hc2 : (p = 1 ∧ q = 2) ∨ (p = 2 ∧ q = 1) := by omega
      rcases hc2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    omega
  · rw [hc] at hpq
    have h12 : p * (p - 1) + q * (q - 1) ≤ 12 := by
      have hc4 : (p = 1 ∧ q = 4) ∨ (p = 2 ∧ q = 3) ∨ (p = 3 ∧ q = 2) ∨ (p = 4 ∧ q = 1) := by omega
      rcases hc4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    omega

private lemma not_isExc5_of_degree_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v : V} (hd : G.degree v ≤ 1) : ¬ IsExc5 G := by
  rw [isExc5_iff_card]
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges G
  have hsplit : ∑ x : V, G.degree x = G.degree v + ∑ x ∈ Finset.univ.erase v, G.degree x :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ v)).symm
  have hle_all : ∀ x : V, G.degree x ≤ Fintype.card V - 1 := fun x => by
    have := degree_le_card_sub_one G x; omega
  have hrest : ∑ x ∈ Finset.univ.erase v, G.degree x ≤
      (Finset.univ.erase v).card * (Fintype.card V - 1) := by
    calc ∑ x ∈ Finset.univ.erase v, G.degree x
        ≤ ∑ _x ∈ Finset.univ.erase v, (Fintype.card V - 1) := Finset.sum_le_sum fun x _ => hle_all x
      _ = (Finset.univ.erase v).card * (Fintype.card V - 1) := by simp
  have herase : (Finset.univ.erase v).card = Fintype.card V - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
  rw [herase] at hrest
  rintro (⟨hc, he⟩ | ⟨hc, he⟩) <;> (rw [hc] at hrest; omega)

private lemma not_isExc5_of_three_deg_le_3 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : Fintype.card V = 5)
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hda : G.degree a ≤ 3) (hdb : G.degree b ≤ 3) (hdc : G.degree c ≤ 3) : ¬ IsExc5 G := by
  rw [isExc5_iff_card]
  rintro (⟨h3, _⟩ | ⟨_, he⟩)
  · omega
  · have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges G
    let T : Finset V := {a, b, c}
    have hTcard : T.card = 3 := by
      simp only [T]
      rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
    have hsplit : ∑ x : V, G.degree x =
        (∑ x ∈ T, G.degree x) + (∑ x ∈ Finset.univ \ T, G.degree x) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff]
      congr 1; ext x; simp
    have hsT : ∑ x ∈ T, G.degree x ≤ 9 := by
      simp only [T]
      rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc]; omega
    have hsR : ∑ x ∈ Finset.univ \ T, G.degree x ≤ (Finset.univ \ T).card * 4 := by
      calc ∑ x ∈ Finset.univ \ T, G.degree x
          ≤ ∑ _x ∈ Finset.univ \ T, 4 := Finset.sum_le_sum fun x _ => by
            have := degree_le_card_sub_one G x; omega
        _ = (Finset.univ \ T).card * 4 := by simp
    have hRcard : (Finset.univ \ T).card = 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, hc, hTcard]
    omega

private lemma card_edges_eq_9_of_deg_le_3 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : Fintype.card V = 5) (he : 9 ≤ G.edgeFinset.card)
    {v : V} (hd : G.degree v ≤ 3) : G.edgeFinset.card = 9 := by
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges G
  have hsplit : ∑ x : V, G.degree x = G.degree v + ∑ x ∈ Finset.univ.erase v, G.degree x :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ v)).symm
  have hrest : ∑ x ∈ Finset.univ.erase v, G.degree x ≤ 16 := by
    have hcard : (Finset.univ.erase v).card = 4 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hc]
    calc ∑ x ∈ Finset.univ.erase v, G.degree x
        ≤ ∑ _x ∈ Finset.univ.erase v, 4 := Finset.sum_le_sum fun x _ => by
          have := degree_le_card_sub_one G x; omega
      _ = 16 := by simp [hcard]
  omega

/-- On a 5-vertex graph with `≥ 9` edges, no vertex can have two distinct non-neighbors. -/
private lemma adj_or_adj_of_card5_ge9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hc : Fintype.card V = 5) (he : 9 ≤ H.edgeFinset.card)
    {c d₁ d₂ : V} (hc1 : c ≠ d₁) (hc2 : c ≠ d₂) (h12 : d₁ ≠ d₂) :
    H.Adj c d₁ ∨ H.Adj c d₂ := by
  by_contra h
  push Not at h
  obtain ⟨hn1, hn2⟩ := h
  have hdc : H.degree c ≤ 2 := by
    have hsub : H.neighborFinset c ⊆ Finset.univ \ {c, d₁, d₂} := by
      intro w hw
      have hcw : H.Adj c w := (mem_neighborFinset H c w).mp hw
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl | rfl)
      · exact hcw.ne rfl
      · exact hn1 hcw
      · exact hn2 hcw
    have hle := Finset.card_le_card hsub
    have hT : ({c, d₁, d₂} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hc1, hc2]), Finset.card_pair h12]
    rw [H.card_neighborFinset_eq_degree, Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, hc, hT] at hle
    exact hle
  have hd1 : H.degree d₁ ≤ 3 := by
    have hsub : H.neighborFinset d₁ ⊆ Finset.univ \ {c, d₁} := by
      intro w hw
      have hdw : H.Adj d₁ w := (mem_neighborFinset H d₁ w).mp hw
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl)
      · exact hn1 hdw.symm
      · exact hdw.ne rfl
    have hle := Finset.card_le_card hsub
    rw [H.card_neighborFinset_eq_degree, Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, hc, Finset.card_pair hc1] at hle
    exact hle
  have hd2 : H.degree d₂ ≤ 3 := by
    have hsub : H.neighborFinset d₂ ⊆ Finset.univ \ {c, d₂} := by
      intro w hw
      have hdw : H.Adj d₂ w := (mem_neighborFinset H d₂ w).mp hw
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl)
      · exact hn2 hdw.symm
      · exact hdw.ne rfl
    have hle := Finset.card_le_card hsub
    rw [H.card_neighborFinset_eq_degree, Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, hc, Finset.card_pair hc2] at hle
    exact hle
  have hnot := not_isExc5_of_three_deg_le_3 H hc hc1 hc2 h12 (by omega) hd1 hd2
  exact hnot ((isExc5_iff_card H).mpr (Or.inr ⟨hc, he⟩))

/-- **Lemma E1 (`card5_extract_edge_avoid2`)**:
    In a 5-vertex graph `H` with `|E(H)| = 9` and 3 distinct vertices `a, b, c`,
    there is `d ∉ {a, b, c}` adjacent to `c` such that `H - {s(c, d)}` is connected with 8 edges. -/
private lemma card5_extract_edge_avoid2 {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hc : Fintype.card W = 5) (he : H.edgeFinset.card = 9)
    {a b c : W} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ d : W, d ≠ a ∧ d ≠ b ∧ d ≠ c ∧ H.Adj c d ∧
      (delEdges H {s(c, d)}).Connected ∧
      (delEdges H {s(c, d)}).edgeSet.ncard = 8 := by
  classical
  let R : Finset W := Finset.univ \ {a, b, c}
  have hT : ({a, b, c} : Finset W).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
  have hR : R.card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hc, hT]
  obtain ⟨d₁, d₂, h12, hReq⟩ := Finset.card_eq_two.mp hR
  have hd1R : d₁ ∈ R := hReq ▸ Finset.mem_insert_self d₁ {d₂}
  have hd2R : d₂ ∈ R := hReq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self d₂)
  have hnot3 : ∀ d ∈ R, d ≠ a ∧ d ≠ b ∧ d ≠ c := by
    intro d hd
    have hns := (Finset.mem_sdiff.mp hd).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hns
    exact ⟨hns.1, hns.2.1, hns.2.2⟩
  obtain ⟨h1a, h1b, h1c⟩ := hnot3 d₁ hd1R
  obtain ⟨h2a, h2b, h2c⟩ := hnot3 d₂ hd2R
  rcases adj_or_adj_of_card5_ge9 H hc (by omega) h1c.symm h2c.symm h12 with hadj | hadj
  · have hcard8 : (delEdges H {s(c, d₁)}).edgeFinset.card = 8 := by
      have := card_edgeFinset_delEdges_single H hadj; omega
    exact ⟨d₁, h1a, h1b, h1c, hadj, connected_of_card5_ge7 _ hc (by omega), by rw [edgeSet_ncard_eq_card_edgeFinset]; exact hcard8⟩
  · have hcard8 : (delEdges H {s(c, d₂)}).edgeFinset.card = 8 := by
      have := card_edgeFinset_delEdges_single H hadj; omega
    exact ⟨d₂, h2a, h2b, h2c, hadj, connected_of_card5_ge7 _ hc (by omega), by rw [edgeSet_ncard_eq_card_edgeFinset]; exact hcard8⟩

/-- **Lemma E2 (`card5_extract_path_avoid_two_edges`)**:
    In a 5-vertex graph `H` with `9 ≤ |E(H)|`, distinct `t₃ ≠ w₃`, and two edges `e₁, e₂`
    with `t₃ ∉ e₁`, there is a simple path `P₁` in `H` ending at `t₃`, avoiding `w₃`,
    avoiding both `e₁` and `e₂`, such that `H - E(P₁)` is connected with `8` edges. -/
private lemma card5_extract_path_avoid_two_edges {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hc : Fintype.card W = 5) (he : 9 ≤ H.edgeFinset.card)
    {t₃ w₃ : W} (htw : t₃ ≠ w₃) (e₁ e₂ : Sym2 W) (ht3_e1 : t₃ ∉ e₁) :
    ∃ P₁ : PathPiece H,
      P₁.snd = t₃ ∧
      w₃ ∉ P₁.walk.support ∧
      e₁ ∉ P₁.walk.toSubgraph.edgeSet ∧
      e₂ ∉ P₁.walk.toSubgraph.edgeSet ∧
      (delEdges H P₁.walk.toSubgraph.edgeSet).Connected ∧
      (delEdges H P₁.walk.toSubgraph.edgeSet).edgeSet.ncard = 8 := by
  classical
  have hle10 := card_edges_le_of_card5 H hc
  let R : Finset W := Finset.univ \ {t₃, w₃}
  have hR : R.card = 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hc, Finset.card_pair htw]
  obtain ⟨a, R', ha_nR', hReq, hR'card⟩ := Finset.card_eq_succ.mp hR
  obtain ⟨b, c, hbc, hR'eq⟩ := Finset.card_eq_two.mp hR'card
  have hab : a ≠ b := fun h => ha_nR' (by rw [hR'eq, h]; exact Finset.mem_insert_self b {c})
  have hac : a ≠ c := fun h => ha_nR' (by rw [hR'eq, h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self c))
  have hRmem : ∀ x ∈ ({a, b, c} : Finset W), x ≠ t₃ ∧ x ≠ w₃ := by
    intro x hx
    have hxR : x ∈ R := by
      rw [← hReq, hR'eq]
      simpa using hx
    have hns := (Finset.mem_sdiff.mp hxR).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hns
    exact hns
  obtain ⟨hat, haw⟩ := hRmem a (by simp)
  obtain ⟨hbt, hbw⟩ := hRmem b (by simp)
  obtain ⟨hct, hcw⟩ := hRmem c (by simp)
  have hne_e1 : ∀ x : W, s(x, t₃) ≠ e₁ := fun x h => ht3_e1 (h ▸ Sym2.mem_mk_right x t₃)
  have hpair_uniq : ∀ {x y : W}, s(x, t₃) = e₂ → s(y, t₃) = e₂ → x = y := by
    intro x y hx hy
    have h := hx.trans hy.symm
    simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
    rcases h with ⟨h1, _⟩ | ⟨rfl, rfl⟩
    · exact h1
    · rfl
  have hex_two : ∃ p q r : W, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
      p ≠ t₃ ∧ q ≠ t₃ ∧ r ≠ t₃ ∧ p ≠ w₃ ∧ q ≠ w₃ ∧ r ≠ w₃ ∧
      s(p, t₃) ≠ e₂ ∧ s(q, t₃) ≠ e₂ := by
    by_cases ha2 : s(a, t₃) = e₂
    · exact ⟨b, c, a, hbc, hab.symm, hac.symm, hbt, hct, hat, hbw, hcw, haw,
        fun h => hab (hpair_uniq ha2 h), fun h => hac (hpair_uniq ha2 h)⟩
    · by_cases hb2 : s(b, t₃) = e₂
      · exact ⟨a, c, b, hac, hab, hbc.symm, hat, hct, hbt, haw, hcw, hbw,
          ha2, fun h => hbc (hpair_uniq hb2 h)⟩
      · exact ⟨a, b, c, hab, hac, hbc, hat, hbt, hct, haw, hbw, hcw, ha2, hb2⟩
  obtain ⟨p, q, r, hpq, hpr, hqr, hpt, hqt, hrt, hpw, hqw, hrw, hpe2, hqe2⟩ := hex_two
  by_cases he9 : H.edgeFinset.card = 9
  · rcases adj_or_adj_of_card5_ge9 H hc he hpt.symm hqt.symm hpq with hadj | hadj
    · let P₁ : PathPiece H := ⟨p, t₃, walk1 hadj.symm, walk1_isPath hadj.symm, hpt⟩
      have hP1ed : P₁.walk.toSubgraph.edgeSet = {s(p, t₃)} := walk1_edgeSet hadj.symm
      have hdel8 : (delEdges H P₁.walk.toSubgraph.edgeSet).edgeFinset.card = 8 := by
        rw [hP1ed]
        have := card_edgeFinset_delEdges_single H hadj.symm; omega
      refine ⟨P₁, rfl, ?_, ?_, ?_, ?_, by rw [edgeSet_ncard_eq_card_edgeFinset]; exact hdel8⟩
      · simp [P₁, walk1, hpw.symm, htw.symm]
      · rw [hP1ed, Set.mem_singleton_iff]; exact (hne_e1 p).symm
      · rw [hP1ed, Set.mem_singleton_iff]; exact hpe2.symm
      · exact connected_of_card5_ge7 _ hc (by omega)
    · let P₁ : PathPiece H := ⟨q, t₃, walk1 hadj.symm, walk1_isPath hadj.symm, hqt⟩
      have hP1ed : P₁.walk.toSubgraph.edgeSet = {s(q, t₃)} := walk1_edgeSet hadj.symm
      have hdel8 : (delEdges H P₁.walk.toSubgraph.edgeSet).edgeFinset.card = 8 := by
        rw [hP1ed]
        have := card_edgeFinset_delEdges_single H hadj.symm; omega
      refine ⟨P₁, rfl, ?_, ?_, ?_, ?_, by rw [edgeSet_ncard_eq_card_edgeFinset]; exact hdel8⟩
      · simp [P₁, walk1, hqw.symm, htw.symm]
      · rw [hP1ed, Set.mem_singleton_iff]; exact (hne_e1 q).symm
      · rw [hP1ed, Set.mem_singleton_iff]; exact hqe2.symm
      · exact connected_of_card5_ge7 _ hc (by omega)
  · have he10 : H.edgeFinset.card = 10 := by omega
    have hK5 : ∀ x y : W, x ≠ y → H.Adj x y := fun _ _ h => adj_all_of_card5_eq10 H hc he10 h
    have hne_pq_pr : s(p, q) ≠ s(p, r) := by
      intro h; simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
      rcases h with ⟨_, h2⟩ | ⟨h1, _⟩; exact hqr h2; exact hpr h1
    have hne_pq_qr : s(p, q) ≠ s(q, r) := by
      intro h; simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hpq h1; exact hpr h1
    have hne_pr_qr : s(p, r) ≠ s(q, r) := by
      intro h; simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hpq h1; exact hpr h1
    have hmake2 : ∀ (u v : W), u ≠ v → u ≠ t₃ → v ≠ t₃ → u ≠ w₃ → v ≠ w₃ →
        s(u, v) ≠ e₁ → s(u, v) ≠ e₂ → s(v, t₃) ≠ e₂ →
        ∃ P₁ : PathPiece H, P₁.snd = t₃ ∧ w₃ ∉ P₁.walk.support ∧
          e₁ ∉ P₁.walk.toSubgraph.edgeSet ∧ e₂ ∉ P₁.walk.toSubgraph.edgeSet ∧
          (delEdges H P₁.walk.toSubgraph.edgeSet).Connected ∧
          (delEdges H P₁.walk.toSubgraph.edgeSet).edgeSet.ncard = 8 := by
      intro u v huv hut hvt huw hvw huve1 huve2 hvte2
      have h1 := hK5 u v huv
      have h2 := hK5 v t₃ hvt
      let P₁ : PathPiece H := ⟨u, t₃, walk2 h1 h2, walk2_isPath h1 h2 hut, hut⟩
      have hP1ed : P₁.walk.toSubgraph.edgeSet = {s(u, v), s(v, t₃)} := walk2_edgeSet h1 h2
      have hne_uv_vt : s(u, v) ≠ s(v, t₃) := by
        intro h; simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
        rcases h with ⟨h', _⟩ | ⟨h', _⟩; exact huv h'; exact hut h'
      have hdel8 : (delEdges H P₁.walk.toSubgraph.edgeSet).edgeFinset.card = 8 := by
        rw [hP1ed]
        have := card_edgeFinset_delEdges_pair H h1 h2 hne_uv_vt; omega
      refine ⟨P₁, rfl, ?_, ?_, ?_, ?_, by rw [edgeSet_ncard_eq_card_edgeFinset]; exact hdel8⟩
      · simp [P₁, walk2, huw.symm, hvw.symm, htw.symm]
      · rw [hP1ed]; rintro (h | h); exact huve1 h.symm; exact hne_e1 v h.symm
      · rw [hP1ed]; rintro (h | h); exact huve2 h.symm; exact hvte2 h.symm
      · exact connected_of_card5_ge7 _ hc (by omega)
    by_cases hpq1 : s(p, q) = e₁
    · by_cases hpr2 : s(p, r) = e₂
      · exact hmake2 r q hqr.symm hrt hqt hrw hqw
          (by rw [Sym2.eq_swap]; intro h; exact hne_pq_qr (hpq1.trans h.symm))
          (by rw [Sym2.eq_swap]; intro h; exact hne_pr_qr (hpr2.trans h.symm)) hqe2
      · exact hmake2 r p hpr.symm hrt hpt hrw hpw
          (by rw [Sym2.eq_swap]; intro h; exact hne_pq_pr (hpq1.trans h.symm))
          (by rw [Sym2.eq_swap]; exact hpr2) hpe2
    · by_cases hpq2 : s(p, q) = e₂
      · by_cases hpr1 : s(p, r) = e₁
        · exact hmake2 r q hqr.symm hrt hqt hrw hqw
            (by rw [Sym2.eq_swap]; intro h; exact hne_pr_qr (hpr1.trans h.symm))
            (by rw [Sym2.eq_swap]; intro h; exact hne_pq_qr (hpq2.trans h.symm)) hqe2
        · exact hmake2 r p hpr.symm hrt hpt hrw hpw
            (by rw [Sym2.eq_swap]; exact hpr1)
            (by rw [Sym2.eq_swap]; intro h; exact hne_pq_pr (hpq2.trans h.symm)) hpe2
      · exact hmake2 q p hpq.symm hqt hpt hqw hpw
          (by rw [Sym2.eq_swap]; exact hpq1) (by rw [Sym2.eq_swap]; exact hpq2) hpe2

/-- **Lemma E3 (`card5_split_two_adj_edges`)**:
    In a 5-vertex graph `H` with `9 ≤ |E(H)|` and two adjacent edges `s(w, x₁)`, `s(w, x₂)`,
    there is a simple path `P₁` in `H` containing `s(w, x₁)` and avoiding `s(w, x₂)`
    such that `H - E(P₁)` is connected with `8` edges. -/
private lemma card5_split_two_adj_edges {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hc : Fintype.card W = 5) (he : 9 ≤ H.edgeFinset.card)
    {w x₁ x₂ : W} (h1 : H.Adj w x₁) (h2 : H.Adj w x₂) (hx12 : x₁ ≠ x₂) :
    ∃ P₁ : PathPiece H,
      s(w, x₁) ∈ P₁.walk.toSubgraph.edgeSet ∧
      s(w, x₂) ∉ P₁.walk.toSubgraph.edgeSet ∧
      (delEdges H P₁.walk.toSubgraph.edgeSet).Connected ∧
      (delEdges H P₁.walk.toSubgraph.edgeSet).edgeSet.ncard = 8 := by
  classical
  have hle10 := card_edges_le_of_card5 H hc
  by_cases he9 : H.edgeFinset.card = 9
  · let P₁ : PathPiece H := ⟨w, x₁, walk1 h1, walk1_isPath h1, h1.ne⟩
    have hP1ed : P₁.walk.toSubgraph.edgeSet = {s(w, x₁)} := walk1_edgeSet h1
    have hdel8 : (delEdges H P₁.walk.toSubgraph.edgeSet).edgeFinset.card = 8 := by
      rw [hP1ed]; have := card_edgeFinset_delEdges_single H h1; omega
    refine ⟨P₁, by rw [hP1ed]; rfl, ?_, connected_of_card5_ge7 _ hc (by omega), by rw [edgeSet_ncard_eq_card_edgeFinset]; exact hdel8⟩
    rw [hP1ed, Set.mem_singleton_iff]
    intro h; simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
    rcases h with ⟨_, h'⟩ | ⟨h', _⟩; exact hx12 h'.symm; exact h1.ne h'
  · have he10 : H.edgeFinset.card = 10 := by omega
    have hK5 : ∀ a b : W, a ≠ b → H.Adj a b := fun _ _ h => adj_all_of_card5_eq10 H hc he10 h
    have hT : ({w, x₁, x₂} : Finset W).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h1.ne, h2.ne]), Finset.card_pair hx12]
    have hRpos : 0 < (Finset.univ \ ({w, x₁, x₂} : Finset W)).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hc, hT]; omega
    obtain ⟨p, hpR⟩ := Finset.card_pos.mp hRpos
    have hp_not : p ≠ w ∧ p ≠ x₁ ∧ p ≠ x₂ := by
      have h := (Finset.mem_sdiff.mp hpR).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
      exact ⟨h.1, h.2.1, h.2.2⟩
    have hpx1 : H.Adj p x₁ := hK5 p x₁ hp_not.2.1
    let P₁ : PathPiece H := ⟨p, w, walk2 hpx1 h1.symm, walk2_isPath hpx1 h1.symm hp_not.1, hp_not.1⟩
    have hP1ed : P₁.walk.toSubgraph.edgeSet = {s(p, x₁), s(x₁, w)} := walk2_edgeSet hpx1 h1.symm
    have hne_e : s(p, x₁) ≠ s(x₁, w) := by
      intro h; simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
      rcases h with ⟨h', _⟩ | ⟨h', _⟩; exact hp_not.2.1 h'; exact hp_not.1 h'
    have hdel8 : (delEdges H P₁.walk.toSubgraph.edgeSet).edgeFinset.card = 8 := by
      rw [hP1ed]; have := card_edgeFinset_delEdges_pair H hpx1 h1.symm hne_e; omega
    refine ⟨P₁, by rw [hP1ed]; exact Or.inr Sym2.eq_swap, ?_, connected_of_card5_ge7 _ hc (by omega), by rw [edgeSet_ncard_eq_card_edgeFinset]; exact hdel8⟩
    rw [hP1ed]; rintro (h | h) <;>
    · simp only [Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
      rcases h with ⟨h', h''⟩ | ⟨h', h''⟩
      all_goals first
        | exact hp_not.1 h'.symm | exact hp_not.2.2 h'.symm | exact hp_not.1 h''.symm
        | exact hx12 h''.symm | exact hx12 h' | exact h2.ne h' | exact h1.ne h'

/-- Helper for `n = 5` base case: explicit 2-path decomposition when `|V| = 5`
    and `x - y₁ - y₂` is a triangle with `d(x) = 2`, `d(y₁) = 4`, `d(y₂) ∈ {2, 4}`. -/
private lemma floor_card_5_of_triangle {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : Fintype.card V = 5)
    {x y₁ y₂ : V} (hxy1 : G.Adj x y₁) (hxy2 : G.Adj x y₂) (hy12 : G.Adj y₁ y₂)
    (hdx : G.degree x = 2) (hdy1 : G.degree y₁ = 4) (hdy2 : G.degree y₂ = 2 ∨ G.degree y₂ = 4) :
    IsFloorGood G := by
  classical
  have hTcard : ({x, y₁, y₂} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hxy1.ne, hxy2.ne]), Finset.card_pair hy12.ne]
  have hRcard : (Finset.univ \ ({x, y₁, y₂} : Finset V)).card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hc, hTcard]
  obtain ⟨a, b, hab, hReq⟩ := Finset.card_eq_two.mp hRcard
  have hnotT : ∀ z ∈ ({a, b} : Finset V), z ≠ x ∧ z ≠ y₁ ∧ z ≠ y₂ := by
    intro z hz
    have hns := (Finset.mem_sdiff.mp (hReq ▸ hz)).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hns
    exact ⟨hns.1, hns.2.1, hns.2.2⟩
  obtain ⟨hax, hay1, hay2⟩ := hnotT a (by simp)
  obtain ⟨hbx, hby1, hby2⟩ := hnotT b (by simp)
  have hallV : ∀ z : V, z = x ∨ z = y₁ ∨ z = y₂ ∨ z = a ∨ z = b := by
    intro z
    by_cases hzT : z ∈ ({x, y₁, y₂} : Finset V)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hzT
      rcases hzT with rfl | rfl | rfl <;> simp
    · have hzR : z ∈ ({a, b} : Finset V) := hReq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzT⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzR
      rcases hzR with rfl | rfl <;> simp
  have hNx : ∀ z : V, G.Adj x z ↔ z = y₁ ∨ z = y₂ := by
    have hsub : ({y₁, y₂} : Finset V) ⊆ G.neighborFinset x := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact (mem_neighborFinset G x _).mpr hxy1
      · exact (mem_neighborFinset G x _).mpr hxy2
    have hEq := Finset.eq_of_subset_of_card_le hsub
      (by rw [Finset.card_pair hy12.ne, G.card_neighborFinset_eq_degree, hdx])
    intro z; rw [← mem_neighborFinset, ← hEq]; simp
  have hNy1 : ∀ z : V, G.Adj y₁ z ↔ z ≠ y₁ := by
    have hsub : G.neighborFinset y₁ ⊆ Finset.univ.erase y₁ := fun z hz =>
      Finset.mem_erase.mpr ⟨((mem_neighborFinset G y₁ z).mp hz).ne.symm, Finset.mem_univ z⟩
    have hEq := Finset.eq_of_subset_of_card_le hsub
      (by rw [Finset.card_erase_of_mem (Finset.mem_univ y₁), Finset.card_univ, hc,
              G.card_neighborFinset_eq_degree, hdy1])
    intro z; rw [← mem_neighborFinset, hEq]; simp
  have hy1a : G.Adj y₁ a := (hNy1 a).mpr hay1
  have hy1b : G.Adj y₁ b := (hNy1 b).mpr hby1
  have hfinish2 : ∀ (P₁ P₂ : PathPiece G),
      Disjoint P₁.walk.toSubgraph.edgeSet P₂.walk.toSubgraph.edgeSet →
      P₁.walk.toSubgraph.edgeSet ∪ P₂.walk.toSubgraph.edgeSet = G.edgeSet →
      IsFloorGood G := by
    intro P₁ P₂ hdisj hunion
    refine ⟨[P₁, P₂], ⟨?_, ?_⟩, by simp; omega⟩
    · exact pairwiseEdgeDisj_cons_of_disjoint
        (pairwiseEdgeDisj_cons_of_disjoint List.Pairwise.nil (by simp [edgeUnion_nil]))
        (by rw [edgeUnion_cons, edgeUnion_nil, Set.union_empty]; exact hdisj)
    · rw [edgeUnion_cons, edgeUnion_cons, edgeUnion_nil, Set.union_empty]; exact hunion
  rcases hdy2 with hdy2_2 | hdy2_4
  · have hNy2 : ∀ z : V, G.Adj y₂ z ↔ z = x ∨ z = y₁ := by
      have hsub : ({x, y₁} : Finset V) ⊆ G.neighborFinset y₂ := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact (mem_neighborFinset G y₂ _).mpr hxy2.symm
        · exact (mem_neighborFinset G y₂ _).mpr hy12.symm
      have hEq := Finset.eq_of_subset_of_card_le hsub
        (by rw [Finset.card_pair hxy1.ne, G.card_neighborFinset_eq_degree, hdy2_2])
      intro z; rw [← mem_neighborFinset, ← hEq]; simp
    have hallE : ∀ e ∈ G.edgeSet,
        e = s(x, y₁) ∨ e = s(x, y₂) ∨ e = s(y₁, y₂) ∨ e = s(y₁, a) ∨ e = s(y₁, b) ∨ e = s(a, b) := by
      intro e he
      induction e using Sym2.ind with | _ u v =>
      have huv : G.Adj u v := he
      rcases hallV u with rfl | rfl | rfl | rfl | rfl
      · rcases (hNx v).mp huv with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)
      · rcases hallV v with rfl | rfl | rfl | rfl | rfl
        · exact Or.inl Sym2.eq_swap
        · exact absurd rfl huv.ne
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · rcases (hNy2 v).mp huv with rfl | rfl
        · exact Or.inr (Or.inl Sym2.eq_swap)
        · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
      · rcases hallV v with rfl | rfl | rfl | rfl | rfl
        · exact absurd ((hNx _).mp huv.symm) (by simp [hay1, hay2])
        · exact Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
        · exact absurd ((hNy2 _).mp huv.symm) (by simp [hax, hay1])
        · exact absurd rfl huv.ne
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      · rcases hallV v with rfl | rfl | rfl | rfl | rfl
        · exact absurd ((hNx _).mp huv.symm) (by simp [hby1, hby2])
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap))))
        · exact absurd ((hNy2 _).mp huv.symm) (by simp [hbx, hby1])
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr Sym2.eq_swap))))
        · exact absurd rfl huv.ne
    by_cases hadj_ab : G.Adj a b
    · -- Bowtie: `P₁ = x - y₂ - y₁ - a - b`, `P₂ = x - y₁ - b`!
      let P₁ : PathPiece G := ⟨x, b, walk4 hxy2 hy12.symm hy1a hadj_ab,
        walk4_isPath _ _ _ _ hxy1.ne hax.symm hbx.symm hay2.symm hby2.symm hby1.symm, hbx.symm⟩
      let P₂ : PathPiece G := ⟨x, b, walk2 hxy1 hy1b, walk2_isPath _ _ hbx.symm, hbx.symm⟩
      have h1 : P₁.walk.toSubgraph.edgeSet = {s(x, y₂), s(y₂, y₁), s(y₁, a), s(a, b)} := walk4_edgeSet _ _ _ _
      have h2 : P₂.walk.toSubgraph.edgeSet = {s(x, y₁), s(y₁, b)} := walk2_edgeSet _ _
      apply hfinish2 P₁ P₂
      · rw [h1, h2, Set.disjoint_left]; intro e he1 he2
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he1 he2
        rcases he1 with rfl | rfl | rfl | rfl <;> rcases he2 with h | h <;>
        · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
          rcases h with ⟨h', h''⟩ | ⟨h', h''⟩
          all_goals first
            | exact hxy1.ne h' | exact hxy1.ne h'.symm | exact hxy1.ne h'' | exact hxy1.ne h''.symm
            | exact hxy2.ne h' | exact hxy2.ne h'.symm | exact hxy2.ne h'' | exact hxy2.ne h''.symm
            | exact hy12.ne h' | exact hy12.ne h'.symm | exact hy12.ne h'' | exact hy12.ne h''.symm
            | exact hax h' | exact hax h'.symm | exact hax h'' | exact hax h''.symm
            | exact hay1 h' | exact hay1 h'.symm | exact hay1 h'' | exact hay1 h''.symm
            | exact hay2 h' | exact hay2 h'.symm | exact hay2 h'' | exact hay2 h''.symm
            | exact hbx h' | exact hbx h'.symm | exact hbx h'' | exact hbx h''.symm
            | exact hby1 h' | exact hby1 h'.symm | exact hby1 h'' | exact hby1 h''.symm
            | exact hby2 h' | exact hby2 h'.symm | exact hby2 h'' | exact hby2 h''.symm
            | exact hab h' | exact hab h'.symm | exact hab h''
      · rw [h1, h2]; ext e; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ((rfl | rfl | rfl | rfl) | (rfl | rfl))
          · exact hxy2
          · exact hy12.symm
          · exact hy1a
          · exact hadj_ab
          · exact hxy1
          · exact hy1b
        · intro heG
          rcases hallE e heG with rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inl (Or.inr (Or.inl Sym2.eq_swap))
          · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inr (Or.inr rfl)
          · exact Or.inl (Or.inr (Or.inr (Or.inr rfl)))
    · -- Triangle + 2 pendant edges: `P₁ = a - y₁ - x - y₂`, `P₂ = b - y₁ - y₂`!
      let P₁ : PathPiece G := ⟨a, y₂, walk3 hy1a.symm hxy1.symm hxy2,
        walk3_isPath _ _ _ hax hay2 hy12.ne, hay2⟩
      let P₂ : PathPiece G := ⟨b, y₂, walk2 hy1b.symm hy12, walk2_isPath _ _ hby2, hby2⟩
      have h1 : P₁.walk.toSubgraph.edgeSet = {s(a, y₁), s(y₁, x), s(x, y₂)} := walk3_edgeSet _ _ _
      have h2 : P₂.walk.toSubgraph.edgeSet = {s(b, y₁), s(y₁, y₂)} := walk2_edgeSet _ _
      apply hfinish2 P₁ P₂
      · rw [h1, h2, Set.disjoint_left]; intro e he1 he2
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he1 he2
        rcases he1 with rfl | rfl | rfl <;> rcases he2 with h | h <;>
        · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
          rcases h with ⟨h', h''⟩ | ⟨h', h''⟩
          all_goals first
            | exact hxy1.ne h' | exact hxy1.ne h'.symm | exact hxy1.ne h'' | exact hxy1.ne h''.symm
            | exact hxy2.ne h' | exact hxy2.ne h'.symm | exact hxy2.ne h'' | exact hxy2.ne h''.symm
            | exact hy12.ne h' | exact hy12.ne h'.symm | exact hy12.ne h'' | exact hy12.ne h''.symm
            | exact hax h' | exact hax h'.symm | exact hax h'' | exact hax h''.symm
            | exact hay1 h' | exact hay1 h'.symm | exact hay1 h'' | exact hay1 h''.symm
            | exact hay2 h' | exact hay2 h'.symm | exact hay2 h'' | exact hay2 h''.symm
            | exact hbx h' | exact hbx h'.symm | exact hbx h'' | exact hbx h''.symm
            | exact hby1 h' | exact hby1 h'.symm | exact hby1 h'' | exact hby1 h''.symm
            | exact hby2 h' | exact hby2 h'.symm | exact hby2 h'' | exact hby2 h''.symm
            | exact hab h'
      · rw [h1, h2]; ext e; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ((rfl | rfl | rfl) | (rfl | rfl))
          · exact hy1a.symm
          · exact hxy1.symm
          · exact hxy2
          · exact hy1b.symm
          · exact hy12
        · intro heG
          rcases hallE e heG with rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inl (Or.inr (Or.inl Sym2.eq_swap))
          · exact Or.inl (Or.inr (Or.inr rfl))
          · exact Or.inr (Or.inr rfl)
          · exact Or.inl (Or.inl Sym2.eq_swap)
          · exact Or.inr (Or.inl Sym2.eq_swap)
          · exact absurd heG hadj_ab
  · have hNy2 : ∀ z : V, G.Adj y₂ z ↔ z ≠ y₂ := by
      have hsub : G.neighborFinset y₂ ⊆ Finset.univ.erase y₂ := fun z hz =>
        Finset.mem_erase.mpr ⟨((mem_neighborFinset G y₂ z).mp hz).ne.symm, Finset.mem_univ z⟩
      have hEq := Finset.eq_of_subset_of_card_le hsub
        (by rw [Finset.card_erase_of_mem (Finset.mem_univ y₂), Finset.card_univ, hc,
                G.card_neighborFinset_eq_degree, hdy2_4])
      intro z; rw [← mem_neighborFinset, hEq]; simp
    have hy2a : G.Adj y₂ a := (hNy2 a).mpr hay2
    have hy2b : G.Adj y₂ b := (hNy2 b).mpr hby2
    have hallE : ∀ e ∈ G.edgeSet,
        e = s(x, y₁) ∨ e = s(x, y₂) ∨ e = s(y₁, y₂) ∨ e = s(y₁, a) ∨ e = s(y₁, b) ∨
        e = s(y₂, a) ∨ e = s(y₂, b) ∨ e = s(a, b) := by
      intro e he
      induction e using Sym2.ind with | _ u v =>
      have huv : G.Adj u v := he
      rcases hallV u with rfl | rfl | rfl | rfl | rfl
      · rcases (hNx v).mp huv with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)
      · rcases hallV v with rfl | rfl | rfl | rfl | rfl
        · exact Or.inl Sym2.eq_swap
        · exact absurd rfl huv.ne
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · rcases hallV v with rfl | rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inl Sym2.eq_swap)
        · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
        · exact absurd rfl huv.ne
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · rcases hallV v with rfl | rfl | rfl | rfl | rfl
        · exact absurd ((hNx _).mp huv.symm) (by simp [hay1, hay2])
        · exact Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))))
        · exact absurd rfl huv.ne
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
      · rcases hallV v with rfl | rfl | rfl | rfl | rfl
        · exact absurd ((hNx _).mp huv.symm) (by simp [hby1, hby2])
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr Sym2.eq_swap))))))
        · exact absurd rfl huv.ne
    by_cases hadj_ab : G.Adj a b
    · -- `K₅ - {xa, xb}` (8 edges): `P₁ = x - y₁ - y₂ - b - a`, `P₂ = x - y₂ - a - y₁ - b`!
      let P₁ : PathPiece G := ⟨x, a, walk4 hxy1 hy12 hy2b hadj_ab.symm,
        walk4_isPath _ _ _ _ hxy2.ne hbx.symm hax.symm hby1.symm hay1.symm hay2.symm, hax.symm⟩
      let P₂ : PathPiece G := ⟨x, b, walk4 hxy2 hy2a hy1a.symm hy1b,
        walk4_isPath _ _ _ _ hax.symm hxy1.ne hbx.symm hy12.ne.symm hby2.symm hab, hbx.symm⟩
      have h1 : P₁.walk.toSubgraph.edgeSet = {s(x, y₁), s(y₁, y₂), s(y₂, b), s(b, a)} := walk4_edgeSet _ _ _ _
      have h2 : P₂.walk.toSubgraph.edgeSet = {s(x, y₂), s(y₂, a), s(a, y₁), s(y₁, b)} := walk4_edgeSet _ _ _ _
      apply hfinish2 P₁ P₂
      · rw [h1, h2, Set.disjoint_left]; intro e he1 he2
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he1 he2
        rcases he1 with rfl | rfl | rfl | rfl <;> rcases he2 with h | h | h | h <;>
        · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
          rcases h with ⟨h', h''⟩ | ⟨h', h''⟩
          all_goals first
            | exact hxy1.ne h' | exact hxy1.ne h'.symm | exact hxy1.ne h'' | exact hxy1.ne h''.symm
            | exact hxy2.ne h' | exact hxy2.ne h'.symm | exact hxy2.ne h'' | exact hxy2.ne h''.symm
            | exact hy12.ne h' | exact hy12.ne h'.symm | exact hy12.ne h'' | exact hy12.ne h''.symm
            | exact hax h' | exact hax h'.symm | exact hax h'' | exact hax h''.symm
            | exact hay1 h' | exact hay1 h'.symm | exact hay1 h'' | exact hay1 h''.symm
            | exact hay2 h' | exact hay2 h'.symm | exact hay2 h'' | exact hay2 h''.symm
            | exact hbx h' | exact hbx h'.symm | exact hbx h'' | exact hbx h''.symm
            | exact hby1 h' | exact hby1 h'.symm | exact hby1 h'' | exact hby1 h''.symm
            | exact hby2 h' | exact hby2 h'.symm | exact hby2 h'' | exact hby2 h''.symm
            | exact hab h' | exact hab h'.symm | exact hab h'' | exact hab h''.symm
      · rw [h1, h2]; ext e; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ((rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl))
          · exact hxy1
          · exact hy12
          · exact hy2b
          · exact hadj_ab.symm
          · exact hxy2
          · exact hy2a
          · exact hy1a.symm
          · exact hy1b
        · intro heG
          rcases hallE e heG with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inl (Or.inr (Or.inr (Or.inr Sym2.eq_swap)))
    · -- `K₅ - K₃` (7 edges): `P₁ = x - y₁ - a - y₂ - b`, `P₂ = x - y₂ - y₁ - b`!
      let P₁ : PathPiece G := ⟨x, b, walk4 hxy1 hy1a hy2a.symm hy2b,
        walk4_isPath _ _ _ _ hax.symm hxy2.ne hbx.symm hy12.ne hby1.symm hab, hbx.symm⟩
      let P₂ : PathPiece G := ⟨x, b, walk3 hxy2 hy12.symm hy1b,
        walk3_isPath _ _ _ hxy1.ne hbx.symm hby2.symm, hbx.symm⟩
      have h1 : P₁.walk.toSubgraph.edgeSet = {s(x, y₁), s(y₁, a), s(a, y₂), s(y₂, b)} := walk4_edgeSet _ _ _ _
      have h2 : P₂.walk.toSubgraph.edgeSet = {s(x, y₂), s(y₂, y₁), s(y₁, b)} := walk3_edgeSet _ _ _
      apply hfinish2 P₁ P₂
      · rw [h1, h2, Set.disjoint_left]; intro e he1 he2
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he1 he2
        rcases he1 with rfl | rfl | rfl | rfl <;> rcases he2 with h | h | h <;>
        · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
          rcases h with ⟨h', h''⟩ | ⟨h', h''⟩
          all_goals first
            | exact hxy1.ne h' | exact hxy1.ne h'.symm | exact hxy1.ne h'' | exact hxy1.ne h''.symm
            | exact hxy2.ne h' | exact hxy2.ne h'.symm | exact hxy2.ne h'' | exact hxy2.ne h''.symm
            | exact hy12.ne h' | exact hy12.ne h'.symm | exact hy12.ne h'' | exact hy12.ne h''.symm
            | exact hax h' | exact hax h'.symm | exact hax h'' | exact hax h''.symm
            | exact hay1 h' | exact hay1 h'.symm | exact hay1 h'' | exact hay1 h''.symm
            | exact hay2 h' | exact hay2 h'.symm | exact hay2 h'' | exact hay2 h''.symm
            | exact hbx h' | exact hbx h'.symm | exact hbx h'' | exact hbx h''.symm
            | exact hby1 h' | exact hby1 h'.symm | exact hby1 h'' | exact hby1 h''.symm
            | exact hby2 h' | exact hby2 h'.symm | exact hby2 h'' | exact hby2 h''.symm
            | exact hab h' | exact hab h'.symm | exact hab h''
      · rw [h1, h2]; ext e; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ((rfl | rfl | rfl | rfl) | (rfl | rfl | rfl))
          · exact hxy1
          · exact hy1a
          · exact hy2a.symm
          · exact hy2b
          · exact hxy2
          · exact hy12.symm
          · exact hy1b
        · intro heG
          rcases hallE e heG with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
          · exact Or.inl (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr rfl))
          · exact Or.inl (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
          · exact Or.inl (Or.inr (Or.inr (Or.inr rfl)))
          · exact absurd heG hadj_ab

/-- Explicit rooted 3-path decomposition of `K₅ - e` with `endCount L y = 3` at an odd vertex `y`. -/
private lemma k5_minus_e_rooted {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : Fintype.card V = 5) (he : G.edgeFinset.card = 9)
    (y : V) (hy_odd : G.degree y % 2 = 1) :
    ∃ L : List (PathPiece G), IsPathListDecomp G L ∧
      2 * L.length ≤ Fintype.card V + 1 ∧
      2 * L.length + 1 ≤ Fintype.card V + endCount L y := by
  classical
  have hdy_le4 : G.degree y ≤ 4 := by have := degree_le_card_sub_one G y; omega
  have hdy_lt4 : G.degree y < 4 := by omega
  have hex_non : ∃ z : V, z ≠ y ∧ ¬ G.Adj y z := by
    by_contra h
    push Not at h
    have hEq : G.neighborFinset y = Finset.univ.erase y := by
      ext w; simp only [mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun hadj => hadj.ne.symm, fun hne => h w hne⟩
    have h4 : G.degree y = 4 := by
      rw [← G.card_neighborFinset_eq_degree, hEq, Finset.card_erase_of_mem (Finset.mem_univ y),
          Finset.card_univ, hc]
    omega
  obtain ⟨z, hzy, hnyz⟩ := hex_non
  have hRcard : (Finset.univ \ ({y, z} : Finset V)).card = 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hc, Finset.card_pair hzy.symm]
  obtain ⟨p, R', hp_nR', hReq, hR'card⟩ := Finset.card_eq_succ.mp hRcard
  obtain ⟨q, r, hqr, hR'eq⟩ := Finset.card_eq_two.mp hR'card
  have hpq : p ≠ q := fun h => hp_nR' (by rw [hR'eq, h]; exact Finset.mem_insert_self q {r})
  have hpr : p ≠ r := fun h => hp_nR' (by rw [hR'eq, h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self r))
  have hRmem : ∀ w ∈ ({p, q, r} : Finset V), w ≠ y ∧ w ≠ z := by
    intro w hw
    have hwR : w ∈ Finset.univ \ ({y, z} : Finset V) := by rw [← hReq, hR'eq]; simpa using hw
    have hns := (Finset.mem_sdiff.mp hwR).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hns
    exact hns
  obtain ⟨hpy, hpz⟩ := hRmem p (by simp)
  obtain ⟨hqy, hqz⟩ := hRmem q (by simp)
  obtain ⟨hry, hrz⟩ := hRmem r (by simp)
  have hall_other : ∀ u v : V, u ≠ v → s(u, v) ≠ s(y, z) → G.Adj u v := by
    intro u v huv hne
    by_contra hnuv
    have htop : (⊤ : SimpleGraph V).edgeFinset.card = 10 := by
      have hs := SimpleGraph.sum_degrees_eq_twice_card_edges (⊤ : SimpleGraph V)
      have hd : ∀ x : V, (⊤ : SimpleGraph V).degree x = 4 := fun x => by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        have hEq : (⊤ : SimpleGraph V).neighborFinset x = Finset.univ.erase x := by
          ext w; simp [ne_comm]
        rw [hEq, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, hc]
      simp only [hd, Finset.sum_const, Finset.card_univ, hc, smul_eq_mul] at hs
      omega
    have hsub2 : G.edgeFinset ⊆ (⊤ : SimpleGraph V).edgeFinset \ {s(y, z), s(u, v)} := by
      intro e hm
      have heG : e ∈ G.edgeSet := mem_edgeFinset.mp hm
      refine Finset.mem_sdiff.mpr ⟨mem_edgeFinset.mpr (by
        induction e using Sym2.ind with | _ a b => exact (heG : G.Adj a b).ne), ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl)
      · exact hnyz heG
      · exact hnuv heG
    have hpair_sub : ({s(y, z), s(u, v)} : Finset (Sym2 V)) ⊆ (⊤ : SimpleGraph V).edgeFinset := by
      intro e hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl
      · exact mem_edgeFinset.mpr hzy.symm
      · exact mem_edgeFinset.mpr huv
    have hle := Finset.card_le_card hsub2
    rw [Finset.card_sdiff_of_subset hpair_sub, htop, Finset.card_pair hne.symm] at hle
    omega
  have hmk : ∀ {a b : V}, (a ≠ y ∨ b ≠ z) → (a ≠ z ∨ b ≠ y) → s(a, b) ≠ s(y, z) := by
    intro a b h1 h2 h
    simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h1.elim (fun h => h rfl) (fun h => h rfl)
    · exact h2.elim (fun h => h rfl) (fun h => h rfl)
  have hyp : G.Adj y p := hall_other y p hpy.symm (hmk (Or.inr hpz) (Or.inl hzy.symm))
  have hyq : G.Adj y q := hall_other y q hqy.symm (hmk (Or.inr hqz) (Or.inl hzy.symm))
  have hyr : G.Adj y r := hall_other y r hry.symm (hmk (Or.inr hrz) (Or.inl hzy.symm))
  have hpq_e : G.Adj p q := hall_other p q hpq (hmk (Or.inl hpy) (Or.inl hpz))
  have hqr_e : G.Adj q r := hall_other q r hqr (hmk (Or.inl hqy) (Or.inl hqz))
  have hrp_e : G.Adj r p := hall_other r p hpr.symm (hmk (Or.inl hry) (Or.inl hrz))
  have hzp : G.Adj z p := hall_other z p hpz.symm (hmk (Or.inl hzy) (Or.inr hpy))
  have hzq : G.Adj z q := hall_other z q hqz.symm (hmk (Or.inl hzy) (Or.inr hqy))
  have hzr : G.Adj z r := hall_other z r hrz.symm (hmk (Or.inl hzy) (Or.inr hry))
  let P₁ : PathPiece G := ⟨y, z, walk3 hyp hpq_e hzq.symm,
    walk3_isPath _ _ _ hqy.symm hzy.symm hpz, hzy.symm⟩
  let P₂ : PathPiece G := ⟨y, p, walk3 hyq hqr_e hrp_e,
    walk3_isPath _ _ _ hry.symm hpy.symm hpq.symm, hpy.symm⟩
  let P₃ : PathPiece G := ⟨y, p, walk3 hyr hzr.symm hzp,
    walk3_isPath _ _ _ hzy.symm hpy.symm hpr.symm, hpy.symm⟩
  have h1 : P₁.walk.toSubgraph.edgeSet = {s(y, p), s(p, q), s(q, z)} := walk3_edgeSet _ _ _
  have h2 : P₂.walk.toSubgraph.edgeSet = {s(y, q), s(q, r), s(r, p)} := walk3_edgeSet _ _ _
  have h3 : P₃.walk.toSubgraph.edgeSet = {s(y, r), s(r, z), s(z, p)} := walk3_edgeSet _ _ _
  have hd23 : Disjoint P₂.walk.toSubgraph.edgeSet P₃.walk.toSubgraph.edgeSet := by
    rw [h2, h3, Set.disjoint_left]; intro e he2 he3
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he2 he3
    rcases he2 with rfl | rfl | rfl <;> rcases he3 with h | h | h <;>
    · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
      rcases h with ⟨h', h''⟩ | ⟨h', h''⟩
      all_goals first
        | exact hzy h' | exact hzy h'.symm | exact hzy h'' | exact hzy h''.symm
        | exact hpy h' | exact hpy h'.symm | exact hpy h'' | exact hpy h''.symm
        | exact hqy h' | exact hqy h'.symm | exact hqy h'' | exact hqy h''.symm
        | exact hry h' | exact hry h'.symm | exact hry h'' | exact hry h''.symm
        | exact hpz h' | exact hpz h'.symm | exact hpz h'' | exact hpz h''.symm
        | exact hqz h' | exact hqz h'.symm | exact hqz h'' | exact hqz h''.symm
        | exact hrz h' | exact hrz h'.symm | exact hrz h'' | exact hrz h''.symm
        | exact hpq h' | exact hpq h'.symm | exact hpq h'' | exact hpq h''.symm
        | exact hpr h' | exact hpr h'.symm | exact hpr h'' | exact hpr h''.symm
        | exact hqr h' | exact hqr h'.symm | exact hqr h''
  have hd1_23 : Disjoint P₁.walk.toSubgraph.edgeSet (edgeUnion [P₂, P₃]) := by
    rw [edgeUnion_cons, edgeUnion_cons, edgeUnion_nil, Set.union_empty, h1, h2, h3, Set.disjoint_left]
    intro e he1 he23
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at he1 he23
    rcases he1 with rfl | rfl | rfl <;> rcases he23 with (h | h | h) | (h | h | h) <;>
    · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
      rcases h with ⟨h', h''⟩ | ⟨h', h''⟩
      all_goals first
        | exact hzy h' | exact hzy h'.symm | exact hzy h'' | exact hzy h''.symm
        | exact hpy h' | exact hpy h'.symm | exact hpy h'' | exact hpy h''.symm
        | exact hqy h' | exact hqy h'.symm | exact hqy h'' | exact hqy h''.symm
        | exact hry h' | exact hry h'.symm | exact hry h'' | exact hry h''.symm
        | exact hpz h' | exact hpz h'.symm | exact hpz h'' | exact hpz h''.symm
        | exact hqz h' | exact hqz h'.symm | exact hqz h'' | exact hqz h''.symm
        | exact hrz h' | exact hrz h'.symm | exact hrz h'' | exact hrz h''.symm
        | exact hpq h' | exact hpq h'.symm | exact hpq h'' | exact hpq h''.symm
        | exact hpr h' | exact hpr h'.symm | exact hpr h'' | exact hpr h''.symm
        | exact hqr h' | exact hqr h'.symm | exact hqr h''
  have hallV : ∀ w : V, w = y ∨ w = z ∨ w = p ∨ w = q ∨ w = r := by
    intro w
    by_cases hw : w ∈ ({y, z} : Finset V)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl <;> simp
    · have hwR : w ∈ ({p, q, r} : Finset V) := by
        have : w ∈ Finset.univ \ ({y, z} : Finset V) := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw⟩
        rw [← hReq, hR'eq] at this; simpa using this
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwR; rcases hwR with rfl | rfl | rfl <;> simp
  have hunion : edgeUnion [P₁, P₂, P₃] = G.edgeSet := by
    rw [edgeUnion_cons, edgeUnion_cons, edgeUnion_cons, edgeUnion_nil, Set.union_empty, h1, h2, h3]
    ext e; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ((rfl | rfl | rfl) | (rfl | rfl | rfl) | (rfl | rfl | rfl))
      · exact hyp
      · exact hpq_e
      · exact hzq.symm
      · exact hyq
      · exact hqr_e
      · exact hrp_e
      · exact hyr
      · exact hzr.symm
      · exact hzp
    · intro heG
      induction e using Sym2.ind with | _ a b =>
      have hab : G.Adj a b := heG
      rcases hallV a with rfl | rfl | rfl | rfl | rfl <;> rcases hallV b with rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hab.ne
      · exact absurd hab hnyz
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr (Or.inl (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact absurd hab.symm hnyz
      · exact absurd rfl hab.ne
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      · exact Or.inl (Or.inr (Or.inr Sym2.eq_swap))
      · exact Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
      · exact Or.inl (Or.inl Sym2.eq_swap)
      · exact Or.inr (Or.inr (Or.inr (Or.inr Sym2.eq_swap)))
      · exact absurd rfl hab.ne
      · exact Or.inl (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl (Or.inr (Or.inr Sym2.eq_swap)))
      · exact Or.inr (Or.inl (Or.inl Sym2.eq_swap))
      · exact Or.inl (Or.inr (Or.inr rfl))
      · exact Or.inl (Or.inr (Or.inl Sym2.eq_swap))
      · exact absurd rfl hab.ne
      · exact Or.inr (Or.inl (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inl (Or.inr (Or.inr rfl)))
      · exact Or.inr (Or.inl (Or.inr (Or.inl Sym2.eq_swap)))
      · exact absurd rfl hab.ne
  have hpd : PairwiseEdgeDisj [P₁, P₂, P₃] :=
    pairwiseEdgeDisj_cons_of_disjoint
      (pairwiseEdgeDisj_cons_of_disjoint
        (pairwiseEdgeDisj_cons_of_disjoint List.Pairwise.nil (by simp [edgeUnion_nil]))
        (by rw [edgeUnion_cons, edgeUnion_nil, Set.union_empty]; exact hd23))
      hd1_23
  refine ⟨[P₁, P₂, P₃], ⟨hpd, hunion⟩, by simp [hc], ?_⟩
  simp only [List.length_cons, List.length_nil, endCount_cons, endCount_nil, P₁, P₂, P₃,
    true_or, ↓reduceIte, hc]
  omega

/-- Attach a single leaf `none` adjacent only to `some y`. -/
private def attachLeafAdj {V : Type*} (G : SimpleGraph V) (y : V) : Option V → Option V → Prop
  | some u, some v => G.Adj u v
  | none, some v => v = y
  | some u, none => u = y
  | none, none => False

private def attachLeaf {V : Type*} (G : SimpleGraph V) (y : V) : SimpleGraph (Option V) where
  Adj := attachLeafAdj G y
  symm := ⟨by
    intro a b h
    cases a <;> cases b <;> simp only [attachLeafAdj] at h ⊢
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    intro a h
    cases a <;> simp only [attachLeafAdj] at h
    · exact G.ne_of_adj h rfl⟩

private def someHom {V : Type*} (G : SimpleGraph V) (y : V) : G →g attachLeaf G y where
  toFun := some
  map_rel' h := h

private lemma walk_length_pos_of_ne {V : Type*} {G : SimpleGraph V} :
    ∀ {a b : V} (_w : G.Walk a b), a ≠ b → 0 < _w.length
  | _, _, Walk.nil, h => False.elim (h rfl)
  | _, _, Walk.cons _ _, _ => Nat.succ_pos _

private lemma walk_exists_edge_of_mem_support {V : Type*} {G : SimpleGraph V} :
    ∀ {a b : V} (w : G.Walk a b) (_hpos : 0 < w.length) {v : V} (_hv : v ∈ w.support),
      ∃ e ∈ w.toSubgraph.edgeSet, v ∈ e
  | _, _, Walk.nil, hpos, _, _ => False.elim (Nat.lt_irrefl 0 hpos)
  | a, b, Walk.cons _ Walk.nil, _, v, hv => by
    rw [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_singleton] at hv
    refine ⟨s(a, b), by simp, ?_⟩
    rcases hv with rfl | rfl
    · exact Sym2.mem_mk_left _ _
    · exact Sym2.mem_mk_right _ _
  | a, _, Walk.cons (v := c) _ (Walk.cons hstep2 rest2), _, v, hv => by
    rw [Walk.support_cons, List.mem_cons] at hv
    rcases hv with rfl | hv_rest
    · exact ⟨s(v, c), by simp, Sym2.mem_mk_left _ _⟩
    · obtain ⟨e, he, hve⟩ := walk_exists_edge_of_mem_support (Walk.cons hstep2 rest2)
        (by simp) hv_rest
      refine ⟨e, ?_, hve⟩
      rw [Walk.mem_edges_toSubgraph] at he ⊢
      exact List.mem_cons_of_mem _ he

private lemma walk_copy_toSubgraph {V : Type*} {G : SimpleGraph V} {a b a' b' : V}
    (w : G.Walk a b) (ha : a = a') (hb : b = b') :
    (w.copy ha hb).toSubgraph.edgeSet = w.toSubgraph.edgeSet := by
  subst ha; subst hb; rfl

private lemma walk_copy_support {V : Type*} {G : SimpleGraph V} {a b a' b' : V}
    (w : G.Walk a b) (ha : a = a') (hb : b = b') :
    (w.copy ha hb).support = w.support := by
  subst ha; subst hb; rfl

private lemma walk_split_first_step {V : Type*} {G : SimpleGraph V} :
    ∀ {a b : V} (w : G.Walk a b) (_hw : w.IsPath) (_hne : a ≠ b),
      ∃ (c : V) (hstep : G.Adj a c) (rest : G.Walk c b),
        w = Walk.cons hstep rest ∧ rest.IsPath ∧ a ∉ rest.support
  | _, _, Walk.nil, _, hne => False.elim (hne rfl)
  | _, _, Walk.cons hstep rest, hw, _ => by
    have hnodup := hw.support_nodup
    rw [Walk.support_cons, List.nodup_cons] at hnodup
    exact ⟨_, hstep, rest, rfl, hw.of_cons, hnodup.1⟩

private lemma walk_nil_or_cons {V : Type*} {G : SimpleGraph V} :
    ∀ {a b : V} (w : G.Walk a b),
      (∃ h : a = b, w = Walk.nil.copy rfl h) ∨
      (∃ (c : V) (hstep : G.Adj a c) (rest : G.Walk c b), w = Walk.cons hstep rest)
  | _, _, Walk.nil => Or.inl ⟨rfl, rfl⟩
  | _, _, Walk.cons hstep rest => Or.inr ⟨_, hstep, rest, rfl⟩

/-- Given a walk in `attachLeaf G y` whose support avoids `none`, project it back to `G`. -/
private def unliftWalkOption {V : Type*} {G : SimpleGraph V} {y : V} :
    ∀ {a b : Option V} (w : (attachLeaf G y).Walk a b)
      (ha : a ≠ none) (hb : b ≠ none) (_hno : none ∉ w.support),
      G.Walk (Option.get a (Option.isSome_iff_ne_none.mpr ha))
             (Option.get b (Option.isSome_iff_ne_none.mpr hb))
  | some _, some _, Walk.nil, _, _, _ => Walk.nil
  | some _, some _, Walk.cons (v := some z) hstep rest, _, hb, hno =>
      Walk.cons hstep (unliftWalkOption rest (Option.some_ne_none z) hb
        (fun h => hno (List.mem_cons_of_mem _ h)))
  | some _, some _, Walk.cons (v := none) _ _, _, _, hno =>
      False.elim (hno (List.mem_cons_of_mem _ (Walk.start_mem_support _)))
  | none, _, _, ha, _, _ => False.elim (ha rfl)
  | some _, none, _, _, hb, _ => False.elim (hb rfl)

private lemma unliftWalkOption_support {V : Type*} {G : SimpleGraph V} {y : V} :
    ∀ {a b : Option V} (w : (attachLeaf G y).Walk a b)
      (ha : a ≠ none) (hb : b ≠ none) (hno : none ∉ w.support),
      (unliftWalkOption w ha hb hno).support.map some = w.support
  | some _, some _, Walk.nil, _, _, _ => rfl
  | some _, some _, Walk.cons (v := some z) _ rest, _, hb, hno => by
      simp only [unliftWalkOption, Walk.support_cons]
      exact congrArg (List.cons _) (unliftWalkOption_support rest (Option.some_ne_none z) hb
        (fun h => hno (List.mem_cons_of_mem _ h)))
  | some _, some _, Walk.cons (v := none) _ _, _, _, hno =>
      False.elim (hno (List.mem_cons_of_mem _ (Walk.start_mem_support _)))
  | none, _, _, ha, _, _ => False.elim (ha rfl)
  | some _, none, _, _, hb, _ => False.elim (hb rfl)

private lemma unliftWalkOption_edges {V : Type*} {G : SimpleGraph V} {y : V} :
    ∀ {a b : Option V} (w : (attachLeaf G y).Walk a b)
      (ha : a ≠ none) (hb : b ≠ none) (hno : none ∉ w.support),
      (unliftWalkOption w ha hb hno).edges.map (Sym2.map some) = w.edges
  | some _, some _, Walk.nil, _, _, _ => rfl
  | some _, some _, Walk.cons (v := some z) _ rest, _, hb, hno => by
      simp only [unliftWalkOption, Walk.edges_cons]
      exact congrArg (List.cons _) (unliftWalkOption_edges rest (Option.some_ne_none z) hb
        (fun h => hno (List.mem_cons_of_mem _ h)))
  | some _, some _, Walk.cons (v := none) _ _, _, _, hno =>
      False.elim (hno (List.mem_cons_of_mem _ (Walk.start_mem_support _)))
  | none, _, _, ha, _, _ => False.elim (ha rfl)
  | some _, none, _, _, hb, _ => False.elim (hb rfl)

private lemma unliftWalkOption_isPath {V : Type*} {G : SimpleGraph V} {y : V}
    {a b : Option V} (w : (attachLeaf G y).Walk a b) (hw : w.IsPath)
    (ha : a ≠ none) (hb : b ≠ none) (hno : none ∉ w.support) :
    (unliftWalkOption w ha hb hno).IsPath := by
  rw [Walk.isPath_def]
  have hnodup : ((unliftWalkOption w ha hb hno).support.map some).Nodup := by
    rw [unliftWalkOption_support]; exact hw.support_nodup
  exact List.Nodup.of_map _ hnodup

private lemma unliftWalkOption_edgeSet {V : Type*} {G : SimpleGraph V} {y : V}
    {a b : Option V} (w : (attachLeaf G y).Walk a b)
    (ha : a ≠ none) (hb : b ≠ none) (hno : none ∉ w.support) :
    Sym2.map some '' (unliftWalkOption w ha hb hno).toSubgraph.edgeSet = w.toSubgraph.edgeSet := by
  ext e
  simp only [Set.mem_image, Walk.mem_edges_toSubgraph]
  rw [← unliftWalkOption_edges w ha hb hno, List.mem_map]

/-- Main bridge: `floor_bonamy_perrett` implies `OMA.R_Erdos583_erdos_583_R2_H1_R1.H2`! -/
private theorem rooted_from_floor_bonamy_perrett
    (hBP : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → (∀ v, G.degree v ≤ 5) → IsFloorOrExc G) :
    OMA.R_Erdos583_erdos_583_R2_H1_R1.H2 := by
  intro V _ _ G _ hConn hMax y hPar
  classical
  have hfinish : ∀ (L : List (PathPiece G)),
      IsPathListDecomp G L →
      2 * L.length ≤ Fintype.card V + 1 →
      2 * L.length + 1 ≤ Fintype.card V + endCount L y →
      ∃ L' : List (V × V × G.Subgraph),
        (∀ x ∈ L', x.1 ≠ x.2.1 ∧ ∃ p : G.Walk x.1 x.2.1, p.IsPath ∧ p.toSubgraph = x.2.2) ∧
        L'.Pairwise (fun x z => Disjoint x.2.2.edgeSet z.2.2.edgeSet) ∧
        (⋃ x ∈ L', x.2.2.edgeSet) = G.edgeSet ∧
        2 * L'.length ≤ Fintype.card V + 1 ∧
        2 * L'.length + 1 ≤ Fintype.card V + L'.countP (fun x => decide (x.1 = y ∨ x.2.1 = y)) := by
    intro L ⟨hpd, hunion⟩ hlen1 hlen2
    let L' : List (V × V × G.Subgraph) := L.map (fun P => (P.fst, P.snd, P.walk.toSubgraph))
    have hcount_all : ∀ M : List (PathPiece G),
        (M.map (fun P => (P.fst, P.snd, P.walk.toSubgraph))).countP
          (fun x => decide (x.1 = y ∨ x.2.1 = y)) = endCount M y := by
      intro M
      induction M with
      | nil => simp [endCount]
      | cons P rest ih =>
        simp only [List.map_cons, List.countP_cons, endCount_cons, ih]
        by_cases h : P.fst = y ∨ P.snd = y
        · have h' : y = P.fst ∨ y = P.snd := h.imp Eq.symm Eq.symm
          simp only [h, h', decide_true, ↓reduceIte]; omega
        · have h' : ¬ (y = P.fst ∨ y = P.snd) := fun hc => h (hc.imp Eq.symm Eq.symm)
          simp only [h, h', decide_false, ↓reduceIte, Bool.false_eq_true]; omega
    have hcount : L'.countP (fun x => decide (x.1 = y ∨ x.2.1 = y)) = endCount L y := hcount_all L
    refine ⟨L', ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      simp only [L', List.mem_map] at hx
      obtain ⟨P, _, rfl⟩ := hx
      exact ⟨P.ne_ends, P.walk, P.isPath, rfl⟩
    · exact List.pairwise_map.mpr hpd
    · rw [← hunion]; ext e
      simp only [edgeUnion, Set.mem_iUnion, L', List.mem_map, exists_prop, exists_exists_and_eq_and]
    · simp only [L', List.length_map]; exact hlen1
    · simp only [L', List.length_map, hcount]; exact hlen2
  by_cases hOdd : Fintype.card V % 2 = 1
  · by_cases hExc : IsExc5 G
    · rw [isExc5_iff_card] at hExc
      rcases hExc with ⟨hc3, he3⟩ | ⟨hc5, he9⟩
      · exfalso
        have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges G
        rw [he3] at hsum
        have hle2 : ∀ v : V, G.degree v ≤ 2 := fun v => by
          have := degree_le_card_sub_one G v; omega
        have hdy_le1 : G.degree y ≤ 1 := by have := hle2 y; omega
        have hsplit : ∑ v : V, G.degree v = G.degree y + ∑ v ∈ Finset.univ.erase y, G.degree v :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ y)).symm
        have hrest : ∑ v ∈ Finset.univ.erase y, G.degree v ≤ 4 := by
          have hcard : (Finset.univ.erase y).card = 2 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ, hc3]
          calc ∑ v ∈ Finset.univ.erase y, G.degree v
              ≤ ∑ _v ∈ Finset.univ.erase y, 2 := Finset.sum_le_sum fun v _ => hle2 v
            _ = 4 := by simp [hcard]
        omega
      · have hdy_le3 : G.degree y ≤ 3 := by
          have := degree_le_card_sub_one G y; omega
        have he9' : G.edgeFinset.card = 9 := card_edges_eq_9_of_deg_le_3 G hc5 he9 hdy_le3
        obtain ⟨L, hL, h1, h2⟩ := k5_minus_e_rooted G hc5 he9' y (by omega)
        exact hfinish L hL h1 h2
    · obtain ⟨L, hL, hlen⟩ := isFloorGood_of_isFloorOrExc (hBP V G hConn hMax) hExc
      exact hfinish L hL (by omega) (by omega)
  · have hEvenN : Fintype.card V % 2 = 0 := by omega
    have hEvenY : G.degree y % 2 = 0 := by omega
    have hdy4 : G.degree y ≤ 4 := by have := hMax y; omega
    let G' := attachLeaf G y
    have hG'_conn : G'.Connected := by
      have hto_y : ∀ z : Option V, G'.Reachable z (some y) := by
        intro z
        cases z with
        | none => exact Adj.reachable (show G'.Adj none (some y) from rfl)
        | some v =>
          obtain ⟨p⟩ := hConn v y
          exact ⟨p.map (someHom G y)⟩
      exact ⟨fun a b => (hto_y a).trans (hto_y b).symm⟩
    have hdeg_none : G'.degree none = 1 := by
      rw [← G'.card_neighborFinset_eq_degree]
      have hEq : G'.neighborFinset none = {some y} := by
        ext z
        rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
        cases z with
        | none => simp [G', attachLeaf]
        | some v => simp [G', attachLeaf, attachLeafAdj]
      rw [hEq, Finset.card_singleton]
    have hG'_max : ∀ z : Option V, G'.degree z ≤ 5 := by
      intro z
      cases z with
      | none => rw [hdeg_none]; omega
      | some v =>
        rw [← G'.card_neighborFinset_eq_degree]
        by_cases hvy : v = y
        · subst hvy
          have hEq : G'.neighborFinset (some v) =
              insert none ((G.neighborFinset v).map ⟨some, Option.some_injective V⟩) := by
            ext z
            rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_map]
            cases z with
            | none => simp [G', attachLeaf, attachLeafAdj]
            | some w => simp [G', attachLeaf, attachLeafAdj]
          rw [hEq, Finset.card_insert_of_notMem (by simp), Finset.card_map,
              G.card_neighborFinset_eq_degree]
          omega
        · have hEq : G'.neighborFinset (some v) =
              (G.neighborFinset v).map ⟨some, Option.some_injective V⟩ := by
            ext z
            rw [SimpleGraph.mem_neighborFinset, Finset.mem_map]
            cases z with
            | none => simp [G', attachLeaf, attachLeafAdj, hvy]
            | some w => simp [G', attachLeaf, attachLeafAdj]
          rw [hEq, Finset.card_map, G.card_neighborFinset_eq_degree]
          exact hMax v
    have hnot_exc : ¬ IsExc5 G' := not_isExc5_of_degree_le_one G' (v := none) (by omega)
    obtain ⟨L', hL'_dec, hL'_len⟩ := isFloorGood_of_isFloorOrExc (hBP (Option V) G' hG'_conn hG'_max) hnot_exc
    have hL'_le : 2 * L'.length ≤ Fintype.card V := by
      rw [Fintype.card_option] at hL'_len; omega
    have hedge_in : s((none : Option V), some y) ∈ edgeUnion L' := by
      rw [hL'_dec.2]; exact show G'.Adj none (some y) from rfl
    obtain ⟨P, L_rest, hP_edge, _, _, hlen_split, hrest_pd, hP_disj, hL'_union⟩ :=
      extract_piece_with_edge L' hL'_dec.1 hedge_in
    have hnone_only : ∀ e ∈ G'.edgeSet, (none : Option V) ∈ e → e = s(none, some y) := by
      intro e he hmem
      induction e using Sym2.ind with | _ a b =>
      have hab : G'.Adj a b := he
      simp only [Sym2.mem_iff] at hmem
      rcases hmem with rfl | rfl
      · cases b with
        | none => exact False.elim hab
        | some v =>
          have hvy : v = y := hab
          rw [hvy]
      · cases a with
        | none => exact False.elim hab
        | some u =>
          have huy : u = y := hab
          rw [huy, Sym2.eq_swap]
    have hrest_no_none : ∀ Q ∈ L_rest, (none : Option V) ∉ Q.walk.support := by
      intro Q hQ hmem
      have hpos : 0 < Q.walk.length := walk_length_pos_of_ne Q.walk Q.ne_ends
      obtain ⟨e, heQ, he_none⟩ := walk_exists_edge_of_mem_support Q.walk hpos hmem
      have heG' : e ∈ G'.edgeSet := by
        rw [← hL'_dec.2, hL'_union]; exact Or.inr (Set.mem_biUnion hQ heQ)
      have heq := hnone_only e heG' he_none
      rw [heq] at heQ
      exact Set.disjoint_left.mp hP_disj hP_edge (Set.mem_biUnion hQ heQ)
    have unlift_piece : ∀ Q ∈ L_rest, ∃ Q' : PathPiece G,
        Sym2.map some '' Q'.walk.toSubgraph.edgeSet = Q.walk.toSubgraph.edgeSet := by
      intro Q hQ
      have hno := hrest_no_none Q hQ
      have hfa : Q.fst ≠ none := fun h => hno (h ▸ Walk.start_mem_support Q.walk)
      have hfb : Q.snd ≠ none := fun h => hno (h ▸ Walk.end_mem_support Q.walk)
      let w' := unliftWalkOption Q.walk hfa hfb hno
      have hne' : Option.get Q.fst (Option.isSome_iff_ne_none.mpr hfa) ≠
                  Option.get Q.snd (Option.isSome_iff_ne_none.mpr hfb) := by
        intro h
        apply Q.ne_ends
        rw [← Option.some_get (Option.isSome_iff_ne_none.mpr hfa),
            ← Option.some_get (Option.isSome_iff_ne_none.mpr hfb), h]
      exact ⟨⟨_, _, w', unliftWalkOption_isPath Q.walk Q.isPath hfa hfb hno, hne'⟩,
        unliftWalkOption_edgeSet Q.walk hfa hfb hno⟩
    let L_G_rest : List (PathPiece G) :=
      L_rest.attach.map (fun ⟨Q, hQ⟩ => Classical.choose (unlift_piece Q hQ))
    have hLG_len : L_G_rest.length = L_rest.length := by simp [L_G_rest]
    have hLG_ed : ∀ (Q : PathPiece G') (hQ : Q ∈ L_rest),
        Sym2.map some '' (Classical.choose (unlift_piece Q hQ)).walk.toSubgraph.edgeSet =
          Q.walk.toSubgraph.edgeSet := fun Q hQ => Classical.choose_spec (unlift_piece Q hQ)
    have hLG_union : Sym2.map some '' edgeUnion L_G_rest = edgeUnion L_rest := by
      ext e
      simp only [Set.mem_image, edgeUnion, Set.mem_iUnion, L_G_rest, List.mem_map, List.mem_attach,
        true_and, Subtype.exists]
      constructor
      · rintro ⟨e', ⟨_, ⟨Q, hQ, rfl⟩, he'⟩, rfl⟩
        refine ⟨Q, hQ, ?_⟩
        rw [← hLG_ed Q hQ]
        exact ⟨e', he', rfl⟩
      · rintro ⟨Q, hQ, heQ⟩
        rw [← hLG_ed Q hQ] at heQ
        rcases heQ with ⟨e', he', rfl⟩
        exact ⟨e', ⟨_, ⟨Q, hQ, rfl⟩, he'⟩, rfl⟩
    have hLG_pd : PairwiseEdgeDisj L_G_rest := by
      have hsub : ∀ {M : List (PathPiece G')} (hsub : ∀ Q ∈ M, Q ∈ L_rest), PairwiseEdgeDisj M →
          PairwiseEdgeDisj (M.attach.map (fun ⟨Q, hQ⟩ => Classical.choose (unlift_piece Q (hsub Q hQ)))) := by
        intro M hsub hpdM
        induction M with
        | nil => simp [PairwiseEdgeDisj]
        | cons Q rest ih =>
          unfold PairwiseEdgeDisj at hpdM ⊢
          rw [List.pairwise_cons] at hpdM
          simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def, List.pairwise_cons]
          refine ⟨?_, ih (fun R hR => hsub R (List.mem_cons_of_mem Q hR)) hpdM.2⟩
          intro R' hR'
          simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hR'
          obtain ⟨R, hR, rfl⟩ := hR'
          rw [Set.disjoint_left]
          intro e he1 he2
          have h1 : Sym2.map some e ∈ Q.walk.toSubgraph.edgeSet := by
            rw [← hLG_ed Q (hsub Q (List.mem_cons_self ..))]; exact ⟨e, he1, rfl⟩
          have h2 : Sym2.map some e ∈ R.walk.toSubgraph.edgeSet := by
            rw [← hLG_ed R (hsub R (List.mem_cons_of_mem Q hR))]; exact ⟨e, he2, rfl⟩
          exact Set.disjoint_left.mp (hpdM.1 R hR) h1 h2
      exact hsub (fun _ h => h) hrest_pd
    have hP_end_none : P.fst = none ∨ P.snd = none := by
      by_contra h
      push Not at h
      have hev := even_incEdges_of_isPath_of_ne_endpoints P.isPath h.1.symm h.2.symm
      have hpos : 0 < (incEdges P.walk.toSubgraph none).card := by
        refine Finset.card_pos.mpr ⟨s(none, some y), ?_⟩
        simp only [incEdges, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hP_edge, Sym2.mem_mk_left _ _⟩
      have hle1 : (incEdges P.walk.toSubgraph none).card ≤ 1 := by
        rw [← hdeg_none, ← card_graphIncEdges_eq_degree G' none]
        apply Finset.card_le_card
        intro e he
        simp only [incEdges, graphIncEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
        exact ⟨P.walk.toSubgraph.edgeSet_subset he.1, he.2⟩
      obtain ⟨k, hk⟩ := hev
      omega
    have hex_P0 : ∃ P₀ : PathPiece G', P₀.fst = none ∧
        P₀.walk.toSubgraph.edgeSet = P.walk.toSubgraph.edgeSet := by
      rcases hP_end_none with h | h
      · exact ⟨P, h, rfl⟩
      · exact ⟨P.reverse, h, PathPiece.reverse_edgeSet P⟩
    obtain ⟨P₀, hP0_fst, hP0_ed⟩ := hex_P0
    obtain ⟨z, hstep_raw, rest, hP0_eq, hrest_path, hnone_rest_raw⟩ :=
      walk_split_first_step P₀.walk P₀.isPath P₀.ne_ends
    have hstep : G'.Adj none z := hP0_fst ▸ hstep_raw
    have hnone_rest : none ∉ rest.support := hP0_fst ▸ hnone_rest_raw
    have hz_eq : z = some y := by
      cases z with
      | none => exact False.elim hstep
      | some v => exact congrArg some (show v = y from hstep)
    subst hz_eq
    have hP_ed_split : P.walk.toSubgraph.edgeSet = insert s(none, some y) rest.toSubgraph.edgeSet := by
      rw [← hP0_ed, hP0_eq]
      ext e
      simp only [Walk.mem_edges_toSubgraph, Walk.edges_cons, List.mem_cons, Set.mem_insert_iff,
        hP0_fst]
    rcases walk_nil_or_cons rest with ⟨hsy_end, hrest_nil⟩ | ⟨w, hstep2, rest2, hrest_cons⟩
    · -- `P` is just the single edge `s(none, some y)` → drop `P`, use `L_G_rest`!
      have hrest_empty : rest.toSubgraph.edgeSet = ∅ := by
        rw [hrest_nil, walk_copy_toSubgraph]
        ext e; simp
      have hG_union : edgeUnion L_G_rest = G.edgeSet := by
        ext e
        constructor
        · intro he
          have h1 : Sym2.map some e ∈ G'.edgeSet := by
            rw [← hL'_dec.2, hL'_union, ← hLG_union]; exact Or.inr ⟨e, he, rfl⟩
          induction e using Sym2.ind with | _ a b => exact h1
        · intro heG
          have h1 : Sym2.map some e ∈ edgeUnion L' := by
            rw [hL'_dec.2]
            induction e using Sym2.ind with | _ a b => exact heG
          rw [hL'_union, hP_ed_split, hrest_empty] at h1
          rcases h1 with (h1 | h1) | h1
          · exfalso
            induction e using Sym2.ind with | _ a b =>
            simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff',
              Prod.mk.injEq, Prod.swap_prod_mk] at h1
            rcases h1 with ⟨h', _⟩ | ⟨_, h'⟩ <;> exact Option.some_ne_none _ h'
          · exact False.elim h1
          · rw [← hLG_union] at h1
            obtain ⟨e', he', heq⟩ := h1
            exact (sym2_map_injective (Option.some_injective V) heq) ▸ he'
      exact hfinish L_G_rest ⟨hLG_pd, hG_union⟩ (by omega) (by omega)
    · -- `rest = Walk.cons hstep2 rest2` is a non-trivial path in `G'` from `some y` to `P₀.snd`!
      have hP0_snd_ne_none : P₀.snd ≠ none := fun h => hnone_rest (h ▸ Walk.end_mem_support _)
      let w_G := unliftWalkOption rest (Option.some_ne_none y) hP0_snd_ne_none hnone_rest
      have hw_G_ne : y ≠ Option.get P₀.snd (Option.isSome_iff_ne_none.mpr hP0_snd_ne_none) := by
        intro h
        have hsy : some y = P₀.snd := by
          rw [← Option.some_get (Option.isSome_iff_ne_none.mpr hP0_snd_ne_none), ← h]
        have hnodup := hrest_path.support_nodup
        rw [hrest_cons, Walk.support_cons, List.nodup_cons] at hnodup
        exact hnodup.1 (by rw [hsy]; exact Walk.end_mem_support rest2)
      let P' : PathPiece G := ⟨y, Option.get P₀.snd (Option.isSome_iff_ne_none.mpr hP0_snd_ne_none),
        w_G, unliftWalkOption_isPath rest hrest_path _ _ _, hw_G_ne⟩
      have hP'_ed : Sym2.map some '' P'.walk.toSubgraph.edgeSet = rest.toSubgraph.edgeSet :=
        unliftWalkOption_edgeSet rest _ _ _
      have hP'_disj : Disjoint P'.walk.toSubgraph.edgeSet (edgeUnion L_G_rest) := by
        rw [Set.disjoint_left]
        intro e he1 he2
        have h1 : Sym2.map some e ∈ P.walk.toSubgraph.edgeSet := by
          rw [hP_ed_split]; right; rw [← hP'_ed]; exact ⟨e, he1, rfl⟩
        have h2 : Sym2.map some e ∈ edgeUnion L_rest := by
          rw [← hLG_union]; exact ⟨e, he2, rfl⟩
        exact Set.disjoint_left.mp hP_disj h1 h2
      have hG_union : edgeUnion (P' :: L_G_rest) = G.edgeSet := by
        rw [edgeUnion_cons]
        ext e
        constructor
        · rintro (he | he)
          · have h1 : Sym2.map some e ∈ G'.edgeSet := by
              rw [← hL'_dec.2, hL'_union, hP_ed_split]
              exact Or.inl (Or.inr (hP'_ed ▸ ⟨e, he, rfl⟩))
            induction e using Sym2.ind with | _ a b => exact h1
          · have h1 : Sym2.map some e ∈ G'.edgeSet := by
              rw [← hL'_dec.2, hL'_union, ← hLG_union]; exact Or.inr ⟨e, he, rfl⟩
            induction e using Sym2.ind with | _ a b => exact h1
        · intro heG
          have h1 : Sym2.map some e ∈ edgeUnion L' := by
            rw [hL'_dec.2]
            induction e using Sym2.ind with | _ a b => exact heG
          rw [hL'_union, hP_ed_split] at h1
          rcases h1 with (h1 | h1) | h1
          · exfalso
            induction e using Sym2.ind with | _ a b =>
            simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
              Prod.swap_prod_mk] at h1
            rcases h1 with ⟨h', _⟩ | ⟨_, h'⟩ <;> exact Option.some_ne_none _ h'
          · rw [← hP'_ed] at h1
            obtain ⟨e', he', heq⟩ := h1
            exact Or.inl ((sym2_map_injective (Option.some_injective V) heq) ▸ he')
          · rw [← hLG_union] at h1
            obtain ⟨e', he', heq⟩ := h1
            exact Or.inr ((sym2_map_injective (Option.some_injective V) heq) ▸ he')
      have hend_ge1 : 1 ≤ endCount (P' :: L_G_rest) y := by
        simp [endCount_cons, P']
      exact hfinish (P' :: L_G_rest) ⟨pairwiseEdgeDisj_cons_of_disjoint hLG_pd hP'_disj, hG_union⟩
        (by simp [hLG_len]; omega) (by simp [hLG_len]; omega)

/-- Helper: lift `delEdges H E_del` paths into `addEdges G E` when `H = induceAdd G S E`. -/
private lemma lift_delEdges_induceAdd {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (S : Set V) (E : Set (Sym2 V))
    (H : SimpleGraph S) (hH : H = induceAdd G S E)
    (E_del : Set (Sym2 S))
    {L' : List (PathPiece (delEdges H E_del))} (hL' : IsPathListDecomp (delEdges H E_del) L') :
    ∃ M : List (PathPiece (addEdges G E)),
      M.length = L'.length ∧
      PairwiseEdgeDisj M ∧
      edgeUnion M = (Sym2.map Subtype.val '' H.edgeSet) \ (Sym2.map Subtype.val '' E_del) ∧
      (∀ P ∈ M, ∀ z ∈ P.walk.support, z ∈ S) := by
  let f : delEdges H E_del →g addEdges G E :=
    { toFun := Subtype.val
      map_rel' := fun {a b} hab => by
        have h1 : H.Adj a b := hab.1
        rw [hH] at h1
        exact induceAdd_map_addEdges G S E a b h1 }
  have hf_inj : Function.Injective f := Subtype.val_injective
  let M : List (PathPiece (addEdges G E)) := L'.map (PathPiece.map f hf_inj)
  refine ⟨M, by simp [M], PairwiseEdgeDisj.map f hf_inj hL'.1, ?_, ?_⟩
  · rw [edgeUnion_map, hL'.2, delEdges_edgeSet]
    exact Set.image_sdiff (sym2_map_injective hf_inj) H.edgeSet E_del
  · intro P hP z hz
    simp only [M, List.mem_map] at hP
    obtain ⟨Q, _, rfl⟩ := hP
    rw [PathPiece.map_support, List.mem_map] at hz
    obtain ⟨w, _, rfl⟩ := hz
    exact w.property

/-- Helper: `card5_one_fake_finish` handles BOTH `reduce_C3_add_one` and
    `c5_three_common_one_nonedge` when `|V| = 7` and `H` is `K₅ - e` (`|S| = 5, |E(H)| = 9`). -/
private lemma card5_one_fake_finish {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (ih : SmallerFloor (Fintype.card V))
    {u v : V} (huv_ne : u ≠ v)
    (hcard5 : Fintype.card {z : V | z ≠ u ∧ z ≠ v} = 5)
    {p₁ p₂ : V}
    (hnot_p : ¬ G.Adj p₁ p₂)
    (H : SimpleGraph {z : V | z ≠ u ∧ z ≠ v}) [DecidableRel H.Adj]
    (hH_eq : H = induceAdd G {z : V | z ≠ u ∧ z ≠ v} {s(p₁, p₂)})
    (hH_im : Sym2.map Subtype.val '' H.edgeSet = {e ∈ G.edgeSet | u ∉ e ∧ v ∉ e} ∪ {s(p₁, p₂)})
    (hH_e9 : H.edgeFinset.card = 9)
    (hH_deg : ∀ z : {z : V | z ≠ u ∧ z ≠ v}, H.degree z ≤ 5)
    {q₁ q₂ q₃ : V} (hq1S : q₁ ≠ u ∧ q₁ ≠ v) (hq2S : q₂ ≠ u ∧ q₂ ≠ v) (hq3S : q₃ ≠ u ∧ q₃ ≠ v)
    (hq12 : q₁ ≠ q₂) (hq13 : q₁ ≠ q₃) (hq23 : q₂ ≠ q₃)
    (hno_hit_e1 : ∀ d : V, d ≠ u → d ≠ v → d ≠ q₁ → d ≠ q₃ → d ≠ q₂ → s(q₂, d) ≠ s(p₁, p₂))
    (r : (addEdges G {s(p₁, p₂)}).Walk p₁ p₂) (hr_path : r.IsPath)
    (hr_int : ∀ z ∈ r.support, z ≠ p₁ → z ≠ p₂ → z ∉ ({z : V | z ≠ u ∧ z ≠ v} : Set V))
    (hr_uv : ∀ e ∈ r.toSubgraph.edgeSet, e ∈ G.edgeSet ∧ (u ∈ e ∨ v ∈ e))
    (q : (addEdges G {s(p₁, p₂)}).Walk q₁ q₂) (hq_path : q.IsPath)
    (hq_supp_S : ∀ z ∈ q.support, (z ≠ u ∧ z ≠ v) → z = q₁ ∨ z = q₂ ∨ z = q₃)
    (hq_uv : ∀ e ∈ q.toSubgraph.edgeSet, e ∈ G.edgeSet ∧ (u ∈ e ∨ v ∈ e))
    (hrq_disj : Disjoint r.toSubgraph.edgeSet q.toSubgraph.edgeSet)
    (hrq_cover : ∀ e ∈ G.edgeSet, (u ∈ e ∨ v ∈ e) →
        e ∈ r.toSubgraph.edgeSet ∨ e ∈ q.toSubgraph.edgeSet) :
    IsFloorGood G := by
  classical
  let S : Set V := {z : V | z ≠ u ∧ z ≠ v}
  let E : Set (Sym2 V) := {s(p₁, p₂)}
  let Gplus := addEdges G E
  have hcv : Fintype.card S + 2 = Fintype.card V := card_subtype_ne2 huv_ne
  let q1S : S := ⟨q₁, hq1S⟩
  let q2S : S := ⟨q₂, hq2S⟩
  let q3S : S := ⟨q₃, hq3S⟩
  have hq13S : q1S ≠ q3S := fun h => hq13 (congrArg Subtype.val h)
  have hq12S : q1S ≠ q2S := fun h => hq12 (congrArg Subtype.val h)
  have hq32S : q3S ≠ q2S := fun h => hq23.symm (congrArg Subtype.val h)
  obtain ⟨dS, hd1, hd3, hd2, hq2d_H, hH'_conn, hH'_e8⟩ :=
    card5_extract_edge_avoid2 H hcard5 hH_e9 hq13S hq12S hq32S
  let d : V := dS.val
  have hd_q1 : d ≠ q₁ := fun h => hd1 (Subtype.ext h)
  have hd_q3 : d ≠ q₃ := fun h => hd3 (Subtype.ext h)
  have hd_q2 : d ≠ q₂ := fun h => hd2 (Subtype.ext h)
  have hne_del_e1 : s(q₂, d) ≠ s(p₁, p₂) :=
    hno_hit_e1 d dS.property.1 dS.property.2 hd_q1 hd_q3 hd_q2
  have hq2d_G : G.Adj q₂ d := by
    have hq2d' : (induceAdd G S E).Adj q2S dS := hH_eq ▸ hq2d_H
    rcases hq2d'.2 with hG | hE
    · exact hG
    · exact absurd hE hne_del_e1
  let H' : SimpleGraph S := delEdges H {s(q2S, dS)}
  have hH'_deg : ∀ z : S, H'.degree z ≤ 5 := fun z => by
    have hle : H'.degree z ≤ H.degree z := by
      rw [← H'.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree]
      exact Finset.card_le_card fun w hw =>
        (mem_neighborFinset H z w).mpr (delEdges_le H _ ((mem_neighborFinset H' z w).mp hw))
    exact le_trans hle (hH_deg z)
  have hH'_not_exc : ¬ IsExc5 H' := by
    have h8 : H'.edgeSet.ncard = 8 := hH'_e8
    have h5 : Fintype.card S = 5 := hcard5
    rintro (⟨h3, _⟩ | ⟨_, h9⟩) <;> omega
  obtain ⟨Lh', hLh'_dec, hLh'_len⟩ :=
    isFloorGood_of_isFloorOrExc (ih S H' (by omega) hH'_conn hH'_deg) hH'_not_exc
  obtain ⟨M, hM_len, hM_pd, hM_union_raw, hM_supp⟩ :=
    lift_delEdges_induceAdd G S E H hH_eq {s(q2S, dS)} hLh'_dec
  have hdel_im : Sym2.map Subtype.val '' ({s(q2S, dS)} : Set (Sym2 S)) = {s(q₂, d)} := by
    ext e; simp [Sym2.map_mk, q2S, d]
  have hM_edge : edgeUnion M = ({e ∈ G.edgeSet | u ∉ e ∧ v ∉ e} ∪ E) \ {s(q₂, d)} := by
    rw [hM_union_raw, hH_im, hdel_im]
  have he1_in_M : s(p₁, p₂) ∈ edgeUnion M := by
    rw [hM_edge]; exact ⟨Or.inr rfl, hne_del_e1.symm⟩
  have hr_disj : Disjoint r.toSubgraph.edgeSet (edgeUnion M \ {s(p₁, p₂)}) := by
    rw [hM_edge, Set.disjoint_left]
    intro e her ⟨⟨heM, _⟩, hne_e1⟩
    rcases heM with ⟨_, hnu, hnv⟩ | heE
    · exact (hr_uv e her).2.elim hnu hnv
    · exact hne_e1 heE
  obtain ⟨M₁, hM₁_len, hM₁_pd, hM₁_union, _⟩ :=
    replace_edge_in_list M hM_pd S hM_supp he1_in_M r hr_path hr_int hr_disj
  have hd_not_q : d ∉ q.support := by
    intro hmem
    rcases hq_supp_S d hmem dS.property with rfl | rfl | rfl
    · exact hd_q1 rfl
    · exact hd_q2 rfl
    · exact hd_q3 rfl
  have hstep_qd : Gplus.Adj q₂ d := le_addEdges G E hq2d_G
  obtain ⟨hq'_path, _, hq'_edge⟩ := extend_path_by_fresh_vertex q hq_path hstep_qd hd_not_q
  let Q' : PathPiece Gplus := ⟨q₁, d, q.concat hstep_qd, hq'_path, hd_q1.symm⟩
  have hQ'_disj : Disjoint Q'.walk.toSubgraph.edgeSet (edgeUnion M₁) := by
    change Disjoint (q.concat hstep_qd).toSubgraph.edgeSet (edgeUnion M₁)
    rw [hq'_edge, hM₁_union, hM_edge, Set.disjoint_left]
    intro e heQ heM
    rcases heQ with rfl | heq
    · rcases heM with her | ⟨⟨_, hndel⟩, _⟩
      · rcases (hr_uv _ her).2 with hu | hv
        · rw [Sym2.mem_iff] at hu; rcases hu with hu | hu
          · exact hq2S.1 hu.symm
          · exact dS.property.1 hu.symm
        · rw [Sym2.mem_iff] at hv; rcases hv with hv | hv
          · exact hq2S.2 hv.symm
          · exact dS.property.2 hv.symm
      · exact hndel rfl
    · rcases heM with her | ⟨⟨⟨_, hnu, hnv⟩ | heE, _⟩, hne_e1⟩
      · exact Set.disjoint_left.mp hrq_disj her heq
      · exact (hq_uv e heq).2.elim hnu hnv
      · exact hne_e1 heE
  have hfinal_union : edgeUnion (Q' :: M₁) = G.edgeSet := by
    rw [edgeUnion_cons, show Q'.walk.toSubgraph.edgeSet = insert s(q₂, d) q.toSubgraph.edgeSet from hq'_edge,
        hM₁_union, hM_edge]
    ext e
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff, E]
    constructor
    · rintro ((rfl | heq) | (her | ⟨⟨⟨heG, _⟩ | rfl, _⟩, hne_e1⟩))
      · exact hq2d_G
      · exact (hq_uv e heq).1
      · exact (hr_uv e her).1
      · exact heG
      · exact absurd rfl hne_e1
    · intro heG
      by_cases huv_e : u ∈ e ∨ v ∈ e
      · rcases hrq_cover e heG huv_e with her | heq
        · exact Or.inr (Or.inl her)
        · exact Or.inl (Or.inr heq)
      · push Not at huv_e
        by_cases hdel : e = s(q₂, d)
        · exact Or.inl (Or.inl hdel)
        · refine Or.inr (Or.inr ⟨⟨Or.inl ⟨heG, huv_e.1, huv_e.2⟩, hdel⟩, ?_⟩)
          rintro rfl; exact hnot_p heG
  obtain ⟨L, hL_dec, hL_len⟩ :=
    cast_decomp_of_edgeUnion_eq (Q' :: M₁) (pairwiseEdgeDisj_cons_of_disjoint hM₁_pd hQ'_disj) hfinal_union
  refine ⟨L, hL_dec, ?_⟩
  simp only [List.length_cons] at hL_len
  omega

/-- Helper: `card5_two_fake_finish` handles BOTH `reduce_C3_add_two` (connected `H₁`) and
    `c4_two_fake_connected` when `|V| = 7` and `H ∈ {K₅, K₅ - e}` (`|S| = 5, 9 ≤ |E(H)|`). -/
private lemma card5_two_fake_finish {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (ih : SmallerFloor (Fintype.card V))
    {u v a₁ a₂ a₃ b₁ b₂ b₃ : V}
    (huv : G.Adj u v)
    (hua₁ : G.Adj u a₁) (hua₂ : G.Adj u a₂) (hua₃ : G.Adj u a₃)
    (hvb₁ : G.Adj v b₁) (hvb₂ : G.Adj v b₂) (hvb₃ : G.Adj v b₃)
    (ha₁₂ : a₁ ≠ a₂) (ha₁₃ : a₁ ≠ a₃) (ha₂₃ : a₂ ≠ a₃)
    (ha₁v : a₁ ≠ v) (ha₂v : a₂ ≠ v) (ha₃v : a₃ ≠ v)
    (hb₁₂ : b₁ ≠ b₂) (hb₁₃ : b₁ ≠ b₃) (hb₂₃ : b₂ ≠ b₃)
    (hb₁u : b₁ ≠ u) (hb₂u : b₂ ≠ u) (hb₃u : b₃ ≠ u)
    (hnot_a : ¬ G.Adj a₁ a₂) (hnot_b : ¬ G.Adj b₁ b₂)
    (hne_ab : s(a₁, a₂) ≠ s(b₁, b₂)) (ha₃b₃ : a₃ ≠ b₃)
    (hcard5 : Fintype.card {z : V | z ≠ u ∧ z ≠ v} = 5)
    (H : SimpleGraph {z : V | z ≠ u ∧ z ≠ v}) [DecidableRel H.Adj]
    (hH_eq : H = induceAdd G {z : V | z ≠ u ∧ z ≠ v} {s(a₁, a₂), s(b₁, b₂)})
    (hH_im : Sym2.map Subtype.val '' H.edgeSet =
      {e ∈ G.edgeSet | u ∉ e ∧ v ∉ e} ∪ {s(a₁, a₂), s(b₁, b₂)})
    (hH_ge9 : 9 ≤ H.edgeFinset.card)
    (hH_deg : ∀ z : {z : V | z ≠ u ∧ z ≠ v}, H.degree z ≤ 5)
    (hinc : {e ∈ G.edgeSet | u ∈ e ∨ v ∈ e} =
      {s(u, v), s(u, a₁), s(u, a₂), s(u, a₃), s(v, b₁), s(v, b₂), s(v, b₃)}) :
    IsFloorGood G := by
  classical
  let S : Set V := {z : V | z ≠ u ∧ z ≠ v}
  let E : Set (Sym2 V) := {s(a₁, a₂), s(b₁, b₂)}
  let Gplus := addEdges G E
  have hcv : Fintype.card S + 2 = Fintype.card V := card_subtype_ne2 huv.ne
  let a1S : S := ⟨a₁, hua₁.ne.symm, ha₁v⟩
  let a2S : S := ⟨a₂, hua₂.ne.symm, ha₂v⟩
  let a3S : S := ⟨a₃, hua₃.ne.symm, ha₃v⟩
  let b1S : S := ⟨b₁, hb₁u, hvb₁.ne.symm⟩
  let b2S : S := ⟨b₂, hb₂u, hvb₂.ne.symm⟩
  let b3S : S := ⟨b₃, hb₃u, hvb₃.ne.symm⟩
  have ha3b3S : a3S ≠ b3S := fun h => ha₃b₃ (congrArg Subtype.val h)
  have ha3_n_e1 : a3S ∉ (s(a1S, a2S) : Sym2 S) := by
    simp only [Sym2.mem_iff, not_or]
    exact ⟨fun h => ha₁₃ (congrArg Subtype.val h).symm, fun h => ha₂₃ (congrArg Subtype.val h).symm⟩
  obtain ⟨P₁, hP1_snd, hb3_nP1, he1_nP1, he2_nP1, hH'_conn, hH'_e8⟩ :=
    card5_extract_path_avoid_two_edges H hcard5 hH_ge9 ha3b3S s(a1S, a2S) s(b1S, b2S) ha3_n_e1
  let H' : SimpleGraph S := delEdges H P₁.walk.toSubgraph.edgeSet
  have hH'_deg : ∀ z : S, H'.degree z ≤ 5 := fun z => by
    have hle : H'.degree z ≤ H.degree z := by
      rw [← H'.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree]
      exact Finset.card_le_card fun w hw =>
        (mem_neighborFinset H z w).mpr (delEdges_le H _ ((mem_neighborFinset H' z w).mp hw))
    exact le_trans hle (hH_deg z)
  have hH'_not_exc : ¬ IsExc5 H' := by
    have h8 : H'.edgeSet.ncard = 8 := hH'_e8
    have h5 : Fintype.card S = 5 := hcard5
    rintro (⟨h3, _⟩ | ⟨_, h9⟩) <;> omega
  obtain ⟨Lh', hLh'_dec, hLh'_len⟩ :=
    isFloorGood_of_isFloorOrExc (ih S H' (by omega) hH'_conn hH'_deg) hH'_not_exc
  obtain ⟨M, hM_len, hM_pd, hM_union_raw, hM_supp⟩ :=
    lift_delEdges_induceAdd G S E H hH_eq P₁.walk.toSubgraph.edgeSet hLh'_dec
  let fH : H →g Gplus :=
    { toFun := Subtype.val
      map_rel' := fun {x y} hxy => induceAdd_map_addEdges G S E x y (hH_eq ▸ hxy) }
  let P1_lift : PathPiece Gplus := P₁.map fH Subtype.val_injective
  have hP1_ed : P1_lift.walk.toSubgraph.edgeSet = Sym2.map Subtype.val '' P₁.walk.toSubgraph.edgeSet :=
    PathPiece.map_edgeSet fH Subtype.val_injective P₁
  have hM_edge : edgeUnion M = ({e ∈ G.edgeSet | u ∉ e ∧ v ∉ e} ∪ E) \ P1_lift.walk.toSubgraph.edgeSet := by
    rw [hM_union_raw, hH_im, hP1_ed]
  have he1_nP1' : s(a₁, a₂) ∉ P1_lift.walk.toSubgraph.edgeSet := by
    rw [hP1_ed]; rintro ⟨e, he, heq⟩
    have : e = s(a1S, a2S) := sym2_map_injective Subtype.val_injective (by simpa [Sym2.map_mk] using heq)
    exact he1_nP1 (this ▸ he)
  have he2_nP1' : s(b₁, b₂) ∉ P1_lift.walk.toSubgraph.edgeSet := by
    rw [hP1_ed]; rintro ⟨e, he, heq⟩
    have : e = s(b1S, b2S) := sym2_map_injective Subtype.val_injective (by simpa [Sym2.map_mk] using heq)
    exact he2_nP1 (this ▸ he)
  have hP1_sub_G : ∀ e ∈ P1_lift.walk.toSubgraph.edgeSet, e ∈ G.edgeSet ∧ u ∉ e ∧ v ∉ e := by
    intro e he
    rw [hP1_ed] at he
    obtain ⟨e', he', rfl⟩ := he
    have heH : Sym2.map Subtype.val e' ∈ {e ∈ G.edgeSet | u ∉ e ∧ v ∉ e} ∪ E := by
      rw [← hH_im]; exact ⟨e', P₁.walk.toSubgraph.edgeSet_subset he', rfl⟩
    rcases heH with hG | (hE1 | hE2)
    · exact hG
    · exact absurd (hE1 ▸ (hP1_ed ▸ ⟨e', he', rfl⟩)) he1_nP1'
    · exact absurd (hE2 ▸ (hP1_ed ▸ ⟨e', he', rfl⟩)) he2_nP1'
  have hnot_M : ∀ e, (u ∈ e ∨ v ∈ e) → e ∉ edgeUnion M := by
    intro e huv_e hm
    rw [hM_edge] at hm
    rcases hm.1 with ⟨_, hnu, hnv⟩ | (rfl | rfl)
    · exact huv_e.elim hnu hnv
    · rcases huv_e with h | h <;> (simp only [Sym2.mem_iff] at h; rcases h with h1 | h1)
      · exact hua₁.ne h1
      · exact hua₂.ne h1
      · exact ha₁v h1.symm
      · exact ha₂v h1.symm
    · rcases huv_e with h | h <;> (simp only [Sym2.mem_iff] at h; rcases h with h1 | h1)
      · exact hb₁u h1.symm
      · exact hb₂u h1.symm
      · exact hvb₁.ne h1
      · exact hvb₂.ne h1
  let r₁ : Gplus.Walk a₁ a₂ := walk2 (le_addEdges G E hua₁.symm) (le_addEdges G E hua₂)
  have hr₁_edge : r₁.toSubgraph.edgeSet = {s(a₁, u), s(u, a₂)} := walk2_edgeSet _ _
  obtain ⟨M₁, hM₁_len, hM₁_pd, hM₁_union, hM₁_supp⟩ :=
    replace_edge_in_list M hM_pd S hM_supp
      (by rw [hM_edge]; exact ⟨Or.inr (Or.inl rfl), he1_nP1'⟩)
      r₁ (walk2_isPath _ _ ha₁₂)
      (by intro z hz h1 h2
          simp only [r₁, walk2, Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl
          · exact absurd rfl h1
          · exact fun h => h.1 rfl
          · exact absurd rfl h2)
      (by rw [hr₁_edge, Set.disjoint_left]; intro e he1 heM
          rcases he1 with rfl | rfl
          · exact hnot_M _ (Or.inl (Sym2.mem_mk_right _ _)) heM.1
          · exact hnot_M _ (Or.inl (Sym2.mem_mk_left _ _)) heM.1)
  let r₂ : Gplus.Walk b₁ b₂ := walk2 (le_addEdges G E hvb₁.symm) (le_addEdges G E hvb₂)
  have hr₂_edge : r₂.toSubgraph.edgeSet = {s(b₁, v), s(v, b₂)} := walk2_edgeSet _ _
  obtain ⟨M₂, hM₂_len, hM₂_pd, hM₂_union, _⟩ :=
    replace_edge_in_list M₁ hM₁_pd (S ∪ {z | z ∈ r₁.support}) hM₁_supp
      (by rw [hM₁_union, hM_edge]; exact Or.inr ⟨⟨Or.inr (Or.inr rfl), he2_nP1'⟩, hne_ab.symm⟩)
      r₂ (walk2_isPath _ _ hb₁₂)
      (by intro z hz h1 h2
          simp only [r₂, walk2, Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl
          · exact absurd rfl h1
          · rintro (hS | hr1)
            · exact hS.2 rfl
            · simp only [Set.mem_ofPred_eq, r₁, walk2, Walk.support_cons, Walk.support_nil,
                List.mem_cons, List.not_mem_nil, or_false] at hr1
              rcases hr1 with h | h | h
              · exact ha₁v h.symm
              · exact huv.ne h.symm
              · exact ha₂v h.symm
          · exact absurd rfl h2)
      (by rw [hr₂_edge, hM₁_union, hr₁_edge, Set.disjoint_left]; intro e he2 heM1
          rcases heM1 with ⟨heR1 | heM0, _⟩
          · rcases he2 with rfl | rfl <;> rcases heR1 with h | h <;>
            · simp only [Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
                Prod.swap_prod_mk] at h
              rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
              all_goals first
                | exact huv.ne h1.symm | exact huv.ne h2.symm | exact hb₁u h1 | exact hb₁u h2
                | exact hb₂u h1 | exact hb₂u h2
          · rcases he2 with rfl | rfl
            · exact hnot_M _ (Or.inr (Sym2.mem_mk_right _ _)) heM0.1
            · exact hnot_M _ (Or.inr (Sym2.mem_mk_left _ _)) heM0.1)
  have hP1_snd_val : P1_lift.snd = a₃ := congrArg Subtype.val hP1_snd
  let w_p1 : Gplus.Walk P1_lift.fst a₃ := P1_lift.walk.copy rfl hP1_snd_val
  have hw_p1_path : w_p1.IsPath := by
    rw [Walk.isPath_def, walk_copy_support]; exact P1_lift.isPath.support_nodup
  have hw_p1_supp : ∀ z ∈ w_p1.support, z ∈ S ∧ z ≠ b₃ := by
    intro z hz
    rw [walk_copy_support, PathPiece.map_support, List.mem_map] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    exact ⟨w.property, fun h => hb3_nP1 ((show b3S = w from Subtype.ext h.symm) ▸ hw)⟩
  let q : Gplus.Walk a₃ b₃ := walk3 (le_addEdges G E hua₃.symm) (le_addEdges G E huv) (le_addEdges G E hvb₃)
  have hq_path : q.IsPath := walk3_isPath _ _ _ ha₃v ha₃b₃ hb₃u.symm
  have hq_edge : q.toSubgraph.edgeSet = {s(a₃, u), s(u, v), s(v, b₃)} := walk3_edgeSet _ _ _
  have hQ'_path : (w_p1.append q).IsPath := by
    refine isPath_append_of_disjoint hw_p1_path hq_path ?_
    intro z hz1 hz2
    have ⟨hzS, hzb3⟩ := hw_p1_supp z hz1
    simp only [q, walk3, walk2, Walk.support_cons, Walk.support_nil, List.tail_cons,
      List.mem_cons, List.not_mem_nil, or_false] at hz2
    rcases hz2 with rfl | rfl | rfl
    · exact hzS.1 rfl
    · exact hzS.2 rfl
    · exact hzb3 rfl
  have hP1_fst_ne_b3 : P1_lift.fst ≠ b₃ := (hw_p1_supp P1_lift.fst (Walk.start_mem_support w_p1)).2
  let Q' : PathPiece Gplus := ⟨P1_lift.fst, b₃, w_p1.append q, hQ'_path, hP1_fst_ne_b3⟩
  have hQ'_edge : Q'.walk.toSubgraph.edgeSet = P1_lift.walk.toSubgraph.edgeSet ∪ q.toSubgraph.edgeSet := by
    change (w_p1.append q).toSubgraph.edgeSet = _
    ext e
    simp only [Walk.mem_edges_toSubgraph, Walk.edges_append, List.mem_append, Set.mem_union]
    have hw_ed : e ∈ w_p1.toSubgraph.edgeSet ↔ e ∈ P1_lift.walk.toSubgraph.edgeSet := by
      rw [walk_copy_toSubgraph]
    simpa [Walk.mem_edges_toSubgraph] using or_congr_left hw_ed
  have hQ'_disj : Disjoint Q'.walk.toSubgraph.edgeSet (edgeUnion M₂) := by
    rw [hQ'_edge, hM₂_union, hr₂_edge, hM₁_union, hr₁_edge, hM_edge, hq_edge, Set.disjoint_left]
    intro e heQ heM
    rcases heQ with heP1 | heq
    · have ⟨_, hnu, hnv⟩ := hP1_sub_G e heP1
      rcases heM with (rfl | rfl) | ⟨(rfl | rfl) | ⟨⟨_, hnp1⟩, _⟩, _⟩
      · exact hnv (Sym2.mem_mk_right _ _)
      · exact hnv (Sym2.mem_mk_left _ _)
      · exact hnu (Sym2.mem_mk_right _ _)
      · exact hnu (Sym2.mem_mk_left _ _)
      · exact hnp1 heP1
    · rcases heM with heR2 | ⟨heR1 | ⟨heM0, hne1⟩, hne2⟩
      · rcases heq with rfl | rfl | rfl <;> rcases heR2 with h | h <;>
        · simp only [Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
            Prod.swap_prod_mk] at h
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          all_goals first
            | exact huv.ne h1 | exact huv.ne h1.symm | exact huv.ne h2 | exact huv.ne h2.symm
            | exact ha₃v h1 | exact ha₃v h2 | exact hb₁u h1 | exact hb₁u h2
            | exact hb₂u h1 | exact hb₂u h2 | exact hb₁u h1.symm | exact hb₂u h1.symm
            | exact hb₁₃ h1.symm | exact hb₁₃ h2.symm | exact hb₂₃ h1.symm | exact hb₂₃ h2.symm
            | exact hvb₁.ne h1 | exact hvb₂.ne h1
      · rcases heq with rfl | rfl | rfl <;> rcases heR1 with h | h <;>
        · simp only [Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
            Prod.swap_prod_mk] at h
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          all_goals first
            | exact huv.ne h1 | exact huv.ne h1.symm | exact huv.ne h2 | exact huv.ne h2.symm
            | exact ha₁₃ h1.symm | exact ha₁₃ h2.symm | exact ha₂₃ h1.symm | exact ha₂₃ h2.symm
            | exact ha₁v h1.symm | exact ha₁v h2.symm | exact ha₂v h1.symm | exact ha₂v h2.symm
            | exact hb₃u h1 | exact hb₃u h2 | exact hua₁.ne h1 | exact hua₂.ne h1 | exact hua₃.ne h1 | exact hua₃.ne h1.symm
      · rcases heq with rfl | rfl | rfl
        · exact hnot_M _ (Or.inl (Sym2.mem_mk_right _ _)) (hM_edge.symm ▸ heM0)
        · exact hnot_M _ (Or.inl (Sym2.mem_mk_left _ _)) (hM_edge.symm ▸ heM0)
        · exact hnot_M _ (Or.inr (Sym2.mem_mk_left _ _)) (hM_edge.symm ▸ heM0)
  have hfinal_union : edgeUnion (Q' :: M₂) = G.edgeSet := by
    rw [edgeUnion_cons, hQ'_edge, hq_edge, hM₂_union, hr₂_edge, hM₁_union, hr₁_edge, hM_edge]
    ext e
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, E]
    constructor
    · rintro ((heP1 | (rfl | rfl | rfl)) | ((rfl | rfl) | ⟨(rfl | rfl) | ⟨⟨⟨heG, _⟩ | (rfl | rfl), _⟩, hne1⟩, hne2⟩))
      · exact (hP1_sub_G e heP1).1
      · exact hua₃.symm
      · exact huv
      · exact hvb₃
      · exact hvb₁.symm
      · exact hvb₂
      · exact hua₁.symm
      · exact hua₂
      · exact heG
      · exact absurd rfl hne1
      · exact absurd rfl hne2
    · intro heG
      by_cases huv_e : u ∈ e ∨ v ∈ e
      · have he7 : e ∈ ({s(u, v), s(u, a₁), s(u, a₂), s(u, a₃), s(v, b₁), s(v, b₂), s(v, b₃)} : Set (Sym2 V)) :=
          hinc ▸ ⟨heG, huv_e⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he7
        rcases he7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
        · refine Or.inr (Or.inr ⟨Or.inl (Or.inl Sym2.eq_swap), ?_⟩)
          intro h; have hu : u ∈ s(b₁, b₂) := h ▸ Sym2.mem_mk_left u a₁
          rw [Sym2.mem_iff] at hu; exact hu.elim (fun h' => hb₁u h'.symm) (fun h' => hb₂u h'.symm)
        · refine Or.inr (Or.inr ⟨Or.inl (Or.inr rfl), ?_⟩)
          intro h; have hu : u ∈ s(b₁, b₂) := h ▸ Sym2.mem_mk_left u a₂
          rw [Sym2.mem_iff] at hu; exact hu.elim (fun h' => hb₁u h'.symm) (fun h' => hb₂u h'.symm)
        · exact Or.inl (Or.inr (Or.inl Sym2.eq_swap))
        · exact Or.inr (Or.inl (Or.inl Sym2.eq_swap))
        · exact Or.inr (Or.inl (Or.inr rfl))
        · exact Or.inl (Or.inr (Or.inr (Or.inr rfl)))
      · push Not at huv_e
        by_cases heP1 : e ∈ P1_lift.walk.toSubgraph.edgeSet
        · exact Or.inl (Or.inl heP1)
        · refine Or.inr (Or.inr ⟨Or.inr ⟨⟨Or.inl ⟨heG, huv_e.1, huv_e.2⟩, heP1⟩, ?_⟩, ?_⟩)
          · rintro rfl; exact hnot_a heG
          · rintro rfl; exact hnot_b heG
  obtain ⟨L, hL_dec, hL_len⟩ :=
    cast_decomp_of_edgeUnion_eq (Q' :: M₂) (pairwiseEdgeDisj_cons_of_disjoint hM₂_pd hQ'_disj) hfinal_union
  refine ⟨L, hL_dec, ?_⟩
  simp only [List.length_cons] at hL_len
  omega

/-- Helper: `card5_deg2_split_decomp` builds a 3-path decomposition of `G'` (`|S| = 5, |E| ≥ 9`)
    in which the two adjacent edges `s(wS, x₁S)` and `s(wS, x₂S)` lie in DIFFERENT paths! -/
private lemma card5_deg2_split_decomp {V : Type} [Fintype V] [DecidableEq V]
    {S : Set V} [Fintype S] (hcard5 : Fintype.card S = 5) (hcard_lt : Fintype.card S < Fintype.card V)
    (G' : SimpleGraph S) [DecidableRel G'.Adj]
    (hG'_ge9 : 9 ≤ G'.edgeFinset.card) (hG'_deg : ∀ z : S, G'.degree z ≤ 5)
    (ih : SmallerFloor (Fintype.card V))
    {wS x₁S x₂S : S} (h1 : G'.Adj wS x₁S) (h2 : G'.Adj wS x₂S) (hx12 : x₁S ≠ x₂S) :
    ∃ L' : List (PathPiece G'), IsPathListDecomp G' L' ∧
      L'.length ≤ 3 ∧
      ∀ P ∈ L', ¬ (s(wS, x₁S) ∈ P.walk.toSubgraph.edgeSet ∧ s(wS, x₂S) ∈ P.walk.toSubgraph.edgeSet) := by
  classical
  obtain ⟨P₁, h1_in, h2_nin, hG''_conn, hG''_e8⟩ :=
    card5_split_two_adj_edges G' hcard5 hG'_ge9 h1 h2 hx12
  let G'' : SimpleGraph S := delEdges G' P₁.walk.toSubgraph.edgeSet
  have hG''_deg : ∀ z : S, G''.degree z ≤ 5 := fun z => by
    have hle : G''.degree z ≤ G'.degree z := by
      rw [← G''.card_neighborFinset_eq_degree, ← G'.card_neighborFinset_eq_degree]
      exact Finset.card_le_card fun w hw =>
        (mem_neighborFinset G' z w).mpr (delEdges_le G' _ ((mem_neighborFinset G'' z w).mp hw))
    exact le_trans hle (hG'_deg z)
  have hG''_nexc : ¬ IsExc5 G'' := by
    have h8 : G''.edgeSet.ncard = 8 := hG''_e8
    rintro (⟨h3, _⟩ | ⟨_, h9⟩) <;> omega
  obtain ⟨L'', hL''_dec, hL''_len⟩ :=
    isFloorGood_of_isFloorOrExc (ih S G'' hcard_lt hG''_conn hG''_deg) hG''_nexc
  let f : G'' →g G' := homLe (delEdges_le G' P₁.walk.toSubgraph.edgeSet)
  have hf : Function.Injective f := homLe_injective _
  let L_rest : List (PathPiece G') := L''.map (PathPiece.map f hf)
  have hrest_pd : PairwiseEdgeDisj L_rest := PairwiseEdgeDisj.map f hf hL''_dec.1
  have hrest_union : edgeUnion L_rest = G'.edgeSet \ P₁.walk.toSubgraph.edgeSet := by
    rw [map_homLe_edgeUnion, hL''_dec.2, delEdges_edgeSet]
  have hdisj : Disjoint P₁.walk.toSubgraph.edgeSet (edgeUnion L_rest) := by
    rw [hrest_union]; exact Set.disjoint_sdiff_right
  have hunion : edgeUnion (P₁ :: L_rest) = G'.edgeSet := by
    rw [edgeUnion_cons, hrest_union]
    ext e; simp only [Set.mem_union, Set.mem_sdiff]
    exact ⟨fun h => h.elim (fun h' => P₁.walk.toSubgraph.edgeSet_subset h') (fun h' => h'.1),
           fun h => by by_cases hp : e ∈ P₁.walk.toSubgraph.edgeSet; exact Or.inl hp; exact Or.inr ⟨h, hp⟩⟩
  refine ⟨P₁ :: L_rest, ⟨pairwiseEdgeDisj_cons_of_disjoint hrest_pd hdisj, hunion⟩, ?_, ?_⟩
  · simp only [List.length_cons, L_rest, List.length_map]; omega
  · intro P hP ⟨he1, he2⟩
    simp only [List.mem_cons] at hP
    rcases hP with rfl | hP_rest
    · exact h2_nin he2
    · exact Set.disjoint_left.mp hdisj h1_in (Set.mem_biUnion hP_rest he1)

/- ## Section 7: Reducible Configurations C₁, C₂, C₃ -/

/-- **Claim 1 (`reduce_C1`)**: A vertex `u` of degree 2 whose neighbors `v, w` are non-adjacent
is reducible! -/
private theorem reduce_C1 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hMax : ∀ x, G.degree x ≤ 5)
    (ih : SmallerFloor (Fintype.card V))
    (u v w : V) (hdeg_u : G.degree u = 2) (huv : G.Adj u v) (huw : G.Adj u w)
    (hvw_ne : v ≠ w) (hvw_not : ¬ G.Adj v w) :
    IsFloorGood G := by
  classical
  have hNu : ∀ z : V, G.Adj u z ↔ z = v ∨ z = w := by
    have hcard : (G.neighborFinset u).card = 2 := by rw [G.card_neighborFinset_eq_degree, hdeg_u]
    have hsub : ({v, w} : Finset V) ⊆ G.neighborFinset u := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact (mem_neighborFinset G u _).mpr huv
      · exact (mem_neighborFinset G u _).mpr huw
    have hEq : ({v, w} : Finset V) = G.neighborFinset u :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hvw_ne, hcard])
    intro z
    rw [← mem_neighborFinset, ← hEq, Finset.mem_insert, Finset.mem_singleton]
  let S : Set V := {x : V | x ≠ u}
  let E : Set (Sym2 V) := {s(v, w)}
  let H : SimpleGraph S := induceAdd G S E
  let vS : S := ⟨v, huv.ne.symm⟩
  let wS : S := ⟨w, huw.ne.symm⟩
  have hH_conn : H.Connected := by
    apply connected_of_anchors hConn (H := H) (fun _ _ h => ⟨ne_of_apply_ne Subtype.val h.ne, Or.inl h⟩)
      (B := {vS, wS}) ⟨vS, Or.inl rfl⟩
    · intro b₁ hb₁ b₂ hb₂
      have hvwH : H.Adj vS wS := ⟨ne_of_apply_ne Subtype.val hvw_ne, Or.inr rfl⟩
      rcases hb₁ with rfl | rfl <;> rcases hb₂ with rfl | rfl
      · exact SimpleGraph.Reachable.rfl
      · exact hvwH.reachable
      · exact hvwH.symm.reachable
      · exact SimpleGraph.Reachable.rfl
    · intro x z hz hxz
      have hzu : z = u := by by_contra h; exact hz h
      subst hzu
      rcases (hNu x.val).mp hxz.symm with h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Subtype.ext h)
  have hH_deg : ∀ x : S, H.degree x ≤ 5 := by
    intro x
    by_cases hxv : x = vS
    · subst hxv
      have hle := degree_induce_add_le G H vS {u} {wS}
        (by intro z hz; simp only [Finset.mem_singleton] at hz; subst hz; exact ⟨huv.symm, fun h => h rfl⟩)
        (by intro y hy hnot; rcases hy.2 with h1 | h2; exact absurd h1 hnot
            simp only [E, Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
              Prod.swap_prod_mk] at h2
            rcases h2 with ⟨_, h⟩ | ⟨h, _⟩
            · exact Finset.mem_singleton.mpr (Subtype.ext h)
            · exact absurd h hvw_ne)
      simp only [Finset.card_singleton] at hle; have := hMax vS.val; omega
    · by_cases hxw : x = wS
      · subst hxw
        have hle := degree_induce_add_le G H wS {u} {vS}
          (by intro z hz; simp only [Finset.mem_singleton] at hz; subst hz; exact ⟨huw.symm, fun h => h rfl⟩)
          (by intro y hy hnot; rcases hy.2 with h1 | h2; exact absurd h1 hnot
              simp only [E, Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
                Prod.swap_prod_mk] at h2
              rcases h2 with ⟨h, _⟩ | ⟨_, h⟩
              · exact absurd h.symm hvw_ne
              · exact Finset.mem_singleton.mpr (Subtype.ext h))
        simp only [Finset.card_singleton] at hle; have := hMax wS.val; omega
      · have hle := degree_induce_add_le G H x ∅ ∅ (by simp)
          (by intro y hy hnot; rcases hy.2 with h1 | h2; exact absurd h1 hnot
              simp only [E, Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
                Prod.swap_prod_mk] at h2
              rcases h2 with ⟨h, _⟩ | ⟨h, _⟩
              · exact absurd (Subtype.ext h) hxv
              · exact absurd (Subtype.ext h) hxw)
        simp only [Finset.card_empty, add_zero] at hle; have := hMax x.val; omega
  have hcard : Fintype.card S < Fintype.card V := by
    have hcv : Fintype.card S + 1 = Fintype.card V := card_subtype_ne u; omega
  obtain ⟨Lh, hLh_dec, hLh_len⟩ := isGoodGraph_of_isFloorOrExc (ih S H hcard hH_conn hH_deg)
  let Gplus := addEdges G E
  obtain ⟨M, hM_len, hM_pd, hM_union, hM_supp, _⟩ :=
    lift_induced_decomp (induceAdd_map_addEdges G S E) hLh_dec
  have hM_edge : edgeUnion M = (G.edgeSet \ {s(u, v), s(u, w)}) ∪ {s(v, w)} := by
    rw [hM_union]
    ext e
    induction e using Sym2.ind with | _ a b =>
    simp only [Set.mem_image, Set.mem_union, Set.mem_sdiff, SimpleGraph.mem_edgeSet,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨e₀, he₀, hEq⟩
      induction e₀ using Sym2.ind with | _ x y =>
      simp only [SimpleGraph.mem_edgeSet] at he₀
      simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hEq
      have hne_u : a ≠ u ∧ b ≠ u := by
        rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨x.property, y.property⟩
        · exact ⟨y.property, x.property⟩
      have hnot_uv : s(a, b) ≠ s(u, v) := by
        intro h; simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
        rcases h with ⟨h1, _⟩ | ⟨_, h2⟩; exact hne_u.1 h1; exact hne_u.2 h2
      have hnot_uw : s(a, b) ≠ s(u, w) := by
        intro h; simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
        rcases h with ⟨h1, _⟩ | ⟨_, h2⟩; exact hne_u.1 h1; exact hne_u.2 h2
      rcases he₀.2 with hG' | hE'
      · left
        refine ⟨?_, by tauto⟩
        rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hG'; exact hG'.symm
      · right
        rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hE'
        · rwa [Sym2.eq_swap]
    · rintro (⟨hab, hnot⟩ | hvw_eq)
      · have hau : a ≠ u := by
          rintro rfl
          rcases (hNu b).mp hab with rfl | rfl
          · exact hnot (Or.inl rfl)
          · exact hnot (Or.inr rfl)
        have hbu : b ≠ u := by
          rintro rfl
          rcases (hNu a).mp hab.symm with rfl | rfl
          · exact hnot (Or.inl Sym2.eq_swap)
          · exact hnot (Or.inr Sym2.eq_swap)
        exact ⟨s(⟨a, hau⟩, ⟨b, hbu⟩), ⟨ne_of_apply_ne Subtype.val hab.ne, Or.inl hab⟩, rfl⟩
      · exact ⟨s(vS, wS), ⟨ne_of_apply_ne Subtype.val hvw_ne, Or.inr rfl⟩, hvw_eq.symm⟩
  have hvw_in_M : s(v, w) ∈ edgeUnion M := by rw [hM_edge]; exact Or.inr rfl
  let r : Gplus.Walk v w := walk2 (le_addEdges G E huv.symm) (le_addEdges G E huw)
  have hr_path : r.IsPath := walk2_isPath (le_addEdges G E huv.symm) (le_addEdges G E huw) hvw_ne
  have hr_edge : r.toSubgraph.edgeSet = {s(u, v), s(u, w)} := by
    rw [walk2_edgeSet, Sym2.eq_swap]
  have hr_disj : Disjoint r.toSubgraph.edgeSet (edgeUnion M \ {s(v, w)}) := by
    rw [hr_edge, hM_edge, Set.disjoint_left]
    intro e he1 he2
    rcases he2 with ⟨h1 | h2, hne⟩
    · exact h1.2 he1
    · exact hne h2
  obtain ⟨M', hM'_len, hM'_pd, hM'_union, _⟩ :=
    replace_edge_in_list M hM_pd S hM_supp hvw_in_M r hr_path
      (by intro z hz hzv hzw; simp only [r, walk2, Walk.support_cons, Walk.support_nil,
            List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl
          · exact absurd rfl hzv
          · exact fun h => h rfl
          · exact absurd rfl hzw)
      hr_disj
  have hfinal_union : edgeUnion M' = G.edgeSet := by
    rw [hM'_union, hr_edge, hM_edge]
    ext e
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ((rfl | rfl) | ⟨⟨heG, _⟩ | rfl, hne⟩)
      · exact huv
      · exact huw
      · exact heG
      · exact absurd rfl hne
    · intro heG
      by_cases h1 : e = s(u, v) ∨ e = s(u, w)
      · exact Or.inl h1
      · right
        refine ⟨Or.inl ⟨heG, h1⟩, ?_⟩
        rintro rfl
        exact hvw_not heG
  obtain ⟨L, hL_dec, hL_len⟩ := cast_decomp_of_edgeUnion_eq M' hM'_pd hfinal_union
  refine ⟨L, hL_dec, ?_⟩
  have hcv : Fintype.card S + 1 = Fintype.card V := card_subtype_ne u
  omega

/-- **Claim 2 (`reduce_C2`)**: A cut-edge `uv` with both `G.degree u` and `G.degree v` even
is reducible! -/
private theorem reduce_C2 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hMax : ∀ x, G.degree x ≤ 5)
    (ih : SmallerFloor (Fintype.card V))
    (u v : V) (huv : G.Adj u v)
    (hu_ev : Even (G.degree u)) (hv_ev : Even (G.degree v))
    (hcut : ¬ (delEdges G {s(u, v)}).Connected) :
    IsFloorGood G := by
  classical
  let G0 := delEdges G {s(u, v)}
  have hG0_le : G0 ≤ G := delEdges_le G _
  -- Show `G0` has exactly two components: `Cu` (containing `u`) and `Cv` (containing `v`),
  -- because every vertex `x` has a `G`-walk to `u`; take a shortest/simple `G`-path from `x` to `u`:
  -- if it avoids `s(u, v)`, `G0.Reachable x u`; else it hits `v` before `s(v, u)`, so `G0.Reachable x v`!
  have hreach_uv : ∀ x : V, G0.Reachable x u ∨ G0.Reachable x v := by
    intro x
    obtain ⟨p, hp⟩ := (hConn x u).exists_isPath
    by_cases hmem : s(u, v) ∈ p.toSubgraph.edgeSet
    · obtain ⟨a', b', p₁, _, _, hor, _, _, _, _, hnot1, _, _, _, _⟩ := split_walk_at_edge p hp hmem
      have hG0_p1 : ∀ e ∈ p₁.edges, e ∈ G0.edgeSet := by
        intro e he
        rw [delEdges_edgeSet]
        refine ⟨p₁.toSubgraph.edgeSet_subset ((Walk.mem_edges_toSubgraph p₁).mpr he), ?_⟩
        rintro rfl
        exact hnot1 ((Walk.mem_edges_toSubgraph p₁).mpr he)
      have hr : G0.Reachable x a' := ⟨p₁.transfer G0 hG0_p1⟩
      rcases hor with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact Or.inl hr
      · exact Or.inr hr
    · have hG0_p : ∀ e ∈ p.edges, e ∈ G0.edgeSet := by
        intro e he
        rw [delEdges_edgeSet]
        refine ⟨p.toSubgraph.edgeSet_subset ((Walk.mem_edges_toSubgraph p).mpr he), ?_⟩
        rintro rfl
        exact hmem ((Walk.mem_edges_toSubgraph p).mpr he)
      exact Or.inl ⟨p.transfer G0 hG0_p⟩
  have hnot_reach : ¬ G0.Reachable u v := by
    intro huv_r
    apply hcut
    haveI : Nonempty V := ⟨u⟩
    refine ⟨fun x y => ?_⟩
    have hx : G0.Reachable x u := (hreach_uv x).elim id (fun h => h.trans huv_r.symm)
    have hy : G0.Reachable y u := (hreach_uv y).elim id (fun h => h.trans huv_r.symm)
    exact hx.trans hy.symm
  let S₁ : Set V := (G0.connectedComponentMk u).supp
  let S₂ : Set V := (G0.connectedComponentMk v).supp
  have huS₁ : u ∈ S₁ := rfl
  have hvS₂ : v ∈ S₂ := rfl
  have hdisjS : Disjoint S₁ S₂ := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    have h1 : G0.Reachable x u := ConnectedComponent.exact hx1
    have h2 : G0.Reachable x v := ConnectedComponent.exact hx2
    exact hnot_reach (h1.symm.trans h2)
  have hcoverS : ∀ x : V, x ∈ S₁ ∨ x ∈ S₂ := fun x =>
    (hreach_uv x).imp (fun h => ConnectedComponent.sound h) (fun h => ConnectedComponent.sound h)
  let G₁ := G0.induce S₁
  let G₂ := G0.induce S₂
  have hG₁_conn : G₁.Connected := connected_induce_component (G0.connectedComponentMk u)
  have hG₂_conn : G₂.Connected := connected_induce_component (G0.connectedComponentMk v)
  have hcard_sum : Fintype.card S₁ + Fintype.card S₂ = Fintype.card V := by
    have h1 : Fintype.card S₁ = (Finset.univ.filter (· ∈ S₁)).card :=
      Fintype.card_of_subtype _ (by simp)
    have h2 : Fintype.card S₂ = (Finset.univ.filter (· ∈ S₂)).card :=
      Fintype.card_of_subtype _ (by simp)
    rw [h1, h2, ← Finset.card_union_of_disjoint]
    · have hu : Finset.univ.filter (· ∈ S₁) ∪ Finset.univ.filter (· ∈ S₂) = Finset.univ := by
        ext x; simp [hcoverS x]
      rw [hu, Finset.card_univ]
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact Set.disjoint_left.mp hdisjS (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hx2).2
  have hcard1_pos : 0 < Fintype.card S₁ := Fintype.card_pos_iff.mpr ⟨⟨u, huS₁⟩⟩
  have hcard2_pos : 0 < Fintype.card S₂ := Fintype.card_pos_iff.mpr ⟨⟨v, hvS₂⟩⟩
  have hdeg_ind1 : ∀ x : S₁, G₁.degree x = G0.degree x.val := by
    intro x
    rw [← G₁.card_neighborFinset_eq_degree, ← G0.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun y _ => y.val) ?_ ?_ ?_
    · intro y hy; exact (mem_neighborFinset G0 x.val y.val).mpr ((mem_neighborFinset G₁ x y).mp hy)
    · intro y₁ _ y₂ _ h; exact Subtype.ext h
    · intro w hw
      have hxw : G0.Adj x.val w := (mem_neighborFinset G0 x.val w).mp hw
      have hwS₁ : w ∈ S₁ := by
        change G0.connectedComponentMk w = G0.connectedComponentMk u
        exact (ConnectedComponent.sound hxw.symm.reachable).trans x.property
      exact ⟨⟨w, hwS₁⟩, (mem_neighborFinset G₁ x _).mpr hxw, rfl⟩
  have hdeg_ind2 : ∀ x : S₂, G₂.degree x = G0.degree x.val := by
    intro x
    rw [← G₂.card_neighborFinset_eq_degree, ← G0.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun y _ => y.val) ?_ ?_ ?_
    · intro y hy; exact (mem_neighborFinset G0 x.val y.val).mpr ((mem_neighborFinset G₂ x y).mp hy)
    · intro y₁ _ y₂ _ h; exact Subtype.ext h
    · intro w hw
      have hxw : G0.Adj x.val w := (mem_neighborFinset G0 x.val w).mp hw
      have hwS₂ : w ∈ S₂ := by
        change G0.connectedComponentMk w = G0.connectedComponentMk v
        exact (ConnectedComponent.sound hxw.symm.reachable).trans x.property
      exact ⟨⟨w, hwS₂⟩, (mem_neighborFinset G₂ x _).mpr hxw, rfl⟩
  have hG₁_deg : ∀ x : S₁, G₁.degree x ≤ 5 := fun x => by
    rw [hdeg_ind1 x]
    have hd : G0.degree x.val + (if x.val = u ∨ x.val = v then 1 else 0) = G.degree x.val :=
      degree_delEdges_single G u v huv x.val
    have := hMax x.val; omega
  have hG₂_deg : ∀ x : S₂, G₂.degree x ≤ 5 := fun x => by
    rw [hdeg_ind2 x]
    have hd : G0.degree x.val + (if x.val = u ∨ x.val = v then 1 else 0) = G.degree x.val :=
      degree_delEdges_single G u v huv x.val
    have := hMax x.val; omega
  obtain ⟨L₁, hL₁_dec, hL₁_len⟩ := isGoodGraph_of_isFloorOrExc (ih S₁ G₁ (by omega) hG₁_conn hG₁_deg)
  obtain ⟨L₂, hL₂_dec, hL₂_len⟩ := isGoodGraph_of_isFloorOrExc (ih S₂ G₂ (by omega) hG₂_conn hG₂_deg)
  -- `u` has odd degree in `G₁` and `v` has odd degree in `G₂`!
  have hu_odd1 : Odd (G₁.degree ⟨u, huS₁⟩) := by
    rw [hdeg_ind1]; dsimp only
    have hd : G0.degree u + (if u = u ∨ u = v then 1 else 0) = G.degree u :=
      degree_delEdges_single G u v huv u
    simp only [true_or, ↓reduceIte] at hd
    rcases hu_ev with ⟨k, hk⟩
    have hpos : 0 < G.degree u := by
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨v, (mem_neighborFinset G u v).mpr huv⟩
    exact ⟨k - 1, by omega⟩
  have hv_odd2 : Odd (G₂.degree ⟨v, hvS₂⟩) := by
    rw [hdeg_ind2]; dsimp only
    have hd : G0.degree v + (if v = u ∨ v = v then 1 else 0) = G.degree v :=
      degree_delEdges_single G u v huv v
    simp only [or_true, ↓reduceIte] at hd
    rcases hv_ev with ⟨k, hk⟩
    have hpos : 0 < G.degree v := by
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨u, (mem_neighborFinset G v u).mpr huv.symm⟩
    exact ⟨k - 1, by omega⟩
  obtain ⟨M₁, hM₁_len, hM₁_pd, hM₁_union, hM₁_supp, hM₁_end⟩ :=
    lift_induced_decomp (H := G₁) (Gplus := G) (fun _ _ h => h.1) hL₁_dec
  obtain ⟨M₂, hM₂_len, hM₂_pd, hM₂_union, hM₂_supp, hM₂_end⟩ :=
    lift_induced_decomp (H := G₂) (Gplus := G) (fun _ _ h => h.1) hL₂_dec
  have hu_pos : 1 ≤ endCount M₁ u := by
    rw [hM₁_end ⟨u, huS₁⟩]; exact one_le_endCount_of_odd hL₁_dec hu_odd1
  have hv_pos : 1 ≤ endCount M₂ v := by
    rw [hM₂_end ⟨v, hvS₂⟩]; exact one_le_endCount_of_odd hL₂_dec hv_odd2
  obtain ⟨Pu, M₁', hPu_snd, hPu_supp, hM₁'_sub, hM₁'_len, hM₁'_pd, hPu_disj, hM₁_eq⟩ :=
    extract_piece_with_end M₁ hM₁_pd u hu_pos
  obtain ⟨Pv, M₂', hPv_snd, hPv_supp, hM₂'_sub, hM₂'_len, hM₂'_pd, hPv_disj, hM₂_eq⟩ :=
    extract_piece_with_end M₂ hM₂_pd v hv_pos
  have hPu_S₁ : ∀ z ∈ Pu.walk.support, z ∈ S₁ := fun z hz => by
    rcases hPu_supp z hz with ⟨Q, hQ, hzQ⟩; exact hM₁_supp Q hQ z hzQ
  have hPv_S₂ : ∀ z ∈ Pv.walk.support, z ∈ S₂ := fun z hz => by
    rcases hPv_supp z hz with ⟨Q, hQ, hzQ⟩; exact hM₂_supp Q hQ z hzQ
  -- Build merged path `P = Pu + uv + Pv.reverse`!
  let wu : G.Walk Pu.fst u := Pu.walk.copy rfl hPu_snd
  let wv : G.Walk v Pv.fst := Pv.walk.reverse.copy hPv_snd rfl
  have hwu_path : wu.IsPath := by simpa [wu] using Pu.isPath
  have hwv_path : wv.IsPath := by simpa [wv] using Pv.isPath.reverse
  have hwu_supp : wu.support = Pu.walk.support := Walk.support_copy _ _ _
  have hwv_supp : wv.support = Pv.walk.support.reverse := by simp [wv]
  have hstep_path : (Walk.cons huv wv).IsPath := by
    apply Walk.IsPath.cons hwv_path
    intro hm; rw [hwv_supp, List.mem_reverse] at hm
    exact Set.disjoint_left.mp hdisjS huS₁ (hPv_S₂ u hm)
  have hP_path : (wu.append (Walk.cons huv wv)).IsPath := by
    apply isPath_append_of_disjoint hwu_path hstep_path
    intro z hz1 hz2
    rw [hwu_supp] at hz1
    simp only [Walk.support_cons, List.tail_cons, hwv_supp, List.mem_reverse] at hz2
    exact Set.disjoint_left.mp hdisjS (hPu_S₁ z hz1) (hPv_S₂ z hz2)
  have hP_ne : Pu.fst ≠ Pv.fst := fun hEq =>
    Set.disjoint_left.mp hdisjS (hPu_S₁ Pu.fst (Walk.start_mem_support _))
      (hEq ▸ hPv_S₂ Pv.fst (Walk.start_mem_support _))
  let P : PathPiece G := ⟨Pu.fst, Pv.fst, wu.append (Walk.cons huv wv), hP_path, hP_ne⟩
  have hP_edge : P.walk.toSubgraph.edgeSet =
      insert s(u, v) (Pu.walk.toSubgraph.edgeSet ∪ Pv.walk.toSubgraph.edgeSet) := by
    ext e
    change e ∈ (wu.append (Walk.cons huv wv)).toSubgraph.edgeSet ↔ _
    simp only [Walk.mem_edges_toSubgraph, Walk.edges_append, Walk.edges_cons, List.mem_append,
      List.mem_cons, Set.mem_insert_iff, Set.mem_union, wu, wv, Walk.edges_copy, Walk.edges_reverse,
      List.mem_reverse]
    tauto
  have hM₁_edge : edgeUnion M₁ = {e | e ∈ G0.edgeSet ∧ ∀ x ∈ e, x ∈ S₁} := by
    rw [hM₁_union]
    ext e
    induction e using Sym2.ind with | _ a b =>
    simp only [Set.mem_image, Set.mem_ofPred_eq, SimpleGraph.mem_edgeSet, Sym2.mem_iff]
    constructor
    · rintro ⟨e₀, he₀, hEq⟩
      induction e₀ using Sym2.ind with | _ x y =>
      simp only [SimpleGraph.mem_edgeSet] at he₀
      simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hEq
      rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨he₀, fun z hz => hz.elim (fun h => h ▸ x.property) (fun h => h ▸ y.property)⟩
      · exact ⟨he₀.symm, fun z hz => hz.elim (fun h => h ▸ y.property) (fun h => h ▸ x.property)⟩
    · rintro ⟨hab, hall⟩
      exact ⟨s(⟨a, hall a (Or.inl rfl)⟩, ⟨b, hall b (Or.inr rfl)⟩), hab, rfl⟩
  have hM₂_edge : edgeUnion M₂ = {e | e ∈ G0.edgeSet ∧ ∀ x ∈ e, x ∈ S₂} := by
    rw [hM₂_union]
    ext e
    induction e using Sym2.ind with | _ a b =>
    simp only [Set.mem_image, Set.mem_ofPred_eq, SimpleGraph.mem_edgeSet, Sym2.mem_iff]
    constructor
    · rintro ⟨e₀, he₀, hEq⟩
      induction e₀ using Sym2.ind with | _ x y =>
      simp only [SimpleGraph.mem_edgeSet] at he₀
      simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hEq
      rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨he₀, fun z hz => hz.elim (fun h => h ▸ x.property) (fun h => h ▸ y.property)⟩
      · exact ⟨he₀.symm, fun z hz => hz.elim (fun h => h ▸ y.property) (fun h => h ▸ x.property)⟩
    · rintro ⟨hab, hall⟩
      exact ⟨s(⟨a, hall a (Or.inl rfl)⟩, ⟨b, hall b (Or.inr rfl)⟩), hab, rfl⟩
  have hdisj_M12 : Disjoint (edgeUnion M₁) (edgeUnion M₂) := by
    rw [hM₁_edge, hM₂_edge, Set.disjoint_left]
    intro e h1 h2
    induction e using Sym2.ind with | _ a b =>
    exact Set.disjoint_left.mp hdisjS (h1.2 a (Sym2.mem_mk_left a b)) (h2.2 a (Sym2.mem_mk_left a b))
  have huv_not_M1 : s(u, v) ∉ edgeUnion M₁ := by
    rw [hM₁_edge]; rintro ⟨h0, _⟩; exact h0.2 (Set.mem_singleton _)
  have huv_not_M2 : s(u, v) ∉ edgeUnion M₂ := by
    rw [hM₂_edge]; rintro ⟨h0, _⟩; exact h0.2 (Set.mem_singleton _)
  have hM12'_disj : Disjoint (edgeUnion M₁') (edgeUnion M₂') :=
    hdisj_M12.mono (by rw [hM₁_eq]; exact Set.subset_union_right) (by rw [hM₂_eq]; exact Set.subset_union_right)
  have hP_disj_rest : Disjoint P.walk.toSubgraph.edgeSet (edgeUnion (M₁' ++ M₂')) := by
    rw [hP_edge, edgeUnion_append, Set.disjoint_insert_left]
    refine ⟨?_, Disjoint.union_left
      (Disjoint.union_right hPu_disj (hdisj_M12.mono (by rw [hM₁_eq]; exact Set.subset_union_left)
        (by rw [hM₂_eq]; exact Set.subset_union_right)))
      (Disjoint.union_right (hdisj_M12.symm.mono (by rw [hM₂_eq]; exact Set.subset_union_left)
        (by rw [hM₁_eq]; exact Set.subset_union_right)) hPv_disj)⟩
    rintro (h1 | h2)
    · exact huv_not_M1 (by rw [hM₁_eq]; exact Or.inr h1)
    · exact huv_not_M2 (by rw [hM₂_eq]; exact Or.inr h2)
  refine ⟨P :: (M₁' ++ M₂'), ⟨pairwiseEdgeDisj_cons_of_disjoint
    (pairwiseEdgeDisj_append_of_disjoint hM₁'_pd hM₂'_pd hM12'_disj) hP_disj_rest, ?_⟩, ?_⟩
  · rw [edgeUnion_cons, edgeUnion_append, hP_edge]
    have hU : edgeUnion M₁ ∪ edgeUnion M₂ = G0.edgeSet := by
      rw [hM₁_edge, hM₂_edge]
      ext e
      induction e using Sym2.ind with | _ a b =>
      simp only [Set.mem_union, Set.mem_ofPred_eq, SimpleGraph.mem_edgeSet, Sym2.mem_iff]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hab
        rcases hcoverS a with ha1 | ha2
        · left
          refine ⟨hab, fun z hz => ?_⟩
          rcases hz with rfl | rfl
          · exact ha1
          · change G0.connectedComponentMk z = G0.connectedComponentMk u
            exact (ConnectedComponent.sound hab.symm.reachable).trans ha1
        · right
          refine ⟨hab, fun z hz => ?_⟩
          rcases hz with rfl | rfl
          · exact ha2
          · change G0.connectedComponentMk z = G0.connectedComponentMk v
            exact (ConnectedComponent.sound hab.symm.reachable).trans ha2
    have h1 : insert s(u, v) (Pu.walk.toSubgraph.edgeSet ∪ Pv.walk.toSubgraph.edgeSet) ∪
        (edgeUnion M₁' ∪ edgeUnion M₂') = insert s(u, v) (edgeUnion M₁ ∪ edgeUnion M₂) := by
      rw [hM₁_eq, hM₂_eq]; ext e; simp only [Set.mem_union, Set.mem_insert_iff]; tauto
    rw [h1, hU, delEdges_edgeSet, Set.insert_sdiff_singleton,
      Set.insert_eq_of_mem (show s(u, v) ∈ G.edgeSet from huv)]
  · simp only [List.length_cons, List.length_append]
    omega

/-- If `p : G.Walk a w` is a simple path containing an edge `s(a, b)` incident to its start `a`,
then `s(a, b)` must be the very first edge of `p`! -/
private lemma first_edge_of_path_at_start {V : Type*} {G : SimpleGraph V} {a b w : V}
    (p : G.Walk a w) (hp : p.IsPath) (he : s(a, b) ∈ p.toSubgraph.edgeSet) :
    ∃ (h : G.Adj a b) (p' : G.Walk b w),
      p = Walk.cons h p' ∧ p'.IsPath ∧ a ∉ p'.support ∧
      s(a, b) ∉ p'.toSubgraph.edgeSet ∧
      p.toSubgraph.edgeSet = insert s(a, b) p'.toSubgraph.edgeSet ∧
      (∀ z, z ∈ p'.support → z ∈ p.support) := by
  cases p with
  | nil => simp [Walk.mem_edges_toSubgraph] at he
  | @cons _ c _ h p' =>
    have hiff := (Walk.cons_isPath_iff h p').mp hp
    rw [Walk.mem_edges_toSubgraph, Walk.edges_cons, List.mem_cons] at he
    have hcb : c = b := by
      rcases he with hEq | hm
      · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hEq
        rcases hEq with ⟨_, h1⟩ | ⟨h1, _⟩
        · exact h1.symm
        · exact absurd h1 h.ne
      · exfalso; exact hiff.2 (Walk.fst_mem_support_of_mem_edges p' hm)
    subst hcb
    refine ⟨h, p', rfl, hiff.1, hiff.2, ?_, ?_, fun z hz => List.mem_cons_of_mem a hz⟩
    · rw [Walk.mem_edges_toSubgraph]; intro hm; exact hiff.2 (Walk.fst_mem_support_of_mem_edges p' hm)
    · ext e; simp [Walk.mem_edges_toSubgraph, Walk.edges_cons]

/-- Helper for `C₃`: exact edge set of `induceAdd G {z | z ≠ u ∧ z ≠ v} E` lifted to `V`. -/
private lemma edgeSet_induceAdd_ne2 {V : Type*} (G : SimpleGraph V) (u v : V)
    (E : Set (Sym2 V)) (hE_sub : ∀ e ∈ E, u ∉ e ∧ v ∉ e ∧ ¬ e.IsDiag) :
    Sym2.map (Subtype.val : {z : V // z ≠ u ∧ z ≠ v} → V) ''
      (induceAdd G {z : V | z ≠ u ∧ z ≠ v} E).edgeSet =
    {e ∈ G.edgeSet | u ∉ e ∧ v ∉ e} ∪ E := by
  ext e
  induction e using Sym2.ind with | _ a b =>
  simp only [Set.mem_image, Set.mem_union, Set.mem_ofPred_eq, SimpleGraph.mem_edgeSet,
    Sym2.mem_iff, not_or]
  constructor
  · rintro ⟨e₀, he₀, hEq⟩
    induction e₀ using Sym2.ind with | _ x y =>
    simp only [SimpleGraph.mem_edgeSet] at he₀
    simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hEq
    rcases he₀.2 with hG | hE'
    · left
      rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hG, ⟨x.property.1.symm, y.property.1.symm⟩, ⟨x.property.2.symm, y.property.2.symm⟩⟩
      · exact ⟨hG.symm, ⟨y.property.1.symm, x.property.1.symm⟩, ⟨y.property.2.symm, x.property.2.symm⟩⟩
    · right
      rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hE'
      · rwa [Sym2.eq_swap]
  · rintro (⟨hab, ⟨hua, hub⟩, ⟨hva, hvb⟩⟩ | heE)
    · exact ⟨s(⟨a, Ne.symm hua, Ne.symm hva⟩, ⟨b, Ne.symm hub, Ne.symm hvb⟩),
        ⟨ne_of_apply_ne Subtype.val hab.ne, Or.inl hab⟩, rfl⟩
    · have hprop := hE_sub s(a, b) heE
      simp only [Sym2.mem_iff, not_or, Sym2.isDiag_iff_proj_eq] at hprop
      exact ⟨s(⟨a, Ne.symm hprop.1.1, Ne.symm hprop.2.1.1⟩, ⟨b, Ne.symm hprop.1.2, Ne.symm hprop.2.1.2⟩),
        ⟨ne_of_apply_ne Subtype.val hprop.2.2, Or.inr heE⟩, rfl⟩

/-- Exact set of edges incident to `u` or `v` when `d(u) = d(v) = 4` with common neighbors `x, y`
and distinct other neighbors `u', v'`. -/
private lemma c3_incident_edges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v x y u' v' : V)
    (huv : G.Adj u v) (hdu : G.degree u = 4) (hdv : G.degree v = 4)
    (hux : G.Adj u x) (huy : G.Adj u y) (huu' : G.Adj u u')
    (hvx : G.Adj v x) (hvy : G.Adj v y) (hvv' : G.Adj v v')
    (hxy : x ≠ y) (hu'x : u' ≠ x) (hu'y : u' ≠ y) (hu'v : u' ≠ v)
    (hv'x : v' ≠ x) (hv'y : v' ≠ y) (hv'u : v' ≠ u) :
    (∀ z, G.Adj u z ↔ z = v ∨ z = x ∨ z = y ∨ z = u') ∧
    (∀ z, G.Adj v z ↔ z = u ∨ z = x ∨ z = y ∨ z = v') ∧
    {e ∈ G.edgeSet | u ∈ e ∨ v ∈ e} =
      {s(u, v), s(u, x), s(u, y), s(u, u'), s(v, x), s(v, y), s(v, v')} := by
  have hNu : ∀ z, G.Adj u z ↔ z = v ∨ z = x ∨ z = y ∨ z = u' := by
    let T : Finset V := {v, x, y, u'}
    have hTcard : T.card = 4 := by
      have hvx' : v ≠ x := hvx.ne
      have hvy' : v ≠ y := hvy.ne
      simp only [T]
      rw [Finset.card_insert_of_notMem (by simp [hvx', hvy', hu'v.symm]),
        Finset.card_insert_of_notMem (by simp [hxy, hu'x.symm]),
        Finset.card_pair hu'y.symm]
    have hsub : T ⊆ G.neighborFinset u := by
      intro z hz
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact (mem_neighborFinset G u _).mpr huv
      · exact (mem_neighborFinset G u _).mpr hux
      · exact (mem_neighborFinset G u _).mpr huy
      · exact (mem_neighborFinset G u _).mpr huu'
    have hEq : T = G.neighborFinset u :=
      Finset.eq_of_subset_of_card_le hsub (by rw [G.card_neighborFinset_eq_degree, hdu, hTcard])
    intro z; rw [← mem_neighborFinset, ← hEq]
    simp [T]
  have hNv : ∀ z, G.Adj v z ↔ z = u ∨ z = x ∨ z = y ∨ z = v' := by
    let T : Finset V := {u, x, y, v'}
    have hTcard : T.card = 4 := by
      have hux' : u ≠ x := hux.ne
      have huy' : u ≠ y := huy.ne
      simp only [T]
      rw [Finset.card_insert_of_notMem (by simp [hux', huy', hv'u.symm]),
        Finset.card_insert_of_notMem (by simp [hxy, hv'x.symm]),
        Finset.card_pair hv'y.symm]
    have hsub : T ⊆ G.neighborFinset v := by
      intro z hz
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact (mem_neighborFinset G v _).mpr huv.symm
      · exact (mem_neighborFinset G v _).mpr hvx
      · exact (mem_neighborFinset G v _).mpr hvy
      · exact (mem_neighborFinset G v _).mpr hvv'
    have hEq : T = G.neighborFinset v :=
      Finset.eq_of_subset_of_card_le hsub (by rw [G.card_neighborFinset_eq_degree, hdv, hTcard])
    intro z; rw [← mem_neighborFinset, ← hEq]
    simp [T]
  refine ⟨hNu, hNv, ?_⟩
  ext e
  induction e using Sym2.ind with | _ a b =>
  simp only [Set.mem_ofPred_eq, SimpleGraph.mem_edgeSet, Sym2.mem_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨hab, (rfl | rfl) | (rfl | rfl)⟩
    · rcases (hNu b).mp hab with rfl | rfl | rfl | rfl <;> simp
    · rcases (hNu a).mp hab.symm with rfl | rfl | rfl | rfl <;> simp [Sym2.eq_swap]
    · rcases (hNv b).mp hab with rfl | rfl | rfl | rfl <;> simp [Sym2.eq_swap]
    · rcases (hNv a).mp hab.symm with rfl | rfl | rfl | rfl <;> simp [Sym2.eq_swap]
  · rintro (h | h | h | h | h | h | h) <;>
    · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [huv, huv.symm, hux, hux.symm, huy, huy.symm, huu', huu'.symm,
          hvx, hvx.symm, hvy, hvy.symm, hvv', hvv'.symm]

/-- Helper for `C₃` Case 3: when `¬ G.Adj x u'` and `G - {u, v} + xu'` is connected. -/
private lemma reduce_C3_add_one {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hMax : ∀ z, G.degree z ≤ 5) (ih : SmallerFloor (Fintype.card V))
    (u v x y u' v' : V)
    (huv : G.Adj u v) (hdu : G.degree u = 4) (hdv : G.degree v = 4)
    (hux : G.Adj u x) (huy : G.Adj u y) (huu' : G.Adj u u')
    (hvx : G.Adj v x) (hvy : G.Adj v y) (hvv' : G.Adj v v')
    (hxy : x ≠ y) (hu'x : u' ≠ x) (hu'y : u' ≠ y) (hu'v : u' ≠ v)
    (hv'x : v' ≠ x) (hv'y : v' ≠ y) (hv'u : v' ≠ u) (hu'v' : u' ≠ v')
    (hnot_xu' : ¬ G.Adj x u')
    (hH_conn : (induceAdd G {z : V | z ≠ u ∧ z ≠ v} {s(x, u')}).Connected) :
    IsFloorGood G := by
  classical
  let S : Set V := {z : V | z ≠ u ∧ z ≠ v}
  let E : Set (Sym2 V) := {s(x, u')}
  let H : SimpleGraph S := induceAdd G S E
  have hinc := (c3_incident_edges G u v x y u' v' huv hdu hdv hux huy huu' hvx hvy hvv'
    hxy hu'x hu'y hu'v hv'x hv'y hv'u).2.2
  let xS : S := ⟨x, hux.ne.symm, hvx.ne.symm⟩
  let u'S : S := ⟨u', huu'.ne.symm, hu'v⟩
  have hH_deg : ∀ z : S, H.degree z ≤ 5 := by
    intro z
    by_cases hzx : z = xS
    · subst hzx
      have hle := degree_induce_add_le G H xS {u, v} {u'S}
        (by intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl
            · exact ⟨hux.symm, fun h => h.1 rfl⟩
            · exact ⟨hvx.symm, fun h => h.2 rfl⟩)
        (by intro w hw hnot; rcases hw.2 with h1 | h2; exact absurd h1 hnot
            simp only [E, Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
              Prod.swap_prod_mk] at h2
            rcases h2 with ⟨_, h⟩ | ⟨h, _⟩
            · exact Finset.mem_singleton.mpr (Subtype.ext h)
            · exact absurd h.symm hu'x)
      rw [Finset.card_pair huv.ne, Finset.card_singleton] at hle; have := hMax xS.val; omega
    · by_cases hzu' : z = u'S
      · subst hzu'
        have hle := degree_induce_add_le G H u'S {u} {xS}
          (by intro w hw; simp only [Finset.mem_singleton] at hw; subst hw
              exact ⟨huu'.symm, fun h => h.1 rfl⟩)
          (by intro w hw hnot; rcases hw.2 with h1 | h2; exact absurd h1 hnot
              simp only [E, Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
                Prod.swap_prod_mk] at h2
              rcases h2 with ⟨h, _⟩ | ⟨_, h⟩
              · exact absurd h hu'x
              · exact Finset.mem_singleton.mpr (Subtype.ext h))
        simp only [Finset.card_singleton] at hle; have := hMax u'S.val; omega
      · have hle := degree_induce_add_le G H z ∅ ∅ (by simp)
          (by intro w hw hnot; rcases hw.2 with h1 | h2; exact absurd h1 hnot
              simp only [E, Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
                Prod.swap_prod_mk] at h2
              rcases h2 with ⟨h, _⟩ | ⟨h, _⟩
              · exact absurd (Subtype.ext h) hzx
              · exact absurd (Subtype.ext h) hzu')
        simp only [Finset.card_empty, add_zero] at hle; have := hMax z.val; omega
  have hcard : Fintype.card S < Fintype.card V := by
    have hcv : Fintype.card S + 2 = Fintype.card V := card_subtype_ne2 huv.ne; omega
  by_cases hExc : IsExc5 H
  · -- `|S| ≥ 4` since `{xS, yS, u'S, v'S}` are 4 distinct vertices, so `|S| = 5` and `|E(H)| = 9`!
    let yS : S := ⟨y, huy.ne.symm, hvy.ne.symm⟩
    let v'S : S := ⟨v', hv'u, hvv'.ne.symm⟩
    have hS4 : 4 ≤ Fintype.card S := by
      have hcard4 : ({xS, yS, u'S, v'S} : Finset S).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [xS, yS, u'S, v'S, Subtype.ext_iff, hxy, hu'x.symm, hv'x.symm]),
            Finset.card_insert_of_notMem (by simp [yS, u'S, v'S, Subtype.ext_iff, hu'y.symm, hv'y.symm]),
            Finset.card_pair (by simp [u'S, v'S, Subtype.ext_iff, hu'v'])]
      rw [← hcard4]; exact Finset.card_le_univ _
    rw [isExc5_iff_card] at hExc
    rcases hExc with ⟨h3, _⟩ | ⟨hcard5, hge9⟩
    · omega
    · have hdy_H : H.degree yS ≤ 3 := by
        have hle := degree_induce_add_le G H yS {u, v} ∅
          (by intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl
              · exact ⟨huy.symm, fun h => h.1 rfl⟩
              · exact ⟨hvy.symm, fun h => h.2 rfl⟩)
          (by intro w hw hnot; rcases hw.2 with h1 | h2; exact absurd h1 hnot
              simp only [E, Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
                Prod.swap_prod_mk] at h2
              rcases h2 with ⟨h, _⟩ | ⟨h, _⟩
              · exact absurd h hxy.symm
              · exact absurd h hu'y.symm)
        rw [Finset.card_pair huv.ne, Finset.card_empty] at hle; have := hMax yS.val; omega
      have hH_e9 : H.edgeFinset.card = 9 := card_edges_eq_9_of_deg_le_3 H hcard5 hge9 hdy_H
      have hH_im : Sym2.map Subtype.val '' H.edgeSet = {e ∈ G.edgeSet | u ∉ e ∧ v ∉ e} ∪ E :=
        edgeSet_induceAdd_ne2 G u v E (by
          intro e he; rw [Set.mem_singleton_iff] at he; subst he
          simp [hux.ne, hvx.ne, huu'.ne, hu'v.symm, hu'x.symm])
      let Gplus := addEdges G E
      let r : Gplus.Walk x u' := walk3 (le_addEdges G E hvx.symm) (le_addEdges G E huv.symm) (le_addEdges G E huu')
      have hr_edge : r.toSubgraph.edgeSet = {s(x, v), s(v, u), s(u, u')} := walk3_edgeSet _ _ _
      let q : Gplus.Walk x v' := walk4 (le_addEdges G E hux.symm) (le_addEdges G E huy)
        (le_addEdges G E hvy.symm) (le_addEdges G E hvv')
      have hq_edge : q.toSubgraph.edgeSet = {s(x, u), s(u, y), s(y, v), s(v, v')} := walk4_edgeSet _ _ _ _
      refine card5_one_fake_finish G ih huv.ne hcard5 hnot_xu' H rfl hH_im hH_e9 hH_deg
        ⟨hux.ne.symm, hvx.ne.symm⟩ ⟨hv'u, hvv'.ne.symm⟩ ⟨huy.ne.symm, hvy.ne.symm⟩
        hv'x.symm hxy hv'y
        (fun d _ _ _ _ _ h => by
          simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
          rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hv'x h1; exact hu'v' h1.symm)
        r (walk3_isPath _ _ _ hux.ne.symm hu'x.symm hu'v.symm)
        (by intro z hz hzx hzu'
            simp only [r, walk3, walk2, Walk.support_cons, Walk.support_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hz
            rcases hz with rfl | rfl | rfl | rfl
            · exact absurd rfl hzx
            · exact fun h => h.2 rfl
            · exact fun h => h.1 rfl
            · exact absurd rfl hzu')
        (by intro e he; rw [hr_edge] at he; rcases he with rfl | rfl | rfl
            · exact ⟨hvx.symm, Or.inr (Sym2.mem_mk_right _ _)⟩
            · exact ⟨huv.symm, Or.inl (Sym2.mem_mk_right _ _)⟩
            · exact ⟨huu', Or.inl (Sym2.mem_mk_left _ _)⟩)
        q (walk4_isPath _ _ _ _ hxy hvx.ne.symm hv'x.symm huv.ne hv'u.symm hv'y.symm)
        (by intro z hz ⟨hzu, hzv⟩
            simp only [q, walk4, walk3, walk2, Walk.support_cons, Walk.support_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hz
            rcases hz with rfl | rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · exact absurd rfl hzu
            · exact Or.inr (Or.inr rfl)
            · exact absurd rfl hzv
            · exact Or.inr (Or.inl rfl))
        (by intro e he; rw [hq_edge] at he; rcases he with rfl | rfl | rfl | rfl
            · exact ⟨hux.symm, Or.inl (Sym2.mem_mk_right _ _)⟩
            · exact ⟨huy, Or.inl (Sym2.mem_mk_left _ _)⟩
            · exact ⟨hvy.symm, Or.inr (Sym2.mem_mk_right _ _)⟩
            · exact ⟨hvv', Or.inr (Sym2.mem_mk_left _ _)⟩)
        (by rw [hr_edge, hq_edge, Set.disjoint_left]; intro e h1 h2
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
            rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h | h <;>
            · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
              rcases h with ⟨h', h''⟩ | ⟨h', h''⟩
              all_goals first
                | exact huv.ne h' | exact huv.ne h'.symm | exact huv.ne h'' | exact huv.ne h''.symm
                | exact hxy h' | exact hxy h'.symm | exact hxy h'' | exact hxy h''.symm
                | exact hu'x h' | exact hu'x h'.symm | exact hu'x h'' | exact hu'x h''.symm
                | exact hu'y h' | exact hu'y h'.symm | exact hu'y h'' | exact hu'y h''.symm
                | exact hu'v h' | exact hu'v h'.symm | exact hu'v h'' | exact hu'v h''.symm
                | exact hv'x h' | exact hv'x h'.symm | exact hv'x h'' | exact hv'x h''.symm
                | exact hv'y h' | exact hv'y h'.symm | exact hv'y h'' | exact hv'y h''.symm
                | exact hv'u h' | exact hv'u h'.symm | exact hv'u h'' | exact hv'u h''.symm
                | exact hu'v' h' | exact hu'v' h'.symm | exact hu'v' h'' | exact hu'v' h''.symm
                | exact hux.ne h' | exact hux.ne h'.symm | exact hux.ne h'' | exact hux.ne h''.symm
                | exact huy.ne h' | exact huy.ne h'.symm | exact huy.ne h'' | exact huy.ne h''.symm
                | exact hvx.ne h' | exact hvx.ne h'.symm | exact hvx.ne h'' | exact hvx.ne h''.symm
                | exact hvy.ne h' | exact hvy.ne h'.symm | exact hvy.ne h'' | exact hvy.ne h''.symm
                | exact huu'.ne h' | exact huu'.ne h'.symm | exact huu'.ne h'' | exact huu'.ne h''.symm
                | exact hvv'.ne h' | exact hvv'.ne h'.symm | exact hvv'.ne h'' | exact hvv'.ne h''.symm)
        (by intro e heG huv_e
            have he7 : e ∈ ({s(u, v), s(u, x), s(u, y), s(u, u'), s(v, x), s(v, y), s(v, v')} : Set (Sym2 V)) :=
              hinc ▸ ⟨heG, huv_e⟩
            rw [hr_edge, hq_edge]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he7 ⊢
            rcases he7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact Or.inl (Or.inr (Or.inl Sym2.eq_swap))
            · exact Or.inr (Or.inl Sym2.eq_swap)
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inl (Or.inr (Or.inr rfl))
            · exact Or.inl (Or.inl Sym2.eq_swap)
            · exact Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  obtain ⟨Lh, hLh_dec, hLh_len⟩ := isFloorGood_of_isFloorOrExc (ih S H hcard hH_conn hH_deg) hExc
  let Gplus := addEdges G E
  obtain ⟨M, hM_len, hM_pd, hM_union, hM_supp, _⟩ :=
    lift_induced_decomp (induceAdd_map_addEdges G S E) hLh_dec
  have hM_edge : edgeUnion M = {e ∈ G.edgeSet | u ∉ e ∧ v ∉ e} ∪ E := by
    rw [hM_union]
    exact edgeSet_induceAdd_ne2 G u v E (by
      intro e he; rw [Set.mem_singleton_iff] at he; subst he
      simp [hux.ne, hvx.ne, huu'.ne, hu'v.symm, hu'x.symm])
  have hxu'_in_M : s(x, u') ∈ edgeUnion M := by rw [hM_edge]; exact Or.inr rfl
  let r : Gplus.Walk x u' := walk3 (le_addEdges G E hvx.symm) (le_addEdges G E huv.symm) (le_addEdges G E huu')
  have hr_path : r.IsPath := walk3_isPath _ _ _ hux.ne.symm hu'x.symm hu'v.symm
  have hr_edge : r.toSubgraph.edgeSet = {s(x, v), s(v, u), s(u, u')} := walk3_edgeSet _ _ _
  have hr_disj : Disjoint r.toSubgraph.edgeSet (edgeUnion M \ {s(x, u')}) := by
    rw [hr_edge, hM_edge, Set.disjoint_left]
    intro e he1 he2
    rcases he2 with ⟨⟨_, hnu, hnv⟩ | hE', hne⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he1
      rcases he1 with rfl | rfl | rfl
      · exact hnv (Sym2.mem_mk_right _ _)
      · exact hnv (Sym2.mem_mk_left _ _)
      · exact hnu (Sym2.mem_mk_left _ _)
    · exact hne hE'
  obtain ⟨M₁, hM₁_len, hM₁_pd, hM₁_union, _⟩ :=
    replace_edge_in_list M hM_pd S hM_supp hxu'_in_M r hr_path
      (by intro z hz hzx hzu'
          simp only [r, walk3, walk2, Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl | rfl
          · exact absurd rfl hzx
          · exact fun h => h.2 rfl
          · exact fun h => h.1 rfl
          · exact absurd rfl hzu')
      hr_disj
  let q : Gplus.Walk x v' := walk4 (le_addEdges G E hux.symm) (le_addEdges G E huy)
    (le_addEdges G E hvy.symm) (le_addEdges G E hvv')
  have hq_path : q.IsPath := walk4_isPath _ _ _ _ hxy hvx.ne.symm hv'x.symm huv.ne hv'u.symm hv'y.symm
  have hq_edge : q.toSubgraph.edgeSet = {s(x, u), s(u, y), s(y, v), s(v, v')} := walk4_edgeSet _ _ _ _
  let Q : PathPiece Gplus := ⟨x, v', q, hq_path, hv'x.symm⟩
  have hq_disj : Disjoint Q.walk.toSubgraph.edgeSet (edgeUnion M₁) := by
    change Disjoint q.toSubgraph.edgeSet (edgeUnion M₁)
    rw [hq_edge, hM₁_union, hr_edge, hM_edge, Set.disjoint_left]
    intro e heq heM
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at heq
    rcases heM with heR | ⟨⟨_, hnu, hnv⟩ | hE', hne⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at heR
      rcases heq with rfl | rfl | rfl | rfl <;> rcases heR with h | h | h <;>
      · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        all_goals first
                        | exact huv.ne h1 | exact huv.ne.symm h1 | exact huv.ne h2 | exact huv.ne.symm h2
                        | exact hxy h1 | exact hxy.symm h1 | exact hxy h2 | exact hxy.symm h2
                        | exact hu'x h1.symm | exact hu'x h2.symm | exact hu'y h1.symm | exact hu'y h2.symm
                        | exact hu'v h1.symm | exact hu'v h2.symm | exact hu'v' h1 | exact hu'v' h2
                        | exact hu'v'.symm h1 | exact hu'v'.symm h2
                        | exact hv'x h1 | exact hv'x h1.symm | exact hv'x h2 | exact hv'x h2.symm
                        | exact hv'y h1 | exact hv'y h1.symm | exact hv'y h2 | exact hv'y h2.symm
                        | exact hv'u h1 | exact hv'u h1.symm | exact hv'u h2 | exact hv'u h2.symm
                        | exact hu'x h1 | exact hu'x h2 | exact hu'y h1 | exact hu'y h2
                        | exact hu'v h1 | exact hu'v h2
                        | exact hux.ne h1 | exact hux.ne.symm h1 | exact hux.ne h2 | exact hux.ne.symm h2
                        | exact huy.ne h1 | exact huy.ne.symm h1 | exact huy.ne h2 | exact huy.ne.symm h2
                        | exact hvx.ne h1 | exact hvx.ne.symm h1 | exact hvx.ne h2 | exact hvx.ne.symm h2
                        | exact hvy.ne h1 | exact hvy.ne.symm h1 | exact hvy.ne h2 | exact hvy.ne.symm h2
                        | exact huu'.ne h1 | exact huu'.ne.symm h1 | exact huu'.ne h2 | exact huu'.ne.symm h2
                        | exact hvv'.ne h1 | exact hvv'.ne.symm h1 | exact hvv'.ne h2 | exact hvv'.ne.symm h2
    · rcases heq with rfl | rfl | rfl | rfl
      · exact hnu (Sym2.mem_mk_right _ _)
      · exact hnu (Sym2.mem_mk_left _ _)
      · exact hnv (Sym2.mem_mk_right _ _)
      · exact hnv (Sym2.mem_mk_left _ _)
    · exact hne hE'
  have hfinal_pd : PairwiseEdgeDisj (Q :: M₁) := pairwiseEdgeDisj_cons_of_disjoint hM₁_pd hq_disj
  have hfinal_union : edgeUnion (Q :: M₁) = G.edgeSet := by
    rw [edgeUnion_cons]
    change q.toSubgraph.edgeSet ∪ edgeUnion M₁ = G.edgeSet
    rw [hq_edge, hM₁_union, hr_edge, hM_edge]
    ext e
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ((rfl | rfl | rfl | rfl) | (rfl | rfl | rfl) | ⟨⟨heG, _⟩ | rfl, hne⟩)
      · exact hux.symm
      · exact huy
      · exact hvy.symm
      · exact hvv'
      · exact hvx.symm
      · exact huv.symm
      · exact huu'
      · exact heG
      · exact absurd rfl hne
    · intro heG
      by_cases huv_e : u ∈ e ∨ v ∈ e
      · have hm : e ∈ {e ∈ G.edgeSet | u ∈ e ∨ v ∈ e} := ⟨heG, huv_e⟩
        rw [hinc] at hm
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inl (Or.inr (Or.inl Sym2.eq_swap)))
        · exact Or.inl (Or.inl Sym2.eq_swap)
        · exact Or.inl (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inl (Or.inr (Or.inr rfl)))
        · exact Or.inr (Or.inl (Or.inl Sym2.eq_swap))
        · exact Or.inl (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
        · exact Or.inl (Or.inr (Or.inr (Or.inr rfl)))
      · push Not at huv_e
        refine Or.inr (Or.inr ⟨Or.inl ⟨heG, huv_e⟩, ?_⟩)
        rintro rfl; exact hnot_xu' heG
  obtain ⟨L, hL_dec, hL_len⟩ := cast_decomp_of_edgeUnion_eq (Q :: M₁) hfinal_pd hfinal_union
  refine ⟨L, hL_dec, ?_⟩
  have hcv : Fintype.card S + 2 = Fintype.card V := card_subtype_ne2 huv.ne
  simp only [List.length_cons] at hL_len
  omega

/-- Helper for `C₃` Case 1b: builds `H₂ = G - {u, v} + u'y + v'x + xy` and invokes `ih`. -/
private lemma c3_disc_H2_decomp {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hMax : ∀ z, G.degree z ≤ 5) (ih : SmallerFloor (Fintype.card V))
    (u v x y u' v' : V)
    (huv : G.Adj u v) (hdu : G.degree u = 4) (hdv : G.degree v = 4)
    (hux : G.Adj u x) (huy : G.Adj u y) (huu' : G.Adj u u')
    (hvx : G.Adj v x) (hvy : G.Adj v y) (hvv' : G.Adj v v')
    (hxy : x ≠ y) (hu'x : u' ≠ x) (hu'y : u' ≠ y) (hu'v : u' ≠ v)
    (hv'x : v' ≠ x) (hv'y : v' ≠ y) (hv'u : v' ≠ u) (hu'v' : u' ≠ v')
    (hH₁_conn : ¬ (induceAdd G {z : V | z ≠ u ∧ z ≠ v} {s(u', y), s(v', x)}).Connected) :
    ¬ G.Adj x y ∧
    ∃ Lh : List (PathPiece (induceAdd G {z : V | z ≠ u ∧ z ≠ v} {s(u', y), s(v', x), s(x, y)})),
      IsPathListDecomp _ Lh ∧ 2 * Lh.length ≤ Fintype.card {z : V // z ≠ u ∧ z ≠ v} := by
  classical
  let S : Set V := {z : V | z ≠ u ∧ z ≠ v}
  have ⟨hNu, hNv, _⟩ := c3_incident_edges G u v x y u' v' huv hdu hdv hux huy huu' hvx hvy hvv'
    hxy hu'x hu'y hu'v hv'x hv'y hv'u
  let xS : S := ⟨x, hux.ne.symm, hvx.ne.symm⟩
  let yS : S := ⟨y, huy.ne.symm, hvy.ne.symm⟩
  let u'S : S := ⟨u', huu'.ne.symm, hu'v⟩
  let v'S : S := ⟨v', hv'u, hvv'.ne.symm⟩
  let E₁ : Set (Sym2 V) := {s(u', y), s(v', x)}
  let H₁ : SimpleGraph S := induceAdd G S E₁
  have hcard : Fintype.card S < Fintype.card V := by
    have hcv : Fintype.card S + 2 = Fintype.card V := card_subtype_ne2 huv.ne; omega
  have hnot_xy : ¬ G.Adj x y := by
    intro hxy_adj
    apply hH₁_conn
    apply connected_of_anchors hConn (H := H₁) (fun _ _ h => ⟨ne_of_apply_ne Subtype.val h.ne, Or.inl h⟩)
      (B := {xS, yS, u'S, v'S}) ⟨xS, Or.inl rfl⟩
    · have h1 : H₁.Adj xS yS := ⟨ne_of_apply_ne Subtype.val hxy, Or.inl hxy_adj⟩
      have h2 : H₁.Adj u'S yS := ⟨ne_of_apply_ne Subtype.val hu'y, Or.inr (Or.inl rfl)⟩
      have h3 : H₁.Adj v'S xS := ⟨ne_of_apply_ne Subtype.val hv'x, Or.inr (Or.inr rfl)⟩
      have hto : ∀ b ∈ ({xS, yS, u'S, v'S} : Set S), H₁.Reachable b xS := by
        intro b hb
        rcases hb with rfl | rfl | rfl | rfl
        · exact SimpleGraph.Reachable.rfl
        · exact h1.symm.reachable
        · exact h2.reachable.trans h1.symm.reachable
        · exact h3.reachable
      intro b₁ hb₁ b₂ hb₂; exact (hto b₁ hb₁).trans (hto b₂ hb₂).symm
    · intro z w hw hzw
      have hwuv : w = u ∨ w = v := by by_contra h; push Not at h; exact hw h
      rcases hwuv with rfl | rfl
      · rcases (hNu z.val).mp hzw.symm with h | h | h | h
        · exact absurd h z.property.2
        · exact Or.inl (Subtype.ext h)
        · exact Or.inr (Or.inl (Subtype.ext h))
        · exact Or.inr (Or.inr (Or.inl (Subtype.ext h)))
      · rcases (hNv z.val).mp hzw.symm with h | h | h | h
        · exact absurd h z.property.1
        · exact Or.inl (Subtype.ext h)
        · exact Or.inr (Or.inl (Subtype.ext h))
        · exact Or.inr (Or.inr (Or.inr (Subtype.ext h)))
  let E₂ : Set (Sym2 V) := {s(u', y), s(v', x), s(x, y)}
  let H₂ : SimpleGraph S := induceAdd G S E₂
  have hH₂_conn : H₂.Connected := by
    apply connected_of_anchors hConn (H := H₂) (fun _ _ h => ⟨ne_of_apply_ne Subtype.val h.ne, Or.inl h⟩)
      (B := {xS, yS, u'S, v'S}) ⟨xS, Or.inl rfl⟩
    · have h1 : H₂.Adj xS yS := ⟨ne_of_apply_ne Subtype.val hxy, Or.inr (Or.inr (Or.inr rfl))⟩
      have h2 : H₂.Adj u'S yS := ⟨ne_of_apply_ne Subtype.val hu'y, Or.inr (Or.inl rfl)⟩
      have h3 : H₂.Adj v'S xS := ⟨ne_of_apply_ne Subtype.val hv'x, Or.inr (Or.inr (Or.inl rfl))⟩
      have hto : ∀ b ∈ ({xS, yS, u'S, v'S} : Set S), H₂.Reachable b xS := by
        intro b hb
        rcases hb with rfl | rfl | rfl | rfl
        · exact SimpleGraph.Reachable.rfl
        · exact h1.symm.reachable
        · exact h2.reachable.trans h1.symm.reachable
        · exact h3.reachable
      intro b₁ hb₁ b₂ hb₂; exact (hto b₁ hb₁).trans (hto b₂ hb₂).symm
    · intro z w hw hzw
      have hwuv : w = u ∨ w = v := by by_contra h; push Not at h; exact hw h
      rcases hwuv with rfl | rfl
      · rcases (hNu z.val).mp hzw.symm with h | h | h | h
        · exact absurd h z.property.2
        · exact Or.inl (Subtype.ext h)
        · exact Or.inr (Or.inl (Subtype.ext h))
        · exact Or.inr (Or.inr (Or.inl (Subtype.ext h)))
      · rcases (hNv z.val).mp hzw.symm with h | h | h | h
        · exact absurd h z.property.1
        · exact Or.inl (Subtype.ext h)
        · exact Or.inr (Or.inl (Subtype.ext h))
        · exact Or.inr (Or.inr (Or.inr (Subtype.ext h)))
  have hH₂_deg : ∀ z : S, H₂.degree z ≤ 5 := by
    intro z
    by_cases hzx : z = xS
    · subst hzx
      have hle := degree_induce_add_le G H₂ xS {u, v} {v'S, yS}
        (by intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl; exact ⟨hux.symm, fun h => h.1 rfl⟩; exact ⟨hvx.symm, fun h => h.2 rfl⟩)
        (by intro w hw hnot; rcases hw.2 with h1 | h2; exact absurd h1 hnot
            simp only [E₂, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff',
              Prod.mk.injEq, Prod.swap_prod_mk] at h2
            rcases h2 with (⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨_, h⟩) | (⟨_, h⟩ | ⟨h, _⟩)
            · exact absurd h.symm hu'x
            · exact absurd h hxy
            · exact absurd h.symm hv'x
            · exact Finset.mem_insert_self v'S {yS} |> fun hm => (Subtype.ext h : w = v'S) ▸ hm
            · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Subtype.ext h : w = yS))
            · exact absurd h hxy)
      rw [Finset.card_pair huv.ne, Finset.card_pair (ne_of_apply_ne Subtype.val hv'y)] at hle
      have := hMax xS.val; omega
    · by_cases hzy : z = yS
      · subst hzy
        have hle := degree_induce_add_le G H₂ yS {u, v} {u'S, xS}
          (by intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl; exact ⟨huy.symm, fun h => h.1 rfl⟩; exact ⟨hvy.symm, fun h => h.2 rfl⟩)
          (by intro w hw hnot; rcases hw.2 with h1 | h2; exact absurd h1 hnot
              simp only [E₂, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff',
                Prod.mk.injEq, Prod.swap_prod_mk] at h2
              rcases h2 with (⟨h, _⟩ | ⟨_, h⟩) | (⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨_, h⟩)
              · exact absurd h.symm hu'y
              · exact Finset.mem_insert_self u'S {xS} |> fun hm => (Subtype.ext h : w = u'S) ▸ hm
              · exact absurd h.symm hv'y
              · exact absurd h hxy.symm
              · exact absurd h hxy.symm
              · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Subtype.ext h : w = xS)))
        rw [Finset.card_pair huv.ne, Finset.card_pair (ne_of_apply_ne Subtype.val hu'x)] at hle
        have := hMax yS.val; omega
      · by_cases hzu' : z = u'S
        · subst hzu'
          have hle := degree_induce_add_le G H₂ u'S {u} {yS}
            (by intro w hw; simp only [Finset.mem_singleton] at hw; subst hw; exact ⟨huu'.symm, fun h => h.1 rfl⟩)
            (by intro w hw hnot; rcases hw.2 with h1 | h2; exact absurd h1 hnot
                simp only [E₂, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff',
                  Prod.mk.injEq, Prod.swap_prod_mk] at h2
                rcases h2 with (⟨_, h⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩)
                · exact Finset.mem_singleton.mpr (Subtype.ext h)
                · exact absurd h hu'y
                · exact absurd h hu'v'
                · exact absurd h hu'x
                · exact absurd h hu'x
                · exact absurd h hu'y)
          simp only [Finset.card_singleton] at hle; have := hMax u'S.val; omega
        · by_cases hzv' : z = v'S
          · subst hzv'
            have hle := degree_induce_add_le G H₂ v'S {v} {xS}
              (by intro w hw; simp only [Finset.mem_singleton] at hw; subst hw; exact ⟨hvv'.symm, fun h => h.2 rfl⟩)
              (by intro w hw hnot; rcases hw.2 with h1 | h2; exact absurd h1 hnot
                  simp only [E₂, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff',
                    Prod.mk.injEq, Prod.swap_prod_mk] at h2
                  rcases h2 with (⟨h, _⟩ | ⟨h, _⟩) | (⟨_, h⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩)
                  · exact absurd h hu'v'.symm
                  · exact absurd h hv'y
                  · exact Finset.mem_singleton.mpr (Subtype.ext h)
                  · exact absurd h hv'x
                  · exact absurd h hv'x
                  · exact absurd h hv'y)
            simp only [Finset.card_singleton] at hle; have := hMax v'S.val; omega
          · have hle := degree_induce_add_le G H₂ z ∅ ∅ (by simp)
              (by intro w hw hnot; rcases hw.2 with h1 | h2; exact absurd h1 hnot
                  simp only [E₂, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff',
                    Prod.mk.injEq, Prod.swap_prod_mk] at h2
                  rcases h2 with (⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩)
                  · exact absurd (Subtype.ext h) hzu'
                  · exact absurd (Subtype.ext h) hzy
                  · exact absurd (Subtype.ext h) hzv'
                  · exact absurd (Subtype.ext h) hzx
                  · exact absurd (Subtype.ext h) hzx
                  · exact absurd (Subtype.ext h) hzy)
            simp only [Finset.card_empty, add_zero] at hle; have := hMax z.val; omega
  have hH2_not_exc : ¬ IsExc5 H₂ := by
    have hxy_H2 : H₂.Adj xS yS := ⟨ne_of_apply_ne Subtype.val hxy, Or.inr (Or.inr (Or.inr rfl))⟩
    have hdel_le : delEdges H₂ {s(xS, yS)} ≤ H₁ := by
      intro a b ⟨hab, hne⟩
      refine ⟨hab.1, ?_⟩
      rcases hab.2 with hG | (h1 | h2 | h3)
      · exact Or.inl hG
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h2)
      · exfalso; apply hne
        exact sym2_map_injective Subtype.val_injective (by simpa [Sym2.map_mk] using h3)
    have hcut : ¬ (delEdges H₂ {s(xS, yS)}).Connected := by
      intro hconn
      apply hH₁_conn
      have : Nonempty S := ⟨xS⟩
      exact ⟨fun a b => by obtain ⟨p⟩ := hconn a b; exact ⟨p.map (homLe hdel_le)⟩⟩
    exact not_isExc5_of_cut_edge H₂ hxy_H2 hcut
  obtain ⟨Lh, hLh_dec, hLh_len⟩ := isFloorGood_of_isFloorOrExc (ih S H₂ hcard hH₂_conn hH₂_deg) hH2_not_exc
  exact ⟨hnot_xy, Lh, hLh_dec, hLh_len⟩

/-- Helper for `C₃` Case 1b when `s(v', x) ∉ p₁`. -/
private lemma c3_disc_vxp1 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v x y u' v' : V)
    (huv : G.Adj u v) (hux : G.Adj u x) (huy : G.Adj u y) (huu' : G.Adj u u')
    (hvx : G.Adj v x) (hvy : G.Adj v y) (hvv' : G.Adj v v')
    (hxy : x ≠ y) (hu'x : u' ≠ x) (hu'y : u' ≠ y) (hu'v : u' ≠ v)
    (hv'x : v' ≠ x) (hv'y : v' ≠ y) (hv'u : v' ≠ u) (hu'v' : u' ≠ v')
    (hnot_u'y : ¬ G.Adj u' y) (hnot_v'x : ¬ G.Adj v' x) (hnot_xy : ¬ G.Adj x y)
    (M : List (PathPiece (addEdges G {s(u', y), s(v', x), s(x, y)})))
    (Pxy : PathPiece (addEdges G {s(u', y), s(v', x), s(x, y)}))
    (Mrest : List (PathPiece (addEdges G {s(u', y), s(v', x), s(x, y)})))
    (hM_edge : edgeUnion M = {e ∈ G.edgeSet | u ∉ e ∧ v ∉ e} ∪ {s(u', y), s(v', x), s(x, y)})
    (hxy_in_P : s(x, y) ∈ Pxy.walk.toSubgraph.edgeSet)
    (hM_split_len : M.length = Mrest.length + 1)
    (hMrest_pd : PairwiseEdgeDisj Mrest)
    (hP_disj : Disjoint Pxy.walk.toSubgraph.edgeSet (edgeUnion Mrest))
    (hM_split_union : edgeUnion M = Pxy.walk.toSubgraph.edgeSet ∪ edgeUnion Mrest)
    (hP_supp : ∀ z ∈ Pxy.walk.support, z ∈ ({z : V | z ≠ u ∧ z ≠ v} : Set V))
    (hMrest_supp : ∀ Q ∈ Mrest, ∀ z ∈ Q.walk.support, z ∈ ({z : V | z ≠ u ∧ z ≠ v} : Set V))
    {s₁ s₂ : V}
    (p₁ : (addEdges G {s(u', y), s(v', x), s(x, y)}).Walk s₁ x)
    (p₂ : (addEdges G {s(u', y), s(v', x), s(x, y)}).Walk y s₂)
    (hp1 : p₁.IsPath) (hp2 : p₂.IsPath)
    (hp_ed : Disjoint p₁.toSubgraph.edgeSet p₂.toSubgraph.edgeSet)
    (hxy_n1 : s(x, y) ∉ p₁.toSubgraph.edgeSet) (hxy_n2 : s(x, y) ∉ p₂.toSubgraph.edgeSet)
    (hP_ed : Pxy.walk.toSubgraph.edgeSet = insert s(x, y) (p₁.toSubgraph.edgeSet ∪ p₂.toSubgraph.edgeSet))
    (hp1_S : ∀ z ∈ p₁.support, z ∈ ({z : V | z ≠ u ∧ z ≠ v} : Set V))
    (hp2_S : ∀ z ∈ p₂.support, z ∈ ({z : V | z ≠ u ∧ z ≠ v} : Set V))
    (hx_not_p2 : x ∉ p₂.support)
    (hy_not_p1 : y ∉ p₁.support)
    (hv'x_not_p2 : s(v', x) ∉ p₂.toSubgraph.edgeSet)
    (hu'y_not_p1 : s(u', y) ∉ p₁.toSubgraph.edgeSet)
    (hE₂_ne : s(u', y) ≠ s(v', x) ∧ s(u', y) ≠ s(x, y) ∧ s(v', x) ≠ s(x, y))
    (hsub_helper : ∀ (L_out : List (PathPiece (addEdges G {s(u', y), s(v', x), s(x, y)}))),
        L_out.length ≤ M.length + 1 → PairwiseEdgeDisj L_out →
        edgeUnion L_out =
          {s(u, v), s(u, x), s(u, y), s(u, u'), s(v, x), s(v, y), s(v, v')} ∪
          {e ∈ G.edgeSet | u ∉ e ∧ v ∉ e} →
        IsFloorGood G)
    (hnot_in_rest : ∀ e, e ∈ ({s(u, v), s(u, x), s(u, y), s(u, u'), s(v, x), s(v, y), s(v, v')} : Set (Sym2 V)) →
        e ∉ edgeUnion M)
    (hvx_p1 : s(v', x) ∈ p₁.toSubgraph.edgeSet) :
    IsFloorGood G := by
  let S : Set V := {z : V | z ≠ u ∧ z ≠ v}
  let E₂ : Set (Sym2 V) := {s(u', y), s(v', x), s(x, y)}
  let Gplus := addEdges G E₂
  by_cases huy_p2 : s(u', y) ∈ p₂.toSubgraph.edgeSet
  · -- Case (true, true): BOTH `s(v', x) ∈ p₁` AND `s(u', y) ∈ p₂`!
    let r_vx : Gplus.Walk v' x := walk2 (le_addEdges G E₂ hvv'.symm) (le_addEdges G E₂ hvx)
    obtain ⟨p₁', hp1'_path, hp1'_edge, hp1'_supp⟩ :=
      replace_edge_in_walk p₁ hp1 hvx_p1 r_vx (walk2_isPath _ _ hv'x)
        (by intro z hz hzv' hzx
            simp only [r_vx, walk2, Walk.support_cons, Walk.support_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hz
            rcases hz with rfl | rfl | rfl
            · exact absurd rfl hzv'
            · exact fun hm => (hp1_S z hm).2 rfl
            · exact absurd rfl hzx)
    let tail1 : Gplus.Walk x y := walk2 (le_addEdges G E₂ hux.symm) (le_addEdges G E₂ huy)
    have htail1_path : tail1.IsPath := walk2_isPath _ _ hxy
    have hdisj_t1 : p₁'.support.Disjoint tail1.support.tail := by
      intro z hz1 hzt
      simp only [tail1, walk2, Walk.support_cons, Walk.support_nil, List.tail_cons,
        List.mem_cons, List.not_mem_nil, or_false] at hzt
      rcases hp1'_supp z hz1 with hz_p1 | hz_rvx
      · rcases hzt with rfl | rfl
        · exact (hp1_S z hz_p1).1 rfl
        · exact hy_not_p1 hz_p1
      · simp only [r_vx, walk2, Walk.support_cons, Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hz_rvx
        rcases hzt with rfl | rfl <;> rcases hz_rvx with rfl | rfl | rfl
        · exact hv'u rfl
        · exact huv.ne.symm rfl
        · exact hux.ne.symm rfl
        · exact hv'y rfl
        · exact hvy.ne rfl
        · exact hxy rfl
    have hq1_ne : s₁ ≠ y := fun h => hy_not_p1 (h ▸ Walk.start_mem_support p₁)
    let Q₁ : PathPiece Gplus := ⟨s₁, y, p₁'.append tail1, isPath_append_of_disjoint hp1'_path htail1_path hdisj_t1, hq1_ne⟩
    have hQ1_edge : Q₁.walk.toSubgraph.edgeSet =
        {s(v', v), s(v, x), s(x, u), s(u, y)} ∪ (p₁.toSubgraph.edgeSet \ {s(v', x)}) := by
      change (p₁'.append tail1).toSubgraph.edgeSet = _
      ext e
      simp only [Walk.mem_edges_toSubgraph, Walk.edges_append, List.mem_append]
      rw [← Walk.mem_edges_toSubgraph, ← Walk.mem_edges_toSubgraph, hp1'_edge,
        walk2_edgeSet, walk2_edgeSet]
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, or_assoc, or_left_comm, or_comm]
    have huy_p2' : s(y, u') ∈ p₂.toSubgraph.edgeSet := by
      have hsw : s(y, u') = s(u', y) := Sym2.eq_swap
      exact (congrArg (· ∈ p₂.toSubgraph.edgeSet) hsw).mpr huy_p2
    obtain ⟨_, p₂', hp2_eq, hp2'_path, hy_not_p2', hu'y_not_p2', hp2_edge, hp2'_sub⟩ :=
      first_edge_of_path_at_start (b := u') p₂ hp2 huy_p2'
    let head2 : Gplus.Walk y u' := walk3 (le_addEdges G E₂ hvy.symm) (le_addEdges G E₂ huv.symm)
      (le_addEdges G E₂ huu')
    have hhead2_path : head2.IsPath := walk3_isPath _ _ _ huy.ne.symm hu'y.symm hu'v.symm
    have hdisj_h2 : head2.support.Disjoint p₂'.support.tail := by
      intro z hzh hzp
      have hz_p2' : z ∈ p₂'.support := List.mem_of_mem_tail hzp
      have hz_S : z ∈ S := hp2_S z (hp2'_sub z hz_p2')
      have hu'_not_tail : u' ∉ p₂'.support.tail := by
        cases p₂' with
        | nil => simp
        | cons _ _ =>
          have hnd := hp2'_path.support_nodup
          rw [Walk.support_cons, List.nodup_cons] at hnd
          simpa [Walk.support_cons] using hnd.1
      simp only [head2, walk3, walk2, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hzh
      rcases hzh with rfl | rfl | rfl | rfl
      · exact hy_not_p2' hz_p2'
      · exact hz_S.2 rfl
      · exact hz_S.1 rfl
      · exact hu'_not_tail hzp
    have hq2_ne : y ≠ s₂ := fun h => hy_not_p2' (h ▸ Walk.end_mem_support p₂')
    let Q₂ : PathPiece Gplus := ⟨y, s₂, head2.append p₂', isPath_append_of_disjoint hhead2_path hp2'_path hdisj_h2, hq2_ne⟩
    have hQ2_edge : Q₂.walk.toSubgraph.edgeSet =
        {s(y, v), s(v, u), s(u, u')} ∪ (p₂.toSubgraph.edgeSet \ {s(u', y)}) := by
      change (head2.append p₂').toSubgraph.edgeSet = _
      have hp2'_diff : p₂'.toSubgraph.edgeSet = p₂.toSubgraph.edgeSet \ {s(u', y)} := by
        ext e
        have hmem_iff : e ∈ p₂.toSubgraph.edgeSet ↔ e = s(y, u') ∨ e ∈ p₂'.toSubgraph.edgeSet := by
          simpa only [Set.mem_insert_iff] using Iff.of_eq (congrArg (e ∈ ·) hp2_edge)
        simp only [Set.mem_sdiff, Set.mem_singleton_iff, hmem_iff]
        have hsw : s(y, u') = s(u', y) := Sym2.eq_swap
        constructor
        · intro h; exact ⟨Or.inr h, fun heq => hu'y_not_p2' ((congrArg (· ∈ p₂'.toSubgraph.edgeSet) (hsw.trans heq.symm)).mpr h)⟩
        · rintro ⟨h1 | h2, hne⟩
          · exact absurd (h1.trans hsw) hne
          · exact h2
      ext e
      simp only [Walk.mem_edges_toSubgraph, Walk.edges_append, List.mem_append]
      rw [← Walk.mem_edges_toSubgraph, ← Walk.mem_edges_toSubgraph, hp2'_diff, walk3_edgeSet]
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, or_assoc, or_left_comm, or_comm]
    -- Verify disjointness of Q₁, Q₂, Mrest!
    have hQ1_Q2_disj : Disjoint Q₁.walk.toSubgraph.edgeSet Q₂.walk.toSubgraph.edgeSet := by
      rw [hQ1_edge, hQ2_edge, Set.disjoint_left]
      intro e h1 h2
      rcases h1 with h1a | ⟨h1b, _⟩ <;> rcases h2 with h2a | ⟨h2b, _⟩
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1a h2a

        rcases h1a with rfl | rfl | rfl | rfl <;> rcases h2a with h | h | h <;>
        · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
          rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
          all_goals first | exact huv.ne ha | exact huv.ne.symm ha | exact huv.ne hb | exact huv.ne.symm hb
                          | exact hv'y ha | exact hv'y hb | exact hv'u ha | exact hv'u hb
                          | exact hxy ha | exact hxy.symm ha | exact hxy hb | exact hxy.symm hb
                          | exact hu'v ha.symm | exact hu'v hb.symm | exact hu'v' ha.symm | exact hu'v' hb.symm
                          | exact hu'x ha.symm | exact hu'x hb.symm | exact hu'y ha.symm | exact hu'y hb.symm
                          | exact hux.ne ha | exact hux.ne.symm ha | exact hux.ne hb | exact hux.ne.symm hb
                          | exact huy.ne ha | exact huy.ne.symm ha | exact huy.ne hb | exact huy.ne.symm hb
                          | exact hvx.ne ha | exact hvx.ne.symm ha | exact hvx.ne hb | exact hvx.ne.symm hb
                          | exact hvy.ne ha | exact hvy.ne.symm ha | exact hvy.ne hb | exact hvy.ne.symm hb
                          | exact hvv'.ne ha | exact hvv'.ne.symm ha | exact hvv'.ne hb | exact hvv'.ne.symm hb
                          | exact huu'.ne ha | exact huu'.ne.symm ha | exact huu'.ne hb | exact huu'.ne.symm hb
      · have hm : e ∈ edgeUnion M := by
          rw [hM_split_union, hP_ed]; exact Or.inl (Or.inr (Or.inr h2b))
        exact hnot_in_rest e (by
          rcases h1a with rfl | rfl | rfl | rfl <;> simp [Sym2.eq_swap]) hm
      · have hm : e ∈ edgeUnion M := by
          rw [hM_split_union, hP_ed]; exact Or.inl (Or.inr (Or.inl h1b))
        exact hnot_in_rest e (by
          rcases h2a with rfl | rfl | rfl <;> simp [Sym2.eq_swap]) hm
      · exact Set.disjoint_left.mp hp_ed h1b h2b
    have hQ2_rest_disj : Disjoint Q₂.walk.toSubgraph.edgeSet (edgeUnion Mrest) := by
      rw [hQ2_edge, Set.disjoint_left]
      intro e h2 hm
      rcases h2 with h2a | ⟨h2b, _⟩
      · exact hnot_in_rest e (by rcases h2a with rfl | rfl | rfl <;> simp [Sym2.eq_swap])
          (by rw [hM_split_union]; exact Or.inr hm)
      · exact Set.disjoint_left.mp hP_disj (by rw [hP_ed]; exact Or.inr (Or.inr h2b)) hm
    have hQ1_rest_disj : Disjoint Q₁.walk.toSubgraph.edgeSet (edgeUnion Mrest) := by
      rw [hQ1_edge, Set.disjoint_left]
      intro e h1 hm
      rcases h1 with h1a | ⟨h1b, _⟩
      · exact hnot_in_rest e (by rcases h1a with rfl | rfl | rfl | rfl <;> simp [Sym2.eq_swap])
          (by rw [hM_split_union]; exact Or.inr hm)
      · exact Set.disjoint_left.mp hP_disj (by rw [hP_ed]; exact Or.inr (Or.inl h1b)) hm
    apply hsub_helper (Q₁ :: Q₂ :: Mrest) (by simp; omega)
    · exact pairwiseEdgeDisj_cons_of_disjoint
        (pairwiseEdgeDisj_cons_of_disjoint hMrest_pd hQ2_rest_disj)
        (by rw [edgeUnion_cons]; exact Disjoint.union_right hQ1_Q2_disj hQ1_rest_disj)
    · rw [edgeUnion_cons, edgeUnion_cons, hQ1_edge, hQ2_edge]
      have hM_cov : edgeUnion M = {e ∈ G.edgeSet | u ∉ e ∧ v ∉ e} ∪ E₂ := hM_edge
      ext e
      simp only [Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro (((rfl | rfl | rfl | rfl) | ⟨hp1e, hne1⟩) | ((rfl | rfl | rfl) | ⟨hp2e, hne2⟩) | hm)
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr Sym2.eq_swap))))))
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        · exact Or.inl (Or.inr (Or.inl Sym2.eq_swap))
        · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
        · have hmM : e ∈ edgeUnion M := by rw [hM_split_union, hP_ed]; exact Or.inl (Or.inr (Or.inl hp1e))
          rw [hM_cov] at hmM
          rcases hmM with hG | (rfl | rfl | rfl)
          · exact Or.inr hG
          · exact absurd hp1e hu'y_not_p1
          · exact absurd rfl hne1
          · exact absurd hp1e hxy_n1
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap))))))
        · exact Or.inl (Or.inl Sym2.eq_swap)
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · have hmM : e ∈ edgeUnion M := by rw [hM_split_union, hP_ed]; exact Or.inl (Or.inr (Or.inr hp2e))
          rw [hM_cov] at hmM
          rcases hmM with hG | (rfl | rfl | rfl)
          · exact Or.inr hG
          · exact absurd rfl hne2
          · exact absurd hp2e hv'x_not_p2
          · exact absurd hp2e hxy_n2
        · have hmM : e ∈ edgeUnion M := by rw [hM_split_union]; exact Or.inr hm
          rw [hM_cov] at hmM
          rcases hmM with hG | (rfl | rfl | rfl)
          · exact Or.inr hG
          · exact absurd (by rw [hP_ed]; exact Or.inr (Or.inr huy_p2)) (fun h => Set.disjoint_left.mp hP_disj h hm)
          · exact absurd (by rw [hP_ed]; exact Or.inr (Or.inl hvx_p1)) (fun h => Set.disjoint_left.mp hP_disj h hm)
          · exact absurd hxy_in_P (fun h => Set.disjoint_left.mp hP_disj h hm)
      · rintro ((rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hG)
        · exact Or.inr (Or.inl (Or.inl (Or.inr (Or.inl Sym2.eq_swap))))
        · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inl Sym2.eq_swap))))
        · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr rfl))))
        · exact Or.inr (Or.inl (Or.inl (Or.inr (Or.inr rfl))))
        · exact Or.inl (Or.inl (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inl (Or.inl (Or.inl Sym2.eq_swap)))
        · exact Or.inl (Or.inl (Or.inl Sym2.eq_swap))
        · have hmM : e ∈ edgeUnion M := by rw [hM_cov]; exact Or.inl hG
          rw [hM_split_union, hP_ed] at hmM
          rcases hmM with (rfl | hp1e | hp2e) | hm
          · exact absurd hG.1 hnot_xy
          · exact Or.inl (Or.inr ⟨hp1e, by rintro rfl; exact hnot_v'x hG.1⟩)
          · exact Or.inr (Or.inl (Or.inr ⟨hp2e, by rintro rfl; exact hnot_u'y hG.1⟩))
          · exact Or.inr (Or.inr hm)
  · -- Case (true, false): `s(v', x) ∈ p₁`, `s(u', y) ∈ Mrest`!
    let r_vx : Gplus.Walk v' x := walk2 (le_addEdges G E₂ hvv'.symm) (le_addEdges G E₂ hvx)
    obtain ⟨p₁', hp1'_path, hp1'_edge, hp1'_supp⟩ :=
      replace_edge_in_walk p₁ hp1 hvx_p1 r_vx (walk2_isPath _ _ hv'x)
        (by intro z hz hzv' hzx
            simp only [r_vx, walk2, Walk.support_cons, Walk.support_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hz
            rcases hz with rfl | rfl | rfl
            · exact absurd rfl hzv'
            · exact fun hm => (hp1_S z hm).2 rfl
            · exact absurd rfl hzx)
    have hq1_ne : s₁ ≠ x := by
      intro h; subst h
      cases p₁ with
      | nil => simp [Walk.mem_edges_toSubgraph] at hvx_p1
      | cons ha rest => exact ((Walk.cons_isPath_iff ha rest).mp hp1).2 (Walk.end_mem_support rest)
    let Q₁ : PathPiece Gplus := ⟨s₁, x, p₁', hp1'_path, hq1_ne⟩
    let head2 : Gplus.Walk x y := walk3 (le_addEdges G E₂ hux.symm) (le_addEdges G E₂ huv)
      (le_addEdges G E₂ hvy)
    have hhead2_path : head2.IsPath := walk3_isPath _ _ _ hvx.ne.symm hxy huy.ne
    have hdisj_h2 : head2.support.Disjoint p₂.support.tail := by
      intro z hzh hzp
      have hz_p2 : z ∈ p₂.support := List.mem_of_mem_tail hzp
      have hz_S : z ∈ S := hp2_S z hz_p2
      have hy_not_tail : y ∉ p₂.support.tail := by
        cases p₂ with
        | nil => simp
        | cons _ _ =>
          have hnd := hp2.support_nodup
          rw [Walk.support_cons, List.nodup_cons] at hnd; simpa [Walk.support_cons] using hnd.1
      simp only [head2, walk3, walk2, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hzh
      rcases hzh with rfl | rfl | rfl | rfl
      · exact hx_not_p2 hz_p2
      · exact hz_S.1 rfl
      · exact hz_S.2 rfl
      · exact hy_not_tail hzp
    have hq2_ne : x ≠ s₂ := fun h => hx_not_p2 (h ▸ Walk.end_mem_support p₂)
    let Q₂ : PathPiece Gplus := ⟨x, s₂, head2.append p₂, isPath_append_of_disjoint hhead2_path hp2 hdisj_h2, hq2_ne⟩
    have hQ2_edge : Q₂.walk.toSubgraph.edgeSet = {s(x, u), s(u, v), s(v, y)} ∪ p₂.toSubgraph.edgeSet := by
      change (head2.append p₂).toSubgraph.edgeSet = _
      ext e
      simp only [Walk.mem_edges_toSubgraph, Walk.edges_append, List.mem_append]
      rw [← Walk.mem_edges_toSubgraph, ← Walk.mem_edges_toSubgraph, walk3_edgeSet]
      simp only [Set.mem_union]
    have hu'y_in_rest : s(u', y) ∈ edgeUnion Mrest := by
      have hm : s(u', y) ∈ edgeUnion M := by rw [hM_edge]; exact Or.inr (Or.inl rfl)
      rw [hM_split_union, hP_ed] at hm
      rcases hm with (h | h | h) | hm
      · exact absurd h hE₂_ne.2.1
      · exact absurd h hu'y_not_p1
      · exact absurd h huy_p2
      · exact hm
    let r_uy : Gplus.Walk u' y := walk2 (le_addEdges G E₂ huu'.symm) (le_addEdges G E₂ huy)
    have hr_uy_disj : Disjoint r_uy.toSubgraph.edgeSet (edgeUnion Mrest \ {s(u', y)}) := by
      rw [walk2_edgeSet, Set.disjoint_left]
      intro e h1 h2
      exact hnot_in_rest e (by rcases h1 with rfl | rfl <;> simp [Sym2.eq_swap])
        (by rw [hM_split_union]; exact Or.inr h2.1)
    obtain ⟨Mrest', hMr'_len, hMr'_pd, hMr'_union, _⟩ :=
      replace_edge_in_list Mrest hMrest_pd S hMrest_supp hu'y_in_rest r_uy (walk2_isPath _ _ hu'y)
        (by intro z hz hzu' hzy
            simp only [r_uy, walk2, Walk.support_cons, Walk.support_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hz
            rcases hz with rfl | rfl | rfl
            · exact absurd rfl hzu'
            · exact fun h => h.1 rfl
            · exact absurd rfl hzy)
        hr_uy_disj
    have hQ1_edge : Q₁.walk.toSubgraph.edgeSet = {s(v', v), s(v, x)} ∪ (p₁.toSubgraph.edgeSet \ {s(v', x)}) := by
      change p₁'.toSubgraph.edgeSet = _; rw [hp1'_edge, walk2_edgeSet]
    have hMr'_edge : edgeUnion Mrest' = {s(u', u), s(u, y)} ∪ (edgeUnion Mrest \ {s(u', y)}) := by
      rw [hMr'_union, walk2_edgeSet]
    have hQ1_Q2 : Disjoint Q₁.walk.toSubgraph.edgeSet Q₂.walk.toSubgraph.edgeSet := by
      rw [hQ1_edge, hQ2_edge, Set.disjoint_left]
      intro e h1 h2
      rcases h1 with h1a | ⟨h1b, _⟩ <;> rcases h2 with h2a | h2b
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1a h2a

        rcases h1a with rfl | rfl <;> rcases h2a with h | h | h <;>
        · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
          rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
          all_goals first | exact huv.ne ha | exact huv.ne.symm ha | exact huv.ne hb | exact huv.ne.symm hb
                          | exact hv'x ha | exact hv'x hb | exact hv'u ha | exact hv'u hb | exact hv'y ha | exact hv'y hb
                          | exact hxy ha | exact hxy.symm ha | exact hxy hb | exact hxy.symm hb
                          | exact hux.ne ha | exact hux.ne.symm ha | exact hux.ne hb | exact hux.ne.symm hb
                          | exact hvx.ne ha | exact hvx.ne.symm ha | exact hvx.ne hb | exact hvx.ne.symm hb
                          | exact hvy.ne ha | exact hvy.ne.symm ha | exact hvy.ne hb | exact hvy.ne.symm hb
      · exact hnot_in_rest e (by rcases h1a with rfl | rfl <;> simp [Sym2.eq_swap])
          (by rw [hM_split_union, hP_ed]; exact Or.inl (Or.inr (Or.inr h2b)))
      · exact hnot_in_rest e (by rcases h2a with rfl | rfl | rfl <;> simp [Sym2.eq_swap])
          (by rw [hM_split_union, hP_ed]; exact Or.inl (Or.inr (Or.inl h1b)))
      · exact Set.disjoint_left.mp hp_ed h1b h2b
    have hQ2_Mr : Disjoint Q₂.walk.toSubgraph.edgeSet (edgeUnion Mrest') := by
      rw [hQ2_edge, hMr'_edge, Set.disjoint_left]
      intro e h2 hm
      rcases h2 with h2a | h2b <;> rcases hm with hma | ⟨hmb, _⟩
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h2a hma

        rcases h2a with rfl | rfl | rfl <;> rcases hma with h | h <;>
        · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
          rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
          all_goals first | exact huv.ne ha | exact huv.ne.symm ha | exact huv.ne hb | exact huv.ne.symm hb
                          | exact hu'x ha.symm | exact hu'x hb.symm | exact hu'v ha.symm | exact hu'v hb.symm
                          | exact hu'y ha.symm | exact hu'y hb.symm | exact hxy ha | exact hxy.symm ha | exact hxy hb | exact hxy.symm hb
                          | exact hux.ne ha | exact hux.ne.symm ha | exact hux.ne hb | exact hux.ne.symm hb
                          | exact huy.ne ha | exact huy.ne.symm ha | exact huy.ne hb | exact huy.ne.symm hb
                          | exact hvy.ne ha | exact hvy.ne.symm ha | exact hvy.ne hb | exact hvy.ne.symm hb
      · exact hnot_in_rest e (by rcases h2a with rfl | rfl | rfl <;> simp [Sym2.eq_swap])
          (by rw [hM_split_union]; exact Or.inr hmb)
      · exact hnot_in_rest e (by rcases hma with rfl | rfl <;> simp [Sym2.eq_swap])
          (by rw [hM_split_union, hP_ed]; exact Or.inl (Or.inr (Or.inr h2b)))
      · exact Set.disjoint_left.mp hP_disj (by rw [hP_ed]; exact Or.inr (Or.inr h2b)) hmb
    have hQ1_Mr : Disjoint Q₁.walk.toSubgraph.edgeSet (edgeUnion Mrest') := by
      rw [hQ1_edge, hMr'_edge, Set.disjoint_left]
      intro e h1 hm
      rcases h1 with h1a | ⟨h1b, _⟩ <;> rcases hm with hma | ⟨hmb, _⟩
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1a hma

        rcases h1a with rfl | rfl <;> rcases hma with h | h <;>
        · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
          rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
          all_goals first | exact huv.ne ha | exact huv.ne.symm ha | exact huv.ne hb | exact huv.ne.symm hb
                          | exact hv'u ha | exact hv'u hb | exact hu'v ha.symm | exact hu'v hb.symm
                          | exact hu'v' ha.symm | exact hu'v' hb.symm | exact hu'x ha.symm | exact hu'x hb.symm
                          | exact hv'y ha | exact hv'y hb | exact hxy ha | exact hxy.symm ha | exact hxy hb | exact hxy.symm hb
                          | exact hux.ne ha | exact hux.ne.symm ha | exact hux.ne hb | exact hux.ne.symm hb
                          | exact hvy.ne ha | exact hvy.ne.symm ha | exact hvy.ne hb | exact hvy.ne.symm hb
      · exact hnot_in_rest e (by rcases h1a with rfl | rfl <;> simp [Sym2.eq_swap])
          (by rw [hM_split_union]; exact Or.inr hmb)
      · exact hnot_in_rest e (by rcases hma with rfl | rfl <;> simp [Sym2.eq_swap])
          (by rw [hM_split_union, hP_ed]; exact Or.inl (Or.inr (Or.inl h1b)))
      · exact Set.disjoint_left.mp hP_disj (by rw [hP_ed]; exact Or.inr (Or.inl h1b)) hmb
    apply hsub_helper (Q₁ :: Q₂ :: Mrest') (by simp; omega)
    · exact pairwiseEdgeDisj_cons_of_disjoint
        (pairwiseEdgeDisj_cons_of_disjoint hMr'_pd hQ2_Mr)
        (by rw [edgeUnion_cons]; exact Disjoint.union_right hQ1_Q2 hQ1_Mr)
    · rw [edgeUnion_cons, edgeUnion_cons, hQ1_edge, hQ2_edge, hMr'_edge]
      ext e
      simp only [Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro (((rfl | rfl) | ⟨hp1e, hne1⟩) | ((rfl | rfl | rfl) | hp2e) | ((rfl | rfl) | ⟨hm, hne2⟩))
        · exact Or.inl (by simp [Sym2.eq_swap])
        · exact Or.inl (by simp)
        · have hmM : e ∈ edgeUnion M := by rw [hM_split_union, hP_ed]; exact Or.inl (Or.inr (Or.inl hp1e))
          rw [hM_edge] at hmM
          rcases hmM with hG | (rfl | rfl | rfl)
          · exact Or.inr hG
          · exact absurd hp1e hu'y_not_p1
          · exact absurd rfl hne1
          · exact absurd hp1e hxy_n1
        · exact Or.inl (by simp [Sym2.eq_swap])
        · exact Or.inl (by simp)
        · exact Or.inl (by simp)
        · have hmM : e ∈ edgeUnion M := by rw [hM_split_union, hP_ed]; exact Or.inl (Or.inr (Or.inr hp2e))
          rw [hM_edge] at hmM
          rcases hmM with hG | (rfl | rfl | rfl)
          · exact Or.inr hG
          · exact absurd hp2e huy_p2
          · exact absurd hp2e hv'x_not_p2
          · exact absurd hp2e hxy_n2
        · exact Or.inl (by simp [Sym2.eq_swap])
        · exact Or.inl (by simp)
        · have hmM : e ∈ edgeUnion M := by rw [hM_split_union]; exact Or.inr hm
          rw [hM_edge] at hmM
          rcases hmM with hG | (rfl | rfl | rfl)
          · exact Or.inr hG
          · exact absurd rfl hne2
          · exact absurd (by rw [hP_ed]; exact Or.inr (Or.inl hvx_p1)) (fun h => Set.disjoint_left.mp hP_disj h hm)
          · exact absurd hxy_in_P (fun h => Set.disjoint_left.mp hP_disj h hm)
      · rintro ((rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hG)
        · exact Or.inr (Or.inl (Or.inl (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inl (Or.inl (Or.inl Sym2.eq_swap)))
        · exact Or.inr (Or.inr (Or.inl (Or.inr rfl)))
        · exact Or.inr (Or.inr (Or.inl (Or.inl Sym2.eq_swap)))
        · exact Or.inl (Or.inl (Or.inr rfl))
        · exact Or.inr (Or.inl (Or.inl (Or.inr (Or.inr rfl))))
        · exact Or.inl (Or.inl (Or.inl Sym2.eq_swap))
        · have hmM : e ∈ edgeUnion M := by rw [hM_edge]; exact Or.inl hG
          rw [hM_split_union, hP_ed] at hmM
          rcases hmM with (rfl | hp1e | hp2e) | hm
          · exact absurd hG.1 hnot_xy
          · exact Or.inl (Or.inr ⟨hp1e, by rintro rfl; exact hnot_v'x hG.1⟩)
          · exact Or.inr (Or.inl (Or.inr hp2e))
          · exact Or.inr (Or.inr (Or.inr ⟨hm, by rintro rfl; exact hnot_u'y hG.1⟩))

/-- Helper for `C₃` Case 1b: when `¬ G.Adj u' y`, `¬ G.Adj v' x`, and `G - {u, v} + u'y + v'x` is disconnected. -/
private lemma reduce_C3_add_two_disc {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hMax : ∀ z, G.degree z ≤ 5) (ih : SmallerFloor (Fintype.card V))
    (u v x y u' v' : V)
    (huv : G.Adj u v) (hdu : G.degree u = 4) (hdv : G.degree v = 4)
    (hux : G.Adj u x) (huy : G.Adj u y) (huu' : G.Adj u u')
    (hvx : G.Adj v x) (hvy : G.Adj v y) (hvv' : G.Adj v v')
    (hxy : x ≠ y) (hu'x : u' ≠ x) (hu'y : u' ≠ y) (hu'v : u' ≠ v)
    (hv'x : v' ≠ x) (hv'y : v' ≠ y) (hv'u : v' ≠ u) (hu'v' : u' ≠ v')
    (hnot_u'y : ¬ G.Adj u' y) (hnot_v'x : ¬ G.Adj v' x)
    (hH₁_conn : ¬ (induceAdd G {z : V | z ≠ u ∧ z ≠ v} {s(u', y), s(v', x)}).Connected) :
    IsFloorGood G := by
  classical
  let S : Set V := {z : V | z ≠ u ∧ z ≠ v}
  have ⟨hNu, hNv, hinc⟩ := c3_incident_edges G u v x y u' v' huv hdu hdv hux huy huu' hvx hvy hvv'
    hxy hu'x hu'y hu'v hv'x hv'y hv'u
  let xS : S := ⟨x, hux.ne.symm, hvx.ne.symm⟩
  let yS : S := ⟨y, huy.ne.symm, hvy.ne.symm⟩
  let u'S : S := ⟨u', huu'.ne.symm, hu'v⟩
  let v'S : S := ⟨v', hv'u, hvv'.ne.symm⟩
  let E₁ : Set (Sym2 V) := {s(u', y), s(v', x)}
  let H₁ : SimpleGraph S := induceAdd G S E₁
  have hcard : Fintype.card S < Fintype.card V := by
    have hcv : Fintype.card S + 2 = Fintype.card V := card_subtype_ne2 huv.ne; omega
  have hcv : Fintype.card S + 2 = Fintype.card V := card_subtype_ne2 huv.ne
  let E₂ : Set (Sym2 V) := {s(u', y), s(v', x), s(x, y)}
  let H₂ : SimpleGraph S := induceAdd G S E₂
  obtain ⟨hnot_xy, Lh, hLh_dec, hLh_len⟩ :=
    c3_disc_H2_decomp G hConn hMax ih u v x y u' v' huv hdu hdv hux huy huu' hvx hvy hvv'
      hxy hu'x hu'y hu'v hv'x hv'y hv'u hu'v' hH₁_conn
  let Gplus := addEdges G E₂
  obtain ⟨M, hM_len, hM_pd, hM_union, hM_supp, _⟩ :=
    lift_induced_decomp (induceAdd_map_addEdges G S E₂) hLh_dec
  have hM_edge : edgeUnion M = {e ∈ G.edgeSet | u ∉ e ∧ v ∉ e} ∪ E₂ := by
    rw [hM_union]
    exact edgeSet_induceAdd_ne2 G u v E₂ (by
      intro e he; rcases he with rfl | rfl | rfl
      · simp [huu'.ne, hu'v.symm, huy.ne, hvy.ne, hu'y]
      · simp [hv'u.symm, hvv'.ne, hux.ne, hvx.ne, hv'x]
      · simp [hux.ne, hvx.ne, huy.ne, hvy.ne, hxy])
  -- Extract the unique piece `Pxy` containing `s(x, y)`!
  obtain ⟨Pxy, Mrest, hxy_in_P, hP_in_M, hMrest_sub, hM_split_len, hMrest_pd, hP_disj, hM_split_union⟩ :=
    extract_piece_with_edge M hM_pd (by rw [hM_edge]; exact Or.inr (Or.inr (Or.inr rfl)))
  have hP_supp : ∀ z ∈ Pxy.walk.support, z ∈ S := fun z hz => hM_supp Pxy hP_in_M z hz
  have hMrest_supp : ∀ Q ∈ Mrest, ∀ z ∈ Q.walk.support, z ∈ S :=
    fun Q hQ z hz => hM_supp Q (hMrest_sub Q hQ) z hz
  -- Split `Pxy` at `s(x, y)` and orient so `p₁` ends at `x` and `p₂` starts at `y`!
  obtain ⟨a', b', q₁, hq, q₂, hor, hP_eq, hq1_p, hq2_p, hq_disj, hxy_n1, hxy_n2, hq_ed, hP_ed, hP_sup_iff⟩ :=
    split_walk_at_edge Pxy.walk Pxy.isPath hxy_in_P
  -- Orient `(p₁ : Walk s₁ x)` and `(p₂ : Walk y s₂)` with disjoint supports in `S`!
  have horient : ∃ (s₁ s₂ : V) (p₁ : Gplus.Walk s₁ x) (p₂ : Gplus.Walk y s₂),
      p₁.IsPath ∧ p₂.IsPath ∧ p₁.support.Disjoint p₂.support ∧
      Disjoint p₁.toSubgraph.edgeSet p₂.toSubgraph.edgeSet ∧
      s(x, y) ∉ p₁.toSubgraph.edgeSet ∧ s(x, y) ∉ p₂.toSubgraph.edgeSet ∧
      Pxy.walk.toSubgraph.edgeSet = insert s(x, y) (p₁.toSubgraph.edgeSet ∪ p₂.toSubgraph.edgeSet) ∧
      (∀ z ∈ p₁.support, z ∈ S) ∧ (∀ z ∈ p₂.support, z ∈ S) := by
    rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨Pxy.fst, Pxy.snd, q₁, q₂, hq1_p, hq2_p, hq_disj, hq_ed, hxy_n1, hxy_n2, hP_ed,
        fun z hz => hP_supp z ((hP_sup_iff z).mpr (Or.inl hz)),
        fun z hz => hP_supp z ((hP_sup_iff z).mpr (Or.inr hz))⟩
    · refine ⟨Pxy.snd, Pxy.fst, q₂.reverse, q₁.reverse, hq2_p.reverse, hq1_p.reverse, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro z hz1 hz2; rw [Walk.support_reverse, List.mem_reverse] at hz1 hz2; exact hq_disj hz2 hz1
      · rw [Walk.toSubgraph_reverse, Walk.toSubgraph_reverse]; exact hq_ed.symm
      · rw [Walk.toSubgraph_reverse]; exact hxy_n2
      · rw [Walk.toSubgraph_reverse]; exact hxy_n1
      · rw [Walk.toSubgraph_reverse, Walk.toSubgraph_reverse, Set.union_comm]; exact hP_ed
      · intro z hz; rw [Walk.support_reverse, List.mem_reverse] at hz
        exact hP_supp z ((hP_sup_iff z).mpr (Or.inr hz))
      · intro z hz; rw [Walk.support_reverse, List.mem_reverse] at hz
        exact hP_supp z ((hP_sup_iff z).mpr (Or.inl hz))
  rcases horient with ⟨s₁, s₂, p₁, p₂, hp1, hp2, hp_disj, hp_ed, hxy_n1, hxy_n2, hP_ed, hp1_S, hp2_S⟩
  -- Notice: `s(v', x)` CANNOT be in `p₂` (since `x ∈ p₁.support` so `x ∉ p₂.support`!),
  -- and `s(u', y)` CANNOT be in `p₁` (since `y ∈ p₂.support` so `y ∉ p₁.support`!)!
  have hx_not_p2 : x ∉ p₂.support := fun hm => hp_disj (Walk.end_mem_support p₁) hm
  have hy_not_p1 : y ∉ p₁.support := fun hm => hp_disj hm (Walk.start_mem_support p₂)
  have hv'x_not_p2 : s(v', x) ∉ p₂.toSubgraph.edgeSet := fun hm =>
    hx_not_p2 (Walk.snd_mem_support_of_mem_edges p₂ ((Walk.mem_edges_toSubgraph p₂).mp hm))
  have hu'y_not_p1 : s(u', y) ∉ p₁.toSubgraph.edgeSet := fun hm =>
    hy_not_p1 (Walk.snd_mem_support_of_mem_edges p₁ ((Walk.mem_edges_toSubgraph p₁).mp hm))
  -- NOW UNIFIED 2-PATH REPLACEMENT OF `Pxy` (WORKS IN ALL CASES: `s(v', x)` in `p₁` or not, `s(u', y)` in `p₂` or not!!)!
  -- WAIT A SECOND!! CHECK THIS UNIFIED CONSTRUCTION!!
  -- In ALL cases, we have `s₁ → p₁ → x` and `y → p₂ → s₂` and `Mrest`!
  -- Just ALWAYS split `Pxy` into TWO paths (`+1` path — WE HAVE `+1` PATH TO SPARE IN ALL CASES!):
  -- Wait:
  -- 1. Form `L₁` by replacing `Pxy` with `P₁ := p₁` (if non-empty) and `P₂ := p₂` (if non-empty)?
  --    NO, EVEN SIMPLER!
  --    - If `s(v', x) ∈ p₁`: replace `s(v', x)` in `p₁` by `v' - v - x` (using `v`), then append `x - u - y` (using `u` and `y ∉ p₁`!).
  --      (Now `q₁` covers `(p₁ \ {v'x}) ∪ {v'v, vx, xu, uy}`!)
  --      And for `p₂`:
  --      - If `s(u', y) ∈ p₂`: by `first_edge_of_path_at_start`, `p₂ = y - u' + p₂'`; prepend `y - v - u - u'` onto `p₂'`!
  --        (`q₂` covers `(p₂ \ {u'y}) ∪ {yv, vu, uu'}`! All 7 edges covered, `+1` path!)
  --      - If `s(u', y) ∉ p₂`: `s(u', y) ∈ Mrest`! Replace `s(u', y)` in `Mrest` by `u' - u - y`!
  --        And prepend `v - y`? Wait: we already covered `uy` in `q₁`! So instead for `s(u', y) ∉ p₂`:
  --        DON'T append `x - u - y` to `p₁` — leave `q₁ := p₁[v'x ↦ v'-v-x]` (covers `v'v, vx`),
  --        and prepend `x - u - v - y` onto `p₂` (`q₂ := (x-u-v-y) ++ p₂`, covers `xu, uv, vy`!),
  --        and replace `s(u', y)` in `Mrest` by `u' - u - y` (covers `u'u, uy`)!
  --    - If `s(v', x) ∉ p₁` AND `s(u', y) ∉ p₂`:
  --      BOTH `s(v', x)` and `s(u', y)` are in `Mrest`!
  --      Replace `s(x, y)` in `Pxy` by `x - u - v - y` (`q := p₁ ++ (x-u-v-y) ++ p₂`, covers `xu, uv, vy`),
  --      replace `s(u', y)` in `Mrest` by `u' - u - y`, replace `s(v', x)` in `Mrest` by `v' - v - x`! (`+0` paths!)
  --    - If `s(v', x) ∉ p₁` AND `s(u', y) ∈ p₂`:
  --      Replace `s(u', y)` in `p₂` by `u' - u - y` (`q₂`), prepend `x - u - v - y` onto `p₁.reverse` (`q₁ := p₁ ++ (x-u-v-y)`?
  --      Wait: `q₁` has `u`, `q₂` has `u` — THAT'S FINE! THEY ARE TWO DIFFERENT PATHS!),
  --      Wait: check edges! `q₂ = p₂[u'y ↦ u'-u-y]` covers `{u'u, uy}`!
  --      `q₁ = p₁ ++ (x-u-v-y)` covers `{xu, uv, vy}`!
  --      `Mrest[v'x ↦ v'-v-x]` covers `{v'v, vx}`!
  --      ALL 7 EDGES COVERED, `+1` PATH!!
  -- OH!! LOOK AT ALL FOUR CASES:
  -- Notice we can handle the 4 boolean cases `(s(v', x) ∈ p₁, s(u', y) ∈ p₂)` cleanly right here!
  -- Even better: notice cases `(false, false)`, `(true, false)`, `(false, true)` ALL use the EXACT SAME
  -- `3` subpaths `{v'-v-x}`, `{u'-u-y}`, `{x-u-v-y}`!!
  -- Specifically, whenever NOT BOTH are true:
  -- - `s(v', x) ∈ p₁` (and `s(u', y) ∈ Mrest`): `q₁ = p₁[v'x ↦ v'-v-x]`, `q₂ = (x-u-v-y) ++ p₂`, `Mrest[u'y ↦ u'-u-y]`!
  -- - `s(u', y) ∈ p₂` (and `s(v', x) ∈ Mrest`): `q₁ = p₁ ++ (x-u-v-y)`, `q₂ = p₂[u'y ↦ u'-u-y]`, `Mrest[v'x ↦ v'-v-x]`!
  -- - neither in `Pxy` (both in `Mrest`): `q = Pxy[xy ↦ x-u-v-y]`, `Mrest[u'y ↦ u'-u-y][v'x ↦ v'-v-x]`!
  -- - BOTH in `Pxy`: `q₁ = p₁[v'x ↦ v'-v-x] ++ (x-u-y)`, `q₂ = (y-v-u-u') ++ p₂'`!
  have hE₂_ne : s(u', y) ≠ s(v', x) ∧ s(u', y) ≠ s(x, y) ∧ s(v', x) ≠ s(x, y) := by
    refine ⟨?_, ?_, ?_⟩ <;> intro h <;>
    · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      all_goals first | exact hu'v' h1 | exact hu'x h1 | exact hu'y h1 | exact hu'y h2
                      | exact hv'x h1 | exact hv'y h1 | exact hv'y h2 | exact hxy h1 | exact hxy.symm h1
  have hsub_helper : ∀ (L_out : List (PathPiece Gplus)),
      L_out.length ≤ M.length + 1 → PairwiseEdgeDisj L_out →
      edgeUnion L_out =
        {s(u, v), s(u, x), s(u, y), s(u, u'), s(v, x), s(v, y), s(v, v')} ∪
        {e ∈ G.edgeSet | u ∉ e ∧ v ∉ e} →
      IsFloorGood G := by
    intro L_out hlen hpd hU
    have hG_eq : edgeUnion L_out = G.edgeSet := by
      rw [hU]
      ext e
      simp only [Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · rintro (h7 | ⟨heG, _⟩)
        · rw [← hinc] at h7; exact h7.1
        · exact heG
      · intro heG
        by_cases huv_e : u ∈ e ∨ v ∈ e
        · left; rw [← hinc]; exact ⟨heG, huv_e⟩
        · push Not at huv_e; exact Or.inr ⟨heG, huv_e⟩
    obtain ⟨L, hL_dec, hL_len⟩ := cast_decomp_of_edgeUnion_eq L_out hpd hG_eq
    have hLh_len' : 2 * Lh.length ≤ Fintype.card S := hLh_len
    exact ⟨L, hL_dec, by omega⟩
  have hMrest_edge : edgeUnion Mrest =
      ({e ∈ G.edgeSet | u ∉ e ∧ v ∉ e} ∪ E₂) \ Pxy.walk.toSubgraph.edgeSet := by
    have h1 : edgeUnion M = Pxy.walk.toSubgraph.edgeSet ∪ edgeUnion Mrest := hM_split_union
    rw [hM_edge] at h1
    ext e
    simp only [Set.mem_sdiff]
    constructor
    · intro heR
      exact ⟨by rw [h1]; exact Or.inr heR, fun heP => Set.disjoint_left.mp hP_disj heP heR⟩
    · rintro ⟨heM, heNotP⟩
      rw [h1] at heM
      exact heM.resolve_left heNotP
  have hnot_in_rest : ∀ e, e ∈ ({s(u, v), s(u, x), s(u, y), s(u, u'), s(v, x), s(v, y), s(v, v')} : Set (Sym2 V)) →
      e ∉ edgeUnion M := by
    intro e he7 hm
    rw [hM_edge] at hm
    have huv_e : u ∈ e ∨ v ∈ e := by rw [← hinc] at he7; exact he7.2
    rcases hm with ⟨_, hnu, hnv⟩ | (rfl | rfl | rfl)
    · exact huv_e.elim hnu hnv
    · rcases huv_e with h | h <;> (simp only [Sym2.mem_iff] at h; rcases h with h1 | h1)
      · exact huu'.ne h1
      · exact huy.ne h1
      · exact hu'v.symm h1
      · exact hvy.ne h1
    · rcases huv_e with h | h <;> (simp only [Sym2.mem_iff] at h; rcases h with h1 | h1)
      · exact hv'u.symm h1
      · exact hux.ne h1
      · exact hvv'.ne h1
      · exact hvx.ne h1
    · rcases huv_e with h | h <;> (simp only [Sym2.mem_iff] at h; rcases h with h1 | h1)
      · exact hux.ne h1
      · exact huy.ne h1
      · exact hvx.ne h1
      · exact hvy.ne h1
  by_cases hvx_p1 : s(v', x) ∈ p₁.toSubgraph.edgeSet
  · exact c3_disc_vxp1 G u v x y u' v' huv hux huy huu' hvx hvy hvv'
      hxy hu'x hu'y hu'v hv'x hv'y hv'u hu'v' hnot_u'y hnot_v'x hnot_xy
      M Pxy Mrest hM_edge hxy_in_P hM_split_len hMrest_pd hP_disj hM_split_union
      hP_supp hMrest_supp p₁ p₂ hp1 hp2 hp_ed hxy_n1 hxy_n2 hP_ed hp1_S hp2_S
      hx_not_p2 hy_not_p1 hv'x_not_p2 hu'y_not_p1 hE₂_ne hsub_helper hnot_in_rest hvx_p1
  · by_cases huy_p2 : s(u', y) ∈ p₂.toSubgraph.edgeSet
    · -- Case (false, true): `s(u', y) ∈ p₂`, `s(v', x) ∈ Mrest`!
      let r_uy : Gplus.Walk u' y := walk2 (le_addEdges G E₂ huu'.symm) (le_addEdges G E₂ huy)
      obtain ⟨p₂', hp2'_path, hp2'_edge, hp2'_supp⟩ :=
        replace_edge_in_walk p₂ hp2 huy_p2 r_uy (walk2_isPath _ _ hu'y)
          (by intro z hz hzu' hzy
              simp only [r_uy, walk2, Walk.support_cons, Walk.support_nil, List.mem_cons,
                List.not_mem_nil, or_false] at hz
              rcases hz with rfl | rfl | rfl
              · exact absurd rfl hzu'
              · exact fun hm => (hp2_S z hm).1 rfl
              · exact absurd rfl hzy)
      have hq2_ne : y ≠ s₂ := by
        intro h; subst h
        cases p₂ with
        | nil => simp [Walk.mem_edges_toSubgraph] at huy_p2
        | cons ha rest => exact ((Walk.cons_isPath_iff ha rest).mp hp2).2 (Walk.end_mem_support rest)
      let Q₂ : PathPiece Gplus := ⟨y, s₂, p₂', hp2'_path, hq2_ne⟩
      let tail1 : Gplus.Walk x y := walk3 (le_addEdges G E₂ hux.symm) (le_addEdges G E₂ huv)
        (le_addEdges G E₂ hvy)
      have htail1_path : tail1.IsPath := walk3_isPath _ _ _ hvx.ne.symm hxy huy.ne
      have hdisj_t1 : p₁.support.Disjoint tail1.support.tail := by
        intro z hz1 hzt
        have hz_S : z ∈ S := hp1_S z hz1
        simp only [tail1, walk3, walk2, Walk.support_cons, Walk.support_nil, List.tail_cons,
          List.mem_cons, List.not_mem_nil, or_false] at hzt
        rcases hzt with rfl | rfl | rfl
        · exact hz_S.1 rfl
        · exact hz_S.2 rfl
        · exact hy_not_p1 hz1
      have hq1_ne : s₁ ≠ y := fun h => hy_not_p1 (h ▸ Walk.start_mem_support p₁)
      let Q₁ : PathPiece Gplus := ⟨s₁, y, p₁.append tail1, isPath_append_of_disjoint hp1 htail1_path hdisj_t1, hq1_ne⟩
      have hQ1_edge : Q₁.walk.toSubgraph.edgeSet = {s(x, u), s(u, v), s(v, y)} ∪ p₁.toSubgraph.edgeSet := by
        change (p₁.append tail1).toSubgraph.edgeSet = _
        ext e
        simp only [Walk.mem_edges_toSubgraph, Walk.edges_append, List.mem_append]
        rw [← Walk.mem_edges_toSubgraph, ← Walk.mem_edges_toSubgraph, walk3_edgeSet]
        simp only [Set.mem_union]; exact or_comm
      have hv'x_in_rest : s(v', x) ∈ edgeUnion Mrest := by
        have hm : s(v', x) ∈ edgeUnion M := by rw [hM_edge]; exact Or.inr (Or.inr (Or.inl rfl))
        rw [hM_split_union, hP_ed] at hm
        rcases hm with (h | h | h) | hm
        · exact absurd h hE₂_ne.2.2
        · exact absurd h hvx_p1
        · exact absurd h hv'x_not_p2
        · exact hm
      let r_vx : Gplus.Walk v' x := walk2 (le_addEdges G E₂ hvv'.symm) (le_addEdges G E₂ hvx)
      have hr_vx_disj : Disjoint r_vx.toSubgraph.edgeSet (edgeUnion Mrest \ {s(v', x)}) := by
        rw [walk2_edgeSet, Set.disjoint_left]
        intro e h1 h2
        exact hnot_in_rest e (by rcases h1 with rfl | rfl <;> simp [Sym2.eq_swap])
          (by rw [hM_split_union]; exact Or.inr h2.1)
      obtain ⟨Mrest', hMr'_len, hMr'_pd, hMr'_union, _⟩ :=
        replace_edge_in_list Mrest hMrest_pd S hMrest_supp hv'x_in_rest r_vx (walk2_isPath _ _ hv'x)
          (by intro z hz hzv' hzx
              simp only [r_vx, walk2, Walk.support_cons, Walk.support_nil, List.mem_cons,
                List.not_mem_nil, or_false] at hz
              rcases hz with rfl | rfl | rfl
              · exact absurd rfl hzv'
              · exact fun h => h.2 rfl
              · exact absurd rfl hzx)
          hr_vx_disj
      have hQ2_edge : Q₂.walk.toSubgraph.edgeSet = {s(u', u), s(u, y)} ∪ (p₂.toSubgraph.edgeSet \ {s(u', y)}) := by
        change p₂'.toSubgraph.edgeSet = _; rw [hp2'_edge, walk2_edgeSet]
      have hMr'_edge : edgeUnion Mrest' = {s(v', v), s(v, x)} ∪ (edgeUnion Mrest \ {s(v', x)}) := by
        rw [hMr'_union, walk2_edgeSet]
      have hQ1_Q2 : Disjoint Q₁.walk.toSubgraph.edgeSet Q₂.walk.toSubgraph.edgeSet := by
        rw [hQ1_edge, hQ2_edge, Set.disjoint_left]
        intro e h1 h2
        rcases h1 with h1a | h1b <;> rcases h2 with h2a | ⟨h2b, _⟩
        · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1a h2a

          rcases h1a with rfl | rfl | rfl <;> rcases h2a with h | h <;>
          · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
            rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
            all_goals first | exact huv.ne ha | exact huv.ne.symm ha | exact huv.ne hb | exact huv.ne.symm hb
                            | exact hu'x ha.symm | exact hu'x hb.symm | exact hu'v ha.symm | exact hu'v hb.symm
                            | exact hu'y ha.symm | exact hu'y hb.symm | exact hxy ha | exact hxy.symm ha | exact hxy hb | exact hxy.symm hb
                            | exact hux.ne ha | exact hux.ne.symm ha | exact hux.ne hb | exact hux.ne.symm hb
                            | exact huy.ne ha | exact huy.ne.symm ha | exact huy.ne hb | exact huy.ne.symm hb
                            | exact hvy.ne ha | exact hvy.ne.symm ha | exact hvy.ne hb | exact hvy.ne.symm hb
        · exact hnot_in_rest e (by rcases h1a with rfl | rfl | rfl <;> simp [Sym2.eq_swap])
            (by rw [hM_split_union, hP_ed]; exact Or.inl (Or.inr (Or.inr h2b)))
        · exact hnot_in_rest e (by rcases h2a with rfl | rfl <;> simp [Sym2.eq_swap])
            (by rw [hM_split_union, hP_ed]; exact Or.inl (Or.inr (Or.inl h1b)))
        · exact Set.disjoint_left.mp hp_ed h1b h2b
      have hQ2_Mr : Disjoint Q₂.walk.toSubgraph.edgeSet (edgeUnion Mrest') := by
        rw [hQ2_edge, hMr'_edge, Set.disjoint_left]
        intro e h2 hm
        rcases h2 with h2a | ⟨h2b, _⟩ <;> rcases hm with hma | ⟨hmb, _⟩
        · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h2a hma

          rcases h2a with rfl | rfl <;> rcases hma with h | h <;>
          · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
            rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
            all_goals first | exact huv.ne ha | exact huv.ne.symm ha | exact huv.ne hb | exact huv.ne.symm hb
                            | exact hv'u ha.symm | exact hv'u hb.symm | exact hu'v ha | exact hu'v hb
                            | exact hu'v' ha | exact hu'v' hb | exact hu'x ha | exact hu'x hb
                            | exact hv'y ha.symm | exact hv'y hb.symm | exact hxy ha | exact hxy.symm ha | exact hxy hb | exact hxy.symm hb
                            | exact hux.ne ha | exact hux.ne.symm ha | exact hux.ne hb | exact hux.ne.symm hb
                            | exact hvy.ne ha | exact hvy.ne.symm ha | exact hvy.ne hb | exact hvy.ne.symm hb
        · exact hnot_in_rest e (by rcases h2a with rfl | rfl <;> simp [Sym2.eq_swap])
            (by rw [hM_split_union]; exact Or.inr hmb)
        · exact hnot_in_rest e (by rcases hma with rfl | rfl <;> simp [Sym2.eq_swap])
            (by rw [hM_split_union, hP_ed]; exact Or.inl (Or.inr (Or.inr h2b)))
        · exact Set.disjoint_left.mp hP_disj (by rw [hP_ed]; exact Or.inr (Or.inr h2b)) hmb
      have hQ1_Mr : Disjoint Q₁.walk.toSubgraph.edgeSet (edgeUnion Mrest') := by
        rw [hQ1_edge, hMr'_edge, Set.disjoint_left]
        intro e h1 hm
        rcases h1 with h1a | h1b <;> rcases hm with hma | ⟨hmb, _⟩
        · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1a hma

          rcases h1a with rfl | rfl | rfl <;> rcases hma with h | h <;>
          · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
            rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
            all_goals first | exact huv.ne ha | exact huv.ne.symm ha | exact huv.ne hb | exact huv.ne.symm hb
                            | exact hv'x ha.symm | exact hv'x hb.symm | exact hv'u ha.symm | exact hv'u hb.symm
                            | exact hv'y ha.symm | exact hv'y hb.symm | exact hxy ha | exact hxy.symm ha | exact hxy hb | exact hxy.symm hb
                            | exact hux.ne ha | exact hux.ne.symm ha | exact hux.ne hb | exact hux.ne.symm hb
                            | exact hvx.ne ha | exact hvx.ne.symm ha | exact hvx.ne hb | exact hvx.ne.symm hb
                            | exact hvy.ne ha | exact hvy.ne.symm ha | exact hvy.ne hb | exact hvy.ne.symm hb
        · exact hnot_in_rest e (by rcases h1a with rfl | rfl | rfl <;> simp [Sym2.eq_swap])
            (by rw [hM_split_union]; exact Or.inr hmb)
        · exact hnot_in_rest e (by rcases hma with rfl | rfl <;> simp [Sym2.eq_swap])
            (by rw [hM_split_union, hP_ed]; exact Or.inl (Or.inr (Or.inl h1b)))
        · exact Set.disjoint_left.mp hP_disj (by rw [hP_ed]; exact Or.inr (Or.inl h1b)) hmb
      apply hsub_helper (Q₁ :: Q₂ :: Mrest') (by simp; omega)
      · exact pairwiseEdgeDisj_cons_of_disjoint
          (pairwiseEdgeDisj_cons_of_disjoint hMr'_pd hQ2_Mr)
          (by rw [edgeUnion_cons]; exact Disjoint.union_right hQ1_Q2 hQ1_Mr)
      · rw [edgeUnion_cons, edgeUnion_cons, hQ1_edge, hQ2_edge, hMr'_edge]
        ext e
        simp only [Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro (((rfl | rfl | rfl) | hp1e) | ((rfl | rfl) | ⟨hp2e, hne2⟩) | ((rfl | rfl) | ⟨hm, hne1⟩))
          · exact Or.inl (by simp [Sym2.eq_swap])
          · exact Or.inl (by simp)
          · exact Or.inl (by simp)
          · have hmM : e ∈ edgeUnion M := by rw [hM_split_union, hP_ed]; exact Or.inl (Or.inr (Or.inl hp1e))
            rw [hM_edge] at hmM
            rcases hmM with hG | (rfl | rfl | rfl)
            · exact Or.inr hG
            · exact absurd hp1e hu'y_not_p1
            · exact absurd hp1e hvx_p1
            · exact absurd hp1e hxy_n1
          · exact Or.inl (by simp [Sym2.eq_swap])
          · exact Or.inl (by simp)
          · have hmM : e ∈ edgeUnion M := by rw [hM_split_union, hP_ed]; exact Or.inl (Or.inr (Or.inr hp2e))
            rw [hM_edge] at hmM
            rcases hmM with hG | (rfl | rfl | rfl)
            · exact Or.inr hG
            · exact absurd rfl hne2
            · exact absurd hp2e hv'x_not_p2
            · exact absurd hp2e hxy_n2
          · exact Or.inl (by simp [Sym2.eq_swap])
          · exact Or.inl (by simp)
          · have hmM : e ∈ edgeUnion M := by rw [hM_split_union]; exact Or.inr hm
            rw [hM_edge] at hmM
            rcases hmM with hG | (rfl | rfl | rfl)
            · exact Or.inr hG
            · exact absurd (by rw [hP_ed]; exact Or.inr (Or.inr huy_p2)) (fun h => Set.disjoint_left.mp hP_disj h hm)
            · exact absurd rfl hne1
            · exact absurd hxy_in_P (fun h => Set.disjoint_left.mp hP_disj h hm)
        · rintro ((rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hG)
          · exact Or.inl (Or.inl (Or.inr (Or.inl rfl)))
          · exact Or.inl (Or.inl (Or.inl Sym2.eq_swap))
          · exact Or.inr (Or.inl (Or.inl (Or.inr rfl)))
          · exact Or.inr (Or.inl (Or.inl (Or.inl Sym2.eq_swap)))
          · exact Or.inr (Or.inr (Or.inl (Or.inr rfl)))
          · exact Or.inl (Or.inl (Or.inr (Or.inr rfl)))
          · exact Or.inr (Or.inr (Or.inl (Or.inl Sym2.eq_swap)))
          · have hmM : e ∈ edgeUnion M := by rw [hM_edge]; exact Or.inl hG
            rw [hM_split_union, hP_ed] at hmM
            rcases hmM with (rfl | hp1e | hp2e) | hm
            · exact absurd hG.1 hnot_xy
            · exact Or.inl (Or.inr hp1e)
            · exact Or.inr (Or.inl (Or.inr ⟨hp2e, by rintro rfl; exact hnot_u'y hG.1⟩))
            · exact Or.inr (Or.inr (Or.inr ⟨hm, by rintro rfl; exact hnot_v'x hG.1⟩))
    · -- Case (false, false): BOTH `s(u', y)` AND `s(v', x)` are in `Mrest`!
      let r_xy : Gplus.Walk x y := walk3 (le_addEdges G E₂ hux.symm) (le_addEdges G E₂ huv) (le_addEdges G E₂ hvy)
      obtain ⟨q_xy, hq_path, hq_edge, _⟩ :=
        replace_edge_in_walk Pxy.walk Pxy.isPath hxy_in_P r_xy (walk3_isPath _ _ _ hvx.ne.symm hxy huy.ne)
          (by intro z hz hzx hzy
              simp only [r_xy, walk3, walk2, Walk.support_cons, Walk.support_nil, List.mem_cons,
                List.not_mem_nil, or_false] at hz
              rcases hz with rfl | rfl | rfl | rfl
              · exact absurd rfl hzx
              · exact fun hm => (hP_supp z hm).1 rfl
              · exact fun hm => (hP_supp z hm).2 rfl
              · exact absurd rfl hzy)
      let Qxy : PathPiece Gplus := ⟨Pxy.fst, Pxy.snd, q_xy, hq_path, Pxy.ne_ends⟩
      have hQxy_edge : Qxy.walk.toSubgraph.edgeSet =
          {s(x, u), s(u, v), s(v, y)} ∪ (Pxy.walk.toSubgraph.edgeSet \ {s(x, y)}) := by
        change q_xy.toSubgraph.edgeSet = _; rw [hq_edge, walk3_edgeSet]
      have hu'y_in_rest : s(u', y) ∈ edgeUnion Mrest := by
        have hm : s(u', y) ∈ edgeUnion M := by rw [hM_edge]; exact Or.inr (Or.inl rfl)
        rw [hM_split_union, hP_ed] at hm
        rcases hm with (h | h | h) | hm
        · exact absurd h hE₂_ne.2.1
        · exact absurd h hu'y_not_p1
        · exact absurd h huy_p2
        · exact hm
      have hv'x_in_rest : s(v', x) ∈ edgeUnion Mrest := by
        have hm : s(v', x) ∈ edgeUnion M := by rw [hM_edge]; exact Or.inr (Or.inr (Or.inl rfl))
        rw [hM_split_union, hP_ed] at hm
        rcases hm with (h | h | h) | hm
        · exact absurd h hE₂_ne.2.2
        · exact absurd h hvx_p1
        · exact absurd h hv'x_not_p2
        · exact hm
      let r_uy : Gplus.Walk u' y := walk2 (le_addEdges G E₂ huu'.symm) (le_addEdges G E₂ huy)
      obtain ⟨Mr1, hMr1_len, hMr1_pd, hMr1_union, hMr1_supp⟩ :=
        replace_edge_in_list Mrest hMrest_pd S hMrest_supp hu'y_in_rest r_uy (walk2_isPath _ _ hu'y)
          (by intro z hz hzu' hzy
              simp only [r_uy, walk2, Walk.support_cons, Walk.support_nil, List.mem_cons,
                List.not_mem_nil, or_false] at hz
              rcases hz with rfl | rfl | rfl
              · exact absurd rfl hzu'
              · exact fun h => h.1 rfl
              · exact absurd rfl hzy)
          (by rw [walk2_edgeSet, Set.disjoint_left]; intro e h1 h2
              exact hnot_in_rest e (by rcases h1 with rfl | rfl <;> simp [Sym2.eq_swap])
                (by rw [hM_split_union]; exact Or.inr h2.1))
      let r_vx : Gplus.Walk v' x := walk2 (le_addEdges G E₂ hvv'.symm) (le_addEdges G E₂ hvx)
      obtain ⟨Mr2, hMr2_len, hMr2_pd, hMr2_union, _⟩ :=
        replace_edge_in_list Mr1 hMr1_pd (S ∪ {z | z ∈ r_uy.support}) hMr1_supp
          (by rw [hMr1_union]; exact Or.inr ⟨hv'x_in_rest, hE₂_ne.1.symm⟩)
          r_vx (walk2_isPath _ _ hv'x)
          (by intro z hz hzv' hzx
              simp only [r_vx, walk2, Walk.support_cons, Walk.support_nil, List.mem_cons,
                List.not_mem_nil, or_false] at hz
              rcases hz with rfl | rfl | rfl
              · exact absurd rfl hzv'
              · rintro (hS | hru)
                · exact hS.2 rfl
                · simp only [Set.mem_ofPred_eq, r_uy, walk2, Walk.support_cons, Walk.support_nil,
                    List.mem_cons, List.not_mem_nil, or_false] at hru
                  rcases hru with h | h | h
                  · exact hu'v h.symm
                  · exact huv.ne h.symm
                  · exact hvy.ne h
              · exact absurd rfl hzx)
          (by rw [walk2_edgeSet, hMr1_union, walk2_edgeSet, Set.disjoint_left]
              intro e h1 h2
              rcases h2 with ⟨h2a | ⟨h2b, _⟩, _⟩
              · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2a

                rcases h1 with rfl | rfl <;> rcases h2a with h | h <;>
                · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
                  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
                  all_goals first | exact huv.ne ha | exact huv.ne.symm ha | exact huv.ne hb | exact huv.ne.symm hb
                                  | exact hv'u ha | exact hv'u hb | exact hu'v ha.symm | exact hu'v hb.symm
                                  | exact hu'v' ha.symm | exact hu'v' hb.symm | exact hu'x ha.symm | exact hu'x hb.symm
                                  | exact hv'y ha | exact hv'y hb | exact hxy ha | exact hxy.symm ha | exact hxy hb | exact hxy.symm hb
                                  | exact hux.ne ha | exact hux.ne.symm ha | exact hux.ne hb | exact hux.ne.symm hb
                                  | exact hvy.ne ha | exact hvy.ne.symm ha | exact hvy.ne hb | exact hvy.ne.symm hb
              · exact hnot_in_rest e (by rcases h1 with rfl | rfl <;> simp [Sym2.eq_swap])
                  (by rw [hM_split_union]; exact Or.inr h2b))
      have hQxy_Mr2 : Disjoint Qxy.walk.toSubgraph.edgeSet (edgeUnion Mr2) := by
        rw [hQxy_edge, hMr2_union, walk2_edgeSet, hMr1_union, walk2_edgeSet, Set.disjoint_left]
        intro e h1 h2
        rcases h1 with h1a | ⟨h1b, _⟩ <;> rcases h2 with h2a | ⟨h2b | ⟨h2c, _⟩, _⟩
        · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1a h2a

          rcases h1a with rfl | rfl | rfl <;> rcases h2a with h | h <;>
          · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
            rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
            all_goals first | exact huv.ne ha | exact huv.ne.symm ha | exact huv.ne hb | exact huv.ne.symm hb
                            | exact hv'x ha.symm | exact hv'x hb.symm | exact hv'u ha.symm | exact hv'u hb.symm
                            | exact hv'y ha.symm | exact hv'y hb.symm | exact hxy ha | exact hxy.symm ha | exact hxy hb | exact hxy.symm hb
                            | exact hux.ne ha | exact hux.ne.symm ha | exact hux.ne hb | exact hux.ne.symm hb
                            | exact hvx.ne ha | exact hvx.ne.symm ha | exact hvx.ne hb | exact hvx.ne.symm hb
                            | exact hvy.ne ha | exact hvy.ne.symm ha | exact hvy.ne hb | exact hvy.ne.symm hb
        · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1a h2b

          rcases h1a with rfl | rfl | rfl <;> rcases h2b with h | h <;>
          · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
            rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
            all_goals first | exact huv.ne ha | exact huv.ne.symm ha | exact huv.ne hb | exact huv.ne.symm hb
                            | exact hu'x ha.symm | exact hu'x hb.symm | exact hu'v ha.symm | exact hu'v hb.symm
                            | exact hu'y ha.symm | exact hu'y hb.symm | exact hxy ha | exact hxy.symm ha | exact hxy hb | exact hxy.symm hb
                            | exact hux.ne ha | exact hux.ne.symm ha | exact hux.ne hb | exact hux.ne.symm hb
                            | exact huy.ne ha | exact huy.ne.symm ha | exact huy.ne hb | exact huy.ne.symm hb
                            | exact hvy.ne ha | exact hvy.ne.symm ha | exact hvy.ne hb | exact hvy.ne.symm hb
        · exact hnot_in_rest e (by rcases h1a with rfl | rfl | rfl <;> simp [Sym2.eq_swap])
            (by rw [hM_split_union]; exact Or.inr h2c)
        · exact hnot_in_rest e (by rcases h2a with rfl | rfl <;> simp [Sym2.eq_swap])
            (by rw [hM_split_union]; exact Or.inl h1b)
        · exact hnot_in_rest e (by rcases h2b with rfl | rfl <;> simp [Sym2.eq_swap])
            (by rw [hM_split_union]; exact Or.inl h1b)
        · exact Set.disjoint_left.mp hP_disj h1b h2c
      apply hsub_helper (Qxy :: Mr2) (by simp; omega)
      · exact pairwiseEdgeDisj_cons_of_disjoint hMr2_pd hQxy_Mr2
      · rw [edgeUnion_cons, hQxy_edge, hMr2_union, walk2_edgeSet, hMr1_union, walk2_edgeSet]
        ext e
        simp only [Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro (((rfl | rfl | rfl) | ⟨hPe, hne_xy⟩) | (rfl | rfl) | ⟨(rfl | rfl) | ⟨hm, hne_uy⟩, hne_vx⟩)
          · exact Or.inl (by simp [Sym2.eq_swap])
          · exact Or.inl (by simp)
          · exact Or.inl (by simp)
          · have hmM : e ∈ edgeUnion M := by rw [hM_split_union]; exact Or.inl hPe
            rw [hM_edge] at hmM
            rcases hmM with hG | (rfl | rfl | rfl)
            · exact Or.inr hG
            · exact absurd hPe (fun h => Set.disjoint_left.mp hP_disj h hu'y_in_rest)
            · exact absurd hPe (fun h => Set.disjoint_left.mp hP_disj h hv'x_in_rest)
            · exact absurd rfl hne_xy
          · exact Or.inl (by simp [Sym2.eq_swap])
          · exact Or.inl (by simp)
          · exact Or.inl (by simp [Sym2.eq_swap])
          · exact Or.inl (by simp)
          · have hmM : e ∈ edgeUnion M := by rw [hM_split_union]; exact Or.inr hm
            rw [hM_edge] at hmM
            rcases hmM with hG | (rfl | rfl | rfl)
            · exact Or.inr hG
            · exact absurd rfl hne_uy
            · exact absurd rfl hne_vx
            · exact absurd hxy_in_P (fun h => Set.disjoint_left.mp hP_disj h hm)
        · rintro ((rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hG)
          · exact Or.inl (Or.inl (Or.inr (Or.inl rfl)))
          · exact Or.inl (Or.inl (Or.inl Sym2.eq_swap))
          · exact Or.inr (Or.inr ⟨Or.inl (Or.inr rfl), hE₂_ne.2.1 |> fun _ => by
              intro h; simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
              rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hv'u h1.symm; exact hux.ne h1⟩)
          · exact Or.inr (Or.inr ⟨Or.inl (Or.inl Sym2.eq_swap), by
              intro h; simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
              rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hv'u h1.symm; exact hux.ne h1⟩)
          · exact Or.inr (Or.inl (Or.inr rfl))
          · exact Or.inl (Or.inl (Or.inr (Or.inr rfl)))
          · exact Or.inr (Or.inl (Or.inl Sym2.eq_swap))
          · have hmM : e ∈ edgeUnion M := by rw [hM_edge]; exact Or.inl hG
            rw [hM_split_union] at hmM
            rcases hmM with hPe | hm
            · exact Or.inl (Or.inr ⟨hPe, by rintro rfl; exact hnot_xy hG.1⟩)
            · exact Or.inr (Or.inr ⟨Or.inr ⟨hm, by rintro rfl; exact hnot_u'y hG.1⟩,
                by rintro rfl; exact hnot_v'x hG.1⟩)





/-- Helper for `C₃` Case 1: when `¬ G.Adj u' y` and `¬ G.Adj v' x`. -/
private lemma reduce_C3_add_two {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hMax : ∀ z, G.degree z ≤ 5) (ih : SmallerFloor (Fintype.card V))
    (u v x y u' v' : V)
    (huv : G.Adj u v) (hdu : G.degree u = 4) (hdv : G.degree v = 4)
    (hux : G.Adj u x) (huy : G.Adj u y) (huu' : G.Adj u u')
    (hvx : G.Adj v x) (hvy : G.Adj v y) (hvv' : G.Adj v v')
    (hxy : x ≠ y) (hu'x : u' ≠ x) (hu'y : u' ≠ y) (hu'v : u' ≠ v)
    (hv'x : v' ≠ x) (hv'y : v' ≠ y) (hv'u : v' ≠ u) (hu'v' : u' ≠ v')
    (hnot_u'y : ¬ G.Adj u' y) (hnot_v'x : ¬ G.Adj v' x) :
    IsFloorGood G := by
  classical
  let S : Set V := {z : V | z ≠ u ∧ z ≠ v}
  have ⟨hNu, hNv, hinc⟩ := c3_incident_edges G u v x y u' v' huv hdu hdv hux huy huu' hvx hvy hvv'
    hxy hu'x hu'y hu'v hv'x hv'y hv'u
  let xS : S := ⟨x, hux.ne.symm, hvx.ne.symm⟩
  let yS : S := ⟨y, huy.ne.symm, hvy.ne.symm⟩
  let u'S : S := ⟨u', huu'.ne.symm, hu'v⟩
  let v'S : S := ⟨v', hv'u, hvv'.ne.symm⟩
  let E₁ : Set (Sym2 V) := {s(u', y), s(v', x)}
  let H₁ : SimpleGraph S := induceAdd G S E₁
  have hcard : Fintype.card S < Fintype.card V := by
    have hcv : Fintype.card S + 2 = Fintype.card V := card_subtype_ne2 huv.ne; omega
  have hcv : Fintype.card S + 2 = Fintype.card V := card_subtype_ne2 huv.ne
  by_cases hH₁_conn : H₁.Connected
  · -- Subcase 1a: `H₁ = G - {u, v} + u'y + v'x` is connected!
    have hH₁_deg : ∀ z : S, H₁.degree z ≤ 5 := by
      intro z
      by_cases hzx : z = xS
      · subst hzx
        have hle := degree_induce_add_le G H₁ xS {u, v} {v'S}
          (by intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl; exact ⟨hux.symm, fun h => h.1 rfl⟩; exact ⟨hvx.symm, fun h => h.2 rfl⟩)
          (by intro w hw hnot; rcases hw.2 with h1 | h2; exact absurd h1 hnot
              simp only [E₁, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff',
                Prod.mk.injEq, Prod.swap_prod_mk] at h2
              rcases h2 with (⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨_, h⟩)
              · exact absurd h.symm hu'x
              · exact absurd h hxy
              · exact absurd h.symm hv'x
              · exact Finset.mem_singleton.mpr (Subtype.ext h))
        rw [Finset.card_pair huv.ne, Finset.card_singleton] at hle; have := hMax xS.val; omega
      · by_cases hzy : z = yS
        · subst hzy
          have hle := degree_induce_add_le G H₁ yS {u, v} {u'S}
            (by intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                rcases hw with rfl | rfl; exact ⟨huy.symm, fun h => h.1 rfl⟩; exact ⟨hvy.symm, fun h => h.2 rfl⟩)
            (by intro w hw hnot; rcases hw.2 with h1 | h2; exact absurd h1 hnot
                simp only [E₁, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff',
                  Prod.mk.injEq, Prod.swap_prod_mk] at h2
                rcases h2 with (⟨h, _⟩ | ⟨_, h⟩) | (⟨h, _⟩ | ⟨h, _⟩)
                · exact absurd h.symm hu'y
                · exact Finset.mem_singleton.mpr (Subtype.ext h)
                · exact absurd h.symm hv'y
                · exact absurd h hxy.symm)
          rw [Finset.card_pair huv.ne, Finset.card_singleton] at hle; have := hMax yS.val; omega
        · by_cases hzu' : z = u'S
          · subst hzu'
            have hle := degree_induce_add_le G H₁ u'S {u} {yS}
              (by intro w hw; simp only [Finset.mem_singleton] at hw; subst hw; exact ⟨huu'.symm, fun h => h.1 rfl⟩)
              (by intro w hw hnot; rcases hw.2 with h1 | h2; exact absurd h1 hnot
                  simp only [E₁, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff',
                    Prod.mk.injEq, Prod.swap_prod_mk] at h2
                  rcases h2 with (⟨_, h⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩)
                  · exact Finset.mem_singleton.mpr (Subtype.ext h)
                  · exact absurd h hu'y
                  · exact absurd h hu'v'
                  · exact absurd h hu'x)
            simp only [Finset.card_singleton] at hle; have := hMax u'S.val; omega
          · by_cases hzv' : z = v'S
            · subst hzv'
              have hle := degree_induce_add_le G H₁ v'S {v} {xS}
                (by intro w hw; simp only [Finset.mem_singleton] at hw; subst hw; exact ⟨hvv'.symm, fun h => h.2 rfl⟩)
                (by intro w hw hnot; rcases hw.2 with h1 | h2; exact absurd h1 hnot
                    simp only [E₁, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff',
                      Prod.mk.injEq, Prod.swap_prod_mk] at h2
                    rcases h2 with (⟨h, _⟩ | ⟨h, _⟩) | (⟨_, h⟩ | ⟨h, _⟩)
                    · exact absurd h hu'v'.symm
                    · exact absurd h hv'y
                    · exact Finset.mem_singleton.mpr (Subtype.ext h)
                    · exact absurd h hv'x)
              simp only [Finset.card_singleton] at hle; have := hMax v'S.val; omega
            · have hle := degree_induce_add_le G H₁ z ∅ ∅ (by simp)
                (by intro w hw hnot; rcases hw.2 with h1 | h2; exact absurd h1 hnot
                    simp only [E₁, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff',
                      Prod.mk.injEq, Prod.swap_prod_mk] at h2
                    rcases h2 with (⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩)
                    · exact absurd (Subtype.ext h) hzu'
                    · exact absurd (Subtype.ext h) hzy
                    · exact absurd (Subtype.ext h) hzv'
                    · exact absurd (Subtype.ext h) hzx)
              simp only [Finset.card_empty, add_zero] at hle; have := hMax z.val; omega
    by_cases hExc : IsExc5 H₁
    · have hS4 : 4 ≤ Fintype.card S := by
        have hcard4 : ({xS, yS, u'S, v'S} : Finset S).card = 4 := by
          rw [Finset.card_insert_of_notMem (by simp [xS, yS, u'S, v'S, Subtype.ext_iff, hxy, hu'x.symm, hv'x.symm]),
              Finset.card_insert_of_notMem (by simp [yS, u'S, v'S, Subtype.ext_iff, hu'y.symm, hv'y.symm]),
              Finset.card_pair (by simp [u'S, v'S, Subtype.ext_iff, hu'v'])]
        rw [← hcard4]; exact Finset.card_le_univ _
      rw [isExc5_iff_card] at hExc
      rcases hExc with ⟨h3, _⟩ | ⟨hcard5, hge9⟩
      · omega
      · have hH1_im : Sym2.map Subtype.val '' H₁.edgeSet = {e ∈ G.edgeSet | u ∉ e ∧ v ∉ e} ∪ E₁ :=
          edgeSet_induceAdd_ne2 G u v E₁ (by
            intro e he; rcases he with rfl | rfl
            · simp [huu'.ne, hu'v.symm, huy.ne, hvy.ne, hu'y]
            · simp [hv'u.symm, hvv'.ne, hux.ne, hvx.ne, hv'x])
        have hne_ab : s(u', y) ≠ s(v', x) := by
          intro h; simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
          rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hu'v' h1; exact hu'x h1
        have hinc' : {e ∈ G.edgeSet | u ∈ e ∨ v ∈ e} =
            {s(u, v), s(u, u'), s(u, y), s(u, x), s(v, v'), s(v, x), s(v, y)} := by
          rw [hinc]; ext e; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        exact card5_two_fake_finish G ih huv huu' huy hux hvv' hvx hvy
          hu'y hu'x hxy.symm hu'v hvy.ne.symm hvx.ne.symm
          hv'x hv'y hxy hv'u hux.ne.symm huy.ne.symm
          hnot_u'y hnot_v'x hne_ab hxy hcard5 H₁ rfl hH1_im hge9 hH₁_deg hinc'
    obtain ⟨Lh, hLh_dec, hLh_len⟩ := isFloorGood_of_isFloorOrExc (ih S H₁ hcard hH₁_conn hH₁_deg) hExc
    let Gplus := addEdges G E₁
    obtain ⟨M, hM_len, hM_pd, hM_union, hM_supp, _⟩ :=
      lift_induced_decomp (induceAdd_map_addEdges G S E₁) hLh_dec
    have hM_edge : edgeUnion M = {e ∈ G.edgeSet | u ∉ e ∧ v ∉ e} ∪ E₁ := by
      rw [hM_union]
      exact edgeSet_induceAdd_ne2 G u v E₁ (by
        intro e he; rcases he with rfl | rfl
        · simp [huu'.ne, hu'v.symm, huy.ne, hvy.ne, hu'y]
        · simp [hv'u.symm, hvv'.ne, hux.ne, hvx.ne, hv'x])
    -- Step 1: replace `s(u', y)` by `u' - u - y` (fresh `{u}`)
    let r₁ : Gplus.Walk u' y := walk2 (le_addEdges G E₁ huu'.symm) (le_addEdges G E₁ huy)
    have hr₁_path : r₁.IsPath := walk2_isPath _ _ hu'y
    have hr₁_edge : r₁.toSubgraph.edgeSet = {s(u', u), s(u, y)} := walk2_edgeSet _ _
    have hu'y_ne_v'x : s(u', y) ≠ s(v', x) := by
      intro h; simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hu'v' h1; exact hu'x h1
    have hr₁_disj : Disjoint r₁.toSubgraph.edgeSet (edgeUnion M \ {s(u', y)}) := by
      rw [hr₁_edge, hM_edge, Set.disjoint_left]
      intro e he1 he2
      rcases he2 with ⟨⟨_, hnu, _⟩ | (h | h), hne⟩
      · rcases he1 with rfl | rfl
        · exact hnu (Sym2.mem_mk_right _ _)
        · exact hnu (Sym2.mem_mk_left _ _)
      · exact hne h
      · rw [h] at he1; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he1
        rcases he1 with heq | heq
        · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
          rcases heq with ⟨_, h1⟩ | ⟨h1, _⟩; exact hux.ne.symm h1; exact hv'u h1
        · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
          rcases heq with ⟨h1, _⟩ | ⟨_, h1⟩; exact hv'u h1; exact hux.ne.symm h1
    obtain ⟨M₁, hM₁_len, hM₁_pd, hM₁_union, hM₁_supp⟩ :=
      replace_edge_in_list M hM_pd S hM_supp (by rw [hM_edge]; exact Or.inr (Or.inl rfl))
        r₁ hr₁_path
        (by intro z hz hzu' hzy
            simp only [r₁, walk2, Walk.support_cons, Walk.support_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hz
            rcases hz with rfl | rfl | rfl
            · exact absurd rfl hzu'
            · exact fun h => h.1 rfl
            · exact absurd rfl hzy)
        hr₁_disj
    -- Step 2: replace `s(v', x)` by `v' - v - x` (fresh `{v}`, outside `S ∪ r₁.support`)
    let r₂ : Gplus.Walk v' x := walk2 (le_addEdges G E₁ hvv'.symm) (le_addEdges G E₁ hvx)
    have hr₂_path : r₂.IsPath := walk2_isPath _ _ hv'x
    have hr₂_edge : r₂.toSubgraph.edgeSet = {s(v', v), s(v, x)} := walk2_edgeSet _ _
    have hv'x_in_M1 : s(v', x) ∈ edgeUnion M₁ := by
      rw [hM₁_union, hM_edge]; exact Or.inr ⟨Or.inr (Or.inr rfl), hu'y_ne_v'x.symm⟩
    have hr₂_disj : Disjoint r₂.toSubgraph.edgeSet (edgeUnion M₁ \ {s(v', x)}) := by
      rw [hr₂_edge, hM₁_union, hr₁_edge, hM_edge, Set.disjoint_left]
      intro e he2 heM1
      rcases heM1 with ⟨heR1 | ⟨⟨_, _, hnv⟩ | (h | h), hne1⟩, hne2⟩
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he2 heR1
        rcases he2 with rfl | rfl <;> rcases heR1 with h | h <;>
        · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          all_goals first | exact huv.ne h1 | exact huv.ne.symm h1 | exact huv.ne h2 | exact huv.ne.symm h2
                          | exact hv'u h1 | exact hv'u h2 | exact hu'v h1.symm | exact hu'v h2.symm
                          | exact hux.ne.symm h1 | exact hux.ne.symm h2 | exact hvy.ne h1 | exact hvy.ne h2
      · rcases he2 with rfl | rfl
        · exact hnv (Sym2.mem_mk_right _ _)
        · exact hnv (Sym2.mem_mk_left _ _)
      · exact hne1 h
      · exact hne2 h
    obtain ⟨M₂, hM₂_len, hM₂_pd, hM₂_union, _⟩ :=
      replace_edge_in_list M₁ hM₁_pd (S ∪ {z | z ∈ r₁.support}) hM₁_supp hv'x_in_M1
        r₂ hr₂_path
        (by intro z hz hzv' hzx
            simp only [r₂, walk2, Walk.support_cons, Walk.support_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hz
            rcases hz with rfl | rfl | rfl
            · exact absurd rfl hzv'
            · rintro (hS | hr1)
              · exact hS.2 rfl
              · simp only [Set.mem_ofPred_eq, r₁, walk2, Walk.support_cons, Walk.support_nil,
                  List.mem_cons, List.not_mem_nil, or_false] at hr1
                rcases hr1 with h | h | h
                · exact hu'v h.symm
                · exact huv.ne h.symm
                · exact hvy.ne h
            · exact absurd rfl hzx)
        hr₂_disj
    -- Step 3: add `Q = x - u - v - y`!
    let q : Gplus.Walk x y := walk3 (le_addEdges G E₁ hux.symm) (le_addEdges G E₁ huv) (le_addEdges G E₁ hvy)
    have hq_path : q.IsPath := walk3_isPath _ _ _ hvx.ne.symm hxy huy.ne
    have hq_edge : q.toSubgraph.edgeSet = {s(x, u), s(u, v), s(v, y)} := walk3_edgeSet _ _ _
    let Q : PathPiece Gplus := ⟨x, y, q, hq_path, hxy⟩
    have hq_disj : Disjoint Q.walk.toSubgraph.edgeSet (edgeUnion M₂) := by
      change Disjoint q.toSubgraph.edgeSet (edgeUnion M₂)
      rw [hq_edge, hM₂_union, hr₂_edge, hM₁_union, hr₁_edge, hM_edge, Set.disjoint_left]
      intro e heq heM2
      rcases heM2 with heR2 | ⟨heR1 | ⟨⟨_, hnu, hnv⟩ | (h | h), hne1⟩, hne2⟩
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at heq heR2

        rcases heq with rfl | rfl | rfl <;> rcases heR2 with h | h <;>
        · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          all_goals first | exact huv.ne h1 | exact huv.ne.symm h1 | exact huv.ne h2 | exact huv.ne.symm h2
                          | exact hv'u h1.symm | exact hv'u h2.symm | exact hv'x h1.symm | exact hv'x h2.symm
                          | exact hv'y h1.symm | exact hv'y h2.symm | exact hxy h1 | exact hxy.symm h1
                          | exact hxy h2 | exact hxy.symm h2 | exact hux.ne h1 | exact hux.ne.symm h1
                          | exact hux.ne h2 | exact hux.ne.symm h2 | exact hvy.ne h1 | exact hvy.ne.symm h1
                          | exact hvy.ne h2 | exact hvy.ne.symm h2 | exact hvx.ne h1 | exact hvx.ne.symm h1
                          | exact hvx.ne h2 | exact hvx.ne.symm h2
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at heq heR1

        rcases heq with rfl | rfl | rfl <;> rcases heR1 with h | h <;>
        · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          all_goals first | exact huv.ne h1 | exact huv.ne.symm h1 | exact huv.ne h2 | exact huv.ne.symm h2
                          | exact hu'v h1.symm | exact hu'v h2.symm | exact hu'x h1.symm | exact hu'x h2.symm
                          | exact hu'y h1.symm | exact hu'y h2.symm | exact hxy h1 | exact hxy.symm h1
                          | exact hxy h2 | exact hxy.symm h2 | exact hux.ne h1 | exact hux.ne.symm h1
                          | exact hux.ne h2 | exact hux.ne.symm h2 | exact hvy.ne h1 | exact hvy.ne.symm h1
                          | exact hvy.ne h2 | exact hvy.ne.symm h2 | exact huy.ne h1 | exact huy.ne.symm h1
                          | exact huy.ne h2 | exact huy.ne.symm h2
      · rcases heq with rfl | rfl | rfl
        · exact hnu (Sym2.mem_mk_right _ _)
        · exact hnu (Sym2.mem_mk_left _ _)
        · exact hnv (Sym2.mem_mk_left _ _)
      · exact hne1 h
      · exact hne2 h
    have hfinal_union : edgeUnion (Q :: M₂) = G.edgeSet := by
      rw [edgeUnion_cons]
      change q.toSubgraph.edgeSet ∪ edgeUnion M₂ = G.edgeSet
      rw [hq_edge, hM₂_union, hr₂_edge, hM₁_union, hr₁_edge, hM_edge]
      ext e
      simp only [Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ((rfl | rfl | rfl) | (rfl | rfl) | ⟨(rfl | rfl) | ⟨⟨heG, _⟩ | (rfl | rfl), hne1⟩, hne2⟩)
        · exact hux.symm
        · exact huv
        · exact hvy
        · exact hvv'.symm
        · exact hvx
        · exact huu'.symm
        · exact huy
        · exact heG
        · exact absurd rfl hne1
        · exact absurd rfl hne2
      · intro heG
        by_cases huv_e : u ∈ e ∨ v ∈ e
        · have hm : e ∈ {e ∈ G.edgeSet | u ∈ e ∨ v ∈ e} := ⟨heG, huv_e⟩
          rw [hinc] at hm
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
          rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inl (Or.inr (Or.inl rfl))
          · exact Or.inl (Or.inl Sym2.eq_swap)
          · exact Or.inr (Or.inr ⟨Or.inl (Or.inr rfl), by
              intro h; simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
              rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hv'u h1.symm; exact hux.ne h1⟩)
          · exact Or.inr (Or.inr ⟨Or.inl (Or.inl Sym2.eq_swap), by
              intro h; simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
              rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hv'u h1.symm; exact hux.ne h1⟩)
          · exact Or.inr (Or.inl (Or.inr rfl))
          · exact Or.inl (Or.inr (Or.inr rfl))
          · exact Or.inr (Or.inl (Or.inl Sym2.eq_swap))
        · push Not at huv_e
          refine Or.inr (Or.inr ⟨Or.inr ⟨Or.inl ⟨heG, huv_e⟩, ?_⟩, ?_⟩)
          · rintro rfl; exact hnot_u'y heG
          · rintro rfl; exact hnot_v'x heG
    obtain ⟨L, hL_dec, hL_len⟩ :=
      cast_decomp_of_edgeUnion_eq (Q :: M₂) (pairwiseEdgeDisj_cons_of_disjoint hM₂_pd hq_disj) hfinal_union
    refine ⟨L, hL_dec, ?_⟩
    simp only [List.length_cons] at hL_len; omega
  · exact reduce_C3_add_two_disc G hConn hMax ih u v x y u' v' huv hdu hdv hux huy huu' hvx hvy hvv'
      hxy hu'x hu'y hu'v hv'x hv'y hv'u hu'v' hnot_u'y hnot_v'x hH₁_conn

/-- **Claim 3 (`reduce_C3`)**: An edge `uv` with `G.degree u = 4`, `G.degree v = 4`, and
precisely 2 common neighbors `x, y` (and distinct other neighbors `u', v'`) is reducible! -/
private theorem reduce_C3 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hMax : ∀ z, G.degree z ≤ 5)
    (ih : SmallerFloor (Fintype.card V))
    (u v x y u' v' : V)
    (huv : G.Adj u v) (hdu : G.degree u = 4) (hdv : G.degree v = 4)
    (hux : G.Adj u x) (huy : G.Adj u y) (huu' : G.Adj u u')
    (hvx : G.Adj v x) (hvy : G.Adj v y) (hvv' : G.Adj v v')
    (hxy : x ≠ y) (hu'x : u' ≠ x) (hu'y : u' ≠ y) (hu'v : u' ≠ v)
    (hv'x : v' ≠ x) (hv'y : v' ≠ y) (hv'u : v' ≠ u) (hu'v' : u' ≠ v') :
    IsFloorGood G := by
  classical
  let S : Set V := {z : V | z ≠ u ∧ z ≠ v}
  have ⟨hNu, hNv, hinc⟩ := c3_incident_edges G u v x y u' v' huv hdu hdv hux huy huu' hvx hvy hvv'
    hxy hu'x hu'y hu'v hv'x hv'y hv'u
  let xS : S := ⟨x, hux.ne.symm, hvx.ne.symm⟩
  let yS : S := ⟨y, huy.ne.symm, hvy.ne.symm⟩
  let u'S : S := ⟨u', huu'.ne.symm, hu'v⟩
  let v'S : S := ⟨v', hv'u, hvv'.ne.symm⟩
  -- Helper: connectivity of `induceAdd G S E` when `{xS, yS, u'S, v'S}` is mutually reachable in it!
  have hconn_of_4 : ∀ (E : Set (Sym2 V)),
      (∀ b ∈ ({xS, yS, u'S, v'S} : Set S), (induceAdd G S E).Reachable b xS) →
      (induceAdd G S E).Connected := by
    intro E hto
    apply connected_of_anchors hConn (H := induceAdd G S E) (fun _ _ h => ⟨ne_of_apply_ne Subtype.val h.ne, Or.inl h⟩)
      (B := {xS, yS, u'S, v'S}) ⟨xS, Or.inl rfl⟩
    · intro b₁ hb₁ b₂ hb₂; exact (hto b₁ hb₁).trans (hto b₂ hb₂).symm
    · intro z w hw hzw
      have hwuv : w = u ∨ w = v := by by_contra h; push Not at h; exact hw h
      rcases hwuv with rfl | rfl
      · rcases (hNu z.val).mp hzw.symm with h | h | h | h
        · exact absurd h z.property.2
        · exact Or.inl (Subtype.ext h)
        · exact Or.inr (Or.inl (Subtype.ext h))
        · exact Or.inr (Or.inr (Or.inl (Subtype.ext h)))
      · rcases (hNv z.val).mp hzw.symm with h | h | h | h
        · exact absurd h z.property.1
        · exact Or.inl (Subtype.ext h)
        · exact Or.inr (Or.inl (Subtype.ext h))
        · exact Or.inr (Or.inr (Or.inr (Subtype.ext h)))
  -- Case split on the 4 edges `xu'`, `u'y`, `yv'`, `v'x`!
  by_cases h1 : G.Adj x u' <;> by_cases h2 : G.Adj u' y <;> by_cases h3 : G.Adj y v' <;> by_cases h4 : G.Adj v' x
  · -- All 4 edges present: `G' = G - {u, v}` is connected!
    let H : SimpleGraph S := induceAdd G S ∅
    have hH_conn : H.Connected := hconn_of_4 ∅ (by
      have a1 : H.Adj xS u'S := ⟨ne_of_apply_ne Subtype.val hu'x.symm, Or.inl h1⟩
      have a2 : H.Adj u'S yS := ⟨ne_of_apply_ne Subtype.val hu'y, Or.inl h2⟩
      have a4 : H.Adj v'S xS := ⟨ne_of_apply_ne Subtype.val hv'x, Or.inl h4⟩
      intro b hb; rcases hb with rfl | rfl | rfl | rfl
      · exact SimpleGraph.Reachable.rfl
      · exact a2.symm.reachable.trans a1.symm.reachable
      · exact a1.symm.reachable
      · exact a4.reachable)
    have hH_deg : ∀ z : S, H.degree z ≤ 5 := by
      intro z
      have hle := degree_induce_add_le G H z ∅ ∅ (by simp)
        (by intro w hw hnot; rcases hw.2 with h | h; exact absurd h hnot; exact h.elim)
      simp only [Finset.card_empty, add_zero] at hle; have := hMax z.val; omega
    have hcard : Fintype.card S < Fintype.card V := by
      have hcv : Fintype.card S + 2 = Fintype.card V := card_subtype_ne2 huv.ne; omega
    by_cases hExc : IsExc5 H
    · have hS4 : ({xS, yS, u'S, v'S} : Finset S).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [xS, yS, u'S, v'S, Subtype.ext_iff, hxy, hu'x.symm, hv'x.symm]),
            Finset.card_insert_of_notMem (by simp [yS, u'S, v'S, Subtype.ext_iff, hu'y.symm, hv'y.symm]),
            Finset.card_pair (by simp [u'S, v'S, Subtype.ext_iff, hu'v'])]
      have hS_ge4 : 4 ≤ Fintype.card S := by rw [← hS4]; exact Finset.card_le_univ _
      rw [isExc5_iff_card] at hExc
      rcases hExc with ⟨h3, _⟩ | ⟨hcard5, hge9⟩
      · omega
      · have hdeg3_H : ∀ (t : S), G.Adj u t.val → G.Adj v t.val → H.degree t ≤ 3 := by
          intro t hut hvt
          have hle := degree_induce_add_le G H t {u, v} ∅
            (by intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                rcases hw with rfl | rfl
                · exact ⟨hut.symm, fun h => h.1 rfl⟩
                · exact ⟨hvt.symm, fun h => h.2 rfl⟩)
            (by intro w hw hnot; rcases hw.2 with h | h; exact absurd h hnot; exact h.elim)
          rw [Finset.card_pair huv.ne, Finset.card_empty] at hle; have := hMax t.val; omega
        have hdxH : H.degree xS ≤ 3 := hdeg3_H xS hux hvx
        have hdyH : H.degree yS ≤ 3 := hdeg3_H yS huy hvy
        have hH_e9 : H.edgeFinset.card = 9 := card_edges_eq_9_of_deg_le_3 H hcard5 hge9 hdxH
        have hR1 : (Finset.univ \ ({xS, yS, u'S, v'S} : Finset S)).card = 1 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard5, hS4]
        obtain ⟨zS, hzSeq⟩ := Finset.card_eq_one.mp hR1
        have hz_not4 : zS ≠ xS ∧ zS ≠ yS ∧ zS ≠ u'S ∧ zS ≠ v'S := by
          have hm : zS ∈ Finset.univ \ ({xS, yS, u'S, v'S} : Finset S) := hzSeq ▸ Finset.mem_singleton_self zS
          have hns := (Finset.mem_sdiff.mp hm).2
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hns
          exact ⟨hns.1, hns.2.1, hns.2.2.1, hns.2.2.2⟩
        have hz_v : zS.val ≠ x ∧ zS.val ≠ y ∧ zS.val ≠ u' ∧ zS.val ≠ v' :=
          ⟨fun h => hz_not4.1 (Subtype.ext h), fun h => hz_not4.2.1 (Subtype.ext h),
           fun h => hz_not4.2.2.1 (Subtype.ext h), fun h => hz_not4.2.2.2 (Subtype.ext h)⟩
        have hv'z_H : H.Adj v'S zS := by
          by_contra hn
          have hdv'H : H.degree v'S ≤ 3 := by
            have hsub : H.neighborFinset v'S ⊆ Finset.univ \ {v'S, zS} := by
              intro w hw
              have hadj : H.Adj v'S w := (mem_neighborFinset H v'S w).mp hw
              refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, ?_⟩
              simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (rfl | rfl)
              · exact hadj.ne rfl
              · exact hn hadj
            have hle := Finset.card_le_card hsub
            rw [H.card_neighborFinset_eq_degree, Finset.card_sdiff_of_subset (Finset.subset_univ _),
                Finset.card_univ, hcard5, Finset.card_pair hz_not4.2.2.2.symm] at hle
            exact hle
          have hnot := not_isExc5_of_three_deg_le_3 H hcard5
            (show xS ≠ yS from fun h => hxy (congrArg Subtype.val h))
            (show xS ≠ v'S from fun h => hv'x.symm (congrArg Subtype.val h))
            (show yS ≠ v'S from fun h => hv'y.symm (congrArg Subtype.val h))
            hdxH hdyH hdv'H
          exact hnot ((isExc5_iff_card H).mpr (Or.inr ⟨hcard5, hge9⟩))
        have hv'z_G : G.Adj v' zS.val := hv'z_H.2.elim id False.elim
        let H' : SimpleGraph S := delEdges H {s(v'S, zS)}
        have hH'_e8 : H'.edgeFinset.card = 8 := by
          have h8 : H'.edgeFinset.card + 1 = H.edgeFinset.card := card_edgeFinset_delEdges_single H hv'z_H; omega
        have hH'_conn : H'.Connected := connected_of_card5_ge7 H' hcard5 (by omega)
        have hH'_deg : ∀ z : S, H'.degree z ≤ 5 := fun z => by
          have hle : H'.degree z ≤ H.degree z := by
            rw [← H'.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree]
            exact Finset.card_le_card fun w hw =>
              (mem_neighborFinset H z w).mpr (delEdges_le H _ ((mem_neighborFinset H' z w).mp hw))
          exact le_trans hle (hH_deg z)
        have hH'_not_exc : ¬ IsExc5 H' := by
          rw [isExc5_iff_card]; rintro (⟨h3, _⟩ | ⟨_, h9⟩) <;> omega
        obtain ⟨Lh', hLh'_dec, hLh'_len⟩ :=
          isFloorGood_of_isFloorOrExc (ih S H' hcard hH'_conn hH'_deg) hH'_not_exc
        let fH' : H' →g G := { toFun := Subtype.val, map_rel' := fun h => h.1.2.elim id False.elim }
        let M : List (PathPiece G) := Lh'.map (PathPiece.map fH' Subtype.val_injective)
        have hM_len : M.length = Lh'.length := List.length_map _
        have hM_pd : PairwiseEdgeDisj M := hLh'_dec.1.map fH' Subtype.val_injective
        have hH_im : Sym2.map Subtype.val '' H.edgeSet = {e ∈ G.edgeSet | u ∉ e ∧ v ∉ e} :=
          (edgeSet_induceAdd_ne2 G u v ∅ (by simp)).trans (Set.union_empty _)
        have hM_edge : edgeUnion M = {e ∈ G.edgeSet | u ∉ e ∧ v ∉ e} \ {s(v', zS.val)} := by
          rw [edgeUnion_map, hLh'_dec.2, delEdges_edgeSet]
          change Sym2.map Subtype.val '' (H.edgeSet \ {s(v'S, zS)}) = _
          rw [Set.image_sdiff (sym2_map_injective Subtype.val_injective), hH_im]
          congr 1; ext e; simp [Sym2.map_mk, v'S]
        have hM_supp : ∀ P ∈ M, ∀ z ∈ P.walk.support, z ∈ S := by
          intro P hP t ht
          rcases List.mem_map.mp hP with ⟨Q, _, rfl⟩
          rw [PathPiece.map_support, List.mem_map] at ht
          rcases ht with ⟨w, _, rfl⟩; exact w.property
        have hne_xu'_v'z : s(x, u') ≠ s(v', zS.val) := by
          intro h; simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
          rcases h with ⟨h', _⟩ | ⟨_, h'⟩; exact hv'x h'.symm; exact hu'v' h'
        have hxu'_in_M : s(x, u') ∈ edgeUnion M := by
          rw [hM_edge]; exact ⟨⟨h1, by simp [hux.ne, huu'.ne], by simp [hvx.ne, hu'v.symm]⟩, hne_xu'_v'z⟩
        let r : G.Walk x u' := walk3 hvx.symm huv.symm huu'
        have hr_path : r.IsPath := walk3_isPath _ _ _ hux.ne.symm hu'x.symm hu'v.symm
        have hr_edge : r.toSubgraph.edgeSet = {s(x, v), s(v, u), s(u, u')} := walk3_edgeSet _ _ _
        have hr_disj : Disjoint r.toSubgraph.edgeSet (edgeUnion M \ {s(x, u')}) := by
          rw [hr_edge, hM_edge, Set.disjoint_left]
          intro e he1 he2
          rcases he1 with rfl | rfl | rfl
          · exact he2.1.1.2.2 (Sym2.mem_mk_right _ _)
          · exact he2.1.1.2.2 (Sym2.mem_mk_left _ _)
          · exact he2.1.1.2.1 (Sym2.mem_mk_left _ _)
        obtain ⟨M₁, hM₁_len, hM₁_pd, hM₁_union, _⟩ :=
          replace_edge_in_list M hM_pd S hM_supp hxu'_in_M r hr_path
            (by intro z hz hzx hzu'
                simp only [r, walk3, walk2, Walk.support_cons, Walk.support_nil, List.mem_cons,
                  List.not_mem_nil, or_false] at hz
                rcases hz with rfl | rfl | rfl | rfl
                · exact absurd rfl hzx
                · exact fun h => h.2 rfl
                · exact fun h => h.1 rfl
                · exact absurd rfl hzu')
            hr_disj
        let q : G.Walk u' v' := walk5 h1.symm hux.symm huy hvy.symm hvv'
        have hq_path : q.IsPath := walk5_isPath _ _ _ _ _ huu'.ne.symm hu'y hu'v hu'v'
          hxy hvx.ne.symm hv'x.symm huv.ne hv'u.symm hv'y.symm
        have hq_edge : q.toSubgraph.edgeSet = {s(u', x), s(x, u), s(u, y), s(y, v), s(v, v')} := walk5_edgeSet _ _ _ _ _
        have hz_not_q : zS.val ∉ q.support := by
          simp only [q, walk5, walk4, walk3, walk2, Walk.support_cons, Walk.support_nil,
            List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨hz_v.2.2.1, hz_v.1, zS.property.1, hz_v.2.1, zS.property.2, hz_v.2.2.2⟩
        obtain ⟨hq'_path, _, hq'_edge⟩ := extend_path_by_fresh_vertex q hq_path hv'z_G hz_not_q
        let Q' : PathPiece G := ⟨u', zS.val, q.concat hv'z_G, hq'_path, hz_v.2.2.1.symm⟩
        have hQ'_disj : Disjoint Q'.walk.toSubgraph.edgeSet (edgeUnion M₁) := by
          change Disjoint (q.concat hv'z_G).toSubgraph.edgeSet (edgeUnion M₁)
          rw [hq'_edge, hM₁_union, hr_edge, hM_edge, Set.disjoint_left]
          intro e heQ heM
          rcases heQ with rfl | heq
          · rcases heM with heR | ⟨⟨_, hndel⟩, _⟩
            · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at heR
              rcases heR with h | h | h <;>
              · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
                rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
                all_goals first
                  | exact hv'x ha | exact hv'u ha | exact hu'v' ha.symm | exact hvv'.ne ha.symm
                  | exact zS.property.1 hb | exact zS.property.2 hb | exact zS.property.1 ha | exact zS.property.2 ha
                  | exact hv'x hb | exact hu'v' hb.symm | exact hv'u hb | exact hvv'.ne hb.symm
            · exact hndel rfl
          · rcases heM with heR | ⟨⟨⟨_, hnu, hnv⟩, _⟩, hne_xu'⟩
            · rw [hq_edge] at heq; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at heq heR
              rcases heq with rfl | rfl | rfl | rfl | rfl <;> rcases heR with h | h | h <;>
              · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
                rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
                all_goals first
                  | exact huv.ne ha | exact huv.ne.symm ha | exact huv.ne hb | exact huv.ne.symm hb
                  | exact hxy ha | exact hxy.symm ha | exact hxy hb | exact hxy.symm hb
                  | exact hu'x ha | exact hu'x.symm ha | exact hu'x hb | exact hu'x.symm hb
                  | exact hu'y ha | exact hu'y.symm ha | exact hu'y hb | exact hu'y.symm hb
                  | exact hu'v ha | exact hu'v.symm ha | exact hu'v hb | exact hu'v.symm hb
                  | exact hu'v' ha | exact hu'v'.symm ha | exact hu'v' hb | exact hu'v'.symm hb
                  | exact hv'x ha | exact hv'x.symm ha | exact hv'x hb | exact hv'x.symm hb
                  | exact hv'y ha | exact hv'y.symm ha | exact hv'y hb | exact hv'y.symm hb
                  | exact hv'u ha | exact hv'u.symm ha | exact hv'u hb | exact hv'u.symm hb
                  | exact hux.ne ha | exact hux.ne.symm ha | exact hux.ne hb | exact hux.ne.symm hb
                  | exact huy.ne ha | exact huy.ne.symm ha | exact huy.ne hb | exact huy.ne.symm hb
                  | exact hvx.ne ha | exact hvx.ne.symm ha | exact hvx.ne hb | exact hvx.ne.symm hb
                  | exact hvy.ne ha | exact hvy.ne.symm ha | exact hvy.ne hb | exact hvy.ne.symm hb
                  | exact huu'.ne ha | exact huu'.ne.symm ha | exact huu'.ne hb | exact huu'.ne.symm hb
                  | exact hvv'.ne ha | exact hvv'.ne.symm ha | exact hvv'.ne hb | exact hvv'.ne.symm hb
            · rw [hq_edge] at heq; rcases heq with rfl | rfl | rfl | rfl | rfl
              · exact hne_xu' Sym2.eq_swap
              · exact hnu (Sym2.mem_mk_right _ _)
              · exact hnu (Sym2.mem_mk_left _ _)
              · exact hnv (Sym2.mem_mk_right _ _)
              · exact hnv (Sym2.mem_mk_left _ _)
        refine ⟨Q' :: M₁, ⟨pairwiseEdgeDisj_cons_of_disjoint hM₁_pd hQ'_disj, ?_⟩, ?_⟩
        · rw [edgeUnion_cons]
          change (q.concat hv'z_G).toSubgraph.edgeSet ∪ edgeUnion M₁ = G.edgeSet
          rw [hq'_edge, hq_edge, hM₁_union, hr_edge, hM_edge]
          ext e
          simp only [Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ((rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl) | ⟨⟨⟨heG, _⟩, _⟩, _⟩)
            · exact hv'z_G
            · exact h1.symm
            · exact hux.symm
            · exact huy
            · exact hvy.symm
            · exact hvv'
            · exact hvx.symm
            · exact huv.symm
            · exact huu'
            · exact heG
          · intro heG
            by_cases huv_e : u ∈ e ∨ v ∈ e
            · have hm : e ∈ {e ∈ G.edgeSet | u ∈ e ∨ v ∈ e} := ⟨heG, huv_e⟩
              rw [hinc] at hm
              rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact Or.inr (Or.inl (Or.inr (Or.inl Sym2.eq_swap)))
              · exact Or.inl (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
              · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
              · exact Or.inr (Or.inl (Or.inr (Or.inr rfl)))
              · exact Or.inr (Or.inl (Or.inl Sym2.eq_swap))
              · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))))
              · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
            · push Not at huv_e
              by_cases hxu' : e = s(x, u')
              · subst hxu'; exact Or.inl (Or.inr (Or.inl Sym2.eq_swap))
              · by_cases hv'z : e = s(v', zS.val)
                · subst hv'z; exact Or.inl (Or.inl rfl)
                · exact Or.inr (Or.inr ⟨⟨⟨heG, huv_e⟩, hv'z⟩, hxu'⟩)
        · have hcv : Fintype.card S + 2 = Fintype.card V := card_subtype_ne2 huv.ne
          simp only [List.length_cons]; omega
    obtain ⟨Lh, hLh_dec, hLh_len⟩ := isFloorGood_of_isFloorOrExc (ih S H hcard hH_conn hH_deg) hExc
    obtain ⟨M, hM_len, hM_pd, hM_union, hM_supp, _⟩ :=
      lift_induced_decomp (H := H) (Gplus := G) (fun _ _ h => h.2.elim id False.elim) hLh_dec
    have hM_edge : edgeUnion M = {e ∈ G.edgeSet | u ∉ e ∧ v ∉ e} := by
      rw [hM_union]
      exact (edgeSet_induceAdd_ne2 G u v ∅ (by simp)).trans (Set.union_empty _)
    have hxu'_in_M : s(x, u') ∈ edgeUnion M := by
      rw [hM_edge]; exact ⟨h1, by simp [hux.ne, huu'.ne], by simp [hvx.ne, hu'v.symm]⟩
    let r : G.Walk x u' := walk3 hvx.symm huv.symm huu'
    have hr_path : r.IsPath := walk3_isPath _ _ _ hux.ne.symm hu'x.symm hu'v.symm
    have hr_edge : r.toSubgraph.edgeSet = {s(x, v), s(v, u), s(u, u')} := walk3_edgeSet _ _ _
    have hr_disj : Disjoint r.toSubgraph.edgeSet (edgeUnion M \ {s(x, u')}) := by
      rw [hr_edge, hM_edge, Set.disjoint_left]
      intro e he1 he2
      rcases he1 with rfl | rfl | rfl
      · exact he2.1.2.2 (Sym2.mem_mk_right _ _)
      · exact he2.1.2.2 (Sym2.mem_mk_left _ _)
      · exact he2.1.2.1 (Sym2.mem_mk_left _ _)
    obtain ⟨M₁, hM₁_len, hM₁_pd, hM₁_union, _⟩ :=
      replace_edge_in_list M hM_pd S hM_supp hxu'_in_M r hr_path
        (by intro z hz hzx hzu'
            simp only [r, walk3, walk2, Walk.support_cons, Walk.support_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hz
            rcases hz with rfl | rfl | rfl | rfl
            · exact absurd rfl hzx
            · exact fun h => h.2 rfl
            · exact fun h => h.1 rfl
            · exact absurd rfl hzu')
        hr_disj
    let q : G.Walk u' v' := walk5 h1.symm hux.symm huy hvy.symm hvv'
    have hq_path : q.IsPath := walk5_isPath _ _ _ _ _ huu'.ne.symm hu'y hu'v hu'v'
      hxy hvx.ne.symm hv'x.symm huv.ne hv'u.symm hv'y.symm
    have hq_edge : q.toSubgraph.edgeSet = {s(u', x), s(x, u), s(u, y), s(y, v), s(v, v')} := walk5_edgeSet _ _ _ _ _
    let Q : PathPiece G := ⟨u', v', q, hq_path, hu'v'⟩
    have hq_disj : Disjoint Q.walk.toSubgraph.edgeSet (edgeUnion M₁) := by
      change Disjoint q.toSubgraph.edgeSet (edgeUnion M₁)
      rw [hq_edge, hM₁_union, hr_edge, hM_edge, Set.disjoint_left]
      intro e heq heM
      rcases heM with heR | ⟨⟨_, hnu, hnv⟩, hne_xu'⟩
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at heq heR

        rcases heq with rfl | rfl | rfl | rfl | rfl <;> rcases heR with h | h | h <;>
        · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
          rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
          all_goals first | exact huv.ne ha | exact huv.ne.symm ha | exact huv.ne hb | exact huv.ne.symm hb
                          | exact hxy ha | exact hxy.symm ha | exact hxy hb | exact hxy.symm hb
                          | exact hu'x ha | exact hu'x.symm ha | exact hu'x hb | exact hu'x.symm hb
                          | exact hu'y ha | exact hu'y.symm ha | exact hu'y hb | exact hu'y.symm hb
                          | exact hu'v ha | exact hu'v.symm ha | exact hu'v hb | exact hu'v.symm hb
                          | exact hu'v' ha | exact hu'v'.symm ha | exact hu'v' hb | exact hu'v'.symm hb
                          | exact hv'x ha | exact hv'x.symm ha | exact hv'x hb | exact hv'x.symm hb
                          | exact hv'y ha | exact hv'y.symm ha | exact hv'y hb | exact hv'y.symm hb
                          | exact hv'u ha | exact hv'u.symm ha | exact hv'u hb | exact hv'u.symm hb
                          | exact hux.ne ha | exact hux.ne.symm ha | exact hux.ne hb | exact hux.ne.symm hb
                          | exact huy.ne ha | exact huy.ne.symm ha | exact huy.ne hb | exact huy.ne.symm hb
                          | exact hvx.ne ha | exact hvx.ne.symm ha | exact hvx.ne hb | exact hvx.ne.symm hb
                          | exact hvy.ne ha | exact hvy.ne.symm ha | exact hvy.ne hb | exact hvy.ne.symm hb
                          | exact huu'.ne ha | exact huu'.ne.symm ha | exact huu'.ne hb | exact huu'.ne.symm hb
                          | exact hvv'.ne ha | exact hvv'.ne.symm ha | exact hvv'.ne hb | exact hvv'.ne.symm hb
      · rcases heq with rfl | rfl | rfl | rfl | rfl
        · exact hne_xu' Sym2.eq_swap
        · exact hnu (Sym2.mem_mk_right _ _)
        · exact hnu (Sym2.mem_mk_left _ _)
        · exact hnv (Sym2.mem_mk_right _ _)
        · exact hnv (Sym2.mem_mk_left _ _)
    refine ⟨Q :: M₁, ⟨pairwiseEdgeDisj_cons_of_disjoint hM₁_pd hq_disj, ?_⟩, ?_⟩
    · rw [edgeUnion_cons]
      change q.toSubgraph.edgeSet ∪ edgeUnion M₁ = G.edgeSet
      rw [hq_edge, hM₁_union, hr_edge, hM_edge]
      ext e
      simp only [Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ((rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl) | ⟨⟨heG, _⟩, _⟩)
        · exact h1.symm
        · exact hux.symm
        · exact huy
        · exact hvy.symm
        · exact hvv'
        · exact hvx.symm
        · exact huv.symm
        · exact huu'
        · exact heG
      · intro heG
        by_cases huv_e : u ∈ e ∨ v ∈ e
        · have hm : e ∈ {e ∈ G.edgeSet | u ∈ e ∨ v ∈ e} := ⟨heG, huv_e⟩
          rw [hinc] at hm
          rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inr (Or.inl (Or.inr (Or.inl Sym2.eq_swap)))
          · exact Or.inl (Or.inr (Or.inl Sym2.eq_swap))
          · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inr (Or.inl (Or.inr (Or.inr rfl)))
          · exact Or.inr (Or.inl (Or.inl Sym2.eq_swap))
          · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap))))
          · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
        · push Not at huv_e
          by_cases hxu' : e = s(x, u')
          · subst hxu'; exact Or.inl (Or.inl Sym2.eq_swap)
          · exact Or.inr (Or.inr ⟨⟨heG, huv_e⟩, hxu'⟩)
    · have hcv : Fintype.card S + 2 = Fintype.card V := card_subtype_ne2 huv.ne; simp only [List.length_cons]; omega
  · -- 3 edges present (`h1, h2, h3`, missing `v'x`): add `x v'` = swap `(u, u') ↔ (v, v')`!
    apply reduce_C3_add_one G hMax ih v u x y v' u' huv.symm hdv hdu hvx hvy hvv' hux huy huu'
      hxy hv'x hv'y hv'u hu'x hu'y hu'v hu'v'.symm (fun h => h4 h.symm)
    -- Connectivity of `induceAdd G {z | z ≠ v ∧ z ≠ u} {s(x, v')}`:
    have hEq : {z : V | z ≠ v ∧ z ≠ u} = S := by ext z; exact and_comm
    let S' : Set V := {z : V | z ≠ v ∧ z ≠ u}
    let H' := induceAdd G S' {s(x, v')}
    apply connected_of_anchors hConn (H := H') (fun _ _ h => ⟨ne_of_apply_ne Subtype.val h.ne, Or.inl h⟩)
      (B := {⟨x, hvx.ne.symm, hux.ne.symm⟩, ⟨y, hvy.ne.symm, huy.ne.symm⟩,
        ⟨u', hu'v, huu'.ne.symm⟩, ⟨v', hvv'.ne.symm, hv'u⟩}) ⟨⟨x, hvx.ne.symm, hux.ne.symm⟩, Or.inl rfl⟩
    · have a1 : H'.Adj ⟨x, hvx.ne.symm, hux.ne.symm⟩ ⟨u', hu'v, huu'.ne.symm⟩ :=
        ⟨ne_of_apply_ne Subtype.val hu'x.symm, Or.inl h1⟩
      have a2 : H'.Adj ⟨u', hu'v, huu'.ne.symm⟩ ⟨y, hvy.ne.symm, huy.ne.symm⟩ :=
        ⟨ne_of_apply_ne Subtype.val hu'y, Or.inl h2⟩
      have a3 : H'.Adj ⟨y, hvy.ne.symm, huy.ne.symm⟩ ⟨v', hvv'.ne.symm, hv'u⟩ :=
        ⟨ne_of_apply_ne Subtype.val hv'y.symm, Or.inl h3⟩
      have hto : ∀ b ∈ ({⟨x, hvx.ne.symm, hux.ne.symm⟩, ⟨y, hvy.ne.symm, huy.ne.symm⟩,
          ⟨u', hu'v, huu'.ne.symm⟩, ⟨v', hvv'.ne.symm, hv'u⟩} : Set S'),
          H'.Reachable b ⟨x, hvx.ne.symm, hux.ne.symm⟩ := by
        intro b hb; rcases hb with rfl | rfl | rfl | rfl
        · exact SimpleGraph.Reachable.rfl
        · exact a2.symm.reachable.trans a1.symm.reachable
        · exact a1.symm.reachable
        · exact a3.symm.reachable.trans (a2.symm.reachable.trans a1.symm.reachable)
      intro b₁ hb₁ b₂ hb₂; exact (hto b₁ hb₁).trans (hto b₂ hb₂).symm
    · intro z w hw hzw
      have hwuv : w = u ∨ w = v := by by_contra h; push Not at h; exact hw ⟨h.2, h.1⟩
      rcases hwuv with rfl | rfl
      · rcases (hNu z.val).mp hzw.symm with h | h | h | h
        · exact absurd h z.property.1
        · exact Or.inl (Subtype.ext h)
        · exact Or.inr (Or.inl (Subtype.ext h))
        · exact Or.inr (Or.inr (Or.inl (Subtype.ext h)))
      · rcases (hNv z.val).mp hzw.symm with h | h | h | h
        · exact absurd h z.property.2
        · exact Or.inl (Subtype.ext h)
        · exact Or.inr (Or.inl (Subtype.ext h))
        · exact Or.inr (Or.inr (Or.inr (Subtype.ext h)))
  · -- 3 edges (`h1, h2, h4`, missing `yv'`): add `yv'` = swap `(u, u') ↔ (v, v')` and `x ↔ y`!
    apply reduce_C3_add_one G hMax ih v u y x v' u' huv.symm hdv hdu hvy hvx hvv' huy hux huu'
      hxy.symm hv'y hv'x hv'u hu'y hu'x hu'v hu'v'.symm h3
    let S' : Set V := {z : V | z ≠ v ∧ z ≠ u}
    let H' := induceAdd G S' {s(y, v')}
    apply connected_of_anchors hConn (H := H') (fun _ _ h => ⟨ne_of_apply_ne Subtype.val h.ne, Or.inl h⟩)
      (B := {⟨x, hvx.ne.symm, hux.ne.symm⟩, ⟨y, hvy.ne.symm, huy.ne.symm⟩,
        ⟨u', hu'v, huu'.ne.symm⟩, ⟨v', hvv'.ne.symm, hv'u⟩}) ⟨⟨x, hvx.ne.symm, hux.ne.symm⟩, Or.inl rfl⟩
    · have a1 : H'.Adj ⟨x, hvx.ne.symm, hux.ne.symm⟩ ⟨u', hu'v, huu'.ne.symm⟩ :=
        ⟨ne_of_apply_ne Subtype.val hu'x.symm, Or.inl h1⟩
      have a2 : H'.Adj ⟨u', hu'v, huu'.ne.symm⟩ ⟨y, hvy.ne.symm, huy.ne.symm⟩ :=
        ⟨ne_of_apply_ne Subtype.val hu'y, Or.inl h2⟩
      have a4 : H'.Adj ⟨v', hvv'.ne.symm, hv'u⟩ ⟨x, hvx.ne.symm, hux.ne.symm⟩ :=
        ⟨ne_of_apply_ne Subtype.val hv'x, Or.inl h4⟩
      have hto : ∀ b ∈ ({⟨x, hvx.ne.symm, hux.ne.symm⟩, ⟨y, hvy.ne.symm, huy.ne.symm⟩,
          ⟨u', hu'v, huu'.ne.symm⟩, ⟨v', hvv'.ne.symm, hv'u⟩} : Set S'),
          H'.Reachable b ⟨x, hvx.ne.symm, hux.ne.symm⟩ := by
        intro b hb; rcases hb with rfl | rfl | rfl | rfl
        · exact SimpleGraph.Reachable.rfl
        · exact a2.symm.reachable.trans a1.symm.reachable
        · exact a1.symm.reachable
        · exact a4.reachable
      intro b₁ hb₁ b₂ hb₂; exact (hto b₁ hb₁).trans (hto b₂ hb₂).symm
    · intro z w hw hzw
      have hwuv : w = u ∨ w = v := by by_contra h; push Not at h; exact hw ⟨h.2, h.1⟩
      rcases hwuv with rfl | rfl
      · rcases (hNu z.val).mp hzw.symm with h | h | h | h
        · exact absurd h z.property.1
        · exact Or.inl (Subtype.ext h)
        · exact Or.inr (Or.inl (Subtype.ext h))
        · exact Or.inr (Or.inr (Or.inl (Subtype.ext h)))
      · rcases (hNv z.val).mp hzw.symm with h | h | h | h
        · exact absurd h z.property.2
        · exact Or.inl (Subtype.ext h)
        · exact Or.inr (Or.inl (Subtype.ext h))
        · exact Or.inr (Or.inr (Or.inr (Subtype.ext h)))
  · -- 2 edges (`h1, h2`, missing `yv', v'x`): add `x v'` connects `v'` to `{x, u', y}`!
    apply reduce_C3_add_one G hMax ih v u x y v' u' huv.symm hdv hdu hvx hvy hvv' hux huy huu'
      hxy hv'x hv'y hv'u hu'x hu'y hu'v hu'v'.symm (fun h => h4 h.symm)
    let S' : Set V := {z : V | z ≠ v ∧ z ≠ u}
    let H' := induceAdd G S' {s(x, v')}
    apply connected_of_anchors hConn (H := H') (fun _ _ h => ⟨ne_of_apply_ne Subtype.val h.ne, Or.inl h⟩)
      (B := {⟨x, hvx.ne.symm, hux.ne.symm⟩, ⟨y, hvy.ne.symm, huy.ne.symm⟩,
        ⟨u', hu'v, huu'.ne.symm⟩, ⟨v', hvv'.ne.symm, hv'u⟩}) ⟨⟨x, hvx.ne.symm, hux.ne.symm⟩, Or.inl rfl⟩
    · have a1 : H'.Adj ⟨x, hvx.ne.symm, hux.ne.symm⟩ ⟨u', hu'v, huu'.ne.symm⟩ :=
        ⟨ne_of_apply_ne Subtype.val hu'x.symm, Or.inl h1⟩
      have a2 : H'.Adj ⟨u', hu'v, huu'.ne.symm⟩ ⟨y, hvy.ne.symm, huy.ne.symm⟩ :=
        ⟨ne_of_apply_ne Subtype.val hu'y, Or.inl h2⟩
      have a4 : H'.Adj ⟨x, hvx.ne.symm, hux.ne.symm⟩ ⟨v', hvv'.ne.symm, hv'u⟩ :=
        ⟨ne_of_apply_ne Subtype.val hv'x.symm, Or.inr rfl⟩
      have hto : ∀ b ∈ ({⟨x, hvx.ne.symm, hux.ne.symm⟩, ⟨y, hvy.ne.symm, huy.ne.symm⟩,
          ⟨u', hu'v, huu'.ne.symm⟩, ⟨v', hvv'.ne.symm, hv'u⟩} : Set S'),
          H'.Reachable b ⟨x, hvx.ne.symm, hux.ne.symm⟩ := by
        intro b hb; rcases hb with rfl | rfl | rfl | rfl
        · exact SimpleGraph.Reachable.rfl
        · exact a2.symm.reachable.trans a1.symm.reachable
        · exact a1.symm.reachable
        · exact a4.symm.reachable
      intro b₁ hb₁ b₂ hb₂; exact (hto b₁ hb₁).trans (hto b₂ hb₂).symm
    · intro z w hw hzw
      have hwuv : w = u ∨ w = v := by by_contra h; push Not at h; exact hw ⟨h.2, h.1⟩
      rcases hwuv with rfl | rfl
      · rcases (hNu z.val).mp hzw.symm with h | h | h | h
        · exact absurd h z.property.1
        · exact Or.inl (Subtype.ext h)
        · exact Or.inr (Or.inl (Subtype.ext h))
        · exact Or.inr (Or.inr (Or.inl (Subtype.ext h)))
      · rcases (hNv z.val).mp hzw.symm with h | h | h | h
        · exact absurd h z.property.2
        · exact Or.inl (Subtype.ext h)
        · exact Or.inr (Or.inl (Subtype.ext h))
        · exact Or.inr (Or.inr (Or.inr (Subtype.ext h)))
  · -- 3 edges (`h1, h3, h4`, missing `u'y`): add `y u'` = swap `x ↔ y`!
    apply reduce_C3_add_one G hMax ih u v y x u' v' huv hdu hdv huy hux huu' hvy hvx hvv'
      hxy.symm hu'y hu'x hu'v hv'y hv'x hv'u hu'v' (fun h => h2 h.symm)
    apply hconn_of_4 {s(y, u')}
    have a1 : (induceAdd G S {s(y, u')}).Adj xS u'S := ⟨ne_of_apply_ne Subtype.val hu'x.symm, Or.inl h1⟩
    have a3 : (induceAdd G S {s(y, u')}).Adj yS v'S := ⟨ne_of_apply_ne Subtype.val hv'y.symm, Or.inl h3⟩
    have a4 : (induceAdd G S {s(y, u')}).Adj v'S xS := ⟨ne_of_apply_ne Subtype.val hv'x, Or.inl h4⟩
    intro b hb; rcases hb with rfl | rfl | rfl | rfl
    · exact SimpleGraph.Reachable.rfl
    · exact a3.reachable.trans a4.reachable
    · exact a1.symm.reachable
    · exact a4.reachable
  · -- 2 opposite edges (`h1, h3`, missing `u'y, v'x`): `reduce_C3_add_two`!
    exact reduce_C3_add_two G hConn hMax ih u v x y u' v' huv hdu hdv hux huy huu' hvx hvy hvv'
      hxy hu'x hu'y hu'v hv'x hv'y hv'u hu'v' h2 h4
  · -- 2 adjacent edges (`h1, h4`, missing `u'y, yv'`): add `y u'` connects `y` to `{x, u', v'}`!
    apply reduce_C3_add_one G hMax ih u v y x u' v' huv hdu hdv huy hux huu' hvy hvx hvv'
      hxy.symm hu'y hu'x hu'v hv'y hv'x hv'u hu'v' (fun h => h2 h.symm)
    apply hconn_of_4 {s(y, u')}
    have a1 : (induceAdd G S {s(y, u')}).Adj xS u'S := ⟨ne_of_apply_ne Subtype.val hu'x.symm, Or.inl h1⟩
    have a2 : (induceAdd G S {s(y, u')}).Adj yS u'S := ⟨ne_of_apply_ne Subtype.val hu'y.symm, Or.inr rfl⟩
    have a4 : (induceAdd G S {s(y, u')}).Adj v'S xS := ⟨ne_of_apply_ne Subtype.val hv'x, Or.inl h4⟩
    intro b hb; rcases hb with rfl | rfl | rfl | rfl
    · exact SimpleGraph.Reachable.rfl
    · exact a2.reachable.trans a1.symm.reachable
    · exact a1.symm.reachable
    · exact a4.reachable
  · -- 1 edge (`h1`, missing `u'y, yv', v'x`): `reduce_C3_add_two`!
    exact reduce_C3_add_two G hConn hMax ih u v x y u' v' huv hdu hdv hux huy huu' hvx hvy hvv'
      hxy hu'x hu'y hu'v hv'x hv'y hv'u hu'v' h2 h4
  · -- 3 edges (`h2, h3, h4`, missing `xu'`): add `x u'`!
    apply reduce_C3_add_one G hMax ih u v x y u' v' huv hdu hdv hux huy huu' hvx hvy hvv'
      hxy hu'x hu'y hu'v hv'x hv'y hv'u hu'v' h1
    apply hconn_of_4 {s(x, u')}
    have a2 : (induceAdd G S {s(x, u')}).Adj u'S yS := ⟨ne_of_apply_ne Subtype.val hu'y, Or.inl h2⟩
    have a3 : (induceAdd G S {s(x, u')}).Adj yS v'S := ⟨ne_of_apply_ne Subtype.val hv'y.symm, Or.inl h3⟩
    have a4 : (induceAdd G S {s(x, u')}).Adj v'S xS := ⟨ne_of_apply_ne Subtype.val hv'x, Or.inl h4⟩
    intro b hb; rcases hb with rfl | rfl | rfl | rfl
    · exact SimpleGraph.Reachable.rfl
    · exact a3.reachable.trans a4.reachable
    · exact a2.reachable.trans (a3.reachable.trans a4.reachable)
    · exact a4.reachable
  · -- 2 adjacent edges (`h2, h3`, missing `xu', v'x`): add `x u'` connects `x` to `{u', y, v'}`!
    apply reduce_C3_add_one G hMax ih u v x y u' v' huv hdu hdv hux huy huu' hvx hvy hvv'
      hxy hu'x hu'y hu'v hv'x hv'y hv'u hu'v' h1
    apply hconn_of_4 {s(x, u')}
    have a1 : (induceAdd G S {s(x, u')}).Adj xS u'S := ⟨ne_of_apply_ne Subtype.val hu'x.symm, Or.inr rfl⟩
    have a2 : (induceAdd G S {s(x, u')}).Adj u'S yS := ⟨ne_of_apply_ne Subtype.val hu'y, Or.inl h2⟩
    have a3 : (induceAdd G S {s(x, u')}).Adj yS v'S := ⟨ne_of_apply_ne Subtype.val hv'y.symm, Or.inl h3⟩
    intro b hb; rcases hb with rfl | rfl | rfl | rfl
    · exact SimpleGraph.Reachable.rfl
    · exact a2.symm.reachable.trans a1.symm.reachable
    · exact a1.symm.reachable
    · exact a3.symm.reachable.trans (a2.symm.reachable.trans a1.symm.reachable)
  · -- 2 opposite edges (`h2, h4`, missing `xu', yv'`): `reduce_C3_add_two` with `x ↔ y`!
    exact reduce_C3_add_two G hConn hMax ih u v y x u' v' huv hdu hdv huy hux huu' hvy hvx hvv'
      hxy.symm hu'y hu'x hu'v hv'y hv'x hv'u hu'v' (fun h => h1 h.symm) (fun h => h3 h.symm)
  · -- 1 edge (`h2`, missing `xu', yv', v'x`): `reduce_C3_add_two` with `x ↔ y`!
    exact reduce_C3_add_two G hConn hMax ih u v y x u' v' huv hdu hdv huy hux huu' hvy hvx hvv'
      hxy.symm hu'y hu'x hu'v hv'y hv'x hv'u hu'v' (fun h => h1 h.symm) (fun h => h3 h.symm)
  · -- 2 adjacent edges (`h3, h4`, missing `xu', u'y`): add `x u'` connects `u'` to `{x, v', y}`!
    apply reduce_C3_add_one G hMax ih u v x y u' v' huv hdu hdv hux huy huu' hvx hvy hvv'
      hxy hu'x hu'y hu'v hv'x hv'y hv'u hu'v' h1
    apply hconn_of_4 {s(x, u')}
    have a1 : (induceAdd G S {s(x, u')}).Adj xS u'S := ⟨ne_of_apply_ne Subtype.val hu'x.symm, Or.inr rfl⟩
    have a3 : (induceAdd G S {s(x, u')}).Adj yS v'S := ⟨ne_of_apply_ne Subtype.val hv'y.symm, Or.inl h3⟩
    have a4 : (induceAdd G S {s(x, u')}).Adj v'S xS := ⟨ne_of_apply_ne Subtype.val hv'x, Or.inl h4⟩
    intro b hb; rcases hb with rfl | rfl | rfl | rfl
    · exact SimpleGraph.Reachable.rfl
    · exact a3.reachable.trans a4.reachable
    · exact a1.symm.reachable
    · exact a4.reachable
  · -- 1 edge (`h3`, missing `xu', u'y, v'x`): `reduce_C3_add_two`!
    exact reduce_C3_add_two G hConn hMax ih u v x y u' v' huv hdu hdv hux huy huu' hvx hvy hvv'
      hxy hu'x hu'y hu'v hv'x hv'y hv'u hu'v' h2 h4
  · -- 1 edge (`h4`, missing `xu', u'y, yv'`): `reduce_C3_add_two` with `x ↔ y`!
    exact reduce_C3_add_two G hConn hMax ih u v y x u' v' huv hdu hdv huy hux huu' hvy hvx hvv'
      hxy.symm hu'y hu'x hu'v hv'y hv'x hv'u hu'v' (fun h => h1 h.symm) (fun h => h3 h.symm)
  · -- 0 edges (missing all 4): `reduce_C3_add_two`!
    exact reduce_C3_add_two G hConn hMax ih u v x y u' v' huv hdu hdv hux huy huu' hvx hvy hvv'
      hxy hu'x hu'y hu'v hv'x hv'y hv'u hu'v' h2 h4



/- ## Section 8: Reducible Configuration C₄ -/

/-- Exact neighborhood & incident edge characterization for `C₄` (`d(u) = d(v) = 4`, `uv ∈ E(G)`). -/
private lemma c4_incident_edges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v a₁ a₂ a₃ b₁ b₂ b₃ : V)
    (huv : G.Adj u v) (hdu : G.degree u = 4) (hdv : G.degree v = 4)
    (hua₁ : G.Adj u a₁) (hua₂ : G.Adj u a₂) (hua₃ : G.Adj u a₃)
    (hvb₁ : G.Adj v b₁) (hvb₂ : G.Adj v b₂) (hvb₃ : G.Adj v b₃)
    (ha₁₂ : a₁ ≠ a₂) (ha₁₃ : a₁ ≠ a₃) (ha₂₃ : a₂ ≠ a₃)
    (ha₁v : a₁ ≠ v) (ha₂v : a₂ ≠ v) (ha₃v : a₃ ≠ v)
    (hb₁₂ : b₁ ≠ b₂) (hb₁₃ : b₁ ≠ b₃) (hb₂₃ : b₂ ≠ b₃)
    (hb₁u : b₁ ≠ u) (hb₂u : b₂ ≠ u) (hb₃u : b₃ ≠ u) :
    (∀ z, G.Adj u z ↔ z = v ∨ z = a₁ ∨ z = a₂ ∨ z = a₃) ∧
    (∀ z, G.Adj v z ↔ z = u ∨ z = b₁ ∨ z = b₂ ∨ z = b₃) ∧
    {e ∈ G.edgeSet | u ∈ e ∨ v ∈ e} =
      {s(u, v), s(u, a₁), s(u, a₂), s(u, a₃), s(v, b₁), s(v, b₂), s(v, b₃)} := by
  have hNu : ∀ z, G.Adj u z ↔ z = v ∨ z = a₁ ∨ z = a₂ ∨ z = a₃ := by
    let T : Finset V := {v, a₁, a₂, a₃}
    have hTcard : T.card = 4 := by
      simp only [T]
      rw [Finset.card_insert_of_notMem (by simp [ha₁v.symm, ha₂v.symm, ha₃v.symm]),
        Finset.card_insert_of_notMem (by simp [ha₁₂, ha₁₃]), Finset.card_pair ha₂₃]
    have hsub : T ⊆ G.neighborFinset u := by
      intro z hz; simp only [T, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact (mem_neighborFinset G u _).mpr huv
      · exact (mem_neighborFinset G u _).mpr hua₁
      · exact (mem_neighborFinset G u _).mpr hua₂
      · exact (mem_neighborFinset G u _).mpr hua₃
    have hEq : T = G.neighborFinset u :=
      Finset.eq_of_subset_of_card_le hsub (by rw [G.card_neighborFinset_eq_degree, hdu, hTcard])
    intro z; rw [← mem_neighborFinset, ← hEq]; simp [T]
  have hNv : ∀ z, G.Adj v z ↔ z = u ∨ z = b₁ ∨ z = b₂ ∨ z = b₃ := by
    let T : Finset V := {u, b₁, b₂, b₃}
    have hTcard : T.card = 4 := by
      simp only [T]
      rw [Finset.card_insert_of_notMem (by simp [hb₁u.symm, hb₂u.symm, hb₃u.symm]),
        Finset.card_insert_of_notMem (by simp [hb₁₂, hb₁₃]), Finset.card_pair hb₂₃]
    have hsub : T ⊆ G.neighborFinset v := by
      intro z hz; simp only [T, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact (mem_neighborFinset G v _).mpr huv.symm
      · exact (mem_neighborFinset G v _).mpr hvb₁
      · exact (mem_neighborFinset G v _).mpr hvb₂
      · exact (mem_neighborFinset G v _).mpr hvb₃
    have hEq : T = G.neighborFinset v :=
      Finset.eq_of_subset_of_card_le hsub (by rw [G.card_neighborFinset_eq_degree, hdv, hTcard])
    intro z; rw [← mem_neighborFinset, ← hEq]; simp [T]
  refine ⟨hNu, hNv, ?_⟩
  ext e
  induction e using Sym2.ind with | _ a b =>
  simp only [Set.mem_ofPred_eq, SimpleGraph.mem_edgeSet, Sym2.mem_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨hab, (rfl | rfl) | (rfl | rfl)⟩
    · rcases (hNu b).mp hab with rfl | rfl | rfl | rfl <;> simp
    · rcases (hNu a).mp hab.symm with rfl | rfl | rfl | rfl <;> simp [Sym2.eq_swap]
    · rcases (hNv b).mp hab with rfl | rfl | rfl | rfl <;> simp [Sym2.eq_swap]
    · rcases (hNv a).mp hab.symm with rfl | rfl | rfl | rfl <;> simp [Sym2.eq_swap]
  · rintro (h | h | h | h | h | h | h) <;>
    · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [huv, huv.symm, hua₁, hua₁.symm, hua₂, hua₂.symm, hua₃, hua₃.symm,
          hvb₁, hvb₁.symm, hvb₂, hvb₂.symm, hvb₃, hvb₃.symm]

/-- **Unified Helper 1 for `C₄`** (handles BOTH 3-common-neighbors AND Case 3!):
If `G - {u, v} + a₁a₂ + b₁b₂` is connected, `a₁a₂, b₁b₂ ∉ E(G)`, `s(a₁, a₂) ≠ s(b₁, b₂)`,
and `a₃ ≠ b₃`, then `G` is good! -/
private lemma c4_two_fake_connected {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hMax : ∀ z, G.degree z ≤ 5) (ih : SmallerFloor (Fintype.card V))
    (hcard6 : 6 ≤ Fintype.card V)
    (u v a₁ a₂ a₃ b₁ b₂ b₃ : V)
    (huv : G.Adj u v) (hdu : G.degree u = 4) (hdv : G.degree v = 4)
    (hua₁ : G.Adj u a₁) (hua₂ : G.Adj u a₂) (hua₃ : G.Adj u a₃)
    (hvb₁ : G.Adj v b₁) (hvb₂ : G.Adj v b₂) (hvb₃ : G.Adj v b₃)
    (ha₁₂ : a₁ ≠ a₂) (ha₁₃ : a₁ ≠ a₃) (ha₂₃ : a₂ ≠ a₃)
    (ha₁v : a₁ ≠ v) (ha₂v : a₂ ≠ v) (ha₃v : a₃ ≠ v)
    (hb₁₂ : b₁ ≠ b₂) (hb₁₃ : b₁ ≠ b₃) (hb₂₃ : b₂ ≠ b₃)
    (hb₁u : b₁ ≠ u) (hb₂u : b₂ ≠ u) (hb₃u : b₃ ≠ u)
    (hnot_a : ¬ G.Adj a₁ a₂) (hnot_b : ¬ G.Adj b₁ b₂)
    (hne_ab : s(a₁, a₂) ≠ s(b₁, b₂)) (ha₃b₃ : a₃ ≠ b₃)
    (hH_conn : (induceAdd G {z : V | z ≠ u ∧ z ≠ v} {s(a₁, a₂), s(b₁, b₂)}).Connected) :
    IsFloorGood G := by
  classical
  let S : Set V := {z : V | z ≠ u ∧ z ≠ v}
  let E : Set (Sym2 V) := {s(a₁, a₂), s(b₁, b₂)}
  let H : SimpleGraph S := induceAdd G S E
  have hinc := (c4_incident_edges G u v a₁ a₂ a₃ b₁ b₂ b₃ huv hdu hdv hua₁ hua₂ hua₃ hvb₁ hvb₂ hvb₃
    ha₁₂ ha₁₃ ha₂₃ ha₁v ha₂v ha₃v hb₁₂ hb₁₃ hb₂₃ hb₁u hb₂u hb₃u).2.2
  have hH_deg : ∀ z : S, H.degree z ≤ 5 := by
    intro z
    -- Lost edges: `{u, v} ∩ N_G(z)`. Gained edges: at most `{w : S | s(z, w) ∈ E}`!
    let Lout : Finset V := ({u, v} : Finset V).filter (fun w => G.Adj z.val w)
    let Gin : Finset S := Finset.univ.filter (fun w : S => s(z.val, w.val) ∈ E)
    have hle := degree_induce_add_le G H z Lout Gin
      (by intro w hw
          rcases Finset.mem_filter.mp hw with ⟨hwuv, hzw⟩
          refine ⟨hzw, ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hwuv
          rcases hwuv with rfl | rfl
          · exact fun h => h.1 rfl
          · exact fun h => h.2 rfl)
      (by intro w hw hnot
          rcases hw.2 with h1 | h2
          · exact absurd h1 hnot
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
    -- Prove `Gin.card ≤ Lout.card`!
    -- Notice: each `e ∈ E` incident to `z.val` determines at most ONE `w ∈ Gin` (`s(z, w) = e`):
    -- if `z.val ∈ {a₁, a₂}`, `u ∈ Lout`; if `z.val ∈ {b₁, b₂}`, `v ∈ Lout`!
    have hGin_le : Gin.card ≤ Lout.card := by
      let Ga : Finset S := Finset.univ.filter (fun w : S => s(z.val, w.val) = s(a₁, a₂))
      let Gb : Finset S := Finset.univ.filter (fun w : S => s(z.val, w.val) = s(b₁, b₂))
      have hGsub : Gin ⊆ Ga ∪ Gb := by
        intro w hw
        have hE' := (Finset.mem_filter.mp hw).2
        simp only [E, Set.mem_insert_iff, Set.mem_singleton_iff] at hE'
        rcases hE' with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
      have hGa_le : Ga.card ≤ if G.Adj z.val u then 1 else 0 := by
        by_cases hza : z.val = a₁ ∨ z.val = a₂
        · have hzu : G.Adj z.val u := hza.elim (fun h => h ▸ hua₁.symm) (fun h => h ▸ hua₂.symm)
          simp only [hzu, ↓reduceIte]
          refine Finset.card_le_one.mpr fun w₁ hw₁ w₂ hw₂ => ?_
          have h1 := (Finset.mem_filter.mp hw₁).2
          have h2 := (Finset.mem_filter.mp hw₂).2
          have hEq : s(z.val, w₁.val) = s(z.val, w₂.val) := h1.trans h2.symm
          simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hEq
          rcases hEq with ⟨_, h⟩ | ⟨h1', h2'⟩
          · exact Subtype.ext h
          · exact Subtype.ext (h2'.trans h1')
        · push Not at hza
          have hemp : Ga = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro w hw
            have h1 := (Finset.mem_filter.mp hw).2
            simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h1
            rcases h1 with ⟨h, _⟩ | ⟨h, _⟩; exact hza.1 h; exact hza.2 h
          rw [hemp, Finset.card_empty]; exact Nat.zero_le _
      have hGb_le : Gb.card ≤ if G.Adj z.val v then 1 else 0 := by
        by_cases hzb : z.val = b₁ ∨ z.val = b₂
        · have hzv : G.Adj z.val v := hzb.elim (fun h => h ▸ hvb₁.symm) (fun h => h ▸ hvb₂.symm)
          simp only [hzv, ↓reduceIte]
          refine Finset.card_le_one.mpr fun w₁ hw₁ w₂ hw₂ => ?_
          have h1 := (Finset.mem_filter.mp hw₁).2
          have h2 := (Finset.mem_filter.mp hw₂).2
          have hEq : s(z.val, w₁.val) = s(z.val, w₂.val) := h1.trans h2.symm
          simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hEq
          rcases hEq with ⟨_, h⟩ | ⟨h1', h2'⟩
          · exact Subtype.ext h
          · exact Subtype.ext (h2'.trans h1')
        · push Not at hzb
          have hemp : Gb = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro w hw
            have h1 := (Finset.mem_filter.mp hw).2
            simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h1
            rcases h1 with ⟨h, _⟩ | ⟨h, _⟩; exact hzb.1 h; exact hzb.2 h
          rw [hemp, Finset.card_empty]; exact Nat.zero_le _
      have hLout_eq : Lout.card = (if G.Adj z.val u then 1 else 0) + (if G.Adj z.val v then 1 else 0) := by
        by_cases hu : G.Adj z.val u <;> by_cases hv : G.Adj z.val v
        · have : Lout = {u, v} := by ext w; simp [Lout]; rintro (rfl | rfl) <;> assumption
          rw [this, Finset.card_pair huv.ne]; simp [hu, hv]
        · have : Lout = {u} := by
            ext w; simp only [Lout, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor; rintro ⟨rfl | rfl, hw⟩; rfl; exact absurd hw hv; rintro rfl; exact ⟨Or.inl rfl, hu⟩
          rw [this, Finset.card_singleton]; simp [hu, hv]
        · have : Lout = {v} := by
            ext w; simp only [Lout, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor; rintro ⟨rfl | rfl, hw⟩; exact absurd hw hu; rfl; rintro rfl; exact ⟨Or.inr rfl, hv⟩
          rw [this, Finset.card_singleton]; simp [hu, hv]
        · have : Lout = ∅ := by
            ext w; simp only [Lout, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
              Finset.notMem_empty, iff_false, not_and]
            rintro (rfl | rfl) hw; exact hu hw; exact hv hw
          rw [this, Finset.card_empty]; simp [hu, hv]
      have h1 := Finset.card_le_card hGsub
      have h2 := Finset.card_union_le Ga Gb
      omega
    have := hMax z.val; omega
  have hcv : Fintype.card S + 2 = Fintype.card V := card_subtype_ne2 huv.ne
  by_cases hExc : IsExc5 H
  · rw [isExc5_iff_card] at hExc
    rcases hExc with ⟨h3, _⟩ | ⟨hcard5, hge9⟩
    · omega
    · have hH_im : Sym2.map Subtype.val '' H.edgeSet = {e ∈ G.edgeSet | u ∉ e ∧ v ∉ e} ∪ E :=
        edgeSet_induceAdd_ne2 G u v E (by
          intro e he; rcases he with rfl | rfl
          · simp [hua₁.ne, hua₂.ne, ha₁v.symm, ha₂v.symm, ha₁₂]
          · simp [hb₁u.symm, hb₂u.symm, hvb₁.ne, hvb₂.ne, hb₁₂])
      exact card5_two_fake_finish G ih huv hua₁ hua₂ hua₃ hvb₁ hvb₂ hvb₃
        ha₁₂ ha₁₃ ha₂₃ ha₁v ha₂v ha₃v hb₁₂ hb₁₃ hb₂₃ hb₁u hb₂u hb₃u
        hnot_a hnot_b hne_ab ha₃b₃ hcard5 H rfl hH_im hge9 hH_deg hinc
  obtain ⟨Lh, hLh_dec, hLh_len⟩ := isFloorGood_of_isFloorOrExc (ih S H (by omega) hH_conn hH_deg) hExc
  let Gplus := addEdges G E
  obtain ⟨M, hM_len, hM_pd, hM_union, hM_supp, _⟩ :=
    lift_induced_decomp (induceAdd_map_addEdges G S E) hLh_dec
  have hM_edge : edgeUnion M = {e ∈ G.edgeSet | u ∉ e ∧ v ∉ e} ∪ E := by
    rw [hM_union]
    exact edgeSet_induceAdd_ne2 G u v E (by
      intro e he; rcases he with rfl | rfl
      · simp [hua₁.ne, hua₂.ne, ha₁v.symm, ha₂v.symm, ha₁₂]
      · simp [hb₁u.symm, hb₂u.symm, hvb₁.ne, hvb₂.ne, hb₁₂])
  -- Helper: none of the 7 edges incident to `{u, v}` belongs to `edgeUnion M`!
  have hnot_M : ∀ e, (u ∈ e ∨ v ∈ e) → e ∉ edgeUnion M := by
    intro e huv_e hm
    rw [hM_edge] at hm
    rcases hm with ⟨_, hnu, hnv⟩ | (rfl | rfl)
    · exact huv_e.elim hnu hnv
    · rcases huv_e with h | h <;> (simp only [Sym2.mem_iff] at h; rcases h with h1 | h1)
      · exact hua₁.ne h1
      · exact hua₂.ne h1
      · exact ha₁v.symm h1
      · exact ha₂v.symm h1
    · rcases huv_e with h | h <;> (simp only [Sym2.mem_iff] at h; rcases h with h1 | h1)
      · exact hb₁u.symm h1
      · exact hb₂u.symm h1
      · exact hvb₁.ne h1
      · exact hvb₂.ne h1
  -- Step 1: replace `s(a₁, a₂)` by `a₁ - u - a₂` (internal `{u}`!)
  let r₁ : Gplus.Walk a₁ a₂ := walk2 (le_addEdges G E hua₁.symm) (le_addEdges G E hua₂)
  have hr₁_edge : r₁.toSubgraph.edgeSet = {s(a₁, u), s(u, a₂)} := walk2_edgeSet _ _
  obtain ⟨M₁, hM₁_len, hM₁_pd, hM₁_union, hM₁_supp⟩ :=
    replace_edge_in_list M hM_pd S hM_supp (by rw [hM_edge]; exact Or.inr (Or.inl rfl))
      r₁ (walk2_isPath _ _ ha₁₂)
      (by intro z hz h1 h2
          simp only [r₁, walk2, Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl
          · exact absurd rfl h1
          · exact fun h => h.1 rfl
          · exact absurd rfl h2)
      (by rw [hr₁_edge, Set.disjoint_left]; intro e he1 he2
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he1
          rcases he1 with rfl | rfl
          · exact hnot_M _ (Or.inl (Sym2.mem_mk_right _ _)) he2.1
          · exact hnot_M _ (Or.inl (Sym2.mem_mk_left _ _)) he2.1)
  -- Step 2: replace `s(b₁, b₂)` by `b₁ - v - b₂` (internal `{v}`, outside `S ∪ r₁.support`!)
  let r₂ : Gplus.Walk b₁ b₂ := walk2 (le_addEdges G E hvb₁.symm) (le_addEdges G E hvb₂)
  have hr₂_edge : r₂.toSubgraph.edgeSet = {s(b₁, v), s(v, b₂)} := walk2_edgeSet _ _
  have hb_in_M1 : s(b₁, b₂) ∈ edgeUnion M₁ := by
    rw [hM₁_union, hM_edge]; exact Or.inr ⟨Or.inr (Or.inr rfl), hne_ab.symm⟩
  obtain ⟨M₂, hM₂_len, hM₂_pd, hM₂_union, _⟩ :=
    replace_edge_in_list M₁ hM₁_pd (S ∪ {z | z ∈ r₁.support}) hM₁_supp hb_in_M1
      r₂ (walk2_isPath _ _ hb₁₂)
      (by intro z hz h1 h2
          simp only [r₂, walk2, Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl
          · exact absurd rfl h1
          · rintro (hS | hr1)
            · exact hS.2 rfl
            · simp only [Set.mem_ofPred_eq, r₁, walk2, Walk.support_cons, Walk.support_nil,
                List.mem_cons, List.not_mem_nil, or_false] at hr1
              rcases hr1 with h | h | h
              · exact ha₁v h.symm
              · exact huv.ne h.symm
              · exact ha₂v h.symm
          · exact absurd rfl h2)
      (by rw [hr₂_edge, hM₁_union, hr₁_edge, Set.disjoint_left]
          intro e he2 heM1
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he2
          rcases heM1 with ⟨heR1 | heM, _⟩
          · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at heR1
            rcases he2 with rfl | rfl <;> rcases heR1 with h | h <;>
            · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
              rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
              all_goals first
                | exact huv.ne h1 | exact huv.ne.symm h1 | exact huv.ne h2 | exact huv.ne.symm h2
                | exact ha₁v h1.symm | exact ha₁v h2.symm | exact ha₂v h1.symm | exact ha₂v h2.symm
                | exact hb₁u h1 | exact hb₁u h2 | exact hb₂u h1 | exact hb₂u h2
          · rcases he2 with rfl | rfl
            · exact hnot_M _ (Or.inr (Sym2.mem_mk_right _ _)) heM.1
            · exact hnot_M _ (Or.inr (Sym2.mem_mk_left _ _)) heM.1)
  -- Step 3: add `Q = a₃ - u - v - b₃`!
  let q : Gplus.Walk a₃ b₃ := walk3 (le_addEdges G E hua₃.symm) (le_addEdges G E huv) (le_addEdges G E hvb₃)
  have hq_path : q.IsPath := walk3_isPath _ _ _ ha₃v ha₃b₃ hb₃u.symm
  have hq_edge : q.toSubgraph.edgeSet = {s(a₃, u), s(u, v), s(v, b₃)} := walk3_edgeSet _ _ _
  let Q : PathPiece Gplus := ⟨a₃, b₃, q, hq_path, ha₃b₃⟩
  have hq_disj : Disjoint Q.walk.toSubgraph.edgeSet (edgeUnion M₂) := by
    change Disjoint q.toSubgraph.edgeSet (edgeUnion M₂)
    rw [hq_edge, hM₂_union, hr₂_edge, hM₁_union, hr₁_edge, Set.disjoint_left]
    intro e heq heM2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at heq
    rcases heM2 with heR2 | ⟨heR1 | heM, _⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at heR2
      rcases heq with rfl | rfl | rfl <;> rcases heR2 with h | h <;>
      · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        all_goals first
          | exact huv.ne h1 | exact huv.ne.symm h1 | exact huv.ne h2 | exact huv.ne.symm h2
          | exact ha₃v h1 | exact ha₃v h2 | exact hb₁u h1.symm | exact hb₁u h2.symm
          | exact hb₂u h1.symm | exact hb₂u h2.symm | exact hb₁₃ h1.symm | exact hb₁₃ h2.symm
          | exact hb₂₃ h1.symm | exact hb₂₃ h2.symm | exact hvb₁.ne h1 | exact hvb₁.ne.symm h1
          | exact hvb₁.ne h2 | exact hvb₁.ne.symm h2 | exact hvb₂.ne h1 | exact hvb₂.ne.symm h1
          | exact hvb₂.ne h2 | exact hvb₂.ne.symm h2 | exact hvb₃.ne h1 | exact hvb₃.ne.symm h1
          | exact hvb₃.ne h2 | exact hvb₃.ne.symm h2
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at heR1
      rcases heq with rfl | rfl | rfl <;> rcases heR1 with h | h <;>
      · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        all_goals first
          | exact huv.ne h1 | exact huv.ne.symm h1 | exact huv.ne h2 | exact huv.ne.symm h2
          | exact ha₁v h1.symm | exact ha₁v h2.symm | exact ha₂v h1.symm | exact ha₂v h2.symm
          | exact hb₃u h1 | exact hb₃u h2 | exact ha₁₃ h1.symm | exact ha₁₃ h2.symm
          | exact ha₂₃ h1.symm | exact ha₂₃ h2.symm | exact hua₁.ne h1 | exact hua₁.ne.symm h1
          | exact hua₁.ne h2 | exact hua₁.ne.symm h2 | exact hua₂.ne h1 | exact hua₂.ne.symm h1
          | exact hua₂.ne h2 | exact hua₂.ne.symm h2 | exact hua₃.ne h1 | exact hua₃.ne.symm h1
          | exact hua₃.ne h2 | exact hua₃.ne.symm h2
    · rcases heq with rfl | rfl | rfl
      · exact hnot_M _ (Or.inl (Sym2.mem_mk_right _ _)) heM.1
      · exact hnot_M _ (Or.inl (Sym2.mem_mk_left _ _)) heM.1
      · exact hnot_M _ (Or.inr (Sym2.mem_mk_left _ _)) heM.1
  have hfinal_union : edgeUnion (Q :: M₂) = G.edgeSet := by
    rw [edgeUnion_cons]
    change q.toSubgraph.edgeSet ∪ edgeUnion M₂ = G.edgeSet
    rw [hq_edge, hM₂_union, hr₂_edge, hM₁_union, hr₁_edge, hM_edge]
    ext e
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ((rfl | rfl | rfl) | (rfl | rfl) | ⟨(rfl | rfl) | ⟨⟨heG, _⟩ | (rfl | rfl), hne1⟩, hne2⟩)
      · exact hua₃.symm
      · exact huv
      · exact hvb₃
      · exact hvb₁.symm
      · exact hvb₂
      · exact hua₁.symm
      · exact hua₂
      · exact heG
      · exact absurd rfl hne1
      · exact absurd rfl hne2
    · intro heG
      by_cases huv_e : u ∈ e ∨ v ∈ e
      · have hm : e ∈ {e ∈ G.edgeSet | u ∈ e ∨ v ∈ e} := ⟨heG, huv_e⟩
        rw [hinc] at hm
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr ⟨Or.inl (Or.inl Sym2.eq_swap), by
            intro h; exact hnot_M _ (Or.inl (Sym2.mem_mk_left _ _)) (by rw [hM_edge, h]; exact Or.inr (Or.inr rfl))⟩)
        · exact Or.inr (Or.inr ⟨Or.inl (Or.inr rfl), by
            intro h; exact hnot_M _ (Or.inl (Sym2.mem_mk_left _ _)) (by rw [hM_edge, h]; exact Or.inr (Or.inr rfl))⟩)
        · exact Or.inl (Or.inl Sym2.eq_swap)
        · exact Or.inr (Or.inl (Or.inl Sym2.eq_swap))
        · exact Or.inr (Or.inl (Or.inr rfl))
        · exact Or.inl (Or.inr (Or.inr rfl))
      · push Not at huv_e
        refine Or.inr (Or.inr ⟨Or.inr ⟨Or.inl ⟨heG, huv_e⟩, ?_⟩, ?_⟩)
        · rintro rfl; exact hnot_a heG
        · rintro rfl; exact hnot_b heG
  obtain ⟨L, hL_dec, hL_len⟩ :=
    cast_decomp_of_edgeUnion_eq (Q :: M₂) (pairwiseEdgeDisj_cons_of_disjoint hM₂_pd hq_disj) hfinal_union
  exact ⟨L, hL_dec, by simp only [List.length_cons] at hL_len; omega⟩

/-- **Helper 2 for `C₄` (Case 1)**: If `d(u) = 4`, `v` has EVEN degree in `G`, and `G - u` has
3 components (with `v, t_a` in one component `C_v`, `t_b` in `C_b`, `t_c` in `C_c`, all distinct),
then `G` is good! -/
private lemma c4_case_u_3comp {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hMax : ∀ z, G.degree z ≤ 5) (ih : SmallerFloor (Fintype.card V))
    (u v t_a t_b t_c : V)
    (hdu : G.degree u = 4) (hv_ev : Even (G.degree v))
    (huv : G.Adj u v) (hua : G.Adj u t_a) (hub : G.Adj u t_b) (huc : G.Adj u t_c)
    (hva : v ≠ t_a) (hvb : v ≠ t_b) (hvc : v ≠ t_c) (hab : t_a ≠ t_b) (hac : t_a ≠ t_c) (hbc : t_b ≠ t_c)
    (hGu_ab : ¬ (G.induce {z : V | z ≠ u}).Reachable ⟨v, huv.ne.symm⟩ ⟨t_b, hub.ne.symm⟩)
    (hGu_ac : ¬ (G.induce {z : V | z ≠ u}).Reachable ⟨v, huv.ne.symm⟩ ⟨t_c, huc.ne.symm⟩)
    (hGu_bc : ¬ (G.induce {z : V | z ≠ u}).Reachable ⟨t_b, hub.ne.symm⟩ ⟨t_c, huc.ne.symm⟩)
    (hGu_va : (G.induce {z : V | z ≠ u}).Reachable ⟨v, huv.ne.symm⟩ ⟨t_a, hua.ne.symm⟩) :
    IsFloorGood G := by
  classical
  let Su : Set V := {z : V | z ≠ u}
  let Gu : SimpleGraph Su := G.induce Su
  have hNu : ∀ z, G.Adj u z ↔ z = v ∨ z = t_a ∨ z = t_b ∨ z = t_c := by
    let T : Finset V := {v, t_a, t_b, t_c}
    have hTcard : T.card = 4 := by
      simp only [T]
      rw [Finset.card_insert_of_notMem (by simp [hva, hvb, hvc]),
        Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
    have hsub : T ⊆ G.neighborFinset u := by
      intro z hz; simp only [T, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact (mem_neighborFinset G u _).mpr huv
      · exact (mem_neighborFinset G u _).mpr hua
      · exact (mem_neighborFinset G u _).mpr hub
      · exact (mem_neighborFinset G u _).mpr huc
    have hEq : T = G.neighborFinset u :=
      Finset.eq_of_subset_of_card_le hsub (by rw [G.card_neighborFinset_eq_degree, hdu, hTcard])
    intro z; rw [← mem_neighborFinset, ← hEq]; simp [T]
  let vS : Su := ⟨v, huv.ne.symm⟩
  let aS : Su := ⟨t_a, hua.ne.symm⟩
  let bS : Su := ⟨t_b, hub.ne.symm⟩
  let cS : Su := ⟨t_c, huc.ne.symm⟩
  -- Every vertex `z : Su` reaches one of `{vS, bS, cS}` in `Gu`!
  have hreach_3 : ∀ z : Su, Gu.Reachable z vS ∨ Gu.Reachable z bS ∨ Gu.Reachable z cS := by
    intro z
    obtain ⟨w⟩ := hConn z.val u
    have hwalk : ∀ {x y : V} (p : G.Walk x y), (hx : x ≠ u) → y = u →
        Gu.Reachable ⟨x, hx⟩ vS ∨ Gu.Reachable ⟨x, hx⟩ bS ∨ Gu.Reachable ⟨x, hx⟩ cS := by
      intro x y p
      induction p with
      | nil => intro hx hEq; exact absurd hEq hx
      | @cons x w' y hxw rest ihp =>
        intro hx hEq
        by_cases hwu : w' = u
        · subst hwu
          rcases (hNu x).mp hxw.symm with rfl | rfl | rfl | rfl
          · exact Or.inl SimpleGraph.Reachable.rfl
          · exact Or.inl hGu_va.symm
          · exact Or.inr (Or.inl SimpleGraph.Reachable.rfl)
          · exact Or.inr (Or.inr SimpleGraph.Reachable.rfl)
        · have hadj : Gu.Adj ⟨x, hx⟩ ⟨w', hwu⟩ := hxw
          rcases ihp hwu hEq with h1 | h2 | h3
          · exact Or.inl (hadj.reachable.trans h1)
          · exact Or.inr (Or.inl (hadj.reachable.trans h2))
          · exact Or.inr (Or.inr (hadj.reachable.trans h3))
    exact hwalk w z.property rfl
  let S₁ : Set V := {z : V | ∃ hz : z ≠ u, Gu.Reachable ⟨z, hz⟩ bS ∨ Gu.Reachable ⟨z, hz⟩ cS}
  let S₂ : Set V := {z : V | ∃ hz : z ≠ u, Gu.Reachable ⟨z, hz⟩ vS}
  have hb_S1 : t_b ∈ S₁ := ⟨hub.ne.symm, Or.inl SimpleGraph.Reachable.rfl⟩
  have hc_S1 : t_c ∈ S₁ := ⟨huc.ne.symm, Or.inr SimpleGraph.Reachable.rfl⟩
  have hv_S2 : v ∈ S₂ := ⟨huv.ne.symm, SimpleGraph.Reachable.rfl⟩
  have ha_S2 : t_a ∈ S₂ := ⟨hua.ne.symm, hGu_va.symm⟩
  have hu_n1 : u ∉ S₁ := fun ⟨h, _⟩ => h rfl
  have hu_n2 : u ∉ S₂ := fun ⟨h, _⟩ => h rfl
  have hdisj12 : Disjoint S₁ S₂ := by
    rw [Set.disjoint_left]
    rintro z ⟨hz1, h1 | h1⟩ ⟨_, h2⟩
    · exact hGu_ab (h2.symm.trans h1)
    · exact hGu_ac (h2.symm.trans h1)
  have hcover_Su : ∀ z : V, z ≠ u → z ∈ S₁ ∨ z ∈ S₂ := fun z hz => by
    rcases hreach_3 ⟨z, hz⟩ with h1 | h2 | h3
    · exact Or.inr ⟨hz, h1⟩
    · exact Or.inl ⟨hz, Or.inl h2⟩
    · exact Or.inl ⟨hz, Or.inr h3⟩
  have hnot_bc : ¬ G.Adj t_b t_c := fun h => hGu_bc (Adj.reachable (show Gu.Adj bS cS from h))
  have hno_cross : ∀ x y : V, x ∈ S₁ → y ∈ S₂ → ¬ G.Adj x y := by
    rintro x y ⟨hx, h1 | h1⟩ ⟨hy, h2⟩ hxy
    · exact hGu_ab (h2.symm.trans ((Adj.reachable (show Gu.Adj ⟨y, hy⟩ ⟨x, hx⟩ from hxy.symm)).trans h1))
    · exact hGu_ac (h2.symm.trans ((Adj.reachable (show Gu.Adj ⟨y, hy⟩ ⟨x, hx⟩ from hxy.symm)).trans h1))
  let G₁ : SimpleGraph S₁ := induceAdd G S₁ {s(t_b, t_c)}
  let G₂ : SimpleGraph S₂ := G.induce S₂
  -- Connectivity of `G₁` and `G₂`:
  have hG₁_conn : G₁.Connected := by
    have : Nonempty S₁ := ⟨⟨t_b, hb_S1⟩⟩
    have hbc_G1 : G₁.Adj ⟨t_b, hb_S1⟩ ⟨t_c, hc_S1⟩ := ⟨ne_of_apply_ne Subtype.val hbc, Or.inr rfl⟩
    have hlift : ∀ {x y : Su} (w : Gu.Walk x y), (hx : x.val ∈ S₁) →
        G₁.Reachable ⟨x.val, hx⟩ ⟨y.val, by
          rcases hx with ⟨_, h⟩
          exact ⟨y.property, h.imp (fun r => (Walk.reachable w).symm.trans r)
            (fun r => (Walk.reachable w).symm.trans r)⟩⟩ := by
      intro x y w
      induction w with
      | nil => intro hx; exact SimpleGraph.Reachable.rfl
      | @cons x z y hxz rest ihw =>
        intro hx
        have hz : z.val ∈ S₁ := by
          rcases hx with ⟨_, h⟩
          exact ⟨z.property, h.imp (fun r => hxz.symm.reachable.trans r) (fun r => hxz.symm.reachable.trans r)⟩
        have hadj : G₁.Adj ⟨x.val, hx⟩ ⟨z.val, hz⟩ := ⟨ne_of_apply_ne Subtype.val (G.ne_of_adj hxz), Or.inl hxz⟩
        exact hadj.reachable.trans (ihw hz)
    have hto_b : ∀ x : S₁, G₁.Reachable x ⟨t_b, hb_S1⟩ := by
      intro x
      rcases x.property with ⟨hxu, hb | hc⟩
      · obtain ⟨w⟩ := hb; exact hlift w x.property
      · obtain ⟨w⟩ := hc; exact (hlift w x.property).trans hbc_G1.symm.reachable
    exact ⟨fun x y => (hto_b x).trans (hto_b y).symm⟩
  have hG₂_conn : G₂.Connected := by
    have : Nonempty S₂ := ⟨⟨v, hv_S2⟩⟩
    have hlift : ∀ {x y : Su} (w : Gu.Walk x y), (hx : x.val ∈ S₂) →
        G₂.Reachable ⟨x.val, hx⟩ ⟨y.val, by
          rcases hx with ⟨_, h⟩; exact ⟨y.property, (Walk.reachable w).symm.trans h⟩⟩ := by
      intro x y w
      induction w with
      | nil => intro hx; exact SimpleGraph.Reachable.rfl
      | @cons x z y hxz rest ihw =>
        intro hx
        have hz : z.val ∈ S₂ := by rcases hx with ⟨_, h⟩; exact ⟨z.property, hxz.symm.reachable.trans h⟩
        exact (Adj.reachable (show G₂.Adj ⟨x.val, hx⟩ ⟨z.val, hz⟩ from hxz)).trans (ihw hz)
    have hto_v : ∀ x : S₂, G₂.Reachable x ⟨v, hv_S2⟩ := by
      intro x; rcases x.property with ⟨_, hv⟩; obtain ⟨w⟩ := hv; exact hlift w x.property
    exact ⟨fun x y => (hto_v x).trans (hto_v y).symm⟩
  -- Degree bounds for `G₁` and `G₂`:
  have hG₁_deg : ∀ x : S₁, G₁.degree x ≤ 5 := by
    intro x
    by_cases hxb : x = ⟨t_b, hb_S1⟩
    · subst hxb
      have hle := degree_induce_add_le G G₁ ⟨t_b, hb_S1⟩ {u} {⟨t_c, hc_S1⟩}
        (by intro w hw; simp only [Finset.mem_singleton] at hw; subst hw; exact ⟨hub.symm, hu_n1⟩)
        (by intro y hy hnot; rcases hy.2 with h1 | h2; exact absurd h1 hnot
            simp only [Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
              Prod.swap_prod_mk] at h2
            rcases h2 with ⟨_, h⟩ | ⟨h, _⟩
            · exact Finset.mem_singleton.mpr (Subtype.ext h)
            · exact absurd h hbc)
      simp only [Finset.card_singleton] at hle; have := hMax t_b; omega
    · by_cases hxc : x = ⟨t_c, hc_S1⟩
      · subst hxc
        have hle := degree_induce_add_le G G₁ ⟨t_c, hc_S1⟩ {u} {⟨t_b, hb_S1⟩}
          (by intro w hw; simp only [Finset.mem_singleton] at hw; subst hw; exact ⟨huc.symm, hu_n1⟩)
          (by intro y hy hnot; rcases hy.2 with h1 | h2; exact absurd h1 hnot
              simp only [Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
                Prod.swap_prod_mk] at h2
              rcases h2 with ⟨h, _⟩ | ⟨_, h⟩
              · exact absurd h.symm hbc
              · exact Finset.mem_singleton.mpr (Subtype.ext h))
        simp only [Finset.card_singleton] at hle; have := hMax t_c; omega
      · have hle := degree_induce_add_le G G₁ x ∅ ∅ (by simp)
          (by intro y hy hnot; rcases hy.2 with h1 | h2; exact absurd h1 hnot
              simp only [Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
                Prod.swap_prod_mk] at h2
              rcases h2 with ⟨h, _⟩ | ⟨h, _⟩
              · exact absurd (Subtype.ext h) hxb
              · exact absurd (Subtype.ext h) hxc)
        simp only [Finset.card_empty, add_zero] at hle; have := hMax x.val; omega
  have hG₂_deg : ∀ x : S₂, G₂.degree x ≤ 5 := by
    intro x
    have hle := degree_induce_add_le G G₂ x ∅ ∅ (by simp) (fun _ hy hnot => absurd hy hnot)
    simp only [Finset.card_empty, add_zero] at hle; have := hMax x.val; omega
  have hv_odd2 : Odd (G₂.degree ⟨v, hv_S2⟩) := by
    have hdeg_v : G₂.degree ⟨v, hv_S2⟩ + 1 = G.degree v := by
      rw [← G₂.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
      have hbij : (G₂.neighborFinset ⟨v, hv_S2⟩).card = ((G.neighborFinset v).erase u).card := by
        refine Finset.card_bij (fun y _ => y.val) ?_ ?_ ?_
        · intro y hy
          exact Finset.mem_erase.mpr ⟨y.property.1, (mem_neighborFinset G v y.val).mpr ((mem_neighborFinset G₂ _ _).mp hy)⟩
        · intro y₁ _ y₂ _ h; exact Subtype.ext h
        · intro w hw
          rcases Finset.mem_erase.mp hw with ⟨hwu, hvw⟩
          have hvw' : G.Adj v w := (mem_neighborFinset G v w).mp hvw
          have hwS2 : w ∈ S₂ := ⟨hwu, Adj.reachable (show Gu.Adj ⟨w, hwu⟩ vS from hvw'.symm)⟩
          exact ⟨⟨w, hwS2⟩, (mem_neighborFinset G₂ _ _).mpr hvw', rfl⟩
      rw [hbij, Finset.card_erase_add_one ((mem_neighborFinset G v u).mpr huv.symm)]
    rcases hv_ev with ⟨k, hk⟩
    have hpos : 0 < G.degree v := by
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨u, (mem_neighborFinset G v u).mpr huv.symm⟩
    exact ⟨k - 1, by omega⟩
  have hcard_sum : Fintype.card S₁ + Fintype.card S₂ + 1 = Fintype.card V := by
    have h1 : Fintype.card S₁ = (Finset.univ.filter (· ∈ S₁)).card := Fintype.card_of_subtype _ (by simp)
    have h2 : Fintype.card S₂ = (Finset.univ.filter (· ∈ S₂)).card := Fintype.card_of_subtype _ (by simp)
    rw [h1, h2, ← Finset.card_union_of_disjoint]
    · have hu : Finset.univ.filter (· ∈ S₁) ∪ Finset.univ.filter (· ∈ S₂) = Finset.univ.erase u := by
        ext z; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        constructor
        · rintro (h | h); exact ⟨fun heq => hu_n1 (heq ▸ h), trivial⟩; exact ⟨fun heq => hu_n2 (heq ▸ h), trivial⟩
        · rintro ⟨hzu, _⟩; exact hcover_Su z hzu
      rw [hu, Finset.card_erase_add_one (Finset.mem_univ u), Finset.card_univ]
    · rw [Finset.disjoint_left]; intro z h1 h2
      exact Set.disjoint_left.mp hdisj12 (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hpos1 : 0 < Fintype.card S₁ := Fintype.card_pos_iff.mpr ⟨⟨t_b, hb_S1⟩⟩
  have hpos2 : 0 < Fintype.card S₂ := Fintype.card_pos_iff.mpr ⟨⟨v, hv_S2⟩⟩
  have hG1_not_exc : ¬ IsExc5 G₁ := by
    let bS1 : S₁ := ⟨t_b, hb_S1⟩
    let cS1 : S₁ := ⟨t_c, hc_S1⟩
    have hbc_G1 : G₁.Adj bS1 cS1 := ⟨ne_of_apply_ne Subtype.val hbc, Or.inr rfl⟩
    have hcut : ¬ (delEdges G₁ {s(bS1, cS1)}).Connected := by
      intro hconn
      obtain ⟨p⟩ := hconn bS1 cS1
      have hwalk_Gu : ∀ {x y : S₁} (q : (delEdges G₁ {s(bS1, cS1)}).Walk x y),
          Gu.Reachable ⟨x.val, x.property.1⟩ ⟨y.val, y.property.1⟩ := by
        intro x y q
        induction q with
        | nil => exact SimpleGraph.Reachable.rfl
        | @cons x z y hxz rest ihq =>
          have hGxz : G.Adj x.val z.val := by
            rcases hxz.1.2 with hG | hE
            · exact hG
            · exfalso; apply hxz.2
              exact sym2_map_injective Subtype.val_injective (by simpa [Sym2.map_mk] using hE)
          exact (Adj.reachable (show Gu.Adj ⟨x.val, x.property.1⟩ ⟨z.val, z.property.1⟩ from hGxz)).trans ihq
      exact hGu_bc (hwalk_Gu p)
    exact not_isExc5_of_cut_edge G₁ hbc_G1 hcut
  obtain ⟨L₁, hL₁_dec, hL₁_len⟩ := isFloorGood_of_isFloorOrExc (ih S₁ G₁ (by omega) hG₁_conn hG₁_deg) hG1_not_exc
  obtain ⟨L₂, hL₂_dec, hL₂_len⟩ := isGoodGraph_of_isFloorOrExc (ih S₂ G₂ (by omega) hG₂_conn hG₂_deg)
  let E : Set (Sym2 V) := {s(t_b, t_c)}
  let Gplus := addEdges G E
  obtain ⟨M₁, hM₁_len, hM₁_pd, hM₁_union, hM₁_supp, _⟩ :=
    lift_induced_decomp (induceAdd_map_addEdges G S₁ E) hL₁_dec
  obtain ⟨M₂, hM₂_len, hM₂_pd, hM₂_union, hM₂_supp, hM₂_end⟩ :=
    lift_induced_decomp (H := G₂) (Gplus := Gplus) (fun _ _ h => le_addEdges G E h) hL₂_dec
  -- Edge set descriptions for `M₁` and `M₂`:
  have hM₁_edge : edgeUnion M₁ = {e ∈ G.edgeSet | ∀ x ∈ e, x ∈ S₁} ∪ E := by
    rw [hM₁_union]
    ext e; induction e using Sym2.ind with | _ a b =>
    simp only [Set.mem_image, Set.mem_union, Set.mem_ofPred_eq, SimpleGraph.mem_edgeSet,
      Sym2.mem_iff, E, Set.mem_singleton_iff]
    constructor
    · rintro ⟨e₀, he₀, hEq⟩
      induction e₀ using Sym2.ind with | _ x y =>
      simp only [SimpleGraph.mem_edgeSet] at he₀
      simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hEq
      rcases he₀.2 with hG | hE'
      · left; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hG, fun z hz => hz.elim (fun h => h ▸ x.property) (fun h => h ▸ y.property)⟩
        · exact ⟨hG.symm, fun z hz => hz.elim (fun h => h ▸ y.property) (fun h => h ▸ x.property)⟩
      · right; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hE'; rwa [Sym2.eq_swap]
    · rintro (⟨hab, hall⟩ | hEq)
      · exact ⟨s(⟨a, hall a (Or.inl rfl)⟩, ⟨b, hall b (Or.inr rfl)⟩),
          ⟨ne_of_apply_ne Subtype.val hab.ne, Or.inl hab⟩, rfl⟩
      · exact ⟨s(⟨t_b, hb_S1⟩, ⟨t_c, hc_S1⟩), ⟨ne_of_apply_ne Subtype.val hbc, Or.inr rfl⟩, hEq.symm⟩
  have hM₂_edge : edgeUnion M₂ = {e ∈ G.edgeSet | ∀ x ∈ e, x ∈ S₂} := by
    rw [hM₂_union]
    ext e; induction e using Sym2.ind with | _ a b =>
    simp only [Set.mem_image, Set.mem_ofPred_eq, SimpleGraph.mem_edgeSet, Sym2.mem_iff]
    constructor
    · rintro ⟨e₀, he₀, hEq⟩
      induction e₀ using Sym2.ind with | _ x y =>
      simp only [SimpleGraph.mem_edgeSet] at he₀
      simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hEq
      rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨he₀, fun z hz => hz.elim (fun h => h ▸ x.property) (fun h => h ▸ y.property)⟩
      · exact ⟨he₀.symm, fun z hz => hz.elim (fun h => h ▸ y.property) (fun h => h ▸ x.property)⟩
    · rintro ⟨hab, hall⟩
      exact ⟨s(⟨a, hall a (Or.inl rfl)⟩, ⟨b, hall b (Or.inr rfl)⟩), hab, rfl⟩
  have hdisj_M12 : Disjoint (edgeUnion M₁) (edgeUnion M₂) := by
    rw [hM₁_edge, hM₂_edge, Set.disjoint_left]
    intro e h1 h2
    induction e using Sym2.ind with | _ a b =>
    rcases h1 with ⟨_, h1s⟩ | hEq
    · exact Set.disjoint_left.mp hdisj12 (h1s a (Sym2.mem_mk_left _ _)) (h2.2 a (Sym2.mem_mk_left _ _))
    · simp only [E, Set.mem_singleton_iff] at hEq
      have ha1 : t_b ∈ S₂ := h2.2 t_b (hEq ▸ Sym2.mem_mk_left t_b t_c)
      exact Set.disjoint_left.mp hdisj12 hb_S1 ha1
  -- Extract `P` containing `s(t_b, t_c)` from `M₁`, and `Q` ending at `v` from `M₂`!
  obtain ⟨P, M₁', hbc_in_P, hP_in_M1, hM₁'_sub, hM₁'_len, hM₁'_pd, hP_disj, hM₁_eq⟩ :=
    extract_piece_with_edge M₁ hM₁_pd (by rw [hM₁_edge]; exact Or.inr rfl)
  have hv_pos2 : 1 ≤ endCount M₂ v := by
    rw [hM₂_end ⟨v, hv_S2⟩]; exact one_le_endCount_of_odd hL₂_dec hv_odd2
  obtain ⟨Q, M₂', hQ_snd, hQ_supp, hM₂'_sub, hM₂'_len, hM₂'_pd, hQ_disj, hM₂_eq⟩ :=
    extract_piece_with_end M₂ hM₂_pd v hv_pos2
  have hP_S1 : ∀ z ∈ P.walk.support, z ∈ S₁ := fun z hz => hM₁_supp P hP_in_M1 z hz
  have hQ_S2 : ∀ z ∈ Q.walk.support, z ∈ S₂ := fun z hz => by
    rcases hQ_supp z hz with ⟨R, hR, hzR⟩; exact hM₂_supp R hR z hzR
  -- Split `P` at `s(t_b, t_c)` oriented as `p_b : Walk s₁ t_b` and `p_c : Walk t_c s₂`!
  obtain ⟨a', b', q₁, _, q₂, hor, _, hq1, hq2, hq_disj, hbc_n1, hbc_n2, hq_ed, hP_ed, hP_sup⟩ :=
    split_walk_at_edge P.walk P.isPath hbc_in_P
  have horient : ∃ (s₁ s₂ : V) (p_b : Gplus.Walk s₁ t_b) (p_c : Gplus.Walk t_c s₂),
      p_b.IsPath ∧ p_c.IsPath ∧ Disjoint p_b.toSubgraph.edgeSet p_c.toSubgraph.edgeSet ∧
      s(t_b, t_c) ∉ p_b.toSubgraph.edgeSet ∧ s(t_b, t_c) ∉ p_c.toSubgraph.edgeSet ∧
      P.walk.toSubgraph.edgeSet = insert s(t_b, t_c) (p_b.toSubgraph.edgeSet ∪ p_c.toSubgraph.edgeSet) ∧
      (∀ z ∈ p_b.support, z ∈ S₁) ∧ (∀ z ∈ p_c.support, z ∈ S₁) := by
    rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨P.fst, P.snd, q₁, q₂, hq1, hq2, hq_ed, hbc_n1, hbc_n2, hP_ed,
        fun z hz => hP_S1 z ((hP_sup z).mpr (Or.inl hz)),
        fun z hz => hP_S1 z ((hP_sup z).mpr (Or.inr hz))⟩
    · refine ⟨P.snd, P.fst, q₂.reverse, q₁.reverse, hq2.reverse, hq1.reverse, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [Walk.toSubgraph_reverse, Walk.toSubgraph_reverse]; exact hq_ed.symm
      · rw [Walk.toSubgraph_reverse]; exact hbc_n2
      · rw [Walk.toSubgraph_reverse]; exact hbc_n1
      · rw [Walk.toSubgraph_reverse, Walk.toSubgraph_reverse, Set.union_comm]; exact hP_ed
      · intro z hz; rw [Walk.support_reverse, List.mem_reverse] at hz
        exact hP_S1 z ((hP_sup z).mpr (Or.inr hz))
      · intro z hz; rw [Walk.support_reverse, List.mem_reverse] at hz
        exact hP_S1 z ((hP_sup z).mpr (Or.inl hz))
  rcases horient with ⟨s₁, s₂, p_b, p_c, hpb, hpc, hp_ed, hbc_nb, hbc_nc, hP_ed, hpb_S1, hpc_S1⟩
  -- Build `R₁ = p_b ++ (t_b - u - v) ++ Q.reverse` and `R₂ = (t_a - u - t_c) ++ p_c`!
  let wQ : Gplus.Walk v Q.fst := Q.walk.reverse.copy hQ_snd rfl
  have hwQ_path : wQ.IsPath := by simpa [wQ] using Q.isPath.reverse
  have hwQ_supp : ∀ z ∈ wQ.support, z ∈ S₂ := fun z hz => by
    rw [Walk.support_copy, Walk.support_reverse, List.mem_reverse] at hz; exact hQ_S2 z hz
  let mid1 : Gplus.Walk t_b Q.fst := Walk.cons (le_addEdges G E hub.symm) (Walk.cons (le_addEdges G E huv) wQ)
  have hmid1_path : mid1.IsPath := by
    refine Walk.IsPath.cons (Walk.IsPath.cons hwQ_path (fun hu => hu_n2 (hwQ_supp u hu))) ?_
    simp only [Walk.support_cons, List.mem_cons]
    rintro (h | hm)
    · exact hub.ne.symm h
    · exact Set.disjoint_left.mp hdisj12 hb_S1 (hwQ_supp t_b hm)
  have hdisj_R1 : p_b.support.Disjoint mid1.support.tail := by
    intro z hzb hzm
    simp only [mid1, Walk.support_cons, List.tail_cons, List.mem_cons] at hzm
    rcases hzm with rfl | hm
    · exact hu_n1 (hpb_S1 _ hzb)
    · exact Set.disjoint_left.mp hdisj12 (hpb_S1 z hzb) (hwQ_supp z hm)
  have hR1_ne : s₁ ≠ Q.fst := fun hEq =>
    Set.disjoint_left.mp hdisj12 (hpb_S1 s₁ (Walk.start_mem_support p_b))
      (hEq ▸ hQ_S2 Q.fst (Walk.start_mem_support Q.walk))
  let R₁ : PathPiece Gplus := ⟨s₁, Q.fst, p_b.append mid1, isPath_append_of_disjoint hpb hmid1_path hdisj_R1, hR1_ne⟩
  have hR1_edge : R₁.walk.toSubgraph.edgeSet =
      {s(t_b, u), s(u, v)} ∪ (p_b.toSubgraph.edgeSet ∪ Q.walk.toSubgraph.edgeSet) := by
    change (p_b.append mid1).toSubgraph.edgeSet = _
    ext e
    simp only [Walk.mem_edges_toSubgraph, Walk.edges_append, List.mem_append, mid1, Walk.edges_cons,
      List.mem_cons, wQ, Walk.edges_copy, Walk.edges_reverse, List.mem_reverse, Set.mem_union,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨by rintro (h1 | rfl | rfl | h2)
              · exact Or.inr (Or.inl h1)
              · exact Or.inl (Or.inl rfl)
              · exact Or.inl (Or.inr rfl)
              · exact Or.inr (Or.inr h2),
           by rintro ((rfl | rfl) | h1 | h2)
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (Or.inl rfl))
              · exact Or.inl h1
              · exact Or.inr (Or.inr (Or.inr h2))⟩
  let head2 : Gplus.Walk t_a t_c := walk2 (le_addEdges G E hua.symm) (le_addEdges G E huc)
  have hhead2_path : head2.IsPath := walk2_isPath _ _ hac
  have hdisj_R2 : head2.support.Disjoint p_c.support.tail := by
    intro z hzh hzc
    have hz_pc : z ∈ p_c.support := List.mem_of_mem_tail hzc
    have hc_not_tail : t_c ∉ p_c.support.tail := by
      cases p_c with
      | nil => simp
      | cons _ _ =>
        have hnd := hpc.support_nodup; rw [Walk.support_cons, List.nodup_cons] at hnd
        simpa [Walk.support_cons] using hnd.1
    simp only [head2, walk2, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hzh
    rcases hzh with rfl | rfl | rfl
    · exact Set.disjoint_left.mp hdisj12 (hpc_S1 _ hz_pc) ha_S2
    · exact hu_n1 (hpc_S1 _ hz_pc)
    · exact hc_not_tail hzc
  have hR2_ne : t_a ≠ s₂ := fun hEq =>
    Set.disjoint_left.mp hdisj12 (hEq ▸ hpc_S1 s₂ (Walk.end_mem_support p_c)) ha_S2
  let R₂ : PathPiece Gplus := ⟨t_a, s₂, head2.append p_c, isPath_append_of_disjoint hhead2_path hpc hdisj_R2, hR2_ne⟩
  have hR2_edge : R₂.walk.toSubgraph.edgeSet = {s(t_a, u), s(u, t_c)} ∪ p_c.toSubgraph.edgeSet := by
    change (head2.append p_c).toSubgraph.edgeSet = _
    ext e
    simp only [Walk.mem_edges_toSubgraph, Walk.edges_append, List.mem_append, head2, walk2,
      Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false, Set.mem_union,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  -- Helper: no edge incident to `u` belongs to `edgeUnion M₁ ∪ edgeUnion M₂`!
  have hu_not_M : ∀ e, u ∈ e → e ∉ edgeUnion M₁ ∧ e ∉ edgeUnion M₂ := by
    intro e hue
    constructor
    · intro hm; rw [hM₁_edge] at hm
      rcases hm with ⟨_, hall⟩ | hEq
      · exact hu_n1 (hall u hue)
      · simp only [E, Set.mem_singleton_iff] at hEq; rw [hEq, Sym2.mem_iff] at hue
        rcases hue with h | h; exact hub.ne h; exact huc.ne h
    · intro hm; rw [hM₂_edge] at hm; exact hu_n2 (hm.2 u hue)
  have hM12'_disj : Disjoint (edgeUnion M₁') (edgeUnion M₂') :=
    hdisj_M12.mono (by rw [hM₁_eq]; exact Set.subset_union_right) (by rw [hM₂_eq]; exact Set.subset_union_right)
  have hR1_R2 : Disjoint R₁.walk.toSubgraph.edgeSet R₂.walk.toSubgraph.edgeSet := by
    rw [hR1_edge, hR2_edge, Set.disjoint_left]
    intro e h1 h2
    rcases h1 with h1a | h1b | h1c <;> rcases h2 with h2a | h2b
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1a h2a
      rcases h1a with rfl | rfl <;> rcases h2a with h | h <;>
      · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
        rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
        all_goals first
          | exact hab.symm ha | exact hub.ne hb.symm | exact hub.ne.symm ha
          | exact hbc ha | exact hva.symm ha | exact hva hb | exact huv.ne ha
          | exact huv.ne.symm hb | exact hvc.symm hb | exact huc.ne ha.symm | exact hua.ne ha.symm
          | exact huc.ne hb | exact hvc ha | exact hvc hb | exact hvc.symm ha
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1a
      have hue : u ∈ e := h1a.elim (fun h => h ▸ Sym2.mem_mk_right _ _) (fun h => h ▸ Sym2.mem_mk_left _ _)
      exact (hu_not_M e hue).1 (by rw [hM₁_eq, hP_ed]; exact Or.inl (Or.inr (Or.inr h2b)))
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h2a
      have hue : u ∈ e := h2a.elim (fun h => h ▸ Sym2.mem_mk_right _ _) (fun h => h ▸ Sym2.mem_mk_left _ _)
      exact (hu_not_M e hue).1 (by rw [hM₁_eq, hP_ed]; exact Or.inl (Or.inr (Or.inl h1b)))
    · exact Set.disjoint_left.mp hp_ed h1b h2b
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h2a
      have hue : u ∈ e := h2a.elim (fun h => h ▸ Sym2.mem_mk_right _ _) (fun h => h ▸ Sym2.mem_mk_left _ _)
      exact (hu_not_M e hue).2 (by rw [hM₂_eq]; exact Or.inl h1c)
    · exact Set.disjoint_left.mp hdisj_M12 (by rw [hM₁_eq, hP_ed]; exact Or.inl (Or.inr (Or.inr h2b)))
        (by rw [hM₂_eq]; exact Or.inl h1c)
  have hR2_rest : Disjoint R₂.walk.toSubgraph.edgeSet (edgeUnion (M₁' ++ M₂')) := by
    rw [hR2_edge, edgeUnion_append, Set.disjoint_left]
    intro e h2 hm
    rcases h2 with h2a | h2b
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h2a
      have hue : u ∈ e := h2a.elim (fun h => h ▸ Sym2.mem_mk_right _ _) (fun h => h ▸ Sym2.mem_mk_left _ _)
      rcases hm with hm1 | hm2
      · exact (hu_not_M e hue).1 (by rw [hM₁_eq]; exact Or.inr hm1)
      · exact (hu_not_M e hue).2 (by rw [hM₂_eq]; exact Or.inr hm2)
    · rcases hm with hm1 | hm2
      · exact Set.disjoint_left.mp hP_disj (by rw [hP_ed]; exact Or.inr (Or.inr h2b)) hm1
      · exact Set.disjoint_left.mp hdisj_M12 (by rw [hM₁_eq, hP_ed]; exact Or.inl (Or.inr (Or.inr h2b)))
          (by rw [hM₂_eq]; exact Or.inr hm2)
  have hR1_rest : Disjoint R₁.walk.toSubgraph.edgeSet (edgeUnion (M₁' ++ M₂')) := by
    rw [hR1_edge, edgeUnion_append, Set.disjoint_left]
    intro e h1 hm
    rcases h1 with h1a | h1b | h1c
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1a
      have hue : u ∈ e := h1a.elim (fun h => h ▸ Sym2.mem_mk_right _ _) (fun h => h ▸ Sym2.mem_mk_left _ _)
      rcases hm with hm1 | hm2
      · exact (hu_not_M e hue).1 (by rw [hM₁_eq]; exact Or.inr hm1)
      · exact (hu_not_M e hue).2 (by rw [hM₂_eq]; exact Or.inr hm2)
    · rcases hm with hm1 | hm2
      · exact Set.disjoint_left.mp hP_disj (by rw [hP_ed]; exact Or.inr (Or.inl h1b)) hm1
      · exact Set.disjoint_left.mp hdisj_M12 (by rw [hM₁_eq, hP_ed]; exact Or.inl (Or.inr (Or.inl h1b)))
          (by rw [hM₂_eq]; exact Or.inr hm2)
    · rcases hm with hm1 | hm2
      · exact Set.disjoint_left.mp hdisj_M12 (by rw [hM₁_eq]; exact Or.inr hm1) (by rw [hM₂_eq]; exact Or.inl h1c)
      · exact Set.disjoint_left.mp hQ_disj h1c hm2
  have hfinal_pd : PairwiseEdgeDisj (R₁ :: R₂ :: (M₁' ++ M₂')) :=
    pairwiseEdgeDisj_cons_of_disjoint
      (pairwiseEdgeDisj_cons_of_disjoint
        (pairwiseEdgeDisj_append_of_disjoint hM₁'_pd hM₂'_pd hM12'_disj) hR2_rest)
      (by rw [edgeUnion_cons]; exact Disjoint.union_right hR1_R2 hR1_rest)
  have hfinal_union : edgeUnion (R₁ :: R₂ :: (M₁' ++ M₂')) = G.edgeSet := by
    rw [edgeUnion_cons, edgeUnion_cons, edgeUnion_append, hR1_edge, hR2_edge]
    ext e
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (((rfl | rfl) | hpb_e | hQ_e) | ((rfl | rfl) | hpc_e) | hm1 | hm2)
      · exact hub.symm
      · exact huv
      · have hm : e ∈ edgeUnion M₁ := by rw [hM₁_eq, hP_ed]; exact Or.inl (Or.inr (Or.inl hpb_e))
        rw [hM₁_edge] at hm
        rcases hm with ⟨heG, _⟩ | hEq
        · exact heG
        · exact absurd (hEq ▸ hpb_e) hbc_nb
      · have hm : e ∈ edgeUnion M₂ := by rw [hM₂_eq]; exact Or.inl hQ_e
        rw [hM₂_edge] at hm; exact hm.1
      · exact hua.symm
      · exact huc
      · have hm : e ∈ edgeUnion M₁ := by rw [hM₁_eq, hP_ed]; exact Or.inl (Or.inr (Or.inr hpc_e))
        rw [hM₁_edge] at hm
        rcases hm with ⟨heG, _⟩ | hEq
        · exact heG
        · exact absurd (hEq ▸ hpc_e) hbc_nc
      · have hm : e ∈ edgeUnion M₁ := by rw [hM₁_eq]; exact Or.inr hm1
        rw [hM₁_edge] at hm
        rcases hm with ⟨heG, _⟩ | hEq
        · exact heG
        · exact absurd hbc_in_P (fun h => Set.disjoint_left.mp hP_disj h (hEq ▸ hm1))
      · have hm : e ∈ edgeUnion M₂ := by rw [hM₂_eq]; exact Or.inr hm2
        rw [hM₂_edge] at hm; exact hm.1
    · intro heG
      induction e using Sym2.ind with | _ x y =>
      simp only [SimpleGraph.mem_edgeSet] at heG
      by_cases hxu : x = u
      · subst hxu
        rcases (hNu y).mp heG with rfl | rfl | rfl | rfl
        · exact Or.inl (Or.inl (Or.inr rfl))
        · exact Or.inr (Or.inl (Or.inl (Or.inl Sym2.eq_swap)))
        · exact Or.inl (Or.inl (Or.inl Sym2.eq_swap))
        · exact Or.inr (Or.inl (Or.inl (Or.inr rfl)))
      · by_cases hyu : y = u
        · subst hyu
          rcases (hNu x).mp heG.symm with rfl | rfl | rfl | rfl
          · exact Or.inl (Or.inl (Or.inr Sym2.eq_swap))
          · exact Or.inr (Or.inl (Or.inl (Or.inl rfl)))
          · exact Or.inl (Or.inl (Or.inl rfl))
          · exact Or.inr (Or.inl (Or.inl (Or.inr Sym2.eq_swap)))
        · rcases hcover_Su x hxu with hx1 | hx2
          · have hy1 : y ∈ S₁ := (hcover_Su y hyu).resolve_right (fun hy2 => hno_cross x y hx1 hy2 heG)
            have hm : s(x, y) ∈ edgeUnion M₁ := by
              rw [hM₁_edge]; left
              exact ⟨heG, fun z hz => (Sym2.mem_iff.mp hz).elim (fun h => h ▸ hx1) (fun h => h ▸ hy1)⟩
            rw [hM₁_eq, hP_ed] at hm
            rcases hm with (hbc_eq | h1 | h2) | hm1
            · exact absurd (show s(t_b, t_c) ∈ G.edgeSet from hbc_eq ▸ (show s(x, y) ∈ G.edgeSet from heG)) hnot_bc
            · exact Or.inl (Or.inr (Or.inl h1))
            · exact Or.inr (Or.inl (Or.inr h2))
            · exact Or.inr (Or.inr (Or.inl hm1))
          · have hy2 : y ∈ S₂ := (hcover_Su y hyu).resolve_left (fun hy1 => hno_cross y x hy1 hx2 heG.symm)
            have hm : s(x, y) ∈ edgeUnion M₂ := by
              rw [hM₂_edge]
              exact ⟨heG, fun z hz => (Sym2.mem_iff.mp hz).elim (fun h => h ▸ hx2) (fun h => h ▸ hy2)⟩
            rw [hM₂_eq] at hm
            rcases hm with hQ | hm2
            · exact Or.inl (Or.inr (Or.inr hQ))
            · exact Or.inr (Or.inr (Or.inr hm2))
  obtain ⟨L, hL_dec, hL_len⟩ := cast_decomp_of_edgeUnion_eq (R₁ :: R₂ :: (M₁' ++ M₂')) hfinal_pd hfinal_union
  refine ⟨L, hL_dec, ?_⟩
  simp only [List.length_cons, List.length_append] at hL_len
  omega

/-- **Helper 3 for `C₄` (Case 2)**: If `G - {u, v}` splits into 4 disjoint components
`C₁, C₂, C₃, C₄` with `a₁, b₁ ∈ C₁`, `a₂, b₂ ∈ C₂`, `a₃ ∈ C₃`, `b₃ ∈ C₄`, and `s(a₁, a₂) ≠ s(b₁, b₂)`,
then `G` is good! -/
private lemma c4_case_uv_4comp {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hMax : ∀ z, G.degree z ≤ 5) (ih : SmallerFloor (Fintype.card V))
    (u v a₁ a₂ a₃ b₁ b₂ b₃ : V)
    (huv : G.Adj u v) (hdu : G.degree u = 4) (hdv : G.degree v = 4)
    (hua₁ : G.Adj u a₁) (hua₂ : G.Adj u a₂) (hua₃ : G.Adj u a₃)
    (hvb₁ : G.Adj v b₁) (hvb₂ : G.Adj v b₂) (hvb₃ : G.Adj v b₃)
    (ha₁₂ : a₁ ≠ a₂) (ha₁₃ : a₁ ≠ a₃) (ha₂₃ : a₂ ≠ a₃)
    (ha₁v : a₁ ≠ v) (ha₂v : a₂ ≠ v) (ha₃v : a₃ ≠ v)
    (hb₁₂ : b₁ ≠ b₂) (hb₁₃ : b₁ ≠ b₃) (hb₂₃ : b₂ ≠ b₃)
    (hb₁u : b₁ ≠ u) (hb₂u : b₂ ≠ u) (hb₃u : b₃ ≠ u)
    (hne_ab : s(a₁, a₂) ≠ s(b₁, b₂))
    (hR_a1b1 : (G.induce {z : V | z ≠ u ∧ z ≠ v}).Reachable ⟨a₁, hua₁.ne.symm, ha₁v⟩ ⟨b₁, hb₁u, hvb₁.ne.symm⟩)
    (hR_a2b2 : (G.induce {z : V | z ≠ u ∧ z ≠ v}).Reachable ⟨a₂, hua₂.ne.symm, ha₂v⟩ ⟨b₂, hb₂u, hvb₂.ne.symm⟩)
    (hN12 : ¬ (G.induce {z : V | z ≠ u ∧ z ≠ v}).Reachable ⟨a₁, hua₁.ne.symm, ha₁v⟩ ⟨a₂, hua₂.ne.symm, ha₂v⟩)
    (hN13 : ¬ (G.induce {z : V | z ≠ u ∧ z ≠ v}).Reachable ⟨a₁, hua₁.ne.symm, ha₁v⟩ ⟨a₃, hua₃.ne.symm, ha₃v⟩)
    (hN14 : ¬ (G.induce {z : V | z ≠ u ∧ z ≠ v}).Reachable ⟨a₁, hua₁.ne.symm, ha₁v⟩ ⟨b₃, hb₃u, hvb₃.ne.symm⟩)
    (hN23 : ¬ (G.induce {z : V | z ≠ u ∧ z ≠ v}).Reachable ⟨a₂, hua₂.ne.symm, ha₂v⟩ ⟨a₃, hua₃.ne.symm, ha₃v⟩)
    (hN24 : ¬ (G.induce {z : V | z ≠ u ∧ z ≠ v}).Reachable ⟨a₂, hua₂.ne.symm, ha₂v⟩ ⟨b₃, hb₃u, hvb₃.ne.symm⟩)
    (hN34 : ¬ (G.induce {z : V | z ≠ u ∧ z ≠ v}).Reachable ⟨a₃, hua₃.ne.symm, ha₃v⟩ ⟨b₃, hb₃u, hvb₃.ne.symm⟩) :
    IsFloorGood G := by
  classical
  let S : Set V := {z : V | z ≠ u ∧ z ≠ v}
  let Guv : SimpleGraph S := G.induce S
  have ⟨hNu, hNv, hinc⟩ := c4_incident_edges G u v a₁ a₂ a₃ b₁ b₂ b₃ huv hdu hdv hua₁ hua₂ hua₃
    hvb₁ hvb₂ hvb₃ ha₁₂ ha₁₃ ha₂₃ ha₁v ha₂v ha₃v hb₁₂ hb₁₃ hb₂₃ hb₁u hb₂u hb₃u
  let a1S : S := ⟨a₁, hua₁.ne.symm, ha₁v⟩
  let a2S : S := ⟨a₂, hua₂.ne.symm, ha₂v⟩
  let a3S : S := ⟨a₃, hua₃.ne.symm, ha₃v⟩
  let b1S : S := ⟨b₁, hb₁u, hvb₁.ne.symm⟩
  let b2S : S := ⟨b₂, hb₂u, hvb₂.ne.symm⟩
  let b3S : S := ⟨b₃, hb₃u, hvb₃.ne.symm⟩
  have ha₃b₃ : a₃ ≠ b₃ := fun h => hN34 (by subst h; exact SimpleGraph.Reachable.rfl)
  -- Every `z : S` reaches one of `{a1S, a2S, a3S, b3S}` in `Guv`!
  have hreach_4 : ∀ z : S, Guv.Reachable z a1S ∨ Guv.Reachable z a2S ∨
      Guv.Reachable z a3S ∨ Guv.Reachable z b3S := by
    intro z
    obtain ⟨w⟩ := hConn z.val u
    have hwalk : ∀ {x y : V} (p : G.Walk x y), (hx : x ∈ S) → (y = u ∨ y = v) →
        Guv.Reachable ⟨x, hx⟩ a1S ∨ Guv.Reachable ⟨x, hx⟩ a2S ∨
        Guv.Reachable ⟨x, hx⟩ a3S ∨ Guv.Reachable ⟨x, hx⟩ b3S := by
      intro x y p
      induction p with
      | nil => intro hx hy; exact False.elim (hy.elim hx.1 hx.2)
      | @cons x w' y hxw rest ihp =>
        intro hx hy
        by_cases hwS : w' ∈ S
        · have hadj : Guv.Adj ⟨x, hx⟩ ⟨w', hwS⟩ := hxw
          rcases ihp hwS hy with h1 | h2 | h3 | h4
          · exact Or.inl (hadj.reachable.trans h1)
          · exact Or.inr (Or.inl (hadj.reachable.trans h2))
          · exact Or.inr (Or.inr (Or.inl (hadj.reachable.trans h3)))
          · exact Or.inr (Or.inr (Or.inr (hadj.reachable.trans h4)))
        · have hwuv : w' = u ∨ w' = v := by by_contra h; push Not at h; exact hwS h
          rcases hwuv with rfl | rfl
          · rcases (hNu x).mp hxw.symm with rfl | rfl | rfl | rfl
            · exact absurd rfl hx.2
            · exact Or.inl SimpleGraph.Reachable.rfl
            · exact Or.inr (Or.inl SimpleGraph.Reachable.rfl)
            · exact Or.inr (Or.inr (Or.inl SimpleGraph.Reachable.rfl))
          · rcases (hNv x).mp hxw.symm with rfl | rfl | rfl | rfl
            · exact absurd rfl hx.1
            · exact Or.inl hR_a1b1.symm
            · exact Or.inr (Or.inl hR_a2b2.symm)
            · exact Or.inr (Or.inr (Or.inr SimpleGraph.Reachable.rfl))
    exact hwalk w z.property (Or.inl rfl)
  let S₁ : Set V := {z : V | ∃ hz : z ∈ S, Guv.Reachable ⟨z, hz⟩ a1S ∨ Guv.Reachable ⟨z, hz⟩ a2S}
  let S₂ : Set V := {z : V | ∃ hz : z ∈ S, Guv.Reachable ⟨z, hz⟩ a3S ∨ Guv.Reachable ⟨z, hz⟩ b3S}
  have ha1_S1 : a₁ ∈ S₁ := ⟨a1S.property, Or.inl SimpleGraph.Reachable.rfl⟩
  have ha2_S1 : a₂ ∈ S₁ := ⟨a2S.property, Or.inr SimpleGraph.Reachable.rfl⟩
  have hb1_S1 : b₁ ∈ S₁ := ⟨b1S.property, Or.inl hR_a1b1.symm⟩
  have hb2_S1 : b₂ ∈ S₁ := ⟨b2S.property, Or.inr hR_a2b2.symm⟩
  have ha3_S2 : a₃ ∈ S₂ := ⟨a3S.property, Or.inl SimpleGraph.Reachable.rfl⟩
  have hb3_S2 : b₃ ∈ S₂ := ⟨b3S.property, Or.inr SimpleGraph.Reachable.rfl⟩
  have hS1_sub : ∀ z ∈ S₁, z ∈ S := fun _ ⟨h, _⟩ => h
  have hS2_sub : ∀ z ∈ S₂, z ∈ S := fun _ ⟨h, _⟩ => h
  have hdisj12 : Disjoint S₁ S₂ := by
    rw [Set.disjoint_left]
    rintro z ⟨hz, h1 | h1⟩ ⟨_, h2 | h2⟩
    · exact hN13 (h1.symm.trans h2)
    · exact hN14 (h1.symm.trans h2)
    · exact hN23 (h1.symm.trans h2)
    · exact hN24 (h1.symm.trans h2)
  have hcover_S : ∀ z ∈ S, z ∈ S₁ ∨ z ∈ S₂ := fun z hz => by
    rcases hreach_4 ⟨z, hz⟩ with h1 | h2 | h3 | h4
    · exact Or.inl ⟨hz, Or.inl h1⟩
    · exact Or.inl ⟨hz, Or.inr h2⟩
    · exact Or.inr ⟨hz, Or.inl h3⟩
    · exact Or.inr ⟨hz, Or.inr h4⟩
  have hno_cross : ∀ x y : V, x ∈ S₁ → y ∈ S₂ → ¬ G.Adj x y := by
    rintro x y ⟨hx, h1 | h1⟩ ⟨hy, h2 | h2⟩ hxy
    · exact hN13 (h1.symm.trans ((Adj.reachable (show Guv.Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy)).trans h2))
    · exact hN14 (h1.symm.trans ((Adj.reachable (show Guv.Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy)).trans h2))
    · exact hN23 (h1.symm.trans ((Adj.reachable (show Guv.Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy)).trans h2))
    · exact hN24 (h1.symm.trans ((Adj.reachable (show Guv.Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy)).trans h2))
  have hnot_a : ¬ G.Adj a₁ a₂ := fun h => hN12 (Adj.reachable (show Guv.Adj a1S a2S from h))
  have hnot_b : ¬ G.Adj b₁ b₂ := fun h =>
    hN12 (hR_a1b1.trans ((Adj.reachable (show Guv.Adj b1S b2S from h)).trans hR_a2b2.symm))
  have hnot_3 : ¬ G.Adj a₃ b₃ := fun h => hN34 (Adj.reachable (show Guv.Adj a3S b3S from h))
  let E₁ : Set (Sym2 V) := {s(a₁, a₂), s(b₁, b₂)}
  let E₂ : Set (Sym2 V) := {s(a₃, b₃)}
  let G₁ : SimpleGraph S₁ := induceAdd G S₁ E₁
  let G₂ : SimpleGraph S₂ := induceAdd G S₂ E₂
  -- Connectivity of `G₁` and `G₂`:
  have hG₁_conn : G₁.Connected := by
    have : Nonempty S₁ := ⟨⟨a₁, ha1_S1⟩⟩
    have ha12_G1 : G₁.Adj ⟨a₁, ha1_S1⟩ ⟨a₂, ha2_S1⟩ := ⟨ne_of_apply_ne Subtype.val ha₁₂, Or.inr (Or.inl rfl)⟩
    have hlift : ∀ {x y : S} (w : Guv.Walk x y), (hx : x.val ∈ S₁) →
        G₁.Reachable ⟨x.val, hx⟩ ⟨y.val, by
          rcases hx with ⟨_, h⟩
          exact ⟨y.property, h.imp (fun r => (Walk.reachable w).symm.trans r) (fun r => (Walk.reachable w).symm.trans r)⟩⟩ := by
      intro x y w; induction w with
      | nil => intro hx; exact SimpleGraph.Reachable.rfl
      | @cons x z y hxz rest ihw =>
        intro hx
        have hz : z.val ∈ S₁ := by
          rcases hx with ⟨_, h⟩
          exact ⟨z.property, h.imp (fun r => hxz.symm.reachable.trans r) (fun r => hxz.symm.reachable.trans r)⟩
        exact (Adj.reachable (show G₁.Adj ⟨x.val, hx⟩ ⟨z.val, hz⟩ from ⟨ne_of_apply_ne Subtype.val (G.ne_of_adj hxz), Or.inl hxz⟩)).trans (ihw hz)
    have hto : ∀ x : S₁, G₁.Reachable x ⟨a₁, ha1_S1⟩ := by
      intro x; rcases x.property with ⟨_, h1 | h2⟩
      · obtain ⟨w⟩ := h1; exact hlift w x.property
      · obtain ⟨w⟩ := h2; exact (hlift w x.property).trans ha12_G1.symm.reachable
    exact ⟨fun x y => (hto x).trans (hto y).symm⟩
  have hG₂_conn : G₂.Connected := by
    have : Nonempty S₂ := ⟨⟨a₃, ha3_S2⟩⟩
    have ha3b3_G2 : G₂.Adj ⟨a₃, ha3_S2⟩ ⟨b₃, hb3_S2⟩ := ⟨ne_of_apply_ne Subtype.val ha₃b₃, Or.inr rfl⟩
    have hlift : ∀ {x y : S} (w : Guv.Walk x y), (hx : x.val ∈ S₂) →
        G₂.Reachable ⟨x.val, hx⟩ ⟨y.val, by
          rcases hx with ⟨_, h⟩
          exact ⟨y.property, h.imp (fun r => (Walk.reachable w).symm.trans r) (fun r => (Walk.reachable w).symm.trans r)⟩⟩ := by
      intro x y w; induction w with
      | nil => intro hx; exact SimpleGraph.Reachable.rfl
      | @cons x z y hxz rest ihw =>
        intro hx
        have hz : z.val ∈ S₂ := by
          rcases hx with ⟨_, h⟩
          exact ⟨z.property, h.imp (fun r => hxz.symm.reachable.trans r) (fun r => hxz.symm.reachable.trans r)⟩
        exact (Adj.reachable (show G₂.Adj ⟨x.val, hx⟩ ⟨z.val, hz⟩ from ⟨ne_of_apply_ne Subtype.val (G.ne_of_adj hxz), Or.inl hxz⟩)).trans (ihw hz)
    have hto : ∀ x : S₂, G₂.Reachable x ⟨a₃, ha3_S2⟩ := by
      intro x; rcases x.property with ⟨_, h1 | h2⟩
      · obtain ⟨w⟩ := h1; exact hlift w x.property
      · obtain ⟨w⟩ := h2; exact (hlift w x.property).trans ha3b3_G2.symm.reachable
    exact ⟨fun x y => (hto x).trans (hto y).symm⟩
  -- Degree bounds for `G₁` and `G₂`:
  have hG₁_deg : ∀ z : S₁, G₁.degree z ≤ 5 := by
    intro z
    let Lout : Finset V := ({u, v} : Finset V).filter (fun w => G.Adj z.val w)
    let Gin : Finset S₁ := Finset.univ.filter (fun w : S₁ => s(z.val, w.val) ∈ E₁)
    have hle := degree_induce_add_le G G₁ z Lout Gin
      (by intro w hw; rcases Finset.mem_filter.mp hw with ⟨hwuv, hzw⟩
          refine ⟨hzw, ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hwuv
          rcases hwuv with rfl | rfl
          · exact fun h => (hS1_sub _ h).1 rfl
          · exact fun h => (hS1_sub _ h).2 rfl)
      (by intro w hw hnot; rcases hw.2 with h1 | h2; exact absurd h1 hnot
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
    have hGin_le : Gin.card ≤ Lout.card := by
      let Ga : Finset S₁ := Finset.univ.filter (fun w : S₁ => s(z.val, w.val) = s(a₁, a₂))
      let Gb : Finset S₁ := Finset.univ.filter (fun w : S₁ => s(z.val, w.val) = s(b₁, b₂))
      have hGsub : Gin ⊆ Ga ∪ Gb := by
        intro w hw
        have hE' := (Finset.mem_filter.mp hw).2
        simp only [E₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hE'
        rcases hE' with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
      have hGa_le : Ga.card ≤ if G.Adj z.val u then 1 else 0 := by
        by_cases hza : z.val = a₁ ∨ z.val = a₂
        · have hzu : G.Adj z.val u := hza.elim (fun h => h ▸ hua₁.symm) (fun h => h ▸ hua₂.symm)
          simp only [hzu, ↓reduceIte]
          refine Finset.card_le_one.mpr fun w₁ hw₁ w₂ hw₂ => ?_
          have hEq : s(z.val, w₁.val) = s(z.val, w₂.val) :=
            (Finset.mem_filter.mp hw₁).2.trans (Finset.mem_filter.mp hw₂).2.symm
          simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hEq
          rcases hEq with ⟨_, h⟩ | ⟨h1', h2'⟩; exact Subtype.ext h; exact Subtype.ext (h2'.trans h1')
        · push Not at hza
          have hemp : Ga = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]; intro w hw
            have h1 := (Finset.mem_filter.mp hw).2
            simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h1
            rcases h1 with ⟨h, _⟩ | ⟨h, _⟩; exact hza.1 h; exact hza.2 h
          rw [hemp, Finset.card_empty]; exact Nat.zero_le _
      have hGb_le : Gb.card ≤ if G.Adj z.val v then 1 else 0 := by
        by_cases hzb : z.val = b₁ ∨ z.val = b₂
        · have hzv : G.Adj z.val v := hzb.elim (fun h => h ▸ hvb₁.symm) (fun h => h ▸ hvb₂.symm)
          simp only [hzv, ↓reduceIte]
          refine Finset.card_le_one.mpr fun w₁ hw₁ w₂ hw₂ => ?_
          have hEq : s(z.val, w₁.val) = s(z.val, w₂.val) :=
            (Finset.mem_filter.mp hw₁).2.trans (Finset.mem_filter.mp hw₂).2.symm
          simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hEq
          rcases hEq with ⟨_, h⟩ | ⟨h1', h2'⟩; exact Subtype.ext h; exact Subtype.ext (h2'.trans h1')
        · push Not at hzb
          have hemp : Gb = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]; intro w hw
            have h1 := (Finset.mem_filter.mp hw).2
            simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h1
            rcases h1 with ⟨h, _⟩ | ⟨h, _⟩; exact hzb.1 h; exact hzb.2 h
          rw [hemp, Finset.card_empty]; exact Nat.zero_le _
      have hLout_eq : Lout.card = (if G.Adj z.val u then 1 else 0) + (if G.Adj z.val v then 1 else 0) := by
        by_cases hu : G.Adj z.val u <;> by_cases hv : G.Adj z.val v
        · have : Lout = {u, v} := by ext w; simp [Lout]; rintro (rfl | rfl) <;> assumption
          rw [this, Finset.card_pair huv.ne]; simp [hu, hv]
        · have : Lout = {u} := by
            ext w; simp only [Lout, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor; rintro ⟨rfl | rfl, hw⟩; rfl; exact absurd hw hv; rintro rfl; exact ⟨Or.inl rfl, hu⟩
          rw [this, Finset.card_singleton]; simp [hu, hv]
        · have : Lout = {v} := by
            ext w; simp only [Lout, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor; rintro ⟨rfl | rfl, hw⟩; exact absurd hw hu; rfl; rintro rfl; exact ⟨Or.inr rfl, hv⟩
          rw [this, Finset.card_singleton]; simp [hu, hv]
        · have : Lout = ∅ := by
            ext w; simp only [Lout, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
              Finset.notMem_empty, iff_false, not_and]
            rintro (rfl | rfl) hw; exact hu hw; exact hv hw
          rw [this, Finset.card_empty]; simp [hu, hv]
      have := Finset.card_le_card hGsub; have := Finset.card_union_le Ga Gb; omega
    have := hMax z.val; omega
  have hG₂_deg : ∀ z : S₂, G₂.degree z ≤ 5 := by
    intro z
    by_cases hza : z = ⟨a₃, ha3_S2⟩
    · subst hza
      have hle := degree_induce_add_le G G₂ ⟨a₃, ha3_S2⟩ {u} {⟨b₃, hb3_S2⟩}
        (by intro w hw; simp only [Finset.mem_singleton] at hw; subst hw; exact ⟨hua₃.symm, fun h => (hS2_sub _ h).1 rfl⟩)
        (by intro y hy hnot; rcases hy.2 with h1 | h2; exact absurd h1 hnot
            simp only [E₂, Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
              Prod.swap_prod_mk] at h2
            rcases h2 with ⟨_, h⟩ | ⟨h, _⟩
            · exact Finset.mem_singleton.mpr (Subtype.ext h)
            · exact absurd h ha₃b₃)
      simp only [Finset.card_singleton] at hle; have := hMax a₃; omega
    · by_cases hzb : z = ⟨b₃, hb3_S2⟩
      · subst hzb
        have hle := degree_induce_add_le G G₂ ⟨b₃, hb3_S2⟩ {v} {⟨a₃, ha3_S2⟩}
          (by intro w hw; simp only [Finset.mem_singleton] at hw; subst hw; exact ⟨hvb₃.symm, fun h => (hS2_sub _ h).2 rfl⟩)
          (by intro y hy hnot; rcases hy.2 with h1 | h2; exact absurd h1 hnot
              simp only [E₂, Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
                Prod.swap_prod_mk] at h2
              rcases h2 with ⟨h, _⟩ | ⟨_, h⟩
              · exact absurd h.symm ha₃b₃
              · exact Finset.mem_singleton.mpr (Subtype.ext h))
        simp only [Finset.card_singleton] at hle; have := hMax b₃; omega
      · have hle := degree_induce_add_le G G₂ z ∅ ∅ (by simp)
          (by intro y hy hnot; rcases hy.2 with h1 | h2; exact absurd h1 hnot
              simp only [E₂, Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
                Prod.swap_prod_mk] at h2
              rcases h2 with ⟨h, _⟩ | ⟨h, _⟩
              · exact absurd (Subtype.ext h) hza
              · exact absurd (Subtype.ext h) hzb)
        simp only [Finset.card_empty, add_zero] at hle; have := hMax z.val; omega
  have hcard_sum : Fintype.card S₁ + Fintype.card S₂ + 2 = Fintype.card V := by
    have h1 : Fintype.card S₁ = (Finset.univ.filter (· ∈ S₁)).card := Fintype.card_of_subtype _ (by simp)
    have h2 : Fintype.card S₂ = (Finset.univ.filter (· ∈ S₂)).card := Fintype.card_of_subtype _ (by simp)
    have hS_card : Fintype.card S + 2 = Fintype.card V := card_subtype_ne2 huv.ne
    have hS_eq : Fintype.card S = (Finset.univ.filter (· ∈ S)).card := Fintype.card_of_subtype _ (by simp)
    rw [h1, h2, ← Finset.card_union_of_disjoint]
    · have hu : Finset.univ.filter (· ∈ S₁) ∪ Finset.univ.filter (· ∈ S₂) = Finset.univ.filter (· ∈ S) := by
        ext z; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.elim (hS1_sub z) (hS2_sub z), hcover_S z⟩
      rw [hu, ← hS_eq, hS_card]
    · rw [Finset.disjoint_left]; intro z h1 h2
      exact Set.disjoint_left.mp hdisj12 (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hpos1 : 0 < Fintype.card S₁ := Fintype.card_pos_iff.mpr ⟨⟨a₁, ha1_S1⟩⟩
  have hpos2 : 0 < Fintype.card S₂ := Fintype.card_pos_iff.mpr ⟨⟨a₃, ha3_S2⟩⟩
  obtain ⟨L₁, hL₁_dec, hL₁_len⟩ := isGoodGraph_of_isFloorOrExc (ih S₁ G₁ (by omega) hG₁_conn hG₁_deg)
  obtain ⟨L₂, hL₂_dec, hL₂_len⟩ := isGoodGraph_of_isFloorOrExc (ih S₂ G₂ (by omega) hG₂_conn hG₂_deg)
  let E : Set (Sym2 V) := E₁ ∪ E₂
  let Gplus := addEdges G E
  obtain ⟨M₁, hM₁_len, hM₁_pd, hM₁_union, hM₁_supp, _⟩ :=
    lift_induced_decomp (H := G₁) (Gplus := Gplus)
      (fun _ _ ⟨hne, h⟩ => ⟨Subtype.val_injective.ne hne, h.imp id Or.inl⟩) hL₁_dec
  obtain ⟨M₂, hM₂_len, hM₂_pd, hM₂_union, hM₂_supp, _⟩ :=
    lift_induced_decomp (H := G₂) (Gplus := Gplus)
      (fun _ _ ⟨hne, h⟩ => ⟨Subtype.val_injective.ne hne, h.imp id Or.inr⟩) hL₂_dec
  have hM₁_edge : edgeUnion M₁ = {e ∈ G.edgeSet | ∀ x ∈ e, x ∈ S₁} ∪ E₁ := by
    rw [hM₁_union]; ext e; induction e using Sym2.ind with | _ a b =>
    simp only [Set.mem_image, Set.mem_union, Set.mem_ofPred_eq, SimpleGraph.mem_edgeSet, Sym2.mem_iff,
      E₁, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨e₀, he₀, hEq⟩; induction e₀ using Sym2.ind with | _ x y =>
      simp only [SimpleGraph.mem_edgeSet] at he₀
      simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hEq
      rcases he₀.2 with hG | hE'
      · left; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hG, fun z hz => hz.elim (fun h => h ▸ x.property) (fun h => h ▸ y.property)⟩
        · exact ⟨hG.symm, fun z hz => hz.elim (fun h => h ▸ y.property) (fun h => h ▸ x.property)⟩
      · right; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hE'; rwa [Sym2.eq_swap]
    · rintro (⟨hab, hall⟩ | hEq | hEq)
      · exact ⟨s(⟨a, hall a (Or.inl rfl)⟩, ⟨b, hall b (Or.inr rfl)⟩),
          ⟨ne_of_apply_ne Subtype.val hab.ne, Or.inl hab⟩, rfl⟩
      · exact ⟨s(⟨a₁, ha1_S1⟩, ⟨a₂, ha2_S1⟩), ⟨ne_of_apply_ne Subtype.val ha₁₂, Or.inr (Or.inl rfl)⟩, hEq.symm⟩
      · exact ⟨s(⟨b₁, hb1_S1⟩, ⟨b₂, hb2_S1⟩), ⟨ne_of_apply_ne Subtype.val hb₁₂, Or.inr (Or.inr rfl)⟩, hEq.symm⟩
  have hM₂_edge : edgeUnion M₂ = {e ∈ G.edgeSet | ∀ x ∈ e, x ∈ S₂} ∪ E₂ := by
    rw [hM₂_union]; ext e; induction e using Sym2.ind with | _ a b =>
    simp only [Set.mem_image, Set.mem_union, Set.mem_ofPred_eq, SimpleGraph.mem_edgeSet, Sym2.mem_iff,
      E₂, Set.mem_singleton_iff]
    constructor
    · rintro ⟨e₀, he₀, hEq⟩; induction e₀ using Sym2.ind with | _ x y =>
      simp only [SimpleGraph.mem_edgeSet] at he₀
      simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hEq
      rcases he₀.2 with hG | hE'
      · left; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hG, fun z hz => hz.elim (fun h => h ▸ x.property) (fun h => h ▸ y.property)⟩
        · exact ⟨hG.symm, fun z hz => hz.elim (fun h => h ▸ y.property) (fun h => h ▸ x.property)⟩
      · right; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hE'; rwa [Sym2.eq_swap]
    · rintro (⟨hab, hall⟩ | hEq)
      · exact ⟨s(⟨a, hall a (Or.inl rfl)⟩, ⟨b, hall b (Or.inr rfl)⟩),
          ⟨ne_of_apply_ne Subtype.val hab.ne, Or.inl hab⟩, rfl⟩
      · exact ⟨s(⟨a₃, ha3_S2⟩, ⟨b₃, hb3_S2⟩), ⟨ne_of_apply_ne Subtype.val ha₃b₃, Or.inr rfl⟩, hEq.symm⟩
  have huv_not_M : ∀ e, (u ∈ e ∨ v ∈ e) → e ∉ edgeUnion M₁ ∧ e ∉ edgeUnion M₂ := by
    intro e huv_e
    have h1 : ∀ z ∈ S₁, z ≠ u ∧ z ≠ v := hS1_sub
    have h2 : ∀ z ∈ S₂, z ≠ u ∧ z ≠ v := hS2_sub
    constructor
    · intro hm; rw [hM₁_edge] at hm
      rcases hm with ⟨_, hall⟩ | (rfl | rfl)
      · rcases huv_e with h | h; exact (h1 u (hall u h)).1 rfl; exact (h1 v (hall v h)).2 rfl
      · rcases huv_e with h | h <;> (simp only [Sym2.mem_iff] at h; rcases h with h' | h')
        · exact hua₁.ne h'
        · exact hua₂.ne h'
        · exact ha₁v h'.symm
        · exact ha₂v h'.symm
      · rcases huv_e with h | h <;> (simp only [Sym2.mem_iff] at h; rcases h with h' | h')
        · exact hb₁u h'.symm
        · exact hb₂u h'.symm
        · exact hvb₁.ne h'
        · exact hvb₂.ne h'
    · intro hm; rw [hM₂_edge] at hm
      rcases hm with ⟨_, hall⟩ | rfl
      · rcases huv_e with h | h; exact (h2 u (hall u h)).1 rfl; exact (h2 v (hall v h)).2 rfl
      · rcases huv_e with h | h <;> (simp only [Sym2.mem_iff] at h; rcases h with h' | h')
        · exact hua₃.ne h'
        · exact hb₃u h'.symm
        · exact ha₃v h'.symm
        · exact hvb₃.ne h'
  -- Replace `s(a₁, a₂)` by `a₁ - u - a₂` and `s(b₁, b₂)` by `b₁ - v - b₂` in `M₁`!
  let r₁ : Gplus.Walk a₁ a₂ := walk2 (le_addEdges G E hua₁.symm) (le_addEdges G E hua₂)
  have hr₁_edge : r₁.toSubgraph.edgeSet = {s(a₁, u), s(u, a₂)} := walk2_edgeSet _ _
  obtain ⟨M₁a, hM₁a_len, hM₁a_pd, hM₁a_union, hM₁a_supp⟩ :=
    replace_edge_in_list M₁ hM₁_pd S₁ hM₁_supp (by rw [hM₁_edge]; exact Or.inr (Or.inl rfl))
      r₁ (walk2_isPath _ _ ha₁₂)
      (by intro z hz h1 h2; simp only [r₁, walk2, Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl
          · exact absurd rfl h1
          · exact fun h => (hS1_sub _ h).1 rfl
          · exact absurd rfl h2)
      (by rw [hr₁_edge, Set.disjoint_left]; intro e he1 he2
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he1
          rcases he1 with rfl | rfl
          · exact (huv_not_M _ (Or.inl (Sym2.mem_mk_right _ _))).1 he2.1
          · exact (huv_not_M _ (Or.inl (Sym2.mem_mk_left _ _))).1 he2.1)
  let r₂ : Gplus.Walk b₁ b₂ := walk2 (le_addEdges G E hvb₁.symm) (le_addEdges G E hvb₂)
  have hr₂_edge : r₂.toSubgraph.edgeSet = {s(b₁, v), s(v, b₂)} := walk2_edgeSet _ _
  obtain ⟨M₁', hM₁'_len, hM₁'_pd, hM₁'_union, _⟩ :=
    replace_edge_in_list M₁a hM₁a_pd (S₁ ∪ {z | z ∈ r₁.support}) hM₁a_supp
      (by rw [hM₁a_union, hM₁_edge]; exact Or.inr ⟨Or.inr (Or.inr rfl), hne_ab.symm⟩)
      r₂ (walk2_isPath _ _ hb₁₂)
      (by intro z hz h1 h2; simp only [r₂, walk2, Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl
          · exact absurd rfl h1
          · rintro (hS | hr1)
            · exact (hS1_sub _ hS).2 rfl
            · simp only [Set.mem_ofPred_eq, r₁, walk2, Walk.support_cons, Walk.support_nil,
                List.mem_cons, List.not_mem_nil, or_false] at hr1
              rcases hr1 with h | h | h
              · exact ha₁v h.symm
              · exact huv.ne h.symm
              · exact ha₂v h.symm
          · exact absurd rfl h2)
      (by rw [hr₂_edge, hM₁a_union, hr₁_edge, Set.disjoint_left]; intro e he2 heM
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he2
          rcases heM with ⟨heR1 | heM1, _⟩
          · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at heR1
            rcases he2 with rfl | rfl <;> rcases heR1 with h | h <;>
            · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
              rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
              all_goals first
                | exact huv.ne h1 | exact huv.ne.symm h1 | exact huv.ne h2 | exact huv.ne.symm h2
                | exact ha₁v h1.symm | exact ha₁v h2.symm | exact ha₂v h1.symm | exact ha₂v h2.symm
                | exact hb₁u h1 | exact hb₁u h2 | exact hb₂u h1 | exact hb₂u h2
          · rcases he2 with rfl | rfl
            · exact (huv_not_M _ (Or.inr (Sym2.mem_mk_right _ _))).1 heM1.1
            · exact (huv_not_M _ (Or.inr (Sym2.mem_mk_left _ _))).1 heM1.1)
  -- Replace `s(a₃, b₃)` by `a₃ - u - v - b₃` in `M₂`!
  let r₃ : Gplus.Walk a₃ b₃ := walk3 (le_addEdges G E hua₃.symm) (le_addEdges G E huv) (le_addEdges G E hvb₃)
  have hr₃_edge : r₃.toSubgraph.edgeSet = {s(a₃, u), s(u, v), s(v, b₃)} := walk3_edgeSet _ _ _
  obtain ⟨M₂', hM₂'_len, hM₂'_pd, hM₂'_union, _⟩ :=
    replace_edge_in_list M₂ hM₂_pd S₂ hM₂_supp (by rw [hM₂_edge]; exact Or.inr rfl)
      r₃ (walk3_isPath _ _ _ ha₃v ha₃b₃ hb₃u.symm)
      (by intro z hz h1 h2; simp only [r₃, walk3, walk2, Walk.support_cons, Walk.support_nil,
            List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl | rfl
          · exact absurd rfl h1
          · exact fun h => (hS2_sub _ h).1 rfl
          · exact fun h => (hS2_sub _ h).2 rfl
          · exact absurd rfl h2)
      (by rw [hr₃_edge, Set.disjoint_left]; intro e he3 he2
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he3
          rcases he3 with rfl | rfl | rfl
          · exact (huv_not_M _ (Or.inl (Sym2.mem_mk_right _ _))).2 he2.1
          · exact (huv_not_M _ (Or.inl (Sym2.mem_mk_left _ _))).2 he2.1
          · exact (huv_not_M _ (Or.inr (Sym2.mem_mk_left _ _))).2 he2.1)
  -- Check `M₁'` and `M₂'` are edge-disjoint and partition `G.edgeSet`!
  have hdisj_M12 : Disjoint (edgeUnion M₁) (edgeUnion M₂) := by
    rw [hM₁_edge, hM₂_edge, Set.disjoint_left]
    intro e h1 h2
    induction e using Sym2.ind with | _ a b =>
    have ha1 : a ∈ S₁ := by
      rcases h1 with ⟨_, h⟩ | (hEq | hEq)
      · exact h a (Sym2.mem_mk_left _ _)
      · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hEq
        rcases hEq with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact ha1_S1; exact ha2_S1
      · simp only [Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hEq
        rcases hEq with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact hb1_S1; exact hb2_S1
    have ha2 : a ∈ S₂ := by
      rcases h2 with ⟨_, h⟩ | hEq
      · exact h a (Sym2.mem_mk_left _ _)
      · simp only [E₂, Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
          Prod.swap_prod_mk] at hEq
        rcases hEq with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact ha3_S2; exact hb3_S2
    exact Set.disjoint_left.mp hdisj12 ha1 ha2
  have hdisj_fin : Disjoint (edgeUnion M₁') (edgeUnion M₂') := by
    rw [hM₁'_union, hr₂_edge, hM₁a_union, hr₁_edge, hM₂'_union, hr₃_edge, Set.disjoint_left]
    intro e h1 h2
    rcases h1 with h1b | ⟨h1a | h1m, _⟩ <;> rcases h2 with h2r | h2m
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1b h2r
      rcases h1b with rfl | rfl <;> rcases h2r with h | h | h <;>
      · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
        rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
        all_goals first
          | exact huv.ne ha | exact huv.ne.symm ha | exact huv.ne hb | exact huv.ne.symm hb
          | exact hb₁u ha | exact hb₁u hb | exact hb₂u ha | exact hb₂u hb
          | exact ha₃v ha.symm | exact ha₃v hb.symm | exact hb₁₃ ha | exact hb₁₃ hb
          | exact hb₂₃ ha | exact hb₂₃ hb | exact hvb₁.ne ha | exact hvb₁.ne.symm ha
          | exact hvb₁.ne hb | exact hvb₁.ne.symm hb | exact hvb₂.ne ha | exact hvb₂.ne.symm ha
          | exact hvb₂.ne hb | exact hvb₂.ne.symm hb
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1b
      rcases h1b with rfl | rfl
      · exact (huv_not_M _ (Or.inr (Sym2.mem_mk_right _ _))).2 h2m.1
      · exact (huv_not_M _ (Or.inr (Sym2.mem_mk_left _ _))).2 h2m.1
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1a h2r
      rcases h1a with rfl | rfl <;> rcases h2r with h | h | h <;>
      · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
        rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
        all_goals first
          | exact huv.ne ha | exact huv.ne.symm ha | exact huv.ne hb | exact huv.ne.symm hb
          | exact ha₁v ha | exact ha₁v hb | exact ha₂v ha | exact ha₂v hb
          | exact hb₃u ha.symm | exact hb₃u hb.symm | exact ha₁₃ ha | exact ha₁₃ hb
          | exact ha₂₃ ha | exact ha₂₃ hb | exact hua₁.ne ha | exact hua₁.ne.symm ha
          | exact hua₁.ne hb | exact hua₁.ne.symm hb | exact hua₂.ne ha | exact hua₂.ne.symm ha
          | exact hua₂.ne hb | exact hua₂.ne.symm hb
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1a
      rcases h1a with rfl | rfl
      · exact (huv_not_M _ (Or.inl (Sym2.mem_mk_right _ _))).2 h2m.1
      · exact (huv_not_M _ (Or.inl (Sym2.mem_mk_left _ _))).2 h2m.1
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h2r
      rcases h2r with rfl | rfl | rfl
      · exact (huv_not_M _ (Or.inl (Sym2.mem_mk_right _ _))).1 h1m.1
      · exact (huv_not_M _ (Or.inl (Sym2.mem_mk_left _ _))).1 h1m.1
      · exact (huv_not_M _ (Or.inr (Sym2.mem_mk_left _ _))).1 h1m.1
    · exact Set.disjoint_left.mp hdisj_M12 h1m.1 h2m.1
  have hfinal_union : edgeUnion (M₁' ++ M₂') = G.edgeSet := by
    rw [edgeUnion_append, hM₁'_union, hr₂_edge, hM₁a_union, hr₁_edge, hM₂'_union, hr₃_edge, hM₁_edge, hM₂_edge]
    ext e
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      E₁, E₂]
    constructor
    · rintro (((rfl | rfl) | ⟨(rfl | rfl) | ⟨⟨heG, _⟩ | (rfl | rfl), hne1⟩, hne2⟩) |
        ((rfl | rfl | rfl) | ⟨⟨heG, _⟩ | rfl, hne3⟩))
      · exact hvb₁.symm
      · exact hvb₂
      · exact hua₁.symm
      · exact hua₂
      · exact heG
      · exact absurd rfl hne1
      · exact absurd rfl hne2
      · exact hua₃.symm
      · exact huv
      · exact hvb₃
      · exact heG
      · exact absurd rfl hne3
    · intro heG
      by_cases huv_e : u ∈ e ∨ v ∈ e
      · have hm : e ∈ {e ∈ G.edgeSet | u ∈ e ∨ v ∈ e} := ⟨heG, huv_e⟩
        rw [hinc] at hm; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inl (Or.inr (Or.inl rfl)))
        · exact Or.inl (Or.inr ⟨Or.inl (Or.inl Sym2.eq_swap), by
            intro h; exact (huv_not_M _ (Or.inl (Sym2.mem_mk_left _ _))).1 (by rw [hM₁_edge, h]; exact Or.inr (Or.inr rfl))⟩)
        · exact Or.inl (Or.inr ⟨Or.inl (Or.inr rfl), by
            intro h; exact (huv_not_M _ (Or.inl (Sym2.mem_mk_left _ _))).1 (by rw [hM₁_edge, h]; exact Or.inr (Or.inr rfl))⟩)
        · exact Or.inr (Or.inl (Or.inl Sym2.eq_swap))
        · exact Or.inl (Or.inl (Or.inl Sym2.eq_swap))
        · exact Or.inl (Or.inl (Or.inr rfl))
        · exact Or.inr (Or.inl (Or.inr (Or.inr rfl)))
      · push Not at huv_e
        induction e using Sym2.ind with | _ x y =>
        simp only [SimpleGraph.mem_edgeSet, Sym2.mem_iff, not_or] at heG huv_e
        have hxS : x ∈ S := ⟨Ne.symm huv_e.1.1, Ne.symm huv_e.2.1⟩
        have hyS : y ∈ S := ⟨Ne.symm huv_e.1.2, Ne.symm huv_e.2.2⟩
        rcases hcover_S x hxS with hx1 | hx2
        · have hy1 : y ∈ S₁ := (hcover_S y hyS).resolve_right (fun hy2 => hno_cross x y hx1 hy2 heG)
          left; right
          refine ⟨Or.inr ⟨Or.inl ⟨heG, fun z hz => (Sym2.mem_iff.mp hz).elim (fun h => h ▸ hx1) (fun h => h ▸ hy1)⟩, ?_⟩, ?_⟩
          · intro h; exact hnot_a (show s(a₁, a₂) ∈ G.edgeSet from h ▸ (show s(x, y) ∈ G.edgeSet from heG))
          · intro h; exact hnot_b (show s(b₁, b₂) ∈ G.edgeSet from h ▸ (show s(x, y) ∈ G.edgeSet from heG))
        · have hy2 : y ∈ S₂ := (hcover_S y hyS).resolve_left (fun hy1 => hno_cross y x hy1 hx2 heG.symm)
          right; right
          refine ⟨Or.inl ⟨heG, fun z hz => (Sym2.mem_iff.mp hz).elim (fun h => h ▸ hx2) (fun h => h ▸ hy2)⟩, ?_⟩
          intro h; exact hnot_3 (show s(a₃, b₃) ∈ G.edgeSet from h ▸ (show s(x, y) ∈ G.edgeSet from heG))
  obtain ⟨L, hL_dec, hL_len⟩ :=
    cast_decomp_of_edgeUnion_eq (M₁' ++ M₂') (pairwiseEdgeDisj_append_of_disjoint hM₁'_pd hM₂'_pd hdisj_fin) hfinal_union
  refine ⟨L, hL_dec, ?_⟩
  simp only [List.length_append] at hL_len
  omega

/-- **Claim 4 (`reduce_C4`)**: An edge `uv` with `G.degree u = 4`, `G.degree v = 4`,
`N(u) \ {v} = {t₁, t₂, t₃}`, `N(v) \ {u} = {w₁, w₂, w₃}`, `¬ G.Adj t₁ t₂`, `¬ G.Adj w₁ w₂`,
and `t₃ ≠ w₃` is reducible! -/
private theorem reduce_C4 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hMax : ∀ z, G.degree z ≤ 5) (ih : SmallerFloor (Fintype.card V))
    (hcard6 : 6 ≤ Fintype.card V)
    (u v t₁ t₂ t₃ w₁ w₂ w₃ : V)
    (huv : G.Adj u v) (hdu : G.degree u = 4) (hdv : G.degree v = 4)
    (hut₁ : G.Adj u t₁) (hut₂ : G.Adj u t₂) (hut₃ : G.Adj u t₃)
    (hvw₁ : G.Adj v w₁) (hvw₂ : G.Adj v w₂) (hvw₃ : G.Adj v w₃)
    (ht₁₂ : t₁ ≠ t₂) (ht₁₃ : t₁ ≠ t₃) (ht₂₃ : t₂ ≠ t₃)
    (ht₁v : t₁ ≠ v) (ht₂v : t₂ ≠ v) (ht₃v : t₃ ≠ v)
    (hw₁₂ : w₁ ≠ w₂) (hw₁₃ : w₁ ≠ w₃) (hw₂₃ : w₂ ≠ w₃)
    (hw₁u : w₁ ≠ u) (hw₂u : w₂ ≠ u) (hw₃u : w₃ ≠ u)
    (hnot_t : ¬ G.Adj t₁ t₂) (hnot_w : ¬ G.Adj w₁ w₂) (ht₃w₃ : t₃ ≠ w₃) :
    IsFloorGood G := by
  classical
  -- Step 1: Rule out `uv` being a cut-edge via `reduce_C2`!
  by_cases hcut : ¬ (delEdges G {s(u, v)}).Connected
  · exact reduce_C2 G hConn hMax ih u v huv (by rw [hdu]; exact ⟨2, rfl⟩)
      (by rw [hdv]; exact ⟨2, rfl⟩) hcut
  push Not at hcut
  have ⟨hNu, hNv, _⟩ := c4_incident_edges G u v t₁ t₂ t₃ w₁ w₂ w₃ huv hdu hdv hut₁ hut₂ hut₃
    hvw₁ hvw₂ hvw₃ ht₁₂ ht₁₃ ht₂₃ ht₁v ht₂v ht₃v hw₁₂ hw₁₃ hw₂₃ hw₁u hw₂u hw₃u
  let S : Set V := {z : V | z ≠ u ∧ z ≠ v}
  let Guv : SimpleGraph S := G.induce S
  let t1S : S := ⟨t₁, hut₁.ne.symm, ht₁v⟩
  let t2S : S := ⟨t₂, hut₂.ne.symm, ht₂v⟩
  let t3S : S := ⟨t₃, hut₃.ne.symm, ht₃v⟩
  let w1S : S := ⟨w₁, hw₁u, hvw₁.ne.symm⟩
  let w2S : S := ⟨w₂, hw₂u, hvw₂.ne.symm⟩
  let w3S : S := ⟨w₃, hw₃u, hvw₃.ne.symm⟩
  let Tset : Finset V := {t₁, t₂, t₃}
  let Wset : Finset V := {w₁, w₂, w₃}
  let K : Finset V := Tset ∩ Wset
  have hTcard : Tset.card = 3 := by
    simp only [Tset]; rw [Finset.card_insert_of_notMem (by simp [ht₁₂, ht₁₃]), Finset.card_pair ht₂₃]
  have hWcard : Wset.card = 3 := by
    simp only [Wset]; rw [Finset.card_insert_of_notMem (by simp [hw₁₂, hw₁₃]), Finset.card_pair hw₂₃]
  -- Helper: connectivity of `induceAdd G S E` when all 6 anchors `{t1S..w3S}` are mutually reachable!
  have hconn6 : ∀ (E : Set (Sym2 V)),
      (∀ b ∈ ({t1S, t2S, t3S, w1S, w2S, w3S} : Set S), (induceAdd G S E).Reachable b t1S) →
      (induceAdd G S E).Connected := by
    intro E hto
    apply connected_of_anchors hConn (H := induceAdd G S E)
      (fun _ _ h => ⟨ne_of_apply_ne Subtype.val h.ne, Or.inl h⟩)
      (B := {t1S, t2S, t3S, w1S, w2S, w3S}) ⟨t1S, Or.inl rfl⟩
    · intro b₁ hb₁ b₂ hb₂; exact (hto b₁ hb₁).trans (hto b₂ hb₂).symm
    · intro z w hw hzw
      have hwuv : w = u ∨ w = v := by by_contra h; push Not at h; exact hw h
      rcases hwuv with rfl | rfl
      · rcases (hNu z.val).mp hzw.symm with h | h | h | h
        · exact absurd h z.property.2
        · exact Or.inl (Subtype.ext h)
        · exact Or.inr (Or.inl (Subtype.ext h))
        · exact Or.inr (Or.inr (Or.inl (Subtype.ext h)))
      · rcases (hNv z.val).mp hzw.symm with h | h | h | h
        · exact absurd h z.property.1
        · exact Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext h)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Subtype.ext h)))))
  -- Step 2: Check `K.card` (3 common neighbors, 2 common neighbors, or ≤ 1 common neighbor)!
  have hK_le : K.card ≤ 3 := by
    have hle : K.card ≤ Tset.card := Finset.card_le_card Finset.inter_subset_left; omega
  by_cases hK3 : K.card = 3
  · -- 3 common neighbors: `Tset = Wset`! Since `t₃ ≠ w₃`, `s(t₁, t₂) ≠ s(w₁, w₂)`,
    -- and `{t₁, t₂}, {w₁, w₂}` are 2 distinct edges on a 3-set so they span all 3 vertices!
    have hTW_eq : Tset = Wset := by
      have h1 : K = Tset := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      have h2 : K = Wset := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      exact h1.symm.trans h2
    have hne_tw : s(t₁, t₂) ≠ s(w₁, w₂) := by
      intro hEq
      have hpair : ({t₁, t₂} : Finset V) = {w₁, w₂} := by
        ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
        have := congrArg (z ∈ ·) hEq; exact iff_of_eq (by simpa only [Sym2.mem_iff] using this)
      have ht3_in : t₃ ∈ Wset := hTW_eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self t₃))
      simp only [Wset, Finset.mem_insert, Finset.mem_singleton] at ht3_in
      rcases ht3_in with h | h | h
      · have : t₃ ∈ ({t₁, t₂} : Finset V) := hpair.symm ▸ (by rw [h]; exact Finset.mem_insert_self w₁ {w₂})
        simp [ht₁₃.symm, ht₂₃.symm] at this
      · have : t₃ ∈ ({t₁, t₂} : Finset V) := hpair.symm ▸ (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self w₂))
        simp [ht₁₃.symm, ht₂₃.symm] at this
      · exact ht₃w₃ h
    apply c4_two_fake_connected G hMax ih hcard6 u v t₁ t₂ t₃ w₁ w₂ w₃ huv hdu hdv hut₁ hut₂ hut₃
      hvw₁ hvw₂ hvw₃ ht₁₂ ht₁₃ ht₂₃ ht₁v ht₂v ht₃v hw₁₂ hw₁₃ hw₂₃ hw₁u hw₂u hw₃u
      hnot_t hnot_w hne_tw ht₃w₃
    apply hconn6 {s(t₁, t₂), s(w₁, w₂)}
    let H := induceAdd G S {s(t₁, t₂), s(w₁, w₂)}
    have ha12 : H.Adj t1S t2S := ⟨ne_of_apply_ne Subtype.val ht₁₂, Or.inr (Or.inl rfl)⟩
    have hb12 : H.Adj w1S w2S := ⟨ne_of_apply_ne Subtype.val hw₁₂, Or.inr (Or.inr rfl)⟩
    have ht3_in_w12 : t₃ = w₁ ∨ t₃ = w₂ := by
      have ht3_W : t₃ ∈ Wset := hTW_eq ▸ by simp [Tset]
      simp only [Wset, Finset.mem_insert, Finset.mem_singleton] at ht3_W
      rcases ht3_W with h | h | h; exact Or.inl h; exact Or.inr h; exact absurd h ht₃w₃
    have hw1_in_T : w₁ = t₁ ∨ w₁ = t₂ ∨ w₁ = t₃ := by
      have : w₁ ∈ Tset := hTW_eq.symm ▸ (by simp [Wset]); simpa [Tset] using this
    have hw2_in_T : w₂ = t₁ ∨ w₂ = t₂ ∨ w₂ = t₃ := by
      have : w₂ ∈ Tset := hTW_eq.symm ▸ (by simp [Wset]); simpa [Tset] using this
    have hw3_in_T : w₃ = t₁ ∨ w₃ = t₂ ∨ w₃ = t₃ := by
      have : w₃ ∈ Tset := hTW_eq.symm ▸ (by simp [Wset]); simpa [Tset] using this
    have ht3_reach : H.Reachable t3S t1S := by
      rcases ht3_in_w12 with h31 | h32
      · have hEq3 : t3S = w1S := Subtype.ext h31
        rcases hw2_in_T with h21 | h22 | h23
        · exact hEq3 ▸ hb12.reachable.trans ((Subtype.ext h21 : w2S = t1S) ▸ SimpleGraph.Reachable.rfl)
        · exact hEq3 ▸ hb12.reachable.trans ((Subtype.ext h22 : w2S = t2S) ▸ ha12.symm.reachable)
        · exact absurd (h23.trans h31) hw₁₂.symm
      · have hEq3 : t3S = w2S := Subtype.ext h32
        rcases hw1_in_T with h11 | h12 | h13
        · exact hEq3 ▸ hb12.symm.reachable.trans ((Subtype.ext h11 : w1S = t1S) ▸ SimpleGraph.Reachable.rfl)
        · exact hEq3 ▸ hb12.symm.reachable.trans ((Subtype.ext h12 : w1S = t2S) ▸ ha12.symm.reachable)
        · exact absurd (h13.trans h32) hw₁₂
    have hT_reach : ∀ z : S, (z.val = t₁ ∨ z.val = t₂ ∨ z.val = t₃) → H.Reachable z t1S := by
      intro z hz
      rcases hz with h | h | h
      · exact (Subtype.ext h : z = t1S) ▸ SimpleGraph.Reachable.rfl
      · exact (Subtype.ext h : z = t2S) ▸ ha12.symm.reachable
      · exact (Subtype.ext h : z = t3S) ▸ ht3_reach
    intro b hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact SimpleGraph.Reachable.rfl
    · exact ha12.symm.reachable
    · exact ht3_reach
    · exact hT_reach w1S hw1_in_T
    · exact hT_reach w2S hw2_in_T
    · exact hT_reach w3S hw3_in_T
  by_cases hK2 : K.card = 2
  · -- 2 common neighbors: call `reduce_C3`!
    obtain ⟨x, y, hxy, hK_eq⟩ := Finset.card_eq_two.mp hK2
    have hxT : x ∈ Tset := (Finset.mem_inter.mp (hK_eq ▸ Finset.mem_insert_self x {y})).1
    have hxW : x ∈ Wset := (Finset.mem_inter.mp (hK_eq ▸ Finset.mem_insert_self x {y})).2
    have hyT : y ∈ Tset := (Finset.mem_inter.mp (hK_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))).1
    have hyW : y ∈ Wset := (Finset.mem_inter.mp (hK_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))).2
    have hTK : (Tset \ K).card = 1 := by
      rw [Finset.card_sdiff_of_subset Finset.inter_subset_left, hTcard, hK2]
    have hWK : (Wset \ K).card = 1 := by
      rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, hWcard, hK2]
    obtain ⟨u', hu'_eq⟩ := Finset.card_eq_one.mp hTK
    obtain ⟨v', hv'_eq⟩ := Finset.card_eq_one.mp hWK
    have hu'_mem : u' ∈ Tset \ K := hu'_eq ▸ Finset.mem_singleton_self u'
    have hv'_mem : v' ∈ Wset \ K := hv'_eq ▸ Finset.mem_singleton_self v'
    have hT_adj : ∀ z ∈ Tset, G.Adj u z ∧ z ≠ v := by
      intro z hz; simp only [Tset, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl; exact ⟨hut₁, ht₁v⟩; exact ⟨hut₂, ht₂v⟩; exact ⟨hut₃, ht₃v⟩
    have hW_adj : ∀ z ∈ Wset, G.Adj v z ∧ z ≠ u := by
      intro z hz; simp only [Wset, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl; exact ⟨hvw₁, hw₁u⟩; exact ⟨hvw₂, hw₂u⟩; exact ⟨hvw₃, hw₃u⟩
    have hu'T := (Finset.mem_sdiff.mp hu'_mem).1
    have hu'nK := (Finset.mem_sdiff.mp hu'_mem).2
    have hv'W := (Finset.mem_sdiff.mp hv'_mem).1
    have hv'nK := (Finset.mem_sdiff.mp hv'_mem).2
    rw [hK_eq, Finset.mem_insert, Finset.mem_singleton, not_or] at hu'nK hv'nK
    have hu'v' : u' ≠ v' := by
      rintro rfl; exact (Finset.mem_sdiff.mp hu'_mem).2 (Finset.mem_inter.mpr ⟨hu'T, hv'W⟩)
    exact reduce_C3 G hConn hMax ih u v x y u' v' huv hdu hdv
      (hT_adj x hxT).1 (hT_adj y hyT).1 (hT_adj u' hu'T).1
      (hW_adj x hxW).1 (hW_adj y hyW).1 (hW_adj v' hv'W).1
      hxy hu'nK.1 hu'nK.2 (hT_adj u' hu'T).2 hv'nK.1 hv'nK.2 (hW_adj v' hv'W).2 hu'v'
  -- Now `K.card ≤ 1` (`|T ∩ W| ≤ 1`)!
  have hK_le1 : K.card ≤ 1 := by omega
  have hTW_unique : ∀ a b : V, a ∈ Tset → a ∈ Wset → b ∈ Tset → b ∈ Wset → a = b := by
    intro a b haT haW hbT hbW
    exact Finset.card_le_one.mp hK_le1 a (Finset.mem_inter.mpr ⟨haT, haW⟩) b (Finset.mem_inter.mpr ⟨hbT, hbW⟩)
  -- Helper: any non-edge pair `{a₁, a₂} ⊆ Tset` and `{b₁, b₂} ⊆ Wset` have `s(a₁, a₂) ≠ s(b₁, b₂)`!
  have hne_pair_of_K1 : ∀ a₁ a₂ b₁ b₂ : V, a₁ ∈ Tset → a₂ ∈ Tset → a₁ ≠ a₂ →
      b₁ ∈ Wset → b₂ ∈ Wset → s(a₁, a₂) ≠ s(b₁, b₂) := by
    intro a₁ a₂ b₁ b₂ ha1 ha2 hne hb1 hb2 hEq
    simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hEq
    rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne (hTW_unique a₁ a₂ ha1 hb1 ha2 hb2)
    · exact hne (hTW_unique a₁ a₂ ha1 hb2 ha2 hb1)
  -- Step 3: Analyze components of `Guv` on `{t1S, t2S, t3S}` and `{w1S, w2S, w3S}`!
  let comp (x : S) : Guv.ConnectedComponent := Guv.connectedComponentMk x
  let CT : Finset Guv.ConnectedComponent := {comp t1S, comp t2S, comp t3S}
  let CW : Finset Guv.ConnectedComponent := {comp w1S, comp w2S, comp w3S}
  -- Helper: if `x ∈ Tset` has `comp xS ∉ CW`, then `x` cannot reach `v` in `G - u`!
  have hnot_reach_Gu_of_notCW : ∀ (x : S), comp x ∉ CW →
      ¬ (G.induce {z : V | z ≠ u}).Reachable ⟨v, huv.ne.symm⟩ ⟨x.val, x.property.1⟩ := by
    intro x hxCW hreach
    obtain ⟨w⟩ := hreach

    -- Clean induction on `w.reverse` from `x` to `v` in `G - u`: first time we hit `v`, previous vertex is in `W`!
    have hback : ∀ {a b : {z : V // z ≠ u}} (p : (G.induce {z : V | z ≠ u}).Walk a b),
        (ha : a.val ≠ v) → b.val = v →
        ∃ y : S, y.val ∈ Wset ∧ Guv.Reachable ⟨a.val, a.property, ha⟩ y := by
      intro a b p
      induction p with
      | nil => intro ha hbv; exact absurd hbv ha
      | @cons a c b hac rest ihp =>
        intro ha hbv
        by_cases hcv : c.val = v
        · have hav : G.Adj v a.val := hcv ▸ hac.symm
          have haW : a.val ∈ Wset := by
            rcases (hNv a.val).mp hav with h | h | h | h
            · exact absurd h a.property
            · simp [Wset, h]
            · simp [Wset, h]
            · simp [Wset, h]
          exact ⟨⟨a.val, a.property, ha⟩, haW, SimpleGraph.Reachable.rfl⟩
        · obtain ⟨y, hyW, hry⟩ := ihp hcv hbv
          exact ⟨y, hyW, (Adj.reachable (show Guv.Adj ⟨a.val, a.property, ha⟩ ⟨c.val, c.property, hcv⟩ from hac)).trans hry⟩
    obtain ⟨y, hyW, hry⟩ := hback w.reverse x.property.2 rfl
    have hcy : comp x = comp y := ConnectedComponent.sound hry
    apply hxCW
    rw [hcy]
    simp only [Wset, Finset.mem_insert, Finset.mem_singleton] at hyW
    rcases hyW with h | h | h
    · have : y = w1S := Subtype.ext h; rw [this]; simp [CW]
    · have : y = w2S := Subtype.ext h; rw [this]; simp [CW]
    · have : y = w3S := Subtype.ext h; rw [this]; simp [CW]
  -- Similarly, if `x, y : S` both have `comp x, comp y ∉ CW` and `comp x ≠ comp y`, they can't reach each other in `G - u`!
  have hnot_reach_Gu_pair : ∀ (x y : S), comp x ∉ CW → comp y ∉ CW → comp x ≠ comp y →
      ¬ (G.induce {z : V | z ≠ u}).Reachable ⟨x.val, x.property.1⟩ ⟨y.val, y.property.1⟩ := by
    intro x y hxCW hyCW hne hr
    obtain ⟨w⟩ := hr
    -- Either `v` appears on `w` (contradicting `hnot_reach_Gu_of_notCW`), or `w` stays in `S` (contradicting `hne`)!
    by_cases hv_on : ∃ z ∈ w.support, z.val = v
    · rcases hv_on with ⟨z, hz, hzv⟩
      have hrv : (G.induce {z : V | z ≠ u}).Reachable ⟨v, huv.ne.symm⟩ ⟨x.val, x.property.1⟩ := by
        have h1 := Walk.reachable (w.takeUntil z hz)
        have hzv' : z = ⟨v, huv.ne.symm⟩ := Subtype.ext hzv
        exact (hzv' ▸ h1).symm
      exact hnot_reach_Gu_of_notCW x hxCW hrv
    · push Not at hv_on
      have hGuv : Guv.Reachable x y := by
        have hlift : ∀ {a b : {z : V // z ≠ u}} (p : (G.induce {z : V | z ≠ u}).Walk a b),
            (hp : ∀ z ∈ p.support, z.val ≠ v) →
            Guv.Reachable ⟨a.val, a.property, hp a (Walk.start_mem_support p)⟩
              ⟨b.val, b.property, hp b (Walk.end_mem_support p)⟩ := by
          intro a b p; induction p with
          | nil => intro _; exact SimpleGraph.Reachable.rfl
          | @cons a c b hac rest ihp =>
            intro hp
            have ha := hp a (Walk.start_mem_support _)
            have hc := hp c (by simp [Walk.support_cons])
            exact (Adj.reachable (show Guv.Adj ⟨a.val, a.property, ha⟩ ⟨c.val, c.property, hc⟩ from hac)).trans
              (ihp (fun z hz => hp z (by simp [Walk.support_cons, hz])))
        exact hlift w hv_on
      exact hne (ConnectedComponent.sound hGuv)
  -- Symmetric versions for `G - v`!
  have hnot_reach_Gv_of_notCT : ∀ (x : S), comp x ∉ CT →
      ¬ (G.induce {z : V | z ≠ v}).Reachable ⟨u, huv.ne⟩ ⟨x.val, x.property.2⟩ := by
    intro x hxCT hreach
    obtain ⟨w⟩ := hreach
    have hback : ∀ {a b : {z : V // z ≠ v}} (p : (G.induce {z : V | z ≠ v}).Walk a b),
        (ha : a.val ≠ u) → b.val = u →
        ∃ y : S, y.val ∈ Tset ∧ Guv.Reachable ⟨a.val, ha, a.property⟩ y := by
      intro a b p; induction p with
      | nil => intro ha hbu; exact absurd hbu ha
      | @cons a c b hac rest ihp =>
        intro ha hbu
        by_cases hcu : c.val = u
        · have hau : G.Adj u a.val := hcu ▸ hac.symm
          have haT : a.val ∈ Tset := by
            rcases (hNu a.val).mp hau with h | h | h | h
            · exact absurd h a.property
            · simp [Tset, h]
            · simp [Tset, h]
            · simp [Tset, h]
          exact ⟨⟨a.val, ha, a.property⟩, haT, SimpleGraph.Reachable.rfl⟩
        · obtain ⟨y, hyT, hry⟩ := ihp hcu hbu
          exact ⟨y, hyT, (Adj.reachable (show Guv.Adj ⟨a.val, ha, a.property⟩ ⟨c.val, hcu, c.property⟩ from hac)).trans hry⟩
    obtain ⟨y, hyT, hry⟩ := hback w.reverse x.property.1 rfl
    have hcy : comp x = comp y := ConnectedComponent.sound hry
    apply hxCT; rw [hcy]
    simp only [Tset, Finset.mem_insert, Finset.mem_singleton] at hyT
    rcases hyT with h | h | h
    · have : y = t1S := Subtype.ext h; rw [this]; simp [CT]
    · have : y = t2S := Subtype.ext h; rw [this]; simp [CT]
    · have : y = t3S := Subtype.ext h; rw [this]; simp [CT]
  have hnot_reach_Gv_pair : ∀ (x y : S), comp x ∉ CT → comp y ∉ CT → comp x ≠ comp y →
      ¬ (G.induce {z : V | z ≠ v}).Reachable ⟨x.val, x.property.2⟩ ⟨y.val, y.property.2⟩ := by
    intro x y hxCT hyCT hne hr
    obtain ⟨w⟩ := hr
    by_cases hu_on : ∃ z ∈ w.support, z.val = u
    · rcases hu_on with ⟨z, hz, hzu⟩
      have hru : (G.induce {z : V | z ≠ v}).Reachable ⟨u, huv.ne⟩ ⟨x.val, x.property.2⟩ := by
        have h1 := Walk.reachable (w.takeUntil z hz)
        have hzu' : z = ⟨u, huv.ne⟩ := Subtype.ext hzu
        exact (hzu' ▸ h1).symm
      exact hnot_reach_Gv_of_notCT x hxCT hru
    · push Not at hu_on
      have hGuv : Guv.Reachable x y := by
        have hlift : ∀ {a b : {z : V // z ≠ v}} (p : (G.induce {z : V | z ≠ v}).Walk a b),
            (hp : ∀ z ∈ p.support, z.val ≠ u) →
            Guv.Reachable ⟨a.val, hp a (Walk.start_mem_support p), a.property⟩
              ⟨b.val, hp b (Walk.end_mem_support p), b.property⟩ := by
          intro a b p; induction p with
          | nil => intro _; exact SimpleGraph.Reachable.rfl
          | @cons a c b hac rest ihp =>
            intro hp
            have ha := hp a (Walk.start_mem_support _)
            have hc := hp c (by simp [Walk.support_cons])
            exact (Adj.reachable (show Guv.Adj ⟨a.val, ha, a.property⟩ ⟨c.val, hc, c.property⟩ from hac)).trans
              (ihp (fun z hz => hp z (by simp [Walk.support_cons, hz])))
        exact hlift w hu_on
      exact hne (ConnectedComponent.sound hGuv)
  -- Helper: if `comp x ∈ CW`, then `v` reaches `x` in `G - u`!
  have hreach_Gu_of_CW : ∀ (x : S), comp x ∈ CW →
      (G.induce {z : V | z ≠ u}).Reachable ⟨v, huv.ne.symm⟩ ⟨x.val, x.property.1⟩ := by
    intro x hxCW
    have hstep : ∃ w : S, G.Adj v w.val ∧ Guv.Reachable w x := by
      simp only [CW, Finset.mem_insert, Finset.mem_singleton] at hxCW
      rcases hxCW with h | h | h
      · exact ⟨w1S, hvw₁, (ConnectedComponent.exact h).symm⟩
      · exact ⟨w2S, hvw₂, (ConnectedComponent.exact h).symm⟩
      · exact ⟨w3S, hvw₃, (ConnectedComponent.exact h).symm⟩
    rcases hstep with ⟨w, hvw, hr⟩
    have hlift : (G.induce {z : V | z ≠ u}).Reachable ⟨w.val, w.property.1⟩ ⟨x.val, x.property.1⟩ := by
      obtain ⟨p⟩ := hr
      exact ⟨p.map ({ toFun := fun z => ⟨z.val, z.property.1⟩, map_rel' := fun h => h } : Guv →g G.induce {z : V | z ≠ u})⟩
    exact (Adj.reachable (show (G.induce {z : V | z ≠ u}).Adj ⟨v, huv.ne.symm⟩ ⟨w.val, w.property.1⟩ from hvw)).trans hlift
  have hreach_Gv_of_CT : ∀ (x : S), comp x ∈ CT →
      (G.induce {z : V | z ≠ v}).Reachable ⟨u, huv.ne⟩ ⟨x.val, x.property.2⟩ := by
    intro x hxCT
    have hstep : ∃ t : S, G.Adj u t.val ∧ Guv.Reachable t x := by
      simp only [CT, Finset.mem_insert, Finset.mem_singleton] at hxCT
      rcases hxCT with h | h | h
      · exact ⟨t1S, hut₁, (ConnectedComponent.exact h).symm⟩
      · exact ⟨t2S, hut₂, (ConnectedComponent.exact h).symm⟩
      · exact ⟨t3S, hut₃, (ConnectedComponent.exact h).symm⟩
    rcases hstep with ⟨t, hut, hr⟩
    have hlift : (G.induce {z : V | z ≠ v}).Reachable ⟨t.val, t.property.2⟩ ⟨x.val, x.property.2⟩ := by
      obtain ⟨p⟩ := hr
      exact ⟨p.map ({ toFun := fun z => ⟨z.val, z.property.2⟩, map_rel' := fun h => h } : Guv →g G.induce {z : V | z ≠ v})⟩
    exact (Adj.reachable (show (G.induce {z : V | z ≠ v}).Adj ⟨u, huv.ne⟩ ⟨t.val, t.property.2⟩ from hut)).trans hlift
  -- Check `CT ∩ CW` is nonempty (because `uv` is NOT a cut-edge!)
  have hCTW_ne : (CT ∩ CW).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hno : ∀ x : S, comp x ∈ CT → comp x ∉ CW := fun x hx hxw =>
      Finset.notMem_empty (comp x) (hemp ▸ Finset.mem_inter.mpr ⟨hx, hxw⟩)
    -- In `delEdges G {s(u, v)}`, take a simple path `p` from `u` to `v`!
    obtain ⟨p, hp⟩ := (hcut u v).exists_isPath
    cases p with
    | nil => exact huv.ne rfl
    | @cons _ c _ huc rest =>
      have hiff := (Walk.cons_isPath_iff huc rest).mp hp
      have hcu : c ≠ u := huc.1.ne.symm
      have hcv : c ≠ v := by intro h; subst h; exact huc.2 (Set.mem_singleton _)
      have hcT : comp ⟨c, hcu, hcv⟩ ∈ CT := by
        rcases (hNu c).mp huc.1 with rfl | rfl | rfl | rfl
        · exact absurd rfl hcv
        · simp [CT, t1S]
        · simp [CT, t2S]
        · simp [CT, t3S]
      have hreach_Gu : (G.induce {z : V | z ≠ u}).Reachable ⟨v, huv.ne.symm⟩ ⟨c, hcu⟩ := by
        have hlift : (G.induce {z : V | z ≠ u}).Reachable ⟨c, hcu⟩ ⟨v, huv.ne.symm⟩ := by
          have hsupp : ∀ z ∈ rest.support, z ≠ u := fun z hz hzu => hiff.2 (hzu ▸ hz)
          exact ⟨(rest.map (homLe (delEdges_le G _))).induce {z : V | z ≠ u} (by
            intro z hz; rw [Walk.support_map, List.mem_map] at hz
            rcases hz with ⟨z', hz', rfl⟩; exact hsupp z' hz')⟩
        exact hlift.symm
      exact hnot_reach_Gu_of_notCW ⟨c, hcu, hcv⟩ (hno _ hcT) hreach_Gu
  -- Check `(CT \ CW).card ≥ 2` → call `c4_case_u_3comp`!
  by_cases hCT_big : 2 ≤ (CT \ CW).card
  · -- Since `|CT| ≤ 3` and `CT ∩ CW` nonempty, `|CT \ CW| = 2` and `|CT ∩ CW| = 1`!
    -- So the 3 elements `t1S, t2S, t3S` have one in `CW` and two in distinct components outside `CW`!
    have hdisj_case : ∃ (a b c : S),
        ({a.val, b.val, c.val} : Finset V) = Tset ∧
        a.val ≠ b.val ∧ a.val ≠ c.val ∧ b.val ≠ c.val ∧
        comp a ∈ CW ∧ comp b ∉ CW ∧ comp c ∉ CW ∧ comp b ≠ comp c := by
      have h3 : (comp t1S ∈ CW ∨ comp t2S ∈ CW ∨ comp t3S ∈ CW) := by
        obtain ⟨c0, hc0⟩ := hCTW_ne
        rcases Finset.mem_inter.mp hc0 with ⟨hT, hW⟩
        simp only [CT, Finset.mem_insert, Finset.mem_singleton] at hT
        rcases hT with rfl | rfl | rfl
        · exact Or.inl hW
        · exact Or.inr (Or.inl hW)
        · exact Or.inr (Or.inr hW)
      by_cases h1 : comp t1S ∈ CW
      · have hsub : CT \ CW ⊆ {comp t2S, comp t3S} := by
          intro x hx; rcases Finset.mem_sdiff.mp hx with ⟨hT, hnW⟩
          simp only [CT, Finset.mem_insert, Finset.mem_singleton] at hT
          rcases hT with rfl | rfl | rfl
          · exact absurd h1 hnW
          · simp
          · simp
        have h23 : comp t2S ∉ CW ∧ comp t3S ∉ CW ∧ comp t2S ≠ comp t3S := by
          have hcard2 := Finset.card_le_card hsub
          by_cases h2 : comp t2S ∈ CW
          · have : CT \ CW ⊆ {comp t3S} := by
              intro x hx; have := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with rfl | rfl; exact absurd h2 (Finset.mem_sdiff.mp hx).2; exact Finset.mem_singleton_self _
            have := Finset.card_le_card this; simp at this; omega
          · by_cases h3' : comp t3S ∈ CW
            · have : CT \ CW ⊆ {comp t2S} := by
                intro x hx; have := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this
                rcases this with rfl | rfl; exact Finset.mem_singleton_self _; exact absurd h3' (Finset.mem_sdiff.mp hx).2
              have := Finset.card_le_card this; simp at this; omega
            · refine ⟨h2, h3', ?_⟩
              intro hEq; rw [hEq, Finset.pair_eq_singleton] at hcard2; simp at hcard2; omega
        exact ⟨t1S, t2S, t3S, rfl, ht₁₂, ht₁₃, ht₂₃, h1, h23.1, h23.2.1, h23.2.2⟩
      · by_cases h2 : comp t2S ∈ CW
        · have hsub : CT \ CW ⊆ {comp t1S, comp t3S} := by
            intro x hx; rcases Finset.mem_sdiff.mp hx with ⟨hT, hnW⟩
            simp only [CT, Finset.mem_insert, Finset.mem_singleton] at hT
            rcases hT with rfl | rfl | rfl; simp; exact absurd h2 hnW; simp
          have h13 : comp t1S ∉ CW ∧ comp t3S ∉ CW ∧ comp t1S ≠ comp t3S := by
            have hcard2 := Finset.card_le_card hsub
            by_cases h3' : comp t3S ∈ CW
            · have : CT \ CW ⊆ {comp t1S} := by
                intro x hx; have := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this
                rcases this with rfl | rfl; exact Finset.mem_singleton_self _; exact absurd h3' (Finset.mem_sdiff.mp hx).2
              have := Finset.card_le_card this; simp at this; omega
            · refine ⟨h1, h3', ?_⟩
              intro hEq; rw [hEq, Finset.pair_eq_singleton] at hcard2; simp at hcard2; omega
          exact ⟨t2S, t1S, t3S, by ext z; simp only [Tset, t1S, t2S, t3S, Finset.mem_insert, Finset.mem_singleton]; exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩, ht₁₂.symm, ht₂₃, ht₁₃, h2, h13.1, h13.2.1, h13.2.2⟩
        · have h3' : comp t3S ∈ CW := h3.elim (fun h => absurd h h1) (fun h => h.resolve_left h2)
          have hsub : CT \ CW ⊆ {comp t1S, comp t2S} := by
            intro x hx; rcases Finset.mem_sdiff.mp hx with ⟨hT, hnW⟩
            simp only [CT, Finset.mem_insert, Finset.mem_singleton] at hT
            rcases hT with rfl | rfl | rfl; simp; simp; exact absurd h3' hnW
          have h12 : comp t1S ≠ comp t2S := by
            intro hEq; have hcard2 := Finset.card_le_card hsub
            rw [hEq, Finset.pair_eq_singleton] at hcard2; simp at hcard2; omega
          exact ⟨t3S, t1S, t2S, by ext z; simp only [Tset, t1S, t2S, t3S, Finset.mem_insert, Finset.mem_singleton]; exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩, ht₁₃.symm, ht₂₃.symm, ht₁₂, h3', h1, h2, h12⟩
    rcases hdisj_case with ⟨a, b, c, hEqT, hab, hac, hbc, haCW, hb_nCW, hc_nCW, hbc_comp⟩
    have hadj_T : ∀ z : S, z.val ∈ Tset → G.Adj u z.val := fun z hz => by
      simp only [Tset, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with h | h | h; rw [h]; exact hut₁; rw [h]; exact hut₂; rw [h]; exact hut₃
    have hua : G.Adj u a.val := hadj_T a (hEqT ▸ Finset.mem_insert_self _ _)
    have hub : G.Adj u b.val := hadj_T b (hEqT ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have huc : G.Adj u c.val := hadj_T c (hEqT ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    exact c4_case_u_3comp G hConn hMax ih u v a.val b.val c.val hdu (by rw [hdv]; exact ⟨2, rfl⟩)
      huv hua hub huc a.property.2.symm b.property.2.symm c.property.2.symm hab hac hbc
      (hnot_reach_Gu_of_notCW b hb_nCW) (hnot_reach_Gu_of_notCW c hc_nCW)
      (hnot_reach_Gu_pair b c hb_nCW hc_nCW hbc_comp) (hreach_Gu_of_CW a haCW)
  -- Check `(CW \ CT).card ≥ 2` → symmetric `c4_case_u_3comp` with `u ↔ v`!
  by_cases hCW_big : 2 ≤ (CW \ CT).card
  · have hdisj_case : ∃ (a b c : S),
        ({a.val, b.val, c.val} : Finset V) = Wset ∧
        a.val ≠ b.val ∧ a.val ≠ c.val ∧ b.val ≠ c.val ∧
        comp a ∈ CT ∧ comp b ∉ CT ∧ comp c ∉ CT ∧ comp b ≠ comp c := by
      have h3 : (comp w1S ∈ CT ∨ comp w2S ∈ CT ∨ comp w3S ∈ CT) := by
        obtain ⟨c0, hc0⟩ := hCTW_ne
        rcases Finset.mem_inter.mp hc0 with ⟨hT, hW⟩
        simp only [CW, Finset.mem_insert, Finset.mem_singleton] at hW
        rcases hW with rfl | rfl | rfl
        · exact Or.inl hT
        · exact Or.inr (Or.inl hT)
        · exact Or.inr (Or.inr hT)
      by_cases h1 : comp w1S ∈ CT
      · have hsub : CW \ CT ⊆ {comp w2S, comp w3S} := by
          intro x hx; rcases Finset.mem_sdiff.mp hx with ⟨hW, hnT⟩
          simp only [CW, Finset.mem_insert, Finset.mem_singleton] at hW
          rcases hW with rfl | rfl | rfl; exact absurd h1 hnT; simp; simp
        have h23 : comp w2S ∉ CT ∧ comp w3S ∉ CT ∧ comp w2S ≠ comp w3S := by
          have hcard2 := Finset.card_le_card hsub
          by_cases h2 : comp w2S ∈ CT
          · have : CW \ CT ⊆ {comp w3S} := by
              intro x hx; have := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with rfl | rfl; exact absurd h2 (Finset.mem_sdiff.mp hx).2; exact Finset.mem_singleton_self _
            have := Finset.card_le_card this; simp at this; omega
          · by_cases h3' : comp w3S ∈ CT
            · have : CW \ CT ⊆ {comp w2S} := by
                intro x hx; have := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this
                rcases this with rfl | rfl; exact Finset.mem_singleton_self _; exact absurd h3' (Finset.mem_sdiff.mp hx).2
              have := Finset.card_le_card this; simp at this; omega
            · refine ⟨h2, h3', ?_⟩
              intro hEq; rw [hEq, Finset.pair_eq_singleton] at hcard2; simp at hcard2; omega
        exact ⟨w1S, w2S, w3S, rfl, hw₁₂, hw₁₃, hw₂₃, h1, h23.1, h23.2.1, h23.2.2⟩
      · by_cases h2 : comp w2S ∈ CT
        · have hsub : CW \ CT ⊆ {comp w1S, comp w3S} := by
            intro x hx; rcases Finset.mem_sdiff.mp hx with ⟨hW, hnT⟩
            simp only [CW, Finset.mem_insert, Finset.mem_singleton] at hW
            rcases hW with rfl | rfl | rfl; simp; exact absurd h2 hnT; simp
          have h13 : comp w1S ∉ CT ∧ comp w3S ∉ CT ∧ comp w1S ≠ comp w3S := by
            have hcard2 := Finset.card_le_card hsub
            by_cases h3' : comp w3S ∈ CT
            · have : CW \ CT ⊆ {comp w1S} := by
                intro x hx; have := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this
                rcases this with rfl | rfl; exact Finset.mem_singleton_self _; exact absurd h3' (Finset.mem_sdiff.mp hx).2
              have := Finset.card_le_card this; simp at this; omega
            · refine ⟨h1, h3', ?_⟩
              intro hEq; rw [hEq, Finset.pair_eq_singleton] at hcard2; simp at hcard2; omega
          exact ⟨w2S, w1S, w3S, by ext z; simp only [Wset, w1S, w2S, w3S, Finset.mem_insert, Finset.mem_singleton]; exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩, hw₁₂.symm, hw₂₃, hw₁₃, h2, h13.1, h13.2.1, h13.2.2⟩
        · have h3' : comp w3S ∈ CT := h3.elim (fun h => absurd h h1) (fun h => h.resolve_left h2)
          have hsub : CW \ CT ⊆ {comp w1S, comp w2S} := by
            intro x hx; rcases Finset.mem_sdiff.mp hx with ⟨hW, hnT⟩
            simp only [CW, Finset.mem_insert, Finset.mem_singleton] at hW
            rcases hW with rfl | rfl | rfl; simp; simp; exact absurd h3' hnT
          have h12 : comp w1S ≠ comp w2S := by
            intro hEq; have hcard2 := Finset.card_le_card hsub
            rw [hEq, Finset.pair_eq_singleton] at hcard2; simp at hcard2; omega
          exact ⟨w3S, w1S, w2S, by ext z; simp only [Wset, w1S, w2S, w3S, Finset.mem_insert, Finset.mem_singleton]; exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩, hw₁₃.symm, hw₂₃.symm, hw₁₂, h3', h1, h2, h12⟩
    rcases hdisj_case with ⟨a, b, c, hEqW, hab, hac, hbc, haCT, hb_nCT, hc_nCT, hbc_comp⟩
    have hadj_W : ∀ z : S, z.val ∈ Wset → G.Adj v z.val := fun z hz => by
      simp only [Wset, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with h | h | h; rw [h]; exact hvw₁; rw [h]; exact hvw₂; rw [h]; exact hvw₃
    have hva : G.Adj v a.val := hadj_W a (hEqW ▸ Finset.mem_insert_self _ _)
    have hvb : G.Adj v b.val := hadj_W b (hEqW ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have hvc : G.Adj v c.val := hadj_W c (hEqW ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    exact c4_case_u_3comp G hConn hMax ih v u a.val b.val c.val hdv (by rw [hdu]; exact ⟨2, rfl⟩)
      huv.symm hva hvb hvc a.property.1.symm b.property.1.symm c.property.1.symm hab hac hbc
      (hnot_reach_Gv_of_notCT b hb_nCT) (hnot_reach_Gv_of_notCT c hc_nCT)
      (hnot_reach_Gv_pair b c hb_nCT hc_nCT hbc_comp) (hreach_Gv_of_CT a haCT)
  -- Now `(CT \ CW).card ≤ 1` AND `(CW \ CT).card ≤ 1` AND `(CT ∩ CW).Nonempty`!
  have hCT_sdiff : (CT \ CW).card ≤ 1 := by omega
  have hCW_sdiff : (CW \ CT).card ≤ 1 := by omega
  have hCT_le3 : CT.card ≤ 3 := by
    calc CT.card ≤ ({comp t2S, comp t3S} : Finset _).card + 1 := Finset.card_insert_le _ _
      _ ≤ 2 + 1 := by have := Finset.card_le_two (a := comp t2S) (b := comp t3S); omega
  have hCW_le3 : CW.card ≤ 3 := by
    calc CW.card ≤ ({comp w2S, comp w3S} : Finset _).card + 1 := Finset.card_insert_le _ _
      _ ≤ 2 + 1 := by have := Finset.card_le_two (a := comp w2S) (b := comp w3S); omega
  have hU_eq : (CT ∪ CW).card = (CT \ CW).card + (CW \ CT).card + (CT ∩ CW).card := by
    have h1 : CT.card = (CT \ CW).card + (CT ∩ CW).card := (Finset.card_sdiff_add_card_inter CT CW).symm
    have h2 : CW.card = (CW \ CT).card + (CW ∩ CT).card := (Finset.card_sdiff_add_card_inter CW CT).symm
    have h3 := Finset.card_union_add_card_inter CT CW
    rw [Finset.inter_comm] at h2; omega
  have hCT_inter_le : (CT ∩ CW).card ≤ 3 := by
    have := Finset.card_le_card (Finset.inter_subset_left (s₁ := CT) (s₂ := CW)); omega
  -- Helper: pick an element of `Tset` (as `S`) in component `c ∈ CT`!
  have hpick_T : ∀ c ∈ CT, ∃ x : S, x.val ∈ Tset ∧ comp x = c := by
    intro c hc; simp only [CT, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl
    · exact ⟨t1S, by simp [Tset, t1S], rfl⟩
    · exact ⟨t2S, by simp [Tset, t2S], rfl⟩
    · exact ⟨t3S, by simp [Tset, t3S], rfl⟩
  have hpick_W : ∀ c ∈ CW, ∃ x : S, x.val ∈ Wset ∧ comp x = c := by
    intro c hc; simp only [CW, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl
    · exact ⟨w1S, by simp [Wset, w1S], rfl⟩
    · exact ⟨w2S, by simp [Wset, w2S], rfl⟩
    · exact ⟨w3S, by simp [Wset, w3S], rfl⟩
  -- Helper: given distinct `a₁, a₂ ∈ Tset` (as `S`), find unique third `a₃ ∈ Tset`!
  have hthird_T : ∀ (a₁ a₂ : S), a₁.val ∈ Tset → a₂.val ∈ Tset → a₁ ≠ a₂ →
      ∃ a₃ : S, a₃.val ∈ Tset ∧ a₁.val ≠ a₃.val ∧ a₂.val ≠ a₃.val ∧
        ({a₁.val, a₂.val, a₃.val} : Finset V) = Tset := by
    intro a₁ a₂ h1 h2 hne
    have hsub : ({a₁.val, a₂.val} : Finset V) ⊆ Tset := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
    have hcard1 : (Tset \ {a₁.val, a₂.val}).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub, hTcard, Finset.card_pair (Subtype.val_injective.ne hne)]
    obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hcard1
    have hz_mem : z ∈ Tset \ {a₁.val, a₂.val} := hz_eq ▸ Finset.mem_singleton_self z
    rcases Finset.mem_sdiff.mp hz_mem with ⟨hzT, hzn⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hzn
    have hzS : z ∈ S := by
      simp only [Tset, Finset.mem_insert, Finset.mem_singleton] at hzT
      rcases hzT with rfl | rfl | rfl; exact t1S.property; exact t2S.property; exact t3S.property
    refine ⟨⟨z, hzS⟩, hzT, Ne.symm hzn.1, Ne.symm hzn.2, ?_⟩
    ext w
    have hpair : w ∈ Tset \ {a₁.val, a₂.val} ↔ w = z := by rw [hz_eq, Finset.mem_singleton]
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_sdiff, not_or] at hpair ⊢
    constructor
    · rintro (rfl | rfl | rfl); exact h1; exact h2; exact hzT
    · intro hw; by_cases h1' : w = a₁.val; exact Or.inl h1'
      by_cases h2' : w = a₂.val; exact Or.inr (Or.inl h2')
      exact Or.inr (Or.inr (hpair.mp ⟨hw, h1', h2'⟩))
  have hthird_W : ∀ (b₁ b₂ : S), b₁.val ∈ Wset → b₂.val ∈ Wset → b₁ ≠ b₂ →
      ∃ b₃ : S, b₃.val ∈ Wset ∧ b₁.val ≠ b₃.val ∧ b₂.val ≠ b₃.val ∧
        ({b₁.val, b₂.val, b₃.val} : Finset V) = Wset := by
    intro b₁ b₂ h1 h2 hne
    have hsub : ({b₁.val, b₂.val} : Finset V) ⊆ Wset := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
    have hcard1 : (Wset \ {b₁.val, b₂.val}).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub, hWcard, Finset.card_pair (Subtype.val_injective.ne hne)]
    obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hcard1
    have hz_mem : z ∈ Wset \ {b₁.val, b₂.val} := hz_eq ▸ Finset.mem_singleton_self z
    rcases Finset.mem_sdiff.mp hz_mem with ⟨hzW, hzn⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hzn
    have hzS : z ∈ S := by
      simp only [Wset, Finset.mem_insert, Finset.mem_singleton] at hzW
      rcases hzW with rfl | rfl | rfl; exact w1S.property; exact w2S.property; exact w3S.property
    refine ⟨⟨z, hzS⟩, hzW, Ne.symm hzn.1, Ne.symm hzn.2, ?_⟩
    ext w
    have hpair : w ∈ Wset \ {b₁.val, b₂.val} ↔ w = z := by rw [hz_eq, Finset.mem_singleton]
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_sdiff, not_or] at hpair ⊢
    constructor
    · rintro (rfl | rfl | rfl); exact h1; exact h2; exact hzW
    · intro hw; by_cases h1' : w = b₁.val; exact Or.inl h1'
      by_cases h2' : w = b₂.val; exact Or.inr (Or.inl h2')
      exact Or.inr (Or.inr (hpair.mp ⟨hw, h1', h2'⟩))
  have hT_adj : ∀ z : S, z.val ∈ Tset → G.Adj u z.val := fun z hz => by
    simp only [Tset, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with h | h | h; rw [h]; exact hut₁; rw [h]; exact hut₂; rw [h]; exact hut₃
  have hW_adj : ∀ z : S, z.val ∈ Wset → G.Adj v z.val := fun z hz => by
    simp only [Wset, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with h | h | h; rw [h]; exact hvw₁; rw [h]; exact hvw₂; rw [h]; exact hvw₃
  -- Case split on `(CT ∪ CW).card`: either `≥ 4` (must be `4` → `c4_case_uv_4comp`!) or `≤ 3`!
  by_cases hU4 : 4 ≤ (CT ∪ CW).card
  · -- Must have `(CT \ CW).card = 1`, `(CW \ CT).card = 1`, `(CT ∩ CW).card = 2`!
    have hI2 : (CT ∩ CW).card = 2 := by
      have hCT_s : (CT \ CW).card + (CT ∩ CW).card = CT.card := Finset.card_sdiff_add_card_inter CT CW
      have hCW_s : (CW \ CT).card + (CT ∩ CW).card = CW.card := by
        rw [Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter CW CT
      omega
    have hT1 : (CT \ CW).card = 1 := by omega
    have hW1 : (CW \ CT).card = 1 := by omega
    obtain ⟨C₁, C₂, hC12, hI_eq⟩ := Finset.card_eq_two.mp hI2
    obtain ⟨C₃, hT1_eq⟩ := Finset.card_eq_one.mp hT1
    obtain ⟨C₄, hW1_eq⟩ := Finset.card_eq_one.mp hW1
    have hC1_T : C₁ ∈ CT := (Finset.mem_inter.mp (hI_eq ▸ Finset.mem_insert_self C₁ {C₂})).1
    have hC1_W : C₁ ∈ CW := (Finset.mem_inter.mp (hI_eq ▸ Finset.mem_insert_self C₁ {C₂})).2
    have hC2_T : C₂ ∈ CT := (Finset.mem_inter.mp (hI_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self C₂))).1
    have hC2_W : C₂ ∈ CW := (Finset.mem_inter.mp (hI_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self C₂))).2
    have hC3_T : C₃ ∈ CT := (Finset.mem_sdiff.mp (hT1_eq ▸ Finset.mem_singleton_self C₃)).1
    have hC3_nW : C₃ ∉ CW := (Finset.mem_sdiff.mp (hT1_eq ▸ Finset.mem_singleton_self C₃)).2
    have hC4_W : C₄ ∈ CW := (Finset.mem_sdiff.mp (hW1_eq ▸ Finset.mem_singleton_self C₄)).1
    have hC4_nT : C₄ ∉ CT := (Finset.mem_sdiff.mp (hW1_eq ▸ Finset.mem_singleton_self C₄)).2
    obtain ⟨a₁, ha1T, hca1⟩ := hpick_T C₁ hC1_T
    obtain ⟨a₂, ha2T, hca2⟩ := hpick_T C₂ hC2_T
    obtain ⟨a₃, ha3T, hca3⟩ := hpick_T C₃ hC3_T
    obtain ⟨b₁, hb1W, hcb1⟩ := hpick_W C₁ hC1_W
    obtain ⟨b₂, hb2W, hcb2⟩ := hpick_W C₂ hC2_W
    obtain ⟨b₃, hb3W, hcb3⟩ := hpick_W C₄ hC4_W
    have hC13 : C₁ ≠ C₃ := fun h => hC3_nW (h ▸ hC1_W)
    have hC14 : C₁ ≠ C₄ := fun h => hC4_nT (h ▸ hC1_T)
    have hC23 : C₂ ≠ C₃ := fun h => hC3_nW (h ▸ hC2_W)
    have hC24 : C₂ ≠ C₄ := fun h => hC4_nT (h ▸ hC2_T)
    have hC34 : C₃ ≠ C₄ := fun h => hC4_nT (h ▸ hC3_T)
    have ha12 : a₁.val ≠ a₂.val := fun h => hC12 (hca1.symm.trans ((congrArg comp (Subtype.ext h)).trans hca2))
    have ha13 : a₁.val ≠ a₃.val := fun h => hC13 (hca1.symm.trans ((congrArg comp (Subtype.ext h)).trans hca3))
    have ha23 : a₂.val ≠ a₃.val := fun h => hC23 (hca2.symm.trans ((congrArg comp (Subtype.ext h)).trans hca3))
    have hb12 : b₁.val ≠ b₂.val := fun h => hC12 (hcb1.symm.trans ((congrArg comp (Subtype.ext h)).trans hcb2))
    have hb13 : b₁.val ≠ b₃.val := fun h => hC14 (hcb1.symm.trans ((congrArg comp (Subtype.ext h)).trans hcb3))
    have hb23 : b₂.val ≠ b₃.val := fun h => hC24 (hcb2.symm.trans ((congrArg comp (Subtype.ext h)).trans hcb3))
    exact c4_case_uv_4comp G hConn hMax ih u v a₁.val a₂.val a₃.val b₁.val b₂.val b₃.val
      huv hdu hdv (hT_adj a₁ ha1T) (hT_adj a₂ ha2T) (hT_adj a₃ ha3T)
      (hW_adj b₁ hb1W) (hW_adj b₂ hb2W) (hW_adj b₃ hb3W)
      ha12 ha13 ha23 a₁.property.2 a₂.property.2 a₃.property.2
      hb12 hb13 hb23 b₁.property.1 b₂.property.1 b₃.property.1
      (hne_pair_of_K1 a₁.val a₂.val b₁.val b₂.val ha1T ha2T ha12 hb1W hb2W)
      (ConnectedComponent.exact (hca1.trans hcb1.symm))
      (ConnectedComponent.exact (hca2.trans hcb2.symm))
      (fun h => hC12 (hca1.symm.trans ((ConnectedComponent.sound h).trans hca2)))
      (fun h => hC13 (hca1.symm.trans ((ConnectedComponent.sound h).trans hca3)))
      (fun h => hC14 (hca1.symm.trans ((ConnectedComponent.sound h).trans hcb3)))
      (fun h => hC23 (hca2.symm.trans ((ConnectedComponent.sound h).trans hca3)))
      (fun h => hC24 (hca2.symm.trans ((ConnectedComponent.sound h).trans hcb3)))
      (fun h => hC34 (hca3.symm.trans ((ConnectedComponent.sound h).trans hcb3)))
  -- Now `(CT ∪ CW).card ≤ 3`! Find valid `(a₁, a₂, a₃), (b₁, b₂, b₃)` and call `c4_two_fake_connected`!
  have hU_le3 : (CT ∪ CW).card ≤ 3 := by omega
  -- Unified goal: exhibit `a₁, a₂, a₃ ∈ Tset` (distinct) and `b₁, b₂, b₃ ∈ Wset` (distinct) with
  -- `¬ G.Adj a₁ a₂`, `¬ G.Adj b₁ b₂`, `a₃ ≠ b₃`, and all `CT ∪ CW` connected by `{s(a₁, a₂), s(b₁, b₂)}`!
  suffices hfind : ∃ (a₁ a₂ a₃ b₁ b₂ b₃ : S),
      a₁.val ∈ Tset ∧ a₂.val ∈ Tset ∧ a₃.val ∈ Tset ∧
      a₁.val ≠ a₂.val ∧ a₁.val ≠ a₃.val ∧ a₂.val ≠ a₃.val ∧
      b₁.val ∈ Wset ∧ b₂.val ∈ Wset ∧ b₃.val ∈ Wset ∧
      b₁.val ≠ b₂.val ∧ b₁.val ≠ b₃.val ∧ b₂.val ≠ b₃.val ∧
      ¬ G.Adj a₁.val a₂.val ∧ ¬ G.Adj b₁.val b₂.val ∧ a₃.val ≠ b₃.val ∧
      (∀ z : S, comp z ∈ CT ∪ CW → (induceAdd G S {s(a₁.val, a₂.val), s(b₁.val, b₂.val)}).Reachable z t1S) by
    rcases hfind with ⟨a₁, a₂, a₃, b₁, b₂, b₃, ha1T, ha2T, ha3T, ha12, ha13, ha23,
      hb1W, hb2W, hb3W, hb12, hb13, hb23, hna, hnb, ha3b3, hreach_all⟩
    apply c4_two_fake_connected G hMax ih hcard6 u v a₁.val a₂.val a₃.val b₁.val b₂.val b₃.val
      huv hdu hdv (hT_adj a₁ ha1T) (hT_adj a₂ ha2T) (hT_adj a₃ ha3T)
      (hW_adj b₁ hb1W) (hW_adj b₂ hb2W) (hW_adj b₃ hb3W)
      ha12 ha13 ha23 a₁.property.2 a₂.property.2 a₃.property.2
      hb12 hb13 hb23 b₁.property.1 b₂.property.1 b₃.property.1
      hna hnb (hne_pair_of_K1 a₁.val a₂.val b₁.val b₂.val ha1T ha2T ha12 hb1W hb2W) ha3b3
    apply hconn6 {s(a₁.val, a₂.val), s(b₁.val, b₂.val)}
    intro b hb
    apply hreach_all b
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Finset.mem_union_left _ (by simp [CT])
    · exact Finset.mem_union_left _ (by simp [CT])
    · exact Finset.mem_union_left _ (by simp [CT])
    · exact Finset.mem_union_right _ (by simp [CW])
    · exact Finset.mem_union_right _ (by simp [CW])
    · exact Finset.mem_union_right _ (by simp [CW])
  -- Helper: `Guv.Reachable` lifts into `induceAdd G S E`!
  have hlift_add : ∀ (E : Set (Sym2 V)) {x y : S}, Guv.Reachable x y → (induceAdd G S E).Reachable x y := by
    intro E x y hr; obtain ⟨p⟩ := hr
    exact ⟨p.map ({ toFun := id, map_rel' := fun h => ⟨h.ne, Or.inl h⟩ } : Guv →g induceAdd G S E)⟩
  have hU_pos : 1 ≤ (CT ∪ CW).card := by
    obtain ⟨c0, hc0⟩ := hCTW_ne
    exact Finset.card_pos.mpr ⟨c0, Finset.mem_union_left _ (Finset.mem_inter.mp hc0).1⟩
  have hU_cases : (CT ∪ CW).card = 1 ∨ (CT ∪ CW).card = 2 ∨ (CT ∪ CW).card = 3 := by omega
  rcases hU_cases with hU1 | hU2 | hU3
  · -- 1 component: original `(t₁, t₂, t₃), (w₁, w₂, w₃)` already works!
    refine ⟨t1S, t2S, t3S, w1S, w2S, w3S,
      by simp [Tset, t1S], by simp [Tset, t2S], by simp [Tset, t3S], ht₁₂, ht₁₃, ht₂₃,
      by simp [Wset, w1S], by simp [Wset, w2S], by simp [Wset, w3S], hw₁₂, hw₁₃, hw₂₃,
      hnot_t, hnot_w, ht₃w₃, ?_⟩
    intro z hz
    have hEq : comp z = comp t1S := Finset.card_le_one.mp (le_of_eq hU1) (comp z) hz (comp t1S) (Finset.mem_union_left _ (by simp [CT]))
    exact hlift_add _ (ConnectedComponent.exact hEq)
  · -- 2 components `{C₁, C₂}`! Pick `C₁ ∈ CT ∩ CW` (if `K = {x}`, pick `C₁ = comp x`!)
    obtain ⟨C₁, hC1_I, hC1_K⟩ : ∃ C₁ ∈ CT ∩ CW, ∀ x : S, x.val ∈ K → comp x = C₁ := by
      by_cases hKne : K.Nonempty
      · obtain ⟨x, hxK⟩ := hKne
        have hxT := (Finset.mem_inter.mp hxK).1
        have hxW := (Finset.mem_inter.mp hxK).2
        have hxS : x ∈ S := by
          simp only [Tset, Finset.mem_insert, Finset.mem_singleton] at hxT
          rcases hxT with rfl | rfl | rfl; exact t1S.property; exact t2S.property; exact t3S.property
        have hcT : comp ⟨x, hxS⟩ ∈ CT := by
          simp only [Tset, Finset.mem_insert, Finset.mem_singleton] at hxT
          rcases hxT with rfl | rfl | rfl <;> simp [CT, t1S, t2S, t3S]
        have hcW : comp ⟨x, hxS⟩ ∈ CW := by
          simp only [Wset, Finset.mem_insert, Finset.mem_singleton] at hxW
          rcases hxW with rfl | rfl | rfl <;> simp [CW, w1S, w2S, w3S]
        refine ⟨comp ⟨x, hxS⟩, Finset.mem_inter.mpr ⟨hcT, hcW⟩, fun y hyK => ?_⟩
        have hyx : y.val = x := Finset.card_le_one.mp hK_le1 y.val hyK x hxK
        exact congrArg comp (Subtype.ext hyx)
      · rw [Finset.not_nonempty_iff_eq_empty] at hKne
        obtain ⟨C₁, hC1⟩ := hCTW_ne
        exact ⟨C₁, hC1, fun x hx => absurd (hKne ▸ hx) (Finset.notMem_empty _)⟩
    have hrem1 : ((CT ∪ CW).erase C₁).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_union_left _ (Finset.mem_inter.mp hC1_I).1), hU2]
    obtain ⟨C₂, hC2_eq⟩ := Finset.card_eq_one.mp hrem1
    have hC2_mem : C₂ ∈ (CT ∪ CW).erase C₁ := hC2_eq ▸ Finset.mem_singleton_self C₂
    have hC21 : C₂ ≠ C₁ := (Finset.mem_erase.mp hC2_mem).1
    have hC2U : C₂ ∈ CT ∪ CW := (Finset.mem_erase.mp hC2_mem).2
    have hU_pair : ∀ c ∈ CT ∪ CW, c = C₁ ∨ c = C₂ := by
      intro c hc; by_cases h : c = C₁; exact Or.inl h
      right; have : c ∈ (CT ∪ CW).erase C₁ := Finset.mem_erase.mpr ⟨h, hc⟩
      rwa [hC2_eq, Finset.mem_singleton] at this
    -- Pick `a₁ ∈ T ∩ C₁` (preferring `x ∈ K` if `K` nonempty!) and `b₁ ∈ W ∩ C₁` (preferring `x ∈ K`!)
    have hpick_K_or : ∀ (hC : C₁ ∈ CT), ∃ a₁ : S, a₁.val ∈ Tset ∧ comp a₁ = C₁ ∧ (∀ x : S, x.val ∈ K → a₁ = x) := by
      intro hC
      by_cases hKne : K.Nonempty
      · obtain ⟨x, hxK⟩ := hKne
        have hxT := (Finset.mem_inter.mp hxK).1
        have hxS : x ∈ S := by
          simp only [Tset, Finset.mem_insert, Finset.mem_singleton] at hxT
          rcases hxT with rfl | rfl | rfl; exact t1S.property; exact t2S.property; exact t3S.property
        exact ⟨⟨x, hxS⟩, hxT, hC1_K ⟨x, hxS⟩ hxK, fun y hyK => Subtype.ext (Finset.card_le_one.mp hK_le1 x hxK y.val hyK)⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hKne
        obtain ⟨a₁, ha1T, hca1⟩ := hpick_T C₁ hC
        exact ⟨a₁, ha1T, hca1, fun y hyK => absurd (hKne ▸ hyK) (Finset.notMem_empty _)⟩
    have hpick_K_orW : ∀ (hC : C₁ ∈ CW), ∃ b₁ : S, b₁.val ∈ Wset ∧ comp b₁ = C₁ ∧ (∀ x : S, x.val ∈ K → b₁ = x) := by
      intro hC
      by_cases hKne : K.Nonempty
      · obtain ⟨x, hxK⟩ := hKne
        have hxW := (Finset.mem_inter.mp hxK).2
        have hxS : x ∈ S := by
          simp only [Wset, Finset.mem_insert, Finset.mem_singleton] at hxW
          rcases hxW with rfl | rfl | rfl; exact w1S.property; exact w2S.property; exact w3S.property
        exact ⟨⟨x, hxS⟩, hxW, hC1_K ⟨x, hxS⟩ hxK, fun y hyK => Subtype.ext (Finset.card_le_one.mp hK_le1 x hxK y.val hyK)⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hKne
        obtain ⟨b₁, hb1W, hcb1⟩ := hpick_W C₁ hC
        exact ⟨b₁, hb1W, hcb1, fun y hyK => absurd (hKne ▸ hyK) (Finset.notMem_empty _)⟩
    rcases Finset.mem_union.mp hC2U with hC2T | hC2W
    · -- `C₂ ∈ CT`: cross `C₁ - C₂` with `a₁ ∈ T ∩ C₁` (taking `x ∈ K` if any!) and `a₂ ∈ T ∩ C₂`, keep `(w₁, w₂, w₃)`!
      obtain ⟨a₁, ha1T, hca1, ha1K⟩ := hpick_K_or (Finset.mem_inter.mp hC1_I).1
      obtain ⟨a₂, ha2T, hca2⟩ := hpick_T C₂ hC2T
      have ha12S : a₁ ≠ a₂ := fun h => hC21 (hca2.symm.trans ((congrArg comp h.symm).trans hca1))
      obtain ⟨a₃, ha3T, ha13, ha23, _⟩ := hthird_T a₁ a₂ ha1T ha2T ha12S
      have hna : ¬ G.Adj a₁.val a₂.val := fun h =>
        hC21 (hca2.symm.trans ((ConnectedComponent.sound (Adj.reachable (show Guv.Adj a₁ a₂ from h)).symm).trans hca1))
      have ha3w3 : a₃.val ≠ w₃ := by
        intro hEq
        have ha3K : a₃.val ∈ K := Finset.mem_inter.mpr ⟨ha3T, hEq ▸ by simp [Wset]⟩
        exact ha13 (congrArg Subtype.val (ha1K a₃ ha3K))
      refine ⟨a₁, a₂, a₃, w1S, w2S, w3S, ha1T, ha2T, ha3T, Subtype.val_injective.ne ha12S, ha13, ha23,
        by simp [Wset, w1S], by simp [Wset, w2S], by simp [Wset, w3S], hw₁₂, hw₁₃, hw₂₃, hna, hnot_w, ha3w3, ?_⟩
      let E := ({s(a₁.val, a₂.val), s(w₁, w₂)} : Set (Sym2 V))
      have ha12_E : (induceAdd G S E).Adj a₁ a₂ := ⟨ha12S, Or.inr (Or.inl rfl)⟩
      have hto_a1 : ∀ z : S, comp z ∈ CT ∪ CW → (induceAdd G S E).Reachable z a₁ := by
        intro z hz
        rcases hU_pair (comp z) hz with h1 | h2
        · exact hlift_add E (ConnectedComponent.exact (h1.trans hca1.symm))
        · exact (hlift_add E (ConnectedComponent.exact (h2.trans hca2.symm))).trans ha12_E.symm.reachable
      intro z hz
      exact (hto_a1 z hz).trans (hto_a1 t1S (Finset.mem_union_left _ (by simp [CT]))).symm
    · -- `C₂ ∈ CW`: symmetric! Cross `C₁ - C₂` with `b₁ ∈ W ∩ C₁` and `b₂ ∈ W ∩ C₂`, keep `(t₁, t₂, t₃)`!
      obtain ⟨b₁, hb1W, hcb1, hb1K⟩ := hpick_K_orW (Finset.mem_inter.mp hC1_I).2
      obtain ⟨b₂, hb2W, hcb2⟩ := hpick_W C₂ hC2W
      have hb12S : b₁ ≠ b₂ := fun h => hC21 (hcb2.symm.trans ((congrArg comp h.symm).trans hcb1))
      obtain ⟨b₃, hb3W, hb13, hb23, _⟩ := hthird_W b₁ b₂ hb1W hb2W hb12S
      have hnb : ¬ G.Adj b₁.val b₂.val := fun h =>
        hC21 (hcb2.symm.trans ((ConnectedComponent.sound (Adj.reachable (show Guv.Adj b₁ b₂ from h)).symm).trans hcb1))
      have ht3b3 : t₃ ≠ b₃.val := by
        intro hEq
        have hb3K : b₃.val ∈ K := Finset.mem_inter.mpr ⟨hEq ▸ by simp [Tset], hb3W⟩
        exact hb13 (congrArg Subtype.val (hb1K b₃ hb3K))
      refine ⟨t1S, t2S, t3S, b₁, b₂, b₃, by simp [Tset, t1S], by simp [Tset, t2S], by simp [Tset, t3S], ht₁₂, ht₁₃, ht₂₃,
        hb1W, hb2W, hb3W, Subtype.val_injective.ne hb12S, hb13, hb23, hnot_t, hnb, ht3b3, ?_⟩
      let E := ({s(t₁, t₂), s(b₁.val, b₂.val)} : Set (Sym2 V))
      have hb12_E : (induceAdd G S E).Adj b₁ b₂ := ⟨hb12S, Or.inr (Or.inr rfl)⟩
      have hto_b1 : ∀ z : S, comp z ∈ CT ∪ CW → (induceAdd G S E).Reachable z b₁ := by
        intro z hz
        rcases hU_pair (comp z) hz with h1 | h2
        · exact hlift_add E (ConnectedComponent.exact (h1.trans hcb1.symm))
        · exact (hlift_add E (ConnectedComponent.exact (h2.trans hcb2.symm))).trans hb12_E.symm.reachable
      intro z hz
      exact (hto_b1 z hz).trans (hto_b1 t1S (Finset.mem_union_left _ (by simp [CT]))).symm
  · -- 3 components `{C₁, C₂, C₃}`! Pick `C₁ ∈ CT ∩ CW` (preferring `comp x` for `x ∈ K`!).
    obtain ⟨C₁, hC1_I, hC1_K⟩ : ∃ C₁ ∈ CT ∩ CW, ∀ x : S, x.val ∈ K → comp x = C₁ := by
      by_cases hKne : K.Nonempty
      · obtain ⟨x, hxK⟩ := hKne
        have hxT := (Finset.mem_inter.mp hxK).1
        have hxW := (Finset.mem_inter.mp hxK).2
        have hxS : x ∈ S := by
          simp only [Tset, Finset.mem_insert, Finset.mem_singleton] at hxT
          rcases hxT with rfl | rfl | rfl; exact t1S.property; exact t2S.property; exact t3S.property
        have hcT : comp ⟨x, hxS⟩ ∈ CT := by
          simp only [Tset, Finset.mem_insert, Finset.mem_singleton] at hxT
          rcases hxT with rfl | rfl | rfl <;> simp [CT, t1S, t2S, t3S]
        have hcW : comp ⟨x, hxS⟩ ∈ CW := by
          simp only [Wset, Finset.mem_insert, Finset.mem_singleton] at hxW
          rcases hxW with rfl | rfl | rfl <;> simp [CW, w1S, w2S, w3S]
        refine ⟨comp ⟨x, hxS⟩, Finset.mem_inter.mpr ⟨hcT, hcW⟩, fun y hyK => ?_⟩
        exact congrArg comp (Subtype.ext (Finset.card_le_one.mp hK_le1 y.val hyK x hxK))
      · rw [Finset.not_nonempty_iff_eq_empty] at hKne
        obtain ⟨C₁, hC1⟩ := hCTW_ne
        exact ⟨C₁, hC1, fun x hx => absurd (hKne ▸ hx) (Finset.notMem_empty _)⟩
    have hrem2 : ((CT ∪ CW).erase C₁).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_union_left _ (Finset.mem_inter.mp hC1_I).1), hU3]
    obtain ⟨D₂, D₃, hD23, hD_eq⟩ := Finset.card_eq_two.mp hrem2
    have hD2_mem : D₂ ∈ (CT ∪ CW).erase C₁ := hD_eq ▸ Finset.mem_insert_self D₂ {D₃}
    have hD3_mem : D₃ ∈ (CT ∪ CW).erase C₁ := hD_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self D₃)
    -- Since `|CT \ CW| ≤ 1` and `|CW \ CT| ≤ 1`, one of `(D₂ ∈ CT ∧ D₃ ∈ CW)` or `(D₃ ∈ CT ∧ D₂ ∈ CW)` holds!
    have hor_TW : (D₂ ∈ CT ∧ D₃ ∈ CW) ∨ (D₃ ∈ CT ∧ D₂ ∈ CW) := by
      by_contra hnone
      push Not at hnone
      have hD2U := (Finset.mem_erase.mp hD2_mem).2
      have hD3U := (Finset.mem_erase.mp hD3_mem).2
      by_cases h2T : D₂ ∈ CT
      · have h3nW : D₃ ∉ CW := hnone.1 h2T
        have h3T : D₃ ∈ CT := (Finset.mem_union.mp hD3U).resolve_right h3nW
        have h2nW : D₂ ∉ CW := hnone.2 h3T
        have hsub : ({D₂, D₃} : Finset _) ⊆ CT \ CW := by
          intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
          rcases hc with rfl | rfl; exact Finset.mem_sdiff.mpr ⟨h2T, h2nW⟩; exact Finset.mem_sdiff.mpr ⟨h3T, h3nW⟩
        have := Finset.card_le_card hsub; rw [Finset.card_pair hD23] at this; omega
      · have h2W : D₂ ∈ CW := (Finset.mem_union.mp hD2U).resolve_left h2T
        have h3nT : D₃ ∉ CT := fun h => hnone.2 h h2W
        have h3W : D₃ ∈ CW := (Finset.mem_union.mp hD3U).resolve_left h3nT
        have hsub : ({D₂, D₃} : Finset _) ⊆ CW \ CT := by
          intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
          rcases hc with rfl | rfl; exact Finset.mem_sdiff.mpr ⟨h2W, h2T⟩; exact Finset.mem_sdiff.mpr ⟨h3W, h3nT⟩
        have := Finset.card_le_card hsub; rw [Finset.card_pair hD23] at this; omega
    obtain ⟨C₂, C₃, hC2T, hC3W, hC21, hC31, hU_tri⟩ :
        ∃ C₂ C₃, C₂ ∈ CT ∧ C₃ ∈ CW ∧ C₂ ≠ C₁ ∧ C₃ ≠ C₁ ∧ ∀ c ∈ CT ∪ CW, c = C₁ ∨ c = C₂ ∨ c = C₃ := by
      have hall : ∀ c ∈ CT ∪ CW, c = C₁ ∨ c = D₂ ∨ c = D₃ := by
        intro c hc; by_cases h : c = C₁; exact Or.inl h
        right; have : c ∈ (CT ∪ CW).erase C₁ := Finset.mem_erase.mpr ⟨h, hc⟩
        rwa [hD_eq, Finset.mem_insert, Finset.mem_singleton] at this
      rcases hor_TW with ⟨h2T, h3W⟩ | ⟨h3T, h2W⟩
      · exact ⟨D₂, D₃, h2T, h3W, (Finset.mem_erase.mp hD2_mem).1, (Finset.mem_erase.mp hD3_mem).1, hall⟩
      · exact ⟨D₃, D₂, h3T, h2W, (Finset.mem_erase.mp hD3_mem).1, (Finset.mem_erase.mp hD2_mem).1,
          fun c hc => by rcases hall c hc with h | h | h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h)⟩
    -- Pick `a₁ ∈ T ∩ C₁` (taking `x ∈ K` if any!), `a₂ ∈ T ∩ C₂`, `b₁ ∈ W ∩ C₁` (taking `x ∈ K` if any!), `b₂ ∈ W ∩ C₃`!
    obtain ⟨a₁, ha1T, hca1, ha1K⟩ : ∃ a₁ : S, a₁.val ∈ Tset ∧ comp a₁ = C₁ ∧ (∀ x : S, x.val ∈ K → a₁ = x) := by
      by_cases hKne : K.Nonempty
      · obtain ⟨x, hxK⟩ := hKne; have hxT := (Finset.mem_inter.mp hxK).1
        have hxS : x ∈ S := by
          simp only [Tset, Finset.mem_insert, Finset.mem_singleton] at hxT
          rcases hxT with rfl | rfl | rfl; exact t1S.property; exact t2S.property; exact t3S.property
        exact ⟨⟨x, hxS⟩, hxT, hC1_K ⟨x, hxS⟩ hxK, fun y hyK => Subtype.ext (Finset.card_le_one.mp hK_le1 x hxK y.val hyK)⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hKne
        obtain ⟨a₁, ha1T, hca1⟩ := hpick_T C₁ (Finset.mem_inter.mp hC1_I).1
        exact ⟨a₁, ha1T, hca1, fun y hyK => absurd (hKne ▸ hyK) (Finset.notMem_empty _)⟩
    obtain ⟨b₁, hb1W, hcb1, _⟩ : ∃ b₁ : S, b₁.val ∈ Wset ∧ comp b₁ = C₁ ∧ (∀ x : S, x.val ∈ K → b₁ = x) := by
      by_cases hKne : K.Nonempty
      · obtain ⟨x, hxK⟩ := hKne; have hxW := (Finset.mem_inter.mp hxK).2
        have hxS : x ∈ S := by
          simp only [Wset, Finset.mem_insert, Finset.mem_singleton] at hxW
          rcases hxW with rfl | rfl | rfl; exact w1S.property; exact w2S.property; exact w3S.property
        exact ⟨⟨x, hxS⟩, hxW, hC1_K ⟨x, hxS⟩ hxK, fun y hyK => Subtype.ext (Finset.card_le_one.mp hK_le1 x hxK y.val hyK)⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hKne
        obtain ⟨b₁, hb1W, hcb1⟩ := hpick_W C₁ (Finset.mem_inter.mp hC1_I).2
        exact ⟨b₁, hb1W, hcb1, fun y hyK => absurd (hKne ▸ hyK) (Finset.notMem_empty _)⟩
    obtain ⟨a₂, ha2T, hca2⟩ := hpick_T C₂ hC2T
    obtain ⟨b₂, hb2W, hcb2⟩ := hpick_W C₃ hC3W
    have ha12S : a₁ ≠ a₂ := fun h => hC21 (hca2.symm.trans ((congrArg comp h.symm).trans hca1))
    have hb12S : b₁ ≠ b₂ := fun h => hC31 (hcb2.symm.trans ((congrArg comp h.symm).trans hcb1))
    obtain ⟨a₃, ha3T, ha13, ha23, _⟩ := hthird_T a₁ a₂ ha1T ha2T ha12S
    obtain ⟨b₃, hb3W, hb13, hb23, _⟩ := hthird_W b₁ b₂ hb1W hb2W hb12S
    have hna : ¬ G.Adj a₁.val a₂.val := fun h =>
      hC21 (hca2.symm.trans ((ConnectedComponent.sound (Adj.reachable (show Guv.Adj a₁ a₂ from h)).symm).trans hca1))
    have hnb : ¬ G.Adj b₁.val b₂.val := fun h =>
      hC31 (hcb2.symm.trans ((ConnectedComponent.sound (Adj.reachable (show Guv.Adj b₁ b₂ from h)).symm).trans hcb1))
    have ha3b3 : a₃.val ≠ b₃.val := by
      intro hEq
      have ha3K : a₃.val ∈ K := Finset.mem_inter.mpr ⟨ha3T, hEq ▸ hb3W⟩
      exact ha13 (congrArg Subtype.val (ha1K a₃ ha3K))
    refine ⟨a₁, a₂, a₃, b₁, b₂, b₃, ha1T, ha2T, ha3T, Subtype.val_injective.ne ha12S, ha13, ha23,
      hb1W, hb2W, hb3W, Subtype.val_injective.ne hb12S, hb13, hb23, hna, hnb, ha3b3, ?_⟩
    let E := ({s(a₁.val, a₂.val), s(b₁.val, b₂.val)} : Set (Sym2 V))
    have ha12_E : (induceAdd G S E).Adj a₁ a₂ := ⟨ha12S, Or.inr (Or.inl rfl)⟩
    have hb12_E : (induceAdd G S E).Adj b₁ b₂ := ⟨hb12S, Or.inr (Or.inr rfl)⟩
    have ha1_b1 : (induceAdd G S E).Reachable b₁ a₁ :=
      hlift_add E (ConnectedComponent.exact (hcb1.trans hca1.symm))
    have hto_a1 : ∀ z : S, comp z ∈ CT ∪ CW → (induceAdd G S E).Reachable z a₁ := by
      intro z hz
      rcases hU_tri (comp z) hz with h1 | h2 | h3
      · exact hlift_add E (ConnectedComponent.exact (h1.trans hca1.symm))
      · exact (hlift_add E (ConnectedComponent.exact (h2.trans hca2.symm))).trans ha12_E.symm.reachable
      · exact (hlift_add E (ConnectedComponent.exact (h3.trans hcb2.symm))).trans (hb12_E.symm.reachable.trans ha1_b1)
    intro z hz
    exact (hto_a1 z hz).trans (hto_a1 t1S (Finset.mem_union_left _ (by simp [CT]))).symm



/- ## Section 9: Reducible Configuration C₅ -/

private lemma fst_mem_supp_of_edge {V : Type*} {G : SimpleGraph V} {u v a b : V}
    (p : G.Walk u v) (h : s(a, b) ∈ p.toSubgraph.edgeSet) : a ∈ p.support :=
  Walk.fst_mem_support_of_mem_edges p (by rw [Walk.mem_edges_toSubgraph] at h; exact h)

private lemma snd_mem_supp_of_edge {V : Type*} {G : SimpleGraph V} {u v a b : V}
    (p : G.Walk u v) (h : s(a, b) ∈ p.toSubgraph.edgeSet) : b ∈ p.support :=
  Walk.snd_mem_support_of_mem_edges p (by rw [Walk.mem_edges_toSubgraph] at h; exact h)

/-- Helper: decompose a path `P` at an arbitrary vertex `v ∈ P.walk.support` into either:
    - endpoint case (`v = P.fst ∨ v = P.snd`): one edge `s(v, a)` plus `rest : Walk a t` avoiding `v`;
    - interior case (`v ≠ P.fst ∧ v ≠ P.snd`): two edges `s(a, v), s(v, b)` plus disjoint
      `p₁ : Walk P.fst a` and `p₂ : Walk b P.snd` both avoiding `v`. -/
private lemma decompose_path_at_vertex {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    (P : PathPiece H) (v : V) (hv : v ∈ P.walk.support) :
    (∃ (a t : V) (ha : H.Adj v a) (rest : H.Walk a t),
      rest.IsPath ∧ v ∉ rest.support ∧
      (∀ z ∈ rest.support, z ∈ P.walk.support) ∧
      P.walk.toSubgraph.edgeSet = insert s(v, a) rest.toSubgraph.edgeSet) ∨
    (∃ (a b : V) (ha : H.Adj a v) (hb : H.Adj v b)
      (p₁ : H.Walk P.fst a) (p₂ : H.Walk b P.snd),
      p₁.IsPath ∧ p₂.IsPath ∧ a ≠ b ∧
      v ∉ p₁.support ∧ v ∉ p₂.support ∧ p₁.support.Disjoint p₂.support ∧
      (∀ z ∈ p₁.support, z ∈ P.walk.support) ∧
      (∀ z ∈ p₂.support, z ∈ P.walk.support) ∧
      P.walk.toSubgraph.edgeSet = {s(a, v), s(v, b)} ∪ (p₁.toSubgraph.edgeSet ∪ p₂.toSubgraph.edgeSet)) := by
  by_cases hfst : v = P.fst
  · left
    let w : H.Walk v P.snd := P.walk.copy hfst.symm rfl
    have hw_path : w.IsPath := by rw [Walk.isPath_copy]; exact P.isPath
    cases hw : w with
    | nil => exact absurd hfst.symm P.ne_ends
    | @cons _ a _ ha rest =>
      have hiff := (Walk.cons_isPath_iff ha rest).mp (hw ▸ hw_path)
      refine ⟨a, P.snd, ha, rest, hiff.1, hiff.2, ?_, ?_⟩
      · intro z hz
        have : z ∈ w.support := by rw [hw, Walk.support_cons]; exact List.mem_cons_of_mem _ hz
        simpa [w] using this
      · have hEq : P.walk.toSubgraph.edgeSet = w.toSubgraph.edgeSet := by
          ext e; simp [w, Walk.mem_edges_toSubgraph]
        rw [hEq, hw]
        ext e; simp [Walk.mem_edges_toSubgraph]
  · by_cases hsnd : v = P.snd
    · left
      let w : H.Walk v P.fst := P.walk.reverse.copy hsnd.symm rfl
      have hw_path : w.IsPath := by rw [Walk.isPath_copy]; exact P.isPath.reverse
      cases hw : w with
      | nil => exact absurd hsnd P.ne_ends
      | @cons _ a _ ha rest =>
        have hiff := (Walk.cons_isPath_iff ha rest).mp (hw ▸ hw_path)
        refine ⟨a, P.fst, ha, rest, hiff.1, hiff.2, ?_, ?_⟩
        · intro z hz
          have : z ∈ w.support := by rw [hw, Walk.support_cons]; exact List.mem_cons_of_mem _ hz
          rw [Walk.support_copy, Walk.support_reverse, List.mem_reverse] at this
          exact this
        · have hEq : P.walk.toSubgraph.edgeSet = w.toSubgraph.edgeSet := by
            ext e; simp [w, Walk.mem_edges_toSubgraph]
          rw [hEq, hw]
          ext e; simp [Walk.mem_edges_toSubgraph]
    · right
      let q₁ : H.Walk P.fst v := P.walk.takeUntil v hv
      let q₂ : H.Walk v P.snd := P.walk.dropUntil v hv
      have happ : q₁.append q₂ = P.walk := Walk.take_spec P.walk hv
      have hq₁_path : q₁.IsPath := P.isPath.takeUntil hv
      have hq₂_path : q₂.IsPath := P.isPath.dropUntil hv
      have hnd := P.isPath.support_nodup
      rw [← happ, Walk.support_append, List.nodup_append] at hnd
      -- Unwrap last step of `q₁` (via `q₁.reverse`) and first step of `q₂`!
      cases hq₁r : q₁.reverse with
      | nil => exact absurd rfl hfst
      | @cons _ a _ ha' p₁r =>
        cases hq₂c : q₂ with
        | nil => exact absurd rfl hsnd
        | @cons _ b _ hb p₂ =>
          have hp₁r_iff := (Walk.cons_isPath_iff ha' p₁r).mp (hq₁r ▸ hq₁_path.reverse)
          have hp₂_iff := (Walk.cons_isPath_iff hb p₂).mp (hq₂c ▸ hq₂_path)
          let p₁ : H.Walk P.fst a := p₁r.reverse
          have hp₁_path : p₁.IsPath := hp₁r_iff.1.reverse
          have hv_n1 : v ∉ p₁.support := by
            simpa [p₁, Walk.support_reverse] using hp₁r_iff.2
          have hp₁_sub_q₁ : ∀ z ∈ p₁.support, z ∈ q₁.support := by
            intro z hz
            have : z ∈ q₁.reverse.support := by
              rw [hq₁r, Walk.support_cons]; exact List.mem_cons_of_mem _ (by simpa [p₁] using hz)
            simpa [Walk.support_reverse] using this
          have hp₂_sub_q₂t : ∀ z ∈ p₂.support, z ∈ q₂.support.tail := by
            intro z hz
            rw [hq₂c, Walk.support_cons, List.tail_cons]; exact hz
          have hdisj12 : p₁.support.Disjoint p₂.support := fun z hz1 hz2 =>
            hnd.2.2 z (hp₁_sub_q₁ z hz1) z (hp₂_sub_q₂t z hz2) rfl
          have hab : a ≠ b := fun hEq =>
            hdisj12 (Walk.end_mem_support p₁) (hEq ▸ Walk.start_mem_support p₂)
          have hp₁_sub : ∀ z ∈ p₁.support, z ∈ P.walk.support := fun z hz => by
            rw [← happ, Walk.support_append, List.mem_append]; left; exact hp₁_sub_q₁ z hz
          have hp₂_sub : ∀ z ∈ p₂.support, z ∈ P.walk.support := fun z hz => by
            rw [← happ, Walk.support_append, List.mem_append]; right; exact hp₂_sub_q₂t z hz
          refine ⟨a, b, ha'.symm, hb, p₁, p₂, hp₁_path, hp₂_iff.1, hab, hv_n1, hp₂_iff.2,
            hdisj12, hp₁_sub, hp₂_sub, ?_⟩
          ext e
          have hq₁_e : e ∈ q₁.edges ↔ e = s(a, v) ∨ e ∈ p₁.edges := by
            rw [← List.mem_reverse, ← Walk.edges_reverse, hq₁r, Walk.edges_cons, List.mem_cons]
            simp only [p₁, Walk.edges_reverse, List.mem_reverse, Sym2.eq_swap]
          have hq₂_e : e ∈ q₂.edges ↔ e = s(v, b) ∨ e ∈ p₂.edges := by
            rw [hq₂c, Walk.edges_cons, List.mem_cons]
          simp only [Walk.mem_edges_toSubgraph, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
          rw [← happ, Walk.edges_append, List.mem_append, hq₁_e, hq₂_e]
          exact ⟨by rintro ((rfl | h) | (rfl | h))
                    · exact Or.inl (Or.inl rfl)
                    · exact Or.inr (Or.inl h)
                    · exact Or.inl (Or.inr rfl)
                    · exact Or.inr (Or.inr h),
                 by rintro ((rfl | rfl) | (h | h))
                    · exact Or.inl (Or.inl rfl)
                    · exact Or.inr (Or.inl rfl)
                    · exact Or.inl (Or.inr h)
                    · exact Or.inr (Or.inr h)⟩

/-- Helper: splice a path `tail : Walk r a` onto `rest : Walk a t`. -/
private def splice_single_at_v {V : Type*} {H : SimpleGraph V} {r a t : V}
    (tail : H.Walk r a) (rest : H.Walk a t)
    (htail : tail.IsPath) (hrest : rest.IsPath)
    (hdisj : ∀ z ∈ tail.support, z ≠ a → z ∉ rest.support) (hne : r ≠ t) :
    PathPiece H :=
  ⟨r, t, tail.append rest, isPath_append_of_disjoint htail hrest (by
    intro z hzt hzr
    have hza : z ≠ a := by
      cases rest with
      | nil => simp at hzr
      | cons _ _ =>
        have hnd := hrest.support_nodup; rw [Walk.support_cons, List.nodup_cons] at hnd
        rw [Walk.support_cons, List.tail_cons] at hzr
        exact fun h => hnd.1 (h ▸ hzr)
    exact hdisj z hzt hza (List.mem_of_mem_tail hzr)), hne⟩

private lemma splice_single_at_v_edgeSet {V : Type*} {H : SimpleGraph V} {r a t : V}
    (tail : H.Walk r a) (rest : H.Walk a t)
    (htail : tail.IsPath) (hrest : rest.IsPath)
    (hdisj : ∀ z ∈ tail.support, z ≠ a → z ∉ rest.support) (hne : r ≠ t) :
    (splice_single_at_v tail rest htail hrest hdisj hne).walk.toSubgraph.edgeSet =
      tail.toSubgraph.edgeSet ∪ rest.toSubgraph.edgeSet := by
  change (tail.append rest).toSubgraph.edgeSet = _
  ext e; simp [Walk.mem_edges_toSubgraph, Walk.edges_append]

/-- Helper: splice a middle path `mid : Walk a b` between disjoint `p₁ : Walk s a` and `p₂ : Walk b t`. -/
private def splice_double_at_v {V : Type*} {H : SimpleGraph V} {s a b t : V}
    (p₁ : H.Walk s a) (mid : H.Walk a b) (p₂ : H.Walk b t)
    (hp₁ : p₁.IsPath) (hmid : mid.IsPath) (hp₂ : p₂.IsPath)
    (hdisj12 : p₁.support.Disjoint p₂.support)
    (hmid_disj : ∀ z ∈ mid.support, z ≠ a → z ≠ b → z ∉ p₁.support ∧ z ∉ p₂.support) :
    PathPiece H :=
  let mp₂ : H.Walk a t := mid.append p₂
  have hmp₂ : mp₂.IsPath := isPath_append_of_disjoint hmid hp₂ (by
    intro z hzm hzp2
    have hzb : z ≠ b := by
      cases p₂ with
      | nil => simp at hzp2
      | cons _ _ =>
        have hnd := hp₂.support_nodup; rw [Walk.support_cons, List.nodup_cons] at hnd
        rw [Walk.support_cons, List.tail_cons] at hzp2
        exact fun h => hnd.1 (h ▸ hzp2)
    have hza : z ≠ a := fun h => hdisj12 (Walk.end_mem_support p₁) (h ▸ List.mem_of_mem_tail hzp2)
    exact (hmid_disj z hzm hza hzb).2 (List.mem_of_mem_tail hzp2))
  have hdisj_all : p₁.support.Disjoint mp₂.support.tail := by
    intro z hz1 hzm2
    have hza : z ≠ a := by
      have hnd := hmp₂.support_nodup
      cases hmp : mp₂ with
      | nil => rw [hmp] at hzm2; simp at hzm2
      | cons _ _ =>
        rw [hmp, Walk.support_cons, List.nodup_cons] at hnd
        rw [hmp, Walk.support_cons, List.tail_cons] at hzm2
        exact fun h => hnd.1 (h ▸ hzm2)
    have hzm2' : z ∈ mid.support ∨ z ∈ p₂.support := by
      have hm := List.mem_of_mem_tail hzm2
      rw [Walk.support_append, List.mem_append] at hm
      exact hm.imp id List.mem_of_mem_tail
    rcases hzm2' with hzm | hz2
    · by_cases hzb : z = b
      · exact hdisj12 hz1 (hzb ▸ Walk.start_mem_support p₂)
      · exact (hmid_disj z hzm hza hzb).1 hz1
    · exact hdisj12 hz1 hz2
  have hne : s ≠ t := fun hEq =>
    hdisj12 (Walk.start_mem_support p₁) (hEq ▸ Walk.end_mem_support p₂)
  ⟨s, t, p₁.append mp₂, isPath_append_of_disjoint hp₁ hmp₂ hdisj_all, hne⟩

private lemma splice_double_at_v_edgeSet {V : Type*} {H : SimpleGraph V} {s a b t : V}
    (p₁ : H.Walk s a) (mid : H.Walk a b) (p₂ : H.Walk b t)
    (hp₁ : p₁.IsPath) (hmid : mid.IsPath) (hp₂ : p₂.IsPath)
    (hdisj12 : p₁.support.Disjoint p₂.support)
    (hmid_disj : ∀ z ∈ mid.support, z ≠ a → z ≠ b → z ∉ p₁.support ∧ z ∉ p₂.support) :
    (splice_double_at_v p₁ mid p₂ hp₁ hmid hp₂ hdisj12 hmid_disj).walk.toSubgraph.edgeSet =
      mid.toSubgraph.edgeSet ∪ (p₁.toSubgraph.edgeSet ∪ p₂.toSubgraph.edgeSet) := by
  change (p₁.append (mid.append p₂)).toSubgraph.edgeSet = _
  ext e
  simp only [Walk.mem_edges_toSubgraph, Walk.edges_append, List.mem_append, Set.mem_union]
  exact ⟨by rintro (h1 | (h2 | h3))
            · exact Or.inr (Or.inl h1)
            · exact Or.inl h2
            · exact Or.inr (Or.inr h3),
         by rintro (h2 | (h1 | h3))
            · exact Or.inr (Or.inl h2)
            · exact Or.inl h1
            · exact Or.inr (Or.inr h3)⟩

/-- Helper: in a `PathPiece H`, if `v ∈ P.walk.support`, then some edge of `P` is incident to `v`. -/
private lemma exists_edge_of_mem_support {V : Type*} {H : SimpleGraph V}
    (P : PathPiece H) {v : V} (hv : v ∈ P.walk.support) :
    ∃ e ∈ P.walk.toSubgraph.edgeSet, v ∈ e := by
  have haux2 : ∀ {x y : V} (p : H.Walk x y), p.length ≠ 0 → v ∈ p.support →
      ∃ e ∈ p.toSubgraph.edgeSet, v ∈ e := by
    intro x y p
    induction p with
    | nil => intro h; exact absurd rfl h
    | @cons x z y hxz rest ih =>
      intro _ hv'
      rw [Walk.support_cons, List.mem_cons] at hv'
      rcases hv' with rfl | hvr
      · exact ⟨s(v, z), by simp [Walk.mem_edges_toSubgraph], Sym2.mem_mk_left _ _⟩
      · cases rest with
        | nil =>
          simp only [Walk.support_nil, List.mem_singleton] at hvr
          exact ⟨s(x, z), by simp [Walk.mem_edges_toSubgraph], hvr ▸ Sym2.mem_mk_right _ _⟩
        | cons hzw rest' =>
          obtain ⟨e, he, hve⟩ := ih (by simp) hvr
          exact ⟨e, by rw [Walk.mem_edges_toSubgraph] at he ⊢; rw [Walk.edges_cons, List.mem_cons]; exact Or.inr he, hve⟩
  exact haux2 P.walk (by intro h; exact P.ne_ends (Walk.eq_of_length_eq_zero h)) hv

/-- `C₅` Subcase A2: `u, v` have degree 4 and 3 common neighbors `{a, b, c}` with `¬ G.Adj a b`,
    `G.Adj a c`, `G.Adj b c`. -/
private lemma c5_three_common_one_nonedge {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hMax : ∀ z, G.degree z ≤ 5) (ih : SmallerFloor (Fintype.card V))
    (hcard6 : 6 ≤ Fintype.card V)
    (u v a b c : V)
    (huv : G.Adj u v) (hdu : G.degree u = 4) (hdv : G.degree v = 4)
    (hua : G.Adj u a) (hub : G.Adj u b) (huc : G.Adj u c)
    (hva : G.Adj v a) (hvb : G.Adj v b) (hvc : G.Adj v c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hnot_ab : ¬ G.Adj a b) (hGac : G.Adj a c) (hGbc : G.Adj b c) :
    IsFloorGood G := by
  classical
  have ⟨hNu, hNv, hinc⟩ := c4_incident_edges G u v a b c a b c huv hdu hdv hua hub huc hva hvb hvc
    hab hac hbc hva.ne.symm hvb.ne.symm hvc.ne.symm hab hac hbc hua.ne.symm hub.ne.symm huc.ne.symm
  let S : Set V := {z : V | z ≠ u ∧ z ≠ v}
  let E : Set (Sym2 V) := {s(a, b)}
  let G' : SimpleGraph S := induceAdd G S E
  have haS : a ∈ S := ⟨hua.ne.symm, hva.ne.symm⟩
  have hbS : b ∈ S := ⟨hub.ne.symm, hvb.ne.symm⟩
  have hcS : c ∈ S := ⟨huc.ne.symm, hvc.ne.symm⟩
  have hG'_conn : G'.Connected := by
    have : Nonempty S := ⟨⟨a, haS⟩⟩
    have hac' : G'.Adj ⟨a, haS⟩ ⟨c, hcS⟩ := ⟨ne_of_apply_ne Subtype.val hac, Or.inl hGac⟩
    have hbc' : G'.Adj ⟨b, hbS⟩ ⟨c, hcS⟩ := ⟨ne_of_apply_ne Subtype.val hbc, Or.inl hGbc⟩
    have hto_c : ∀ z : S, G'.Reachable z ⟨c, hcS⟩ := by
      intro z
      obtain ⟨p⟩ := hConn z.val u
      have hwalk : ∀ {x y : V} (q : G.Walk x y), (hx : x ∈ S) → (y = u ∨ y = v) →
          G'.Reachable ⟨x, hx⟩ ⟨c, hcS⟩ := by
        intro x y q
        induction q with
        | nil => intro hx hy; exact False.elim (hy.elim hx.1 hx.2)
        | @cons x z' y hxz rest ihq =>
          intro hx hy
          by_cases hzS : z' ∈ S
          · exact (Adj.reachable (show G'.Adj ⟨x, hx⟩ ⟨z', hzS⟩ from
              ⟨ne_of_apply_ne Subtype.val hxz.ne, Or.inl hxz⟩)).trans (ihq hzS hy)
          · have hzu : z' = u ∨ z' = v := by
              by_cases h1 : z' = u; exact Or.inl h1
              by_cases h2 : z' = v; exact Or.inr h2
              exact absurd ⟨h1, h2⟩ hzS
            have hx_abc : x = a ∨ x = b ∨ x = c := by
              rcases hzu with rfl | rfl
              · rcases (hNu x).mp hxz.symm with h | h | h | h
                exact absurd h hx.2; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)
              · rcases (hNv x).mp hxz.symm with h | h | h | h
                exact absurd h hx.1; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)
            rcases hx_abc with h | h | h
            · exact (Subtype.ext h : (⟨x, hx⟩ : S) = ⟨a, haS⟩) ▸ hac'.reachable
            · exact (Subtype.ext h : (⟨x, hx⟩ : S) = ⟨b, hbS⟩) ▸ hbc'.reachable
            · exact (Subtype.ext h : (⟨x, hx⟩ : S) = ⟨c, hcS⟩) ▸ SimpleGraph.Reachable.rfl
      exact hwalk p z.property (Or.inl rfl)
    exact ⟨fun x y => (hto_c x).trans (hto_c y).symm⟩
  have hG'_deg : ∀ z : S, G'.degree z ≤ 5 := by
    intro z
    by_cases hza : z = ⟨a, haS⟩
    · subst hza
      have hle := degree_induce_add_le G G' ⟨a, haS⟩ {u, v} {⟨b, hbS⟩}
        (by intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl
            · exact ⟨hua.symm, fun h => h.1 rfl⟩
            · exact ⟨hva.symm, fun h => h.2 rfl⟩)
        (by intro y hy hnot; rcases hy.2 with h1 | h2; exact absurd h1 hnot
            simp only [E, Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
              Prod.swap_prod_mk] at h2
            rcases h2 with ⟨_, h⟩ | ⟨h, _⟩
            · exact Finset.mem_singleton.mpr (Subtype.ext h)
            · exact absurd h hab)
      rw [Finset.card_pair huv.ne, Finset.card_singleton] at hle; dsimp only at hle; have := hMax a; omega
    · by_cases hzb : z = ⟨b, hbS⟩
      · subst hzb
        have hle := degree_induce_add_le G G' ⟨b, hbS⟩ {u, v} {⟨a, haS⟩}
          (by intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl
              · exact ⟨hub.symm, fun h => h.1 rfl⟩
              · exact ⟨hvb.symm, fun h => h.2 rfl⟩)
          (by intro y hy hnot; rcases hy.2 with h1 | h2; exact absurd h1 hnot
              simp only [E, Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
                Prod.swap_prod_mk] at h2
              rcases h2 with ⟨h, _⟩ | ⟨_, h⟩
              · exact absurd h.symm hab
              · exact Finset.mem_singleton.mpr (Subtype.ext h))
        rw [Finset.card_pair huv.ne, Finset.card_singleton] at hle; dsimp only at hle; have := hMax b; omega
      · have hle := degree_induce_add_le G G' z ∅ ∅ (by simp)
          (by intro y hy hnot; rcases hy.2 with h1 | h2; exact absurd h1 hnot
              simp only [E, Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
                Prod.swap_prod_mk] at h2
              rcases h2 with ⟨h, _⟩ | ⟨h, _⟩
              · exact absurd (Subtype.ext h) hza
              · exact absurd (Subtype.ext h) hzb)
        simp only [Finset.card_empty] at hle; have := hMax z.val; omega
  have hcardS : Fintype.card S + 2 = Fintype.card V := card_subtype_ne2 huv.ne
  by_cases hExc : IsExc5 G'
  · rw [isExc5_iff_card] at hExc
    rcases hExc with ⟨h3, _⟩ | ⟨hcard5, hge9⟩
    · omega
    · let cS : S := ⟨c, huc.ne.symm, hvc.ne.symm⟩
      have hdc_G' : G'.degree cS ≤ 3 := by
        have hle := degree_induce_add_le G G' cS {u, v} ∅
          (by intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl
              · exact ⟨huc.symm, fun h => h.1 rfl⟩
              · exact ⟨hvc.symm, fun h => h.2 rfl⟩)
          (by intro y hy hnot; rcases hy.2 with h1 | h2; exact absurd h1 hnot
              simp only [E, Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
                Prod.swap_prod_mk] at h2
              rcases h2 with ⟨h, _⟩ | ⟨h, _⟩
              · exact absurd h hac.symm
              · exact absurd h hbc.symm)
        rw [Finset.card_pair huv.ne, Finset.card_empty] at hle; have := hMax cS.val; omega
      have hG'_e9 : G'.edgeFinset.card = 9 := card_edges_eq_9_of_deg_le_3 G' hcard5 hge9 hdc_G'
      have hG'_im : Sym2.map Subtype.val '' G'.edgeSet = {e ∈ G.edgeSet | u ∉ e ∧ v ∉ e} ∪ E :=
        edgeSet_induceAdd_ne2 G u v E (by
          intro e he; simp only [E, Set.mem_singleton_iff] at he; subst he
          simp [hua.ne, hub.ne, hva.ne, hvb.ne, hab])
      let Gplus := addEdges G E
      let r₁ : Gplus.Walk a b := walk3 (le_addEdges G E hua.symm) (le_addEdges G E huv) (le_addEdges G E hvb)
      have hr₁_edge : r₁.toSubgraph.edgeSet = {s(a, u), s(u, v), s(v, b)} := walk3_edgeSet _ _ _
      let q : Gplus.Walk a b :=
        walk4 (le_addEdges G E hva.symm) (le_addEdges G E hvc) (le_addEdges G E huc.symm) (le_addEdges G E hub)
      have hq_edge : q.toSubgraph.edgeSet = {s(a, v), s(v, c), s(c, u), s(u, b)} := walk4_edgeSet _ _ _ _
      refine card5_one_fake_finish G ih huv.ne hcard5 hnot_ab G' rfl hG'_im hG'_e9 hG'_deg
        ⟨hua.ne.symm, hva.ne.symm⟩ ⟨hub.ne.symm, hvb.ne.symm⟩ ⟨huc.ne.symm, hvc.ne.symm⟩
        hab hac hbc
        (fun d _ _ hda _ _ h => by
          simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
          rcases h with ⟨h1, _⟩ | ⟨_, h2⟩; exact hab h1.symm; exact hda h2)
        r₁ (walk3_isPath _ _ _ hva.ne.symm hab hub.ne)
        (by intro z hz h1 h2
            simp only [r₁, walk3, walk2, Walk.support_cons, Walk.support_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hz
            rcases hz with rfl | rfl | rfl | rfl
            · exact absurd rfl h1
            · exact fun h => h.1 rfl
            · exact fun h => h.2 rfl
            · exact absurd rfl h2)
        (by intro e he; rw [hr₁_edge] at he; rcases he with rfl | rfl | rfl
            · exact ⟨hua.symm, Or.inl (Sym2.mem_mk_right _ _)⟩
            · exact ⟨huv, Or.inl (Sym2.mem_mk_left _ _)⟩
            · exact ⟨hvb, Or.inr (Sym2.mem_mk_left _ _)⟩)
        q (walk4_isPath _ _ _ _ hac hua.ne.symm hab huv.ne.symm hvb.ne hbc.symm)
        (by intro z hz ⟨hzu, hzv⟩
            simp only [q, walk4, walk3, walk2, Walk.support_cons, Walk.support_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hz
            rcases hz with rfl | rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · exact absurd rfl hzv
            · exact Or.inr (Or.inr rfl)
            · exact absurd rfl hzu
            · exact Or.inr (Or.inl rfl))
        (by intro e he; rw [hq_edge] at he; rcases he with rfl | rfl | rfl | rfl
            · exact ⟨hva.symm, Or.inr (Sym2.mem_mk_right _ _)⟩
            · exact ⟨hvc, Or.inr (Sym2.mem_mk_left _ _)⟩
            · exact ⟨huc.symm, Or.inl (Sym2.mem_mk_right _ _)⟩
            · exact ⟨hub, Or.inl (Sym2.mem_mk_left _ _)⟩)
        (by rw [hr₁_edge, hq_edge, Set.disjoint_left]; intro e h1 h2
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
            rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h | h <;>
            · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
              rcases h with ⟨h', h''⟩ | ⟨h', h''⟩
              all_goals first
                | exact huv.ne h' | exact huv.ne h'.symm | exact huv.ne h'' | exact huv.ne h''.symm
                | exact hab h' | exact hab h'.symm | exact hab h'' | exact hab h''.symm
                | exact hac h' | exact hac h'.symm | exact hac h'' | exact hac h''.symm
                | exact hbc h' | exact hbc h'.symm | exact hbc h'' | exact hbc h''.symm
                | exact hua.ne h' | exact hua.ne h'.symm | exact hua.ne h'' | exact hua.ne h''.symm
                | exact hub.ne h' | exact hub.ne h'.symm | exact hub.ne h'' | exact hub.ne h''.symm
                | exact huc.ne h' | exact huc.ne h'.symm | exact huc.ne h'' | exact huc.ne h''.symm
                | exact hva.ne h' | exact hva.ne h'.symm | exact hva.ne h'' | exact hva.ne h''.symm
                | exact hvb.ne h' | exact hvb.ne h'.symm | exact hvb.ne h'' | exact hvb.ne h''.symm
                | exact hvc.ne h' | exact hvc.ne h'.symm | exact hvc.ne h'' | exact hvc.ne h''.symm)
        (by intro e heG huv_e
            have he7 : e ∈ ({s(u, v), s(u, a), s(u, b), s(u, c), s(v, a), s(v, b), s(v, c)} : Set (Sym2 V)) :=
              hinc ▸ ⟨heG, huv_e⟩
            rw [hr₁_edge, hq_edge]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he7 ⊢
            rcases he7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact Or.inl (Or.inr (Or.inl rfl))
            · exact Or.inl (Or.inl Sym2.eq_swap)
            · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
            · exact Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
            · exact Or.inr (Or.inl Sym2.eq_swap)
            · exact Or.inl (Or.inr (Or.inr rfl))
            · exact Or.inr (Or.inr (Or.inl rfl)))
  obtain ⟨L', hL'_dec, hL'_len⟩ := isFloorGood_of_isFloorOrExc (ih S G' (by omega) hG'_conn hG'_deg) hExc
  let Gplus := addEdges G E
  obtain ⟨M, hM_len, hM_pd, hM_edge, hM_supp, _⟩ :=
    lift_induced_decomp (induceAdd_map_addEdges G S E) hL'_dec
  have hM_union : edgeUnion M = {e ∈ G.edgeSet | ∀ z ∈ e, z ∈ S} ∪ E := by
    have hEq := edgeSet_induceAdd_ne2 G u v E (by
      intro e he; simp only [E, Set.mem_singleton_iff] at he; subst he
      simp [hua.ne, hub.ne, hva.ne, hvb.ne, hab])
    rw [hM_edge]; refine Eq.trans hEq ?_
    ext e; simp only [Set.mem_union, Set.mem_setOf_eq]
    exact ⟨by rintro (⟨hG, hnu, hnv⟩ | hE); exact Or.inl ⟨hG, fun z hz => ⟨fun h => hnu (h ▸ hz), fun h => hnv (h ▸ hz)⟩⟩; exact Or.inr hE,
           by rintro (⟨hG, hall⟩ | hE); exact Or.inl ⟨hG, fun h => (hall u h).1 rfl, fun h => (hall v h).2 rfl⟩; exact Or.inr hE⟩
  have hnot_M : ∀ e, (u ∈ e ∨ v ∈ e) → e ∉ edgeUnion M := by
    intro e huv_e hm; rw [hM_union] at hm
    rcases hm with ⟨_, hall⟩ | hEq
    · rcases huv_e with h | h; exact (hall u h).1 rfl; exact (hall v h).2 rfl
    · simp only [E, Set.mem_singleton_iff] at hEq; rw [hEq] at huv_e
      rcases huv_e with h | h <;> (simp only [Sym2.mem_iff] at h; rcases h with h' | h')
      · exact hua.ne h'
      · exact hub.ne h'
      · exact hva.ne h'
      · exact hvb.ne h'
  -- Step 1: replace `s(a, b)` by `a - u - v - b`!
  let r₁ : Gplus.Walk a b := walk3 (le_addEdges G E hua.symm) (le_addEdges G E huv) (le_addEdges G E hvb)
  have hr₁_edge : r₁.toSubgraph.edgeSet = {s(a, u), s(u, v), s(v, b)} := walk3_edgeSet _ _ _
  obtain ⟨M₁, hM₁_len, hM₁_pd, hM₁_union, _⟩ :=
    replace_edge_in_list M hM_pd S hM_supp (by rw [hM_union]; exact Or.inr rfl)
      r₁ (walk3_isPath _ _ _ hva.ne.symm hab hub.ne)
      (by intro z hz h1 h2; simp only [r₁, walk3, walk2, Walk.support_cons, Walk.support_nil,
            List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl | rfl
          · exact absurd rfl h1
          · exact fun h => h.1 rfl
          · exact fun h => h.2 rfl
          · exact absurd rfl h2)
      (by rw [hr₁_edge, Set.disjoint_left]; intro e he1 he2
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he1
          rcases he1 with rfl | rfl | rfl
          · exact hnot_M _ (Or.inl (Sym2.mem_mk_right _ _)) he2.1
          · exact hnot_M _ (Or.inl (Sym2.mem_mk_left _ _)) he2.1
          · exact hnot_M _ (Or.inr (Sym2.mem_mk_left _ _)) he2.1)
  -- Step 2: add `Q = a - v - c - u - b`!
  let q : Gplus.Walk a b :=
    walk4 (le_addEdges G E hva.symm) (le_addEdges G E hvc) (le_addEdges G E huc.symm) (le_addEdges G E hub)
  have hq_path : q.IsPath :=
    walk4_isPath _ _ _ _ hac hua.ne.symm hab huv.ne.symm hvb.ne hbc.symm
  have hq_edge : q.toSubgraph.edgeSet = {s(a, v), s(v, c), s(c, u), s(u, b)} := walk4_edgeSet _ _ _ _
  let Q : PathPiece Gplus := ⟨a, b, q, hq_path, hab⟩
  have hq_disj : Disjoint Q.walk.toSubgraph.edgeSet (edgeUnion M₁) := by
    rw [show Q.walk.toSubgraph.edgeSet = _ from hq_edge, hM₁_union, hr₁_edge, Set.disjoint_left]
    intro e heq heM
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at heq
    rcases heM with heR | heM0
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at heR
      rcases heq with rfl | rfl | rfl | rfl <;> rcases heR with h | h | h <;>
      · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        all_goals first
          | exact huv.ne h1 | exact huv.ne.symm h1 | exact huv.ne h2 | exact huv.ne.symm h2
          | exact hab h1 | exact hab.symm h1 | exact hab h2 | exact hab.symm h2
          | exact hac h1 | exact hac.symm h1 | exact hac h2 | exact hac.symm h2
          | exact hbc h1 | exact hbc.symm h1 | exact hbc h2 | exact hbc.symm h2
          | exact hua.ne h1 | exact hua.ne.symm h1 | exact hua.ne h2 | exact hua.ne.symm h2
          | exact hub.ne h1 | exact hub.ne.symm h1 | exact hub.ne h2 | exact hub.ne.symm h2
          | exact huc.ne h1 | exact huc.ne.symm h1 | exact huc.ne h2 | exact huc.ne.symm h2
          | exact hva.ne h1 | exact hva.ne.symm h1 | exact hva.ne h2 | exact hva.ne.symm h2
          | exact hvb.ne h1 | exact hvb.ne.symm h1 | exact hvb.ne h2 | exact hvb.ne.symm h2
          | exact hvc.ne h1 | exact hvc.ne.symm h1 | exact hvc.ne h2 | exact hvc.ne.symm h2
    · rcases heq with rfl | rfl | rfl | rfl
      · exact hnot_M _ (Or.inr (Sym2.mem_mk_right _ _)) heM0.1
      · exact hnot_M _ (Or.inr (Sym2.mem_mk_left _ _)) heM0.1
      · exact hnot_M _ (Or.inl (Sym2.mem_mk_right _ _)) heM0.1
      · exact hnot_M _ (Or.inl (Sym2.mem_mk_left _ _)) heM0.1
  have hfinal_union : edgeUnion (Q :: M₁) = G.edgeSet := by
    rw [edgeUnion_cons, show Q.walk.toSubgraph.edgeSet = _ from hq_edge, hM₁_union, hr₁_edge, hM_union]
    ext e
    simp only [Set.mem_union, Set.mem_diff, Set.mem_insert_iff, Set.mem_singleton_iff, E]
    constructor
    · rintro ((rfl | rfl | rfl | rfl) | (rfl | rfl | rfl) | ⟨⟨heG, _⟩ | hEq, hne⟩)
      · exact hva.symm
      · exact hvc
      · exact huc.symm
      · exact hub
      · exact hua.symm
      · exact huv
      · exact hvb
      · exact heG
      · exact absurd hEq hne
    · intro heG
      by_cases huv_e : u ∈ e ∨ v ∈ e
      · have he_in : e ∈ ({s(u, v), s(u, a), s(u, b), s(u, c), s(v, a), s(v, b), s(v, c)} : Set (Sym2 V)) := hinc ▸ ⟨heG, huv_e⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he_in
        rcases he_in with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inl (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inl (Or.inl Sym2.eq_swap))
        · exact Or.inl (Or.inr (Or.inr (Or.inr rfl)))
        · exact Or.inl (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
        · exact Or.inl (Or.inl Sym2.eq_swap)
        · exact Or.inr (Or.inl (Or.inr (Or.inr rfl)))
        · exact Or.inl (Or.inr (Or.inl rfl))
      · push Not at huv_e
        right; right
        refine ⟨Or.inl ⟨heG, fun z hz => ⟨fun h => huv_e.1 (h ▸ hz), fun h => huv_e.2 (h ▸ hz)⟩⟩, ?_⟩
        intro hEq; rw [hEq] at heG; exact hnot_ab heG
  obtain ⟨L, hL_dec, hL_len⟩ :=
    cast_decomp_of_edgeUnion_eq (Q :: M₁) (pairwiseEdgeDisj_cons_of_disjoint hM₁_pd hq_disj) hfinal_union
  refine ⟨L, hL_dec, ?_⟩
  simp only [List.length_cons] at hL_len
  omega

/-- `C₅` Subcase A3: `u, v, w` with `d(u) = d(v) = 4`, `d(w) = 2 ∨ d(w) = 4`, and `{w, x, y}`
    is a triangle of 3 common neighbors of `u` and `v`. -/
private lemma c5_three_common_triangle {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hMax : ∀ z, G.degree z ≤ 5) (ih : SmallerFloor (Fintype.card V))
    (hcard6 : 6 ≤ Fintype.card V)
    (u v w x y : V)
    (huv : G.Adj u v) (hdu : G.degree u = 4) (hdv : G.degree v = 4)
    (hdw : G.degree w = 2 ∨ G.degree w = 4)
    (huw : G.Adj u w) (hux : G.Adj u x) (huy : G.Adj u y)
    (hvw : G.Adj v w) (hvx : G.Adj v x) (hvy : G.Adj v y)
    (hwx : G.Adj w x) (hwy : G.Adj w y) (hxy : G.Adj x y) :
    IsFloorGood G := by
  classical
  have hwx_ne : w ≠ x := hwx.ne
  have hwy_ne : w ≠ y := hwy.ne
  have hxy_ne : x ≠ y := hxy.ne
  have ⟨hNu, hNv, hinc⟩ := c4_incident_edges G u v w x y w x y huv hdu hdv huw hux huy hvw hvx hvy
    hwx_ne hwy_ne hxy_ne hvw.ne.symm hvx.ne.symm hvy.ne.symm hwx_ne hwy_ne hxy_ne
    huw.ne.symm hux.ne.symm huy.ne.symm
  -- Since `w` is adjacent to 4 distinct vertices `u, v, x, y`, `G.degree w = 4` and `N(w) = {u, v, x, y}`!
  have hNw_sub : ({u, v, x, y} : Finset V) ⊆ G.neighborFinset w := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact (mem_neighborFinset G w _).mpr huw.symm
    · exact (mem_neighborFinset G w _).mpr hvw.symm
    · exact (mem_neighborFinset G w _).mpr hwx
    · exact (mem_neighborFinset G w _).mpr hwy
  have h4card : ({u, v, x, y} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [huv.ne, hux.ne, huy.ne]),
        Finset.card_insert_of_notMem (by simp [hvx.ne, hvy.ne]), Finset.card_pair hxy_ne]
  have hdw4 : G.degree w = 4 := by
    have hge := Finset.card_le_card hNw_sub
    rw [h4card, G.card_neighborFinset_eq_degree] at hge
    rcases hdw with h2 | h4; omega; exact h4
  have hNw : ∀ z : V, G.Adj w z ↔ z = u ∨ z = v ∨ z = x ∨ z = y := by
    have hEq : ({u, v, x, y} : Finset V) = G.neighborFinset w :=
      Finset.eq_of_subset_of_card_le hNw_sub (by rw [h4card, G.card_neighborFinset_eq_degree, hdw4])
    intro z; rw [← mem_neighborFinset, ← hEq]; simp
  let S : Set V := {z : V | z ≠ u ∧ z ≠ v}
  let G' : SimpleGraph S := G.induce S
  have hwS : w ∈ S := ⟨huw.ne.symm, hvw.ne.symm⟩
  have hxS : x ∈ S := ⟨hux.ne.symm, hvx.ne.symm⟩
  have hyS : y ∈ S := ⟨huy.ne.symm, hvy.ne.symm⟩
  have hG'_conn : G'.Connected := by
    have : Nonempty S := ⟨⟨w, hwS⟩⟩
    have hwx' : G'.Adj ⟨w, hwS⟩ ⟨x, hxS⟩ := hwx
    have hwy' : G'.Adj ⟨w, hwS⟩ ⟨y, hyS⟩ := hwy
    have hto_w : ∀ z : S, G'.Reachable z ⟨w, hwS⟩ := by
      intro z
      obtain ⟨p⟩ := hConn z.val u
      have hwalk : ∀ {a b : V} (q : G.Walk a b), (ha : a ∈ S) → (b = u ∨ b = v) →
          G'.Reachable ⟨a, ha⟩ ⟨w, hwS⟩ := by
        intro a b q
        induction q with
        | nil => intro ha hb; exact False.elim (hb.elim ha.1 ha.2)
        | @cons a c b hac rest ihq =>
          intro ha hb
          by_cases hcS : c ∈ S
          · exact (Adj.reachable (show G'.Adj ⟨a, ha⟩ ⟨c, hcS⟩ from hac)).trans (ihq hcS hb)
          · have hcu : c = u ∨ c = v := by
              by_cases h1 : c = u; exact Or.inl h1
              by_cases h2 : c = v; exact Or.inr h2
              exact absurd ⟨h1, h2⟩ hcS
            have ha_wxy : a = w ∨ a = x ∨ a = y := by
              rcases hcu with rfl | rfl
              · rcases (hNu a).mp hac.symm with h | h | h | h
                exact absurd h ha.2; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)
              · rcases (hNv a).mp hac.symm with h | h | h | h
                exact absurd h ha.1; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)
            rcases ha_wxy with h | h | h
            · exact (Subtype.ext h : (⟨a, ha⟩ : S) = ⟨w, hwS⟩) ▸ SimpleGraph.Reachable.rfl
            · exact (Subtype.ext h : (⟨a, ha⟩ : S) = ⟨x, hxS⟩) ▸ hwx'.symm.reachable
            · exact (Subtype.ext h : (⟨a, ha⟩ : S) = ⟨y, hyS⟩) ▸ hwy'.symm.reachable
      exact hwalk p z.property (Or.inl rfl)
    exact ⟨fun a b => (hto_w a).trans (hto_w b).symm⟩
  have hG'_deg : ∀ z : S, G'.degree z ≤ 5 := by
    intro z
    have hle := degree_induce_add_le G G' z ∅ ∅ (by simp) (by intro y hy hnot; exact absurd hy hnot)
    simp only [Finset.card_empty] at hle; have := hMax z.val; omega
  have hcardS : Fintype.card S + 2 = Fintype.card V := card_subtype_ne2 huv.ne
  have hG'_not_exc : ¬ IsExc5 G' := by
    by_cases h5 : Fintype.card S = 5
    · have hdeg3 : ∀ (t : S), G.Adj u t.val → G.Adj v t.val → G'.degree t ≤ 3 := by
        intro t hut hvt
        have hle := degree_induce_add_le G G' t {u, v} ∅
          (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl
              · exact ⟨hut.symm, fun h => h.1 rfl⟩
              · exact ⟨hvt.symm, fun h => h.2 rfl⟩)
          (by intro z hz hnot; exact absurd hz hnot)
        rw [Finset.card_pair huv.ne, Finset.card_empty] at hle; have := hMax t.val; omega
      exact not_isExc5_of_three_deg_le_3 G' h5
        (show (⟨w, hwS⟩ : S) ≠ ⟨x, hxS⟩ from fun h => hwx_ne (congrArg Subtype.val h))
        (show (⟨w, hwS⟩ : S) ≠ ⟨y, hyS⟩ from fun h => hwy_ne (congrArg Subtype.val h))
        (show (⟨x, hxS⟩ : S) ≠ ⟨y, hyS⟩ from fun h => hxy_ne (congrArg Subtype.val h))
        (hdeg3 ⟨w, hwS⟩ huw hvw) (hdeg3 ⟨x, hxS⟩ hux hvx) (hdeg3 ⟨y, hyS⟩ huy hvy)
    · exact not_isExc5_of_card_ne G' (by omega) h5
  obtain ⟨L', hL'_dec, hL'_len⟩ := isFloorGood_of_isFloorOrExc (ih S G' (by omega) hG'_conn hG'_deg) hG'_not_exc
  -- Lift `L'` into `addEdges G ∅`!
  obtain ⟨M, hM_len, hM_pd, hM_edge, hM_supp, _⟩ :=
    lift_induced_decomp (Gplus := addEdges G ∅) (fun _ _ h => le_addEdges G ∅ h) hL'_dec
  have hM_union : edgeUnion M = {e ∈ G.edgeSet | ∀ z ∈ e, z ∈ S} := by
    rw [hM_edge]; ext e
    induction e using Sym2.ind with | _ a b =>
    simp only [Set.mem_image, SimpleGraph.mem_edgeSet, Set.mem_setOf_eq]
    constructor
    · rintro ⟨e', he', heq⟩
      induction e' using Sym2.ind with | _ x y =>
      simp only [Sym2.map_pair_eq] at heq
      rw [SimpleGraph.mem_edgeSet] at he'
      have hG : s(a, b) ∈ G.edgeSet := heq ▸ (show s(x.val, y.val) ∈ G.edgeSet from he')
      exact ⟨hG, fun z hz => by rw [← heq, Sym2.mem_iff] at hz; rcases hz with rfl | rfl; exact x.property; exact y.property⟩
    · rintro ⟨hG, hall⟩
      exact ⟨s(⟨a, hall a (Sym2.mem_mk_left _ _)⟩, ⟨b, hall b (Sym2.mem_mk_right _ _)⟩), hG, rfl⟩
  have hnot_M : ∀ e, (u ∈ e ∨ v ∈ e) → e ∉ edgeUnion M := by
    intro e huv_e hm; rw [hM_union] at hm
    rcases huv_e with h | h; exact (hm.2 u h).1 rfl; exact (hm.2 v h).2 rfl
  -- Key property of `w` in `M`: every edge of `M` incident to `w` is `s(w, x)` or `s(w, y)`!
  have hw_edges_M : ∀ e ∈ edgeUnion M, w ∈ e → e = s(w, x) ∨ e = s(w, y) := by
    intro e hm hwe
    rw [hM_union] at hm
    induction e using Sym2.ind with | _ a b =>
    simp only [Sym2.mem_iff] at hwe
    rcases hwe with rfl | rfl
    · rcases (hNw b).mp hm.1 with rfl | rfl | rfl | rfl
      · exact absurd rfl (hm.2 _ (Sym2.mem_mk_right _ _)).1
      · exact absurd rfl (hm.2 _ (Sym2.mem_mk_right _ _)).2
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rcases (hNw a).mp hm.1.symm with rfl | rfl | rfl | rfl
      · exact absurd rfl (hm.2 _ (Sym2.mem_mk_left _ _)).1
      · exact absurd rfl (hm.2 _ (Sym2.mem_mk_left _ _)).2
      · exact Or.inl Sym2.eq_swap
      · exact Or.inr Sym2.eq_swap
  have hxy_in_M : s(x, y) ∈ edgeUnion M := by
    rw [hM_union]; refine ⟨hxy, fun z hz => (Sym2.mem_iff.mp hz).elim (fun h => h ▸ hxS) (fun h => h ▸ hyS)⟩
  have hwx_in_M : s(w, x) ∈ edgeUnion M := by
    rw [hM_union]; refine ⟨hwx, fun z hz => (Sym2.mem_iff.mp hz).elim (fun h => h ▸ hwS) (fun h => h ▸ hxS)⟩
  have hwy_in_M : s(w, y) ∈ edgeUnion M := by
    rw [hM_union]; refine ⟨hwy, fun z hz => (Sym2.mem_iff.mp hz).elim (fun h => h ▸ hwS) (fun h => h ▸ hyS)⟩
  -- Extract path `P ∈ M` containing `s(x, y)`!
  obtain ⟨P, M_rest, hxy_P, hP_mem, hrest_mem, hM_eq_len, hrest_pd, hP_disj, hM_eq⟩ :=
    extract_piece_with_edge M hM_pd hxy_in_M
  -- Branch 1: neither `s(w, x)` nor `s(w, y)` lies in `P`!
  by_cases hwx_or_wy : s(w, x) ∈ P.walk.toSubgraph.edgeSet ∨ s(w, y) ∈ P.walk.toSubgraph.edgeSet
  · -- Branch 2: WLOG `s(w, x) ∈ P` (symmetric in `x ↔ y`)!
    suffices hsym : ∀ (a b : V), G.Adj u a → G.Adj u b → G.Adj v a → G.Adj v b →
        G.Adj w a → G.Adj w b → G.Adj a b →
        (∀ e ∈ edgeUnion M, w ∈ e → e = s(w, a) ∨ e = s(w, b)) →
        s(a, b) ∈ P.walk.toSubgraph.edgeSet → s(w, a) ∈ P.walk.toSubgraph.edgeSet →
        s(w, b) ∈ edgeUnion M →
        (∀ e, e ∈ G.edgeSet ∧ (u ∈ e ∨ v ∈ e) ↔
          e = s(u, v) ∨ e = s(u, w) ∨ e = s(u, a) ∨ e = s(u, b) ∨
          e = s(v, w) ∨ e = s(v, a) ∨ e = s(v, b)) →
        IsFloorGood G by
      have hinc_iff : ∀ e, e ∈ G.edgeSet ∧ (u ∈ e ∨ v ∈ e) ↔
          e = s(u, v) ∨ e = s(u, w) ∨ e = s(u, x) ∨ e = s(u, y) ∨
          e = s(v, w) ∨ e = s(v, x) ∨ e = s(v, y) := fun e => by
        have := congrArg (e ∈ ·) hinc
        exact iff_of_eq (by simpa only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff] using this)
      rcases hwx_or_wy with hwxP | hwyP
      · exact hsym x y hux huy hvx hvy hwx hwy hxy hw_edges_M hxy_P hwxP hwy_in_M hinc_iff
      · exact hsym y x huy hux hvy hvx hwy hwx hxy.symm
          (fun e hm hwe => (hw_edges_M e hm hwe).symm)
          (Sym2.eq_swap ▸ hxy_P) hwyP hwx_in_M
          (fun e => by rw [hinc_iff e]; exact ⟨by rintro (h | h | h | h | h | h | h) <;> simp [h],
                                                by rintro (h | h | h | h | h | h | h) <;> simp [h]⟩)
    intro a b hua hub hva hvb hwa hwb hab hw_ed hab_P hwa_P hwb_M hinc_ab
    -- Show `s(w, b) ∉ P` (otherwise `P` contains triangle `{s(w, a), s(w, b), s(a, b)}`!)
    have hwb_not_P : s(w, b) ∉ P.walk.toSubgraph.edgeSet := by
      intro hwbP
      obtain ⟨c₁, c₂, p₁, _, p₂, hor, _, _, _, hdisj12, _, _, _, hed_eq, _⟩ :=
        split_walk_at_edge P.walk P.isPath hwa_P
      have hp₁n : c₂ ∉ p₁.support := fun h => hdisj12 h (Walk.start_mem_support p₂)
      have hp₂n : c₁ ∉ p₂.support := fun h => hdisj12 (Walk.end_mem_support p₁) h
      have hwb_12 : s(w, b) ∈ p₁.toSubgraph.edgeSet ∨ s(w, b) ∈ p₂.toSubgraph.edgeSet := by
        rw [hed_eq] at hwbP
        rcases hwbP with hEq | h1 | h2
        · exfalso
          simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hEq
          rcases hEq with ⟨_, h⟩ | ⟨h, _⟩
          · exact hab.ne.symm h
          · exact hwa.ne h
        · exact Or.inl h1
        · exact Or.inr h2
      have hab_12 : s(a, b) ∈ p₁.toSubgraph.edgeSet ∨ s(a, b) ∈ p₂.toSubgraph.edgeSet := by
        rw [hed_eq] at hab_P
        rcases hab_P with hEq | h1 | h2
        · exfalso
          simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hEq
          rcases hEq with ⟨h, _⟩ | ⟨_, h⟩
          · exact hwa.ne.symm h
          · exact hwb.ne.symm h
        · exact Or.inl h1
        · exact Or.inr h2
      rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hwb_p1 : s(c₁, b) ∈ p₁.toSubgraph.edgeSet := hwb_12.resolve_right (fun h =>
          hp₂n (fst_mem_supp_of_edge p₂ h))
        have hb_p1 : b ∈ p₁.support := snd_mem_supp_of_edge p₁ hwb_p1
        rcases hab_12 with h1 | h2
        · exact hp₁n (fst_mem_supp_of_edge p₁ h1)
        · exact hdisj12 hb_p1 (snd_mem_supp_of_edge p₂ h2)
      · have hwb_p2 : s(c₂, b) ∈ p₂.toSubgraph.edgeSet := hwb_12.resolve_left (fun h =>
          hp₁n (fst_mem_supp_of_edge p₁ h))
        have hb_p2 : b ∈ p₂.support := snd_mem_supp_of_edge p₂ hwb_p2
        rcases hab_12 with h1 | h2
        · exact hdisj12 (snd_mem_supp_of_edge p₁ h1) hb_p2
        · exact hp₂n (fst_mem_supp_of_edge p₂ h2)
    -- Therefore `s(w, b) ∈ edgeUnion M_rest`!
    have hwb_rest : s(w, b) ∈ edgeUnion M_rest := by
      rw [hM_eq] at hwb_M; exact hwb_M.resolve_left hwb_not_P
    -- Extract `R ∈ M_rest` containing `s(w, b)`!
    obtain ⟨R, M_rem, hwb_R, hR_mem, hrem_mem, hrest_len, hrem_pd, hR_disj, hrest_eq⟩ :=
      extract_piece_with_edge M_rest hrest_pd hwb_rest
    -- Decompose `P` at `w`: `w` can ONLY be an endpoint of `P` (since `s(w, b) ∉ P`)!
    have hw_P : w ∈ P.walk.support := fst_mem_supp_of_edge P.walk hwa_P
    have hP_end : ∃ (t : V) (P_a : (addEdges G ∅).Walk a t),
        P_a.IsPath ∧ w ∉ P_a.support ∧ (∀ z ∈ P_a.support, z ∈ S) ∧
        P.walk.toSubgraph.edgeSet = insert s(w, a) P_a.toSubgraph.edgeSet := by
      rcases decompose_path_at_vertex P w hw_P with
        ⟨c, t, hc, rest, hrest_p, hw_nr, hsub_r, hed⟩ |
        ⟨c₁, c₂, hc₁, hc₂, _, _, _, _, hcne, _, _, _, _, _, hed⟩
      · have hwc_M : s(w, c) ∈ edgeUnion M := by
          rw [hM_eq]; left; rw [hed]; exact Set.mem_insert _ _
        rcases hw_ed s(w, c) hwc_M (Sym2.mem_mk_left _ _) with hEq | hEq
        · have hca : c = a := by
            simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hEq
            rcases hEq with ⟨_, h⟩ | ⟨h, _⟩; exact h; exact absurd h hwa.ne
          subst hca
          exact ⟨t, rest, hrest_p, hw_nr, fun z hz => hM_supp P hP_mem z (hsub_r z hz), hed⟩
        · exact absurd (hed ▸ Set.mem_insert _ _ : s(w, c) ∈ P.walk.toSubgraph.edgeSet) (hEq ▸ hwb_not_P)
      · exfalso
        have he1 : s(c₁, w) ∈ edgeUnion M := by
          rw [hM_eq]; left; rw [hed]; exact Or.inl (Or.inl rfl)
        have he2 : s(w, c₂) ∈ edgeUnion M := by
          rw [hM_eq]; left; rw [hed]; exact Or.inl (Or.inr rfl)
        have hc1_ab : c₁ = a ∨ c₁ = b := by
          rcases hw_ed _ he1 (Sym2.mem_mk_right _ _) with h | h <;>
          · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
            rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact absurd h1 hc₁.ne
            · first | exact Or.inl h1 | exact Or.inr h1
        have hc2_ab : c₂ = a ∨ c₂ = b := by
          rcases hw_ed _ he2 (Sym2.mem_mk_left _ _) with h | h <;>
          · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
            rcases h with ⟨_, h2⟩ | ⟨_, h2⟩
            · first | exact Or.inl h2 | exact Or.inr h2
            · exact absurd h2.symm hc₂.ne
        rcases hc1_ab with rfl | rfl <;> rcases hc2_ab with rfl | rfl
        · exact hcne rfl
        · exact hwb_not_P (hed ▸ Or.inl (Or.inr rfl))
        · exact hwb_not_P (Sym2.eq_swap ▸ (hed ▸ Or.inl (Or.inl rfl)))
        · exact hcne rfl
    obtain ⟨t, P_a, hPa_path, hw_nPa, hPa_S, hP_ed⟩ := hP_end
    -- Since `s(a, b) ∈ P` and `s(a, b) ≠ s(w, a)`, `s(a, b) ∈ P_a`!
    have hab_Pa : s(a, b) ∈ P_a.toSubgraph.edgeSet := by
      rw [hP_ed] at hab_P
      rcases hab_P with hEq | h
      · exfalso
        simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hEq
        rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hwa.ne.symm h1
        · exact hwb.ne.symm h2
      · exact h
    -- Apply `first_edge_of_path_at_start` to `P_a`!
    obtain ⟨_, P_b, _, hPb_path, ha_nPb, _, hPa_ed, hPb_sub⟩ :=
      first_edge_of_path_at_start P_a hPa_path hab_Pa
    have hw_nPb : w ∉ P_b.support := fun h => hw_nPa (hPb_sub w h)
    have hPb_S : ∀ z ∈ P_b.support, z ∈ S := fun z hz => hPa_S z (hPb_sub z hz)
    -- Decompose `R` at `w`: `w` can ONLY be an endpoint of `R` (since `s(w, a) ∈ P`, so `s(w, a) ∉ R`!)
    have hwa_not_R : s(w, a) ∉ R.walk.toSubgraph.edgeSet := fun h =>
      Set.disjoint_left.mp hP_disj hwa_P (by rw [hrest_eq]; exact Or.inl h)
    have hw_R : w ∈ R.walk.support := fst_mem_supp_of_edge R.walk hwb_R
    have hR_end : ∃ (s : V) (R_b : (addEdges G ∅).Walk b s),
        R_b.IsPath ∧ w ∉ R_b.support ∧ (∀ z ∈ R_b.support, z ∈ S) ∧
        R.walk.toSubgraph.edgeSet = insert s(w, b) R_b.toSubgraph.edgeSet := by
      rcases decompose_path_at_vertex R w hw_R with
        ⟨c, s, hc, rest, hrest_p, hw_nr, hsub_r, hed⟩ |
        ⟨c₁, c₂, hc₁, hc₂, _, _, _, _, hcne, _, _, _, _, _, hed⟩
      · have hwc_M : s(w, c) ∈ edgeUnion M := by
          rw [hM_eq, hrest_eq]; right; left; rw [hed]; exact Set.mem_insert _ _
        rcases hw_ed s(w, c) hwc_M (Sym2.mem_mk_left _ _) with hEq | hEq
        · exact absurd (hed ▸ Set.mem_insert _ _ : s(w, c) ∈ R.walk.toSubgraph.edgeSet) (hEq ▸ hwa_not_R)
        · have hcb : c = b := by
            simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hEq
            rcases hEq with ⟨_, h⟩ | ⟨h, _⟩; exact h; exact absurd h hwb.ne
          subst hcb
          exact ⟨s, rest, hrest_p, hw_nr, fun z hz => hM_supp R (hrest_mem R hR_mem) z (hsub_r z hz), hed⟩
      · exfalso
        have he1 : s(c₁, w) ∈ edgeUnion M := by
          rw [hM_eq, hrest_eq]; right; left; rw [hed]; exact Or.inl (Or.inl rfl)
        have he2 : s(w, c₂) ∈ edgeUnion M := by
          rw [hM_eq, hrest_eq]; right; left; rw [hed]; exact Or.inl (Or.inr rfl)
        have hc1_ab : c₁ = a ∨ c₁ = b := by
          rcases hw_ed _ he1 (Sym2.mem_mk_right _ _) with h | h <;>
          · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
            rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact absurd h1 hc₁.ne
            · first | exact Or.inl h1 | exact Or.inr h1
        have hc2_ab : c₂ = a ∨ c₂ = b := by
          rcases hw_ed _ he2 (Sym2.mem_mk_left _ _) with h | h <;>
          · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
            rcases h with ⟨_, h2⟩ | ⟨_, h2⟩
            · first | exact Or.inl h2 | exact Or.inr h2
            · exact absurd h2.symm hc₂.ne
        rcases hc1_ab with rfl | rfl <;> rcases hc2_ab with rfl | rfl
        · exact hcne rfl
        · exact hwa_not_R (Sym2.eq_swap ▸ (hed ▸ Or.inl (Or.inl rfl)))
        · exact hwa_not_R (hed ▸ Or.inl (Or.inr rfl))
        · exact hcne rfl
    obtain ⟨s, R_b, hRb_path, hw_nRb, hRb_S, hR_ed⟩ := hR_end
    -- Build 3 new paths in `Gplus := addEdges G ∅`:
    -- `R' = (u - w - b) + R_b`, `A = (w - v - u - a - b) + P_b`, `B = w - a - v - b - u`!
    let G0 := addEdges G ∅
    let tailR : G0.Walk u b := walk2 (le_addEdges G ∅ huw) (le_addEdges G ∅ hwb)
    let R' : PathPiece G0 := splice_single_at_v tailR R_b
      (walk2_isPath _ _ hub.ne) hRb_path
      (by intro z hz hzb hzr
          simp only [tailR, walk2, Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl
          · exact (hRb_S _ hzr).1 rfl
          · exact hw_nRb hzr
          · exact absurd rfl hzb)
      (fun hEq => (hRb_S s (Walk.end_mem_support R_b)).1 hEq.symm)
    have hR'_ed : R'.walk.toSubgraph.edgeSet = {s(u, w), s(w, b)} ∪ R_b.toSubgraph.edgeSet := by
      rw [splice_single_at_v_edgeSet, walk2_edgeSet]
    let tailA : G0.Walk w b :=
      walk4 (le_addEdges G ∅ hvw.symm) (le_addEdges G ∅ huv.symm)
        (le_addEdges G ∅ hua) (le_addEdges G ∅ hab)
    let A : PathPiece G0 := splice_single_at_v tailA P_b
      (walk4_isPath _ _ _ _ huw.ne.symm hwa.ne hwb.ne hva.ne hvb.ne hub.ne) hPb_path
      (by intro z hz hzb hzp
          simp only [tailA, walk4, walk3, walk2, Walk.support_cons, Walk.support_nil,
            List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl | rfl | rfl
          · exact hw_nPb hzp
          · exact (hPb_S _ hzp).2 rfl
          · exact (hPb_S _ hzp).1 rfl
          · exact ha_nPb hzp
          · exact absurd rfl hzb)
      (fun hEq => hw_nPb (hEq ▸ Walk.end_mem_support P_b))
    have hA_ed : A.walk.toSubgraph.edgeSet = {s(w, v), s(v, u), s(u, a), s(a, b)} ∪ P_b.toSubgraph.edgeSet := by
      rw [splice_single_at_v_edgeSet, walk4_edgeSet]
    let wB : G0.Walk w u :=
      walk4 (le_addEdges G ∅ hwa) (le_addEdges G ∅ hva.symm)
        (le_addEdges G ∅ hvb) (le_addEdges G ∅ hub.symm)
    let B : PathPiece G0 := ⟨w, u, wB,
      walk4_isPath _ _ _ _ hvw.ne.symm hwb.ne huw.ne.symm hab.ne hua.ne.symm huv.ne.symm, huw.ne.symm⟩
    have hB_ed : B.walk.toSubgraph.edgeSet = {s(w, a), s(a, v), s(v, b), s(b, u)} := walk4_edgeSet _ _ _ _
    -- Check pairwise edge-disjointness of `[B, A, R'] ++ M_rem`!
    have hP_rem : Disjoint P_b.toSubgraph.edgeSet (edgeUnion M_rem) := by
      refine hP_disj.mono ?_ (by rw [hrest_eq]; exact Set.subset_union_right)
      rw [hP_ed, hPa_ed]; intro e he; exact Or.inr (Or.inr he)
    have hR_rem : Disjoint R_b.toSubgraph.edgeSet (edgeUnion M_rem) := by
      refine hR_disj.mono ?_ le_rfl
      rw [hR_ed]; exact Set.subset_insert _ _
    have hPR_disj : Disjoint P_b.toSubgraph.edgeSet R_b.toSubgraph.edgeSet := by
      refine hP_disj.mono ?_ (by rw [hrest_eq, hR_ed]; intro e he; exact Or.inl (Or.inr he))
      rw [hP_ed, hPa_ed]; intro e he; exact Or.inr (Or.inr he)
    have hnot_rem_wa : s(w, a) ∉ edgeUnion M_rem := fun h =>
      Set.disjoint_left.mp hP_disj hwa_P (by rw [hrest_eq]; exact Or.inr h)
    have hnot_rem_wb : s(w, b) ∉ edgeUnion M_rem := fun h =>
      Set.disjoint_left.mp hR_disj hwb_R h
    have hnot_rem_ab : s(a, b) ∉ edgeUnion M_rem := fun h =>
      Set.disjoint_left.mp hP_disj hab_P (by rw [hrest_eq]; exact Or.inr h)
    have hnot_Pb_wa : s(w, a) ∉ P_b.toSubgraph.edgeSet := fun h => hw_nPb (fst_mem_supp_of_edge P_b h)
    have hnot_Pb_wb : s(w, b) ∉ P_b.toSubgraph.edgeSet := fun h => hw_nPb (fst_mem_supp_of_edge P_b h)
    have hnot_Pb_ab : s(a, b) ∉ P_b.toSubgraph.edgeSet := fun h => ha_nPb (fst_mem_supp_of_edge P_b h)
    have hnot_Rb_wa : s(w, a) ∉ R_b.toSubgraph.edgeSet := fun h => hw_nRb (fst_mem_supp_of_edge R_b h)
    have hnot_Rb_wb : s(w, b) ∉ R_b.toSubgraph.edgeSet := fun h => hw_nRb (fst_mem_supp_of_edge R_b h)
    have hnot_Rb_ab : s(a, b) ∉ R_b.toSubgraph.edgeSet := fun h =>
      Set.disjoint_left.mp hP_disj hab_P (by rw [hrest_eq, hR_ed]; exact Or.inl (Or.inr h))
    have hnot_uv_sub : ∀ e, (u ∈ e ∨ v ∈ e) →
        e ∉ P_b.toSubgraph.edgeSet ∧ e ∉ R_b.toSubgraph.edgeSet ∧ e ∉ edgeUnion M_rem := by
      intro e he
      refine ⟨fun h => hnot_M e he (by rw [hM_eq, hP_ed, hPa_ed]; exact Or.inl (Or.inr (Or.inr h))),
              fun h => hnot_M e he (by rw [hM_eq, hrest_eq, hR_ed]; exact Or.inr (Or.inl (Or.inr h))),
              fun h => hnot_M e he (by rw [hM_eq, hrest_eq]; exact Or.inr (Or.inr h))⟩
    have hR'_rem : Disjoint R'.walk.toSubgraph.edgeSet (edgeUnion M_rem) := by
      rw [hR'_ed, Set.disjoint_left]; intro e h1 h2
      rcases h1 with (rfl | rfl) | h1
      · exact (hnot_uv_sub _ (Or.inl (Sym2.mem_mk_left _ _))).2.2 h2
      · exact hnot_rem_wb h2
      · exact Set.disjoint_left.mp hR_rem h1 h2
    have hA_R'rem : Disjoint A.walk.toSubgraph.edgeSet (edgeUnion (R' :: M_rem)) := by
      rw [edgeUnion_cons, hA_ed, hR'_ed, Set.disjoint_left]; intro e h1 h2
      rcases h1 with (rfl | rfl | rfl | rfl) | h1
      · simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at h2; rcases h2 with ((h | h) | h2) | h2
        · exact hvw.ne.symm (by
            simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
            rcases h with ⟨h1', h2'⟩ | ⟨h1', h2'⟩; exact absurd h1'.symm huw.ne; exact absurd h2' huv.ne.symm)
        · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
          rcases h with ⟨_, h2'⟩ | ⟨h1', _⟩; exact hvb.ne h2'; exact hwb.ne h1'
        · exact (hnot_uv_sub _ (Or.inr (Sym2.mem_mk_right _ _))).2.1 h2
        · exact (hnot_uv_sub _ (Or.inr (Sym2.mem_mk_right _ _))).2.2 h2
      · simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at h2; rcases h2 with ((h | h) | h2) | h2
        · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
          rcases h with ⟨h1', _⟩ | ⟨h1', _⟩; exact huv.ne.symm h1'; exact hvw.ne h1'
        · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
          rcases h with ⟨h1', _⟩ | ⟨h1', _⟩; exact hvw.ne h1'; exact hvb.ne h1'
        · exact (hnot_uv_sub _ (Or.inl (Sym2.mem_mk_right _ _))).2.1 h2
        · exact (hnot_uv_sub _ (Or.inl (Sym2.mem_mk_right _ _))).2.2 h2
      · simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at h2; rcases h2 with ((h | h) | h2) | h2
        · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
          rcases h with ⟨_, h2'⟩ | ⟨h1', _⟩; exact hwa.ne.symm h2'; exact huw.ne h1'
        · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
          rcases h with ⟨h1', _⟩ | ⟨h1', _⟩; exact huw.ne h1'; exact hub.ne h1'
        · exact (hnot_uv_sub _ (Or.inl (Sym2.mem_mk_left _ _))).2.1 h2
        · exact (hnot_uv_sub _ (Or.inl (Sym2.mem_mk_left _ _))).2.2 h2
      · simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at h2; rcases h2 with ((h | h) | h2) | h2
        · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
          rcases h with ⟨h1', _⟩ | ⟨h1', _⟩; exact hua.ne.symm h1'; exact hwa.ne.symm h1'
        · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
          rcases h with ⟨h1', _⟩ | ⟨_, h2'⟩; exact hwa.ne.symm h1'; exact hwb.ne.symm h2'
        · exact hnot_Rb_ab h2
        · exact hnot_rem_ab h2
      · rcases h2 with ((rfl | rfl) | h2) | h2
        · exact (hnot_uv_sub _ (Or.inl (Sym2.mem_mk_left _ _))).1 h1
        · exact hnot_Pb_wb h1
        · exact Set.disjoint_left.mp hPR_disj h1 h2
        · exact Set.disjoint_left.mp hP_rem h1 h2
    have hB_AR'rem : Disjoint B.walk.toSubgraph.edgeSet (edgeUnion (A :: R' :: M_rem)) := by
      rw [edgeUnion_cons, edgeUnion_cons, hB_ed, hA_ed, hR'_ed, Set.disjoint_left]; intro e h1 h2
      have hB_e : e = s(w, a) ∨ e = s(a, v) ∨ e = s(v, b) ∨ e = s(b, u) := by
        simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using h1
      rcases h2 with (hA | hPb) | (hR | hRb) | hrem
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hA
        rcases hB_e with rfl | rfl | rfl | rfl <;> rcases hA with h | h | h | h <;>
        · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
          rcases h with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
          all_goals first
            | exact huv.ne h1' | exact huv.ne.symm h1' | exact huv.ne h2' | exact huv.ne.symm h2'
            | exact huw.ne h1' | exact huw.ne.symm h1' | exact huw.ne h2' | exact huw.ne.symm h2'
            | exact hvw.ne h1' | exact hvw.ne.symm h1' | exact hvw.ne h2' | exact hvw.ne.symm h2'
            | exact hua.ne h1' | exact hua.ne.symm h1' | exact hua.ne h2' | exact hua.ne.symm h2'
            | exact hub.ne h1' | exact hub.ne.symm h1' | exact hub.ne h2' | exact hub.ne.symm h2'
            | exact hva.ne h1' | exact hva.ne.symm h1' | exact hva.ne h2' | exact hva.ne.symm h2'
            | exact hvb.ne h1' | exact hvb.ne.symm h1' | exact hvb.ne h2' | exact hvb.ne.symm h2'
            | exact hwa.ne h1' | exact hwa.ne.symm h1' | exact hwa.ne h2' | exact hwa.ne.symm h2'
            | exact hwb.ne h1' | exact hwb.ne.symm h1' | exact hwb.ne h2' | exact hwb.ne.symm h2'
            | exact hab.ne h1' | exact hab.ne.symm h1' | exact hab.ne h2' | exact hab.ne.symm h2'
      · rcases hB_e with rfl | rfl | rfl | rfl
        · exact hnot_Pb_wa hPb
        · exact (hnot_uv_sub _ (Or.inr (Sym2.mem_mk_right _ _))).1 hPb
        · exact (hnot_uv_sub _ (Or.inr (Sym2.mem_mk_left _ _))).1 hPb
        · exact (hnot_uv_sub _ (Or.inl (Sym2.mem_mk_right _ _))).1 hPb
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hR
        rcases hB_e with rfl | rfl | rfl | rfl <;> rcases hR with h | h <;>
        · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
          rcases h with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
          all_goals first
            | exact huv.ne h1' | exact huv.ne.symm h1' | exact huv.ne h2' | exact huv.ne.symm h2'
            | exact huw.ne h1' | exact huw.ne.symm h1' | exact huw.ne h2' | exact huw.ne.symm h2'
            | exact hvw.ne h1' | exact hvw.ne.symm h1' | exact hvw.ne h2' | exact hvw.ne.symm h2'
            | exact hua.ne h1' | exact hua.ne.symm h1' | exact hua.ne h2' | exact hua.ne.symm h2'
            | exact hub.ne h1' | exact hub.ne.symm h1' | exact hub.ne h2' | exact hub.ne.symm h2'
            | exact hva.ne h1' | exact hva.ne.symm h1' | exact hva.ne h2' | exact hva.ne.symm h2'
            | exact hvb.ne h1' | exact hvb.ne.symm h1' | exact hvb.ne h2' | exact hvb.ne.symm h2'
            | exact hwa.ne h1' | exact hwa.ne.symm h1' | exact hwa.ne h2' | exact hwa.ne.symm h2'
            | exact hwb.ne h1' | exact hwb.ne.symm h1' | exact hwb.ne h2' | exact hwb.ne.symm h2'
            | exact hab.ne h1' | exact hab.ne.symm h1' | exact hab.ne h2' | exact hab.ne.symm h2'
      · rcases hB_e with rfl | rfl | rfl | rfl
        · exact hnot_Rb_wa hRb
        · exact (hnot_uv_sub _ (Or.inr (Sym2.mem_mk_right _ _))).2.1 hRb
        · exact (hnot_uv_sub _ (Or.inr (Sym2.mem_mk_left _ _))).2.1 hRb
        · exact (hnot_uv_sub _ (Or.inl (Sym2.mem_mk_right _ _))).2.1 hRb
      · rcases hB_e with rfl | rfl | rfl | rfl
        · exact hnot_rem_wa hrem
        · exact (hnot_uv_sub _ (Or.inr (Sym2.mem_mk_right _ _))).2.2 hrem
        · exact (hnot_uv_sub _ (Or.inr (Sym2.mem_mk_left _ _))).2.2 hrem
        · exact (hnot_uv_sub _ (Or.inl (Sym2.mem_mk_right _ _))).2.2 hrem
    have hpd_fin : PairwiseEdgeDisj (B :: A :: R' :: M_rem) :=
      pairwiseEdgeDisj_cons_of_disjoint
        (pairwiseEdgeDisj_cons_of_disjoint
          (pairwiseEdgeDisj_cons_of_disjoint hrem_pd hR'_rem) hA_R'rem) hB_AR'rem
    have hunion_fin : edgeUnion (B :: A :: R' :: M_rem) = G.edgeSet := by
      rw [edgeUnion_cons, edgeUnion_cons, edgeUnion_cons, hB_ed, hA_ed, hR'_ed]
      ext e
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ((rfl | rfl | rfl | rfl) | ((rfl | rfl | rfl | rfl) | hPb) | ((rfl | rfl) | hRb) | hrem)
        · exact hwa
        · exact hva.symm
        · exact hvb
        · exact hub.symm
        · exact hvw.symm
        · exact huv.symm
        · exact hua
        · exact hab
        · exact ((hM_union ▸ (show e ∈ edgeUnion M by rw [hM_eq, hP_ed, hPa_ed]; exact Or.inl (Or.inr (Or.inr hPb)))) : e ∈ {e ∈ G.edgeSet | ∀ z ∈ e, z ∈ S}).1
        · exact huw
        · exact hwb
        · exact ((hM_union ▸ (show e ∈ edgeUnion M by rw [hM_eq, hrest_eq, hR_ed]; exact Or.inr (Or.inl (Or.inr hRb)))) : e ∈ {e ∈ G.edgeSet | ∀ z ∈ e, z ∈ S}).1
        · exact ((hM_union ▸ (show e ∈ edgeUnion M by rw [hM_eq, hrest_eq]; exact Or.inr (Or.inr hrem))) : e ∈ {e ∈ G.edgeSet | ∀ z ∈ e, z ∈ S}).1
      · intro heG
        by_cases huv_e : u ∈ e ∨ v ∈ e
        · rcases (hinc_ab e).mp ⟨heG, huv_e⟩ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inr (Or.inl (Or.inl (Or.inr (Or.inl Sym2.eq_swap))))
          · exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inl rfl))))
          · exact Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl rfl)))))
          · exact Or.inl (Or.inr (Or.inr (Or.inr Sym2.eq_swap)))
          · exact Or.inr (Or.inl (Or.inl (Or.inl Sym2.eq_swap)))
          · exact Or.inl (Or.inr (Or.inl Sym2.eq_swap))
          · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
        · push Not at huv_e
          have hm : e ∈ edgeUnion M := by
            rw [hM_union]; exact ⟨heG, fun z hz => ⟨fun h => huv_e.1 (h ▸ hz), fun h => huv_e.2 (h ▸ hz)⟩⟩
          rw [hM_eq, hrest_eq, hP_ed, hPa_ed, hR_ed] at hm
          rcases hm with (rfl | rfl | hPb) | (rfl | hRb) | hrem
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr rfl)))))
          · exact Or.inr (Or.inl (Or.inr hPb))
          · exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inr rfl))))
          · exact Or.inr (Or.inr (Or.inl (Or.inr hRb)))
          · exact Or.inr (Or.inr (Or.inr hrem))
    obtain ⟨L, hL_dec, hL_len⟩ := cast_decomp_of_edgeUnion_eq (B :: A :: R' :: M_rem) hpd_fin hunion_fin
    refine ⟨L, hL_dec, ?_⟩
    simp only [List.length_cons] at hL_len
    omega
  · -- Branch 1: neither `s(w, x)` nor `s(w, y)` lies in `P` → `w ∉ P.walk.support`!
    push Not at hwx_or_wy
    have hw_not_P : w ∉ P.walk.support := by
      intro hwP
      obtain ⟨e, heP, hwe⟩ := exists_edge_of_mem_support P hwP
      rcases hw_edges_M e (hM_eq ▸ Or.inl heP) hwe with rfl | rfl
      · exact hwx_or_wy.1 heP
      · exact hwx_or_wy.2 heP
    -- Split `P` at `s(x, y)`! WLOG oriented `x` then `y` (reverse if needed):
    obtain ⟨a, b, p₁, _, p₂, hor, _, hp₁, hp₂, hdisj12, _, _, _, hP_ed, hP_sub⟩ :=
      split_walk_at_edge P.walk P.isPath hxy_P
    have hp₁n : b ∉ p₁.support := fun h => hdisj12 h (Walk.start_mem_support p₂)
    have hp₂n : a ∉ p₂.support := fun h => hdisj12 (Walk.end_mem_support p₁) h
    -- Normalize to `q₁ : Walk s₁ x` (`y, u, v, w ∉ q₁`), `q₂ : Walk y s₂` (`x, u, v, w ∉ q₂`),
    -- `P.walk.toSubgraph.edgeSet = insert s(x, y) (q₁ ∪ q₂)`!
    let G0 := addEdges G ∅
    have hnorm : ∃ (s₁ s₂ : V) (q₁ : G0.Walk s₁ x) (q₂ : G0.Walk y s₂),
        q₁.IsPath ∧ q₂.IsPath ∧ y ∉ q₁.support ∧ x ∉ q₂.support ∧
        w ∉ q₁.support ∧ w ∉ q₂.support ∧
        (∀ z ∈ q₁.support, z ∈ S) ∧ (∀ z ∈ q₂.support, z ∈ S) ∧
        Disjoint q₁.toSubgraph.edgeSet q₂.toSubgraph.edgeSet ∧
        P.walk.toSubgraph.edgeSet = insert s(x, y) (q₁.toSubgraph.edgeSet ∪ q₂.toSubgraph.edgeSet) := by
      have hdisj_e : Disjoint p₁.toSubgraph.edgeSet p₂.toSubgraph.edgeSet := by
        rw [Set.disjoint_left]; intro e h1 h2
        induction e using Sym2.ind with | _ c d =>
        exact hdisj12 (fst_mem_supp_of_edge p₁ h1) (fst_mem_supp_of_edge p₂ h2)
      rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨P.fst, P.snd, p₁, p₂, hp₁, hp₂, hp₁n, hp₂n,
          fun h => hw_not_P ((hP_sub w).mpr (Or.inl h)), fun h => hw_not_P ((hP_sub w).mpr (Or.inr h)),
          fun z hz => hM_supp P hP_mem z ((hP_sub z).mpr (Or.inl hz)),
          fun z hz => hM_supp P hP_mem z ((hP_sub z).mpr (Or.inr hz)),
          hdisj_e, ?_⟩
        exact hP_ed
      · refine ⟨P.snd, P.fst, p₂.reverse, p₁.reverse, hp₂.reverse, hp₁.reverse,
          by simpa [Walk.support_reverse] using hp₂n, by simpa [Walk.support_reverse] using hp₁n,
          fun h => hw_not_P ((hP_sub w).mpr (Or.inr (by simpa [Walk.support_reverse] using h))),
          fun h => hw_not_P ((hP_sub w).mpr (Or.inl (by simpa [Walk.support_reverse] using h))),
          fun z hz => hM_supp P hP_mem z ((hP_sub z).mpr (Or.inr (by simpa [Walk.support_reverse] using hz))),
          fun z hz => hM_supp P hP_mem z ((hP_sub z).mpr (Or.inl (by simpa [Walk.support_reverse] using hz))),
          by simpa [Walk.edges_reverse] using hdisj_e.symm, ?_⟩
        rw [hP_ed]; ext e
        simp only [Set.mem_union, Set.mem_insert_iff, Walk.mem_edges_toSubgraph, Walk.edges_reverse, List.mem_reverse]
        exact ⟨by rintro (rfl | h1 | h2); exact Or.inl rfl; exact Or.inr (Or.inr h1); exact Or.inr (Or.inl h2),
               by rintro (rfl | h2 | h1); exact Or.inl rfl; exact Or.inr (Or.inr h2); exact Or.inr (Or.inl h1)⟩
    obtain ⟨s₁, s₂, q₁, q₂, hq₁, hq₂, hy_n1, hx_n2, hw_n1, hw_n2, hq₁_S, hq₂_S, hq12_disj, hP_ed'⟩ := hnorm
    -- Build `P₁ = q₁ + (x - y - u - v - w)` and `P₂ = (w - u - x - v - y) + q₂`!
    let t₁ : G0.Walk x w :=
      walk4 (le_addEdges G ∅ hxy) (le_addEdges G ∅ huy.symm)
        (le_addEdges G ∅ huv) (le_addEdges G ∅ hvw)
    have ht₁_path : t₁.IsPath :=
      walk4_isPath _ _ _ _ hux.ne.symm hvx.ne.symm hwx_ne.symm hvy.ne.symm hwy_ne.symm huw.ne
    have hP1_disj : q₁.support.Disjoint t₁.support.tail := by
      intro z hz1 hzt
      simp only [t₁, walk4, walk3, walk2, Walk.support_cons, Walk.support_nil, List.tail_cons,
        List.mem_cons, List.not_mem_nil, or_false] at hzt
      rcases hzt with rfl | rfl | rfl | rfl
      · exact hy_n1 hz1
      · exact (hq₁_S _ hz1).1 rfl
      · exact (hq₁_S _ hz1).2 rfl
      · exact hw_n1 hz1
    let P₁ : PathPiece G0 :=
      ⟨s₁, w, q₁.append t₁, isPath_append_of_disjoint hq₁ ht₁_path hP1_disj,
       fun hEq => hw_n1 (hEq ▸ Walk.start_mem_support q₁)⟩
    have hP1_ed : P₁.walk.toSubgraph.edgeSet = {s(x, y), s(y, u), s(u, v), s(v, w)} ∪ q₁.toSubgraph.edgeSet := by
      change (q₁.append t₁).toSubgraph.edgeSet = _
      ext e
      simp only [Walk.mem_edges_toSubgraph, Walk.edges_append, List.mem_append, t₁, walk4, walk3, walk2,
        Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false,
        Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨by rintro (h | rfl | rfl | rfl | rfl)
                · exact Or.inr h
                · exact Or.inl (Or.inl rfl)
                · exact Or.inl (Or.inr (Or.inl rfl))
                · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
                · exact Or.inl (Or.inr (Or.inr (Or.inr rfl))),
             by rintro ((rfl | rfl | rfl | rfl) | h)
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr (Or.inl rfl))
                · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
                · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
                · exact Or.inl h⟩
    let t₂ : G0.Walk w y :=
      walk4 (le_addEdges G ∅ huw.symm) (le_addEdges G ∅ hux)
        (le_addEdges G ∅ hvx.symm) (le_addEdges G ∅ hvy)
    let P₂ : PathPiece G0 := splice_single_at_v t₂ q₂
      (walk4_isPath _ _ _ _ hwx_ne hvw.ne.symm hwy_ne huv.ne huy.ne hxy_ne) hq₂
      (by intro z hz hzy hzq
          simp only [t₂, walk4, walk3, walk2, Walk.support_cons, Walk.support_nil,
            List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl | rfl | rfl
          · exact hw_n2 hzq
          · exact (hq₂_S _ hzq).1 rfl
          · exact hx_n2 hzq
          · exact (hq₂_S _ hzq).2 rfl
          · exact absurd rfl hzy)
      (fun hEq => hw_n2 (hEq ▸ Walk.end_mem_support q₂))
    have hP2_ed : P₂.walk.toSubgraph.edgeSet = {s(w, u), s(u, x), s(x, v), s(v, y)} ∪ q₂.toSubgraph.edgeSet := by
      rw [splice_single_at_v_edgeSet, walk4_edgeSet]
    have hnot_uv_q : ∀ e, (u ∈ e ∨ v ∈ e) →
        e ∉ q₁.toSubgraph.edgeSet ∧ e ∉ q₂.toSubgraph.edgeSet ∧ e ∉ edgeUnion M_rest := by
      intro e he
      refine ⟨fun h => hnot_M e he (by rw [hM_eq, hP_ed']; exact Or.inl (Or.inr (Or.inl h))),
              fun h => hnot_M e he (by rw [hM_eq, hP_ed']; exact Or.inl (Or.inr (Or.inr h))),
              fun h => hnot_M e he (by rw [hM_eq]; exact Or.inr h)⟩
    have hP2_rest : Disjoint P₂.walk.toSubgraph.edgeSet (edgeUnion M_rest) := by
      rw [hP2_ed, Set.disjoint_left]; intro e h1 h2
      rcases h1 with (rfl | rfl | rfl | rfl) | h1
      · exact (hnot_uv_q _ (Or.inl (Sym2.mem_mk_right _ _))).2.2 h2
      · exact (hnot_uv_q _ (Or.inl (Sym2.mem_mk_left _ _))).2.2 h2
      · exact (hnot_uv_q _ (Or.inr (Sym2.mem_mk_right _ _))).2.2 h2
      · exact (hnot_uv_q _ (Or.inr (Sym2.mem_mk_left _ _))).2.2 h2
      · exact Set.disjoint_left.mp hP_disj (by rw [hP_ed']; exact Or.inr (Or.inr h1)) h2
    have hP1_P2rest : Disjoint P₁.walk.toSubgraph.edgeSet (edgeUnion (P₂ :: M_rest)) := by
      rw [edgeUnion_cons, hP1_ed, hP2_ed, Set.disjoint_left]; intro e h1 h2
      rcases h1 with (rfl | rfl | rfl | rfl) | h1
      · simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at h2; rcases h2 with ((h | h | h | h) | hq2) | hrest
        · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
          rcases h with ⟨h1', _⟩ | ⟨h1', _⟩; exact hwx_ne.symm h1'; exact hux.ne.symm h1'
        · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
          rcases h with ⟨h1', _⟩ | ⟨_, h2'⟩; exact hux.ne.symm h1'; exact huy.ne.symm h2'
        · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
          rcases h with ⟨_, h2'⟩ | ⟨h1', _⟩; exact hvy.ne.symm h2'; exact hvx.ne.symm h1'
        · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
          rcases h with ⟨h1', _⟩ | ⟨h1', _⟩; exact hvx.ne.symm h1'; exact hxy_ne h1'
        · exact hx_n2 (fst_mem_supp_of_edge q₂ hq2)
        · exact Set.disjoint_left.mp hP_disj hxy_P hrest
      · rcases h2 with (h2a | hq2) | hrest
        · simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at h2a
          rcases h2a with h | h | h | h <;>
          · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
            rcases h with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
            all_goals first
              | exact hwy_ne.symm h1' | exact huy.ne.symm h1' | exact hux.ne h2' | exact hxy_ne.symm h1'
              | exact hvx.ne h2' | exact huv.ne h2' | exact hvy.ne.symm h1' | exact hxy_ne h1'
              | exact hvy.ne h2' | exact huv.ne.symm h2' | exact huw.ne h2' | exact hux.ne.symm h2'
        · exact (hnot_uv_q _ (Or.inl (Sym2.mem_mk_right _ _))).2.1 hq2
        · exact (hnot_uv_q _ (Or.inl (Sym2.mem_mk_right _ _))).2.2 hrest
      · rcases h2 with (h2a | hq2) | hrest
        · simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at h2a
          rcases h2a with h | h | h | h <;>
          · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
            rcases h with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
            all_goals first
              | exact huw.ne h1' | exact hvw.ne.symm h2' | exact hvx.ne.symm h2' | exact hux.ne h1'
              | exact hvy.ne h2' | exact huv.ne h1' | exact huv.ne.symm h1' | exact hux.ne.symm h1'
              | exact hvx.ne h2' | exact hvy.ne.symm h2' | exact huw.ne.symm h2' | exact hvw.ne h2' | exact hux.ne h2' | exact huy.ne h1' | exact huy.ne.symm h1'
        · exact (hnot_uv_q _ (Or.inl (Sym2.mem_mk_left _ _))).2.1 hq2
        · exact (hnot_uv_q _ (Or.inl (Sym2.mem_mk_left _ _))).2.2 hrest
      · rcases h2 with (h2a | hq2) | hrest
        · simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at h2a
          rcases h2a with h | h | h | h <;>
          · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
            rcases h with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
            all_goals first
              | exact hvw.ne h1' | exact huv.ne.symm h1' | exact hwx_ne h2' | exact hwy_ne h2'
              | exact huw.ne.symm h2' | exact hvx.ne h1' | exact hvy.ne h1' | exact huv.ne h1'
              | exact hwx_ne.symm h2' | exact hwy_ne.symm h2'
        · exact (hnot_uv_q _ (Or.inr (Sym2.mem_mk_left _ _))).2.1 hq2
        · exact (hnot_uv_q _ (Or.inr (Sym2.mem_mk_left _ _))).2.2 hrest
      · rcases h2 with ((rfl | rfl | rfl | rfl) | hq2) | hrest
        · exact (hnot_uv_q _ (Or.inl (Sym2.mem_mk_right _ _))).1 h1
        · exact (hnot_uv_q _ (Or.inl (Sym2.mem_mk_left _ _))).1 h1
        · exact (hnot_uv_q _ (Or.inr (Sym2.mem_mk_right _ _))).1 h1
        · exact (hnot_uv_q _ (Or.inr (Sym2.mem_mk_left _ _))).1 h1
        · exact Set.disjoint_left.mp hq12_disj h1 hq2
        · exact Set.disjoint_left.mp hP_disj (by rw [hP_ed']; exact Or.inr (Or.inl h1)) hrest
    have hpd_fin : PairwiseEdgeDisj (P₁ :: P₂ :: M_rest) :=
      pairwiseEdgeDisj_cons_of_disjoint (pairwiseEdgeDisj_cons_of_disjoint hrest_pd hP2_rest) hP1_P2rest
    have hunion_fin : edgeUnion (P₁ :: P₂ :: M_rest) = G.edgeSet := by
      rw [edgeUnion_cons, edgeUnion_cons, hP1_ed, hP2_ed]
      ext e
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro (((rfl | rfl | rfl | rfl) | hq1) | ((rfl | rfl | rfl | rfl) | hq2) | hrest)
        · exact hxy
        · exact huy.symm
        · exact huv
        · exact hvw
        · exact ((hM_union ▸ (show e ∈ edgeUnion M by rw [hM_eq, hP_ed']; exact Or.inl (Or.inr (Or.inl hq1)))) : e ∈ {e ∈ G.edgeSet | ∀ z ∈ e, z ∈ S}).1
        · exact huw.symm
        · exact hux
        · exact hvx.symm
        · exact hvy
        · exact ((hM_union ▸ (show e ∈ edgeUnion M by rw [hM_eq, hP_ed']; exact Or.inl (Or.inr (Or.inr hq2)))) : e ∈ {e ∈ G.edgeSet | ∀ z ∈ e, z ∈ S}).1
        · exact ((hM_union ▸ (show e ∈ edgeUnion M by rw [hM_eq]; exact Or.inr hrest)) : e ∈ {e ∈ G.edgeSet | ∀ z ∈ e, z ∈ S}).1
      · intro heG
        by_cases huv_e : u ∈ e ∨ v ∈ e
        · have he_in : e ∈ ({s(u, v), s(u, w), s(u, x), s(u, y), s(v, w), s(v, x), s(v, y)} : Set (Sym2 V)) := hinc ▸ ⟨heG, huv_e⟩
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he_in
          rcases he_in with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inl rfl))))
          · exact Or.inr (Or.inl (Or.inl (Or.inl Sym2.eq_swap)))
          · exact Or.inr (Or.inl (Or.inl (Or.inr (Or.inl rfl))))
          · exact Or.inl (Or.inl (Or.inr (Or.inl Sym2.eq_swap)))
          · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr rfl))))
          · exact Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))))
          · exact Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr rfl)))))
        · push Not at huv_e
          have hm : e ∈ edgeUnion M := by
            rw [hM_union]; exact ⟨heG, fun z hz => ⟨fun h => huv_e.1 (h ▸ hz), fun h => huv_e.2 (h ▸ hz)⟩⟩
          rw [hM_eq, hP_ed'] at hm
          rcases hm with (rfl | hq1 | hq2) | hrest
          · exact Or.inl (Or.inl (Or.inl rfl))
          · exact Or.inl (Or.inr hq1)
          · exact Or.inr (Or.inl (Or.inr hq2))
          · exact Or.inr (Or.inr hrest)
    obtain ⟨L, hL_dec, hL_len⟩ := cast_decomp_of_edgeUnion_eq (P₁ :: P₂ :: M_rest) hpd_fin hunion_fin
    refine ⟨L, hL_dec, ?_⟩
    simp only [List.length_cons] at hL_len
    omega

/-- `C₅` Subcase A dispatcher: `u, v` of degree 4 with 3 common neighbors `{w, x, y}` (`d(w) ∈ {2, 4}`). -/
private lemma c5_three_common {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hMax : ∀ z, G.degree z ≤ 5) (ih : SmallerFloor (Fintype.card V))
    (hcard6 : 6 ≤ Fintype.card V)
    (u v w x y : V)
    (huv : G.Adj u v) (hdu : G.degree u = 4) (hdv : G.degree v = 4)
    (hdw : G.degree w = 2 ∨ G.degree w = 4)
    (huw : G.Adj u w) (hux : G.Adj u x) (huy : G.Adj u y)
    (hvw : G.Adj v w) (hvx : G.Adj v x) (hvy : G.Adj v y)
    (hwx : w ≠ x) (hwy : w ≠ y) (hxy : x ≠ y) :
    IsFloorGood G := by
  classical
  -- Helper for Subcase A1 (2 non-edges `¬ a~b` and `¬ b~c` among `{w, x, y}`): call `c4_two_fake_connected`!
  have htwo_non : ∀ (a b c : V),
      G.Adj u a → G.Adj u b → G.Adj u c → G.Adj v a → G.Adj v b → G.Adj v c →
      a ≠ b → a ≠ c → b ≠ c → ¬ G.Adj a b → ¬ G.Adj b c → IsFloorGood G := by
    intro a b c hua hub huc hva hvb hvc hab hac hbc hnab hnbc
    have ⟨hNu, hNv, _⟩ := c4_incident_edges G u v a b c b c a huv hdu hdv hua hub huc hvb hvc hva
      hab hac hbc hva.ne.symm hvb.ne.symm hvc.ne.symm hbc hab.symm hac.symm
      hub.ne.symm huc.ne.symm hua.ne.symm
    have hne_ab_bc : s(a, b) ≠ s(b, c) := by
      intro hEq; simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hEq
      rcases hEq with ⟨h, _⟩ | ⟨h, _⟩; exact hab h; exact hac h
    apply c4_two_fake_connected G hMax ih hcard6 u v a b c b c a huv hdu hdv hua hub huc hvb hvc hva
      hab hac hbc hva.ne.symm hvb.ne.symm hvc.ne.symm hbc hab.symm hac.symm
      hub.ne.symm huc.ne.symm hua.ne.symm hnab hnbc hne_ab_bc hac.symm
    let S : Set V := {z : V | z ≠ u ∧ z ≠ v}
    let H := induceAdd G S {s(a, b), s(b, c)}
    have haS : a ∈ S := ⟨hua.ne.symm, hva.ne.symm⟩
    have hbS : b ∈ S := ⟨hub.ne.symm, hvb.ne.symm⟩
    have hcS : c ∈ S := ⟨huc.ne.symm, hvc.ne.symm⟩
    have : Nonempty S := ⟨⟨b, hbS⟩⟩
    have hab' : H.Adj ⟨a, haS⟩ ⟨b, hbS⟩ := ⟨ne_of_apply_ne Subtype.val hab, Or.inr (Or.inl rfl)⟩
    have hbc' : H.Adj ⟨b, hbS⟩ ⟨c, hcS⟩ := ⟨ne_of_apply_ne Subtype.val hbc, Or.inr (Or.inr rfl)⟩
    have hto_b : ∀ z : S, H.Reachable z ⟨b, hbS⟩ := by
      intro z
      obtain ⟨p⟩ := hConn z.val u
      have hwalk : ∀ {p₁ p₂ : V} (q : G.Walk p₁ p₂), (hp₁ : p₁ ∈ S) → (p₂ = u ∨ p₂ = v) →
          H.Reachable ⟨p₁, hp₁⟩ ⟨b, hbS⟩ := by
        intro p₁ p₂ q
        induction q with
        | nil => intro hp₁ hp₂; exact False.elim (hp₂.elim hp₁.1 hp₁.2)
        | @cons p₁ z' p₂ hxz rest ihq =>
          intro hp₁ hp₂
          by_cases hzS : z' ∈ S
          · exact (Adj.reachable (show H.Adj ⟨p₁, hp₁⟩ ⟨z', hzS⟩ from
              ⟨ne_of_apply_ne Subtype.val hxz.ne, Or.inl hxz⟩)).trans (ihq hzS hp₂)
          · have hzu : z' = u ∨ z' = v := by
              by_cases h1 : z' = u; exact Or.inl h1
              by_cases h2 : z' = v; exact Or.inr h2
              exact absurd ⟨h1, h2⟩ hzS
            have hp_abc : p₁ = a ∨ p₁ = b ∨ p₁ = c := by
              rcases hzu with rfl | rfl
              · rcases (hNu p₁).mp hxz.symm with h | h | h | h
                exact absurd h hp₁.2; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)
              · rcases (hNv p₁).mp hxz.symm with h | h | h | h
                exact absurd h hp₁.1; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h); exact Or.inl h
            rcases hp_abc with h | h | h
            · exact (Subtype.ext h : (⟨p₁, hp₁⟩ : S) = ⟨a, haS⟩) ▸ hab'.reachable
            · exact (Subtype.ext h : (⟨p₁, hp₁⟩ : S) = ⟨b, hbS⟩) ▸ SimpleGraph.Reachable.rfl
            · exact (Subtype.ext h : (⟨p₁, hp₁⟩ : S) = ⟨c, hcS⟩) ▸ hbc'.symm.reachable
      exact hwalk p z.property (Or.inl rfl)
    exact ⟨fun p₁ p₂ => (hto_b p₁).trans (hto_b p₂).symm⟩
  by_cases h1 : G.Adj w x <;> by_cases h2 : G.Adj w y <;> by_cases h3 : G.Adj x y
  · exact c5_three_common_triangle G hConn hMax ih hcard6 u v w x y huv hdu hdv hdw huw hux huy hvw hvx hvy h1 h2 h3
  · exact c5_three_common_one_nonedge G hConn hMax ih hcard6 u v x y w huv hdu hdv hux huy huw hvx hvy hvw hxy hwx.symm hwy.symm h3 h1.symm h2.symm
  · exact c5_three_common_one_nonedge G hConn hMax ih hcard6 u v w y x huv hdu hdv huw huy hux hvw hvy hvx hwy hwx hxy.symm h2 h1 h3.symm
  · exact htwo_non x y w hux huy huw hvx hvy hvw hxy hwx.symm hwy.symm h3 (fun h => h2 h.symm)
  · exact c5_three_common_one_nonedge G hConn hMax ih hcard6 u v w x y huv hdu hdv huw hux huy hvw hvx hvy hwx hwy hxy h1 h2 h3
  · exact htwo_non w x y huw hux huy hvw hvx hvy hwx hwy hxy h1 h3
  · exact htwo_non x w y hux huw huy hvx hvw hvy hwx.symm hxy hwy (fun h => h1 h.symm) h2
  · exact htwo_non w x y huw hux huy hvw hvx hvy hwx hwy hxy h1 h3

/-- `C₅` Subcase B1: triangle `uvw` with `d(u) = 4`, `d(v) = 2`, `d(w) ∈ {2, 4}`,
    and `u, w` share no common neighbor other than `v`. -/
private lemma c5_deg2_vertex {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hMax : ∀ z, G.degree z ≤ 5) (ih : SmallerFloor (Fintype.card V))
    (hcard6 : 6 ≤ Fintype.card V)
    (u v w x₁ x₂ : V)
    (huv : G.Adj u v) (huw : G.Adj u w) (hvw : G.Adj v w)
    (hdu : G.degree u = 4) (hdv : G.degree v = 2) (hdw : G.degree w = 2 ∨ G.degree w = 4)
    (hux₁ : G.Adj u x₁) (hux₂ : G.Adj u x₂)
    (hx₁₂ : x₁ ≠ x₂) (hx₁v : x₁ ≠ v) (hx₁w : x₁ ≠ w) (hx₂v : x₂ ≠ v) (hx₂w : x₂ ≠ w)
    (hnwx₁ : ¬ G.Adj w x₁) (hnwx₂ : ¬ G.Adj w x₂) :
    IsFloorGood G := by
  classical
  have hNu : ∀ z : V, G.Adj u z ↔ z = v ∨ z = w ∨ z = x₁ ∨ z = x₂ := by
    have hsub : ({v, w, x₁, x₂} : Finset V) ⊆ G.neighborFinset u := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact (mem_neighborFinset G u _).mpr huv
      · exact (mem_neighborFinset G u _).mpr huw
      · exact (mem_neighborFinset G u _).mpr hux₁
      · exact (mem_neighborFinset G u _).mpr hux₂
    have h4 : ({v, w, x₁, x₂} : Finset V).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hvw.ne, hx₁v.symm, hx₂v.symm]),
          Finset.card_insert_of_notMem (by simp [hx₁w.symm, hx₂w.symm]), Finset.card_pair hx₁₂]
    have hEq := Finset.eq_of_subset_of_card_le hsub (by rw [h4, G.card_neighborFinset_eq_degree, hdu])
    intro z; rw [← mem_neighborFinset, ← hEq]; simp
  have hNv : ∀ z : V, G.Adj v z ↔ z = u ∨ z = w := by
    have hsub : ({u, w} : Finset V) ⊆ G.neighborFinset v := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact (mem_neighborFinset G v _).mpr huv.symm
      · exact (mem_neighborFinset G v _).mpr hvw
    have hEq := Finset.eq_of_subset_of_card_le hsub
      (by rw [Finset.card_pair huw.ne, G.card_neighborFinset_eq_degree, hdv])
    intro z; rw [← mem_neighborFinset, ← hEq]; simp
  have hinc : ∀ e : Sym2 V, (e ∈ G.edgeSet ∧ (u ∈ e ∨ v ∈ e)) ↔
      e = s(u, v) ∨ e = s(u, w) ∨ e = s(u, x₁) ∨ e = s(u, x₂) ∨ e = s(v, w) := by
    intro e
    induction e using Sym2.ind with | _ a b =>
    constructor
    · simp only [SimpleGraph.mem_edgeSet, Sym2.mem_iff]
      rintro ⟨hab, (rfl | rfl) | (rfl | rfl)⟩
      · rcases (hNu b).mp hab with rfl | rfl | rfl | rfl <;> simp
      · rcases (hNu a).mp hab.symm with rfl | rfl | rfl | rfl <;> simp [Sym2.eq_swap]
      · rcases (hNv b).mp hab with rfl | rfl <;> simp [Sym2.eq_swap]
      · rcases (hNv a).mp hab.symm with rfl | rfl <;> simp [Sym2.eq_swap]
    · rintro (h | h | h | h | h) <;> (rw [h]; simp [huv, huw, hux₁, hux₂, hvw])
  -- Contract `uw` into `w` on `S = {z | z ≠ u ∧ z ≠ v}` with fake edges `{s(w, x₁), s(w, x₂)}`!
  let S : Set V := {z : V | z ≠ u ∧ z ≠ v}
  let E : Set (Sym2 V) := {s(w, x₁), s(w, x₂)}
  let G' : SimpleGraph S := induceAdd G S E
  have hwS : w ∈ S := ⟨huw.ne.symm, hvw.ne.symm⟩
  have hx1S : x₁ ∈ S := ⟨hux₁.ne.symm, hx₁v⟩
  have hx2S : x₂ ∈ S := ⟨hux₂.ne.symm, hx₂v⟩
  have hG'_conn : G'.Connected := by
    have : Nonempty S := ⟨⟨w, hwS⟩⟩
    have hwx1' : G'.Adj ⟨w, hwS⟩ ⟨x₁, hx1S⟩ := ⟨ne_of_apply_ne Subtype.val hx₁w.symm, Or.inr (Or.inl rfl)⟩
    have hwx2' : G'.Adj ⟨w, hwS⟩ ⟨x₂, hx2S⟩ := ⟨ne_of_apply_ne Subtype.val hx₂w.symm, Or.inr (Or.inr rfl)⟩
    have hto_w : ∀ z : S, G'.Reachable z ⟨w, hwS⟩ := by
      intro z
      obtain ⟨p⟩ := hConn z.val w
      have hwalk : ∀ {a b : V} (q : G.Walk a b), (ha : a ∈ S) → (b = u ∨ b = v ∨ b = w) →
          G'.Reachable ⟨a, ha⟩ ⟨w, hwS⟩ := by
        intro a b q
        induction q with
        | nil =>
          intro ha hb
          rcases hb with rfl | rfl | rfl
          · exact absurd rfl ha.1
          · exact absurd rfl ha.2
          · exact SimpleGraph.Reachable.rfl
        | @cons a c b hac rest ihq =>
          intro ha hb
          by_cases hcS : c ∈ S
          · exact (Adj.reachable (show G'.Adj ⟨a, ha⟩ ⟨c, hcS⟩ from
              ⟨ne_of_apply_ne Subtype.val hac.ne, Or.inl hac⟩)).trans (ihq hcS hb)
          · have hcu : c = u ∨ c = v := by
              by_cases h1 : c = u; exact Or.inl h1
              by_cases h2 : c = v; exact Or.inr h2
              exact absurd ⟨h1, h2⟩ hcS
            rcases hcu with rfl | rfl
            · rcases (hNu a).mp hac.symm with h | h | h | h
              · exact absurd h ha.2
              · exact (Subtype.ext h : (⟨a, ha⟩ : S) = ⟨w, hwS⟩) ▸ SimpleGraph.Reachable.rfl
              · exact (Subtype.ext h : (⟨a, ha⟩ : S) = ⟨x₁, hx1S⟩) ▸ hwx1'.symm.reachable
              · exact (Subtype.ext h : (⟨a, ha⟩ : S) = ⟨x₂, hx2S⟩) ▸ hwx2'.symm.reachable
            · rcases (hNv a).mp hac.symm with h | h
              · exact absurd h ha.1
              · exact (Subtype.ext h : (⟨a, ha⟩ : S) = ⟨w, hwS⟩) ▸ SimpleGraph.Reachable.rfl
      exact hwalk p z.property (Or.inr (Or.inr rfl))
    exact ⟨fun a b => (hto_w a).trans (hto_w b).symm⟩
  have hG'_deg : ∀ z : S, G'.degree z ≤ 5 := by
    intro z
    by_cases hzw : z = ⟨w, hwS⟩
    · subst hzw
      have hle := degree_induce_add_le G G' ⟨w, hwS⟩ {u, v} {⟨x₁, hx1S⟩, ⟨x₂, hx2S⟩}
        (by intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl
            · exact ⟨huw.symm, fun h => h.1 rfl⟩
            · exact ⟨hvw.symm, fun h => h.2 rfl⟩)
        (by intro y hy hnot; rcases hy.2 with h1 | h2; exact absurd h1 hnot
            simp only [E, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff',
              Prod.mk.injEq, Prod.swap_prod_mk] at h2
            rcases h2 with (⟨_, h⟩ | ⟨h, _⟩) | (⟨_, h⟩ | ⟨h, _⟩)
            · exact Finset.mem_insert.mpr (Or.inl (Subtype.ext h))
            · exact absurd h hx₁w.symm
            · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Subtype.ext h))
            · exact absurd h hx₂w.symm)
      rw [Finset.card_pair huv.ne, Finset.card_pair (ne_of_apply_ne Subtype.val hx₁₂)] at hle
      dsimp only at hle; have := hMax w; omega
    · by_cases hzx1 : z = ⟨x₁, hx1S⟩
      · subst hzx1
        have hle := degree_induce_add_le G G' ⟨x₁, hx1S⟩ {u} {⟨w, hwS⟩}
          (by intro y hy; simp only [Finset.mem_singleton] at hy; subst hy; exact ⟨hux₁.symm, fun h => h.1 rfl⟩)
          (by intro y hy hnot; rcases hy.2 with h1 | h2; exact absurd h1 hnot
              simp only [E, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff',
                Prod.mk.injEq, Prod.swap_prod_mk] at h2
              rcases h2 with (⟨h, _⟩ | ⟨_, h⟩) | (⟨h, _⟩ | ⟨h, _⟩)
              · exact absurd h hx₁w
              · exact Finset.mem_singleton.mpr (Subtype.ext h)
              · exact absurd h hx₁w
              · exact absurd h hx₁₂)
        simp only [Finset.card_singleton] at hle; have := hMax x₁; omega
      · by_cases hzx2 : z = ⟨x₂, hx2S⟩
        · subst hzx2
          have hle := degree_induce_add_le G G' ⟨x₂, hx2S⟩ {u} {⟨w, hwS⟩}
            (by intro y hy; simp only [Finset.mem_singleton] at hy; subst hy; exact ⟨hux₂.symm, fun h => h.1 rfl⟩)
            (by intro y hy hnot; rcases hy.2 with h1 | h2; exact absurd h1 hnot
                simp only [E, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff',
                  Prod.mk.injEq, Prod.swap_prod_mk] at h2
                rcases h2 with (⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨_, h⟩)
                · exact absurd h hx₂w
                · exact absurd h.symm hx₁₂
                · exact absurd h hx₂w
                · exact Finset.mem_singleton.mpr (Subtype.ext h))
          simp only [Finset.card_singleton] at hle; have := hMax x₂; omega
        · have hle := degree_induce_add_le G G' z ∅ ∅ (by simp)
            (by intro y hy hnot; rcases hy.2 with h1 | h2; exact absurd h1 hnot
                simp only [E, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff',
                  Prod.mk.injEq, Prod.swap_prod_mk] at h2
                rcases h2 with (⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩)
                · exact absurd (Subtype.ext h) hzw
                · exact absurd (Subtype.ext h) hzx1
                · exact absurd (Subtype.ext h) hzw
                · exact absurd (Subtype.ext h) hzx2)
          simp only [Finset.card_empty] at hle; have := hMax z.val; omega
  have hcardS : Fintype.card S + 2 = Fintype.card V := card_subtype_ne2 huv.ne
  let wS : S := ⟨w, hwS⟩
  let x₁S : S := ⟨x₁, hx1S⟩
  let x₂S : S := ⟨x₂, hx2S⟩
  have hex_L' : ∃ L' : List (PathPiece G'), IsPathListDecomp G' L' ∧
      (2 * L'.length ≤ Fintype.card S ∨
        (2 * L'.length ≤ Fintype.card V ∧
          ∀ Q ∈ L', ¬ (s(wS, x₁S) ∈ Q.walk.toSubgraph.edgeSet ∧ s(wS, x₂S) ∈ Q.walk.toSubgraph.edgeSet))) := by
    by_cases hExc : IsExc5 G'
    · rw [isExc5_iff_card] at hExc
      rcases hExc with ⟨h3, _⟩ | ⟨hcard5, hge9⟩
      · omega
      · have h1G' : G'.Adj wS x₁S := ⟨ne_of_apply_ne Subtype.val hx₁w.symm, Or.inr (Or.inl rfl)⟩
        have h2G' : G'.Adj wS x₂S := ⟨ne_of_apply_ne Subtype.val hx₂w.symm, Or.inr (Or.inr rfl)⟩
        have hx12S : x₁S ≠ x₂S := fun h => hx₁₂ (congrArg Subtype.val h)
        obtain ⟨L', hL'_dec, hL'_3, hno_same⟩ :=
          card5_deg2_split_decomp hcard5 (by omega) G' hge9 hG'_deg ih h1G' h2G' hx12S
        exact ⟨L', hL'_dec, Or.inr ⟨by omega, hno_same⟩⟩
    · obtain ⟨L', hL'_dec, hL'_len⟩ := isFloorGood_of_isFloorOrExc (ih S G' (by omega) hG'_conn hG'_deg) hExc
      exact ⟨L', hL'_dec, Or.inl hL'_len⟩
  obtain ⟨L', hL'_dec, hL'_cond⟩ := hex_L'
  let Gplus := addEdges G E
  let fG' : G' →g Gplus := { toFun := Subtype.val, map_rel' := fun h => induceAdd_map_addEdges G S E _ _ h }
  let M : List (PathPiece Gplus) := L'.map (PathPiece.map fG' Subtype.val_injective)
  have hM_len : M.length = L'.length := List.length_map _
  have hM_pd : PairwiseEdgeDisj M := hL'_dec.1.map fG' Subtype.val_injective
  have hM_edge : edgeUnion M = Sym2.map Subtype.val '' G'.edgeSet := by
    rw [edgeUnion_map, hL'_dec.2]; rfl
  have hM_supp : ∀ P ∈ M, ∀ v ∈ P.walk.support, v ∈ S := by
    intro P hP z hz
    rcases List.mem_map.mp hP with ⟨P₀, _, rfl⟩
    rw [PathPiece.map_support, List.mem_map] at hz
    rcases hz with ⟨t, _, rfl⟩; exact t.property
  have hM_union : edgeUnion M = {e ∈ G.edgeSet | ∀ z ∈ e, z ∈ S} ∪ E := by
    have hEq := edgeSet_induceAdd_ne2 G u v E (by
      intro e he; rcases he with rfl | rfl
      · simp [huw.ne, hux₁.ne, hvw.ne, hx₁v.symm, hx₁w.symm]
      · simp [huw.ne, hux₂.ne, hvw.ne, hx₂v.symm, hx₂w.symm])
    rw [hM_edge]; refine Eq.trans hEq ?_
    ext e; simp only [Set.mem_union, Set.mem_setOf_eq]
    exact ⟨by rintro (⟨hG, hnu, hnv⟩ | hE); exact Or.inl ⟨hG, fun z hz => ⟨fun h => hnu (h ▸ hz), fun h => hnv (h ▸ hz)⟩⟩; exact Or.inr hE,
           by rintro (⟨hG, hall⟩ | hE); exact Or.inl ⟨hG, fun h => (hall u h).1 rfl, fun h => (hall v h).2 rfl⟩; exact Or.inr hE⟩
  have hnot_M : ∀ e, (u ∈ e ∨ v ∈ e) → e ∉ edgeUnion M := by
    intro e huv_e hm; rw [hM_union] at hm
    rcases hm with ⟨_, hall⟩ | (hEq | hEq)
    · rcases huv_e with h | h; exact (hall u h).1 rfl; exact (hall v h).2 rfl
    · rw [hEq] at huv_e
      rcases huv_e with h | h <;> (simp only [Sym2.mem_iff] at h; rcases h with h' | h')
      · exact huw.ne h'
      · exact hux₁.ne h'
      · exact hvw.ne h'
      · exact hx₁v h'.symm
    · rw [hEq] at huv_e
      rcases huv_e with h | h <;> (simp only [Sym2.mem_iff] at h; rcases h with h' | h')
      · exact huw.ne h'
      · exact hux₂.ne h'
      · exact hvw.ne h'
      · exact hx₂v h'.symm
  have hne_wx : s(w, x₁) ≠ s(w, x₂) := by
    intro hEq; simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hEq
    rcases hEq with ⟨_, h⟩ | ⟨h, _⟩; exact hx₁₂ h; exact hx₂w.symm h
  -- Extract path `P₁` containing `s(w, x₁)`!
  obtain ⟨P₁, M_rest, hwx1_P1, hP1_mem, hrest_mem, hM_len1, hrest_pd, hP1_disj, hM_eq1⟩ :=
    extract_piece_with_edge M hM_pd (by rw [hM_union]; exact Or.inr (Or.inl rfl))
  by_cases hsame : s(w, x₂) ∈ P₁.walk.toSubgraph.edgeSet
  · -- Same path `P₁` contains BOTH `s(w, x₁)` and `s(w, x₂)`!
    -- Decompose `P₁` at `w`: must be interior (`a, b` with `{a, b} = {x₁, x₂}`)!
    have hw_P1 : w ∈ P₁.walk.support := fst_mem_supp_of_edge P₁.walk hwx1_P1
    have hsplit_P1 : ∃ (a b : V) (p₁ : Gplus.Walk P₁.fst a) (p₂ : Gplus.Walk b P₁.snd),
        p₁.IsPath ∧ p₂.IsPath ∧ w ∉ p₁.support ∧ w ∉ p₂.support ∧
        (∀ z ∈ p₁.support, z ∈ S) ∧ (∀ z ∈ p₂.support, z ∈ S) ∧
        ((a = x₁ ∧ b = x₂) ∨ (a = x₂ ∧ b = x₁)) ∧
        Disjoint p₁.toSubgraph.edgeSet p₂.toSubgraph.edgeSet ∧
        P₁.walk.toSubgraph.edgeSet = {s(w, a), s(w, b)} ∪ (p₁.toSubgraph.edgeSet ∪ p₂.toSubgraph.edgeSet) := by
      rcases decompose_path_at_vertex P₁ w hw_P1 with
        ⟨c, _, _, rest, _, hw_nr, _, hed⟩ |
        ⟨a, b, _, _, p₁, p₂, hp₁, hp₂, hab, hw_n1, hw_n2, hdisj12, hsub1, hsub2, hed⟩
      · exfalso
        have h1 : s(w, x₁) = s(w, c) := by
          rw [hed] at hwx1_P1
          exact hwx1_P1.resolve_right (fun h => hw_nr (fst_mem_supp_of_edge rest h))
        have h2 : s(w, x₂) = s(w, c) := by
          rw [hed] at hsame
          exact hsame.resolve_right (fun h => hw_nr (fst_mem_supp_of_edge rest h))
        exact hne_wx (h1.trans h2.symm)
      · have h1 : s(w, x₁) = s(a, w) ∨ s(w, x₁) = s(w, b) := by
          rw [hed] at hwx1_P1
          rcases hwx1_P1 with (h | h) | (h | h)
          · exact Or.inl h
          · exact Or.inr h
          · exact absurd (fst_mem_supp_of_edge p₁ h) hw_n1
          · exact absurd (fst_mem_supp_of_edge p₂ h) hw_n2
        have h2 : s(w, x₂) = s(a, w) ∨ s(w, x₂) = s(w, b) := by
          rw [hed] at hsame
          rcases hsame with (h | h) | (h | h)
          · exact Or.inl h
          · exact Or.inr h
          · exact absurd (fst_mem_supp_of_edge p₁ h) hw_n1
          · exact absurd (fst_mem_supp_of_edge p₂ h) hw_n2
        have h1' : x₁ = a ∨ x₁ = b := by
          rcases h1 with h | h <;>
          · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
            rcases h with ⟨h', h''⟩ | ⟨h', h''⟩
            all_goals first
              | exact Or.inl h'' | exact Or.inr h'' | exact Or.inl h'
              | exact absurd h' hx₁w.symm | exact absurd h'' hx₁w | exact absurd h' hx₁w
        have h2' : x₂ = a ∨ x₂ = b := by
          rcases h2 with h | h <;>
          · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
            rcases h with ⟨h', h''⟩ | ⟨h', h''⟩
            all_goals first
              | exact Or.inl h'' | exact Or.inr h'' | exact Or.inl h'
              | exact absurd h' hx₂w.symm | exact absurd h'' hx₂w | exact absurd h' hx₂w
        have hor : (a = x₁ ∧ b = x₂) ∨ (a = x₂ ∧ b = x₁) := by
          rcases h1' with rfl | rfl <;> rcases h2' with h | h
          · exact absurd h.symm hx₁₂
          · exact Or.inl ⟨rfl, h.symm⟩
          · exact Or.inr ⟨h.symm, rfl⟩
          · exact absurd h.symm hx₁₂
        have hdisj_e : Disjoint p₁.toSubgraph.edgeSet p₂.toSubgraph.edgeSet := by
          rw [Set.disjoint_left]; intro e he1 he2
          induction e using Sym2.ind with | _ c d =>
          exact hdisj12 (fst_mem_supp_of_edge p₁ he1) (fst_mem_supp_of_edge p₂ he2)
        refine ⟨a, b, p₁, p₂, hp₁, hp₂, hw_n1, hw_n2,
          fun z hz => hM_supp P₁ hP1_mem z (hsub1 z hz),
          fun z hz => hM_supp P₁ hP1_mem z (hsub2 z hz), hor, hdisj_e, ?_⟩
        ext e; rw [hed]; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
        rw [Sym2.eq_swap (a := a) (b := w)]
    obtain ⟨a, b, p₁, p₂, hp₁, hp₂, hw_n1, hw_n2, hp₁_S, hp₂_S, hor, hp12_disj, hP1_ed⟩ := hsplit_P1
    have hua : G.Adj u a := hor.elim (fun h => h.1 ▸ hux₁) (fun h => h.1 ▸ hux₂)
    have hub : G.Adj u b := hor.elim (fun h => h.2 ▸ hux₂) (fun h => h.2 ▸ hux₁)
    have hwa_ne : w ≠ a := hor.elim (fun h => h.1 ▸ hx₁w.symm) (fun h => h.1 ▸ hx₂w.symm)
    have hwb_ne : w ≠ b := hor.elim (fun h => h.2 ▸ hx₂w.symm) (fun h => h.2 ▸ hx₁w.symm)
    have hab : a ≠ b := hor.elim (fun h => h.1 ▸ h.2 ▸ hx₁₂) (fun h => h.1 ▸ h.2 ▸ hx₁₂.symm)
    have hvb_ne : v ≠ b := hor.elim (fun h => h.2 ▸ hx₂v.symm) (fun h => h.2 ▸ hx₁v.symm)
    -- Build `Q₁ = p₁ + (a - u - w)` and `Q₂ = (w - v - u - b) + p₂`!
    let t₁ : Gplus.Walk a w := walk2 (le_addEdges G E hua.symm) (le_addEdges G E huw)
    have hQ1_disj : p₁.support.Disjoint t₁.support.tail := by
      intro z hz1 hzt
      simp only [t₁, walk2, Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_cons,
        List.not_mem_nil, or_false] at hzt
      rcases hzt with rfl | rfl
      · exact (hp₁_S _ hz1).1 rfl
      · exact hw_n1 hz1
    let Q₁ : PathPiece Gplus :=
      ⟨P₁.fst, w, p₁.append t₁, isPath_append_of_disjoint hp₁ (walk2_isPath _ _ hwa_ne.symm) hQ1_disj,
       fun hEq => hw_n1 (hEq ▸ Walk.start_mem_support p₁)⟩
    have hQ1_ed : Q₁.walk.toSubgraph.edgeSet = {s(a, u), s(u, w)} ∪ p₁.toSubgraph.edgeSet := by
      change (p₁.append t₁).toSubgraph.edgeSet = _
      ext e
      simp only [Walk.mem_edges_toSubgraph, Walk.edges_append, List.mem_append, t₁, walk2,
        Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false,
        Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨by rintro (h | rfl | rfl); exact Or.inr h; exact Or.inl (Or.inl rfl); exact Or.inl (Or.inr rfl),
             by rintro ((rfl | rfl) | h); exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl); exact Or.inl h⟩
    let t₂ : Gplus.Walk w b :=
      walk3 (le_addEdges G E hvw.symm) (le_addEdges G E huv.symm) (le_addEdges G E hub)
    let Q₂ : PathPiece Gplus := splice_single_at_v t₂ p₂
      (walk3_isPath _ _ _ huw.ne.symm hwb_ne hvb_ne) hp₂
      (by intro z hz hzb hzp
          simp only [t₂, walk3, walk2, Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl | rfl
          · exact hw_n2 hzp
          · exact (hp₂_S _ hzp).2 rfl
          · exact (hp₂_S _ hzp).1 rfl
          · exact absurd rfl hzb)
      (fun hEq => hw_n2 (by rw [hEq]; exact Walk.end_mem_support p₂))
    have hQ2_ed : Q₂.walk.toSubgraph.edgeSet = {s(w, v), s(v, u), s(u, b)} ∪ p₂.toSubgraph.edgeSet := by
      rw [splice_single_at_v_edgeSet, walk3_edgeSet]
    have hnot_uv_p : ∀ e, (u ∈ e ∨ v ∈ e) →
        e ∉ p₁.toSubgraph.edgeSet ∧ e ∉ p₂.toSubgraph.edgeSet ∧ e ∉ edgeUnion M_rest := by
      intro e he
      refine ⟨fun h => hnot_M e he (by rw [hM_eq1, hP1_ed]; exact Or.inl (Or.inr (Or.inl h))),
              fun h => hnot_M e he (by rw [hM_eq1, hP1_ed]; exact Or.inl (Or.inr (Or.inr h))),
              fun h => hnot_M e he (by rw [hM_eq1]; exact Or.inr h)⟩
    have hQ2_rest : Disjoint Q₂.walk.toSubgraph.edgeSet (edgeUnion M_rest) := by
      rw [hQ2_ed, Set.disjoint_left]; intro e h1 h2
      rcases h1 with (rfl | rfl | rfl) | h1
      · exact (hnot_uv_p _ (Or.inr (Sym2.mem_mk_right _ _))).2.2 h2
      · exact (hnot_uv_p _ (Or.inl (Sym2.mem_mk_right _ _))).2.2 h2
      · exact (hnot_uv_p _ (Or.inl (Sym2.mem_mk_left _ _))).2.2 h2
      · exact Set.disjoint_left.mp hP1_disj (by rw [hP1_ed]; exact Or.inr (Or.inr h1)) h2
    have hQ1_Q2rest : Disjoint Q₁.walk.toSubgraph.edgeSet (edgeUnion (Q₂ :: M_rest)) := by
      rw [edgeUnion_cons, hQ1_ed, hQ2_ed, Set.disjoint_left]; intro e h1 h2
      rcases h1 with (rfl | rfl) | h1
      · simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at h2; rcases h2 with ((h | h | h) | hp2) | hrest
        · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
          rcases h with ⟨h1', _⟩ | ⟨_, h2'⟩; exact hwa_ne.symm h1'; exact huw.ne h2'
        · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
          rcases h with ⟨h1', _⟩ | ⟨h1', _⟩; exact (hp₁_S a (Walk.end_mem_support p₁)).2 h1'; exact hua.ne.symm h1'
        · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
          rcases h with ⟨h1', _⟩ | ⟨h1', _⟩; exact hua.ne.symm h1'; exact hab h1'
        · exact (hnot_uv_p _ (Or.inl (Sym2.mem_mk_right _ _))).2.1 hp2
        · exact (hnot_uv_p _ (Or.inl (Sym2.mem_mk_right _ _))).2.2 hrest
      · simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at h2; rcases h2 with ((h | h | h) | hp2) | hrest
        · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
          rcases h with ⟨h1', _⟩ | ⟨h1', _⟩; exact huw.ne h1'; exact huv.ne h1'
        · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
          rcases h with ⟨h1', _⟩ | ⟨_, h2'⟩; exact huv.ne h1'; exact hvw.ne.symm h2'
        · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
          rcases h with ⟨_, h2'⟩ | ⟨h1', _⟩; exact hwb_ne h2'; exact hub.ne h1'
        · exact (hnot_uv_p _ (Or.inl (Sym2.mem_mk_left _ _))).2.1 hp2
        · exact (hnot_uv_p _ (Or.inl (Sym2.mem_mk_left _ _))).2.2 hrest
      · rcases h2 with ((rfl | rfl | rfl) | hp2) | hrest
        · exact (hnot_uv_p _ (Or.inr (Sym2.mem_mk_right _ _))).1 h1
        · exact (hnot_uv_p _ (Or.inl (Sym2.mem_mk_right _ _))).1 h1
        · exact (hnot_uv_p _ (Or.inl (Sym2.mem_mk_left _ _))).1 h1
        · exact Set.disjoint_left.mp hp12_disj h1 hp2
        · exact Set.disjoint_left.mp hP1_disj (by rw [hP1_ed]; exact Or.inr (Or.inl h1)) hrest
    have hpd_fin : PairwiseEdgeDisj (Q₁ :: Q₂ :: M_rest) :=
      pairwiseEdgeDisj_cons_of_disjoint (pairwiseEdgeDisj_cons_of_disjoint hrest_pd hQ2_rest) hQ1_Q2rest
    have hunion_fin : edgeUnion (Q₁ :: Q₂ :: M_rest) = G.edgeSet := by
      rw [edgeUnion_cons, edgeUnion_cons, hQ1_ed, hQ2_ed]
      ext e
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro (((rfl | rfl) | hp1) | ((rfl | rfl | rfl) | hp2) | hrest)
        · exact hua.symm
        · exact huw
        · have hm : e ∈ edgeUnion M := by rw [hM_eq1, hP1_ed]; exact Or.inl (Or.inr (Or.inl hp1))
          rw [hM_union] at hm
          rcases hm with ⟨heG, _⟩ | (hEq | hEq)
          · exact heG
          · exact absurd (fst_mem_supp_of_edge p₁ (hEq ▸ hp1)) hw_n1
          · exact absurd (fst_mem_supp_of_edge p₁ (hEq ▸ hp1)) hw_n1
        · exact hvw.symm
        · exact huv.symm
        · exact hub
        · have hm : e ∈ edgeUnion M := by rw [hM_eq1, hP1_ed]; exact Or.inl (Or.inr (Or.inr hp2))
          rw [hM_union] at hm
          rcases hm with ⟨heG, _⟩ | (hEq | hEq)
          · exact heG
          · exact absurd (fst_mem_supp_of_edge p₂ (hEq ▸ hp2)) hw_n2
          · exact absurd (fst_mem_supp_of_edge p₂ (hEq ▸ hp2)) hw_n2
        · have hm : e ∈ edgeUnion M := by rw [hM_eq1]; exact Or.inr hrest
          rw [hM_union] at hm
          rcases hm with ⟨heG, _⟩ | (hEq | hEq)
          · exact heG
          · exact absurd (hEq ▸ hrest) (Set.disjoint_left.mp hP1_disj hwx1_P1)
          · exact absurd (hEq ▸ hrest) (Set.disjoint_left.mp hP1_disj hsame)
      · intro heG
        by_cases huv_e : u ∈ e ∨ v ∈ e
        · rcases (hinc e).mp ⟨heG, huv_e⟩ with rfl | rfl | rfl | rfl | rfl
          · exact Or.inr (Or.inl (Or.inl (Or.inr (Or.inl Sym2.eq_swap))))
          · exact Or.inl (Or.inl (Or.inr rfl))
          · rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl (Or.inl (Or.inl Sym2.eq_swap))
            · exact Or.inr (Or.inl (Or.inl (Or.inr (Or.inr rfl))))
          · rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inr (Or.inl (Or.inl (Or.inr (Or.inr rfl))))
            · exact Or.inl (Or.inl (Or.inl Sym2.eq_swap))
          · exact Or.inr (Or.inl (Or.inl (Or.inl Sym2.eq_swap)))
        · push Not at huv_e
          have hm : e ∈ edgeUnion M := by
            rw [hM_union]; left
            exact ⟨heG, fun z hz => ⟨fun h => huv_e.1 (h ▸ hz), fun h => huv_e.2 (h ▸ hz)⟩⟩
          rw [hM_eq1, hP1_ed] at hm
          rcases hm with ((hEq | hEq) | hp1 | hp2) | hrest
          · rw [hEq] at heG; rcases hor with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact absurd heG hnwx₁; exact absurd heG hnwx₂
          · rw [hEq] at heG; rcases hor with ⟨_, rfl⟩ | ⟨_, rfl⟩; exact absurd heG hnwx₂; exact absurd heG hnwx₁
          · exact Or.inl (Or.inr hp1)
          · exact Or.inr (Or.inl (Or.inr hp2))
          · exact Or.inr (Or.inr hrest)
    obtain ⟨L, hL_dec, hL_len⟩ := cast_decomp_of_edgeUnion_eq (Q₁ :: Q₂ :: M_rest) hpd_fin hunion_fin
    refine ⟨L, hL_dec, ?_⟩
    simp only [List.length_cons] at hL_len
    rcases hL'_cond with hL'_len | ⟨_, hno_same⟩
    · omega
    · exfalso
      rcases List.mem_map.mp hP1_mem with ⟨Q, hQ_mem, hQ_eq⟩
      rw [← hQ_eq, PathPiece.map_edgeSet] at hwx1_P1 hsame
      obtain ⟨e1, he1, heq1⟩ := hwx1_P1
      obtain ⟨e2, he2, heq2⟩ := hsame
      have h1' : e1 = s(wS, x₁S) := sym2_map_injective Subtype.val_injective (by simpa [Sym2.map_mk, fG'] using heq1)
      have h2' : e2 = s(wS, x₂S) := sym2_map_injective Subtype.val_injective (by simpa [Sym2.map_mk, fG'] using heq2)
      exact hno_same Q hQ_mem ⟨h1' ▸ he1, h2' ▸ he2⟩
  · -- Different paths: `s(w, x₁) ∈ P₁`, `s(w, x₂) ∈ P₂ ∈ M_rest`!
    -- Replace `s(w, x₁) ↦ w - u - x₁` in `P₁`, and `s(w, x₂) ↦ w - v - u - x₂` in `P₂`!
    have hwx2_rest : s(w, x₂) ∈ edgeUnion M_rest := by
      have : s(w, x₂) ∈ edgeUnion M := by rw [hM_union]; exact Or.inr (Or.inr rfl)
      rw [hM_eq1] at this; exact this.resolve_left hsame
    obtain ⟨P₂, M_rem, hwx2_P2, hP2_mem, hrem_mem, hrest_len, hrem_pd, hP2_disj, hrest_eq⟩ :=
      extract_piece_with_edge M_rest hrest_pd hwx2_rest
    let r₁ : Gplus.Walk w x₁ := walk2 (le_addEdges G E huw.symm) (le_addEdges G E hux₁)
    have hr₁_edge : r₁.toSubgraph.edgeSet = {s(w, u), s(u, x₁)} := walk2_edgeSet _ _
    obtain ⟨p₁', hp1'_path, hp1'_ed, _⟩ :=
      replace_edge_in_walk P₁.walk P₁.isPath hwx1_P1 r₁ (walk2_isPath _ _ hx₁w.symm)
        (by intro z hz h1 h2 hzp
            simp only [r₁, walk2, Walk.support_cons, Walk.support_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hz
            rcases hz with rfl | rfl | rfl
            · exact absurd rfl h1
            · exact (hM_supp P₁ hP1_mem _ hzp).1 rfl
            · exact absurd rfl h2)
    let P₁' : PathPiece Gplus := ⟨P₁.fst, P₁.snd, p₁', hp1'_path, P₁.ne_ends⟩
    have hP1'_ed : P₁'.walk.toSubgraph.edgeSet = r₁.toSubgraph.edgeSet ∪ (P₁.walk.toSubgraph.edgeSet \ {s(w, x₁)}) := hp1'_ed
    let r₂ : Gplus.Walk w x₂ :=
      walk3 (le_addEdges G E hvw.symm) (le_addEdges G E huv.symm) (le_addEdges G E hux₂)
    have hr₂_edge : r₂.toSubgraph.edgeSet = {s(w, v), s(v, u), s(u, x₂)} := walk3_edgeSet _ _ _
    obtain ⟨p₂', hp2'_path, hp2'_ed, _⟩ :=
      replace_edge_in_walk P₂.walk P₂.isPath hwx2_P2 r₂ (walk3_isPath _ _ _ huw.ne.symm hx₂w.symm hx₂v.symm)
        (by intro z hz h1 h2 hzp
            simp only [r₂, walk3, walk2, Walk.support_cons, Walk.support_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hz
            rcases hz with rfl | rfl | rfl | rfl
            · exact absurd rfl h1
            · exact (hM_supp P₂ (hrest_mem P₂ hP2_mem) _ hzp).2 rfl
            · exact (hM_supp P₂ (hrest_mem P₂ hP2_mem) _ hzp).1 rfl
            · exact absurd rfl h2)
    let P₂' : PathPiece Gplus := ⟨P₂.fst, P₂.snd, p₂', hp2'_path, P₂.ne_ends⟩
    have hP2'_ed : P₂'.walk.toSubgraph.edgeSet = r₂.toSubgraph.edgeSet ∪ (P₂.walk.toSubgraph.edgeSet \ {s(w, x₂)}) := hp2'_ed
    have hP2'_rem : Disjoint P₂'.walk.toSubgraph.edgeSet (edgeUnion M_rem) := by
      rw [hP2'_ed, hr₂_edge, Set.disjoint_left]; intro e h1 h2
      rcases h1 with (rfl | rfl | rfl) | h1
      · exact hnot_M _ (Or.inr (Sym2.mem_mk_right _ _)) (by rw [hM_eq1, hrest_eq]; exact Or.inr (Or.inr h2))
      · exact hnot_M _ (Or.inl (Sym2.mem_mk_right _ _)) (by rw [hM_eq1, hrest_eq]; exact Or.inr (Or.inr h2))
      · exact hnot_M _ (Or.inl (Sym2.mem_mk_left _ _)) (by rw [hM_eq1, hrest_eq]; exact Or.inr (Or.inr h2))
      · exact Set.disjoint_left.mp hP2_disj h1.1 h2
    have hP1'_rest : Disjoint P₁'.walk.toSubgraph.edgeSet (edgeUnion (P₂' :: M_rem)) := by
      rw [edgeUnion_cons, hP1'_ed, hr₁_edge, hP2'_ed, hr₂_edge, Set.disjoint_left]; intro e h1 h2
      rcases h1 with (rfl | rfl) | h1
      · simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at h2; rcases h2 with ((h | h | h) | hP2) | hrem
        · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
          rcases h with ⟨_, h2'⟩ | ⟨h1', _⟩; exact huv.ne h2'; exact hvw.ne.symm h1'
        · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
          rcases h with ⟨h1', _⟩ | ⟨h1', _⟩; exact hvw.ne.symm h1'; exact huw.ne.symm h1'
        · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
          rcases h with ⟨h1', _⟩ | ⟨h1', _⟩; exact huw.ne.symm h1'; exact hx₂w.symm h1'
        · exact hnot_M _ (Or.inl (Sym2.mem_mk_right _ _)) (by rw [hM_eq1, hrest_eq]; exact Or.inr (Or.inl hP2.1))
        · exact hnot_M _ (Or.inl (Sym2.mem_mk_right _ _)) (by rw [hM_eq1, hrest_eq]; exact Or.inr (Or.inr hrem))
      · simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at h2; rcases h2 with ((h | h | h) | hP2) | hrem
        · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
          rcases h with ⟨h1', _⟩ | ⟨h1', _⟩; exact huw.ne h1'; exact huv.ne h1'
        · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
          rcases h with ⟨h1', _⟩ | ⟨_, h2'⟩; exact huv.ne h1'; exact hx₁v h2'
        · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
          rcases h with ⟨_, h2'⟩ | ⟨h1', _⟩; exact hx₁₂ h2'; exact hux₂.ne h1'
        · exact hnot_M _ (Or.inl (Sym2.mem_mk_left _ _)) (by rw [hM_eq1, hrest_eq]; exact Or.inr (Or.inl hP2.1))
        · exact hnot_M _ (Or.inl (Sym2.mem_mk_left _ _)) (by rw [hM_eq1, hrest_eq]; exact Or.inr (Or.inr hrem))
      · rcases h2 with ((rfl | rfl | rfl) | hP2) | hrem
        · exact hnot_M _ (Or.inr (Sym2.mem_mk_right _ _)) (by rw [hM_eq1]; exact Or.inl h1.1)
        · exact hnot_M _ (Or.inl (Sym2.mem_mk_right _ _)) (by rw [hM_eq1]; exact Or.inl h1.1)
        · exact hnot_M _ (Or.inl (Sym2.mem_mk_left _ _)) (by rw [hM_eq1]; exact Or.inl h1.1)
        · exact Set.disjoint_left.mp hP1_disj h1.1 (by rw [hrest_eq]; exact Or.inl hP2.1)
        · exact Set.disjoint_left.mp hP1_disj h1.1 (by rw [hrest_eq]; exact Or.inr hrem)
    have hpd_fin : PairwiseEdgeDisj (P₁' :: P₂' :: M_rem) :=
      pairwiseEdgeDisj_cons_of_disjoint (pairwiseEdgeDisj_cons_of_disjoint hrem_pd hP2'_rem) hP1'_rest
    have hunion_fin : edgeUnion (P₁' :: P₂' :: M_rem) = G.edgeSet := by
      rw [edgeUnion_cons, edgeUnion_cons, hP1'_ed, hr₁_edge, hP2'_ed, hr₂_edge]
      ext e
      simp only [Set.mem_union, Set.mem_diff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro (((rfl | rfl) | ⟨hP1, hne1⟩) | ((rfl | rfl | rfl) | ⟨hP2, hne2⟩) | hrem)
        · exact huw.symm
        · exact hux₁
        · have hm : e ∈ edgeUnion M := by rw [hM_eq1]; exact Or.inl hP1
          rw [hM_union] at hm
          rcases hm with ⟨heG, _⟩ | (hEq | hEq)
          · exact heG
          · exact absurd hEq hne1
          · exact absurd (hEq ▸ hP1) hsame
        · exact hvw.symm
        · exact huv.symm
        · exact hux₂
        · have hm : e ∈ edgeUnion M := by rw [hM_eq1, hrest_eq]; exact Or.inr (Or.inl hP2)
          rw [hM_union] at hm
          rcases hm with ⟨heG, _⟩ | (hEq | hEq)
          · exact heG
          · exact absurd (by rw [hrest_eq]; exact Or.inl (hEq ▸ hP2)) (Set.disjoint_left.mp hP1_disj hwx1_P1)
          · exact absurd hEq hne2
        · have hm : e ∈ edgeUnion M := by rw [hM_eq1, hrest_eq]; exact Or.inr (Or.inr hrem)
          rw [hM_union] at hm
          rcases hm with ⟨heG, _⟩ | (hEq | hEq)
          · exact heG
          · exact absurd (by rw [hrest_eq]; exact Or.inr (hEq ▸ hrem)) (Set.disjoint_left.mp hP1_disj hwx1_P1)
          · exact absurd (hEq ▸ hrem) (Set.disjoint_left.mp hP2_disj hwx2_P2)
      · intro heG
        by_cases huv_e : u ∈ e ∨ v ∈ e
        · rcases (hinc e).mp ⟨heG, huv_e⟩ with rfl | rfl | rfl | rfl | rfl
          · exact Or.inr (Or.inl (Or.inl (Or.inr (Or.inl Sym2.eq_swap))))
          · exact Or.inl (Or.inl (Or.inl Sym2.eq_swap))
          · exact Or.inl (Or.inl (Or.inr rfl))
          · exact Or.inr (Or.inl (Or.inl (Or.inr (Or.inr rfl))))
          · exact Or.inr (Or.inl (Or.inl (Or.inl Sym2.eq_swap)))
        · push Not at huv_e
          have hm : e ∈ edgeUnion M := by
            rw [hM_union]; left
            exact ⟨heG, fun z hz => ⟨fun h => huv_e.1 (h ▸ hz), fun h => huv_e.2 (h ▸ hz)⟩⟩
          rw [hM_eq1, hrest_eq] at hm
          rcases hm with hP1 | hP2 | hrem
          · exact Or.inl (Or.inr ⟨hP1, fun hEq => hnwx₁ (by simpa [SimpleGraph.mem_edgeSet] using (hEq ▸ heG : s(w, x₁) ∈ G.edgeSet))⟩)
          · exact Or.inr (Or.inl (Or.inr ⟨hP2, fun hEq => hnwx₂ (by simpa [SimpleGraph.mem_edgeSet] using (hEq ▸ heG : s(w, x₂) ∈ G.edgeSet))⟩))
          · exact Or.inr (Or.inr hrem)
    obtain ⟨L, hL_dec, hL_len⟩ := cast_decomp_of_edgeUnion_eq (P₁' :: P₂' :: M_rem) hpd_fin hunion_fin
    refine ⟨L, hL_dec, ?_⟩
    simp only [List.length_cons] at hL_len
    rcases hL'_cond with hL'_len | ⟨hL'_len, _⟩ <;> omega

private lemma mem_edgeUnion {V : Type*} {G : SimpleGraph V} {L : List (PathPiece G)} {e : Sym2 V} :
    e ∈ edgeUnion L ↔ ∃ P ∈ L, e ∈ P.walk.toSubgraph.edgeSet := by
  simp [edgeUnion]


/-- Helper: exact neighborhood & incident edge characterization for a degree-4 triangle `uvw`
    with 6 pairwise distinct outer neighbors `x₁, x₂, y₁, y₂, z₁, z₂`. -/
private lemma c5_triangle_inc {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v w x₁ x₂ y₁ y₂ z₁ z₂ : V)
    (huv : G.Adj u v) (huw : G.Adj u w) (hvw : G.Adj v w)
    (hdu : G.degree u = 4) (hdv : G.degree v = 4) (hdw : G.degree w = 4)
    (hux₁ : G.Adj u x₁) (hux₂ : G.Adj u x₂)
    (hvy₁ : G.Adj v y₁) (hvy₂ : G.Adj v y₂)
    (hwz₁ : G.Adj w z₁) (hwz₂ : G.Adj w z₂)
    (hdist : ([u, v, w, x₁, x₂, y₁, y₂, z₁, z₂] : List V).Nodup) :
    (∀ t, G.Adj u t ↔ t = v ∨ t = w ∨ t = x₁ ∨ t = x₂) ∧
    (∀ t, G.Adj v t ↔ t = u ∨ t = w ∨ t = y₁ ∨ t = y₂) ∧
    (∀ t, G.Adj w t ↔ t = u ∨ t = v ∨ t = z₁ ∨ t = z₂) ∧
    (∀ e : Sym2 V, (e ∈ G.edgeSet ∧ (u ∈ e ∨ v ∈ e ∨ w ∈ e)) ↔
      e = s(u, v) ∨ e = s(u, w) ∨ e = s(v, w) ∨
      e = s(u, x₁) ∨ e = s(u, x₂) ∨ e = s(v, y₁) ∨ e = s(v, y₂) ∨
      e = s(w, z₁) ∨ e = s(w, z₂)) := by
  classical
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    not_false_eq_true, and_true, ← ne_eq] at hdist
  rcases hdist with ⟨⟨huvn, huwn, hux1n, hux2n, huy1n, huy2n, huz1n, huz2n⟩,
    ⟨hvwn, hvx1n, hvx2n, hvy1n, hvy2n, hvz1n, hvz2n⟩,
    ⟨hwx1n, hwx2n, hwy1n, hwy2n, hwz1n, hwz2n⟩,
    ⟨hx12, hx1y1, hx1y2, hx1z1, hx1z2⟩, ⟨hx2y1, hx2y2, hx2z1, hx2z2⟩,
    ⟨hy12, hy1z1, hy1z2⟩, ⟨hy2z1, hy2z2⟩, hz12⟩
  have hNu : ∀ t, G.Adj u t ↔ t = v ∨ t = w ∨ t = x₁ ∨ t = x₂ := by
    have hsub : ({v, w, x₁, x₂} : Finset V) ⊆ G.neighborFinset u := by
      intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact (mem_neighborFinset G u _).mpr huv
      · exact (mem_neighborFinset G u _).mpr huw
      · exact (mem_neighborFinset G u _).mpr hux₁
      · exact (mem_neighborFinset G u _).mpr hux₂
    have h4 : ({v, w, x₁, x₂} : Finset V).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hvwn, hvx1n, hvx2n]),
          Finset.card_insert_of_notMem (by simp [hwx1n, hwx2n]), Finset.card_pair hx12]
    have hEq := Finset.eq_of_subset_of_card_le hsub (by rw [h4, G.card_neighborFinset_eq_degree, hdu])
    intro t; rw [← mem_neighborFinset, ← hEq]; simp
  have hNv : ∀ t, G.Adj v t ↔ t = u ∨ t = w ∨ t = y₁ ∨ t = y₂ := by
    have hsub : ({u, w, y₁, y₂} : Finset V) ⊆ G.neighborFinset v := by
      intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact (mem_neighborFinset G v _).mpr huv.symm
      · exact (mem_neighborFinset G v _).mpr hvw
      · exact (mem_neighborFinset G v _).mpr hvy₁
      · exact (mem_neighborFinset G v _).mpr hvy₂
    have h4 : ({u, w, y₁, y₂} : Finset V).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [huwn, huy1n, huy2n]),
          Finset.card_insert_of_notMem (by simp [hwy1n, hwy2n]), Finset.card_pair hy12]
    have hEq := Finset.eq_of_subset_of_card_le hsub (by rw [h4, G.card_neighborFinset_eq_degree, hdv])
    intro t; rw [← mem_neighborFinset, ← hEq]; simp
  have hNw : ∀ t, G.Adj w t ↔ t = u ∨ t = v ∨ t = z₁ ∨ t = z₂ := by
    have hsub : ({u, v, z₁, z₂} : Finset V) ⊆ G.neighborFinset w := by
      intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact (mem_neighborFinset G w _).mpr huw.symm
      · exact (mem_neighborFinset G w _).mpr hvw.symm
      · exact (mem_neighborFinset G w _).mpr hwz₁
      · exact (mem_neighborFinset G w _).mpr hwz₂
    have h4 : ({u, v, z₁, z₂} : Finset V).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [huvn, huz1n, huz2n]),
          Finset.card_insert_of_notMem (by simp [hvz1n, hvz2n]), Finset.card_pair hz12]
    have hEq := Finset.eq_of_subset_of_card_le hsub (by rw [h4, G.card_neighborFinset_eq_degree, hdw])
    intro t; rw [← mem_neighborFinset, ← hEq]; simp
  refine ⟨hNu, hNv, hNw, ?_⟩
  intro e
  induction e using Sym2.ind with | _ a b =>
  constructor
  · simp only [SimpleGraph.mem_edgeSet, Sym2.mem_iff]
    rintro ⟨hab, (rfl | rfl) | (rfl | rfl) | (rfl | rfl)⟩
    · rcases (hNu b).mp hab with rfl | rfl | rfl | rfl <;> simp
    · rcases (hNu a).mp hab.symm with rfl | rfl | rfl | rfl <;> simp [Sym2.eq_swap]
    · rcases (hNv b).mp hab with rfl | rfl | rfl | rfl <;> simp [Sym2.eq_swap]
    · rcases (hNv a).mp hab.symm with rfl | rfl | rfl | rfl <;> simp [Sym2.eq_swap]
    · rcases (hNw b).mp hab with rfl | rfl | rfl | rfl <;> simp [Sym2.eq_swap]
    · rcases (hNw a).mp hab.symm with rfl | rfl | rfl | rfl <;> simp [Sym2.eq_swap]
  · rintro (h | h | h | h | h | h | h | h | h) <;>
      (rw [h]; simp [huv, huw, hvw, hux₁, hux₂, hvy₁, hvy₂, hwz₁, hwz₂])

open Classical in
/-- Helper: lift a single `PathPiece` from `G'` in `C₅` Subcase B2 (`G - u` with `vw` contracted to `v`
    and edge `vx₂` added), satisfying the exact edge equation `E(P') = tri ∪ (tr '' E(P))`. -/
private lemma c5_b2_lift_piece {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (u v w x₂ y₁ y₂ z₁ z₂ : V)
    (huv : G.Adj u v) (huw : G.Adj u w) (hvw : G.Adj v w)
    (hux₂ : G.Adj u x₂) (hvy₁ : G.Adj v y₁) (hvy₂ : G.Adj v y₂)
    (hwz₁ : G.Adj w z₁) (hwz₂ : G.Adj w z₂)
    (hdist : ([u, v, w, x₂, y₁, y₂, z₁, z₂] : List V).Nodup)
    (E : Set (Sym2 V))
    (twoYZ : Prop)
    (P : PathPiece (addEdges G E))
    (hP_S : ∀ t ∈ P.walk.support, t ≠ u ∧ t ≠ w)
    (hP_v : ∀ t : V, s(v, t) ∈ P.walk.toSubgraph.edgeSet →
      t = x₂ ∨ t = y₁ ∨ t = y₂ ∨ t = z₁ ∨ t = z₂)
    (htwo_disj : twoYZ → s(v, x₂) ∈ P.walk.toSubgraph.edgeSet →
      s(v, y₁) ∉ P.walk.toSubgraph.edgeSet ∧ s(v, y₂) ∉ P.walk.toSubgraph.edgeSet ∧
      s(v, z₁) ∉ P.walk.toSubgraph.edgeSet ∧ s(v, z₂) ∉ P.walk.toSubgraph.edgeSet) :
    let tr : Sym2 V → Sym2 V := fun e =>
      if e = s(v, x₂) then s(u, x₂)
      else if e = s(v, z₁) then s(w, z₁)
      else if e = s(v, z₂) then s(w, z₂)
      else e
    let tri : Set (Sym2 V) :=
      if twoYZ then
        (if s(v, y₁) ∈ P.walk.toSubgraph.edgeSet ∧
            (s(v, z₁) ∈ P.walk.toSubgraph.edgeSet ∨ s(v, z₂) ∈ P.walk.toSubgraph.edgeSet)
         then {s(v, w)} else ∅) ∪
        (if s(v, y₂) ∈ P.walk.toSubgraph.edgeSet ∧
            (s(v, z₁) ∈ P.walk.toSubgraph.edgeSet ∨ s(v, z₂) ∈ P.walk.toSubgraph.edgeSet)
         then {s(u, v), s(u, w)} else ∅)
      else
        (if s(v, x₂) ∈ P.walk.toSubgraph.edgeSet ∧
            (s(v, z₁) ∈ P.walk.toSubgraph.edgeSet ∨ s(v, z₂) ∈ P.walk.toSubgraph.edgeSet)
         then {s(u, w)}
         else if s(v, x₂) ∈ P.walk.toSubgraph.edgeSet then {s(u, v)} else ∅) ∪
        (if (s(v, y₁) ∈ P.walk.toSubgraph.edgeSet ∨ s(v, y₂) ∈ P.walk.toSubgraph.edgeSet) ∧
            (s(v, z₁) ∈ P.walk.toSubgraph.edgeSet ∨ s(v, z₂) ∈ P.walk.toSubgraph.edgeSet)
         then {s(v, w)} else ∅)
    ∃ P' : PathPiece (addEdges G E),
      P'.walk.toSubgraph.edgeSet = tri ∪ (tr '' P.walk.toSubgraph.edgeSet) := by
  classical
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    not_false_eq_true, and_true, ← ne_eq] at hdist
  rcases hdist with ⟨⟨huvn, huwn, hux2n, huy1n, huy2n, huz1n, huz2n⟩,
    ⟨hvwn, hvx2n, hvy1n, hvy2n, hvz1n, hvz2n⟩,
    ⟨hwx2n, hwy1n, hwy2n, hwz1n, hwz2n⟩,
    ⟨hx2y1, hx2y2, hx2z1, hx2z2⟩, ⟨hy12, hy1z1, hy1z2⟩, ⟨hy2z1, hy2z2⟩, hz12⟩
  intro tr tri
  let Gplus := addEdges G E
  have htr_id : ∀ e : Sym2 V, v ∉ e → tr e = e := by
    intro e hnv
    have h1 : e ≠ s(v, x₂) := fun h => hnv (h ▸ Sym2.mem_mk_left _ _)
    have h2 : e ≠ s(v, z₁) := fun h => hnv (h ▸ Sym2.mem_mk_left _ _)
    have h3 : e ≠ s(v, z₂) := fun h => hnv (h ▸ Sym2.mem_mk_left _ _)
    simp only [tr, h1, h2, h3, ↓reduceIte]
  have hne_vx2_vz1 : s(v, x₂) ≠ s(v, z₁) := fun h => by
    simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
    rcases h with ⟨_, h⟩ | ⟨h, _⟩; exact hx2z1 h; exact hvz1n h
  have hne_vx2_vz2 : s(v, x₂) ≠ s(v, z₂) := fun h => by
    simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
    rcases h with ⟨_, h⟩ | ⟨h, _⟩; exact hx2z2 h; exact hvz2n h
  have hne_vz1_vz2 : s(v, z₁) ≠ s(v, z₂) := fun h => by
    simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
    rcases h with ⟨_, h⟩ | ⟨h, _⟩; exact hz12 h; exact hvz2n h
  have hne_vy1_x2 : s(v, y₁) ≠ s(v, x₂) := fun h => by
    simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
    rcases h with ⟨_, h⟩ | ⟨h, _⟩; exact hx2y1.symm h; exact hvx2n h
  have hne_vy1_z1 : s(v, y₁) ≠ s(v, z₁) := fun h => by
    simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
    rcases h with ⟨_, h⟩ | ⟨h, _⟩; exact hy1z1 h; exact hvz1n h
  have hne_vy1_z2 : s(v, y₁) ≠ s(v, z₂) := fun h => by
    simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
    rcases h with ⟨_, h⟩ | ⟨h, _⟩; exact hy1z2 h; exact hvz2n h
  have hne_vy2_x2 : s(v, y₂) ≠ s(v, x₂) := fun h => by
    simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
    rcases h with ⟨_, h⟩ | ⟨h, _⟩; exact hx2y2.symm h; exact hvx2n h
  have hne_vy2_z1 : s(v, y₂) ≠ s(v, z₁) := fun h => by
    simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
    rcases h with ⟨_, h⟩ | ⟨h, _⟩; exact hy2z1 h; exact hvz1n h
  have hne_vy2_z2 : s(v, y₂) ≠ s(v, z₂) := fun h => by
    simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
    rcases h with ⟨_, h⟩ | ⟨h, _⟩; exact hy2z2 h; exact hvz2n h
  have hne_vy1_y2 : s(v, y₁) ≠ s(v, y₂) := fun h => by
    simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
    rcases h with ⟨_, h⟩ | ⟨h, _⟩; exact hy12 h; exact hvy2n h
  have htr_x2 : tr s(v, x₂) = s(u, x₂) := by simp [tr]
  have htr_z1 : tr s(v, z₁) = s(w, z₁) := by simp [tr, hne_vx2_vz1.symm]
  have htr_z2 : tr s(v, z₂) = s(w, z₂) := by simp [tr, hne_vx2_vz2.symm, hne_vz1_vz2.symm]
  have htr_y1 : tr s(v, y₁) = s(v, y₁) := by simp [tr, hne_vy1_x2, hne_vy1_z1, hne_vy1_z2]
  have htr_y2 : tr s(v, y₂) = s(v, y₂) := by simp [tr, hne_vy2_x2, hne_vy2_z1, hne_vy2_z2]
  have htr_image_no_v : ∀ {a b : V} (q : Gplus.Walk a b), v ∉ q.support →
      tr '' q.toSubgraph.edgeSet = q.toSubgraph.edgeSet := by
    intro a b q hnv
    ext e; simp only [Set.mem_image]
    constructor
    · rintro ⟨e', he', rfl⟩
      have hnv' : v ∉ e' := by
        induction e' using Sym2.ind with | _ c d =>
        intro hv; rcases Sym2.mem_iff.mp hv with rfl | rfl
        · exact hnv (fst_mem_supp_of_edge q he')
        · exact hnv (snd_mem_supp_of_edge q he')
      rw [htr_id e' hnv']; exact he'
    · intro he
      have hnv' : v ∉ e := by
        induction e using Sym2.ind with | _ c d =>
        intro hv; rcases Sym2.mem_iff.mp hv with rfl | rfl
        · exact hnv (fst_mem_supp_of_edge q he)
        · exact hnv (snd_mem_supp_of_edge q he)
      exact ⟨e, he, htr_id e hnv'⟩
  by_cases hvP : v ∈ P.walk.support
  swap
  · refine ⟨P, ?_⟩
    have hno_v : ∀ t : V, s(v, t) ∉ P.walk.toSubgraph.edgeSet := fun t h =>
      hvP (fst_mem_supp_of_edge P.walk h)
    have htri0 : tri = ∅ := by
      dsimp only [tri]; by_cases h2 : twoYZ <;> simp only [↓reduceIte, not_false_eq_true, not_true_eq_false, false_and, and_false, true_and, and_true, or_self, true_or, or_true, false_or, or_false, Set.empty_union, Set.union_empty, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, true_implies, h2, hno_v]
    rw [htri0, Set.empty_union, htr_image_no_v P.walk hvP]
  rcases decompose_path_at_vertex P v hvP with
    ⟨a, t, _, rest, hrest_p, hv_nr, hrest_sub, hed⟩ |
    ⟨a, b, _, _, p₁, p₂, hp₁, hp₂, hab, hv_n1, hv_n2, hdisj12, hsub1, hsub2, hed⟩
  · have hrest_S : ∀ z ∈ rest.support, z ≠ u ∧ z ≠ w := fun z hz => hP_S z (hrest_sub z hz)
    have ha_in : a = x₂ ∨ a = y₁ ∨ a = y₂ ∨ a = z₁ ∨ a = z₂ :=
      hP_v a (hed ▸ Set.mem_insert _ _)
    have hmem_v : ∀ c : V, s(v, c) ∈ P.walk.toSubgraph.edgeSet ↔ s(v, c) = s(v, a) := by
      intro c; rw [hed, Set.mem_insert_iff]
      exact ⟨fun h => h.resolve_right (fun hr => hv_nr (fst_mem_supp_of_edge rest hr)), Or.inl⟩
    have himg : tr '' P.walk.toSubgraph.edgeSet = insert (tr s(v, a)) rest.toSubgraph.edgeSet := by
      rw [hed, Set.image_insert_eq, htr_image_no_v rest hv_nr]
    rcases ha_in with ha | ha | ha | ha | ha <;> subst a
    · by_cases h2 : twoYZ
      · have htri : tri = ∅ := by simp only [↓reduceIte, not_false_eq_true, not_true_eq_false, false_and, and_false, true_and, and_true, or_self, true_or, or_true, false_or, or_false, Set.empty_union, Set.union_empty, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, true_implies, tri, h2, hmem_v, hne_vy1_x2, hne_vy2_x2]
        let tail : Gplus.Walk u x₂ := walk1 (le_addEdges G E hux₂)
        refine ⟨splice_single_at_v tail rest (walk1_isPath _) hrest_p
          (by intro z hz hzx hzr
              simp only [tail, walk1, Walk.support_cons, Walk.support_nil, List.mem_cons,
                List.not_mem_nil, or_false] at hz
              rcases hz with rfl | rfl; exact (hrest_S _ hzr).1 rfl; exact absurd rfl hzx)
          (fun hEq => (hrest_S t (Walk.end_mem_support rest)).1 hEq.symm), ?_⟩
        rw [splice_single_at_v_edgeSet, walk1_edgeSet, htri, Set.empty_union, himg, htr_x2, Set.singleton_union]
      · have htri : tri = {s(u, v)} := by
          simp only [↓reduceIte, not_false_eq_true, not_true_eq_false, false_and, and_false, true_and, and_true, or_self, true_or, or_true, false_or, or_false, Set.empty_union, Set.union_empty, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, true_implies, tri, h2, hmem_v, hne_vx2_vz1.symm, hne_vx2_vz2.symm, hne_vy1_x2, hne_vy2_x2]
        let tail : Gplus.Walk v x₂ := walk2 (le_addEdges G E huv.symm) (le_addEdges G E hux₂)
        refine ⟨splice_single_at_v tail rest (walk2_isPath _ _ hvx2n) hrest_p
          (by intro z hz hzx hzr
              simp only [tail, walk2, Walk.support_cons, Walk.support_nil, List.mem_cons,
                List.not_mem_nil, or_false] at hz
              rcases hz with rfl | rfl | rfl
              · exact hv_nr hzr
              · exact (hrest_S _ hzr).1 rfl
              · exact absurd rfl hzx)
          (fun hEq => hv_nr (by rw [hEq]; exact Walk.end_mem_support rest)), ?_⟩
        rw [splice_single_at_v_edgeSet, walk2_edgeSet, htri, himg, htr_x2, Sym2.eq_swap (a := v) (b := u)]
        ext e; simp [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, or_assoc, or_left_comm]
    · have htri : tri = ∅ := by
        dsimp only [tri]; by_cases h2 : twoYZ <;>
          simp only [↓reduceIte, not_false_eq_true, not_true_eq_false, false_and, and_false, true_and, and_true, or_self, true_or, or_true, false_or, or_false, Set.empty_union, Set.union_empty, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, true_implies, h2, hmem_v, hne_vy1_x2.symm, hne_vy1_z1.symm, hne_vy1_z2.symm, hne_vy1_y2.symm]
      refine ⟨P, ?_⟩; rw [htri, Set.empty_union, himg, htr_y1, hed]
    · have htri : tri = ∅ := by
        dsimp only [tri]; by_cases h2 : twoYZ <;>
          simp only [↓reduceIte, not_false_eq_true, not_true_eq_false, false_and, and_false, true_and, and_true, or_self, true_or, or_true, false_or, or_false, Set.empty_union, Set.union_empty, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, true_implies, h2, hmem_v, hne_vy2_x2.symm, hne_vy2_z1.symm, hne_vy2_z2.symm, hne_vy1_y2]
      refine ⟨P, ?_⟩; rw [htri, Set.empty_union, himg, htr_y2, hed]
    · have htri : tri = ∅ := by
        dsimp only [tri]; by_cases h2 : twoYZ <;>
          simp only [↓reduceIte, not_false_eq_true, not_true_eq_false, false_and, and_false, true_and, and_true, or_self, true_or, or_true, false_or, or_false, Set.empty_union, Set.union_empty, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, true_implies, h2, hmem_v, hne_vx2_vz1, hne_vy1_z1, hne_vy2_z1]
      let tail : Gplus.Walk w z₁ := walk1 (le_addEdges G E hwz₁)
      refine ⟨splice_single_at_v tail rest (walk1_isPath _) hrest_p
        (by intro z hz hzz hzr
            simp only [tail, walk1, Walk.support_cons, Walk.support_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hz
            rcases hz with rfl | rfl; exact (hrest_S _ hzr).2 rfl; exact absurd rfl hzz)
        (fun hEq => (hrest_S t (Walk.end_mem_support rest)).2 hEq.symm), ?_⟩
      rw [splice_single_at_v_edgeSet, walk1_edgeSet, htri, Set.empty_union, himg, htr_z1, Set.singleton_union]
    · have htri : tri = ∅ := by
        dsimp only [tri]; by_cases h2 : twoYZ <;>
          simp only [↓reduceIte, not_false_eq_true, not_true_eq_false, false_and, and_false, true_and, and_true, or_self, true_or, or_true, false_or, or_false, Set.empty_union, Set.union_empty, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, true_implies, h2, hmem_v, hne_vx2_vz2, hne_vy1_z2, hne_vy2_z2]
      let tail : Gplus.Walk w z₂ := walk1 (le_addEdges G E hwz₂)
      refine ⟨splice_single_at_v tail rest (walk1_isPath _) hrest_p
        (by intro z hz hzz hzr
            simp only [tail, walk1, Walk.support_cons, Walk.support_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hz
            rcases hz with rfl | rfl; exact (hrest_S _ hzr).2 rfl; exact absurd rfl hzz)
        (fun hEq => (hrest_S t (Walk.end_mem_support rest)).2 hEq.symm), ?_⟩
      rw [splice_single_at_v_edgeSet, walk1_edgeSet, htri, Set.empty_union, himg, htr_z2, Set.singleton_union]
  · have hp₁_S : ∀ z ∈ p₁.support, z ≠ u ∧ z ≠ w := fun z hz => hP_S z (hsub1 z hz)
    have hp₂_S : ∀ z ∈ p₂.support, z ≠ u ∧ z ≠ w := fun z hz => hP_S z (hsub2 z hz)
    have ha_in : a = x₂ ∨ a = y₁ ∨ a = y₂ ∨ a = z₁ ∨ a = z₂ :=
      hP_v a (by rw [hed, Sym2.eq_swap]; exact Or.inl (Or.inl rfl))
    have hb_in : b = x₂ ∨ b = y₁ ∨ b = y₂ ∨ b = z₁ ∨ b = z₂ :=
      hP_v b (by rw [hed]; exact Or.inl (Or.inr rfl))
    have hmem_v : ∀ c : V, s(v, c) ∈ P.walk.toSubgraph.edgeSet ↔ s(v, c) = s(v, a) ∨ s(v, c) = s(v, b) := by
      intro c; rw [hed]
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_swap (a := a) (b := v)]
      constructor
      · rintro ((h | h) | (h | h))
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd (fst_mem_supp_of_edge p₁ h) hv_n1
        · exact absurd (fst_mem_supp_of_edge p₂ h) hv_n2
      · intro h; exact Or.inl h
    have himg : tr '' P.walk.toSubgraph.edgeSet =
        {tr s(v, a), tr s(v, b)} ∪ (p₁.toSubgraph.edgeSet ∪ p₂.toSubgraph.edgeSet) := by
      rw [hed, Set.image_union, Set.image_union, htr_image_no_v p₁ hv_n1, htr_image_no_v p₂ hv_n2,
          Set.image_insert_eq, Set.image_singleton, Sym2.eq_swap (a := a) (b := v)]
    have hsplice_ord : ∀ (c d : V) (hcd : (a = c ∧ b = d) ∨ (a = d ∧ b = c))
        (mid : Gplus.Walk c d), mid.IsPath →
        (∀ z ∈ mid.support, z = c ∨ z = d ∨ z = u ∨ z = v ∨ z = w) →
        mid.toSubgraph.edgeSet = tri ∪ {tr s(v, c), tr s(v, d)} →
        ∃ P' : PathPiece Gplus, P'.walk.toSubgraph.edgeSet = tri ∪ (tr '' P.walk.toSubgraph.edgeSet) := by
      intro c d hcd mid hmid hsupp hmed
      have hbuild : ∀ (m : Gplus.Walk a b), m.IsPath →
          (∀ z ∈ m.support, z = a ∨ z = b ∨ z = u ∨ z = v ∨ z = w) →
          m.toSubgraph.edgeSet = tri ∪ {tr s(v, a), tr s(v, b)} →
          ∃ P' : PathPiece Gplus, P'.walk.toSubgraph.edgeSet = tri ∪ (tr '' P.walk.toSubgraph.edgeSet) := by
        intro m hm hms hme
        refine ⟨splice_double_at_v p₁ m p₂ hp₁ hm hp₂ hdisj12 (by
          intro z hzm hza hzb
          rcases hms z hzm with rfl | rfl | rfl | rfl | rfl
          · exact absurd rfl hza
          · exact absurd rfl hzb
          · exact ⟨fun h => (hp₁_S _ h).1 rfl, fun h => (hp₂_S _ h).1 rfl⟩
          · exact ⟨hv_n1, hv_n2⟩
          · exact ⟨fun h => (hp₁_S _ h).2 rfl, fun h => (hp₂_S _ h).2 rfl⟩), ?_⟩
        rw [splice_double_at_v_edgeSet, hme, himg, Set.union_assoc]
      rcases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hbuild mid hmid hsupp hmed
      · refine hbuild mid.reverse hmid.reverse ?_ ?_
        · intro z hz; rw [Walk.support_reverse, List.mem_reverse] at hz
          rcases hsupp z hz with h | h | h | h | h <;> simp [h]
        · have hrev : mid.reverse.toSubgraph.edgeSet = mid.toSubgraph.edgeSet := by
            ext e; simp [Walk.mem_edges_toSubgraph]
          rw [hrev, hmed, Set.pair_comm]
    have hXY : ∀ (y : V), (y = y₁ ∨ y = y₂) → G.Adj v y → u ≠ y → x₂ ≠ y →
        tr s(v, y) = s(v, y) → s(v, y) ≠ s(v, x₂) → s(v, y) ≠ s(v, z₁) → s(v, y) ≠ s(v, z₂) →
        ((a = x₂ ∧ b = y) ∨ (a = y ∧ b = x₂)) →
        ∃ P' : PathPiece Gplus, P'.walk.toSubgraph.edgeSet = tri ∪ (tr '' P.walk.toSubgraph.edgeSet) := by
      intro y hy hvy huy hxy htry hnyx hnyz1 hnyz2 hcd
      have hntwo : ¬ twoYZ := by
        intro h2
        have hxP : s(v, x₂) ∈ P.walk.toSubgraph.edgeSet := (hmem_v x₂).mpr (hcd.imp (fun h => by rw [h.1]) (fun h => by rw [h.2]))
        have hyP : s(v, y) ∈ P.walk.toSubgraph.edgeSet := (hmem_v y).mpr (hcd.elim (fun h => Or.inr (by rw [h.2])) (fun h => Or.inl (by rw [h.1])))
        rcases hy with rfl | rfl
        · exact (htwo_disj h2 hxP).1 hyP
        · exact (htwo_disj h2 hxP).2.1 hyP
      have htri : tri = {s(u, v)} := by
        have hnz1 : s(v, z₁) ∉ P.walk.toSubgraph.edgeSet := by
          rw [hmem_v]; rintro (h | h) <;> rcases hcd with ⟨ha', hb'⟩ | ⟨ha', hb'⟩ <;> simp only [ha', hb'] at h
          · exact hne_vx2_vz1 h.symm
          · exact hnyz1 h.symm
          · exact hnyz1 h.symm
          · exact hne_vx2_vz1 h.symm
        have hnz2 : s(v, z₂) ∉ P.walk.toSubgraph.edgeSet := by
          rw [hmem_v]; rintro (h | h) <;> rcases hcd with ⟨ha', hb'⟩ | ⟨ha', hb'⟩ <;> simp only [ha', hb'] at h
          · exact hne_vx2_vz2 h.symm
          · exact hnyz2 h.symm
          · exact hnyz2 h.symm
          · exact hne_vx2_vz2 h.symm
        have hxP : s(v, x₂) ∈ P.walk.toSubgraph.edgeSet := (hmem_v x₂).mpr (hcd.imp (fun h => by rw [h.1]) (fun h => by rw [h.2]))
        simp only [↓reduceIte, not_false_eq_true, not_true_eq_false, false_and, and_false, true_and, and_true, or_self, true_or, or_true, false_or, or_false, Set.empty_union, Set.union_empty, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, true_implies, tri, hntwo, hxP, hnz1, hnz2]
      let mid : Gplus.Walk x₂ y := walk3 (le_addEdges G E hux₂.symm) (le_addEdges G E huv) (le_addEdges G E hvy)
      refine hsplice_ord x₂ y hcd mid (walk3_isPath _ _ _ hvx2n.symm hxy huy) (by
        intro z hz; simp only [mid, walk3, walk2, Walk.support_cons, Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl | rfl <;> simp) ?_
      rw [walk3_edgeSet, htri, htr_x2, htry, Sym2.eq_swap (a := x₂) (b := u)]
      ext e; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨by rintro (rfl | rfl | rfl); exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr rfl),
             by rintro (rfl | rfl | rfl); exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr rfl)⟩
    have hXZ : ∀ (z : V), (z = z₁ ∨ z = z₂) → G.Adj w z → u ≠ z → x₂ ≠ z →
        tr s(v, z) = s(w, z) → s(v, z) ≠ s(v, y₁) → s(v, z) ≠ s(v, y₂) →
        ((a = x₂ ∧ b = z) ∨ (a = z ∧ b = x₂)) →
        ∃ P' : PathPiece Gplus, P'.walk.toSubgraph.edgeSet = tri ∪ (tr '' P.walk.toSubgraph.edgeSet) := by
      intro z hz hwz huz hxz htrz hnzy1 hnzy2 hcd
      have hntwo : ¬ twoYZ := by
        intro h2
        have hxP : s(v, x₂) ∈ P.walk.toSubgraph.edgeSet := (hmem_v x₂).mpr (hcd.imp (fun h => by rw [h.1]) (fun h => by rw [h.2]))
        have hzP : s(v, z) ∈ P.walk.toSubgraph.edgeSet := (hmem_v z).mpr (hcd.elim (fun h => Or.inr (by rw [h.2])) (fun h => Or.inl (by rw [h.1])))
        rcases hz with rfl | rfl
        · exact (htwo_disj h2 hxP).2.2.1 hzP
        · exact (htwo_disj h2 hxP).2.2.2 hzP
      have htri : tri = {s(u, w)} := by
        have hny1 : s(v, y₁) ∉ P.walk.toSubgraph.edgeSet := by
          rw [hmem_v]; rintro (h | h) <;> rcases hcd with ⟨ha', hb'⟩ | ⟨ha', hb'⟩ <;> simp only [ha', hb'] at h
          · exact hne_vy1_x2 h
          · exact hnzy1 h.symm
          · exact hnzy1 h.symm
          · exact hne_vy1_x2 h
        have hny2 : s(v, y₂) ∉ P.walk.toSubgraph.edgeSet := by
          rw [hmem_v]; rintro (h | h) <;> rcases hcd with ⟨ha', hb'⟩ | ⟨ha', hb'⟩ <;> simp only [ha', hb'] at h
          · exact hne_vy2_x2 h
          · exact hnzy2 h.symm
          · exact hnzy2 h.symm
          · exact hne_vy2_x2 h
        have hxP : s(v, x₂) ∈ P.walk.toSubgraph.edgeSet := (hmem_v x₂).mpr (hcd.imp (fun h => by rw [h.1]) (fun h => by rw [h.2]))
        have hzP : s(v, z₁) ∈ P.walk.toSubgraph.edgeSet ∨ s(v, z₂) ∈ P.walk.toSubgraph.edgeSet := by
          have : s(v, z) ∈ P.walk.toSubgraph.edgeSet := (hmem_v z).mpr (hcd.elim (fun h => Or.inr (by rw [h.2])) (fun h => Or.inl (by rw [h.1])))
          rcases hz with rfl | rfl; exact Or.inl this; exact Or.inr this
        simp only [↓reduceIte, not_false_eq_true, not_true_eq_false, false_and, and_false, true_and, and_true, or_self, true_or, or_true, false_or, or_false, Set.empty_union, Set.union_empty, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, true_implies, tri, hntwo, hxP, hzP, hny1, hny2]
      let mid : Gplus.Walk x₂ z := walk3 (le_addEdges G E hux₂.symm) (le_addEdges G E huw) (le_addEdges G E hwz)
      refine hsplice_ord x₂ z hcd mid (walk3_isPath _ _ _ hwx2n.symm hxz huz) (by
        intro t ht; simp only [mid, walk3, walk2, Walk.support_cons, Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl <;> simp) ?_
      rw [walk3_edgeSet, htri, htr_x2, htrz, Sym2.eq_swap (a := x₂) (b := u)]
      ext e; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨by rintro (rfl | rfl | rfl); exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr rfl),
             by rintro (rfl | rfl | rfl); exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr rfl)⟩
    have hY1Z : ∀ (z : V), (z = z₁ ∨ z = z₂) → G.Adj w z → v ≠ z → y₁ ≠ z →
        tr s(v, z) = s(w, z) → s(v, z) ≠ s(v, x₂) → s(v, z) ≠ s(v, y₂) →
        ((a = y₁ ∧ b = z) ∨ (a = z ∧ b = y₁)) →
        ∃ P' : PathPiece Gplus, P'.walk.toSubgraph.edgeSet = tri ∪ (tr '' P.walk.toSubgraph.edgeSet) := by
      intro z hz hwz hvz hy1z htrz hnzx hnzy2 hcd
      have htri : tri = {s(v, w)} := by
        have hnx2 : s(v, x₂) ∉ P.walk.toSubgraph.edgeSet := by
          rw [hmem_v]; rintro (h | h) <;> rcases hcd with ⟨ha', hb'⟩ | ⟨ha', hb'⟩ <;> simp only [ha', hb'] at h
          · exact hne_vy1_x2.symm h
          · exact hnzx h.symm
          · exact hnzx h.symm
          · exact hne_vy1_x2.symm h
        have hny2 : s(v, y₂) ∉ P.walk.toSubgraph.edgeSet := by
          rw [hmem_v]; rintro (h | h) <;> rcases hcd with ⟨ha', hb'⟩ | ⟨ha', hb'⟩ <;> simp only [ha', hb'] at h
          · exact hne_vy1_y2.symm h
          · exact hnzy2 h.symm
          · exact hnzy2 h.symm
          · exact hne_vy1_y2.symm h
        have hy1P : s(v, y₁) ∈ P.walk.toSubgraph.edgeSet := (hmem_v y₁).mpr (hcd.imp (fun h => by rw [h.1]) (fun h => by rw [h.2]))
        have hzP : s(v, z₁) ∈ P.walk.toSubgraph.edgeSet ∨ s(v, z₂) ∈ P.walk.toSubgraph.edgeSet := by
          have : s(v, z) ∈ P.walk.toSubgraph.edgeSet := (hmem_v z).mpr (hcd.elim (fun h => Or.inr (by rw [h.2])) (fun h => Or.inl (by rw [h.1])))
          rcases hz with rfl | rfl; exact Or.inl this; exact Or.inr this
        dsimp only [tri]; by_cases h2 : twoYZ <;> simp only [↓reduceIte, not_false_eq_true, not_true_eq_false, false_and, and_false, true_and, and_true, or_self, true_or, or_true, false_or, or_false, Set.empty_union, Set.union_empty, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, true_implies, h2, hy1P, hzP, hnx2, hny2]
      let mid : Gplus.Walk y₁ z := walk3 (le_addEdges G E hvy₁.symm) (le_addEdges G E hvw) (le_addEdges G E hwz)
      refine hsplice_ord y₁ z hcd mid (walk3_isPath _ _ _ hwy1n.symm hy1z hvz) (by
        intro t ht; simp only [mid, walk3, walk2, Walk.support_cons, Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl <;> simp) ?_
      rw [walk3_edgeSet, htri, htr_y1, htrz, Sym2.eq_swap (a := y₁) (b := v)]
      ext e; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨by rintro (rfl | rfl | rfl); exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr rfl),
             by rintro (rfl | rfl | rfl); exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr rfl)⟩
    have hY2Z : ∀ (z : V), (z = z₁ ∨ z = z₂) → G.Adj w z → u ≠ z → v ≠ z → y₂ ≠ z →
        tr s(v, z) = s(w, z) → s(v, z) ≠ s(v, x₂) → s(v, z) ≠ s(v, y₁) →
        ((a = y₂ ∧ b = z) ∨ (a = z ∧ b = y₂)) →
        ∃ P' : PathPiece Gplus, P'.walk.toSubgraph.edgeSet = tri ∪ (tr '' P.walk.toSubgraph.edgeSet) := by
      intro z hz hwz huz hvz hy2z htrz hnzx hnzy1 hcd
      have hnx2 : s(v, x₂) ∉ P.walk.toSubgraph.edgeSet := by
        rw [hmem_v]; rintro (h | h) <;> rcases hcd with ⟨ha', hb'⟩ | ⟨ha', hb'⟩ <;> simp only [ha', hb'] at h
        · exact hne_vy2_x2.symm h
        · exact hnzx h.symm
        · exact hnzx h.symm
        · exact hne_vy2_x2.symm h
      have hny1 : s(v, y₁) ∉ P.walk.toSubgraph.edgeSet := by
        rw [hmem_v]; rintro (h | h) <;> rcases hcd with ⟨ha', hb'⟩ | ⟨ha', hb'⟩ <;> simp only [ha', hb'] at h
        · exact hne_vy1_y2 h
        · exact hnzy1 h.symm
        · exact hnzy1 h.symm
        · exact hne_vy1_y2 h
      have hy2P : s(v, y₂) ∈ P.walk.toSubgraph.edgeSet := (hmem_v y₂).mpr (hcd.imp (fun h => by rw [h.1]) (fun h => by rw [h.2]))
      have hzP : s(v, z₁) ∈ P.walk.toSubgraph.edgeSet ∨ s(v, z₂) ∈ P.walk.toSubgraph.edgeSet := by
        have : s(v, z) ∈ P.walk.toSubgraph.edgeSet := (hmem_v z).mpr (hcd.elim (fun h => Or.inr (by rw [h.2])) (fun h => Or.inl (by rw [h.1])))
        rcases hz with rfl | rfl; exact Or.inl this; exact Or.inr this
      by_cases h2 : twoYZ
      · have htri : tri = {s(u, v), s(u, w)} := by simp only [↓reduceIte, not_false_eq_true, not_true_eq_false, false_and, and_false, true_and, and_true, or_self, true_or, or_true, false_or, or_false, Set.empty_union, Set.union_empty, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, true_implies, tri, h2, hy2P, hzP, hny1]
        let mid : Gplus.Walk y₂ z :=
          walk4 (le_addEdges G E hvy₂.symm) (le_addEdges G E huv.symm)
            (le_addEdges G E huw) (le_addEdges G E hwz)
        refine hsplice_ord y₂ z hcd mid
          (walk4_isPath _ _ _ _ huy2n.symm hwy2n.symm hy2z hvwn hvz huz) (by
            intro t ht; simp only [mid, walk4, walk3, walk2, Walk.support_cons, Walk.support_nil,
              List.mem_cons, List.not_mem_nil, or_false] at ht
            rcases ht with rfl | rfl | rfl | rfl | rfl <;> simp) ?_
        rw [walk4_edgeSet, htri, htr_y2, htrz, Sym2.eq_swap (a := y₂) (b := v), Sym2.eq_swap (a := v) (b := u)]
        ext e; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
        exact ⟨by rintro (rfl | rfl | rfl | rfl)
                  · exact Or.inr (Or.inl rfl)
                  · exact Or.inl (Or.inl rfl)
                  · exact Or.inl (Or.inr rfl)
                  · exact Or.inr (Or.inr rfl),
               by rintro ((rfl | rfl) | (rfl | rfl))
                  · exact Or.inr (Or.inl rfl)
                  · exact Or.inr (Or.inr (Or.inl rfl))
                  · exact Or.inl rfl
                  · exact Or.inr (Or.inr (Or.inr rfl))⟩
      · have htri : tri = {s(v, w)} := by simp only [↓reduceIte, not_false_eq_true, not_true_eq_false, false_and, and_false, true_and, and_true, or_self, true_or, or_true, false_or, or_false, Set.empty_union, Set.union_empty, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, true_implies, tri, h2, hy2P, hzP, hnx2]
        let mid : Gplus.Walk y₂ z := walk3 (le_addEdges G E hvy₂.symm) (le_addEdges G E hvw) (le_addEdges G E hwz)
        refine hsplice_ord y₂ z hcd mid (walk3_isPath _ _ _ hwy2n.symm hy2z hvz) (by
          intro t ht; simp only [mid, walk3, walk2, Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl | rfl | rfl <;> simp) ?_
        rw [walk3_edgeSet, htri, htr_y2, htrz, Sym2.eq_swap (a := y₂) (b := v)]
        ext e; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
        exact ⟨by rintro (rfl | rfl | rfl); exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr rfl),
               by rintro (rfl | rfl | rfl); exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr rfl)⟩
    have hYY : ((a = y₁ ∧ b = y₂) ∨ (a = y₂ ∧ b = y₁)) →
        ∃ P' : PathPiece Gplus, P'.walk.toSubgraph.edgeSet = tri ∪ (tr '' P.walk.toSubgraph.edgeSet) := by
      intro hcd
      have htri : tri = ∅ := by
        have hnx2 : s(v, x₂) ∉ P.walk.toSubgraph.edgeSet := by
          rw [hmem_v]; rintro (h | h) <;> rcases hcd with ⟨ha', hb'⟩ | ⟨ha', hb'⟩ <;> simp only [ha', hb'] at h
          · exact hne_vy1_x2.symm h
          · exact hne_vy2_x2.symm h
          · exact hne_vy2_x2.symm h
          · exact hne_vy1_x2.symm h
        have hnz1 : s(v, z₁) ∉ P.walk.toSubgraph.edgeSet := by
          rw [hmem_v]; rintro (h | h) <;> rcases hcd with ⟨ha', hb'⟩ | ⟨ha', hb'⟩ <;> simp only [ha', hb'] at h
          · exact hne_vy1_z1.symm h
          · exact hne_vy2_z1.symm h
          · exact hne_vy2_z1.symm h
          · exact hne_vy1_z1.symm h
        have hnz2 : s(v, z₂) ∉ P.walk.toSubgraph.edgeSet := by
          rw [hmem_v]; rintro (h | h) <;> rcases hcd with ⟨ha', hb'⟩ | ⟨ha', hb'⟩ <;> simp only [ha', hb'] at h
          · exact hne_vy1_z2.symm h
          · exact hne_vy2_z2.symm h
          · exact hne_vy2_z2.symm h
          · exact hne_vy1_z2.symm h
        dsimp only [tri]; by_cases h2 : twoYZ <;> simp only [↓reduceIte, not_false_eq_true, not_true_eq_false, false_and, and_false, true_and, and_true, or_self, true_or, or_true, false_or, or_false, Set.empty_union, Set.union_empty, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, true_implies, h2, hnx2, hnz1, hnz2]
      refine ⟨P, ?_⟩
      rw [htri, Set.empty_union, himg, hed]
      rcases hcd with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
      · congr 1; rw [ha', hb', htr_y1, htr_y2, Sym2.eq_swap (a := y₁) (b := v)]
      · congr 1; rw [ha', hb', htr_y1, htr_y2, Sym2.eq_swap (a := y₂) (b := v)]
    have hZZ : ((a = z₁ ∧ b = z₂) ∨ (a = z₂ ∧ b = z₁)) →
        ∃ P' : PathPiece Gplus, P'.walk.toSubgraph.edgeSet = tri ∪ (tr '' P.walk.toSubgraph.edgeSet) := by
      intro hcd
      have htri : tri = ∅ := by
        have hnx2 : s(v, x₂) ∉ P.walk.toSubgraph.edgeSet := by
          rw [hmem_v]; rintro (h | h) <;> rcases hcd with ⟨ha', hb'⟩ | ⟨ha', hb'⟩ <;> simp only [ha', hb'] at h
          · exact hne_vx2_vz1 h
          · exact hne_vx2_vz2 h
          · exact hne_vx2_vz2 h
          · exact hne_vx2_vz1 h
        have hny1 : s(v, y₁) ∉ P.walk.toSubgraph.edgeSet := by
          rw [hmem_v]; rintro (h | h) <;> rcases hcd with ⟨ha', hb'⟩ | ⟨ha', hb'⟩ <;> simp only [ha', hb'] at h
          · exact hne_vy1_z1 h
          · exact hne_vy1_z2 h
          · exact hne_vy1_z2 h
          · exact hne_vy1_z1 h
        have hny2 : s(v, y₂) ∉ P.walk.toSubgraph.edgeSet := by
          rw [hmem_v]; rintro (h | h) <;> rcases hcd with ⟨ha', hb'⟩ | ⟨ha', hb'⟩ <;> simp only [ha', hb'] at h
          · exact hne_vy2_z1 h
          · exact hne_vy2_z2 h
          · exact hne_vy2_z2 h
          · exact hne_vy2_z1 h
        dsimp only [tri]; by_cases h2 : twoYZ <;> simp only [↓reduceIte, not_false_eq_true, not_true_eq_false, false_and, and_false, true_and, and_true, or_self, true_or, or_true, false_or, or_false, Set.empty_union, Set.union_empty, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, true_implies, h2, hnx2, hny1, hny2]
      let mid : Gplus.Walk z₁ z₂ := walk2 (le_addEdges G E hwz₁.symm) (le_addEdges G E hwz₂)
      refine hsplice_ord z₁ z₂ hcd mid (walk2_isPath _ _ hz12) (by
        intro t ht; simp only [mid, walk2, Walk.support_cons, Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl <;> simp) ?_
      rw [walk2_edgeSet, htri, Set.empty_union, htr_z1, htr_z2, Sym2.eq_swap (a := z₁) (b := w)]
    rcases ha_in with ha | ha | ha | ha | ha <;> rcases hb_in with hb | hb | hb | hb | hb
    · exact absurd (ha.trans hb.symm) hab
    · exact hXY y₁ (Or.inl rfl) hvy₁ huy1n hx2y1 htr_y1 hne_vy1_x2 hne_vy1_z1 hne_vy1_z2 (Or.inl ⟨ha, hb⟩)
    · exact hXY y₂ (Or.inr rfl) hvy₂ huy2n hx2y2 htr_y2 hne_vy2_x2 hne_vy2_z1 hne_vy2_z2 (Or.inl ⟨ha, hb⟩)
    · exact hXZ z₁ (Or.inl rfl) hwz₁ huz1n hx2z1 htr_z1 hne_vy1_z1.symm hne_vy2_z1.symm (Or.inl ⟨ha, hb⟩)
    · exact hXZ z₂ (Or.inr rfl) hwz₂ huz2n hx2z2 htr_z2 hne_vy1_z2.symm hne_vy2_z2.symm (Or.inl ⟨ha, hb⟩)
    · exact hXY y₁ (Or.inl rfl) hvy₁ huy1n hx2y1 htr_y1 hne_vy1_x2 hne_vy1_z1 hne_vy1_z2 (Or.inr ⟨ha, hb⟩)
    · exact absurd (ha.trans hb.symm) hab
    · exact hYY (Or.inl ⟨ha, hb⟩)
    · exact hY1Z z₁ (Or.inl rfl) hwz₁ hvz1n hy1z1 htr_z1 hne_vx2_vz1.symm hne_vy2_z1.symm (Or.inl ⟨ha, hb⟩)
    · exact hY1Z z₂ (Or.inr rfl) hwz₂ hvz2n hy1z2 htr_z2 hne_vx2_vz2.symm hne_vy2_z2.symm (Or.inl ⟨ha, hb⟩)
    · exact hXY y₂ (Or.inr rfl) hvy₂ huy2n hx2y2 htr_y2 hne_vy2_x2 hne_vy2_z1 hne_vy2_z2 (Or.inr ⟨ha, hb⟩)
    · exact hYY (Or.inr ⟨ha, hb⟩)
    · exact absurd (ha.trans hb.symm) hab
    · exact hY2Z z₁ (Or.inl rfl) hwz₁ huz1n hvz1n hy2z1 htr_z1 hne_vx2_vz1.symm hne_vy1_z1.symm (Or.inl ⟨ha, hb⟩)
    · exact hY2Z z₂ (Or.inr rfl) hwz₂ huz2n hvz2n hy2z2 htr_z2 hne_vx2_vz2.symm hne_vy1_z2.symm (Or.inl ⟨ha, hb⟩)
    · exact hXZ z₁ (Or.inl rfl) hwz₁ huz1n hx2z1 htr_z1 hne_vy1_z1.symm hne_vy2_z1.symm (Or.inr ⟨ha, hb⟩)
    · exact hY1Z z₁ (Or.inl rfl) hwz₁ hvz1n hy1z1 htr_z1 hne_vx2_vz1.symm hne_vy2_z1.symm (Or.inr ⟨ha, hb⟩)
    · exact hY2Z z₁ (Or.inl rfl) hwz₁ huz1n hvz1n hy2z1 htr_z1 hne_vx2_vz1.symm hne_vy1_z1.symm (Or.inr ⟨ha, hb⟩)
    · exact absurd (ha.trans hb.symm) hab
    · exact hZZ (Or.inl ⟨ha, hb⟩)
    · exact hXZ z₂ (Or.inr rfl) hwz₂ huz2n hx2z2 htr_z2 hne_vy1_z2.symm hne_vy2_z2.symm (Or.inr ⟨ha, hb⟩)
    · exact hY1Z z₂ (Or.inr rfl) hwz₂ hvz2n hy1z2 htr_z2 hne_vx2_vz2.symm hne_vy2_z2.symm (Or.inr ⟨ha, hb⟩)
    · exact hY2Z z₂ (Or.inr rfl) hwz₂ huz2n hvz2n hy2z2 htr_z2 hne_vx2_vz2.symm hne_vy1_z2.symm (Or.inr ⟨ha, hb⟩)
    · exact hZZ (Or.inr ⟨ha, hb⟩)
    · exact absurd (ha.trans hb.symm) hab

/-- `C₅` Subcase B2: triangle `uvw` of degree-4 vertices with 6 distinct outer neighbors
    `x₁, x₂, y₁, y₂, z₁, z₂`, where `ux₁` is NOT a cut-edge of `G`. -/
private lemma c5_non_cut_edge {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hMax : ∀ z, G.degree z ≤ 5) (ih : SmallerFloor (Fintype.card V))
    (u v w x₁ x₂ y₁ y₂ z₁ z₂ : V)
    (huv : G.Adj u v) (huw : G.Adj u w) (hvw : G.Adj v w)
    (hdu : G.degree u = 4) (hdv : G.degree v = 4) (hdw : G.degree w = 4)
    (hux₁ : G.Adj u x₁) (hux₂ : G.Adj u x₂)
    (hvy₁ : G.Adj v y₁) (hvy₂ : G.Adj v y₂)
    (hwz₁ : G.Adj w z₁) (hwz₂ : G.Adj w z₂)
    (hdist : ([u, v, w, x₁, x₂, y₁, y₂, z₁, z₂] : List V).Nodup)
    (hnot_cut : (delEdges G {s(u, x₁)}).Connected) :
    IsFloorGood G := by
  classical
  have ⟨hNu, hNv, hNw, hinc⟩ :=
    c5_triangle_inc G u v w x₁ x₂ y₁ y₂ z₁ z₂ huv huw hvw hdu hdv hdw hux₁ hux₂ hvy₁ hvy₂ hwz₁ hwz₂ hdist
  have hdist8 : ([u, v, w, x₂, y₁, y₂, z₁, z₂] : List V).Nodup := by
    have hnd := hdist
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
      not_false_eq_true, and_true, ← ne_eq] at hnd ⊢
    rcases hnd with ⟨h1, h2, h3, _, h5, h6, h7, h8⟩
    exact ⟨⟨h1.1, h1.2.1, h1.2.2.2⟩, ⟨h2.1, h2.2.2⟩, h3.2, h5, h6, h7, h8⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    not_false_eq_true, and_true, ← ne_eq] at hdist
  rcases hdist with ⟨⟨huvn, huwn, hux1n, hux2n, huy1n, huy2n, huz1n, huz2n⟩,
    ⟨hvwn, hvx1n, hvx2n, hvy1n, hvy2n, hvz1n, hvz2n⟩,
    ⟨hwx1n, hwx2n, hwy1n, hwy2n, hwz1n, hwz2n⟩,
    ⟨hx12, hx1y1, hx1y2, hx1z1, hx1z2⟩, ⟨hx2y1, hx2y2, hx2z1, hx2z2⟩,
    ⟨hy12, hy1z1, hy1z2⟩, ⟨hy2z1, hy2z2⟩, hz12⟩
  let S : Set V := {t : V | t ≠ u ∧ t ≠ w}
  let E : Set (Sym2 V) := {s(v, x₂), s(v, z₁), s(v, z₂)}
  let G' : SimpleGraph S := induceAdd G S E
  have hvS : v ∈ S := ⟨huvn.symm, hvwn⟩
  have hx2S : x₂ ∈ S := ⟨hux2n.symm, hwx2n.symm⟩
  have hy1S : y₁ ∈ S := ⟨huy1n.symm, hwy1n.symm⟩
  have hy2S : y₂ ∈ S := ⟨huy2n.symm, hwy2n.symm⟩
  have hz1S : z₁ ∈ S := ⟨huz1n.symm, hwz1n.symm⟩
  have hz2S : z₂ ∈ S := ⟨huz2n.symm, hwz2n.symm⟩
  have hG'_conn : G'.Connected := by
    have : Nonempty S := ⟨⟨v, hvS⟩⟩
    have hvx2' : G'.Adj ⟨v, hvS⟩ ⟨x₂, hx2S⟩ := ⟨ne_of_apply_ne Subtype.val hvx2n, Or.inr (Or.inl rfl)⟩
    have hvz1' : G'.Adj ⟨v, hvS⟩ ⟨z₁, hz1S⟩ := ⟨ne_of_apply_ne Subtype.val hvz1n, Or.inr (Or.inr (Or.inl rfl))⟩
    have hvz2' : G'.Adj ⟨v, hvS⟩ ⟨z₂, hz2S⟩ := ⟨ne_of_apply_ne Subtype.val hvz2n, Or.inr (Or.inr (Or.inr rfl))⟩
    have hto_v : ∀ t : S, G'.Reachable t ⟨v, hvS⟩ := by
      intro t
      obtain ⟨p⟩ := hnot_cut t.val v
      have hwalk : ∀ {a b : V} (q : (delEdges G {s(u, x₁)}).Walk a b),
          (ha : a ∈ S) → (b = u ∨ b = v ∨ b = w) → G'.Reachable ⟨a, ha⟩ ⟨v, hvS⟩ := by
        intro a b q
        induction q with
        | nil =>
          intro ha hb
          rcases hb with rfl | rfl | rfl
          · exact absurd rfl ha.1
          · exact SimpleGraph.Reachable.rfl
          · exact absurd rfl ha.2
        | @cons a c b hac rest ihq =>
          intro ha hb
          have hacG : G.Adj a c := hac.1
          have hac_ne : s(a, c) ≠ s(u, x₁) := hac.2
          by_cases hcS : c ∈ S
          · exact (Adj.reachable (show G'.Adj ⟨a, ha⟩ ⟨c, hcS⟩ from
              ⟨ne_of_apply_ne Subtype.val hacG.ne, Or.inl hacG⟩)).trans (ihq hcS hb)
          · have hcuw : c = u ∨ c = w := by
              by_cases h1 : c = u; exact Or.inl h1
              by_cases h2 : c = w; exact Or.inr h2
              exact absurd ⟨h1, h2⟩ hcS
            rcases hcuw with rfl | rfl
            · rcases (hNu a).mp hacG.symm with h | h | h | h
              · exact (Subtype.ext h : (⟨a, ha⟩ : S) = ⟨v, hvS⟩) ▸ SimpleGraph.Reachable.rfl
              · exact absurd h ha.2
              · exact absurd (by rw [h, Sym2.eq_swap]) hac_ne
              · exact (Subtype.ext h : (⟨a, ha⟩ : S) = ⟨x₂, hx2S⟩) ▸ hvx2'.symm.reachable
            · rcases (hNw a).mp hacG.symm with h | h | h | h
              · exact absurd h ha.1
              · exact (Subtype.ext h : (⟨a, ha⟩ : S) = ⟨v, hvS⟩) ▸ SimpleGraph.Reachable.rfl
              · exact (Subtype.ext h : (⟨a, ha⟩ : S) = ⟨z₁, hz1S⟩) ▸ hvz1'.symm.reachable
              · exact (Subtype.ext h : (⟨a, ha⟩ : S) = ⟨z₂, hz2S⟩) ▸ hvz2'.symm.reachable
      exact hwalk p t.property (Or.inr (Or.inl rfl))
    exact ⟨fun a b => (hto_v a).trans (hto_v b).symm⟩
  have hG'_deg : ∀ t : S, G'.degree t ≤ 5 := by
    intro t
    by_cases htv : t = ⟨v, hvS⟩
    · subst htv
      have hsub : G'.neighborFinset ⟨v, hvS⟩ ⊆
          ({⟨x₂, hx2S⟩, ⟨y₁, hy1S⟩, ⟨y₂, hy2S⟩, ⟨z₁, hz1S⟩, ⟨z₂, hz2S⟩} : Finset S) := by
        intro a ha
        have hadj : G'.Adj ⟨v, hvS⟩ a := (mem_neighborFinset G' _ _).mp ha
        rcases hadj.2 with hG | hE
        · rcases (hNv a.val).mp hG with h | h | h | h
          · exact absurd h a.property.1
          · exact absurd h a.property.2
          · simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, h, true_or, or_true]
          · simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, h, true_or, or_true]
        · simp only [E, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff',
            Prod.mk.injEq, Prod.swap_prod_mk] at hE
          rcases hE with (⟨_, h⟩ | ⟨h, _⟩) | (⟨_, h⟩ | ⟨h, _⟩) | (⟨_, h⟩ | ⟨h, _⟩)
          · simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, h, true_or, or_true]
          · exact absurd h hvx2n
          · simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, h, true_or, or_true]
          · exact absurd h hvz1n
          · simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, h, true_or, or_true]
          · exact absurd h hvz2n
      rw [← G'.card_neighborFinset_eq_degree]
      calc (G'.neighborFinset ⟨v, hvS⟩).card
          ≤ ({⟨x₂, hx2S⟩, ⟨y₁, hy1S⟩, ⟨y₂, hy2S⟩, ⟨z₁, hz1S⟩, ⟨z₂, hz2S⟩} : Finset S).card := Finset.card_le_card hsub
        _ ≤ 5 := by
            have h1 := Finset.card_insert_le (⟨x₂, hx2S⟩ : S) {⟨y₁, hy1S⟩, ⟨y₂, hy2S⟩, ⟨z₁, hz1S⟩, ⟨z₂, hz2S⟩}
            have h2 := Finset.card_insert_le (⟨y₁, hy1S⟩ : S) {⟨y₂, hy2S⟩, ⟨z₁, hz1S⟩, ⟨z₂, hz2S⟩}
            have h3 := Finset.card_insert_le (⟨y₂, hy2S⟩ : S) {⟨z₁, hz1S⟩, ⟨z₂, hz2S⟩}
            have h4 := Finset.card_le_two (a := (⟨z₁, hz1S⟩ : S)) (b := ⟨z₂, hz2S⟩)
            omega
    · by_cases htx2 : t = ⟨x₂, hx2S⟩
      · subst htx2
        have hle := degree_induce_add_le G G' ⟨x₂, hx2S⟩ {u} {⟨v, hvS⟩}
          (by intro a ha; simp only [Finset.mem_singleton] at ha; subst ha; exact ⟨hux₂.symm, fun h => h.1 rfl⟩)
          (by intro a ha hnot; rcases ha.2 with h1 | h2; exact absurd h1 hnot
              simp only [E, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff',
                Prod.mk.injEq, Prod.swap_prod_mk] at h2
              rcases h2 with (⟨h, _⟩ | ⟨_, h⟩) | (⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩)
              · exact absurd h hvx2n.symm
              · exact Finset.mem_singleton.mpr (Subtype.ext h)
              · exact absurd h hvx2n.symm
              · exact absurd h hx2z1
              · exact absurd h hvx2n.symm
              · exact absurd h hx2z2)
        simp only [Finset.card_singleton] at hle; have := hMax x₂; omega
      · by_cases htz1 : t = ⟨z₁, hz1S⟩
        · subst htz1
          have hle := degree_induce_add_le G G' ⟨z₁, hz1S⟩ {w} {⟨v, hvS⟩}
            (by intro a ha; simp only [Finset.mem_singleton] at ha; subst ha; exact ⟨hwz₁.symm, fun h => h.2 rfl⟩)
            (by intro a ha hnot; rcases ha.2 with h1 | h2; exact absurd h1 hnot
                simp only [E, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff',
                  Prod.mk.injEq, Prod.swap_prod_mk] at h2
                rcases h2 with (⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨_, h⟩) | (⟨h, _⟩ | ⟨h, _⟩)
                · exact absurd h hvz1n.symm
                · exact absurd h hx2z1.symm
                · exact absurd h hvz1n.symm
                · exact Finset.mem_singleton.mpr (Subtype.ext h)
                · exact absurd h hvz1n.symm
                · exact absurd h hz12)
          simp only [Finset.card_singleton] at hle; have := hMax z₁; omega
        · by_cases htz2 : t = ⟨z₂, hz2S⟩
          · subst htz2
            have hle := degree_induce_add_le G G' ⟨z₂, hz2S⟩ {w} {⟨v, hvS⟩}
              (by intro a ha; simp only [Finset.mem_singleton] at ha; subst ha; exact ⟨hwz₂.symm, fun h => h.2 rfl⟩)
              (by intro a ha hnot; rcases ha.2 with h1 | h2; exact absurd h1 hnot
                  simp only [E, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff',
                    Prod.mk.injEq, Prod.swap_prod_mk] at h2
                  rcases h2 with (⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨_, h⟩)
                  · exact absurd h hvz2n.symm
                  · exact absurd h hx2z2.symm
                  · exact absurd h hvz2n.symm
                  · exact absurd h hz12.symm
                  · exact absurd h hvz2n.symm
                  · exact Finset.mem_singleton.mpr (Subtype.ext h))
            simp only [Finset.card_singleton] at hle; have := hMax z₂; omega
          · have hle := degree_induce_add_le G G' t ∅ ∅ (by simp)
              (by intro a ha hnot; rcases ha.2 with h1 | h2; exact absurd h1 hnot
                  simp only [E, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff',
                    Prod.mk.injEq, Prod.swap_prod_mk] at h2
                  rcases h2 with (⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩)
                  · exact absurd (Subtype.ext h) htv
                  · exact absurd (Subtype.ext h) htx2
                  · exact absurd (Subtype.ext h) htv
                  · exact absurd (Subtype.ext h) htz1
                  · exact absurd (Subtype.ext h) htv
                  · exact absurd (Subtype.ext h) htz2)
            simp only [Finset.card_empty] at hle; have := hMax t.val; omega
  have hcardS : Fintype.card S + 2 = Fintype.card V := card_subtype_ne2 huwn
  have hV8 : 8 ≤ Fintype.card V := by
    have h := hdist8.length_le_card; simpa using h
  obtain ⟨L', hL'_dec, hL'_len⟩ :=
    isFloorGood_of_isFloorOrExc (ih S G' (by omega) hG'_conn hG'_deg) (not_isExc5_of_card_ge_6 G' (by omega))
  let Gplus := addEdges G E
  obtain ⟨M, hM_len, hM_pd, hM_edge, hM_supp, _⟩ :=
    lift_induced_decomp (induceAdd_map_addEdges G S E) hL'_dec
  have hM_union : edgeUnion M = {e ∈ G.edgeSet | u ∉ e ∧ w ∉ e} ∪ E := by
    have hEq := edgeSet_induceAdd_ne2 G u w E (by
      intro e he; rcases he with rfl | rfl | rfl
      · simp [huvn, hux2n, hvwn.symm, hwx2n, hvx2n]
      · simp [huvn, huz1n, hvwn.symm, hwz1n, hvz1n]
      · simp [huvn, huz2n, hvwn.symm, hwz2n, hvz2n])
    rw [hM_edge]; exact hEq
  have hM_v : ∀ t : V, s(v, t) ∈ edgeUnion M → t = x₂ ∨ t = y₁ ∨ t = y₂ ∨ t = z₁ ∨ t = z₂ := by
    intro t ht; rw [hM_union] at ht
    rcases ht with ⟨hG, hnu, hnw⟩ | (hEq | hEq | hEq)
    · rcases (hNv t).mp hG with rfl | rfl | rfl | rfl
      · exact absurd (Sym2.mem_mk_right _ _) hnu
      · exact absurd (Sym2.mem_mk_right _ _) hnw
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
    · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hEq
      rcases hEq with ⟨_, h⟩ | ⟨h, _⟩; exact Or.inl h; exact absurd h hvx2n
    · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hEq
      rcases hEq with ⟨_, h⟩ | ⟨h, _⟩; exact Or.inr (Or.inr (Or.inr (Or.inl h))); exact absurd h hvz1n
    · simp only [Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hEq
      rcases hEq with ⟨_, h⟩ | ⟨h, _⟩; exact Or.inr (Or.inr (Or.inr (Or.inr h))); exact absurd h hvz2n
  let tr : Sym2 V → Sym2 V := fun e =>
    if e = s(v, x₂) then s(u, x₂)
    else if e = s(v, z₁) then s(w, z₁)
    else if e = s(v, z₂) then s(w, z₂)
    else e
  let twoYZ : Prop :=
    (∃ P ∈ M, s(v, y₁) ∈ P.walk.toSubgraph.edgeSet ∧
      (s(v, z₁) ∈ P.walk.toSubgraph.edgeSet ∨ s(v, z₂) ∈ P.walk.toSubgraph.edgeSet)) ∧
    (∃ P ∈ M, s(v, y₂) ∈ P.walk.toSubgraph.edgeSet ∧
      (s(v, z₁) ∈ P.walk.toSubgraph.edgeSet ∨ s(v, z₂) ∈ P.walk.toSubgraph.edgeSet))
  let triOf (P : PathPiece Gplus) : Set (Sym2 V) :=
    if twoYZ then
      (if s(v, y₁) ∈ P.walk.toSubgraph.edgeSet ∧
          (s(v, z₁) ∈ P.walk.toSubgraph.edgeSet ∨ s(v, z₂) ∈ P.walk.toSubgraph.edgeSet)
       then {s(v, w)} else ∅) ∪
      (if s(v, y₂) ∈ P.walk.toSubgraph.edgeSet ∧
          (s(v, z₁) ∈ P.walk.toSubgraph.edgeSet ∨ s(v, z₂) ∈ P.walk.toSubgraph.edgeSet)
       then {s(u, v), s(u, w)} else ∅)
    else
      (if s(v, x₂) ∈ P.walk.toSubgraph.edgeSet ∧
          (s(v, z₁) ∈ P.walk.toSubgraph.edgeSet ∨ s(v, z₂) ∈ P.walk.toSubgraph.edgeSet)
       then {s(u, w)}
       else if s(v, x₂) ∈ P.walk.toSubgraph.edgeSet then {s(u, v)} else ∅) ∪
      (if (s(v, y₁) ∈ P.walk.toSubgraph.edgeSet ∨ s(v, y₂) ∈ P.walk.toSubgraph.edgeSet) ∧
          (s(v, z₁) ∈ P.walk.toSubgraph.edgeSet ∨ s(v, z₂) ∈ P.walk.toSubgraph.edgeSet)
       then {s(v, w)} else ∅)
  have hdeg_P_v : ∀ (P : PathPiece Gplus) (a b c : V),
      s(v, a) ∈ P.walk.toSubgraph.edgeSet → s(v, b) ∈ P.walk.toSubgraph.edgeSet →
      s(v, c) ∈ P.walk.toSubgraph.edgeSet → a ≠ b → a ≠ c → b ≠ c → False := by
    intro P a b c ha hb hc hab hac hbc
    have hvP : v ∈ P.walk.support := fst_mem_supp_of_edge P.walk ha
    rcases decompose_path_at_vertex P v hvP with
      ⟨d, _, _, rest, _, hv_nr, _, hed⟩ |
      ⟨d₁, d₂, _, _, p₁, p₂, _, _, _, hv_n1, hv_n2, _, _, _, hed⟩
    · have h1 : s(v, a) = s(v, d) := (hed ▸ ha).resolve_right (fun h => hv_nr (fst_mem_supp_of_edge rest h))
      have h2 : s(v, b) = s(v, d) := (hed ▸ hb).resolve_right (fun h => hv_nr (fst_mem_supp_of_edge rest h))
      have hEq := h1.trans h2.symm
      simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hEq
      rcases hEq with ⟨_, h⟩ | ⟨h1', h2'⟩; exact hab h; exact hab (h2'.trans h1')
    · have hmem : ∀ t : V, s(v, t) ∈ P.walk.toSubgraph.edgeSet → t = d₁ ∨ t = d₂ := by
        intro t ht
        have ht' : s(v, t) = s(d₁, v) ∨ s(v, t) = s(v, d₂) := by
          rw [hed] at ht
          rcases ht with (h | h) | (h | h)
          · exact Or.inl h
          · exact Or.inr h
          · exact absurd (fst_mem_supp_of_edge p₁ h) hv_n1
          · exact absurd (fst_mem_supp_of_edge p₂ h) hv_n2
        rcases ht' with h | h <;>
        · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
          rcases h with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
          all_goals first
            | exact Or.inl h2' | exact Or.inr h2' | exact Or.inl (h2'.trans h1')
            | exact Or.inr (h2'.trans h1')
      rcases hmem a ha with rfl | rfl <;> rcases hmem b hb with h1 | h1 <;> rcases hmem c hc with h2 | h2
      all_goals first
        | exact hab h1.symm | exact hac h2.symm | exact hbc (h1.trans h2.symm)
  have htwo_disj_all : ∀ P ∈ M, twoYZ → s(v, x₂) ∈ P.walk.toSubgraph.edgeSet →
      s(v, y₁) ∉ P.walk.toSubgraph.edgeSet ∧ s(v, y₂) ∉ P.walk.toSubgraph.edgeSet ∧
      s(v, z₁) ∉ P.walk.toSubgraph.edgeSet ∧ s(v, z₂) ∉ P.walk.toSubgraph.edgeSet := by
    intro P hPM ⟨⟨P₁, hP1M, hy1P1, hzP1⟩, ⟨P₂, hP2M, hy2P2, hzP2⟩⟩ hxP
    have hdisj_of_ne : ∀ {A B : PathPiece Gplus}, A ∈ M → B ∈ M → A ≠ B →
        Disjoint A.walk.toSubgraph.edgeSet B.walk.toSubgraph.edgeSet := by
      intro A B hA hB hne
      have hpw := List.pairwise_iff_getElem.mp hM_pd
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hA
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hB
      rcases lt_trichotomy i j with hij | rfl | hij
      · exact hpw i j hi hj hij
      · exact absurd rfl hne
      · exact (hpw j i hj hi hij).symm
    have hP_ne_P1 : P ≠ P₁ := by
      intro hEq; subst hEq
      rcases hzP1 with hz | hz
      · exact hdeg_P_v P x₂ y₁ z₁ hxP hy1P1 hz hx2y1 hx2z1 hy1z1
      · exact hdeg_P_v P x₂ y₁ z₂ hxP hy1P1 hz hx2y1 hx2z2 hy1z2
    have hP_ne_P2 : P ≠ P₂ := by
      intro hEq; subst hEq
      rcases hzP2 with hz | hz
      · exact hdeg_P_v P x₂ y₂ z₁ hxP hy2P2 hz hx2y2 hx2z1 hy2z1
      · exact hdeg_P_v P x₂ y₂ z₂ hxP hy2P2 hz hx2y2 hx2z2 hy2z2
    have hP1_ne_P2 : P₁ ≠ P₂ := by
      intro hEq; subst hEq
      rcases hzP1 with hz | hz
      · exact hdeg_P_v P₁ y₁ y₂ z₁ hy1P1 hy2P2 hz hy12 hy1z1 hy2z1
      · exact hdeg_P_v P₁ y₁ y₂ z₂ hy1P1 hy2P2 hz hy12 hy1z2 hy2z2
    have hny1 : s(v, y₁) ∉ P.walk.toSubgraph.edgeSet := fun h =>
      Set.disjoint_left.mp (hdisj_of_ne hPM hP1M hP_ne_P1) h hy1P1
    have hny2 : s(v, y₂) ∉ P.walk.toSubgraph.edgeSet := fun h =>
      Set.disjoint_left.mp (hdisj_of_ne hPM hP2M hP_ne_P2) h hy2P2
    have hnz12 : s(v, z₁) ∉ P.walk.toSubgraph.edgeSet ∧ s(v, z₂) ∉ P.walk.toSubgraph.edgeSet := by
      have hd12 := hdisj_of_ne hP1M hP2M hP1_ne_P2
      rcases hzP1 with hz1 | hz1 <;> rcases hzP2 with hz2 | hz2
      · exact absurd hz2 (Set.disjoint_left.mp hd12 hz1)
      · exact ⟨fun h => Set.disjoint_left.mp (hdisj_of_ne hPM hP1M hP_ne_P1) h hz1,
               fun h => Set.disjoint_left.mp (hdisj_of_ne hPM hP2M hP_ne_P2) h hz2⟩
      · exact ⟨fun h => Set.disjoint_left.mp (hdisj_of_ne hPM hP2M hP_ne_P2) h hz2,
               fun h => Set.disjoint_left.mp (hdisj_of_ne hPM hP1M hP_ne_P1) h hz1⟩
      · exact absurd hz2 (Set.disjoint_left.mp hd12 hz1)
    exact ⟨hny1, hny2, hnz12.1, hnz12.2⟩
  have hlift_ex : ∀ P : {P // P ∈ M}, ∃ P' : PathPiece Gplus,
      P'.walk.toSubgraph.edgeSet = triOf P.val ∪ (tr '' P.val.walk.toSubgraph.edgeSet) := by
    intro ⟨P, hPM⟩
    obtain ⟨P', hP'⟩ := c5_b2_lift_piece G u v w x₂ y₁ y₂ z₁ z₂ huv huw hvw hux₂ hvy₁ hvy₂ hwz₁ hwz₂ hdist8 E
      twoYZ P (hM_supp P hPM) (fun t ht => hM_v t (by rw [mem_edgeUnion]; exact ⟨P, hPM, ht⟩))
      (htwo_disj_all P hPM)
    refine ⟨P', hP'.trans ?_⟩
    congr!
  let liftF (P : {P // P ∈ M}) : PathPiece Gplus := Classical.choose (hlift_ex P)
  have hliftF_ed (P : {P // P ∈ M}) :
      (liftF P).walk.toSubgraph.edgeSet = triOf P.val ∪ (tr '' P.val.walk.toSubgraph.edgeSet) :=
    Classical.choose_spec (hlift_ex P)
  let M' : List (PathPiece Gplus) := M.attach.map liftF
  have hM'_len : M'.length = M.length := by simp [M']
  have hne_vx2_vz1 : s(v, x₂) ≠ s(v, z₁) := fun h => by
    simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
    rcases h with ⟨_, h⟩ | ⟨h, _⟩; exact hx2z1 h; exact hvz1n h
  have hne_vx2_vz2 : s(v, x₂) ≠ s(v, z₂) := fun h => by
    simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
    rcases h with ⟨_, h⟩ | ⟨h, _⟩; exact hx2z2 h; exact hvz2n h
  have hne_vz1_vz2 : s(v, z₁) ≠ s(v, z₂) := fun h => by
    simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
    rcases h with ⟨_, h⟩ | ⟨h, _⟩; exact hz12 h; exact hvz2n h
  have htr_x2 : tr s(v, x₂) = s(u, x₂) := by simp [tr]
  have htr_z1 : tr s(v, z₁) = s(w, z₁) := by simp [tr, hne_vx2_vz1.symm]
  have htr_z2 : tr s(v, z₂) = s(w, z₂) := by simp [tr, hne_vx2_vz2.symm, hne_vz1_vz2.symm]
  have htr_not_E : ∀ e ∈ edgeUnion M, e ∉ E → tr e = e := by
    intro e _ hne
    have h1 : e ≠ s(v, x₂) := fun h => hne (h ▸ Or.inl rfl)
    have h2 : e ≠ s(v, z₁) := fun h => hne (h ▸ Or.inr (Or.inl rfl))
    have h3 : e ≠ s(v, z₂) := fun h => hne (h ▸ Or.inr (Or.inr rfl))
    simp only [tr, h1, h2, h3, ↓reduceIte]
  have htr_inj : Set.InjOn tr (edgeUnion M) := by
    intro e₁ he1 e₂ he2 hEq
    have hnot_uw : ∀ e ∈ edgeUnion M, e ∉ E → u ∉ e ∧ w ∉ e := by
      intro e he hne; rw [hM_union] at he; exact (he.resolve_right hne).2
    by_cases h1 : e₁ ∈ E <;> by_cases h2 : e₂ ∈ E
    · rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl
      all_goals try rfl
      all_goals (
        try rw [htr_x2] at hEq
        try rw [htr_z1] at hEq
        try rw [htr_z2] at hEq
        simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hEq
        rcases hEq with ⟨ha, hb⟩ | ⟨ha, hb⟩
        all_goals first
          | exact absurd ha huwn | exact absurd ha huwn.symm | exact absurd hb hz12
          | exact absurd hb hz12.symm | exact absurd ha huz1n | exact absurd ha huz2n
          | exact absurd ha hwx2n | exact absurd ha hwz1n | exact absurd ha hwz2n)
    · rw [htr_not_E e₂ he2 h2] at hEq
      have huw2 := hnot_uw e₂ he2 h2
      rcases h1 with rfl | rfl | rfl
      · rw [htr_x2] at hEq; exact absurd (hEq ▸ Sym2.mem_mk_left _ _) huw2.1
      · rw [htr_z1] at hEq; exact absurd (hEq ▸ Sym2.mem_mk_left _ _) huw2.2
      · rw [htr_z2] at hEq; exact absurd (hEq ▸ Sym2.mem_mk_left _ _) huw2.2
    · rw [htr_not_E e₁ he1 h1] at hEq
      have huw1 := hnot_uw e₁ he1 h1
      rcases h2 with rfl | rfl | rfl
      · rw [htr_x2] at hEq; exact absurd (hEq.symm ▸ Sym2.mem_mk_left _ _) huw1.1
      · rw [htr_z1] at hEq; exact absurd (hEq.symm ▸ Sym2.mem_mk_left _ _) huw1.2
      · rw [htr_z2] at hEq; exact absurd (hEq.symm ▸ Sym2.mem_mk_left _ _) huw1.2
    · rwa [htr_not_E e₁ he1 h1, htr_not_E e₂ he2 h2] at hEq
  have htr_image_M : tr '' edgeUnion M = G.edgeSet \ {s(u, v), s(u, w), s(v, w), s(u, x₁)} := by
    have hnot_vx2 : ¬ G.Adj v x₂ := fun h => by
      rcases (hNv x₂).mp h with h' | h' | h' | h'
      exact hux2n.symm h'; exact hwx2n.symm h'; exact hx2y1 h'; exact hx2y2 h'
    have hnot_vz1 : ¬ G.Adj v z₁ := fun h => by
      rcases (hNv z₁).mp h with h' | h' | h' | h'
      exact huz1n.symm h'; exact hwz1n.symm h'; exact hy1z1.symm h'; exact hy2z1.symm h'
    have hnot_vz2 : ¬ G.Adj v z₂ := fun h => by
      rcases (hNv z₂).mp h with h' | h' | h' | h'
      exact huz2n.symm h'; exact hwz2n.symm h'; exact hy1z2.symm h'; exact hy2z2.symm h'
    ext e; simp only [Set.mem_image, Set.mem_diff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨e', he', rfl⟩
      by_cases hE : e' ∈ E
      · rcases hE with rfl | rfl | rfl
        · rw [htr_x2]; refine ⟨hux₂, ?_⟩
          rintro (h | h | h | h) <;>
          · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
            rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
            all_goals first
              | exact hvx2n.symm h2 | exact hwx2n.symm h2 | exact huvn h1 | exact huwn h1
              | exact hux2n h1 | exact hx12.symm h2 | exact hux1n h1 | exact hvx2n h1
        · rw [htr_z1]; refine ⟨hwz₁, ?_⟩
          rintro (h | h | h | h) <;>
          · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
            rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
            all_goals first
              | exact huwn.symm h1 | exact hvwn.symm h1 | exact huz1n.symm h2 | exact hvz1n.symm h2
              | exact hwz1n h1 | exact hwx1n h1 | exact hx1z1.symm h2 | exact hvz1n h1 | exact huz1n h1
        · rw [htr_z2]; refine ⟨hwz₂, ?_⟩
          rintro (h | h | h | h) <;>
          · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
            rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
            all_goals first
              | exact huwn.symm h1 | exact hvwn.symm h1 | exact huz2n.symm h2 | exact hvz2n.symm h2
              | exact hwz2n h1 | exact hwx1n h1 | exact hx1z2.symm h2 | exact hvz2n h1 | exact huz2n h1
      · rw [htr_not_E e' he' hE]
        rw [hM_union] at he'
        rcases he'.resolve_right hE with ⟨heG, hnu, hnw⟩
        refine ⟨heG, ?_⟩
        rintro (rfl | rfl | rfl | rfl)
        · exact hnu (Sym2.mem_mk_left _ _)
        · exact hnu (Sym2.mem_mk_left _ _)
        · exact hnw (Sym2.mem_mk_right _ _)
        · exact hnu (Sym2.mem_mk_left _ _)
    · rintro ⟨heG, hnot4⟩
      push Not at hnot4
      by_cases huw_e : u ∈ e ∨ w ∈ e
      · rcases (hinc e).mp ⟨heG, huw_e.elim Or.inl (fun h => Or.inr (Or.inr h))⟩ with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd rfl hnot4.1
        · exact absurd rfl hnot4.2.1
        · exact absurd rfl hnot4.2.2.1
        · exact absurd rfl hnot4.2.2.2
        · exact ⟨s(v, x₂), by rw [hM_union]; exact Or.inr (Or.inl rfl), htr_x2⟩
        · exfalso; rcases huw_e with h | h <;> (simp only [Sym2.mem_iff] at h; rcases h with h' | h')
          · exact huvn h'
          · exact huy1n h'
          · exact hvwn.symm h'
          · exact hwy1n h'
        · exfalso; rcases huw_e with h | h <;> (simp only [Sym2.mem_iff] at h; rcases h with h' | h')
          · exact huvn h'
          · exact huy2n h'
          · exact hvwn.symm h'
          · exact hwy2n h'
        · exact ⟨s(v, z₁), by rw [hM_union]; exact Or.inr (Or.inr (Or.inl rfl)), htr_z1⟩
        · exact ⟨s(v, z₂), by rw [hM_union]; exact Or.inr (Or.inr (Or.inr rfl)), htr_z2⟩
      · push Not at huw_e
        have heM : e ∈ edgeUnion M := by rw [hM_union]; exact Or.inl ⟨heG, huw_e⟩
        have hnotE : e ∉ E := by
          rintro (rfl | rfl | rfl)
          · exact hnot_vx2 heG
          · exact hnot_vz1 heG
          · exact hnot_vz2 heG
        exact ⟨e, heM, htr_not_E e heM hnotE⟩
  have htri_sub : ∀ P, triOf P ⊆ {s(u, v), s(u, w), s(v, w)} := by
    intro P e he; dsimp only [triOf] at he
    by_cases h2 : twoYZ
    · simp only [h2, ↓reduceIte] at he
      rcases he with h1 | h2'
      · split_ifs at h1; simp only [Set.mem_singleton_iff] at h1; rw [h1]; exact Or.inr (Or.inr rfl); exact absurd h1 (Set.notMem_empty _)
      · split_ifs at h2'; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h2'
        rcases h2' with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact absurd h2' (Set.notMem_empty _)
    · simp only [h2, ↓reduceIte] at he
      rcases he with h1 | h2'
      · split_ifs at h1
        · simp only [Set.mem_singleton_iff] at h1; rw [h1]; exact Or.inr (Or.inl rfl)
        · simp only [Set.mem_singleton_iff] at h1; rw [h1]; exact Or.inl rfl
        · exact absurd h1 (Set.notMem_empty _)
      · split_ifs at h2'; simp only [Set.mem_singleton_iff] at h2'; rw [h2']; exact Or.inr (Or.inr rfl)
        exact absurd h2' (Set.notMem_empty _)
  have htri_disj : ∀ (P Q : PathPiece Gplus), P ∈ M → Q ∈ M →
      Disjoint P.walk.toSubgraph.edgeSet Q.walk.toSubgraph.edgeSet → Disjoint (triOf P) (triOf Q) := by
    intro P Q hPM hQM hdPQ
    rw [Set.disjoint_left]; intro e heP heQ
    have he3 := htri_sub P heP
    have hne_uv_uw : s(u, v) ≠ s(u, w) := fun h => by
      simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
      rcases h with ⟨_, h⟩ | ⟨h, _⟩; exact hvwn h; exact huwn h
    have hne_uv_vw : s(u, v) ≠ s(v, w) := fun h => by
      simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
      rcases h with ⟨h, _⟩ | ⟨h, _⟩; exact huvn h; exact huwn h
    have hne_uw_vw : s(u, w) ≠ s(v, w) := fun h => by
      simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
      rcases h with ⟨h, _⟩ | ⟨h, _⟩; exact huvn h; exact huwn h
    by_cases h2 : twoYZ
    · dsimp only [triOf] at heP heQ; simp only [h2, ↓reduceIte] at heP heQ
      rcases he3 with rfl | rfl | rfl
      · have hP : s(v, y₂) ∈ P.walk.toSubgraph.edgeSet := by
          rcases heP with h | h
          · split_ifs at h; exact absurd h hne_uv_vw; exact absurd h (Set.notMem_empty _)
          · split_ifs at h with hc; exact hc.1; exact absurd h (Set.notMem_empty _)
        have hQ : s(v, y₂) ∈ Q.walk.toSubgraph.edgeSet := by
          rcases heQ with h | h
          · split_ifs at h; exact absurd h hne_uv_vw; exact absurd h (Set.notMem_empty _)
          · split_ifs at h with hc; exact hc.1; exact absurd h (Set.notMem_empty _)
        exact Set.disjoint_left.mp hdPQ hP hQ
      · have hP : s(v, y₂) ∈ P.walk.toSubgraph.edgeSet := by
          rcases heP with h | h
          · split_ifs at h; exact absurd h hne_uw_vw; exact absurd h (Set.notMem_empty _)
          · split_ifs at h with hc; exact hc.1; exact absurd h (Set.notMem_empty _)
        have hQ : s(v, y₂) ∈ Q.walk.toSubgraph.edgeSet := by
          rcases heQ with h | h
          · split_ifs at h; exact absurd h hne_uw_vw; exact absurd h (Set.notMem_empty _)
          · split_ifs at h with hc; exact hc.1; exact absurd h (Set.notMem_empty _)
        exact Set.disjoint_left.mp hdPQ hP hQ
      · have hP : s(v, y₁) ∈ P.walk.toSubgraph.edgeSet := by
          rcases heP with h | h
          · split_ifs at h with hc; exact hc.1; exact absurd h (Set.notMem_empty _)
          · split_ifs at h
            · rcases h with h' | h'; exact absurd h'.symm hne_uv_vw; exact absurd h'.symm hne_uw_vw
            · exact absurd h (Set.notMem_empty _)
        have hQ : s(v, y₁) ∈ Q.walk.toSubgraph.edgeSet := by
          rcases heQ with h | h
          · split_ifs at h with hc; exact hc.1; exact absurd h (Set.notMem_empty _)
          · split_ifs at h
            · rcases h with h' | h'; exact absurd h'.symm hne_uv_vw; exact absurd h'.symm hne_uw_vw
            · exact absurd h (Set.notMem_empty _)
        exact Set.disjoint_left.mp hdPQ hP hQ
    · dsimp only [triOf] at heP heQ; simp only [h2, ↓reduceIte] at heP heQ
      rcases he3 with rfl | rfl | rfl
      · have hP : s(v, x₂) ∈ P.walk.toSubgraph.edgeSet := by
          rcases heP with h | h
          · split_ifs at h with hc1 hc2; exact hc1.1; exact hc2; exact absurd h (Set.notMem_empty _)
          · split_ifs at h; exact absurd h hne_uv_vw; exact absurd h (Set.notMem_empty _)
        have hQ : s(v, x₂) ∈ Q.walk.toSubgraph.edgeSet := by
          rcases heQ with h | h
          · split_ifs at h with hc1 hc2; exact hc1.1; exact hc2; exact absurd h (Set.notMem_empty _)
          · split_ifs at h; exact absurd h hne_uv_vw; exact absurd h (Set.notMem_empty _)
        exact Set.disjoint_left.mp hdPQ hP hQ
      · have hP : s(v, x₂) ∈ P.walk.toSubgraph.edgeSet := by
          rcases heP with h | h
          · split_ifs at h with hc1 hc2; exact hc1.1; exact hc2; exact absurd h (Set.notMem_empty _)
          · split_ifs at h; exact absurd h hne_uw_vw; exact absurd h (Set.notMem_empty _)
        have hQ : s(v, x₂) ∈ Q.walk.toSubgraph.edgeSet := by
          rcases heQ with h | h
          · split_ifs at h with hc1 hc2; exact hc1.1; exact hc2; exact absurd h (Set.notMem_empty _)
          · split_ifs at h; exact absurd h hne_uw_vw; exact absurd h (Set.notMem_empty _)
        exact Set.disjoint_left.mp hdPQ hP hQ
      · have hP : (s(v, y₁) ∈ P.walk.toSubgraph.edgeSet ∨ s(v, y₂) ∈ P.walk.toSubgraph.edgeSet) ∧
            (s(v, z₁) ∈ P.walk.toSubgraph.edgeSet ∨ s(v, z₂) ∈ P.walk.toSubgraph.edgeSet) := by
          rcases heP with h | h
          · split_ifs at h; exact absurd h.symm hne_uw_vw; exact absurd h.symm hne_uv_vw; exact absurd h (Set.notMem_empty _)
          · split_ifs at h with hc; exact hc; exact absurd h (Set.notMem_empty _)
        have hQ : (s(v, y₁) ∈ Q.walk.toSubgraph.edgeSet ∨ s(v, y₂) ∈ Q.walk.toSubgraph.edgeSet) ∧
            (s(v, z₁) ∈ Q.walk.toSubgraph.edgeSet ∨ s(v, z₂) ∈ Q.walk.toSubgraph.edgeSet) := by
          rcases heQ with h | h
          · split_ifs at h; exact absurd h.symm hne_uw_vw; exact absurd h.symm hne_uv_vw; exact absurd h (Set.notMem_empty _)
          · split_ifs at h with hc; exact hc; exact absurd h (Set.notMem_empty _)
        rcases hP.1 with hy1P | hy2P <;> rcases hQ.1 with hy1Q | hy2Q
        · exact Set.disjoint_left.mp hdPQ hy1P hy1Q
        · exact h2 ⟨⟨P, hPM, hy1P, hP.2⟩, ⟨Q, hQM, hy2Q, hQ.2⟩⟩
        · exact h2 ⟨⟨Q, hQM, hy1Q, hQ.2⟩, ⟨P, hPM, hy2P, hP.2⟩⟩
        · exact Set.disjoint_left.mp hdPQ hy2P hy2Q
  have hM'_pd : PairwiseEdgeDisj M' := by
    rw [PairwiseEdgeDisj, List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [M', List.length_map, List.length_attach] at hi hj
    let Pi : {P // P ∈ M} := ⟨M[i], List.getElem_mem hi⟩
    let Pj : {P // P ∈ M} := ⟨M[j], List.getElem_mem hj⟩
    have hd_ij : Disjoint Pi.val.walk.toSubgraph.edgeSet Pj.val.walk.toSubgraph.edgeSet :=
      List.pairwise_iff_getElem.mp hM_pd i j hi hj hij
    have hMi : M'[i] = liftF Pi := by simp [M', Pi]
    have hMj : M'[j] = liftF Pj := by simp [M', Pj]
    rw [hMi, hMj]
    rw [hliftF_ed Pi, hliftF_ed Pj, Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
    have htri_vs_tr : ∀ (A B : PathPiece Gplus), B ∈ M →
        Disjoint (triOf A) (tr '' B.walk.toSubgraph.edgeSet) := by
      intro A B hBM
      rw [Set.disjoint_left]; intro e heA heB
      have heImg : e ∈ tr '' edgeUnion M := by
        rcases heB with ⟨e', he', rfl⟩
        exact ⟨e', by rw [mem_edgeUnion]; exact ⟨B, hBM, he'⟩, rfl⟩
      rw [htr_image_M] at heImg
      rcases htri_sub A heA with rfl | rfl | rfl
      · exact heImg.2 (Or.inl rfl)
      · exact heImg.2 (Or.inr (Or.inl rfl))
      · exact heImg.2 (Or.inr (Or.inr (Or.inl rfl)))
    refine ⟨⟨htri_disj Pi.val Pj.val Pi.property Pj.property hd_ij, htri_vs_tr Pi.val Pj.val Pj.property⟩,
            ⟨(htri_vs_tr Pj.val Pi.val Pi.property).symm, ?_⟩⟩
    rw [Set.disjoint_left]; rintro e ⟨e₁, he1, rfl⟩ ⟨e₂, he2, hEq⟩
    have he1M : e₁ ∈ edgeUnion M := by rw [mem_edgeUnion]; exact ⟨Pi.val, Pi.property, he1⟩
    have he2M : e₂ ∈ edgeUnion M := by rw [mem_edgeUnion]; exact ⟨Pj.val, Pj.property, he2⟩
    have hEq' : e₁ = e₂ := htr_inj he1M he2M hEq.symm
    exact Set.disjoint_left.mp hd_ij he1 (hEq' ▸ he2)
  have hM'_union : edgeUnion M' = (⋃ P ∈ M, triOf P) ∪ (G.edgeSet \ {s(u, v), s(u, w), s(v, w), s(u, x₁)}) := by
    rw [← htr_image_M]
    ext e; simp only [mem_edgeUnion, Set.mem_union, Set.mem_iUnion, Set.mem_image, M', List.mem_map,
      List.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨_, ⟨P, hPM, rfl⟩, he⟩
      rw [hliftF_ed ⟨P, hPM⟩] at he
      rcases he with ht | ⟨e', he', rfl⟩
      · exact Or.inl ⟨P, hPM, ht⟩
      · exact Or.inr ⟨e', ⟨P, hPM, he'⟩, rfl⟩
    · rintro (⟨P, hPM, ht⟩ | ⟨e', ⟨P, hPM, he'⟩, rfl⟩)
      · exact ⟨liftF ⟨P, hPM⟩, ⟨P, hPM, rfl⟩, by rw [hliftF_ed ⟨P, hPM⟩]; exact Or.inl ht⟩
      · exact ⟨liftF ⟨P, hPM⟩, ⟨P, hPM, rfl⟩, by rw [hliftF_ed ⟨P, hPM⟩]; exact Or.inr ⟨e', he', rfl⟩⟩
  have hfinish : ∀ (Q : PathPiece Gplus),
      Disjoint Q.walk.toSubgraph.edgeSet (⋃ P ∈ M, triOf P) →
      Q.walk.toSubgraph.edgeSet ⊆ {s(u, v), s(u, w), s(v, w), s(u, x₁)} →
      Q.walk.toSubgraph.edgeSet ∪ (⋃ P ∈ M, triOf P) = {s(u, v), s(u, w), s(v, w), s(u, x₁)} →
      IsFloorGood G := by
    intro Q hQ_tri hQ_sub4 hQ_cov
    have hQ_disj : Disjoint Q.walk.toSubgraph.edgeSet (edgeUnion M') := by
      rw [hM'_union, Set.disjoint_union_right]
      refine ⟨hQ_tri, ?_⟩
      rw [Set.disjoint_left]; intro e heQ heG; exact heG.2 (hQ_sub4 heQ)
    have hunion_fin : edgeUnion (Q :: M') = G.edgeSet := by
      rw [edgeUnion_cons, hM'_union, ← Set.union_assoc, hQ_cov]
      ext e; simp only [Set.mem_union, Set.mem_diff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ((rfl | rfl | rfl | rfl) | ⟨heG, _⟩)
        · exact huv
        · exact huw
        · exact hvw
        · exact hux₁
        · exact heG
      · intro heG
        by_cases h4 : e = s(u, v) ∨ e = s(u, w) ∨ e = s(v, w) ∨ e = s(u, x₁)
        · exact Or.inl h4
        · exact Or.inr ⟨heG, h4⟩
    obtain ⟨L, hL_dec, hL_len⟩ :=
      cast_decomp_of_edgeUnion_eq (Q :: M') (pairwiseEdgeDisj_cons_of_disjoint hM'_pd hQ_disj) hunion_fin
    refine ⟨L, hL_dec, ?_⟩
    simp only [List.length_cons] at hL_len
    omega
  have hx2_in_M : ∃ Px ∈ M, s(v, x₂) ∈ Px.walk.toSubgraph.edgeSet := by
    have : s(v, x₂) ∈ edgeUnion M := by rw [hM_union]; exact Or.inr (Or.inl rfl)
    rwa [mem_edgeUnion] at this
  have hne_ux1_tri : s(u, x₁) ∉ ({s(u, v), s(u, w), s(v, w)} : Set (Sym2 V)) := by
    rintro (h | h | h) <;>
    · simp only [Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      all_goals first
        | exact hvx1n.symm h2 | exact hwx1n.symm h2 | exact huvn h1 | exact huwn h1
        | exact hux1n h1 | exact hwx1n h1 | exact hvx1n h1
  by_cases h2 : twoYZ
  · have htri_eq : (⋃ P ∈ M, triOf P) = {s(u, v), s(u, w), s(v, w)} := by
      have ⟨⟨P₁, hP1M, hy1P1, hzP1⟩, ⟨P₂, hP2M, hy2P2, hzP2⟩⟩ := h2
      ext e; simp only [Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨P, _, he⟩; exact htri_sub P he
      · rintro (rfl | rfl | rfl)
        · exact ⟨P₂, hP2M, by dsimp only [triOf]; simp only [h2, hy2P2, hzP2, ↓reduceIte, and_self, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]; right; left; first | rfl | trivial⟩
        · exact ⟨P₂, hP2M, by dsimp only [triOf]; simp only [h2, hy2P2, hzP2, ↓reduceIte, and_self, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]; right; right; first | rfl | trivial⟩
        · exact ⟨P₁, hP1M, by dsimp only [triOf]; simp only [h2, hy1P1, hzP1, ↓reduceIte, and_self, Set.mem_union, Set.mem_singleton_iff]; left; first | rfl | trivial⟩
    let Q : PathPiece Gplus := ⟨u, x₁, walk1 (le_addEdges G E hux₁), walk1_isPath _, hux1n⟩
    have hQed : Q.walk.toSubgraph.edgeSet = {s(u, x₁)} := walk1_edgeSet _
    apply hfinish Q
    · rw [hQed, htri_eq, Set.disjoint_singleton_left]; exact hne_ux1_tri
    · rw [hQed]; intro e he; simp only [Set.mem_singleton_iff] at he; rw [he]; exact Or.inr (Or.inr (Or.inr rfl))
    · rw [hQed, htri_eq]; ext e; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩
  · let hasXZ : Prop := ∃ P ∈ M, s(v, x₂) ∈ P.walk.toSubgraph.edgeSet ∧
      (s(v, z₁) ∈ P.walk.toSubgraph.edgeSet ∨ s(v, z₂) ∈ P.walk.toSubgraph.edgeSet)
    let hasYZ : Prop := ∃ P ∈ M,
      (s(v, y₁) ∈ P.walk.toSubgraph.edgeSet ∨ s(v, y₂) ∈ P.walk.toSubgraph.edgeSet) ∧
      (s(v, z₁) ∈ P.walk.toSubgraph.edgeSet ∨ s(v, z₂) ∈ P.walk.toSubgraph.edgeSet)
    have htri_iff : ∀ e, e ∈ (⋃ P ∈ M, triOf P) ↔
        (if hasXZ then e = s(u, w) else e = s(u, v)) ∨ (hasYZ ∧ e = s(v, w)) := by
      intro e; simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨P, hPM, he⟩
        dsimp only [triOf] at he; simp only [h2, ↓reduceIte] at he
        rcases he with h1 | h2'
        · split_ifs at h1 with hc1 hc2
          · simp only [Set.mem_singleton_iff] at h1
            have hxz : hasXZ := ⟨P, hPM, hc1⟩
            left; simp [hxz, h1]
          · simp only [Set.mem_singleton_iff] at h1
            have hnxz : ¬ hasXZ := by
              rintro ⟨Q, hQM, hxQ, hzQ⟩
              by_cases hPQ : P = Q
              · subst hPQ; exact hc1 ⟨hxQ, hzQ⟩
              · have hpw := List.pairwise_iff_getElem.mp hM_pd
                obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hPM
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hQM
                have hd : Disjoint M[i].walk.toSubgraph.edgeSet M[j].walk.toSubgraph.edgeSet := by
                  rcases lt_trichotomy i j with hlt | rfl | hlt
                  · exact hpw i j hi hj hlt
                  · exact absurd rfl hPQ
                  · exact (hpw j i hj hi hlt).symm
                exact Set.disjoint_left.mp hd hc2 hxQ
            left; simp [hnxz, h1]
          · exact absurd h1 (Set.notMem_empty _)
        · split_ifs at h2' with hc
          · simp only [Set.mem_singleton_iff] at h2'
            exact Or.inr ⟨⟨P, hPM, hc⟩, h2'⟩
          · exact absurd h2' (Set.notMem_empty _)
      · rintro (h1 | ⟨⟨P, hPM, hc⟩, rfl⟩)
        · by_cases hxz : hasXZ
          · simp only [hxz, ↓reduceIte] at h1; rw [h1]
            rcases hxz with ⟨P, hPM, hc⟩
            exact ⟨P, hPM, by dsimp only [triOf]; simp only [h2, hc, ↓reduceIte, Set.mem_union, Set.mem_singleton_iff]; left; first | rfl | trivial⟩
          · simp only [hxz, ↓reduceIte] at h1; rw [h1]
            obtain ⟨Px, hPxM, hxPx⟩ := hx2_in_M
            have hnz : ¬ (s(v, z₁) ∈ Px.walk.toSubgraph.edgeSet ∨ s(v, z₂) ∈ Px.walk.toSubgraph.edgeSet) :=
              fun hz => hxz ⟨Px, hPxM, hxPx, hz⟩
            exact ⟨Px, hPxM, by dsimp only [triOf]; simp only [h2, hxPx, hnz, ↓reduceIte, and_false, Set.mem_union, Set.mem_singleton_iff]; left; first | rfl | trivial⟩
        · exact ⟨P, hPM, by dsimp only [triOf]; simp only [h2, hc, ↓reduceIte, Set.mem_union, Set.mem_singleton_iff]; right; first | rfl | trivial⟩
    have hne_uv_uw : s(u, v) ≠ s(u, w) := fun h => by
      simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
      rcases h with ⟨_, h⟩ | ⟨h, _⟩; exact hvwn h; exact huwn h
    have hne_uv_vw : s(u, v) ≠ s(v, w) := fun h => by
      simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
      rcases h with ⟨h, _⟩ | ⟨h, _⟩; exact huvn h; exact huwn h
    have hne_uw_vw : s(u, w) ≠ s(v, w) := fun h => by
      simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
      rcases h with ⟨h, _⟩ | ⟨h, _⟩; exact huvn h; exact huwn h
    by_cases hxz : hasXZ <;> by_cases hyz : hasYZ
    · let Q : PathPiece Gplus :=
        ⟨v, x₁, walk2 (le_addEdges G E huv.symm) (le_addEdges G E hux₁), walk2_isPath _ _ hvx1n, hvx1n⟩
      have hQed : Q.walk.toSubgraph.edgeSet = {s(u, v), s(u, x₁)} := by
        rw [show Q.walk.toSubgraph.edgeSet = {s(v, u), s(u, x₁)} from walk2_edgeSet _ _, Sym2.eq_swap]
      apply hfinish Q
      · rw [hQed, Set.disjoint_left]; intro e hQ hT; rw [htri_iff] at hT; simp only [hxz, hyz, ↓reduceIte, true_and] at hT
        rcases hQ with rfl | rfl
        · exact hT.elim hne_uv_uw hne_uv_vw
        · exact hne_ux1_tri (hT.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr h)))
      · rw [hQed]; rintro e (rfl | rfl); exact Or.inl rfl; exact Or.inr (Or.inr (Or.inr rfl))
      · ext e; rw [Set.mem_union, hQed, htri_iff]; simp only [hxz, hyz, ↓reduceIte, true_and,
          Set.mem_insert_iff, Set.mem_singleton_iff]
        exact ⟨by rintro ((rfl | rfl) | (rfl | rfl)) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩
    · let Q : PathPiece Gplus :=
        ⟨w, x₁, walk3 (le_addEdges G E hvw.symm) (le_addEdges G E huv.symm) (le_addEdges G E hux₁),
         walk3_isPath _ _ _ huwn.symm hwx1n hvx1n, hwx1n⟩
      have hQed : Q.walk.toSubgraph.edgeSet = {s(v, w), s(u, v), s(u, x₁)} := by
        rw [show Q.walk.toSubgraph.edgeSet = {s(w, v), s(v, u), s(u, x₁)} from walk3_edgeSet _ _ _,
            Sym2.eq_swap (a := w) (b := v), Sym2.eq_swap (a := v) (b := u)]
      apply hfinish Q
      · rw [hQed, Set.disjoint_left]; intro e hQ hT; rw [htri_iff] at hT; simp only [hxz, hyz, ↓reduceIte, false_and, or_false] at hT
        rcases hQ with rfl | rfl | rfl
        · exact hne_uw_vw.symm hT
        · exact hne_uv_uw hT
        · exact hne_ux1_tri (Or.inr (Or.inl hT))
      · rw [hQed]; rintro e (rfl | rfl | rfl); exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inl rfl; exact Or.inr (Or.inr (Or.inr rfl))
      · ext e; rw [Set.mem_union, hQed, htri_iff]; simp only [hxz, hyz, ↓reduceIte, false_and, or_false,
          Set.mem_insert_iff, Set.mem_singleton_iff]
        exact ⟨by rintro ((rfl | rfl | rfl) | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩
    · let Q : PathPiece Gplus :=
        ⟨w, x₁, walk2 (le_addEdges G E huw.symm) (le_addEdges G E hux₁), walk2_isPath _ _ hwx1n, hwx1n⟩
      have hQed : Q.walk.toSubgraph.edgeSet = {s(u, w), s(u, x₁)} := by
        rw [show Q.walk.toSubgraph.edgeSet = {s(w, u), s(u, x₁)} from walk2_edgeSet _ _, Sym2.eq_swap]
      apply hfinish Q
      · rw [hQed, Set.disjoint_left]; intro e hQ hT; rw [htri_iff] at hT; simp only [hxz, hyz, ↓reduceIte, true_and] at hT
        rcases hQ with rfl | rfl
        · exact hT.elim hne_uv_uw.symm hne_uw_vw
        · exact hne_ux1_tri (hT.elim Or.inl (fun h => Or.inr (Or.inr h)))
      · rw [hQed]; rintro e (rfl | rfl); exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inr rfl))
      · ext e; rw [Set.mem_union, hQed, htri_iff]; simp only [hxz, hyz, ↓reduceIte, true_and,
          Set.mem_insert_iff, Set.mem_singleton_iff]
        exact ⟨by rintro ((rfl | rfl) | (rfl | rfl)) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩
    · let Q : PathPiece Gplus :=
        ⟨v, x₁, walk3 (le_addEdges G E hvw) (le_addEdges G E huw.symm) (le_addEdges G E hux₁),
         walk3_isPath _ _ _ huvn.symm hvx1n hwx1n, hvx1n⟩
      have hQed : Q.walk.toSubgraph.edgeSet = {s(v, w), s(u, w), s(u, x₁)} := by
        rw [show Q.walk.toSubgraph.edgeSet = {s(v, w), s(w, u), s(u, x₁)} from walk3_edgeSet _ _ _,
            Sym2.eq_swap (a := w) (b := u)]
      apply hfinish Q
      · rw [hQed, Set.disjoint_left]; intro e hQ hT; rw [htri_iff] at hT; simp only [hxz, hyz, ↓reduceIte, false_and, or_false] at hT
        rcases hQ with rfl | rfl | rfl
        · exact hne_uv_vw.symm hT
        · exact hne_uv_uw.symm hT
        · exact hne_ux1_tri (Or.inl hT)
      · rw [hQed]; rintro e (rfl | rfl | rfl); exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inr rfl))
      · ext e; rw [Set.mem_union, hQed, htri_iff]; simp only [hxz, hyz, ↓reduceIte, false_and, or_false,
          Set.mem_insert_iff, Set.mem_singleton_iff]
        exact ⟨by rintro ((rfl | rfl | rfl) | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩

/-- `C₅` Subcase B3: triangle `uvw` of degree-4 vertices with 6 distinct outer neighbors
    `x₁, x₂, y₁, y₂, z₁, z₂`, where ALL 6 outer edges are cut-edges of `G`. -/
private lemma c5_all_cut_edges {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hMax : ∀ z, G.degree z ≤ 5) (ih : SmallerFloor (Fintype.card V))
    (u v w x₁ x₂ y₁ y₂ z₁ z₂ : V)
    (huv : G.Adj u v) (huw : G.Adj u w) (hvw : G.Adj v w)
    (hdu : G.degree u = 4) (hdv : G.degree v = 4) (hdw : G.degree w = 4)
    (hux₁ : G.Adj u x₁) (hux₂ : G.Adj u x₂)
    (hvy₁ : G.Adj v y₁) (hvy₂ : G.Adj v y₂)
    (hwz₁ : G.Adj w z₁) (hwz₂ : G.Adj w z₂)
    (hdist : ([u, v, w, x₁, x₂, y₁, y₂, z₁, z₂] : List V).Nodup)
    (hcut_x1 : ¬ (delEdges G {s(u, x₁)}).Connected)
    (hcut_x2 : ¬ (delEdges G {s(u, x₂)}).Connected)
    (hcut_y1 : ¬ (delEdges G {s(v, y₁)}).Connected)
    (hcut_y2 : ¬ (delEdges G {s(v, y₂)}).Connected)
    (hcut_z1 : ¬ (delEdges G {s(w, z₁)}).Connected)
    (hcut_z2 : ¬ (delEdges G {s(w, z₂)}).Connected) :
    IsFloorGood G := by
  classical
  have ⟨hNu, hNv, hNw, hinc⟩ :=
    c5_triangle_inc G u v w x₁ x₂ y₁ y₂ z₁ z₂ huv huw hvw hdu hdv hdw hux₁ hux₂ hvy₁ hvy₂ hwz₁ hwz₂ hdist
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    not_false_eq_true, and_true, ← ne_eq] at hdist
  rcases hdist with ⟨⟨huvn, huwn, hux1n, hux2n, huy1n, huy2n, huz1n, huz2n⟩,
    ⟨hvwn, hvx1n, hvx2n, hvy1n, hvy2n, hvz1n, hvz2n⟩,
    ⟨hwx1n, hwx2n, hwy1n, hwy2n, hwz1n, hwz2n⟩,
    ⟨hx12, hx1y1, hx1y2, hx1z1, hx1z2⟩, ⟨hx2y1, hx2y2, hx2z1, hx2z2⟩,
    ⟨hy12, hy1z1, hy1z2⟩, ⟨hy2z1, hy2z2⟩, hz12⟩
  let S : Set V := {t : V | t ≠ u ∧ t ≠ v ∧ t ≠ w}
  let G0 : SimpleGraph S := G.induce S
  let x1S : S := ⟨x₁, hux1n.symm, hvx1n.symm, hwx1n.symm⟩
  let x2S : S := ⟨x₂, hux2n.symm, hvx2n.symm, hwx2n.symm⟩
  let y1S : S := ⟨y₁, huy1n.symm, hvy1n.symm, hwy1n.symm⟩
  let y2S : S := ⟨y₂, huy2n.symm, hvy2n.symm, hwy2n.symm⟩
  let z1S : S := ⟨z₁, huz1n.symm, hvz1n.symm, hwz1n.symm⟩
  let z2S : S := ⟨z₂, huz2n.symm, hvz2n.symm, hwz2n.symm⟩
  have hno_reach : ∀ (r r' : V) (a b : S),
      (r = u ∨ r = v ∨ r = w) → (r' = u ∨ r' = v ∨ r' = w) →
      G.Adj r a.val → G.Adj r' b.val → s(r', b.val) ≠ s(r, a.val) →
      ¬ (delEdges G {s(r, a.val)}).Connected → ¬ G0.Reachable a b := by
    intro r r' a b hr hr' hra hr'b hne hcut hreach
    apply hcut
    let H := delEdges G {s(r, a.val)}
    have hG0_H : ∀ x y : S, G0.Adj x y → H.Adj x.val y.val := fun x y hxy =>
      ⟨hxy, fun hEq => by
        have hr_in : r ∈ s(x.val, y.val) := hEq ▸ Sym2.mem_mk_left _ _
        rcases Sym2.mem_iff.mp hr_in with h | h <;> rcases hr with rfl | rfl | rfl
        · exact x.property.1 h.symm
        · exact x.property.2.1 h.symm
        · exact x.property.2.2 h.symm
        · exact y.property.1 h.symm
        · exact y.property.2.1 h.symm
        · exact y.property.2.2 h.symm⟩
    have hba_H : H.Reachable b.val a.val := by
      obtain ⟨p⟩ := hreach.symm
      exact ⟨p.map ({ toFun := Subtype.val, map_rel' := fun h => hG0_H _ _ h } : G0 →g H)⟩
    have hrr'_H : H.Reachable r r' := by
      have htri_H : ∀ t₁ t₂ : V, (t₁ = u ∨ t₁ = v ∨ t₁ = w) → (t₂ = u ∨ t₂ = v ∨ t₂ = w) →
          G.Adj t₁ t₂ → H.Adj t₁ t₂ := fun t₁ t₂ ht1 ht2 hadj =>
        ⟨hadj, fun hEq => by
          have ha_in : a.val ∈ s(t₁, t₂) := hEq ▸ Sym2.mem_mk_right _ _
          rcases Sym2.mem_iff.mp ha_in with h | h
          · rcases ht1 with rfl | rfl | rfl; exact a.property.1 h; exact a.property.2.1 h; exact a.property.2.2 h
          · rcases ht2 with rfl | rfl | rfl; exact a.property.1 h; exact a.property.2.1 h; exact a.property.2.2 h⟩
      rcases hr with hr | hr | hr <;> rcases hr' with hr' | hr' | hr' <;> rw [hr, hr']
      · exact (htri_H u v (Or.inl rfl) (Or.inr (Or.inl rfl)) huv).reachable
      · exact (htri_H u w (Or.inl rfl) (Or.inr (Or.inr rfl)) huw).reachable
      · exact (htri_H v u (Or.inr (Or.inl rfl)) (Or.inl rfl) huv.symm).reachable
      · exact (htri_H v w (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hvw).reachable
      · exact (htri_H w u (Or.inr (Or.inr rfl)) (Or.inl rfl) huw.symm).reachable
      · exact (htri_H w v (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) hvw.symm).reachable
    have hra_H : H.Reachable r a.val :=
      hrr'_H.trans ((Adj.reachable (show H.Adj r' b.val from ⟨hr'b, hne⟩)).trans hba_H)
    have : Nonempty V := ⟨r⟩
    refine ⟨fun x y => ?_⟩
    obtain ⟨p⟩ := hConn x y
    have hlift : ∀ {c d : V} (q : G.Walk c d), H.Reachable c d := by
      intro c d q
      induction q with
      | nil => exact SimpleGraph.Reachable.rfl
      | @cons c z d hcz rest ihq =>
        have hstep : H.Reachable c z := by
          by_cases hEq : s(c, z) = s(r, a.val)
          · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hEq
            rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hra_H
            · exact hra_H.symm
          · exact Adj.reachable ⟨hcz, hEq⟩
        exact hstep.trans ihq
    exact hlift p
  have hreach6 : ∀ t : S, G0.Reachable t x1S ∨ G0.Reachable t x2S ∨ G0.Reachable t y1S ∨
      G0.Reachable t y2S ∨ G0.Reachable t z1S ∨ G0.Reachable t z2S := by
    intro t
    obtain ⟨p⟩ := hConn t.val u
    have hwalk : ∀ {a b : V} (q : G.Walk a b), (ha : a ∈ S) → (b = u ∨ b = v ∨ b = w) →
        G0.Reachable ⟨a, ha⟩ x1S ∨ G0.Reachable ⟨a, ha⟩ x2S ∨ G0.Reachable ⟨a, ha⟩ y1S ∨
        G0.Reachable ⟨a, ha⟩ y2S ∨ G0.Reachable ⟨a, ha⟩ z1S ∨ G0.Reachable ⟨a, ha⟩ z2S := by
      intro a b q
      induction q with
      | nil =>
        intro ha hb; rcases hb with rfl | rfl | rfl
        · exact absurd rfl ha.1
        · exact absurd rfl ha.2.1
        · exact absurd rfl ha.2.2
      | @cons a c b hac rest ihq =>
        intro ha hb
        by_cases hcS : c ∈ S
        · have hadj : G0.Adj ⟨a, ha⟩ ⟨c, hcS⟩ := hac
          rcases ihq hcS hb with h | h | h | h | h | h
          · exact Or.inl (hadj.reachable.trans h)
          · exact Or.inr (Or.inl (hadj.reachable.trans h))
          · exact Or.inr (Or.inr (Or.inl (hadj.reachable.trans h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl (hadj.reachable.trans h))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hadj.reachable.trans h)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hadj.reachable.trans h)))))
        · have hc3 : c = u ∨ c = v ∨ c = w := by
            by_cases h1 : c = u; exact Or.inl h1
            by_cases h2 : c = v; exact Or.inr (Or.inl h2)
            by_cases h3 : c = w; exact Or.inr (Or.inr h3)
            exact absurd ⟨h1, h2, h3⟩ hcS
          rcases hc3 with rfl | rfl | rfl
          · rcases (hNu a).mp hac.symm with h | h | h | h
            · exact absurd h ha.2.1
            · exact absurd h ha.2.2
            · exact Or.inl ((Subtype.ext h : (⟨a, ha⟩ : S) = x1S) ▸ SimpleGraph.Reachable.rfl)
            · exact Or.inr (Or.inl ((Subtype.ext h : (⟨a, ha⟩ : S) = x2S) ▸ SimpleGraph.Reachable.rfl))
          · rcases (hNv a).mp hac.symm with h | h | h | h
            · exact absurd h ha.1
            · exact absurd h ha.2.2
            · exact Or.inr (Or.inr (Or.inl ((Subtype.ext h : (⟨a, ha⟩ : S) = y1S) ▸ SimpleGraph.Reachable.rfl)))
            · exact Or.inr (Or.inr (Or.inr (Or.inl ((Subtype.ext h : (⟨a, ha⟩ : S) = y2S) ▸ SimpleGraph.Reachable.rfl))))
          · rcases (hNw a).mp hac.symm with h | h | h | h
            · exact absurd h ha.1
            · exact absurd h ha.2.1
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((Subtype.ext h : (⟨a, ha⟩ : S) = z1S) ▸ SimpleGraph.Reachable.rfl)))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((Subtype.ext h : (⟨a, ha⟩ : S) = z2S) ▸ SimpleGraph.Reachable.rfl)))))
    exact hwalk p t.property (Or.inl rfl)
  have hne_outer : ∀ (r r' a b : V), (r = u ∨ r = v ∨ r = w) → (r' = u ∨ r' = v ∨ r' = w) →
      a ∈ S → b ∈ S → a ≠ b → s(r', b) ≠ s(r, a) := by
    intro r r' a b hr hr' ha hb hab hEq
    simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hEq
    rcases hEq with ⟨_, h⟩ | ⟨h, _⟩
    · exact hab h.symm
    · rcases hr' with rfl | rfl | rfl; exact ha.1 h.symm; exact ha.2.1 h.symm; exact ha.2.2 h.symm
  have hnr_x1_x2 : ¬ G0.Reachable x1S x2S := hno_reach u u x1S x2S (Or.inl rfl) (Or.inl rfl) hux₁ hux₂ (hne_outer u u x₁ x₂ (Or.inl rfl) (Or.inl rfl) x1S.property x2S.property hx12) hcut_x1
  have hnr_x1_y1 : ¬ G0.Reachable x1S y1S := hno_reach u v x1S y1S (Or.inl rfl) (Or.inr (Or.inl rfl)) hux₁ hvy₁ (hne_outer u v x₁ y₁ (Or.inl rfl) (Or.inr (Or.inl rfl)) x1S.property y1S.property hx1y1) hcut_x1
  have hnr_x1_y2 : ¬ G0.Reachable x1S y2S := hno_reach u v x1S y2S (Or.inl rfl) (Or.inr (Or.inl rfl)) hux₁ hvy₂ (hne_outer u v x₁ y₂ (Or.inl rfl) (Or.inr (Or.inl rfl)) x1S.property y2S.property hx1y2) hcut_x1
  have hnr_x1_z1 : ¬ G0.Reachable x1S z1S := hno_reach u w x1S z1S (Or.inl rfl) (Or.inr (Or.inr rfl)) hux₁ hwz₁ (hne_outer u w x₁ z₁ (Or.inl rfl) (Or.inr (Or.inr rfl)) x1S.property z1S.property hx1z1) hcut_x1
  have hnr_x1_z2 : ¬ G0.Reachable x1S z2S := hno_reach u w x1S z2S (Or.inl rfl) (Or.inr (Or.inr rfl)) hux₁ hwz₂ (hne_outer u w x₁ z₂ (Or.inl rfl) (Or.inr (Or.inr rfl)) x1S.property z2S.property hx1z2) hcut_x1
  have hnr_y1_x2 : ¬ G0.Reachable y1S x2S := hno_reach v u y1S x2S (Or.inr (Or.inl rfl)) (Or.inl rfl) hvy₁ hux₂ (hne_outer v u y₁ x₂ (Or.inr (Or.inl rfl)) (Or.inl rfl) y1S.property x2S.property hx2y1.symm) hcut_y1
  have hnr_y1_y2 : ¬ G0.Reachable y1S y2S := hno_reach v v y1S y2S (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl)) hvy₁ hvy₂ (hne_outer v v y₁ y₂ (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl)) y1S.property y2S.property hy12) hcut_y1
  have hnr_y1_z1 : ¬ G0.Reachable y1S z1S := hno_reach v w y1S z1S (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hvy₁ hwz₁ (hne_outer v w y₁ z₁ (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) y1S.property z1S.property hy1z1) hcut_y1
  have hnr_y1_z2 : ¬ G0.Reachable y1S z2S := hno_reach v w y1S z2S (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hvy₁ hwz₂ (hne_outer v w y₁ z₂ (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) y1S.property z2S.property hy1z2) hcut_y1
  have hnr_x2_y2 : ¬ G0.Reachable x2S y2S := hno_reach u v x2S y2S (Or.inl rfl) (Or.inr (Or.inl rfl)) hux₂ hvy₂ (hne_outer u v x₂ y₂ (Or.inl rfl) (Or.inr (Or.inl rfl)) x2S.property y2S.property hx2y2) hcut_x2
  have hnr_x2_z1 : ¬ G0.Reachable x2S z1S := hno_reach u w x2S z1S (Or.inl rfl) (Or.inr (Or.inr rfl)) hux₂ hwz₁ (hne_outer u w x₂ z₁ (Or.inl rfl) (Or.inr (Or.inr rfl)) x2S.property z1S.property hx2z1) hcut_x2
  have hnr_x2_z2 : ¬ G0.Reachable x2S z2S := hno_reach u w x2S z2S (Or.inl rfl) (Or.inr (Or.inr rfl)) hux₂ hwz₂ (hne_outer u w x₂ z₂ (Or.inl rfl) (Or.inr (Or.inr rfl)) x2S.property z2S.property hx2z2) hcut_x2
  have hnr_y2_z1 : ¬ G0.Reachable y2S z1S := hno_reach v w y2S z1S (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hvy₂ hwz₁ (hne_outer v w y₂ z₁ (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) y2S.property z1S.property hy2z1) hcut_y2
  have hnr_y2_z2 : ¬ G0.Reachable y2S z2S := hno_reach v w y2S z2S (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hvy₂ hwz₂ (hne_outer v w y₂ z₂ (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) y2S.property z2S.property hy2z2) hcut_y2
  have hnr_z1_z2 : ¬ G0.Reachable z1S z2S := hno_reach w w z1S z2S (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl)) hwz₁ hwz₂ (hne_outer w w z₁ z₂ (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl)) z1S.property z2S.property hz12) hcut_z1
  let S₁ : Set V := {t : V | ∃ ht : t ∈ S, G0.Reachable ⟨t, ht⟩ x1S ∨ G0.Reachable ⟨t, ht⟩ y1S}
  let S₂ : Set V := {t : V | ∃ ht : t ∈ S, G0.Reachable ⟨t, ht⟩ x2S ∨ G0.Reachable ⟨t, ht⟩ y2S}
  let S₃ : Set V := {t : V | ∃ ht : t ∈ S, G0.Reachable ⟨t, ht⟩ z1S ∨ G0.Reachable ⟨t, ht⟩ z2S}
  have hS1_sub : ∀ t ∈ S₁, t ∈ S := fun _ ⟨ht, _⟩ => ht
  have hS2_sub : ∀ t ∈ S₂, t ∈ S := fun _ ⟨ht, _⟩ => ht
  have hS3_sub : ∀ t ∈ S₃, t ∈ S := fun _ ⟨ht, _⟩ => ht
  have hx1_S1 : x₁ ∈ S₁ := ⟨x1S.property, Or.inl SimpleGraph.Reachable.rfl⟩
  have hy1_S1 : y₁ ∈ S₁ := ⟨y1S.property, Or.inr SimpleGraph.Reachable.rfl⟩
  have hx2_S2 : x₂ ∈ S₂ := ⟨x2S.property, Or.inl SimpleGraph.Reachable.rfl⟩
  have hy2_S2 : y₂ ∈ S₂ := ⟨y2S.property, Or.inr SimpleGraph.Reachable.rfl⟩
  have hz1_S3 : z₁ ∈ S₃ := ⟨z1S.property, Or.inl SimpleGraph.Reachable.rfl⟩
  have hz2_S3 : z₂ ∈ S₃ := ⟨z2S.property, Or.inr SimpleGraph.Reachable.rfl⟩
  have hdisj12 : Disjoint S₁ S₂ := by
    rw [Set.disjoint_left]; rintro t ⟨ht, h1 | h1⟩ ⟨_, h2 | h2⟩
    · exact hnr_x1_x2 (h1.symm.trans h2)
    · exact hnr_x1_y2 (h1.symm.trans h2)
    · exact hnr_y1_x2 (h1.symm.trans h2)
    · exact hnr_y1_y2 (h1.symm.trans h2)
  have hdisj13 : Disjoint S₁ S₃ := by
    rw [Set.disjoint_left]; rintro t ⟨ht, h1 | h1⟩ ⟨_, h3 | h3⟩
    · exact hnr_x1_z1 (h1.symm.trans h3)
    · exact hnr_x1_z2 (h1.symm.trans h3)
    · exact hnr_y1_z1 (h1.symm.trans h3)
    · exact hnr_y1_z2 (h1.symm.trans h3)
  have hdisj23 : Disjoint S₂ S₃ := by
    rw [Set.disjoint_left]; rintro t ⟨ht, h2 | h2⟩ ⟨_, h3 | h3⟩
    · exact hnr_x2_z1 (h2.symm.trans h3)
    · exact hnr_x2_z2 (h2.symm.trans h3)
    · exact hnr_y2_z1 (h2.symm.trans h3)
    · exact hnr_y2_z2 (h2.symm.trans h3)
  have hcover_S : ∀ t ∈ S, t ∈ S₁ ∨ t ∈ S₂ ∨ t ∈ S₃ := by
    intro t ht
    rcases hreach6 ⟨t, ht⟩ with h | h | h | h | h | h
    · exact Or.inl ⟨ht, Or.inl h⟩
    · exact Or.inr (Or.inl ⟨ht, Or.inl h⟩)
    · exact Or.inl ⟨ht, Or.inr h⟩
    · exact Or.inr (Or.inl ⟨ht, Or.inr h⟩)
    · exact Or.inr (Or.inr ⟨ht, Or.inl h⟩)
    · exact Or.inr (Or.inr ⟨ht, Or.inr h⟩)
  have hno_cross : ∀ (a b : V), G.Adj a b →
      (a ∈ S₁ → b ∈ S → b ∈ S₁) ∧ (a ∈ S₂ → b ∈ S → b ∈ S₂) ∧ (a ∈ S₃ → b ∈ S → b ∈ S₃) := by
    intro a b hab
    refine ⟨fun ⟨ha, h1⟩ hb => ⟨hb, h1.imp (fun r => (Adj.reachable (show G0.Adj ⟨b, hb⟩ ⟨a, ha⟩ from hab.symm)).trans r)
                                           (fun r => (Adj.reachable (show G0.Adj ⟨b, hb⟩ ⟨a, ha⟩ from hab.symm)).trans r)⟩,
            fun ⟨ha, h2⟩ hb => ⟨hb, h2.imp (fun r => (Adj.reachable (show G0.Adj ⟨b, hb⟩ ⟨a, ha⟩ from hab.symm)).trans r)
                                           (fun r => (Adj.reachable (show G0.Adj ⟨b, hb⟩ ⟨a, ha⟩ from hab.symm)).trans r)⟩,
            fun ⟨ha, h3⟩ hb => ⟨hb, h3.imp (fun r => (Adj.reachable (show G0.Adj ⟨b, hb⟩ ⟨a, ha⟩ from hab.symm)).trans r)
                                           (fun r => (Adj.reachable (show G0.Adj ⟨b, hb⟩ ⟨a, ha⟩ from hab.symm)).trans r)⟩⟩
  let Eall : Set (Sym2 V) := {s(x₁, y₁), s(x₂, y₂), s(z₁, z₂)}
  let Gplus := addEdges G Eall
  have hbuild_comp : ∀ (a b : S) (r₁ r₂ : V),
      a.val ≠ b.val → G.Adj r₁ a.val → G.Adj r₂ b.val → r₁ ∉ S → r₂ ∉ S →
      s(a.val, b.val) ∈ Eall →
      let Si : Set V := {t : V | ∃ ht : t ∈ S, G0.Reachable ⟨t, ht⟩ a ∨ G0.Reachable ⟨t, ht⟩ b}
      ∃ M : List (PathPiece Gplus),
        2 * M.length ≤ (Finset.univ.filter (· ∈ Si)).card + 1 ∧ PairwiseEdgeDisj M ∧
        edgeUnion M = {e ∈ G.edgeSet | ∀ t ∈ e, t ∈ Si} ∪ {s(a.val, b.val)} ∧
        (∀ P ∈ M, ∀ t ∈ P.walk.support, t ∈ Si) := by
    intro a b r₁ r₂ hab hr1a hr2b hr1n hr2n he_all Si
    let Gi : SimpleGraph Si := induceAdd G Si {s(a.val, b.val)}
    have haSi : a.val ∈ Si := ⟨a.property, Or.inl SimpleGraph.Reachable.rfl⟩
    have hbSi : b.val ∈ Si := ⟨b.property, Or.inr SimpleGraph.Reachable.rfl⟩
    have hGi_conn : Gi.Connected := by
      have : Nonempty Si := ⟨⟨a.val, haSi⟩⟩
      have hab' : Gi.Adj ⟨a.val, haSi⟩ ⟨b.val, hbSi⟩ := ⟨ne_of_apply_ne Subtype.val hab, Or.inr rfl⟩
      have hlift : ∀ {x y : S} (q : G0.Walk x y), (hx : x.val ∈ Si) →
          Gi.Reachable ⟨x.val, hx⟩ ⟨y.val, ⟨y.property, hx.2.imp
            (fun r => (Walk.reachable q).symm.trans r) (fun r => (Walk.reachable q).symm.trans r)⟩⟩ := by
        intro x y q
        induction q with
        | nil => intro _; exact SimpleGraph.Reachable.rfl
        | @cons x z y hxz rest ihq =>
          intro hx
          have hz : z.val ∈ Si := ⟨z.property, hx.2.imp (fun r => hxz.symm.reachable.trans r) (fun r => hxz.symm.reachable.trans r)⟩
          exact (Adj.reachable (show Gi.Adj ⟨x.val, hx⟩ ⟨z.val, hz⟩ from
            ⟨ne_of_apply_ne Subtype.val (G.ne_of_adj hxz), Or.inl hxz⟩)).trans (ihq hz)
      have hto_a : ∀ t : Si, Gi.Reachable t ⟨a.val, haSi⟩ := by
        intro t
        rcases t.property with ⟨htS, ha' | hb'⟩
        · obtain ⟨q⟩ := ha'; exact hlift q t.property
        · obtain ⟨q⟩ := hb'; exact (hlift q t.property).trans hab'.symm.reachable
      exact ⟨fun x y => (hto_a x).trans (hto_a y).symm⟩
    have hGi_deg : ∀ t : Si, Gi.degree t ≤ 5 := by
      intro t
      by_cases hta : t = ⟨a.val, haSi⟩
      · subst hta
        have hle := degree_induce_add_le G Gi ⟨a.val, haSi⟩ {r₁} {⟨b.val, hbSi⟩}
          (by intro z hz; simp only [Finset.mem_singleton] at hz; subst hz; exact ⟨hr1a.symm, fun h => hr1n h.1⟩)
          (by intro z hz hnot; rcases hz.2 with h1 | h2; exact absurd h1 hnot
              simp only [Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h2
              rcases h2 with ⟨_, h⟩ | ⟨h, _⟩; exact Finset.mem_singleton.mpr (Subtype.ext h); exact absurd h hab)
        simp only [Finset.card_singleton] at hle; have := hMax a.val; omega
      · by_cases htb : t = ⟨b.val, hbSi⟩
        · subst htb
          have hle := degree_induce_add_le G Gi ⟨b.val, hbSi⟩ {r₂} {⟨a.val, haSi⟩}
            (by intro z hz; simp only [Finset.mem_singleton] at hz; subst hz; exact ⟨hr2b.symm, fun h => hr2n h.1⟩)
            (by intro z hz hnot; rcases hz.2 with h1 | h2; exact absurd h1 hnot
                simp only [Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h2
                rcases h2 with ⟨h, _⟩ | ⟨_, h⟩; exact absurd h.symm hab; exact Finset.mem_singleton.mpr (Subtype.ext h))
          simp only [Finset.card_singleton] at hle; have := hMax b.val; omega
        · have hle := degree_induce_add_le G Gi t ∅ ∅ (by simp)
            (by intro z hz hnot; rcases hz.2 with h1 | h2; exact absurd h1 hnot
                simp only [Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h2
                rcases h2 with ⟨h, _⟩ | ⟨h, _⟩; exact absurd (Subtype.ext h) hta; exact absurd (Subtype.ext h) htb)
          simp only [Finset.card_empty] at hle; have := hMax t.val; omega
    have hcard_lt : Fintype.card Si < Fintype.card V := by
      have hcardS : Fintype.card S + 3 = Fintype.card V := card_subtype_ne3 huvn huwn hvwn
      have hle : Fintype.card Si ≤ Fintype.card S :=
        Fintype.card_le_of_injective (fun t : Si => (⟨t.val, t.property.1⟩ : S)) (fun _ _ h => Subtype.ext (congrArg (Subtype.val : S → V) h))
      omega
    obtain ⟨Li, hLi_dec, hLi_len⟩ := isGoodGraph_of_isFloorOrExc (ih Si Gi hcard_lt hGi_conn hGi_deg)
    obtain ⟨M, hM_len, hM_pd, hM_edge, hM_supp, _⟩ :=
      lift_induced_decomp (H := Gi) (Gplus := Gplus) (fun x y hxy =>
        ⟨Subtype.val_injective.ne hxy.1,
          hxy.2.elim Or.inl (fun hE => Or.inr (by simp only [Set.mem_singleton_iff] at hE; exact hE ▸ he_all))⟩) hLi_dec
    refine ⟨M, by have hc : Fintype.card Si = (Finset.univ.filter (· ∈ Si)).card := Fintype.card_of_subtype _ (by simp); omega, hM_pd, ?_, hM_supp⟩
    rw [hM_edge]; ext e
    induction e using Sym2.ind with | _ c d =>
    simp only [Set.mem_image, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨e', he', heq⟩
      induction e' using Sym2.ind with | _ x y =>
      simp only [Sym2.map_pair_eq] at heq
      rw [SimpleGraph.mem_edgeSet] at he'
      rcases he'.2 with hG | hE
      · left
        have hG' : s(c, d) ∈ G.edgeSet := heq ▸ (show s(x.val, y.val) ∈ G.edgeSet from hG)
        exact ⟨hG', fun t ht => by rw [← heq, Sym2.mem_iff] at ht; rcases ht with rfl | rfl; exact x.property; exact y.property⟩
      · right; rw [← heq]; exact hE
    · rintro (⟨hG, hall⟩ | hEq)
      · have hc : c ∈ Si := hall c (Sym2.mem_mk_left _ _)
        have hd : d ∈ Si := hall d (Sym2.mem_mk_right _ _)
        refine ⟨s(⟨c, hc⟩, ⟨d, hd⟩), ?_, rfl⟩
        rw [SimpleGraph.mem_edgeSet]
        exact ⟨ne_of_apply_ne Subtype.val hG.ne, Or.inl hG⟩
      · refine ⟨s(⟨a.val, haSi⟩, ⟨b.val, hbSi⟩), ?_, hEq.symm⟩
        rw [SimpleGraph.mem_edgeSet]
        exact ⟨ne_of_apply_ne Subtype.val hab, Or.inr rfl⟩
  obtain ⟨M₁, hM1_len, hM1_pd, hM1_ed, hM1_supp⟩ :=
    hbuild_comp x1S y1S u v hx1y1 hux₁ hvy₁ (fun h => h.1 rfl) (fun h => h.2.1 rfl) (Or.inl rfl)
  obtain ⟨M₂, hM2_len, hM2_pd, hM2_ed, hM2_supp⟩ :=
    hbuild_comp x2S y2S u v hx2y2 hux₂ hvy₂ (fun h => h.1 rfl) (fun h => h.2.1 rfl) (Or.inr (Or.inl rfl))
  obtain ⟨M₃, hM3_len, hM3_pd, hM3_ed, hM3_supp⟩ :=
    hbuild_comp z1S z2S w w hz12 hwz₁ hwz₂ (fun h => h.2.2 rfl) (fun h => h.2.2 rfl) (Or.inr (Or.inr rfl))
  have hnot_M123 : ∀ e, (u ∈ e ∨ v ∈ e ∨ w ∈ e) →
      e ∉ edgeUnion M₁ ∧ e ∉ edgeUnion M₂ ∧ e ∉ edgeUnion M₃ := by
    have h1 : ∀ (Si : Set V) (a b : S) (M : List (PathPiece Gplus)),
        (∀ t ∈ Si, t ∈ S) → edgeUnion M = {e ∈ G.edgeSet | ∀ t ∈ e, t ∈ Si} ∪ {s(a.val, b.val)} →
        ∀ e, (u ∈ e ∨ v ∈ e ∨ w ∈ e) → e ∉ edgeUnion M := by
      intro Si a b M hsub hMed e huvw hm; rw [hMed] at hm
      rcases hm with ⟨_, hall⟩ | rfl
      · rcases huvw with h | h | h
        · exact (hsub u (hall u h)).1 rfl
        · exact (hsub v (hall v h)).2.1 rfl
        · exact (hsub w (hall w h)).2.2 rfl
      · rcases huvw with h | h | h <;> (simp only [Sym2.mem_iff] at h; rcases h with h' | h')
        · exact a.property.1 h'.symm
        · exact b.property.1 h'.symm
        · exact a.property.2.1 h'.symm
        · exact b.property.2.1 h'.symm
        · exact a.property.2.2 h'.symm
        · exact b.property.2.2 h'.symm
    intro e huvw
    exact ⟨h1 S₁ x1S y1S M₁ hS1_sub hM1_ed e huvw,
           h1 S₂ x2S y2S M₂ hS2_sub hM2_ed e huvw,
           h1 S₃ z1S z2S M₃ hS3_sub hM3_ed e huvw⟩
  let r₁ : Gplus.Walk x₁ y₁ := walk3 (le_addEdges G Eall hux₁.symm) (le_addEdges G Eall huv) (le_addEdges G Eall hvy₁)
  have hr₁_ed : r₁.toSubgraph.edgeSet = {s(x₁, u), s(u, v), s(v, y₁)} := walk3_edgeSet _ _ _
  obtain ⟨M₁', hM1'_len, hM1'_pd, hM1'_ed, _⟩ :=
    replace_edge_in_list M₁ hM1_pd S₁ hM1_supp (by rw [hM1_ed]; exact Or.inr rfl)
      r₁ (walk3_isPath _ _ _ hvx1n.symm hx1y1 huy1n)
      (by intro t ht h1 h2; simp only [r₁, walk3, walk2, Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl | rfl | rfl
          · exact absurd rfl h1
          · exact fun h => (hS1_sub _ h).1 rfl
          · exact fun h => (hS1_sub _ h).2.1 rfl
          · exact absurd rfl h2)
      (by rw [hr₁_ed, Set.disjoint_left]; intro e he1 he2
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he1
          rcases he1 with rfl | rfl | rfl
          · exact (hnot_M123 _ (Or.inl (Sym2.mem_mk_right _ _))).1 he2.1
          · exact (hnot_M123 _ (Or.inl (Sym2.mem_mk_left _ _))).1 he2.1
          · exact (hnot_M123 _ (Or.inr (Or.inl (Sym2.mem_mk_left _ _)))).1 he2.1)
  let r₂ : Gplus.Walk x₂ y₂ :=
    walk4 (le_addEdges G Eall hux₂.symm) (le_addEdges G Eall huw) (le_addEdges G Eall hvw.symm) (le_addEdges G Eall hvy₂)
  have hr₂_ed : r₂.toSubgraph.edgeSet = {s(x₂, u), s(u, w), s(w, v), s(v, y₂)} := walk4_edgeSet _ _ _ _
  obtain ⟨M₂', hM2'_len, hM2'_pd, hM2'_ed, _⟩ :=
    replace_edge_in_list M₂ hM2_pd S₂ hM2_supp (by rw [hM2_ed]; exact Or.inr rfl)
      r₂ (walk4_isPath _ _ _ _ hwx2n.symm hvx2n.symm hx2y2 huvn huy2n hwy2n)
      (by intro t ht h1 h2; simp only [r₂, walk4, walk3, walk2, Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl | rfl | rfl | rfl
          · exact absurd rfl h1
          · exact fun h => (hS2_sub _ h).1 rfl
          · exact fun h => (hS2_sub _ h).2.2 rfl
          · exact fun h => (hS2_sub _ h).2.1 rfl
          · exact absurd rfl h2)
      (by rw [hr₂_ed, Set.disjoint_left]; intro e he1 he2
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he1
          rcases he1 with rfl | rfl | rfl | rfl
          · exact (hnot_M123 _ (Or.inl (Sym2.mem_mk_right _ _))).2.1 he2.1
          · exact (hnot_M123 _ (Or.inl (Sym2.mem_mk_left _ _))).2.1 he2.1
          · exact (hnot_M123 _ (Or.inr (Or.inr (Sym2.mem_mk_left _ _)))).2.1 he2.1
          · exact (hnot_M123 _ (Or.inr (Or.inl (Sym2.mem_mk_left _ _)))).2.1 he2.1)
  let r₃ : Gplus.Walk z₁ z₂ := walk2 (le_addEdges G Eall hwz₁.symm) (le_addEdges G Eall hwz₂)
  have hr₃_ed : r₃.toSubgraph.edgeSet = {s(z₁, w), s(w, z₂)} := walk2_edgeSet _ _
  obtain ⟨M₃', hM3'_len, hM3'_pd, hM3'_ed, _⟩ :=
    replace_edge_in_list M₃ hM3_pd S₃ hM3_supp (by rw [hM3_ed]; exact Or.inr rfl)
      r₃ (walk2_isPath _ _ hz12)
      (by intro t ht h1 h2; simp only [r₃, walk2, Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl | rfl
          · exact absurd rfl h1
          · exact fun h => (hS3_sub _ h).2.2 rfl
          · exact absurd rfl h2)
      (by rw [hr₃_ed, Set.disjoint_left]; intro e he1 he2
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he1
          rcases he1 with rfl | rfl
          · exact (hnot_M123 _ (Or.inr (Or.inr (Sym2.mem_mk_right _ _)))).2.2 he2.1
          · exact (hnot_M123 _ (Or.inr (Or.inr (Sym2.mem_mk_left _ _)))).2.2 he2.1)
  have hdisj_raw : ∀ (Si Sj : Set V) (a b c d : S) (Mi Mj : List (PathPiece Gplus)),
      Disjoint Si Sj → a.val ∈ Si → b.val ∈ Si → c.val ∈ Sj → d.val ∈ Sj →
      edgeUnion Mi = {e ∈ G.edgeSet | ∀ t ∈ e, t ∈ Si} ∪ {s(a.val, b.val)} →
      edgeUnion Mj = {e ∈ G.edgeSet | ∀ t ∈ e, t ∈ Sj} ∪ {s(c.val, d.val)} →
      Disjoint (edgeUnion Mi) (edgeUnion Mj) := by
    intro Si Sj a b c d Mi Mj hd ha hb hc hd' hMi hMj
    rw [hMi, hMj, Set.disjoint_left]; intro e h1 h2
    induction e using Sym2.ind with | _ p q =>
    have hp1 : p ∈ Si := by
      rcases h1 with ⟨_, h⟩ | hEq
      · exact h p (Sym2.mem_mk_left _ _)
      · simp only [Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hEq
        rcases hEq with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact ha; exact hb
    have hp2 : p ∈ Sj := by
      rcases h2 with ⟨_, h⟩ | hEq
      · exact h p (Sym2.mem_mk_left _ _)
      · simp only [Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hEq
        rcases hEq with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact hc; exact hd'
    exact Set.disjoint_left.mp hd hp1 hp2
  have hd12_raw := hdisj_raw S₁ S₂ x1S y1S x2S y2S M₁ M₂ hdisj12 hx1_S1 hy1_S1 hx2_S2 hy2_S2 hM1_ed hM2_ed
  have hd13_raw := hdisj_raw S₁ S₃ x1S y1S z1S z2S M₁ M₃ hdisj13 hx1_S1 hy1_S1 hz1_S3 hz2_S3 hM1_ed hM3_ed
  have hd23_raw := hdisj_raw S₂ S₃ x2S y2S z1S z2S M₂ M₃ hdisj23 hx2_S2 hy2_S2 hz1_S3 hz2_S3 hM2_ed hM3_ed
  have hd23' : Disjoint (edgeUnion M₂') (edgeUnion M₃') := by
    rw [hM2'_ed, hr₂_ed, hM3'_ed, hr₃_ed, Set.disjoint_left]; intro e h2 h3
    rcases h2 with h2r | h2m <;> rcases h3 with h3r | h3m
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h2r h3r
      rcases h2r with rfl | rfl | rfl | rfl <;> rcases h3r with h | h <;>
      · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        all_goals first
          | exact huvn h1 | exact huvn.symm h1 | exact huvn h2 | exact huvn.symm h2
          | exact huwn h1 | exact huwn.symm h1 | exact huwn h2 | exact huwn.symm h2
          | exact hvwn h1 | exact hvwn.symm h1 | exact hvwn h2 | exact hvwn.symm h2
          | exact hux2n h1 | exact hux2n.symm h1 | exact hux2n h2 | exact hux2n.symm h2
          | exact hwx2n h1 | exact hwx2n.symm h1 | exact hwx2n h2 | exact hwx2n.symm h2
          | exact huz1n h1 | exact huz1n.symm h1 | exact huz1n h2 | exact huz1n.symm h2
          | exact huz2n h1 | exact huz2n.symm h1 | exact huz2n h2 | exact huz2n.symm h2
          | exact hvz1n h1 | exact hvz1n.symm h1 | exact hvz1n h2 | exact hvz1n.symm h2
          | exact hvz2n h1 | exact hvz2n.symm h1 | exact hvz2n h2 | exact hvz2n.symm h2
          | exact hwy2n h1 | exact hwy2n.symm h1 | exact hwy2n h2 | exact hwy2n.symm h2
          | exact hy2z1 h1 | exact hy2z1.symm h1 | exact hy2z1 h2 | exact hy2z1.symm h2
          | exact hy2z2 h1 | exact hy2z2.symm h1 | exact hy2z2 h2 | exact hy2z2.symm h2
    · rcases h2r with rfl | rfl | rfl | rfl
      · exact (hnot_M123 _ (Or.inl (Sym2.mem_mk_right _ _))).2.2 h3m.1
      · exact (hnot_M123 _ (Or.inl (Sym2.mem_mk_left _ _))).2.2 h3m.1
      · exact (hnot_M123 _ (Or.inr (Or.inr (Sym2.mem_mk_left _ _)))).2.2 h3m.1
      · exact (hnot_M123 _ (Or.inr (Or.inl (Sym2.mem_mk_left _ _)))).2.2 h3m.1
    · rcases h3r with rfl | rfl
      · exact (hnot_M123 _ (Or.inr (Or.inr (Sym2.mem_mk_right _ _)))).2.1 h2m.1
      · exact (hnot_M123 _ (Or.inr (Or.inr (Sym2.mem_mk_left _ _)))).2.1 h2m.1
    · exact Set.disjoint_left.mp hd23_raw h2m.1 h3m.1
  have hd1_23' : Disjoint (edgeUnion M₁') (edgeUnion (M₂' ++ M₃')) := by
    rw [edgeUnion_append, hM1'_ed, hr₁_ed, hM2'_ed, hr₂_ed, hM3'_ed, hr₃_ed, Set.disjoint_left]
    intro e h1 h23
    rcases h1 with h1r | h1m
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1r
      rcases h23 with (h2r | h2m) | (h3r | h3m)
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h2r
        rcases h1r with rfl | rfl | rfl <;> rcases h2r with h | h | h | h <;>
        · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          all_goals first
            | exact huvn h1 | exact huvn.symm h1 | exact huvn h2 | exact huvn.symm h2
            | exact huwn h1 | exact huwn.symm h1 | exact huwn h2 | exact huwn.symm h2
            | exact hvwn h1 | exact hvwn.symm h1 | exact hvwn h2 | exact hvwn.symm h2
            | exact hx12 h1 | exact hx12.symm h1 | exact hx12 h2 | exact hx12.symm h2
            | exact hux1n h1 | exact hux1n.symm h1 | exact hux1n h2 | exact hux1n.symm h2
            | exact hux2n h1 | exact hux2n.symm h1 | exact hux2n h2 | exact hux2n.symm h2
            | exact hvx1n h1 | exact hvx1n.symm h1 | exact hvx1n h2 | exact hvx1n.symm h2
            | exact hwx1n h1 | exact hwx1n.symm h1 | exact hwx1n h2 | exact hwx1n.symm h2
            | exact huy1n h1 | exact huy1n.symm h1 | exact huy1n h2 | exact huy1n.symm h2
            | exact hvy1n h1 | exact hvy1n.symm h1 | exact hvy1n h2 | exact hvy1n.symm h2
            | exact hwy1n h1 | exact hwy1n.symm h1 | exact hwy1n h2 | exact hwy1n.symm h2
            | exact hy12 h1 | exact hy12.symm h1 | exact hy12 h2 | exact hy12.symm h2
            | exact huy2n h1 | exact huy2n.symm h1 | exact huy2n h2 | exact huy2n.symm h2 | exact hvx2n h1 | exact hvx2n.symm h1 | exact hvx2n h2 | exact hvx2n.symm h2
      · rcases h1r with rfl | rfl | rfl
        · exact (hnot_M123 _ (Or.inl (Sym2.mem_mk_right _ _))).2.1 h2m.1
        · exact (hnot_M123 _ (Or.inl (Sym2.mem_mk_left _ _))).2.1 h2m.1
        · exact (hnot_M123 _ (Or.inr (Or.inl (Sym2.mem_mk_left _ _)))).2.1 h2m.1
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h3r
        rcases h1r with rfl | rfl | rfl <;> rcases h3r with h | h <;>
        · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          all_goals first
            | exact huwn h1 | exact huwn.symm h1 | exact huwn h2 | exact huwn.symm h2
            | exact hvwn h1 | exact hvwn.symm h1 | exact hvwn h2 | exact hvwn.symm h2
            | exact hwx1n h1 | exact hwx1n.symm h1 | exact hwx1n h2 | exact hwx1n.symm h2
            | exact hwy1n h1 | exact hwy1n.symm h1 | exact hwy1n h2 | exact hwy1n.symm h2
            | exact huz1n h1 | exact huz1n.symm h1 | exact huz1n h2 | exact huz1n.symm h2
            | exact huz2n h1 | exact huz2n.symm h1 | exact huz2n h2 | exact huz2n.symm h2
            | exact hvz1n h1 | exact hvz1n.symm h1 | exact hvz1n h2 | exact hvz1n.symm h2
            | exact hvz2n h1 | exact hvz2n.symm h1 | exact hvz2n h2 | exact hvz2n.symm h2
      · rcases h1r with rfl | rfl | rfl
        · exact (hnot_M123 _ (Or.inl (Sym2.mem_mk_right _ _))).2.2 h3m.1
        · exact (hnot_M123 _ (Or.inl (Sym2.mem_mk_left _ _))).2.2 h3m.1
        · exact (hnot_M123 _ (Or.inr (Or.inl (Sym2.mem_mk_left _ _)))).2.2 h3m.1
    · rcases h23 with (h2r | h2m) | (h3r | h3m)
      · rcases h2r with rfl | rfl | rfl | rfl
        · exact (hnot_M123 _ (Or.inl (Sym2.mem_mk_right _ _))).1 h1m.1
        · exact (hnot_M123 _ (Or.inl (Sym2.mem_mk_left _ _))).1 h1m.1
        · exact (hnot_M123 _ (Or.inr (Or.inr (Sym2.mem_mk_left _ _)))).1 h1m.1
        · exact (hnot_M123 _ (Or.inr (Or.inl (Sym2.mem_mk_left _ _)))).1 h1m.1
      · exact Set.disjoint_left.mp hd12_raw h1m.1 h2m.1
      · rcases h3r with rfl | rfl
        · exact (hnot_M123 _ (Or.inr (Or.inr (Sym2.mem_mk_right _ _)))).1 h1m.1
        · exact (hnot_M123 _ (Or.inr (Or.inr (Sym2.mem_mk_left _ _)))).1 h1m.1
      · exact Set.disjoint_left.mp hd13_raw h1m.1 h3m.1
  have hpd_fin : PairwiseEdgeDisj (M₁' ++ (M₂' ++ M₃')) :=
    pairwiseEdgeDisj_append_of_disjoint hM1'_pd
      (pairwiseEdgeDisj_append_of_disjoint hM2'_pd hM3'_pd hd23') hd1_23'
  have hunion_fin : edgeUnion (M₁' ++ (M₂' ++ M₃')) = G.edgeSet := by
    rw [edgeUnion_append, edgeUnion_append, hM1'_ed, hr₁_ed, hM1_ed, hM2'_ed, hr₂_ed, hM2_ed, hM3'_ed, hr₃_ed, hM3_ed]
    ext e
    simp only [Set.mem_union, Set.mem_diff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (((rfl | rfl | rfl) | ⟨⟨heG, _⟩ | hEq, hne⟩) |
              ((rfl | rfl | rfl | rfl) | ⟨⟨heG, _⟩ | hEq, hne⟩) |
              ((rfl | rfl) | ⟨⟨heG, _⟩ | hEq, hne⟩))
      · exact hux₁.symm
      · exact huv
      · exact hvy₁
      · exact heG
      · exact absurd hEq hne
      · exact hux₂.symm
      · exact huw
      · exact hvw.symm
      · exact hvy₂
      · exact heG
      · exact absurd hEq hne
      · exact hwz₁.symm
      · exact hwz₂
      · exact heG
      · exact absurd hEq hne
    · intro heG
      by_cases huvw : u ∈ e ∨ v ∈ e ∨ w ∈ e
      · rcases (hinc e).mp ⟨heG, huvw⟩ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl (Or.inl (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inl (Or.inl (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))))
        · exact Or.inl (Or.inl (Or.inl Sym2.eq_swap))
        · exact Or.inr (Or.inl (Or.inl (Or.inl Sym2.eq_swap)))
        · exact Or.inl (Or.inl (Or.inr (Or.inr rfl)))
        · exact Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr rfl)))))
        · exact Or.inr (Or.inr (Or.inl (Or.inl Sym2.eq_swap)))
        · exact Or.inr (Or.inr (Or.inl (Or.inr rfl)))
      · push Not at huvw
        induction e using Sym2.ind with | _ p q =>
        simp only [SimpleGraph.mem_edgeSet, Sym2.mem_iff, not_or] at heG huvw
        have hpS : p ∈ S := ⟨Ne.symm huvw.1.1, Ne.symm huvw.2.1.1, Ne.symm huvw.2.2.1⟩
        have hqS : q ∈ S := ⟨Ne.symm huvw.1.2, Ne.symm huvw.2.1.2, Ne.symm huvw.2.2.2⟩
        rcases hcover_S p hpS with hp1 | hp2 | hp3
        · have hq1 : q ∈ S₁ := (hno_cross p q heG).1 hp1 hqS
          left; right
          refine ⟨Or.inl ⟨heG, fun t ht => (Sym2.mem_iff.mp ht).elim (fun h => h ▸ hp1) (fun h => h ▸ hq1)⟩, ?_⟩
          intro hEq
          have hadj : G.Adj x₁ y₁ := by simpa [SimpleGraph.mem_edgeSet] using (hEq ▸ (show s(p, q) ∈ G.edgeSet from heG) : s(x₁, y₁) ∈ G.edgeSet)
          exact hnr_x1_y1 (Adj.reachable (show G0.Adj x1S y1S from hadj))
        · have hq2 : q ∈ S₂ := (hno_cross p q heG).2.1 hp2 hqS
          right; left; right
          refine ⟨Or.inl ⟨heG, fun t ht => (Sym2.mem_iff.mp ht).elim (fun h => h ▸ hp2) (fun h => h ▸ hq2)⟩, ?_⟩
          intro hEq
          have hadj : G.Adj x₂ y₂ := by simpa [SimpleGraph.mem_edgeSet] using (hEq ▸ (show s(p, q) ∈ G.edgeSet from heG) : s(x₂, y₂) ∈ G.edgeSet)
          exact hnr_x2_y2 (Adj.reachable (show G0.Adj x2S y2S from hadj))
        · have hq3 : q ∈ S₃ := (hno_cross p q heG).2.2 hp3 hqS
          right; right; right
          refine ⟨Or.inl ⟨heG, fun t ht => (Sym2.mem_iff.mp ht).elim (fun h => h ▸ hp3) (fun h => h ▸ hq3)⟩, ?_⟩
          intro hEq
          have hadj : G.Adj z₁ z₂ := by simpa [SimpleGraph.mem_edgeSet] using (hEq ▸ (show s(p, q) ∈ G.edgeSet from heG) : s(z₁, z₂) ∈ G.edgeSet)
          exact hnr_z1_z2 (Adj.reachable (show G0.Adj z1S z2S from hadj))
  have hcard_sum : (Finset.univ.filter (· ∈ S₁)).card + (Finset.univ.filter (· ∈ S₂)).card +
      (Finset.univ.filter (· ∈ S₃)).card + 3 = Fintype.card V := by
    have hcardS : Fintype.card S + 3 = Fintype.card V := card_subtype_ne3 huvn huwn hvwn
    let f₁ : Finset V := Finset.univ.filter (· ∈ S₁)
    let f₂ : Finset V := Finset.univ.filter (· ∈ S₂)
    let f₃ : Finset V := Finset.univ.filter (· ∈ S₃)
    let fS : Finset V := Finset.univ.filter (· ∈ S)
    have hcS : Fintype.card S = fS.card := Fintype.card_of_subtype fS (by simp [fS])
    have hd12f : Disjoint f₁ f₂ := Finset.disjoint_left.mpr fun t h1 h2 =>
      Set.disjoint_left.mp hdisj12 (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hd12_3f : Disjoint (f₁ ∪ f₂) f₃ := Finset.disjoint_left.mpr fun t h12 h3 => by
      rcases Finset.mem_union.mp h12 with h1 | h2
      · exact Set.disjoint_left.mp hdisj13 (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h3).2
      · exact Set.disjoint_left.mp hdisj23 (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h3).2
    have hunionf : f₁ ∪ f₂ ∪ f₃ = fS := by
      ext t; simp only [f₁, f₂, f₃, fS, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by rintro ((h | h) | h); exact hS1_sub t h; exact hS2_sub t h; exact hS3_sub t h,
             fun h => by rcases hcover_S t h with h1 | h2 | h3; exact Or.inl (Or.inl h1); exact Or.inl (Or.inr h2); exact Or.inr h3⟩
    have hsum : f₁.card + f₂.card + f₃.card = fS.card := by
      rw [← Finset.card_union_of_disjoint hd12f, ← Finset.card_union_of_disjoint hd12_3f, hunionf]
    dsimp only [f₁, f₂, f₃] at hsum; omega
  have hc1_eq : (Finset.univ.filter (· ∈ {t : V | ∃ ht : t ∈ S, G0.Reachable ⟨t, ht⟩ x1S ∨ G0.Reachable ⟨t, ht⟩ y1S})).card = (Finset.univ.filter (· ∈ S₁)).card := by congr 1
  have hc2_eq : (Finset.univ.filter (· ∈ {t : V | ∃ ht : t ∈ S, G0.Reachable ⟨t, ht⟩ x2S ∨ G0.Reachable ⟨t, ht⟩ y2S})).card = (Finset.univ.filter (· ∈ S₂)).card := by congr 1
  have hc3_eq : (Finset.univ.filter (· ∈ {t : V | ∃ ht : t ∈ S, G0.Reachable ⟨t, ht⟩ z1S ∨ G0.Reachable ⟨t, ht⟩ z2S})).card = (Finset.univ.filter (· ∈ S₃)).card := by congr 1
  obtain ⟨L, hL_dec, hL_len⟩ := cast_decomp_of_edgeUnion_eq (M₁' ++ (M₂' ++ M₃')) hpd_fin hunion_fin
  refine ⟨L, hL_dec, ?_⟩
  simp only [List.length_append] at hL_len
  omega

/-- Reducible configuration `C₅`: a triangle `uvw` with `d(u) = 4` and `d(v), d(w) ∈ {2, 4}`. -/
private theorem reduce_C5 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hMax : ∀ z, G.degree z ≤ 5) (ih : SmallerFloor (Fintype.card V))
    (hcard6 : 6 ≤ Fintype.card V)
    (u v w : V)
    (huv : G.Adj u v) (huw : G.Adj u w) (hvw : G.Adj v w)
    (hdu : G.degree u = 4)
    (hdv : G.degree v = 2 ∨ G.degree v = 4)
    (hdw : G.degree w = 2 ∨ G.degree w = 4) :
    IsFloorGood G := by
  classical
  have hex2 : ∀ (a b c : V), G.Adj a b → G.Adj a c → b ≠ c → G.degree a = 4 →
      ∃ t₁ t₂ : V, G.Adj a t₁ ∧ G.Adj a t₂ ∧ t₁ ≠ t₂ ∧ t₁ ≠ b ∧ t₁ ≠ c ∧ t₂ ≠ b ∧ t₂ ≠ c ∧
        (∀ z, G.Adj a z ↔ z = b ∨ z = c ∨ z = t₁ ∨ z = t₂) := by
    intro a b c hab hac hbc hda
    have hsub : ({b, c} : Finset V) ⊆ G.neighborFinset a := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact (mem_neighborFinset G a _).mpr hab
      · exact (mem_neighborFinset G a _).mpr hac
    have hcard2 : (G.neighborFinset a \ {b, c}).card = 2 := by
      rw [Finset.card_sdiff_of_subset hsub, G.card_neighborFinset_eq_degree, hda, Finset.card_pair hbc]
    obtain ⟨t₁, t₂, ht12, hEq⟩ := Finset.card_eq_two.mp hcard2
    have ht1 : t₁ ∈ G.neighborFinset a \ {b, c} := hEq ▸ Finset.mem_insert_self t₁ {t₂}
    have ht2 : t₂ ∈ G.neighborFinset a \ {b, c} := hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self t₂)
    rcases Finset.mem_sdiff.mp ht1 with ⟨ha1, hn1⟩
    rcases Finset.mem_sdiff.mp ht2 with ⟨ha2, hn2⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn1 hn2
    refine ⟨t₁, t₂, (mem_neighborFinset G a _).mp ha1, (mem_neighborFinset G a _).mp ha2,
      ht12, hn1.1, hn1.2, hn2.1, hn2.2, ?_⟩
    intro z
    rw [← mem_neighborFinset]
    constructor
    · intro hz
      by_cases h1 : z = b; exact Or.inl h1
      by_cases h2 : z = c; exact Or.inr (Or.inl h2)
      have : z ∈ ({t₁, t₂} : Finset V) := hEq ▸ Finset.mem_sdiff.mpr ⟨hz, by simp [h1, h2]⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      exact Or.inr (Or.inr this)
    · rintro (rfl | rfl | rfl | rfl)
      · exact (mem_neighborFinset G a _).mpr hab
      · exact (mem_neighborFinset G a _).mpr hac
      · exact ha1
      · exact ha2
  have hcommon_pair : ∀ (a b c p₁ p₂ q₁ q₂ : V),
      G.Adj a b → G.Adj a c → G.Adj b c →
      G.degree a = 4 → G.degree b = 4 → (G.degree c = 2 ∨ G.degree c = 4) →
      G.Adj a p₁ → G.Adj a p₂ → p₁ ≠ p₂ → p₁ ≠ b → p₁ ≠ c → p₂ ≠ b → p₂ ≠ c →
      G.Adj b q₁ → G.Adj b q₂ → q₁ ≠ q₂ → q₁ ≠ a → q₁ ≠ c → q₂ ≠ a → q₂ ≠ c →
      (p₁ = q₁ ∨ p₁ = q₂ ∨ p₂ = q₁ ∨ p₂ = q₂) → IsFloorGood G := by
    intro a b c p₁ p₂ q₁ q₂ hab hac hbc hda hdb hdc hap₁ hap₂ hp12 hp1b hp1c hp2b hp2c
      hbq₁ hbq₂ hq12 hq1a hq1c hq2a hq2c hor
    have hnorm : ∀ (x₁ x₂ y₁ y₂ : V),
        G.Adj a x₁ → G.Adj a x₂ → x₁ ≠ x₂ → x₁ ≠ b → x₁ ≠ c → x₂ ≠ b → x₂ ≠ c →
        G.Adj b y₁ → G.Adj b y₂ → y₁ ≠ y₂ → y₁ ≠ a → y₁ ≠ c → y₂ ≠ a → y₂ ≠ c →
        x₁ = y₁ → IsFloorGood G := by
      intro x₁ x₂ y₁ y₂ hax1 hax2 hx12 hx1b hx1c hx2b hx2c hby1 hby2 hy12 hy1a hy1c hy2a hy2c hEq
      subst hEq
      by_cases h2 : x₂ = y₂
      · subst h2
        exact c5_three_common G hConn hMax ih hcard6 a b c x₁ x₂ hab hda hdb hdc hac hax1 hax2 hbc hby1 hby2
          hx1c.symm hx2c.symm hx12
      · exact reduce_C3 G hConn hMax ih a b c x₁ x₂ y₂ hab hda hdb hac hax1 hax2 hbc hby1 hby2
          hx1c.symm hx2c hx12.symm hx2b hy2c hy12.symm hy2a h2
    rcases hor with h | h | h | h
    · exact hnorm p₁ p₂ q₁ q₂ hap₁ hap₂ hp12 hp1b hp1c hp2b hp2c hbq₁ hbq₂ hq12 hq1a hq1c hq2a hq2c h
    · exact hnorm p₁ p₂ q₂ q₁ hap₁ hap₂ hp12 hp1b hp1c hp2b hp2c hbq₂ hbq₁ hq12.symm hq2a hq2c hq1a hq1c h
    · exact hnorm p₂ p₁ q₁ q₂ hap₂ hap₁ hp12.symm hp2b hp2c hp1b hp1c hbq₁ hbq₂ hq12 hq1a hq1c hq2a hq2c h
    · exact hnorm p₂ p₁ q₂ q₁ hap₂ hap₁ hp12.symm hp2b hp2c hp1b hp1c hbq₂ hbq₁ hq12.symm hq2a hq2c hq1a hq1c h
  have hdeg2_case : ∀ (v' w' : V), G.Adj u v' → G.Adj u w' → G.Adj v' w' →
      G.degree v' = 2 → (G.degree w' = 2 ∨ G.degree w' = 4) → IsFloorGood G := by
    intro v' w' huv' huw' hv'w' hdv' hdw'
    obtain ⟨x₁, x₂, hux₁, hux₂, hx12, hx1v, hx1w, hx2v, hx2w, _⟩ := hex2 u v' w' huv' huw' hv'w'.ne hdu
    rcases hdw' with hdw2 | hdw4
    · have hNw2 : ∀ z, G.Adj w' z ↔ z = u ∨ z = v' := by
        have hsub : ({u, v'} : Finset V) ⊆ G.neighborFinset w' := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact (mem_neighborFinset G w' _).mpr huw'.symm
          · exact (mem_neighborFinset G w' _).mpr hv'w'.symm
        have hEq := Finset.eq_of_subset_of_card_le hsub
          (by rw [Finset.card_pair huv'.ne, G.card_neighborFinset_eq_degree, hdw2])
        intro z; rw [← mem_neighborFinset, ← hEq]; simp
      have hn1 : ¬ G.Adj w' x₁ := fun h => ((hNw2 x₁).mp h).elim hux₁.ne.symm hx1v
      have hn2 : ¬ G.Adj w' x₂ := fun h => ((hNw2 x₂).mp h).elim hux₂.ne.symm hx2v
      exact c5_deg2_vertex G hConn hMax ih hcard6 u v' w' x₁ x₂ huv' huw' hv'w' hdu hdv' (Or.inl hdw2)
        hux₁ hux₂ hx12 hx1v hx1w hx2v hx2w hn1 hn2
    · obtain ⟨z₁, z₂, hwz₁, hwz₂, hz12, hz1u, hz1v, hz2u, hz2v, hNw4⟩ :=
        hex2 w' u v' huw'.symm hv'w'.symm huv'.ne hdw4
      by_cases hcom : x₁ = z₁ ∨ x₁ = z₂ ∨ x₂ = z₁ ∨ x₂ = z₂
      · exact hcommon_pair u w' v' x₁ x₂ z₁ z₂ huw' huv' hv'w'.symm hdu hdw4 (Or.inl hdv')
          hux₁ hux₂ hx12 hx1w hx1v hx2w hx2v hwz₁ hwz₂ hz12 hz1u hz1v hz2u hz2v hcom
      · push Not at hcom
        have hn1 : ¬ G.Adj w' x₁ := fun h => by
          rcases (hNw4 x₁).mp h with h' | h' | h' | h'
          exact hux₁.ne.symm h'; exact hx1v h'; exact hcom.1 h'; exact hcom.2.1 h'
        have hn2 : ¬ G.Adj w' x₂ := fun h => by
          rcases (hNw4 x₂).mp h with h' | h' | h' | h'
          exact hux₂.ne.symm h'; exact hx2v h'; exact hcom.2.2.1 h'; exact hcom.2.2.2 h'
        exact c5_deg2_vertex G hConn hMax ih hcard6 u v' w' x₁ x₂ huv' huw' hv'w' hdu hdv' (Or.inr hdw4)
          hux₁ hux₂ hx12 hx1v hx1w hx2v hx2w hn1 hn2
  rcases hdv with hdv2 | hdv4
  · exact hdeg2_case v w huv huw hvw hdv2 hdw
  rcases hdw with hdw2 | hdw4
  · exact hdeg2_case w v huw huv hvw.symm hdw2 (Or.inr hdv4)
  obtain ⟨x₁, x₂, hux₁, hux₂, hx12, hx1v, hx1w, hx2v, hx2w, _⟩ := hex2 u v w huv huw hvw.ne hdu
  obtain ⟨y₁, y₂, hvy₁, hvy₂, hy12, hy1u, hy1w, hy2u, hy2w, _⟩ := hex2 v u w huv.symm hvw huw.ne hdv4
  obtain ⟨z₁, z₂, hwz₁, hwz₂, hz12, hz1u, hz1v, hz2u, hz2v, _⟩ := hex2 w u v huw.symm hvw.symm huv.ne hdw4
  by_cases hxy : x₁ = y₁ ∨ x₁ = y₂ ∨ x₂ = y₁ ∨ x₂ = y₂
  · exact hcommon_pair u v w x₁ x₂ y₁ y₂ huv huw hvw hdu hdv4 (Or.inr hdw4)
      hux₁ hux₂ hx12 hx1v hx1w hx2v hx2w hvy₁ hvy₂ hy12 hy1u hy1w hy2u hy2w hxy
  by_cases hxz : x₁ = z₁ ∨ x₁ = z₂ ∨ x₂ = z₁ ∨ x₂ = z₂
  · exact hcommon_pair u w v x₁ x₂ z₁ z₂ huw huv hvw.symm hdu hdw4 (Or.inr hdv4)
      hux₁ hux₂ hx12 hx1w hx1v hx2w hx2v hwz₁ hwz₂ hz12 hz1u hz1v hz2u hz2v hxz
  by_cases hyz : y₁ = z₁ ∨ y₁ = z₂ ∨ y₂ = z₁ ∨ y₂ = z₂
  · exact hcommon_pair v w u y₁ y₂ z₁ z₂ hvw huv.symm huw.symm hdv4 hdw4 (Or.inr hdu)
      hvy₁ hvy₂ hy12 hy1w hy1u hy2w hy2u hwz₁ hwz₂ hz12 hz1v hz1u hz2v hz2u hyz
  push Not at hxy hxz hyz
  have hdist : ([u, v, w, x₁, x₂, y₁, y₂, z₁, z₂] : List V).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true, ← ne_eq]
    exact ⟨⟨huv.ne, huw.ne, hux₁.ne, hux₂.ne, hy1u.symm, hy2u.symm, hz1u.symm, hz2u.symm⟩,
           ⟨hvw.ne, hx1v.symm, hx2v.symm, hvy₁.ne, hvy₂.ne, hz1v.symm, hz2v.symm⟩,
           ⟨hx1w.symm, hx2w.symm, hy1w.symm, hy2w.symm, hwz₁.ne, hwz₂.ne⟩,
           ⟨hx12, hxy.1, hxy.2.1, hxz.1, hxz.2.1⟩, ⟨hxy.2.2.1, hxy.2.2.2, hxz.2.2.1, hxz.2.2.2⟩,
           ⟨hy12, hyz.1, hyz.2.1⟩, ⟨hyz.2.2.1, hyz.2.2.2⟩, hz12⟩
  by_cases hc1 : (delEdges G {s(u, x₁)}).Connected
  · exact c5_non_cut_edge G hConn hMax ih u v w x₁ x₂ y₁ y₂ z₁ z₂ huv huw hvw hdu hdv4 hdw4
      hux₁ hux₂ hvy₁ hvy₂ hwz₁ hwz₂ hdist hc1
  by_cases hc2 : (delEdges G {s(u, x₂)}).Connected
  · exact c5_non_cut_edge G hConn hMax ih u v w x₂ x₁ y₁ y₂ z₁ z₂ huv huw hvw hdu hdv4 hdw4
      hux₂ hux₁ hvy₁ hvy₂ hwz₁ hwz₂ (by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true, ← ne_eq]
        exact ⟨⟨huv.ne, huw.ne, hux₂.ne, hux₁.ne, hy1u.symm, hy2u.symm, hz1u.symm, hz2u.symm⟩,
               ⟨hvw.ne, hx2v.symm, hx1v.symm, hvy₁.ne, hvy₂.ne, hz1v.symm, hz2v.symm⟩,
               ⟨hx2w.symm, hx1w.symm, hy1w.symm, hy2w.symm, hwz₁.ne, hwz₂.ne⟩,
               ⟨hx12.symm, hxy.2.2.1, hxy.2.2.2, hxz.2.2.1, hxz.2.2.2⟩, ⟨hxy.1, hxy.2.1, hxz.1, hxz.2.1⟩,
               ⟨hy12, hyz.1, hyz.2.1⟩, ⟨hyz.2.2.1, hyz.2.2.2⟩, hz12⟩) hc2
  by_cases hc3 : (delEdges G {s(v, y₁)}).Connected
  · exact c5_non_cut_edge G hConn hMax ih v u w y₁ y₂ x₁ x₂ z₁ z₂ huv.symm hvw huw hdv4 hdu hdw4
      hvy₁ hvy₂ hux₁ hux₂ hwz₁ hwz₂ (by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true, ← ne_eq]
        exact ⟨⟨huv.ne.symm, hvw.ne, hvy₁.ne, hvy₂.ne, hx1v.symm, hx2v.symm, hz1v.symm, hz2v.symm⟩,
               ⟨huw.ne, hy1u.symm, hy2u.symm, hux₁.ne, hux₂.ne, hz1u.symm, hz2u.symm⟩,
               ⟨hy1w.symm, hy2w.symm, hx1w.symm, hx2w.symm, hwz₁.ne, hwz₂.ne⟩,
               ⟨hy12, hxy.1.symm, hxy.2.2.1.symm, hyz.1, hyz.2.1⟩, ⟨hxy.2.1.symm, hxy.2.2.2.symm, hyz.2.2.1, hyz.2.2.2⟩,
               ⟨hx12, hxz.1, hxz.2.1⟩, ⟨hxz.2.2.1, hxz.2.2.2⟩, hz12⟩) hc3
  by_cases hc4 : (delEdges G {s(v, y₂)}).Connected
  · exact c5_non_cut_edge G hConn hMax ih v u w y₂ y₁ x₁ x₂ z₁ z₂ huv.symm hvw huw hdv4 hdu hdw4
      hvy₂ hvy₁ hux₁ hux₂ hwz₁ hwz₂ (by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true, ← ne_eq]
        exact ⟨⟨huv.ne.symm, hvw.ne, hvy₂.ne, hvy₁.ne, hx1v.symm, hx2v.symm, hz1v.symm, hz2v.symm⟩,
               ⟨huw.ne, hy2u.symm, hy1u.symm, hux₁.ne, hux₂.ne, hz1u.symm, hz2u.symm⟩,
               ⟨hy2w.symm, hy1w.symm, hx1w.symm, hx2w.symm, hwz₁.ne, hwz₂.ne⟩,
               ⟨hy12.symm, hxy.2.1.symm, hxy.2.2.2.symm, hyz.2.2.1, hyz.2.2.2⟩, ⟨hxy.1.symm, hxy.2.2.1.symm, hyz.1, hyz.2.1⟩,
               ⟨hx12, hxz.1, hxz.2.1⟩, ⟨hxz.2.2.1, hxz.2.2.2⟩, hz12⟩) hc4
  by_cases hc5 : (delEdges G {s(w, z₁)}).Connected
  · exact c5_non_cut_edge G hConn hMax ih w u v z₁ z₂ x₁ x₂ y₁ y₂ huw.symm hvw.symm huv hdw4 hdu hdv4
      hwz₁ hwz₂ hux₁ hux₂ hvy₁ hvy₂ (by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true, ← ne_eq]
        exact ⟨⟨huw.ne.symm, hvw.ne.symm, hwz₁.ne, hwz₂.ne, hx1w.symm, hx2w.symm, hy1w.symm, hy2w.symm⟩,
               ⟨huv.ne, hz1u.symm, hz2u.symm, hux₁.ne, hux₂.ne, hy1u.symm, hy2u.symm⟩,
               ⟨hz1v.symm, hz2v.symm, hx1v.symm, hx2v.symm, hvy₁.ne, hvy₂.ne⟩,
               ⟨hz12, hxz.1.symm, hxz.2.2.1.symm, hyz.1.symm, hyz.2.2.1.symm⟩,
               ⟨hxz.2.1.symm, hxz.2.2.2.symm, hyz.2.1.symm, hyz.2.2.2.symm⟩,
               ⟨hx12, hxy.1, hxy.2.1⟩, ⟨hxy.2.2.1, hxy.2.2.2⟩, hy12⟩) hc5
  by_cases hc6 : (delEdges G {s(w, z₂)}).Connected
  · exact c5_non_cut_edge G hConn hMax ih w u v z₂ z₁ x₁ x₂ y₁ y₂ huw.symm hvw.symm huv hdw4 hdu hdv4
      hwz₂ hwz₁ hux₁ hux₂ hvy₁ hvy₂ (by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true, ← ne_eq]
        exact ⟨⟨huw.ne.symm, hvw.ne.symm, hwz₂.ne, hwz₁.ne, hx1w.symm, hx2w.symm, hy1w.symm, hy2w.symm⟩,
               ⟨huv.ne, hz2u.symm, hz1u.symm, hux₁.ne, hux₂.ne, hy1u.symm, hy2u.symm⟩,
               ⟨hz2v.symm, hz1v.symm, hx1v.symm, hx2v.symm, hvy₁.ne, hvy₂.ne⟩,
               ⟨hz12.symm, hxz.2.1.symm, hxz.2.2.2.symm, hyz.2.1.symm, hyz.2.2.2.symm⟩,
               ⟨hxz.1.symm, hxz.2.2.1.symm, hyz.1.symm, hyz.2.2.1.symm⟩,
               ⟨hx12, hxy.1, hxy.2.1⟩, ⟨hxy.2.2.1, hxy.2.2.2⟩, hy12⟩) hc6
  exact c5_all_cut_edges G hConn hMax ih u v w x₁ x₂ y₁ y₂ z₁ z₂ huv huw hvw hdu hdv4 hdw4
    hux₁ hux₂ hvy₁ hvy₂ hwz₁ hwz₂ hdist hc1 hc2 hc3 hc4 hc5 hc6

/- ## Section 10: Base Case K₃, Structure Lemma, and Main Theorem -/

/-- Base case: every connected graph on 3 vertices satisfies `IsFloorOrExc G`. -/
private lemma isFloorOrExc_K3 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hcard : Fintype.card V = 3) :
    IsFloorOrExc G := by
  classical
  have huniv3 : (Finset.univ : Finset V).card = 3 := by rw [Finset.card_univ, hcard]
  obtain ⟨a, s, ha_ns, hs_eq, hs_card⟩ := Finset.card_eq_succ.mp huniv3
  obtain ⟨b, c, hbc, hs_pair⟩ := Finset.card_eq_two.mp hs_card
  have hab : a ≠ b := fun h => ha_ns (hs_pair ▸ (by rw [h]; exact Finset.mem_insert_self b {c}))
  have hac : a ≠ c := fun h => ha_ns (hs_pair ▸ (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self c)))
  have hallV : ∀ x : V, x = a ∨ x = b ∨ x = c := by
    intro x
    have hx : x ∈ (insert a {b, c} : Finset V) := by rw [← hs_pair, hs_eq]; exact Finset.mem_univ x
    simpa [Finset.mem_insert, Finset.mem_singleton] using hx
  -- Helper: any edge of `G` is one of `s(a, b)`, `s(b, c)`, `s(a, c)`!
  have hallE : ∀ e ∈ G.edgeSet, e = s(a, b) ∨ e = s(b, c) ∨ e = s(a, c) := by
    intro e he
    induction e using Sym2.ind with | _ x y =>
    have hxy : G.Adj x y := he
    rcases hallV x with rfl | rfl | rfl <;> rcases hallV y with rfl | rfl | rfl
    · exact absurd rfl hxy.ne
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl Sym2.eq_swap
    · exact absurd rfl hxy.ne
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr Sym2.eq_swap)
    · exact Or.inr (Or.inl Sym2.eq_swap)
    · exact absurd rfl hxy.ne
  -- Helper: build a 1-path decomposition when `G` is a 2-edge path `p - q - r`!
  have hpath2 : ∀ (p q r : V), p ≠ r → G.Adj p q → G.Adj q r → ¬ G.Adj p r →
      (∀ e ∈ G.edgeSet, e = s(p, q) ∨ e = s(q, r) ∨ e = s(p, r)) → IsFloorOrExc G := by
    intro p q r hpr hpq hqr hnpr hall'
    let P : PathPiece G := ⟨p, r, walk2 hpq hqr, walk2_isPath hpq hqr hpr, hpr⟩
    refine Or.inl ⟨[P], ⟨by simp [PairwiseEdgeDisj], ?_⟩, by simp; omega⟩
    rw [edgeUnion_cons, edgeUnion_nil, Set.union_empty]
    change (walk2 hpq hqr).toSubgraph.edgeSet = G.edgeSet
    rw [walk2_edgeSet]
    ext e; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | rfl); exact hpq; exact hqr
    · intro he; rcases hall' e he with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd he hnpr
  -- Helper: show a vertex with 0 neighbors among `{a, b, c}` contradicts `G.Connected`!
  have hiso : ∀ (x y z : V), x ≠ y → (∀ w, w = x ∨ w = y ∨ w = z) →
      ¬ G.Adj x y → ¬ G.Adj x z → False := by
    intro x y z hxy hall h1 h2
    obtain ⟨w⟩ := hConn x y
    cases w with
    | nil => exact hxy rfl
    | @cons _ t _ hxt _ =>
      rcases hall t with rfl | rfl | rfl
      · exact hxt.ne rfl
      · exact h1 hxt
      · exact h2 hxt
  by_cases h1 : G.Adj a b <;> by_cases h2 : G.Adj b c <;> by_cases h3 : G.Adj a c
  · -- `K₃`: 2 paths `a - b - c` and `a - c`!
    let P₁ : PathPiece G := ⟨a, c, walk2 h1 h2, walk2_isPath h1 h2 hac, hac⟩
    let P₂ : PathPiece G := ⟨a, c, walk1 h3, walk1_isPath h3, hac⟩
    have hP1 : P₁.walk.toSubgraph.edgeSet = {s(a, b), s(b, c)} := walk2_edgeSet h1 h2
    have hP2 : P₂.walk.toSubgraph.edgeSet = {s(a, c)} := walk1_edgeSet h3
    have hdisj : Disjoint P₁.walk.toSubgraph.edgeSet P₂.walk.toSubgraph.edgeSet := by
      rw [hP1, hP2, Set.disjoint_singleton_right]
      rintro (h | h) <;>
      · simp only [Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
        rcases h with ⟨h', h''⟩ | ⟨h', h''⟩
        all_goals first
          | exact hbc h''.symm | exact hab h'' | exact hab h' | exact hac h'
          | exact hbc h' | exact hab.symm h'
    have hE3 : G.edgeFinset.card = 3 := by
      have hEq : G.edgeFinset = {s(a, b), s(b, c), s(a, c)} := by
        ext e; simp only [mem_edgeFinset, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨hallE e, by rintro (rfl | rfl | rfl); exact h1; exact h2; exact h3⟩
      rw [hEq, Finset.card_insert_of_notMem, Finset.card_pair]
      · intro h; simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
        rcases h with ⟨h', _⟩ | ⟨h', _⟩; exact hab h'.symm; exact hbc h'
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        constructor
        · intro h; simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
          rcases h with ⟨h', _⟩ | ⟨h', _⟩
          · exact hab h'
          · exact hac h'
        · intro h; simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
          rcases h with ⟨_, h''⟩ | ⟨_, h''⟩
          · exact hbc h''
          · exact hab h''.symm
    refine Or.inr ⟨(isExc5_iff_card G).mpr (Or.inl ⟨hcard, hE3⟩),
      ⟨[P₁, P₂], ⟨List.Pairwise.cons (fun _ h => by simp only [List.mem_singleton] at h; rw [h]; exact hdisj) (List.Pairwise.cons (fun _ h => by simp at h) List.Pairwise.nil), ?_⟩, by simp; omega⟩⟩
    rw [edgeUnion_cons, edgeUnion_cons, edgeUnion_nil, Set.union_empty, hP1, hP2]
    ext e; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ((rfl | rfl) | rfl); exact h1; exact h2; exact h3
    · intro he; rcases hallE e he with rfl | rfl | rfl
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr rfl
  · exact hpath2 a b c hac h1 h2 h3 hallE
  · exact hpath2 b a c hbc h1.symm h3 h2 (fun e he => by
      rcases hallE e he with rfl | rfl | rfl
      · exact Or.inl Sym2.eq_swap
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl rfl))
  · exact False.elim (hiso c a b hac.symm (fun x => by rcases hallV x with rfl | rfl | rfl <;> simp)
      (fun h => h3 h.symm) (fun h => h2 h.symm))
  · exact hpath2 a c b hab h3 h2.symm h1 (fun e he => by
      rcases hallE e he with rfl | rfl | rfl
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl Sym2.eq_swap)
      · exact Or.inl rfl)
  · exact False.elim (hiso a b c hab hallV h1 h3)
  · exact False.elim (hiso b a c hab.symm (fun x => by rcases hallV x with rfl | rfl | rfl <;> simp)
      (fun h => h1 h.symm) h2)
  · exact False.elim (hiso a b c hab hallV h1 h3)

/-- Helper: every vertex on a cycle in a simple graph has at least two distinct neighbors on the cycle. -/
private lemma cycle_two_neighbors {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    {v₀ : V} (c : H.Walk v₀ v₀) (hc : c.IsCycle) :
    ∀ x ∈ c.support, ∃ y₁ y₂ : V, y₁ ∈ c.support ∧ y₂ ∈ c.support ∧
      H.Adj x y₁ ∧ H.Adj x y₂ ∧ y₁ ≠ y₂ := by
  intro x hx
  let c' : H.Walk x x := c.rotate x hx
  have hc' : c'.IsCycle := hc.rotate hx
  have hlen3 : 3 ≤ c'.length := hc'.three_le_length
  have hsupp_eq : ∀ z, z ∈ c'.support → z ∈ c.support := fun z hz =>
    (Walk.mem_support_rotate_iff c x hx).mp hz
  cases hc'1 : c' with
  | nil => rw [hc'1] at hlen3; simp at hlen3
  | @cons _ y₁ _ h1 rest =>
    cases hrev : rest.reverse with
    | nil =>
      have : rest.length = 0 := by rw [← Walk.length_reverse, hrev]; rfl
      rw [hc'1, Walk.length_cons, this] at hlen3; omega
    | @cons _ y₂ _ h2 rest2 =>
      have hy1_c : y₁ ∈ c.support := hsupp_eq y₁ (by
        rw [hc'1, Walk.support_cons]; exact List.mem_cons_of_mem _ (Walk.start_mem_support rest))
      have hy2_c : y₂ ∈ c.support := hsupp_eq y₂ (by
        have : y₂ ∈ rest.reverse.support := by
          rw [hrev, Walk.support_cons]; exact List.mem_cons_of_mem _ (Walk.start_mem_support rest2)
        rw [Walk.support_reverse, List.mem_reverse] at this
        rw [hc'1, Walk.support_cons]; exact List.mem_cons_of_mem _ this)
      have hne : y₁ ≠ y₂ := by
        intro hEq; subst hEq
        have hnd : c'.edges.Nodup := hc'.edges_nodup
        rw [hc'1, Walk.edges_cons, List.nodup_cons] at hnd
        have hmem : s(x, y₁) ∈ rest.edges := by
          rw [← List.mem_reverse, ← Walk.edges_reverse, hrev, Walk.edges_cons]
          exact List.mem_cons_self
        exact hnd.1 hmem
      exact ⟨y₁, y₂, hy1_c, hy2_c, h1, h2, hne⟩

/-- Base case `|V| = 5`: every connected 5-vertex graph satisfies `IsFloorOrExc G`. -/
private lemma floor_card_5_step {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (_hMax : ∀ z, G.degree z ≤ 5) (ih : SmallerFloor (Fintype.card V))
    (hcard5 : Fintype.card V = 5) :
    IsFloorOrExc G := by
  classical
  have hlt9 : ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      H.Connected → H.edgeFinset.card < 9 → IsFloorGood H := by
    intro H _ hHc hHe9
    have hHmax : ∀ z, H.degree z ≤ 5 := fun z => by have := degree_le_card_sub_one H z; omega
    by_cases hfor : (evenSubgraph H).IsAcyclic
    · exact pyber_forest H hfor
    · rw [SimpleGraph.IsAcyclic] at hfor; push Not at hfor
      obtain ⟨v₀, c, hc⟩ := hfor
      have hdeg_24 : ∀ x ∈ c.support, H.degree x.val = 2 ∨ H.degree x.val = 4 := by
        intro x hx
        obtain ⟨y₁, y₂, _, _, h1, h2, hne⟩ := cycle_two_neighbors c hc x hx
        have hsub : ({y₁.val, y₂.val} : Finset V) ⊆ H.neighborFinset x.val := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact (mem_neighborFinset H _ _).mpr h1
          · exact (mem_neighborFinset H _ _).mpr h2
        have hge2 : 2 ≤ H.degree x.val := by
          rw [← H.card_neighborFinset_eq_degree, ← Finset.card_pair (Subtype.val_injective.ne hne)]
          exact Finset.card_le_card hsub
        obtain ⟨k, hk⟩ := x.property
        have hle4 := degree_le_card_sub_one H x.val
        omega
      by_cases hdeg2 : ∃ x ∈ c.support, H.degree x.val = 2
      · obtain ⟨x, hx_c, hdx2⟩ := hdeg2
        obtain ⟨y₁, y₂, hy1_c, hy2_c, hxy1, hxy2, hy12⟩ := cycle_two_neighbors c hc x hx_c
        have hy12v : y₁.val ≠ y₂.val := Subtype.val_injective.ne hy12
        by_cases hadj12 : H.Adj y₁.val y₂.val
        · rcases hdeg_24 y₁ hy1_c with hdy1_2 | hdy1_4
          · rcases hdeg_24 y₂ hy2_c with hdy2_2 | hdy2_4
            · exfalso
              have hclosed : ∀ (a b d : V), H.degree a = 2 → H.Adj a b → H.Adj a d → b ≠ d →
                  ∀ z, H.Adj a z → z = b ∨ z = d := by
                intro a b d hda hab had hbd z haz
                have hsub : ({b, d} : Finset V) ⊆ H.neighborFinset a := by
                  intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                  rcases ht with rfl | rfl
                  · exact (mem_neighborFinset H a _).mpr hab
                  · exact (mem_neighborFinset H a _).mpr had
                have hEq := Finset.eq_of_subset_of_card_le hsub
                  (by rw [Finset.card_pair hbd, H.card_neighborFinset_eq_degree, hda])
                have hz : z ∈ ({b, d} : Finset V) := hEq ▸ (mem_neighborFinset H a _).mpr haz
                simpa only [Finset.mem_insert, Finset.mem_singleton] using hz
              have hall : ∀ z : V, z ∈ ({x.val, y₁.val, y₂.val} : Finset V) := by
                intro z; obtain ⟨p⟩ := hHc x.val z
                have hstay : ∀ {a b : V} (q : H.Walk a b),
                    a ∈ ({x.val, y₁.val, y₂.val} : Finset V) → b ∈ ({x.val, y₁.val, y₂.val} : Finset V) := by
                  intro a b q; induction q with
                  | nil => exact id
                  | @cons a t b hat _ ihq =>
                    intro ha; apply ihq
                    simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
                    rcases ha with rfl | rfl | rfl
                    · rcases hclosed x.val y₁.val y₂.val hdx2 hxy1 hxy2 hy12v t hat with rfl | rfl <;> simp
                    · rcases hclosed y₁.val x.val y₂.val hdy1_2 hxy1.symm hadj12 (H.ne_of_adj hxy2) t hat with rfl | rfl <;> simp
                    · rcases hclosed y₂.val x.val y₁.val hdy2_2 hxy2.symm hadj12.symm (H.ne_of_adj hxy1) t hat with rfl | rfl <;> simp
                exact hstay p (by simp)
              have hle3 : Fintype.card V ≤ 3 := by
                calc Fintype.card V = (Finset.univ : Finset V).card := (Finset.card_univ).symm
                  _ ≤ ({x.val, y₁.val, y₂.val} : Finset V).card := Finset.card_le_card (fun z _ => hall z)
                  _ ≤ 3 := by
                    rw [Finset.card_insert_of_notMem (by simp [Subtype.val_injective.ne hxy1.ne, Subtype.val_injective.ne hxy2.ne]),
                        Finset.card_pair hy12v]
              omega
            · exact floor_card_5_of_triangle H hcard5 hxy2 hxy1 hadj12.symm hdx2 hdy2_4 (Or.inl hdy1_2)
          · exact floor_card_5_of_triangle H hcard5 hxy1 hxy2 hadj12 hdx2 hdy1_4 (hdeg_24 y₂ hy2_c)
        · exact reduce_C1 H hHc hHmax ih x.val y₁.val y₂.val hdx2 hxy1 hxy2 hy12v hadj12
      · -- Every vertex on `c` has degree 4 → ≥ 3 vertices of degree 4 → ≥ 9 edges, contradiction!
        push Not at hdeg2
        have hdeg4 : ∀ x ∈ c.support, H.degree x.val = 4 := fun x hx =>
          (hdeg_24 x hx).resolve_left (hdeg2 x hx)
        obtain ⟨y₁, y₂, hy1_c, hy2_c, h1, h2, h12⟩ := cycle_two_neighbors c hc v₀ (Walk.start_mem_support c)
        let T : Finset V := {v₀.val, y₁.val, y₂.val}
        have hv01 : v₀.val ≠ y₁.val := Subtype.val_injective.ne h1.ne
        have hv02 : v₀.val ≠ y₂.val := Subtype.val_injective.ne h2.ne
        have hy12v : y₁.val ≠ y₂.val := Subtype.val_injective.ne h12
        have hTcard : T.card = 3 := by
          simp only [T]
          rw [Finset.card_insert_of_notMem (by simp [hv01, hv02]), Finset.card_pair hy12v]
        have hdegT : ∀ z ∈ T, H.degree z = 4 := by
          intro z hz; simp only [T, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact hdeg4 v₀ (Walk.start_mem_support c)
          · exact hdeg4 y₁ hy1_c
          · exact hdeg4 y₂ hy2_c
        have hadj_all : ∀ a ∈ T, ∀ z : V, z ≠ a → H.Adj a z := by
          intro a ha z hza
          have hsub : H.neighborFinset a ⊆ Finset.univ.erase a := fun w hw =>
            Finset.mem_erase.mpr ⟨((mem_neighborFinset H a w).mp hw).ne.symm, Finset.mem_univ w⟩
          have hEq := Finset.eq_of_subset_of_card_le hsub
            (by rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, hcard5,
                    H.card_neighborFinset_eq_degree, hdegT a ha])
          have hz : z ∈ H.neighborFinset a := hEq ▸ Finset.mem_erase.mpr ⟨hza, Finset.mem_univ z⟩
          exact (mem_neighborFinset H a z).mp hz
        have hdegR : ∀ z ∈ Finset.univ \ T, 3 ≤ H.degree z := by
          intro z hz
          have hznT : z ∉ T := (Finset.mem_sdiff.mp hz).2
          have hsub : T ⊆ H.neighborFinset z := by
            intro a ha
            exact (mem_neighborFinset H z a).mpr (hadj_all a ha z (fun h => hznT (h ▸ ha))).symm
          have hle := Finset.card_le_card hsub
          rw [hTcard, H.card_neighborFinset_eq_degree] at hle; exact hle
        have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges H
        have hsplit : ∑ z : V, H.degree z =
            (∑ z ∈ T, H.degree z) + (∑ z ∈ Finset.univ \ T, H.degree z) := by
          rw [← Finset.sum_union Finset.disjoint_sdiff]; congr 1; ext z; simp
        have hsT : ∑ z ∈ T, H.degree z = 12 := by
          calc ∑ z ∈ T, H.degree z = ∑ _z ∈ T, 4 := Finset.sum_congr rfl hdegT
            _ = 12 := by simp [hTcard]
        have hsR : 6 ≤ ∑ z ∈ Finset.univ \ T, H.degree z := by
          have hRcard : (Finset.univ \ T).card = 2 := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, hcard5, hTcard]
          calc 6 = ∑ _z ∈ Finset.univ \ T, 3 := by simp [hRcard]
            _ ≤ ∑ z ∈ Finset.univ \ T, H.degree z := Finset.sum_le_sum hdegR
        exfalso; omega
  by_cases hge9 : 9 ≤ G.edgeFinset.card
  · -- `IsExc5 G`: delete 1 or 2 edges to get 8 edges, apply `hlt9`, prepend the deleted path!
    refine Or.inr ⟨(isExc5_iff_card G).mpr (Or.inr ⟨hcard5, hge9⟩), ?_⟩
    have hle10 := card_edges_le_of_card5 G hcard5
    by_cases he9 : G.edgeFinset.card = 9
    · have hne : G.edgeFinset.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨e, he⟩ := hne
      induction e using Sym2.ind with | _ a b =>
      have hab : G.Adj a b := mem_edgeFinset.mp he
      let G' := delEdges G {s(a, b)}
      have hG'8 : G'.edgeFinset.card = 8 := by
        have h8 : G'.edgeFinset.card + 1 = G.edgeFinset.card := card_edgeFinset_delEdges_single G hab; omega
      obtain ⟨L', hL'_dec, hL'_len⟩ := hlt9 G' (connected_of_card5_ge7 G' hcard5 (by omega)) (by omega)
      let f : G' →g G := homLe (delEdges_le G {s(a, b)})
      let L_rest := L'.map (PathPiece.map f (homLe_injective _))
      let P₁ : PathPiece G := ⟨a, b, walk1 hab, walk1_isPath hab, hab.ne⟩
      have hP1ed : P₁.walk.toSubgraph.edgeSet = {s(a, b)} := walk1_edgeSet hab
      have hrest_u : edgeUnion L_rest = G.edgeSet \ {s(a, b)} := by
        rw [map_homLe_edgeUnion, hL'_dec.2, delEdges_edgeSet]
      have hdisj : Disjoint P₁.walk.toSubgraph.edgeSet (edgeUnion L_rest) := by
        rw [hP1ed, hrest_u]; exact Set.disjoint_sdiff_right
      have hunion : edgeUnion (P₁ :: L_rest) = G.edgeSet := by
        rw [edgeUnion_cons, hP1ed, hrest_u]; ext e'; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_sdiff]
        exact ⟨by rintro (rfl | h); exact hab; exact h.1,
               fun h => by by_cases hEq : e' = s(a, b); exact Or.inl hEq; exact Or.inr ⟨h, hEq⟩⟩
      refine ⟨P₁ :: L_rest, ⟨pairwiseEdgeDisj_cons_of_disjoint (PairwiseEdgeDisj.map f (homLe_injective _) hL'_dec.1) hdisj, hunion⟩, ?_⟩
      simp only [List.length_cons, L_rest, List.length_map]; omega
    · have he10 : G.edgeFinset.card = 10 := by omega
      have hK5 : ∀ x y : V, x ≠ y → G.Adj x y := fun _ _ h => adj_all_of_card5_eq10 G hcard5 he10 h
      have hpos : 0 < (Finset.univ : Finset V).card := by rw [Finset.card_univ]; omega
      obtain ⟨a, _⟩ := Finset.card_pos.mp hpos
      have hpos2 : 0 < (Finset.univ.erase a).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]; omega
      obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos2
      have hab : a ≠ b := (Finset.mem_erase.mp hb).1.symm
      have hpos3 : 0 < ((Finset.univ.erase a).erase b).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
            Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]; omega
      obtain ⟨c, hc⟩ := Finset.card_pos.mp hpos3
      have hbc : b ≠ c := (Finset.mem_erase.mp hc).1.symm
      have hac : a ≠ c := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1.symm
      have h1 := hK5 a b hab; have h2 := hK5 b c hbc
      let P₁ : PathPiece G := ⟨a, c, walk2 h1 h2, walk2_isPath h1 h2 hac, hac⟩
      have hP1ed : P₁.walk.toSubgraph.edgeSet = {s(a, b), s(b, c)} := walk2_edgeSet h1 h2
      have hne_e : s(a, b) ≠ s(b, c) := by
        intro h; simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
        rcases h with ⟨h', _⟩ | ⟨h', _⟩; exact hab h'; exact hac h'
      let G' := delEdges G {s(a, b), s(b, c)}
      have hG'8 : G'.edgeFinset.card = 8 := by
        have h8 : G'.edgeFinset.card + 2 = G.edgeFinset.card := card_edgeFinset_delEdges_pair G h1 h2 hne_e; omega
      obtain ⟨L', hL'_dec, hL'_len⟩ := hlt9 G' (connected_of_card5_ge7 G' hcard5 (by omega)) (by omega)
      let f : G' →g G := homLe (delEdges_le G {s(a, b), s(b, c)})
      let L_rest := L'.map (PathPiece.map f (homLe_injective _))
      have hrest_u : edgeUnion L_rest = G.edgeSet \ {s(a, b), s(b, c)} := by
        rw [map_homLe_edgeUnion, hL'_dec.2, delEdges_edgeSet]
      have hdisj : Disjoint P₁.walk.toSubgraph.edgeSet (edgeUnion L_rest) := by
        rw [hP1ed, hrest_u]; exact Set.disjoint_sdiff_right
      have hunion : edgeUnion (P₁ :: L_rest) = G.edgeSet := by
        rw [edgeUnion_cons, hP1ed, hrest_u]; ext e'
        simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_sdiff]
        exact ⟨by rintro ((rfl | rfl) | h); exact h1; exact h2; exact h.1,
               fun h => by by_cases hEq : e' = s(a, b) ∨ e' = s(b, c); exact Or.inl hEq; exact Or.inr ⟨h, hEq⟩⟩
      refine ⟨P₁ :: L_rest, ⟨pairwiseEdgeDisj_cons_of_disjoint (PairwiseEdgeDisj.map f (homLe_injective _) hL'_dec.1) hdisj, hunion⟩, ?_⟩
      simp only [List.length_cons, L_rest, List.length_map]; omega
  · exact Or.inl (hlt9 G hConn (by omega))

/-- Strong induction step for the floor Bonamy & Perrett theorem (`Δ(G) ≤ 5`, all orders `n`). -/
private theorem bonamy_perrett_step {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hMax : ∀ z, G.degree z ≤ 5) (ih : SmallerFloor (Fintype.card V)) :
    IsFloorOrExc G := by
  classical
  -- Base cases `|V| = 3` and `|V| = 5`:
  by_cases hcard3 : Fintype.card V = 3
  · exact isFloorOrExc_K3 G hConn hcard3
  by_cases hcard5 : Fintype.card V = 5
  · exact floor_card_5_step G hConn hMax ih hcard5
  -- If `evenSubgraph G` is acyclic: Pyber's theorem already gives the floor bound!
  by_cases hfor : (evenSubgraph G).IsAcyclic
  · exact Or.inl (pyber_forest G hfor)
  suffices IsFloorGood G from Or.inl this
  -- Otherwise `evenSubgraph G` contains a cycle `c`!
  rw [SimpleGraph.IsAcyclic] at hfor
  push Not at hfor
  obtain ⟨v₀, c, hc⟩ := hfor
  -- Every vertex on `c` has degree `2` or `4` in `G`!
  have hdeg_24 : ∀ x ∈ c.support, G.degree x.val = 2 ∨ G.degree x.val = 4 := by
    intro x hx
    obtain ⟨y₁, y₂, _, _, h1, h2, hne⟩ := cycle_two_neighbors c hc x hx
    have hsub : ({y₁.val, y₂.val} : Finset V) ⊆ G.neighborFinset x.val := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact (mem_neighborFinset G _ _).mpr h1
      · exact (mem_neighborFinset G _ _).mpr h2
    have hge2 : 2 ≤ G.degree x.val := by
      rw [← G.card_neighborFinset_eq_degree, ← Finset.card_pair (Subtype.val_injective.ne hne)]
      exact Finset.card_le_card hsub
    obtain ⟨k, hk⟩ := x.property
    have hle5 := hMax x.val
    omega
  -- Step 1: Check if some vertex on `c` has degree `2`!
  by_cases hdeg2 : ∃ x ∈ c.support, G.degree x.val = 2
  · obtain ⟨x, hx_c, hdx2⟩ := hdeg2
    obtain ⟨y₁, y₂, hy1_c, hy2_c, hxy1, hxy2, hy12⟩ := cycle_two_neighbors c hc x hx_c
    have hy12v : y₁.val ≠ y₂.val := Subtype.val_injective.ne hy12
    by_cases hadj12 : G.Adj y₁.val y₂.val
    · rcases hdeg_24 y₁ hy1_c with hdy1_2 | hdy1_4
      · rcases hdeg_24 y₂ hy2_c with hdy2_2 | hdy2_4
        · -- All three `x, y₁, y₂` have degree 2 and form a triangle → `V = {x, y₁, y₂}` → `|V| = 3`!
          exfalso; apply hcard3
          have hclosed : ∀ (a b d : V), G.degree a = 2 → G.Adj a b → G.Adj a d → b ≠ d →
              ∀ z, G.Adj a z → z = b ∨ z = d := by
            intro a b d hda hab had hbd z haz
            have hsub : ({b, d} : Finset V) ⊆ G.neighborFinset a := by
              intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
              rcases ht with rfl | rfl
              · exact (mem_neighborFinset G a _).mpr hab
              · exact (mem_neighborFinset G a _).mpr had
            have hEq := Finset.eq_of_subset_of_card_le hsub
              (by rw [Finset.card_pair hbd, G.card_neighborFinset_eq_degree, hda])
            have hz : z ∈ ({b, d} : Finset V) := hEq ▸ (mem_neighborFinset G a _).mpr haz
            simpa only [Finset.mem_insert, Finset.mem_singleton] using hz
          have hall : ∀ z : V, z ∈ ({x.val, y₁.val, y₂.val} : Finset V) := by
            intro z
            obtain ⟨p⟩ := hConn x.val z
            have hstay : ∀ {a b : V} (q : G.Walk a b),
                a ∈ ({x.val, y₁.val, y₂.val} : Finset V) → b ∈ ({x.val, y₁.val, y₂.val} : Finset V) := by
              intro a b q
              induction q with
              | nil => exact id
              | @cons a t b hat rest ihq =>
                intro ha; apply ihq
                simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
                rcases ha with rfl | rfl | rfl
                · rcases hclosed x.val y₁.val y₂.val hdx2 hxy1 hxy2 hy12v t hat with rfl | rfl <;> simp
                · rcases hclosed y₁.val x.val y₂.val hdy1_2 hxy1.symm hadj12 (G.ne_of_adj hxy2) t hat with rfl | rfl <;> simp
                · rcases hclosed y₂.val x.val y₁.val hdy2_2 hxy2.symm hadj12.symm (G.ne_of_adj hxy1) t hat with rfl | rfl <;> simp
            exact hstay p (by simp)
          have huniv : (Finset.univ : Finset V) = {x.val, y₁.val, y₂.val} := by
            ext z; simp [hall z]
          rw [← Finset.card_univ, huniv,
              Finset.card_insert_of_notMem (by simp [Subtype.val_injective.ne hxy1.ne, Subtype.val_injective.ne hxy2.ne]),
              Finset.card_pair hy12v]
        · have hcard6 : 6 ≤ Fintype.card V := by have := degree_le_card_sub_one G y₂.val; omega
          exact reduce_C5 G hConn hMax ih hcard6 y₂.val x.val y₁.val hxy2.symm hadj12.symm hxy1 hdy2_4 (Or.inl hdx2) (Or.inl hdy1_2)
      · have hcard6 : 6 ≤ Fintype.card V := by have := degree_le_card_sub_one G y₁.val; omega
        exact reduce_C5 G hConn hMax ih hcard6 y₁.val x.val y₂.val hxy1.symm hadj12 hxy2 hdy1_4 (Or.inl hdx2) (hdeg_24 y₂ hy2_c)
    · exact reduce_C1 G hConn hMax ih x.val y₁.val y₂.val hdx2 hxy1 hxy2 hy12v hadj12
  -- Step 2: Every vertex on `c` has degree `4`!
  push Not at hdeg2
  have hdeg4 : ∀ x ∈ c.support, G.degree x.val = 4 := fun x hx =>
    (hdeg_24 x hx).resolve_left (hdeg2 x hx)
  -- Pick an edge `uv` of `c` (with another neighbor `u_prev` of `u` on `c`, and `v_next` of `v` on `c`)!
  obtain ⟨v₁, u_prev, hv1_c, hup_c, huv_e, hup_e, hv1_ne_up⟩ :=
    cycle_two_neighbors c hc v₀ (Walk.start_mem_support c)
  obtain ⟨v_n1, v_n2, hvn1_c, hvn2_c, hvn1_e, hvn2_e, hvn12⟩ :=
    cycle_two_neighbors c hc v₁ hv1_c
  let u : V := v₀.val
  let v : V := v₁.val
  have huv : G.Adj u v := huv_e
  have hdu : G.degree u = 4 := hdeg4 v₀ (Walk.start_mem_support c)
  have hdv : G.degree v = 4 := hdeg4 v₁ hv1_c
  have hu_prev_deg4 : G.degree u_prev.val = 4 := hdeg4 u_prev hup_c
  have hv_other : ∃ v_next : V, G.Adj v v_next ∧ v_next ≠ u ∧ G.degree v_next = 4 := by
    by_cases h1 : v_n1 = v₀
    · exact ⟨v_n2.val, hvn2_e, Subtype.val_injective.ne (h1 ▸ hvn12.symm), hdeg4 v_n2 hvn2_c⟩
    · exact ⟨v_n1.val, hvn1_e, Subtype.val_injective.ne h1, hdeg4 v_n1 hvn1_c⟩
  obtain ⟨v_next, hvv_next, hv_next_ne_u, hv_next_deg4⟩ := hv_other
  -- Extract the 3 neighbors of `u` apart from `v` (`T = {t₁, t₂, t₃}`) and of `v` apart from `u` (`W = {w₁, w₂, w₃}`)!
  have hex3 : ∀ (a b : V), G.Adj a b → G.degree a = 4 →
      ∃ p₁ p₂ p₃ : V,
        G.Adj a p₁ ∧ G.Adj a p₂ ∧ G.Adj a p₃ ∧
        p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧ p₁ ≠ b ∧ p₂ ≠ b ∧ p₃ ≠ b ∧
        (G.neighborFinset a).erase b = {p₁, p₂, p₃} := by
    intro a b hab hda
    have hcard3' : ((G.neighborFinset a).erase b).card = 3 := by
      rw [Finset.card_erase_of_mem ((mem_neighborFinset G a _).mpr hab),
          G.card_neighborFinset_eq_degree, hda]
    obtain ⟨p₁, s, hp1s, hs_eq, hs_card⟩ := Finset.card_eq_succ.mp hcard3'
    obtain ⟨p₂, p₃, hp23, hs_pair⟩ := Finset.card_eq_two.mp hs_card
    have hEq3 : (G.neighborFinset a).erase b = {p₁, p₂, p₃} := by rw [← hs_eq, hs_pair]
    have hm1 : p₁ ∈ (G.neighborFinset a).erase b := hEq3 ▸ by simp
    have hm2 : p₂ ∈ (G.neighborFinset a).erase b := hEq3 ▸ by simp
    have hm3 : p₃ ∈ (G.neighborFinset a).erase b := hEq3 ▸ by simp
    have hp12 : p₁ ≠ p₂ := fun h => hp1s (hs_pair ▸ (by rw [h]; exact Finset.mem_insert_self p₂ {p₃}))
    have hp13 : p₁ ≠ p₃ := fun h => hp1s (hs_pair ▸ (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self p₃)))
    exact ⟨p₁, p₂, p₃,
      (mem_neighborFinset G a _).mp (Finset.mem_of_mem_erase hm1),
      (mem_neighborFinset G a _).mp (Finset.mem_of_mem_erase hm2),
      (mem_neighborFinset G a _).mp (Finset.mem_of_mem_erase hm3),
      hp12, hp13, hp23, Finset.ne_of_mem_erase hm1, Finset.ne_of_mem_erase hm2, Finset.ne_of_mem_erase hm3, hEq3⟩
  obtain ⟨t₁, t₂, t₃, hut₁, hut₂, hut₃, ht12, ht13, ht23, ht1v, ht2v, ht3v, hTeq⟩ := hex3 u v huv hdu
  obtain ⟨w₁, w₂, w₃, hvw₁, hvw₂, hvw₃, hw12, hw13, hw23, hw1u, hw2u, hw3u, hWeq⟩ := hex3 v u huv.symm hdv
  let T : Finset V := {t₁, t₂, t₃}
  let W : Finset V := {w₁, w₂, w₃}
  let K : Finset V := T ∩ W
  have hTcard : T.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [ht12, ht13]), Finset.card_pair ht23]
  have hWcard : W.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hw12, hw13]), Finset.card_pair hw23]
  have hT_mem : ∀ z, z ∈ T ↔ G.Adj u z ∧ z ≠ v := fun z => by
    dsimp only [T]; rw [← hTeq, Finset.mem_erase, mem_neighborFinset]; exact and_comm
  have hW_mem : ∀ z, z ∈ W ↔ G.Adj v z ∧ z ≠ u := fun z => by
    dsimp only [W]; rw [← hWeq, Finset.mem_erase, mem_neighborFinset]; exact and_comm
  have hK_le : K.card ≤ 3 := by
    have hle : K.card ≤ T.card := Finset.card_le_card Finset.inter_subset_left; omega
  -- Case 2a: `|K| = 3` (`T = W`): `u_prev ∈ T = W` gives triangle `u, v, u_prev` of degree-4 vertices → `reduce_C5`!
  by_cases hK3 : K.card = 3
  · have hTW : T = W := by
      have h1 : K = T := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      have h2 : K = W := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      exact h1.symm.trans h2
    have hup_T : u_prev.val ∈ T := (hT_mem _).mpr ⟨hup_e, Subtype.val_injective.ne hv1_ne_up.symm⟩
    have hup_W : u_prev.val ∈ W := hTW ▸ hup_T
    have hcard6 : 6 ≤ Fintype.card V := by have := degree_le_card_sub_one G u; omega
    exact reduce_C5 G hConn hMax ih hcard6 u v u_prev.val huv hup_e ((hW_mem _).mp hup_W).1 hdu (Or.inr hdv) (Or.inr hu_prev_deg4)
  -- Case 2b: `|K| = 2` → `reduce_C3`!
  by_cases hK2 : K.card = 2
  · obtain ⟨x, y, hxy, hKeq⟩ := Finset.card_eq_two.mp hK2
    have hxK : x ∈ K := hKeq ▸ Finset.mem_insert_self x {y}
    have hyK : y ∈ K := hKeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
    have hTK1 : (T \ K).card = 1 := by
      rw [Finset.card_sdiff_of_subset Finset.inter_subset_left, hTcard, hK2]
    have hWK1 : (W \ K).card = 1 := by
      rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, hWcard, hK2]
    obtain ⟨u', hu'eq⟩ := Finset.card_eq_one.mp hTK1
    obtain ⟨v', hv'eq⟩ := Finset.card_eq_one.mp hWK1
    have hu'm := Finset.mem_sdiff.mp (hu'eq ▸ Finset.mem_singleton_self u')
    have hv'm := Finset.mem_sdiff.mp (hv'eq ▸ Finset.mem_singleton_self v')
    have hu'nK : u' ≠ x ∧ u' ≠ y := by
      have := hu'm.2; rw [hKeq, Finset.mem_insert, Finset.mem_singleton, not_or] at this; exact this
    have hv'nK : v' ≠ x ∧ v' ≠ y := by
      have := hv'm.2; rw [hKeq, Finset.mem_insert, Finset.mem_singleton, not_or] at this; exact this
    have hu'v' : u' ≠ v' := fun h => hu'm.2 (Finset.mem_inter.mpr ⟨hu'm.1, h ▸ hv'm.1⟩)
    exact reduce_C3 G hConn hMax ih u v x y u' v' huv hdu hdv
      ((hT_mem x).mp (Finset.mem_inter.mp hxK).1).1
      ((hT_mem y).mp (Finset.mem_inter.mp hyK).1).1
      ((hT_mem u').mp hu'm.1).1
      ((hW_mem x).mp (Finset.mem_inter.mp hxK).2).1
      ((hW_mem y).mp (Finset.mem_inter.mp hyK).2).1
      ((hW_mem v').mp hv'm.1).1
      hxy hu'nK.1 hu'nK.2 ((hT_mem u').mp hu'm.1).2
      hv'nK.1 hv'nK.2 ((hW_mem v').mp hv'm.1).2 hu'v'
  -- Case 2c: `|K| ≤ 1`!
  have hK1 : K.card ≤ 1 := by omega
  -- Helper: if 3 neighbors `{p₁, p₂, p₃}` of a degree-4 vertex `a` (apart from degree-4 neighbor `b`)
  -- form a clique and one of them has degree 4, then `G` has `C₅` or `C₃`!
  have hclique_kill : ∀ (a b p₁ p₂ p₃ : V),
      G.Adj a b → G.degree a = 4 → G.degree b = 4 →
      G.Adj a p₁ → G.Adj a p₂ → G.Adj a p₃ →
      p₁ ≠ p₂ → p₁ ≠ p₃ → p₂ ≠ p₃ → p₁ ≠ b → p₂ ≠ b → p₃ ≠ b →
      G.Adj p₁ p₂ → G.Adj p₁ p₃ → G.Adj p₂ p₃ →
      (G.degree p₁ = 4 ∨ G.degree p₂ = 4 ∨ G.degree p₃ = 4) → IsFloorGood G := by
    have hone : ∀ (a b p₁ p₂ p₃ : V),
        G.Adj a b → G.degree a = 4 → G.degree b = 4 →
        G.Adj a p₁ → G.Adj a p₂ → G.Adj a p₃ →
        p₁ ≠ p₂ → p₁ ≠ p₃ → p₂ ≠ p₃ → p₁ ≠ b → p₂ ≠ b → p₃ ≠ b →
        G.Adj p₁ p₂ → G.Adj p₁ p₃ → G.degree p₁ = 4 → IsFloorGood G := by
      intro a b p₁ p₂ p₃ hab hda hdb hap1 hap2 hap3 hp12 hp13 hp23 hp1b hp2b hp3b h12 h13 hdp1
      have hsub : ({a, p₂, p₃} : Finset V) ⊆ G.neighborFinset p₁ := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact (mem_neighborFinset G p₁ _).mpr hap1.symm
        · exact (mem_neighborFinset G p₁ _).mpr h12
        · exact (mem_neighborFinset G p₁ _).mpr h13
      have hcard1 : (G.neighborFinset p₁ \ {a, p₂, p₃}).card = 1 := by
        rw [Finset.card_sdiff_of_subset hsub, G.card_neighborFinset_eq_degree, hdp1,
            Finset.card_insert_of_notMem (by simp [hap2.ne, hap3.ne]), Finset.card_pair hp23]
      obtain ⟨q, hqeq⟩ := Finset.card_eq_one.mp hcard1
      have hqm := Finset.mem_sdiff.mp (hqeq ▸ Finset.mem_singleton_self q)
      have hqp1 : G.Adj p₁ q := (mem_neighborFinset G p₁ _).mp hqm.1
      have hqn : q ≠ a ∧ q ≠ p₂ ∧ q ≠ p₃ := by
        have := hqm.2; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at this; exact this
      by_cases hqb : q = b
      · subst hqb
        have hcard6 : 6 ≤ Fintype.card V := by have := degree_le_card_sub_one G a; omega
        exact reduce_C5 G hConn hMax ih hcard6 a q p₁ hab hap1 hqp1.symm hda (Or.inr hdb) (Or.inr hdp1)
      · exact reduce_C3 G hConn hMax ih a p₁ p₂ p₃ b q hap1 hda hdp1 hap2 hap3 hab h12 h13 hqp1
          hp23 hp2b.symm hp3b.symm hp1b.symm hqn.2.1 hqn.2.2 hqn.1 (Ne.symm hqb)
    intro a b p₁ p₂ p₃ hab hda hdb hap1 hap2 hap3 hp12 hp13 hp23 hp1b hp2b hp3b h12 h13 h23 hd
    rcases hd with h1 | h2 | h3
    · exact hone a b p₁ p₂ p₃ hab hda hdb hap1 hap2 hap3 hp12 hp13 hp23 hp1b hp2b hp3b h12 h13 h1
    · exact hone a b p₂ p₁ p₃ hab hda hdb hap2 hap1 hap3 hp12.symm hp23 hp13 hp2b hp1b hp3b h12.symm h23 h2
    · exact hone a b p₃ p₁ p₂ hab hda hdb hap3 hap1 hap2 hp13.symm hp23.symm hp12 hp3b hp1b hp2b h13.symm h23.symm h3
  have hT_has4 : G.degree t₁ = 4 ∨ G.degree t₂ = 4 ∨ G.degree t₃ = 4 := by
    have hm : u_prev.val ∈ T := (hT_mem _).mpr ⟨hup_e, Subtype.val_injective.ne hv1_ne_up.symm⟩
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h
    · exact Or.inl (h ▸ hu_prev_deg4)
    · exact Or.inr (Or.inl (h ▸ hu_prev_deg4))
    · exact Or.inr (Or.inr (h ▸ hu_prev_deg4))
  have hW_has4 : G.degree w₁ = 4 ∨ G.degree w₂ = 4 ∨ G.degree w₃ = 4 := by
    have hm : v_next ∈ W := (hW_mem _).mpr ⟨hvv_next, hv_next_ne_u⟩
    simp only [W, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h
    · exact Or.inl (h ▸ hv_next_deg4)
    · exact Or.inr (Or.inl (h ▸ hv_next_deg4))
    · exact Or.inr (Or.inr (h ▸ hv_next_deg4))
  -- If `T` is a clique or `W` is a clique → `hclique_kill`!
  by_cases hTcl : G.Adj t₁ t₂ ∧ G.Adj t₁ t₃ ∧ G.Adj t₂ t₃
  · exact hclique_kill u v t₁ t₂ t₃ huv hdu hdv hut₁ hut₂ hut₃ ht12 ht13 ht23 ht1v ht2v ht3v
      hTcl.1 hTcl.2.1 hTcl.2.2 hT_has4
  by_cases hWcl : G.Adj w₁ w₂ ∧ G.Adj w₁ w₃ ∧ G.Adj w₂ w₃
  · exact hclique_kill v u w₁ w₂ w₃ huv.symm hdv hdu hvw₁ hvw₂ hvw₃ hw12 hw13 hw23 hw1u hw2u hw3u
      hWcl.1 hWcl.2.1 hWcl.2.2 hW_has4
  -- Extract a non-edge `(a₁, a₂)` with third vertex `a₃` in `T`, and `(b₁, b₂)` with third `b₃` in `W`!
  have hex_nonT : ∃ a₁ a₂ a₃ : V, a₁ ∈ T ∧ a₂ ∈ T ∧ a₃ ∈ T ∧
      a₁ ≠ a₂ ∧ a₁ ≠ a₃ ∧ a₂ ≠ a₃ ∧ ¬ G.Adj a₁ a₂ := by
    by_cases h1 : G.Adj t₁ t₂
    · by_cases h2 : G.Adj t₁ t₃
      · exact ⟨t₂, t₃, t₁, by simp [T], by simp [T], by simp [T], ht23, ht12.symm, ht13.symm, fun h3 => hTcl ⟨h1, h2, h3⟩⟩
      · exact ⟨t₁, t₃, t₂, by simp [T], by simp [T], by simp [T], ht13, ht12, ht23.symm, h2⟩
    · exact ⟨t₁, t₂, t₃, by simp [T], by simp [T], by simp [T], ht12, ht13, ht23, h1⟩
  have hex_nonW : ∃ b₁ b₂ b₃ : V, b₁ ∈ W ∧ b₂ ∈ W ∧ b₃ ∈ W ∧
      b₁ ≠ b₂ ∧ b₁ ≠ b₃ ∧ b₂ ≠ b₃ ∧ ¬ G.Adj b₁ b₂ := by
    by_cases h1 : G.Adj w₁ w₂
    · by_cases h2 : G.Adj w₁ w₃
      · exact ⟨w₂, w₃, w₁, by simp [W], by simp [W], by simp [W], hw23, hw12.symm, hw13.symm, fun h3 => hWcl ⟨h1, h2, h3⟩⟩
      · exact ⟨w₁, w₃, w₂, by simp [W], by simp [W], by simp [W], hw13, hw12, hw23.symm, h2⟩
    · exact ⟨w₁, w₂, w₃, by simp [W], by simp [W], by simp [W], hw12, hw13, hw23, h1⟩
  obtain ⟨a₁, a₂, a₃, ha1T, ha2T, ha3T, ha12, ha13, ha23, hna⟩ := hex_nonT
  obtain ⟨b₁, b₂, b₃, hb1W, hb2W, hb3W, hb12, hb13, hb23, hnb⟩ := hex_nonW
  have hcallC4 : ∀ (p₁ p₂ p₃ q₁ q₂ q₃ : V),
      p₁ ∈ T → p₂ ∈ T → p₃ ∈ T → p₁ ≠ p₂ → p₁ ≠ p₃ → p₂ ≠ p₃ → ¬ G.Adj p₁ p₂ →
      q₁ ∈ W → q₂ ∈ W → q₃ ∈ W → q₁ ≠ q₂ → q₁ ≠ q₃ → q₂ ≠ q₃ → ¬ G.Adj q₁ q₂ →
      p₃ ≠ q₃ → IsFloorGood G := by
    intro p₁ p₂ p₃ q₁ q₂ q₃ hp1 hp2 hp3 hp12 hp13 hp23 hnp hq1 hq2 hq3 hq12 hq13 hq23 hnq hp3q3
    have hcard6 : 6 ≤ Fintype.card V := by have := degree_le_card_sub_one G u; omega
    exact reduce_C4 G hConn hMax ih hcard6 u v p₁ p₂ p₃ q₁ q₂ q₃ huv hdu hdv
      ((hT_mem _).mp hp1).1 ((hT_mem _).mp hp2).1 ((hT_mem _).mp hp3).1
      ((hW_mem _).mp hq1).1 ((hW_mem _).mp hq2).1 ((hW_mem _).mp hq3).1
      hp12 hp13 hp23 ((hT_mem _).mp hp1).2 ((hT_mem _).mp hp2).2 ((hT_mem _).mp hp3).2
      hq12 hq13 hq23 ((hW_mem _).mp hq1).2 ((hW_mem _).mp hq2).2 ((hW_mem _).mp hq3).2
      hnp hnq hp3q3
  by_cases ha3b3 : a₃ ≠ b₃
  · exact hcallC4 a₁ a₂ a₃ b₁ b₂ b₃ ha1T ha2T ha3T ha12 ha13 ha23 hna hb1W hb2W hb3W hb12 hb13 hb23 hnb ha3b3
  push Not at ha3b3
  -- Now `a₃ = b₃ ∈ K = T ∩ W`! Check if `a₃` is non-adjacent to any of `a₁, a₂, b₁, b₂`:
  by_cases h1 : ¬ G.Adj a₃ a₁
  · exact hcallC4 a₃ a₁ a₂ b₁ b₂ b₃ ha3T ha1T ha2T ha13.symm ha23.symm ha12 h1 hb1W hb2W hb3W hb12 hb13 hb23 hnb (ha3b3 ▸ ha23)
  by_cases h2 : ¬ G.Adj a₃ a₂
  · exact hcallC4 a₃ a₂ a₁ b₁ b₂ b₃ ha3T ha2T ha1T ha23.symm ha13.symm ha12.symm h2 hb1W hb2W hb3W hb12 hb13 hb23 hnb (ha3b3 ▸ ha13)
  by_cases h3 : ¬ G.Adj b₃ b₁
  · exact hcallC4 a₁ a₂ a₃ b₃ b₁ b₂ ha1T ha2T ha3T ha12 ha13 ha23 hna hb3W hb1W hb2W hb13.symm hb23.symm hb12 h3 (ha3b3.symm ▸ hb23).symm
  by_cases h4 : ¬ G.Adj b₃ b₂
  · exact hcallC4 a₁ a₂ a₃ b₃ b₂ b₁ ha1T ha2T ha3T ha12 ha13 ha23 hna hb3W hb2W hb1W hb23.symm hb13.symm hb12.symm h4 (ha3b3.symm ▸ hb13).symm
  -- Otherwise `a₃ = b₃` has 6 distinct neighbors `{u, v, a₁, a₂, b₁, b₂}`, contradicting `d(a₃) ≤ 5`!
  push Not at h1 h2 h3 h4
  exfalso
  have ha3K : a₃ ∈ K := Finset.mem_inter.mpr ⟨ha3T, ha3b3 ▸ hb3W⟩
  have hdisj_ab : ∀ x ∈ ({a₁, a₂} : Finset V), ∀ y ∈ ({b₁, b₂} : Finset V), x ≠ y := by
    intro x hx y hy hEq; subst hEq
    have hxT : x ∈ T := by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl; exact ha1T; exact ha2T
    have hxW : x ∈ W := by simp only [Finset.mem_insert, Finset.mem_singleton] at hy; rcases hy with rfl | rfl; exact hb1W; exact hb2W
    have hxa3 : x = a₃ := Finset.card_le_one.mp hK1 x (Finset.mem_inter.mpr ⟨hxT, hxW⟩) a₃ ha3K
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl; exact ha13 hxa3; exact ha23 hxa3
  have ha1b1 : a₁ ≠ b₁ := hdisj_ab a₁ (by simp) b₁ (by simp)
  have ha1b2 : a₁ ≠ b₂ := hdisj_ab a₁ (by simp) b₂ (by simp)
  have ha2b1 : a₂ ≠ b₁ := hdisj_ab a₂ (by simp) b₁ (by simp)
  have ha2b2 : a₂ ≠ b₂ := hdisj_ab a₂ (by simp) b₂ (by simp)
  have h6sub : ({u, v, a₁, a₂, b₁, b₂} : Finset V) ⊆ G.neighborFinset a₃ := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (mem_neighborFinset G a₃ _).mpr ((hT_mem a₃).mp ha3T).1.symm
    · exact (mem_neighborFinset G a₃ _).mpr (ha3b3 ▸ ((hW_mem b₃).mp hb3W).1.symm)
    · exact (mem_neighborFinset G a₃ _).mpr h1
    · exact (mem_neighborFinset G a₃ _).mpr h2
    · exact (mem_neighborFinset G a₃ _).mpr (ha3b3 ▸ h3)
    · exact (mem_neighborFinset G a₃ _).mpr (ha3b3 ▸ h4)
  have h6card : ({u, v, a₁, a₂, b₁, b₂} : Finset V).card = 6 := by
    have hau1 : u ≠ a₁ := ((hT_mem a₁).mp ha1T).1.ne
    have hau2 : u ≠ a₂ := ((hT_mem a₂).mp ha2T).1.ne
    have hub1 : u ≠ b₁ := ((hW_mem b₁).mp hb1W).2.symm
    have hub2 : u ≠ b₂ := ((hW_mem b₂).mp hb2W).2.symm
    have hva1 : v ≠ a₁ := ((hT_mem a₁).mp ha1T).2.symm
    have hva2 : v ≠ a₂ := ((hT_mem a₂).mp ha2T).2.symm
    have hvb1 : v ≠ b₁ := ((hW_mem b₁).mp hb1W).1.ne
    have hvb2 : v ≠ b₂ := ((hW_mem b₂).mp hb2W).1.ne
    rw [Finset.card_insert_of_notMem (by simp [huv.ne, hau1, hau2, hub1, hub2]),
        Finset.card_insert_of_notMem (by simp [hva1, hva2, hvb1, hvb2]),
        Finset.card_insert_of_notMem (by simp [ha12, ha1b1, ha1b2]),
        Finset.card_insert_of_notMem (by simp [ha2b1, ha2b2]),
        Finset.card_pair hb12]
  have hge6 := Finset.card_le_card h6sub
  rw [h6card, G.card_neighborFinset_eq_degree] at hge6
  have hle5 := hMax a₃
  omega

/-- Floor Bonamy & Perrett (2019) for `Δ(G) ≤ 5`: every finite connected graph `G`
    with `Δ(G) ≤ 5` decomposes into at most `⌊|V(G)| / 2⌋` edge-disjoint simple paths,
    except for the three odd semi-cliques `K₃`, `K₅`, and `K₅ - e`. -/
theorem floor_bonamy_perrett :
    ∀ (n : ℕ) (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n → G.Connected → (∀ v, G.degree v ≤ 5) → IsFloorOrExc G := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ G _ hcard hConn hMax
    exact bonamy_perrett_step G hConn hMax (fun W _ _ H _ hlt hHc hHmax =>
      ih (Fintype.card W) (hcard ▸ hlt) W H rfl hHc hHmax)

theorem bonamy_perrett_rooted : OMA.R_Erdos583_erdos_583_R2_H1_R1.H2 :=
  rooted_from_floor_bonamy_perrett (fun V _ _ G _ hConn hMax =>
    floor_bonamy_perrett (Fintype.card V) V G rfl hConn hMax)

end OMA.BonamyPerrett

theorem OMA.solution : OMA.R_Erdos583_erdos_583_R2_H1_R1.H2 :=
  OMA.BonamyPerrett.bonamy_perrett_rooted
