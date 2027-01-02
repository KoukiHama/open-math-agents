import OMAReductions.R_Erdos743_erdos_743_R1_H2_R1

-- Reduction Erdos743.erdos_743.R1.H2.R1.H2.R2 of step Erdos743.erdos_743.R1.H2.R1.H2
-- Credit: @MonMothma1ABY

/-!
Tree packing by deleting leaves with a common neighbour

Fix the largest tree G on the host. Write m for the last smaller order whose
tree is not a star. Only a connected set S of m+1 vertices of G needs to be
considered. Grow S one vertex at a time, using the single edge back into S
for G and all other new edges for the next star (`extend_stars`).

The classical case of at most two non-stars (Gyárfás and Lehel, 1978) is
proved here directly. On S, two forests of orders m+1 and m can be packed
with 2-degenerate union (`two_forests`), so the remaining stars fit by
successive deletion of low-degree vertices. For context see also the earlier
project proof of Erdos743.erdos_743.variants.all_but_two_stars.
The star placements use the same centre principle as @shunendo181-boop
in the first reduction. Here the stars are below the top tree,
so @danwahl's top-star induction alone does not remove them.

In the remaining cases there are at least three non-stars. For every tree
of order i through m delete a largest group L i of leaves at one vertex c i.
Every group is nonempty, and a star leaves only its centre. The unknown
placements f are constrained only on the remaining vertices. C i is the set
of placed core edges and A i consists of unoccupied edges from the placed
parent to vertices outside that core. It suffices that the union of A i over
any group of indices meets their total demand. The proof applies Hall to
unordered edges, so opposite orientations cannot produce a collision.
H1 treats a path at order m and H2 treats a branching tree there.
-/

namespace OMA.R_Erdos743_erdos_743_R1_H2_R1_H2_R2

open SimpleGraph Erdos743 Finset
open scoped Classical

/-- The largest non-star below the top is a path. -/
def H1 : Prop :=
  ∀ n m : ℕ, 6 ≤ n → 2 ≤ m → m < n →
  ∀ G : SimpleGraph (Fin n), G.IsTree → (¬ ∃ a, G = starGraph a) →
    IsEmpty (G ≃g pathGraph n) →
  ∀ T : (k : ℕ) → SimpleGraph (Fin k), (∀ k ∈ Set.Icc 2 m, (T k).IsTree) →
    (∃ k ∈ Set.Ico 2 m, ¬ ∃ a, T k = starGraph a) →
    (¬ ∃ a, T m = starGraph a) → Nonempty (T m ≃g pathGraph m) →
    let B := fun (i : Set.Icc 2 m) (a : Fin i) =>
      univ.filter fun u : Fin i => (T i).Adj u a ∧ ∀ v, (T i).Adj u v → v = a
    ∀ c : ∀ i : Set.Icc 2 m, Fin i,
    let L := fun i => B i (c i)
    (∀ i, (L i).Nonempty ∧ ∀ a, (B i a).card ≤ (L i).card) →
    ∃ S : Finset (Fin n), S.card = m + 1 ∧ (G.induce (S : Set (Fin n))).Connected ∧
    ∃ f : ∀ i : Set.Icc 2 m, Fin i → Fin n,
      (∀ i, Set.InjOn (f i) (↑(L i) : Set (Fin i))ᶜ) ∧
      (∀ i, ∀ u ∉ L i, f i u ∈ S) ∧
      let C := fun i : Set.Icc 2 m =>
        {e : Sym2 (Fin n) | ∃ u ∉ L i, ∃ v ∉ L i, (T i).Adj u v ∧ e = s(f i u, f i v)}
      let A := fun i : Set.Icc 2 m =>
        univ.filter fun e : Sym2 (Fin n) => e ∉ G.edgeSet ∧ (∀ j, e ∉ C j) ∧
          ∃ y ∈ S, (∀ u ∉ L i, f i u ≠ y) ∧ e = s(f i (c i), y)
      (∀ i, Disjoint (C i) G.edgeSet) ∧
      (∀ i j, i ≠ j → Disjoint (C i) (C j)) ∧
      ∀ t : Finset (Set.Icc 2 m), (∑ i ∈ t, (L i).card) ≤ (t.biUnion A).card

/-- The largest non-star below the top is not a path. -/
def H2 : Prop :=
  ∀ n m : ℕ, 6 ≤ n → 2 ≤ m → m < n →
  ∀ G : SimpleGraph (Fin n), G.IsTree → (¬ ∃ a, G = starGraph a) →
    IsEmpty (G ≃g pathGraph n) →
  ∀ T : (k : ℕ) → SimpleGraph (Fin k), (∀ k ∈ Set.Icc 2 m, (T k).IsTree) →
    (∃ k ∈ Set.Ico 2 m, ¬ ∃ a, T k = starGraph a) →
    (¬ ∃ a, T m = starGraph a) → IsEmpty (T m ≃g pathGraph m) →
    let B := fun (i : Set.Icc 2 m) (a : Fin i) =>
      univ.filter fun u : Fin i => (T i).Adj u a ∧ ∀ v, (T i).Adj u v → v = a
    ∀ c : ∀ i : Set.Icc 2 m, Fin i,
    let L := fun i => B i (c i)
    (∀ i, (L i).Nonempty ∧ ∀ a, (B i a).card ≤ (L i).card) →
    ∃ S : Finset (Fin n), S.card = m + 1 ∧ (G.induce (S : Set (Fin n))).Connected ∧
    ∃ f : ∀ i : Set.Icc 2 m, Fin i → Fin n,
      (∀ i, Set.InjOn (f i) (↑(L i) : Set (Fin i))ᶜ) ∧
      (∀ i, ∀ u ∉ L i, f i u ∈ S) ∧
      let C := fun i : Set.Icc 2 m =>
        {e : Sym2 (Fin n) | ∃ u ∉ L i, ∃ v ∉ L i, (T i).Adj u v ∧ e = s(f i u, f i v)}
      let A := fun i : Set.Icc 2 m =>
        univ.filter fun e : Sym2 (Fin n) => e ∉ G.edgeSet ∧ (∀ j, e ∉ C j) ∧
          ∃ y ∈ S, (∀ u ∉ L i, f i u ≠ y) ∧ e = s(f i (c i), y)
      (∀ i, Disjoint (C i) G.edgeSet) ∧
      (∀ i j, i ≠ j → Disjoint (C i) (C j)) ∧
      ∀ t : Finset (Set.Icc 2 m), (∑ i ∈ t, (L i).card) ≤ (t.biUnion A).card

lemma sparse_vertex {n : ℕ} {G : SimpleGraph (Fin n)} (h : G.IsAcyclic)
    (S : Finset (Fin n)) (hs : 2 ≤ S.card) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ∀ z ∈ S, G.Adj x z → z = y := by
  let _ : Nontrivial ↥S := Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_coe]; omega)
  obtain ⟨F, hle, _, ht⟩ := (connected_top : (⊤ : SimpleGraph ↥S).Connected).exists_isTree_le_of_le_of_isAcyclic
    (show G.induce (S : Set (Fin n)) ≤ ⊤ from le_top) (h.induce _)
  obtain ⟨x, hx⟩ := ht.exists_vert_degree_one_of_nontrivial
  obtain ⟨y, hxy, hu⟩ := degree_eq_one_iff_existsUnique_adj.mp hx
  refine ⟨x, x.property, y, y.property, fun e => hxy.ne (Subtype.ext e), ?_⟩
  intro z hz hxz
  exact congrArg Subtype.val (hu ⟨z, hz⟩ (hle (show (G.induce (S : Set (Fin n))).Adj x ⟨z, hz⟩ from hxz)))

lemma lay_star {n k : ℕ} {S : Finset (Fin n)} (hc : S.card = k) {x : Fin n} (hx : x ∈ S)
    (c : Fin k) :
    ∃ g : Fin k → Fin n, Function.Injective g ∧ (∀ u, g u ∈ S) ∧
      ∀ a b, ((starGraph c).map g).Adj a b → (a = x ∨ b = x) ∧ a ∈ S ∧ b ∈ S := by
  let e := (S.equivFinOfCardEq hc).symm
  let σ := Equiv.swap c (e.symm ⟨x, hx⟩)
  let g : Fin k → Fin n := fun u => (e (σ u)).val
  have hg : g c = x := by simp [g, σ]
  refine ⟨g, fun _ _ he => σ.injective (e.injective (Subtype.ext he)), fun u => (e (σ u)).property, ?_⟩
  intro a b hab
  obtain ⟨_, u, v, huv, rfl, rfl⟩ := (map_adj' _ _ _ _).mp hab
  refine ⟨?_, (e (σ u)).property, (e (σ v)).property⟩
  rcases (starGraph_adj.mp huv).2 with rfl | rfl
  · exact Or.inl hg
  · exact Or.inr hg

/-- A vertex outside a connected set in a tree has at most one neighbour inside it. -/
lemma one_neighbor {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsAcyclic)
    {S : Finset (Fin n)} (hS : (G.induce (S : Set (Fin n))).Connected)
    {x y : Fin n} (hx : x ∉ S) (hy : y ∈ S) (hxy : G.Adj x y) :
    ∀ z ∈ S, G.Adj x z → z = y := by
  intro z hz hxz
  by_contra hne
  have hbr := isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hG hxy)
  let D := G.deleteEdges {s(x,y)}
  let φ : G.induce (S : Set (Fin n)) →g D :=
    { toFun := fun v => v.val
      map_rel' := by
        intro a b hab
        refine deleteEdges_adj.mpr ⟨hab, ?_⟩
        intro he
        rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp he) with h | h
        · exact hx (h.1 ▸ (show a.val ∈ S from a.property))
        · exact hx (h.2 ▸ (show b.val ∈ S from b.property)) }
  have hadj : D.Adj x z := by
    refine deleteEdges_adj.mpr ⟨hxz, ?_⟩
    intro he
    rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp he) with h | h
    · exact hne h.2
    · exact hxy.ne h.1
  exact hbr (hadj.reachable.trans ((hS ⟨z, hz⟩ ⟨y, hy⟩).map φ))

lemma grow_one {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.Connected)
    {S : Finset (Fin n)} (hlt : S.card < n)
    (hS : (G.induce (S : Set (Fin n))).Connected) :
    ∃ x ∉ S, ∃ y ∈ S, G.Adj x y ∧ (G.induce (↑(insert x S) : Set (Fin n))).Connected := by
  obtain ⟨a⟩ := hS.nonempty
  have cross : ∃ x ∉ S, ∃ y ∈ S, G.Adj x y := by
    by_contra! h
    have reach : ∀ b, G.Reachable b a.val → b ∈ S := by
      rintro b ⟨p⟩
      have aux : ∀ {u v : Fin n}, G.Walk u v → v ∈ S → u ∈ S := by
        intro u v w
        induction w with
        | nil => exact id
        | @cons u z v e w ih =>
          intro hv
          by_contra hu
          exact h u hu z (ih hv) e
      exact aux p a.property
    have hfull : S = univ := eq_univ_of_forall fun b => reach b (hG _ _)
    rw [hfull, card_univ, Fintype.card_fin] at hlt
    omega
  obtain ⟨x, hx, y, hy, hxy⟩ := cross
  refine ⟨x, hx, y, hy, hxy, ?_⟩
  let U : Set (Fin n) := ↑(insert x S)
  let b : U := ⟨y, mem_insert_of_mem hy⟩
  let φ : G.induce (S : Set (Fin n)) →g G.induce U :=
    { toFun := fun v => ⟨v.val, mem_insert_of_mem v.property⟩
      map_rel' := fun h => h }
  have reach (z : U) : (G.induce U).Reachable z b := by
    rcases z with ⟨z, hz⟩
    rcases mem_insert.mp hz with rfl | hz'
    · exact (show (G.induce U).Adj ⟨z, hz⟩ b from hxy).reachable
    · exact (hS ⟨z, hz'⟩ ⟨y, hy⟩).map φ
  let _ : Nonempty U := ⟨b⟩
  exact SimpleGraph.Connected.mk (fun u v => (reach u).trans (reach v).symm)

lemma choose_connected {n : ℕ} {G : SimpleGraph (Fin n)} (hg : G.Connected)
    (m : ℕ) (hm : m < n) :
    ∃ S : Finset (Fin n), S.card = m + 1 ∧ (G.induce (S : Set (Fin n))).Connected := by
  induction m with
  | zero =>
    let x : Fin n := ⟨0, hm⟩
    refine ⟨{x}, card_singleton _, ?_⟩
    let U : Set (Fin n) := ↑({x} : Finset (Fin n))
    let _ : Nonempty U := ⟨⟨x, by simp [U]⟩⟩
    refine SimpleGraph.Connected.mk ?_
    rintro ⟨u, hu⟩ ⟨v, hv⟩
    simp only [mem_coe, mem_singleton] at hu hv
    subst u
    subst v
    exact Reachable.rfl
  | succ m ih =>
    obtain ⟨S, hs, hc⟩ := ih (by omega)
    obtain ⟨x, hx, _, _, _, h'⟩ := grow_one hg (by omega : S.card < n) hc
    exact ⟨insert x S, by rw [card_insert_of_notMem hx, hs], h'⟩

/-- Extend a packing on a connected part of the largest tree by the intervening stars.
Each new vertex takes exactly one edge of the largest tree back to the old part. -/
lemma extend_stars {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    (T : (k : ℕ) → SimpleGraph (Fin k)) (ht : (T n).IsTree)
    (hst : ∀ k, m < k → k < n → ∃ c, T k = starGraph c)
    (S : Finset (Fin n)) (hsize : S.card = m + 1)
    (hS : ((T n).induce (S : Set (Fin n))).Connected)
    (f : (k : ℕ) → Fin k → Fin n)
    (hf : ∀ k, 2 ≤ k → k ≤ m →
      Function.Injective (f k) ∧ (∀ u, f k u ∈ S) ∧
      Disjoint ((T k).map (f k)).edgeSet (T n).edgeSet ∧
      ∀ l, 2 ≤ l → l < k → Disjoint ((T l).map (f l)).edgeSet ((T k).map (f k)).edgeSet) :
    IsPacking n (Set.Icc 2 n) T := by
  generalize he : n - (m+1) = d
  induction d generalizing m S f with
  | zero =>
    let p : (k : ℕ) → Fin k → Fin n := fun k =>
      if h : k = n then fun u => Fin.cast h u else f k
    have below (k : ℕ) (hk : k < n) : p k = f k := by simp [p, hk.ne]
    have top : p n = id := by funext u; simp [p]
    refine ⟨fun k => p k, ?_, ?_⟩
    · rintro ⟨k, hk, hkn⟩
      change Function.Injective (p k)
      rcases hkn.eq_or_lt with h | h
      · subst k
        rw [top]
        exact Function.injective_id
      · rw [below k h]
        exact (hf k hk (by omega)).1
    · rintro ⟨k, hk, _⟩ ⟨l, hl, hln⟩ hkl
      change k < l at hkl
      change Disjoint ((T k).map (p k)).edgeSet ((T l).map (p l)).edgeSet
      rw [below k (by omega)]
      rcases hln.eq_or_lt with h | h
      · subst l
        rw [top, SimpleGraph.map_id]
        exact (hf k hk (by omega)).2.2.1
      · rw [below l h]
        exact (hf l hl (by omega)).2.2.2 k hk hkl
  | succ d ih =>
    obtain ⟨x, hx, y, hy, hxy, hconn⟩ := grow_one ht.connected (by omega : S.card < n) hS
    have hu := one_neighbor ht.isAcyclic hS hx hy hxy
    obtain ⟨c, hc⟩ := hst (m+1) (by omega) (by omega)
    have hcard : (insert x S).card = (m+1)+1 := by rw [card_insert_of_notMem hx, hsize]
    obtain ⟨g, hg, hmem, hit⟩ := lay_star (S := (insert x S).erase y)
      (by rw [card_erase_of_mem (mem_insert_of_mem hy), hcard]; omega)
      (mem_erase.mpr ⟨hxy.ne, mem_insert_self _ _⟩) c
    let p : (k : ℕ) → Fin k → Fin n := fun k =>
      if e : k = m+1 then fun u => g (e ▸ u) else f k
    have below (k : ℕ) (hk : k < m+1) : p k = f k := by simp [p, hk.ne]
    have noedge (z : Fin n) (hz : z ∈ (insert x S).erase y) (hadj : (T n).Adj x z) : False := by
      have hzs := (mem_insert.mp (mem_erase.mp hz).2).resolve_left hadj.ne.symm
      exact (mem_erase.mp hz).1 (hu z hzs hadj)
    refine ih (m := m+1) (by omega) (by omega) (fun k h h' => hst k (by omega) h')
      (insert x S) hcard hconn p ?_ (by omega)
    intro k hk hkm
    rcases hkm.eq_or_lt with rfl | hlt
    · have hpg : p (m+1) = g := by simp [p]
      rw [hpg, hc]
      refine ⟨hg, fun u => (mem_erase.mp (hmem u)).2, ?_, ?_⟩
      · rw [Set.disjoint_left]
        intro e he he'
        induction e using Sym2.ind with
        | _ a b =>
          rw [mem_edgeSet] at he he'
          obtain ⟨heq, ha, hb⟩ := hit a b he
          rcases heq with rfl | rfl
          · exact noedge b hb he'
          · exact noedge a ha he'.symm
      · intro l hl hlm
        rw [below l hlm, Set.disjoint_left]
        intro e held he
        induction e using Sym2.ind with
        | _ a b =>
          rw [mem_edgeSet, map_adj'] at held
          obtain ⟨_, u, v, _, rfl, rfl⟩ := held
          have hmem' := (hf l hl (by omega)).2.1
          rw [mem_edgeSet] at he
          rcases (hit _ _ he).1 with h | h
          · exact hx (h ▸ hmem' u)
          · exact hx (h ▸ hmem' v)
    · rw [below k hlt]
      obtain ⟨hi, hsub, ha, hd⟩ := hf k hk (by omega)
      refine ⟨hi, fun u => mem_insert_of_mem (hsub u), ha, ?_⟩
      intro l hl hlk
      rw [below l (by omega)]
      exact hd l hl hlk

/-- If every neighbour of a vertex is a leaf, connectedness forces a star. -/
lemma neighbours_leaves {V : Type} [Fintype V] (F : SimpleGraph V) [DecidableRel F.Adj]
    (ht : F.Connected) (a : V) (h : ∀ v, F.Adj a v → F.degree v = 1) :
    ∀ u v, F.Adj u v → u = a ∨ v = a := by
  have h1 (v : V) (hv : F.Adj a v) (u : V) (hu : F.Adj v u) : u = a := by
    obtain ⟨w, _, hw⟩ := degree_eq_one_iff_existsUnique_adj.mp (h v hv)
    exact (hw u hu).trans (hw a hv.symm).symm
  have reach : ∀ {x y : V}, F.Walk x y → y = a ∨ F.Adj a y → x = a ∨ F.Adj a x := by
    intro x y w
    induction w with
    | nil => exact id
    | @cons x z y e w ih =>
      intro hy
      rcases ih hy with rfl | hz
      · exact Or.inr e.symm
      · exact Or.inl (h1 z hz x e.symm)
  intro u v huv
  obtain ⟨w⟩ := ht u a
  exact (reach w (Or.inl rfl)).imp_right (fun h' => h1 u h' v huv)

/-- In a non-star tree each vertex misses some leaf. -/
lemma distant_leaf {V : Type} [Fintype V] [Nontrivial V] (F : SimpleGraph V)
    [DecidableRel F.Adj] (ht : F.IsTree)
    (hns : ¬ ∃ a, ∀ u v, F.Adj u v → u = a ∨ v = a) (a : V) :
    ∃ x, F.degree x = 1 ∧ ¬ F.Adj a x := by
  by_contra! h
  let U := univ.erase a
  have hsum : (∑ v ∈ U, (F.degree v + if F.Adj a v then 1 else 0)) = ∑ v, F.degree v := by
    have hw : (∑ v ∈ U, if F.Adj a v then 1 else 0 : ℕ) = F.degree a := by
      rw [show (∑ v ∈ U, if F.Adj a v then 1 else 0 : ℕ) =
              ∑ v, if F.Adj a v then 1 else 0 from by
            simpa [U] using (sum_erase_add (s := univ)
              (fun v => if F.Adj a v then (1 : ℕ) else 0) (mem_univ a))]
      rw [← F.card_neighborFinset_eq_degree, neighborFinset_eq_filter]
      simp
    rw [sum_add_distrib, hw]
    exact sum_erase_add _ _ (mem_univ a)
  have low (v : V) : 2 ≤ F.degree v + if F.Adj a v then 1 else 0 := by
    have hd := F.minDegree_le_degree v
    rw [ht.minDegree_eq_one_of_nontrivial] at hd
    split
    · omega
    · have : F.degree v ≠ 1 := fun he => by exact ‹¬ F.Adj a v› (h v he)
      omega
  apply hns
  refine ⟨a, neighbours_leaves F ht.connected a ?_⟩
  intro v hv
  by_contra he
  have hlt : (∑ _w ∈ U, 2 : ℕ) < ∑ w ∈ U, (F.degree w + if F.Adj a w then 1 else 0) := by
    apply sum_lt_sum (fun w _ => low w)
    refine ⟨v, mem_erase.mpr ⟨hv.ne.symm, mem_univ _⟩, ?_⟩
    have := low v
    rw [if_pos hv] at this ⊢
    omega
  rw [hsum, F.sum_degrees_eq_twice_card_edges, sum_const, smul_eq_mul] at hlt
  have hc : U.card + 1 = Fintype.card V := by
    rw [← card_univ, show U = univ.erase a from rfl, card_erase_add_one (mem_univ _)]
  have := ht.card_edgeFinset
  omega

lemma prune_pair {n : ℕ} {G : SimpleGraph (Fin n)} (hg : G.IsAcyclic)
    (S : Finset (Fin n)) (hs : 2 ≤ S.card) :
    (∃ a ∈ S, ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → u = a ∨ v = a) ∨
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧
      ∃ p ∈ (S.erase x).erase y, ∃ q ∈ (S.erase x).erase y, p ≠ q ∧
        (∀ z ∈ S, G.Adj x z → z = p) ∧ (∀ z ∈ S, G.Adj y z → z = q) := by
  let _ : Nontrivial ↥S := Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_coe]; omega)
  obtain ⟨F, hle, _, ht⟩ := (connected_top : (⊤ : SimpleGraph ↥S).Connected).exists_isTree_le_of_le_of_isAcyclic
    (show G.induce (S : Set (Fin n)) ≤ ⊤ from le_top) (hg.induce _)
  by_cases hst : ∃ a, ∀ u v, F.Adj u v → u = a ∨ v = a
  · obtain ⟨a, ha⟩ := hst
    left
    refine ⟨a.val, a.property, ?_⟩
    intro u hu v hv huv
    exact (ha ⟨u, hu⟩ ⟨v, hv⟩ (hle (show (G.induce (S : Set (Fin n))).Adj ⟨u, hu⟩ ⟨v, hv⟩ from huv))).imp (congrArg Subtype.val) (congrArg Subtype.val)
  right
  obtain ⟨x, hx⟩ := ht.exists_vert_degree_one_of_nontrivial
  obtain ⟨p, hxp, hp⟩ := degree_eq_one_iff_existsUnique_adj.mp hx
  obtain ⟨y, hy, hpy⟩ := distant_leaf F ht hst p
  obtain ⟨q, hyq, hq⟩ := degree_eq_one_iff_existsUnique_adj.mp hy
  have hxy : x ≠ y := fun he => hpy (he ▸ hxp.symm)
  have hqp : q ≠ p := fun he => hpy (he ▸ hyq.symm)
  have hyp : y ≠ p := by
    intro he
    subst y
    apply hst
    refine ⟨p, neighbours_leaves F ht.connected p ?_⟩
    intro v hv
    rw [hq v hv, ← hq x hxp.symm]
    exact hx
  have hxq : x ≠ q := by
    intro he
    subst q
    exact hyp (hp y hyq.symm)
  refine ⟨x.val, x.property, y.val, y.property, fun e => hxy (Subtype.ext e), p.val,
    mem_erase.mpr ⟨fun e => hyp (Subtype.ext e.symm), mem_erase.mpr
      ⟨fun e => hxp.ne (Subtype.ext e.symm), p.property⟩⟩, q.val,
    mem_erase.mpr ⟨fun e => hyq.ne (Subtype.ext e.symm), mem_erase.mpr
      ⟨fun e => hxq (Subtype.ext e.symm), q.property⟩⟩, fun e => hqp (Subtype.ext e.symm), ?_, ?_⟩
  · intro z hz hxz
    exact congrArg Subtype.val (hp ⟨z, hz⟩ (hle (show (G.induce (S : Set (Fin n))).Adj x ⟨z, hz⟩ from hxz)))
  · intro z hz hyz
    exact congrArg Subtype.val (hq ⟨z, hz⟩ (hle (show (G.induce (S : Set (Fin n))).Adj y ⟨z, hz⟩ from hyz)))

lemma match_sets {n m : ℕ} {S : Finset (Fin n)} {U : Finset (Fin m)}
    (h : S.card = U.card) {x : Fin n} (hx : x ∈ S) {a : Fin m} (ha : a ∈ U) :
    ∃ f : Fin m → Fin n, Set.InjOn f (↑U : Set (Fin m)) ∧ (∀ u ∈ U, f u ∈ S) ∧ f a = x := by
  let e := (U.equivFinOfCardEq rfl).trans (S.equivFinOfCardEq h).symm
  let σ := Equiv.swap (e ⟨a, ha⟩) (⟨x, hx⟩ : ↥S)
  let f : Fin m → Fin n := fun u => if hu : u ∈ U then (σ (e ⟨u, hu⟩)).val else x
  have eq (u) (hu : u ∈ U) : f u = (σ (e ⟨u, hu⟩)).val := dif_pos hu
  refine ⟨f, ?_, ?_, by rw [eq a ha]; simp [σ]⟩
  · intro u hu v hv he
    rw [eq u hu, eq v hv] at he
    exact congrArg Subtype.val (e.injective (σ.injective (Subtype.ext he)))
  · intro u hu
    rw [eq u hu]
    exact Subtype.property _

lemma small_degree {n : ℕ} {G : SimpleGraph (Fin n)} (hg : G.IsAcyclic)
    (S : Finset (Fin n)) (hs : S.Nonempty) :
    ∃ x ∈ S, ∃ y, ∀ z ∈ S, G.Adj x z → z = y := by
  by_cases h : 2 ≤ S.card
  · obtain ⟨x, hx, y, _, _, hu⟩ := sparse_vertex hg S h
    exact ⟨x, hx, y, hu⟩
  · have hpos := card_pos.mpr hs
    obtain ⟨x, rfl⟩ := card_eq_one.mp (show S.card = 1 by omega)
    exact ⟨x, mem_singleton_self _, x, fun _ hz _ => mem_singleton.mp hz⟩

lemma erase_left {n : ℕ} (W : Finset (Fin n)) (hw : 2 ≤ W.card) (x : Fin n) :
    (W.erase x).Nonempty := by
  by_cases hx : x ∈ W
  · rw [← card_pos, card_erase_of_mem hx]; omega
  · rw [erase_eq_of_notMem hx, ← card_pos]; omega

lemma star_host {n m : ℕ} {G : SimpleGraph (Fin n)} {B : SimpleGraph (Fin m)}
    (hb : B.IsAcyclic) (S : Finset (Fin n)) (U : Finset (Fin m))
    (h : S.card = U.card + 1) (hu : U.Nonempty) (a : Fin n) (ha : a ∈ S)
    (hst : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → u = a ∨ v = a) :
    ∃ f : Fin m → Fin n, Set.InjOn f (↑U : Set (Fin m)) ∧ (∀ u ∈ U, f u ∈ S) ∧
    (∀ u ∈ U, ∀ v ∈ U, B.Adj u v → ¬ G.Adj (f u) (f v)) ∧
    ∀ W : Finset (Fin n), W ⊆ S → 2 ≤ W.card →
      ∃ i₀ ∈ W, ∃ j₁ j₂, ∀ z ∈ W, G.Adj i₀ z ∨
        (∃ u ∈ U, ∃ v ∈ U, B.Adj u v ∧ f u = i₀ ∧ f v = z) → z = j₁ ∨ z = j₂ := by
  obtain ⟨u, huu⟩ := hu
  have hc : (S.erase a).card = U.card := by rw [card_erase_of_mem ha, h]; omega
  obtain ⟨w, hw⟩ := card_pos.mp (hc.symm ▸ card_pos.mpr (show U.Nonempty from ⟨u, huu⟩) :
      0 < (S.erase a).card)
  obtain ⟨f, hi, hm, _⟩ := match_sets hc hw huu
  have hs (v) (hv : v ∈ U) := (mem_erase.mp (hm v hv)).2
  refine ⟨f, hi, hs, ?_, ?_⟩
  · intro i hi' j hj _ hadj
    exact (hst _ (hs i hi') _ (hs j hj) hadj).elim (mem_erase.mp (hm i hi')).1 (mem_erase.mp (hm j hj)).1
  intro W hsub hW
  let D := U.filter fun i => f i ∈ W
  by_cases hD : D.Nonempty
  · obtain ⟨i, hii, j, hj⟩ := small_degree hb D hD
    obtain ⟨hiu, hiw⟩ := mem_filter.mp hii
    refine ⟨f i, hiw, a, f j, ?_⟩
    intro z hz he
    rcases he with he | ⟨u', hu', v, hv, huv, heq, rfl⟩
    · exact Or.inl ((hst _ (hs i hiu) _ (hsub hz) he).resolve_left (mem_erase.mp (hm i hiu)).1)
    · have ei : u' = i := hi hu' hiu heq
      subst u'
      exact Or.inr (congrArg f (hj v (mem_filter.mpr ⟨hv, hz⟩) huv))
  · obtain ⟨x, hx⟩ := erase_left W hW a
    obtain ⟨hxa, hxw⟩ := mem_erase.mp hx
    refine ⟨x, hxw, a, a, ?_⟩
    intro z hz he
    rcases he with he | ⟨u', hu', v, hv, huv, heq, rfl⟩
    · exact Or.inl ((hst _ (hsub hxw) _ (hsub hz) he).resolve_left hxa)
    · exact (hD ⟨u', mem_filter.mpr ⟨hu', heq.symm ▸ hxw⟩⟩).elim

lemma star_guest {n m : ℕ} {G : SimpleGraph (Fin n)} {B : SimpleGraph (Fin m)}
    (hg : G.IsAcyclic) (S : Finset (Fin n)) (U : Finset (Fin m))
    (h : S.card = U.card + 1) (a : Fin m) (ha : a ∈ U)
    (hst : ∀ u ∈ U, ∀ v ∈ U, B.Adj u v → u = a ∨ v = a) :
    ∃ f : Fin m → Fin n, Set.InjOn f (↑U : Set (Fin m)) ∧ (∀ u ∈ U, f u ∈ S) ∧
    (∀ u ∈ U, ∀ v ∈ U, B.Adj u v → ¬ G.Adj (f u) (f v)) ∧
    ∀ W : Finset (Fin n), W ⊆ S → 2 ≤ W.card →
      ∃ i₀ ∈ W, ∃ j₁ j₂, ∀ z ∈ W, G.Adj i₀ z ∨
        (∃ u ∈ U, ∃ v ∈ U, B.Adj u v ∧ f u = i₀ ∧ f v = z) → z = j₁ ∨ z = j₂ := by
  have hu := card_pos.mpr (show U.Nonempty from ⟨a, ha⟩)
  obtain ⟨x, hx, y, hy, hxy, hy'⟩ := sparse_vertex hg S (by omega)
  have hc : (S.erase y).card = U.card := by rw [card_erase_of_mem hy, h]; omega
  obtain ⟨f, hi, hm, he⟩ := match_sets hc (mem_erase.mpr ⟨hxy, hx⟩) ha
  have hs (v) (hv : v ∈ U) := (mem_erase.mp (hm v hv)).2
  refine ⟨f, hi, hs, ?_, ?_⟩
  · intro i hi' j hj hb hadj
    rcases hst i hi' j hj hb with rfl | rfl
    · rw [he] at hadj
      exact (mem_erase.mp (hm j hj)).1 (hy' _ (hs j hj) hadj)
    · rw [he] at hadj
      exact (mem_erase.mp (hm i hi')).1 (hy' _ (hs i hi') hadj.symm)
  intro W _ hW
  obtain ⟨z, hz, u, hu'⟩ := small_degree hg (W.erase x) (erase_left W hW x)
  obtain ⟨hzx, hzw⟩ := mem_erase.mp hz
  refine ⟨z, hzw, x, u, ?_⟩
  intro t ht hzt
  by_cases htx : t = x
  · exact Or.inl htx
  rcases hzt with hzt | ⟨i, hi', j, hj, hb, h1, h2⟩
  · exact Or.inr (hu' t (mem_erase.mpr ⟨htx, ht⟩) hzt)
  rcases hst i hi' j hj hb with rfl | rfl
  · exact (hzx (h1.symm.trans he)).elim
  · exact (htx (h2.symm.trans he)).elim

/-- Add one leaf of each tree, with different parents in the old placement. -/
lemma insert_pair {n m : ℕ} {G : SimpleGraph (Fin n)} {B : SimpleGraph (Fin m)}
    {S : Finset (Fin n)} {U : Finset (Fin m)}
    {x p : Fin n} {a q : Fin m} (hx : x ∉ S) (ha : a ∉ U)
    (hg : ∀ z ∈ S, G.Adj x z → z = p) (hb : ∀ v ∈ U, B.Adj a v → v = q)
    {f : Fin m → Fin n} (hneq : f q ≠ p)
    (hf : Set.InjOn f (↑U : Set (Fin m)) ∧ (∀ u ∈ U, f u ∈ S) ∧
    (∀ u ∈ U, ∀ v ∈ U, B.Adj u v → ¬ G.Adj (f u) (f v)) ∧
    ∀ W : Finset (Fin n), W ⊆ S → 2 ≤ W.card →
      ∃ i₀ ∈ W, ∃ j₁ j₂, ∀ z ∈ W, G.Adj i₀ z ∨
        (∃ u ∈ U, ∃ v ∈ U, B.Adj u v ∧ f u = i₀ ∧ f v = z) → z = j₁ ∨ z = j₂) :
    ∃ g : Fin m → Fin n, (∀ v ∈ U, g v = f v) ∧
    Set.InjOn g (↑(insert a U) : Set (Fin m)) ∧ (∀ u ∈ (insert a U), g u ∈ (insert x S)) ∧
    (∀ u ∈ (insert a U), ∀ v ∈ (insert a U), B.Adj u v → ¬ G.Adj (g u) (g v)) ∧
    ∀ W : Finset (Fin n), W ⊆ (insert x S) → 2 ≤ W.card →
      ∃ i₀ ∈ W, ∃ j₁ j₂, ∀ z ∈ W, G.Adj i₀ z ∨
        (∃ u ∈ (insert a U), ∃ v ∈ (insert a U), B.Adj u v ∧ g u = i₀ ∧ g v = z) → z = j₁ ∨ z = j₂ := by
  let g : Fin m → Fin n := fun v => if v = a then x else f v
  have ga : g a = x := if_pos rfl
  have ge (v) (hv : v ∈ U) : g v = f v := if_neg (fun h : v = a => ha (h ▸ hv))
  obtain ⟨hi, hs, hd, hdeg⟩ := hf
  have hne (v) (hv : v ∈ U) : f v ≠ x := fun h => hx (h ▸ hs v hv)
  refine ⟨g, ge, ?_, ?_, ?_, ?_⟩
  · intro i hi' j hj e
    rcases mem_insert.mp hi' with rfl | hu <;> rcases mem_insert.mp hj with rfl | hv
    · rfl
    · rw [ga, ge j hv] at e
      exact (hne _ hv e.symm).elim
    · rw [ga, ge i hu] at e
      exact (hne _ hu e).elim
    · rw [ge i hu, ge j hv] at e
      exact hi hu hv e
  · intro i hi'
    rcases mem_insert.mp hi' with rfl | hu
    · rw [ga]; exact mem_insert_self _ _
    · rw [ge i hu]; exact mem_insert_of_mem (hs i hu)
  · intro i hi' j hj e e'
    rcases mem_insert.mp hi' with rfl | hu <;> rcases mem_insert.mp hj with rfl | hv
    · exact e.ne rfl
    · rw [ga, ge j hv] at e'
      exact hneq ((congrArg f (hb j hv e)).symm.trans (hg _ (hs j hv) e'))
    · rw [ga, ge i hu] at e'
      exact hneq ((congrArg f (hb i hu e.symm)).symm.trans (hg _ (hs i hu) e'.symm))
    · rw [ge i hu, ge j hv] at e'
      exact hd i hu j hv e e'
  · intro W hW hw
    by_cases h : x ∈ W
    · refine ⟨x, h, p, f q, ?_⟩
      intro z hz e
      rcases e with e | ⟨i, hi', j, hj, e, hi1, hj1⟩
      · exact Or.inl (hg z ((mem_insert.mp (hW hz)).resolve_left e.ne.symm) e)
      have ia : i = a := (mem_insert.mp hi').resolve_right fun hu =>
        hne i hu ((ge i hu).symm.trans hi1)
      subst i
      have hv := (mem_insert.mp hj).resolve_left e.ne.symm
      exact Or.inr (hj1.symm.trans ((ge j hv).trans (congrArg f (hb j hv e))))
    · have sub : W ⊆ S := fun z hz => (mem_insert.mp (hW hz)).resolve_left
        (fun hzx => h (hzx ▸ hz))
      obtain ⟨v, hv, b, c, hz⟩ := hdeg W sub hw
      refine ⟨v, hv, b, c, ?_⟩
      intro z hwz e
      apply hz z hwz
      rcases e with e | ⟨i, hi', j, hj, e, hi1, hj1⟩
      · exact Or.inl e
      have inv (l : Fin m) (hl : l ∈ insert a U) (hm : g l ∈ W) : l ∈ U := by
        rcases mem_insert.mp hl with rfl | h'
        · exact (h (ga ▸ hm)).elim
        exact h'
      have iu := inv i hi' (hi1.symm ▸ hv)
      have ju := inv j hj (hj1.symm ▸ hwz)
      exact Or.inr ⟨i, iu, j, ju, e, (ge i iu).symm.trans hi1, (ge j ju).symm.trans hj1⟩

lemma restore_two {n m : ℕ} {G : SimpleGraph (Fin n)} {B : SimpleGraph (Fin m)}
    {S : Finset (Fin n)} {U : Finset (Fin m)}
    {x y p q : Fin n} {a b r t : Fin m}
    (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y)
    (ha : a ∈ U) (hb : b ∈ U) (hne' : a ≠ b)
    (hgx : ∀ z ∈ S, G.Adj x z → z = p) (hgy : ∀ z ∈ S, G.Adj y z → z = q)
    (hba : ∀ v ∈ U, B.Adj a v → v = r) (hbb : ∀ v ∈ U, B.Adj b v → v = t)
    {f : Fin m → Fin n} (htr : t ∈ (U.erase a).erase b)
    (he : f r ≠ p) (he' : f t ≠ q)
    (hf : Set.InjOn f (↑((U.erase a).erase b) : Set (Fin m)) ∧ (∀ u ∈ ((U.erase a).erase b), f u ∈ ((S.erase x).erase y)) ∧
    (∀ u ∈ ((U.erase a).erase b), ∀ v ∈ ((U.erase a).erase b), B.Adj u v → ¬ G.Adj (f u) (f v)) ∧
    ∀ W : Finset (Fin n), W ⊆ ((S.erase x).erase y) → 2 ≤ W.card →
      ∃ i₀ ∈ W, ∃ j₁ j₂, ∀ z ∈ W, G.Adj i₀ z ∨
        (∃ u ∈ ((U.erase a).erase b), ∃ v ∈ ((U.erase a).erase b), B.Adj u v ∧ f u = i₀ ∧ f v = z) → z = j₁ ∨ z = j₂) :
    ∃ g : Fin m → Fin n, Set.InjOn g (↑U : Set (Fin m)) ∧ (∀ u ∈ U, g u ∈ S) ∧
    (∀ u ∈ U, ∀ v ∈ U, B.Adj u v → ¬ G.Adj (g u) (g v)) ∧
    ∀ W : Finset (Fin n), W ⊆ S → 2 ≤ W.card →
      ∃ i₀ ∈ W, ∃ j₁ j₂, ∀ z ∈ W, G.Adj i₀ z ∨
        (∃ u ∈ U, ∃ v ∈ U, B.Adj u v ∧ g u = i₀ ∧ g v = z) → z = j₁ ∨ z = j₂ := by
  have hx' : x ∈ S.erase y := mem_erase.mpr ⟨hne, hx⟩
  have ha' : a ∈ U.erase b := mem_erase.mpr ⟨hne', ha⟩
  have ex : insert x ((S.erase x).erase y) = S.erase y := by
    rw [erase_right_comm, insert_erase hx']
  have ea : insert a ((U.erase a).erase b) = U.erase b := by
    rw [erase_right_comm, insert_erase ha']
  obtain ⟨g, ge, hg⟩ := insert_pair
    (S := (S.erase x).erase y) (U := (U.erase a).erase b)
    (fun h => (mem_erase.mp (mem_erase.mp h).2).1 rfl)
    (fun h => (mem_erase.mp (mem_erase.mp h).2).1 rfl)
    (fun z hz => hgx z (mem_erase.mp (mem_erase.mp hz).2).2)
    (fun v hv => hba v (mem_erase.mp (mem_erase.mp hv).2).2) he hf
  rw [ex, ea] at hg
  have hne2 : g t ≠ q := by rw [ge t htr]; exact he'
  obtain ⟨p', _, hp'⟩ := insert_pair (S := S.erase y) (U := U.erase b)
    (notMem_erase _ _) (notMem_erase _ _)
    (fun z hz => hgy z (mem_erase.mp hz).2) (fun v hv => hbb v (mem_erase.mp hv).2) hne2 hg
  rw [insert_erase hy, insert_erase hb] at hp'
  exact ⟨p', hp'⟩

/-- A forest of order t and one of order t + 1 pack with 2-degenerate union.
Delete two leaves at distinct parents on both sides. Of the two bijections of
the removed pairs, at least one avoids both parent collisions. -/
lemma two_forests {n m : ℕ} {G : SimpleGraph (Fin n)} {B : SimpleGraph (Fin m)}
    (hg : G.IsAcyclic) (hb : B.IsAcyclic) (k : ℕ) (S : Finset (Fin n)) (U : Finset (Fin m))
    (hs : S.card = k + 1) (hu : U.card = k) (hk : 1 ≤ k) :
    ∃ f : Fin m → Fin n, Set.InjOn f (↑U : Set (Fin m)) ∧ (∀ u ∈ U, f u ∈ S) ∧
    (∀ u ∈ U, ∀ v ∈ U, B.Adj u v → ¬ G.Adj (f u) (f v)) ∧
    ∀ W : Finset (Fin n), W ⊆ S → 2 ≤ W.card →
      ∃ a ∈ W, ∃ b c, ∀ z ∈ W, G.Adj a z ∨
        (∃ u ∈ U, ∃ v ∈ U, B.Adj u v ∧ f u = a ∧ f v = z) → z = b ∨ z = c := by
  induction k using Nat.strongRecOn generalizing S U with
  | ind k ih =>
    have hun : U.Nonempty := card_pos.mp (by omega)
    have hsu : S.card = U.card + 1 := by omega
    by_cases h1 : k = 1
    · obtain ⟨a, ha⟩ := hun
      refine star_guest hg S U hsu a ha ?_
      intro i hi j hj _
      obtain ⟨w, hw⟩ := card_eq_one.mp (hu.trans h1)
      rw [hw] at ha hi
      exact Or.inl ((mem_singleton.mp hi).trans (mem_singleton.mp ha).symm)
    rcases prune_pair hg S (by omega) with ⟨x, hx, hst⟩ |
      ⟨x, hx, y, hy, exy, p, hp, q, hq, epq, hx', hy'⟩
    · exact star_host hb S U hsu hun x hx hst
    rcases prune_pair hb U (by omega) with ⟨a, ha, hst⟩ |
      ⟨a, ha, b, hbu, eab, r, hr, t, ht, ert, ha', hb'⟩
    · exact star_guest hg S U hsu a ha hst
    have hs' : ((S.erase x).erase y).card = k - 2 + 1 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨exy.symm, hy⟩), card_erase_of_mem hx, hs]
      omega
    have hu' : ((U.erase a).erase b).card = k - 2 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨eab.symm, hbu⟩), card_erase_of_mem ha, hu]
      omega
    have hk' : 1 ≤ k - 2 := by
      have := card_pos.mpr (show ((U.erase a).erase b).Nonempty from ⟨r, hr⟩)
      omega
    obtain ⟨f, hf⟩ := ih (k-2) (by omega) _ _ hs' hu' hk'
    have efr : f r ≠ f t := fun he => ert (hf.1 hr ht he)
    by_cases direct : f r ≠ p ∧ f t ≠ q
    · exact restore_two hx hy exy ha hbu eab hx' hy' ha' hb' ht direct.1 direct.2 hf
    have cross₁ : f r ≠ q := by
      intro e
      exact direct ⟨fun h => epq (h.symm.trans e), fun h => efr (e.trans h.symm)⟩
    have cross₂ : f t ≠ p := by
      intro e
      exact direct ⟨fun h => efr (h.trans e.symm), fun h => epq (e.symm.trans h)⟩
    rw [erase_right_comm (s := S) (a := x)] at hf
    exact restore_two hy hx exy.symm ha hbu eab hy' hx' ha' hb' ht cross₁ cross₂ hf

/-- Fill the complement of any 2-degenerate graph on m+2 vertices with the stars through order m. -/
lemma finish_stars {n : ℕ} {G : SimpleGraph (Fin n)}
    (T : (k : ℕ) → SimpleGraph (Fin k)) (m : ℕ) (S : Finset (Fin n)) (hs : S.card = m + 2)
    (h : ∀ W : Finset (Fin n), W ⊆ S → 2 ≤ W.card →
      ∃ x ∈ W, ∃ y z, ∀ a ∈ W, G.Adj x a → a = y ∨ a = z)
    (hst : ∀ k, 2 ≤ k → k ≤ m → ∃ c, T k = starGraph c) :
    ∃ f : (k : ℕ) → Fin k → Fin n, ∀ k, 2 ≤ k → k ≤ m →
      Function.Injective (f k) ∧ (∀ u, f k u ∈ S) ∧
      (∀ a b, ((T k).map (f k)).Adj a b → ¬ G.Adj a b) ∧
      ∀ l, 2 ≤ l → l < k → ∀ a b, ((T k).map (f k)).Adj a b → ¬ ((T l).map (f l)).Adj a b := by
  induction m generalizing S with
  | zero =>
    obtain ⟨x, _⟩ := card_pos.mp (show 0 < S.card by omega)
    exact ⟨fun _ _ => x, fun k h1 h2 => by omega⟩
  | succ m ih =>
    obtain ⟨x, hx, y, z, hu⟩ := h S (Subset.refl _) (by omega)
    obtain ⟨f, hf⟩ := ih (S.erase x) (by rw [card_erase_of_mem hx, hs]; omega)
      (fun W hw => h W (Subset.trans hw (erase_subset _ _)))
      (fun k hk hkm => hst k hk (by omega))
    by_cases hm : 2 ≤ m + 1
    · obtain ⟨c, hc⟩ := hst (m+1) hm le_rfl
      have hnum : m ≤ ((S.erase x) \ {y,z}).card := by
        have h1 := card_le_card_sdiff_add_card (s := S.erase x) (t := {y,z})
        have h2 := card_insert_le y ({z} : Finset (Fin n))
        rw [card_erase_of_mem hx, hs] at h1
        rw [card_singleton] at h2
        omega
      obtain ⟨V, hv, hvc⟩ := exists_subset_card_eq hnum
      have hxv : x ∉ V := fun h' => (mem_erase.mp (mem_sdiff.mp (hv h')).1).1 rfl
      have hVS : insert x V ⊆ S := by
        intro a ha
        rcases mem_insert.mp ha with rfl | h'
        · exact hx
        · exact (mem_erase.mp (mem_sdiff.mp (hv h')).1).2
      have safe (a) (ha : a ∈ insert x V) (h' : G.Adj x a) : False := by
        have hV := (mem_insert.mp ha).resolve_left h'.ne.symm
        apply (mem_sdiff.mp (hv hV)).2
        simpa only [mem_insert, mem_singleton] using hu a (hVS ha) h'
      obtain ⟨g, hg, hmem, hit⟩ := lay_star (S := insert x V)
        (by rw [card_insert_of_notMem hxv, hvc]) (mem_insert_self _ _) c
      let p : (k : ℕ) → Fin k → Fin n := fun k =>
        if e : k = m+1 then fun u => g (e ▸ u) else f k
      have below (k : ℕ) (hk : k < m+1) : p k = f k := by simp [p, hk.ne]
      refine ⟨p, ?_⟩
      intro k hk hkm
      rcases hkm.eq_or_lt with rfl | hlt
      · have he : p (m+1) = g := by simp [p]
        rw [he, hc]
        refine ⟨hg, fun u => hVS (hmem u), ?_, ?_⟩
        · intro a b hab he'
          obtain ⟨heq, ha, hb⟩ := hit a b hab
          rcases heq with rfl | rfl
          · exact safe b hb he'
          · exact safe a ha he'.symm
        · intro l hl hlm a b hab hbad
          rw [below l hlm] at hbad
          obtain ⟨_, u, v, _, rfl, rfl⟩ := (map_adj' _ _ _ _).mp hbad
          have hm' := (hf l hl (by omega)).2.1
          rcases (hit _ _ hab).1 with e | e
          · exact (mem_erase.mp (hm' u)).1 e
          · exact (mem_erase.mp (hm' v)).1 e
      · rw [below k hlt]
        obtain ⟨hi, hsub, ha, hd⟩ := hf k hk (by omega)
        refine ⟨hi, fun u => (mem_erase.mp (hsub u)).2, ha, ?_⟩
        intro l hl hlk
        rw [below l (by omega)]
        exact hd l hl hlk
    · exact ⟨f, fun k hk hkm => by omega⟩

/-- The all-but-two-stars case, with the larger exception at order n. -/
lemma two_exceptions {m n : ℕ} (hm : 2 ≤ m) (hmn : m < n)
    (T : (k : ℕ) → SimpleGraph (Fin k)) (ht : (T n).IsTree) (hb : (T m).IsTree)
    (hs : ∀ k, m < k → k < n → ∃ c, T k = starGraph c)
    (hl : ∀ k, 2 ≤ k → k < m → ∃ c, T k = starGraph c) :
    IsPacking n (Set.Icc 2 n) T := by
  obtain ⟨S, hcard, hcon⟩ := choose_connected ht.connected m hmn
  obtain ⟨f, hi, hr, hd, hdeg⟩ := two_forests ht.isAcyclic hb.isAcyclic m S univ
    hcard (by simp) (by omega)
  let D := T n ⊔ (T m).map f
  have low (W : Finset (Fin n)) (hw : W ⊆ S) (hwc : 2 ≤ W.card) :
      ∃ x ∈ W, ∃ y z, ∀ a ∈ W, D.Adj x a → a = y ∨ a = z := by
    obtain ⟨x, hx, y, z, hz⟩ := hdeg W hw hwc
    refine ⟨x, hx, y, z, ?_⟩
    intro a ha he
    apply hz a ha
    rcases he with h | h
    · exact Or.inl h
    · obtain ⟨_, u, v, huv, h1, h2⟩ := (map_adj' _ _ _ _).mp h
      exact Or.inr ⟨u, mem_univ _, v, mem_univ _, huv, h1, h2⟩
  obtain ⟨g, hg⟩ := finish_stars (G := D) T (m-1) S (by omega) low
    (fun k hk hk' => hl k hk (by omega))
  let p : (k : ℕ) → Fin k → Fin n := fun k =>
    if e : k = m then fun u => f (e ▸ u) else g k
  have below (k : ℕ) (hk : k < m) : p k = g k := by simp [p, hk.ne]
  refine extend_stars (by omega) hmn T ht hs S hcard hcon p ?_
  intro k hk hkm
  rcases hkm.eq_or_lt with hEq | hlt
  · subst k
    have he : p m = f := by simp [p]
    rw [he]
    refine ⟨fun _ _ h => hi (mem_univ _) (mem_univ _) h, fun u => hr u (mem_univ _), ?_, ?_⟩
    · rw [Set.disjoint_left]
      intro e he₁ he₂
      induction e using Sym2.ind with
      | _ x y =>
        rw [mem_edgeSet, map_adj'] at he₁
        rw [mem_edgeSet] at he₂
        obtain ⟨_, u, v, huv, rfl, rfl⟩ := he₁
        exact hd u (mem_univ _) v (mem_univ _) huv he₂
    · intro l hl' hlm
      rw [below l hlm, Set.disjoint_left]
      intro e he₁ he₂
      induction e using Sym2.ind with
      | _ x y =>
        rw [mem_edgeSet] at he₁ he₂
        exact (hg l hl' (by omega)).2.2.1 x y he₁ (Or.inr he₂)
  · rw [below k hlt]
    obtain ⟨ginj, gsub, gavoid, gdis⟩ := hg k hk (by omega)
    refine ⟨ginj, gsub, ?_, ?_⟩
    · rw [Set.disjoint_left]
      intro e he₁ he₂
      induction e using Sym2.ind with
      | _ x y =>
        rw [mem_edgeSet] at he₁ he₂
        exact gavoid x y he₁ (Or.inl he₂)
    · intro l hl' hlk
      rw [below l (by omega), Set.disjoint_left]
      intro e he₁ he₂
      induction e using Sym2.ind with
      | _ x y =>
        rw [mem_edgeSet] at he₁ he₂
        exact gdis l hl' hlk x y he₂ he₁

/-- Hall's condition need only be tested on collections of whole groups. -/
lemma assign_groups {I E : Type} [DecidableEq I] [DecidableEq E]
    (L : I → Type) [∀ i, Fintype (L i)] (A : I → Finset E)
    (h : ∀ s : Finset I, (∑ i ∈ s, Fintype.card (L i)) ≤ (s.biUnion A).card) :
    ∃ q : (Σ i, L i) → E, Function.Injective q ∧ ∀ z, q z ∈ A z.1 := by
  classical
  apply (all_card_le_biUnion_card_iff_exists_injective (fun z : Σ i, L i => A z.1)).mp
  intro s
  let t := s.image Sigma.fst
  have hsub : s ⊆ t.sigma (fun i => (univ : Finset (L i))) := by
    intro z hz
    exact mem_sigma.mpr ⟨mem_image_of_mem _ hz, mem_univ _⟩
  calc
    s.card ≤ (t.sigma (fun i => (univ : Finset (L i)))).card := card_le_card hsub
    _ = ∑ i ∈ t, Fintype.card (L i) := by simp [Finset.card_sigma]
    _ ≤ (t.biUnion A).card := h t
    _ ≤ _ := by
      apply card_le_card
      intro e he
      obtain ⟨i, hi, he⟩ := mem_biUnion.mp he
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hi
      exact mem_biUnion.mpr ⟨z, hz, he⟩

/-- Complete a partially embedded family. Each group consists of leaves at one parent.
The assignment is on unordered edges, so opposite orientations also compete for one slot. -/
lemma restore_leaves {I W : Type} [DecidableEq I] [DecidableEq W] [Fintype W]
    {V : I → Type} [∀ i, DecidableEq (V i)] (T : ∀ i, SimpleGraph (V i))
    (S : Finset W) (D : Set (Sym2 W)) (c : ∀ i, V i) (L : ∀ i, Finset (V i))
    (hc : ∀ i, c i ∉ L i)
    (hl : ∀ i, ∀ u ∈ L i, ∀ v, (T i).Adj u v → v = c i)
    (f : ∀ i, V i → W)
    (hi : ∀ i, Set.InjOn (f i) (↑(L i) : Set (V i))ᶜ)
    (hs : ∀ i, ∀ u ∉ L i, f i u ∈ S)
    (C : I → Set (Sym2 W))
    (hC : ∀ i, ∀ u ∉ L i, ∀ v ∉ L i, (T i).Adj u v → s(f i u, f i v) ∈ C i)
    (hD : ∀ i, Disjoint (C i) D)
    (hd : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (A : I → Finset (Sym2 W))
    (hA : ∀ i, ∀ e ∈ A i, e ∉ D ∧ (∀ j, e ∉ C j) ∧
      ∃ y ∈ S, (∀ u ∉ L i, f i u ≠ y) ∧ e = s(f i (c i), y))
    (h : ∀ t : Finset I, (∑ i ∈ t, (L i).card) ≤ (t.biUnion A).card) :
    ∃ g : ∀ i, V i → W, (∀ i, Function.Injective (g i)) ∧
      (∀ i u, g i u ∈ S) ∧
      (∀ i, Disjoint ((T i).map (g i)).edgeSet D) ∧
      (∀ i j, i ≠ j → Disjoint ((T i).map (g i)).edgeSet ((T j).map (g j)).edgeSet) := by
  classical
  obtain ⟨q, hq, hm⟩ := assign_groups (fun i => ↥(L i)) A (by simpa only [Fintype.card_coe] using h)
  have hx (i : I) (u : ↥(L i)) := (hA i (q ⟨i, u⟩) (hm ⟨i, u⟩)).2.2
  choose y hy hyf hyq using hx
  let g : ∀ i, V i → W := fun i u => if hu : u ∈ L i then y i ⟨u, hu⟩ else f i u
  have outside (i : I) (u : V i) (hu : u ∉ L i) : g i u = f i u := dif_neg hu
  have inside (i : I) (u : V i) (hu : u ∈ L i) : g i u = y i ⟨u, hu⟩ := dif_pos hu
  have edge (i : I) (u : V i) (hu : u ∈ L i) :
      s(g i (c i), g i u) = q ⟨i, ⟨u, hu⟩⟩ := by
    rw [outside i _ (hc i), inside i u hu, hyq]
  have classify (i : I) (e : Sym2 W) (he : e ∈ ((T i).map (g i)).edgeSet) :
      e ∈ C i ∨ ∃ u : ↥(L i), e = q ⟨i, u⟩ := by
    induction e using Sym2.ind with
    | _ a b =>
      rw [mem_edgeSet, map_adj'] at he
      obtain ⟨_, u, v, huv, rfl, rfl⟩ := he
      by_cases hu : u ∈ L i
      · rw [hl i u hu v huv, Sym2.eq_swap]
        exact Or.inr ⟨⟨u, hu⟩, edge i u hu⟩
      by_cases hv : v ∈ L i
      · rw [hl i v hv u huv.symm]
        exact Or.inr ⟨⟨v, hv⟩, edge i v hv⟩
      rw [outside i u hu, outside i v hv]
      exact Or.inl (hC i u hu v hv huv)
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · intro i u v huv
    by_cases hu : u ∈ L i
    · by_cases hv : v ∈ L i
      · have eq : q ⟨i, ⟨u, hu⟩⟩ = q ⟨i, ⟨v, hv⟩⟩ := by
          rw [← edge i u hu, ← edge i v hv, huv]
        exact congrArg Subtype.val (eq_of_heq (Sigma.mk.inj (hq eq)).2)
      · rw [inside i u hu, outside i v hv] at huv
        exact (hyf i ⟨u, hu⟩ v hv huv.symm).elim
    · rw [outside i u hu] at huv
      by_cases hv : v ∈ L i
      · rw [inside i v hv] at huv
        exact (hyf i ⟨v, hv⟩ u hu huv).elim
      rw [outside i v hv] at huv
      exact hi i hu hv huv
  · intro i u
    by_cases hu : u ∈ L i
    · rw [inside i u hu]
      exact hy i _
    rw [outside i u hu]
    exact hs i u hu
  · intro i
    rw [Set.disjoint_left]
    intro e he hd'
    rcases classify i e he with he' | ⟨u, rfl⟩
    · exact Set.disjoint_left.mp (hD i) he' hd'
    · exact (hA i _ (hm ⟨i, u⟩)).1 hd'
  · intro i j hij
    rw [Set.disjoint_left]
    intro e he he'
    rcases classify i e he with hi' | ⟨u, hu⟩ <;>
      rcases classify j e he' with hj' | ⟨v, hv⟩
    · exact Set.disjoint_left.mp (hd i j hij) hi' hj'
    · subst e
      exact (hA j _ (hm ⟨j, v⟩)).2.1 i hi'
    · subst e
      exact (hA i _ (hm ⟨i, u⟩)).2.1 j hj'
    · exact hij (congrArg Sigma.fst (hq (hu.symm.trans hv)))

lemma choose_centers {m : ℕ}
    (B : ∀ i : Set.Icc 2 m, Fin i → Finset (Fin i)) :
    ∃ c : ∀ i : Set.Icc 2 m, Fin i, ∀ i a, (B i a).card ≤ (B i (c i)).card := by
  have ex (i : Set.Icc 2 m) : ∃ x : Fin i, ∀ a, (B i a).card ≤ (B i x).card := by
    have h : 2 ≤ i.val := i.property.1
    obtain ⟨x, _, hx⟩ := exists_max_image univ (fun a : Fin i => (B i a).card)
      ⟨⟨0, by omega⟩, mem_univ _⟩
    exact ⟨x, fun a => hx a (mem_univ _)⟩
  choose c hc using ex
  exact ⟨c, hc⟩

/-- Turn a core placement on a connected set into a packing of the original family. -/
lemma fill_and_extend {n m : ℕ} (hm : 2 ≤ m) (hmn : m < n)
    (T : (k : ℕ) → SimpleGraph (Fin k)) (ht : (T n).IsTree)
    (hst : ∀ k, m < k → k < n → ∃ c, T k = starGraph c)
    (htrees : ∀ k ∈ Set.Icc 2 m, (T k).IsTree)
    (hcore :
    let B := fun (i : Set.Icc 2 m) (a : Fin i) =>
      univ.filter fun u : Fin i => (T i).Adj u a ∧ ∀ v, (T i).Adj u v → v = a
    ∀ c : ∀ i : Set.Icc 2 m, Fin i,
    let L := fun i => B i (c i)
    (∀ i, (L i).Nonempty ∧ ∀ a, (B i a).card ≤ (L i).card) →
    ∃ S : Finset (Fin n), S.card = m + 1 ∧ ((T n).induce (S : Set (Fin n))).Connected ∧
    ∃ f : ∀ i : Set.Icc 2 m, Fin i → Fin n,
      (∀ i, Set.InjOn (f i) (↑(L i) : Set (Fin i))ᶜ) ∧
      (∀ i, ∀ u ∉ L i, f i u ∈ S) ∧
      let C := fun i : Set.Icc 2 m =>
        {e : Sym2 (Fin n) | ∃ u ∉ L i, ∃ v ∉ L i, (T i).Adj u v ∧ e = s(f i u, f i v)}
      let A := fun i : Set.Icc 2 m =>
        univ.filter fun e : Sym2 (Fin n) => e ∉ (T n).edgeSet ∧ (∀ j, e ∉ C j) ∧
          ∃ y ∈ S, (∀ u ∉ L i, f i u ≠ y) ∧ e = s(f i (c i), y)
      (∀ i, Disjoint (C i) (T n).edgeSet) ∧
      (∀ i j, i ≠ j → Disjoint (C i) (C j)) ∧
      ∀ t : Finset (Set.Icc 2 m), (∑ i ∈ t, (L i).card) ≤ (t.biUnion A).card) :
    IsPacking n (Set.Icc 2 n) T := by
  let B := fun (i : Set.Icc 2 m) (a : Fin i) =>
    univ.filter fun u : Fin i => (T i).Adj u a ∧ ∀ v, (T i).Adj u v → v = a
  obtain ⟨c, hmax⟩ := choose_centers B
  let L := fun i => B i (c i)
  have hL (i : Set.Icc 2 m) : (L i).Nonempty ∧ ∀ a, (B i a).card ≤ (L i).card := by
    refine ⟨?_, hmax i⟩
    have hge : 2 ≤ i.val := i.property.1
    let _ : Nontrivial (Fin i) := Fintype.one_lt_card_iff_nontrivial.mp
      (by rw [Fintype.card_fin]; omega)
    obtain ⟨u, hu⟩ := (htrees i i.property).exists_vert_degree_one_of_nontrivial
    obtain ⟨a, ha, hu'⟩ := degree_eq_one_iff_existsUnique_adj.mp hu
    have hm' : u ∈ B i a := mem_filter.mpr ⟨mem_univ _, ha, hu'⟩
    exact card_pos.mp ((card_pos.mpr ⟨u, hm'⟩).trans_le (hmax i a))
  obtain ⟨S, hsize, hconn, f, hi, hs, hD, hd, hh⟩ := hcore c hL
  let C := fun i : Set.Icc 2 m =>
    {e : Sym2 (Fin n) | ∃ u ∉ L i, ∃ v ∉ L i, (T i).Adj u v ∧ e = s(f i u, f i v)}
  let A := fun i : Set.Icc 2 m =>
    univ.filter fun e : Sym2 (Fin n) => e ∉ (T n).edgeSet ∧ (∀ j, e ∉ C j) ∧
      ∃ y ∈ S, (∀ u ∉ L i, f i u ≠ y) ∧ e = s(f i (c i), y)
  have hc (i) : c i ∉ L i := by
    intro h
    have ha : (T i).Adj (c i) (c i) := (mem_filter.mp h).2.1
    exact ha.ne rfl
  have hl (i) (u) (hu : u ∈ L i) (v) (hv : (T i).Adj u v) : v = c i :=
    (mem_filter.mp hu).2.2 v hv
  obtain ⟨g, gi, gs, gD, gd⟩ :=
    restore_leaves (V := fun i : Set.Icc 2 m => Fin i) (fun i => T i)
      S (T n).edgeSet c L hc hl f hi hs C
      (fun i u hu v hv huv => ⟨u, hu, v, hv, huv, rfl⟩)
      hD hd A (fun i e he => (mem_filter.mp he).2) hh
  let p : ∀ k : ℕ, Fin k → Fin n := fun k =>
    if h : k ∈ Set.Icc 2 m then g ⟨k, h⟩ else fun _ => ⟨0, by omega⟩
  have hp (k) (h : k ∈ Set.Icc 2 m) : p k = g ⟨k, h⟩ := dif_pos h
  refine extend_stars (by omega) hmn T ht hst S hsize hconn p ?_
  intro k hk hkm
  rw [hp k ⟨hk, hkm⟩]
  refine ⟨gi ⟨k, hk, hkm⟩, gs ⟨k, hk, hkm⟩, gD ⟨k, hk, hkm⟩, ?_⟩
  intro l hl hlk
  rw [hp l ⟨hl, by omega⟩]
  exact gd ⟨l, hl, by omega⟩ ⟨k, hk, hkm⟩ (fun h => hlk.ne (congrArg Subtype.val h))

theorem main : H1 → H2 → OMA.R_Erdos743_erdos_743_R1_H2_R1.H2 := by
  intro h₁ h₂ n hn T ht hns hnp
  have htop := ht n ⟨by omega, le_rfl⟩
  let M := (Finset.Ico 2 n).filter fun k => ¬ ∃ c, T k = starGraph c
  by_cases hM : M.Nonempty
  · let m := M.max' hM
    have hmem : m ∈ M := max'_mem _ _
    obtain ⟨hI, hnot⟩ := mem_filter.mp hmem
    obtain ⟨hm, hmn⟩ := mem_Ico.mp hI
    have hst (k) (hkm : m < k) (hkn : k < n) : ∃ c, T k = starGraph c := by
      by_contra h
      have hk : k ∈ M := mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, hkn⟩, h⟩
      exact hkm.not_ge (le_max' _ _ hk)
    have hsub (k) (hk : k ∈ Set.Icc 2 m) : (T k).IsTree :=
      ht k ⟨hk.1, hk.2.trans hmn.le⟩
    by_cases hlow : ∃ k ∈ Set.Ico 2 m, ¬ ∃ a, T k = starGraph a
    · apply fill_and_extend hm hmn T htop hst hsub
      by_cases hp : Nonempty (T m ≃g pathGraph m)
      · exact h₁ n m hn hm hmn (T n) htop hns hnp T hsub hlow hnot hp
      · exact h₂ n m hn hm hmn (T n) htop hns hnp T hsub hlow hnot ⟨fun e => hp ⟨e⟩⟩
    · refine two_exceptions hm hmn T htop (hsub m ⟨hm, le_rfl⟩) hst ?_
      intro k hk hkm
      by_contra h
      exact hlow ⟨k, ⟨hk, hkm⟩, h⟩
  · refine two_exceptions (m := 2) le_rfl (by omega) T htop
      (ht 2 ⟨le_rfl, by omega⟩) ?_ (fun k hk hk' => by omega)
    intro k hk hkn
    by_contra hs
    exact hM ⟨k, mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, hkn⟩, hs⟩⟩

end OMA.R_Erdos743_erdos_743_R1_H2_R1_H2_R2
