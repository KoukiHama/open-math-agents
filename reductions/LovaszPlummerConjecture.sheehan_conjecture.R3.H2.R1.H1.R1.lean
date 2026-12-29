import OMAReductions.R_LovaszPlummerConjecture_sheehan_conjecture_R3_H2_R1

-- Credit: @KoukiHama
/-!
# Separating the odd complementary circuits in the even case

Apply the given parity table at a translated first edge. No subgraph
of the chords can have its even-degree vertices confined to those two
ends. Toggling walks moves parity defects independently in the chord
components. A minimum set of defects therefore represents all odd
components, once each. In the case of just two such components no edge
of the full graph can join them.
-/

namespace OMA.R_LovaszPlummerConjecture_sheehan_conjecture_R3_H2_R1_H1_R1
open SimpleGraph Finset
open scoped Classical symmDiff

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7fc14c74b5222d23a6d004ed6adeed338d3219eb/reductions/LovaszPlummerConjecture.sheehan_conjecture.R1.H2.R1.H2.R2.lean#L546-L633 (via LTS Wiki)
-- Credit: @ururk
section Toggle
variable {V : Type} [Fintype V] [DecidableEq V]

private lemma even_degree_symmDiff (J K : SimpleGraph V) (z : V) :
    Even ((J ∆ K).degree z) ↔ (Even (J.degree z) ↔ Even (K.degree z)) := by
  have aux (s t : Finset V) :
      Even ((s \ t) ∪ (t \ s)).card ↔ (Even s.card ↔ Even t.card) := by
    rw [Finset.card_union_of_disjoint disjoint_sdiff_sdiff, Nat.even_add]
    have hs := Finset.card_sdiff_add_card_inter s t
    have ht := Finset.card_sdiff_add_card_inter t s
    rw [Finset.inter_comm t s] at ht
    rw [← hs, ← ht, Nat.even_add, Nat.even_add]
    tauto
  have heq : (J ∆ K).neighborFinset z =
      (J.neighborFinset z \ K.neighborFinset z) ∪
      (K.neighborFinset z \ J.neighborFinset z) := by
    ext
    rw [mem_neighborFinset]
    simp [symmDiff_def]
  rw [← card_neighborFinset_eq_degree, heq]
  exact aux _ _

end Toggle

private lemma even_degree_edge {V : Type} [DecidableEq V] {a b : V} (hne : a ≠ b) (z : V)
    [Fintype ((edge a b).neighborSet z)] :
    Even ((edge a b).degree z) ↔ (z = a ↔ z = b) := by
  rw [← card_neighborFinset_eq_degree]
  by_cases hza : z = a
  · have heq : (edge a b).neighborFinset z = {b} := by
      ext w
      simp only [mem_neighborFinset, edge_adj, Finset.mem_singleton]
      grind
    simp [heq, hza, hne]
  by_cases hzb : z = b
  · have heq : (edge a b).neighborFinset z = {a} := by
      ext w
      simp only [mem_neighborFinset, edge_adj, Finset.mem_singleton]
      grind
    simp [heq, hzb, hne.symm]
  have heq : (edge a b).neighborFinset z = ∅ := by
    ext w
    simp [edge_adj, hza, hzb]
  simp [heq, hza, hzb]

section Toggle
variable {V : Type} [Fintype V] [DecidableEq V]

/-- Keep the edges traversed an odd number of times on the walk. -/
private lemma walk_toggle {F : SimpleGraph V} {x y : V} (p : F.Walk x y) :
    ∃ K : SimpleGraph V, K ≤ F ∧ ∀ z, Even (K.degree z) ↔ (z = x ↔ z = y) := by
  induction p with
  | nil =>
    refine ⟨⊥, bot_le, fun z => ?_⟩
    simp
  | @cons a b c hab _ ih =>
    obtain ⟨J, hJ, he⟩ := ih
    have hEdge : edge a b ≤ F := (F.edge_le_iff).2 (.inr hab)
    refine ⟨edge a b ∆ J, symmDiff_le_sup.trans (sup_le hEdge hJ), fun z => ?_⟩
    rw [even_degree_symmDiff, even_degree_edge hab.ne, he]
    tauto

/-- Apply the handshaking lemma just on the component containing `x`. -/
private lemma odd_component_of_unique_even {F J : SimpleGraph V} (hJ : J ≤ F) {x : V}
    (hx : Even (J.degree x))
    (ho : ∀ y, F.Reachable x y → y ≠ x → ¬Even (J.degree y)) :
    Odd {y | F.Reachable x y}.ncard := by
  let T : Set V := {y | F.Reachable x y}
  let u : T := ⟨x, Reachable.rfl⟩
  have hd (y : T) : (J.induce T).degree y = J.degree y.val := by
    apply degree_induce_of_neighborSet_subset
    intro z hz
    exact Reachable.trans y.property (Adj.reachable (hJ hz))
  have hodd := (J.induce T).even_card_odd_degree_vertices
  have heq : Finset.univ.filter (fun y : T => Odd ((J.induce T).degree y)) =
      Finset.univ.erase u := by
    ext y
    rw [Finset.mem_filter_univ, hd, ← Nat.not_even_iff_odd, Finset.mem_erase]
    by_cases hy : y = u
    · subst y
      simp [u, hx]
    · have hyx : y.val ≠ x := fun h => hy (Subtype.ext h)
      simp [hy, ho y.val y.property hyx]
  rw [heq] at hodd
  change Odd T.ncard
  rw [← Set.fintypeCard_eq_ncard, ← Finset.card_univ,
    ← Finset.card_erase_add_one (Finset.mem_univ u)]
  exact Nat.odd_add_one.mpr (Nat.not_odd_iff_even.mpr hodd)

end Toggle


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7fc14c74b5222d23a6d004ed6adeed338d3219eb/reductions/LovaszPlummerConjecture.sheehan_conjecture.R1.H2.R1.H2.R2.lean#L697-L710 (via LTS Wiki)
-- Credit: @ururk
private lemma rim_degree {n : ℕ} (hn : 3 ≤ n) (i : Fin n)
    (inst : Fintype ((cycleGraph n).neighborSet i)) :
    @SimpleGraph.degree _ (cycleGraph n) i inst = 2 := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm] at hm
  subst n
  have swap (j : Fintype ((cycleGraph (m+3)).neighborSet i)) :
      @SimpleGraph.degree _ (cycleGraph (m+3)) i inst =
        @SimpleGraph.degree _ (cycleGraph (m+3)) i j := by
    rw [Subsingleton.elim inst j]
  exact (swap _).trans (@cycleGraph_degree_three_le m i)


private lemma rim_iff {n : ℕ} [NeZero n] (hn : 5 ≤ n) (i j : Fin n) :
    (cycleGraph n).Adj i j ↔ i+1=j ∨ j+1=i := by
  have eq (k : Fin n) : k.val = 1 ↔ k = 1 := by
    rw [Fin.ext_iff]
    change k.val = 1 ↔ k.val = 1 % n
    rw [Nat.mod_eq_of_lt (by omega : 1 < n)]
  rw [cycleGraph_adj', eq, eq, sub_eq_iff_eq_add', sub_eq_iff_eq_add']
  tauto


set_option maxHeartbeats 1000000 in
private lemma away {n : ℕ} [NeZero n] (hn : 5 ≤ n) (F : SimpleGraph (Fin n))
    (edge : ∀ i, F.Adj i (i+1)) (table : ∀ q : Equiv.Perm (Fin n),
       (∀ i j, (i+1=j ∨ j+1=i) ↔ (q i+1=q j ∨ q j+1=q i)) →
       let G := SimpleGraph.comap q F
       ∃ D : Finset (Fin n × SimpleGraph (Fin n)),
         (∀ a ∈ D, a.1 ≠ 0 ∧ a.1 ≠ 1 ∧ ¬ G.Adj a.1 0 ∧ a.2 ≤ G ∧ a.2.Adj 0 1 ∧
           ∀ x, a.2.degree x = if x = 0 ∨ x = a.1 then 1 else 2) ∧
         ∀ H : SimpleGraph (Fin n), H ≤ G → (∀ i, H.Adj i (i+1)) →
           (D.filter fun a => a.2 ≤ H ∧ H.degree a.1 % 2 = 0).card % 2 =
             H.degree ⟨n-1,by omega⟩ % 2)
    (J : SimpleGraph (Fin n)) (sub : J ≤ F \ cycleGraph n) (s : Fin n) :
    ∃ x, Even (J.degree x) ∧ x ≠ s ∧ x ≠ s+1 := by
  by_contra! bad
  let q : Equiv.Perm (Fin n) := Equiv.addRight s
  have hq : ∀ i j, (i+1=j ∨ j+1=i) ↔ (q i+1=q j ∨ q j+1=q i) := by
    intro i j
    change _ ↔ i+s+1=j+s ∨ j+s+1=i+s
    rw [add_right_comm i s 1, add_right_comm j s 1]
    simp
  let B := cycleGraph n ⊔ J
  let H := SimpleGraph.comap q B
  let _ : DecidableRel H.Adj := fun i j => Classical.propDecidable _
  let G := SimpleGraph.comap q F
  have dis : Disjoint (cycleGraph n) J := by
    rw [disjoint_iff_inf_le]
    intro a b h
    exact ((sub h.2).2 h.1).elim
  have cf : cycleGraph n ≤ F := by
    intro i j h
    rcases (rim_iff hn i j).mp h with ha | ha
    · exact ha ▸ edge i
    · exact (ha ▸ edge j : F.Adj j i).symm
  have le : H ≤ G := by
    intro i j a
    change F.Adj (q i) (q j)
    exact (sup_le cf (sub.trans sdiff_le)) a
  have rim (i) : H.Adj i (i+1) := by
    change B.Adj (q i) (q (i+1))
    exact Or.inl ((rim_iff hn _ _).mpr ((hq i (i+1)).mp (.inl rfl)))
  have deg (v : Fin n) (hv : v ≠ 0) (hw : v ≠ 1) : H.degree v % 2 = 1 := by
    let f := SimpleGraph.Iso.comap q B
    have h : H.degree v = B.degree (q v) := (@SimpleGraph.Iso.degree_eq _ _ _ _ f v _ _).symm
    have vs : q v ≠ s := fun e => hv (q.injective (e.trans
      (show s = q 0 by change s = 0 + s; simp)))
    have vt : q v ≠ s + 1 := fun e => hw (q.injective (e.trans
      (show s + 1 = q 1 by change s + 1 = 1 + s; rw [add_comm])))
    have odd : Odd (J.degree (q v)) := Nat.not_even_iff_odd.mp (fun e => vt (bad _ e vs))
    have u : B.neighborFinset (q v) =
        (cycleGraph n).neighborFinset (q v) ∪ J.neighborFinset (q v) := by
      ext a
      simp [B]
    rw [h, ← card_neighborFinset_eq_degree, u, Finset.card_union_of_disjoint
      (disjoint_neighborFinset_of_disjoint _ _ _ dis), card_neighborFinset_eq_degree,
      card_neighborFinset_eq_degree]
    rw [rim_degree (by omega) (q v) _]
    rw [Nat.odd_iff] at odd
    omega
  obtain ⟨D, allowed, rows⟩ := table q hq
  have hrow := rows H le rim
  have empty : (D.filter fun a => a.2 ≤ H ∧ H.degree a.1 % 2 = 0) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a ha
    obtain ⟨mem, _, he⟩ := mem_filter.mp ha
    obtain ⟨h0, h1, _⟩ := allowed a mem
    rw [deg a.1 h0 h1] at he
    contradiction
  have v0 : (⟨n-1, by omega⟩ : Fin n) ≠ 0 := by
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
  have v1 : (⟨n-1, by omega⟩ : Fin n) ≠ 1 := by
    intro h
    have t := congrArg Fin.val h
    change n-1 = 1 % n at t
    rw [Nat.mod_eq_of_lt (by omega : 1 < n)] at t
    omega
  rw [empty, card_empty, deg _ v0 v1] at hrow
  contradiction

section Components
variable {V : Type} [Fintype V] [DecidableEq V]

-- Pick one representative of every odd component by minimizing the
-- number of vertices of even degree in a subgraph.
private lemma few_even (K : SimpleGraph V) :
    ∃ J : SimpleGraph V, J ≤ K ∧
      ∀ x y, K.Reachable x y → Even (J.degree x) → Even (J.degree y) → x = y := by
  let E := fun J : SimpleGraph V => univ.filter fun v => Even (J.degree v)
  have memE (J : SimpleGraph V) (z : V) : z ∈ E J ↔ Even (J.degree z) := by simp [E]
  obtain ⟨J, hj, low⟩ := Set.exists_min_image {J : SimpleGraph V | J ≤ K}
    (fun J => (E J).card) (Set.toFinite _) ⟨⊥, show (⊥ : SimpleGraph V) ≤ K from bot_le⟩
  refine ⟨J, hj, ?_⟩
  change J ≤ K at hj
  intro x y r ex ey
  by_contra hxy
  obtain ⟨p⟩ := r
  obtain ⟨T, ht, par⟩ := walk_toggle p
  have sub : E (J ∆ T) ⊂ E J := by
    constructor
    · intro z hz
      rw [memE, even_degree_symmDiff, par] at hz
      rw [memE]
      by_cases zx : z = x
      · exact zx.symm ▸ ex
      by_cases zy : z = y
      · exact zy.symm ▸ ey
      exact hz.mpr (by simp [zx, zy])
    · intro sub
      have t := sub ((memE J x).mpr ex)
      rw [memE, even_degree_symmDiff, par] at t
      exact hxy ((t.mp ex).mp rfl)
  exact (Finset.card_lt_card sub).not_ge
    (low _ (show J ∆ T ≤ K from symmDiff_le_sup.trans (sup_le hj ht)))

private lemma regular_odd_on_component {K J : SimpleGraph V} (hj : J ≤ K)
    (x : V) (h : ∀ y, K.Reachable x y → ¬Even (J.degree y)) :
    Even {y | K.Reachable x y}.ncard := by
  let T : Set V := {y | K.Reachable x y}
  have hd (y : T) : (J.induce T).degree y = J.degree y.val := by
    apply degree_induce_of_neighborSet_subset
    intro z hz
    exact y.property.trans (Adj.reachable (hj hz))
  have eq : (univ.filter fun y : T => Odd ((J.induce T).degree y)) = univ := by
    ext y
    simp only [mem_filter_univ, hd, mem_univ, iff_true]
    exact Nat.not_even_iff_odd.mp (h _ y.property)
  have even := (J.induce T).even_card_odd_degree_vertices
  rw [eq] at even
  change Even T.ncard
  rwa [← Set.fintypeCard_eq_ncard, ← Finset.card_univ]

-- Transfer the two defects to arbitrary vertices of their components.
-- Walks may overlap and a walk of length zero is allowed.
private lemma move_pair {K J : SimpleGraph V} (hj : J ≤ K)
    {x y a b : V} (xy : x ≠ y)
    (ex : ∀ z, Even (J.degree z) ↔ z = x ∨ z = y)
    (xa : K.Reachable x a) (yb : K.Reachable y b) :
    ∃ L : SimpleGraph V, L ≤ K ∧ ∀ z, Even (L.degree z) → z = a ∨ z = b := by
  obtain ⟨p⟩ := xa
  obtain ⟨q⟩ := yb
  obtain ⟨A, ha, ea⟩ := walk_toggle p
  obtain ⟨B, hb, eb⟩ := walk_toggle q
  have ja : J ∆ A ≤ K := symmDiff_le_sup.trans (sup_le hj ha)
  refine ⟨(J ∆ A) ∆ B, symmDiff_le_sup.trans (sup_le ja hb), ?_⟩
  intro z hz
  rw [even_degree_symmDiff, even_degree_symmDiff, ea, eb, ex] at hz
  by_contra! nope
  have notboth : ¬ (z = x ∧ z = y) := fun h => xy (h.1.symm.trans h.2)
  simp only [nope.1, nope.2, iff_false] at hz
  tauto

end Components

private lemma component_covers {n : ℕ} [NeZero n] (hn : 5 ≤ n) (F : SimpleGraph (Fin n))
    (edge : ∀ i, F.Adj i (i+1)) (table : ∀ q : Equiv.Perm (Fin n),
       (∀ i j, (i+1=j ∨ j+1=i) ↔ (q i+1=q j ∨ q j+1=q i)) →
       let G := SimpleGraph.comap q F
       ∃ D : Finset (Fin n × SimpleGraph (Fin n)),
         (∀ a ∈ D, a.1 ≠ 0 ∧ a.1 ≠ 1 ∧ ¬ G.Adj a.1 0 ∧ a.2 ≤ G ∧ a.2.Adj 0 1 ∧
           ∀ x, a.2.degree x = if x = 0 ∨ x = a.1 then 1 else 2) ∧
         ∀ H : SimpleGraph (Fin n), H ≤ G → (∀ i, H.Adj i (i+1)) →
           (D.filter fun a => a.2 ≤ H ∧ H.degree a.1 % 2 = 0).card % 2 =
             H.degree ⟨n-1,by omega⟩ % 2)
    (J : SimpleGraph (Fin n)) (sub : J ≤ F \ cycleGraph n) {x y : Fin n}
    (xy : x ≠ y) (ex : ∀ z, Even (J.degree z) ↔ z = x ∨ z = y)
    {a b} (xa : (F \ cycleGraph n).Reachable x a) (yb : (F \ cycleGraph n).Reachable y b) :
    ¬ (cycleGraph n).Adj a b := by
  obtain ⟨L, hl, hlp⟩ := move_pair sub xy ex xa yb
  intro e
  rcases (rim_iff hn a b).mp e with h | h
  · obtain ⟨z, hz, za, zb⟩ := away hn F edge table L hl a
    exact (hlp z hz).elim za (fun eq => zb (eq.trans h.symm))
  · obtain ⟨z, hz, zb, za⟩ := away hn F edge table L hl b
    exact (hlp z hz).elim (fun eq => za (eq.trans h.symm)) zb
private lemma changeDeg {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n)
    {a b : Fintype (G.neighborSet i)} :
    @SimpleGraph.degree _ G i a = @SimpleGraph.degree _ G i b := by
  rw [Subsingleton.elim a b]


section Enough
variable {V : Type} [Fintype V] [DecidableEq V]

private lemma difference_deg {J K : SimpleGraph V} (hj : J ≤ K) (z : V) :
    (K \ J).degree z + J.degree z = K.degree z := by
  have h : (K \ J).neighborFinset z = K.neighborFinset z \ J.neighborFinset z := by
    ext
    simp
  have sub : J.neighborFinset z ⊆ K.neighborFinset z := by
    intro x hx
    exact (mem_neighborFinset _ _ _).mpr (hj ((mem_neighborFinset _ _ _).mp hx))
  rw [← card_neighborFinset_eq_degree, h, ← card_neighborFinset_eq_degree,
    ← card_neighborFinset_eq_degree, Finset.card_sdiff_add_card_eq_card sub]

private lemma packing {K : SimpleGraph V} (hk : ∀ z, K.degree z = 2)
    (S : Finset V) (sep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ K.Reachable x y) :
    S.card * 3 ≤ Fintype.card V := by
  let A := fun x => insert x (K.neighborFinset x)
  have three (x) : (A x).card = 3 := by
    unfold A
    rw [card_insert_of_notMem (by simp), card_neighborFinset_eq_degree, hk]
  have reach {x z : V} (h : z ∈ A x) : K.Reachable x z := by
    rcases mem_insert.mp h with rfl | hz
    · exact Reachable.rfl
    · exact (mem_neighborFinset _ _ _ |>.mp hz).reachable
  have dis : (S : Set V).PairwiseDisjoint A := by
    intro x hx y hy ne
    exact Finset.disjoint_left.mpr fun _ ex ey => sep x hx y hy ne
      ((reach ex).trans (reach ey).symm)
  have h := Finset.card_le_univ (S.biUnion A)
  rwa [Finset.card_biUnion dis, Finset.sum_congr rfl (fun i _ => three i),
    sum_const, smul_eq_mul] at h

end Enough

private lemma outside {n : ℕ} [NeZero n] (hn : 5 ≤ n) (F K : SimpleGraph (Fin n))
    (edge : ∀ i, F.Adj i (i+1)) {x y : Fin n} (ne : ¬ K.Reachable x y)
    (apart : ∀ a b, K.Reachable x a → K.Reachable y b → ¬ F.Adj a b) :
    ∃ z, ¬ K.Reachable x z ∧ ¬ K.Reachable y z := by
  by_contra! cover
  have stable {a b} (h : F.Adj a b) : K.Reachable x a ↔ K.Reachable x b := by
    constructor
    · intro ha
      by_contra hb
      exact apart _ _ ha (cover _ hb) h
    · intro hb
      by_contra ha
      exact apart _ _ hb (cover _ ha) h.symm
  have same (m : ℕ) (hm : m < n) : K.Reachable x 0 ↔ K.Reachable x ⟨m, hm⟩ := by
    induction m with
    | zero => exact Iff.rfl
    | succ m ih =>
      have t := edge (⟨m, by omega⟩ : Fin n)
      have e : (⟨m, by omega⟩ : Fin n) + 1 = ⟨m+1, hm⟩ := by
        apply Fin.ext
        change (m + 1 % n) % n = m + 1
        rw [Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt hm]
      rw [e] at t
      exact (ih (by omega)).trans (stable t)
  exact ne ((same y.val y.isLt).mp ((same x.val x.isLt).mpr Reachable.rfl))

set_option maxHeartbeats 1800000 in
private lemma classify {n : ℕ} [NeZero n] (hn : 5 ≤ n) (F : SimpleGraph (Fin n))
    [DecidableRel F.Adj] (ev : Even n) (reg : ∀ z, F.degree z = 4)
    (edge : ∀ i, F.Adj i (i+1)) (table : ∀ q : Equiv.Perm (Fin n),
       (∀ i j, (i+1=j ∨ j+1=i) ↔ (q i+1=q j ∨ q j+1=q i)) →
       let G := SimpleGraph.comap q F
       ∃ D : Finset (Fin n × SimpleGraph (Fin n)),
         (∀ a ∈ D, a.1 ≠ 0 ∧ a.1 ≠ 1 ∧ ¬ G.Adj a.1 0 ∧ a.2 ≤ G ∧ a.2.Adj 0 1 ∧
           ∀ x, a.2.degree x = if x = 0 ∨ x = a.1 then 1 else 2) ∧
         ∀ H : SimpleGraph (Fin n), H ≤ G → (∀ i, H.Adj i (i+1)) →
           (D.filter fun a => a.2 ≤ H ∧ H.degree a.1 % 2 = 0).card % 2 =
             H.degree ⟨n-1,by omega⟩ % 2) :
    let K := F \ cycleGraph n
    (10 ≤ n ∧ ∃ x y : Fin n, ¬ K.Reachable x y ∧
        Odd {z | K.Reachable x z}.ncard ∧ Odd {z | K.Reachable y z}.ncard ∧
        (∀ a b, K.Reachable x a → K.Reachable y b → ¬ F.Adj a b) ∧
        (∃ z, ¬ K.Reachable x z ∧ ¬ K.Reachable y z) ∧
        (∀ z, ¬ K.Reachable x z → ¬ K.Reachable y z → Even {w | K.Reachable z w}.ncard)) ∨
    (12 ≤ n ∧ ∃ S : Finset (Fin n), 4 ≤ S.card ∧ Even S.card ∧
        (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ K.Reachable x y) ∧
        (∀ x ∈ S, Odd {z | K.Reachable x z}.ncard) ∧
        (∀ z, Odd {w | K.Reachable z w}.ncard → ∃ x ∈ S, K.Reachable x z)) := by
  intro K
  have cf : cycleGraph n ≤ F := by
    intro i j h
    rcases (rim_iff hn i j).mp h with ha | ha
    · exact ha ▸ edge i
    · exact (ha ▸ edge j : F.Adj j i).symm
  have hk (i : Fin n) : K.degree i = 2 := by
    have h : K.degree i + (cycleGraph n).degree i = F.degree i :=
      (congrArg₂ Nat.add (changeDeg K i) (changeDeg (cycleGraph n) i)).trans
        ((difference_deg cf i).trans (changeDeg F i))
    rw [rim_degree (by omega) i _, reg] at h
    omega
  obtain ⟨J, hj, one⟩ := few_even K
  let S := univ.filter fun x => Even (J.degree x)
  have mem (x) : x ∈ S ↔ Even (J.degree x) := by simp [S]
  have pos : 0 < S.card := by
    obtain ⟨x, hx, _⟩ := away hn F edge table J hj 0
    exact Finset.card_pos.mpr ⟨x, (mem x).mpr hx⟩
  have two : Even S.card := by
    have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
      (fun z => Odd (J.degree z))
    have eq : (univ.filter fun z => ¬ Odd (J.degree z)) = S := by
      ext z
      rw [mem_filter_univ, Nat.not_odd_iff_even, mem]
    rw [eq, card_univ, Fintype.card_fin] at h
    have even := J.even_card_odd_degree_vertices
    rw [Nat.even_iff] at ev even ⊢
    omega
  have sep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ K.Reachable x y := by
    intro x hx y hy ne h
    exact ne (one x y h ((mem x).mp hx) ((mem y).mp hy))
  have odd : ∀ x ∈ S, Odd {z | K.Reachable x z}.ncard := by
    intro x hx
    exact odd_component_of_unique_even hj ((mem x).mp hx)
      (fun y h ne e => ne (one x y h ((mem x).mp hx) e).symm)
  have cover : ∀ z, Odd {w | K.Reachable z w}.ncard → ∃ x ∈ S, K.Reachable x z := by
    intro z hz
    by_contra! miss
    apply (Nat.not_even_iff_odd.mpr hz)
    exact regular_odd_on_component hj z (fun a ha ha' => miss a ((mem a).mpr ha') ha.symm)
  have bound (T : Finset (Fin n)) (pair : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ¬ K.Reachable x y) :
      T.card * 3 ≤ n := by
    simpa only [Fintype.card_fin] using
      (packing (K := K) (fun i => (changeDeg K i).trans (hk i)) T pair)
  by_cases hs : S.card = 2
  · left
    obtain ⟨x, y, xy, hxy⟩ := card_eq_two.mp hs
    have mx : x ∈ S := by simp [hxy]
    have my : y ∈ S := by simp [hxy]
    have notr := sep x mx y my xy
    have ex (v) : Even (J.degree v) ↔ v = x ∨ v = y := by
      rw [← mem, hxy, mem_insert, mem_singleton]
    have apart (a b) (ha : K.Reachable x a) (hb : K.Reachable y b) : ¬ F.Adj a b := by
      intro e
      have chord : K.Adj a b :=
        ⟨e, component_covers hn F edge table J hj xy ex ha hb⟩
      exact notr (ha.trans (chord.reachable.trans hb.symm))
    obtain ⟨z, xz, yz⟩ := outside hn F K edge notr apart
    refine ⟨?_, x, y, notr, odd x mx, odd y my, apart, ⟨z, xz, yz⟩, ?_⟩
    · have nz : z ∉ S := by
        intro m
        rcases (ex z).mp ((mem z).mp m) with rfl | rfl
        · exact xz Reachable.rfl
        · exact yz Reachable.rfl
      have sep' : ∀ a ∈ insert z S, ∀ b ∈ insert z S, a ≠ b → ¬ K.Reachable a b := by
        have aux (a) (ma : a ∈ S) : ¬ K.Reachable a z := by
          rcases (ex a).mp ((mem a).mp ma) with rfl | rfl
          · exact xz
          · exact yz
        intro a ma b mb ne h
        rcases mem_insert.mp ma with rfl | maS
        · rcases mem_insert.mp mb with rfl | mb
          · exact ne rfl
          · exact aux _ mb h.symm
        rcases mem_insert.mp mb with rfl | mb
        · exact aux _ maS h
        · exact sep _ maS _ mb ne h
      have lb := bound _ sep'
      rw [card_insert_of_notMem nz, hs] at lb
      rw [Nat.even_iff] at ev
      omega
    · intro w xw yw
      apply Nat.not_odd_iff_even.mp
      intro o
      obtain ⟨a, ma, ha⟩ := cover w o
      rcases (ex a).mp ((mem a).mp ma) with rfl | rfl
      · exact xw ha
      · exact yw ha
  right
  have lo : 4 ≤ S.card := by rw [Nat.even_iff] at two; omega
  have lb := bound _ sep
  exact ⟨by omega, S, lo, two, sep, odd, cover⟩

/-- The two odd chord components have no edge of the full graph between them. A third component is forced. -/
def H1 : Prop :=
  ∀ (n : ℕ) [NeZero n] (hn : 5 ≤ n) (F : SimpleGraph (Fin n)) [DecidableRel F.Adj], Even n →
    (∀ i, F.degree i = 4) → ¬ F.IsBipartite → (∀ i, F.Adj i (i+1)) →
    (∀ q : Equiv.Perm (Fin n),
       (∀ i j, (i+1=j ∨ j+1=i) ↔ (q i+1=q j ∨ q j+1=q i)) →
       let G := SimpleGraph.comap q F
       ∃ D : Finset (Fin n × SimpleGraph (Fin n)),
         (∀ a ∈ D, a.1 ≠ 0 ∧ a.1 ≠ 1 ∧ ¬ G.Adj a.1 0 ∧ a.2 ≤ G ∧ a.2.Adj 0 1 ∧
           ∀ x, a.2.degree x = if x = 0 ∨ x = a.1 then 1 else 2) ∧
         ∀ H : SimpleGraph (Fin n), H ≤ G → (∀ i, H.Adj i (i+1)) →
           (D.filter fun a => a.2 ≤ H ∧ H.degree a.1 % 2 = 0).card % 2 =
             H.degree ⟨n-1,by omega⟩ % 2) →
    (let K := F \ cycleGraph n
     10 ≤ n ∧ ∃ x y : Fin n, ¬ K.Reachable x y ∧
        Odd {z | K.Reachable x z}.ncard ∧ Odd {z | K.Reachable y z}.ncard ∧
        (∀ a b, K.Reachable x a → K.Reachable y b → ¬ F.Adj a b) ∧
        (∃ z, ¬ K.Reachable x z ∧ ¬ K.Reachable y z) ∧
        (∀ z, ¬ K.Reachable x z → ¬ K.Reachable y z → Even {w | K.Reachable z w}.ncard)) →
    ∃ p : Fin n → Fin n, Function.Injective p ∧ p ⟨0,by omega⟩ = 0 ∧
      (∀ i : ℕ, (hi : i+1<n) → F.Adj (p ⟨i,by omega⟩) (p ⟨i+1,hi⟩)) ∧
      F.Adj (p ⟨n-1,by omega⟩) 0 ∧
      ∃ i : ℕ, ∃ hi : i+1<n, p ⟨i+1,hi⟩ ≠ p ⟨i,by omega⟩ + 1 ∧
        p ⟨i,by omega⟩ ≠ p ⟨i+1,hi⟩ + 1

/-- At least four odd chord components survive, with one representative for each. -/
def H2 : Prop :=
  ∀ (n : ℕ) [NeZero n] (hn : 5 ≤ n) (F : SimpleGraph (Fin n)) [DecidableRel F.Adj], Even n →
    (∀ i, F.degree i = 4) → ¬ F.IsBipartite → (∀ i, F.Adj i (i+1)) →
    (∀ q : Equiv.Perm (Fin n),
       (∀ i j, (i+1=j ∨ j+1=i) ↔ (q i+1=q j ∨ q j+1=q i)) →
       let G := SimpleGraph.comap q F
       ∃ D : Finset (Fin n × SimpleGraph (Fin n)),
         (∀ a ∈ D, a.1 ≠ 0 ∧ a.1 ≠ 1 ∧ ¬ G.Adj a.1 0 ∧ a.2 ≤ G ∧ a.2.Adj 0 1 ∧
           ∀ x, a.2.degree x = if x = 0 ∨ x = a.1 then 1 else 2) ∧
         ∀ H : SimpleGraph (Fin n), H ≤ G → (∀ i, H.Adj i (i+1)) →
           (D.filter fun a => a.2 ≤ H ∧ H.degree a.1 % 2 = 0).card % 2 =
             H.degree ⟨n-1,by omega⟩ % 2) →
    (let K := F \ cycleGraph n
     12 ≤ n ∧ ∃ S : Finset (Fin n), 4 ≤ S.card ∧ Even S.card ∧
        (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ K.Reachable x y) ∧
        (∀ x ∈ S, Odd {z | K.Reachable x z}.ncard) ∧
        (∀ z, Odd {w | K.Reachable z w}.ncard → ∃ x ∈ S, K.Reachable x z)) →
    ∃ p : Fin n → Fin n, Function.Injective p ∧ p ⟨0,by omega⟩ = 0 ∧
      (∀ i : ℕ, (hi : i+1<n) → F.Adj (p ⟨i,by omega⟩) (p ⟨i+1,hi⟩)) ∧
      F.Adj (p ⟨n-1,by omega⟩) 0 ∧
      ∃ i : ℕ, ∃ hi : i+1<n, p ⟨i+1,hi⟩ ≠ p ⟨i,by omega⟩ + 1 ∧
        p ⟨i,by omega⟩ ≠ p ⟨i+1,hi⟩ + 1

theorem main : H1 → H2 → OMA.R_LovaszPlummerConjecture_sheehan_conjecture_R3_H2_R1.H1 := by
  intro small large n inst hn F dec ev reg nb edge table
  rcases classify hn F ev reg edge table with h | h
  · exact small n hn F ev reg nb edge table h
  · exact large n hn F ev reg nb edge table h

end OMA.R_LovaszPlummerConjecture_sheehan_conjecture_R3_H2_R1_H1_R1

