import OMAStatements.S_mo_252447
import Mathlib

/-!
# A treewidth-two obstruction to covering by two bounded-pathwidth graphs

Source: https://mathoverflow.net/questions/252447

For each proposed bag-size bound, construct a tree of triangle bags. Each
of the two edges incident to a bag's newest vertex gets many child bags
formed by adjoining a fresh common neighbor.

A path decomposition assigns each vertex a nonempty interval of bag
indices. At most the bag-size bound many intervals can contain any given
index. Among the fresh common neighbors of an edge, one avoids both
endpoints of both older intervals in each path decomposition. Every
intersection with an older interval is then strict containment.

On an ordered edge with containment in both decompositions, replace the
edge by the one from its newer vertex to this neighbor. On an edge with
containment only in the first decomposition, keep the older vertex if
the neighbor lies inside the newer vertex's second interval. The
containment rank of the newer vertex in the second decomposition
increases. Otherwise keep the newer vertex, which increases the older
vertex's rank in the first decomposition. The second-only case is
symmetric. These transitions strictly increase a bounded score, while
the tree of bags supplies more transitions than that bound.
-/

namespace OMA.P_mo_252447
open OMA.S_mo_252447

private structure Span where
  lo : ℕ
  hi : ℕ
  ordered : lo ≤ hi

private abbrev Span.Has (s : Span) (i : ℕ) : Prop := s.lo ≤ i ∧ i ≤ s.hi

private abbrev Span.Inside (outer inner : Span) : Prop :=
  outer.lo < inner.lo ∧ inner.hi < outer.hi

private abbrev Span.Apart (a b : Span) : Prop := a.hi < b.lo ∨ b.hi < a.lo

private structure Track (V : Type) [Fintype V] (d : ℕ) where
  span : V → Span
  width : ∀ i, (Finset.univ.filter fun v => (span v).Has i).card ≤ d

private theorem trackOfPath {V : Type} [Fintype V] (G : SimpleGraph V) (w : ℕ)
    (h : HasPathDecomp G w) :
    ∃ A : Track V (w + 1), ∀ u v, G.Adj u v → ¬ (A.span u).Apart (A.span v) := by
  classical
  obtain ⟨n, bags, cover, edges, interval, size⟩ := h
  let I v := Finset.univ.filter fun i => v ∈ bags i
  have ne v : (I v).Nonempty := (cover v).imp fun i hi => by simpa [I]
  have mem v i : v ∈ bags i ↔ (I v).min' (ne v) ≤ i ∧ i ≤ (I v).max' (ne v) := by
    refine ⟨fun h => ?_, fun h => interval v _ _ _ h.1 h.2
      (Finset.mem_filter.mp ((I v).min'_mem _)).2 (Finset.mem_filter.mp ((I v).max'_mem _)).2⟩
    have h : i ∈ I v := by simpa [I]
    exact ⟨Finset.min'_le _ _ h, Finset.le_max' _ _ h⟩
  refine ⟨⟨fun v => ⟨(I v).min' (ne v), (I v).max' (ne v),
    (I v).min'_le _ ((I v).max'_mem _)⟩, fun i => ?_⟩, fun u v huv => ?_⟩
  · by_cases hi : i < n
    · exact (Finset.card_le_card fun v hv =>
        (mem v ⟨i, hi⟩).mpr (Finset.mem_filter.mp hv).2).trans (size _)
    · rw [Finset.filter_false_of_mem fun v _ h => hi (h.2.trans_lt (Fin.is_lt _))]
      exact Nat.zero_le _
  · obtain ⟨i, hu, hv⟩ := edges u v huv
    rw [mem] at hu hv
    simp only [Span.Apart, Fin.le_def] at *
    omega

section
variable {V : Type} [Fintype V] {d : ℕ} (A B : Track V d)

-- Count all intervals containing the given interval, including itself.
private abbrev Track.rank (v : V) : ℕ :=
  (Finset.univ.filter fun u =>
    (A.span u).lo ≤ (A.span v).lo ∧ (A.span v).hi ≤ (A.span u).hi).card

private theorem Track.rank_le (v : V) : A.rank v ≤ d :=
  (Finset.card_le_card (Finset.monotone_filter_right _ fun _ _ h =>
    ⟨h.1, (A.span v).ordered.trans h.2⟩)).trans (A.width (A.span v).lo)

private theorem Track.rank_lt {u v : V} (h : (A.span u).Inside (A.span v)) :
    A.rank u < A.rank v :=
  Finset.card_lt_card ⟨Finset.monotone_filter_right _ fun _ _ hx =>
      ⟨hx.1.trans h.1.le, h.2.le.trans hx.2⟩,
    fun hs => h.1.not_ge (Finset.mem_filter.mp (@hs v (by simp))).2.1⟩

private abbrev Ready (u v : V) : Prop :=
  ((A.span u).Inside (A.span v) ∨ (A.span u).Apart (A.span v)) ∧
  ((B.span u).Inside (B.span v) ∨ (B.span u).Apart (B.span v)) ∧
  ((A.span u).Inside (A.span v) ∨ (B.span u).Inside (B.span v))

-- Containment in exactly one decomposition takes priority, then ranks are compared lexicographically.
private def score (u v : V) : ℕ :=
  if (A.span u).Inside (A.span v) then
    if (B.span u).Inside (B.span v) then A.rank u
    else d + 1 + A.rank u * (d + 1) + B.rank v
  else d + 1 + B.rank u * (d + 1) + A.rank v

private theorem score_le (u v : V) : score A B u v ≤ d + 1 + d * (d + 1) + d := by
  have := A.rank_le u
  have := A.rank_le v
  have := B.rank_le v
  have := Nat.mul_le_mul_right (d + 1) (A.rank_le u)
  have := Nat.mul_le_mul_right (d + 1) (B.rank_le u)
  unfold score
  split_ifs <;> omega

private theorem sep {a v y : Span} (h : a.Apart v) (h1 : v.lo ≤ y.lo) (h2 : y.hi ≤ v.hi) :
    ¬ a.Inside y := fun h3 => by
  have := y.ordered
  simp only [Span.Inside, Span.Apart] at h h3
  omega

private theorem mixed (s : V → V → ℕ)
    (hs : ∀ a b, (A.span a).Inside (A.span b) → ¬ (B.span a).Inside (B.span b) →
      s a b = d + 1 + A.rank a * (d + 1) + B.rank b)
    {u v x : V} (hA : (A.span u).Inside (A.span v)) (hB : (B.span u).Apart (B.span v))
    (hux : (A.span u).Inside (A.span x) ∨ (B.span u).Inside (B.span x))
    (hvx : (A.span v).Inside (A.span x) ∨ (B.span v).Inside (B.span x)) :
    s u v < s u x ∨ s u v < s v x := by
  rw [hs u v hA (sep hB le_rfl le_rfl)]
  by_cases hxB : (B.span v).Inside (B.span x)
  · have h := sep hB hxB.1.le hxB.2.le
    rw [hs u x (hux.resolve_right h) h]
    exact .inl (Nat.add_lt_add_left (B.rank_lt hxB) _)
  · rw [hs v x (hvx.resolve_right hxB) hxB]
    exact .inr (by linarith [Nat.mul_le_mul_right (d + 1) (A.rank_lt hA), B.rank_le v])

private theorem advance {u v x : V} (huv : Ready A B u v) (hux : Ready A B u x)
    (hvx : Ready A B v x) :
    score A B u v < score A B u x ∨ score A B u v < score A B v x := by
  rcases huv with ⟨hA | hA, hB | hB, hsome⟩
  · right
    have := A.rank_le u
    have := A.rank_lt hA
    simp only [score, if_pos hA, if_pos hB]
    split_ifs <;> omega
  · exact mixed A B (score A B) (fun _ _ h h' => (if_pos h).trans (if_neg h')) hA hB hux.2.2 hvx.2.2
  · exact mixed B A (score A B) (fun _ _ _ h => if_neg h) hB hA hux.2.2.symm hvx.2.2.symm
  · exact (hsome.elim (sep hA le_rfl le_rfl) (sep hB le_rfl le_rfl)).elim

end

-- Lists record a path from a node back to the root of the bag tree.
private abbrev Node (B N : ℕ) := {l : List (Bool × Fin B) // l.length ≤ N}

private noncomputable instance (B N : ℕ) : Fintype (Node B N) :=
  (List.finite_length_le _ N).fintype

private def root {B N : ℕ} : Node B N := ⟨[], Nat.zero_le _⟩

private def parent {B N : ℕ} (t : Node B N) : Node B N :=
  ⟨t.1.tail, by have := t.2; simp; omega⟩

private def bagTree (B N : ℕ) : SimpleGraph (Node B N) :=
  .fromEdgeSet (Set.range fun t => s(t, parent t))

private theorem parent_adj {B N : ℕ} (a : Bool × Fin B) (l) (h : (a :: l).length ≤ N) :
    (bagTree B N).Adj ⟨a :: l, h⟩ ⟨l, Nat.le_of_succ_le h⟩ :=
  ⟨⟨_, rfl⟩, fun he => List.cons_ne_self a l (congrArg Subtype.val he)⟩

private theorem bagTree_tree (B N : ℕ) : (bagTree B N).IsTree := by
  have c : (bagTree B N).Connected := by
    refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨root, fun ⟨l, hl⟩ => ?_⟩
    induction l with
    | nil => exact .rfl
    | cons a l ih => exact (ih _).trans (parent_adj a l hl).symm.reachable
  refine SimpleGraph.isTree_iff_connected_and_card.mpr
    ⟨c, le_antisymm ?_ c.card_vert_le_card_edgeSet_add_one⟩
  have h : (bagTree B N).edgeSet ⊆ (fun t => s(t, parent t)) '' {root}ᶜ := by
    rw [bagTree, SimpleGraph.edgeSet_fromEdgeSet]
    rintro _ ⟨⟨t, rfl⟩, ht⟩
    exact ⟨t, mt (by rintro rfl; rfl) ht, rfl⟩
  have := (Set.ncard_le_ncard h).trans Set.ncard_image_le
  have := Set.ncard_add_ncard_compl {(root : Node B N)}
  simp [Nat.card_coe_set_eq] at *
  omega

private abbrev Vertex (B N : ℕ) := Bool ⊕ Node B N

-- Keep one older vertex and the parent bag's newest vertex.
private def older {B N : ℕ} : (l : List (Bool × Fin B)) → l.length ≤ N → Bool → Vertex B N
  | [], _, x => .inl x
  | (b, _) :: l, h, x =>
      if x then .inr ⟨l, Nat.le_of_succ_le h⟩ else older l (Nat.le_of_succ_le h) b

private def bag {B N : ℕ} (t : Node B N) : Finset (Vertex B N) :=
  {older t.1 t.2 false, older t.1 t.2 true, .inr t}

private def counterGraph (B N : ℕ) : SimpleGraph (Vertex B N) :=
  SimpleGraph.fromRel fun u v => ∃ t : Node B N, u ∈ bag t ∧ v ∈ bag t

private theorem treeDecomp (B N : ℕ) : HasTreeDecomp (counterGraph B N) 2 := by
  classical
  let e := (Fintype.equivFin (Node B N)).symm
  obtain ⟨c, a⟩ := (SimpleGraph.Iso.comap e _).isTree_iff.mpr (bagTree_tree B N)
  have birth (v : Vertex B N) : v ∈ bag (v.elim (fun _ => root) id) := by
    rcases v with (_ | _) | t <;> simp [bag, older, root]
  refine ⟨_, _, fun i => bag (e i), a, c, fun v => ⟨e.symm _, by simpa using birth v⟩,
    fun u v h => ?_, fun v => ?_, fun _ => Finset.card_le_three⟩
  · obtain ⟨t, hu, hv⟩ | ⟨t, hv, hu⟩ := h.2
    all_goals exact ⟨e.symm t, by simpa using hu, by simpa using hv⟩
  · refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
      ⟨⟨e.symm _, by simpa using birth v⟩, fun ⟨i, hi⟩ => ?_⟩
    obtain ⟨⟨l, hl⟩, rfl⟩ := e.symm.surjective i
    induction l with
    | nil =>
      simp [bag, older] at hi
      obtain rfl | rfl | rfl := hi <;> exact .rfl
    | cons a l ih =>
      by_cases h : v = .inr ⟨a :: l, hl⟩
      · subst h
        exact .rfl
      · have hp : v ∈ bag ⟨l, Nat.le_of_succ_le hl⟩ := by
          rcases a with ⟨_ | _, k⟩ <;> simp [bag, older, h] at hi ⊢ <;> tauto
        refine (ih _ (by simpa using hp)).trans (SimpleGraph.Adj.reachable ?_)
        simpa using (parent_adj a l hl).symm

private theorem extension {d N : ℕ} (A B : Track (Vertex (8 * d + 1) N) d)
    (cover : ∀ u v, (counterGraph (8 * d + 1) N).Adj u v →
      ¬ (A.span u).Apart (A.span v) ∨ ¬ (B.span u).Apart (B.span v))
    (t : Node (8 * d + 1) N) (b : Bool) (ht : t.1.length < N) :
    ∃ i, Ready A B (older t.1 t.2 b) (.inr ⟨(b, i) :: t.1, ht⟩) ∧
      Ready A B (.inr t) (.inr ⟨(b, i) :: t.1, ht⟩) := by
  classical
  let E (T : Track (Vertex (8 * d + 1) N) d) w :=
    (Finset.univ.filter fun x => (T.span x).Has (T.span w).lo) ∪
    Finset.univ.filter fun x => (T.span x).Has (T.span w).hi
  let c i : Vertex (8 * d + 1) N := .inr ⟨(b, i) :: t.1, ht⟩
  let S := Finset.univ.biUnion fun k : Bool × Bool =>
    E (cond k.1 A B) (cond k.2 (older t.1 t.2 b) (.inr t))
  obtain ⟨i, hi⟩ : ∃ i, c i ∉ S := by
    by_contra! h
    have := (Finset.card_le_card_of_injOn c (s := Finset.univ) (t := S)
      (fun i _ => h i) (by simp [c, Set.InjOn])).trans
      (Finset.card_biUnion_le_card_mul _ _ (d + d) fun _ _ =>
        (Finset.card_union_le _ _).trans (Nat.add_le_add (Track.width _ _) (Track.width _ _)))
    simp at this
    omega
  replace hi (k : Bool × Bool) : c i ∉ E (cond k.1 A B) (cond k.2 (older t.1 t.2 b) (.inr t)) :=
    fun h => hi (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, h⟩)
  have key (T : Track (Vertex (8 * d + 1) N) d) u (h : c i ∉ E T u) :
      (T.span u).Inside (T.span (c i)) ∨ (T.span u).Apart (T.span (c i)) := by
    have := (T.span u).ordered
    have := (T.span (c i)).ordered
    simp [E, Span.Has] at h
    dsimp [Span.Inside, Span.Apart]
    omega
  have ready u (hu : u ∈ bag ⟨(b, i) :: t.1, ht⟩) (hA : c i ∉ E A u) (hB : c i ∉ E B u) :
      Ready A B u (c i) := by
    refine ⟨key A u hA, key B u hB, (cover u (c i) ⟨?_, .inl ⟨_, hu, by simp [c, bag]⟩⟩).imp
      (key A u hA).resolve_right (key B u hB).resolve_right⟩
    rintro rfl
    exact hA (Finset.mem_union_left _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, (A.span _).ordered⟩))
  exact ⟨i, ready _ (Finset.mem_insert_self _ _) (hi (true, true)) (hi (false, true)),
    ready _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      (hi (true, false)) (hi (false, false))⟩

end OMA.P_mo_252447

open OMA.P_mo_252447 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_252447.main) := by
  intro ⟨f, hf⟩
  let d := f 2 + 1
  let N := d + 1 + d * (d + 1) + d + 2
  obtain ⟨H₁, H₂, heq, h₁, h₂⟩ := hf 2 _ _ (treeDecomp (8 * d + 1) N)
  obtain ⟨A, hA⟩ := trackOfPath H₁ _ h₁
  obtain ⟨B, hB⟩ := trackOfPath H₂ _ h₂
  have cover u v (h : (counterGraph (8 * d + 1) N).Adj u v) :=
    (show (H₁ ⊔ H₂).Adj u v from heq ▸ h).imp (hA u v) (hB u v)
  let s (p : Node (8 * d + 1) N × Bool) := score A B (older p.1.1 p.1.2 p.2) (.inr p.1)
  let S := {p : Node (8 * d + 1) N × Bool |
    Ready A B (older p.1.1 p.1.2 p.2) (.inr p.1) ∧ p.1.1.length ≤ s p + 1}
  obtain ⟨i, hi, -⟩ := extension A B cover root false (Nat.succ_pos _)
  obtain ⟨⟨t, b⟩, ⟨ht, htl⟩, hmax⟩ := Set.exists_max_image S s S.toFinite
    ⟨(⟨(false, i) :: root.1, Nat.succ_pos _⟩, false), hi, Nat.succ_le_succ (Nat.zero_le _)⟩
  have hlt : t.1.length < N :=
    htl.trans_lt (Nat.succ_lt_succ (Nat.lt_succ_of_le (score_le A B _ _)))
  obtain ⟨i, hi, hi'⟩ := extension A B cover t b hlt
  rcases advance A B ht hi hi' with h | h
  exacts [(hmax (⟨(b, i) :: t.1, hlt⟩, false) ⟨hi, Nat.succ_le_succ (htl.trans h)⟩).not_gt h,
    (hmax (⟨(b, i) :: t.1, hlt⟩, true) ⟨hi', Nat.succ_le_succ (htl.trans h)⟩).not_gt h]
