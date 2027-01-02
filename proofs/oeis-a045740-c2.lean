import OMAStatements.S_oeis_a045740_c2

/-!
# OEIS A045740: proof of the count (i) and of Mathar's recurrence (ii)

Part (i). `NCF`: forests on an interval of nodes a..b are split at the node a by its largest
neighbour c (or a is isolated): the chords left of c, the chord (a, c) and the chords right of
c give a bijection with pairs of smaller forests, where the left one has a and c in different
components. This gives recursions for the edge-weighted counts (`wF`, `wB`), and the number of
components of a forest is n minus its number of edges (`comps_add_card`). `NCA`: the generating
series of these counts satisfy algebraic equations; every series involved is a rational function
of the series w of the split forests, and the series A of (i) and its derivatives (theta = x d/dx)
are checked to satisfy the differential equation of Mathar's recurrence, whose coefficients give
the recurrence for the count. `Fin2`: the count and the formula satisfy the same recurrence and
agree for n = 1..4.
Part (ii). `Par` is the former edition's proof (upstream repository, proofs/oeis-a045740.lean, by
@jleguina and @Pascallisch), copied.
-/

namespace OMA.S_oeis_a045740_c2

namespace NCF
open Classical Finset

variable {n : ℕ}

theorem mem_chords {p : ℕ × ℕ} : p ∈ chords n ↔ p.1 < n ∧ p.2 < n ∧ p.1 < p.2 := by
  simp [chords, and_assoc]

theorem adj_iff {S : Finset (ℕ × ℕ)} {u v : Fin n} :
    (graph n S).Adj u v ↔ u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ S ∨ ((v : ℕ), (u : ℕ)) ∈ S) := by
  simp [graph, SimpleGraph.fromRel_adj]

theorem graph_mono {S T : Finset (ℕ × ℕ)} (h : S ⊆ T) : graph n S ≤ graph n T := by
  intro u v huv
  rw [adj_iff] at huv ⊢
  exact ⟨huv.1, huv.2.imp (fun h' => h h') (fun h' => h h')⟩

theorem reach_closed {V : Type*} {G : SimpleGraph V} (W : V → Prop) {x y : V} (hx : W x)
    (hW : ∀ u v, G.Adj u v → W u → W v) (h : G.Reachable x y) : W y := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact hx
  | cons ha p ih => exact ih (hW _ _ ha hx)

theorem side {S : Finset (ℕ × ℕ)} (A : ℕ → Prop) (hS : ∀ p ∈ S, A p.1 ∧ A p.2) {x y : Fin n}
    (hx : A x) (h : (graph n S).Reachable x y) : A y := by
  refine reach_closed (fun v : Fin n => A v) hx (fun u v huv _ => ?_) h
  rw [adj_iff] at huv
  rcases huv.2 with h' | h'
  · exact (hS _ h').2
  · exact (hS _ h').1

theorem split {P Q : Finset (ℕ × ℕ)} (A B : ℕ → Prop) (c : Fin n)
    (hP : ∀ p ∈ P, A p.1 ∧ A p.2) (hQ : ∀ p ∈ Q, B p.1 ∧ B p.2)
    (hAB : ∀ v : ℕ, A v → B v → v = c) (hBc : B c) {x y : Fin n} (hx : A x)
    (h : (graph n (P ∪ Q)).Reachable x y) :
    (graph n P).Reachable x y ∨ ((graph n P).Reachable x c ∧ (graph n Q).Reachable c y) := by
  refine reach_closed (fun y => (graph n P).Reachable x y ∨
    ((graph n P).Reachable x c ∧ (graph n Q).Reachable c y)) (Or.inl (SimpleGraph.Reachable.refl _))
    (fun u v huv hu => ?_) h
  rw [adj_iff] at huv
  obtain ⟨hne, hmem⟩ := huv
  simp only [mem_union] at hmem
  have hPa : ((u : ℕ), (v : ℕ)) ∈ P ∨ ((v : ℕ), (u : ℕ)) ∈ P → (graph n P).Adj u v :=
    fun h' => adj_iff.2 ⟨hne, h'⟩
  have hQa : ((u : ℕ), (v : ℕ)) ∈ Q ∨ ((v : ℕ), (u : ℕ)) ∈ Q → (graph n Q).Adj u v :=
    fun h' => adj_iff.2 ⟨hne, h'⟩
  have hPu : ((u : ℕ), (v : ℕ)) ∈ P ∨ ((v : ℕ), (u : ℕ)) ∈ P → A u := by
    rintro (h' | h')
    · exact (hP _ h').1
    · exact (hP _ h').2
  have hQu : ((u : ℕ), (v : ℕ)) ∈ Q ∨ ((v : ℕ), (u : ℕ)) ∈ Q → B u := by
    rintro (h' | h')
    · exact (hQ _ h').1
    · exact (hQ _ h').2
  have hcases : (((u : ℕ), (v : ℕ)) ∈ P ∨ ((v : ℕ), (u : ℕ)) ∈ P) ∨
      (((u : ℕ), (v : ℕ)) ∈ Q ∨ ((v : ℕ), (u : ℕ)) ∈ Q) := by tauto
  rcases hu with hu | ⟨hxc, hcu⟩
  · rcases hcases with hp | hq
    · exact Or.inl (hu.trans (hPa hp).reachable)
    · have hAu : A u := side A hP hx hu
      have huc : u = c := Fin.ext (hAB _ hAu (hQu hq))
      subst huc
      exact Or.inr ⟨hu, (hQa hq).reachable⟩
  · rcases hcases with hp | hq
    · have hBu : B u := side B hQ hBc hcu
      have huc : u = c := Fin.ext (hAB _ (hPu hp) hBu)
      subst huc
      exact Or.inl (hxc.trans (hPa hp).reachable)
    · exact Or.inr ⟨hxc, hcu.trans (hQa hq).reachable⟩

theorem cut1 {P Q : Finset (ℕ × ℕ)} (A B : ℕ → Prop) (c : Fin n)
    (hP : ∀ p ∈ P, A p.1 ∧ A p.2) (hQ : ∀ p ∈ Q, B p.1 ∧ B p.2)
    (hAB : ∀ v : ℕ, A v → B v → v = c) (hBc : B c) {x y : Fin n} (hx : A x) (hy : A y)
    (h : (graph n (P ∪ Q)).Reachable x y) : (graph n P).Reachable x y := by
  rcases split A B c hP hQ hAB hBc hx h with h' | ⟨h1, h2⟩
  · exact h'
  · have : y = c := Fin.ext (hAB _ hy (side B hQ hBc h2))
    subst this
    exact h1

theorem cut2 {P Q : Finset (ℕ × ℕ)} (A B : ℕ → Prop) (c : Fin n)
    (hP : ∀ p ∈ P, A p.1 ∧ A p.2) (hQ : ∀ p ∈ Q, B p.1 ∧ B p.2)
    (hAB : ∀ v : ℕ, A v → B v → v = c) (hBc : B c) {x y : Fin n} (hx : A x) (hy : B y)
    (h : (graph n (P ∪ Q)).Reachable x y) :
    (graph n P).Reachable x c ∧ (graph n Q).Reachable c y := by
  rcases split A B c hP hQ hAB hBc hx h with h' | h'
  · have : y = c := Fin.ext (hAB _ (side A hP hx h') hy)
    subst this
    exact ⟨h', SimpleGraph.Reachable.refl _⟩
  · exact h'

theorem graph_insert (S : Finset (ℕ × ℕ)) (p : ℕ × ℕ) (h1 : p.1 < n) (h2 : p.2 < n) (h : p.1 < p.2) :
    graph n (insert p S) = graph n S ⊔ SimpleGraph.edge ⟨p.1, h1⟩ ⟨p.2, h2⟩ := by
  ext u v
  rw [SimpleGraph.sup_adj, adj_iff, adj_iff, SimpleGraph.edge_adj]
  obtain ⟨p1, p2⟩ := p
  simp only [mem_insert, Prod.ext_iff, Fin.ext_iff, ne_eq] at *
  constructor
  · rintro ⟨hne, h'⟩
    by_cases hS : ((u : ℕ), (v : ℕ)) ∈ S ∨ ((v : ℕ), (u : ℕ)) ∈ S
    · exact Or.inl ⟨hne, hS⟩
    · right
      refine ⟨?_, hne⟩
      rcases h' with (⟨a, b⟩ | a) | (⟨a, b⟩ | a)
      · exact Or.inl ⟨a, b⟩
      · exact absurd (Or.inl a) hS
      · exact Or.inr ⟨b, a⟩
      · exact absurd (Or.inr a) hS
  · rintro (⟨hne, h'⟩ | ⟨h', hne⟩)
    · exact ⟨hne, h'.imp Or.inr Or.inr⟩
    · refine ⟨hne, ?_⟩
      rcases h' with ⟨a, b⟩ | ⟨a, b⟩
      · exact Or.inl (Or.inl ⟨a, b⟩)
      · exact Or.inr (Or.inl ⟨b, a⟩)

theorem acyc_insert {S : Finset (ℕ × ℕ)} {p : ℕ × ℕ} (hS : S ⊆ chords n) (h1 : p.1 < n) (h2 : p.2 < n)
    (h : p.1 < p.2) (hpS : p ∉ S) :
    (graph n (insert p S)).IsAcyclic ↔
      (graph n S).IsAcyclic ∧ ¬ (graph n S).Reachable ⟨p.1, h1⟩ ⟨p.2, h2⟩ := by
  rw [graph_insert S p h1 h2 h, SimpleGraph.isAcyclic_sup_fromEdgeSet_iff]
  have hne : (⟨p.1, h1⟩ : Fin n) ≠ ⟨p.2, h2⟩ := by
    intro e; simp [Fin.ext_iff] at e; omega
  have hna : ¬ (graph n S).Adj ⟨p.1, h1⟩ ⟨p.2, h2⟩ := by
    rw [adj_iff]
    rintro ⟨_, h' | h'⟩
    · exact hpS h'
    · have := (mem_chords.1 (hS h')).2.2
      simp at this; omega
  constructor
  · rintro ⟨ha, hr⟩
    exact ⟨ha, fun hh => (hr hh).elim hne hna⟩
  · rintro ⟨ha, hr⟩
    exact ⟨ha, fun hh => absurd hh hr⟩


theorem acyc_union {P Q : Finset (ℕ × ℕ)} (A B : ℕ → Prop) (c : Fin n)
    (hPc : P ⊆ chords n) (hQc : Q ⊆ chords n)
    (hP : ∀ p ∈ P, A p.1 ∧ A p.2) (hQ : ∀ p ∈ Q, B p.1 ∧ B p.2)
    (hAB : ∀ v : ℕ, A v → B v → v = c) (hAc : A c)
    (hPa : (graph n P).IsAcyclic) (hQa : (graph n Q).IsAcyclic) : (graph n (P ∪ Q)).IsAcyclic := by
  induction Q using Finset.induction_on with
  | empty => simpa using hPa
  | @insert q Q hqQ ih =>
    have hq := mem_chords.1 (hQc (mem_insert_self q Q))
    have hQc' : Q ⊆ chords n := (subset_insert q Q).trans hQc
    have hQ' : ∀ p ∈ Q, B p.1 ∧ B p.2 := fun p hp => hQ p (mem_insert_of_mem hp)
    rw [acyc_insert hQc' hq.1 hq.2.1 hq.2.2 hqQ] at hQa
    have hqP : q ∉ P := by
      intro h'
      have e1 := hAB _ (hP q h').1 (hQ q (mem_insert_self q Q)).1
      have e2 := hAB _ (hP q h').2 (hQ q (mem_insert_self q Q)).2
      omega
    rw [union_insert, acyc_insert (union_subset hPc hQc') hq.1 hq.2.1 hq.2.2 (by simp [hqP, hqQ])]
    refine ⟨ih hQc' hQ' hQa.1, fun hr => hQa.2 ?_⟩
    rw [union_comm] at hr
    exact cut1 B A c hQ' hP (fun v hb ha => hAB v ha hb) hAc (hQ q (mem_insert_self q Q)).1
      (hQ q (mem_insert_self q Q)).2 hr

theorem reach_sup_edge {V : Type*} {G : SimpleGraph V} {u v y1 y : V}
    (h : (G ⊔ SimpleGraph.edge u v).Reachable y1 y) :
    G.Reachable y1 y ∨ (G.Reachable y1 u ∧ G.Reachable v y) ∨ (G.Reachable y1 v ∧ G.Reachable u y) := by
  refine reach_closed (fun y => G.Reachable y1 y ∨ (G.Reachable y1 u ∧ G.Reachable v y) ∨
    (G.Reachable y1 v ∧ G.Reachable u y)) (Or.inl (SimpleGraph.Reachable.refl _))
    (fun a b hab ha => ?_) h
  rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj] at hab
  rcases hab with hab | ⟨hab, _⟩
  · rcases ha with ha | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (ha.trans hab.reachable)
    · exact Or.inr (Or.inl ⟨h1, h2.trans hab.reachable⟩)
    · exact Or.inr (Or.inr ⟨h1, h2.trans hab.reachable⟩)
  · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases ha with ha | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr (Or.inl ⟨ha, SimpleGraph.Reachable.refl _⟩)
      · exact Or.inr (Or.inl ⟨h1, SimpleGraph.Reachable.refl _⟩)
      · exact Or.inl h1
    · rcases ha with ha | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr (Or.inr ⟨ha, SimpleGraph.Reachable.refl _⟩)
      · exact Or.inl h1
      · exact Or.inr (Or.inr ⟨h1, SimpleGraph.Reachable.refl _⟩)

theorem card_cc_sup_edge {V : Type*} [Fintype V] (G : SimpleGraph V) (u v : V)
    (h : ¬ G.Reachable u v) :
    Nat.card (G ⊔ SimpleGraph.edge u v).ConnectedComponent + 1 = Nat.card G.ConnectedComponent := by
  have hle : G ≤ G ⊔ SimpleGraph.edge u v := le_sup_left
  let f := SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE hle)
  have huv : u ≠ v := fun e => h (e ▸ SimpleGraph.Reachable.refl _)
  have hadj : (G ⊔ SimpleGraph.edge u v).Adj u v := by
    rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj]; exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, huv⟩
  let g : {c : G.ConnectedComponent // c ≠ G.connectedComponentMk v} →
      (G ⊔ SimpleGraph.edge u v).ConnectedComponent := fun c => f c.1
  have hg : Function.Bijective g := by
    constructor
    · rintro ⟨c1, hc1⟩ ⟨c2, hc2⟩ he
      induction c1 using SimpleGraph.ConnectedComponent.ind with | h y1 => ?_
      induction c2 using SimpleGraph.ConnectedComponent.ind with | h y2 => ?_
      simp only [g, f, SimpleGraph.ConnectedComponent.map_mk, SimpleGraph.ConnectedComponent.eq] at he
      simp only [ne_eq, SimpleGraph.ConnectedComponent.eq] at hc1 hc2
      apply Subtype.ext
      simp only [SimpleGraph.ConnectedComponent.eq]
      rcases reach_sup_edge he with h' | ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h'
      · exact absurd h2.symm hc2
      · exact absurd h1 hc1
    · intro d
      obtain ⟨c, rfl⟩ := SimpleGraph.ConnectedComponent.surjective_map_ofLE hle d
      by_cases hc : c = G.connectedComponentMk v
      · refine ⟨⟨G.connectedComponentMk u, ?_⟩, ?_⟩
        · rw [ne_eq, SimpleGraph.ConnectedComponent.eq]; exact h
        · subst hc
          simp only [g, f, SimpleGraph.ConnectedComponent.map_mk]
          exact SimpleGraph.ConnectedComponent.eq.2 hadj.reachable
      · exact ⟨⟨c, hc⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective g hg), Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have : 0 < Fintype.card G.ConnectedComponent := Fintype.card_pos_iff.2 ⟨G.connectedComponentMk v⟩
  omega

theorem graph_empty : graph n ∅ = ⊥ := by
  ext u v; simp [adj_iff]

theorem comps_add_card (S : Finset (ℕ × ℕ)) (hS : S ⊆ chords n) (ha : (graph n S).IsAcyclic) :
    Nat.card (graph n S).ConnectedComponent + S.card = n := by
  induction S using Finset.induction_on with
  | empty =>
    rw [graph_empty, card_empty, add_zero]
    have hb : Function.Bijective (fun v : Fin n => (⊥ : SimpleGraph (Fin n)).connectedComponentMk v) := by
      constructor
      · intro a b he
        simpa [SimpleGraph.ConnectedComponent.eq, SimpleGraph.reachable_bot] using he
      · intro c
        induction c using SimpleGraph.ConnectedComponent.ind with | h y => exact ⟨y, rfl⟩
    rw [← Nat.card_congr (Equiv.ofBijective _ hb), Nat.card_eq_fintype_card, Fintype.card_fin]
  | @insert p S hpS ih =>
    have hp := mem_chords.1 (hS (mem_insert_self p S))
    have hS' : S ⊆ chords n := (subset_insert p S).trans hS
    rw [acyc_insert hS' hp.1 hp.2.1 hp.2.2 hpS] at ha
    have := card_cc_sup_edge (graph n S) _ _ ha.2
    rw [← graph_insert S p hp.1 hp.2.1 hp.2.2] at this
    rw [card_insert_of_notMem hpS]
    have := ih hS' ha.1
    omega


noncomputable def Fam (n a b : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  (chords n).powerset.filter
    (fun S => (∀ p ∈ S, a ≤ p.1 ∧ p.2 ≤ b) ∧ NonCrossing S ∧ (graph n S).IsAcyclic)

def NR (n : ℕ) (S : Finset (ℕ × ℕ)) (a b : ℕ) : Prop :=
  ∀ (ha : a < n) (hb : b < n), ¬ (graph n S).Reachable ⟨a, ha⟩ ⟨b, hb⟩

noncomputable def FamB (n a b : ℕ) : Finset (Finset (ℕ × ℕ)) := (Fam n a b).filter (fun S => NR n S a b)

def mu (a : ℕ) (S : Finset (ℕ × ℕ)) : ℕ := (S.filter (fun p => p.1 = a)).sup Prod.snd

def glue (a c : ℕ) (q : Finset (ℕ × ℕ) × Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) := insert (a, c) (q.1 ∪ q.2)

def cutp (a c : ℕ) (S : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) × Finset (ℕ × ℕ) :=
  ((S.filter (fun p => p.2 ≤ c)).erase (a, c), S.filter (fun p => c ≤ p.1))

theorem mem_Fam {a b : ℕ} {S : Finset (ℕ × ℕ)} : S ∈ Fam n a b ↔
    S ⊆ chords n ∧ (∀ p ∈ S, a ≤ p.1 ∧ p.2 ≤ b) ∧ NonCrossing S ∧ (graph n S).IsAcyclic := by
  simp [Fam]

theorem mem_FamB {a b : ℕ} {S : Finset (ℕ × ℕ)} : S ∈ FamB n a b ↔ S ∈ Fam n a b ∧ NR n S a b := by
  simp [FamB]

theorem nc_mono {S T : Finset (ℕ × ℕ)} (h : S ⊆ T) (hT : NonCrossing T) : NonCrossing S :=
  fun p hp q hq => hT p (h hp) q (h hq)

theorem acyc_mono {S T : Finset (ℕ × ℕ)} (h : S ⊆ T) (hT : (graph n T).IsAcyclic) :
    (graph n S).IsAcyclic := hT.anti (graph_mono h)

/-- Facts about a glued edge set. -/
theorem glue_facts {a b c : ℕ} {L R : Finset (ℕ × ℕ)} (hac : a < c) (hcb : c ≤ b) (hb : b < n)
    (hL : L ∈ FamB n a c) (hR : R ∈ Fam n c b) :
    glue a c (L, R) ∈ Fam n a b ∧ (a, c) ∉ L ∪ R ∧ Disjoint L R ∧ mu a (glue a c (L, R)) = c ∧
      (a, c) ∈ glue a c (L, R) := by
  rw [mem_FamB, mem_Fam] at hL
  rw [mem_Fam] at hR
  obtain ⟨⟨hLc, hLi, hLn, hLa⟩, hLr⟩ := hL
  obtain ⟨hRc, hRi, hRn, hRa⟩ := hR
  have hL' : ∀ x ∈ L, a ≤ x.1 ∧ x.2 ≤ c ∧ x.1 < x.2 :=
    fun x hx => ⟨(hLi x hx).1, (hLi x hx).2, (mem_chords.1 (hLc hx)).2.2⟩
  have hR' : ∀ x ∈ R, c ≤ x.1 ∧ x.2 ≤ b ∧ x.1 < x.2 :=
    fun x hx => ⟨(hRi x hx).1, (hRi x hx).2, (mem_chords.1 (hRc hx)).2.2⟩
  have han : a < n := by omega
  have hcn : c < n := by omega
  have hacL : (a, c) ∉ L := by
    intro h'
    apply hLr han hcn
    exact (adj_iff.2 ⟨by simp [Fin.ext_iff]; omega, Or.inl h'⟩).reachable
  have hacR : (a, c) ∉ R := by
    intro h'; have := hR' _ h'; simp at this; omega
  have hnot : (a, c) ∉ L ∪ R := by simp [hacL, hacR]
  have hdisj : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    have := hL' x hx; have := hR' x hx'; omega
  have hmem : ∀ x ∈ glue a c (L, R), x = (a, c) ∨ x ∈ L ∨ x ∈ R := by
    intro x hx; simpa [glue] using hx
  have hAcyc : (graph n (glue a c (L, R))).IsAcyclic := by
    rw [glue, acyc_insert (union_subset hLc hRc) han hcn hac hnot]
    refine ⟨acyc_union (fun v => v ≤ c) (fun v => c ≤ v) ⟨c, hcn⟩ hLc hRc
      (fun p hp => by have := hL' p hp; exact ⟨show p.1 ≤ c by omega, show p.2 ≤ c by omega⟩)
      (fun p hp => by have := hR' p hp; exact ⟨show c ≤ p.1 by omega, show c ≤ p.2 by omega⟩)
      (fun v (h1 : v ≤ c) (h2 : c ≤ v) => show v = c by omega) (le_refl c) hLa hRa, fun hr => ?_⟩
    exact hLr han hcn (cut1 (fun v => v ≤ c) (fun v => c ≤ v) ⟨c, hcn⟩
      (fun p hp => by have := hL' p hp; exact ⟨show p.1 ≤ c by omega, show p.2 ≤ c by omega⟩)
      (fun p hp => by have := hR' p hp; exact ⟨show c ≤ p.1 by omega, show c ≤ p.2 by omega⟩)
      (fun v (h1 : v ≤ c) (h2 : c ≤ v) => show v = c by omega) (le_refl c) (show a ≤ c by omega) (le_refl c) hr)
  refine ⟨?_, hnot, hdisj, ?_, by simp [glue]⟩
  · rw [mem_Fam]
    refine ⟨?_, ?_, ?_, hAcyc⟩
    · intro x hx
      rcases hmem x hx with rfl | h' | h'
      · rw [mem_chords]; simp; omega
      · exact hLc h'
      · exact hRc h'
    · intro x hx
      rcases hmem x hx with rfl | h' | h'
      · simp; omega
      · have := hL' x h'; omega
      · have := hR' x h'; omega
    · intro x hx y hy
      rcases hmem x hx with rfl | h' | h'
      · rcases hmem y hy with rfl | h'' | h''
        · simp
        · have := hL' y h''; simp; omega
        · have := hR' y h''; simp; omega
      · rcases hmem y hy with rfl | h'' | h''
        · have := hL' x h'; simp; omega
        · exact hLn x h' y h''
        · have := hL' x h'; have := hR' y h''; omega
      · rcases hmem y hy with rfl | h'' | h''
        · have := hR' x h'; simp; omega
        · have := hL' y h''; have := hR' x h'; omega
        · exact hRn x h' y h''
  · apply le_antisymm
    · apply Finset.sup_le
      intro x hx
      rw [mem_filter] at hx
      rcases hmem x hx.1 with rfl | h' | h'
      · simp
      · exact (hL' x h').2.1
      · have := hR' x h'; omega
    · show c ≤ ((insert (a, c) (L ∪ R)).filter (fun p => p.1 = a)).sup Prod.snd
      have hm : ((a, c) : ℕ × ℕ) ∈ (insert (a, c) (L ∪ R)).filter (fun p => p.1 = a) :=
        mem_filter.2 ⟨mem_insert_self _ _, rfl⟩
      exact Finset.le_sup (f := Prod.snd) hm

/-- Facts about an edge set whose largest neighbour of `a` is `c`. -/
theorem max_facts {a b c : ℕ} {S : Finset (ℕ × ℕ)} (hS : S ∈ Fam n a b) (hne : ¬ ∀ p ∈ S, p.1 ≠ a)
    (hmu : mu a S = c) :
    (a, c) ∈ S ∧ (∀ p ∈ S, p.1 = a → p.2 ≤ c) ∧ (∀ p ∈ S, p.2 ≤ c ∨ c ≤ p.1) := by
  rw [mem_Fam] at hS
  obtain ⟨hSc, hSi, hSn, _⟩ := hS
  push Not at hne
  obtain ⟨p0, hp0, hp0a⟩ := hne
  have hnonempty : (S.filter (fun p => p.1 = a)).Nonempty := ⟨p0, mem_filter.2 ⟨hp0, hp0a⟩⟩
  obtain ⟨q, hq, hqe⟩ := Finset.exists_mem_eq_sup _ hnonempty Prod.snd
  rw [mem_filter] at hq
  have hac : (a, c) ∈ S := by
    have : q = (a, c) := by
      rw [← hmu, mu, hqe]; exact Prod.ext hq.2 rfl
    rw [← this]; exact hq.1
  have hmax : ∀ p ∈ S, p.1 = a → p.2 ≤ c := by
    intro p hp hpa
    rw [← hmu]
    exact Finset.le_sup (f := Prod.snd) (mem_filter.2 ⟨hp, hpa⟩)
  refine ⟨hac, hmax, fun p hp => ?_⟩
  by_contra hcon
  push Not at hcon
  have h1 := hSi p hp
  have hpc := (mem_chords.1 (hSc hp)).2.2
  rcases Nat.eq_or_lt_of_le h1.1 with h | h
  · have := hmax p hp h.symm; omega
  · exact hSn (a, c) hac p hp ⟨h, hcon.2, hcon.1⟩

theorem piece {M : Type*} [AddCommMonoid M] (g : Finset (ℕ × ℕ) → M) {a b c : ℕ}
    (hac : a < c) (hcb : c ≤ b) (hb : b < n) :
    ∑ S ∈ ((Fam n a b).filter (fun S => ¬ ∀ p ∈ S, p.1 ≠ a)).filter (fun S => mu a S = c), g S =
      ∑ q ∈ FamB n a c ×ˢ Fam n c b, g (glue a c q) := by
  have han : a < n := by omega
  have hcn : c < n := by omega
  have hgc : ∀ S ∈ ((Fam n a b).filter (fun S => ¬ ∀ p ∈ S, p.1 ≠ a)).filter (fun S => mu a S = c),
      glue a c (cutp a c S) = S := by
    intro S hS
    simp only [mem_filter] at hS
    obtain ⟨hac', _, hK⟩ := max_facts hS.1.1 hS.1.2 hS.2
    ext x
    simp only [glue, cutp, mem_insert, mem_union, mem_erase, mem_filter]
    constructor
    · rintro (rfl | ⟨_, hx, _⟩ | ⟨hx, _⟩)
      · exact hac'
      · exact hx
      · exact hx
    · intro hx
      by_cases hxe : x = (a, c)
      · exact Or.inl hxe
      · rcases hK x hx with h' | h'
        · exact Or.inr (Or.inl ⟨hxe, hx, h'⟩)
        · exact Or.inr (Or.inr ⟨hx, h'⟩)
  refine Finset.sum_nbij' (cutp a c) (glue a c) ?_ ?_ hgc ?_ ?_
  · intro S hS
    have hS' := hS
    simp only [mem_filter] at hS'
    obtain ⟨hac', _, _⟩ := max_facts hS'.1.1 hS'.1.2 hS'.2
    have hSF := hS'.1.1
    rw [mem_Fam] at hSF
    obtain ⟨hSc, hSi, hSn, hSa⟩ := hSF
    have hge := hgc S hS
    rw [mem_product, mem_FamB, mem_Fam, mem_Fam]
    have hsub1 : (cutp a c S).1 ⊆ S := fun x hx => by
      simp only [cutp, mem_erase, mem_filter] at hx; exact hx.2.1
    have hsub2 : (cutp a c S).2 ⊆ S := fun x hx => by
      simp only [cutp, mem_filter] at hx; exact hx.1
    refine ⟨⟨⟨hsub1.trans hSc, fun x hx => ?_, nc_mono hsub1 hSn, acyc_mono hsub1 hSa⟩, ?_⟩,
      hsub2.trans hSc, fun x hx => ?_, nc_mono hsub2 hSn, acyc_mono hsub2 hSa⟩
    · simp only [cutp, mem_erase, mem_filter] at hx
      exact ⟨(hSi x hx.2.1).1, hx.2.2⟩
    · intro ha hc hr
      have hnot : (a, c) ∉ (cutp a c S).1 ∪ (cutp a c S).2 := by
        simp [cutp, hac]
      have hA := hSa
      rw [← hge, glue, acyc_insert ((union_subset hsub1 hsub2).trans hSc) ha hc hac hnot] at hA
      exact hA.2 (hr.mono (graph_mono subset_union_left))
    · simp only [cutp, mem_filter] at hx
      exact ⟨hx.2, (hSi x hx.1).2⟩
  · intro q hq
    rw [mem_product] at hq
    obtain ⟨hF, -, -, hmu, hmem⟩ := glue_facts (L := q.1) (R := q.2) hac hcb hb hq.1 hq.2
    simp only [mem_filter]
    exact ⟨⟨hF, fun h' => h' _ hmem rfl⟩, hmu⟩
  · intro q hq
    rw [mem_product] at hq
    obtain ⟨-, hnot, hdisj, -, -⟩ := glue_facts (L := q.1) (R := q.2) hac hcb hb hq.1 hq.2
    have hL := hq.1
    have hR := hq.2
    rw [mem_FamB, mem_Fam] at hL
    rw [mem_Fam] at hR
    have hL' : ∀ x ∈ q.1, a ≤ x.1 ∧ x.2 ≤ c ∧ x.1 < x.2 :=
      fun x hx => ⟨(hL.1.2.1 x hx).1, (hL.1.2.1 x hx).2, (mem_chords.1 (hL.1.1 hx)).2.2⟩
    have hR' : ∀ x ∈ q.2, c ≤ x.1 ∧ x.2 ≤ b ∧ x.1 < x.2 :=
      fun x hx => ⟨(hR.2.1 x hx).1, (hR.2.1 x hx).2, (mem_chords.1 (hR.1 hx)).2.2⟩
    simp only [mem_union, not_or] at hnot
    refine Prod.ext ?_ ?_
    · ext x
      simp only [glue, cutp, mem_erase, mem_filter, mem_insert, mem_union]
      constructor
      · rintro ⟨hxe, rfl | hx | hx, hx2⟩
        · exact absurd rfl hxe
        · exact hx
        · have := hR' x hx; omega
      · intro hx
        exact ⟨fun e => hnot.1 (e ▸ hx), Or.inr (Or.inl hx), (hL' x hx).2.1⟩
    · ext x
      simp only [glue, cutp, mem_filter, mem_insert, mem_union]
      constructor
      · rintro ⟨rfl | hx | hx, hx2⟩
        · simp at hx2; omega
        · have := hL' x hx; omega
        · exact hx
      · intro hx
        exact ⟨Or.inr (Or.inr hx), (hR' x hx).1⟩
  · intro S hS
    rw [hgc S hS]

theorem decomp {M : Type*} [AddCommMonoid M] (g : Finset (ℕ × ℕ) → M) {a b : ℕ}
    (_hab : a < b) (hb : b < n) :
    ∑ S ∈ Fam n a b, g S = ∑ S ∈ Fam n (a + 1) b, g S +
      ∑ c ∈ Ioc a b, ∑ q ∈ FamB n a c ×ˢ Fam n c b, g (glue a c q) := by
  rw [← sum_filter_add_sum_filter_not (Fam n a b) (fun S => ∀ p ∈ S, p.1 ≠ a)]
  congr 1
  · apply sum_congr _ (fun _ _ => rfl)
    ext S
    simp only [Fam, mem_filter, mem_powerset]
    constructor
    · rintro ⟨⟨hc, hi, hnc, hac⟩, hiso⟩
      exact ⟨hc, fun p hp => ⟨by have := hi p hp; have := hiso p hp; omega, (hi p hp).2⟩, hnc, hac⟩
    · rintro ⟨hc, hi, hnc, hac⟩
      exact ⟨⟨hc, fun p hp => ⟨by have := hi p hp; omega, (hi p hp).2⟩, hnc, hac⟩,
        fun p hp => by have := hi p hp; omega⟩
  · rw [← sum_fiberwise_of_maps_to (g := mu a) (t := Ioc a b)]
    · exact sum_congr rfl (fun c hc => by
        rw [mem_Ioc] at hc
        exact piece g hc.1 hc.2 hb)
    · intro S hS
      rw [mem_filter] at hS
      have hS1 := hS.1
      rw [mem_Fam] at hS1
      obtain ⟨hac', hmax, _⟩ := max_facts hS.1 hS.2 rfl
      have hc := mem_chords.1 (hS1.1 hac')
      have hi := hS1.2.1 _ hac'
      simp only at hc hi
      rw [mem_Ioc]
      exact ⟨hc.2.2, hi.2⟩


theorem Fam_self {a : ℕ} (_ha : a < n) : Fam n a a = {∅} := by
  ext S
  rw [mem_Fam, mem_singleton]
  constructor
  · rintro ⟨hc, hi, -, -⟩
    rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    have := hi p hp
    have := (mem_chords.1 (hc hp)).2.2
    omega
  · rintro rfl
    refine ⟨empty_subset _, by simp, fun p hp => by simp at hp, ?_⟩
    rw [graph_empty]; exact SimpleGraph.isAcyclic_bot

theorem FamB_self {a : ℕ} (_ha : a < n) : FamB n a a = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro S hS
  rw [mem_FamB] at hS
  exact hS.2 _ha _ha (SimpleGraph.Reachable.refl _)

theorem NR_iso {a b : ℕ} {S : Finset (ℕ × ℕ)} (hab : a < b) (hS : S ∈ Fam n (a + 1) b) : NR n S a b := by
  intro ha hb hr
  rw [mem_Fam] at hS
  have := reach_closed (fun v : Fin n => (v : ℕ) = a) rfl (fun u v huv hu => by
    rw [adj_iff] at huv
    rcases huv.2 with h' | h'
    · have := (hS.2.1 _ h').1; simp at this; omega
    · have h1 := (hS.2.1 _ h').1
      have h2 := (mem_chords.1 (hS.1 h')).2.2
      simp only at h1 h2 hu; omega) hr
  simp at this; omega

theorem NR_glue {a b c : ℕ} {L R : Finset (ℕ × ℕ)} (hac : a < c) (hcb : c < b) (hb : b < n)
    (hL : L ∈ FamB n a c) (hR : R ∈ Fam n c b) : NR n (glue a c (L, R)) a b ↔ NR n R c b := by
  have han : a < n := by omega
  have hcn : c < n := by omega
  have hLx := hL
  rw [mem_FamB, mem_Fam] at hLx
  have hRx := hR
  rw [mem_Fam] at hRx
  have hP : ∀ p ∈ insert (a, c) L, p.1 ≤ c ∧ p.2 ≤ c := by
    intro p hp
    rw [mem_insert] at hp
    rcases hp with rfl | hp
    · simp; omega
    · have := hLx.1.2.1 p hp; have := (mem_chords.1 (hLx.1.1 hp)).2.2; omega
  have hQ : ∀ p ∈ R, c ≤ p.1 ∧ c ≤ p.2 := by
    intro p hp
    have := hRx.2.1 p hp; have := (mem_chords.1 (hRx.1 hp)).2.2; omega
  have he : glue a c (L, R) = insert (a, c) L ∪ R := by simp [glue, insert_union]
  constructor
  · intro h hc hb' hr
    apply h han hb'
    have hac' : (graph n (glue a c (L, R))).Reachable ⟨a, han⟩ ⟨c, hc⟩ :=
      (adj_iff.2 ⟨by simp [Fin.ext_iff]; omega, Or.inl (by simp [glue])⟩).reachable
    exact hac'.trans (hr.mono (graph_mono (by intro x hx; simp [glue, hx])))
  · intro h ha' hb' hr
    rw [he] at hr
    have := cut2 (fun v => v ≤ c) (fun v => c ≤ v) ⟨c, hcn⟩ hP hQ
      (fun v (h1 : v ≤ c) (h2 : c ≤ v) => show v = c by omega) (le_refl c) (show a ≤ c by omega)
      (show c ≤ b by omega) hr
    exact h hcn hb' this.2

theorem decompB {M : Type*} [AddCommMonoid M] (g : Finset (ℕ × ℕ) → M) {a b : ℕ}
    (hab : a < b) (hb : b < n) :
    ∑ S ∈ FamB n a b, g S = ∑ S ∈ Fam n (a + 1) b, g S +
      ∑ c ∈ Ioo a b, ∑ q ∈ FamB n a c ×ˢ FamB n c b, g (glue a c q) := by
  have han : a < n := by omega
  rw [FamB, sum_filter, decomp _ hab hb]
  congr 1
  · exact sum_congr rfl (fun S hS => if_pos (NR_iso hab hS))
  · have hsplit : Ioc a b = insert b (Ioo a b) := by
      ext x; simp [mem_Ioc, mem_Ioo]; omega
    rw [hsplit, sum_insert (by simp)]
    have hzero : ∑ q ∈ FamB n a b ×ˢ Fam n b b, (if NR n (glue a b q) a b then g (glue a b q) else 0) = 0 := by
      apply sum_eq_zero
      intro q _
      rw [if_neg]
      intro h
      apply h han hb
      exact (adj_iff.2 ⟨by simp [Fin.ext_iff]; omega, Or.inl (by simp [glue])⟩).reachable
    rw [hzero, zero_add]
    apply sum_congr rfl
    intro c hc
    rw [mem_Ioo] at hc
    rw [← sum_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext q
    simp only [mem_filter, mem_product, mem_FamB]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have h1' : q.1 ∈ FamB n a c := mem_FamB.2 h1
      exact ⟨h1, h2, (NR_glue hc.1 hc.2 hb h1' h2).1 h3⟩
    · rintro ⟨h1, h2, h3⟩
      have h1' : q.1 ∈ FamB n a c := mem_FamB.2 h1
      exact ⟨⟨h1, h2⟩, (NR_glue hc.1 hc.2 hb h1' h2).2 h3⟩

theorem glue_card {a b c : ℕ} {L R : Finset (ℕ × ℕ)} (hac : a < c) (hcb : c ≤ b) (hb : b < n)
    (hL : L ∈ FamB n a c) (hR : R ∈ Fam n c b) : (glue a c (L, R)).card = L.card + R.card + 1 := by
  obtain ⟨-, hnot, hdisj, -, -⟩ := glue_facts hac hcb hb hL hR
  rw [glue, card_insert_of_notMem hnot, card_union_of_disjoint hdisj]

theorem fam_sub {c b : ℕ} {R : Finset (ℕ × ℕ)} (hR : R ∈ FamB n c b) : R ∈ Fam n c b :=
  (mem_FamB.1 hR).1


section weights
variable {R : Type*} [CommSemiring R]

mutual
def wF (y : R) : ℕ → R
  | 0 => 1
  | m + 1 => wF y m + ∑ j : Fin (m + 1), y * wB y (j + 1) * wF y (m - j)
termination_by m => 2 * m + 1
decreasing_by all_goals omega
def wB (y : R) : ℕ → R
  | 0 => 0
  | m + 1 => wF y m + ∑ j : Fin m, y * wB y (j + 1) * wB y (m - j)
termination_by m => 2 * m
decreasing_by all_goals (first | omega | (have := j.isLt; omega))
end

theorem wF_succ (y : R) (m : ℕ) :
    wF y (m + 1) = wF y m + ∑ j ∈ range (m + 1), y * wB y (j + 1) * wF y (m - j) := by
  rw [wF, Fin.sum_univ_eq_sum_range (fun j => y * wB y (j + 1) * wF y (m - j))]

theorem wB_succ (y : R) (m : ℕ) :
    wB y (m + 1) = wF y m + ∑ j ∈ range m, y * wB y (j + 1) * wB y (m - j) := by
  rw [wB, Fin.sum_univ_eq_sum_range (fun j => y * wB y (j + 1) * wB y (m - j))]

theorem prod_sum {a b c : ℕ} (y : R) (X Y : Finset (Finset (ℕ × ℕ))) (hac : a < c) (hcb : c ≤ b)
    (hb : b < n) (hX : X = FamB n a c) (hY : ∀ R' ∈ Y, R' ∈ Fam n c b) :
    ∑ q ∈ X ×ˢ Y, y ^ (glue a c q).card = y * (∑ L ∈ X, y ^ L.card) * (∑ R' ∈ Y, y ^ R'.card) := by
  rw [sum_product, mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
  apply sum_congr rfl
  intro L hL
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro R' hR'
  rw [glue_card hac hcb hb (hX ▸ hL) (hY R' hR')]
  ring

theorem weights (y : R) (m : ℕ) : ∀ a b, b < n → b = a + m →
    ∑ S ∈ Fam n a b, y ^ S.card = wF y m ∧ ∑ S ∈ FamB n a b, y ^ S.card = wB y m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro a b hb hm
  rcases m with _ | m
  · subst hm
    rw [Fam_self hb, FamB_self hb]
    simp [wF, wB]
  · have hab : a < b := by omega
    have hB : ∑ S ∈ FamB n a b, y ^ S.card = wB y (m + 1) := by
      rw [decompB _ hab hb, wB_succ, (ih m (by omega) (a + 1) b hb (by omega)).1]
      congr 1
      have hI : Ioo a b = Ico (a + 1) b := by ext x; simp only [mem_Ioo, mem_Ico]; omega
      rw [hI, sum_Ico_eq_sum_range, show b - (a + 1) = m by omega]
      apply sum_congr rfl
      intro j hj
      rw [mem_range] at hj
      rw [prod_sum y _ _ (by omega) (by omega) hb rfl (fun R' h => fam_sub h),
        (ih (j + 1) (by omega) a (a + 1 + j) (by omega) (by omega)).2,
        (ih (m - j) (by omega) (a + 1 + j) b hb (by omega)).2]
    refine ⟨?_, hB⟩
    rw [decomp _ hab hb, wF_succ, (ih m (by omega) (a + 1) b hb (by omega)).1]
    congr 1
    have hI : Ioc a b = Ico (a + 1) (b + 1) := by ext x; simp only [mem_Ioc, mem_Ico]; omega
    rw [hI, sum_Ico_eq_sum_range, show b + 1 - (a + 1) = m + 1 by omega]
    apply sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    rw [prod_sum y _ _ (by omega) (by omega) hb rfl (fun R' h => h)]
    have e1 : ∑ L ∈ FamB n a (a + 1 + j), y ^ L.card = wB y (j + 1) := by
      rcases Nat.lt_or_ge j m with h | h
      · exact (ih (j + 1) (by omega) a (a + 1 + j) (by omega) (by omega)).2
      · have : j = m := by omega
        subst this
        rw [show a + 1 + j = b by omega]
        exact hB
    rw [e1, (ih (m - j) (by omega) (a + 1 + j) b hb (by omega)).1]

end weights

end NCF

namespace NCA
open PowerSeries Finset

noncomputable def th : Derivation ℚ ℚ⟦X⟧ ℚ⟦X⟧ := (X : ℚ⟦X⟧) • derivative ℚ

theorem th_apply (f : ℚ⟦X⟧) : th f = X * derivative ℚ f := by
  simp [th, Derivation.smul_apply, smul_eq_mul]

theorem th_X : th X = X := by rw [th_apply, derivative_X, mul_one]

theorem coeff_th (f : ℚ⟦X⟧) (m : ℕ) : coeff m (th f) = m * coeff m f := by
  rw [th_apply]
  rcases m with _ | m
  · simp
  · rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring

theorem coeff_th_iter (f : ℚ⟦X⟧) (j m : ℕ) : coeff m (th^[j] f) = (m : ℚ) ^ j * coeff m f := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', coeff_th, ih]; ring

noncomputable def ev (x : ℚ⟦X⟧) : List ℤ → ℚ⟦X⟧
  | [] => 0
  | c :: l => (c : ℚ⟦X⟧) + x * ev x l

noncomputable def evd (x : ℚ⟦X⟧) : List ℤ → ℚ⟦X⟧
  | [] => 0
  | _ :: l => ev x l + x * evd x l

theorem th_ev (x : ℚ⟦X⟧) (l : List ℤ) : th (ev x l) = evd x l * th x := by
  induction l with
  | nil => simp [ev, evd]
  | cons c l ih =>
    simp only [ev, evd, map_add, Derivation.leibniz, ih, smul_eq_mul, Derivation.map_intCast]
    ring

theorem cc_ev (x : ℚ⟦X⟧) (hx : constantCoeff x = 0) (c : ℤ) (l : List ℤ) :
    constantCoeff (ev x (c :: l)) = c := by
  simp [ev, hx]

theorem step (K Kd N Nd N' s W T T' : ℚ⟦X⟧) (k : ℕ) (hj : K ^ (k + 1) * T = N)
    (dh : K ^ (k + 1) * T' + T * (((k : ℚ⟦X⟧) + 1) * K ^ k * (Kd * s)) = Nd * s) (hth : s * K = W)
    (hN' : N' = W * (Nd * K - ((k : ℚ⟦X⟧) + 1) * N * Kd)) : K ^ (k + 3) * T' = N' := by
  rw [hN']
  linear_combination K ^ 2 * dh - (((k : ℚ⟦X⟧) + 1) * Kd * K ^ (k + 1) * T - K * Nd) * hth
    - ((k : ℚ⟦X⟧) + 1) * Kd * W * hj

theorem dstep (K N T : ℚ⟦X⟧) (k : ℕ) (hj : K ^ (k + 1) * T = N) (Kl Nl : List ℤ) (w : ℚ⟦X⟧)
    (hK : K = ev w Kl) (hN : N = ev w Nl) :
    K ^ (k + 1) * th T + T * (((k : ℚ⟦X⟧) + 1) * K ^ k * (evd w Kl * th w)) = evd w Nl * th w := by
  have h := congrArg th hj
  rw [Derivation.leibniz, Derivation.leibniz_pow, hN, th_ev, hK, th_ev, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, nsmul_eq_mul] at h
  rw [hK]
  push_cast at h
  linear_combination h


theorem coeff_succ_mul (a b : ℕ → ℚ) (ha : a 0 = 0) (m : ℕ) :
    coeff (m + 1) (PowerSeries.mk a * PowerSeries.mk b) = ∑ j ∈ range (m + 1), a (j + 1) * b (m - j) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ']
  simp [ha]

theorem top_zero (a b : ℕ → ℚ) (hb : b 0 = 0) (m : ℕ) :
    ∑ j ∈ range (m + 1), a (j + 1) * b (m - j) = ∑ j ∈ range m, a (j + 1) * b (m - j) := by
  rw [sum_range_succ, Nat.sub_self, hb, mul_zero, add_zero]

section series
variable (NF NB EF EB : ℕ → ℚ) (f0 : NF 0 = 1) (b0 : NB 0 = 0) (e0 : EF 0 = 0) (g0 : EB 0 = 0)
  (fs : ∀ m, NF (m + 1) = NF m + ∑ j ∈ range (m + 1), NB (j + 1) * NF (m - j))
  (bs : ∀ m, NB (m + 1) = NF m + ∑ j ∈ range m, NB (j + 1) * NB (m - j))
  (es : ∀ m, EF (m + 1) = EF m + ∑ j ∈ range (m + 1),
    (NB (j + 1) * NF (m - j) + EB (j + 1) * NF (m - j) + NB (j + 1) * EF (m - j)))
  (gs : ∀ m, EB (m + 1) = EF m + ∑ j ∈ range m,
    (NB (j + 1) * NB (m - j) + EB (j + 1) * NB (m - j) + NB (j + 1) * EB (m - j)))
include f0 b0 fs in
theorem E1 : PowerSeries.mk NF = 1 + X * PowerSeries.mk NF + PowerSeries.mk NB * PowerSeries.mk NF := by
  refine PowerSeries.ext (fun m => ?_)
  rcases m with _ | m
  · simp [f0, b0]
  · rw [map_add, map_add, coeff_succ_X_mul, coeff_succ_mul _ _ b0, PowerSeries.coeff_mk, PowerSeries.coeff_mk, fs]
    simp

include b0 bs in
theorem E2 : PowerSeries.mk NB = X * PowerSeries.mk NF + PowerSeries.mk NB * PowerSeries.mk NB := by
  refine PowerSeries.ext (fun m => ?_)
  rcases m with _ | m
  · simp [b0]
  · rw [map_add, coeff_succ_X_mul, coeff_succ_mul _ _ b0, PowerSeries.coeff_mk, PowerSeries.coeff_mk, bs, top_zero _ _ b0]

include b0 e0 g0 es in
theorem E3 : PowerSeries.mk EF = X * PowerSeries.mk EF + PowerSeries.mk NB * PowerSeries.mk NF + PowerSeries.mk EB * PowerSeries.mk NF + PowerSeries.mk NB * PowerSeries.mk EF := by
  refine PowerSeries.ext (fun m => ?_)
  rcases m with _ | m
  · simp [b0, e0, g0]
  · rw [map_add, map_add, map_add, coeff_succ_X_mul, coeff_succ_mul _ _ b0, coeff_succ_mul _ _ g0,
      coeff_succ_mul _ _ b0, PowerSeries.coeff_mk, PowerSeries.coeff_mk, es, sum_add_distrib, sum_add_distrib]
    ring

include b0 g0 gs in
theorem E4 : PowerSeries.mk EB = X * PowerSeries.mk EF + PowerSeries.mk NB * PowerSeries.mk NB + PowerSeries.mk EB * PowerSeries.mk NB + PowerSeries.mk NB * PowerSeries.mk EB := by
  refine PowerSeries.ext (fun m => ?_)
  rcases m with _ | m
  · simp [b0, g0]
  · rw [map_add, map_add, map_add, coeff_succ_X_mul, coeff_succ_mul _ _ b0, coeff_succ_mul _ _ g0,
      coeff_succ_mul _ _ b0, PowerSeries.coeff_mk, PowerSeries.coeff_mk, gs, top_zero _ _ b0, top_zero _ _ b0, top_zero _ _ g0,
      sum_add_distrib, sum_add_distrib]
    ring

end series


theorem cancel (G a b : ℚ⟦X⟧) (hG : constantCoeff G ≠ 0) (h : G * a = G * b) : a = b :=
  mul_left_cancel₀ (fun e => hG (by rw [e, map_zero])) h

def Kl : List ℤ := [1, -3, -1, 1]
def N0l : List ℤ := [0, 1, -3, -2, 7, -3]
def N1l : List ℤ := [0, 1, -6, 2, 51, -87, -50, 200, -123, -10, 28, -6]
def N2l : List ℤ := [0, 1, -6, -9, 185, -532, -39, 2760, -4200, -999, 7886, -6947, 1125, 1366, -577, -84, 82, -12]
def N3l : List ℤ := [0, 1, 0, -74, 625, -1946, -336, 19546, -49054, 8940, 165102, -286182, 61244, 354630, -470710, 228086, -4294, -30929, -30, 7400, -1817, -392, 214, -24]
def N4l : List ℤ := [0, 1, 18, -211, 1557, -4483, -9503, 119105, -356683, 148024, 1865055, -5054470, 3032900, 9949310, -23384970, 15798150, 12614998, -33551211, 29436652, -13438019, 3343321, -918571, 630929, -235967, -9387, 28946, -4549, -1420, 526, -48]

theorem alg0 (v w v1 w1 : ℚ⟦X⟧) (hw0 : constantCoeff w = 0)
    (E1 : v = 1 + X * v + w * v) (E2 : w = X * v + w * w)
    (E3 : v1 = X * v1 + w * v + w1 * v + w * v1) (E4 : w1 = X * v1 + w * w + w1 * w + w * w1) :
    th w * ev w Kl = w * (1 - w) * (1 + w - w ^ 2) ∧
    X * (1 + w - w ^ 2) = w * (1 - w) ^ 2 ∧
    ev w Kl * (X * (v + th v - v1)) = ev w N0l := by
  have hv : (1 - w) * v = 1 + w - w ^ 2 := by linear_combination E1 - E2
  have hz : X * (1 + w - w ^ 2) = w * (1 - w) ^ 2 := by linear_combination (-X) * hv - (1 - w) * E2
  have hc1 : constantCoeff (1 - w) ≠ 0 := by simp [hw0]
  have hs : th w * ev w Kl = w * (1 - w) * (1 + w - w ^ 2) := by
    have hz' : X * ev w [1, 1, -1] = ev w [0, 1, -2, 1] := by
      simp only [ev]; push_cast; linear_combination hz
    have dz := congrArg th hz'
    rw [Derivation.leibniz, th_ev, th_ev, th_X, smul_eq_mul, smul_eq_mul] at dz
    simp only [ev, evd] at dz
    push_cast at dz
    apply cancel (1 - w) _ _ hc1
    simp only [Kl, ev]
    push_cast
    linear_combination (-(1 + w - w ^ 2)) * dz + ((1 - 2 * w) * th w + (1 + w - w ^ 2)) * hz
  refine ⟨hs, hz, ?_⟩
  have hR2 : (1 - w) ^ 2 * ev w Kl * th v = w * (1 - w) * (1 + w - w ^ 2) * ((1 + w - w ^ 2) + (1 - w) * (1 - 2 * w)) := by
    have hv' : ev w [1, -1] * v = ev w [1, 1, -1] := by simp only [ev]; push_cast; linear_combination hv
    have dv := congrArg th hv'
    rw [Derivation.leibniz, th_ev, th_ev, smul_eq_mul, smul_eq_mul] at dv
    simp only [ev, evd] at dv
    push_cast at dv
    linear_combination (1 - w) * ev w Kl * dv + ((1 - w) * v + (1 - w) * (1 - 2 * w)) * hs
      + w * (1 - w) * (1 + w - w ^ 2) * hv
  have hv1 : (1 - w) ^ 2 * ev w Kl * v1 = w * (1 - w) * (1 + w - w ^ 2) ^ 2 := by
    simp only [Kl, ev]
    push_cast
    linear_combination (1 + w - w ^ 2) * (1 - w) * ((1 - 2 * w) * E3 + v * E4)
      + (v1 * (1 - 2 * w) * (1 - w) + v1 * (1 - w) * v) * hz + (v1 * (w * (1 - w) ^ 2) + w * (1 - w) * (1 + w - w ^ 2)) * hv
  have hc2 : constantCoeff ((1 + w - w ^ 2) * (1 - w) ^ 2) ≠ 0 := by simp [hw0]
  apply cancel _ _ _ hc2
  have : ev w N0l = w * (1 - w) * (1 - 3 * w) * (1 + w - w ^ 2) := by simp only [N0l, ev]; push_cast; ring
  have hK : ev w Kl = 1 - 3 * w - w ^ 2 + w ^ 3 := by simp only [Kl, ev]; push_cast; ring
  rw [this]
  rw [hK] at hR2 hv1 ⊢
  linear_combination (1 - w) ^ 2 * (1 - 3 * w - w ^ 2 + w ^ 3) * (v + th v - v1) * hz
    + (w * (1 - w) ^ 2) * (1 - w) * (1 - 3 * w - w ^ 2 + w ^ 3) * hv
    + (w * (1 - w) ^ 2) * hR2 - (w * (1 - w) ^ 2) * hv1


theorem alg (v w v1 w1 : ℚ⟦X⟧) (hw0 : constantCoeff w = 0)
    (E1 : v = 1 + X * v + w * v) (E2 : w = X * v + w * w)
    (E3 : v1 = X * v1 + w * v + w1 * v + w * v1) (E4 : w1 = X * v1 + w * w + w1 * w + w * w1) :
    let A := X * (v + th v - v1)
    X ^ 0 * ((218062510764 : ℚ⟦X⟧) * th^[0] A) + X ^ 0 * (((-702257434826) : ℚ⟦X⟧) * th^[1] A) + X ^ 0 * ((564510308502 : ℚ⟦X⟧) * th^[2] A) + X ^ 0 * (((-48666543184) : ℚ⟦X⟧) * th^[3] A) + X ^ 0 * (((-31648841256) : ℚ⟦X⟧) * th^[4] A) + X ^ 1 * ((3989556542428 : ℚ⟦X⟧) * th^[0] A) + X ^ 1 * (((-8523233559194) : ℚ⟦X⟧) * th^[1] A) + X ^ 1 * ((1061713821182 : ℚ⟦X⟧) * th^[2] A) + X ^ 1 * ((1393111202216 : ℚ⟦X⟧) * th^[3] A) + X ^ 1 * (((-31648841256) : ℚ⟦X⟧) * th^[4] A) + X ^ 2 * (((-27313064741572) : ℚ⟦X⟧) * th^[0] A) + X ^ 2 * ((73459746233614 : ℚ⟦X⟧) * th^[1] A) + X ^ 2 * (((-53321050893242) : ℚ⟦X⟧) * th^[2] A) + X ^ 2 * ((7575034447856 : ℚ⟦X⟧) * th^[3] A) + X ^ 2 * ((2342014252944 : ℚ⟦X⟧) * th^[4] A) + X ^ 3 * ((10683947115258 : ℚ⟦X⟧) * th^[0] A) + X ^ 3 * (((-350613647581) : ℚ⟦X⟧) * th^[1] A) + X ^ 3 * (((-7547667059394) : ℚ⟦X⟧) * th^[2] A) + X ^ 3 * ((3276307174639 : ℚ⟦X⟧) * th^[3] A) + X ^ 3 * ((530118091038 : ℚ⟦X⟧) * th^[4] A) + X ^ 4 * ((13119389305050 : ℚ⟦X⟧) * th^[0] A) + X ^ 4 * ((14454804073575 : ℚ⟦X⟧) * th^[1] A) + X ^ 4 * (((-1900041013740) : ℚ⟦X⟧) * th^[2] A) + X ^ 4 * (((-3591505246395) : ℚ⟦X⟧) * th^[3] A) + X ^ 4 * (((-356049464130) : ℚ⟦X⟧) * th^[4] A) = ((-1582875625968) : ℚ⟦X⟧) * X ^ 2 := by
  intro A
  obtain ⟨hs0, hz, h00⟩ := alg0 v w v1 w1 hw0 E1 E2 E3 E4
  obtain ⟨W, hW⟩ : ∃ W : ℚ⟦X⟧, W = w * (1 - w) * (1 + w - w ^ 2) := ⟨_, rfl⟩
  have hs : th w * ev w Kl = W := by rw [hW]; exact hs0
  have h0 : ev w Kl ^ (0 + 1) * th^[0] A = ev w N0l := by simpa using h00
  have h1 : ev w Kl ^ (0 + 3) * th (th^[0] A) = ev w N1l := by
    refine step (ev w Kl) (evd w Kl) (ev w N0l) (evd w N0l) (ev w N1l) (th w) W (th^[0] A)
      (th (th^[0] A)) 0 h0 (dstep _ _ _ 0 h0 Kl N0l w rfl rfl) hs ?_
    rw [hW]; simp only [ Kl, N0l, N1l, ev, evd]; push_cast; ring
  have h2 : ev w Kl ^ (2 + 3) * th (th^[1] A) = ev w N2l := by
    refine step (ev w Kl) (evd w Kl) (ev w N1l) (evd w N1l) (ev w N2l) (th w) W (th^[1] A)
      (th (th^[1] A)) 2 h1 (dstep _ _ _ 2 h1 Kl N1l w rfl rfl) hs ?_
    rw [hW]; simp only [ Kl, N1l, N2l, ev, evd]; push_cast; ring
  have h3 : ev w Kl ^ (4 + 3) * th (th^[2] A) = ev w N3l := by
    refine step (ev w Kl) (evd w Kl) (ev w N2l) (evd w N2l) (ev w N3l) (th w) W (th^[2] A)
      (th (th^[2] A)) 4 h2 (dstep _ _ _ 4 h2 Kl N2l w rfl rfl) hs ?_
    rw [hW]; simp only [ Kl, N2l, N3l, ev, evd]; push_cast; ring
  have h4 : ev w Kl ^ (6 + 3) * th (th^[3] A) = ev w N4l := by
    refine step (ev w Kl) (evd w Kl) (ev w N3l) (evd w N3l) (ev w N4l) (th w) W (th^[3] A)
      (th (th^[3] A)) 6 h3 (dstep _ _ _ 6 h3 Kl N3l w rfl rfl) hs ?_
    rw [hW]; simp only [ Kl, N3l, N4l, ev, evd]; push_cast; ring

  obtain ⟨KK, hKK⟩ : ∃ x : ℚ⟦X⟧, x = ev w Kl := ⟨_, rfl⟩
  obtain ⟨qq, hqq⟩ : ∃ x : ℚ⟦X⟧, x = 1 + w - w ^ 2 := ⟨_, rfl⟩
  obtain ⟨rr, hrr⟩ : ∃ x : ℚ⟦X⟧, x = w * (1 - w) ^ 2 := ⟨_, rfl⟩
  obtain ⟨NN0, hN0⟩ : ∃ x : ℚ⟦X⟧, x = ev w N0l := ⟨_, rfl⟩
  obtain ⟨NN1, hN1⟩ : ∃ x : ℚ⟦X⟧, x = ev w N1l := ⟨_, rfl⟩
  obtain ⟨NN2, hN2⟩ : ∃ x : ℚ⟦X⟧, x = ev w N2l := ⟨_, rfl⟩
  obtain ⟨NN3, hN3⟩ : ∃ x : ℚ⟦X⟧, x = ev w N3l := ⟨_, rfl⟩
  obtain ⟨NN4, hN4⟩ : ∃ x : ℚ⟦X⟧, x = ev w N4l := ⟨_, rfl⟩
  have hz' : X * qq = rr := by rw [hqq, hrr]; exact hz
  have e0 : KK ^ 9 * th^[0] A = KK ^ 8 * NN0 := by
    rw [hKK, hN0, ← h0]; ring
  have e1 : KK ^ 9 * th^[1] A = KK ^ 6 * NN1 := by
    rw [hKK, hN1, ← h1]; simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]; ring
  have e2 : KK ^ 9 * th^[2] A = KK ^ 4 * NN2 := by
    rw [hKK, hN2, ← h2]; simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]; ring
  have e3 : KK ^ 9 * th^[3] A = KK ^ 2 * NN3 := by
    rw [hKK, hN3, ← h3]; simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]; ring
  have e4 : KK ^ 9 * th^[4] A = KK ^ 0 * NN4 := by
    rw [hKK, hN4, ← h4]; simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]; ring
  have x0 : X ^ 0 * qq ^ 4 = rr ^ 0 * qq ^ 4 := by ring
  have x1 : X ^ 1 * qq ^ 4 = rr ^ 1 * qq ^ 3 := by linear_combination qq ^ 3 * hz'
  have x2 : X ^ 2 * qq ^ 4 = rr ^ 2 * qq ^ 2 := by linear_combination qq ^ 2 * (X * qq + rr) * hz'
  have x3 : X ^ 3 * qq ^ 4 = rr ^ 3 * qq ^ 1 := by
    linear_combination qq * ((X * qq) ^ 2 + X * qq * rr + rr ^ 2) * hz'
  have x4 : X ^ 4 * qq ^ 4 = rr ^ 4 * qq ^ 0 := by
    linear_combination ((X * qq) ^ 3 + (X * qq) ^ 2 * rr + X * qq * rr ^ 2 + rr ^ 3) * hz'
  have hPi : (218062510764 : ℚ⟦X⟧) * rr ^ 0 * qq ^ 4 * KK ^ 8 * NN0 + ((-702257434826) : ℚ⟦X⟧) * rr ^ 0 * qq ^ 4 * KK ^ 6 * NN1 + (564510308502 : ℚ⟦X⟧) * rr ^ 0 * qq ^ 4 * KK ^ 4 * NN2 + ((-48666543184) : ℚ⟦X⟧) * rr ^ 0 * qq ^ 4 * KK ^ 2 * NN3 + ((-31648841256) : ℚ⟦X⟧) * rr ^ 0 * qq ^ 4 * KK ^ 0 * NN4 + (3989556542428 : ℚ⟦X⟧) * rr ^ 1 * qq ^ 3 * KK ^ 8 * NN0 + ((-8523233559194) : ℚ⟦X⟧) * rr ^ 1 * qq ^ 3 * KK ^ 6 * NN1 + (1061713821182 : ℚ⟦X⟧) * rr ^ 1 * qq ^ 3 * KK ^ 4 * NN2 + (1393111202216 : ℚ⟦X⟧) * rr ^ 1 * qq ^ 3 * KK ^ 2 * NN3 + ((-31648841256) : ℚ⟦X⟧) * rr ^ 1 * qq ^ 3 * KK ^ 0 * NN4 + ((-27313064741572) : ℚ⟦X⟧) * rr ^ 2 * qq ^ 2 * KK ^ 8 * NN0 + (73459746233614 : ℚ⟦X⟧) * rr ^ 2 * qq ^ 2 * KK ^ 6 * NN1 + ((-53321050893242) : ℚ⟦X⟧) * rr ^ 2 * qq ^ 2 * KK ^ 4 * NN2 + (7575034447856 : ℚ⟦X⟧) * rr ^ 2 * qq ^ 2 * KK ^ 2 * NN3 + (2342014252944 : ℚ⟦X⟧) * rr ^ 2 * qq ^ 2 * KK ^ 0 * NN4 + (10683947115258 : ℚ⟦X⟧) * rr ^ 3 * qq ^ 1 * KK ^ 8 * NN0 + ((-350613647581) : ℚ⟦X⟧) * rr ^ 3 * qq ^ 1 * KK ^ 6 * NN1 + ((-7547667059394) : ℚ⟦X⟧) * rr ^ 3 * qq ^ 1 * KK ^ 4 * NN2 + (3276307174639 : ℚ⟦X⟧) * rr ^ 3 * qq ^ 1 * KK ^ 2 * NN3 + (530118091038 : ℚ⟦X⟧) * rr ^ 3 * qq ^ 1 * KK ^ 0 * NN4 + (13119389305050 : ℚ⟦X⟧) * rr ^ 4 * qq ^ 0 * KK ^ 8 * NN0 + (14454804073575 : ℚ⟦X⟧) * rr ^ 4 * qq ^ 0 * KK ^ 6 * NN1 + ((-1900041013740) : ℚ⟦X⟧) * rr ^ 4 * qq ^ 0 * KK ^ 4 * NN2 + ((-3591505246395) : ℚ⟦X⟧) * rr ^ 4 * qq ^ 0 * KK ^ 2 * NN3 + ((-356049464130) : ℚ⟦X⟧) * rr ^ 4 * qq ^ 0 * KK ^ 0 * NN4 + (1582875625968 : ℚ⟦X⟧) * rr ^ 2 * qq ^ 2 * KK ^ 9 = 0 := by
    rw [hKK, hqq, hrr, hN0, hN1, hN2, hN3, hN4]
    simp only [Kl, N0l, N1l, N2l, N3l, N4l, ev]
    push_cast
    ring
  have hG : constantCoeff (qq ^ 4 * KK ^ 9) ≠ 0 := by
    rw [hqq, hKK]; simp [Kl, ev, hw0]
  apply cancel (qq ^ 4 * KK ^ 9) _ _ hG
  linear_combination (218062510764 : ℚ⟦X⟧) * X ^ 0 * qq ^ 4 * e0 + ((-702257434826) : ℚ⟦X⟧) * X ^ 0 * qq ^ 4 * e1 + (564510308502 : ℚ⟦X⟧) * X ^ 0 * qq ^ 4 * e2 + ((-48666543184) : ℚ⟦X⟧) * X ^ 0 * qq ^ 4 * e3 + ((-31648841256) : ℚ⟦X⟧) * X ^ 0 * qq ^ 4 * e4 + (3989556542428 : ℚ⟦X⟧) * X ^ 1 * qq ^ 4 * e0 + ((-8523233559194) : ℚ⟦X⟧) * X ^ 1 * qq ^ 4 * e1 + (1061713821182 : ℚ⟦X⟧) * X ^ 1 * qq ^ 4 * e2 + (1393111202216 : ℚ⟦X⟧) * X ^ 1 * qq ^ 4 * e3 + ((-31648841256) : ℚ⟦X⟧) * X ^ 1 * qq ^ 4 * e4 + ((-27313064741572) : ℚ⟦X⟧) * X ^ 2 * qq ^ 4 * e0 + (73459746233614 : ℚ⟦X⟧) * X ^ 2 * qq ^ 4 * e1 + ((-53321050893242) : ℚ⟦X⟧) * X ^ 2 * qq ^ 4 * e2 + (7575034447856 : ℚ⟦X⟧) * X ^ 2 * qq ^ 4 * e3 + (2342014252944 : ℚ⟦X⟧) * X ^ 2 * qq ^ 4 * e4 + (10683947115258 : ℚ⟦X⟧) * X ^ 3 * qq ^ 4 * e0 + ((-350613647581) : ℚ⟦X⟧) * X ^ 3 * qq ^ 4 * e1 + ((-7547667059394) : ℚ⟦X⟧) * X ^ 3 * qq ^ 4 * e2 + (3276307174639 : ℚ⟦X⟧) * X ^ 3 * qq ^ 4 * e3 + (530118091038 : ℚ⟦X⟧) * X ^ 3 * qq ^ 4 * e4 + (13119389305050 : ℚ⟦X⟧) * X ^ 4 * qq ^ 4 * e0 + (14454804073575 : ℚ⟦X⟧) * X ^ 4 * qq ^ 4 * e1 + ((-1900041013740) : ℚ⟦X⟧) * X ^ 4 * qq ^ 4 * e2 + ((-3591505246395) : ℚ⟦X⟧) * X ^ 4 * qq ^ 4 * e3 + ((-356049464130) : ℚ⟦X⟧) * X ^ 4 * qq ^ 4 * e4 + (218062510764 : ℚ⟦X⟧) * KK ^ 8 * NN0 * x0 + ((-702257434826) : ℚ⟦X⟧) * KK ^ 6 * NN1 * x0 + (564510308502 : ℚ⟦X⟧) * KK ^ 4 * NN2 * x0 + ((-48666543184) : ℚ⟦X⟧) * KK ^ 2 * NN3 * x0 + ((-31648841256) : ℚ⟦X⟧) * KK ^ 0 * NN4 * x0 + (3989556542428 : ℚ⟦X⟧) * KK ^ 8 * NN0 * x1 + ((-8523233559194) : ℚ⟦X⟧) * KK ^ 6 * NN1 * x1 + (1061713821182 : ℚ⟦X⟧) * KK ^ 4 * NN2 * x1 + (1393111202216 : ℚ⟦X⟧) * KK ^ 2 * NN3 * x1 + ((-31648841256) : ℚ⟦X⟧) * KK ^ 0 * NN4 * x1 + ((-27313064741572) : ℚ⟦X⟧) * KK ^ 8 * NN0 * x2 + (73459746233614 : ℚ⟦X⟧) * KK ^ 6 * NN1 * x2 + ((-53321050893242) : ℚ⟦X⟧) * KK ^ 4 * NN2 * x2 + (7575034447856 : ℚ⟦X⟧) * KK ^ 2 * NN3 * x2 + (2342014252944 : ℚ⟦X⟧) * KK ^ 0 * NN4 * x2 + (10683947115258 : ℚ⟦X⟧) * KK ^ 8 * NN0 * x3 + ((-350613647581) : ℚ⟦X⟧) * KK ^ 6 * NN1 * x3 + ((-7547667059394) : ℚ⟦X⟧) * KK ^ 4 * NN2 * x3 + (3276307174639 : ℚ⟦X⟧) * KK ^ 2 * NN3 * x3 + (530118091038 : ℚ⟦X⟧) * KK ^ 0 * NN4 * x3 + (13119389305050 : ℚ⟦X⟧) * KK ^ 8 * NN0 * x4 + (14454804073575 : ℚ⟦X⟧) * KK ^ 6 * NN1 * x4 + ((-1900041013740) : ℚ⟦X⟧) * KK ^ 4 * NN2 * x4 + ((-3591505246395) : ℚ⟦X⟧) * KK ^ 2 * NN3 * x4 + ((-356049464130) : ℚ⟦X⟧) * KK ^ 0 * NN4 * x4 + (1582875625968 : ℚ⟦X⟧) * KK ^ 9 * x2 + hPi

theorem cnum (k : ℕ) [k.AtLeastTwo] (f : ℚ⟦X⟧) (n : ℕ) :
    coeff n ((OfNat.ofNat k : ℚ⟦X⟧) * f) = (OfNat.ofNat k : ℚ) * coeff n f := by
  rw [← map_ofNat (C (R := ℚ)) k, coeff_C_mul]

theorem cXi (i n : ℕ) (hi : i ≤ n) (f : ℚ⟦X⟧) : coeff n (X ^ i * f) = coeff (n - i) f := by
  rw [coeff_X_pow_mul', if_pos hi]

theorem extract (A : ℚ⟦X⟧) (n : ℕ) (hn : 5 ≤ n)
    (h : X ^ 0 * ((218062510764 : ℚ⟦X⟧) * th^[0] A) + X ^ 0 * (((-702257434826) : ℚ⟦X⟧) * th^[1] A) + X ^ 0 * ((564510308502 : ℚ⟦X⟧) * th^[2] A) + X ^ 0 * (((-48666543184) : ℚ⟦X⟧) * th^[3] A) + X ^ 0 * (((-31648841256) : ℚ⟦X⟧) * th^[4] A) + X ^ 1 * ((3989556542428 : ℚ⟦X⟧) * th^[0] A) + X ^ 1 * (((-8523233559194) : ℚ⟦X⟧) * th^[1] A) + X ^ 1 * ((1061713821182 : ℚ⟦X⟧) * th^[2] A) + X ^ 1 * ((1393111202216 : ℚ⟦X⟧) * th^[3] A) + X ^ 1 * (((-31648841256) : ℚ⟦X⟧) * th^[4] A) + X ^ 2 * (((-27313064741572) : ℚ⟦X⟧) * th^[0] A) + X ^ 2 * ((73459746233614 : ℚ⟦X⟧) * th^[1] A) + X ^ 2 * (((-53321050893242) : ℚ⟦X⟧) * th^[2] A) + X ^ 2 * ((7575034447856 : ℚ⟦X⟧) * th^[3] A) + X ^ 2 * ((2342014252944 : ℚ⟦X⟧) * th^[4] A) + X ^ 3 * ((10683947115258 : ℚ⟦X⟧) * th^[0] A) + X ^ 3 * (((-350613647581) : ℚ⟦X⟧) * th^[1] A) + X ^ 3 * (((-7547667059394) : ℚ⟦X⟧) * th^[2] A) + X ^ 3 * ((3276307174639 : ℚ⟦X⟧) * th^[3] A) + X ^ 3 * ((530118091038 : ℚ⟦X⟧) * th^[4] A) + X ^ 4 * ((13119389305050 : ℚ⟦X⟧) * th^[0] A) + X ^ 4 * ((14454804073575 : ℚ⟦X⟧) * th^[1] A) + X ^ 4 * (((-1900041013740) : ℚ⟦X⟧) * th^[2] A) + X ^ 4 * (((-3591505246395) : ℚ⟦X⟧) * th^[3] A) + X ^ 4 * (((-356049464130) : ℚ⟦X⟧) * th^[4] A) =
      ((-1582875625968) : ℚ⟦X⟧) * X ^ 2) :
    (218062510764 : ℚ) * (((n - 0 : ℕ) : ℚ) ^ 0 * coeff (n - 0) A) + ((-702257434826) : ℚ) * (((n - 0 : ℕ) : ℚ) ^ 1 * coeff (n - 0) A) + (564510308502 : ℚ) * (((n - 0 : ℕ) : ℚ) ^ 2 * coeff (n - 0) A) + ((-48666543184) : ℚ) * (((n - 0 : ℕ) : ℚ) ^ 3 * coeff (n - 0) A) + ((-31648841256) : ℚ) * (((n - 0 : ℕ) : ℚ) ^ 4 * coeff (n - 0) A) + (3989556542428 : ℚ) * (((n - 1 : ℕ) : ℚ) ^ 0 * coeff (n - 1) A) + ((-8523233559194) : ℚ) * (((n - 1 : ℕ) : ℚ) ^ 1 * coeff (n - 1) A) + (1061713821182 : ℚ) * (((n - 1 : ℕ) : ℚ) ^ 2 * coeff (n - 1) A) + (1393111202216 : ℚ) * (((n - 1 : ℕ) : ℚ) ^ 3 * coeff (n - 1) A) + ((-31648841256) : ℚ) * (((n - 1 : ℕ) : ℚ) ^ 4 * coeff (n - 1) A) + ((-27313064741572) : ℚ) * (((n - 2 : ℕ) : ℚ) ^ 0 * coeff (n - 2) A) + (73459746233614 : ℚ) * (((n - 2 : ℕ) : ℚ) ^ 1 * coeff (n - 2) A) + ((-53321050893242) : ℚ) * (((n - 2 : ℕ) : ℚ) ^ 2 * coeff (n - 2) A) + (7575034447856 : ℚ) * (((n - 2 : ℕ) : ℚ) ^ 3 * coeff (n - 2) A) + (2342014252944 : ℚ) * (((n - 2 : ℕ) : ℚ) ^ 4 * coeff (n - 2) A) + (10683947115258 : ℚ) * (((n - 3 : ℕ) : ℚ) ^ 0 * coeff (n - 3) A) + ((-350613647581) : ℚ) * (((n - 3 : ℕ) : ℚ) ^ 1 * coeff (n - 3) A) + ((-7547667059394) : ℚ) * (((n - 3 : ℕ) : ℚ) ^ 2 * coeff (n - 3) A) + (3276307174639 : ℚ) * (((n - 3 : ℕ) : ℚ) ^ 3 * coeff (n - 3) A) + (530118091038 : ℚ) * (((n - 3 : ℕ) : ℚ) ^ 4 * coeff (n - 3) A) + (13119389305050 : ℚ) * (((n - 4 : ℕ) : ℚ) ^ 0 * coeff (n - 4) A) + (14454804073575 : ℚ) * (((n - 4 : ℕ) : ℚ) ^ 1 * coeff (n - 4) A) + ((-1900041013740) : ℚ) * (((n - 4 : ℕ) : ℚ) ^ 2 * coeff (n - 4) A) + ((-3591505246395) : ℚ) * (((n - 4 : ℕ) : ℚ) ^ 3 * coeff (n - 4) A) + ((-356049464130) : ℚ) * (((n - 4 : ℕ) : ℚ) ^ 4 * coeff (n - 4) A) = 0 := by
  have hC : X ^ 0 * (C (218062510764 : ℚ) * th^[0] A) + X ^ 0 * (C (-702257434826 : ℚ) * th^[1] A) + X ^ 0 * (C (564510308502 : ℚ) * th^[2] A) + X ^ 0 * (C (-48666543184 : ℚ) * th^[3] A) + X ^ 0 * (C (-31648841256 : ℚ) * th^[4] A) + X ^ 1 * (C (3989556542428 : ℚ) * th^[0] A) + X ^ 1 * (C (-8523233559194 : ℚ) * th^[1] A) + X ^ 1 * (C (1061713821182 : ℚ) * th^[2] A) + X ^ 1 * (C (1393111202216 : ℚ) * th^[3] A) + X ^ 1 * (C (-31648841256 : ℚ) * th^[4] A) + X ^ 2 * (C (-27313064741572 : ℚ) * th^[0] A) + X ^ 2 * (C (73459746233614 : ℚ) * th^[1] A) + X ^ 2 * (C (-53321050893242 : ℚ) * th^[2] A) + X ^ 2 * (C (7575034447856 : ℚ) * th^[3] A) + X ^ 2 * (C (2342014252944 : ℚ) * th^[4] A) + X ^ 3 * (C (10683947115258 : ℚ) * th^[0] A) + X ^ 3 * (C (-350613647581 : ℚ) * th^[1] A) + X ^ 3 * (C (-7547667059394 : ℚ) * th^[2] A) + X ^ 3 * (C (3276307174639 : ℚ) * th^[3] A) + X ^ 3 * (C (530118091038 : ℚ) * th^[4] A) + X ^ 4 * (C (13119389305050 : ℚ) * th^[0] A) + X ^ 4 * (C (14454804073575 : ℚ) * th^[1] A) + X ^ 4 * (C (-1900041013740 : ℚ) * th^[2] A) + X ^ 4 * (C (-3591505246395 : ℚ) * th^[3] A) + X ^ 4 * (C (-356049464130 : ℚ) * th^[4] A) = C ((-1582875625968) : ℚ) * X ^ 2 := by
    simpa only [map_neg, map_ofNat] using h
  have h2 := congrArg (coeff n) hC
  have hn2 : n ≠ 2 := by omega
  simp only [map_add, cXi 0 n (by omega), cXi 1 n (by omega), cXi 2 n (by omega), cXi 3 n (by omega),
    cXi 4 n (by omega), coeff_C_mul, coeff_th_iter, coeff_X_pow, if_neg hn2, mul_zero] at h2
  linear_combination h2

end NCA

namespace Par


/-! ### The formula, reindexed by the number of edges -/

/-- The term of the formula with k = n - j components (j edges): (n - j) C(n, j+1) C(n+2j, j) / (n + 2j). -/
def U (n j : ℕ) : ℚ := ((n : ℚ) - j) * (n.choose (j + 1) : ℚ) * ((n + 2 * j).choose j : ℚ) / ((n : ℚ) + 2 * j)

lemma U_eq_zero {n j : ℕ} (h : n ≤ j) : U n j = 0 := by
  rw [U, Nat.choose_eq_zero_of_lt (by omega : n < j + 1)]
  simp

/-- The term of the entry's formula at k = i + 1 components and n = i + 1 + j points. -/
lemma term_eq (i j : ℕ) :
    ((i + 1 : ℕ) : ℚ) * ((i + 1 + j).choose (i + 1 - 1) : ℚ) * ((3 * (i + 1 + j) - 2 * (i + 1) - 1).choose j : ℚ) /
      (2 * ((i + 1 + j : ℕ) : ℚ) - ((i + 1 : ℕ) : ℚ)) = U (i + 1 + j) j := by
  have hs : (i + 1 + j).choose (i + 1 - 1) = (i + 1 + j).choose (j + 1) := by
    rw [show i + 1 - 1 = i by omega]
    exact Nat.choose_symm_of_eq_add (by ring)
  have hc : ((i + 3 * j).choose j : ℚ) * ((i + 3 * j + 1 : ℕ) : ℚ) =
      ((i + 3 * j + 1).choose j : ℚ) * ((i + 2 * j + 1 : ℕ) : ℚ) := by
    have e := Nat.choose_mul_succ_eq (i + 3 * j) j
    rw [show i + 3 * j + 1 - j = i + 2 * j + 1 by omega] at e
    exact_mod_cast e
  rw [U, hs, show 3 * (i + 1 + j) - 2 * (i + 1) - 1 = i + 3 * j by omega,
    show i + 1 + j + 2 * j = i + 3 * j + 1 by ring,
    show (2 * ((i + 1 + j : ℕ) : ℚ) - ((i + 1 : ℕ) : ℚ)) = ((i + 2 * j + 1 : ℕ) : ℚ) by push_cast; ring,
    show (((i + 1 + j : ℕ) : ℚ) - (j : ℚ)) = ((i + 1 : ℕ) : ℚ) by push_cast; ring,
    show (((i + 1 + j : ℕ) : ℚ) + 2 * (j : ℚ)) = ((i + 3 * j + 1 : ℕ) : ℚ) by push_cast; ring,
    div_eq_div_iff (by positivity) (by positivity)]
  linear_combination ((i + 1 : ℕ) : ℚ) * ((i + 1 + j).choose (j + 1) : ℚ) * hc

/-- The entry's formula as a sum over the number of edges. -/
theorem a_eq_sum (n : ℕ) : a n = ∑ j ∈ Finset.range n, U n j := by
  rw [a]
  refine Finset.sum_nbij' (fun k => n - k) (fun j => n - j) (fun k hk => ?_) (fun j hj => ?_) (fun k hk => ?_)
    (fun j hj => ?_) (fun k hk => ?_)
  · rw [Finset.mem_Icc] at hk
    rw [Finset.mem_range]
    omega
  · rw [Finset.mem_range] at hj
    rw [Finset.mem_Icc]
    omega
  · grind
  · grind
  · rw [Finset.mem_Icc] at hk
    obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j, n = i + 1 + j := ⟨n - (i + 1), by omega⟩
    rw [show i + 1 + j - (i + 1) = j by omega]
    exact term_eq i j

lemma a_ext (n L : ℕ) (hL : n ≤ L) : a n = ∑ j ∈ Finset.range L, U n j := by
  rw [a_eq_sum]
  refine Finset.sum_subset (Finset.range_subset_range.2 hL) (fun j _ hj => ?_)
  rw [Finset.mem_range, not_lt] at hj
  exact U_eq_zero (by omega)

/-! ### Shift relations -/

/-- C(m, k) (m + 1) = C(m + 1, k) (m + 1 - k), for every k. -/
lemma cm (m k : ℕ) : (m.choose k : ℚ) * ((m : ℚ) + 1) = ((m + 1).choose k : ℚ) * ((m : ℚ) + 1 - k) := by
  rcases Nat.lt_or_ge (m + 1) k with h | h
  · rw [Nat.choose_eq_zero_of_lt (by omega : m < k), Nat.choose_eq_zero_of_lt h]
    simp
  · have e : (m.choose k : ℚ) * ((m + 1 : ℕ) : ℚ) = ((m + 1).choose k : ℚ) * ((m + 1 - k : ℕ) : ℚ) := by
      exact_mod_cast Nat.choose_mul_succ_eq m k
    rw [Nat.cast_sub h] at e
    push_cast at e
    linear_combination e

/-- C(m, k + 1) (k + 1) = C(m, k) (m - k), for every k. -/
lemma cs (m k : ℕ) : (m.choose (k + 1) : ℚ) * ((k : ℚ) + 1) = (m.choose k : ℚ) * ((m : ℚ) - k) := by
  rcases Nat.lt_or_ge m k with h | h
  · rw [Nat.choose_eq_zero_of_lt (by omega : m < k + 1), Nat.choose_eq_zero_of_lt h]
    simp
  · have e : (m.choose (k + 1) : ℚ) * ((k + 1 : ℕ) : ℚ) = (m.choose k : ℚ) * ((m - k : ℕ) : ℚ) := by
      exact_mod_cast Nat.choose_succ_right_eq m k
    rw [Nat.cast_sub h] at e
    push_cast at e
    linear_combination e

lemma cX2 (n j : ℕ) : ((n + 2).choose (j + 1) : ℚ) = ((n + 3).choose (j + 1) : ℚ) * ((n : ℚ) + 2 - j) / ((n : ℚ) + 3) := by
  rw [eq_div_iff (by positivity)]
  have e := cm (n + 2) (j + 1)
  rw [show n + 2 + 1 = n + 3 from rfl] at e
  push_cast at e
  linear_combination e

lemma cX1 (n j : ℕ) : ((n + 1).choose (j + 1) : ℚ) = ((n + 2).choose (j + 1) : ℚ) * ((n : ℚ) + 1 - j) / ((n : ℚ) + 2) := by
  rw [eq_div_iff (by positivity)]
  have e := cm (n + 1) (j + 1)
  rw [show n + 1 + 1 = n + 2 from rfl] at e
  push_cast at e
  linear_combination e

lemma cX0 (n j : ℕ) : (n.choose (j + 1) : ℚ) = ((n + 1).choose (j + 1) : ℚ) * ((n : ℚ) - j) / ((n : ℚ) + 1) := by
  rw [eq_div_iff (by positivity)]
  have e := cm n (j + 1)
  push_cast at e
  linear_combination e

lemma cX3 (n j : ℕ) : ((n + 3).choose (j + 2) : ℚ) = ((n + 3).choose (j + 1) : ℚ) * ((n : ℚ) + 2 - j) / ((j : ℚ) + 2) := by
  rw [eq_div_iff (by positivity)]
  have e := cs (n + 3) (j + 1)
  push_cast at e
  linear_combination e

lemma cY1 (n j : ℕ) : ((n + 2 * j + 1).choose j : ℚ) = ((n + 2 * j).choose j : ℚ) * ((n : ℚ) + 2 * j + 1) / ((n : ℚ) + j + 1) := by
  rw [eq_div_iff (by positivity)]
  have e := cm (n + 2 * j) j
  push_cast at e
  linear_combination -e

lemma cY2 (n j : ℕ) :
    ((n + 2 * j + 2).choose j : ℚ) = ((n + 2 * j + 1).choose j : ℚ) * ((n : ℚ) + 2 * j + 2) / ((n : ℚ) + j + 2) := by
  rw [eq_div_iff (by positivity)]
  have e := cm (n + 2 * j + 1) j
  rw [show n + 2 * j + 1 + 1 = n + 2 * j + 2 from rfl] at e
  push_cast at e
  linear_combination -e

lemma cY3 (n j : ℕ) :
    ((n + 2 * j + 3).choose j : ℚ) = ((n + 2 * j + 2).choose j : ℚ) * ((n : ℚ) + 2 * j + 3) / ((n : ℚ) + j + 3) := by
  rw [eq_div_iff (by positivity)]
  have e := cm (n + 2 * j + 2) j
  rw [show n + 2 * j + 2 + 1 = n + 2 * j + 3 from rfl] at e
  push_cast at e
  linear_combination -e

lemma cY4 (n j : ℕ) :
    ((n + 2 * j + 2).choose (j + 1) : ℚ) = ((n + 2 * j + 1).choose j : ℚ) * ((n : ℚ) + 2 * j + 2) / ((j : ℚ) + 1) := by
  rw [eq_div_iff (by positivity)]
  have e : (((n + 2 * j + 1 + 1 : ℕ) : ℚ)) * ((n + 2 * j + 1).choose j : ℚ) =
      ((n + 2 * j + 1 + 1).choose (j + 1) : ℚ) * ((j + 1 : ℕ) : ℚ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq (n + 2 * j + 1) j
  rw [show n + 2 * j + 1 + 1 = n + 2 * j + 2 from rfl] at e
  push_cast at e
  linear_combination -e

/-- The certificate's base: C(n+3, j+1) C(n+2j, j) / ((n+2j)(n+j+1)(n+j+2)(n+j+3)). -/
def W (n j : ℕ) : ℚ :=
  ((n + 3).choose (j + 1) : ℚ) * ((n + 2 * j).choose j : ℚ) /
    (((n : ℚ) + 2 * j) * ((n : ℚ) + j + 1) * ((n : ℚ) + j + 2) * ((n : ℚ) + j + 3))

/-! ### Everything as a multiple of C(n+3, j+1) C(n+2j, j) -/

lemma qU0 (n j : ℕ) (hn : 1 ≤ n) : U n j = ((n + 3).choose (j + 1) : ℚ) * ((n + 2 * j).choose j : ℚ) *
    (((n : ℚ) - j) ^ 2 * ((n : ℚ) + 1 - j) * ((n : ℚ) + 2 - j) /
      (((n : ℚ) + 1) * ((n : ℚ) + 2) * ((n : ℚ) + 3) * ((n : ℚ) + 2 * j))) := by
  rw [U, cX0, cX1, cX2]
  field_simp

lemma qU1 (n j : ℕ) : U (n + 1) j = ((n + 3).choose (j + 1) : ℚ) * ((n + 2 * j).choose j : ℚ) *
    (((n : ℚ) + 1 - j) ^ 2 * ((n : ℚ) + 2 - j) / (((n : ℚ) + 2) * ((n : ℚ) + 3) * ((n : ℚ) + j + 1))) := by
  rw [U, show n + 1 + 2 * j = n + 2 * j + 1 by ring, cX1, cX2, cY1]
  push_cast
  field_simp
  ring

lemma qU2 (n j : ℕ) : U (n + 2) j = ((n + 3).choose (j + 1) : ℚ) * ((n + 2 * j).choose j : ℚ) *
    (((n : ℚ) + 2 - j) ^ 2 * ((n : ℚ) + 2 * j + 1) / (((n : ℚ) + 3) * ((n : ℚ) + j + 1) * ((n : ℚ) + j + 2))) := by
  rw [U, show n + 2 + 2 * j = n + 2 * j + 2 by ring, cX2, cY2, cY1]
  push_cast
  field_simp
  ring

lemma qU3 (n j : ℕ) : U (n + 3) j = ((n + 3).choose (j + 1) : ℚ) * ((n + 2 * j).choose j : ℚ) *
    (((n : ℚ) + 3 - j) * ((n : ℚ) + 2 * j + 1) * ((n : ℚ) + 2 * j + 2) /
      (((n : ℚ) + j + 1) * ((n : ℚ) + j + 2) * ((n : ℚ) + j + 3))) := by
  rw [U, show n + 3 + 2 * j = n + 2 * j + 3 by ring, cY3, cY2, cY1]
  push_cast
  field_simp
  ring

lemma qW0 (n j : ℕ) : W n j = ((n + 3).choose (j + 1) : ℚ) * ((n + 2 * j).choose j : ℚ) *
    (1 / (((n : ℚ) + 2 * j) * ((n : ℚ) + j + 1) * ((n : ℚ) + j + 2) * ((n : ℚ) + j + 3))) := by
  rw [W, mul_one_div]

lemma qW1 (n j : ℕ) : W n (j + 1) = ((n + 3).choose (j + 1) : ℚ) * ((n + 2 * j).choose j : ℚ) *
    (((n : ℚ) + 2 - j) * ((n : ℚ) + 2 * j + 1) / (((j : ℚ) + 1) * ((j : ℚ) + 2) * ((n : ℚ) + j + 1) *
      ((n : ℚ) + j + 2) * ((n : ℚ) + j + 3) * ((n : ℚ) + j + 4))) := by
  rw [W, show j + 1 + 1 = j + 2 from rfl, show n + 2 * (j + 1) = n + 2 * j + 2 by ring, cX3, cY4, cY1]
  push_cast
  field_simp
  ring

/-! ### The minimal operator of the sequence and its certificate -/

/-- The minimal operator of the sequence: e(n) = m0 a(n) + m1 a(n+1) + m2 a(n+2) + m3 a(n+3). -/
def m0 (n : ℕ) : ℚ :=
  -56100 - 144400 * (n : ℚ) - 110515 * (n : ℚ) ^ 2 - 3100 * (n : ℚ) ^ 3 + 28175 * (n : ℚ) ^ 4
  + 9800 * (n : ℚ) ^ 5 + 740 * (n : ℚ) ^ 6
def m1 (n : ℕ) : ℚ :=
  -4320 - 4500 * (n : ℚ) - 27974 * (n : ℚ) ^ 2 - 72162 * (n : ℚ) ^ 3 - 57188 * (n : ℚ) ^ 4
  - 16272 * (n : ℚ) ^ 5 - 1184 * (n : ℚ) ^ 6
def m2 (n : ℕ) : ℚ :=
  -2880 - 84792 * (n : ℚ) - 305980 * (n : ℚ) ^ 2 - 422012 * (n : ℚ) ^ 3 - 260664 * (n : ℚ) ^ 4
  - 67456 * (n : ℚ) ^ 5 - 4736 * (n : ℚ) ^ 6
def m3 (n : ℕ) : ℚ :=
  1080 + 26752 * (n : ℚ) + 75478 * (n : ℚ) ^ 2 + 82330 * (n : ℚ) ^ 3 + 40660 * (n : ℚ) ^ 4
  + 8728 * (n : ℚ) ^ 5 + 592 * (n : ℚ) ^ 6

/-- The certificate: G(n, j) = cp(n, j) W(n, j), cp a polynomial in j. -/
def cp (n j : ℕ) : ℚ :=
  ((-1515276 * (n : ℚ) - 7357380 * (n : ℚ) ^ 2 - 14729203 * (n : ℚ) ^ 3 - 15912410 * (n : ℚ) ^ 4
      - 10148696 * (n : ℚ) ^ 5 - 3898730 * (n : ℚ) ^ 6 - 872957 * (n : ℚ) ^ 7 - 102200 * (n : ℚ) ^ 8
      - 4588 * (n : ℚ) ^ 9) * (j : ℚ) + (-1152 - 1907934 * (n : ℚ) - 9345147 * (n : ℚ) ^ 2
      - 18576390 * (n : ℚ) ^ 3 - 19655148 * (n : ℚ) ^ 4 - 12129569 * (n : ℚ) ^ 5 - 4465771 * (n : ℚ) ^ 6
      - 952665 * (n : ℚ) ^ 7 - 106196 * (n : ℚ) ^ 8 - 4588 * (n : ℚ) ^ 9) * (j : ℚ) ^ 2 + (-79548
      - 403640 * (n : ℚ) - 1326973 * (n : ℚ) ^ 2 - 2518484 * (n : ℚ) ^ 3 - 2641783 * (n : ℚ) ^ 4
      - 1535747 * (n : ℚ) ^ 5 - 483973 * (n : ℚ) ^ 6 - 74676 * (n : ℚ) ^ 7
      - 3996 * (n : ℚ) ^ 8) * (j : ℚ) ^ 3 + (-103626 - 36237 * (n : ℚ) + 810579 * (n : ℚ) ^ 2
      + 1636979 * (n : ℚ) ^ 3 + 1315519 * (n : ℚ) ^ 4 + 503262 * (n : ℚ) ^ 5 + 87212 * (n : ℚ) ^ 6
      + 5032 * (n : ℚ) ^ 7) * (j : ℚ) ^ 4 + (-8142 - 7565 * (n : ℚ) + 140688 * (n : ℚ) ^ 2
      + 291831 * (n : ℚ) ^ 3 + 208832 * (n : ℚ) ^ 4 + 57692 * (n : ℚ) ^ 5
      + 4144 * (n : ℚ) ^ 6) * (j : ℚ) ^ 5 + (22698 + 23715 * (n : ℚ) - 9888 * (n : ℚ) ^ 2
      - 17961 * (n : ℚ) ^ 3 - 5880 * (n : ℚ) ^ 4 - 444 * (n : ℚ) ^ 5) * (j : ℚ) ^ 6 + (5610 + 6025 * (n : ℚ)
      - 791 * (n : ℚ) ^ 2 - 1516 * (n : ℚ) ^ 3 - 148 * (n : ℚ) ^ 4) * (j : ℚ) ^ 7) /
    ((n : ℚ) + 3)

def G (n j : ℕ) : ℚ := cp n j * W n j

/-- The certificate identity, term by term, for every j. -/
lemma cert (n j : ℕ) (hn : 1 ≤ n) :
    m0 n * U n j + m1 n * U (n + 1) j + m2 n * U (n + 2) j + m3 n * U (n + 3) j = G n (j + 1) - G n j := by
  simp only [G]
  rw [qU0 n j hn, qU1 n j, qU2 n j, qU3 n j, qW1 n j, qW0 n j]
  simp only [cp, m0, m1, m2, m3]
  push_cast
  field_simp
  ring

/-- M at n: e(n) = m0 a(n) + m1 a(n+1) + m2 a(n+2) + m3 a(n+3). -/
def e (n : ℕ) : ℚ := m0 n * a n + m1 n * a (n + 1) + m2 n * a (n + 2) + m3 n * a (n + 3)

/-- The telescoper annihilates the formula, for every n ≥ 1. -/
theorem e_eq_zero (n : ℕ) (hn : 1 ≤ n) : e n = 0 := by
  have g0 : G n 0 = 0 := by simp [G, cp]
  have g1 : G n (n + 3) = 0 := by
    rw [G, W, Nat.choose_eq_zero_of_lt (by omega)]
    simp
  rw [e, a_ext n (n + 3) (by omega), a_ext (n + 1) (n + 3) (by omega), a_ext (n + 2) (n + 3) (by omega),
    a_ext (n + 3) (n + 3) le_rfl, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    Finset.sum_congr rfl (fun j _ => cert n j hn), Finset.sum_range_sub (G n), g0, g1, sub_zero]

/-! ### The recurrence -/

/-- Controls: the entry's data a(1..21). -/
theorem controls :
    a 1 = 1 ∧ a 2 = 3 ∧ a 3 = 12 ∧ a 4 = 62 ∧ a 5 = 370 ∧ a 6 = 2397 ∧ a 7 = 16345 ∧ a 8 = 115376 ∧
    a 9 = 834786 ∧ a 10 = 6152285 ∧ a 11 = 45990120 ∧ a 12 = 347673108 ∧ a 13 = 2652283517 ∧ a 14 =
    20385035972 ∧ a 15 = 157656007680 ∧ a 16 = 1225743120520 ∧ a 17 = 9572972899946 ∧ a 18 =
    75056029550721 ∧ a 19 = 590469939950716 ∧ a 20 = 4659115833115680 ∧ a 21 = 36859770507695688 :=
    by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals decide +kernel

theorem parent_rec : ∀ n : ℕ, 5 ≤ n →
    -2 * ((n : ℚ) - 1) * (2 * (n : ℚ) - 1) *
        (7912210314 * (n : ℚ) ^ 2 + 24034951267 * (n : ℚ) - 109031255382) * a n +
      2 * (-15824420628 * (n : ℚ) ^ 4 + 759853283620 * (n : ℚ) ^ 3 - 1653756416501 * (n : ℚ) ^ 2 -
        3170366114943 * (n : ℚ) + 6074871939666) * a (n - 1) +
      2 * (1171007126472 * (n : ℚ) ^ 4 - 5580539787848 * (n : ℚ) ^ 3 - 21281457754861 * (n : ℚ) ^ 2 +
        151349953543323 * (n : ℚ) - 205322404158756) * a (n - 2) +
      (530118091038 * (n : ℚ) ^ 4 - 3085109917817 * (n : ℚ) ^ 3 - 8408054715093 * (n : ℚ) ^ 2 +
        76142928591932 * (n : ℚ) - 101713943817720) * a (n - 3) -
      15 * ((n : ℚ) - 3) * ((n : ℚ) - 6) *
        (23736630942 * (n : ℚ) ^ 2 + 73277266499 * (n : ℚ) - 235582184233) * a (n - 4) = 0 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  have h1 := e_eq_zero (m + 1) (by omega)
  have h2 := e_eq_zero (m + 2) (by omega)
  simp only [e, m0, m1, m2, m3, Nat.add_assoc, Nat.reduceAdd] at h1 h2
  push_cast at h1 h2
  rw [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega,
    show m + 5 - 4 = m + 1 by omega]
  push_cast
  have hD : (148 * (m : ℚ) ^ 4 + 2700 * (m : ℚ) ^ 3 + 15251 * (m : ℚ) ^ 2 + 34629 * (m : ℚ) + 27540) ≠ 0 := by
    positivity
  refine (mul_eq_zero.1 ?_).resolve_left hD
  linear_combination (706746552699 - 219831799497 * ((m : ℚ) + 5) - 71209892826 * ((m : ℚ) + 5) ^ 2) * h1 +
    (109031255382 - 24034951267 * ((m : ℚ) + 5) - 7912210314 * ((m : ℚ) + 5) ^ 2) * h2

end Par

namespace Glue
open NCF NCA PowerSeries Finset

noncomputable def PF (m : ℕ) : Polynomial ℚ := NCF.wF (Polynomial.X : Polynomial ℚ) m
noncomputable def PB (m : ℕ) : Polynomial ℚ := NCF.wB (Polynomial.X : Polynomial ℚ) m
noncomputable def NF (m : ℕ) : ℚ := (PF m).eval 1
noncomputable def NB (m : ℕ) : ℚ := (PB m).eval 1
noncomputable def EF (m : ℕ) : ℚ := (Polynomial.derivative (PF m)).eval 1
noncomputable def EB (m : ℕ) : ℚ := (Polynomial.derivative (PB m)).eval 1

theorem PF_succ (m : ℕ) : PF (m + 1) = PF m +
    ∑ j ∈ range (m + 1), Polynomial.X * PB (j + 1) * PF (m - j) := NCF.wF_succ _ _

theorem PB_succ (m : ℕ) : PB (m + 1) = PF m +
    ∑ j ∈ range m, Polynomial.X * PB (j + 1) * PB (m - j) := NCF.wB_succ _ _

theorem PF_zero : PF 0 = 1 := by rw [PF, NCF.wF]
theorem PB_zero : PB 0 = 0 := by rw [PB, NCF.wB]

theorem f0 : NF 0 = 1 := by simp [NF, PF_zero]
theorem b0 : NB 0 = 0 := by simp [NB, PB_zero]
theorem e0 : EF 0 = 0 := by simp [EF, PF_zero]
theorem g0 : EB 0 = 0 := by simp [EB, PB_zero]

theorem fs (m : ℕ) : NF (m + 1) = NF m + ∑ j ∈ range (m + 1), NB (j + 1) * NF (m - j) := by
  rw [NF, PF_succ]
  simp only [NF, NB, Polynomial.eval_add, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_X, one_mul]

theorem bs (m : ℕ) : NB (m + 1) = NF m + ∑ j ∈ range m, NB (j + 1) * NB (m - j) := by
  rw [NB, PB_succ]
  simp only [NF, NB, Polynomial.eval_add, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_X, one_mul]

theorem es (m : ℕ) : EF (m + 1) = EF m + ∑ j ∈ range (m + 1),
    (NB (j + 1) * NF (m - j) + EB (j + 1) * NF (m - j) + NB (j + 1) * EF (m - j)) := by
  rw [EF, PF_succ]
  simp only [EF, NF, NB, EB, Polynomial.derivative_add, Polynomial.derivative_sum,
    Polynomial.derivative_mul, Polynomial.derivative_X, Polynomial.eval_add, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one, one_mul]
  congr 1
  apply sum_congr rfl
  intro j _
  ring

theorem gs (m : ℕ) : EB (m + 1) = EF m + ∑ j ∈ range m,
    (NB (j + 1) * NB (m - j) + EB (j + 1) * NB (m - j) + NB (j + 1) * EB (m - j)) := by
  rw [EB, PB_succ]
  simp only [EF, NF, NB, EB, Polynomial.derivative_add, Polynomial.derivative_sum,
    Polynomial.derivative_mul, Polynomial.derivative_X, Polynomial.eval_add, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one, one_mul]
  congr 1
  apply sum_congr rfl
  intro j _
  ring

theorem comp_eq (n : ℕ) (hn : 1 ≤ n) : (components n : ℚ) = n * NF (n - 1) - EF (n - 1) := by
  have hfor : forests n = NCF.Fam n 0 (n - 1) := by
    ext S
    simp only [forests, NCF.Fam, mem_filter, mem_powerset]
    constructor
    · rintro ⟨hc, hnc, ha⟩
      exact ⟨hc, ⟨fun p hp => ⟨Nat.zero_le _, by have := (NCF.mem_chords.1 (hc hp)).2.1; omega⟩, hnc, ha⟩⟩
    · rintro ⟨hc, -, hnc, ha⟩
      exact ⟨hc, hnc, ha⟩
  have hw := (NCF.weights (n := n) (Polynomial.X : Polynomial ℚ) (n - 1) 0 (n - 1) (by omega) (by omega)).1
  have h1 := congrArg (Polynomial.eval 1) hw
  have h2 := congrArg (fun p => Polynomial.eval 1 (Polynomial.derivative p)) hw
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X, one_pow,
    sum_const, nsmul_eq_mul, mul_one] at h1
  simp only [Polynomial.derivative_sum, Polynomial.derivative_X_pow, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one] at h2
  rw [components, hfor, Nat.cast_sum]
  have hc : ∀ S ∈ NCF.Fam n 0 (n - 1), ((Nat.card (graph n S).ConnectedComponent : ℕ) : ℚ) =
      (n : ℚ) - (S.card : ℚ) := by
    intro S hS
    rw [NCF.mem_Fam] at hS
    obtain ⟨hS1, -, -, hS4⟩ := hS
    have := NCF.comps_add_card S hS1 hS4
    rw [eq_sub_iff_add_eq]
    exact_mod_cast this
  rw [sum_congr rfl hc, sum_sub_distrib, sum_const, nsmul_eq_mul]
  simp only [NF, EF, PF]
  rw [← h1, ← h2]
  ring

end Glue

namespace Fin2
open NCA Glue PowerSeries Finset

noncomputable def vS : ℚ⟦X⟧ := PowerSeries.mk NF
noncomputable def wS : ℚ⟦X⟧ := PowerSeries.mk NB
noncomputable def v1S : ℚ⟦X⟧ := PowerSeries.mk EF
noncomputable def w1S : ℚ⟦X⟧ := PowerSeries.mk EB
noncomputable def AS : ℚ⟦X⟧ := X * (vS + th vS - v1S)

theorem coeffA (m : ℕ) : coeff (m + 1) AS = ((m : ℚ) + 1) * NF m - EF m := by
  rw [AS, coeff_succ_X_mul, map_sub, map_add, coeff_th]
  simp only [vS, v1S, PowerSeries.coeff_mk]
  ring

theorem recA (n : ℕ) (hn : 5 ≤ n) :
    -2 * ((n : ℚ) - 1) * (2 * (n : ℚ) - 1) *
        (7912210314 * (n : ℚ) ^ 2 + 24034951267 * (n : ℚ) - 109031255382) * coeff n AS +
      2 * (-15824420628 * (n : ℚ) ^ 4 + 759853283620 * (n : ℚ) ^ 3 - 1653756416501 * (n : ℚ) ^ 2 -
        3170366114943 * (n : ℚ) + 6074871939666) * coeff (n - 1) AS +
      2 * (1171007126472 * (n : ℚ) ^ 4 - 5580539787848 * (n : ℚ) ^ 3 - 21281457754861 * (n : ℚ) ^ 2 +
        151349953543323 * (n : ℚ) - 205322404158756) * coeff (n - 2) AS +
      (530118091038 * (n : ℚ) ^ 4 - 3085109917817 * (n : ℚ) ^ 3 - 8408054715093 * (n : ℚ) ^ 2 +
        76142928591932 * (n : ℚ) - 101713943817720) * coeff (n - 3) AS -
      15 * ((n : ℚ) - 3) * ((n : ℚ) - 6) *
        (23736630942 * (n : ℚ) ^ 2 + 73277266499 * (n : ℚ) - 235582184233) * coeff (n - 4) AS = 0 := by
  have hw0 : constantCoeff wS = 0 := by simp [wS, b0]
  have h := extract AS n hn (alg vS wS v1S w1S hw0
    (E1 (NF := NF) (NB := NB) (f0 := f0) (b0 := b0) (fs := fs))
    (E2 (NF := NF) (NB := NB) (b0 := b0) (bs := bs))
    (E3 (NF := NF) (NB := NB) (EF := EF) (EB := EB) (b0 := b0) (e0 := e0) (g0 := g0) (es := es))
    (E4 (NB := NB) (EF := EF) (EB := EB) (b0 := b0) (g0 := g0) (gs := gs)))
  simp only [Nat.sub_zero] at h
  push_cast [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_sub (show 2 ≤ n by omega),
    Nat.cast_sub (show 3 ≤ n by omega), Nat.cast_sub (show 4 ≤ n by omega)] at h
  linear_combination h

theorem vals : coeff 1 AS = 1 ∧ coeff 2 AS = 3 ∧ coeff 3 AS = 12 ∧ coeff 4 AS = 62 := by
  have nb1 : NB 1 = 1 := by rw [bs 0]; simp [f0]
  have nf1 : NF 1 = 2 := by rw [fs 0]; simp [f0, nb1]; norm_num
  have nb2 : NB 2 = 3 := by rw [bs 1]; simp [nf1, nb1]; norm_num
  have nf2 : NF 2 = 7 := by rw [fs 1]; simp [sum_range_succ, f0, nf1, nb1, nb2]; norm_num
  have nb3 : NB 3 = 13 := by rw [bs 2]; simp [sum_range_succ, nf2, nb1, nb2]; norm_num
  have nf3 : NF 3 = 33 := by rw [fs 2]; simp [sum_range_succ, f0, nf1, nf2, nb1, nb2, nb3]; norm_num
  have eb1 : EB 1 = 0 := by rw [gs 0]; simp [e0]
  have ef1 : EF 1 = 1 := by rw [es 0]; simp [e0, f0, nb1, eb1]
  have eb2 : EB 2 = 2 := by rw [gs 1]; simp [ef1, nb1, eb1]; norm_num
  have ef2 : EF 2 = 9 := by
    rw [es 1]; simp [sum_range_succ, e0, f0, ef1, nf1, nb1, nb2, eb1, eb2]; norm_num
  have eb3 : EB 3 = 19 := by
    rw [gs 2]; simp [sum_range_succ, ef2, nb1, nb2, eb1, eb2]; norm_num
  have ef3 : EF 3 = 70 := by
    rw [es 2]; simp [sum_range_succ, e0, f0, ef1, ef2, nf1, nf2, nb1, nb2, nb3, eb1, eb2, eb3]; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show (1 : ℕ) = 0 + 1 from rfl, coeffA]; simp [f0, e0]
  · rw [show (2 : ℕ) = 1 + 1 from rfl, coeffA]; simp [nf1, ef1]; norm_num
  · rw [show (3 : ℕ) = 2 + 1 from rfl, coeffA]; simp [nf2, ef2]; norm_num
  · rw [show (4 : ℕ) = 3 + 1 from rfl, coeffA]; simp [nf3, ef3]; norm_num

theorem eqA : ∀ n : ℕ, 1 ≤ n → coeff n AS = a n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn
  obtain ⟨c1, c2, c3, c4, -⟩ := Par.controls
  obtain ⟨v1, v2, v3, v4⟩ := vals
  by_cases h5 : n ≤ 4
  · interval_cases n
    · rw [v1, c1]
    · rw [v2, c2]
    · rw [v3, c3]
    · rw [v4, c4]
  · have hr := recA n (by omega)
    have hp := Par.parent_rec n (by omega)
    rw [ih (n - 1) (by omega) (by omega), ih (n - 2) (by omega) (by omega), ih (n - 3) (by omega) (by omega),
      ih (n - 4) (by omega) (by omega)] at hr
    have hn5 : (5 : ℚ) ≤ n := by exact_mod_cast (show 5 ≤ n by omega)
    have q1 : (0 : ℚ) < (n : ℚ) - 1 := by linarith
    have q2 : (0 : ℚ) < 2 * (n : ℚ) - 1 := by linarith
    have q3 : (0 : ℚ) < 7912210314 * (n : ℚ) ^ 2 + 24034951267 * (n : ℚ) - 109031255382 := by nlinarith
    have hP : -2 * ((n : ℚ) - 1) * (2 * (n : ℚ) - 1) *
        (7912210314 * (n : ℚ) ^ 2 + 24034951267 * (n : ℚ) - 109031255382) ≠ 0 := by
      have := mul_pos (mul_pos q1 q2) q3
      intro h0; nlinarith
    apply mul_left_cancel₀ hP
    linear_combination hr - hp

end Fin2
end OMA.S_oeis_a045740_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a045740_c2.main := by
  refine ⟨fun n hn => ?_, OMA.S_oeis_a045740_c2.Par.parent_rec⟩
  rw [OMA.S_oeis_a045740_c2.Glue.comp_eq n hn, ← OMA.S_oeis_a045740_c2.Fin2.eqA n hn]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [OMA.S_oeis_a045740_c2.Fin2.coeffA, Nat.add_sub_cancel]
  push_cast
  ring
