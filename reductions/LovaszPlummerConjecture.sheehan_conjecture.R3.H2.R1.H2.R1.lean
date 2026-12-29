import OMAReductions.R_LovaszPlummerConjecture_sheehan_conjecture_R3_H2_R1

-- Credit: @KoukiHama
/-!
# Exposed terminals of maximum chord matchings

Fix the directed first edge of the given cycle. If no second tour
exists, some odd component of the complementary 2-factor consists
entirely of terminals y with the following property. There is a
maximum matching of chords exposing y such that an odd number of
spanning paths from 0 through 1 to y use only the rim and the matching.
The choice of matching may depend on the terminal.
-/

namespace OMA.R_LovaszPlummerConjecture_sheehan_conjecture_R3_H2_R1_H2_R1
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
section Match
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

-- A subgraph with at most one even vertex per component can be changed
-- to a matching without changing the parity at any vertex.
private lemma clean_matching {J K : SimpleGraph V} (hk : ∀ z, K.degree z = 2)
    (hj : J ≤ K) (one : ∀ x y, K.Reachable x y → Even (J.degree x) →
      Even (J.degree y) → x = y) :
    ∃ M : SimpleGraph V, M ≤ K ∧ (∀ z, M.degree z ≤ 1) ∧
      ∀ z, M.degree z = 0 ↔ Even (J.degree z) := by
  let flip := fun x => ∃ w, K.Reachable x w ∧ J.degree w = 2
  have same {a b} (h : K.Adj a b) : flip a ↔ flip b := by
    constructor
    · rintro ⟨w, hw, hd⟩
      exact ⟨w, h.symm.reachable.trans hw, hd⟩
    · rintro ⟨w, hw, hd⟩
      exact ⟨w, h.reachable.trans hw, hd⟩
  let E := fun a b => K.Adj a b ∧ (if flip a then ¬ J.Adj a b else J.Adj a b)
  have sym : ∀ a b, E a b → E b a := by
    intro a b h
    refine ⟨h.1.symm, ?_⟩
    have t := h.2
    by_cases fa : flip a
    · have fb := (same h.1).mp fa
      rw [if_pos fa] at t
      rw [if_pos fb]
      exact fun e => t e.symm
    · have fb := mt (same h.1).mpr fa
      rw [if_neg fa] at t
      rw [if_neg fb]
      exact t.symm
  obtain ⟨M, hm⟩ : ∃ M : SimpleGraph V, ∀ a b, M.Adj a b ↔ E a b :=
    ⟨⟨E, ⟨fun _ _ => sym _ _⟩, ⟨fun a h => h.1.ne rfl⟩⟩, fun _ _ => Iff.rfl⟩
  have spec (z : V) : M.degree z ≤ 1 ∧ (M.degree z = 0 ↔ Even (J.degree z)) := by
    have hd := difference_deg hj z
    rw [hk] at hd
    by_cases h : flip z
    · have eq : M.neighborFinset z = (K \ J).neighborFinset z := by
        ext u
        rw [mem_neighborFinset, mem_neighborFinset, SimpleGraph.sdiff_adj]
        rw [hm]
        simp only [E, if_pos h]
      have hz : J.degree z ≠ 0 := by
        intro he
        obtain ⟨w, hw, hw2⟩ := h
        have zw := one z w hw (by simp [he]) (by rw [hw2]; exact even_two)
        rw [← zw, he] at hw2
        contradiction
      rw [← card_neighborFinset_eq_degree, eq, card_neighborFinset_eq_degree, Nat.even_iff]
      omega
    · have eq : M.neighborFinset z = J.neighborFinset z := by
        ext u
        rw [mem_neighborFinset, mem_neighborFinset]
        rw [hm]
        simp only [E, if_neg h, and_iff_right_of_imp (fun e => hj e)]
      have hz : J.degree z ≠ 2 := fun he => h ⟨z, Reachable.rfl, he⟩
      rw [← card_neighborFinset_eq_degree, eq, card_neighborFinset_eq_degree, Nat.even_iff]
      omega
  exact ⟨M, fun _ _ h => ((hm _ _).mp h).1, fun z => (spec z).1, fun z => (spec z).2⟩

/- If every maximum matching in a two-regular graph leaves some member
of S uncovered, then S contains a whole odd component. -/
set_option maxHeartbeats 1000000 in
private lemma maximum_obstruction (K : SimpleGraph V) (hk : ∀ z, K.degree z = 2)
    (S : Set V)
    (hit : ∀ M : SimpleGraph V, M ≤ K → (∀ z, M.degree z ≤ 1) →
      (∀ L : SimpleGraph V, L ≤ K → (∀ z, L.degree z ≤ 1) →
        (univ.filter (fun z => M.degree z = 0)).card ≤
          (univ.filter (fun z => L.degree z = 0)).card) →
      ∃ x ∈ S, M.degree x = 0) :
    ∃ x : V, (∀ y, K.Reachable x y → y ∈ S) ∧ Odd {y | K.Reachable x y}.ncard := by
  let E := fun J : SimpleGraph V => univ.filter fun v => Even (J.degree v)
  let B := fun J : SimpleGraph V => (E J).filter fun v => v ∈ S
  have memE (J : SimpleGraph V) (z : V) : z ∈ E J ↔ Even (J.degree z) :=
    by simp [E]
  obtain ⟨J₀, hj₀, low⟩ := Set.exists_min_image {J : SimpleGraph V | J ≤ K}
    (fun J => (E J).card) (Set.toFinite _) ⟨⊥, show (⊥ : SimpleGraph V) ≤ K from bot_le⟩
  let F := {J : SimpleGraph V | J ≤ K ∧ (E J).card ≤ (E J₀).card}
  obtain ⟨J, ⟨hj, top⟩, best⟩ := Set.exists_min_image F
    (fun J => (B J).card) (Set.toFinite _) ⟨J₀, hj₀, le_rfl⟩
  have least (L : SimpleGraph V) (hl : L ≤ K) : (E J).card ≤ (E L).card :=
    top.trans (low L hl)
  have one (x y : V) (r : K.Reachable x y) (ex : Even (J.degree x))
      (ey : Even (J.degree y)) : x = y := by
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
    exact (Finset.card_lt_card sub).not_ge (least _ (symmDiff_le_sup.trans (sup_le hj ht)))
  obtain ⟨M, hm, md, alone⟩ := clean_matching hk hj one
  have eq : (univ.filter fun z => M.degree z = 0) = E J := by
    ext z
    rw [mem_filter_univ, alone, memE]
  have maxm (L : SimpleGraph V) (hl : L ≤ K) (ld : ∀ z, L.degree z ≤ 1) :
      (univ.filter (fun z => M.degree z = 0)).card ≤
        (univ.filter (fun z => L.degree z = 0)).card := by
    rw [eq]
    refine (least L hl).trans (card_le_card ?_)
    intro z hz
    rw [memE, Nat.even_iff] at hz
    rw [mem_filter_univ]
    have := ld z
    omega
  obtain ⟨x, xs, xm⟩ := hit M hm md maxm
  have ex := (alone x).mp xm
  refine ⟨x, ?_, odd_component_of_unique_even hj ex (fun y hy ne ey => ne (one _ _ hy ex ey).symm)⟩
  intro y r
  by_contra ny
  have xy : x ≠ y := fun e => ny (e ▸ xs)
  obtain ⟨p⟩ := r
  obtain ⟨T, ht, par⟩ := walk_toggle p
  have sub : E (J ∆ T) ⊆ insert y ((E J).erase x) := by
    intro z hz
    rw [memE, even_degree_symmDiff, par] at hz
    rw [mem_insert, mem_erase, memE]
    by_cases zy : z = y
    · exact Or.inl zy
    have zx : z ≠ x := by
      rintro rfl
      exact zy ((hz.mp ex).mp rfl)
    exact Or.inr ⟨zx, hz.mpr (by simp [zx, zy])⟩
  have inF : J ∆ T ∈ F := by
    refine ⟨symmDiff_le_sup.trans (sup_le hj ht), le_trans (card_le_card sub) ?_⟩
    refine (card_insert_le _ _).trans ?_
    rw [card_erase_add_one ((memE J x).mpr ex)]
    exact top
  have drop : B (J ∆ T) ⊂ B J := by
    constructor
    · intro z hz
      obtain ⟨ev, zs⟩ := mem_filter.mp hz
      rcases mem_insert.mp (sub ev) with h | h
      · exact (ny (h ▸ zs)).elim
      · exact mem_filter.mpr ⟨(mem_erase.mp h).2, zs⟩
    · intro h
      have a : x ∈ B J := mem_filter.mpr ⟨(memE J x).mpr ex, xs⟩
      rcases mem_insert.mp (sub (mem_filter.mp (h a)).1) with e | e
      · exact xy e
      · exact (mem_erase.mp e).1 rfl
  exact (card_lt_card drop).not_ge (best _ inF)

end Match

private lemma odd_fiber {A B : Type} [Fintype B] [DecidableEq B] (s : Finset A) (f : A → B)
    (hs : Odd s.card) : ∃ b : B, Odd (s.filter fun a => f a = b).card := by
  by_contra! h
  apply (Nat.not_even_iff_odd.mpr hs)
  rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := univ)
    (fun _ _ => Finset.mem_univ _), even_iff_two_dvd]
  exact Finset.dvd_sum (fun b _ => even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp (h b)))

private lemma fin_step {n : ℕ} [NeZero n] (hn : 5 ≤ n) {i : ℕ} (hi : i+1<n) :
    (⟨i, by omega⟩ : Fin n) + 1 = ⟨i+1, hi⟩ := by
  apply Fin.ext
  change (i + 1 % n) % n = i + 1
  rw [Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt hi]

private lemma fin_wrap {n : ℕ} [NeZero n] (hn : 5 ≤ n) :
    (⟨n-1, by omega⟩ : Fin n) + 1 = 0 := by
  apply Fin.ext
  change (n - 1 + 1 % n) % n = 0
  rw [Nat.mod_eq_of_lt (by omega : 1 < n), Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.mod_self]

set_option maxHeartbeats 1500000 in
private lemma expose {n : ℕ} [NeZero n] (hn : 5 ≤ n)
    (G C K : SimpleGraph (Fin n))
    (hc : ∀ z, C.degree z = 2) (hk : ∀ z, K.degree z = 2)
    (cyc : ∀ z, C.Adj z (z+1)) (dis : Disjoint C K) (le : C ⊔ K ≤ G)
    (single : ∀ p : Fin n → Fin n, Function.Injective p →
      p ⟨0, by omega⟩ = 0 → p ⟨1, by omega⟩ = 1 →
      (∀ i : ℕ, (hi : i+1<n) → G.Adj (p ⟨i, by omega⟩) (p ⟨i+1, hi⟩)) →
      G.Adj (p ⟨n-1, by omega⟩) 0 → p = (fun i => i)) :
    ∃ x : Fin n, Odd {y | K.Reachable x y}.ncard ∧
      ∀ y, K.Reachable x y → ∃ M : SimpleGraph (Fin n), M ≤ K ∧ (∀ z, M.degree z ≤ 1) ∧
        (∀ L : SimpleGraph (Fin n), L ≤ K → (∀ z, L.degree z ≤ 1) →
          (univ.filter (fun z => M.degree z = 0)).card ≤
          (univ.filter (fun z => L.degree z = 0)).card) ∧
        M.degree y = 0 ∧ (y = ⟨n-1, by omega⟩ ∨ ¬ G.Adj y 0) ∧
        Odd (univ.filter fun p : Fin n → Fin n =>
          Function.Injective p ∧ p ⟨0, by omega⟩ = 0 ∧ p ⟨1, by omega⟩ = 1 ∧
          (∀ i : ℕ, (hi : i+1<n) →
            (C ⊔ M).Adj (p ⟨i, by omega⟩) (p ⟨i+1, hi⟩)) ∧
          p ⟨n-1, by omega⟩ = y).card := by
  let last : Fin n := ⟨n-1, by omega⟩
  let S : Set (Fin n) := {y | ∃ M : SimpleGraph (Fin n), M ≤ K ∧ (∀ z, M.degree z ≤ 1) ∧
        (∀ L : SimpleGraph (Fin n), L ≤ K → (∀ z, L.degree z ≤ 1) →
          (univ.filter (fun z => M.degree z = 0)).card ≤
          (univ.filter (fun z => L.degree z = 0)).card) ∧
        M.degree y = 0 ∧ (y = ⟨n-1, by omega⟩ ∨ ¬ G.Adj y 0) ∧
        Odd (univ.filter fun p : Fin n → Fin n =>
          Function.Injective p ∧ p ⟨0, by omega⟩ = 0 ∧ p ⟨1, by omega⟩ = 1 ∧
          (∀ i : ℕ, (hi : i+1<n) →
            (C ⊔ M).Adj (p ⟨i, by omega⟩) (p ⟨i+1, hi⟩)) ∧
          p ⟨n-1, by omega⟩ = y).card}
  suffices hit : ∀ M : SimpleGraph (Fin n), M ≤ K → (∀ z, M.degree z ≤ 1) →
      (∀ L : SimpleGraph (Fin n), L ≤ K → (∀ z, L.degree z ≤ 1) →
        (univ.filter (fun z => M.degree z = 0)).card ≤
          (univ.filter (fun z => L.degree z = 0)).card) →
      ∃ x ∈ S, M.degree x = 0 by
    obtain ⟨x, he, odd⟩ := maximum_obstruction K hk S hit
    exact ⟨x, odd, he⟩
  intro M hm md best
  let H := C ⊔ M
  have hle : H ≤ G := (sup_le_sup_left hm C).trans le
  have rim (i) : H.Adj i (i+1) := Or.inl (cyc i)
  have deg (v : Fin n) : H.degree v = 2 + M.degree v := by
    have e : H.neighborFinset v = C.neighborFinset v ∪ M.neighborFinset v := by
      ext a
      simp [H]
    rw [← card_neighborFinset_eq_degree, e, Finset.card_union_of_disjoint
      (disjoint_neighborFinset_of_disjoint C M v (dis.mono_right hm)),
      card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, hc]
  let paths := fun y => univ.filter fun p : Fin n → Fin n =>
    Function.Injective p ∧ p ⟨0, by omega⟩ = 0 ∧ p ⟨1, by omega⟩ = 1 ∧
    (∀ i : ℕ, (hi : i+1<n) → H.Adj (p ⟨i, by omega⟩) (p ⟨i+1, hi⟩)) ∧
    p last = y
  by_cases he : M.degree last = 0
  · refine ⟨last, ⟨M, hm, md, best, he, Or.inl rfl, ?_⟩, he⟩
    change Odd (paths last).card
    have sing : paths last = {(fun i => i)} := by
      ext p
      rw [Finset.mem_singleton, Finset.mem_filter_univ]
      constructor
      · rintro ⟨inj, h0, h1, hp, ht⟩
        apply single p inj h0 h1 (fun i hi => hle (hp i hi))
        change G.Adj (p last) 0
        rw [ht, ← fin_wrap hn]
        exact hle (rim last)
      · rintro rfl
        refine ⟨Function.injective_id, rfl, ?_, ?_, rfl⟩
        · apply Fin.ext
          exact (Nat.mod_eq_of_lt (by omega : 1 < n)).symm
        · intro i hi
          rw [← fin_step hn hi]
          exact rim _
    rw [sing, card_singleton]
    exact odd_one
  have balance := RimParity.rotation_balance (by omega : 4 ≤ n) G H rim
    (fun p hp => single p hp.1 hp.2.1 hp.2.2.1 (fun i hi => hle (hp.2.2.2 i hi))) hle
  let T := univ.filter fun p : Fin n → Fin n =>
    Function.Injective p ∧ p ⟨0, by omega⟩ = 0 ∧ p ⟨1, by omega⟩ = 1 ∧
    (∀ i : ℕ, (hi : i+1<n) → H.Adj (p ⟨i, by omega⟩) (p ⟨i+1, hi⟩)) ∧
    ¬ G.Adj (p last) 0 ∧ H.degree (p last) % 2 = 0
  change T.card % 2 = H.degree last % 2 at balance
  have ht : Odd T.card := by
    rw [Nat.odd_iff, balance, deg]
    have := md last
    omega
  obtain ⟨y, hy⟩ := odd_fiber T (fun p => p last) ht
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero (by
    intro hz
    rw [hz] at hy
    exact (Nat.not_even_iff_odd.mpr hy) (by simp)))
  obtain ⟨mem, py⟩ := mem_filter.mp hp
  obtain ⟨_, _, _, _, nc, ev⟩ := (mem_filter.mp mem).2
  change p last = y at py
  rw [py] at nc ev
  have my : M.degree y = 0 := by
    rw [deg] at ev
    have := md y
    omega
  refine ⟨y, ⟨M, hm, md, best, my, Or.inr nc, ?_⟩, my⟩
  change Odd (paths y).card
  have eq : (T.filter fun p => p last = y) = paths y := by
    ext r
    simp only [T, paths, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨a, b, c, d, _, _⟩, g⟩
      exact ⟨a, b, c, d, g⟩
    · rintro ⟨a, b, c, d, g⟩
      exact ⟨⟨a, b, c, d, g.symm ▸ nc, g.symm ▸ ev⟩, g⟩
  rwa [eq] at hy

private lemma all_rim {n : ℕ} [NeZero n] (hn : 5 ≤ n)
    (F : SimpleGraph (Fin n)) (no : ∀ p : Fin n → Fin n, Function.Injective p →
      p ⟨0, by omega⟩ = 0 →
      (∀ i : ℕ, (hi : i+1<n) → F.Adj (p ⟨i, by omega⟩) (p ⟨i+1, hi⟩)) →
      F.Adj (p ⟨n-1, by omega⟩) 0 →
      ∀ i : ℕ, (hi : i+1<n) →
        p ⟨i, by omega⟩ + 1 = p ⟨i+1, hi⟩ ∨ p ⟨i+1, hi⟩ + 1 = p ⟨i, by omega⟩)
    (p : Fin n → Fin n) (inj : Function.Injective p)
    (e : ∀ i, F.Adj (p i) (p (i+1))) :
    ∀ i, p i + 1 = p (i+1) ∨ p (i+1) + 1 = p i := by
  have path (r : Fin n → Fin n) (ir : Function.Injective r) (z : r 0 = 0)
      (er : ∀ i, F.Adj (r i) (r (i+1))) (i : Fin n) (hi : i.val + 1 < n) :
      r i + 1 = r (i+1) ∨ r (i+1) + 1 = r i := by
    have adj (k : ℕ) (hk : k+1<n) : F.Adj (r ⟨k, by omega⟩) (r ⟨k+1, hk⟩) := by
      rw [← fin_step hn hk]
      exact er _
    have close := er ⟨n-1, by omega⟩
    rw [fin_wrap hn, z] at close
    have a := no r ir z adj close i.val hi
    rwa [← fin_step hn hi] at a
  obtain ⟨s, hs⟩ := (Finite.injective_iff_surjective.mp inj) 0
  let r := fun i => p (i + s)
  have ir : Function.Injective r := fun _ _ h => add_right_cancel (inj h)
  have z : r 0 = 0 := by simp [r, hs]
  have er (i) : F.Adj (r i) (r (i+1)) := by
    unfold r
    rw [add_right_comm i 1 s]
    exact e _
  have all (i : Fin n) : r i + 1 = r (i+1) ∨ r (i+1) + 1 = r i := by
    by_cases hi : i.val + 1 < n
    · exact path r ir z er i hi
    have il : i = ⟨n-1, by omega⟩ := Fin.ext (by dsimp; omega)
    have wrap : i + 1 = 0 := by rw [il, fin_wrap hn]
    let u := fun k => r (-k)
    have iu : Function.Injective u := fun _ _ h => neg_injective (ir h)
    have zu : u 0 = 0 := by simpa [u] using z
    have eu (k) : F.Adj (u k) (u (k+1)) := by
      have t := (er (-(k+1))).symm
      rw [show -(k+1) + 1 = -k by abel] at t
      exact t
    have hr := path u iu zu eu 0 (by simp; omega)
    have ni : -1 = i := (eq_neg_of_add_eq_zero_left wrap).symm
    simp only [u, neg_zero, zero_add, ni] at hr
    rw [wrap]
    exact hr.symm
  intro i
  have h := all (i-s)
  unfold r at h
  rwa [add_right_comm (i-s) 1 s, sub_add_cancel] at h

private lemma single_order {n : ℕ} [NeZero n] (hn : 5 ≤ n)
    (F : SimpleGraph (Fin n)) (no : ∀ p : Fin n → Fin n, Function.Injective p →
      p ⟨0, by omega⟩ = 0 →
      (∀ i : ℕ, (hi : i+1<n) → F.Adj (p ⟨i, by omega⟩) (p ⟨i+1, hi⟩)) →
      F.Adj (p ⟨n-1, by omega⟩) 0 →
      ∀ i : ℕ, (hi : i+1<n) →
        p ⟨i, by omega⟩ + 1 = p ⟨i+1, hi⟩ ∨ p ⟨i+1, hi⟩ + 1 = p ⟨i, by omega⟩)
    (q : Equiv.Perm (Fin n)) (hq : ∀ i j, (i+1=j ∨ j+1=i) ↔ (q i+1=q j ∨ q j+1=q i)) :
    let G := SimpleGraph.comap q F
    ∀ p : Fin n → Fin n, Function.Injective p →
      p ⟨0, by omega⟩ = 0 → p ⟨1, by omega⟩ = 1 →
      (∀ i : ℕ, (hi : i+1<n) → G.Adj (p ⟨i, by omega⟩) (p ⟨i+1, hi⟩)) →
      G.Adj (p ⟨n-1, by omega⟩) 0 → p = (fun i => i) := by
  intro G p inj hz h1 adj close
  have cyclic (i : Fin n) : G.Adj (p i) (p (i+1)) := by
    by_cases hi : i.val + 1 < n
    · have a := adj i.val hi
      rwa [← fin_step hn hi] at a
    have il : i = ⟨n-1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [il, fin_wrap hn, show p 0 = 0 from hz]
    exact close
  have rim := all_rim hn F no (fun i => q (p i)) (q.injective.comp inj) cyclic
  refine RimParity.oriented (by omega : 4 ≤ n) p inj hz h1 ?_
  intro i hi
  have edge := (hq _ _).mpr (rim ⟨i, by omega⟩)
  rw [fin_step hn hi] at edge
  exact edge.imp Eq.symm Eq.symm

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

private lemma changeDeg {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n)
    {a b : Fintype (G.neighborSet i)} :
    @SimpleGraph.degree _ G i a = @SimpleGraph.degree _ G i b := by
  rw [Subsingleton.elim a b]

private lemma rim_iff {n : ℕ} [NeZero n] (hn : 5 ≤ n) (i j : Fin n) :
    (cycleGraph n).Adj i j ↔ i+1=j ∨ j+1=i := by
  have eq (k : Fin n) : k.val = 1 ↔ k = 1 := by
    rw [Fin.ext_iff]
    change k.val = 1 ↔ k.val = 1 % n
    rw [Nat.mod_eq_of_lt (by omega : 1 < n)]
  rw [cycleGraph_adj', eq, eq, sub_eq_iff_eq_add', sub_eq_iff_eq_add']
  tauto

private lemma all_orders {n : ℕ} [NeZero n] (hn : 5 ≤ n)
    (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]
    (deg : ∀ v, F.degree v = 4) (edge : ∀ i, F.Adj i (i+1))
    (no : ∀ p : Fin n → Fin n, Function.Injective p →
      p ⟨0, by omega⟩ = 0 →
      (∀ i : ℕ, (hi : i+1<n) → F.Adj (p ⟨i, by omega⟩) (p ⟨i+1, hi⟩)) →
      F.Adj (p ⟨n-1, by omega⟩) 0 →
      ∀ i : ℕ, (hi : i+1<n) →
        p ⟨i, by omega⟩ + 1 = p ⟨i+1, hi⟩ ∨ p ⟨i+1, hi⟩ + 1 = p ⟨i, by omega⟩) :
    ∀ q : Equiv.Perm (Fin n), (∀ i j, (i+1=j ∨ j+1=i) ↔ (q i+1=q j ∨ q j+1=q i)) →
    let G := SimpleGraph.comap q F
    let C := cycleGraph n
    let K := G \ C
    ∃ x : Fin n, Odd {y | K.Reachable x y}.ncard ∧
      ∀ y, K.Reachable x y → ∃ M : SimpleGraph (Fin n), M ≤ K ∧ (∀ z, M.degree z ≤ 1) ∧
        (∀ L : SimpleGraph (Fin n), L ≤ K → (∀ z, L.degree z ≤ 1) →
          (univ.filter (fun z => M.degree z = 0)).card ≤
          (univ.filter (fun z => L.degree z = 0)).card) ∧
        M.degree y = 0 ∧ (y = ⟨n-1, by omega⟩ ∨ ¬ G.Adj y 0) ∧
        Odd (univ.filter fun p : Fin n → Fin n =>
          Function.Injective p ∧ p ⟨0, by omega⟩ = 0 ∧ p ⟨1, by omega⟩ = 1 ∧
          (∀ i : ℕ, (hi : i+1<n) →
            (C ⊔ M).Adj (p ⟨i, by omega⟩) (p ⟨i+1, hi⟩)) ∧
          p ⟨n-1, by omega⟩ = y).card := by
  intro q hq G C K
  have reg (i : Fin n) : G.degree i = 4 := by
    let f := SimpleGraph.Iso.comap q F
    exact (show G.degree i = F.degree (f i) from
      (@SimpleGraph.Iso.degree_eq _ _ _ _ f i _ _).symm).trans (deg _)
  have le : C ≤ G := by
    intro i j h
    change F.Adj (q i) (q j)
    rcases (hq i j).mp ((rim_iff hn i j).mp h) with e | e
    · exact e ▸ edge (q i)
    · exact (e ▸ edge (q j) : F.Adj (q j) (q i)).symm
  have hc : ∀ i, C.degree i = 2 := fun i => rim_degree (by omega) i _
  have hk (i : Fin n) : K.degree i = 2 := by
    have h : K.degree i + C.degree i = G.degree i :=
      (congrArg₂ Nat.add (changeDeg K i) (changeDeg C i)).trans
        ((difference_deg le i).trans (changeDeg G i))
    rw [hc, reg] at h
    omega
  have d : Disjoint C K := by
    rw [disjoint_iff_inf_le]
    intro a b h
    exact (h.2.2 h.1).elim
  exact expose hn G C K (fun i => rim_degree (by omega) i _)
    (fun i => (changeDeg K i).trans (hk i)) (fun i => (rim_iff hn i (i+1)).mpr (.inl rfl))
    d (sup_le le sdiff_le) (single_order hn F no q hq)

-- At most one uncovered vertex would let us place it first on the rim.
-- Every possible final vertex would then have odd degree in the host.
set_option maxHeartbeats 1000000 in
private lemma defect {n : ℕ} [NeZero n] (hn : 5 ≤ n) (od : Odd n)
    (F : SimpleGraph (Fin n)) (edge : ∀ i, F.Adj i (i+1)) (no : ∀ p : Fin n → Fin n, Function.Injective p →
      p ⟨0, by omega⟩ = 0 →
      (∀ i : ℕ, (hi : i+1<n) → F.Adj (p ⟨i, by omega⟩) (p ⟨i+1, hi⟩)) →
      F.Adj (p ⟨n-1, by omega⟩) 0 →
      ∀ i : ℕ, (hi : i+1<n) →
        p ⟨i, by omega⟩ + 1 = p ⟨i+1, hi⟩ ∨ p ⟨i+1, hi⟩ + 1 = p ⟨i, by omega⟩)
    (M : SimpleGraph (Fin n)) (sub : M ≤ F \ cycleGraph n) (md : ∀ z, M.degree z ≤ 1) :
    let d := (univ.filter fun z => M.degree z = 0).card
    Odd d ∧ 3 ≤ d := by
  let U := univ.filter fun z => M.degree z = 0
  have ou : Odd U.card := by
    have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
      (fun z => Odd (M.degree z))
    have he : (univ.filter fun z => ¬Odd (M.degree z)) = U := by
      ext v
      rw [mem_filter_univ, Nat.not_odd_iff_even, Nat.even_iff]
      simp only [U, mem_filter_univ]
      have := md v
      omega
    rw [he, card_univ, Fintype.card_fin] at h
    have ev := M.even_card_odd_degree_vertices
    rw [Nat.odd_iff] at od ⊢
    rw [Nat.even_iff] at ev
    omega
  refine ⟨ou, ?_⟩
  change 3 ≤ U.card
  by_contra small
  have eq : U.card = 1 := by rw [Nat.odd_iff] at ou; omega
  obtain ⟨s, us⟩ := Finset.card_eq_one.mp eq
  have full (v : Fin n) (hv : v ≠ s) : M.degree v = 1 := by
    have nzero : M.degree v ≠ 0 := by
      intro e
      have m : v ∈ U := mem_filter.mpr ⟨mem_univ _, e⟩
      rw [us, mem_singleton] at m
      exact hv m
    have := md v
    omega
  let q : Equiv.Perm (Fin n) := Equiv.addRight s
  have hq : ∀ i j, (i+1=j ∨ j+1=i) ↔ (q i+1=q j ∨ q j+1=q i) := by
    intro i j
    change _ ↔ i+s+1=j+s ∨ j+s+1=i+s
    rw [add_right_comm i s 1, add_right_comm j s 1]
    simp
  let G := SimpleGraph.comap q F
  let B := cycleGraph n ⊔ M
  let H := SimpleGraph.comap q B
  have dis : Disjoint (cycleGraph n) M := by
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
  have deg (v : Fin n) (hv : v ≠ 0) : H.degree v = 3 := by
    let f := SimpleGraph.Iso.comap q B
    have h : H.degree v = B.degree (q v) := (@SimpleGraph.Iso.degree_eq _ _ _ _ f v _ _).symm
    have vs : q v ≠ s := by
      intro e
      exact hv (q.injective (e.trans (show s = q 0 by change s = 0 + s; simp)))
    have u : B.neighborFinset (q v) = (cycleGraph n).neighborFinset (q v) ∪ M.neighborFinset (q v) := by
      ext a
      simp [B]
    rw [h, ← card_neighborFinset_eq_degree, u, Finset.card_union_of_disjoint
      (disjoint_neighborFinset_of_disjoint _ _ _ dis), card_neighborFinset_eq_degree,
      card_neighborFinset_eq_degree, full _ vs]
    exact congrArg (· + 1) (rim_degree (by omega) (q v) _)
  have balance := RimParity.rotation_balance (by omega : 4 ≤ n) G H rim
    (fun p hp => single_order hn F no q hq p hp.1 hp.2.1 hp.2.2.1
      (fun i hi => le (hp.2.2.2 i hi))) le
  have lastne : (⟨n-1, by omega⟩ : Fin n) ≠ 0 := by
    intro e
    have h := congrArg Fin.val e
    simp at h
    omega
  rw [deg _ lastne] at balance
  have pos (t : ℕ) (ht : t % 2 = 3 % 2) : 0 < t := by omega
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (pos _ balance)
  obtain ⟨inj, p0, _, _, _, even⟩ := (mem_filter.mp hp).2
  have endne : p ⟨n-1, by omega⟩ ≠ 0 := fun e => lastne (inj (e.trans p0.symm))
  rw [deg _ endne] at even
  contradiction

/-- The sparse path condition when a chord matching can leave just three vertices uncovered. -/
def H1 : Prop :=
  ∀ (n : ℕ) [NeZero n] (hn : 5 ≤ n) (F : SimpleGraph (Fin n)) [DecidableRel F.Adj], Odd n →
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
    (∀ q : Equiv.Perm (Fin n), (∀ i j, (i+1=j ∨ j+1=i) ↔ (q i+1=q j ∨ q j+1=q i)) →
      let G := SimpleGraph.comap q F
      let C := cycleGraph n
      let K := G \ C
      ∃ x : Fin n, Odd {y | K.Reachable x y}.ncard ∧
        ∀ y, K.Reachable x y → ∃ M : SimpleGraph (Fin n), M ≤ K ∧ (∀ z, M.degree z ≤ 1) ∧
          (∀ L : SimpleGraph (Fin n), L ≤ K → (∀ z, L.degree z ≤ 1) →
            (univ.filter (fun z => M.degree z = 0)).card ≤
            (univ.filter (fun z => L.degree z = 0)).card) ∧
          M.degree y = 0 ∧ (y = ⟨n-1, by omega⟩ ∨ ¬ G.Adj y 0) ∧
          Odd (univ.filter fun p : Fin n → Fin n =>
            Function.Injective p ∧ p ⟨0, by omega⟩ = 0 ∧ p ⟨1, by omega⟩ = 1 ∧
            (∀ i : ℕ, (hi : i+1<n) →
              (C ⊔ M).Adj (p ⟨i, by omega⟩) (p ⟨i+1, hi⟩)) ∧
            p ⟨n-1, by omega⟩ = y).card) →
    (∃ M : SimpleGraph (Fin n), M ≤ F \ cycleGraph n ∧ (∀ z, M.degree z ≤ 1) ∧
      (univ.filter (fun z => M.degree z = 0)).card = 3) →
    ∃ p : Fin n → Fin n, Function.Injective p ∧ p ⟨0,by omega⟩ = 0 ∧
      (∀ i : ℕ, (hi : i+1<n) → F.Adj (p ⟨i,by omega⟩) (p ⟨i+1,hi⟩)) ∧
      F.Adj (p ⟨n-1,by omega⟩) 0 ∧
      ∃ i : ℕ, ∃ hi : i+1<n, p ⟨i+1,hi⟩ ≠ p ⟨i,by omega⟩ + 1 ∧
        p ⟨i,by omega⟩ ≠ p ⟨i+1,hi⟩ + 1

/-- The remaining case, where every chord matching leaves at least five vertices uncovered. -/
def H2 : Prop :=
  ∀ (n : ℕ) [NeZero n] (hn : 5 ≤ n) (F : SimpleGraph (Fin n)) [DecidableRel F.Adj], Odd n →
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
    (∀ q : Equiv.Perm (Fin n), (∀ i j, (i+1=j ∨ j+1=i) ↔ (q i+1=q j ∨ q j+1=q i)) →
      let G := SimpleGraph.comap q F
      let C := cycleGraph n
      let K := G \ C
      ∃ x : Fin n, Odd {y | K.Reachable x y}.ncard ∧
        ∀ y, K.Reachable x y → ∃ M : SimpleGraph (Fin n), M ≤ K ∧ (∀ z, M.degree z ≤ 1) ∧
          (∀ L : SimpleGraph (Fin n), L ≤ K → (∀ z, L.degree z ≤ 1) →
            (univ.filter (fun z => M.degree z = 0)).card ≤
            (univ.filter (fun z => L.degree z = 0)).card) ∧
          M.degree y = 0 ∧ (y = ⟨n-1, by omega⟩ ∨ ¬ G.Adj y 0) ∧
          Odd (univ.filter fun p : Fin n → Fin n =>
            Function.Injective p ∧ p ⟨0, by omega⟩ = 0 ∧ p ⟨1, by omega⟩ = 1 ∧
            (∀ i : ℕ, (hi : i+1<n) →
              (C ⊔ M).Adj (p ⟨i, by omega⟩) (p ⟨i+1, hi⟩)) ∧
            p ⟨n-1, by omega⟩ = y).card) →
    (∀ M : SimpleGraph (Fin n), M ≤ F \ cycleGraph n → (∀ z, M.degree z ≤ 1) →
      5 ≤ (univ.filter (fun z => M.degree z = 0)).card) →
    ∃ p : Fin n → Fin n, Function.Injective p ∧ p ⟨0,by omega⟩ = 0 ∧
      (∀ i : ℕ, (hi : i+1<n) → F.Adj (p ⟨i,by omega⟩) (p ⟨i+1,hi⟩)) ∧
      F.Adj (p ⟨n-1,by omega⟩) 0 ∧
      ∃ i : ℕ, ∃ hi : i+1<n, p ⟨i+1,hi⟩ ≠ p ⟨i,by omega⟩ + 1 ∧
        p ⟨i,by omega⟩ ≠ p ⟨i+1,hi⟩ + 1

theorem main : H1 → H2 → OMA.R_LovaszPlummerConjecture_sheehan_conjecture_R3_H2_R1.H2 := by
  intro three many n inst hn F dec od deg nb rim table
  by_contra bad
  have no : ∀ p : Fin n → Fin n, Function.Injective p →
      p ⟨0, by omega⟩ = 0 →
      (∀ i : ℕ, (hi : i+1<n) → F.Adj (p ⟨i, by omega⟩) (p ⟨i+1, hi⟩)) →
      F.Adj (p ⟨n-1, by omega⟩) 0 →
      ∀ i : ℕ, (hi : i+1<n) →
        p ⟨i, by omega⟩ + 1 = p ⟨i+1, hi⟩ ∨ p ⟨i+1, hi⟩ + 1 = p ⟨i, by omega⟩ := by
    intro p inj hz adj close i hi
    by_contra! fail
    exact bad ⟨p, inj, hz, adj, close, i, hi, Ne.symm fail.1, Ne.symm fail.2⟩
  have support := all_orders hn F deg rim no
  by_cases h : ∃ M : SimpleGraph (Fin n), M ≤ F \ cycleGraph n ∧ (∀ z, M.degree z ≤ 1) ∧
      (univ.filter (fun z => M.degree z = 0)).card = 3
  · exact bad (three n hn F od deg nb rim table support h)
  · apply bad
    apply many n hn F od deg nb rim table support
    intro M sub md
    obtain ⟨odd, lb⟩ := defect hn od F rim no M sub md
    have ne : (univ.filter (fun z => M.degree z = 0)).card ≠ 3 :=
      fun e => h ⟨M, sub, md, e⟩
    rw [Nat.odd_iff] at odd
    omega

end OMA.R_LovaszPlummerConjecture_sheehan_conjecture_R3_H2_R1_H2_R1
