import OMAStatements.S_mo_407752_c2
import Mathlib

namespace OMA.P407752
open SimpleGraph OMA.S_mo_407752_c2

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}

lemma edist_hom_le (f : G →g H) (u v : V) : H.edist (f u) (f v) ≤ G.edist u v :=
  le_iInf fun p => (edist_le (p.map f)).trans_eq (by simp)

lemma eccent_iso (f : G ≃g H) (u : V) : H.eccent (f u) = G.eccent u :=
  (f.toEquiv.iSup_congr fun v => (edist_hom_le f.toHom u v).antisymm
    (by simpa using edist_hom_le f.symm.toHom (f u) (f v))).symm

lemma ediam_iso (f : G ≃g H) : H.ediam = G.ediam :=
  (f.toEquiv.iSup_congr fun v => eccent_iso f v).symm

lemma inClass_iso (f : G ≃g H) (h : InClass k G) : InClass k H := by
  refine ⟨fun w => (Nat.card_congr (f.symm.mapNeighborSet w)).trans (h.1 _), fun u v => ?_⟩
  obtain ⟨g, hg⟩ := h.2 (f.symm u) (f.symm v)
  exact ⟨(f.symm.trans g).trans f, by simp [hg]⟩

section orbit
variable {n : ℕ} (o : Fin n) (s : Fin k → Equiv.Perm (Fin n))

lemma og_adj_map (p : Equiv.Perm (Fin n)) (hp : p ∈ Subgroup.closure (Set.range s)) (x y : Fin n)
    (h : (orbitGraph o s).Adj x y) : (orbitGraph o s).Adj (p x) (p y) := by
  refine ⟨p.injective.ne h.1, h.2.imp ?_ ?_⟩ <;>
    exact fun ⟨q, hq, i, h1, h2⟩ => ⟨p * q, mul_mem hp hq, i, congr_arg p h1, congr_arg p h2⟩

def ogAut (p : Equiv.Perm (Fin n)) (hp : p ∈ Subgroup.closure (Set.range s)) :
    orbitGraph o s ≃g orbitGraph o s :=
  ⟨p, ⟨fun h => by simpa using og_adj_map o s p⁻¹ (inv_mem hp) _ _ h, og_adj_map o s p hp _ _⟩⟩

lemma og_props (D : ℕ) (hC : Candidate D o s) :
    InClass k (orbitGraph o s) ∧ (orbitGraph o s).ediam = (orbitGraph o s).eccent o := by
  have horb : ∀ v, ∃ p ∈ Subgroup.closure (Set.range s), p o = v := by
    intro v
    by_cases hv : v = o
    · exact ⟨1, one_mem _, hv.symm⟩
    have hr : (orbitGraph o s).Reachable o v := reachable_of_edist_ne_top
      (ne_top_of_le_ne_top (ENat.natCast_ne_top D) (edist_le_eccent.trans hC.2))
    obtain ⟨w, hw⟩ := mem_support_of_reachable hv hr.symm
    obtain ⟨q, hq, i, h1, h2⟩ | ⟨q, hq, i, h1, h2⟩ := hw.2
    · exact ⟨q, hq, h1⟩
    · exact ⟨q * s i, mul_mem hq (Subgroup.subset_closure ⟨i, rfl⟩), h2⟩
  refine ⟨⟨fun v => ?_, fun u v => ?_⟩, (iSup_le fun v => ?_).antisymm eccent_le_ediam⟩
  · obtain ⟨p, hp, rfl⟩ := horb v
    exact (Nat.card_congr ((ogAut o s p hp).mapNeighborSet o)).symm.trans hC.1
  · obtain ⟨p, hp, rfl⟩ := horb u
    obtain ⟨q, hq, rfl⟩ := horb v
    exact ⟨ogAut o s (q * p⁻¹) (mul_mem hq (inv_mem hp)), show (q * p⁻¹) (p o) = q o by simp⟩
  · obtain ⟨p, hp, rfl⟩ := horb v
    exact (eccent_iso (ogAut o s p hp) o).le

lemma orbit_eq (G' : SimpleGraph (Fin n)) (hc : G'.Connected)
    (hs : ∀ i x y, G'.Adj (s i x) (s i y) ↔ G'.Adj x y)
    (hN : ∀ y, G'.Adj o y ↔ ∃ i, s i o = y) : orbitGraph o s = G' := by
  have hΓ : ∀ p ∈ Subgroup.closure (Set.range s), ∀ x y, G'.Adj (p x) (p y) ↔ G'.Adj x y := by
    intro p hp
    induction hp using Subgroup.closure_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hs i
    | one => simp
    | mul x y _ _ hx hy => simp [hx, hy]
    | inv x _ hx => intro a b; simpa using (hx (x⁻¹ a) (x⁻¹ b)).symm
  have hstep : ∀ p ∈ Subgroup.closure (Set.range s), ∀ y, G'.Adj (p o) y → ∃ i, p (s i o) = y := by
    intro p hp y h
    obtain ⟨i, hi⟩ := (hN (p⁻¹ y)).mp (by simpa using (hΓ p⁻¹ (inv_mem hp) _ _).mpr h)
    exact ⟨i, by simp [hi]⟩
  have horb : ∀ v, ∃ p ∈ Subgroup.closure (Set.range s), p o = v := by
    intro v
    induction (reachable_iff_reflTransGen _ _).mp (hc.preconnected o v) with
    | refl => exact ⟨1, one_mem _, rfl⟩
    | tail _ h ih =>
      obtain ⟨p, hp, rfl⟩ := ih
      obtain ⟨i, hi⟩ := hstep p hp _ h
      exact ⟨p * s i, mul_mem hp (Subgroup.subset_closure ⟨i, rfl⟩), hi⟩
  have he : ∀ p ∈ Subgroup.closure (Set.range s), ∀ i, G'.Adj (p o) (p (s i o)) :=
    fun p hp i => (hΓ p hp _ _).mpr ((hN _).mpr ⟨i, rfl⟩)
  ext x y
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨_, ⟨p, hp, i, rfl, rfl⟩ | ⟨p, hp, i, rfl, rfl⟩⟩
    · exact he p hp i
    · exact (he p hp i).symm
  · obtain ⟨p, hp, rfl⟩ := horb x
    obtain ⟨i, hi⟩ := hstep p hp y h
    exact ⟨h.ne, .inl ⟨p, hp, i, rfl, hi⟩⟩

end orbit

lemma pred_exists (hc : G.Connected) (o v : V) (j : ℕ) (hv : G.dist o v = j + 1) :
    ∃ u, G.Adj u v ∧ G.dist o u = j := by
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist v o
  cases p with
  | nil => simp at hv
  | @cons _ u _ ha q =>
    have := length_eq_dist_of_subwalk hp (q.isSubwalk_cons ha)
    rw [dist_comm, hv] at hp
    exact ⟨u, ha.symm, by rw [dist_comm, ← this]; simpa using hp⟩

variable [Finite V] [Nonempty V]

lemma moore_bound (hk : ∀ v, Nat.card (G.neighborSet v) = k) {D : ℕ} (hD : G.ediam ≤ D) :
    Nat.card V ≤ moore k D := by
  classical
  have := Fintype.ofFinite V
  have hc := G.connected_of_ediam_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top D) hD)
  obtain ⟨o⟩ := ‹Nonempty V›
  let S : ℕ → Finset V := fun j => {v | G.dist o v = j}
  have hnb : ∀ v, (G.neighborFinset v).card = k := fun v => by
    rw [← hk v, Nat.card_eq_fintype_card]
    exact (G.card_neighborSet_eq_degree v).symm
  have hdist : ∀ v, G.dist o v ≤ D := fun v => by
    exact_mod_cast (hc.preconnected o v).coe_dist_eq_edist.trans_le (edist_le_ediam.trans hD)
  have hcard : Nat.card V = ∑ j ∈ Finset.range (D + 1), (S j).card := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise fun v _ => Finset.mem_range_succ_iff.mpr (hdist v)
  have h0 : (S 0).card ≤ 1 := by simp [S, hc.dist_eq_zero_iff, Finset.filter_eq]
  have h1 : (S 1).card = k := by
    rw [← hnb o]
    congr 1
    ext
    simp [S, dist_eq_one_iff_adj]
  have hlayer : ∀ j, (S (j + 2)).card ≤ (k - 1) * (S (j + 1)).card := by
    intro j
    rw [mul_comm]
    refine (Finset.card_le_card fun v hv => ?_).trans (Finset.card_biUnion_le_card_mul (S (j + 1))
      (fun u => {v ∈ G.neighborFinset u | G.dist o v = j + 2}) _ fun u hu => ?_)
    · obtain ⟨u, hu, hdu⟩ := pred_exists hc o v (j + 1) (by simpa [S] using hv)
      simp [S] at hv ⊢
      exact ⟨u, hdu, hu, hv⟩
    · obtain ⟨u', hu', _⟩ := pred_exists hc o u j (by simpa [S] using hu)
      have : u' ∈ G.neighborFinset u := by simpa using hu'.symm
      rw [← hnb u, ← Finset.card_erase_of_mem this]
      refine Finset.card_le_card fun x hx => ?_
      simp at hx ⊢
      exact ⟨by rintro rfl; omega, hx.1⟩
  have hsum : ∀ d, ∑ j ∈ Finset.range (d + 1), (S (j + 1)).card ≤ k * branch k d := by
    intro d
    induction d with
    | zero => simp [branch, h1]
    | succ d ih =>
      rw [Finset.sum_range_succ', branch]
      refine (add_le_add ((Finset.sum_le_sum fun j _ => hlayer j).trans
        ((Finset.mul_sum ..).symm.trans_le (Nat.mul_le_mul_left _ ih))) h1.le).trans_eq (by ring)
  rw [hcard]
  cases D with
  | zero => simpa [moore] using h0
  | succ d =>
    rw [Finset.sum_range_succ']
    exact (add_le_add (hsum d) h0).trans_eq (add_comm _ _)

lemma cand {D : ℕ} (hG : InClass k G) (hD : G.ediam ≤ D) :
    ∃ n ≤ moore k D, ∃ (o : Fin n) (s : Fin k → Equiv.Perm (Fin n)),
      Candidate D o s ∧ Nonempty (G ≃g orbitGraph o s) := by
  refine ⟨_, moore_bound hG.1 hD, ?_⟩
  have hc := G.connected_of_ediam_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top D) hD)
  obtain ⟨o⟩ := ‹Nonempty V›
  have e := Finite.equivFin V
  have w := (Finite.equivFinOfCardEq (hG.1 o)).symm
  choose F hF using hG.2
  let s : Fin k → Equiv.Perm (Fin (Nat.card V)) :=
    fun i => (e.symm.trans (F o (w i)).toEquiv).trans e
  let φ : G ≃g G.comap e.symm := (Iso.comap e.symm G).symm
  have hEq : orbitGraph (e o) s = G.comap e.symm := by
    refine orbit_eq _ _ _ (φ.connected_iff.mp hc)
      (fun i x y => by simpa [s] using (F o (w i)).map_adj_iff) fun y => ?_
    obtain ⟨z, rfl⟩ := e.surjective y
    simp [s, hF]
    exact ⟨fun h => ⟨w.symm ⟨z, h⟩, by simp⟩, fun ⟨i, hi⟩ => hi ▸ (w i).2⟩
  refine ⟨e o, s, ?_⟩
  rw [Candidate, hEq]
  exact ⟨⟨(inClass_iso φ hG).1 _, (eccent_iso φ o).trans_le (eccent_le_ediam.trans hD)⟩, ⟨φ⟩⟩

lemma ext_conn (hE : GDExtremal k G) : G.Connected := by
  by_contra hnc
  obtain ⟨v⟩ := ‹Nonempty V›
  let C := G.connectedComponentMk v
  have : Nonempty C.supp := ⟨⟨v, rfl⟩⟩
  have hIn : InClass k (G.induce C.supp) := by
    refine ⟨fun x => (Nat.card_congr (Equiv.subtypeSubtypeEquivSubtype
      fun h => (C.mem_supp_congr_adj h).mp x.2)).trans (hE.1.1 x.1), fun x y => ?_⟩
    obtain ⟨f, hf⟩ := hE.1.2 x.1 y.1
    have hx := ConnectedComponent.exact x.2
    have hy := ConnectedComponent.exact y.2
    have hfm : ∀ z, z ∈ C.supp ↔ f z ∈ C.supp := fun z => by
      have : G.Reachable x.1 z ↔ G.Reachable y.1 (f z) := hf ▸ Iso.reachable_iff.symm
      simp only [C, ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
      exact ⟨fun h => (this.mp (hx.trans h.symm)).symm.trans hy,
        fun h => (this.mpr (hy.trans h.symm)).symm.trans hx⟩
    exact ⟨⟨f.toEquiv.subtypeEquiv hfm, f.map_adj_iff⟩, Subtype.ext hf⟩
  rcases hE.2 _ _ hIn with h | h | ⟨_, h⟩
  · exact h.not_ge (Embedding.induce C.supp).isContained.egirth_le
  all_goals rw [ediam_eq_top_of_not_connected hnc] at h
  · exact not_top_lt h
  · exact connected_iff_ediam_ne_top.mp C.connected_toSimpleGraph h

end OMA.P407752

theorem OMA.solution : type_of% @OMA.S_mo_407752_c2.main := by
  intro k V _ _ G
  refine ⟨OMA.P407752.ext_conn, fun D => ⟨?_, ?_⟩⟩
  · rintro ⟨hE, hD⟩
    refine ⟨OMA.P407752.cand hE.1 hD, fun n _ o s hC => ?_⟩
    have : Nonempty (Fin n) := ⟨o⟩
    obtain ⟨hI, hed⟩ := OMA.P407752.og_props o s D hC
    rw [← hed]
    exact hE.2 _ _ hI
  · rintro ⟨⟨n, _, o, s, hC, ⟨φ⟩⟩, hall⟩
    obtain ⟨hI, hed⟩ := OMA.P407752.og_props o s D hC
    have hGD := ((OMA.P407752.ediam_iso φ).symm.trans hed).trans_le hC.2
    refine ⟨⟨OMA.P407752.inClass_iso φ.symm hI, fun W _ _ H hH => ?_⟩, hGD⟩
    rcases le_or_gt H.ediam D with hHD | hHD
    · obtain ⟨n, hn, o, s, hC, ⟨ψ⟩⟩ := OMA.P407752.cand hH hHD
      have h := hall n hn o s hC
      rwa [← (OMA.P407752.og_props o s D hC).2, OMA.P407752.ediam_iso ψ, ← ψ.egirth_eq] at h
    · exact .inr (.inl (hGD.trans_lt hHD))
