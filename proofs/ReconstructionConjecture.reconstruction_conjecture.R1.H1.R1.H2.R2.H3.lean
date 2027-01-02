import OMAReductions.R_ReconstructionConjecture_reconstruction_conjecture_R1_H1_R1_H2_R2
import Mathlib

/-!
# Reconstruction of interval graphs with no flanks

Known result of Heinrich, Kiyomi, Otachi and Schweitzer, Lemma 51
in Section 9 of https://arxiv.org/abs/2504.02353.

The deck, interval and clean separation arguments draw on the proof
of H2 in the same reduction. We also reuse the one-flank transfer,
interval shifts and other lemmas from our proof of H4.

First transfer absence of flanks. At each end consider the outsiders,
vertices whose closed distance-two neighborhood lies inside the
closed neighborhood of the end maximum. We identify their cards
by counting lost maximum classes and tracking runs of maximum
neighborhoods changing by one vertex. For a large end we reconstruct
two pieces with degrees recorded on a common clique.

For two singleton ends at maximum degree n−2 we compare the cards
missing a maximum. Otherwise a second deletion exposing a singleton
flank lets us match both endpoints. At degree n−3 we then identify
a middle maximum by counting end maxima with dominating partners.
For smaller degrees we cut beyond the first surviving maximum and
glue the two marked cards.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/904cc981366893caf0e38ec32dc3807b902e07a8/proofs/ReconstructionConjecture.reconstruction_conjecture.R1.H1.R1.H2.R2.H2.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/440690 (via LTS Wiki)
namespace HKOSNoFlanks

noncomputable section

open SimpleGraph ReconstructionConjecture Finset
open scoped Classical

/- ### Section 1: Kelly degree and neighbor-degree multiset reconstruction -/

lemma ncard_dirEdges_iso {X Y : Type*} {K1 : SimpleGraph X} {K2 : SimpleGraph Y}
    (f : K1 ≃g K2) :
    {p : X × X | K1.Adj p.1 p.2}.ncard = {q : Y × Y | K2.Adj q.1 q.2}.ncard := by
  let ef : X × X ≃ Y × Y := Equiv.prodCongr f.toEquiv f.toEquiv
  have himg : ef '' {p : X × X | K1.Adj p.1 p.2} = {q : Y × Y | K2.Adj q.1 q.2} := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩; exact f.map_rel_iff.mpr hp
    · intro hq; exact ⟨ef.symm q, f.symm.map_rel_iff.mpr hq, ef.apply_symm_apply q⟩
  rw [← himg, Set.ncard_image_of_injective _ ef.injective]

lemma kelly_degrees_eq {n : ℕ} (hn : 3 ≤ n) (G H : SimpleGraph (Fin n))
    (σ : Fin n ≃ Fin n)
    (cards : ∀ v : Fin n, Nonempty (G.induce {v}ᶜ ≃g H.induce {σ v}ᶜ)) :
    ∀ v : Fin n, G.degree v = H.degree (σ v) := by
  let adjF (K : SimpleGraph (Fin n)) : Finset (Fin n × Fin n) :=
    Finset.univ.filter (fun p => K.Adj p.1 p.2)
  let cardDel (K : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
    {q : ({v}ᶜ : Set (Fin n)) × ({v}ᶜ : Set (Fin n)) | (K.induce {v}ᶜ).Adj q.1 q.2}.ncard
  have hcardDel_eq : ∀ (K : SimpleGraph (Fin n)) (v : Fin n),
      cardDel K v = ((adjF K).filter (fun p => p.1 ≠ v ∧ p.2 ≠ v)).card := by
    intro K v
    let emb : ({v}ᶜ : Set (Fin n)) × ({v}ᶜ : Set (Fin n)) → Fin n × Fin n :=
      fun q => (q.1.1, q.2.1)
    have hemb_inj : Function.Injective emb := by
      intro ⟨⟨a1, _⟩, ⟨b1, _⟩⟩ ⟨⟨a2, _⟩, ⟨b2, _⟩⟩ hq
      have h1 : a1 = a2 := congrArg Prod.fst hq
      have h2 : b1 = b2 := congrArg Prod.snd hq
      subst h1; subst h2; rfl
    have himg : emb '' {q : ({v}ᶜ : Set (Fin n)) × ({v}ᶜ : Set (Fin n)) |
        (K.induce {v}ᶜ).Adj q.1 q.2} =
        (((adjF K).filter (fun p => p.1 ≠ v ∧ p.2 ≠ v) : Finset (Fin n × Fin n)) :
          Set (Fin n × Fin n)) := by
      ext p; constructor
      · rintro ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hab, rfl⟩
        simp only [Finset.mem_coe, Finset.mem_filter, adjF, Finset.mem_univ, true_and]
        exact ⟨hab, ha, hb⟩
      · intro hp
        simp only [Finset.mem_coe, Finset.mem_filter, adjF, Finset.mem_univ, true_and] at hp
        exact ⟨⟨⟨p.1, hp.2.1⟩, ⟨p.2, hp.2.2⟩⟩, hp.1, rfl⟩
    change {q : ({v}ᶜ : Set (Fin n)) × ({v}ᶜ : Set (Fin n)) | (K.induce {v}ᶜ).Adj q.1 q.2}.ncard = _
    rw [← Set.ncard_image_of_injective _ hemb_inj, himg, Set.ncard_coe_finset]
  have hdeg_card : ∀ (K : SimpleGraph (Fin n)) (v : Fin n),
      cardDel K v + 2 * K.degree v = (adjF K).card := by
    intro K v
    rw [hcardDel_eq]
    have hsplit := (Finset.card_filter_add_card_filter_not (s := adjF K)
      (p := fun p => p.1 ≠ v ∧ p.2 ≠ v)).symm
    let S1 := (adjF K).filter (fun p => p.1 = v)
    let S2 := (adjF K).filter (fun p => p.2 = v)
    have hunion : (adjF K).filter (fun p => ¬ (p.1 ≠ v ∧ p.2 ≠ v)) = S1 ∪ S2 := by
      ext p; simp only [S1, S2, Finset.mem_filter, Finset.mem_union]; tauto
    have hdisj : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [S1, S2, adjF, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      have h := hp1.1; rw [hp1.2, hp2.2] at h; exact K.loopless.irrefl v h
    have hS1 : S1.card = K.degree v := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
      · intro p hp; simp only [S1, adjF, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rw [SimpleGraph.mem_neighborFinset]; exact hp.2 ▸ hp.1
      · intro p1 hp1 p2 hp2 h; simp only [S1, Finset.mem_filter] at hp1 hp2
        exact Prod.ext (hp1.2.trans hp2.2.symm) h
      · intro u hu; rw [SimpleGraph.mem_neighborFinset] at hu
        exact ⟨(v, u), by simp [S1, adjF, hu], rfl⟩
    have hS2 : S2.card = K.degree v := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p hp; simp only [S2, adjF, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rw [SimpleGraph.mem_neighborFinset]; exact (hp.2 ▸ hp.1).symm
      · intro p1 hp1 p2 hp2 h; simp only [S2, Finset.mem_filter] at hp1 hp2
        exact Prod.ext h (hp1.2.trans hp2.2.symm)
      · intro u hu; rw [SimpleGraph.mem_neighborFinset] at hu
        exact ⟨(u, v), by simp [S2, adjF, hu.symm], rfl⟩
    rw [hunion, Finset.card_union_of_disjoint hdisj, hS1, hS2] at hsplit
    omega
  have hsum_deg : ∀ (K : SimpleGraph (Fin n)), ∑ v : Fin n, K.degree v = (adjF K).card := by
    intro K
    have h1 : ∀ v : Fin n, K.degree v = ((adjF K).filter (fun p => p.1 = v)).card := by
      intro v; rw [← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun u _ => (v, u)) ?_ ?_ ?_
      · intro u hu; rw [SimpleGraph.mem_neighborFinset] at hu; simp [adjF, hu]
      · intro _ _ _ _ h; exact congrArg Prod.snd h
      · intro p hp; simp only [adjF, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact ⟨p.2, (SimpleGraph.mem_neighborFinset K v p.2).mpr (hp.2 ▸ hp.1), Prod.ext hp.2.symm rfl⟩
    simp_rw [h1]
    exact (Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := adjF K) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)).symm
  have hsum_del : ∀ (K : SimpleGraph (Fin n)),
      ∑ v : Fin n, cardDel K v = (n - 2) * (adjF K).card := by
    intro K
    have htot : ∑ v : Fin n, (cardDel K v + 2 * K.degree v) = n * (adjF K).card := by
      simp_rw [hdeg_card K, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_deg] at htot
    have hmul : (n - 2) * (adjF K).card + 2 * (adjF K).card = n * (adjF K).card := by
      rw [← add_mul, Nat.sub_add_cancel (by omega)]
    omega
  have hcard_eq : ∀ v : Fin n, cardDel G v = cardDel H (σ v) := fun v => by
    rcases cards v with ⟨f⟩; exact ncard_dirEdges_iso f
  have hsum_eq : ∑ v : Fin n, cardDel G v = ∑ w : Fin n, cardDel H w := by
    calc ∑ v : Fin n, cardDel G v = ∑ v : Fin n, cardDel H (σ v) :=
          Finset.sum_congr rfl fun v _ => hcard_eq v
      _ = ∑ w : Fin n, cardDel H w := Equiv.sum_comp σ (cardDel H)
  rw [hsum_del G, hsum_del H] at hsum_eq
  have hE_eq : (adjF G).card = (adjF H).card := Nat.eq_of_mul_eq_mul_left (by omega) hsum_eq
  intro v; have := hdeg_card G v; have := hdeg_card H (σ v); have := hcard_eq v; omega

lemma degree_induce_compl {n : ℕ} (K : SimpleGraph (Fin n)) (v : Fin n) (x : ({v}ᶜ : Set (Fin n)))
    [inst1 : Fintype ((K.induce ({v}ᶜ : Set (Fin n))).neighborSet x)]
    [inst2 : Fintype (K.neighborSet x.1)] :
    @SimpleGraph.degree _ (K.induce ({v}ᶜ : Set (Fin n))) x inst1 =
      if K.Adj v x.1 then @SimpleGraph.degree _ K x.1 inst2 - 1 else @SimpleGraph.degree _ K x.1 inst2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  have hbij : ((K.induce ({v}ᶜ : Set (Fin n))).neighborFinset x).card =
      ((K.neighborFinset x.1).erase v).card := by
    refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
    · intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy
      exact Finset.mem_erase.mpr ⟨y.2, (SimpleGraph.mem_neighborFinset K x.1 y.1).mpr hy⟩
    · intro y1 _ y2 _ h; exact Subtype.ext h
    · intro u hu
      obtain ⟨huv, hxu⟩ := Finset.mem_erase.mp hu
      rw [SimpleGraph.mem_neighborFinset] at hxu
      exact ⟨⟨u, huv⟩, (SimpleGraph.mem_neighborFinset _ x ⟨u, huv⟩).mpr hxu, rfl⟩
  rw [hbij]
  split_ifs with hadj
  · exact Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset K x.1 v).mpr hadj.symm)
  · rw [Finset.erase_eq_of_notMem (by rw [SimpleGraph.mem_neighborFinset]; exact fun h => hadj h.symm)]

lemma kelly_nbhd_deg_count_eq {n : ℕ} (hn : 3 ≤ n) (G H : SimpleGraph (Fin n))
    (σ : Fin n ≃ Fin n)
    (cards : ∀ v : Fin n, Nonempty (G.induce {v}ᶜ ≃g H.induce {σ v}ᶜ))
    (v : Fin n) (d : ℕ) :
    ((G.neighborFinset v).filter (fun u => G.degree u = d)).card =
      ((H.neighborFinset (σ v)).filter (fun w => H.degree w = d)).card := by
  have hdeg := kelly_degrees_eq hn G H σ cards
  have hcnt_all : ∀ k : ℕ,
      (Finset.univ.filter (fun u : Fin n => G.degree u = k)).card =
      (Finset.univ.filter (fun w : Fin n => H.degree w = k)).card := by
    intro k
    refine Finset.card_bij (fun u _ => σ u) ?_ ?_ ?_
    · intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact (hdeg u).symm.trans hu
    · intro u1 _ u2 _ h; exact σ.injective h
    · intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      refine ⟨σ.symm w, ?_, σ.apply_symm_apply w⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have := hdeg (σ.symm w); rw [σ.apply_symm_apply] at this; exact this.trans hw
  have hcnt_del : ∀ k : ℕ,
      (Finset.univ.filter (fun x : ({v}ᶜ : Set (Fin n)) =>
        (G.induce ({v}ᶜ : Set (Fin n))).degree x = k)).card =
      (Finset.univ.filter (fun y : ({σ v}ᶜ : Set (Fin n)) =>
        (H.induce ({σ v}ᶜ : Set (Fin n))).degree y = k)).card := by
    intro k
    rcases cards v with ⟨f⟩
    refine Finset.card_bij (fun x _ => f x) ?_ ?_ ?_
    · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [f.degree_eq x]; exact hx
    · intro x1 _ x2 _ h; exact f.injective h
    · intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨f.symm y, ?_, f.apply_symm_apply y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← f.degree_eq (f.symm y), f.apply_symm_apply]; exact hy
  have hrel : ∀ (K : SimpleGraph (Fin n)) (u0 : Fin n) (k : ℕ),
      (Finset.univ.filter (fun x : ({u0}ᶜ : Set (Fin n)) =>
        (K.induce ({u0}ᶜ : Set (Fin n))).degree x = k)).card +
      ((K.neighborFinset u0).filter (fun u => K.degree u = k)).card +
      (if K.degree u0 = k then 1 else 0) =
      (Finset.univ.filter (fun u : Fin n => K.degree u = k)).card +
      ((K.neighborFinset u0).filter (fun u => K.degree u = k + 1)).card := by
    intro K u0 k
    let A := Finset.univ.filter (fun u : Fin n => u ≠ u0 ∧ ¬ K.Adj u0 u ∧ K.degree u = k)
    let B := (K.neighborFinset u0).filter (fun u => K.degree u = k + 1)
    let C := (K.neighborFinset u0).filter (fun u => K.degree u = k)
    let D := Finset.univ.filter (fun u : Fin n => u = u0 ∧ K.degree u = k)
    have hdel : (Finset.univ.filter (fun x : ({u0}ᶜ : Set (Fin n)) =>
        (K.induce ({u0}ᶜ : Set (Fin n))).degree x = k)).card = (A ∪ B).card := by
      refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        rw [degree_induce_compl] at hx
        simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          SimpleGraph.mem_neighborFinset]
        split_ifs at hx with hadj
        · right
          have hpos : 0 < K.degree x.1 := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            exact Finset.card_pos.mpr ⟨u0, (SimpleGraph.mem_neighborFinset K x.1 u0).mpr hadj.symm⟩
          exact ⟨hadj, by omega⟩
        · left; exact ⟨x.2, hadj, hx⟩
      · intro x1 _ x2 _ h; exact Subtype.ext h
      · intro u hu
        simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          SimpleGraph.mem_neighborFinset] at hu
        rcases hu with ⟨hne, hna, hdk⟩ | ⟨hadj, hdk⟩
        · refine ⟨⟨u, hne⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [degree_induce_compl, if_neg hna]; exact hdk
        · refine ⟨⟨u, (K.ne_of_adj hadj).symm⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hdk' : K.degree u = k + 1 := hdk
          rw [degree_induce_compl, if_pos hadj]; change K.degree u - 1 = k; omega
    have hdisjAB : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro u huA huB
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and,
        SimpleGraph.mem_neighborFinset] at huA huB
      exact huA.2.1 huB.1
    have hall : Finset.univ.filter (fun u : Fin n => K.degree u = k) = A ∪ C ∪ D := by
      ext u
      simp only [A, C, D, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        SimpleGraph.mem_neighborFinset]
      by_cases hu0 : u = u0
      · subst hu0; simp
      · by_cases hadj : K.Adj u0 u <;> simp [hu0, hadj]
    have hdisjAC : Disjoint A C := by
      rw [Finset.disjoint_left]; intro u huA huC
      simp only [A, C, Finset.mem_filter, Finset.mem_univ, true_and,
        SimpleGraph.mem_neighborFinset] at huA huC
      exact huA.2.1 huC.1
    have hdisjACD : Disjoint (A ∪ C) D := by
      rw [Finset.disjoint_left]; intro u huAC huD
      simp only [A, C, D, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        SimpleGraph.mem_neighborFinset] at huAC huD
      rcases huAC with ⟨hne, _, _⟩ | ⟨hadj, _⟩
      · exact hne huD.1
      · rw [huD.1] at hadj; exact K.loopless.irrefl u0 hadj
    have hD : D.card = if K.degree u0 = k then 1 else 0 := by
      split_ifs with h
      · have : D = {u0} := by
          ext u; simp only [D, Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton, true_and]
          constructor
          · exact And.left
          · rintro rfl; exact ⟨rfl, h⟩
        rw [this, Finset.card_singleton]
      · have : D = ∅ := by
          ext u; simp only [D, Finset.mem_filter, Finset.mem_univ, Finset.notMem_empty, true_and,
            iff_false, not_and]
          rintro rfl; exact h
        rw [this, Finset.card_empty]
    rw [hdel, Finset.card_union_of_disjoint hdisjAB, hall, Finset.card_union_of_disjoint hdisjACD,
      Finset.card_union_of_disjoint hdisjAC, hD]
    change A.card + B.card + C.card + (if K.degree u0 = k then 1 else 0) =
      A.card + C.card + (if K.degree u0 = k then 1 else 0) + B.card
    omega
  -- Downward induction from n to d
  have hdown : ∀ m : ℕ, ∀ k : ℕ, n - m ≤ k →
      ((G.neighborFinset v).filter (fun u => G.degree u = k)).card =
      ((H.neighborFinset (σ v)).filter (fun w => H.degree w = k)).card := by
    intro m
    induction m with
    | zero =>
      intro k hk
      have hG0 : ((G.neighborFinset v).filter (fun u => G.degree u = k)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro u _ hdu
        have hlt : G.degree u < n := by
          have := G.degree_lt_card_verts u; simpa using this
        omega
      have hH0 : ((H.neighborFinset (σ v)).filter (fun w => H.degree w = k)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro w _ hdw
        have hlt : H.degree w < n := by
          have := H.degree_lt_card_verts w; simpa using this
        omega
      rw [hG0, hH0]
    | succ m ih =>
      intro k hk
      have hnext := ih (k + 1) (by omega)
      have hG := hrel G v k
      have hH := hrel H (σ v) k
      have hd1 := hcnt_del k
      have hd2 := hcnt_all k
      have hdv := hdeg v
      rw [hdv] at hG
      omega
  exact hdown n d (by omega)

/- ### Section 4: Polymorphic HKOS Structural Theory (Vmax, Sides, Coating, Span, Bulk, Flanks) -/

section PolyHKOS

variable {V : Type*} [Fintype V] [DecidableEq V]

structure PIntervalRep (G : SimpleGraph V) where
  l : V → ℝ
  r : V → ℝ
  hlr : ∀ v, l v ≤ r v
  hadj : ∀ x y, G.Adj x y ↔ x ≠ y ∧ l x ≤ r y ∧ l y ≤ r x

def PIntervalRep.induce {G : SimpleGraph V} (I : PIntervalRep G) (S : Set V) :
    PIntervalRep (G.induce S) where
  l x := I.l x.1
  r x := I.r x.1
  hlr x := I.hlr x.1
  hadj x y := by
    change G.Adj x.1 y.1 ↔ x ≠ y ∧ I.l x.1 ≤ I.r y.1 ∧ I.l y.1 ≤ I.r x.1
    simp only [I.hadj, ne_eq, Subtype.ext_iff]

def pClosedNbhd (G : SimpleGraph V) (v : V) : Finset V :=
  insert v (G.neighborFinset v)

def pClosedNbhdSet (G : SimpleGraph V) (S : Finset V) : Finset V :=
  S.biUnion (pClosedNbhd G)

lemma mem_pClosedNbhd (G : SimpleGraph V) (v x : V) :
    x ∈ pClosedNbhd G v ↔ x = v ∨ G.Adj v x := by
  simp [pClosedNbhd, SimpleGraph.mem_neighborFinset]

lemma mem_pClosedNbhd_overlap {G : SimpleGraph V} (I : PIntervalRep G) (v x : V) :
    x ∈ pClosedNbhd G v ↔ I.l v ≤ I.r x ∧ I.l x ≤ I.r v := by
  rw [mem_pClosedNbhd]
  by_cases h : x = v
  · subst h; simp [I.hlr]
  · rw [I.hadj v x]
    exact ⟨fun h1 => h1.elim (fun heq => (h heq).elim) (fun ⟨_, h2, h3⟩ => ⟨h2, h3⟩),
           fun ⟨h2, h3⟩ => Or.inr ⟨Ne.symm h, h2, h3⟩⟩

lemma mem_pClosedNbhdSet (G : SimpleGraph V) (S : Finset V) (x : V) :
    x ∈ pClosedNbhdSet G S ↔ ∃ s ∈ S, x = s ∨ G.Adj s x := by
  simp [pClosedNbhdSet, mem_pClosedNbhd]

def PIsTidy {G : SimpleGraph V} (I : PIntervalRep G) : Prop :=
  ∀ (v : V) (M : Finset V), M.Nonempty →
    pClosedNbhd G v ⊆ pClosedNbhdSet G M →
    (∃ m ∈ M, I.l m ≤ I.l v) ∧ (∃ m ∈ M, I.r v ≤ I.r m)

lemma pExists_tidy {G : SimpleGraph V} (I0 : PIntervalRep G) :
    ∃ I : PIntervalRep G, PIsTidy I := by
  let ep (I : PIntervalRep G) : Finset ℝ := Finset.univ.image I.l ∪ Finset.univ.image I.r
  suffices h : ∀ k : ℕ, ∀ I : PIntervalRep G, (ep I).card ≤ k → ∃ I' : PIntervalRep G, PIsTidy I' by
    exact h (ep I0).card I0 le_rfl
  intro k
  induction k with
  | zero =>
    intro I h0
    refine ⟨I, fun v M hM _ => ?_⟩
    exfalso
    have : I.l v ∈ ep I := Finset.mem_union_left _ (Finset.mem_image_of_mem I.l (Finset.mem_univ v))
    have hpos : 0 < (ep I).card := Finset.card_pos.mpr ⟨I.l v, this⟩
    omega
  | succ k ih =>
    intro I hk
    by_cases htidy : PIsTidy I
    · exact ⟨I, htidy⟩
    · simp only [PIsTidy] at htidy
      push Not at htidy
      obtain ⟨v, M, hM, hsub, hbad⟩ := htidy
      by_cases hleft : ¬ (∃ m ∈ M, I.l m ≤ I.l v)
      · push Not at hleft
        obtain ⟨m0, hm0M, hm0_min⟩ := Finset.exists_min_image M I.l hM
        let L := I.l m0
        have hvL : I.l v < L := hleft m0 hm0M
        have hno_r : ∀ u : V, ¬ (I.l v ≤ I.r u ∧ I.r u < L) := by
          intro u ⟨h1, h2⟩
          have hvM : v ∈ pClosedNbhdSet G M := hsub ((mem_pClosedNbhd G v v).mpr (Or.inl rfl))
          rw [mem_pClosedNbhdSet] at hvM
          obtain ⟨m1, hm1M, hm1v⟩ := hvM
          have hLrv : L ≤ I.r v := by
            have hLm1 : L ≤ I.l m1 := hm0_min m1 hm1M
            have hm1rv : I.l m1 ≤ I.r v := ((mem_pClosedNbhd_overlap I m1 v).mp
              ((mem_pClosedNbhd G m1 v).mpr hm1v)).1
            linarith
          have huM : u ∈ pClosedNbhdSet G M := by
            apply hsub
            rw [mem_pClosedNbhd_overlap I v u]
            exact ⟨h1, by linarith [I.hlr u]⟩
          rw [mem_pClosedNbhdSet] at huM
          obtain ⟨m2, hm2M, hm2u⟩ := huM
          have hLm2 : L ≤ I.l m2 := hm0_min m2 hm2M
          have hm2ru : I.l m2 ≤ I.r u := ((mem_pClosedNbhd_overlap I m2 u).mp
            ((mem_pClosedNbhd G m2 u).mpr hm2u)).1
          linarith
        let l' : V → ℝ := fun w => if I.l w = I.l v then L else I.l w
        have hlr' : ∀ w, l' w ≤ I.r w := by
          intro w; dsimp only [l']; split_ifs with hw
          · by_contra hlt; push Not at hlt; exact hno_r w ⟨by rw [← hw]; exact I.hlr w, hlt⟩
          · exact I.hlr w
        have hadj' : ∀ x y, G.Adj x y ↔ x ≠ y ∧ l' x ≤ I.r y ∧ l' y ≤ I.r x := by
          intro x y; rw [I.hadj x y]; constructor
          · rintro ⟨hne, h1, h2⟩; refine ⟨hne, ?_, ?_⟩
            · dsimp only [l']; split_ifs with hx
              · by_contra hlt; push Not at hlt; exact hno_r y ⟨hx ▸ h1, hlt⟩
              · exact h1
            · dsimp only [l']; split_ifs with hy
              · by_contra hlt; push Not at hlt; exact hno_r x ⟨hy ▸ h2, hlt⟩
              · exact h2
          · rintro ⟨hne, h1, h2⟩; refine ⟨hne, ?_, ?_⟩
            · dsimp only [l'] at h1
              split_ifs at h1 with hx
              · linarith
              · exact h1
            · dsimp only [l'] at h2
              split_ifs at h2 with hy
              · linarith
              · exact h2
        let I' : PIntervalRep G := ⟨l', I.r, hlr', hadj'⟩
        have hsub_ep : ep I' ⊆ (ep I).erase (I.l v) := by
          intro t ht; refine Finset.mem_erase.mpr ⟨?_, ?_⟩
          · intro hteq; subst hteq
            simp only [ep, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at ht
            rcases ht with ⟨w, hw⟩ | ⟨w, hw⟩
            · dsimp only [I', l'] at hw
              split_ifs at hw with h
              · linarith
              · exact h hw
            · exact hno_r w ⟨hw.symm.le, by rw [hw]; exact hvL⟩
          · simp only [ep, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at ht ⊢
            rcases ht with ⟨w, hw⟩ | ⟨w, hw⟩
            · dsimp only [I', l'] at hw; split_ifs at hw with h
              · left; exact ⟨m0, hw⟩
              · left; exact ⟨w, hw⟩
            · right; exact ⟨w, hw⟩
        have hlt_ep : (ep I').card ≤ k := by
          have hmem : I.l v ∈ ep I := Finset.mem_union_left _ (Finset.mem_image_of_mem I.l (Finset.mem_univ v))
          have hle := Finset.card_le_card hsub_ep
          rw [Finset.card_erase_of_mem hmem] at hle; omega
        exact ih I' hlt_ep
      · push Not at hleft
        have hright : ∀ m ∈ M, I.r m < I.r v := hbad hleft
        obtain ⟨m0, hm0M, hm0_max⟩ := Finset.exists_max_image M I.r hM
        let R := I.r m0
        have hvR : R < I.r v := hright m0 hm0M
        have hno_l : ∀ u : V, ¬ (R < I.l u ∧ I.l u ≤ I.r v) := by
          intro u ⟨h1, h2⟩
          have hvM : v ∈ pClosedNbhdSet G M := hsub ((mem_pClosedNbhd G v v).mpr (Or.inl rfl))
          rw [mem_pClosedNbhdSet] at hvM
          obtain ⟨m1, hm1M, hm1v⟩ := hvM
          have hlvR : I.l v ≤ R := by
            have hm1R : I.r m1 ≤ R := hm0_max m1 hm1M
            have hlvm1 : I.l v ≤ I.r m1 := ((mem_pClosedNbhd_overlap I m1 v).mp
              ((mem_pClosedNbhd G m1 v).mpr hm1v)).2
            linarith
          have huM : u ∈ pClosedNbhdSet G M := by
            apply hsub
            rw [mem_pClosedNbhd_overlap I v u]
            exact ⟨by linarith [I.hlr u], h2⟩
          rw [mem_pClosedNbhdSet] at huM
          obtain ⟨m2, hm2M, hm2u⟩ := huM
          have hm2R : I.r m2 ≤ R := hm0_max m2 hm2M
          have hlum2 : I.l u ≤ I.r m2 := ((mem_pClosedNbhd_overlap I m2 u).mp
            ((mem_pClosedNbhd G m2 u).mpr hm2u)).2
          linarith
        let r' : V → ℝ := fun w => if I.r w = I.r v then R else I.r w
        have hlr' : ∀ w, I.l w ≤ r' w := by
          intro w; dsimp only [r']; split_ifs with hw
          · by_contra hlt; push Not at hlt; exact hno_l w ⟨hlt, by rw [← hw]; exact I.hlr w⟩
          · exact I.hlr w
        have hadj' : ∀ x y, G.Adj x y ↔ x ≠ y ∧ I.l x ≤ r' y ∧ I.l y ≤ r' x := by
          intro x y; rw [I.hadj x y]; constructor
          · rintro ⟨hne, h1, h2⟩; refine ⟨hne, ?_, ?_⟩
            · dsimp only [r']; split_ifs with hy
              · by_contra hlt; push Not at hlt; exact hno_l x ⟨hlt, hy ▸ h1⟩
              · exact h1
            · dsimp only [r']; split_ifs with hx
              · by_contra hlt; push Not at hlt; exact hno_l y ⟨hlt, hx ▸ h2⟩
              · exact h2
          · rintro ⟨hne, h1, h2⟩; refine ⟨hne, ?_, ?_⟩
            · dsimp only [r'] at h1
              split_ifs at h1 with hy
              · linarith
              · exact h1
            · dsimp only [r'] at h2
              split_ifs at h2 with hx
              · linarith
              · exact h2
        let I' : PIntervalRep G := ⟨I.l, r', hlr', hadj'⟩
        have hsub_ep : ep I' ⊆ (ep I).erase (I.r v) := by
          intro t ht; refine Finset.mem_erase.mpr ⟨?_, ?_⟩
          · intro hteq; subst hteq
            simp only [ep, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at ht
            rcases ht with ⟨w, hw⟩ | ⟨w, hw⟩
            · exact hno_l w ⟨by rw [hw]; exact hvR, hw.le⟩
            · dsimp only [I', r'] at hw
              split_ifs at hw with h
              · linarith
              · exact h hw
          · simp only [ep, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at ht ⊢
            rcases ht with ⟨w, hw⟩ | ⟨w, hw⟩
            · left; exact ⟨w, hw⟩
            · dsimp only [I', r'] at hw; split_ifs at hw with h
              · right; exact ⟨m0, hw⟩
              · right; exact ⟨w, hw⟩
        have hlt_ep : (ep I').card ≤ k := by
          have hmem : I.r v ∈ ep I := Finset.mem_union_right _ (Finset.mem_image_of_mem I.r (Finset.mem_univ v))
          have hle := Finset.card_le_card hsub_ep
          rw [Finset.card_erase_of_mem hmem] at hle; omega
        exact ih I' hlt_ep

def pMaxDeg (G : SimpleGraph V) : ℕ :=
  if h : (Finset.univ : Finset V).Nonempty then
    (Finset.univ.image (fun v => G.degree v)).max' (Finset.image_nonempty.mpr h)
  else 0

omit [DecidableEq V] in
lemma degree_le_pMaxDeg (G : SimpleGraph V) (v : V) : G.degree v ≤ pMaxDeg G := by
  have hne : (Finset.univ : Finset V).Nonempty := ⟨v, Finset.mem_univ v⟩
  simp only [pMaxDeg, dif_pos hne]
  exact Finset.le_max' (Finset.univ.image (fun u => G.degree u)) (G.degree v)
    (Finset.mem_image_of_mem (fun u => G.degree u) (Finset.mem_univ v))

def pVmax (G : SimpleGraph V) : Finset V :=
  Finset.univ.filter (fun v => G.degree v = pMaxDeg G)

omit [DecidableEq V] in
lemma pVmax_nonempty [Nonempty V] (G : SimpleGraph V) : (pVmax G).Nonempty := by
  have hne : (Finset.univ : Finset V).Nonempty := Finset.univ_nonempty
  have hmem := Finset.max'_mem (Finset.univ.image (fun v => G.degree v)) (Finset.image_nonempty.mpr hne)
  obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hmem
  exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, by simp only [pMaxDeg, dif_pos hne]; exact hv⟩⟩

omit [DecidableEq V] in
lemma mem_pVmax_iff (G : SimpleGraph V) (v : V) :
    v ∈ pVmax G ↔ ∀ u : V, G.degree u ≤ G.degree v := by
  simp only [pVmax, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h u; rw [h]; exact degree_le_pMaxDeg G u
  · intro h
    have hne : (Finset.univ : Finset V).Nonempty := ⟨v, Finset.mem_univ v⟩
    have hle : G.degree v ≤ pMaxDeg G := degree_le_pMaxDeg G v
    have hge : pMaxDeg G ≤ G.degree v := by
      simp only [pMaxDeg, dif_pos hne]
      rw [Finset.max'_le_iff]
      intro d hd; obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hd; exact h u
    omega

/- #### Sides and Flanks relation (HKOS §4.3) -/

def pSimStep (G : SimpleGraph V) (S : Finset V) (u w : V) : Prop :=
  u ∉ pClosedNbhdSet G S ∧ w ∉ pClosedNbhdSet G S ∧
  (pClosedNbhd G u ∩ pClosedNbhd G w).Nonempty

def pSideEqv (G : SimpleGraph V) (S : Finset V) : V → V → Prop :=
  Relation.EqvGen (pSimStep G S)

lemma pClosedNbhdSet_connected_iff {G : SimpleGraph V} (I : PIntervalRep G)
    {S : Finset V} (_hS : S.Nonempty) (hSconn : (G.induce (S : Set V)).Connected) :
    ∀ x : V, x ∈ pClosedNbhdSet G S ↔
      (∃ s ∈ S, I.l s ≤ I.r x) ∧ (∃ s ∈ S, I.l x ≤ I.r s) := by
  intro x
  constructor
  · intro hx
    rw [mem_pClosedNbhdSet] at hx
    obtain ⟨s, hs, hxs⟩ := hx
    have hov := (mem_pClosedNbhd_overlap I s x).mp ((mem_pClosedNbhd G s x).mpr hxs)
    exact ⟨⟨s, hs, hov.1⟩, ⟨s, hs, hov.2⟩⟩
  · rintro ⟨⟨s1, hs1, h1⟩, ⟨s2, hs2, h2⟩⟩
    by_contra hnot
    -- Split S into left of x (r s < l x) and right of x (r x < l s)
    have hdisj : ∀ s ∈ S, I.r s < I.l x ∨ I.r x < I.l s := by
      intro s hs
      have hna : x ∉ pClosedNbhd G s := fun h => hnot (Finset.mem_biUnion.mpr ⟨s, hs, h⟩)
      rw [mem_pClosedNbhd_overlap I s x] at hna
      push Not at hna
      by_cases hls : I.l s ≤ I.r x
      · left; exact hna hls
      · right; linarith
    -- s1 has l s1 <= r x, so NOT (r x < l s1), hence r s1 < l x!
    have hs1L : I.r s1 < I.l x := by
      rcases hdisj s1 hs1 with h | h
      · exact h
      · linarith
    -- s2 has l x <= r s2, so NOT (r s2 < l x), hence r x < l s2!
    have hs2R : I.r x < I.l s2 := by
      rcases hdisj s2 hs2 with h | h
      · linarith
      · exact h
    obtain ⟨p⟩ := hSconn ⟨s1, hs1⟩ ⟨s2, hs2⟩
    have hwalk : ∀ (a b : (S : Set V)) (q : (G.induce (S : Set V)).Walk a b),
        I.r a.1 < I.l x → I.r b.1 < I.l x := by
      intro a b q
      induction q with
      | nil => intro ha; exact ha
      | @cons u v w huv q' ih =>
        intro hu
        apply ih
        have hadj : G.Adj u.1 v.1 := huv
        have hov := (I.hadj u.1 v.1).mp hadj
        rcases hdisj v.1 v.2 with hvL | hvR
        · exact hvL
        · linarith [I.hlr x]
    have hbad := hwalk ⟨s1, hs1⟩ ⟨s2, hs2⟩ p hs1L
    linarith [I.hlr s2, I.hlr x]

lemma lem_flanks_sideEqv {G : SimpleGraph V} (I : PIntervalRep G) (hconn : G.Connected)
    {S : Finset V} (hS : S.Nonempty) (hSconn : (G.induce (S : Set V)).Connected) :
    let L := Finset.univ.filter (fun u : V => ∀ s ∈ S, I.r u < I.l s)
    let R := Finset.univ.filter (fun w : V => ∀ s ∈ S, I.r s < I.l w)
    (∀ x, x ∉ pClosedNbhdSet G S ↔ x ∈ L ∨ x ∈ R) ∧
    (∀ u1 ∈ L, ∀ u2 ∈ L, pSideEqv G S u1 u2) ∧
    (∀ w1 ∈ R, ∀ w2 ∈ R, pSideEqv G S w1 w2) ∧
    ((∃ s ∈ S, pMaxDeg G - 1 ≤ G.degree s) →
      ∀ u ∈ L, ∀ w ∈ R, ¬ pSideEqv G S u w) := by
  intro L R
  have hpart : ∀ x, x ∉ pClosedNbhdSet G S ↔ x ∈ L ∨ x ∈ R := by
    intro x
    rw [pClosedNbhdSet_connected_iff I hS hSconn x]
    simp only [L, R, Finset.mem_filter, Finset.mem_univ, true_and]
    push Not
    constructor
    · intro h
      by_cases h1 : ∀ s ∈ S, I.r x < I.l s
      · left; exact h1
      · push Not at h1
        right; exact h h1
    · rintro (hL | hR) ⟨s1, hs1, h1⟩
      · linarith [hL s1 hs1]
      · exact hR
  have hL_disj_N : ∀ u ∈ L, u ∉ pClosedNbhdSet G S := fun u hu => (hpart u).mpr (Or.inl hu)
  have hR_disj_N : ∀ w ∈ R, w ∉ pClosedNbhdSet G S := fun w hw => (hpart w).mpr (Or.inr hw)
  -- Helper: left side equivalence via shortest path having at most one vertex in N[S]
  have hL_eqv : ∀ u1 ∈ L, ∀ u2 ∈ L, pSideEqv G S u1 u2 := by
    intro u1 hu1 u2 hu2
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u1 u2
    -- Pick x0 in pClosedNbhdSet G S minimizing I.l
    have hNSne : (pClosedNbhdSet G S).Nonempty := by
      obtain ⟨s, hs⟩ := hS
      exact ⟨s, (mem_pClosedNbhdSet G S s).mpr ⟨s, hs, Or.inl rfl⟩⟩
    obtain ⟨x0, hx0NS, hx0_min⟩ := Finset.exists_min_image (pClosedNbhdSet G S) I.l hNSne
    -- Every vertex of L adjacent to any vertex of N[S] is adjacent to x0!
    have hx0_dom : ∀ u ∈ L, ∀ y ∈ pClosedNbhdSet G S, G.Adj u y → G.Adj u x0 := by
      intro u huL y hyNS huy
      have hne : u ≠ x0 := fun h => hL_disj_N u huL (h ▸ hx0NS)
      rw [I.hadj] at huy ⊢
      refine ⟨hne, ?_, ?_⟩
      · have hmin := hx0_min y hyNS
        have hx0_r : ∃ s ∈ S, I.l s ≤ I.r x0 := ((pClosedNbhdSet_connected_iff I hS hSconn x0).mp hx0NS).1
        obtain ⟨s, hs, hls⟩ := hx0_r
        have hul : I.r u < I.l s := (Finset.mem_filter.mp huL).2 s hs
        linarith [I.hlr u]
      · have hmin := hx0_min y hyNS
        linarith [huy.2.2]
    -- Show any vertex of p in R cannot occur before hitting N[S], and p visits N[S] at most once!
    -- Even cleaner: prove by strong induction on Walk.length p that if p is a shortest walk from a ∈ L to b ∈ L,
    -- then pSideEqv G S a b!
    suffices hwalk : ∀ k : ℕ, ∀ (a b : V) (q : G.Walk a b),
        a ∈ L → b ∈ L → q.length ≤ k → q.length = G.dist a b → pSideEqv G S a b by
      exact hwalk p.length u1 u2 p hu1 hu2 le_rfl hp
    intro k
    induction k with
    | zero =>
      intro a b q _ _ hle _
      have h0 : q.length = 0 := by omega
      cases q with
      | nil => exact Relation.EqvGen.refl a
      | cons _ _ => simp at h0
    | succ k ih =>
      intro a b q haL hbL hle hdist
      cases q with
      | nil => exact Relation.EqvGen.refl a
      | @cons _ v _ hav q1 =>
        have hdist1 : q1.length = G.dist v b := by
          have htri : G.dist a b ≤ G.dist a v + G.dist v b := hconn.dist_triangle
          have hv1 : G.dist a v ≤ 1 := by
            have : (SimpleGraph.Walk.cons hav .nil).length = 1 := rfl
            rw [← this]; exact SimpleGraph.dist_le _
          have hle1 : G.dist v b ≤ q1.length := SimpleGraph.dist_le q1
          simp only [SimpleGraph.Walk.length_cons] at hdist
          omega
        by_cases hvL : v ∈ L
        · have hstep : pSideEqv G S a v := Relation.EqvGen.rel a v
            ⟨hL_disj_N a haL, hL_disj_N v hvL, ⟨a, Finset.mem_inter.mpr
              ⟨(mem_pClosedNbhd G a a).mpr (Or.inl rfl), (mem_pClosedNbhd G v a).mpr (Or.inr hav.symm)⟩⟩⟩
          exact Relation.EqvGen.trans _ _ _ hstep
            (ih v b q1 hvL hbL (by simp only [SimpleGraph.Walk.length_cons] at hle; omega) hdist1)
        · -- v ∉ L. Since G.Adj a v and a ∈ L, v cannot be in R, so v ∈ N[S]!
          have hvNS : v ∈ pClosedNbhdSet G S := by
            by_contra hnot
            rcases (hpart v).mp hnot with hvL' | hvR
            · exact hvL hvL'
            · obtain ⟨s, hs⟩ := hS
              have ha_s := (Finset.mem_filter.mp haL).2 s hs
              have hv_s := (Finset.mem_filter.mp hvR).2 s hs
              have hov := (I.hadj a v).mp hav
              linarith [I.hlr s]
          -- Now q1 goes from v ∈ N[S] to b ∈ L!
          cases q1 with
          | nil => exact (hL_disj_N b hbL hvNS).elim
          | @cons _ w _ hvw q2 =>
            by_cases hwL : w ∈ L
            · have hstep : pSideEqv G S a w := Relation.EqvGen.rel a w
                ⟨hL_disj_N a haL, hL_disj_N w hwL, ⟨v, Finset.mem_inter.mpr
                  ⟨(mem_pClosedNbhd G a v).mpr (Or.inr hav), (mem_pClosedNbhd G w v).mpr (Or.inr hvw.symm)⟩⟩⟩
              have hdist2 : q2.length = G.dist w b := by
                have htri : G.dist v b ≤ G.dist v w + G.dist w b := hconn.dist_triangle
                have hw1 : G.dist v w ≤ 1 := by
                  have : (SimpleGraph.Walk.cons hvw .nil).length = 1 := rfl
                  rw [← this]; exact SimpleGraph.dist_le _
                have hle2 : G.dist w b ≤ q2.length := SimpleGraph.dist_le q2
                simp only [SimpleGraph.Walk.length_cons] at hdist1
                omega
              exact Relation.EqvGen.trans _ _ _ hstep
                (ih w b q2 hwL hbL (by simp only [SimpleGraph.Walk.length_cons] at hle; omega) hdist2)
            · -- w ∉ L! Look at the LAST vertex of q2 (from w to b ∈ L) that is NOT in L:
              -- Its successor z IS in L, and that vertex y is in N[S] (same argument: adj to z ∈ L)!
              -- Then a - x0 - z is a walk of length 2, shortening the walk from a to z (which had length ≥ 3)!
              exfalso
              have hlast : ∀ (c d : V) (r : G.Walk c d), c ∉ L → d ∈ L →
                  ∃ (y z : V) (r' : G.Walk z d), y ∈ pClosedNbhdSet G S ∧ z ∈ L ∧ G.Adj y z ∧
                    r'.length + 1 ≤ r.length := by
                intro c d r
                induction r with
                | nil => intro hc hd; exact (hc hd).elim
                | @cons u1 u2 _ hu12 r1 ihr =>
                  intro hu1 hd
                  by_cases hu2L : u2 ∈ L
                  · have hu1NS : u1 ∈ pClosedNbhdSet G S := by
                      by_contra hnot
                      rcases (hpart u1).mp hnot with h1 | h1
                      · exact hu1 h1
                      · obtain ⟨s, hs⟩ := hS
                        have := (Finset.mem_filter.mp hu2L).2 s hs
                        have := (Finset.mem_filter.mp h1).2 s hs
                        have := (I.hadj u1 u2).mp hu12
                        linarith [I.hlr s]
                    exact ⟨u1, u2, r1, hu1NS, hu2L, hu12, by simp⟩
                  · obtain ⟨y, z, r', hyNS, hzL, hyz, hrlen⟩ := ihr hu2L hd
                    exact ⟨y, z, r', hyNS, hzL, hyz, by simp only [SimpleGraph.Walk.length_cons]; omega⟩
              obtain ⟨y, z, r', hyNS, hzL, hyz, hrlen⟩ := hlast w b q2 hwL hbL
              have hax0 : G.Adj a x0 := hx0_dom a haL v hvNS hav
              have hzx0 : G.Adj z x0 := hx0_dom z hzL y hyNS hyz.symm
              let shortWalk : G.Walk a b :=
                SimpleGraph.Walk.cons hax0 (SimpleGraph.Walk.cons hzx0.symm r')
              have hle_short : G.dist a b ≤ shortWalk.length := SimpleGraph.dist_le shortWalk
              simp only [shortWalk, SimpleGraph.Walk.length_cons] at hle_short hdist
              omega
  -- Symmetric right side equivalence by reflecting intervals (-r, -l)
  have hR_eqv : ∀ w1 ∈ R, ∀ w2 ∈ R, pSideEqv G S w1 w2 := by
    let Iref : PIntervalRep G :=
      { l := fun v => -I.r v
        r := fun v => -I.l v
        hlr := fun v => neg_le_neg (I.hlr v)
        hadj := fun x y => by
          rw [I.hadj x y]; constructor <;> rintro ⟨hne, h1, h2⟩ <;> exact ⟨hne, by linarith, by linarith⟩ }
    -- Apply exact same argument with x0 maximizing I.r in N[S]
    intro w1 hw1 w2 hw2
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist w1 w2
    have hNSne : (pClosedNbhdSet G S).Nonempty := by
      obtain ⟨s, hs⟩ := hS
      exact ⟨s, (mem_pClosedNbhdSet G S s).mpr ⟨s, hs, Or.inl rfl⟩⟩
    obtain ⟨x0, hx0NS, hx0_max⟩ := Finset.exists_max_image (pClosedNbhdSet G S) I.r hNSne
    have hx0_dom : ∀ w ∈ R, ∀ y ∈ pClosedNbhdSet G S, G.Adj w y → G.Adj w x0 := by
      intro w hwR y hyNS hwy
      have hne : w ≠ x0 := fun h => hR_disj_N w hwR (h ▸ hx0NS)
      rw [I.hadj] at hwy ⊢
      refine ⟨hne, ?_, ?_⟩
      · have hmax := hx0_max y hyNS; linarith [hwy.2.1]
      · obtain ⟨s, hs, hrs⟩ := ((pClosedNbhdSet_connected_iff I hS hSconn x0).mp hx0NS).2
        have hws := (Finset.mem_filter.mp hwR).2 s hs
        linarith [I.hlr w]
    suffices hwalk : ∀ k : ℕ, ∀ (a b : V) (q : G.Walk a b),
        a ∈ R → b ∈ R → q.length ≤ k → q.length = G.dist a b → pSideEqv G S a b by
      exact hwalk p.length w1 w2 p hw1 hw2 le_rfl hp
    intro k
    induction k with
    | zero =>
      intro a b q _ _ hle _
      have h0 : q.length = 0 := by omega
      cases q with | nil => exact Relation.EqvGen.refl a | cons _ _ => simp at h0
    | succ k ih =>
      intro a b q haR hbR hle hdist
      cases q with
      | nil => exact Relation.EqvGen.refl a
      | @cons _ v _ hav q1 =>
        have hdist1 : q1.length = G.dist v b := by
          have htri : G.dist a b ≤ G.dist a v + G.dist v b := hconn.dist_triangle
          have hv1 : G.dist a v ≤ 1 := by
            have : (SimpleGraph.Walk.cons hav .nil).length = 1 := rfl
            rw [← this]; exact SimpleGraph.dist_le _
          have hle1 : G.dist v b ≤ q1.length := SimpleGraph.dist_le q1
          simp only [SimpleGraph.Walk.length_cons] at hdist; omega
        by_cases hvR : v ∈ R
        · have hstep : pSideEqv G S a v := Relation.EqvGen.rel a v
            ⟨hR_disj_N a haR, hR_disj_N v hvR, ⟨a, Finset.mem_inter.mpr
              ⟨(mem_pClosedNbhd G a a).mpr (Or.inl rfl), (mem_pClosedNbhd G v a).mpr (Or.inr hav.symm)⟩⟩⟩
          exact Relation.EqvGen.trans _ _ _ hstep
            (ih v b q1 hvR hbR (by simp only [SimpleGraph.Walk.length_cons] at hle; omega) hdist1)
        · have hvNS : v ∈ pClosedNbhdSet G S := by
            by_contra hnot
            rcases (hpart v).mp hnot with hvL | hvR'
            · obtain ⟨s, hs⟩ := hS
              have := (Finset.mem_filter.mp haR).2 s hs
              have := (Finset.mem_filter.mp hvL).2 s hs
              have := (I.hadj a v).mp hav
              linarith [I.hlr s]
            · exact hvR hvR'
          cases q1 with
          | nil => exact (hR_disj_N b hbR hvNS).elim
          | @cons _ w _ hvw q2 =>
            by_cases hwR : w ∈ R
            · have hstep : pSideEqv G S a w := Relation.EqvGen.rel a w
                ⟨hR_disj_N a haR, hR_disj_N w hwR, ⟨v, Finset.mem_inter.mpr
                  ⟨(mem_pClosedNbhd G a v).mpr (Or.inr hav), (mem_pClosedNbhd G w v).mpr (Or.inr hvw.symm)⟩⟩⟩
              have hdist2 : q2.length = G.dist w b := by
                have htri : G.dist v b ≤ G.dist v w + G.dist w b := hconn.dist_triangle
                have hw1 : G.dist v w ≤ 1 := by
                  have : (SimpleGraph.Walk.cons hvw .nil).length = 1 := rfl
                  rw [← this]; exact SimpleGraph.dist_le _
                have hle2 : G.dist w b ≤ q2.length := SimpleGraph.dist_le q2
                simp only [SimpleGraph.Walk.length_cons] at hdist1; omega
              exact Relation.EqvGen.trans _ _ _ hstep
                (ih w b q2 hwR hbR (by simp only [SimpleGraph.Walk.length_cons] at hle; omega) hdist2)
            · exfalso
              have hlast : ∀ (c d : V) (r : G.Walk c d), c ∉ R → d ∈ R →
                  ∃ (y z : V) (r' : G.Walk z d), y ∈ pClosedNbhdSet G S ∧ z ∈ R ∧ G.Adj y z ∧
                    r'.length + 1 ≤ r.length := by
                intro c d r
                induction r with
                | nil => intro hc hd; exact (hc hd).elim
                | @cons u1 u2 _ hu12 r1 ihr =>
                  intro hu1 hd
                  by_cases hu2R : u2 ∈ R
                  · have hu1NS : u1 ∈ pClosedNbhdSet G S := by
                      by_contra hnot
                      rcases (hpart u1).mp hnot with h1 | h1
                      · obtain ⟨s, hs⟩ := hS
                        have := (Finset.mem_filter.mp hu2R).2 s hs
                        have := (Finset.mem_filter.mp h1).2 s hs
                        have := (I.hadj u1 u2).mp hu12
                        linarith [I.hlr s]
                      · exact hu1 h1
                    exact ⟨u1, u2, r1, hu1NS, hu2R, hu12, by simp⟩
                  · obtain ⟨y, z, r', hyNS, hzR, hyz, hrlen⟩ := ihr hu2R hd
                    exact ⟨y, z, r', hyNS, hzR, hyz, by simp only [SimpleGraph.Walk.length_cons]; omega⟩
              obtain ⟨y, z, r', hyNS, hzR, hyz, hrlen⟩ := hlast w b q2 hwR hbR
              have hax0 : G.Adj a x0 := hx0_dom a haR v hvNS hav
              have hzx0 : G.Adj z x0 := hx0_dom z hzR y hyNS hyz.symm
              let shortWalk : G.Walk a b :=
                SimpleGraph.Walk.cons hax0 (SimpleGraph.Walk.cons hzx0.symm r')
              have hle_short : G.dist a b ≤ shortWalk.length := SimpleGraph.dist_le shortWalk
              simp only [shortWalk, SimpleGraph.Walk.length_cons] at hle_short hdist
              omega
  -- Part (ii): No cross-step between L and R when ∃ s ∈ S, maxDeg - 1 ≤ deg(s)
  refine ⟨hpart, hL_eqv, hR_eqv, ?_⟩
  rintro ⟨s, hsS, hds⟩ u huL w hwR heqv
  have hno_step : ∀ a b, pSimStep G S a b → (a ∈ L ↔ b ∈ L) := by
    have hno_cross : ∀ a ∈ L, ∀ b ∈ R, ¬ pSimStep G S a b := by
      intro a haL b hbR ⟨_, _, ⟨x, hx⟩⟩
      obtain ⟨hxa, hxb⟩ := Finset.mem_inter.mp hx
      have hxa' := (mem_pClosedNbhd_overlap I a x).mp hxa
      have hxb' := (mem_pClosedNbhd_overlap I b x).mp hxb
      have has := (Finset.mem_filter.mp haL).2 s hsS
      have hbs := (Finset.mem_filter.mp hbR).2 s hsS
      -- I.l x <= I.r a < I.l s <= I.r s < I.l b <= I.r x!
      have hne_xs : x ≠ s := by
        intro h; subst x; linarith [I.hlr s]
      have hne_xa : x ≠ a := by
        intro h; subst x; linarith [I.hlr a, I.hlr s]
      have hne_xb : x ≠ b := by
        intro h; subst x; linarith [I.hlr b, I.hlr s]
      have hsub : insert a (insert b (insert s ((G.neighborFinset s).erase x))) ⊆ G.neighborFinset x := by
        intro t ht
        rw [SimpleGraph.mem_neighborFinset]
        simp only [Finset.mem_insert, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at ht
        rcases ht with hta | htb | hts | ⟨htx, hst⟩
        · rw [hta, I.hadj]; exact ⟨hne_xa, by linarith, by linarith [I.hlr a]⟩
        · rw [htb, I.hadj]; exact ⟨hne_xb, by linarith [I.hlr b], by linarith⟩
        · rw [hts, I.hadj]; exact ⟨hne_xs, by linarith [I.hlr s], by linarith [I.hlr s]⟩
        · have hov := (I.hadj s t).mp hst
          rw [I.hadj]; exact ⟨htx.symm, by linarith, by linarith⟩
      have hca : a ∉ insert b (insert s ((G.neighborFinset s).erase x)) := by
        simp only [Finset.mem_insert, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
        push Not; refine ⟨?_, ?_, fun _ h => ?_⟩
        · intro h; subst a; linarith [I.hlr s, I.hlr b]
        · intro h; subst a; linarith [I.hlr s]
        · have := (I.hadj s a).mp h; linarith
      have hcb : b ∉ insert s ((G.neighborFinset s).erase x) := by
        simp only [Finset.mem_insert, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
        push Not; refine ⟨?_, fun _ h => ?_⟩
        · intro h; subst b; linarith [I.hlr s]
        · have := (I.hadj s b).mp h; linarith
      have hcs : s ∉ (G.neighborFinset s).erase x := by
        simp [SimpleGraph.mem_neighborFinset]
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hca, Finset.card_insert_of_notMem hcb,
        Finset.card_insert_of_notMem hcs, SimpleGraph.card_neighborFinset_eq_degree] at hcard
      have her : G.degree s - 1 ≤ ((G.neighborFinset s).erase x).card := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        by_cases hxm : x ∈ G.neighborFinset s
        · rw [Finset.card_erase_of_mem hxm]
        · rw [Finset.erase_eq_of_notMem hxm]; omega
      have hmax := degree_le_pMaxDeg G x
      omega
    intro a b hstep
    have haN : a ∉ pClosedNbhdSet G S := hstep.1
    have hbN : b ∉ pClosedNbhdSet G S := hstep.2.1
    constructor
    · intro haL
      rcases (hpart b).mp hbN with hbL | hbR
      · exact hbL
      · exact (hno_cross a haL b hbR hstep).elim
    · intro hbL
      rcases (hpart a).mp haN with haL | haR
      · exact haL
      · exact (hno_cross b hbL a haR ⟨hstep.2.1, hstep.1, by rw [Finset.inter_comm]; exact hstep.2.2⟩).elim
  have hpres : ∀ a b, pSideEqv G S a b → (a ∈ L ↔ b ∈ L) := by
    intro a b h
    induction h with
    | rel x y hxy => exact hno_step x y hxy
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2
  have hwL : w ∈ L := (hpres u w heqv).mp huL
  have hws := (Finset.mem_filter.mp hwL).2 s hsS
  have hws2 := (Finset.mem_filter.mp hwR).2 s hsS
  linarith [I.hlr w, I.hlr s]

/- #### Induced paths, Coating, Span, Bulk, Flanks (HKOS §§4.4-4.5) -/

def PIsInducedPath (G : SimpleGraph V) (L : List V) : Prop :=
  L.Nodup ∧
  (∀ i (hi : i + 1 < L.length), G.Adj L[i] L[i + 1]) ∧
  (∀ i j (hi : i < L.length) (hj : j < L.length), i + 1 < j → ¬ G.Adj L[i] L[j])

omit [Fintype V] [DecidableEq V] in
lemma exists_induced_path_of_reachable {G : SimpleGraph V} {u v : V} (h : G.Reachable u v) :
    ∃ L : List V, ∃ hne : L ≠ [], PIsInducedPath G L ∧ L.head hne = u ∧ L.getLast hne = v := by
  have hdist_tri : ∀ {a b c : V}, G.Reachable a b → G.Reachable b c → G.dist a c ≤ G.dist a b + G.dist b c := by
    intro a b c hab hbc
    obtain ⟨w1, hw1⟩ := hab.exists_walk_length_eq_dist
    obtain ⟨w2, hw2⟩ := hbc.exists_walk_length_eq_dist
    have hle := SimpleGraph.dist_le (w1.append w2)
    rw [SimpleGraph.Walk.length_append, hw1, hw2] at hle
    exact hle
  obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist
  -- Every shortest walk has support that is an induced path!
  have hpath := p.isPath_of_length_eq_dist hp
  refine ⟨p.support, p.support_ne_nil, ⟨hpath.support_nodup, ?_, ?_⟩, p.head_support, p.getLast_support⟩
  · intro i hi
    have hlen : p.support.length = p.length + 1 := p.length_support
    have hi' : i < p.length := by omega
    rw [← p.getVert_eq_support_getElem (by omega : i ≤ p.length),
        ← p.getVert_eq_support_getElem (by omega : i + 1 ≤ p.length)]
    exact p.adj_getVert_succ hi'
  · intro i j hi hj hij hadj
    -- Shorten the walk from i to j using edge (L[i], L[j])!
    have hlen : p.support.length = p.length + 1 := p.length_support
    have h1 : p.getVert i = p.support[i] := p.getVert_eq_support_getElem (by omega : i ≤ p.length)
    have h2 : p.getVert j = p.support[j] := p.getVert_eq_support_getElem (by omega : j ≤ p.length)
    let p1 := p.takeUntil (p.getVert i) (p.getVert_mem_support i)
    let p2 := p.dropUntil (p.getVert j) (p.getVert_mem_support j)
    -- Wait: simpler via dist triangle! dist u L[i] <= i, dist L[i] L[j] <= 1, dist L[j] v <= p.length - j!
    have hd1 : G.dist u p.support[i] ≤ i := by
      suffices ∀ (k : ℕ) (a b : V) (w : G.Walk a b), k ≤ w.length → G.dist a (w.getVert k) ≤ k by
        rw [← h1]; exact this i u v p (by omega)
      intro k; induction k with
      | zero => intro a b w _; simp
      | succ k ih =>
        intro a b w hk
        cases w with
        | nil => simp at hk
        | @cons _ x _ hax w' =>
          simp only [SimpleGraph.Walk.getVert_cons_succ]
          have hstep := ih x b w' (by simp at hk; omega)
          have htri := hdist_tri (SimpleGraph.Adj.reachable hax)
            (SimpleGraph.Walk.reachable (w'.takeUntil (w'.getVert k) (w'.getVert_mem_support k)))
          have h1' : G.dist a x ≤ 1 := by
            have : (SimpleGraph.Walk.cons hax .nil).length = 1 := rfl
            rw [← this]; exact SimpleGraph.dist_le _
          omega
    have hd2 : G.dist p.support[j] v ≤ p.length - j := by
      suffices ∀ (k : ℕ) (a b : V) (w : G.Walk a b), k ≤ w.length → G.dist (w.getVert k) b ≤ w.length - k by
        rw [← h2]; exact this j u v p (by omega)
      intro k; induction k with
      | zero => intro a b w _; simp [SimpleGraph.dist_le]
      | succ k ih =>
        intro a b w hk
        cases w with
        | nil => simp at hk
        | @cons _ x _ _ w' =>
          simp only [SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.length_cons]
          have := ih x b w' (by simp at hk; omega)
          omega
    have hd_ij : G.dist p.support[i] p.support[j] ≤ 1 := by
      have : (SimpleGraph.Walk.cons hadj .nil).length = 1 := rfl
      rw [← this]; exact SimpleGraph.dist_le _
    have hr1 : G.Reachable u p.support[i] := by
      rw [← h1]; exact (p.takeUntil (p.getVert i) (p.getVert_mem_support i)).reachable
    have hr2 : G.Reachable p.support[i] p.support[j] := hadj.reachable
    have hr3 : G.Reachable p.support[j] v := by
      rw [← h2]; exact (p.dropUntil (p.getVert j) (p.getVert_mem_support j)).reachable
    have htri1 := hdist_tri hr1 hr2
    have htri2 := hdist_tri (hr1.trans hr2) hr3
    omega

omit [Fintype V] [DecidableEq V] in
lemma lem_induced_path_ordered {G : SimpleGraph V} (I : PIntervalRep G)
    {L : List V} (hL : PIsInducedPath G L)
    (hle : ∀ (h0 : 0 < L.length), I.r L[0] ≤ I.r L[L.length - 1]) :
    (∀ i (hi : i + 2 < L.length), I.l L[i + 1] ≤ I.r L[i] ∧ I.r L[i] < I.l L[i + 2]) ∧
    (∀ i j (hi : i < L.length) (hj : j < L.length), i + 1 < j → I.r L[i] < I.l L[j]) := by
  obtain ⟨hnodup, hadj, hno_chord⟩ := hL
  have hdisj : ∀ i (hi : i + 2 < L.length), I.r L[i] < I.l L[i + 2] ∨ I.r L[i + 2] < I.l L[i] := by
    intro i hi
    have hna := hno_chord i (i + 2) (by omega) hi (by omega)
    have hne : L[i] ≠ L[i + 2] := fun h => by
      have := (List.Nodup.getElem_inj_iff hnodup).mp h; omega
    rw [I.hadj] at hna
    push Not at hna
    by_cases h1 : I.l L[i] ≤ I.r L[i + 2]
    · left; exact hna hne h1
    · right; linarith
  have hdir_step : ∀ i (hi : i + 3 < L.length),
      I.r L[i] < I.l L[i + 2] ↔ I.r L[i + 1] < I.l L[i + 3] := by
    intro i hi
    have ha01 := (I.hadj _ _).mp (hadj i (by omega))
    have ha12 := (I.hadj _ _).mp (hadj (i + 1) (by omega))
    have ha23 := (I.hadj _ _).mp (hadj (i + 2) hi)
    constructor
    · intro h
      rcases hdisj (i + 1) hi with h' | h'
      · exact h'
      · exfalso; linarith [ha01.2.2, ha23.2.1]
    · intro h
      rcases hdisj i (by omega) with h' | h'
      · exact h'
      · exfalso; linarith [ha01.2.1, ha23.2.2]
  have hall_same : (∀ i (hi : i + 2 < L.length), I.r L[i] < I.l L[i + 2]) ∨
                   (∀ i (hi : i + 2 < L.length), I.r L[i + 2] < I.l L[i]) := by
    by_cases h3 : 2 < L.length
    · rcases hdisj 0 h3 with h0 | h0
      · left
        intro i hi
        induction i with
        | zero => exact h0
        | succ i ih => exact (hdir_step i hi).mp (ih (by omega))
      · right
        intro i hi
        induction i with
        | zero => exact h0
        | succ i ih =>
          rcases hdisj (i + 1) hi with h' | h'
          · exfalso
            have h1 := (hdir_step i hi).mpr h'
            have h2 := ih (by omega)
            linarith [I.hlr L[i], I.hlr L[i + 2]]
          · exact h'
    · left; intro i hi; omega
  have hright : ∀ i (hi : i + 2 < L.length), I.r L[i] < I.l L[i + 2] := by
    rcases hall_same with hr | hl
    · exact hr
    · intro i hi
      -- Show hl implies ∀ a b, a + 1 < b → I.r L[b] < I.l L[a], contradicting r[0] <= r[last]!
      have hdec : ∀ d : ℕ, ∀ a (ha : a + d + 2 < L.length), I.r L[a + d + 2] < I.l L[a] := by
        intro d; induction d with
        | zero => intro a ha; exact hl a ha
        | succ d ih =>
          intro a ha
          have h1 := ih a (by omega)
          have h2 := hl (a + d + 1) (by omega)
          have ha_mid := (I.hadj _ _).mp (hadj (a + d + 1) (by omega))
          have heq1 : L[a + d + 1 + 1]'(by omega) = L[a + d + 2]'(by omega) := by congr 1
          have heq2 : L[a + d + 1 + 2]'(by omega) = L[a + (d + 1) + 2]'(by omega) := by congr 1
          rw [heq1] at ha_mid; rw [heq2] at h2
          linarith [ha_mid.2.1]
      have hbad := hdec (L.length - 3) 0 (by omega)
      have hidx : L[0 + (L.length - 3) + 2]'(by omega) = L[L.length - 1]'(by omega) := by congr 1; omega
      rw [hidx] at hbad
      have hle0 := hle (by omega)
      linarith [I.hlr L[0]]
  have hinc : ∀ d : ℕ, ∀ a (ha : a + d + 2 < L.length), I.r L[a] < I.l L[a + d + 2] := by
    intro d; induction d with
    | zero => intro a ha; exact hright a ha
    | succ d ih =>
      intro a ha
      have h1 := ih a (by omega)
      have h2 := hright (a + d + 1) (by omega)
      have ha_mid := (I.hadj _ _).mp (hadj (a + d + 1) (by omega))
      have heq1 : L[a + d + 1 + 1]'(by omega) = L[a + d + 2]'(by omega) := by congr 1
      have heq2 : L[a + d + 1 + 2]'(by omega) = L[a + (d + 1) + 2]'(by omega) := by congr 1
      rw [heq1] at ha_mid; rw [heq2] at h2
      linarith [ha_mid.2.2]
  refine ⟨fun i hi => ⟨((I.hadj _ _).mp (hadj i (by omega))).2.2, hright i hi⟩, ?_⟩
  intro i j hi hj hij
  have h := hinc (j - i - 2) i (by omega)
  have hidx : L[i + (j - i - 2) + 2]'(by omega) = L[j]'hj := by congr 1; omega
  rwa [hidx] at h

lemma lem_induced_path_maxdeg {G : SimpleGraph V} (I : PIntervalRep G)
    {L : List V} (hne : L ≠ []) (hL : PIsInducedPath G L)
    (hu : L.head hne ∈ pVmax G) (hv : L.getLast hne ∈ pVmax G)
    {w : V} (hw : w ∈ L) :
    min (I.l (L.head hne)) (I.l (L.getLast hne)) ≤ I.l w ∧
    I.r w ≤ max (I.r (L.head hne)) (I.r (L.getLast hne)) := by
  have hlen_pos : 0 < L.length := List.length_pos_of_ne_nil hne
  have hhead : L.head hne = L[0] := List.head_eq_getElem_zero hne
  have hlast : L.getLast hne = L[L.length - 1] := List.getLast_eq_getElem hne
  rw [hhead] at hu ⊢
  rw [hlast] at hv ⊢
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
  by_cases hk0 : k = 0
  · subst hk0; exact ⟨min_le_left _ _, le_max_left _ _⟩
  by_cases hkl : k = L.length - 1
  · subst hkl; exact ⟨min_le_right _ _, le_max_right _ _⟩
  have hlen3 : 3 ≤ L.length := by omega
  -- Helper assuming I.r L[0] <= I.r L[L.length - 1]
  have hdir : ∀ (M : List V) (hM : PIsInducedPath G M) (h3 : 3 ≤ M.length)
      (hM0 : M[0] ∈ pVmax G) (hMl : M[M.length - 1] ∈ pVmax G)
      (hrr : I.r M[0] ≤ I.r M[M.length - 1])
      (j : ℕ) (hj : j < M.length) (hj0 : j ≠ 0) (hjl : j ≠ M.length - 1),
      I.l M[0] ≤ I.l M[j] ∧ I.r M[j] ≤ I.r M[M.length - 1] := by
    intro M hM h3 hM0 hMl hrr j hj hj0 hjl
    obtain ⟨hstep, hfar⟩ := lem_induced_path_ordered I hM (fun _ => hrr)
    constructor
    · by_cases hj1 : j = 1
      · subst hj1
        by_contra hlt; push Not at hlt
        -- M[1] is adj to M[0] and M[2], and l[1] < l[0] <= r[0] < l[2] <= r[1]!
        -- So N_G(M[0]) \ {M[1]} ∪ {M[0], M[2]} ⊆ N_G(M[1]) -> deg(M[1]) >= deg(M[0]) + 1!
        have h02 := hfar 0 2 (by omega) (by omega) (by omega)
        have ha01 := hM.2.1 0 (by omega)
        have ha12 := hM.2.1 1 (by omega)
        have h01 := (I.hadj _ _).mp ha01
        have h12 := (I.hadj _ _).mp ha12
        have hsub : insert M[2] (insert M[0] ((G.neighborFinset M[0]).erase M[1])) ⊆ G.neighborFinset M[1] := by
          intro x hx
          rw [SimpleGraph.mem_neighborFinset]
          simp only [Finset.mem_insert, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hx
          rcases hx with rfl | rfl | ⟨hx1, h0x⟩
          · exact ha12
          · exact ha01.symm
          · have h0x' := (I.hadj _ _).mp h0x
            rw [I.hadj]
            exact ⟨hx1.symm, by linarith, by linarith [h12.2.2]⟩
        have hm2_not : M[2] ∉ insert M[0] ((G.neighborFinset M[0]).erase M[1]) := by
          simp only [Finset.mem_insert, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
          push Not
          refine ⟨fun h => by have := (List.Nodup.getElem_inj_iff hM.1).mp h; omega,
                  fun _ h => hM.2.2 0 2 (by omega) (by omega) (by omega) h⟩
        have hm0_not : M[0] ∉ (G.neighborFinset M[0]).erase M[1] := by
          simp [SimpleGraph.mem_neighborFinset]
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hm2_not, Finset.card_insert_of_notMem hm0_not,
          Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr ha01),
          SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree] at hcard
        have hpos : 1 ≤ G.degree M[0] := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨M[1], (SimpleGraph.mem_neighborFinset _ _ _).mpr ha01⟩
        have hmax := (mem_pVmax_iff G M[0]).mp hM0 M[1]
        omega
      · have := hfar 0 j (by omega) hj (by omega)
        linarith [I.hlr M[0]]
    · by_cases hjm : j = M.length - 2
      · subst hjm
        by_contra hlt; push Not at hlt
        -- M[m-2] is adj to M[m-3] and M[m-1], with r[m-3] < l[m-1] <= r[m-1] < r[m-2]!
        have hfar' := hfar (M.length - 3) (M.length - 1) (by omega) (by omega) (by omega)
        have ha1' := hM.2.1 (M.length - 3) (by omega)
        have ha2' := hM.2.1 (M.length - 2) (by omega)
        have hidx1 : M[M.length - 3 + 1]'(by omega) = M[M.length - 2]'(by omega) := by congr 1; omega
        have hidx2 : M[M.length - 2 + 1]'(by omega) = M[M.length - 1]'(by omega) := by congr 1; omega
        have ha1 : G.Adj M[M.length - 3] M[M.length - 2] := hidx1 ▸ ha1'
        have ha2 : G.Adj M[M.length - 2] M[M.length - 1] := hidx2 ▸ ha2'
        have h1' := (I.hadj _ _).mp ha1
        have h2' := (I.hadj _ _).mp ha2
        have hsub : insert M[M.length - 3] (insert M[M.length - 1]
            ((G.neighborFinset M[M.length - 1]).erase M[M.length - 2])) ⊆ G.neighborFinset M[M.length - 2] := by
          intro x hx
          rw [SimpleGraph.mem_neighborFinset]
          simp only [Finset.mem_insert, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hx
          rcases hx with rfl | rfl | ⟨hx1, hmx⟩
          · exact ha1.symm
          · exact ha2
          · have hmx' := (I.hadj _ _).mp hmx
            rw [I.hadj]
            exact ⟨hx1.symm, by linarith [h1'.2.2], by linarith⟩
        have hm3_not : M[M.length - 3] ∉ insert M[M.length - 1]
            ((G.neighborFinset M[M.length - 1]).erase M[M.length - 2]) := by
          simp only [Finset.mem_insert, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
          push Not
          refine ⟨fun h => by have := (List.Nodup.getElem_inj_iff hM.1).mp h; omega,
                  fun _ h => hM.2.2 (M.length - 3) (M.length - 1) (by omega) (by omega) (by omega) h.symm⟩
        have hml_not : M[M.length - 1] ∉ (G.neighborFinset M[M.length - 1]).erase M[M.length - 2] := by
          simp [SimpleGraph.mem_neighborFinset]
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hm3_not, Finset.card_insert_of_notMem hml_not,
          Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr ha2.symm),
          SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree] at hcard
        have hpos : 1 ≤ G.degree M[M.length - 1] := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨M[M.length - 2], (SimpleGraph.mem_neighborFinset _ _ _).mpr ha2.symm⟩
        have hmax := (mem_pVmax_iff G M[M.length - 1]).mp hMl M[M.length - 2]
        omega
      · have := hfar j (M.length - 1) hj (by omega) (by omega)
        linarith [I.hlr M[M.length - 1]]
  rcases le_total (I.r L[0]) (I.r L[L.length - 1]) with hrr | hrr
  · have h := hdir L hL hlen3 hu hv hrr k hk hk0 hkl
    exact ⟨le_trans (min_le_left _ _) h.1, le_trans h.2 (le_max_right _ _)⟩
  · -- Reverse L!
    let Lr := L.reverse
    have hLr_len : Lr.length = L.length := List.length_reverse
    have hLr_get : ∀ i (hi : i < Lr.length), Lr[i] = L[L.length - 1 - i] := fun i hi =>
      List.getElem_reverse (by omega)
    have hLr : PIsInducedPath G Lr := by
      refine ⟨List.nodup_reverse.mpr hL.1, ?_, ?_⟩
      · intro i hi
        rw [hLr_get i (by omega), hLr_get (i + 1) hi]
        have := hL.2.1 (L.length - 2 - i) (by omega)
        have hidx : L[L.length - 2 - i + 1]'(by omega) = L[L.length - 1 - i]'(by omega) := by congr 1; omega
        have hidx2 : L[L.length - 2 - i]'(by omega) = L[L.length - 1 - (i + 1)]'(by omega) := by congr 1; omega
        rw [hidx, hidx2] at this
        exact this.symm
      · intro i j hi hj hij hadj
        rw [hLr_get i hi, hLr_get j hj] at hadj
        exact hL.2.2 (L.length - 1 - j) (L.length - 1 - i) (by omega) (by omega) (by omega) hadj.symm
    have hLr0 : Lr[0] = L[L.length - 1] := by rw [hLr_get 0 (by omega)]; simp
    have hLrl : Lr[Lr.length - 1] = L[0] := by
      rw [hLr_get (Lr.length - 1) (by omega)]
      have : L.length - 1 - (Lr.length - 1) = 0 := by omega
      congr 1
    have h := hdir Lr hLr (by omega) (by rw [hLr0]; exact hv) (by rw [hLrl]; exact hu)
      (by rw [hLr0, hLrl]; exact hrr) (L.length - 1 - k) (by omega) (by omega) (by omega)
    have hidxk : L[L.length - 1 - (L.length - 1 - k)]'(by omega) = L[k]'hk := by congr 1; omega
    rw [hLr0, hLrl, hLr_get (L.length - 1 - k) (by omega), hidxk] at h
    exact ⟨le_trans (min_le_right _ _) h.1, le_trans h.2 (le_max_left _ _)⟩

def pCoat (G : SimpleGraph V) (S : Finset V) : Finset V :=
  Finset.univ.filter (fun x => ∃ (L : List V) (hne : L ≠ []),
    PIsInducedPath G L ∧ L.head hne ∈ S ∧ L.getLast hne ∈ S ∧ x ∈ L)

def pSpan (G : SimpleGraph V) (S : Finset V) : Finset V :=
  Finset.univ.filter (fun v => pClosedNbhd G v ⊆ pClosedNbhdSet G (pCoat G S))

def pBulk (G : SimpleGraph V) : Finset V :=
  pSpan G (pVmax G)

def pFlankVerts (G : SimpleGraph V) : Finset V :=
  Finset.univ \ pClosedNbhdSet G (pBulk G)

def pF1 {G : SimpleGraph V} (I : PIntervalRep G) : Finset V :=
  Finset.univ.filter (fun u : V => ∀ s ∈ pVmax G, I.r u < I.l s)

def pF2 {G : SimpleGraph V} (I : PIntervalRep G) : Finset V :=
  Finset.univ.filter (fun w : V => ∀ s ∈ pVmax G, I.r s < I.l w)

lemma mem_pF1 {G : SimpleGraph V} (I : PIntervalRep G) (u : V) :
    u ∈ pF1 I ↔ ∀ s ∈ pVmax G, I.r u < I.l s := by
  simp [pF1]

lemma mem_pF2 {G : SimpleGraph V} (I : PIntervalRep G) (w : V) :
    w ∈ pF2 I ↔ ∀ s ∈ pVmax G, I.r s < I.l w := by
  simp [pF2]

omit [DecidableEq V] in
lemma subset_pCoat (G : SimpleGraph V) (S : Finset V) : S ⊆ pCoat G S := by
  intro s hs
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ s, [s], List.cons_ne_nil _ _, ?_, hs, hs, by simp⟩
  exact ⟨List.nodup_singleton s, fun i hi => by simp at hi, fun i j hi hj hij => by simp at hi hj; omega⟩

lemma pCoat_subset_pSpan (G : SimpleGraph V) (S : Finset V) : pCoat G S ⊆ pSpan G S := by
  intro x hx
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, fun y hy => Finset.mem_biUnion.mpr ⟨x, hx, hy⟩⟩

lemma pClosedNbhdSet_pSpan (G : SimpleGraph V) (S : Finset V) :
    pClosedNbhdSet G (pSpan G S) = pClosedNbhdSet G (pCoat G S) := by
  apply Finset.Subset.antisymm
  · intro x hx
    obtain ⟨v, hv, hxv⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp hv).2 hxv
  · exact Finset.biUnion_subset_biUnion_of_subset_left _ (pCoat_subset_pSpan G S)

omit [DecidableEq V] in
lemma pCoat_connected {G : SimpleGraph V} (hconn : G.Connected) {S : Finset V} (hS : S.Nonempty) :
    (G.induce (pCoat G S : Set V)).Connected := by
  obtain ⟨s0, hs0⟩ := hS
  have hs0c : s0 ∈ pCoat G S := subset_pCoat G S hs0
  have hreach_in_list : ∀ (L : List V) (hne : L ≠ []) (hL : PIsInducedPath G L)
      (hhd : L.head hne ∈ S) (hlt : L.getLast hne ∈ S)
      (i : ℕ) (hi : i < L.length),
        (G.induce (pCoat G S : Set V)).Reachable
          ⟨L[0], Finset.mem_filter.mpr ⟨Finset.mem_univ _, L, hne, hL, hhd, hlt, List.getElem_mem _⟩⟩
          ⟨L[i], Finset.mem_filter.mpr ⟨Finset.mem_univ _, L, hne, hL, hhd, hlt, List.getElem_mem _⟩⟩ := by
    intro L hne hL hhd hlt i
    induction i with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have hadj : (G.induce (pCoat G S : Set V)).Adj
          ⟨L[i], Finset.mem_filter.mpr ⟨Finset.mem_univ _, L, hne, hL, hhd, hlt, List.getElem_mem _⟩⟩
          ⟨L[i + 1], Finset.mem_filter.mpr ⟨Finset.mem_univ _, L, hne, hL, hhd, hlt, List.getElem_mem _⟩⟩ :=
        hL.2.1 i hi
      exact h1.trans hadj.reachable
  have hreach_s0 : ∀ x : (pCoat G S : Set V),
      (G.induce (pCoat G S : Set V)).Reachable ⟨s0, hs0c⟩ x := by
    intro ⟨x, hx⟩
    obtain ⟨_, L, hne, hL, hhd, hlt, hxL⟩ := Finset.mem_filter.mp hx
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hxL
    have hr1 := hreach_in_list L hne hL hhd hlt k hk
    -- Connect s0 to L[0] ∈ S!
    have hL0S : L[0] ∈ S := by rwa [← List.head_eq_getElem_zero hne]
    obtain ⟨M, hMne, hM, hMhd, hMlt⟩ := exists_induced_path_of_reachable (hconn s0 L[0])
    have hMpos : 0 < M.length := List.length_pos_of_ne_nil hMne
    have hr0 := hreach_in_list M hMne hM (hMhd.symm ▸ hs0) (hMlt.symm ▸ hL0S) (M.length - 1)
      (by omega)
    have hM0 : M[0] = s0 := (List.head_eq_getElem_zero hMne).symm.trans hMhd
    have hMl : M[M.length - 1] = L[0] := (List.getLast_eq_getElem hMne).symm.trans hMlt
    have hr0' : (G.induce (pCoat G S : Set V)).Reachable ⟨s0, hs0c⟩
        ⟨L[0], Finset.mem_filter.mpr ⟨Finset.mem_univ _, L, hne, hL, hhd, hlt, List.getElem_mem _⟩⟩ := by
      convert hr0 using 1
      · exact Subtype.ext hM0.symm
      · exact Subtype.ext hMl.symm
    exact hr0'.trans hr1
  exact { preconnected := fun x y => (hreach_s0 x).symm.trans (hreach_s0 y), nonempty := ⟨⟨s0, hs0c⟩⟩ }

lemma pSpan_connected {G : SimpleGraph V} (hconn : G.Connected) {S : Finset V} (hS : S.Nonempty) :
    (G.induce (pSpan G S : Set V)).Connected := by
  have hc := pCoat_connected hconn hS
  obtain ⟨s0, hs0⟩ := hS
  have hs0c : s0 ∈ pCoat G S := subset_pCoat G S hs0
  have hs0s : s0 ∈ pSpan G S := pCoat_subset_pSpan G S hs0c
  have hcoat_sub : ∀ x : (pCoat G S : Set V),
      (G.induce (pSpan G S : Set V)).Reachable ⟨s0, hs0s⟩ ⟨x.1, pCoat_subset_pSpan G S x.2⟩ := by
    intro x
    obtain ⟨p⟩ := hc ⟨s0, hs0c⟩ x
    exact ⟨p.map ({ toFun := fun z => ⟨z.1, pCoat_subset_pSpan G S z.2⟩, map_rel' := fun h => h } :
      G.induce (pCoat G S : Set V) →g G.induce (pSpan G S : Set V))⟩
  have hreach_s0 : ∀ x : (pSpan G S : Set V),
      (G.induce (pSpan G S : Set V)).Reachable ⟨s0, hs0s⟩ x := by
    intro ⟨x, hx⟩
    have hxN : x ∈ pClosedNbhdSet G (pCoat G S) :=
      (Finset.mem_filter.mp hx).2 ((mem_pClosedNbhd G x x).mpr (Or.inl rfl))
    rw [mem_pClosedNbhdSet] at hxN
    obtain ⟨c, hcC, hcx | hcx⟩ := hxN
    · subst hcx; exact hcoat_sub ⟨x, hcC⟩
    · exact (hcoat_sub ⟨c, hcC⟩).trans (SimpleGraph.Adj.reachable (show (G.induce _).Adj ⟨c, pCoat_subset_pSpan G S hcC⟩ ⟨x, hx⟩ from hcx))
  exact { preconnected := fun x y => (hreach_s0 x).symm.trans (hreach_s0 y), nonempty := ⟨⟨s0, hs0s⟩⟩ }

lemma pSpan_eq_interval_of_tidy {G : SimpleGraph V} (I : PIntervalRep G) (htidy : PIsTidy I)
    (hconn : G.Connected) {S : Finset V} (hS : S.Nonempty) (hSV : S ⊆ pVmax G) :
    ∀ v : V, v ∈ pSpan G S ↔ (∃ s ∈ S, I.l s ≤ I.l v) ∧ (∃ s ∈ S, I.r v ≤ I.r s) := by
  have hcoat_bounds : ∀ c ∈ pCoat G S, (∃ s ∈ S, I.l s ≤ I.l c) ∧ (∃ s ∈ S, I.r c ≤ I.r s) := by
    intro c hc
    obtain ⟨_, L, hne, hL, hhd, hlt, hcL⟩ := Finset.mem_filter.mp hc
    have h := lem_induced_path_maxdeg I hne hL (hSV hhd) (hSV hlt) hcL
    exact ⟨by rcases min_cases (I.l (L.head hne)) (I.l (L.getLast hne)) with ⟨heq, _⟩ | ⟨heq, _⟩
              · exact ⟨L.head hne, hhd, heq ▸ h.1⟩
              · exact ⟨L.getLast hne, hlt, heq ▸ h.1⟩,
           by rcases max_cases (I.r (L.head hne)) (I.r (L.getLast hne)) with ⟨heq, _⟩ | ⟨heq, _⟩
              · exact ⟨L.head hne, hhd, heq ▸ h.2⟩
              · exact ⟨L.getLast hne, hlt, heq ▸ h.2⟩⟩
  have hcoat_ne : (pCoat G S).Nonempty := hS.mono (subset_pCoat G S)
  intro v
  constructor
  · intro hv
    have hsub := (Finset.mem_filter.mp hv).2
    obtain ⟨⟨c1, hc1, h1⟩, ⟨c2, hc2, h2⟩⟩ := htidy v (pCoat G S) hcoat_ne hsub
    obtain ⟨s1, hs1, h1'⟩ := (hcoat_bounds c1 hc1).1
    obtain ⟨s2, hs2, h2'⟩ := (hcoat_bounds c2 hc2).2
    exact ⟨⟨s1, hs1, le_trans h1' h1⟩, ⟨s2, hs2, le_trans h2 h2'⟩⟩
  · rintro ⟨⟨s1, hs1, h1⟩, ⟨s2, hs2, h2⟩⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, fun x hx => ?_⟩
    rw [pClosedNbhdSet_connected_iff I hcoat_ne (pCoat_connected hconn hS) x]
    have hov := (mem_pClosedNbhd_overlap I v x).mp hx
    exact ⟨⟨s1, subset_pCoat G S hs1, le_trans h1 hov.1⟩,
           ⟨s2, subset_pCoat G S hs2, le_trans hov.2 h2⟩⟩

lemma pBulk_flanks_of_tidy [Nonempty V] {G : SimpleGraph V} (I : PIntervalRep G) (htidy : PIsTidy I)
    (hconn : G.Connected) :
    pFlankVerts G = pF1 I ∪
                    pF2 I ∧
    Disjoint (pF1 I)
             (pF2 I) ∧
    (∀ u1 ∈ pF1 I,
     ∀ u2 ∈ pF1 I,
       pSideEqv G (pBulk G) u1 u2) ∧
    (∀ w1 ∈ pF2 I,
     ∀ w2 ∈ pF2 I,
       pSideEqv G (pBulk G) w1 w2) ∧
    (∀ u ∈ pF1 I,
     ∀ w ∈ pF2 I,
       ¬ pSideEqv G (pBulk G) u w) := by
  let F1 := pF1 I
  let F2 := pF2 I
  change pFlankVerts G = F1 ∪ F2 ∧ Disjoint F1 F2 ∧
    (∀ u1 ∈ F1, ∀ u2 ∈ F1, pSideEqv G (pBulk G) u1 u2) ∧
    (∀ w1 ∈ F2, ∀ w2 ∈ F2, pSideEqv G (pBulk G) w1 w2) ∧
    (∀ u ∈ F1, ∀ w ∈ F2, ¬ pSideEqv G (pBulk G) u w)
  have hVne : (pVmax G).Nonempty := pVmax_nonempty G
  have hBne : (pBulk G).Nonempty := hVne.mono (Finset.Subset.trans (subset_pCoat G _) (pCoat_subset_pSpan G _))
  have hBconn : (G.induce (pBulk G : Set V)).Connected := pSpan_connected hconn hVne
  have hfl := lem_flanks_sideEqv I hconn hBne hBconn
  -- Show L_I(pBulk G) = F1 and R_I(pBulk G) = F2 using pSpan_eq_interval_of_tidy!
  have hL_eq : Finset.univ.filter (fun u : V => ∀ s ∈ pBulk G, I.r u < I.l s) = F1 := by
    ext u; simp only [F1, mem_pF1, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h s hs; exact h s (pCoat_subset_pSpan G _ (subset_pCoat G _ hs))
    · intro h b hb
      obtain ⟨s, hs, hsl⟩ := ((pSpan_eq_interval_of_tidy I htidy hconn hVne (Finset.Subset.refl _)) b).mp hb |>.1
      linarith [h s hs]
  have hR_eq : Finset.univ.filter (fun w : V => ∀ s ∈ pBulk G, I.r s < I.l w) = F2 := by
    ext w; simp only [F2, mem_pF2, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h s hs; exact h s (pCoat_subset_pSpan G _ (subset_pCoat G _ hs))
    · intro h b hb
      obtain ⟨s, hs, hsr⟩ := ((pSpan_eq_interval_of_tidy I htidy hconn hVne (Finset.Subset.refl _)) b).mp hb |>.2
      linarith [h s hs]
  rw [hL_eq, hR_eq] at hfl
  have hF_eq : pFlankVerts G = F1 ∪ F2 := by
    ext x; simp only [pFlankVerts, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]
    exact hfl.1 x
  have hdisj : Disjoint F1 F2 := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    obtain ⟨s, hs⟩ := hVne
    have h1 := (Finset.mem_filter.mp hx1).2 s hs
    have h2 := (Finset.mem_filter.mp hx2).2 s hs
    linarith [I.hlr x, I.hlr s]
  obtain ⟨s0, hs0⟩ := hVne
  have hs0B : s0 ∈ pBulk G := pCoat_subset_pSpan G _ (subset_pCoat G _ hs0)
  have hs0deg : pMaxDeg G - 1 ≤ G.degree s0 := by
    have := (Finset.mem_filter.mp hs0).2; omega
  exact ⟨hF_eq, hdisj, hfl.2.1, hfl.2.2.1, hfl.2.2.2 ⟨s0, hs0B, hs0deg⟩⟩

end PolyHKOS
/- ### Section 5: Isomorphism Invariance & HKOS Section 6 (Flank Size Reconstruction) -/

section IsoAndSec6

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

omit [DecidableEq V] [DecidableEq W] in
lemma pMaxDeg_iso {G1 : SimpleGraph V} {G2 : SimpleGraph W} (f : G1 ≃g G2) :
    pMaxDeg G1 = pMaxDeg G2 := by
  by_cases hV : (Finset.univ : Finset V).Nonempty
  · have hW : (Finset.univ : Finset W).Nonempty := by
      obtain ⟨v, _⟩ := hV; exact ⟨f v, Finset.mem_univ _⟩
    simp only [pMaxDeg, dif_pos hV, dif_pos hW]
    congr 1
    ext d
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨v, rfl⟩; exact ⟨f v, f.degree_eq v⟩
    · rintro ⟨w, rfl⟩; exact ⟨f.symm w, by rw [← f.degree_eq, f.apply_symm_apply]⟩
  · have hW : ¬ (Finset.univ : Finset W).Nonempty := by
      rintro ⟨w, _⟩; exact hV ⟨f.symm w, Finset.mem_univ _⟩
    simp [pMaxDeg, hV, hW]

omit [DecidableEq V] [DecidableEq W] in
lemma mem_pVmax_iso {G1 : SimpleGraph V} {G2 : SimpleGraph W} (f : G1 ≃g G2) (v : V) :
    v ∈ pVmax G1 ↔ f v ∈ pVmax G2 := by
  simp only [pVmax, Finset.mem_filter, Finset.mem_univ, true_and, pMaxDeg_iso f, f.degree_eq v]

lemma mem_pClosedNbhd_iso {G1 : SimpleGraph V} {G2 : SimpleGraph W} (f : G1 ≃g G2) (u x : V) :
    x ∈ pClosedNbhd G1 u ↔ f x ∈ pClosedNbhd G2 (f u) := by
  rw [mem_pClosedNbhd, mem_pClosedNbhd, f.injective.eq_iff, f.map_rel_iff]

lemma mem_pClosedNbhdSet_iso {G1 : SimpleGraph V} {G2 : SimpleGraph W} (f : G1 ≃g G2)
    (S : Finset V) (x : V) :
    x ∈ pClosedNbhdSet G1 S ↔ f x ∈ pClosedNbhdSet G2 (S.image f) := by
  simp only [mem_pClosedNbhdSet, Finset.mem_image]
  constructor
  · rintro ⟨s, hs, h⟩
    refine ⟨f s, ⟨s, hs, rfl⟩, ?_⟩
    rcases h with rfl | hadj
    · exact Or.inl rfl
    · exact Or.inr (f.map_rel_iff.mpr hadj)
  · rintro ⟨y, ⟨s, hs, rfl⟩, h⟩
    refine ⟨s, hs, ?_⟩
    rcases h with heq | hadj
    · exact Or.inl (f.injective heq)
    · exact Or.inr (f.map_rel_iff.mp hadj)

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
lemma pIsInducedPath_iso {G1 : SimpleGraph V} {G2 : SimpleGraph W} (f : G1 ≃g G2) (L : List V) :
    PIsInducedPath G1 L ↔ PIsInducedPath G2 (L.map f) := by
  simp only [PIsInducedPath, List.nodup_map_iff f.injective, List.length_map, List.getElem_map]
  constructor
  · rintro ⟨hn, ha, hnc⟩
    exact ⟨hn, fun i hi => f.map_rel_iff.mpr (ha i hi),
      fun i j hi hj hij h => hnc i j hi hj hij (f.map_rel_iff.mp h)⟩
  · rintro ⟨hn, ha, hnc⟩
    exact ⟨hn, fun i hi => f.map_rel_iff.mp (ha i hi),
      fun i j hi hj hij h => hnc i j hi hj hij (f.map_rel_iff.mpr h)⟩

omit [DecidableEq V] in
lemma mem_pCoat_iso {G1 : SimpleGraph V} {G2 : SimpleGraph W} (f : G1 ≃g G2) (S : Finset V) (x : V) :
    x ∈ pCoat G1 S ↔ f x ∈ pCoat G2 (S.image f) := by
  simp only [pCoat, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨L, hne, hL, hhd, hlt, hxL⟩
    refine ⟨L.map f, mt List.map_eq_nil_iff.mp hne, (pIsInducedPath_iso f L).mp hL, ?_, ?_,
      List.mem_map_of_mem hxL⟩
    · rw [List.head_map]; exact Finset.mem_image_of_mem _ hhd
    · rw [List.getLast_map]; exact Finset.mem_image_of_mem _ hlt
  · rintro ⟨M, hne, hM, hhd, hlt, hfxM⟩
    let L := M.map f.symm
    have hLne : L ≠ [] := mt List.map_eq_nil_iff.mp hne
    have hMmap : L.map f = M := by
      simp [L, List.map_map, Function.comp_def]
    refine ⟨L, hLne, (pIsInducedPath_iso f L).mpr (hMmap ▸ hM), ?_, ?_, ?_⟩
    · rw [List.head_map]
      obtain ⟨s, hs, hs_eq⟩ := Finset.mem_image.mp hhd
      rw [← hs_eq, f.symm_apply_apply]; exact hs
    · rw [List.getLast_map]
      obtain ⟨s, hs, hs_eq⟩ := Finset.mem_image.mp hlt
      rw [← hs_eq, f.symm_apply_apply]; exact hs
    · have : f.symm (f x) ∈ L := List.mem_map_of_mem hfxM
      simpa using this

lemma mem_pSpan_iso {G1 : SimpleGraph V} {G2 : SimpleGraph W} (f : G1 ≃g G2) (S : Finset V) (v : V) :
    v ∈ pSpan G1 S ↔ f v ∈ pSpan G2 (S.image f) := by
  have hcoat : pCoat G2 (S.image f) = (pCoat G1 S).image f := by
    ext y
    constructor
    · intro hy
      have hx := (mem_pCoat_iso f S (f.symm y)).mpr (by simpa using hy)
      exact Finset.mem_image.mpr ⟨f.symm y, hx, f.apply_symm_apply y⟩
    · intro hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact (mem_pCoat_iso f S x).mp hx
  simp only [pSpan, Finset.mem_filter, Finset.mem_univ, true_and, hcoat]
  constructor
  · intro h y hy
    have hx := (mem_pClosedNbhd_iso f v (f.symm y)).mpr (by simpa using hy)
    have h1 := (mem_pClosedNbhdSet_iso f (pCoat G1 S) (f.symm y)).mp (h hx)
    simpa using h1
  · intro h x hx
    have h1 := h ((mem_pClosedNbhd_iso f v x).mp hx)
    exact (mem_pClosedNbhdSet_iso f (pCoat G1 S) x).mpr h1

omit [DecidableEq V] in
lemma pVmax_image_iso {G1 : SimpleGraph V} {G2 : SimpleGraph W} (f : G1 ≃g G2) :
    (pVmax G1).image f = pVmax G2 := by
  ext y; simp only [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact (mem_pVmax_iso f x).mp hx
  · intro hy; exact ⟨f.symm y, (mem_pVmax_iso f (f.symm y)).mpr (by simpa using hy), f.apply_symm_apply y⟩

lemma mem_pBulk_iso {G1 : SimpleGraph V} {G2 : SimpleGraph W} (f : G1 ≃g G2) (v : V) :
    v ∈ pBulk G1 ↔ f v ∈ pBulk G2 := by
  rw [pBulk, pBulk, ← pVmax_image_iso f]; exact mem_pSpan_iso f (pVmax G1) v

lemma pBulk_image_iso {G1 : SimpleGraph V} {G2 : SimpleGraph W} (f : G1 ≃g G2) :
    (pBulk G1).image f = pBulk G2 := by
  ext y; simp only [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact (mem_pBulk_iso f x).mp hx
  · intro hy; exact ⟨f.symm y, (mem_pBulk_iso f (f.symm y)).mpr (by simpa using hy), f.apply_symm_apply y⟩

lemma mem_pFlankVerts_iso {G1 : SimpleGraph V} {G2 : SimpleGraph W} (f : G1 ≃g G2) (v : V) :
    v ∈ pFlankVerts G1 ↔ f v ∈ pFlankVerts G2 := by
  simp only [pFlankVerts, Finset.mem_sdiff, Finset.mem_univ, true_and, ← pBulk_image_iso f]
  exact not_congr (mem_pClosedNbhdSet_iso f (pBulk G1) v)

lemma pSideEqv_iso {G1 : SimpleGraph V} {G2 : SimpleGraph W} (f : G1 ≃g G2)
    (S : Finset V) (u w : V) :
    pSideEqv G1 S u w ↔ pSideEqv G2 (S.image f) (f u) (f w) := by
  have hstep : ∀ a b : V, pSimStep G1 S a b ↔ pSimStep G2 (S.image f) (f a) (f b) := by
    intro a b
    simp only [pSimStep, mem_pClosedNbhdSet_iso f S]
    refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
    constructor
    · rintro ⟨z, hz⟩
      obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hz
      exact ⟨f z, Finset.mem_inter.mpr ⟨(mem_pClosedNbhd_iso f a z).mp h1, (mem_pClosedNbhd_iso f b z).mp h2⟩⟩
    · rintro ⟨z, hz⟩
      obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hz
      exact ⟨f.symm z, Finset.mem_inter.mpr ⟨(mem_pClosedNbhd_iso f a (f.symm z)).mpr (by simpa using h1),
        (mem_pClosedNbhd_iso f b (f.symm z)).mpr (by simpa using h2)⟩⟩
  constructor
  · intro h
    induction h with
    | rel a b hab => exact Relation.EqvGen.rel _ _ ((hstep a b).mp hab)
    | refl a => exact Relation.EqvGen.refl _
    | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans a b c _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  · intro h
    suffices ∀ x y : W, pSideEqv G2 (S.image f) x y → pSideEqv G1 S (f.symm x) (f.symm y) by
      simpa using this (f u) (f w) h
    intro x y hxy
    induction hxy with
    | rel a b hab =>
      refine Relation.EqvGen.rel _ _ ((hstep (f.symm a) (f.symm b)).mpr ?_)
      simpa using hab
    | refl a => exact Relation.EqvGen.refl _
    | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans a b c _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

/- #### HKOS Lemma 11 (`lem_connected_vmaxdeg`) -/

lemma lem_connected_vmaxdeg_i [Nonempty V] {G : SimpleGraph V} (I : PIntervalRep G)
    (hVconn : (G.induce (pVmax G : Set V)).Connected) :
    pClosedNbhdSet G (pBulk G) = pClosedNbhdSet G (pVmax G) := by
  rw [pBulk, pClosedNbhdSet_pSpan]
  apply Finset.Subset.antisymm
  · intro x hx
    rw [mem_pClosedNbhdSet] at hx
    obtain ⟨b, hbC, hbx⟩ := hx
    obtain ⟨_, L, hne, hL, hhd, hlt, hbL⟩ := Finset.mem_filter.mp hbC
    have hbd := lem_induced_path_maxdeg I hne hL hhd hlt hbL
    have hov := (mem_pClosedNbhd_overlap I b x).mp ((mem_pClosedNbhd G b x).mpr hbx)
    rw [pClosedNbhdSet_connected_iff I (pVmax_nonempty G) hVconn x]
    refine ⟨?_, ?_⟩
    · rcases min_cases (I.l (L.head hne)) (I.l (L.getLast hne)) with ⟨heq, _⟩ | ⟨heq, _⟩
      · exact ⟨L.head hne, hhd, by linarith [hbd.1, hov.1]⟩
      · exact ⟨L.getLast hne, hlt, by linarith [hbd.1, hov.1]⟩
    · rcases max_cases (I.r (L.head hne)) (I.r (L.getLast hne)) with ⟨heq, _⟩ | ⟨heq, _⟩
      · exact ⟨L.head hne, hhd, by linarith [hbd.2, hov.2]⟩
      · exact ⟨L.getLast hne, hlt, by linarith [hbd.2, hov.2]⟩
  · exact Finset.biUnion_subset_biUnion_of_subset_left _ (subset_pCoat G (pVmax G))

end IsoAndSec6

def pReflect {V : Type*} {G : SimpleGraph V} (I : PIntervalRep G) : PIntervalRep G where
  l := fun v => -I.r v
  r := fun v => -I.l v
  hlr := fun v => neg_le_neg (I.hlr v)
  hadj := fun x y => by rw [I.hadj]; constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩

lemma pIsTidy_reflect {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (I : PIntervalRep G) (hI : PIsTidy I) : PIsTidy (pReflect I) := by
  intro v M hM hsub
  obtain ⟨⟨m1, hm1, h1⟩, ⟨m2, hm2, h2⟩⟩ := hI v M hM hsub
  exact ⟨⟨m2, hm2, neg_le_neg h2⟩, ⟨m1, hm1, neg_le_neg h1⟩⟩

lemma pF1_reflect {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {G : SimpleGraph V}
    (I : PIntervalRep G) : pF1 (pReflect I) = pF2 I := by
  ext v; simp only [mem_pF1, mem_pF2, pReflect]
  constructor <;> intro h s hs <;> linarith [h s hs]

lemma pF2_reflect {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {G : SimpleGraph V}
    (I : PIntervalRep G) : pF2 (pReflect I) = pF1 I := by
  ext v; simp only [mem_pF1, mem_pF2, pReflect]
  constructor <;> intro h s hs <;> linarith [h s hs]

end
end HKOSNoFlanks

namespace HKOSNoFlanks
noncomputable section
open SimpleGraph ReconstructionConjecture Finset
open scoped Classical

/-- HKOS Claim 27 in the single-flank case, oriented to the left.
When the maximum vertices disconnect, reserve a neighbor of the
rightmost maximum with latest start and delete a different neighbor.
The reserved vertex is on the right of *every* surviving maximum. -/
lemma single_flank_transfer {n : ℕ} (hn : 4 ≤ n) {G H : SimpleGraph (Fin n)}
    (IG : PIntervalRep G) (hIG : PIsTidy IG)
    (IH : PIntervalRep H) (hIH : PIsTidy IH)
    (hconnG : G.Connected) (hconnH : H.Connected)
    (hdeg3 : 3 ≤ pMaxDeg G)
    (hF1G : (pF1 IG).Nonempty)
    (hF2G : pF2 IG = ∅)
    (σ : Fin n ≃ Fin n)
    (cards : ∀ v : Fin n, Nonempty (G.induce ({v}ᶜ : Set (Fin n)) ≃g H.induce ({σ v}ᶜ : Set (Fin n)))) :
    (pFlankVerts H).Nonempty := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hdeg := kelly_degrees_eq (by omega) G H σ cards
  have hnbdeg := kelly_nbhd_deg_count_eq (by omega) G H σ cards
  have hmax_eq : pMaxDeg G = pMaxDeg H := by
    apply le_antisymm
    · obtain ⟨s, hs⟩ := pVmax_nonempty G
      have hds : G.degree s = pMaxDeg G := (Finset.mem_filter.mp hs).2
      rw [← hds, hdeg s]; exact degree_le_pMaxDeg H (σ s)
    · obtain ⟨s, hs⟩ := pVmax_nonempty H
      have hds : H.degree s = pMaxDeg H := (Finset.mem_filter.mp hs).2
      have := hdeg (σ.symm s); rw [σ.apply_symm_apply] at this
      rw [← hds, ← this]; exact degree_le_pMaxDeg G (σ.symm s)
  -- Membership in N[Vmax] is preserved by σ!
  have hNV_iff : ∀ v : Fin n, v ∈ pClosedNbhdSet G (pVmax G) ↔ σ v ∈ pClosedNbhdSet H (pVmax H) := by
    intro v
    have hG : v ∈ pClosedNbhdSet G (pVmax G) ↔
        G.degree v = pMaxDeg G ∨ 0 < ((G.neighborFinset v).filter (fun u => G.degree u = pMaxDeg G)).card := by
      rw [mem_pClosedNbhdSet, Finset.card_pos]
      constructor
      · rintro ⟨s, hs, rfl | hsv⟩
        · left; exact (Finset.mem_filter.mp hs).2
        · right; exact ⟨s, Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hsv.symm,
            (Finset.mem_filter.mp hs).2⟩⟩
      · rintro (hd | ⟨s, hs⟩)
        · exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hd⟩, Or.inl rfl⟩
        · obtain ⟨hvs, hds⟩ := Finset.mem_filter.mp hs
          exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hds⟩,
            Or.inr ((SimpleGraph.mem_neighborFinset _ _ _).mp hvs).symm⟩
    have hH : σ v ∈ pClosedNbhdSet H (pVmax H) ↔
        H.degree (σ v) = pMaxDeg H ∨ 0 < ((H.neighborFinset (σ v)).filter (fun u => H.degree u = pMaxDeg H)).card := by
      rw [mem_pClosedNbhdSet, Finset.card_pos]
      constructor
      · rintro ⟨s, hs, heq | hsv⟩
        · left; rw [heq]; exact (Finset.mem_filter.mp hs).2
        · right; exact ⟨s, Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hsv.symm,
            (Finset.mem_filter.mp hs).2⟩⟩
      · rintro (hd | ⟨s, hs⟩)
        · exact ⟨σ v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩, Or.inl rfl⟩
        · obtain ⟨hvs, hds⟩ := Finset.mem_filter.mp hs
          exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hds⟩,
            Or.inr ((SimpleGraph.mem_neighborFinset _ _ _).mp hvs).symm⟩
    rw [hG, hH, ← hdeg v, ← hmax_eq, hnbdeg v (pMaxDeg G)]
  -- f1 ∈ F1(G) ⇒ f1 ∉ N[Vmax G] ⇒ σ f1 ∉ N[Vmax H]
  obtain ⟨f1, hf1⟩ := hF1G
  have hflG := pBulk_flanks_of_tidy IG hIG hconnG
  have hf1F : f1 ∈ pFlankVerts G := hflG.1.symm ▸ Finset.mem_union_left _ hf1
  have hf1_notNV : f1 ∉ pClosedNbhdSet G (pVmax G) := by
    intro h; exact (Finset.mem_sdiff.mp hf1F).2
      (Finset.biUnion_subset_biUnion_of_subset_left _
        (Finset.Subset.trans (subset_pCoat G _) (pCoat_subset_pSpan G _)) h)
  have hsf1_notNV : σ f1 ∉ pClosedNbhdSet H (pVmax H) := (hNV_iff f1).not.mp hf1_notNV
  -- Compare connectedness of G[Vmax G] and H[Vmax H] using card at f1!
  have hVconn_iff : (G.induce (pVmax G : Set (Fin n))).Connected ↔
                    (H.induce (pVmax H : Set (Fin n))).Connected := by
    rcases cards f1 with ⟨φ⟩
    have hVmax_lift : ∀ (K : SimpleGraph (Fin n)) (v0 : Fin n),
        v0 ∉ pClosedNbhdSet K (pVmax K) →
        Nonempty (K.induce (pVmax K : Set (Fin n)) ≃g
          (K.induce ({v0}ᶜ : Set (Fin n))).induce (pVmax (K.induce ({v0}ᶜ : Set (Fin n))) : Set ({v0}ᶜ : Set (Fin n)))) := by
      intro K v0 hv0
      have hv0V : ∀ s ∈ pVmax K, s ≠ v0 ∧ ¬ K.Adj v0 s := by
        intro s hs
        have hns : v0 ∉ pClosedNbhd K s := fun h => hv0 (Finset.mem_biUnion.mpr ⟨s, hs, h⟩)
        rw [mem_pClosedNbhd] at hns; push Not at hns
        exact ⟨hns.1.symm, fun h => hns.2 h.symm⟩
      let Kv := K.induce ({v0}ᶜ : Set (Fin n))
      have hmaxK : pMaxDeg Kv = pMaxDeg K := by
        apply le_antisymm
        · have hne : (Finset.univ : Finset ({v0}ᶜ : Set (Fin n))).Nonempty := by
            obtain ⟨s, hs⟩ := pVmax_nonempty K; exact ⟨⟨s, (hv0V s hs).1⟩, Finset.mem_univ _⟩
          conv_lhs => simp only [pMaxDeg, dif_pos hne]
          rw [Finset.max'_le_iff]
          intro d hd; obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hd
          have hle := degree_le_pMaxDeg K x.1
          dsimp only [Kv]; rw [degree_induce_compl]; split_ifs <;> omega
        · obtain ⟨s, hs⟩ := pVmax_nonempty K
          have hds : Kv.degree ⟨s, (hv0V s hs).1⟩ = pMaxDeg K := by
            dsimp only [Kv]; rw [degree_induce_compl]; dsimp only
            rw [if_neg (hv0V s hs).2]; exact (Finset.mem_filter.mp hs).2
          rw [← hds]; exact degree_le_pMaxDeg Kv _
      have hiff : ∀ x : ({v0}ᶜ : Set (Fin n)), x ∈ pVmax Kv ↔ x.1 ∈ pVmax K := by
        intro x; simp only [pVmax, Finset.mem_filter, Finset.mem_univ, true_and, hmaxK]
        dsimp only [Kv]; rw [degree_induce_compl]
        constructor
        · intro h; have hle := degree_le_pMaxDeg K x.1; split_ifs at h <;> omega
        · intro h; rw [if_neg (hv0V x.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)).2]; exact h
      refine ⟨{
        toFun := fun x => ⟨⟨x.1, (hv0V x.1 x.2).1⟩, (hiff _).mpr x.2⟩
        invFun := fun y => ⟨y.1.1, (hiff y.1).mp y.2⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => Subtype.ext (Subtype.ext rfl)
        map_rel_iff' := fun {_ _} => Iff.rfl }⟩
    obtain ⟨eG⟩ := hVmax_lift G f1 hf1_notNV
    obtain ⟨eH⟩ := hVmax_lift H (σ f1) hsf1_notNV
    let eMid : (G.induce ({f1}ᶜ : Set (Fin n))).induce (pVmax (G.induce ({f1}ᶜ : Set (Fin n))) : Set _) ≃g
               (H.induce ({σ f1}ᶜ : Set (Fin n))).induce (pVmax (H.induce ({σ f1}ᶜ : Set (Fin n))) : Set _) :=
      { toFun := fun x => ⟨φ x.1, (mem_pVmax_iso φ x.1).mp x.2⟩
        invFun := fun y => ⟨φ.symm y.1, (mem_pVmax_iso φ (φ.symm y.1)).mpr (by rw [φ.apply_symm_apply]; exact y.2)⟩
        left_inv := fun x => Subtype.ext (φ.symm_apply_apply x.1)
        right_inv := fun y => Subtype.ext (φ.apply_symm_apply y.1)
        map_rel_iff' := fun {x y} => φ.map_rel_iff }
    let eFull := (eG.trans eMid).trans eH.symm
    have hneH : Nonempty (pVmax H : Set (Fin n)) := by obtain ⟨s, hs⟩ := pVmax_nonempty H; exact ⟨⟨s, hs⟩⟩
    have hneG : Nonempty (pVmax G : Set (Fin n)) := by obtain ⟨s, hs⟩ := pVmax_nonempty G; exact ⟨⟨s, hs⟩⟩
    refine ⟨fun hc => { preconnected := fun a b => ?_, nonempty := hneH }, fun hc => { preconnected := fun a b => ?_, nonempty := hneG }⟩
    · obtain ⟨p⟩ := hc (eFull.symm a) (eFull.symm b)
      have := p.map ({ toFun := eFull, map_rel' := fun h => eFull.map_rel_iff.mpr h } :
        G.induce (pVmax G : Set (Fin n)) →g H.induce (pVmax H : Set (Fin n)))
      simpa using this.reachable
    · obtain ⟨p⟩ := hc (eFull a) (eFull b)
      have := p.map ({ toFun := eFull.symm, map_rel' := fun h => eFull.symm.map_rel_iff.mpr h } :
        H.induce (pVmax H : Set (Fin n)) →g G.induce (pVmax G : Set (Fin n)))
      simpa using this.reachable
  by_cases hVconn : (G.induce (pVmax G : Set (Fin n))).Connected
  · have hVconnH := hVconn_iff.mp hVconn
    have hEq := lem_connected_vmaxdeg_i IH hVconnH
    exact ⟨σ f1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hEq ▸ hsf1_notNV⟩⟩
  · -- G[Vmax G] is NOT connected! Find v0 ∈ V(G) such that:
    -- (1) (G - v0) is connected, (2) pMaxDeg (G - v0) = pMaxDeg G,
    -- (3) every s ∈ pVmax (G - v0) has two non-equivalent vertices outside N[s] in G - v0!
    have hVneG := pVmax_nonempty G
    obtain ⟨u1, hu1V, hu1_min⟩ := Finset.exists_min_image (pVmax G) IG.l hVneG
    obtain ⟨u2, hu2V, hu2_max⟩ := Finset.exists_max_image (pVmax G) IG.r hVneG
    have hu12_na : ¬ G.Adj u1 u2 ∧ u1 ≠ u2 := by
      have hbad : G.Adj u1 u2 ∨ u1 = u2 → (G.induce (pVmax G : Set (Fin n))).Connected := by
        intro h
        have hreach : ∀ s : (pVmax G : Set (Fin n)),
            (G.induce (pVmax G : Set (Fin n))).Reachable ⟨u1, hu1V⟩ s := by
          intro ⟨s, hs⟩
          by_cases hs1 : s = u1
          · subst hs1; exact SimpleGraph.Reachable.refl _
          by_cases hs2 : s = u2
          · subst hs2
            rcases h with hadj | heq
            · exact SimpleGraph.Adj.reachable hadj
            · subst heq; exact SimpleGraph.Reachable.refl _
          have hls := hu1_min s hs
          have hrs := hu2_max s hs
          by_cases h1 : IG.l s ≤ IG.r u1
          · exact SimpleGraph.Adj.reachable (show G.Adj u1 s from (IG.hadj u1 s).mpr ⟨Ne.symm hs1, by linarith [IG.hlr s], h1⟩)
          · push Not at h1
            rcases h with hadj | heq
            · have hov := (IG.hadj u1 u2).mp hadj
              have hadj2 : G.Adj u2 s := (IG.hadj u2 s).mpr ⟨Ne.symm hs2, by linarith [IG.hlr s], by linarith [IG.hlr s, hrs]⟩
              exact (SimpleGraph.Adj.reachable (show (G.induce (pVmax G : Set (Fin n))).Adj ⟨u1, hu1V⟩ ⟨u2, hu2V⟩ from hadj)).trans
                (SimpleGraph.Adj.reachable (show (G.induce (pVmax G : Set (Fin n))).Adj ⟨u2, hu2V⟩ ⟨s, hs⟩ from hadj2))
            · subst heq; linarith [IG.hlr s]
        exact { preconnected := fun a b => (hreach a).symm.trans (hreach b), nonempty := ⟨⟨u1, hu1V⟩⟩ }
      constructor
      · intro h; exact hVconn (hbad (Or.inl h))
      · intro h; exact hVconn (hbad (Or.inr h))
    have hu1_lt_u2 : IG.r u1 < IG.l u2 := by
      have hna := hu12_na.1
      rw [IG.hadj] at hna; push Not at hna
      have h1 : IG.l u1 ≤ IG.r u2 := le_trans (hu1_min u2 hu2V) (IG.hlr u2)
      exact hna hu12_na.2 h1
    have hNu2_ne : (G.neighborFinset u2).Nonempty := by
      have hpos : 0 < (G.neighborFinset u2).card := by
        rw [SimpleGraph.card_neighborFinset_eq_degree, (Finset.mem_filter.mp hu2V).2]; omega
      exact Finset.card_pos.mp hpos
    obtain ⟨yL, hyL, hyL_min⟩ := Finset.exists_min_image (G.neighborFinset u2) IG.l hNu2_ne

    have hrest : ((G.neighborFinset u2).erase yL).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hyL,
        SimpleGraph.card_neighborFinset_eq_degree, (Finset.mem_filter.mp hu2V).2]
      omega
    obtain ⟨yR, hyR', hyR_max⟩ := Finset.exists_max_image _ IG.l hrest
    have hyLR_ne := (Finset.mem_erase.mp hyR').1.symm
    have hyR := (Finset.mem_erase.mp hyR').2
    have noRight (x : Fin n) : IG.l x ≤ IG.r u2 := by
      by_contra! hx
      have hm := (mem_pF2 IG x).mpr (fun s hs => (hu2_max s hs).trans_lt hx)
      rw [hF2G] at hm
      exact Finset.notMem_empty x hm
    -- Pick v0 ∈ N(u2) \ {yL, yR} NOT adjacent to u1!
    have hex_v0 : ∃ v0 ∈ G.neighborFinset u2, v0 ≠ yL ∧ v0 ≠ yR ∧ ¬ G.Adj v0 u1 := by
      by_contra hall; push Not at hall
      -- Every x ∈ N(u2) \ {yR} is adjacent to u1!
      have hyL_adj_u1 : G.Adj yL u1 := by
        have hrem_pos : 0 < (((G.neighborFinset u2).erase yL).erase yR).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hyLR_ne.symm, hyR⟩),
            Finset.card_erase_of_mem hyL, SimpleGraph.card_neighborFinset_eq_degree,
            (Finset.mem_filter.mp hu2V).2]
          omega
        obtain ⟨v, hv⟩ := Finset.card_pos.mp hrem_pos
        have hvR : v ≠ yR := (Finset.mem_erase.mp hv).1
        have hvL : v ≠ yL := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
        have hvN : v ∈ G.neighborFinset u2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).2
        have hvu1 := hall v hvN hvL hvR
        have hvu1' := (IG.hadj v u1).mp hvu1
        have hmin := hyL_min v hvN
        have hyL_u2 := (IG.hadj u2 yL).mp ((SimpleGraph.mem_neighborFinset _ _ _).mp hyL)
        rw [IG.hadj]
        exact ⟨fun h => by subst h; exact hu12_na.1 ((SimpleGraph.mem_neighborFinset _ _ _).mp hyL).symm,
          by linarith [hvu1'.2.1], by linarith [IG.hlr u1]⟩
      -- Every x ∈ N(u2) \ {yL, yR} is adj to yL (all contain [r u1, l u2]!), plus u1 and u2 ⇒ deg(yL) >= Δ!
      have hsub : insert u1 (insert u2 (((G.neighborFinset u2).erase yL).erase yR)) ⊆ G.neighborFinset yL := by
        intro t ht; rw [SimpleGraph.mem_neighborFinset]
        simp only [Finset.mem_insert, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at ht
        rcases ht with rfl | rfl | ⟨htR, htL, hu2t⟩
        · exact hyL_adj_u1
        · exact ((SimpleGraph.mem_neighborFinset _ _ _).mp hyL).symm
        · have htu1 := (IG.hadj t u1).mp (hall t ((SimpleGraph.mem_neighborFinset _ _ _).mpr hu2t) htL htR)
          have htu2 := (IG.hadj u2 t).mp hu2t
          have hyLu1 := (IG.hadj yL u1).mp hyL_adj_u1
          have hyLu2 := (IG.hadj u2 yL).mp ((SimpleGraph.mem_neighborFinset _ _ _).mp hyL)
          rw [IG.hadj]; exact ⟨htL.symm, by linarith, by linarith⟩
      have hu1_not : u1 ∉ insert u2 (((G.neighborFinset u2).erase yL).erase yR) := by
        simp only [Finset.mem_insert, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
        push Not; exact ⟨hu12_na.2, fun _ _ h => hu12_na.1 h.symm⟩
      have hu2_not : u2 ∉ ((G.neighborFinset u2).erase yL).erase yR := by
        simp [SimpleGraph.mem_neighborFinset]
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hu1_not, Finset.card_insert_of_notMem hu2_not,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hyLR_ne.symm, hyR⟩),
        Finset.card_erase_of_mem hyL, SimpleGraph.card_neighborFinset_eq_degree,
        SimpleGraph.card_neighborFinset_eq_degree, (Finset.mem_filter.mp hu2V).2] at hcard
      have hyLV : yL ∈ pVmax G := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        le_antisymm (degree_le_pMaxDeg G yL) (by omega)⟩
      -- Now u1 - yL - u2 covers [l u1, r u2], so G[pVmax G] is connected! Contradiction!
      apply hVconn
      have hyLu1 := (IG.hadj yL u1).mp hyL_adj_u1
      have hyLu2 := (IG.hadj u2 yL).mp ((SimpleGraph.mem_neighborFinset _ _ _).mp hyL)
      have hreach : ∀ s : (pVmax G : Set (Fin n)),
          (G.induce (pVmax G : Set (Fin n))).Reachable ⟨u1, hu1V⟩ s := by
        intro ⟨s, hs⟩
        by_cases hsu1 : s = u1
        · subst hsu1; exact SimpleGraph.Reachable.refl _
        by_cases hsyL : s = yL
        · subst hsyL; exact SimpleGraph.Adj.reachable hyL_adj_u1.symm
        by_cases hsu2 : s = u2
        · subst s
          exact (SimpleGraph.Adj.reachable (show (G.induce (pVmax G : Set (Fin n))).Adj ⟨u1, hu1V⟩ ⟨yL, hyLV⟩ from hyL_adj_u1.symm)).trans
            (SimpleGraph.Adj.reachable (show (G.induce (pVmax G : Set (Fin n))).Adj ⟨yL, hyLV⟩ ⟨u2, hu2V⟩ from ((SimpleGraph.mem_neighborFinset _ _ _).mp hyL).symm))
        have hls := hu1_min s hs; have hrs := hu2_max s hs
        by_cases h1 : IG.l s ≤ IG.r u1
        · exact SimpleGraph.Adj.reachable (show G.Adj u1 s from
            (IG.hadj u1 s).mpr ⟨Ne.symm hsu1, by linarith [IG.hlr s], h1⟩)
        · push Not at h1
          by_cases h2 : IG.l s ≤ IG.l u2
          · have hadj : G.Adj yL s := (IG.hadj yL s).mpr ⟨Ne.symm hsyL, by linarith [IG.hlr s], by linarith⟩
            exact (SimpleGraph.Adj.reachable (show (G.induce (pVmax G : Set (Fin n))).Adj ⟨u1, hu1V⟩ ⟨yL, hyLV⟩ from hyL_adj_u1.symm)).trans
              (SimpleGraph.Adj.reachable (show (G.induce (pVmax G : Set (Fin n))).Adj ⟨yL, hyLV⟩ ⟨s, hs⟩ from hadj))
          · push Not at h2
            have hadj : G.Adj u2 s := (IG.hadj u2 s).mpr ⟨Ne.symm hsu2, by linarith [IG.hlr s], by linarith [IG.hlr s, hrs]⟩
            exact ((SimpleGraph.Adj.reachable (show (G.induce (pVmax G : Set (Fin n))).Adj ⟨u1, hu1V⟩ ⟨yL, hyLV⟩ from hyL_adj_u1.symm)).trans
              (SimpleGraph.Adj.reachable (show (G.induce (pVmax G : Set (Fin n))).Adj ⟨yL, hyLV⟩ ⟨u2, hu2V⟩ from ((SimpleGraph.mem_neighborFinset _ _ _).mp hyL).symm))).trans
              (SimpleGraph.Adj.reachable (show (G.induce (pVmax G : Set (Fin n))).Adj ⟨u2, hu2V⟩ ⟨s, hs⟩ from hadj))
      exact { preconnected := fun a b => (hreach a).symm.trans (hreach b), nonempty := ⟨⟨u1, hu1V⟩⟩ }
    obtain ⟨v0, hv0N, hv0L, hv0R, hv0_na_u1⟩ := hex_v0
    have hv0_ne_u2 : v0 ≠ u2 := (G.ne_of_adj ((SimpleGraph.mem_neighborFinset _ _ _).mp hv0N)).symm
    have hv0_ne_u1 : v0 ≠ u1 := fun h => by
      subst h; exact hu12_na.1 ((SimpleGraph.mem_neighborFinset _ _ _).mp hv0N).symm

    -- With the opposite flank empty there is no need for a bridge
    -- beyond the right end of u2. The leftmost neighbor suffices.
    have hconnGv : (G.induce ({v0}ᶜ : Set (Fin n))).Connected := by
      have hv0_l : IG.l yL ≤ IG.l v0 := hyL_min v0 hv0N
      have hyL_u2 : G.Adj yL u2 := ((SimpleGraph.mem_neighborFinset _ _ _).mp hyL).symm
      have hyL_ne : yL ≠ v0 := hv0L.symm
      have hu2_ne : u2 ≠ v0 := hv0_ne_u2.symm
      have hbridge : ∀ x : ({v0}ᶜ : Set (Fin n)), G.Adj v0 x.1 →
          (G.induce ({v0}ᶜ : Set (Fin n))).Reachable x ⟨u2, hu2_ne⟩ := by
        intro x hxv
        have hxv' := (IG.hadj v0 x.1).mp hxv
        by_cases hx_u2 : x.1 = u2
        · have : x = ⟨u2, hu2_ne⟩ := Subtype.ext hx_u2; rw [this]
        by_cases hx_yL : x.1 = yL
        · have : x = ⟨yL, hyL_ne⟩ := Subtype.ext hx_yL; rw [this]; exact SimpleGraph.Adj.reachable hyL_u2
        by_cases h1 : IG.r x.1 < IG.l u2
        · -- x overlaps v0, and r x < l u2, and l yL <= l v0 <= r x < l u2 <= r yL ⇒ x adj yL!
          have hxyL : G.Adj x.1 yL := (IG.hadj x.1 yL).mpr ⟨hx_yL, by linarith [IG.hlr x.1, (IG.hadj yL u2).mp hyL_u2 |>.2.2], by linarith⟩
          exact (SimpleGraph.Adj.reachable (show (G.induce ({v0}ᶜ : Set (Fin n))).Adj x ⟨yL, hyL_ne⟩ from hxyL)).trans
            (SimpleGraph.Adj.reachable (show (G.induce ({v0}ᶜ : Set (Fin n))).Adj ⟨yL, hyL_ne⟩ ⟨u2, hu2_ne⟩ from hyL_u2))
        · push Not at h1

          exact SimpleGraph.Adj.reachable ((IG.hadj x.1 u2).mpr ⟨hx_u2, noRight _, h1⟩)
      have hreach : ∀ a b : ({v0}ᶜ : Set (Fin n)), (G.induce ({v0}ᶜ : Set (Fin n))).Reachable a b := by
        intro a b
        obtain ⟨p, hp⟩ := hconnG.exists_walk_length_eq_dist a.1 b.1
        have hpath := p.isPath_of_length_eq_dist hp
        suffices ∀ (k : ℕ) (x y : Fin n) (hx : x ≠ v0) (hy : y ≠ v0) (q : G.Walk x y),
            q.IsPath → q.length ≤ k → (G.induce ({v0}ᶜ : Set (Fin n))).Reachable ⟨x, hx⟩ ⟨y, hy⟩ by
          exact this p.length a.1 b.1 a.2 b.2 p hpath le_rfl
        intro k; induction k with
        | zero => intro x y hx hy q _ h0; cases q with | nil => exact SimpleGraph.Reachable.refl _ | cons _ _ => simp at h0
        | succ k ih =>
          intro x y hx hy q hq hle; cases q with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons _ u _ hxu q1 =>
            by_cases huv : u = v0
            · subst u
              cases q1 with
              | nil => exact (hy rfl).elim
              | @cons _ w _ hvw q2 =>
                have hwv : w ≠ v0 := (G.ne_of_adj hvw).symm
                exact ((hbridge ⟨x, hx⟩ hxu.symm).trans (hbridge ⟨w, hwv⟩ hvw).symm).trans
                  (ih w y hwv hy q2 hq.of_cons.of_cons (by simp at hle; omega))
            · exact (SimpleGraph.Adj.reachable (show (G.induce ({v0}ᶜ : Set (Fin n))).Adj ⟨x, hx⟩ ⟨u, huv⟩ from hxu)).trans
                (ih u y huv hy q1 hq.of_cons (by simp at hle; omega))
      exact { preconnected := hreach, nonempty := ⟨⟨u2, hu2_ne⟩⟩ }
    -- (2) pMaxDeg (G - v0) = pMaxDeg G (since u1 is not adj to v0!)
    have hmaxGv : pMaxDeg (G.induce ({v0}ᶜ : Set (Fin n))) = pMaxDeg G := by
      apply le_antisymm
      · have hne : (Finset.univ : Finset ({v0}ᶜ : Set (Fin n))).Nonempty := ⟨⟨u1, hv0_ne_u1.symm⟩, Finset.mem_univ _⟩
        conv_lhs => simp only [pMaxDeg, dif_pos hne]
        rw [Finset.max'_le_iff]
        intro d hd; obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hd
        have hle := degree_le_pMaxDeg G x.1
        rw [degree_induce_compl]; split_ifs <;> omega
      · have hd1 : (G.induce ({v0}ᶜ : Set (Fin n))).degree ⟨u1, hv0_ne_u1.symm⟩ = pMaxDeg G := by
          rw [degree_induce_compl]; dsimp only; rw [if_neg hv0_na_u1]; exact (Finset.mem_filter.mp hu1V).2
        rw [← hd1]; exact degree_le_pMaxDeg _ _
    have hv0_ne_f1 : f1 ≠ v0 := by
      intro h; subst h
      exact hf1_notNV (Finset.mem_biUnion.mpr ⟨u2, hu2V, (mem_pClosedNbhd G u2 f1).mpr (Or.inr ((SimpleGraph.mem_neighborFinset _ _ _).mp hv0N))⟩)

    let f2 := yR
    have hv0_ne_f2 : f2 ≠ v0 := hv0R.symm
    have h2sides_G : ∀ s ∈ pVmax (G.induce ({v0}ᶜ : Set (Fin n))),
        ∃ a b : ({v0}ᶜ : Set (Fin n)),
          a ∉ pClosedNbhd (G.induce ({v0}ᶜ : Set (Fin n))) s ∧
          b ∉ pClosedNbhd (G.induce ({v0}ᶜ : Set (Fin n))) s ∧
          ¬ pSideEqv (G.induce ({v0}ᶜ : Set (Fin n))) {s} a b := by
      intro s hs
      have hsG : s.1 ∈ pVmax G := by
        have hds := (Finset.mem_filter.mp hs).2.trans hmaxGv
        rw [degree_induce_compl] at hds
        have hle := degree_le_pMaxDeg G s.1
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        split_ifs at hds <;> omega
      have hSconn : ((G.induce ({v0}ᶜ : Set (Fin n))).induce (({s} : Finset ({v0}ᶜ : Set (Fin n))) : Set ({v0}ᶜ : Set (Fin n)))).Connected :=
        { preconnected := fun x y => by
            have hx : x = y := Subtype.ext ((Finset.mem_singleton.mp x.2).trans (Finset.mem_singleton.mp y.2).symm)
            subst hx; exact SimpleGraph.Reachable.refl _,
          nonempty := ⟨⟨s, Finset.mem_singleton_self s⟩⟩ }
      have hfl := lem_flanks_sideEqv (IG.induce ({v0}ᶜ : Set (Fin n))) hconnGv (Finset.singleton_nonempty s) hSconn
      have hf1L : ⟨f1, hv0_ne_f1⟩ ∈ Finset.univ.filter (fun u : ({v0}ᶜ : Set (Fin n)) =>
          ∀ t ∈ ({s} : Finset ({v0}ᶜ : Set (Fin n))), (IG.induce ({v0}ᶜ : Set (Fin n))).r u < (IG.induce ({v0}ᶜ : Set (Fin n))).l t) := by
        simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton, true_and, forall_eq]
        exact (mem_pF1 IG f1).mp hf1 s.1 hsG
      have hf2R : ⟨f2, hv0_ne_f2⟩ ∈ Finset.univ.filter (fun w : ({v0}ᶜ : Set (Fin n)) =>
          ∀ t ∈ ({s} : Finset ({v0}ᶜ : Set (Fin n))), (IG.induce ({v0}ᶜ : Set (Fin n))).r t < (IG.induce ({v0}ᶜ : Set (Fin n))).l w) := by
        simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton, true_and, forall_eq]

        have hns : ¬ G.Adj v0 s.1 := by
          intro had
          have hd := (Finset.mem_filter.mp hs).2.trans hmaxGv
          rw [degree_induce_compl] at hd
          simp only [if_pos had] at hd
          have := degree_le_pMaxDeg G s.1
          omega
        have hsL : IG.l s.1 ≤ IG.r v0 := by
          by_contra! hlt
          have hu := (IG.hadj u2 v0).mp (SimpleGraph.mem_neighborFinset _ _ _ |>.mp hv0N)
          -- Otherwise the maximum interval s lies inside u2 while
          -- missing v0, a strict closed-neighborhood inclusion.
          have hsub : pClosedNbhd G s.1 ⊂ pClosedNbhd G u2 := by
            refine ⟨?_, ?_⟩
            · intro z hz
              rw [mem_pClosedNbhd_overlap IG] at hz ⊢
              exact ⟨hu.2.1.trans (hlt.le.trans hz.1), hz.2.trans (hu2_max _ hsG)⟩
            · intro hrev
              have hm := hrev ((mem_pClosedNbhd G u2 v0).mpr
                (Or.inr (SimpleGraph.mem_neighborFinset _ _ _ |>.mp hv0N)))
              exact hlt.not_ge ((mem_pClosedNbhd_overlap IG s.1 v0).mp hm).1
          have hlt' := Finset.card_lt_card hsub
          have hc (z : Fin n) : (pClosedNbhd G z).card = G.degree z + 1 := by
            simp [pClosedNbhd, SimpleGraph.mem_neighborFinset]
          rw [hc, hc, (Finset.mem_filter.mp hsG).2, (Finset.mem_filter.mp hu2V).2] at hlt'
          exact (lt_irrefl _ hlt')
        have hlt : IG.r s.1 < IG.l v0 := by
          by_contra! hle
          exact hns ((IG.hadj _ _).mpr ⟨Ne.symm (show s.1 ≠ v0 from s.2), hle, hsL⟩)
        exact hlt.trans_le (hyR_max _ (Finset.mem_erase.mpr ⟨hv0L, hv0N⟩))
      have hds_ge : pMaxDeg (G.induce ({v0}ᶜ : Set (Fin n))) - 1 ≤ (G.induce ({v0}ᶜ : Set (Fin n))).degree s := by
        have := (Finset.mem_filter.mp hs).2; exact le_trans (Nat.sub_le _ _) (le_of_eq this.symm)
      have hnot_eqv := hfl.2.2.2 ⟨s, Finset.mem_singleton_self s, hds_ge⟩ _ hf1L _ hf2R
      have hcs : pClosedNbhdSet (G.induce ({v0}ᶜ : Set (Fin n))) {s} = pClosedNbhd (G.induce ({v0}ᶜ : Set (Fin n))) s := by
        simp [pClosedNbhdSet]
      exact ⟨⟨f1, hv0_ne_f1⟩, ⟨f2, hv0_ne_f2⟩, hcs ▸ (hfl.1 _).mpr (Or.inl hf1L),
        hcs ▸ (hfl.1 _).mpr (Or.inr hf2R), hnot_eqv⟩
    -- Transport (1), (2), (3) to w0 := σ v0 in H!
    let w0 := σ v0
    rcases cards v0 with ⟨φ⟩
    have hconnHw : (H.induce ({w0}ᶜ : Set (Fin n))).Connected :=
      { preconnected := fun a b => by
          obtain ⟨p⟩ := hconnGv (φ.symm a) (φ.symm b)
          have hmap := p.map ({ toFun := φ, map_rel' := fun h => φ.map_rel_iff.mpr h } :
            G.induce ({v0}ᶜ : Set (Fin n)) →g H.induce ({w0}ᶜ : Set (Fin n)))
          simpa using hmap.reachable,
        nonempty := ⟨φ ⟨u2, hv0_ne_u2.symm⟩⟩ }
    have hmaxHw : pMaxDeg (H.induce ({w0}ᶜ : Set (Fin n))) = pMaxDeg H := by
      rw [← pMaxDeg_iso φ, hmaxGv, hmax_eq]
    have h2sides_H : ∀ s ∈ pVmax (H.induce ({w0}ᶜ : Set (Fin n))),
        ∃ a b : ({w0}ᶜ : Set (Fin n)),
          a ∉ pClosedNbhd (H.induce ({w0}ᶜ : Set (Fin n))) s ∧
          b ∉ pClosedNbhd (H.induce ({w0}ᶜ : Set (Fin n))) s ∧
          ¬ pSideEqv (H.induce ({w0}ᶜ : Set (Fin n))) {s} a b := by
      intro s hs
      have hs' : φ.symm s ∈ pVmax (G.induce ({v0}ᶜ : Set (Fin n))) :=
        (mem_pVmax_iso φ (φ.symm s)).mpr (by simpa using hs)
      obtain ⟨a, b, ha, hb, hneq⟩ := h2sides_G (φ.symm s) hs'
      refine ⟨φ a, φ b, ?_, ?_, ?_⟩
      · intro h; exact ha ((mem_pClosedNbhd_iso φ (φ.symm s) a).mpr (by simpa using h))
      · intro h; exact hb ((mem_pClosedNbhd_iso φ (φ.symm s) b).mpr (by simpa using h))
      · intro h
        have h1 := (pSideEqv_iso φ {φ.symm s} a b).mpr (by simpa using h)
        exact hneq h1
    -- Now prove (pFlankVerts H).Nonempty by contradiction!
    by_contra hF_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hF_empty
    have hflH := pBulk_flanks_of_tidy IH hIH hconnH
    have hF1H_e : pF1 IH = ∅ := by
      have : _ ∪ _ = ∅ := hflH.1.symm.trans hF_empty
      exact (Finset.union_eq_empty.mp this).1
    have hF2H_e : pF2 IH = ∅ := by
      have : _ ∪ _ = ∅ := hflH.1.symm.trans hF_empty
      exact (Finset.union_eq_empty.mp this).2
    have hVneH := pVmax_nonempty H
    obtain ⟨v1, hv1V, hv1_min⟩ := Finset.exists_min_image (pVmax H) IH.l hVneH
    obtain ⟨v2, hv2V, hv2_max⟩ := Finset.exists_max_image (pVmax H) IH.r hVneH
    have hVconnH_not : ¬ (H.induce (pVmax H : Set (Fin n))).Connected := fun h => hVconn (hVconn_iff.mpr h)
    have hv12_na : ¬ H.Adj v1 v2 ∧ v1 ≠ v2 := by
      have hbad : H.Adj v1 v2 ∨ v1 = v2 → (H.induce (pVmax H : Set (Fin n))).Connected := by
        intro h
        have hreach : ∀ s : (pVmax H : Set (Fin n)),
            (H.induce (pVmax H : Set (Fin n))).Reachable ⟨v1, hv1V⟩ s := by
          intro ⟨s, hs⟩
          by_cases hs1 : s = v1
          · subst hs1; exact SimpleGraph.Reachable.refl _
          by_cases hs2 : s = v2
          · subst hs2
            rcases h with hadj | heq
            · exact SimpleGraph.Adj.reachable hadj
            · subst heq; exact SimpleGraph.Reachable.refl _
          have hls := hv1_min s hs; have hrs := hv2_max s hs
          by_cases h1 : IH.l s ≤ IH.r v1
          · exact SimpleGraph.Adj.reachable (show H.Adj v1 s from
              (IH.hadj v1 s).mpr ⟨Ne.symm hs1, by linarith [IH.hlr s], h1⟩)
          · push Not at h1
            rcases h with hadj | heq
            · have hov := (IH.hadj v1 v2).mp hadj
              have hadj2 : H.Adj v2 s := (IH.hadj v2 s).mpr ⟨Ne.symm hs2, by linarith [IH.hlr s], by linarith [IH.hlr s, hrs]⟩
              exact (SimpleGraph.Adj.reachable (show (H.induce (pVmax H : Set (Fin n))).Adj ⟨v1, hv1V⟩ ⟨v2, hv2V⟩ from hadj)).trans
                (SimpleGraph.Adj.reachable (show (H.induce (pVmax H : Set (Fin n))).Adj ⟨v2, hv2V⟩ ⟨s, hs⟩ from hadj2))
            · subst heq; linarith [IH.hlr s]
        exact { preconnected := fun a b => (hreach a).symm.trans (hreach b), nonempty := ⟨⟨v1, hv1V⟩⟩ }
      exact ⟨fun h => hVconnH_not (hbad (Or.inl h)), fun h => hVconnH_not (hbad (Or.inr h))⟩
    have hv1_lt_v2 : IH.r v1 < IH.l v2 := by
      have hna := hv12_na.1; rw [IH.hadj] at hna; push Not at hna
      exact hna hv12_na.2 (le_trans (hv1_min v2 hv2V) (IH.hlr v2))
    -- w0 cannot be in both N[v1] and N[v2]!
    have hw0_not_both : w0 ∉ pClosedNbhd H v1 ∨ w0 ∉ pClosedNbhd H v2 := by
      by_contra hboth; push Not at hboth
      have h1 := (mem_pClosedNbhd_overlap IH v1 w0).mp hboth.1
      have h2 := (mem_pClosedNbhd_overlap IH v2 w0).mp hboth.2
      -- Every s ∈ pVmax H has w0 ∈ pClosedNbhd H s!
      have hall : ∀ s ∈ pVmax H, w0 ∈ pClosedNbhd H s := by
        intro s hs
        rw [mem_pClosedNbhd_overlap IH s w0]
        constructor
        · by_contra hlt; push Not at hlt
          -- IH.r w0 < IH.l s <= IH.r s <= IH.r v2, and IH.l v2 <= IH.r w0 < IH.l s <= IH.r s <= IH.r v2
          -- So pClosedNbhd H s ⊆ pClosedNbhd H v2 ⇒ equal degrees ⇒ equal closed nbhds ⇒ tidy gives IH.l v2 <= IH.l s AND IH.l s <= IH.l v2!
          have hsub : pClosedNbhd H s ⊆ pClosedNbhd H v2 := by
            intro t ht; rw [mem_pClosedNbhd_overlap IH] at ht ⊢
            exact ⟨by linarith [hv2_max s hs], by linarith [hv2_max s hs]⟩
          have hcard : (pClosedNbhd H s).card = (pClosedNbhd H v2).card := by
            have hns : s ∉ H.neighborFinset s := by simp [SimpleGraph.mem_neighborFinset]
            have hnv2 : v2 ∉ H.neighborFinset v2 := by simp [SimpleGraph.mem_neighborFinset]
            simp only [pClosedNbhd, Finset.card_insert_of_notMem hns, Finset.card_insert_of_notMem hnv2,
              SimpleGraph.card_neighborFinset_eq_degree, (Finset.mem_filter.mp hs).2, (Finset.mem_filter.mp hv2V).2]
          have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
          have htidy2 := (hIH v2 {s} (Finset.singleton_nonempty s) (by simp [pClosedNbhdSet, heq])).1
          simp only [Finset.mem_singleton, exists_eq_left] at htidy2
          linarith
        · by_contra hlt; push Not at hlt
          have hsub : pClosedNbhd H s ⊆ pClosedNbhd H v1 := by
            intro t ht; rw [mem_pClosedNbhd_overlap IH] at ht ⊢
            exact ⟨by linarith [hv1_min s hs], by linarith [hv1_min s hs]⟩
          have hcard : (pClosedNbhd H s).card = (pClosedNbhd H v1).card := by
            have hns : s ∉ H.neighborFinset s := by simp [SimpleGraph.mem_neighborFinset]
            have hnv1 : v1 ∉ H.neighborFinset v1 := by simp [SimpleGraph.mem_neighborFinset]
            simp only [pClosedNbhd, Finset.card_insert_of_notMem hns, Finset.card_insert_of_notMem hnv1,
              SimpleGraph.card_neighborFinset_eq_degree, (Finset.mem_filter.mp hs).2, (Finset.mem_filter.mp hv1V).2]
          have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
          have htidy1 := (hIH v1 {s} (Finset.singleton_nonempty s) (by simp [pClosedNbhdSet, heq])).2
          simp only [Finset.mem_singleton, exists_eq_left] at htidy1
          linarith
      -- Contradicts pMaxDeg (H - w0) = pMaxDeg H!
      have : Nonempty ({w0}ᶜ : Set (Fin n)) := ⟨⟨v1, fun h => by
        -- Wait: what if w0 = v1? Then v1 ∈ pClosedNbhd H v2 means H.Adj v1 v2, impossible!
        have := (mem_pClosedNbhd H v2 v1).mp (h ▸ hboth.2)
        rcases this with h' | h'
        · exact hv12_na.2 h'
        · exact hv12_na.1 h'.symm⟩⟩
      obtain ⟨x, hx⟩ := pVmax_nonempty (H.induce ({w0}ᶜ : Set (Fin n)))
      have hdx : (H.induce ({w0}ᶜ : Set (Fin n))).degree x = pMaxDeg H :=
        (Finset.mem_filter.mp hx).2.trans hmaxHw
      have hdel := degree_induce_compl H w0 x
      by_cases hxV : x.1 ∈ pVmax H
      · have hw_x := hall x.1 hxV
        rw [mem_pClosedNbhd] at hw_x
        have hadj : H.Adj w0 x.1 := by
          rcases hw_x with heq | hadj
          · exact (x.2 heq.symm).elim
          · exact hadj.symm
        rw [if_pos hadj, (Finset.mem_filter.mp hxV).2] at hdel
        omega
      · have hlt : H.degree x.1 < pMaxDeg H := lt_of_le_of_ne (degree_le_pMaxDeg H x.1)
          (fun h => hxV (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
        split_ifs at hdel <;> omega
    -- Now whichever of v1, v2 is not in N[w0] has at most ONE side in H - w0!
    rcases hw0_not_both with hw1 | hw2
    · rw [mem_pClosedNbhd] at hw1; push Not at hw1
      have hv1_in : ⟨v1, hw1.1.symm⟩ ∈ pVmax (H.induce ({w0}ᶜ : Set (Fin n))) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [hmaxHw, degree_induce_compl]; dsimp only
        rw [if_neg (fun h => hw1.2 h.symm)]
        exact (Finset.mem_filter.mp hv1V).2
      obtain ⟨a, b, ha, hb, hneq⟩ := h2sides_H ⟨v1, hw1.1.symm⟩ hv1_in
      have hSconn : ((H.induce ({w0}ᶜ : Set (Fin n))).induce (({⟨v1, hw1.1.symm⟩} : Finset ({w0}ᶜ : Set (Fin n))) : Set _)).Connected :=
        { preconnected := fun x y => by
            have : x = y := Subtype.ext ((Finset.mem_singleton.mp x.2).trans (Finset.mem_singleton.mp y.2).symm)
            subst this; exact SimpleGraph.Reachable.refl _,
          nonempty := ⟨⟨⟨v1, hw1.1.symm⟩, Finset.mem_singleton_self _⟩⟩ }
      have hfl := lem_flanks_sideEqv (IH.induce ({w0}ᶜ : Set (Fin n))) hconnHw (Finset.singleton_nonempty _) hSconn
      have hcs : pClosedNbhdSet (H.induce ({w0}ᶜ : Set (Fin n))) {⟨v1, hw1.1.symm⟩} =
          pClosedNbhd (H.induce ({w0}ᶜ : Set (Fin n))) ⟨v1, hw1.1.symm⟩ := by simp [pClosedNbhdSet]
      have hnoL : ∀ x : ({w0}ᶜ : Set (Fin n)), ¬ (IH.r x.1 < IH.l v1) := by
        intro x hlt
        have hmem : x.1 ∈ pF1 IH :=
          (mem_pF1 IH x.1).mpr (fun s hs => lt_of_lt_of_le hlt (hv1_min s hs))
        rw [hF1H_e] at hmem; exact Finset.notMem_empty _ hmem
      have haR : a ∈ Finset.univ.filter (fun w : ({w0}ᶜ : Set (Fin n)) =>
          ∀ t ∈ ({⟨v1, hw1.1.symm⟩} : Finset _), (IH.induce ({w0}ᶜ : Set (Fin n))).r t < (IH.induce ({w0}ᶜ : Set (Fin n))).l w) := by
        rcases (hfl.1 a).mp (hcs.symm ▸ ha) with hL | hR
        · exact (hnoL a ((Finset.mem_filter.mp hL).2 _ (Finset.mem_singleton_self _))).elim
        · exact hR
      have hbR : b ∈ Finset.univ.filter (fun w : ({w0}ᶜ : Set (Fin n)) =>
          ∀ t ∈ ({⟨v1, hw1.1.symm⟩} : Finset _), (IH.induce ({w0}ᶜ : Set (Fin n))).r t < (IH.induce ({w0}ᶜ : Set (Fin n))).l w) := by
        rcases (hfl.1 b).mp (hcs.symm ▸ hb) with hL | hR
        · exact (hnoL b ((Finset.mem_filter.mp hL).2 _ (Finset.mem_singleton_self _))).elim
        · exact hR
      exact hneq (hfl.2.2.1 a haR b hbR)
    · rw [mem_pClosedNbhd] at hw2; push Not at hw2
      have hv2_in : ⟨v2, hw2.1.symm⟩ ∈ pVmax (H.induce ({w0}ᶜ : Set (Fin n))) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [hmaxHw, degree_induce_compl]; dsimp only
        rw [if_neg (fun h => hw2.2 h.symm)]
        exact (Finset.mem_filter.mp hv2V).2
      obtain ⟨a, b, ha, hb, hneq⟩ := h2sides_H ⟨v2, hw2.1.symm⟩ hv2_in
      have hSconn : ((H.induce ({w0}ᶜ : Set (Fin n))).induce (({⟨v2, hw2.1.symm⟩} : Finset ({w0}ᶜ : Set (Fin n))) : Set _)).Connected :=
        { preconnected := fun x y => by
            have : x = y := Subtype.ext ((Finset.mem_singleton.mp x.2).trans (Finset.mem_singleton.mp y.2).symm)
            subst this; exact SimpleGraph.Reachable.refl _,
          nonempty := ⟨⟨⟨v2, hw2.1.symm⟩, Finset.mem_singleton_self _⟩⟩ }
      have hfl := lem_flanks_sideEqv (IH.induce ({w0}ᶜ : Set (Fin n))) hconnHw (Finset.singleton_nonempty _) hSconn
      have hcs : pClosedNbhdSet (H.induce ({w0}ᶜ : Set (Fin n))) {⟨v2, hw2.1.symm⟩} =
          pClosedNbhd (H.induce ({w0}ᶜ : Set (Fin n))) ⟨v2, hw2.1.symm⟩ := by simp [pClosedNbhdSet]
      have hnoR : ∀ x : ({w0}ᶜ : Set (Fin n)), ¬ (IH.r v2 < IH.l x.1) := by
        intro x hlt
        have hmem : x.1 ∈ pF2 IH :=
          (mem_pF2 IH x.1).mpr (fun s hs => lt_of_le_of_lt (hv2_max s hs) hlt)
        rw [hF2H_e] at hmem; exact Finset.notMem_empty _ hmem
      have haL : a ∈ Finset.univ.filter (fun u : ({w0}ᶜ : Set (Fin n)) =>
          ∀ t ∈ ({⟨v2, hw2.1.symm⟩} : Finset _), (IH.induce ({w0}ᶜ : Set (Fin n))).r u < (IH.induce ({w0}ᶜ : Set (Fin n))).l t) := by
        rcases (hfl.1 a).mp (hcs.symm ▸ ha) with hL | hR
        · exact hL
        · exact (hnoR a ((Finset.mem_filter.mp hR).2 _ (Finset.mem_singleton_self _))).elim
      have hbL : b ∈ Finset.univ.filter (fun u : ({w0}ᶜ : Set (Fin n)) =>
          ∀ t ∈ ({⟨v2, hw2.1.symm⟩} : Finset _), (IH.induce ({w0}ᶜ : Set (Fin n))).r u < (IH.induce ({w0}ᶜ : Set (Fin n))).l t) := by
        rcases (hfl.1 b).mp (hcs.symm ▸ hb) with hL | hR
        · exact hL
        · exact (hnoR b ((Finset.mem_filter.mp hR).2 _ (Finset.mem_singleton_self _))).elim
      exact hneq (hfl.2.1 a haL b hbL)

end
end HKOSNoFlanks

namespace HKOSNoFlanks
noncomputable section
open SimpleGraph ReconstructionConjecture Finset
open scoped Classical

variable {n : ℕ} {G H : SimpleGraph (Fin n)}

/-- A nonempty flank may always be placed on the left. -/
lemma orient_left [Nonempty (Fin n)] (I : PIntervalRep G) (hc : G.Connected)
    (hf : (pFlankVerts G).Nonempty) :
    ∃ J : PIntervalRep G, PIsTidy J ∧ (pF1 J).Nonempty := by
  obtain ⟨J, hj⟩ := pExists_tidy I
  rw [(pBulk_flanks_of_tidy J hj hc).1] at hf
  rcases Finset.union_nonempty.mp hf with h | h
  · exact ⟨J, hj, h⟩
  · exact ⟨pReflect J, pIsTidy_reflect J hj, by rwa [pF1_reflect]⟩

end
end HKOSNoFlanks

namespace HKOSNoFlanks
noncomputable section
open SimpleGraph ReconstructionConjecture Finset
open scoped Classical

/- ### Section 3: Clean Clique Separations, Reconstruction-by-Separation, Distant Vertex Lemma -/

def IsCleanSep {n : ℕ} (G : SimpleGraph (Fin n)) (A C B : Finset (Fin n)) : Prop :=
  Disjoint A C ∧ Disjoint C B ∧ Disjoint A B ∧ A ∪ C ∪ B = Finset.univ ∧
  (∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) ∧
  (∀ c1 ∈ C, ∀ c2 ∈ C, c1 ≠ c2 → G.Adj c1 c2) ∧
  (∀ c1 ∈ C, ∀ c2 ∈ C,
    (G.neighborFinset c1 ∩ A ⊆ G.neighborFinset c2 ∩ A ∨
      G.neighborFinset c2 ∩ A ⊆ G.neighborFinset c1 ∩ A) ∧
    (G.neighborFinset c1 ∩ B ⊆ G.neighborFinset c2 ∩ B ∨
      G.neighborFinset c2 ∩ B ⊆ G.neighborFinset c1 ∩ B))

lemma isCleanSep_of_cutpoint {n : ℕ} {G : SimpleGraph (Fin n)} (I : PIntervalRep G)
    (A C B : Finset (Fin n)) (cStar : ℝ)
    (hAC : Disjoint A C) (hCB : Disjoint C B) (hAB : Disjoint A B)
    (hcov : A ∪ C ∪ B = Finset.univ)
    (hA : ∀ a ∈ A, I.r a < cStar)
    (hC : ∀ c ∈ C, I.l c ≤ cStar ∧ cStar ≤ I.r c)
    (hB : ∀ b ∈ B, cStar < I.l b) :
    IsCleanSep G A C B := by
  refine ⟨hAC, hCB, hAB, hcov, ?_, ?_, ?_⟩
  · intro a ha b hb hadj
    have := (I.hadj a b).mp hadj
    linarith [hA a ha, hB b hb]
  · intro c1 hc1 c2 hc2 hne
    rw [I.hadj]
    exact ⟨hne, by linarith [(hC c1 hc1).1, (hC c2 hc2).2], by linarith [(hC c2 hc2).1, (hC c1 hc1).2]⟩
  · intro c1 hc1 c2 hc2
    constructor
    · rcases le_total (I.l c1) (I.l c2) with h | h
      · right; intro a ha
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at ha ⊢
        refine ⟨?_, ha.2⟩
        rw [I.hadj] at ha ⊢
        have hne : c1 ≠ a := fun heq => Finset.disjoint_left.mp hAC (heq ▸ ha.2) hc1
        exact ⟨hne, by linarith [ha.1.2.1], by linarith [I.hlr a, hA a ha.2, (hC c1 hc1).2]⟩
      · left; intro a ha
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at ha ⊢
        refine ⟨?_, ha.2⟩
        rw [I.hadj] at ha ⊢
        have hne : c2 ≠ a := fun heq => Finset.disjoint_left.mp hAC (heq ▸ ha.2) hc2
        exact ⟨hne, by linarith [ha.1.2.1], by linarith [I.hlr a, hA a ha.2, (hC c2 hc2).2]⟩
    · rcases le_total (I.r c1) (I.r c2) with h | h
      · left; intro b hb
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hb ⊢
        refine ⟨?_, hb.2⟩
        rw [I.hadj] at hb ⊢
        have hne : c2 ≠ b := fun heq => Finset.disjoint_left.mp hCB hc2 (heq ▸ hb.2)
        exact ⟨hne, by linarith [I.hlr b, hB b hb.2, (hC c2 hc2).1], by linarith [hb.1.2.2]⟩
      · right; intro b hb
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hb ⊢
        refine ⟨?_, hb.2⟩
        rw [I.hadj] at hb ⊢
        have hne : c1 ≠ b := fun heq => Finset.disjoint_left.mp hCB hc1 (heq ▸ hb.2)
        exact ⟨hne, by linarith [I.hlr b, hB b hb.2, (hC c1 hc1).1], by linarith [hb.1.2.2]⟩

def AnnotIso {n : ℕ} (G H : SimpleGraph (Fin n)) (A C A' C' : Finset (Fin n)) : Prop :=
  ∃ φ : {x : Fin n // x ∈ A ∪ C} ≃ {y : Fin n // y ∈ A' ∪ C'},
    (∀ x y, G.Adj x.1 y.1 ↔ H.Adj (φ x).1 (φ y).1) ∧
    (∀ x, x.1 ∈ C ↔ (φ x).1 ∈ C') ∧
    (∀ x, x.1 ∈ C → G.degree x.1 = H.degree (φ x).1)

lemma cleanSep_deg_split {n : ℕ} {G : SimpleGraph (Fin n)} {A C B : Finset (Fin n)}
    (hsep : IsCleanSep G A C B) {c : Fin n} (hc : c ∈ C) :
    G.degree c = (G.neighborFinset c ∩ A).card + (G.neighborFinset c ∩ B).card + (C.card - 1) := by
  obtain ⟨hAC, hCB, hAB, hcov, _, hclq, _⟩ := hsep
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hpart : G.neighborFinset c =
      (G.neighborFinset c ∩ A) ∪ (G.neighborFinset c ∩ B) ∪ (C.erase c) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
    constructor
    · intro hcx
      have hx : x ∈ A ∪ C ∪ B := hcov.symm ▸ Finset.mem_univ x
      simp only [Finset.mem_union] at hx
      rcases hx with (hxA | hxC) | hxB
      · left; left; exact ⟨hcx, hxA⟩
      · right; exact ⟨(G.ne_of_adj hcx).symm, hxC⟩
      · left; right; exact ⟨hcx, hxB⟩
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨hne, hxC⟩)
      · exact h
      · exact h
      · exact hclq c hc x hxC hne.symm
  have hd1 : Disjoint (G.neighborFinset c ∩ A) (G.neighborFinset c ∩ B) :=
    hAB.mono Finset.inter_subset_right Finset.inter_subset_right
  have hd2 : Disjoint ((G.neighborFinset c ∩ A) ∪ (G.neighborFinset c ∩ B)) (C.erase c) := by
    rw [Finset.disjoint_union_left]
    exact ⟨hAC.mono Finset.inter_subset_right (Finset.erase_subset c C),
           hCB.symm.mono Finset.inter_subset_right (Finset.erase_subset c C)⟩
  conv_lhs => rw [hpart]
  rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
    Finset.card_erase_of_mem hc]

lemma reconst_by_sep {n : ℕ} {G H : SimpleGraph (Fin n)} {A C B A' C' B' : Finset (Fin n)}
    (hG : IsCleanSep G A C B) (hH : IsCleanSep H A' C' B')
    (hA : AnnotIso G H A C A' C') (hB : AnnotIso G H B C B' C') :
    Nonempty (G ≃g H) := by
  obtain ⟨φA, hφA_adj, hφA_C, hφA_deg⟩ := hA
  suffices h : ∀ k : ℕ, ∀ φB : {x : Fin n // x ∈ B ∪ C} ≃ {y : Fin n // y ∈ B' ∪ C'},
      (∀ x y, G.Adj x.1 y.1 ↔ H.Adj (φB x).1 (φB y).1) →
      (∀ x, x.1 ∈ C ↔ (φB x).1 ∈ C') →
      (∀ x, x.1 ∈ C → G.degree x.1 = H.degree (φB x).1) →
      (C.filter (fun c => ∃ (hcA : c ∈ A ∪ C) (hcB : c ∈ B ∪ C),
        (φA ⟨c, hcA⟩).1 ≠ (φB ⟨c, hcB⟩).1)).card ≤ k →
      Nonempty (G ≃g H) by
    obtain ⟨φB, hφB_adj, hφB_C, hφB_deg⟩ := hB
    exact h C.card φB hφB_adj hφB_C hφB_deg (Finset.card_filter_le _ _)
  intro k
  induction k with
  | zero =>
    intro φB hφB_adj hφB_C _ h0
    have hagree : ∀ (c : Fin n) (hcA : c ∈ A ∪ C) (hcB : c ∈ B ∪ C),
        c ∈ C → (φA ⟨c, hcA⟩).1 = (φB ⟨c, hcB⟩).1 := by
      intro c hcA hcB hc
      by_contra hne
      have hmem : c ∈ C.filter (fun c => ∃ (hcA : c ∈ A ∪ C) (hcB : c ∈ B ∪ C),
          (φA ⟨c, hcA⟩).1 ≠ (φB ⟨c, hcB⟩).1) :=
        Finset.mem_filter.mpr ⟨hc, hcA, hcB, hne⟩
      have hpos := Finset.card_pos.mpr ⟨c, hmem⟩
      omega
    let f : Fin n → Fin n := fun x =>
      if hx : x ∈ A ∪ C then (φA ⟨x, hx⟩).1
      else (φB ⟨x, by
        have hcov := hG.2.2.2.1
        have : x ∈ A ∪ C ∪ B := hcov.symm ▸ Finset.mem_univ x
        simp only [Finset.mem_union] at this hx ⊢
        tauto⟩).1
    have hf_A : ∀ (x : Fin n) (hx : x ∈ A ∪ C), f x = (φA ⟨x, hx⟩).1 := fun x hx => by
      dsimp only [f]; rw [dif_pos hx]
    have hf_B : ∀ (x : Fin n) (hx : x ∈ B ∪ C), f x = (φB ⟨x, hx⟩).1 := by
      intro x hx
      by_cases hxA : x ∈ A ∪ C
      · have hxC : x ∈ C := by
          simp only [Finset.mem_union] at hx hxA
          rcases hxA with h1 | h1
          · rcases hx with h2 | h2
            · exact (Finset.disjoint_left.mp hG.2.2.1 h1 h2).elim
            · exact h2
          · exact h1
        rw [hf_A x hxA]
        exact hagree x hxA hx hxC
      · dsimp only [f]; rw [dif_neg hxA]
    have hf_inj : Function.Injective f := by
      intro x y hxy
      by_cases hx : x ∈ A ∪ C
      · by_cases hy : y ∈ A ∪ C
        · rw [hf_A x hx, hf_A y hy] at hxy
          exact congrArg Subtype.val (φA.injective (Subtype.ext hxy))
        · have hyB : y ∈ B := by
            have := hG.2.2.2.1.symm ▸ Finset.mem_univ y
            simp only [Finset.mem_union] at this hy; tauto
          have hyBC : y ∈ B ∪ C := Finset.mem_union_left _ hyB
          rw [hf_A x hx, hf_B y hyBC] at hxy
          have h1 : (φB ⟨y, hyBC⟩).1 ∈ B' := by
            have hmem := (φB ⟨y, hyBC⟩).2
            have hnotC : (φB ⟨y, hyBC⟩).1 ∉ C' := fun hc' =>
              hy (Finset.mem_union_right _ ((hφB_C ⟨y, hyBC⟩).mpr hc'))
            simp only [Finset.mem_union] at hmem; tauto
          have h2 : (φA ⟨x, hx⟩).1 ∈ A' ∪ C' := (φA ⟨x, hx⟩).2
          rw [hxy] at h2
          simp only [Finset.mem_union] at h2
          rcases h2 with hA' | hC'
          · exact (Finset.disjoint_left.mp hH.2.2.1 hA' h1).elim
          · exact (Finset.disjoint_left.mp hH.2.1 hC' h1).elim
      · by_cases hy : y ∈ A ∪ C
        · have hxB : x ∈ B := by
            have := hG.2.2.2.1.symm ▸ Finset.mem_univ x
            simp only [Finset.mem_union] at this hx; tauto
          have hxBC : x ∈ B ∪ C := Finset.mem_union_left _ hxB
          rw [hf_B x hxBC, hf_A y hy] at hxy
          have h1 : (φB ⟨x, hxBC⟩).1 ∈ B' := by
            have hmem := (φB ⟨x, hxBC⟩).2
            have hnotC : (φB ⟨x, hxBC⟩).1 ∉ C' := fun hc' =>
              hx (Finset.mem_union_right _ ((hφB_C ⟨x, hxBC⟩).mpr hc'))
            simp only [Finset.mem_union] at hmem; tauto
          have h2 : (φA ⟨y, hy⟩).1 ∈ A' ∪ C' := (φA ⟨y, hy⟩).2
          rw [← hxy] at h2
          simp only [Finset.mem_union] at h2
          rcases h2 with hA' | hC'
          · exact (Finset.disjoint_left.mp hH.2.2.1 hA' h1).elim
          · exact (Finset.disjoint_left.mp hH.2.1 hC' h1).elim
        · have hxBC : x ∈ B ∪ C := by
            have := hG.2.2.2.1.symm ▸ Finset.mem_univ x
            simp only [Finset.mem_union] at this hx ⊢; tauto
          have hyBC : y ∈ B ∪ C := by
            have := hG.2.2.2.1.symm ▸ Finset.mem_univ y
            simp only [Finset.mem_union] at this hy ⊢; tauto
          rw [hf_B x hxBC, hf_B y hyBC] at hxy
          exact congrArg Subtype.val (φB.injective (Subtype.ext hxy))
    let e : Fin n ≃ Fin n := Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hf_inj)
    refine ⟨⟨e, ?_⟩⟩
    intro x y
    change H.Adj (f x) (f y) ↔ G.Adj x y
    by_cases hx : x ∈ A ∪ C
    · by_cases hy : y ∈ A ∪ C
      · rw [hf_A x hx, hf_A y hy]; exact (hφA_adj ⟨x, hx⟩ ⟨y, hy⟩).symm
      · have hyB : y ∈ B := by
          have := hG.2.2.2.1.symm ▸ Finset.mem_univ y
          simp only [Finset.mem_union] at this hy; tauto
        have hyBC : y ∈ B ∪ C := Finset.mem_union_left _ hyB
        by_cases hxC : x ∈ C
        · have hxBC : x ∈ B ∪ C := Finset.mem_union_right _ hxC
          rw [hf_B x hxBC, hf_B y hyBC]; exact (hφB_adj ⟨x, hxBC⟩ ⟨y, hyBC⟩).symm
        · have hxA : x ∈ A := by simp only [Finset.mem_union] at hx; tauto
          rw [hf_A x hx, hf_B y hyBC]
          have hfxA' : (φA ⟨x, hx⟩).1 ∈ A' := by
            have hmem := (φA ⟨x, hx⟩).2
            have hnc : (φA ⟨x, hx⟩).1 ∉ C' := fun h => hxC ((hφA_C ⟨x, hx⟩).mpr h)
            simp only [Finset.mem_union] at hmem; tauto
          have hfyB' : (φB ⟨y, hyBC⟩).1 ∈ B' := by
            have hmem := (φB ⟨y, hyBC⟩).2
            have hnc : (φB ⟨y, hyBC⟩).1 ∉ C' := fun h => hy (Finset.mem_union_right _ ((hφB_C ⟨y, hyBC⟩).mpr h))
            simp only [Finset.mem_union] at hmem; tauto
          exact ⟨fun h => (hH.2.2.2.2.1 _ hfxA' _ hfyB' h).elim,
                 fun h => (hG.2.2.2.2.1 _ hxA _ hyB h).elim⟩
    · by_cases hy : y ∈ A ∪ C
      · have hxB : x ∈ B := by
          have := hG.2.2.2.1.symm ▸ Finset.mem_univ x
          simp only [Finset.mem_union] at this hx; tauto
        have hxBC : x ∈ B ∪ C := Finset.mem_union_left _ hxB
        by_cases hyC : y ∈ C
        · have hyBC : y ∈ B ∪ C := Finset.mem_union_right _ hyC
          rw [hf_B x hxBC, hf_B y hyBC]; exact (hφB_adj ⟨x, hxBC⟩ ⟨y, hyBC⟩).symm
        · have hyA : y ∈ A := by simp only [Finset.mem_union] at hy; tauto
          rw [hf_B x hxBC, hf_A y hy]
          have hfxB' : (φB ⟨x, hxBC⟩).1 ∈ B' := by
            have hmem := (φB ⟨x, hxBC⟩).2
            have hnc : (φB ⟨x, hxBC⟩).1 ∉ C' := fun h => hx (Finset.mem_union_right _ ((hφB_C ⟨x, hxBC⟩).mpr h))
            simp only [Finset.mem_union] at hmem; tauto
          have hfyA' : (φA ⟨y, hy⟩).1 ∈ A' := by
            have hmem := (φA ⟨y, hy⟩).2
            have hnc : (φA ⟨y, hy⟩).1 ∉ C' := fun h => hyC ((hφA_C ⟨y, hy⟩).mpr h)
            simp only [Finset.mem_union] at hmem; tauto
          exact ⟨fun h => (hH.2.2.2.2.1 _ hfyA' _ hfxB' h.symm).elim,
                 fun h => (hG.2.2.2.2.1 _ hyA _ hxB h.symm).elim⟩
      · have hxBC : x ∈ B ∪ C := by
          have := hG.2.2.2.1.symm ▸ Finset.mem_univ x
          simp only [Finset.mem_union] at this hx ⊢; tauto
        have hyBC : y ∈ B ∪ C := by
          have := hG.2.2.2.1.symm ▸ Finset.mem_univ y
          simp only [Finset.mem_union] at this hy ⊢; tauto
        rw [hf_B x hxBC, hf_B y hyBC]; exact (hφB_adj ⟨x, hxBC⟩ ⟨y, hyBC⟩).symm
  | succ k ih =>
    intro φB hφB_adj hφB_C hφB_deg hle
    let S := C.filter (fun c => ∃ (hcA : c ∈ A ∪ C) (hcB : c ∈ B ∪ C),
      (φA ⟨c, hcA⟩).1 ≠ (φB ⟨c, hcB⟩).1)
    by_cases hS : S.card = 0
    · exact ih φB hφB_adj hφB_C hφB_deg (by change S.card ≤ k; omega)
    · obtain ⟨c0, hc0S⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      obtain ⟨hc0C, hc0A, hc0B, hne0⟩ := Finset.mem_filter.mp hc0S
      let y1 : {y : Fin n // y ∈ B' ∪ C'} := φB ⟨c0, hc0B⟩
      have hy1C' : y1.1 ∈ C' := (hφB_C ⟨c0, hc0B⟩).mp hc0C
      have hy2C' : (φA ⟨c0, hc0A⟩).1 ∈ C' := (hφA_C ⟨c0, hc0A⟩).mp hc0C
      let y2 : {y : Fin n // y ∈ B' ∪ C'} := ⟨(φA ⟨c0, hc0A⟩).1, Finset.mem_union_right _ hy2C'⟩
      -- Show y1 and y2 are false twins in H[B' ∪ C'] and have equal degree in H!
      have hdeg_y : H.degree y1.1 = H.degree y2.1 :=
        (hφB_deg ⟨c0, hc0B⟩ hc0C).symm.trans (hφA_deg ⟨c0, hc0A⟩ hc0C)
      have hC_card : C.card = C'.card := by
        refine Finset.card_bij (fun c hc => (φA ⟨c, Finset.mem_union_right _ hc⟩).1) ?_ ?_ ?_
        · intro c hc; exact (hφA_C ⟨c, Finset.mem_union_right _ hc⟩).mp hc
        · intro c1 _ c2 _ h; exact congrArg Subtype.val (φA.injective (Subtype.ext h))
        · intro y hy
          let x := φA.symm ⟨y, Finset.mem_union_right _ hy⟩
          have hxC : x.1 ∈ C := (hφA_C x).mpr (by simp [x, hy])
          exact ⟨x.1, hxC, by simp [x]⟩
      have hdegA_eq : (G.neighborFinset c0 ∩ A).card = (H.neighborFinset y2.1 ∩ A').card := by
        refine Finset.card_bij (fun a ha => (φA ⟨a, Finset.mem_union_left _ (Finset.mem_inter.mp ha).2⟩).1) ?_ ?_ ?_
        · intro a ha
          obtain ⟨hadj, haA⟩ := Finset.mem_inter.mp ha
          rw [SimpleGraph.mem_neighborFinset] at hadj
          refine Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr ((hφA_adj ⟨c0, hc0A⟩ ⟨a, _⟩).mp hadj), ?_⟩
          have hmem := (φA ⟨a, Finset.mem_union_left _ haA⟩).2
          have hnc : (φA ⟨a, Finset.mem_union_left _ haA⟩).1 ∉ C' := fun h =>
            Finset.disjoint_left.mp hG.1 haA ((hφA_C ⟨a, _⟩).mpr h)
          simp only [Finset.mem_union] at hmem; tauto
        · intro a1 _ a2 _ h; exact congrArg Subtype.val (φA.injective (Subtype.ext h))
        · intro y hy
          obtain ⟨hadj, hyA'⟩ := Finset.mem_inter.mp hy
          rw [SimpleGraph.mem_neighborFinset] at hadj
          let x := φA.symm ⟨y, Finset.mem_union_left _ hyA'⟩
          have hxA : x.1 ∈ A := by
            have hmem := x.2
            have hnc : x.1 ∉ C := fun h =>
              Finset.disjoint_left.mp hH.1 hyA' (by
                have := (hφA_C x).mp h; simpa [x] using this)
            simp only [Finset.mem_union] at hmem; tauto
          have hadj_x : G.Adj c0 x.1 := (hφA_adj ⟨c0, hc0A⟩ x).mpr (by simpa [x, y2] using hadj)
          refine ⟨x.1, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hadj_x, hxA⟩, ?_⟩
          simp [x]
      have hdegB_eq : (G.neighborFinset c0 ∩ B).card = (H.neighborFinset y1.1 ∩ B').card := by
        refine Finset.card_bij (fun b hb => (φB ⟨b, Finset.mem_union_left _ (Finset.mem_inter.mp hb).2⟩).1) ?_ ?_ ?_
        · intro b hb
          obtain ⟨hadj, hbB⟩ := Finset.mem_inter.mp hb
          rw [SimpleGraph.mem_neighborFinset] at hadj
          refine Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr ((hφB_adj ⟨c0, hc0B⟩ ⟨b, _⟩).mp hadj), ?_⟩
          have hmem := (φB ⟨b, Finset.mem_union_left _ hbB⟩).2
          have hnc : (φB ⟨b, Finset.mem_union_left _ hbB⟩).1 ∉ C' := fun h =>
            Finset.disjoint_left.mp hG.2.1 ((hφB_C ⟨b, _⟩).mpr h) hbB
          simp only [Finset.mem_union] at hmem; tauto
        · intro b1 _ b2 _ h; exact congrArg Subtype.val (φB.injective (Subtype.ext h))
        · intro y hy
          obtain ⟨hadj, hyB'⟩ := Finset.mem_inter.mp hy
          rw [SimpleGraph.mem_neighborFinset] at hadj
          let x := φB.symm ⟨y, Finset.mem_union_left _ hyB'⟩
          have hxB : x.1 ∈ B := by
            have hmem := x.2
            have hnc : x.1 ∉ C := fun h =>
              Finset.disjoint_left.mp hH.2.1 (by have := (hφB_C x).mp h; simpa [x] using this) hyB'
            simp only [Finset.mem_union] at hmem; tauto
          have hadj_x : G.Adj c0 x.1 := (hφB_adj ⟨c0, hc0B⟩ x).mpr (by simpa [x, y1] using hadj)
          refine ⟨x.1, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hadj_x, hxB⟩, ?_⟩
          simp [x]
      have hB'_card_eq : (H.neighborFinset y1.1 ∩ B').card = (H.neighborFinset y2.1 ∩ B').card := by
        have h1 := cleanSep_deg_split hG hc0C
        have h2 := cleanSep_deg_split hH hy2C'
        have h3 : G.degree c0 = H.degree y2.1 := hφA_deg ⟨c0, hc0A⟩ hc0C
        dsimp only [y1, y2] at *
        omega
      have hB'_nb_eq : H.neighborFinset y1.1 ∩ B' = H.neighborFinset y2.1 ∩ B' := by
        rcases (hH.2.2.2.2.2.2 y1.1 hy1C' y2.1 hy2C').2 with hsub | hsub
        · exact Finset.eq_of_subset_of_card_le hsub (by omega)
        · exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
      -- Swap y1 and y2 in φB!
      let φB' := φB.trans (Equiv.swap y1 y2)
      have hswap_adj : ∀ u v : {y : Fin n // y ∈ B' ∪ C'},
          H.Adj u.1 v.1 ↔ H.Adj (Equiv.swap y1 y2 u).1 (Equiv.swap y1 y2 v).1 := by
        have htwin : ∀ z : {y : Fin n // y ∈ B' ∪ C'}, z ≠ y1 → z ≠ y2 →
            (H.Adj y1.1 z.1 ↔ H.Adj y2.1 z.1) := by
          intro z hz1 hz2
          by_cases hzC : z.1 ∈ C'
          · exact ⟨fun _ => hH.2.2.2.2.2.1 y2.1 hy2C' z.1 hzC (fun h => hz2 (Subtype.ext h.symm)),
                   fun _ => hH.2.2.2.2.2.1 y1.1 hy1C' z.1 hzC (fun h => hz1 (Subtype.ext h.symm))⟩
          · have hzB' : z.1 ∈ B' := by have := z.2; simp only [Finset.mem_union] at this; tauto
            have hiff : z.1 ∈ H.neighborFinset y1.1 ∩ B' ↔ z.1 ∈ H.neighborFinset y2.1 ∩ B' := by
              rw [hB'_nb_eq]
            simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, hzB', and_true] at hiff
            exact hiff
        intro u v
        by_cases hu1 : u = y1
        · subst hu1; rw [Equiv.swap_apply_left]
          by_cases hv1 : v = y1
          · subst hv1; rw [Equiv.swap_apply_left]; simp
          · by_cases hv2 : v = y2
            · subst hv2; rw [Equiv.swap_apply_right]; exact ⟨Adj.symm, Adj.symm⟩
            · rw [Equiv.swap_apply_of_ne_of_ne hv1 hv2]; exact htwin v hv1 hv2
        · by_cases hu2 : u = y2
          · subst hu2; rw [Equiv.swap_apply_right]
            by_cases hv1 : v = y1
            · subst hv1; rw [Equiv.swap_apply_left]; exact ⟨Adj.symm, Adj.symm⟩
            · by_cases hv2 : v = y2
              · subst hv2; rw [Equiv.swap_apply_right]; simp
              · rw [Equiv.swap_apply_of_ne_of_ne hv1 hv2]; exact (htwin v hv1 hv2).symm
          · rw [Equiv.swap_apply_of_ne_of_ne hu1 hu2]
            by_cases hv1 : v = y1
            · subst hv1; rw [Equiv.swap_apply_left]
              exact ⟨fun h => (htwin u hu1 hu2 |>.mp h.symm).symm,
                     fun h => (htwin u hu1 hu2 |>.mpr h.symm).symm⟩
            · by_cases hv2 : v = y2
              · subst hv2; rw [Equiv.swap_apply_right]
                exact ⟨fun h => (htwin u hu1 hu2 |>.mpr h.symm).symm,
                       fun h => (htwin u hu1 hu2 |>.mp h.symm).symm⟩
              · rw [Equiv.swap_apply_of_ne_of_ne hv1 hv2]
      have hφB'_adj : ∀ x y, G.Adj x.1 y.1 ↔ H.Adj (φB' x).1 (φB' y).1 := fun x y =>
        (hφB_adj x y).trans (hswap_adj (φB x) (φB y))
      have hφB'_C : ∀ x, x.1 ∈ C ↔ (φB' x).1 ∈ C' := by
        intro x
        rw [hφB_C x]
        dsimp only [φB', Equiv.trans_apply]
        have hy2C'' : y2.1 ∈ C' := hy2C'
        by_cases h1 : φB x = y1
        · rw [h1, Equiv.swap_apply_left]; simp [hy1C', hy2C'']
        · by_cases h2 : φB x = y2
          · rw [h2, Equiv.swap_apply_right]; simp [hy1C', hy2C'']
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      have hφB'_deg : ∀ x, x.1 ∈ C → G.degree x.1 = H.degree (φB' x).1 := by
        intro x hxC
        rw [hφB_deg x hxC]
        by_cases h1 : φB x = y1
        · have ha : (φB x).1 = y1.1 := congrArg Subtype.val h1
          have hb : (φB' x).1 = y2.1 := congrArg Subtype.val (by dsimp only [φB', Equiv.trans_apply]; rw [h1, Equiv.swap_apply_left])
          rw [ha, hb]; exact hdeg_y
        · by_cases h2 : φB x = y2
          · have ha : (φB x).1 = y2.1 := congrArg Subtype.val h2
            have hb : (φB' x).1 = y1.1 := congrArg Subtype.val (by dsimp only [φB', Equiv.trans_apply]; rw [h2, Equiv.swap_apply_right])
            rw [ha, hb]; exact hdeg_y.symm
          · have hb : (φB' x).1 = (φB x).1 := congrArg Subtype.val (by dsimp only [φB', Equiv.trans_apply]; exact Equiv.swap_apply_of_ne_of_ne h1 h2)
            rw [hb]
      let S' := C.filter (fun c => ∃ (hcA : c ∈ A ∪ C) (hcB : c ∈ B ∪ C),
        (φA ⟨c, hcA⟩).1 ≠ (φB' ⟨c, hcB⟩).1)
      have hsub : S' ⊆ S.erase c0 := by
        intro c hcS'
        obtain ⟨hcC, hcA, hcB, hne'⟩ := Finset.mem_filter.mp hcS'
        have hc_ne0 : c ≠ c0 := by
          intro h; subst h
          apply hne'
          change (φA ⟨c, hcA⟩).1 = (Equiv.swap y1 y2 (φB ⟨c, hcB⟩)).1
          have : φB ⟨c, hcB⟩ = y1 := rfl
          rw [this, Equiv.swap_apply_left]
        refine Finset.mem_erase.mpr ⟨hc_ne0, Finset.mem_filter.mpr ⟨hcC, hcA, hcB, ?_⟩⟩
        intro heq
        apply hne'
        dsimp only [φB', Equiv.trans_apply]
        have h1 : φB ⟨c, hcB⟩ ≠ y1 := fun h => hc_ne0 (congrArg Subtype.val (φB.injective h))
        have h2 : φB ⟨c, hcB⟩ ≠ y2 := fun h => by
          have : (φA ⟨c, hcA⟩).1 = (φA ⟨c0, hc0A⟩).1 := heq.trans (congrArg Subtype.val h)
          exact hc_ne0 (congrArg Subtype.val (φA.injective (Subtype.ext this)))
        rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
        exact heq
      have hlt : S'.card ≤ k := by
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hc0S] at h1
        change S.card ≤ k + 1 at hle
        omega
      exact ih φB' hφB'_adj hφB'_C hφB'_deg hlt

/- ### Section 3b: Distant Vertex Lemma (HKOS Lemma 15) -/

lemma cleanSep_deg_del_split {n : ℕ} {G : SimpleGraph (Fin n)} {A C B : Finset (Fin n)}
    (hsep : IsCleanSep G A C B) {b0 c : Fin n} (hb0 : b0 ∈ B) (hc : c ∈ C)
    (hdom : ∀ b ∈ B, b ≠ b0 → G.Adj c b) :
    (G.induce ({b0}ᶜ : Set (Fin n))).degree ⟨c, fun h => Finset.disjoint_left.mp hsep.2.1 hc (h ▸ hb0)⟩ =
      (G.neighborFinset c ∩ A).card + (B.card - 1) + (C.card - 1) := by
  have h1 := cleanSep_deg_split hsep hc
  have hdel := degree_induce_compl G b0 ⟨c, fun h => Finset.disjoint_left.mp hsep.2.1 hc (h ▸ hb0)⟩
  have hB_card : (G.neighborFinset c ∩ B).card =
      if G.Adj b0 c then B.card else B.card - 1 := by
    split_ifs with hadj
    · have heq : G.neighborFinset c ∩ B = B := by
        ext b
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, and_iff_right_iff_imp]
        intro hb
        by_cases hbb : b = b0
        · exact hbb ▸ hadj.symm
        · exact hdom b hb hbb
      rw [heq]
    · have heq : G.neighborFinset c ∩ B = B.erase b0 := by
        ext b
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_erase]
        constructor
        · rintro ⟨hcb, hbB⟩
          exact ⟨fun h => hadj (h ▸ hcb.symm), hbB⟩
        · rintro ⟨hne, hbB⟩
          exact ⟨hdom b hbB hne, hbB⟩
      rw [heq, Finset.card_erase_of_mem hb0]
  rw [hdel, h1, hB_card]
  have hbpos : 1 ≤ B.card := Finset.card_pos.mpr ⟨b0, hb0⟩
  split_ifs <;> omega

lemma distant_vertex_lemma {n : ℕ} {G1 G2 : SimpleGraph (Fin n)}
    {A1 C1 B1 A2 C2 B2 : Finset (Fin n)}
    (hsep1 : IsCleanSep G1 A1 C1 B1) (hsep2 : IsCleanSep G2 A2 C2 B2)
    (hA1 : ∀ c ∈ C1, ∃ a ∈ A1, G1.Adj c a)
    (hA2 : ∀ c ∈ C2, ∃ a ∈ A2, G2.Adj c a)
    {b1 b2 : Fin n} (hb1 : b1 ∈ B1) (hb2 : b2 ∈ B2)
    (hdom1 : ∀ c ∈ C1, G1.Adj b1 c → ∀ b ∈ B1, b ≠ b1 → G1.Adj c b)
    (hdom2 : ∀ c ∈ C2, G2.Adj b2 c → ∀ b ∈ B2, b ≠ b2 → G2.Adj c b)
    (hnbdeg : ∀ d : ℕ, ((G1.neighborFinset b1).filter (fun u => G1.degree u = d)).card =
                       ((G2.neighborFinset b2).filter (fun w => G2.degree w = d)).card)
    (φ : G1.induce ({b1}ᶜ : Set (Fin n)) ≃g G2.induce ({b2}ᶜ : Set (Fin n)))
    (hφA : ∀ x : ({b1}ᶜ : Set (Fin n)), x.1 ∈ A1 ↔ (φ x).1 ∈ A2)
    (hφC : ∀ x : ({b1}ᶜ : Set (Fin n)), x.1 ∈ C1 ↔ (φ x).1 ∈ C2) :
    AnnotIso G1 G2 A1 C1 A2 C2 := by
  have hnotB1 : ∀ x, x ∈ A1 ∪ C1 → x ≠ b1 := by
    intro x hx hxb; subst hxb
    rcases Finset.mem_union.mp hx with hA | hC
    · exact Finset.disjoint_left.mp hsep1.2.2.1 hA hb1
    · exact Finset.disjoint_left.mp hsep1.2.1 hC hb1
  have hnotB2 : ∀ y, y ∈ A2 ∪ C2 → y ≠ b2 := by
    intro y hy hyb; subst hyb
    rcases Finset.mem_union.mp hy with hA | hC
    · exact Finset.disjoint_left.mp hsep2.2.2.1 hA hb2
    · exact Finset.disjoint_left.mp hsep2.2.1 hC hb2
  have hφB : ∀ x : ({b1}ᶜ : Set (Fin n)), x.1 ∈ B1 ↔ (φ x).1 ∈ B2 := by
    intro x
    have h1 := hsep1.2.2.2.1.symm ▸ Finset.mem_univ x.1
    have h2 := hsep2.2.2.2.1.symm ▸ Finset.mem_univ (φ x).1
    simp only [Finset.mem_union] at h1 h2
    have hA := hφA x; have hC := hφC x
    constructor
    · intro hxB
      have hna : x.1 ∉ A1 := fun h => Finset.disjoint_left.mp hsep1.2.2.1 h hxB
      have hnc : x.1 ∉ C1 := fun h => Finset.disjoint_left.mp hsep1.2.1 h hxB
      tauto
    · intro hyB
      have hna : (φ x).1 ∉ A2 := fun h => Finset.disjoint_left.mp hsep2.2.2.1 h hyB
      have hnc : (φ x).1 ∉ C2 := fun h => Finset.disjoint_left.mp hsep2.2.1 h hyB
      tauto
  have hC_card : C1.card = C2.card := by
    refine Finset.card_bij (fun c hc => (φ ⟨c, hnotB1 c (Finset.mem_union_right _ hc)⟩).1) ?_ ?_ ?_
    · intro c hc; exact (hφC ⟨c, _⟩).mp hc
    · intro c1 _ c2 _ h; exact congrArg Subtype.val (φ.injective (Subtype.ext h))
    · intro y hy
      let x := φ.symm ⟨y, hnotB2 y (Finset.mem_union_right _ hy)⟩
      have hxC : x.1 ∈ C1 := (hφC x).mpr (by simp [x, hy])
      exact ⟨x.1, hxC, by
        have hsub : (⟨x.1, hnotB1 x.1 (Finset.mem_union_right _ hxC)⟩ : ({b1}ᶜ : Set (Fin n))) = x := Subtype.ext rfl
        rw [hsub]; simp [x]⟩
  have hB_card : B1.card = B2.card := by
    have hB1e : (B1.erase b1).card = (B2.erase b2).card := by
      refine Finset.card_bij (fun b hb => (φ ⟨b, (Finset.mem_erase.mp hb).1⟩).1) ?_ ?_ ?_
      · intro b hb
        exact Finset.mem_erase.mpr ⟨(φ ⟨b, (Finset.mem_erase.mp hb).1⟩).2,
          (hφB ⟨b, _⟩).mp (Finset.mem_erase.mp hb).2⟩
      · intro b1' _ b2' _ h; exact congrArg Subtype.val (φ.injective (Subtype.ext h))
      · intro y hy
        obtain ⟨hyne, hyB2⟩ := Finset.mem_erase.mp hy
        let x := φ.symm ⟨y, hyne⟩
        have hxB1 : x.1 ∈ B1 := (hφB x).mpr (by simp [x, hyB2])
        exact ⟨x.1, Finset.mem_erase.mpr ⟨x.2, hxB1⟩, by
          have hsub : (⟨x.1, x.2⟩ : ({b1}ᶜ : Set (Fin n))) = x := Subtype.ext rfl
          rw [hsub]; simp [x]⟩
    rw [Finset.card_erase_of_mem hb1, Finset.card_erase_of_mem hb2] at hB1e
    have hp1 : 1 ≤ B1.card := Finset.card_pos.mpr ⟨b1, hb1⟩
    have hp2 : 1 ≤ B2.card := Finset.card_pos.mpr ⟨b2, hb2⟩
    omega
  -- Define X1 and X2
  let X1 : Finset (Fin n) := C1.filter (fun c => ∀ b ∈ B1, b ≠ b1 → G1.Adj c b)
  let X2 : Finset (Fin n) := C2.filter (fun c => ∀ b ∈ B2, b ≠ b2 → G2.Adj c b)
  have hφX : ∀ x : ({b1}ᶜ : Set (Fin n)), x.1 ∈ X1 ↔ (φ x).1 ∈ X2 := by
    intro x
    simp only [X1, X2, Finset.mem_filter, hφC x]
    constructor
    · rintro ⟨hxC, hdom⟩
      refine ⟨hxC, fun b hbB2 hbne => ?_⟩
      let u := φ.symm ⟨b, hbne⟩
      have huB1 : u.1 ∈ B1 := (hφB u).mpr (by simp [u, hbB2])
      have hadj : G1.Adj x.1 u.1 := hdom u.1 huB1 u.2
      have hmap := φ.map_rel_iff.mpr hadj
      simpa [u] using hmap
    · rintro ⟨hyC, hdom⟩
      refine ⟨hyC, fun b hbB1 hbne => ?_⟩
      let y := φ ⟨b, hbne⟩
      have hyB2 : y.1 ∈ B2 := (hφB ⟨b, hbne⟩).mp hbB1
      have hadj : G2.Adj (φ x).1 y.1 := hdom y.1 hyB2 y.2
      exact φ.map_rel_iff.mp hadj
  -- Degree threshold separates N(b_i) ∩ C_i from N(b_i) ∩ B_i!
  have hdeg_ge_C1 : ∀ c ∈ C1, G1.Adj b1 c → B1.card + C1.card ≤ G1.degree c := by
    intro c hc hbc
    have hsplit := cleanSep_deg_split hsep1 hc
    obtain ⟨a, haA, hca⟩ := hA1 c hc
    have hApos : 1 ≤ (G1.neighborFinset c ∩ A1).card :=
      Finset.card_pos.mpr ⟨a, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hca, haA⟩⟩
    have hBall : G1.neighborFinset c ∩ B1 = B1 := by
      ext b; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, and_iff_right_iff_imp]
      intro hb; by_cases h : b = b1
      · exact h ▸ hbc.symm
      · exact hdom1 c hc hbc b hb h
    rw [hBall] at hsplit
    have hcpos : 1 ≤ C1.card := Finset.card_pos.mpr ⟨c, hc⟩
    omega
  have hdeg_lt_B1 : ∀ u ∈ B1, G1.degree u < B1.card + C1.card := by
    intro u hu
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hsub : G1.neighborFinset u ⊆ B1.erase u ∪ C1 := by
      intro x hx
      rw [SimpleGraph.mem_neighborFinset] at hx
      have hcov := hsep1.2.2.2.1.symm ▸ Finset.mem_univ x
      simp only [Finset.mem_union] at hcov
      rcases hcov with (hxA | hxC) | hxB
      · exact (hsep1.2.2.2.2.1 x hxA u hu hx.symm).elim
      · exact Finset.mem_union_right _ hxC
      · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨(G1.ne_of_adj hx).symm, hxB⟩)
    have hle := Finset.card_le_card hsub
    have hun := Finset.card_union_le (B1.erase u) C1
    rw [Finset.card_erase_of_mem hu] at hun
    have hbpos : 1 ≤ B1.card := Finset.card_pos.mpr ⟨u, hu⟩
    omega
  have hdeg_ge_C2 : ∀ c ∈ C2, G2.Adj b2 c → B2.card + C2.card ≤ G2.degree c := by
    intro c hc hbc
    have hsplit := cleanSep_deg_split hsep2 hc
    obtain ⟨a, haA, hca⟩ := hA2 c hc
    have hApos : 1 ≤ (G2.neighborFinset c ∩ A2).card :=
      Finset.card_pos.mpr ⟨a, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hca, haA⟩⟩
    have hBall : G2.neighborFinset c ∩ B2 = B2 := by
      ext b; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, and_iff_right_iff_imp]
      intro hb; by_cases h : b = b2
      · exact h ▸ hbc.symm
      · exact hdom2 c hc hbc b hb h
    rw [hBall] at hsplit
    have hcpos : 1 ≤ C2.card := Finset.card_pos.mpr ⟨c, hc⟩
    omega
  have hdeg_lt_B2 : ∀ u ∈ B2, G2.degree u < B2.card + C2.card := by
    intro u hu
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hsub : G2.neighborFinset u ⊆ B2.erase u ∪ C2 := by
      intro x hx
      rw [SimpleGraph.mem_neighborFinset] at hx
      have hcov := hsep2.2.2.2.1.symm ▸ Finset.mem_univ x
      simp only [Finset.mem_union] at hcov
      rcases hcov with (hxA | hxC) | hxB
      · exact (hsep2.2.2.2.2.1 x hxA u hu hx.symm).elim
      · exact Finset.mem_union_right _ hxC
      · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨(G2.ne_of_adj hx).symm, hxB⟩)
    have hle := Finset.card_le_card hsub
    have hun := Finset.card_union_le (B2.erase u) C2
    rw [Finset.card_erase_of_mem hu] at hun
    have hbpos : 1 ≤ B2.card := Finset.card_pos.mpr ⟨u, hu⟩
    omega
  -- Clean non-dependent equality directly!
  have hnbX_eq : ∀ d : ℕ,
      (X1.filter (fun c => G1.Adj b1 c ∧ G1.degree c = d + 1)).card =
      (X2.filter (fun c => G2.Adj b2 c ∧ G2.degree c = d + 1)).card := by
    intro d
    by_cases hge : B1.card + C1.card ≤ d + 1
    · have he1 : X1.filter (fun c => G1.Adj b1 c ∧ G1.degree c = d + 1) =
          (G1.neighborFinset b1).filter (fun u => G1.degree u = d + 1) := by
        ext c
        simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, X1]
        constructor
        · rintro ⟨_, hbc, hd⟩; exact ⟨hbc, hd⟩
        · rintro ⟨hbc, hd⟩
          have hcC : c ∈ C1 := by
            have hcov := hsep1.2.2.2.1.symm ▸ Finset.mem_univ c
            simp only [Finset.mem_union] at hcov
            rcases hcov with (hcA | hcC) | hcB
            · exact (hsep1.2.2.2.2.1 c hcA b1 hb1 hbc.symm).elim
            · exact hcC
            · have := hdeg_lt_B1 c hcB; omega
          exact ⟨⟨hcC, hdom1 c hcC hbc⟩, hbc, hd⟩
      have he2 : X2.filter (fun c => G2.Adj b2 c ∧ G2.degree c = d + 1) =
          (G2.neighborFinset b2).filter (fun u => G2.degree u = d + 1) := by
        ext c
        simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, X2]
        constructor
        · rintro ⟨_, hbc, hd⟩; exact ⟨hbc, hd⟩
        · rintro ⟨hbc, hd⟩
          have hcC : c ∈ C2 := by
            have hcov := hsep2.2.2.2.1.symm ▸ Finset.mem_univ c
            simp only [Finset.mem_union] at hcov
            rcases hcov with (hcA | hcC) | hcB
            · exact (hsep2.2.2.2.2.1 c hcA b2 hb2 hbc.symm).elim
            · exact hcC
            · have := hdeg_lt_B2 c hcB; omega
          exact ⟨⟨hcC, hdom2 c hcC hbc⟩, hbc, hd⟩
      rw [he1, he2, hnbdeg (d + 1)]
    · have he1 : X1.filter (fun c => G1.Adj b1 c ∧ G1.degree c = d + 1) = ∅ := by
        ext c; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, X1]
        rintro ⟨⟨hcC, _⟩, hbc, hd⟩
        have := hdeg_ge_C1 c hcC hbc; omega
      have he2 : X2.filter (fun c => G2.Adj b2 c ∧ G2.degree c = d + 1) = ∅ := by
        ext c; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, X2]
        rintro ⟨⟨hcC, _⟩, hbc, hd⟩
        have := hdeg_ge_C2 c hcC hbc; omega
      rw [he1, he2]
  -- Initial restriction ψ0 : (A1 ∪ C1) ≃ (A2 ∪ C2)
  let toAC2 : {x : Fin n // x ∈ A1 ∪ C1} → {y : Fin n // y ∈ A2 ∪ C2} := fun x =>
    ⟨(φ ⟨x.1, hnotB1 x.1 x.2⟩).1, by
      rcases Finset.mem_union.mp x.2 with hA | hC
      · exact Finset.mem_union_left _ ((hφA ⟨x.1, _⟩).mp hA)
      · exact Finset.mem_union_right _ ((hφC ⟨x.1, _⟩).mp hC)⟩
  let toAC1 : {y : Fin n // y ∈ A2 ∪ C2} → {x : Fin n // x ∈ A1 ∪ C1} := fun y =>
    ⟨(φ.symm ⟨y.1, hnotB2 y.1 y.2⟩).1, by
      rcases Finset.mem_union.mp y.2 with hA | hC
      · exact Finset.mem_union_left _ ((hφA (φ.symm ⟨y.1, _⟩)).mpr (by simp [hA]))
      · exact Finset.mem_union_right _ ((hφC (φ.symm ⟨y.1, _⟩)).mpr (by simp [hC]))⟩
  let ψ0 : {x : Fin n // x ∈ A1 ∪ C1} ≃ {y : Fin n // y ∈ A2 ∪ C2} :=
    { toFun := toAC2
      invFun := toAC1
      left_inv := fun x => Subtype.ext (by
        dsimp only [toAC1, toAC2]
        have : (⟨(φ ⟨x.1, hnotB1 x.1 x.2⟩).1, _⟩ : ({b2}ᶜ : Set (Fin n))) = φ ⟨x.1, hnotB1 x.1 x.2⟩ := Subtype.ext rfl
        rw [this, φ.symm_apply_apply])
      right_inv := fun y => Subtype.ext (by
        dsimp only [toAC1, toAC2]
        have : (⟨(φ.symm ⟨y.1, hnotB2 y.1 y.2⟩).1, _⟩ : ({b1}ᶜ : Set (Fin n))) = φ.symm ⟨y.1, hnotB2 y.1 y.2⟩ := Subtype.ext rfl
        rw [this, φ.apply_symm_apply]) }
  -- Induct on number of annotation mismatches in C1
  suffices h : ∀ k : ℕ, ∀ ψ : {x : Fin n // x ∈ A1 ∪ C1} ≃ {y : Fin n // y ∈ A2 ∪ C2},
      (∀ x y, G1.Adj x.1 y.1 ↔ G2.Adj (ψ x).1 (ψ y).1) →
      (∀ x, x.1 ∈ C1 ↔ (ψ x).1 ∈ C2) →
      (∀ x, x.1 ∈ X1 ↔ (ψ x).1 ∈ X2) →
      (∀ x : {x : Fin n // x ∈ A1 ∪ C1}, x.1 ∈ C1 →
        (G1.induce ({b1}ᶜ : Set (Fin n))).degree ⟨x.1, hnotB1 x.1 x.2⟩ =
        (G2.induce ({b2}ᶜ : Set (Fin n))).degree ⟨(ψ x).1, hnotB2 (ψ x).1 (ψ x).2⟩) →
      (C1.filter (fun c => ∃ hc : c ∈ A1 ∪ C1, G1.degree c ≠ G2.degree (ψ ⟨c, hc⟩).1)).card ≤ k →
      AnnotIso G1 G2 A1 C1 A2 C2 by
    refine h C1.card ψ0 ?_ ?_ ?_ ?_ (Finset.card_filter_le _ _)
    · intro x y; exact (φ.map_rel_iff (a := ⟨x.1, hnotB1 x.1 x.2⟩) (b := ⟨y.1, hnotB1 y.1 y.2⟩)).symm
    · intro x; exact hφC ⟨x.1, hnotB1 x.1 x.2⟩
    · intro x; exact hφX ⟨x.1, hnotB1 x.1 x.2⟩
    · intro x _; exact (φ.degree_eq ⟨x.1, hnotB1 x.1 x.2⟩).symm
  intro k
  induction k with
  | zero =>
    intro ψ hψ_adj hψ_C _ _ h0
    refine ⟨ψ, hψ_adj, hψ_C, fun x hxC => ?_⟩
    by_contra hne
    have hmem : x.1 ∈ C1.filter (fun c => ∃ hc : c ∈ A1 ∪ C1, G1.degree c ≠ G2.degree (ψ ⟨c, hc⟩).1) :=
      Finset.mem_filter.mpr ⟨hxC, x.2, hne⟩
    have hpos := Finset.card_pos.mpr ⟨x.1, hmem⟩
    omega
  | succ k ih =>
    intro ψ hψ_adj hψ_C hψ_X hψ_del hle
    let S := C1.filter (fun c => ∃ hc : c ∈ A1 ∪ C1, G1.degree c ≠ G2.degree (ψ ⟨c, hc⟩).1)
    by_cases hS : S.card = 0
    · exact ih ψ hψ_adj hψ_C hψ_X hψ_del (by change S.card ≤ k; omega)
    · obtain ⟨c0, hc0S⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      obtain ⟨hc0C, hc0AC, hne0⟩ := Finset.mem_filter.mp hc0S
      have hdel0 := hψ_del ⟨c0, hc0AC⟩ hc0C
      have hd1 := degree_induce_compl G1 b1 ⟨c0, hnotB1 c0 hc0AC⟩
      have hd2 := degree_induce_compl G2 b2 ⟨(ψ ⟨c0, hc0AC⟩).1, hnotB2 _ (ψ ⟨c0, hc0AC⟩).2⟩
      dsimp only at hdel0 hd1 hd2
      let d0 := (G1.induce ({b1}ᶜ : Set (Fin n))).degree ⟨c0, hnotB1 c0 hc0AC⟩
      -- Either (G1.Adj b1 c0 ∧ ¬ G2.Adj b2 (ψ c0)) or vice versa; in BOTH cases c0 ∈ X1!
      have hc0X : c0 ∈ X1 := by
        by_cases h1 : G1.Adj b1 c0
        · exact Finset.mem_filter.mpr ⟨hc0C, hdom1 c0 hc0C h1⟩
        · have h2 : G2.Adj b2 (ψ ⟨c0, hc0AC⟩).1 := by
            by_contra h2; rw [if_neg h1] at hd1; rw [if_neg h2] at hd2; omega
          have hyX : (ψ ⟨c0, hc0AC⟩).1 ∈ X2 :=
            Finset.mem_filter.mpr ⟨(hψ_C ⟨c0, hc0AC⟩).mp hc0C, hdom2 _ ((hψ_C ⟨c0, hc0AC⟩).mp hc0C) h2⟩
          exact (hψ_X ⟨c0, hc0AC⟩).mpr hyX
      have hy0X : (ψ ⟨c0, hc0AC⟩).1 ∈ X2 := (hψ_X ⟨c0, hc0AC⟩).mp hc0X
      -- Helper: for any x ∈ X1, deg_{G1-b1}(x) = d0 ↔ (G1.Adj b1 x ∧ G1.degree x = d0 + 1) ∨ (¬ G1.Adj b1 x ∧ G1.degree x = d0)
      let P1 : Finset (Fin n) := X1.filter (fun c =>
        (G1.Adj b1 c ∧ G1.degree c = d0 + 1) ∨ (¬ G1.Adj b1 c ∧ G1.degree c = d0))
      let P2 : Finset (Fin n) := X2.filter (fun c =>
        (G2.Adj b2 c ∧ G2.degree c = d0 + 1) ∨ (¬ G2.Adj b2 c ∧ G2.degree c = d0))
      have hmemP1 : ∀ (c : Fin n) (hc : c ∈ A1 ∪ C1), c ∈ P1 ↔
          c ∈ X1 ∧ (G1.induce ({b1}ᶜ : Set (Fin n))).degree ⟨c, hnotB1 c hc⟩ = d0 := by
        intro c hc
        simp only [P1, Finset.mem_filter]
        rw [degree_induce_compl]; dsimp only
        constructor
        · rintro ⟨hcX, ⟨hbc, hd⟩ | ⟨hnb, hd⟩⟩
          · rw [if_pos hbc]; exact ⟨hcX, by omega⟩
          · rw [if_neg hnb]; exact ⟨hcX, hd⟩
        · rintro ⟨hcX, hd⟩
          by_cases hbc : G1.Adj b1 c
          · rw [if_pos hbc] at hd
            have hpos : 1 ≤ G1.degree c := by
              rw [← SimpleGraph.card_neighborFinset_eq_degree]
              exact Finset.card_pos.mpr ⟨b1, (SimpleGraph.mem_neighborFinset _ _ _).mpr hbc.symm⟩
            exact ⟨hcX, Or.inl ⟨hbc, by omega⟩⟩
          · rw [if_neg hbc] at hd
            exact ⟨hcX, Or.inr ⟨hbc, hd⟩⟩
      have hmemP2 : ∀ (c : Fin n) (hc : c ∈ A2 ∪ C2), c ∈ P2 ↔
          c ∈ X2 ∧ (G2.induce ({b2}ᶜ : Set (Fin n))).degree ⟨c, hnotB2 c hc⟩ = d0 := by
        intro c hc
        simp only [P2, Finset.mem_filter]
        rw [degree_induce_compl]; dsimp only
        constructor
        · rintro ⟨hcX, ⟨hbc, hd⟩ | ⟨hnb, hd⟩⟩
          · rw [if_pos hbc]; exact ⟨hcX, by omega⟩
          · rw [if_neg hnb]; exact ⟨hcX, hd⟩
        · rintro ⟨hcX, hd⟩
          by_cases hbc : G2.Adj b2 c
          · rw [if_pos hbc] at hd
            have hpos : 1 ≤ G2.degree c := by
              rw [← SimpleGraph.card_neighborFinset_eq_degree]
              exact Finset.card_pos.mpr ⟨b2, (SimpleGraph.mem_neighborFinset _ _ _).mpr hbc.symm⟩
            exact ⟨hcX, Or.inl ⟨hbc, by omega⟩⟩
          · rw [if_neg hbc] at hd
            exact ⟨hcX, Or.inr ⟨hbc, hd⟩⟩
      have hψP : ∀ (x : {x : Fin n // x ∈ A1 ∪ C1}), x.1 ∈ P1 ↔ (ψ x).1 ∈ P2 := by
        intro x
        rw [hmemP1 x.1 x.2, hmemP2 (ψ x).1 (ψ x).2]
        constructor
        · rintro ⟨hxX, hd⟩
          have hxC : x.1 ∈ C1 := (Finset.mem_filter.mp hxX).1
          exact ⟨(hψ_X x).mp hxX, (hψ_del x hxC).symm.trans hd⟩
        · rintro ⟨hyX, hd⟩
          have hxX : x.1 ∈ X1 := (hψ_X x).mpr hyX
          have hxC : x.1 ∈ C1 := (Finset.mem_filter.mp hxX).1
          exact ⟨hxX, (hψ_del x hxC).trans hd⟩
      have hP1_nb : (P1.filter (fun c => G1.Adj b1 c)).card = (P2.filter (fun c => G2.Adj b2 c)).card := by
        have he1 : P1.filter (fun c => G1.Adj b1 c) = X1.filter (fun c => G1.Adj b1 c ∧ G1.degree c = d0 + 1) := by
          ext c; simp only [P1, Finset.mem_filter]; tauto
        have he2 : P2.filter (fun c => G2.Adj b2 c) = X2.filter (fun c => G2.Adj b2 c ∧ G2.degree c = d0 + 1) := by
          ext c; simp only [P2, Finset.mem_filter]; tauto
        rw [he1, he2, hnbX_eq d0]
      -- Count mismatches of both signs inside P1
      let M10 := P1.filter (fun c => ∃ hc : c ∈ A1 ∪ C1, G1.Adj b1 c ∧ ¬ G2.Adj b2 (ψ ⟨c, hc⟩).1)
      let M01 := P1.filter (fun c => ∃ hc : c ∈ A1 ∪ C1, ¬ G1.Adj b1 c ∧ G2.Adj b2 (ψ ⟨c, hc⟩).1)
      have hM_eq : M10.card = M01.card := by
        let M11 := P1.filter (fun c => ∃ hc : c ∈ A1 ∪ C1, G1.Adj b1 c ∧ G2.Adj b2 (ψ ⟨c, hc⟩).1)
        have hL : (P1.filter (fun c => G1.Adj b1 c)).card = M10.card + M11.card := by
          have hun : P1.filter (fun c => G1.Adj b1 c) = M10 ∪ M11 := by
            ext c; rw [Finset.mem_union]; simp only [M10, M11, Finset.mem_filter]
            constructor
            · rintro ⟨hcP, hbc⟩
              have hcAC : c ∈ A1 ∪ C1 := Finset.mem_union_right _ (Finset.mem_filter.mp (Finset.mem_filter.mp hcP).1).1
              by_cases h2 : G2.Adj b2 (ψ ⟨c, hcAC⟩).1
              · right; exact ⟨hcP, hcAC, hbc, h2⟩
              · left; exact ⟨hcP, hcAC, hbc, h2⟩
            · rintro (⟨hcP, _, hbc, _⟩ | ⟨hcP, _, hbc, _⟩) <;> exact ⟨hcP, hbc⟩
          have hd : Disjoint M10 M11 := by
            rw [Finset.disjoint_left]; intro c h1 h2
            simp only [M10, M11, Finset.mem_filter] at h1 h2
            rcases h1 with ⟨_, hc1, _, hna⟩; rcases h2 with ⟨_, hc2, _, ha⟩
            exact hna ha
          rw [hun, Finset.card_union_of_disjoint hd]
        have hR : (P2.filter (fun c => G2.Adj b2 c)).card = M01.card + M11.card := by
          have hbij : (P2.filter (fun c => G2.Adj b2 c)).card = (M01 ∪ M11).card := by
            refine (Finset.card_bij (fun c hc => (ψ ⟨c, Finset.mem_union_right _ (Finset.mem_filter.mp (Finset.mem_filter.mp (by
              rcases Finset.mem_union.mp hc with h | h <;> exact (Finset.mem_filter.mp h).1)).1).1⟩).1) ?_ ?_ ?_).symm
            · intro c hc
              rcases Finset.mem_union.mp hc with h | h
              · obtain ⟨hcP, hcAC, _, h2⟩ := Finset.mem_filter.mp h
                exact Finset.mem_filter.mpr ⟨(hψP ⟨c, hcAC⟩).mp hcP, h2⟩
              · obtain ⟨hcP, hcAC, _, h2⟩ := Finset.mem_filter.mp h
                exact Finset.mem_filter.mpr ⟨(hψP ⟨c, hcAC⟩).mp hcP, h2⟩
            · intro c1 _ c2 _ h; exact congrArg Subtype.val (ψ.injective (Subtype.ext h))
            · intro y hy
              obtain ⟨hyP, hyb2⟩ := Finset.mem_filter.mp hy
              have hyAC : y ∈ A2 ∪ C2 := Finset.mem_union_right _ (Finset.mem_filter.mp (Finset.mem_filter.mp hyP).1).1
              let x := ψ.symm ⟨y, hyAC⟩
              have hxP : x.1 ∈ P1 := (hψP x).mpr (by simp [x, hyP])
              refine ⟨x.1, ?_, by simp [x]⟩
              by_cases h1 : G1.Adj b1 x.1
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxP, x.2, h1, by simp [x, hyb2]⟩)
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxP, x.2, h1, by simp [x, hyb2]⟩)
          have hd : Disjoint M01 M11 := by
            rw [Finset.disjoint_left]; intro c h1 h2
            simp only [M01, M11, Finset.mem_filter] at h1 h2
            rcases h1 with ⟨_, _, hna, _⟩; rcases h2 with ⟨_, _, ha, _⟩
            exact hna ha
          rw [hbij, Finset.card_union_of_disjoint hd]
        omega
      -- Find opposite-sign mismatch c1 in P1!
      have hc0P : c0 ∈ P1 := (hmemP1 c0 hc0AC).mpr ⟨hc0X, rfl⟩
      obtain ⟨c1, hc1P, hc1AC, hpair⟩ : ∃ c1 ∈ P1, ∃ hc1AC : c1 ∈ A1 ∪ C1,
          (G1.Adj b1 c0 ∧ ¬ G2.Adj b2 (ψ ⟨c0, hc0AC⟩).1 ∧ ¬ G1.Adj b1 c1 ∧ G2.Adj b2 (ψ ⟨c1, hc1AC⟩).1) ∨
          (¬ G1.Adj b1 c0 ∧ G2.Adj b2 (ψ ⟨c0, hc0AC⟩).1 ∧ G1.Adj b1 c1 ∧ ¬ G2.Adj b2 (ψ ⟨c1, hc1AC⟩).1) := by
        by_cases h1 : G1.Adj b1 c0
        · have h2 : ¬ G2.Adj b2 (ψ ⟨c0, hc0AC⟩).1 := by
            intro h2; rw [if_pos h1] at hd1; rw [if_pos h2] at hd2
            have hp1 : 1 ≤ G1.degree c0 := by
              rw [← SimpleGraph.card_neighborFinset_eq_degree]
              exact Finset.card_pos.mpr ⟨b1, (SimpleGraph.mem_neighborFinset _ _ _).mpr h1.symm⟩
            have hp2 : 1 ≤ G2.degree (ψ ⟨c0, hc0AC⟩).1 := by
              rw [← SimpleGraph.card_neighborFinset_eq_degree]
              exact Finset.card_pos.mpr ⟨b2, (SimpleGraph.mem_neighborFinset _ _ _).mpr h2.symm⟩
            omega
          have hpos : 0 < M01.card := by
            rw [← hM_eq]; exact Finset.card_pos.mpr ⟨c0, Finset.mem_filter.mpr ⟨hc0P, hc0AC, h1, h2⟩⟩
          obtain ⟨c1, hc1M⟩ := Finset.card_pos.mp hpos
          obtain ⟨hc1P, hc1AC, h1', h2'⟩ := Finset.mem_filter.mp hc1M
          exact ⟨c1, hc1P, hc1AC, Or.inl ⟨h1, h2, h1', h2'⟩⟩
        · have h2 : G2.Adj b2 (ψ ⟨c0, hc0AC⟩).1 := by
            by_contra h2; rw [if_neg h1] at hd1; rw [if_neg h2] at hd2; omega
          have hpos : 0 < M10.card := by
            rw [hM_eq]; exact Finset.card_pos.mpr ⟨c0, Finset.mem_filter.mpr ⟨hc0P, hc0AC, h1, h2⟩⟩
          obtain ⟨c1, hc1M⟩ := Finset.card_pos.mp hpos
          obtain ⟨hc1P, hc1AC, h1', h2'⟩ := Finset.mem_filter.mp hc1M
          exact ⟨c1, hc1P, hc1AC, Or.inr ⟨h1, h2, h1', h2'⟩⟩
      -- Now swap y0 = ψ(c0) and y1 = ψ(c1) in G2[A2 ∪ C2]!
      let y0 := ψ ⟨c0, hc0AC⟩
      let y1 := ψ ⟨c1, hc1AC⟩
      have hy0P : y0.1 ∈ P2 := (hψP ⟨c0, hc0AC⟩).mp hc0P
      have hy1P : y1.1 ∈ P2 := (hψP ⟨c1, hc1AC⟩).mp hc1P
      have hy0X' : y0.1 ∈ X2 := ((hmemP2 y0.1 y0.2).mp hy0P).1
      have hy1X' : y1.1 ∈ X2 := ((hmemP2 y1.1 y1.2).mp hy1P).1
      have hy0C' : y0.1 ∈ C2 := (Finset.mem_filter.mp hy0X').1
      have hy1C' : y1.1 ∈ C2 := (Finset.mem_filter.mp hy1X').1
      have hdel_y : (G2.induce ({b2}ᶜ : Set (Fin n))).degree ⟨y0.1, hnotB2 y0.1 y0.2⟩ =
                    (G2.induce ({b2}ᶜ : Set (Fin n))).degree ⟨y1.1, hnotB2 y1.1 y1.2⟩ :=
        (((hmemP2 y0.1 y0.2).mp hy0P).2).trans (((hmemP2 y1.1 y1.2).mp hy1P).2).symm
      have hA2_card_eq : (G2.neighborFinset y0.1 ∩ A2).card = (G2.neighborFinset y1.1 ∩ A2).card := by
        have s0 := cleanSep_deg_del_split hsep2 hb2 hy0C' (Finset.mem_filter.mp hy0X').2
        have s1 := cleanSep_deg_del_split hsep2 hb2 hy1C' (Finset.mem_filter.mp hy1X').2
        omega
      have hA2_nb_eq : G2.neighborFinset y0.1 ∩ A2 = G2.neighborFinset y1.1 ∩ A2 := by
        rcases (hsep2.2.2.2.2.2.2 y0.1 hy0C' y1.1 hy1C').1 with hsub | hsub
        · exact Finset.eq_of_subset_of_card_le hsub (by omega)
        · exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
      let ψ' := ψ.trans (Equiv.swap y0 y1)
      have hswap_adj : ∀ u v : {y : Fin n // y ∈ A2 ∪ C2},
          G2.Adj u.1 v.1 ↔ G2.Adj (Equiv.swap y0 y1 u).1 (Equiv.swap y0 y1 v).1 := by
        have htwin : ∀ z : {y : Fin n // y ∈ A2 ∪ C2}, z ≠ y0 → z ≠ y1 →
            (G2.Adj y0.1 z.1 ↔ G2.Adj y1.1 z.1) := by
          intro z hz0 hz1
          by_cases hzC : z.1 ∈ C2
          · exact ⟨fun _ => hsep2.2.2.2.2.2.1 y1.1 hy1C' z.1 hzC (fun h => hz1 (Subtype.ext h.symm)),
                   fun _ => hsep2.2.2.2.2.2.1 y0.1 hy0C' z.1 hzC (fun h => hz0 (Subtype.ext h.symm))⟩
          · have hzA : z.1 ∈ A2 := by have := z.2; simp only [Finset.mem_union] at this; tauto
            have hiff : z.1 ∈ G2.neighborFinset y0.1 ∩ A2 ↔ z.1 ∈ G2.neighborFinset y1.1 ∩ A2 := by
              rw [hA2_nb_eq]
            simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, hzA, and_true] at hiff
            exact hiff
        intro u v
        by_cases hu0 : u = y0
        · subst hu0; rw [Equiv.swap_apply_left]
          by_cases hv0 : v = y0
          · subst hv0; rw [Equiv.swap_apply_left]; simp
          · by_cases hv1 : v = y1
            · subst hv1; rw [Equiv.swap_apply_right]; exact ⟨Adj.symm, Adj.symm⟩
            · rw [Equiv.swap_apply_of_ne_of_ne hv0 hv1]; exact htwin v hv0 hv1
        · by_cases hu1 : u = y1
          · subst hu1; rw [Equiv.swap_apply_right]
            by_cases hv0 : v = y0
            · subst hv0; rw [Equiv.swap_apply_left]; exact ⟨Adj.symm, Adj.symm⟩
            · by_cases hv1 : v = y1
              · subst hv1; rw [Equiv.swap_apply_right]; simp
              · rw [Equiv.swap_apply_of_ne_of_ne hv0 hv1]; exact (htwin v hv0 hv1).symm
          · rw [Equiv.swap_apply_of_ne_of_ne hu0 hu1]
            by_cases hv0 : v = y0
            · subst hv0; rw [Equiv.swap_apply_left]
              exact ⟨fun h => (htwin u hu0 hu1 |>.mp h.symm).symm,
                     fun h => (htwin u hu0 hu1 |>.mpr h.symm).symm⟩
            · by_cases hv1 : v = y1
              · subst hv1; rw [Equiv.swap_apply_right]
                exact ⟨fun h => (htwin u hu0 hu1 |>.mpr h.symm).symm,
                       fun h => (htwin u hu0 hu1 |>.mp h.symm).symm⟩
              · rw [Equiv.swap_apply_of_ne_of_ne hv0 hv1]
      have hψ'_adj : ∀ x y, G1.Adj x.1 y.1 ↔ G2.Adj (ψ' x).1 (ψ' y).1 := fun x y =>
        (hψ_adj x y).trans (hswap_adj (ψ x) (ψ y))
      have hψ'_C : ∀ x, x.1 ∈ C1 ↔ (ψ' x).1 ∈ C2 := by
        intro x; rw [hψ_C x]; dsimp only [ψ', Equiv.trans_apply]
        by_cases h1 : ψ x = y0
        · rw [h1, Equiv.swap_apply_left]; simp [hy0C', hy1C']
        · by_cases h2 : ψ x = y1
          · rw [h2, Equiv.swap_apply_right]; simp [hy0C', hy1C']
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      have hψ'_X : ∀ x, x.1 ∈ X1 ↔ (ψ' x).1 ∈ X2 := by
        intro x; rw [hψ_X x]; dsimp only [ψ', Equiv.trans_apply]
        by_cases h1 : ψ x = y0
        · rw [h1, Equiv.swap_apply_left]; simp [hy0X', hy1X']
        · by_cases h2 : ψ x = y1
          · rw [h2, Equiv.swap_apply_right]; simp [hy0X', hy1X']
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      have hψ'_del : ∀ x : {x : Fin n // x ∈ A1 ∪ C1}, x.1 ∈ C1 →
          (G1.induce ({b1}ᶜ : Set (Fin n))).degree ⟨x.1, hnotB1 x.1 x.2⟩ =
          (G2.induce ({b2}ᶜ : Set (Fin n))).degree ⟨(ψ' x).1, hnotB2 (ψ' x).1 (ψ' x).2⟩ := by
        have hdeg_sub : ∀ u v : ({b2}ᶜ : Set (Fin n)), u.1 = v.1 →
            (G2.induce ({b2}ᶜ : Set (Fin n))).degree u = (G2.induce ({b2}ᶜ : Set (Fin n))).degree v :=
          fun u v h => congrArg (fun z => (G2.induce ({b2}ᶜ : Set (Fin n))).degree z) (Subtype.ext h)
        intro x hxC; rw [hψ_del x hxC]; dsimp only [ψ', Equiv.trans_apply]
        by_cases h1 : ψ x = y0
        · have h1' : (ψ x).1 = y0.1 := congrArg Subtype.val h1
          have h2' : (Equiv.swap y0 y1 (ψ x)).1 = y1.1 := congrArg Subtype.val (by rw [h1, Equiv.swap_apply_left])
          exact (hdeg_sub _ ⟨y0.1, hnotB2 y0.1 y0.2⟩ h1').trans (hdel_y.trans (hdeg_sub ⟨y1.1, hnotB2 y1.1 y1.2⟩ _ h2'.symm))
        · by_cases h2 : ψ x = y1
          · have h1' : (ψ x).1 = y1.1 := congrArg Subtype.val h2
            have h2' : (Equiv.swap y0 y1 (ψ x)).1 = y0.1 := congrArg Subtype.val (by rw [h2, Equiv.swap_apply_right])
            exact (hdeg_sub _ ⟨y1.1, hnotB2 y1.1 y1.2⟩ h1').trans (hdel_y.symm.trans (hdeg_sub ⟨y0.1, hnotB2 y0.1 y0.2⟩ _ h2'.symm))
          · exact hdeg_sub _ _ (congrArg (Subtype.val : {y : Fin n // y ∈ A2 ∪ C2} → Fin n) (Equiv.swap_apply_of_ne_of_ne h1 h2).symm)
      -- Show S' ⊆ S.erase c0!
      let S' := C1.filter (fun c => ∃ hc : c ∈ A1 ∪ C1, G1.degree c ≠ G2.degree (ψ' ⟨c, hc⟩).1)
      have hdeg_match0 : G1.degree c0 = G2.degree y1.1 := by
        have hd_y1 := degree_induce_compl G2 b2 ⟨y1.1, hnotB2 y1.1 y1.2⟩
        dsimp only at hd_y1
        have hdeq : (G1.induce ({b1}ᶜ : Set (Fin n))).degree ⟨c0, hnotB1 c0 hc0AC⟩ =
                    (G2.induce ({b2}ᶜ : Set (Fin n))).degree ⟨y1.1, hnotB2 y1.1 y1.2⟩ :=
          hdel0.trans hdel_y
        rcases hpair with ⟨ha1, _, _, ha2'⟩ | ⟨hna1, _, _, hna2'⟩
        · rw [if_pos ha1] at hd1; rw [if_pos ha2'] at hd_y1
          have hp1 : 1 ≤ G1.degree c0 := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            exact Finset.card_pos.mpr ⟨b1, (SimpleGraph.mem_neighborFinset _ _ _).mpr ha1.symm⟩
          have hp2 : 1 ≤ G2.degree y1.1 := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            exact Finset.card_pos.mpr ⟨b2, (SimpleGraph.mem_neighborFinset _ _ _).mpr ha2'.symm⟩
          omega
        · rw [if_neg hna1] at hd1; rw [if_neg hna2'] at hd_y1; omega
      have hdeg_match1 : G1.degree c1 = G2.degree y0.1 := by
        have hd_c1 := degree_induce_compl G1 b1 ⟨c1, hnotB1 c1 hc1AC⟩
        dsimp only at hd_c1
        have hdeq : (G1.induce ({b1}ᶜ : Set (Fin n))).degree ⟨c1, hnotB1 c1 hc1AC⟩ =
                    (G2.induce ({b2}ᶜ : Set (Fin n))).degree ⟨y0.1, hnotB2 y0.1 y0.2⟩ :=
          (((hmemP1 c1 hc1AC).mp hc1P).2).trans hdel0
        dsimp only [y0] at hdeq hd2 ⊢
        rcases hpair with ⟨_, hna2, hna1', _⟩ | ⟨_, ha2, ha1', _⟩
        · rw [if_neg hna1'] at hd_c1; rw [if_neg hna2] at hd2; omega
        · rw [if_pos ha1'] at hd_c1; rw [if_pos ha2] at hd2
          have hp1 : 1 ≤ G1.degree c1 := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            exact Finset.card_pos.mpr ⟨b1, (SimpleGraph.mem_neighborFinset _ _ _).mpr ha1'.symm⟩
          have hp2 : 1 ≤ G2.degree y0.1 := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            exact Finset.card_pos.mpr ⟨b2, (SimpleGraph.mem_neighborFinset _ _ _).mpr ha2.symm⟩
          dsimp only [y0] at hp2
          omega
      have hsub : S' ⊆ S.erase c0 := by
        intro c hcS'
        obtain ⟨hcC, hcAC, hne'⟩ := Finset.mem_filter.mp hcS'
        have hc_ne0 : c ≠ c0 := by
          intro h; subst h; apply hne'
          have : ψ' ⟨c, hcAC⟩ = y1 := by
            dsimp only [ψ', Equiv.trans_apply]
            have : ψ ⟨c, hcAC⟩ = y0 := rfl
            rw [this, Equiv.swap_apply_left]
          rw [this]; exact hdeg_match0
        have hc_ne1 : c ≠ c1 := by
          intro h; subst h; apply hne'
          have : ψ' ⟨c, hcAC⟩ = y0 := by
            dsimp only [ψ', Equiv.trans_apply]
            have : ψ ⟨c, hcAC⟩ = y1 := rfl
            rw [this, Equiv.swap_apply_right]
          rw [this]; exact hdeg_match1
        refine Finset.mem_erase.mpr ⟨hc_ne0, Finset.mem_filter.mpr ⟨hcC, hcAC, ?_⟩⟩
        have h1 : ψ ⟨c, hcAC⟩ ≠ y0 := fun h => hc_ne0 (congrArg Subtype.val (ψ.injective h))
        have h2 : ψ ⟨c, hcAC⟩ ≠ y1 := fun h => hc_ne1 (congrArg Subtype.val (ψ.injective h))
        have hfix : ψ' ⟨c, hcAC⟩ = ψ ⟨c, hcAC⟩ := by
          dsimp only [ψ', Equiv.trans_apply]; exact Equiv.swap_apply_of_ne_of_ne h1 h2
        rw [hfix] at hne'; exact hne'
      have hlt : S'.card ≤ k := by
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hc0S] at h1
        change S.card ≤ k + 1 at hle
        omega
      exact ih ψ' hψ'_adj hψ'_C hψ'_X hψ'_del hlt

lemma isCleanSep_swap {n : ℕ} {G : SimpleGraph (Fin n)} {A C B : Finset (Fin n)}
    (h : IsCleanSep G A C B) : IsCleanSep G B C A := by
  obtain ⟨hAC, hCB, hAB, hcov, hnoAB, hclq, hlin⟩ := h
  refine ⟨hCB.symm, hAC.symm, hAB.symm, ?_, fun b hb a ha hab => hnoAB a ha b hb hab.symm, hclq,
    fun c1 hc1 c2 hc2 => (hlin c1 hc1 c2 hc2).symm⟩
  ext x; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
  have := hcov.symm ▸ Finset.mem_univ x
  simp only [Finset.mem_union] at this; tauto

lemma nbhd_R1_card_eq_of_annot {n : ℕ} {G H : SimpleGraph (Fin n)}
    {F1G R1G B1G F1H R1H B1H : Finset (Fin n)}
    (hsepG : IsCleanSep G F1G R1G B1G) (hsepH : IsCleanSep H F1H R1H B1H)
    (hAnn : AnnotIso G H F1G R1G F1H R1H)
    {u w : Fin n} (hu : u ∈ F1G) (hw : w ∈ F1H) (hdeg_uw : G.degree u = H.degree w)
    (φ : G.induce ({u}ᶜ : Set (Fin n)) ≃g H.induce ({w}ᶜ : Set (Fin n)))
    (hmap : ∀ x : ({u}ᶜ : Set (Fin n)), x.1 ∈ F1G ↔ (φ x).1 ∈ F1H) :
    (G.neighborFinset u ∩ R1G).card = (H.neighborFinset w ∩ R1H).card := by
  -- |E(G[F1G])| = |E(H[F1H])| from hAnn; |E(G[F1G \ {u}])| = |E(H[F1H \ {w}])| from φ!
  let dirE (K : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Finset (Fin n × Fin n) :=
    (S ×ˢ S).filter (fun p => K.Adj p.1 p.2)
  have hE_all : (dirE G F1G).card = (dirE H F1H).card := by
    obtain ⟨ψ, hψ_adj, hψ_R, _⟩ := hAnn
    have hψ_F : ∀ x : {x : Fin n // x ∈ F1G ∪ R1G}, x.1 ∈ F1G ↔ (ψ x).1 ∈ F1H := by
      intro x; have h1 := x.2; have h2 := (ψ x).2; have hR := hψ_R x
      simp only [Finset.mem_union] at h1 h2
      constructor
      · intro hxF; have hnr : x.1 ∉ R1G := fun h => Finset.disjoint_left.mp hsepG.1 hxF h; tauto
      · intro hyF; have hnr : (ψ x).1 ∉ R1H := fun h => Finset.disjoint_left.mp hsepH.1 hyF h; tauto
    refine Finset.card_bij (fun p hp =>
        ((ψ ⟨p.1, Finset.mem_union_left _ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1⟩).1,
         (ψ ⟨p.2, Finset.mem_union_left _ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2⟩).1)) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hpr, hadj⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpr
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨(hψ_F ⟨p.1, _⟩).mp hp1, (hψ_F ⟨p.2, _⟩).mp hp2⟩, (hψ_adj ⟨p.1, _⟩ ⟨p.2, _⟩).mp hadj⟩
    · intro p1 hp1 p2 hp2 h
      have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
      exact Prod.ext (congrArg Subtype.val (ψ.injective (Subtype.ext h1)))
                     (congrArg Subtype.val (ψ.injective (Subtype.ext h2)))
    · intro q hq
      obtain ⟨hqr, hadj⟩ := Finset.mem_filter.mp hq
      obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hqr
      let x1 := ψ.symm ⟨q.1, Finset.mem_union_left _ hq1⟩
      let x2 := ψ.symm ⟨q.2, Finset.mem_union_left _ hq2⟩
      refine ⟨(x1.1, x2.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨(hψ_F x1).mpr (by simp [x1, hq1]), (hψ_F x2).mpr (by simp [x2, hq2])⟩,
        (hψ_adj x1 x2).mpr (by simpa [x1, x2] using hadj)⟩, Prod.ext (by simp [x1]) (by simp [x2])⟩
  have hE_del : (dirE G (F1G.erase u)).card = (dirE H (F1H.erase w)).card := by
    refine Finset.card_bij (fun p hp =>
        ((φ ⟨p.1, (Finset.mem_erase.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).1⟩).1,
         (φ ⟨p.2, (Finset.mem_erase.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2).1⟩).1)) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hpr, hadj⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpr
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_erase.mpr ⟨(φ _).2, (hmap ⟨p.1, _⟩).mp (Finset.mem_erase.mp hp1).2⟩,
         Finset.mem_erase.mpr ⟨(φ _).2, (hmap ⟨p.2, _⟩).mp (Finset.mem_erase.mp hp2).2⟩⟩,
        φ.map_rel_iff.mpr hadj⟩
    · intro p1 _ p2 _ h
      have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
      exact Prod.ext (congrArg Subtype.val (φ.injective (Subtype.ext h1)))
                     (congrArg Subtype.val (φ.injective (Subtype.ext h2)))
    · intro q hq
      obtain ⟨hqr, hadj⟩ := Finset.mem_filter.mp hq
      obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hqr
      let x1 := φ.symm ⟨q.1, (Finset.mem_erase.mp hq1).1⟩
      let x2 := φ.symm ⟨q.2, (Finset.mem_erase.mp hq2).1⟩
      refine ⟨(x1.1, x2.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_erase.mpr ⟨x1.2, (hmap x1).mpr (by simpa [x1] using (Finset.mem_erase.mp hq1).2)⟩,
         Finset.mem_erase.mpr ⟨x2.2, (hmap x2).mpr (by simpa [x2] using (Finset.mem_erase.mp hq2).2)⟩⟩,
        φ.map_rel_iff.mp (by simpa [x1, x2] using hadj)⟩,
        Prod.ext (congrArg Subtype.val (φ.apply_symm_apply ⟨q.1, (Finset.mem_erase.mp hq1).1⟩))
                 (congrArg Subtype.val (φ.apply_symm_apply ⟨q.2, (Finset.mem_erase.mp hq2).1⟩))⟩
  have hsplit : ∀ (K : SimpleGraph (Fin n)) (S : Finset (Fin n)) (v : Fin n), v ∈ S →
      (dirE K (S.erase v)).card + 2 * (K.neighborFinset v ∩ S).card = (dirE K S).card := by
    intro K S v hv
    let D0 := dirE K (S.erase v)
    let D1 := (dirE K S).filter (fun p => p.1 = v)
    let D2 := (dirE K S).filter (fun p => p.2 = v)
    have hun : dirE K S = D0 ∪ D1 ∪ D2 := by
      ext p; simp only [dirE, D0, D1, D2, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_erase]
      constructor
      · rintro ⟨⟨h1, h2⟩, ha⟩
        by_cases hp1 : p.1 = v
        · left; right; exact ⟨⟨⟨h1, h2⟩, ha⟩, hp1⟩
        · by_cases hp2 : p.2 = v
          · right; exact ⟨⟨⟨h1, h2⟩, ha⟩, hp2⟩
          · left; left; exact ⟨⟨⟨hp1, h1⟩, ⟨hp2, h2⟩⟩, ha⟩
      · rintro ((⟨⟨⟨_, h1⟩, ⟨_, h2⟩⟩, ha⟩ | ⟨h, _⟩) | ⟨h, _⟩)
        · exact ⟨⟨h1, h2⟩, ha⟩
        · exact h
        · exact h
    have hd01 : Disjoint D0 D1 := by
      rw [Finset.disjoint_left]; intro p h0 h1
      simp only [D0, D1, dirE, Finset.mem_filter, Finset.mem_product, Finset.mem_erase] at h0 h1
      exact h0.1.1.1 h1.2
    have hd012 : Disjoint (D0 ∪ D1) D2 := by
      rw [Finset.disjoint_left]; intro p h01 h2
      simp only [D0, D1, D2, dirE, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_erase] at h01 h2
      rcases h01 with h0 | h1
      · exact h0.1.2.1 h2.2
      · have := h1.1.2; rw [h1.2, h2.2] at this; exact K.loopless.irrefl v this
    have hD1 : D1.card = (K.neighborFinset v ∩ S).card := by
      refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
      · intro p hp; simp only [D1, dirE, Finset.mem_filter, Finset.mem_product] at hp
        exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr (hp.2 ▸ hp.1.2), hp.1.1.2⟩
      · intro p1 hp1 p2 hp2 h; simp only [D1, Finset.mem_filter] at hp1 hp2
        exact Prod.ext (hp1.2.trans hp2.2.symm) h
      · intro x hx; obtain ⟨ha, hxS⟩ := Finset.mem_inter.mp hx
        rw [SimpleGraph.mem_neighborFinset] at ha
        exact ⟨(v, x), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv, hxS⟩, ha⟩, rfl⟩, rfl⟩
    have hD2 : D2.card = (K.neighborFinset v ∩ S).card := by
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p hp; simp only [D2, dirE, Finset.mem_filter, Finset.mem_product] at hp
        exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr (hp.2 ▸ hp.1.2).symm, hp.1.1.1⟩
      · intro p1 hp1 p2 hp2 h; simp only [D2, Finset.mem_filter] at hp1 hp2
        exact Prod.ext h (hp1.2.trans hp2.2.symm)
      · intro x hx; obtain ⟨ha, hxS⟩ := Finset.mem_inter.mp hx
        rw [SimpleGraph.mem_neighborFinset] at ha
        exact ⟨(x, v), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxS, hv⟩, ha.symm⟩, rfl⟩, rfl⟩
    rw [hun, Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01, hD1, hD2]; dsimp only [D0]; omega
  have hdeg_split : ∀ (K : SimpleGraph (Fin n)) (F R B : Finset (Fin n)) (v : Fin n),
      IsCleanSep K F R B → v ∈ F →
      K.degree v = (K.neighborFinset v ∩ F).card + (K.neighborFinset v ∩ R).card := by
    intro K F R B v hsp hvF
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hpart : K.neighborFinset v = (K.neighborFinset v ∩ F) ∪ (K.neighborFinset v ∩ R) := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, SimpleGraph.mem_neighborFinset]
      constructor
      · intro hvx
        have hcov := hsp.2.2.2.1.symm ▸ Finset.mem_univ x
        simp only [Finset.mem_union] at hcov
        rcases hcov with (h1 | h2) | h3
        · left; exact ⟨hvx, h1⟩
        · right; exact ⟨hvx, h2⟩
        · exact (hsp.2.2.2.2.1 v hvF x h3 hvx).elim
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hd : Disjoint (K.neighborFinset v ∩ F) (K.neighborFinset v ∩ R) :=
      hsp.1.mono Finset.inter_subset_right Finset.inter_subset_right
    conv_lhs => rw [hpart]
    rw [Finset.card_union_of_disjoint hd]
  have sG := hsplit G F1G u hu
  have sH := hsplit H F1H w hw
  have dG := hdeg_split G F1G R1G B1G u hsepG hu
  have dH := hdeg_split H F1H R1H B1H w hsepH hw
  omega

end
end HKOSNoFlanks

/- One-sided maximum vertices and their outsiders (HKOS, Section 8). -/
namespace HKOSNoFlanks
noncomputable section
open SimpleGraph ReconstructionConjecture Finset
open scoped Classical

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {G : SimpleGraph V} {H : SimpleGraph W}

def EndMax (G : SimpleGraph V) (a : V) : Prop :=
  a ∈ pVmax G ∧ ∀ x ∉ pClosedNbhd G a, ∀ y ∉ pClosedNbhd G a, pSideEqv G {a} x y

def RightMax (I : PIntervalRep G) (a : V) : Prop :=
  a ∈ pVmax G ∧ ∀ x, I.l x ≤ I.r a

def OuterAt (G : SimpleGraph V) (a o : V) : Prop :=
  ∀ y ∈ pClosedNbhd G o, pClosedNbhd G y ⊆ pClosedNbhd G a

def outsiders (G : SimpleGraph V) : Finset V :=
  univ.filter fun o => ∃ a, EndMax G a ∧ OuterAt G a o

lemma mem_outsiders (o : V) :
    o ∈ outsiders G ↔ ∃ a, EndMax G a ∧ OuterAt G a o := by simp [outsiders]

lemma outerAt_iso (f : G ≃g H) (a o : V) :
    OuterAt G a o ↔ OuterAt H (f a) (f o) := by
  simp only [OuterAt, Finset.subset_iff, ← f.toEquiv.forall_congr_right,
    (show ⇑f.toEquiv = ⇑f from rfl), ← mem_pClosedNbhd_iso f]

lemma endMax_iso (f : G ≃g H) (a : V) : EndMax G a ↔ EndMax H (f a) := by
  have hs (x y : V) : pSideEqv G {a} x y ↔ pSideEqv H {f a} (f x) (f y) := by
    simpa only [image_singleton] using pSideEqv_iso f {a} x y
  rw [EndMax, EndMax, mem_pVmax_iso f]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro h u hu v hv
    obtain ⟨x, rfl⟩ := f.surjective u
    obtain ⟨y, rfl⟩ := f.surjective v
    exact (hs x y).mp (h x (mt (mem_pClosedNbhd_iso f _ _).mp hu)
      y (mt (mem_pClosedNbhd_iso f _ _).mp hv))
  · intro h x hx y hy
    exact (hs x y).mpr (h _ (mt (mem_pClosedNbhd_iso f _ _).mpr hx)
      _ (mt (mem_pClosedNbhd_iso f _ _).mpr hy))

lemma outsiders_iso (f : G ≃g H) (o : V) :
    o ∈ outsiders G ↔ f o ∈ outsiders H := by
  rw [mem_outsiders, mem_outsiders]
  constructor
  · rintro ⟨a, ha, ho⟩
    exact ⟨f a, (endMax_iso f a).mp ha, (outerAt_iso f a o).mp ho⟩
  · rintro ⟨b, hb, ho⟩
    obtain ⟨a, rfl⟩ := f.surjective b
    exact ⟨a, (endMax_iso f a).mpr hb, (outerAt_iso f a o).mpr ho⟩

variable {I : PIntervalRep G} {a b o : V}

lemma closed_card (G : SimpleGraph V) (a : V) :
    (pClosedNbhd G a).card = G.degree a + 1 := by
  simp [pClosedNbhd]

lemma max_closed_eq (ha : a ∈ pVmax G) (h : pClosedNbhd G a ⊆ pClosedNbhd G b) :
    pClosedNbhd G a = pClosedNbhd G b := by
  apply Finset.eq_of_subset_of_card_le h
  rw [closed_card, closed_card]
  exact Nat.add_le_add_right ((mem_pVmax_iff G a).mp ha b) _

lemma RightMax.twins (ha : RightMax I a) (hb : RightMax I b) :
    pClosedNbhd G a = pClosedNbhd G b := by
  rcases le_total (I.l a) (I.l b) with h | h
  · refine (max_closed_eq hb.1 ?_).symm
    intro x hx
    exact (mem_pClosedNbhd_overlap I a x).mpr
      ⟨h.trans ((mem_pClosedNbhd_overlap I b x).mp hx).1, ha.2 x⟩
  · refine max_closed_eq ha.1 ?_
    intro x hx
    exact (mem_pClosedNbhd_overlap I b x).mpr
      ⟨h.trans ((mem_pClosedNbhd_overlap I a x).mp hx).1, hb.2 x⟩

lemma rightMax_exists [Nonempty V] (I : PIntervalRep G) (he : pF2 I = ∅) :
    ∃ a, RightMax I a := by
  obtain ⟨a, ha, hm⟩ := Finset.exists_max_image _ I.r (pVmax_nonempty G)
  refine ⟨a, ha, fun x => le_of_not_gt fun h => ?_⟩
  have : x ∈ pF2 I := (mem_pF2 I x).mpr fun s hs => (hm s hs).trans_lt h
  simp [he] at this

omit [Fintype V] [DecidableEq V] in
lemma singleton_connected (G : SimpleGraph V) (a : V) :
    (G.induce (({a} : Finset V) : Set V)).Connected := by
  let : Nonempty ↥((({a} : Finset V) : Set V)) := ⟨⟨a, by simp⟩⟩
  refine ⟨?_⟩
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  simp only [mem_coe, mem_singleton] at hx hy
  subst x y
  exact Reachable.rfl

lemma RightMax.endMax (ha : RightMax I a) (hc : G.Connected) : EndMax G a := by
  have h := lem_flanks_sideEqv I hc (singleton_nonempty a) (singleton_connected G a)
  have left (x : V) (hx : x ∉ pClosedNbhd G a) : I.r x < I.l a :=
    lt_of_not_ge fun he => hx ((mem_pClosedNbhd_overlap I a x).mpr ⟨he, ha.2 x⟩)
  exact ⟨ha.1, fun x hx y hy => h.2.1 x (by simp [left x hx]) y (by simp [left y hy])⟩

lemma EndMax.rightMax (ha : EndMax G a) (I : PIntervalRep G) (hc : G.Connected)
    (hl : (pF1 I).Nonempty) : RightMax I a := by
  obtain ⟨x, hx⟩ := hl
  have hxa := (mem_pF1 I x).mp hx _ ha.1
  refine ⟨ha.1, fun y => le_of_not_gt fun hay => ?_⟩
  have h := lem_flanks_sideEqv I hc (singleton_nonempty a) (singleton_connected G a)
  have hd : G.degree a = pMaxDeg G := (mem_filter.mp ha.1).2
  apply h.2.2.2 ⟨a, mem_singleton_self _, by omega⟩ x (by simp [hxa]) y (by simp [hay])
  apply ha.2
  · exact fun h => hxa.not_ge ((mem_pClosedNbhd_overlap I a x).mp h).1
  · exact fun h => hay.not_ge ((mem_pClosedNbhd_overlap I a y).mp h).2

lemma RightMax.outsider_iff (ha : RightMax I a) (hc : G.Connected)
    (hl : (pF1 I).Nonempty) (o : V) : o ∈ outsiders G ↔ OuterAt G a o := by
  rw [mem_outsiders]
  refine ⟨?_, fun h => ⟨a, ha.endMax hc, h⟩⟩
  rintro ⟨b, hb, ho⟩ y hy
  rw [ha.twins (hb.rightMax I hc hl)]
  exact ho y hy

lemma closed_self (G : SimpleGraph V) (a : V) : a ∈ pClosedNbhd G a :=
  (mem_pClosedNbhd G _ _).mpr (.inl rfl)

lemma closed_symm (h : a ∈ pClosedNbhd G b) : b ∈ pClosedNbhd G a := by
  rw [mem_pClosedNbhd] at h ⊢
  exact h.imp Eq.symm Adj.symm

lemma OuterAt.mem (ho : OuterAt G a o) : o ∈ pClosedNbhd G a :=
  ho o (closed_self G o) (closed_self G o)

lemma RightMax.outer_latest (ha : RightMax I a) (ho : ∀ x, I.l x ≤ I.l o) :
    OuterAt G a o := by
  intro y hy
  have hoy := (mem_pClosedNbhd_overlap I o y).mp hy
  rcases le_total (I.l a) (I.l y) with h | h
  · intro x hx
    exact (mem_pClosedNbhd_overlap I _ _).mpr
      ⟨h.trans ((mem_pClosedNbhd_overlap I y x).mp hx).1, ha.2 x⟩
  · apply (max_closed_eq ha.1 (b := y) ?_).symm.subset
    intro x hx
    exact (mem_pClosedNbhd_overlap I _ _).mpr
      ⟨h.trans ((mem_pClosedNbhd_overlap I a x).mp hx).1, (ho x).trans hoy.1⟩

lemma OuterAt.max_iff (ho : OuterAt G a o) (hb : b ∈ pVmax G) :
    b ∈ pClosedNbhd G o ↔ pClosedNbhd G b = pClosedNbhd G a := by
  refine ⟨fun h => max_closed_eq hb (ho b h), fun h => closed_symm ?_⟩
  rw [h]
  exact ho.mem

lemma OuterAt.lt (ho : OuterAt G a o) (hc : G.Connected)
    (hn : ∃ z, z ∉ pClosedNbhd G a) : G.degree o < pMaxDeg G := by
  by_contra! h
  have hm := (mem_pVmax_iff G o).mpr fun x => (degree_le_pMaxDeg G x).trans h
  have eq := (ho.max_iff hm).mp (closed_self G o)
  obtain ⟨z, hz⟩ := hn
  obtain ⟨p⟩ := hc.preconnected a z
  apply hz
  suffices ∀ (u v : V), G.Walk u v → u ∈ pClosedNbhd G a → v ∈ pClosedNbhd G a from
    this a z p (closed_self G a)
  intro u v w
  induction w with
  | nil => exact id
  | @cons x y z hxy w ih =>
    intro hx
    apply ih
    rw [← eq] at hx
    exact ho x hx ((mem_pClosedNbhd G x y).mpr (.inr hxy))

end
end HKOSNoFlanks

/- Detecting the outsiders in a card obtained by deleting a flank vertex. -/
namespace HKOSNoFlanks
noncomputable section
open SimpleGraph ReconstructionConjecture Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

lemma closed_induce_iff {S : Set V} [Fintype S] (a b : S) :
    b ∈ pClosedNbhd (G.induce S) a ↔ b.val ∈ pClosedNbhd G a.val := by
  rw [mem_pClosedNbhd, mem_pClosedNbhd, Subtype.ext_iff]
  rfl

lemma OuterAt.induce {S : Set V} [Fintype S] {a o : S} (ho : OuterAt G a.val o.val) :
    OuterAt (G.induce S) a o := by
  intro y hy w hw
  exact (closed_induce_iff (G := G) a w).mpr
    (ho y.val ((closed_induce_iff (G := G) o y).mp hy) ((closed_induce_iff (G := G) y w).mp hw))

abbrev cardGraph (K : SimpleGraph (Fin n)) (x : Fin n) :=
  K.induce ({x}ᶜ : Set (Fin n))

end
end HKOSNoFlanks

/- Deletions that expose a second flank while preserving the maximum degree. -/
namespace HKOSNoFlanks
noncomputable section
open SimpleGraph ReconstructionConjecture Finset
open scoped Classical

section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {I : PIntervalRep G} {x y b : V}

/-- No interval can bridge a maximum-degree interval from end to end. -/
lemma no_bridge (I : PIntervalRep G) (hb : b ∈ pVmax G)
    (hl : I.r x < I.l b) (hr : I.r b < I.l y) :
    ∀ c ∈ pClosedNbhd G x, c ∉ pClosedNbhd G y := by
  intro c hx hy
  have l := ((mem_pClosedNbhd_overlap I x c).mp hx).2.trans hl.le
  have r := hr.le.trans ((mem_pClosedNbhd_overlap I y c).mp hy).1
  have eq : pClosedNbhd G b = pClosedNbhd G c := by
    apply max_closed_eq hb
    intro z hz
    have h := (mem_pClosedNbhd_overlap I b z).mp hz
    exact (mem_pClosedNbhd_overlap I c z).mpr ⟨l.trans h.1, h.2.trans r⟩
  have hxb : x ∈ pClosedNbhd G b := eq.symm ▸ closed_symm hx
  exact hl.not_ge ((mem_pClosedNbhd_overlap I b x).mp hxb).1

lemma max_order (ht : PIsTidy I) (hb : b ∈ pVmax G) {s : V}
    (h : I.l s < I.l b) : I.r s < I.r b := by
  by_contra! h'
  have eq : pClosedNbhd G b = pClosedNbhd G s := by
    apply max_closed_eq hb
    intro z hz
    have e := (mem_pClosedNbhd_overlap I b z).mp hz
    exact (mem_pClosedNbhd_overlap I s z).mpr ⟨h.le.trans e.1, e.2.trans h'⟩
  have sub : pClosedNbhd G s ⊆ pClosedNbhdSet G {b} := by
    intro z hz
    exact mem_biUnion.mpr ⟨b, mem_singleton_self _, eq.symm ▸ hz⟩
  obtain ⟨u, hu, le⟩ := (ht s _ (singleton_nonempty b) sub).1
  rw [mem_singleton] at hu
  exact h.not_ge (hu ▸ le)

end

variable {n : ℕ} {G : SimpleGraph (Fin n)} {I : PIntervalRep G} {v : Fin n}

abbrev away {n : ℕ} (v : Fin n) := ({v}ᶜ : Set (Fin n))

abbrev cardRep (I : PIntervalRep G) (v : Fin n) := I.induce (away v)

lemma keep_max (hm : pMaxDeg (cardGraph G v) = pMaxDeg G) (s : away v) :
    s ∈ pVmax (cardGraph G v) ↔ s.val ∈ pVmax G ∧ ¬ G.Adj v s.val := by
  have he := degree_induce_compl G v s
  have le := degree_le_pMaxDeg G s.val
  simp only [pVmax, mem_filter, mem_univ, true_and, hm]
  by_cases h : G.Adj v s.val
  · have pos : 0 < G.degree s.val := by
      rw [← card_neighborFinset_eq_degree]
      exact card_pos.mpr ⟨v, (mem_neighborFinset G _ _).mpr h.symm⟩
    rw [if_pos h] at he
    exact iff_of_false (ne_of_lt (lt_of_eq_of_lt he ((Nat.sub_lt pos (by decide : 0 < 1)).trans_le le))) (fun a => a.2 h)
  · rw [if_neg h] at he
    exact ⟨fun e => ⟨he.symm.trans e, h⟩, fun e => he.trans e.1⟩

lemma max_of_survivor {b : Fin n} (hb : b ∈ pVmax G)
    (hv : v ∉ pClosedNbhd G b) : pMaxDeg (cardGraph G v) = pMaxDeg G := by
  have hbv : b ≠ v := fun e => hv ((mem_pClosedNbhd G _ _).mpr (.inl e.symm))
  let t : away v := ⟨b,hbv⟩
  have hna : ¬ G.Adj v b := fun e => hv ((mem_pClosedNbhd G _ _).mpr (.inr e.symm))
  have : Nonempty (away v) := ⟨t⟩
  obtain ⟨s, hs⟩ := pVmax_nonempty (cardGraph G v)
  apply le_antisymm
  · have he := degree_induce_compl G v s
    have hle := degree_le_pMaxDeg G s.val
    rw [← (show (cardGraph G v).degree s = pMaxDeg _ from (mem_filter.mp hs).2)]
    split_ifs at he <;> exact he.le.trans (by omega)
  · have he := degree_induce_compl G v t
    rw [if_neg hna] at he
    have hb' : G.degree b = pMaxDeg G := (mem_filter.mp hb).2
    exact (hb'.symm.trans he.symm).le.trans (degree_le_pMaxDeg _ t)

def Exposes (I : PIntervalRep G) (v : Fin n) : Prop :=
  pMaxDeg (cardGraph G v) = pMaxDeg G ∧ (pF2 (cardRep I v)).Nonempty

lemma Exposes.hits (h : Exposes I v) {a : Fin n} (ha : RightMax I a) :
    v ∈ pClosedNbhd G a := by
  by_cases e : a = v
  · exact (mem_pClosedNbhd G a v).mpr (.inl e.symm)
  by_contra hn
  have hadj : ¬ G.Adj v a := fun h => hn ((mem_pClosedNbhd G _ _).mpr (.inr h.symm))
  obtain ⟨y, hy⟩ := h.2
  exact ((mem_pF2 _ _).mp hy ⟨a,e⟩ ((keep_max h.1 _).mpr ⟨ha.1, hadj⟩)).not_ge
    (ha.2 y.val)

lemma Exposes.right (h : Exposes I v) (hr : pF2 I = ∅)
    {b : away v} (hb : b ∈ pVmax (cardGraph G v)) : I.r b.val < I.l v := by
  have : Nonempty (Fin n) := ⟨v⟩
  obtain ⟨a, ha⟩ := rightMax_exists I hr
  obtain ⟨hb', hvb⟩ := (keep_max h.1 b).mp hb
  apply lt_of_not_ge
  intro le
  have hba : I.l b.val ≤ I.l a := by
    by_contra! e
    have sub : pClosedNbhd G b.val ⊆ pClosedNbhd G a := by
      intro z hz
      exact (mem_pClosedNbhd_overlap I _ _).mpr
        ⟨e.le.trans ((mem_pClosedNbhd_overlap I _ _).mp hz).1, ha.2 z⟩
    have hs := max_closed_eq hb' sub
    have hv : v ∈ pClosedNbhd G b.val := hs.symm ▸ h.hits ha
    exact hvb ((or_iff_right (Ne.symm b.property)).mp ((mem_pClosedNbhd G _ _).mp hv)).symm
  have hav := (mem_pClosedNbhd_overlap I _ _).mp (h.hits ha)
  exact hvb ((I.hadj v b.val).mpr ⟨Ne.symm b.property, le, hba.trans hav.1⟩)

lemma Exposes.left_iff (h : Exposes I v) (ht : PIsTidy I) (hr : pF2 I = ∅)
    (x : away v) : x ∈ pF1 (cardRep I v) ↔ x.val ∈ pF1 I := by
  rw [mem_pF1, mem_pF1]
  refine ⟨?_, fun hx s hs => hx _ ((keep_max h.1 s).mp hs).1⟩
  intro hx s hs
  obtain ⟨y, _⟩ := h.2
  have : Nonempty (away v) := ⟨y⟩
  obtain ⟨b, hb⟩ := pVmax_nonempty (cardGraph G v)
  rcases le_or_gt (I.l b.val) (I.l s) with le | lt
  · exact lt_of_lt_of_le (hx b hb) le
  have hsv := (max_order ht ((keep_max h.1 b).mp hb).1 lt).trans (h.right hr hb)
  have hne : s ≠ v := fun e => hsv.not_ge (e ▸ I.hlr v)
  have hna : ¬ G.Adj v s := fun h => hsv.not_ge ((I.hadj _ _).mp h).2.1
  exact hx ⟨s,hne⟩ ((keep_max h.1 _).mpr ⟨hs,hna⟩)

end
end HKOSNoFlanks

/- Lifting the restriction of a matched card isomorphism to a whole annotated piece. -/
namespace HKOSNoFlanks
noncomputable section
open SimpleGraph ReconstructionConjecture Finset
open scoped Classical

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {v w : Fin n}
  {I : PIntervalRep G} {J : PIntervalRep H}

def rim (G : SimpleGraph (Fin n)) (F : Finset (Fin n)) : Finset (Fin n) :=
  pClosedNbhdSet G F \ F

lemma union_rim (G : SimpleGraph (Fin n)) (F : Finset (Fin n)) :
    F ∪ rim G F = pClosedNbhdSet G F := by
  ext x
  have h : x ∈ F → x ∈ pClosedNbhdSet G F :=
    fun hx => mem_biUnion.mpr ⟨x,hx,closed_self G x⟩
  rw [mem_union, rim, mem_sdiff]
  tauto

lemma annot_of_card {F T : Finset (Fin n)} (φ : cardGraph G v ≃g cardGraph H w)
    (hv : v ∉ pClosedNbhdSet G F) (hw : w ∉ pClosedNbhdSet H T)
    (hf : ∀ x : away v, x.val ∈ F ↔ (φ x).val ∈ T)
    (hd : ∀ x : away v, x.val ∈ rim G F → G.degree x.val = H.degree (φ x).val) :
    AnnotIso G H F (rim G F) T (rim H T) := by
  have nv (x : Fin n) (h : x ∈ pClosedNbhdSet G F) : x ≠ v :=
    fun e => hv (e ▸ h)
  have nw (x : Fin n) (h : x ∈ pClosedNbhdSet H T) : x ≠ w :=
    fun e => hw (e ▸ h)
  have hn (x : away v) :
      x.val ∈ pClosedNbhdSet G F ↔ (φ x).val ∈ pClosedNbhdSet H T := by
    constructor
    · intro hx
      obtain ⟨a, ha, hax⟩ := mem_biUnion.mp hx
      let b : away v := ⟨a,nv a (mem_biUnion.mpr ⟨a,ha,closed_self G a⟩)⟩
      refine mem_biUnion.mpr ⟨(φ b).val, (hf b).mp ha, ?_⟩
      exact (closed_induce_iff (G := H) (φ b) (φ x)).mp ((mem_pClosedNbhd_iso φ b x).mp
        ((closed_induce_iff (G := G) b x).mpr hax))
    · intro hx
      obtain ⟨a, ha, hax⟩ := mem_biUnion.mp hx
      let b : away w := ⟨a,nw a (mem_biUnion.mpr ⟨a,ha,closed_self H a⟩)⟩
      have hb : b.val ∈ T := ha
      have he : (φ x).val ∈ pClosedNbhd H b.val := hax
      obtain ⟨c, hc⟩ := φ.surjective b
      rw [← hc] at hb he
      exact mem_biUnion.mpr ⟨c.val, (hf c).mpr hb,
        (closed_induce_iff (G := G) c x).mp ((mem_pClosedNbhd_iso φ c x).mpr
          ((closed_induce_iff (G := H) (φ c) (φ x)).mpr he))⟩
  unfold AnnotIso
  rw [union_rim, union_rim]
  let A := {x : Fin n // x ∈ pClosedNbhdSet G F}
  let B := {x : Fin n // x ∈ pClosedNbhdSet H T}
  let i : A → away v := fun x => ⟨x.val, nv _ x.property⟩
  let j : B → away w := fun y => ⟨y.val, nw _ y.property⟩
  let f : A → B := fun x => ⟨(φ (i x)).val, (hn (i x)).mp x.property⟩
  have hj (x : A) : j (f x) = φ (i x) := rfl
  have hfbij : Function.Bijective f := by
    constructor
    · intro x y e
      have eq := congrArg j e
      rw [hj, hj] at eq
      have h := congrArg Subtype.val (φ.injective eq)
      exact Subtype.ext h
    · intro y
      obtain ⟨z, hz⟩ := φ.surjective (j y)
      have h := (hn z).mpr (by rw [hz]; exact y.property)
      refine ⟨⟨z.val,h⟩, Subtype.ext ?_⟩
      have hval := congrArg Subtype.val hz
      exact hval
  refine ⟨Equiv.ofBijective f hfbij, fun x y => ?_, fun x => ?_, fun x hx => hd (i x) hx⟩
  · exact (φ.map_rel_iff (a := i x) (b := i y)).symm
  · change (i x).val ∈ rim G F ↔ (φ (i x)).val ∈ rim H T
    rw [rim, rim, mem_sdiff, mem_sdiff, hn, hf]

end
end HKOSNoFlanks

/- The side classes in a connected card can be read in the inherited
interval representation. Tidying the card is unnecessary. -/
namespace HKOSNoFlanks
noncomputable section
open SimpleGraph ReconstructionConjecture Finset
open scoped Classical

section
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {G : SimpleGraph V} {H : SimpleGraph W}

structure SplitSides (I : PIntervalRep G) : Prop where
  cover : ∀ x, x ∈ pFlankVerts G ↔ x ∈ pF1 I ∨ x ∈ pF2 I
  left : ∀ x ∈ pF1 I, ∀ y ∈ pF1 I, pSideEqv G (pBulk G) x y
  right : ∀ x ∈ pF2 I, ∀ y ∈ pF2 I, pSideEqv G (pBulk G) x y
  sep : ∀ x ∈ pF1 I, ∀ y ∈ pF2 I, ¬ pSideEqv G (pBulk G) x y

lemma split_raw (I : PIntervalRep G) (hc : G.Connected) : SplitSides I := by
  have : Nonempty V := hc.nonempty
  let C := pCoat G (pVmax G)
  obtain ⟨s, hs⟩ := pVmax_nonempty G
  have sc := subset_pCoat G _ hs
  have h := lem_flanks_sideEqv I hc (S := C) ⟨s,sc⟩ (pCoat_connected hc (pVmax_nonempty G))
  have hl : univ.filter (fun u => ∀ c ∈ C, I.r u < I.l c) = pF1 I := by
    ext x
    rw [mem_filter, and_iff_right (mem_univ _), mem_pF1]
    refine ⟨fun hx v hv => hx v (subset_pCoat G _ hv), ?_⟩
    intro hx c hc'
    obtain ⟨_,L,hn,hp,ha,hb,hm⟩ := mem_filter.mp hc'
    exact lt_of_lt_of_le (lt_min (hx _ ha) (hx _ hb))
      (lem_induced_path_maxdeg I hn hp ha hb hm).1
  have hr : univ.filter (fun u => ∀ c ∈ C, I.r c < I.l u) = pF2 I := by
    ext x
    rw [mem_filter, and_iff_right (mem_univ _), mem_pF2]
    refine ⟨fun hx v hv => hx v (subset_pCoat G _ hv), ?_⟩
    intro hx c hc'
    obtain ⟨_,L,hn,hp,ha,hb,hm⟩ := mem_filter.mp hc'
    exact lt_of_le_of_lt (lem_induced_path_maxdeg I hn hp ha hb hm).2
      (max_lt (hx _ ha) (hx _ hb))
  rw [hl,hr] at h
  have eq : pSideEqv G (pBulk G) = pSideEqv G C := by
    unfold pSideEqv
    congr 1
    funext x y
    simp only [pSimStep, pBulk, pClosedNbhdSet_pSpan, C]
  have hd : G.degree s = pMaxDeg G := (mem_filter.mp hs).2
  constructor
  · intro x
    rw [pFlankVerts, mem_sdiff, and_iff_right (mem_univ _), pBulk, pClosedNbhdSet_pSpan]
    exact h.1 x
  · rw [eq]; exact h.2.1
  · rw [eq]; exact h.2.2.1
  · rw [eq]; exact h.2.2.2 ⟨s,sc,by omega⟩

end
end
end HKOSNoFlanks

/- Testing for the opposite side using one surviving vertex of the left flank. -/
namespace HKOSNoFlanks
noncomputable section
open SimpleGraph ReconstructionConjecture Finset
open scoped Classical

section
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {G : SimpleGraph V} {H : SimpleGraph W} {I : PIntervalRep G} {J : PIntervalRep H}

lemma opposite_iff (hc : G.Connected) {b z : V}
    (hb : b ∈ pVmax G) (hz : I.r z < I.l b) (u : V) :
    I.r b < I.l u ↔ u ∉ pClosedNbhd G b ∧ ¬ pSideEqv G {b} z u := by
  have h := lem_flanks_sideEqv I hc (singleton_nonempty b) (singleton_connected G b)
  have hd : G.degree b = pMaxDeg G := (mem_filter.mp hb).2
  refine ⟨fun hr => ⟨fun he => hr.not_ge ((mem_pClosedNbhd_overlap I _ _).mp he).2, ?_⟩, ?_⟩
  · exact h.2.2.2 ⟨b, mem_singleton_self _, by omega⟩ z (by simp [hz]) u (by simp [hr])
  rintro ⟨hn,he⟩
  apply lt_of_not_ge
  intro le
  have hu : I.r u < I.l b := lt_of_not_ge fun e =>
    hn ((mem_pClosedNbhd_overlap I _ _).mpr ⟨e,le⟩)
  exact he (h.2.1 z (by simp [hz]) u (by simp [hu]))

end
abbrev dbl {V : Type} (a : V) := ({a}ᶜ : Set V)

abbrev eraseOne {V : Type} (K : SimpleGraph V) (a : V) :=
  K.induce (dbl a)

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {I : PIntervalRep G} {J : PIntervalRep H}
  {v w x y a b c : Fin n} {F T : Finset (Fin n)}

def rest (F : Finset (Fin n)) (v : Fin n) := univ.filter fun t : away v => t.val ∈ F

lemma mem_rest (t : away v) : t ∈ rest F v ↔ t.val ∈ F :=
  mem_filter.trans (and_iff_right (mem_univ _))

def Covered (G : SimpleGraph (Fin n)) (F : Finset (Fin n)) (v : Fin n) : Prop :=
  ∀ u ∉ F, v ∈ pClosedNbhd G u → ∃ z ∈ F, z ≠ v ∧ z ∈ pClosedNbhd G u

def outside {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (A : Finset V) :=
  univ \ pClosedNbhdSet G A

end
end HKOSNoFlanks

/- Reversing a shift on the common part of two isomorphic deletions.
Within each orbit of an interval graph, distinct closed neighborhoods
are ordered by both endpoints. We use the earliest as an origin. -/
namespace HKOSNoFlanks
noncomputable section
open SimpleGraph Finset
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

structure Shift (I : PIntervalRep G) where
  e : Equiv.Perm V
  C : Finset V
  mem : ∀ (i : ℤ) z, (e ^ i) z ∈ C ↔ z ∈ C
  keep : ∀ (i : ℤ), ∀ u ∈ C, ∀ v ∈ C,
    (e ^ i) v ∈ pClosedNbhd G ((e ^ i) u) ↔ v ∈ pClosedNbhd G u

namespace Shift
variable {I : PIntervalRep G} (s : Shift I) {a b x y : V}
abbrev rot (i : ℤ) : Equiv.Perm V := s.e ^ i
lemma add (i j : ℤ) (x : V) : s.rot i (s.rot j x) = s.rot (i+j) x := by
  rw [rot,rot,rot,zpow_add,Equiv.Perm.mul_apply]
@[simp] lemma zero (x : V) : s.rot 0 x = x := by simp [rot]
@[simp] lemma undo (i : ℤ) (x : V) : s.rot (-i) (s.rot i x) = x := by simp
lemma live (i : ℤ) (hx : x ∈ s.C) : s.rot i x ∈ s.C := (s.mem i x).mpr hx

def prof (x : V) := s.C ∩ pClosedNbhd G x
lemma test (x : V) (hy : y ∈ s.C) : y ∈ s.prof x ↔ y ∈ pClosedNbhd G x :=
  mem_inter.trans (and_iff_right hy)
lemma shiftProf (i : ℤ) (hx : x ∈ s.C) (y : V) :
    s.rot i y ∈ s.prof (s.rot i x) ↔ y ∈ s.prof x := by
  by_cases hy : y ∈ s.C
  · rw [s.test _ (s.live i hy), s.test _ hy]
    exact s.keep i x hx y hy
  simp only [prof,mem_inter,rot,s.mem,hy,false_and]
lemma twin (i : ℤ) (hx : x ∈ s.C) (hy : y ∈ s.C) :
    s.prof (s.rot i x) = s.prof (s.rot i y) ↔ s.prof x = s.prof y := by
  constructor
  · intro h
    ext z
    rw [← s.shiftProf i hx, ← s.shiftProf i hy, h]
  intro h
  ext z
  obtain ⟨u,rfl⟩ := (s.rot i).surjective z
  rw [s.shiftProf i hx, s.shiftProf i hy, h]

lemma smaller (hx : x ∈ s.C) (i : ℤ) (hl : I.l x ≤ I.l (s.rot i x))
    (hr : I.r (s.rot i x) ≤ I.r x) : s.prof x = s.prof (s.rot i x) := by
  symm
  apply eq_of_subset_of_card_le
  · intro z hz
    obtain ⟨hz,h⟩ := mem_inter.mp hz
    obtain ⟨u,v⟩ := (mem_pClosedNbhd_overlap I _ _).mp h
    exact mem_inter.mpr ⟨hz,(mem_pClosedNbhd_overlap I _ _).mpr ⟨hl.trans u,v.trans hr⟩⟩
  exact card_le_card_of_injOn (s.rot i) (fun z hz => (s.shiftProf i hx z).mpr hz)
    (s.rot i).injective.injOn

def First (x : V) : Prop :=
  x ∈ s.C ∧ ∀ i, s.prof x = s.prof (s.rot i x) ∨
    I.l x ≤ I.l (s.rot i x) ∧ I.r x ≤ I.r (s.rot i x)

lemma initial (hx : x ∈ s.C)
    (h : ∀ i, I.l x ≤ I.l (s.rot i x) ∨ s.prof x = s.prof (s.rot i x)) : s.First x := by
  refine ⟨hx,fun i => ?_⟩
  rcases h i with le | eq
  · rcases le_total (I.r x) (I.r (s.rot i x)) with hr|hr
    · exact Or.inr ⟨le,hr⟩
    exact Or.inl (s.smaller hx i le hr)
  exact Or.inl eq

lemma start (hx : x ∈ s.C) : ∃ i, s.First (s.rot i x) := by
  let A := s.C.filter fun z => ∃ i, s.rot i x = z
  obtain ⟨z,hz,h⟩ := exists_min_image A I.l ⟨x,mem_filter.mpr ⟨hx,0,s.zero x⟩⟩
  obtain ⟨_,i,rfl⟩ := mem_filter.mp hz
  refine ⟨i,s.initial (s.live i hx) fun j => Or.inl (h _ ?_)⟩
  exact mem_filter.mpr ⟨s.live j (s.live i hx),j+i,(s.add j i x).symm⟩

lemma first_same (h : s.First x) (i : ℤ) (h' : s.First (s.rot i x)) :
    s.prof x = s.prof (s.rot i x) := by
  have u := h'.2 (-i)
  rw [s.undo] at u
  rcases h.2 i with e | e
  · exact e
  rcases u with u|u
  · exact u.symm
  exact s.smaller h.1 i e.1 u.2

lemma first_twin (h : s.First x) (hy : y ∈ s.C) (eq : s.prof x = s.prof y) :
    s.First y := by
  apply s.initial hy
  intro i
  by_cases he : s.prof y = s.prof (s.rot i y)
  · exact Or.inr he
  have ht := (s.twin i h.1 hy).mpr eq
  have hn : ¬ s.prof x = s.prof (s.rot i x) := fun e => he (eq.symm.trans (e.trans ht))
  have le := ((h.2 i).resolve_left hn).1
  have sub : ¬ s.prof x ⊆ s.prof (s.rot i x) := by
    intro hs
    apply hn
    apply eq_of_subset_of_card_le hs
    apply card_le_card_of_injOn (s.rot (-i)) _ (s.rot _).injective.injOn
    intro z hz
    obtain ⟨u,rfl⟩ := (s.rot i).surjective z
    rw [s.undo]
    exact (s.shiftProf i h.1 u).mp hz
  obtain ⟨z,hz,hz'⟩ := not_subset.mp sub
  have hzC := (mem_inter.mp hz).1
  have l := ((mem_pClosedNbhd_overlap I _ _).mp ((s.test _ hzC).mp (eq ▸ hz : z ∈ s.prof y))).1
  have r := ((mem_pClosedNbhd_overlap I _ _).mp ((s.test _ hzC).mp hz)).2
  have rr := ((h.2 i).resolve_left hn).2
  have low : I.r z < I.l (s.rot i x) := lt_of_not_ge fun e =>
    hz' ((s.test _ hzC).mpr ((mem_pClosedNbhd_overlap I _ _).mpr ⟨e,r.trans rr⟩))
  have high : I.l z ≤ I.r (s.rot i y) := by
    have hu : s.rot i x ∈ s.prof (s.rot i y) := ht ▸
      (s.test _ (s.live i h.1)).mpr (closed_self _ _)
    exact (I.hlr z).trans (low.le.trans
      ((mem_pClosedNbhd_overlap I _ _).mp ((s.test _ (s.live i h.1)).mp hu)).2)
  exact Or.inl (l.trans (le_of_not_gt fun e => hz' (ht.symm ▸
    (s.test _ hzC).mpr ((mem_pClosedNbhd_overlap I _ _).mpr ⟨e.le,high⟩))))
end Shift
end
end HKOSNoFlanks

/- Adjacency of two orbits is invariant under simultaneous reflection about their origins. -/
namespace HKOSNoFlanks
noncomputable section
open SimpleGraph Finset
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
namespace Shift
variable {I : PIntervalRep G} (s : Shift I) {a b x y : V}

lemma move (i : ℤ) (hx : x ∈ s.C) (hy : y ∈ s.C) :
    s.rot i y ∈ pClosedNbhd G (s.rot i x) ↔ y ∈ pClosedNbhd G x :=
  s.keep i x hx y hy

lemma replace (ha : a ∈ s.C) (eq : s.prof x = s.prof y) :
    a ∈ pClosedNbhd G x ↔ a ∈ pClosedNbhd G y := by
  rw [← s.test _ ha,← s.test _ ha,eq]

lemma cross (hx : s.First x) (hy : s.First y) (i j : ℤ)
    (h : y ∈ pClosedNbhd G (s.rot i x)) (k : s.rot j y ∈ pClosedNbhd G x) :
    s.rot j y ∈ pClosedNbhd G (s.rot i x) := by
  rcases hx.2 i with he | u
  · exact (s.replace (s.live j hy.1) he).mp k
  rcases hy.2 j with he | v
  · exact closed_symm ((s.replace (s.live i hx.1) he).mp (closed_symm h))
  exact (mem_pClosedNbhd_overlap I _ _).mpr
    ⟨((mem_pClosedNbhd_overlap I _ _).mp h).1.trans v.2,
      ((mem_pClosedNbhd_overlap I _ _).mp k).2.trans u.2⟩

lemma turn (hx : s.First x) (hy : s.First y) (i : ℤ)
    (h : s.rot i y ∈ pClosedNbhd G x) : s.rot (-i) y ∈ pClosedNbhd G x := by
  have r := (s.move (-i) hx.1 (s.live i hy.1)).mpr h
  rw [s.undo] at r
  let A := (s.prof x).filter fun u => ∃ j, s.rot j y = u
  have sub : A.image (s.rot i) ⊆ A := by
    intro u hu
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
    obtain ⟨hz,j,rfl⟩ := mem_filter.mp hz
    have k := s.cross hx hy (-i) j r ((s.test _ (s.live j hy.1)).mp hz)
    have l := (s.move i (s.live (-i) hx.1) (s.live j hy.1)).mpr k
    rw [s.add,add_neg_cancel,s.zero] at l
    refine mem_filter.mpr ⟨(s.test _ (s.live i (s.live j hy.1))).mpr l,i+j,?_⟩
    exact (s.add i j y).symm
  have eq := eq_of_subset_of_card_le sub (card_image_of_injective A (s.rot i).injective).ge
  have step (z : V) (hz : z ∈ A) : s.rot (-i) z ∈ A := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp (eq.symm ▸ hz : z ∈ A.image (s.rot i))
    rwa [s.undo]
  have k := step _ (mem_filter.mpr ⟨(s.test _ (s.live i hy.1)).mpr h,i,rfl⟩)
  rw [s.undo] at k
  exact (s.test _ (s.live (-i) hy.1)).mp (mem_filter.mp (step _ k)).1

lemma mirror (hx : s.First x) (hy : s.First y) (i j k : ℤ) :
    s.rot j y ∈ pClosedNbhd G (s.rot i x) ↔
    s.rot (k-j) y ∈ pClosedNbhd G (s.rot (k-i) x) := by
  rw [← s.move (-i) (s.live i hx.1) (s.live j hy.1),s.undo,s.add,
    ← s.move (-(k-i)) (s.live (k-i) hx.1) (s.live (k-j) hy.1),s.undo,s.add,
    show -(k-i)+(k-j) = -(-i+j) by omega]
  exact ⟨s.turn hx hy _,fun e => by simpa only [neg_neg] using s.turn hx hy _ e⟩

end Shift
end
end HKOSNoFlanks

/- Reflected positions are well-defined up to equality of closed neighborhoods on C. -/
namespace HKOSNoFlanks
noncomputable section
open SimpleGraph Finset
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
namespace Shift
variable {I : PIntervalRep G} (s : Shift I) {a b x y : V}

def Flip (k : ℤ) (z w : V) : Prop :=
  z ∈ s.C ∧ w ∈ s.C ∧ ∃ i : ℤ, s.First (s.rot (-i) z) ∧
    s.prof (s.rot (k-2*i) z) = s.prof w

variable {k i j : ℤ} {z w : V}

lemma phase (hz : z ∈ s.C) (h : s.First (s.rot (-i) z)) (k : ℤ) :
    s.Flip k z (s.rot (k-2*i) z) := ⟨hz,s.live _ hz,i,h,rfl⟩

lemma origins (hz : z ∈ s.C) (h : s.First (s.rot (-i) z)) (h' : s.First (s.rot (-j) z))
    (a : ℤ) : s.prof (s.rot (a-i) z) = s.prof (s.rot (a-j) z) := by
  have e := s.first_same h (i-j) (by rwa [s.add,show i-j + -i = -j by omega])
  rw [s.add,show i-j + -i = -j by omega] at e
  have q := (s.twin a (s.live _ hz) (s.live _ hz)).mpr e
  simpa only [s.add,sub_eq_add_neg] using q

lemma middle (hz : z ∈ s.C) (h : s.First (s.rot (-i) z)) (h' : s.First (s.rot (-j) z))
    (k : ℤ) : s.Flip k z (s.rot (k-i-j) z) :=
  ⟨hz,s.live _ hz,i,h,by rw [show k-2*i = k-i-i by omega]; exact s.origins hz h h' _⟩

lemma flip_unique (h : s.Flip k z w) (g : s.Flip k z x) : s.prof w = s.prof x := by
  obtain ⟨hz,_,i,hi,he⟩ := h
  obtain ⟨_,_,j,hj,hf⟩ := g
  rw [← he,← hf,show k-2*i = k-i-i by omega,show k-2*j = k-j-j by omega,
    s.origins hz hi hj (k-i),show k-i-j = k-j-i by omega,s.origins hz hi hj (k-j)]

lemma flip_source (h : s.Flip k z w) (hx : x ∈ s.C) (eq : s.prof z = s.prof x) :
    s.Flip k x w := by
  obtain ⟨hz,hw,i,hi,he⟩ := h
  exact ⟨hx,hw,i,s.first_twin hi (s.live _ hx) ((s.twin _ hz hx).mpr eq),
    ((s.twin _ hz hx).mpr eq).symm.trans he⟩

lemma flip_rev (h : s.Flip k z w) : s.Flip k w z := by
  obtain ⟨hz,hw,i,hi,he⟩ := h
  apply s.flip_source _ hw he
  refine ⟨s.live _ hz,hz,k-i,?_,?_⟩
  · rwa [s.add,show -(k-i)+(k-2*i) = -i by omega]
  rw [s.add,show k-2*(k-i)+(k-2*i) = 0 by omega,s.zero]

lemma flip_edge (h : s.Flip k z w) (g : s.Flip k x y) :
    x ∈ pClosedNbhd G z ↔ y ∈ pClosedNbhd G w := by
  obtain ⟨hz,hw,i,hi,he⟩ := h
  obtain ⟨hx,hy,j,hj,hf⟩ := g
  have u := s.mirror hi hj i j k
  simp only [s.add,add_neg_cancel,s.zero,show k-i + -i = k-2*i by omega,
    show k-j + -j = k-2*j by omega] at u
  rw [u,s.replace (s.live _ hx) he]
  exact ⟨fun h => closed_symm ((s.replace hw hf).mp (closed_symm h)),
    fun h => closed_symm ((s.replace hw hf).mpr (closed_symm h))⟩

end Shift
end
end HKOSNoFlanks

/- Contacts between the shifted sequence of vertices and the invariant part. -/
namespace HKOSNoFlanks
noncomputable section
open SimpleGraph Finset
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
namespace Shift
variable {I : PIntervalRep G} (s : Shift I) {a b x y : V}

structure Band (k : ℤ) where
  X : ℤ → V
  early : ∀ z ∈ s.C, I.r (X 0) ≤ I.r z
  contact : ∀ i ∈ Icc 0 k, ∀ j ∈ Icc 0 k, ∀ z ∈ s.C,
    s.rot (j-i) z ∈ pClosedNbhd G (X j) ↔ z ∈ pClosedNbhd G (X i)

def block (B : Finset V) := s.C.filter fun z => s.prof z = B

variable {k i j : ℤ} {z w : V} {B : Finset V}
lemma block_test : z ∈ s.block B ↔ z ∈ s.C ∧ s.prof z = B := mem_filter
lemma clique (hz : z ∈ s.block B) (hw : w ∈ s.block B) : w ∈ pClosedNbhd G z :=
  (s.replace (s.block_test.mp hw).1 ((s.block_test.mp hz).2.trans (s.block_test.mp hw).2.symm)).mpr
    (closed_self _ _)

def active (B : Finset V) (i : ℤ) := ∃ z ∈ s.block B, s.First (s.rot (-i) z)
lemma at_phase (h : s.active B i) (hz : z ∈ s.block B) : s.First (s.rot (-i) z) := by
  obtain ⟨w,hw,h⟩ := h
  obtain ⟨hc,he⟩ := s.block_test.mp hw
  obtain ⟨hd,hf⟩ := s.block_test.mp hz
  exact s.first_twin h (s.live _ hd) ((s.twin _ hc hd).mpr (he.trans hf.symm))

lemma loop_block (hi : s.active B i) (hj : s.active B j) (hz : z ∈ s.block B) :
    s.rot (j-i) z ∈ s.block B := by
  obtain ⟨hc,he⟩ := s.block_test.mp hz
  have e := s.origins hc (s.at_phase hi hz) (s.at_phase hj hz) j
  rw [sub_self,s.zero] at e
  exact s.block_test.mpr ⟨s.live _ hc,e.trans he⟩

variable {s} (p : s.Band k)
namespace Band
def row (B : Finset V) (i : ℤ) := s.block B ∩ pClosedNbhd G (p.X i)
lemma hit (hi : i ∈ Icc 0 k) (h : z ∈ p.row B i) : s.active B i := by
  obtain ⟨hz,he⟩ := mem_inter.mp h
  have hc := (s.block_test.mp hz).1
  have h0 : (0:ℤ) ∈ Icc 0 k := mem_Icc.mpr ⟨le_rfl,(mem_Icc.mp hi).1.trans (mem_Icc.mp hi).2⟩
  have e := (p.contact i hi 0 h0 z hc).mpr he
  rw [zero_sub] at e
  refine ⟨z,hz,s.initial (s.live _ hc) fun j => ?_⟩
  let u := s.rot (-i) z
  have hu : u ∈ s.C := s.live _ hc
  rcases le_total (I.l u) (I.l (s.rot j u)) with h|h
  · exact Or.inl h
  right
  have l : I.l u ≤ I.r (p.X 0) := ((mem_pClosedNbhd_overlap I _ _).mp e).2
  rcases le_total (I.r u) (I.r (s.rot j u)) with g|g
  · have t := s.smaller (s.live j hu) (-j) (by rwa [s.undo]) (by rwa [s.undo])
    rw [s.undo] at t
    exact t.symm
  symm
  apply eq_of_subset_of_card_le
  · intro v hv
    obtain ⟨hv,hv'⟩ := mem_inter.mp hv
    exact mem_inter.mpr ⟨hv,(mem_pClosedNbhd_overlap I _ _).mpr
      ⟨l.trans (p.early _ hv),((mem_pClosedNbhd_overlap I _ _).mp hv').2.trans g⟩⟩
  exact card_le_card_of_injOn (s.rot j) (fun v hv => (s.shiftProf j hu v).mpr hv)
    (s.rot j).injective.injOn

lemma same (hi : i ∈ Icc 0 k) (hj : j ∈ Icc 0 k) (a : s.active B i) (b : s.active B j)
    (hz : z ∈ s.block B) :
    s.rot (j-i) z ∈ p.row B j ↔ z ∈ p.row B i := by
  rw [row,row,mem_inter,mem_inter,and_iff_right (s.loop_block a b hz),and_iff_right hz]
  exact p.contact i hi j hj z (s.block_test.mp hz).1

lemma le_size (hi : i ∈ Icc 0 k) (hj : j ∈ Icc 0 k) (a : s.active B i) (b : s.active B j) :
    (p.row B i).card ≤ (p.row B j).card := by
  apply card_le_card_of_injOn (s.rot (j-i)) _ (s.rot _).injective.injOn
  exact fun z hz => (p.same hi hj a b (mem_inter.mp hz).1).mpr hz

lemma reflect_active (a : s.active B i) (b : s.active B j)
    {u : ℤ} (c : s.active B u) : s.active B (i+j-u) := by
  obtain ⟨z,hz,h⟩ := c
  refine ⟨s.rot (j-u) z,s.loop_block ⟨z,hz,h⟩ b hz,?_⟩
  rw [s.add,show -(i+j-u)+(j-u) = -i by omega]
  exact s.at_phase a hz
end Band

end Shift
end
end HKOSNoFlanks

/- An interval cuts a clique in a prefix or a suffix. Thus at any fixed size there are at most two cuts. -/
namespace HKOSNoFlanks
noncomputable section
open SimpleGraph Finset
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
namespace Shift
variable {I : PIntervalRep G} (s : Shift I) {a b x y : V}

namespace Band
variable {s} {k i j u v : ℤ} {B : Finset V} (p : s.Band k)
def low (B : Finset V) (i : ℤ) := ∀ z ∈ s.block B, I.l (p.X i) ≤ I.r z

lemma high (h : ¬p.low B i) : ∀ z ∈ s.block B, I.l z ≤ I.r (p.X i) := by
  unfold low at h
  push Not at h
  obtain ⟨x,hx,e⟩ := h
  intro z hz
  exact ((mem_pClosedNbhd_overlap I _ _).mp (s.clique hx hz)).2.trans
    (e.le.trans (I.hlr _))

lemma agree (h : p.low B i ↔ p.low B j)
    (eq : (p.row B i).card = (p.row B j).card) : p.row B i = p.row B j := by
  have l {m n} (hn : p.low B n) (le : I.r (p.X m) ≤ I.r (p.X n)) :
      p.row B m ⊆ p.row B n := by
    intro z hz
    obtain ⟨hz,g⟩ := mem_inter.mp hz
    exact mem_inter.mpr ⟨hz,(mem_pClosedNbhd_overlap I _ _).mpr
      ⟨hn z hz,((mem_pClosedNbhd_overlap I _ _).mp g).2.trans le⟩⟩
  have r {m n} (hn : ¬ p.low B n) (le : I.l (p.X n) ≤ I.l (p.X m)) :
      p.row B m ⊆ p.row B n := by
    intro z hz
    obtain ⟨hz,g⟩ := mem_inter.mp hz
    exact mem_inter.mpr ⟨hz,(mem_pClosedNbhd_overlap I _ _).mpr
      ⟨le.trans ((mem_pClosedNbhd_overlap I _ _).mp g).1,p.high hn z hz⟩⟩
  by_cases a : p.low B i
  · rcases le_total (I.r (p.X i)) (I.r (p.X j)) with t|t
    · exact eq_of_subset_of_card_le (l (h.mp a) t) eq.ge
    exact (eq_of_subset_of_card_le (l a t) eq.le).symm
  rcases le_total (I.l (p.X j)) (I.l (p.X i)) with t|t
  · exact eq_of_subset_of_card_le (r (mt h.mpr a) t) eq.ge
  exact (eq_of_subset_of_card_le (r a t) eq.le).symm

lemma two (h : p.row B i ≠ p.row B j)
    (e : (p.row B u).card = (p.row B i).card) (f : (p.row B u).card = (p.row B j).card) :
    p.row B u = p.row B i ∨ p.row B u = p.row B j := by
  have g : ¬ (p.low B i ↔ p.low B j) := fun he => h (p.agree he (e.symm.trans f))
  by_cases a : p.low B u ↔ p.low B i
  · exact Or.inl (p.agree a e)
  exact Or.inr (p.agree (by tauto) f)

def good (B : Finset V) (i : ℤ) := i ∈ Icc 0 k ∧ s.active B i

lemma size_eq (a : good (s := s) (k := k) B i) (b : good (s := s) (k := k) B j) :
    (p.row B i).card = (p.row B j).card :=
  le_antisymm (p.le_size a.1 b.1 a.2 b.2) (p.le_size b.1 a.1 b.2 a.2)

lemma opposite (a : good (s := s) (k := k) B i) (b : good (s := s) (k := k) B j)
    (c : good (s := s) (k := k) B u) (d : good (s := s) (k := k) B v)
    (h : i+j = u+v) :
    p.row B u = p.row B i ↔ p.row B v = p.row B j := by
  have f {i j u v} (a : good (s := s) (k := k) B i) (b : good (s := s) (k := k) B j)
      (c : good (s := s) (k := k) B u) (d : good (s := s) (k := k) B v)
      (h : i+j = u+v) (g : p.row B u = p.row B i) : p.row B v = p.row B j := by
    apply eq_of_subset_of_card_le _ (p.size_eq d b).ge
    intro z hz
    have hz' := (mem_inter.mp hz).1
    have m := (p.same d.1 a.1 d.2 a.2 hz').mpr hz
    rw [← g,show i-v = u-j by omega] at m
    exact (p.same b.1 c.1 b.2 c.2 hz').mp m
  exact ⟨f a b c d h,f b a d c (by omega)⟩
end Band

end Shift
end
end HKOSNoFlanks

/- Reflection of incidence within a class of identical closed neighborhoods. -/
namespace HKOSNoFlanks
noncomputable section
open SimpleGraph Finset
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
namespace Shift
variable {I : PIntervalRep G} (s : Shift I) {a b x y : V}

omit [Fintype V] in
lemma toggle {S A B : Finset V} (ha : A ⊆ S) (hb : B ⊆ S) (eq : A.card = B.card) :
    ∃ f : V → V, Function.Injective f ∧ (∀ z ∈ S, f z ∈ S) ∧
      (∀ z, z ∈ A ↔ f z ∈ B) ∧ (∀ z, z ∈ B ↔ f z ∈ A) ∧
      (A = B → ∀ z, f z = z) := by
  let e := equivOfCardEq (card_sdiff_comm eq)
  let f (z : V) := if h : z ∈ A \ B then (e ⟨z,h⟩).val else
    if g : z ∈ B \ A then (e.symm ⟨z,g⟩).val else z
  have l (z : V) (h : z ∈ A \ B) : f z = (e ⟨z,h⟩).val := dif_pos h
  have r (z : V) (h : z ∈ B \ A) : f z = (e.symm ⟨z,h⟩).val := by
    have hn : z ∉ A \ B := fun k => (mem_sdiff.mp h).2 (mem_sdiff.mp k).1
    simp only [f,dif_neg hn,dif_pos h]
  have aux (z : V) : f (f z) = z ∧ (z ∈ S → f z ∈ S) ∧
      (z ∈ A ↔ f z ∈ B) ∧ (z ∈ B ↔ f z ∈ A) := by
    by_cases h : z ∈ A \ B
    · rw [l z h,r _ (e ⟨z,h⟩).property,e.symm_apply_apply]
      obtain ⟨u,v⟩ := mem_sdiff.mp (e ⟨z,h⟩).property
      exact ⟨rfl,fun _ => hb u,iff_of_true (mem_sdiff.mp h).1 u,iff_of_false (mem_sdiff.mp h).2 v⟩
    by_cases g : z ∈ B \ A
    · rw [r z g,l _ (e.symm ⟨z,g⟩).property,e.apply_symm_apply]
      obtain ⟨u,v⟩ := mem_sdiff.mp (e.symm ⟨z,g⟩).property
      exact ⟨rfl,fun _ => ha u,iff_of_false (mem_sdiff.mp g).2 v,iff_of_true (mem_sdiff.mp g).1 u⟩
    have he : f z = z := by simp only [f,dif_neg h,dif_neg g]
    rw [he,he]
    rw [mem_sdiff] at h g
    tauto
  refine ⟨f,Function.LeftInverse.injective (g := f) (fun z => (aux z).1),
    fun z => (aux z).2.1,fun z => (aux z).2.2.1,fun z => (aux z).2.2.2,?_⟩
  intro h z
  have l' : z ∉ A \ B := by simp [h]
  have r' : z ∉ B \ A := by simp [h]
  simp only [f,dif_neg l',dif_neg r']

namespace Band
variable {s} {k i j : ℤ} {B : Finset V} (p : s.Band k)

lemma reverse_rows (a : (good (s := s) (k := k) B) i) (b : (good (s := s) (k := k) B) j) :
    ∃ f : V → V, Function.Injective f ∧ (∀ z ∈ s.block B, f z ∈ s.block B) ∧
      ∀ u v, (good (s := s) (k := k) B) u → (good (s := s) (k := k) B) v → i+j = u+v →
      ∀ z, z ∈ p.row B u ↔ f z ∈ p.row B v := by
  obtain ⟨f,hin,hf,l,r,h⟩ := toggle (S := s.block B) (A := p.row B i) (B := p.row B j)
    inter_subset_left inter_subset_left (p.size_eq a b)
  refine ⟨f,hin,hf,fun u v c d eq z => ?_⟩
  have one := p.opposite a b c d eq
  have two' := p.opposite b a c d (by omega)
  by_cases e : p.row B i = p.row B j
  · rw [h e]
    by_cases t : p.row B u = p.row B v
    · rw [t]
    rcases p.two t (p.size_eq a c) (p.size_eq a d) with q|q
    · exact (t (q.symm.trans (e.trans (one.mp q.symm).symm))).elim
    exact (t ((two'.mpr q.symm).trans (e.symm.trans q))).elim
  rcases p.two e (p.size_eq c a) (p.size_eq c b) with t|t
  · rw [t,one.mp t]
    exact l z
  rw [t,two'.mp t]
  exact r z
end Band

end Shift
end
end HKOSNoFlanks

/- Assemble the local permutations into a single reflection preserving all contacts. -/
namespace HKOSNoFlanks
noncomputable section
open SimpleGraph Finset
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
namespace Shift
variable {I : PIntervalRep G} (s : Shift I) {a b x y : V}

namespace Band
variable {s} {k : ℤ} (p : s.Band k)
def Fits (z w : V) := s.Flip k z w ∧
  ∀ i ∈ Icc 0 k, z ∈ pClosedNbhd G (p.X i) → w ∈ pClosedNbhd G (p.X (k-i))

lemma local_map (B : Finset V) (hn : (s.block B).Nonempty) :
    ∃ f : V → V, Function.Injective f ∧ ∀ z ∈ s.block B, p.Fits z (f z) := by
  let A := (Icc 0 k).filter (s.active B)
  by_cases hc : A.Nonempty
  · obtain ⟨i,hi,hi'⟩ := exists_min_image A id hc
    obtain ⟨j,hj,hj'⟩ := exists_max_image A id hc
    have a := mem_filter.mp hi
    have b := mem_filter.mp hj
    obtain ⟨f,hin,hf,h⟩ := p.reverse_rows a b
    refine ⟨fun z => s.rot (k-i-j) (f z),(s.rot _).injective.comp hin,fun z hz => ?_⟩
    have hw := hf z hz
    obtain ⟨cz,ez⟩ := s.block_test.mp hz
    obtain ⟨cw,ew⟩ := s.block_test.mp hw
    refine ⟨s.flip_source (s.middle cw (s.at_phase a.2 hw) (s.at_phase b.2 hw) k)
      cz (ew.trans ez.symm),?_⟩
    intro u hu he
    have r : z ∈ p.row B u := mem_inter.mpr ⟨hz,he⟩
    have g := p.hit hu r
    have hm : u ∈ A := mem_filter.mpr ⟨hu,g⟩
    have low : i ≤ u := hi' u hm
    have high : u ≤ j := hj' u hm
    let v := i+j-u
    have hv : v ∈ Icc 0 k := by
      have := mem_Icc.mp a.1
      have := mem_Icc.mp b.1
      dsimp [v]
      exact mem_Icc.mpr (by omega)
    have rw' := (h u v ⟨hu,g⟩ ⟨hv,reflect_active a.2 b.2 g⟩ (by dsimp [v];omega) z).mp r
    have range := mem_Icc.mp hu
    have r' := (p.contact v hv (k-u) (mem_Icc.mpr (by omega)) _ cw).mpr (mem_inter.mp rw').2
    rwa [show k-u-v = k-i-j by dsimp [v];omega] at r'
  obtain ⟨x,hx⟩ := hn
  obtain ⟨i,hi⟩ := s.start (s.block_test.mp hx).1
  have t : s.active B (-i) := ⟨x,hx,by rwa [neg_neg]⟩
  refine ⟨s.rot (k-2*(-i)),(s.rot _).injective,fun z hz =>
    ⟨s.phase (s.block_test.mp hz).1 (s.at_phase t hz) k,?_⟩⟩
  intro u hu he
  exact (hc ⟨u,mem_filter.mpr ⟨hu,p.hit hu (mem_inter.mpr ⟨hz,he⟩)⟩⟩).elim

lemma combine : ∃ f : V → V, Set.InjOn f (s.C : Set V) ∧ ∀ z ∈ s.C, p.Fits z (f z) := by
  have obtainMap (B : Finset V) :
      ∃ f : V → V, Function.Injective f ∧ ∀ z ∈ s.block B, p.Fits z (f z) := by
    by_cases hn : (s.block B).Nonempty
    · exact p.local_map B hn
    exact ⟨id,Function.injective_id,fun z hz => (hn ⟨z,hz⟩).elim⟩
  choose F hF e using obtainMap
  let f := fun z => F (s.prof z) z
  have g (z : V) (hz : z ∈ s.C) : p.Fits z (f z) :=
    e _ z (s.block_test.mpr ⟨hz,rfl⟩)
  refine ⟨f,?_,g⟩
  intro z hz w hw h
  have l := s.flip_rev (g z hz).1
  rw [h] at l
  have eq := s.flip_unique l (s.flip_rev (g w hw).1)
  dsimp only [f] at h
  rw [eq] at h
  exact hF _ h
end Band

end Shift
end
end HKOSNoFlanks

/- The exceptional orbit of a permutation extending an isomorphism of two deletions. -/
namespace HKOSNoFlanks
noncomputable section
open SimpleGraph Finset
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
namespace Shift
variable {I : PIntervalRep G} (s : Shift I) {a b x y : V}

variable {e : Equiv.Perm V} {k : ℤ}
structure Chain (G : SimpleGraph V) (e : Equiv.Perm V) (x : V) (k : ℤ) : Prop where
  pos : 0 ≤ k
  last : (e ^ (k+1)) x = x
  short : ∀ t : ℤ, 0 < t → t ≤ k → (e ^ t) x ≠ x
  step : ∀ u, u ≠ (e ^ k) x → ∀ v, v ≠ (e ^ k) x →
    (e v ∈ pClosedNbhd G (e u) ↔ v ∈ pClosedNbhd G u)

omit [Fintype V] [DecidableEq V] in
lemma add_one (e : Equiv.Perm V) (i : ℤ) (x : V) : e ((e ^ i) x) = (e ^ (i+1)) x := by
  rw [add_comm,zpow_add,zpow_one,Equiv.Perm.mul_apply]

lemma make_chain (h : e y = x)
    (step : ∀ u, u ≠ y → ∀ v, v ≠ y → (e v ∈ pClosedNbhd G (e u) ↔ v ∈ pClosedNbhd G u)) :
    ∃ k, Chain G e x k ∧ (e ^ k) x = y := by
  have ex : ∃ m : ℕ, 0 < m ∧ (e ^ (m : ℤ)) x = x :=
    ⟨orderOf e,orderOf_pos _,by rw [zpow_natCast,pow_orderOf_eq_one]; rfl⟩
  let m := Nat.find ex
  obtain ⟨hm,he⟩ := Nat.find_spec ex
  let k := (m : ℤ)-1
  have last : (e ^ (k+1)) x = x := by simpa only [k,sub_add_cancel] using he
  have eq : (e ^ k) x = y := by
    apply e.injective
    rw [h,add_one,last]
  refine ⟨k,⟨by unfold k m; omega,last,?_,eq.symm ▸ step⟩,eq⟩
  intro t ht hl ht'
  have r : m ≤ t.toNat := Nat.find_min' ex ⟨by omega,by rwa [Int.toNat_of_nonneg ht.le]⟩
  unfold k at hl
  omega

def tailSet (e : Equiv.Perm V) (x : V) (k : ℤ) : Finset V :=
  univ \ (Icc 0 k).image (fun i => (e ^ i) x)

namespace Chain
variable (c : Chain G e x k) {i j : ℤ} {z : V}

lemma off (hi : i ∈ Icc 0 k) : (e ^ i) x ∉ tailSet e x k :=
  fun h => (mem_sdiff.mp h).2 (mem_image.mpr ⟨i,hi,rfl⟩)

lemma inside (hz : z ∉ tailSet e x k) : ∃ i ∈ Icc 0 k, (e ^ i) x = z := by
  simpa only [tailSet,mem_sdiff,mem_univ,true_and,not_not,mem_image] using hz

include c
lemma distinct (hi : i ∈ Icc 0 k) (hj : j ∈ Icc 0 k)
    (he : (e ^ i) x = (e ^ j) x) : i = j := by
  have q {u v : ℤ} (hu : u ∈ Icc 0 k) (hv : v ∈ Icc 0 k)
      (eq : (e ^ u) x = (e ^ v) x) : v ≤ u := by
    rw [mem_Icc] at hu hv
    by_contra! h
    apply c.short (v-u) (by omega) (by omega)
    rw [sub_eq_neg_add,zpow_add,Equiv.Perm.mul_apply,← eq,← Equiv.Perm.mul_apply,
      ← zpow_add,neg_add_cancel,zpow_zero]
    rfl
  exact le_antisymm (q hj hi he.symm) (q hi hj he)

lemma advance (z : V) : e z ∈ tailSet e x k ↔ z ∈ tailSet e x k := by
  apply not_iff_not.mp
  constructor
  · intro hz
    obtain ⟨i,hi,he⟩ := inside hz
    rw [mem_Icc] at hi
    by_cases h : i = 0
    · subst i
      rw [zpow_zero,Equiv.Perm.one_apply] at he
      have l := c.last
      rw [add_comm,zpow_add,zpow_one,Equiv.Perm.mul_apply] at l
      replace l := l.trans he
      rw [← e.injective l]
      exact off (e := e) (x := x) (mem_Icc.mpr ⟨c.pos,le_rfl⟩)
    have f : (e ^ (i-1)) x = z := by
      apply e.injective
      rw [← he,add_one,sub_add_cancel]
    rw [← f]
    exact off (e := e) (x := x) (mem_Icc.mpr (by omega))
  intro hz
  obtain ⟨i,hi,rfl⟩ := inside hz
  rw [mem_Icc] at hi
  rw [add_one]
  by_cases h : i = k
  · subst i
    rw [c.last]
    simpa using (off (e := e) (x := x) (mem_Icc.mpr ⟨le_refl 0,c.pos⟩))
  exact off (e := e) (x := x) (mem_Icc.mpr (by omega))

lemma safe (hz : z ∈ tailSet e x k) : z ≠ (e ^ k) x :=
  fun h => off (mem_Icc.mpr ⟨c.pos,le_rfl⟩) (h ▸ hz)

end Chain

omit [Fintype V] [DecidableEq V] in
lemma powers (e : Equiv.Perm V) (P : Equiv.Perm V → Prop) (h : P 1)
    (step : ∀ i : ℤ, P (e ^ i) ↔ P (e ^ (i+1))) (i : ℤ) : P (e ^ i) := by
  induction i using Int.induction_on with
  | zero => rwa [zpow_zero]
  | succ i ih => exact (step _).mp ih
  | pred i ih => exact (step _).mpr (by rwa [sub_add_cancel])

end Shift
end
end HKOSNoFlanks

/- Restrict a permutation to the invariant complement, and transport edges along the exceptional orbit. -/
namespace HKOSNoFlanks
noncomputable section
open SimpleGraph Finset
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
namespace Shift
variable {I : PIntervalRep G} (s : Shift I) {a b x y : V}

namespace Chain
variable {e : Equiv.Perm V} {k : ℤ} (c : Chain G e x k)
include c
lemma invariant (i : ℤ) (z : V) : (e ^ i) z ∈ tailSet e x k ↔ z ∈ tailSet e x k := by
  apply powers e (fun f => f z ∈ tailSet e x k ↔ z ∈ tailSet e x k) Iff.rfl _ i
  intro t
  rw [← add_one,c.advance]

lemma retain (i : ℤ) (u : V) (hu : u ∈ tailSet e x k) (v : V) (hv : v ∈ tailSet e x k) :
    (e ^ i) v ∈ pClosedNbhd G ((e ^ i) u) ↔ v ∈ pClosedNbhd G u := by
  apply powers e (fun f => f v ∈ pClosedNbhd G (f u) ↔ v ∈ pClosedNbhd G u) Iff.rfl _ i
  intro t
  rw [← add_one,← add_one,c.step _ (c.safe ((c.invariant t _).mpr hu)) _
    (c.safe ((c.invariant t _).mpr hv))]

def core (c : Chain G e x k) (I : PIntervalRep G) : Shift I :=
  ⟨e,tailSet e x k,c.invariant,c.retain⟩

lemma run (z : V) (m : ℤ) (hm : 0 ≤ m) (hm' : m ≤ k)
    (h : ∀ t : ℤ, 0 ≤ t → t < m → (e ^ t) z ≠ (e ^ k) x) :
    (e ^ m) z ∈ pClosedNbhd G ((e ^ m) x) ↔ z ∈ pClosedNbhd G x := by
  induction m,hm using Int.leInduction with
  | base => simp
  | succ t ht ih =>
    have ne : (e ^ t) x ≠ (e ^ k) x := fun e' =>
      (show t ≠ k by omega) (c.distinct (mem_Icc.mpr ⟨ht,by omega⟩)
        (mem_Icc.mpr ⟨c.pos,le_rfl⟩) e')
    rw [← add_one,← add_one,c.step _ ne _ (h t ht (by omega))]
    exact ih (by omega) (fun i hi hi' => h i hi (by omega))

lemma cross_core (i : ℤ) (hi : i ∈ Icc 0 k) (z : V) (hz : z ∈ tailSet e x k) :
    (e ^ i) z ∈ pClosedNbhd G ((e ^ i) x) ↔ z ∈ pClosedNbhd G x :=
  c.run z i (mem_Icc.mp hi).1 (mem_Icc.mp hi).2
    (fun t _ _ => c.safe ((c.invariant t z).mpr hz))

def band (c : Chain G e x k) (I : PIntervalRep G) (h : ∀ z, I.r x ≤ I.r z) :
    (c.core I).Band k where
  X i := (e ^ i) x
  early z _ := by simpa using h z
  contact := by
    intro i hi j hj z hz
    obtain ⟨w,rfl⟩ := (e ^ i).surjective z
    have hw := (c.invariant i w).mp hz
    change (e ^ (j-i)) ((e ^ i) w) ∈ pClosedNbhd G ((e ^ j) x) ↔ _
    rw [← Equiv.Perm.mul_apply,← zpow_add,sub_add_cancel,c.cross_core j hj w hw,c.cross_core i hi w hw]

lemma pair {i j : ℤ} (hi : i ∈ Icc 0 k) (hj : j ∈ Icc 0 k) (le : i ≤ j) :
    (e ^ j) x ∈ pClosedNbhd G ((e ^ i) x) ↔ (e ^ (j-i)) x ∈ pClosedNbhd G x := by
  rw [mem_Icc] at hi hj
  have r := c.run ((e ^ (j-i)) x) i hi.1 hi.2 (by
    intro t ht lt
    rw [← Equiv.Perm.mul_apply,← zpow_add]
    exact fun h => (show t+(j-i) ≠ k by omega) (c.distinct (mem_Icc.mpr (by omega))
      (mem_Icc.mpr ⟨c.pos,le_rfl⟩) h))
  rwa [← Equiv.Perm.mul_apply,← zpow_add,show i+(j-i) = j by omega] at r

lemma reverse_pair {i j : ℤ} (hi : i ∈ Icc 0 k) (hj : j ∈ Icc 0 k)
    (h : (e ^ j) x ∈ pClosedNbhd G ((e ^ i) x)) :
    (e ^ (k-j)) x ∈ pClosedNbhd G ((e ^ (k-i)) x) := by
  have a := mem_Icc.mp hi
  have b := mem_Icc.mp hj
  have ri : k-i ∈ Icc 0 k := mem_Icc.mpr (by omega)
  have rj : k-j ∈ Icc 0 k := mem_Icc.mpr (by omega)
  rcases le_total i j with le|le
  · apply closed_symm
    rw [c.pair rj ri (by omega),show k-i-(k-j) = j-i by omega]
    exact (c.pair hi hj le).mp h
  rw [c.pair ri rj (by omega),show k-j-(k-i) = i-j by omega]
  exact (c.pair hj hi le).mp (closed_symm h)
end Chain

end Shift
end
end HKOSNoFlanks

/- In an interval graph a vertex of earliest finish is similar to every vertex with an isomorphic deletion. -/
namespace HKOSNoFlanks
noncomputable section
open SimpleGraph Finset
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
namespace Shift
variable {I : PIntervalRep G} (s : Shift I) {a b x y : V}

lemma closed_auto (f : V → V) (hi : Function.Injective f)
    (hm : ∀ u v, v ∈ pClosedNbhd G u → f v ∈ pClosedNbhd G (f u)) :
    ∃ g : G ≃g G, ∀ v, g v = f v := by
  let T := (univ : Finset (V × V)).filter fun p => p.2 ∈ pClosedNbhd G p.1
  let F : V × V → V × V := Prod.map f f
  have inj : Function.Injective F := fun _ _ e =>
    Prod.ext (hi (congrArg Prod.fst e)) (hi (congrArg Prod.snd e))
  have eq : T.image F = T := by
    apply eq_of_subset_of_card_le _ (card_image_of_injective T inj).ge
    intro z hz
    obtain ⟨⟨u,v⟩,hv,rfl⟩ := mem_image.mp hz
    exact mem_filter.mpr ⟨mem_univ _,hm u v (mem_filter.mp hv).2⟩
  have q (u v : V) : f v ∈ pClosedNbhd G (f u) ↔ v ∈ pClosedNbhd G u := by
    refine ⟨fun h => ?_,hm u v⟩
    have t : F (u,v) ∈ T := mem_filter.mpr ⟨mem_univ _,h⟩
    rw [← eq] at t
    obtain ⟨a,ha,ea⟩ := mem_image.mp t
    exact (mem_filter.mp (inj ea ▸ ha : (u,v) ∈ T)).2
  refine ⟨⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hi,rfl⟩),?_⟩,fun _ => rfl⟩
  intro u v
  change G.Adj (f u) (f v) ↔ G.Adj u v
  by_cases h : v = u
  · subst v; simp
  simpa only [mem_pClosedNbhd,hi.eq_iff,h,false_or] using q u v

lemma similar (I : PIntervalRep G) (early : ∀ z, I.r x ≤ I.r z) (e : Equiv.Perm V)
    (h : e y = x) (step : ∀ u, u ≠ y → ∀ v, v ≠ y →
      (e v ∈ pClosedNbhd G (e u) ↔ v ∈ pClosedNbhd G u)) :
    ∃ g : G ≃g G, g x = y ∧ ∀ z₀, z₀ ≠ x → e z₀ = z₀ →
      ∃ j : G ≃g G, j x = y ∧ j z₀ = z₀ := by
  obtain ⟨k,c,he⟩ := make_chain h step
  let p := c.band I early
  obtain ⟨f,hin,good⟩ := p.combine
  let A := tailSet e x k
  have cover (z : V) : ∃ w : V, (z ∈ A → w = f z) ∧
      ∀ i ∈ Icc 0 k, (e ^ i) x = z → w = (e ^ (k-i)) x := by
    by_cases hz : z ∈ A
    · exact ⟨f z,fun _ => rfl,fun i hi eq => (Chain.off hi (e := e) (x := x) (eq ▸ hz)).elim⟩
    obtain ⟨i,hi,rfl⟩ := Chain.inside hz
    exact ⟨(e ^ (k-i)) x,fun g => (hz g).elim,fun j hj eq => by rw [c.distinct hj hi eq]⟩
  choose g l r using cover
  have rr (i : ℤ) (hi : i ∈ Icc 0 k) : g ((e ^ i) x) = (e ^ (k-i)) x := r _ i hi rfl
  have inv {i : ℤ} (hi : i ∈ Icc 0 k) : k-i ∈ Icc 0 k := by
    rw [mem_Icc] at *
    omega
  have stay (z : V) (hz : z ∈ A) : g z ∈ A := by
    rw [l z hz]
    exact (good z hz).1.2.1
  have back (z : V) (hz : z ∉ A) : g (g z) = z ∧ g z ∉ A := by
    obtain ⟨i,hi,rfl⟩ := Chain.inside hz
    rw [rr i hi,rr _ (inv hi),sub_sub_cancel]
    exact ⟨rfl,Chain.off (inv hi)⟩
  have inj : Function.Injective g := by
    intro u v eq
    by_cases hu : u ∈ A
    · have hv : v ∈ A := Classical.byContradiction fun hn => (back v hn).2 (eq ▸ stay u hu)
      rw [l u hu,l v hv] at eq
      exact hin hu hv eq
    have hv : v ∉ A := fun hh => (back u hu).2 (eq.symm ▸ stay v hh)
    exact (back u hu).1.symm.trans ((congrArg g eq).trans (back v hv).1)
  have mix (u v : V) (hu : u ∉ A) (hv : v ∈ A) (had : v ∈ pClosedNbhd G u) :
      g v ∈ pClosedNbhd G (g u) := by
    obtain ⟨i,hi,rfl⟩ := Chain.inside hu
    rw [l v hv,rr i hi]
    exact (good v hv).2 i hi had
  have keep (u v : V) (had : v ∈ pClosedNbhd G u) : g v ∈ pClosedNbhd G (g u) := by
    by_cases hu : u ∈ A
    · by_cases hv : v ∈ A
      · rw [l u hu,l v hv]
        exact ((c.core I).flip_edge (good u hu).1 (good v hv).1).mp had
      exact closed_symm (mix v u hv hu (closed_symm had))
    by_cases hv : v ∈ A
    · exact mix u v hu hv had
    obtain ⟨i,hi,rfl⟩ := Chain.inside hu
    obtain ⟨j,hj,rfl⟩ := Chain.inside hv
    rw [rr i hi,rr j hj]
    exact c.reverse_pair hi hj had
  obtain ⟨a,ha⟩ := closed_auto g inj keep
  have hx : a x = y := by
    rw [ha]
    simpa only [zpow_zero,Equiv.Perm.one_apply,sub_zero,he] using rr 0 (mem_Icc.mpr ⟨le_rfl,c.pos⟩)
  refine ⟨a,hx,?_⟩
  intro z₀ ne fixed
  have fix (i : ℤ) : (e ^ i) z₀ = z₀ := by
    apply powers e (fun r => r z₀ = z₀) rfl _ i
    intro j
    rw [← add_one]
    exact ⟨fun q => by rw [q,fixed],fun q => e.injective (q.trans fixed.symm)⟩
  have hz : z₀ ∈ A := by
    by_contra hn
    obtain ⟨i,_,hi⟩ := Chain.inside hn
    exact ne ((e ^ i).injective ((fix i).trans hi.symm))
  have eq : (c.core I).prof z₀ = (c.core I).prof (a z₀) := by
    rw [ha,l _ hz]
    obtain ⟨_,_,i,_,q⟩ := (good z₀ hz).1
    change (c.core I).prof ((e ^ (k-2*i)) z₀) = _ at q
    rwa [fix] at q
  have twins : pClosedNbhd G z₀ = pClosedNbhd G (a z₀) := by
    ext u
    by_cases hu : u ∈ A
    · exact (c.core I).replace hu eq
    obtain ⟨i,hi,rfl⟩ := Chain.inside hu
    have t := inv hi
    have q : a ((e ^ (k-i)) x) = (e ^ i) x := by rw [ha,rr _ t,sub_sub_cancel]
    have uniform (m : ℤ) (hm : m ∈ Icc 0 k) :
        (e ^ m) x ∈ pClosedNbhd G z₀ ↔ x ∈ pClosedNbhd G z₀ := by
      have q' := c.cross_core m hm _ hz
      rw [fix] at q'
      exact ⟨fun g => closed_symm (q'.mp (closed_symm g)),
        fun g => closed_symm (q'.mpr (closed_symm g))⟩
    exact (uniform i hi).trans ((uniform _ t).symm.trans
      ((mem_pClosedNbhd_iso a z₀ _).trans (by rw [q])))
  have az : a z₀ ∈ A := by rw [ha]; exact stay _ hz
  have ny : y ∉ A := by rw [← he]; exact Chain.off (mem_Icc.mpr ⟨c.pos,le_rfl⟩)
  have q (u : V) : pClosedNbhd G (Equiv.swap z₀ (a z₀) u) = pClosedNbhd G u := by
    by_cases h₁ : u = z₀
    · rw [h₁,Equiv.swap_apply_left,twins]
    by_cases h₂ : u = a z₀
    · rw [h₂,Equiv.swap_apply_right,twins]
    rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  have m (u v : V) (hv : v ∈ pClosedNbhd G u) :
      Equiv.swap z₀ (a z₀) v ∈ pClosedNbhd G (Equiv.swap z₀ (a z₀) u) := by
    rw [q]
    apply closed_symm
    rw [q]
    exact closed_symm hv
  obtain ⟨b,hb⟩ := closed_auto _ (Equiv.swap z₀ (a z₀)).injective m
  refine ⟨a.trans b,show b (a x) = y from ?_,show b (a z₀) = z₀ from ?_⟩
  · rw [hx,hb,Equiv.swap_apply_of_ne_of_ne (fun e : y = z₀ => ny (e.symm ▸ hz))
      (fun e : y = a z₀ => ny (e.symm ▸ az))]
  rw [hb,Equiv.swap_apply_right]

end Shift
end
end HKOSNoFlanks

/- Pointing a card isomorphism by means of an isomorphism of the double cards. -/
namespace HKOSNoFlanks
noncomputable section
open SimpleGraph Finset
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
namespace Shift
variable {I : PIntervalRep G} (s : Shift I) {a b x y : V}

variable {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} {z : W}

lemma point (I : PIntervalRep G) (early : ∀ u, I.r x ≤ I.r u)
    (g : G ≃g H) (f : V ≃ W) (h : f x = z)
    (keep : ∀ u, u ≠ x → ∀ v, v ≠ x →
      (f v ∈ pClosedNbhd H (f u) ↔ v ∈ pClosedNbhd G u)) :
    ∃ a : G ≃g H, a x = z := by
  let y := g.symm z
  let e := g.toEquiv.trans f.symm
  have ex : e y = x := by
    change f.symm (g (g.symm z)) = x
    rw [g.apply_symm_apply,← h,f.symm_apply_apply]
  have step (u : V) (hu : u ≠ y) (v : V) (hv : v ≠ y) :
      e v ∈ pClosedNbhd G (e u) ↔ v ∈ pClosedNbhd G u := by
    have eq (w : V) : f (e w) = g w := f.apply_symm_apply _
    rw [← keep _ (fun q => hu (e.injective (q.trans ex.symm))) _
      (fun q => hv (e.injective (q.trans ex.symm))),eq,eq,← mem_pClosedNbhd_iso g]
  obtain ⟨a,ha,_⟩ := similar I early e ex step
  exact ⟨a.trans g,show g (a x) = z by rw [ha]; exact g.apply_symm_apply _⟩

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
lemma restore (x : V) (z : W) (f : ({x}ᶜ : Set V) ≃ ({z}ᶜ : Set W)) :
    ∃ e : V ≃ W, e x = z ∧ ∀ u : ({x}ᶜ : Set V), e u.val = (f u).val := by
  let a (v : V) := if h : v = x then z else (f ⟨v,h⟩).val
  have ax : a x = z := dif_pos rfl
  have au (u : ({x}ᶜ : Set V)) : a u.val = (f u).val := dif_neg u.property
  have h : Function.Bijective a := by
    constructor
    · intro u v he
      by_cases hu : u = x
      · subst u
        by_contra hn
        rw [ax,au ⟨v,Ne.symm hn⟩] at he
        exact (f ⟨v,Ne.symm hn⟩).property he.symm
      by_cases hv : v = x
      · subst v
        rw [ax,au ⟨u,hu⟩] at he
        exact ((f ⟨u,hu⟩).property he).elim
      rw [au ⟨u,hu⟩,au ⟨v,hv⟩] at he
      exact congrArg Subtype.val (f.injective (Subtype.ext he))
    intro w
    by_cases hw : w = z
    · exact ⟨x,ax.trans hw.symm⟩
    obtain ⟨u,hu⟩ := f.surjective ⟨w,hw⟩
    exact ⟨u.val,(au u).trans (congrArg Subtype.val hu)⟩
  exact ⟨Equiv.ofBijective a h,ax,au⟩

omit [Fintype V] [Fintype W] in
lemma add_vertex (f : G.induce ({x}ᶜ : Set V) ≃g H.induce ({z}ᶜ : Set W))
    (h : ∀ u, G.Adj x u.val ↔ H.Adj z (f u).val) : Nonempty (G ≃g H) := by
  obtain ⟨e,he,hf⟩ := restore x z f.toEquiv
  have eq (u : ({x}ᶜ : Set V)) : e u.val = (f u).val := hf u
  have he' (v : V) : H.Adj (e x) (e v) ↔ G.Adj x v := by
    by_cases hv : v = x
    · subst v; simp
    rw [he,eq ⟨v,hv⟩]
    exact (h _).symm
  refine ⟨⟨e,?_⟩⟩
  intro u v
  by_cases hu : u = x
  · subst u; exact he' v
  by_cases hv : v = x
  · subst v; rw [adj_comm,he',adj_comm]
  rw [eq ⟨u,hu⟩,eq ⟨v,hv⟩]
  exact f.map_rel_iff

end Shift
end
end HKOSNoFlanks

namespace HKOSNoFlanks
noncomputable section
open SimpleGraph Finset ReconstructionConjecture
open scoped Classical

def Tall (G : SimpleGraph (Fin n)) := pMaxDeg G + 2 = n
lemma swap_twins {V : Type} [Fintype V] [DecidableEq V] {K : SimpleGraph V} {z w : V}
    (h : pClosedNbhd K z = pClosedNbhd K w) : ∃ f : K ≃g K, f z = w := by
  have q (u : V) : pClosedNbhd K (Equiv.swap z w u) = pClosedNbhd K u := by
    by_cases e : u = z
    · rw [e,Equiv.swap_apply_left,h]
    by_cases g : u = w
    · rw [g,Equiv.swap_apply_right,h]
    rw [Equiv.swap_apply_of_ne_of_ne e g]
  have keep (u v : V) (hv : v ∈ pClosedNbhd K u) :
      Equiv.swap z w v ∈ pClosedNbhd K (Equiv.swap z w u) := by
    rw [q]
    apply closed_symm
    rw [q]
    exact closed_symm hv
  obtain ⟨f,hf⟩ := Shift.closed_auto (Equiv.swap z w) (Equiv.swap z w).injective keep
  exact ⟨f,by rw [hf,Equiv.swap_apply_left]⟩

end
end HKOSNoFlanks

/- The similarity argument can fix one vertex on which the two bijections already agree. -/
namespace HKOSNoFlanks
noncomputable section
open SimpleGraph Finset
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
namespace Shift
variable {x y : V}

variable {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} {z : W}

lemma point_fixed (w : V) (ne : w ≠ x) (I : PIntervalRep G) (early : ∀ u, I.r x ≤ I.r u)
    (g : G ≃g H) (f : V ≃ W) (hw : f w = g w) (h : f x = z)
    (keep : ∀ u, u ≠ x → ∀ v, v ≠ x →
      (f v ∈ pClosedNbhd H (f u) ↔ v ∈ pClosedNbhd G u)) :
    ∃ a : G ≃g H, a x = z ∧ a w = g w := by
  let y := g.symm z
  let e := g.toEquiv.trans f.symm
  have ex : e y = x := by
    change f.symm (g (g.symm z)) = x
    rw [g.apply_symm_apply,← h,f.symm_apply_apply]
  have step (u : V) (hu : u ≠ y) (v : V) (hv : v ≠ y) :
      e v ∈ pClosedNbhd G (e u) ↔ v ∈ pClosedNbhd G u := by
    have eq (w : V) : f (e w) = g w := f.apply_symm_apply _
    rw [← keep _ (fun q => hu (e.injective (q.trans ex.symm))) _
      (fun q => hv (e.injective (q.trans ex.symm))),eq,eq,← mem_pClosedNbhd_iso g]
  have fix : e w = w := by
    change f.symm (g w) = w
    rw [← hw,f.symm_apply_apply]
  obtain ⟨_,_,chooseFixed⟩ := similar I early e ex step
  obtain ⟨a,ha,hb⟩ := chooseFixed w ne fix
  exact ⟨a.trans g,(show g (a x) = z by rw [ha]; exact g.apply_symm_apply _),congrArg g hb⟩

end Shift
end
end HKOSNoFlanks

namespace HKOSNoFlanks
noncomputable section
open SimpleGraph Finset ReconstructionConjecture
open scoped Classical

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {I : PIntervalRep G} {J : PIntervalRep H}
  {a b x y v w : Fin n}

def Gap {V : Type} [Fintype V] [DecidableEq V] (K : SimpleGraph V) (u w : V) :=
  ∀ z ∈ pClosedNbhd K u, z ∉ pClosedNbhd K w

lemma gap_ne (g : Gap G x v) : x ≠ v :=
  fun e => g x (closed_self _ _) (e ▸ closed_self G x)

def NearTop (G : SimpleGraph (Fin n)) := pMaxDeg G + 3 = n

end
end HKOSNoFlanks

/- Neighbor degree sums detect whether a deletion was at distance at least three from a marked vertex. -/
namespace HKOSNoFlanks
noncomputable section
open SimpleGraph Finset ReconstructionConjecture
open scoped Classical

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {I : PIntervalRep G} {J : PIntervalRep H}
  {a b x y v w : Fin n}

def weight {V : Type} [Fintype V] (K : SimpleGraph V) (z : V) :=
  ∑ u ∈ K.neighborFinset z, K.degree u

lemma gap_weight (K : SimpleGraph (Fin n)) (z : away v) :
    Gap K z.val v ↔ (cardGraph K v).degree z = K.degree z.val ∧
      weight (cardGraph K v) z = weight K z.val := by
  have hd := degree_induce_compl K v z
  change (cardGraph K v).degree z = _ at hd
  by_cases h : K.Adj v z.val
  · have pos : 0 < K.degree z.val := by
      rw [← card_neighborFinset_eq_degree]
      exact card_pos.mpr ⟨v,(mem_neighborFinset _ _ _).mpr h.symm⟩
    rw [if_pos h] at hd
    exact iff_of_false (fun q => q _ (closed_self _ _) ((mem_pClosedNbhd _ _ _).mpr (.inr h)))
      (fun q => by have := q.1;omega)
  rw [if_neg h] at hd
  let A := (cardGraph K v).neighborFinset z
  have eq : weight K z.val = ∑ u ∈ A, K.degree u.val := by
    symm
    refine sum_bij (fun u _ => u.val) ?_ (fun _ _ _ _ e => Subtype.ext e) ?_ (fun _ _ => rfl)
    · exact fun u hu => (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset (cardGraph K v) z u).mp hu)
    intro u hu
    have a := (mem_neighborFinset _ _ _).mp hu
    have ne : u ≠ v := fun e => h (e ▸ a.symm)
    exact ⟨⟨u,ne⟩,(mem_neighborFinset _ _ _).mpr a,rfl⟩
  rw [and_iff_right hd,eq]
  constructor
  · intro g
    refine sum_congr rfl fun u hu => ?_
    have q := g u.val ((mem_pClosedNbhd _ _ _).mpr (.inr ((mem_neighborFinset (cardGraph K v) z u).mp hu)))
    exact (degree_induce_compl K v u).trans (if_neg (fun h' =>
      q ((mem_pClosedNbhd _ _ _).mpr (.inr h'))))
  intro e u hu hv
  have ne : u ≠ v := fun a => h (((mem_pClosedNbhd _ _ _).mp (a ▸ hu : v ∈ pClosedNbhd K z.val)).resolve_left
    (Ne.symm z.property)).symm
  have ad := ((mem_pClosedNbhd _ _ _).mp hv).resolve_left ne
  have m : (⟨u,ne⟩ : away v) ∈ A := (mem_neighborFinset _ _ _).mpr
    (((mem_pClosedNbhd _ _ _).mp hu).resolve_left (fun e => h (e ▸ ad)))
  have pos : 0 < K.degree u := by
    rw [← card_neighborFinset_eq_degree]
    exact card_pos.mpr ⟨v,(mem_neighborFinset _ _ _).mpr ad.symm⟩
  apply e.not_lt
  refine sum_lt_sum (fun i _ => (degree_induce_compl K v i).le.trans ?_) ⟨⟨u,ne⟩,m,?_⟩
  · split_ifs <;> omega
  exact lt_of_eq_of_lt ((degree_induce_compl K v ⟨u,ne⟩).trans (if_pos ad)) (by change K.degree u - 1 < K.degree u;omega)

end
end HKOSNoFlanks

namespace HKOSNoFlanks
noncomputable section
open SimpleGraph Finset ReconstructionConjecture
open scoped Classical

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {I : PIntervalRep G} {J : PIntervalRep H}
  {a b c x y v w : Fin n} {F T : Finset (Fin n)}

lemma in_patch {z : Fin n} (h : z ∈ F) : z ∈ pClosedNbhdSet G F :=
  mem_biUnion.mpr ⟨z,h,closed_self _ _⟩

def RemoteIn (G : SimpleGraph (Fin n)) (F : Finset (Fin n)) (v : Fin n) : Prop :=
  ∀ c ∈ rim G F, G.Adj v c → ∀ z ∈ F, z ≠ v → G.Adj c z

end
end HKOSNoFlanks

/- Compare a piece and its boundary on isomorphic deletion cards. -/
namespace HKOSNoFlanks
noncomputable section
open SimpleGraph Finset ReconstructionConjecture
open scoped Classical

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {I : PIntervalRep G} {J : PIntervalRep H}
  {a b c x y v w : Fin n} {F T : Finset (Fin n)}

lemma RemoteIn.covers (h : RemoteIn G F v) (hv : v ∈ F) (sz : 2 ≤ F.card) : Covered G F v := by
  intro u hu he
  have adj := ((mem_pClosedNbhd _ _ _).mp he).resolve_left
  obtain ⟨a,ha,na⟩ := exists_mem_ne sz v
  have e := hv
  have hc : u ∈ rim G F := mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨v,e,closed_symm he⟩,hu⟩
  exact ⟨a,ha,na,(mem_pClosedNbhd _ _ _).mpr
      (.inr (h _ hc (adj (fun g => hu (g ▸ e))).symm _ ha na))⟩

lemma kept_patch (h : v ∉ F ∨ Covered G F v) (u : away v) :
    u.val ∈ pClosedNbhdSet G F ↔ u ∈ pClosedNbhdSet (cardGraph G v) (rest F v) := by
  constructor
  · intro he
    obtain ⟨a,ha,hu⟩ := mem_biUnion.mp he
    have aux (z : Fin n) (hz : z ∈ F) (ne : z ≠ v) (e : z ∈ pClosedNbhd G u.val) :
        u ∈ pClosedNbhdSet (cardGraph G v) (rest F v) :=
      mem_biUnion.mpr ⟨⟨z,ne⟩,(mem_rest _).mpr hz,
        (closed_induce_iff (G := G) _ _).mpr (closed_symm e)⟩
    by_cases nu : u.val ∈ F
    · exact aux _ nu u.property (closed_self _ _)
    by_cases e : a = v
    · subst a
      obtain ⟨z,hz,ne,g⟩ := h.resolve_left (fun k => k ha) u.val nu (closed_symm hu)
      exact aux _ hz ne g
    exact aux a ha e (closed_symm hu)
  intro he
  obtain ⟨a,ha,hu⟩ := mem_biUnion.mp he
  exact mem_biUnion.mpr ⟨a.val,(mem_rest a).mp ha,(closed_induce_iff (G := G) _ _).mp hu⟩

lemma patch_map (f : cardGraph G v ≃g cardGraph H w)
    (hv : v ∉ F ∨ Covered G F v) (hw : w ∉ T ∨ Covered H T w)
    (m : ∀ z : away v, z.val ∈ F ↔ (f z).val ∈ T) (z : away v) :
    z.val ∈ pClosedNbhdSet G F ↔ (f z).val ∈ pClosedNbhdSet H T := by
  have e : (rest F v).image f = rest T w := by
    ext r
    obtain ⟨s,rfl⟩ := f.surjective r
    simp only [mem_image,f.injective.eq_iff,exists_eq_right,mem_rest,m]
  rw [kept_patch hv,kept_patch hw,mem_pClosedNbhdSet_iso f,e]

end
end HKOSNoFlanks

namespace HKOSNoFlanks
noncomputable section
open SimpleGraph Finset ReconstructionConjecture
open scoped Classical

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {I : PIntervalRep G} {J : PIntervalRep H}
  {a b c x y v w : Fin n} {F T : Finset (Fin n)}

section
variable {V : Type} [Fintype V] [DecidableEq V] {K : SimpleGraph V}
  {L : PIntervalRep K} {z : V}

lemma EndMax.either (p : EndMax K z) (L : PIntervalRep K) (hc : K.Connected) :
    RightMax L z ∨ RightMax (pReflect L) z := by
  by_cases h : ∀ b, L.l b ≤ L.r z
  · exact .inl ⟨p.1,h⟩
  push Not at h
  obtain ⟨b,hb⟩ := h
  refine .inr ⟨p.1,fun a => neg_le_neg (le_of_not_gt fun e => ?_)⟩
  have g := (opposite_iff (I := L) (z := a) hc p.1 e b).mp hb
  exact g.2 (p.2 a (fun he => e.not_ge ((mem_pClosedNbhd_overlap L _ _).mp he).1) b g.1)

end

end
end HKOSNoFlanks

/- Two vertices at an end with the same degree may be interchanged, whether adjacent or not. -/
namespace HKOSNoFlanks
noncomputable section
open SimpleGraph Finset ReconstructionConjecture
open scoped Classical

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {I : PIntervalRep G} {J : PIntervalRep H}
  {a b c x y v w : Fin n} {F T : Finset (Fin n)}

section
variable {V : Type} [Fintype V] [DecidableEq V] {K : SimpleGraph V} {L : PIntervalRep K}
  {s r : V}

def TwoLate (L : PIntervalRep K) (s r : V) : Prop :=
  ∀ z, z ≠ s → z ≠ r → L.l z ≤ L.l s ∧ L.l z ≤ L.l r

omit [Fintype V] [DecidableEq V] in
lemma TwoLate.turn (h : TwoLate L s r) : TwoLate L r s :=
  fun z a b => (h z b a).symm

lemma TwoLate.below (h : TwoLate L s r) (le : L.l s ≤ L.l r) :
    (K.neighborFinset r).erase s ⊆ (K.neighborFinset s).erase r := by
  intro z hz
  obtain ⟨ne,m⟩ := mem_erase.mp hz
  have e := (mem_neighborFinset _ _ _).mp m
  have nz := (K.ne_of_adj e).symm
  exact mem_erase.mpr ⟨nz,(mem_neighborFinset _ _ _).mpr ((L.hadj _ _).mpr
    ⟨ne.symm,le.trans ((L.hadj _ _).mp e).2.1,(h z ne nz).1.trans (L.hlr s)⟩)⟩

lemma TwoLate.interchange (h : TwoLate L s r) (d : K.degree s = K.degree r) :
    ∃ f : K ≃g K, f s = r := by
  have eq : ((K.neighborFinset s).erase r).card = ((K.neighborFinset r).erase s).card := by
    by_cases a : K.Adj s r
    · rw [card_erase_of_mem ((mem_neighborFinset _ _ _).mpr a),
        card_erase_of_mem ((mem_neighborFinset _ _ _).mpr a.symm),
        card_neighborFinset_eq_degree,card_neighborFinset_eq_degree,d]
    rw [erase_eq_of_notMem (mt (mem_neighborFinset _ _ _).mp a),
      erase_eq_of_notMem (mt (mem_neighborFinset _ _ _).mp (mt Adj.symm a)),
      card_neighborFinset_eq_degree,card_neighborFinset_eq_degree,d]
  have e : (K.neighborFinset s).erase r = (K.neighborFinset r).erase s := by
    rcases le_total (L.l s) (L.l r) with l|l
    · exact (eq_of_subset_of_card_le (h.below l) eq.le).symm
    exact eq_of_subset_of_card_le (h.turn.below l) eq.ge
  have step (z : V) (ns : z ≠ s) (nr : z ≠ r) : K.Adj s z ↔ K.Adj r z := by
    have k := Finset.ext_iff.mp e z
    rwa [mem_erase,mem_erase,and_iff_right nr,and_iff_right ns,mem_neighborFinset,mem_neighborFinset] at k
  have aux (z : V) : K.Adj r (Equiv.swap s r z) ↔ K.Adj s z := by
    by_cases hs : z = s
    · simp [hs]
    by_cases hr : z = r
    · rw [hr,Equiv.swap_apply_right,adj_comm]
    rw [Equiv.swap_apply_of_ne_of_ne hs hr,step z hs hr]
  have both (z : V) : K.Adj s (Equiv.swap s r z) ↔ K.Adj r z := by
    simpa using (aux (Equiv.swap s r z)).symm
  have one (a z : V) (ha : a ≠ s) (hb : a ≠ r) :
      K.Adj a (Equiv.swap s r z) ↔ K.Adj a z := by
    rw [adj_comm,adj_comm (u := a) (v := z)]
    by_cases hs : z = s
    · rw [hs,Equiv.swap_apply_left,step a ha hb]
    by_cases hr : z = r
    · rw [hr,Equiv.swap_apply_right,step a ha hb]
    rw [Equiv.swap_apply_of_ne_of_ne hs hr]
  refine ⟨⟨Equiv.swap s r,?_⟩,Equiv.swap_apply_left _ _⟩
  intro a z
  by_cases hs : a = s
  · rw [hs,Equiv.swap_apply_left,aux]
  by_cases hr : a = r
  · rw [hr,Equiv.swap_apply_right,both]
  rw [Equiv.swap_apply_of_ne_of_ne hs hr,one a z hs hr]

end

end
end HKOSNoFlanks

namespace HKOSNoFlanks
noncomputable section
open SimpleGraph ReconstructionConjecture Finset
open scoped Classical

lemma lem_flanks_nonempty_of_hyp {n : ℕ} (hn : 4 ≤ n) {G H : SimpleGraph (Fin n)}
    (IG : PIntervalRep G) (hIG : PIsTidy IG)
    (IH : PIntervalRep H) (hIH : PIsTidy IH)
    (hconnG : G.Connected) (hconnH : H.Connected)
    (hdeg3 : 3 ≤ pMaxDeg G)
    (hF1G : (pF1 IG).Nonempty)
    (hF2G : (pF2 IG).Nonempty)
    (σ : Fin n ≃ Fin n)
    (cards : ∀ v : Fin n, Nonempty (G.induce ({v}ᶜ : Set (Fin n)) ≃g H.induce ({σ v}ᶜ : Set (Fin n)))) :
    (pFlankVerts H).Nonempty := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hdeg := kelly_degrees_eq (by omega) G H σ cards
  have hnbdeg := kelly_nbhd_deg_count_eq (by omega) G H σ cards
  have hmax_eq : pMaxDeg G = pMaxDeg H := by
    apply le_antisymm
    · obtain ⟨s, hs⟩ := pVmax_nonempty G
      have hds : G.degree s = pMaxDeg G := (Finset.mem_filter.mp hs).2
      rw [← hds, hdeg s]; exact degree_le_pMaxDeg H (σ s)
    · obtain ⟨s, hs⟩ := pVmax_nonempty H
      have hds : H.degree s = pMaxDeg H := (Finset.mem_filter.mp hs).2
      have := hdeg (σ.symm s); rw [σ.apply_symm_apply] at this
      rw [← hds, ← this]; exact degree_le_pMaxDeg G (σ.symm s)
  -- Membership in N[Vmax] is preserved by σ!
  have hNV_iff : ∀ v : Fin n, v ∈ pClosedNbhdSet G (pVmax G) ↔ σ v ∈ pClosedNbhdSet H (pVmax H) := by
    intro v
    have hG : v ∈ pClosedNbhdSet G (pVmax G) ↔
        G.degree v = pMaxDeg G ∨ 0 < ((G.neighborFinset v).filter (fun u => G.degree u = pMaxDeg G)).card := by
      rw [mem_pClosedNbhdSet, Finset.card_pos]
      constructor
      · rintro ⟨s, hs, rfl | hsv⟩
        · left; exact (Finset.mem_filter.mp hs).2
        · right; exact ⟨s, Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hsv.symm,
            (Finset.mem_filter.mp hs).2⟩⟩
      · rintro (hd | ⟨s, hs⟩)
        · exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hd⟩, Or.inl rfl⟩
        · obtain ⟨hvs, hds⟩ := Finset.mem_filter.mp hs
          exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hds⟩,
            Or.inr ((SimpleGraph.mem_neighborFinset _ _ _).mp hvs).symm⟩
    have hH : σ v ∈ pClosedNbhdSet H (pVmax H) ↔
        H.degree (σ v) = pMaxDeg H ∨ 0 < ((H.neighborFinset (σ v)).filter (fun u => H.degree u = pMaxDeg H)).card := by
      rw [mem_pClosedNbhdSet, Finset.card_pos]
      constructor
      · rintro ⟨s, hs, heq | hsv⟩
        · left; rw [heq]; exact (Finset.mem_filter.mp hs).2
        · right; exact ⟨s, Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hsv.symm,
            (Finset.mem_filter.mp hs).2⟩⟩
      · rintro (hd | ⟨s, hs⟩)
        · exact ⟨σ v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩, Or.inl rfl⟩
        · obtain ⟨hvs, hds⟩ := Finset.mem_filter.mp hs
          exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hds⟩,
            Or.inr ((SimpleGraph.mem_neighborFinset _ _ _).mp hvs).symm⟩
    rw [hG, hH, ← hdeg v, ← hmax_eq, hnbdeg v (pMaxDeg G)]
  -- f1 ∈ F1(G) ⇒ f1 ∉ N[Vmax G] ⇒ σ f1 ∉ N[Vmax H]
  obtain ⟨f1, hf1⟩ := hF1G
  obtain ⟨f2, hf2⟩ := hF2G
  have hflG := pBulk_flanks_of_tidy IG hIG hconnG
  have hf1F : f1 ∈ pFlankVerts G := hflG.1.symm ▸ Finset.mem_union_left _ hf1
  have hf2F : f2 ∈ pFlankVerts G := hflG.1.symm ▸ Finset.mem_union_right _ hf2
  have hf1_notNV : f1 ∉ pClosedNbhdSet G (pVmax G) := by
    intro h; exact (Finset.mem_sdiff.mp hf1F).2
      (Finset.biUnion_subset_biUnion_of_subset_left _
        (Finset.Subset.trans (subset_pCoat G _) (pCoat_subset_pSpan G _)) h)
  have hsf1_notNV : σ f1 ∉ pClosedNbhdSet H (pVmax H) := (hNV_iff f1).not.mp hf1_notNV
  -- Compare connectedness of G[Vmax G] and H[Vmax H] using card at f1!
  have hVconn_iff : (G.induce (pVmax G : Set (Fin n))).Connected ↔
                    (H.induce (pVmax H : Set (Fin n))).Connected := by
    rcases cards f1 with ⟨φ⟩
    have hVmax_lift : ∀ (K : SimpleGraph (Fin n)) (v0 : Fin n),
        v0 ∉ pClosedNbhdSet K (pVmax K) →
        Nonempty (K.induce (pVmax K : Set (Fin n)) ≃g
          (K.induce ({v0}ᶜ : Set (Fin n))).induce (pVmax (K.induce ({v0}ᶜ : Set (Fin n))) : Set ({v0}ᶜ : Set (Fin n)))) := by
      intro K v0 hv0
      have hv0V : ∀ s ∈ pVmax K, s ≠ v0 ∧ ¬ K.Adj v0 s := by
        intro s hs
        have hns : v0 ∉ pClosedNbhd K s := fun h => hv0 (Finset.mem_biUnion.mpr ⟨s, hs, h⟩)
        rw [mem_pClosedNbhd] at hns; push Not at hns
        exact ⟨hns.1.symm, fun h => hns.2 h.symm⟩
      let Kv := K.induce ({v0}ᶜ : Set (Fin n))
      have hmaxK : pMaxDeg Kv = pMaxDeg K := by
        apply le_antisymm
        · have hne : (Finset.univ : Finset ({v0}ᶜ : Set (Fin n))).Nonempty := by
            obtain ⟨s, hs⟩ := pVmax_nonempty K; exact ⟨⟨s, (hv0V s hs).1⟩, Finset.mem_univ _⟩
          conv_lhs => simp only [pMaxDeg, dif_pos hne]
          rw [Finset.max'_le_iff]
          intro d hd; obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hd
          have hle := degree_le_pMaxDeg K x.1
          dsimp only [Kv]; rw [degree_induce_compl]; split_ifs <;> omega
        · obtain ⟨s, hs⟩ := pVmax_nonempty K
          have hds : Kv.degree ⟨s, (hv0V s hs).1⟩ = pMaxDeg K := by
            dsimp only [Kv]; rw [degree_induce_compl]; dsimp only
            rw [if_neg (hv0V s hs).2]; exact (Finset.mem_filter.mp hs).2
          rw [← hds]; exact degree_le_pMaxDeg Kv _
      have hiff : ∀ x : ({v0}ᶜ : Set (Fin n)), x ∈ pVmax Kv ↔ x.1 ∈ pVmax K := by
        intro x; simp only [pVmax, Finset.mem_filter, Finset.mem_univ, true_and, hmaxK]
        dsimp only [Kv]; rw [degree_induce_compl]
        constructor
        · intro h; have hle := degree_le_pMaxDeg K x.1; split_ifs at h <;> omega
        · intro h; rw [if_neg (hv0V x.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)).2]; exact h
      refine ⟨{
        toFun := fun x => ⟨⟨x.1, (hv0V x.1 x.2).1⟩, (hiff _).mpr x.2⟩
        invFun := fun y => ⟨y.1.1, (hiff y.1).mp y.2⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => Subtype.ext (Subtype.ext rfl)
        map_rel_iff' := fun {_ _} => Iff.rfl }⟩
    obtain ⟨eG⟩ := hVmax_lift G f1 hf1_notNV
    obtain ⟨eH⟩ := hVmax_lift H (σ f1) hsf1_notNV
    let eMid : (G.induce ({f1}ᶜ : Set (Fin n))).induce (pVmax (G.induce ({f1}ᶜ : Set (Fin n))) : Set _) ≃g
               (H.induce ({σ f1}ᶜ : Set (Fin n))).induce (pVmax (H.induce ({σ f1}ᶜ : Set (Fin n))) : Set _) :=
      { toFun := fun x => ⟨φ x.1, (mem_pVmax_iso φ x.1).mp x.2⟩
        invFun := fun y => ⟨φ.symm y.1, (mem_pVmax_iso φ (φ.symm y.1)).mpr (by rw [φ.apply_symm_apply]; exact y.2)⟩
        left_inv := fun x => Subtype.ext (φ.symm_apply_apply x.1)
        right_inv := fun y => Subtype.ext (φ.apply_symm_apply y.1)
        map_rel_iff' := fun {x y} => φ.map_rel_iff }
    let eFull := (eG.trans eMid).trans eH.symm
    have hneH : Nonempty (pVmax H : Set (Fin n)) := by obtain ⟨s, hs⟩ := pVmax_nonempty H; exact ⟨⟨s, hs⟩⟩
    have hneG : Nonempty (pVmax G : Set (Fin n)) := by obtain ⟨s, hs⟩ := pVmax_nonempty G; exact ⟨⟨s, hs⟩⟩
    refine ⟨fun hc => { preconnected := fun a b => ?_, nonempty := hneH }, fun hc => { preconnected := fun a b => ?_, nonempty := hneG }⟩
    · obtain ⟨p⟩ := hc (eFull.symm a) (eFull.symm b)
      have := p.map ({ toFun := eFull, map_rel' := fun h => eFull.map_rel_iff.mpr h } :
        G.induce (pVmax G : Set (Fin n)) →g H.induce (pVmax H : Set (Fin n)))
      simpa using this.reachable
    · obtain ⟨p⟩ := hc (eFull a) (eFull b)
      have := p.map ({ toFun := eFull.symm, map_rel' := fun h => eFull.symm.map_rel_iff.mpr h } :
        H.induce (pVmax H : Set (Fin n)) →g G.induce (pVmax G : Set (Fin n)))
      simpa using this.reachable
  by_cases hVconn : (G.induce (pVmax G : Set (Fin n))).Connected
  · have hVconnH := hVconn_iff.mp hVconn
    have hEq := lem_connected_vmaxdeg_i IH hVconnH
    exact ⟨σ f1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hEq ▸ hsf1_notNV⟩⟩
  · -- G[Vmax G] is NOT connected! Find v0 ∈ V(G) such that:
    -- (1) (G - v0) is connected, (2) pMaxDeg (G - v0) = pMaxDeg G,
    -- (3) every s ∈ pVmax (G - v0) has two non-equivalent vertices outside N[s] in G - v0!
    have hVneG := pVmax_nonempty G
    obtain ⟨u1, hu1V, hu1_min⟩ := Finset.exists_min_image (pVmax G) IG.l hVneG
    obtain ⟨u2, hu2V, hu2_max⟩ := Finset.exists_max_image (pVmax G) IG.r hVneG
    have hu12_na : ¬ G.Adj u1 u2 ∧ u1 ≠ u2 := by
      have hbad : G.Adj u1 u2 ∨ u1 = u2 → (G.induce (pVmax G : Set (Fin n))).Connected := by
        intro h
        have hreach : ∀ s : (pVmax G : Set (Fin n)),
            (G.induce (pVmax G : Set (Fin n))).Reachable ⟨u1, hu1V⟩ s := by
          intro ⟨s, hs⟩
          by_cases hs1 : s = u1
          · subst hs1; exact SimpleGraph.Reachable.refl _
          by_cases hs2 : s = u2
          · subst hs2
            rcases h with hadj | heq
            · exact SimpleGraph.Adj.reachable hadj
            · subst heq; exact SimpleGraph.Reachable.refl _
          have hls := hu1_min s hs
          have hrs := hu2_max s hs
          by_cases h1 : IG.l s ≤ IG.r u1
          · exact SimpleGraph.Adj.reachable (show G.Adj u1 s from (IG.hadj u1 s).mpr ⟨Ne.symm hs1, by linarith [IG.hlr s], h1⟩)
          · push Not at h1
            rcases h with hadj | heq
            · have hov := (IG.hadj u1 u2).mp hadj
              have hadj2 : G.Adj u2 s := (IG.hadj u2 s).mpr ⟨Ne.symm hs2, by linarith [IG.hlr s], by linarith [IG.hlr s, hrs]⟩
              exact (SimpleGraph.Adj.reachable (show (G.induce (pVmax G : Set (Fin n))).Adj ⟨u1, hu1V⟩ ⟨u2, hu2V⟩ from hadj)).trans
                (SimpleGraph.Adj.reachable (show (G.induce (pVmax G : Set (Fin n))).Adj ⟨u2, hu2V⟩ ⟨s, hs⟩ from hadj2))
            · subst heq; linarith [IG.hlr s]
        exact { preconnected := fun a b => (hreach a).symm.trans (hreach b), nonempty := ⟨⟨u1, hu1V⟩⟩ }
      constructor
      · intro h; exact hVconn (hbad (Or.inl h))
      · intro h; exact hVconn (hbad (Or.inr h))
    have hu1_lt_u2 : IG.r u1 < IG.l u2 := by
      have hna := hu12_na.1
      rw [IG.hadj] at hna; push Not at hna
      have h1 : IG.l u1 ≤ IG.r u2 := le_trans (hu1_min u2 hu2V) (IG.hlr u2)
      exact hna hu12_na.2 h1
    -- Pick yL, yR in N_G(u2) minimizing l and maximizing r!
    have hNu2_ne : (G.neighborFinset u2).Nonempty := by
      have hpos : 0 < (G.neighborFinset u2).card := by
        rw [SimpleGraph.card_neighborFinset_eq_degree, (Finset.mem_filter.mp hu2V).2]; omega
      exact Finset.card_pos.mp hpos
    obtain ⟨yL, hyL, hyL_min⟩ := Finset.exists_min_image (G.neighborFinset u2) IG.l hNu2_ne
    obtain ⟨yR, hyR, hyR_max⟩ := Finset.exists_max_image (G.neighborFinset u2) IG.r hNu2_ne
    -- Show IG.l yL < IG.l u2 (via path from u2 to u1) and IG.r u2 < IG.r yR (via path from u2 to f2)
    have hyL_lt : IG.l yL < IG.l u2 := by
      obtain ⟨p⟩ := hconnG u2 u1
      have hex : ∀ (a b : Fin n) (q : G.Walk a b), IG.l u2 ≤ IG.l a → IG.r b < IG.l u2 →
          ∃ x y : Fin n, G.Adj x y ∧ IG.l u2 ≤ IG.l x ∧ IG.l y < IG.l u2 := by
        intro a b q; induction q with
        | @nil u => intro h1 h2; linarith [IG.hlr u]
        | @cons x y _ hxy q' ih =>
          intro hx hb
          by_cases hy : IG.l y < IG.l u2
          · exact ⟨x, y, hxy, hx, hy⟩
          · push Not at hy; exact ih hy hb
      obtain ⟨x, y, hxy, hx, hy⟩ := hex u2 u1 p le_rfl (by linarith [IG.hlr u1])
      -- Look at the first vertex on p with IG.l < IG.l u2: actually easier, pick ANY neighbor of u2?
      -- Wait: x might not be u2, but if x has IG.l u2 <= IG.l x and G.Adj x y with IG.l y < IG.l u2:
      -- then IG.l y < IG.l u2 <= IG.l x <= IG.r y -> so y IS ADJACENT TO u2 (since IG.l y < IG.l u2 <= IG.r y and IG.l u2 <= IG.r u2)!
      have hy_adj_u2 : G.Adj u2 y := by
        have hov := (IG.hadj x y).mp hxy
        rw [IG.hadj]
        exact ⟨fun h => by subst h; linarith, by linarith, by linarith [IG.hlr u2]⟩
      have hmin := hyL_min y ((SimpleGraph.mem_neighborFinset _ _ _).mpr hy_adj_u2)
      linarith
    have hyR_gt : IG.r u2 < IG.r yR := by
      obtain ⟨p⟩ := hconnG u2 f2
      have hex : ∀ (a b : Fin n) (q : G.Walk a b), IG.r a ≤ IG.r u2 → IG.r u2 < IG.l b →
          ∃ x y : Fin n, G.Adj x y ∧ IG.r x ≤ IG.r u2 ∧ IG.r u2 < IG.r y := by
        intro a b q; induction q with
        | @nil u => intro h1 h2; linarith [IG.hlr u]
        | @cons x y _ hxy q' ih =>
          intro hx hb
          by_cases hy : IG.r u2 < IG.r y
          · exact ⟨x, y, hxy, hx, hy⟩
          · push Not at hy; exact ih hy hb
      have hf2_gt : IG.r u2 < IG.l f2 := (mem_pF2 IG f2).mp hf2 u2 hu2V
      obtain ⟨x, y, hxy, hx, hy⟩ := hex u2 f2 p le_rfl hf2_gt
      have hy_adj_u2 : G.Adj u2 y := by
        have hov := (IG.hadj x y).mp hxy
        rw [IG.hadj]
        exact ⟨fun h => by subst h; linarith, by linarith [IG.hlr u2], by linarith⟩
      have hmax := hyR_max y ((SimpleGraph.mem_neighborFinset _ _ _).mpr hy_adj_u2)
      linarith
    have hyLR_ne : yL ≠ yR := by
      intro heq; subst heq
      -- yL has IG.l yL < IG.l u2 <= IG.r u2 < IG.r yL, AND yL has a neighbor with l > r u2 (since f2 > r u2)!
      obtain ⟨p⟩ := hconnG u2 f2
      have hex2 : ∀ (a b : Fin n) (q : G.Walk a b), IG.l a ≤ IG.r u2 → IG.r u2 < IG.l b →
          ∃ x y : Fin n, G.Adj x y ∧ IG.l x ≤ IG.r u2 ∧ IG.r u2 < IG.l y := by
        intro a b q; induction q with
        | nil => intro h1 h2; linarith
        | @cons x y _ hxy q' ih =>
          intro hx hb
          by_cases hy : IG.r u2 < IG.l y
          · exact ⟨x, y, hxy, hx, hy⟩
          · push Not at hy; exact ih hy hb
      obtain ⟨x, z, hxz, hx, hz⟩ := hex2 u2 f2 p (IG.hlr u2) ((mem_pF2 IG f2).mp hf2 u2 hu2V)
      have hxz' := (IG.hadj x z).mp hxz
      -- x overlaps u2 (IG.l x <= IG.r u2 < IG.l z <= IG.r x), so x = u2 or G.Adj u2 x -> IG.r x <= IG.r yL!
      have hrx_le : IG.r x ≤ IG.r yL := by
        by_cases hxu : x = u2
        · subst hxu; linarith
        · have hadj : G.Adj u2 x := (IG.hadj u2 x).mpr ⟨Ne.symm hxu, by linarith [IG.hlr u2], hx⟩
          exact hyR_max x ((SimpleGraph.mem_neighborFinset _ _ _).mpr hadj)
      have hz_adj_yL : G.Adj yL z := (IG.hadj yL z).mpr ⟨fun h => by subst h; linarith [IG.hlr u2],
        by linarith [IG.hlr z, IG.hlr u2], by linarith⟩
      have hsub : insert z (insert u2 ((G.neighborFinset u2).erase yL)) ⊆ G.neighborFinset yL := by
        intro t ht; rw [SimpleGraph.mem_neighborFinset]
        simp only [Finset.mem_insert, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at ht
        rcases ht with rfl | rfl | ⟨htne, hu2t⟩
        · exact hz_adj_yL
        · exact ((SimpleGraph.mem_neighborFinset _ _ _).mp hyL).symm
        · have hov := (IG.hadj u2 t).mp hu2t
          rw [IG.hadj]; exact ⟨htne.symm, by linarith, by linarith⟩
      have hz_not : z ∉ insert u2 ((G.neighborFinset u2).erase yL) := by
        simp only [Finset.mem_insert, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
        push Not; refine ⟨fun h => by subst z; linarith [IG.hlr u2], fun _ h => ?_⟩
        have := (IG.hadj u2 z).mp h; linarith
      have hu2_not : u2 ∉ (G.neighborFinset u2).erase yL := by
        simp [SimpleGraph.mem_neighborFinset]
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hz_not, Finset.card_insert_of_notMem hu2_not,
        Finset.card_erase_of_mem hyL, SimpleGraph.card_neighborFinset_eq_degree,
        SimpleGraph.card_neighborFinset_eq_degree] at hcard
      have hdu2 : G.degree u2 = pMaxDeg G := (Finset.mem_filter.mp hu2V).2
      have hmax := degree_le_pMaxDeg G yL
      omega
    -- Pick v0 ∈ N(u2) \ {yL, yR} NOT adjacent to u1!
    have hex_v0 : ∃ v0 ∈ G.neighborFinset u2, v0 ≠ yL ∧ v0 ≠ yR ∧ ¬ G.Adj v0 u1 := by
      by_contra hall; push Not at hall
      -- Every x ∈ N(u2) \ {yR} is adjacent to u1!
      have hyL_adj_u1 : G.Adj yL u1 := by
        have hrem_pos : 0 < (((G.neighborFinset u2).erase yL).erase yR).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hyLR_ne.symm, hyR⟩),
            Finset.card_erase_of_mem hyL, SimpleGraph.card_neighborFinset_eq_degree,
            (Finset.mem_filter.mp hu2V).2]
          omega
        obtain ⟨v, hv⟩ := Finset.card_pos.mp hrem_pos
        have hvR : v ≠ yR := (Finset.mem_erase.mp hv).1
        have hvL : v ≠ yL := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
        have hvN : v ∈ G.neighborFinset u2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).2
        have hvu1 := hall v hvN hvL hvR
        have hvu1' := (IG.hadj v u1).mp hvu1
        have hmin := hyL_min v hvN
        have hyL_u2 := (IG.hadj u2 yL).mp ((SimpleGraph.mem_neighborFinset _ _ _).mp hyL)
        rw [IG.hadj]
        exact ⟨fun h => by subst h; exact hu12_na.1 ((SimpleGraph.mem_neighborFinset _ _ _).mp hyL).symm,
          by linarith [hvu1'.2.1], by linarith [IG.hlr u1]⟩
      -- Every x ∈ N(u2) \ {yL, yR} is adj to yL (all contain [r u1, l u2]!), plus u1 and u2 ⇒ deg(yL) >= Δ!
      have hsub : insert u1 (insert u2 (((G.neighborFinset u2).erase yL).erase yR)) ⊆ G.neighborFinset yL := by
        intro t ht; rw [SimpleGraph.mem_neighborFinset]
        simp only [Finset.mem_insert, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at ht
        rcases ht with rfl | rfl | ⟨htR, htL, hu2t⟩
        · exact hyL_adj_u1
        · exact ((SimpleGraph.mem_neighborFinset _ _ _).mp hyL).symm
        · have htu1 := (IG.hadj t u1).mp (hall t ((SimpleGraph.mem_neighborFinset _ _ _).mpr hu2t) htL htR)
          have htu2 := (IG.hadj u2 t).mp hu2t
          have hyLu1 := (IG.hadj yL u1).mp hyL_adj_u1
          have hyLu2 := (IG.hadj u2 yL).mp ((SimpleGraph.mem_neighborFinset _ _ _).mp hyL)
          rw [IG.hadj]; exact ⟨htL.symm, by linarith, by linarith⟩
      have hu1_not : u1 ∉ insert u2 (((G.neighborFinset u2).erase yL).erase yR) := by
        simp only [Finset.mem_insert, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
        push Not; exact ⟨hu12_na.2, fun _ _ h => hu12_na.1 h.symm⟩
      have hu2_not : u2 ∉ ((G.neighborFinset u2).erase yL).erase yR := by
        simp [SimpleGraph.mem_neighborFinset]
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hu1_not, Finset.card_insert_of_notMem hu2_not,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hyLR_ne.symm, hyR⟩),
        Finset.card_erase_of_mem hyL, SimpleGraph.card_neighborFinset_eq_degree,
        SimpleGraph.card_neighborFinset_eq_degree, (Finset.mem_filter.mp hu2V).2] at hcard
      have hyLV : yL ∈ pVmax G := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        le_antisymm (degree_le_pMaxDeg G yL) (by omega)⟩
      -- Now u1 - yL - u2 covers [l u1, r u2], so G[pVmax G] is connected! Contradiction!
      apply hVconn
      have hyLu1 := (IG.hadj yL u1).mp hyL_adj_u1
      have hyLu2 := (IG.hadj u2 yL).mp ((SimpleGraph.mem_neighborFinset _ _ _).mp hyL)
      have hreach : ∀ s : (pVmax G : Set (Fin n)),
          (G.induce (pVmax G : Set (Fin n))).Reachable ⟨u1, hu1V⟩ s := by
        intro ⟨s, hs⟩
        by_cases hsu1 : s = u1
        · subst hsu1; exact SimpleGraph.Reachable.refl _
        by_cases hsyL : s = yL
        · subst hsyL; exact SimpleGraph.Adj.reachable hyL_adj_u1.symm
        by_cases hsu2 : s = u2
        · subst s
          exact (SimpleGraph.Adj.reachable (show (G.induce (pVmax G : Set (Fin n))).Adj ⟨u1, hu1V⟩ ⟨yL, hyLV⟩ from hyL_adj_u1.symm)).trans
            (SimpleGraph.Adj.reachable (show (G.induce (pVmax G : Set (Fin n))).Adj ⟨yL, hyLV⟩ ⟨u2, hu2V⟩ from ((SimpleGraph.mem_neighborFinset _ _ _).mp hyL).symm))
        have hls := hu1_min s hs; have hrs := hu2_max s hs
        by_cases h1 : IG.l s ≤ IG.r u1
        · exact SimpleGraph.Adj.reachable (show G.Adj u1 s from
            (IG.hadj u1 s).mpr ⟨Ne.symm hsu1, by linarith [IG.hlr s], h1⟩)
        · push Not at h1
          by_cases h2 : IG.l s ≤ IG.l u2
          · have hadj : G.Adj yL s := (IG.hadj yL s).mpr ⟨Ne.symm hsyL, by linarith [IG.hlr s], by linarith⟩
            exact (SimpleGraph.Adj.reachable (show (G.induce (pVmax G : Set (Fin n))).Adj ⟨u1, hu1V⟩ ⟨yL, hyLV⟩ from hyL_adj_u1.symm)).trans
              (SimpleGraph.Adj.reachable (show (G.induce (pVmax G : Set (Fin n))).Adj ⟨yL, hyLV⟩ ⟨s, hs⟩ from hadj))
          · push Not at h2
            have hadj : G.Adj u2 s := (IG.hadj u2 s).mpr ⟨Ne.symm hsu2, by linarith [IG.hlr s], by linarith [IG.hlr s, hrs]⟩
            exact ((SimpleGraph.Adj.reachable (show (G.induce (pVmax G : Set (Fin n))).Adj ⟨u1, hu1V⟩ ⟨yL, hyLV⟩ from hyL_adj_u1.symm)).trans
              (SimpleGraph.Adj.reachable (show (G.induce (pVmax G : Set (Fin n))).Adj ⟨yL, hyLV⟩ ⟨u2, hu2V⟩ from ((SimpleGraph.mem_neighborFinset _ _ _).mp hyL).symm))).trans
              (SimpleGraph.Adj.reachable (show (G.induce (pVmax G : Set (Fin n))).Adj ⟨u2, hu2V⟩ ⟨s, hs⟩ from hadj))
      exact { preconnected := fun a b => (hreach a).symm.trans (hreach b), nonempty := ⟨⟨u1, hu1V⟩⟩ }
    obtain ⟨v0, hv0N, hv0L, hv0R, hv0_na_u1⟩ := hex_v0
    have hv0_ne_u2 : v0 ≠ u2 := (G.ne_of_adj ((SimpleGraph.mem_neighborFinset _ _ _).mp hv0N)).symm
    have hv0_ne_u1 : v0 ≠ u1 := fun h => by
      subst h; exact hu12_na.1 ((SimpleGraph.mem_neighborFinset _ _ _).mp hv0N).symm
    -- (1) G - v0 is connected because I_{v0} ⊆ I_{yL} ∪ I_{u2} ∪ I_{yR} and yL - u2 - yR is connected in G - v0!
    have hconnGv : (G.induce ({v0}ᶜ : Set (Fin n))).Connected := by
      have hv0_l : IG.l yL ≤ IG.l v0 := hyL_min v0 hv0N
      have hv0_r : IG.r v0 ≤ IG.r yR := hyR_max v0 hv0N
      have hyL_u2 : G.Adj yL u2 := ((SimpleGraph.mem_neighborFinset _ _ _).mp hyL).symm
      have hu2_yR : G.Adj u2 yR := (SimpleGraph.mem_neighborFinset _ _ _).mp hyR
      have hyL_ne : yL ≠ v0 := hv0L.symm
      have hu2_ne : u2 ≠ v0 := hv0_ne_u2.symm
      have hyR_ne : yR ≠ v0 := hv0R.symm
      have hbridge : ∀ x : ({v0}ᶜ : Set (Fin n)), G.Adj v0 x.1 →
          (G.induce ({v0}ᶜ : Set (Fin n))).Reachable x ⟨u2, hu2_ne⟩ := by
        intro x hxv
        have hxv' := (IG.hadj v0 x.1).mp hxv
        by_cases hx_u2 : x.1 = u2
        · have : x = ⟨u2, hu2_ne⟩ := Subtype.ext hx_u2; rw [this]
        by_cases hx_yL : x.1 = yL
        · have : x = ⟨yL, hyL_ne⟩ := Subtype.ext hx_yL; rw [this]; exact SimpleGraph.Adj.reachable hyL_u2
        by_cases hx_yR : x.1 = yR
        · have : x = ⟨yR, hyR_ne⟩ := Subtype.ext hx_yR; rw [this]; exact SimpleGraph.Adj.reachable hu2_yR.symm
        by_cases h1 : IG.r x.1 < IG.l u2
        · -- x overlaps v0, and r x < l u2, and l yL <= l v0 <= r x < l u2 <= r yL ⇒ x adj yL!
          have hxyL : G.Adj x.1 yL := (IG.hadj x.1 yL).mpr ⟨hx_yL, by linarith [IG.hlr x.1, (IG.hadj yL u2).mp hyL_u2 |>.2.2], by linarith⟩
          exact (SimpleGraph.Adj.reachable (show (G.induce ({v0}ᶜ : Set (Fin n))).Adj x ⟨yL, hyL_ne⟩ from hxyL)).trans
            (SimpleGraph.Adj.reachable (show (G.induce ({v0}ᶜ : Set (Fin n))).Adj ⟨yL, hyL_ne⟩ ⟨u2, hu2_ne⟩ from hyL_u2))
        · push Not at h1
          by_cases h2 : IG.l x.1 ≤ IG.r u2
          · exact SimpleGraph.Adj.reachable ((IG.hadj x.1 u2).mpr ⟨hx_u2, h2, h1⟩)
          · push Not at h2
            -- r u2 < l x <= r v0 <= r yR and l yR <= r u2 < l x <= r x ⇒ x adj yR!
            have hxyR : G.Adj x.1 yR := (IG.hadj x.1 yR).mpr ⟨hx_yR, by linarith, by linarith [(IG.hadj u2 yR).mp hu2_yR |>.2.2, IG.hlr x.1]⟩
            exact (SimpleGraph.Adj.reachable (show (G.induce ({v0}ᶜ : Set (Fin n))).Adj x ⟨yR, hyR_ne⟩ from hxyR)).trans
              (SimpleGraph.Adj.reachable (show (G.induce ({v0}ᶜ : Set (Fin n))).Adj ⟨yR, hyR_ne⟩ ⟨u2, hu2_ne⟩ from hu2_yR.symm))
      have hreach : ∀ a b : ({v0}ᶜ : Set (Fin n)), (G.induce ({v0}ᶜ : Set (Fin n))).Reachable a b := by
        intro a b
        obtain ⟨p, hp⟩ := hconnG.exists_walk_length_eq_dist a.1 b.1
        have hpath := p.isPath_of_length_eq_dist hp
        suffices ∀ (k : ℕ) (x y : Fin n) (hx : x ≠ v0) (hy : y ≠ v0) (q : G.Walk x y),
            q.IsPath → q.length ≤ k → (G.induce ({v0}ᶜ : Set (Fin n))).Reachable ⟨x, hx⟩ ⟨y, hy⟩ by
          exact this p.length a.1 b.1 a.2 b.2 p hpath le_rfl
        intro k; induction k with
        | zero => intro x y hx hy q _ h0; cases q with | nil => exact SimpleGraph.Reachable.refl _ | cons _ _ => simp at h0
        | succ k ih =>
          intro x y hx hy q hq hle; cases q with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons _ u _ hxu q1 =>
            by_cases huv : u = v0
            · subst u
              cases q1 with
              | nil => exact (hy rfl).elim
              | @cons _ w _ hvw q2 =>
                have hwv : w ≠ v0 := (G.ne_of_adj hvw).symm
                exact ((hbridge ⟨x, hx⟩ hxu.symm).trans (hbridge ⟨w, hwv⟩ hvw).symm).trans
                  (ih w y hwv hy q2 hq.of_cons.of_cons (by simp at hle; omega))
            · exact (SimpleGraph.Adj.reachable (show (G.induce ({v0}ᶜ : Set (Fin n))).Adj ⟨x, hx⟩ ⟨u, huv⟩ from hxu)).trans
                (ih u y huv hy q1 hq.of_cons (by simp at hle; omega))
      exact { preconnected := hreach, nonempty := ⟨⟨u2, hu2_ne⟩⟩ }
    -- (2) pMaxDeg (G - v0) = pMaxDeg G (since u1 is not adj to v0!)
    have hmaxGv : pMaxDeg (G.induce ({v0}ᶜ : Set (Fin n))) = pMaxDeg G := by
      apply le_antisymm
      · have hne : (Finset.univ : Finset ({v0}ᶜ : Set (Fin n))).Nonempty := ⟨⟨u1, hv0_ne_u1.symm⟩, Finset.mem_univ _⟩
        conv_lhs => simp only [pMaxDeg, dif_pos hne]
        rw [Finset.max'_le_iff]
        intro d hd; obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hd
        have hle := degree_le_pMaxDeg G x.1
        rw [degree_induce_compl]; split_ifs <;> omega
      · have hd1 : (G.induce ({v0}ᶜ : Set (Fin n))).degree ⟨u1, hv0_ne_u1.symm⟩ = pMaxDeg G := by
          rw [degree_induce_compl]; dsimp only; rw [if_neg hv0_na_u1]; exact (Finset.mem_filter.mp hu1V).2
        rw [← hd1]; exact degree_le_pMaxDeg _ _
    -- (3) Every s ∈ pVmax (G - v0) has two non-equivalent vertices (f1 and f2!) outside N[s]!
    have hv0_ne_f1 : f1 ≠ v0 := by
      intro h; subst h
      exact hf1_notNV (Finset.mem_biUnion.mpr ⟨u2, hu2V, (mem_pClosedNbhd G u2 f1).mpr (Or.inr ((SimpleGraph.mem_neighborFinset _ _ _).mp hv0N))⟩)
    have hv0_ne_f2 : f2 ≠ v0 := by
      intro h; subst h
      have hf2_notNV : f2 ∉ pClosedNbhdSet G (pVmax G) := fun h => (Finset.mem_sdiff.mp hf2F).2
        (Finset.biUnion_subset_biUnion_of_subset_left _
          (Finset.Subset.trans (subset_pCoat G _) (pCoat_subset_pSpan G _)) h)
      exact hf2_notNV (Finset.mem_biUnion.mpr ⟨u2, hu2V, (mem_pClosedNbhd G u2 f2).mpr (Or.inr ((SimpleGraph.mem_neighborFinset _ _ _).mp hv0N))⟩)
    have h2sides_G : ∀ s ∈ pVmax (G.induce ({v0}ᶜ : Set (Fin n))),
        ∃ a b : ({v0}ᶜ : Set (Fin n)),
          a ∉ pClosedNbhd (G.induce ({v0}ᶜ : Set (Fin n))) s ∧
          b ∉ pClosedNbhd (G.induce ({v0}ᶜ : Set (Fin n))) s ∧
          ¬ pSideEqv (G.induce ({v0}ᶜ : Set (Fin n))) {s} a b := by
      intro s hs
      have hsG : s.1 ∈ pVmax G := by
        have hds := (Finset.mem_filter.mp hs).2.trans hmaxGv
        rw [degree_induce_compl] at hds
        have hle := degree_le_pMaxDeg G s.1
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        split_ifs at hds <;> omega
      have hSconn : ((G.induce ({v0}ᶜ : Set (Fin n))).induce (({s} : Finset ({v0}ᶜ : Set (Fin n))) : Set ({v0}ᶜ : Set (Fin n)))).Connected :=
        { preconnected := fun x y => by
            have hx : x = y := Subtype.ext ((Finset.mem_singleton.mp x.2).trans (Finset.mem_singleton.mp y.2).symm)
            subst hx; exact SimpleGraph.Reachable.refl _,
          nonempty := ⟨⟨s, Finset.mem_singleton_self s⟩⟩ }
      have hfl := lem_flanks_sideEqv (IG.induce ({v0}ᶜ : Set (Fin n))) hconnGv (Finset.singleton_nonempty s) hSconn
      have hf1L : ⟨f1, hv0_ne_f1⟩ ∈ Finset.univ.filter (fun u : ({v0}ᶜ : Set (Fin n)) =>
          ∀ t ∈ ({s} : Finset ({v0}ᶜ : Set (Fin n))), (IG.induce ({v0}ᶜ : Set (Fin n))).r u < (IG.induce ({v0}ᶜ : Set (Fin n))).l t) := by
        simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton, true_and, forall_eq]
        exact (mem_pF1 IG f1).mp hf1 s.1 hsG
      have hf2R : ⟨f2, hv0_ne_f2⟩ ∈ Finset.univ.filter (fun w : ({v0}ᶜ : Set (Fin n)) =>
          ∀ t ∈ ({s} : Finset ({v0}ᶜ : Set (Fin n))), (IG.induce ({v0}ᶜ : Set (Fin n))).r t < (IG.induce ({v0}ᶜ : Set (Fin n))).l w) := by
        simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton, true_and, forall_eq]
        exact (mem_pF2 IG f2).mp hf2 s.1 hsG
      have hds_ge : pMaxDeg (G.induce ({v0}ᶜ : Set (Fin n))) - 1 ≤ (G.induce ({v0}ᶜ : Set (Fin n))).degree s := by
        have := (Finset.mem_filter.mp hs).2; exact le_trans (Nat.sub_le _ _) (le_of_eq this.symm)
      have hnot_eqv := hfl.2.2.2 ⟨s, Finset.mem_singleton_self s, hds_ge⟩ _ hf1L _ hf2R
      have hcs : pClosedNbhdSet (G.induce ({v0}ᶜ : Set (Fin n))) {s} = pClosedNbhd (G.induce ({v0}ᶜ : Set (Fin n))) s := by
        simp [pClosedNbhdSet]
      exact ⟨⟨f1, hv0_ne_f1⟩, ⟨f2, hv0_ne_f2⟩, hcs ▸ (hfl.1 _).mpr (Or.inl hf1L),
        hcs ▸ (hfl.1 _).mpr (Or.inr hf2R), hnot_eqv⟩
    -- Transport (1), (2), (3) to w0 := σ v0 in H!
    let w0 := σ v0
    rcases cards v0 with ⟨φ⟩
    have hconnHw : (H.induce ({w0}ᶜ : Set (Fin n))).Connected :=
      { preconnected := fun a b => by
          obtain ⟨p⟩ := hconnGv (φ.symm a) (φ.symm b)
          have hmap := p.map ({ toFun := φ, map_rel' := fun h => φ.map_rel_iff.mpr h } :
            G.induce ({v0}ᶜ : Set (Fin n)) →g H.induce ({w0}ᶜ : Set (Fin n)))
          simpa using hmap.reachable,
        nonempty := ⟨φ ⟨u2, hv0_ne_u2.symm⟩⟩ }
    have hmaxHw : pMaxDeg (H.induce ({w0}ᶜ : Set (Fin n))) = pMaxDeg H := by
      rw [← pMaxDeg_iso φ, hmaxGv, hmax_eq]
    have h2sides_H : ∀ s ∈ pVmax (H.induce ({w0}ᶜ : Set (Fin n))),
        ∃ a b : ({w0}ᶜ : Set (Fin n)),
          a ∉ pClosedNbhd (H.induce ({w0}ᶜ : Set (Fin n))) s ∧
          b ∉ pClosedNbhd (H.induce ({w0}ᶜ : Set (Fin n))) s ∧
          ¬ pSideEqv (H.induce ({w0}ᶜ : Set (Fin n))) {s} a b := by
      intro s hs
      have hs' : φ.symm s ∈ pVmax (G.induce ({v0}ᶜ : Set (Fin n))) :=
        (mem_pVmax_iso φ (φ.symm s)).mpr (by simpa using hs)
      obtain ⟨a, b, ha, hb, hneq⟩ := h2sides_G (φ.symm s) hs'
      refine ⟨φ a, φ b, ?_, ?_, ?_⟩
      · intro h; exact ha ((mem_pClosedNbhd_iso φ (φ.symm s) a).mpr (by simpa using h))
      · intro h; exact hb ((mem_pClosedNbhd_iso φ (φ.symm s) b).mpr (by simpa using h))
      · intro h
        have h1 := (pSideEqv_iso φ {φ.symm s} a b).mpr (by simpa using h)
        exact hneq h1
    -- Now prove (pFlankVerts H).Nonempty by contradiction!
    by_contra hF_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hF_empty
    have hflH := pBulk_flanks_of_tidy IH hIH hconnH
    have hF1H_e : pF1 IH = ∅ := by
      have : _ ∪ _ = ∅ := hflH.1.symm.trans hF_empty
      exact (Finset.union_eq_empty.mp this).1
    have hF2H_e : pF2 IH = ∅ := by
      have : _ ∪ _ = ∅ := hflH.1.symm.trans hF_empty
      exact (Finset.union_eq_empty.mp this).2
    have hVneH := pVmax_nonempty H
    obtain ⟨v1, hv1V, hv1_min⟩ := Finset.exists_min_image (pVmax H) IH.l hVneH
    obtain ⟨v2, hv2V, hv2_max⟩ := Finset.exists_max_image (pVmax H) IH.r hVneH
    have hVconnH_not : ¬ (H.induce (pVmax H : Set (Fin n))).Connected := fun h => hVconn (hVconn_iff.mpr h)
    have hv12_na : ¬ H.Adj v1 v2 ∧ v1 ≠ v2 := by
      have hbad : H.Adj v1 v2 ∨ v1 = v2 → (H.induce (pVmax H : Set (Fin n))).Connected := by
        intro h
        have hreach : ∀ s : (pVmax H : Set (Fin n)),
            (H.induce (pVmax H : Set (Fin n))).Reachable ⟨v1, hv1V⟩ s := by
          intro ⟨s, hs⟩
          by_cases hs1 : s = v1
          · subst hs1; exact SimpleGraph.Reachable.refl _
          by_cases hs2 : s = v2
          · subst hs2
            rcases h with hadj | heq
            · exact SimpleGraph.Adj.reachable hadj
            · subst heq; exact SimpleGraph.Reachable.refl _
          have hls := hv1_min s hs; have hrs := hv2_max s hs
          by_cases h1 : IH.l s ≤ IH.r v1
          · exact SimpleGraph.Adj.reachable (show H.Adj v1 s from
              (IH.hadj v1 s).mpr ⟨Ne.symm hs1, by linarith [IH.hlr s], h1⟩)
          · push Not at h1
            rcases h with hadj | heq
            · have hov := (IH.hadj v1 v2).mp hadj
              have hadj2 : H.Adj v2 s := (IH.hadj v2 s).mpr ⟨Ne.symm hs2, by linarith [IH.hlr s], by linarith [IH.hlr s, hrs]⟩
              exact (SimpleGraph.Adj.reachable (show (H.induce (pVmax H : Set (Fin n))).Adj ⟨v1, hv1V⟩ ⟨v2, hv2V⟩ from hadj)).trans
                (SimpleGraph.Adj.reachable (show (H.induce (pVmax H : Set (Fin n))).Adj ⟨v2, hv2V⟩ ⟨s, hs⟩ from hadj2))
            · subst heq; linarith [IH.hlr s]
        exact { preconnected := fun a b => (hreach a).symm.trans (hreach b), nonempty := ⟨⟨v1, hv1V⟩⟩ }
      exact ⟨fun h => hVconnH_not (hbad (Or.inl h)), fun h => hVconnH_not (hbad (Or.inr h))⟩
    have hv1_lt_v2 : IH.r v1 < IH.l v2 := by
      have hna := hv12_na.1; rw [IH.hadj] at hna; push Not at hna
      exact hna hv12_na.2 (le_trans (hv1_min v2 hv2V) (IH.hlr v2))
    -- w0 cannot be in both N[v1] and N[v2]!
    have hw0_not_both : w0 ∉ pClosedNbhd H v1 ∨ w0 ∉ pClosedNbhd H v2 := by
      by_contra hboth; push Not at hboth
      have h1 := (mem_pClosedNbhd_overlap IH v1 w0).mp hboth.1
      have h2 := (mem_pClosedNbhd_overlap IH v2 w0).mp hboth.2
      -- Every s ∈ pVmax H has w0 ∈ pClosedNbhd H s!
      have hall : ∀ s ∈ pVmax H, w0 ∈ pClosedNbhd H s := by
        intro s hs
        rw [mem_pClosedNbhd_overlap IH s w0]
        constructor
        · by_contra hlt; push Not at hlt
          -- IH.r w0 < IH.l s <= IH.r s <= IH.r v2, and IH.l v2 <= IH.r w0 < IH.l s <= IH.r s <= IH.r v2
          -- So pClosedNbhd H s ⊆ pClosedNbhd H v2 ⇒ equal degrees ⇒ equal closed nbhds ⇒ tidy gives IH.l v2 <= IH.l s AND IH.l s <= IH.l v2!
          have hsub : pClosedNbhd H s ⊆ pClosedNbhd H v2 := by
            intro t ht; rw [mem_pClosedNbhd_overlap IH] at ht ⊢
            exact ⟨by linarith [hv2_max s hs], by linarith [hv2_max s hs]⟩
          have hcard : (pClosedNbhd H s).card = (pClosedNbhd H v2).card := by
            have hns : s ∉ H.neighborFinset s := by simp [SimpleGraph.mem_neighborFinset]
            have hnv2 : v2 ∉ H.neighborFinset v2 := by simp [SimpleGraph.mem_neighborFinset]
            simp only [pClosedNbhd, Finset.card_insert_of_notMem hns, Finset.card_insert_of_notMem hnv2,
              SimpleGraph.card_neighborFinset_eq_degree, (Finset.mem_filter.mp hs).2, (Finset.mem_filter.mp hv2V).2]
          have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
          have htidy2 := (hIH v2 {s} (Finset.singleton_nonempty s) (by simp [pClosedNbhdSet, heq])).1
          simp only [Finset.mem_singleton, exists_eq_left] at htidy2
          linarith
        · by_contra hlt; push Not at hlt
          have hsub : pClosedNbhd H s ⊆ pClosedNbhd H v1 := by
            intro t ht; rw [mem_pClosedNbhd_overlap IH] at ht ⊢
            exact ⟨by linarith [hv1_min s hs], by linarith [hv1_min s hs]⟩
          have hcard : (pClosedNbhd H s).card = (pClosedNbhd H v1).card := by
            have hns : s ∉ H.neighborFinset s := by simp [SimpleGraph.mem_neighborFinset]
            have hnv1 : v1 ∉ H.neighborFinset v1 := by simp [SimpleGraph.mem_neighborFinset]
            simp only [pClosedNbhd, Finset.card_insert_of_notMem hns, Finset.card_insert_of_notMem hnv1,
              SimpleGraph.card_neighborFinset_eq_degree, (Finset.mem_filter.mp hs).2, (Finset.mem_filter.mp hv1V).2]
          have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
          have htidy1 := (hIH v1 {s} (Finset.singleton_nonempty s) (by simp [pClosedNbhdSet, heq])).2
          simp only [Finset.mem_singleton, exists_eq_left] at htidy1
          linarith
      -- Contradicts pMaxDeg (H - w0) = pMaxDeg H!
      have : Nonempty ({w0}ᶜ : Set (Fin n)) := ⟨⟨v1, fun h => by
        -- Wait: what if w0 = v1? Then v1 ∈ pClosedNbhd H v2 means H.Adj v1 v2, impossible!
        have := (mem_pClosedNbhd H v2 v1).mp (h ▸ hboth.2)
        rcases this with h' | h'
        · exact hv12_na.2 h'
        · exact hv12_na.1 h'.symm⟩⟩
      obtain ⟨x, hx⟩ := pVmax_nonempty (H.induce ({w0}ᶜ : Set (Fin n)))
      have hdx : (H.induce ({w0}ᶜ : Set (Fin n))).degree x = pMaxDeg H :=
        (Finset.mem_filter.mp hx).2.trans hmaxHw
      have hdel := degree_induce_compl H w0 x
      by_cases hxV : x.1 ∈ pVmax H
      · have hw_x := hall x.1 hxV
        rw [mem_pClosedNbhd] at hw_x
        have hadj : H.Adj w0 x.1 := by
          rcases hw_x with heq | hadj
          · exact (x.2 heq.symm).elim
          · exact hadj.symm
        rw [if_pos hadj, (Finset.mem_filter.mp hxV).2] at hdel
        omega
      · have hlt : H.degree x.1 < pMaxDeg H := lt_of_le_of_ne (degree_le_pMaxDeg H x.1)
          (fun h => hxV (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
        split_ifs at hdel <;> omega
    -- Now whichever of v1, v2 is not in N[w0] has at most ONE side in H - w0!
    rcases hw0_not_both with hw1 | hw2
    · rw [mem_pClosedNbhd] at hw1; push Not at hw1
      have hv1_in : ⟨v1, hw1.1.symm⟩ ∈ pVmax (H.induce ({w0}ᶜ : Set (Fin n))) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [hmaxHw, degree_induce_compl]; dsimp only
        rw [if_neg (fun h => hw1.2 h.symm)]
        exact (Finset.mem_filter.mp hv1V).2
      obtain ⟨a, b, ha, hb, hneq⟩ := h2sides_H ⟨v1, hw1.1.symm⟩ hv1_in
      have hSconn : ((H.induce ({w0}ᶜ : Set (Fin n))).induce (({⟨v1, hw1.1.symm⟩} : Finset ({w0}ᶜ : Set (Fin n))) : Set _)).Connected :=
        { preconnected := fun x y => by
            have : x = y := Subtype.ext ((Finset.mem_singleton.mp x.2).trans (Finset.mem_singleton.mp y.2).symm)
            subst this; exact SimpleGraph.Reachable.refl _,
          nonempty := ⟨⟨⟨v1, hw1.1.symm⟩, Finset.mem_singleton_self _⟩⟩ }
      have hfl := lem_flanks_sideEqv (IH.induce ({w0}ᶜ : Set (Fin n))) hconnHw (Finset.singleton_nonempty _) hSconn
      have hcs : pClosedNbhdSet (H.induce ({w0}ᶜ : Set (Fin n))) {⟨v1, hw1.1.symm⟩} =
          pClosedNbhd (H.induce ({w0}ᶜ : Set (Fin n))) ⟨v1, hw1.1.symm⟩ := by simp [pClosedNbhdSet]
      have hnoL : ∀ x : ({w0}ᶜ : Set (Fin n)), ¬ (IH.r x.1 < IH.l v1) := by
        intro x hlt
        have hmem : x.1 ∈ pF1 IH :=
          (mem_pF1 IH x.1).mpr (fun s hs => lt_of_lt_of_le hlt (hv1_min s hs))
        rw [hF1H_e] at hmem; exact Finset.notMem_empty _ hmem
      have haR : a ∈ Finset.univ.filter (fun w : ({w0}ᶜ : Set (Fin n)) =>
          ∀ t ∈ ({⟨v1, hw1.1.symm⟩} : Finset _), (IH.induce ({w0}ᶜ : Set (Fin n))).r t < (IH.induce ({w0}ᶜ : Set (Fin n))).l w) := by
        rcases (hfl.1 a).mp (hcs.symm ▸ ha) with hL | hR
        · exact (hnoL a ((Finset.mem_filter.mp hL).2 _ (Finset.mem_singleton_self _))).elim
        · exact hR
      have hbR : b ∈ Finset.univ.filter (fun w : ({w0}ᶜ : Set (Fin n)) =>
          ∀ t ∈ ({⟨v1, hw1.1.symm⟩} : Finset _), (IH.induce ({w0}ᶜ : Set (Fin n))).r t < (IH.induce ({w0}ᶜ : Set (Fin n))).l w) := by
        rcases (hfl.1 b).mp (hcs.symm ▸ hb) with hL | hR
        · exact (hnoL b ((Finset.mem_filter.mp hL).2 _ (Finset.mem_singleton_self _))).elim
        · exact hR
      exact hneq (hfl.2.2.1 a haR b hbR)
    · rw [mem_pClosedNbhd] at hw2; push Not at hw2
      have hv2_in : ⟨v2, hw2.1.symm⟩ ∈ pVmax (H.induce ({w0}ᶜ : Set (Fin n))) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [hmaxHw, degree_induce_compl]; dsimp only
        rw [if_neg (fun h => hw2.2 h.symm)]
        exact (Finset.mem_filter.mp hv2V).2
      obtain ⟨a, b, ha, hb, hneq⟩ := h2sides_H ⟨v2, hw2.1.symm⟩ hv2_in
      have hSconn : ((H.induce ({w0}ᶜ : Set (Fin n))).induce (({⟨v2, hw2.1.symm⟩} : Finset ({w0}ᶜ : Set (Fin n))) : Set _)).Connected :=
        { preconnected := fun x y => by
            have : x = y := Subtype.ext ((Finset.mem_singleton.mp x.2).trans (Finset.mem_singleton.mp y.2).symm)
            subst this; exact SimpleGraph.Reachable.refl _,
          nonempty := ⟨⟨⟨v2, hw2.1.symm⟩, Finset.mem_singleton_self _⟩⟩ }
      have hfl := lem_flanks_sideEqv (IH.induce ({w0}ᶜ : Set (Fin n))) hconnHw (Finset.singleton_nonempty _) hSconn
      have hcs : pClosedNbhdSet (H.induce ({w0}ᶜ : Set (Fin n))) {⟨v2, hw2.1.symm⟩} =
          pClosedNbhd (H.induce ({w0}ᶜ : Set (Fin n))) ⟨v2, hw2.1.symm⟩ := by simp [pClosedNbhdSet]
      have hnoR : ∀ x : ({w0}ᶜ : Set (Fin n)), ¬ (IH.r v2 < IH.l x.1) := by
        intro x hlt
        have hmem : x.1 ∈ pF2 IH :=
          (mem_pF2 IH x.1).mpr (fun s hs => lt_of_le_of_lt (hv2_max s hs) hlt)
        rw [hF2H_e] at hmem; exact Finset.notMem_empty _ hmem
      have haL : a ∈ Finset.univ.filter (fun u : ({w0}ᶜ : Set (Fin n)) =>
          ∀ t ∈ ({⟨v2, hw2.1.symm⟩} : Finset _), (IH.induce ({w0}ᶜ : Set (Fin n))).r u < (IH.induce ({w0}ᶜ : Set (Fin n))).l t) := by
        rcases (hfl.1 a).mp (hcs.symm ▸ ha) with hL | hR
        · exact hL
        · exact (hnoR a ((Finset.mem_filter.mp hR).2 _ (Finset.mem_singleton_self _))).elim
      have hbL : b ∈ Finset.univ.filter (fun u : ({w0}ᶜ : Set (Fin n)) =>
          ∀ t ∈ ({⟨v2, hw2.1.symm⟩} : Finset _), (IH.induce ({w0}ᶜ : Set (Fin n))).r u < (IH.induce ({w0}ᶜ : Set (Fin n))).l t) := by
        rcases (hfl.1 b).mp (hcs.symm ▸ hb) with hL | hR
        · exact hL
        · exact (hnoR b ((Finset.mem_filter.mp hR).2 _ (Finset.mem_singleton_self _))).elim
      exact hneq (hfl.2.1 a haL b hbL)

end
end HKOSNoFlanks

/- Absence of flanks is an invariant of the deck. -/
namespace HKOSNoFlanks
noncomputable section
open SimpleGraph ReconstructionConjecture Finset
open scoped Classical

variable {n : ℕ} {G H : SimpleGraph (Fin n)}

lemma zero_raw [Nonempty (Fin n)] (I : PIntervalRep G) (cg : G.Connected)
    (hl : ¬ ∃ u, ∀ s, (∀ t, G.degree t ≤ G.degree s) → I.r u < I.l s)
    (hr : ¬ ∃ w, ∀ s, (∀ t, G.degree t ≤ G.degree s) → I.r s < I.l w) :
    pFlankVerts G = ∅ := by
  have hm := pVmax_nonempty G
  have sides := lem_flanks_sideEqv I cg (hm.mono (subset_pCoat G _)) (pCoat_connected cg hm)
  apply eq_empty_of_forall_notMem
  intro x hx
  rw [pFlankVerts, mem_sdiff, pBulk, pClosedNbhdSet_pSpan, sides.1] at hx
  simp only [mem_filter, mem_univ, true_and] at hx
  rcases hx with h | h
  · exact hl ⟨x, fun s hs => h _ (subset_pCoat G _ ((mem_pVmax_iff G s).mpr hs))⟩
  · exact hr ⟨x, fun s hs => h _ (subset_pCoat G _ ((mem_pVmax_iff G s).mpr hs))⟩

lemma zero_transfer (hn : 4 ≤ n) (I : PIntervalRep G) (ti : PIsTidy I)
    (J : PIntervalRep H) (cg : G.Connected) (ch : H.Connected)
    (dh : 3 ≤ pMaxDeg H) (emptyG : pFlankVerts G = ∅)
    (σ : Fin n ≃ Fin n) (cards : ∀ v, Nonempty (cardGraph G v ≃g cardGraph H (σ v))) :
    pFlankVerts H = ∅ := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have rev (w : Fin n) : Nonempty (cardGraph H w ≃g cardGraph G (σ.symm w)) := by
    obtain ⟨x,rfl⟩ := σ.surjective w
    rw [σ.symm_apply_apply]
    exact (cards x).map fun f => f.symm
  by_contra h
  obtain ⟨B,tb,lb⟩ := orient_left J ch (nonempty_iff_ne_empty.mpr h)
  have hf : (pFlankVerts G).Nonempty := by
    by_cases hr : pF2 B = ∅
    · exact single_flank_transfer hn B tb I ti ch cg dh lb hr σ.symm rev
    · exact lem_flanks_nonempty_of_hyp hn B tb I ti ch cg dh lb
        (nonempty_iff_ne_empty.mpr hr) σ.symm rev
  exact hf.ne_empty emptyG

structure Bare {V : Type} [Fintype V] [DecidableEq V] {K : SimpleGraph V}
    (I : PIntervalRep K) : Prop where
  conn : K.Connected
  tidy : PIsTidy I
  proper : ∀ a, ∃ z, z ∉ pClosedNbhd K a
  left : pF1 I = ∅
  right : pF2 I = ∅

lemma bare_of_zero {I : PIntervalRep G} [Nonempty (Fin n)] (cg : G.Connected)
    (ti : PIsTidy I) (pg : ∀ v : Fin n, (∃ u, G.Adj v u) ∧ (∃ u, u ≠ v ∧ ¬ G.Adj v u))
    (hg : pFlankVerts G = ∅) : Bare I := by
  rw [(pBulk_flanks_of_tidy I ti cg).1, union_eq_empty] at hg
  refine ⟨cg,ti,?_,hg.1,hg.2⟩
  intro v
  obtain ⟨u,hu,hn⟩ := (pg v).2
  exact ⟨u, fun h => ((mem_pClosedNbhd G v u).mp h).elim hu hn⟩

structure NoFlanks {n : ℕ} (G H : SimpleGraph (Fin n)) where
  hn : 4 ≤ n
  I : PIntervalRep G
  J : PIntervalRep H
  g : Bare I
  h : Bare J
  maxG : 3 ≤ pMaxDeg G
  delta : pMaxDeg G = pMaxDeg H
  σ : Fin n ≃ Fin n
  cards : ∀ v, Nonempty (cardGraph G v ≃g cardGraph H (σ v))

theorem from_bare (solve : ∀ {n} {G H : SimpleGraph (Fin n)}, NoFlanks G H → Nonempty (G ≃g H)) :
    OMA.R_ReconstructionConjecture_reconstruction_conjecture_R1_H1_R1_H2_R2.H3 := by
  rintro n hn G H l r lr adj ⟨l',r',lr',adj'⟩ cg ch pg ph ⟨v,hv⟩ hl hr ⟨σ,cards⟩
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  let I : PIntervalRep G := ⟨l,r,lr,adj⟩
  obtain ⟨A,ta⟩ := pExists_tidy I
  obtain ⟨B,tb⟩ := pExists_tidy (G := H) ⟨l',r',lr',adj'⟩
  have deg := kelly_degrees_eq (by omega) G H σ cards
  have delta : pMaxDeg G = pMaxDeg H := by
    obtain ⟨s,hs⟩ := pVmax_nonempty G
    have ht := (mem_pVmax_iff H (σ s)).mpr fun w => by
      obtain ⟨u,rfl⟩ := σ.surjective w
      rw [← deg, ← deg]
      exact (mem_pVmax_iff G s).mp hs u
    exact (mem_filter.mp hs).2.symm.trans ((deg s).trans (mem_filter.mp ht).2)
  have md := hv.trans (degree_le_pMaxDeg G v)
  have hg := zero_raw I cg hl hr
  have hh := zero_transfer hn A ta B cg ch (md.trans_eq delta) hg σ cards
  exact solve ⟨hn,A,B,bare_of_zero cg ta pg hg,bare_of_zero ch tb ph hh,md,delta,σ,cards⟩

end
end HKOSNoFlanks

/- A cut that describes all outsiders of one maximum end class. -/
namespace HKOSNoFlanks
noncomputable section
open SimpleGraph ReconstructionConjecture Finset
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {I : PIntervalRep G} {a b y z u v : V}

def outerSet (G : SimpleGraph V) (a : V) : Finset V :=
  univ.filter fun v => OuterAt G a v

lemma outerSet_mem : v ∈ outerSet G a ↔ OuterAt G a v := by simp [outerSet]

lemma RightMax.left_of (ha : RightMax I a) (hz : z ∉ pClosedNbhd G a) :
    I.r z < I.l a :=
  lt_of_not_ge fun h => hz ((mem_pClosedNbhd_overlap I _ _).mpr ⟨h,ha.2 _⟩)

lemma RightMax.outer_nonempty (ha : RightMax I a) : (outerSet G a).Nonempty := by
  let : Nonempty V := ⟨a⟩
  obtain ⟨v,_,h⟩ := exists_max_image _ I.l univ_nonempty
  exact ⟨v,outerSet_mem.mpr (ha.outer_latest (fun t => h t (mem_univ _)))⟩

lemma Bare.reverse (g : Bare I) : Bare (pReflect I) := by
  let := g.conn.nonempty
  exact ⟨g.conn, pIsTidy_reflect I g.tidy, g.proper, (pF1_reflect I).trans g.right,
    (pF2_reflect I).trans g.left⟩

lemma Bare.maximum (g : Bare I) : ∃ a, RightMax I a := by
  let := g.conn.nonempty
  exact rightMax_exists I g.right

lemma Bare.distinct (g : Bare I) (ha : RightMax I a) (hb : RightMax (pReflect I) b) :
    pClosedNbhd G b ≠ pClosedNbhd G a := by
  intro e
  obtain ⟨z,hz⟩ := g.proper a
  have l := ha.left_of hz
  rw [← e] at hz
  have r : I.r b < I.l z := neg_lt_neg_iff.mp (hb.left_of hz)
  have h := ((mem_pClosedNbhd_overlap I a b).mp (e ▸ closed_self G b : b ∈ pClosedNbhd G a)).1
  exact l.not_ge (h.trans (r.le.trans (I.hlr _)))

lemma Bare.miss (g : Bare I) (ha : RightMax I a) (hb : RightMax (pReflect I) b)
    (hv : OuterAt G a v) : v ∉ pClosedNbhd G b :=
  fun h => g.distinct ha hb ((hv.max_iff hb.1).mp (closed_symm h))

/-- Of all vertices reaching outside the end maximum's closed neighborhood,
take the one extending farthest to the right. -/
structure Crossing (I : PIntervalRep G) (a y : V) : Prop where
  top : RightMax I a
  escapes : ∃ z ∈ pClosedNbhd G y, z ∉ pClosedNbhd G a
  last : ∀ t, (∃ z ∈ pClosedNbhd G t, z ∉ pClosedNbhd G a) → I.r t ≤ I.r y

lemma RightMax.crossing (ha : RightMax I a) (hp : ∃ z, z ∉ pClosedNbhd G a) :
    ∃ y, Crossing I a y := by
  let S := univ.filter fun t => ∃ z ∈ pClosedNbhd G t, z ∉ pClosedNbhd G a
  have hs (t : V) : t ∈ S ↔ ∃ z ∈ pClosedNbhd G t, z ∉ pClosedNbhd G a := by simp [S]
  obtain ⟨z,hz⟩ := hp
  obtain ⟨y,hy,h⟩ := exists_max_image S I.r ⟨z,(hs z).mpr ⟨z,closed_self _ _,hz⟩⟩
  exact ⟨y,ha,(hs y).mp hy,fun t ht => h t ((hs t).mpr ht)⟩

lemma Crossing.early (c : Crossing I a y) : I.l y < I.l a := by
  obtain ⟨z,hz,hn⟩ := c.escapes
  exact ((mem_pClosedNbhd_overlap I _ _).mp hz).1.trans_lt (c.top.left_of hn)

lemma Crossing.test (c : Crossing I a y) (v : V) :
    v ∈ outerSet G a ↔ I.r y < I.l v := by
  rw [outerSet_mem]
  constructor
  · intro hv
    have e := (mem_pClosedNbhd_overlap I _ _).mp hv.mem
    obtain ⟨z,hz,hn⟩ := c.escapes
    exact lt_of_not_ge fun h => hn (hv y ((mem_pClosedNbhd_overlap I _ _).mpr
      ⟨h,c.early.le.trans e.1⟩) hz)
  · intro h t ht z hz
    by_contra hn
    exact h.not_ge (((mem_pClosedNbhd_overlap I _ _).mp ht).1.trans
      (c.last t ⟨z,hz,hn⟩))

lemma Crossing.contains (c : Crossing I a y) (hu : u ∈ pClosedNbhd G a)
    (h : u ∉ outerSet G a) : u ∈ pClosedNbhd G y :=
  (mem_pClosedNbhd_overlap I _ _).mpr
    ⟨c.early.le.trans ((mem_pClosedNbhd_overlap I _ _).mp hu).1,
      le_of_not_gt (mt (c.test _).mpr h)⟩

lemma Crossing.singleton (c : Crossing I a y) (h : outerSet G a = {v}) :
    y ∈ pVmax G ∧ ∃ z ∉ pClosedNbhd G a,
      pClosedNbhd G y = insert z ((pClosedNbhd G a).erase v) := by
  obtain ⟨z,hz,hn⟩ := c.escapes
  have hv : v ∈ outerSet G a := by rw [h]; simp
  have va := (outerSet_mem.mp hv).mem
  have sub : insert z ((pClosedNbhd G a).erase v) ⊆ pClosedNbhd G y := by
    refine insert_subset hz ?_
    intro u hu
    exact c.contains (mem_erase.mp hu).2 (by rw [h,mem_singleton]; exact (mem_erase.mp hu).1)
  have sz : (insert z ((pClosedNbhd G a).erase v)).card = (pClosedNbhd G a).card := by
    rw [card_insert_of_notMem (fun he => hn (mem_erase.mp he).2),card_erase_add_one va]
  have le : (pClosedNbhd G y).card ≤ (pClosedNbhd G a).card := by
    rw [closed_card,closed_card]
    exact Nat.add_le_add_right ((mem_pVmax_iff G a).mp c.top.1 _) _
  have eq := eq_of_subset_of_card_le sub (le.trans_eq sz.symm)
  refine ⟨?_, z, hn, eq.symm⟩
  rw [eq,closed_card,closed_card] at sz
  exact (mem_pVmax_iff G y).mpr fun t => ((mem_pVmax_iff G a).mp c.top.1 t).trans (by omega)

end
end HKOSNoFlanks

/- Deleting an outsider preserves connectivity and reveals the size test. -/
namespace HKOSNoFlanks
noncomputable section
open SimpleGraph ReconstructionConjecture Finset
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)} {I : PIntervalRep G} {a b y u v : Fin n}

lemma dominated_delete {V : Type} [Fintype V] [DecidableEq V] {K : SimpleGraph V}
    {x s : V} (hk : K.Connected) (ne : s ≠ x) (sub : pClosedNbhd K x ⊆ pClosedNbhd K s) :
    (K.induce ({x}ᶜ : Set V)).Connected := by
  let f : V → ({x}ᶜ : Set V) := fun u => if h : u = x then ⟨s,ne⟩ else ⟨u,h⟩
  let L := K.induce ({x}ᶜ : Set V)
  have edge (u w : V) (e : K.Adj u w) : L.Reachable (f u) (f w) := by
    have h : (f w).val ∈ pClosedNbhd K (f u).val := by
      by_cases hu : u = x
      · subst u
        simp only [f,dif_pos rfl,dif_neg e.ne.symm]
        exact sub ((mem_pClosedNbhd K _ _).mpr (.inr e))
      by_cases hw : w = x
      · subst w
        simp only [f,dif_pos rfl,dif_neg e.ne]
        exact closed_symm (sub ((mem_pClosedNbhd K _ _).mpr (.inr e.symm)))
      simp only [f,dif_neg hu,dif_neg hw]
      exact (mem_pClosedNbhd K _ _).mpr (.inr e)
    rcases (mem_pClosedNbhd L _ _).mp ((closed_induce_iff (G := K) _ _).mpr h) with he|he
    · rw [he]
    exact he.reachable
  have step (u w : V) (p : K.Walk u w) : L.Reachable (f u) (f w) := by
    induction p with
    | nil => exact Reachable.rfl
    | cons e _ ih => exact (edge _ _ e).trans ih
  refine {nonempty := ⟨⟨s,ne⟩⟩, preconnected := ?_}
  intro u w
  obtain ⟨p⟩ := hk.preconnected u.val w.val
  have fix (t : ({x}ᶜ : Set V)) : f t.val = t := dif_neg t.property
  simpa only [fix] using step _ _ p

structure Peel (I : PIntervalRep G) (a b v : Fin n) : Prop where
  base : Bare I
  top : RightMax I a
  opp : RightMax (pReflect I) b
  mem : OuterAt G a v

lemma Peel.off (p : Peel I a b v) : v ∉ pClosedNbhd G b :=
  p.base.miss p.top p.opp p.mem

lemma Peel.ne (p : Peel I a b v) : a ≠ v := by
  have h := p.mem.lt p.base.conn (p.base.proper a)
  exact fun e => h.ne (e ▸ (mem_filter.mp p.top.1).2)

lemma Peel.other (p : Peel I a b v) : b ≠ v :=
  fun e => p.off ((mem_pClosedNbhd _ _ _).mpr (.inl e.symm))

lemma Peel.conn (p : Peel I a b v) : (cardGraph G v).Connected :=
  dominated_delete p.base.conn p.ne (p.mem _ (closed_self _ _))

lemma Peel.delta (p : Peel I a b v) : pMaxDeg (cardGraph G v) = pMaxDeg G :=
  max_of_survivor p.opp.1 p.off

lemma Peel.left (p : Peel I a b v) :
    RightMax (pReflect (cardRep I v)) ⟨b,p.other⟩ :=
  ⟨(keep_max p.delta _).mpr ⟨p.opp.1, fun e => p.off ((mem_pClosedNbhd _ _ _).mpr (.inr e.symm))⟩,
   fun u => p.opp.2 u.val⟩

lemma Peel.survives (p : Peel I a b v) (s : away v) :
    s ∈ pVmax (cardGraph G v) ↔
    s.val ∈ pVmax G ∧ pClosedNbhd G s.val ≠ pClosedNbhd G a := by
  rw [keep_max p.delta]
  refine and_congr_right fun h => ?_
  rw [ne_eq,← p.mem.max_iff h,mem_pClosedNbhd,or_iff_right (show s.val ≠ v from s.property)]

lemma Peel.exposed (p : Peel I a b v) (u : away v) (hu : u.val ∈ outerSet G a) :
    u ∈ pF2 (cardRep I v) := by
  obtain ⟨y,c⟩ := p.top.crossing (p.base.proper a)
  refine (mem_pF2 _ _).mpr fun s hs => ?_
  obtain ⟨hm,he⟩ := (p.survives _).mp hs
  have h : ¬ pClosedNbhd G s.val ⊆ pClosedNbhd G a := fun e => he (max_closed_eq hm e)
  exact (c.last s.val (not_subset.mp h)).trans_lt ((c.test _).mp hu)

lemma Peel.next (p : Peel I a b v) (h : outerSet G a = {v}) :
    ∃ y, RightMax (cardRep I v) y := by
  obtain ⟨z,c⟩ := p.top.crossing (p.base.proper a)
  obtain ⟨hm,t,ht,eq⟩ := c.singleton h
  have hz : z ≠ v := fun e => (p.mem.lt p.base.conn (p.base.proper a)).ne
    (e ▸ (mem_filter.mp hm).2)
  refine ⟨⟨z,hz⟩,(p.survives _).mpr ⟨hm,?_⟩,fun u => ?_⟩
  · intro bad
    exact ht (bad ▸ (eq.symm ▸ mem_insert_self _ _ : t ∈ pClosedNbhd G z))
  · exact le_of_not_gt fun he => u.property (mem_singleton.mp
      (h ▸ (c.test u.val).mpr he : u.val ∈ ({v} : Finset (Fin n))))

end
end HKOSNoFlanks

/- Recover the opposite annotated piece from a large outsider deletion. -/
namespace HKOSNoFlanks
noncomputable section
open SimpleGraph ReconstructionConjecture Finset
open scoped Classical

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {I : PIntervalRep G} {J : PIntervalRep H}
  {a b v d e w : Fin n}

lemma Peel.avoids (p : Peel I a b v) {u : Fin n} (hu : u ∈ outerSet G b) :
    ∀ t ∈ pClosedNbhd G u, v ∉ pClosedNbhd G t := by
  intro t ht h
  exact p.off (outerSet_mem.mp hu t ht h)

lemma Peel.outside (p : Peel I a b v) : v ∉ pClosedNbhdSet G (outerSet G b) := by
  intro h
  obtain ⟨u,hu,he⟩ := mem_biUnion.mp h
  exact p.avoids hu _ he (closed_self _ _)

lemma Peel.rest (p : Peel I a b v) (large : 2 ≤ (outerSet G a).card) :
    ∃ u : away v, u.val ∈ outerSet G a := by
  have hv := outerSet_mem.mpr p.mem
  have pos : ((outerSet G a).erase v).Nonempty := by
    rw [← card_pos,card_erase_of_mem hv]
    omega
  obtain ⟨u,hu⟩ := pos
  exact ⟨⟨u,(mem_erase.mp hu).1⟩,(mem_erase.mp hu).2⟩

lemma Peel.visible (p : Peel I a b v) (large : 2 ≤ (outerSet G a).card) (u : away v) :
    u ∈ outsiders (cardGraph G v) ↔ u.val ∈ outerSet G b := by
  let A : away v := ⟨a,p.ne⟩
  let B : away v := ⟨b,p.other⟩
  let : Nonempty (away v) := ⟨A⟩
  obtain ⟨r,hr⟩ := p.rest large
  have fl : (pF1 (pReflect (cardRep I v))).Nonempty := by
    rw [pF1_reflect]
    exact ⟨r,p.exposed r hr⟩
  rw [p.left.outsider_iff p.conn fl,outerSet_mem]
  refine ⟨fun h => ?_,fun h => OuterAt.induce (G := G) (a := B) (o := u) h⟩
  have miss : u.val ∉ pClosedNbhd G a := by
    intro hu
    have ha := (closed_induce_iff (G := G) u A).mpr (closed_symm hu)
    have hr' := (closed_induce_iff (G := G) A r).mpr (outerSet_mem.mp hr).mem
    exact p.base.miss p.top p.opp (outerSet_mem.mp hr)
      ((closed_induce_iff (G := G) B r).mp (h A ha hr'))
  intro t ht z hz
  have nt : t ≠ v := by
    intro eq
    subst t
    exact miss (p.mem v (closed_self _ _) (closed_symm ht))
  have nz : z ≠ v := by
    intro eq
    subst z
    exact miss (p.mem t (closed_symm hz) (closed_symm ht))
  let T : away v := ⟨t,nt⟩
  let Z : away v := ⟨z,nz⟩
  exact (closed_induce_iff (G := G) B Z).mp (h T ((closed_induce_iff (G := G) u T).mpr ht)
    ((closed_induce_iff (G := G) T Z).mpr hz))

lemma Peel.intact (p : Peel I a b v) (z : away v) (hz : z.val ∈ rim G (outerSet G b)) :
    (cardGraph G v).degree z = G.degree z.val := by
  obtain ⟨u,hu,hm⟩ := mem_biUnion.mp (mem_sdiff.mp hz).1
  have no : ¬ G.Adj v z.val :=
    fun h => p.avoids hu _ hm ((mem_pClosedNbhd G _ _).mpr (.inr h.symm))
  exact (degree_induce_compl G v z).trans (if_neg no)

theorem Peel.opposite (p : Peel I a b v) (q : Peel J d e w)
    (hp : 2 ≤ (outerSet G a).card) (hq : 2 ≤ (outerSet H d).card)
    (f : cardGraph G v ≃g cardGraph H w) :
    AnnotIso G H (outerSet G b) (rim G (outerSet G b)) (outerSet H e) (rim H (outerSet H e)) := by
  have he (u : away v) : u.val ∈ outerSet G b ↔ (f u).val ∈ outerSet H e :=
    (p.visible hp u).symm.trans ((outsiders_iso f u).trans (q.visible hq (f u)))
  refine annot_of_card f p.outside q.outside he ?_
  intro z hz
  obtain ⟨m,k⟩ := mem_sdiff.mp hz
  obtain ⟨u,hu,hm⟩ := mem_biUnion.mp m
  have ne : u ≠ v := fun eq => p.outside (eq ▸ mem_biUnion.mpr ⟨u,hu,closed_self _ _⟩)
  let U : away v := ⟨u,ne⟩
  have hz' : (f z).val ∈ rim H (outerSet H e) := by
    refine mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨f U,(he U).mp hu,?_⟩,mt (he z).mpr k⟩
    exact (closed_induce_iff (G := H) (f U) (f z)).mp ((mem_pClosedNbhd_iso f _ _).mp
      ((closed_induce_iff (G := G) U z).mpr hm))
  exact (p.intact z hz).symm.trans ((f.degree_eq z).symm.trans (q.intact (f z) hz'))

end
end HKOSNoFlanks

/- The end outsiders define a clean clique separation, with witnesses on both sides. -/
namespace HKOSNoFlanks
noncomputable section
open SimpleGraph ReconstructionConjecture Finset
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)} {I : PIntervalRep G} {a y v : Fin n}

lemma Crossing.off (c : Crossing I a y) : y ∈ outside G (outerSet G a) := by
  refine mem_sdiff.mpr ⟨mem_univ _,fun h => ?_⟩
  obtain ⟨u,hu,he⟩ := mem_biUnion.mp h
  exact ((c.test _).mp hu).not_ge ((mem_pClosedNbhd_overlap I _ _).mp he).1

lemma Crossing.witness (c : Crossing I a y) (t : Fin n) (ht : t ∈ rim G (outerSet G a)) :
    ∃ z ∈ outside G (outerSet G a), G.Adj t z := by
  obtain ⟨m,k⟩ := mem_sdiff.mp ht
  obtain ⟨u,hu,e⟩ := mem_biUnion.mp m
  have he := c.contains ((outerSet_mem.mp hu) _ e (closed_self _ _)) k
  refine ⟨y,c.off,?_⟩
  exact ((mem_pClosedNbhd G _ _).mp (closed_symm he)).resolve_left
    (fun h => (mem_sdiff.mp c.off).2 (h.symm ▸ m))

lemma Crossing.cut (c : Crossing I a y) :
    IsCleanSep G (outside G (outerSet G a)) (rim G (outerSet G a)) (outerSet G a) := by
  let F := outerSet G a
  let A := outside G F
  obtain ⟨u,hu,h⟩ := exists_min_image F I.l c.top.outer_nonempty
  obtain ⟨z,hz,k⟩ := exists_max_image A I.r ⟨y,c.off⟩
  have bound (b : Fin n) (hb : b ∉ F) : I.l b ≤ I.r y := le_of_not_gt (mt (c.test _).mpr hb)
  have out (b : Fin n) (hb : b ∈ A) : b ∉ F := fun e => (mem_sdiff.mp hb).2 (in_patch e)
  have yu := (c.test _).mp hu
  have zu : I.r z < I.l u := lt_of_not_ge fun e => (mem_sdiff.mp hz).2
    (mem_biUnion.mpr ⟨u,hu,(mem_pClosedNbhd_overlap I _ _).mpr
      ⟨e,(bound z (out z hz)).trans (yu.le.trans (I.hlr u))⟩⟩)
  obtain ⟨r,hr,hr'⟩ := exists_between zu
  refine isCleanSep_of_cutpoint I _ _ _ r
    (disjoint_left.mpr fun _ e g => (mem_sdiff.mp e).2 (mem_sdiff.mp g).1)
    (disjoint_left.mpr fun _ e => (mem_sdiff.mp e).2)
    (disjoint_left.mpr fun b => out b) ?_
    (fun b hb => (k _ hb).trans_lt hr) ?_ (fun b hb => hr'.trans_le (h b hb))
  · ext b
    simp only [mem_union,outside,rim,mem_sdiff,mem_univ,true_and]
    tauto
  intro t ht
  obtain ⟨m,nt⟩ := mem_sdiff.mp ht
  obtain ⟨b,hb,he⟩ := mem_biUnion.mp m
  exact ⟨(bound t nt).trans ((k y c.off).trans hr.le),
    hr'.le.trans ((h b hb).trans ((mem_pClosedNbhd_overlap I _ _).mp he).1)⟩

lemma Crossing.remote (c : Crossing I a y) (hv : ∀ u, I.l u ≤ I.l v) :
    RemoteIn G (outerSet G a) v := by
  intro t ht e z hz _
  have nt := (mem_sdiff.mp ht).2
  have l := le_of_not_gt (mt (c.test t).mpr nt)
  exact (I.hadj _ _).mpr ⟨fun he => nt (he.symm ▸ hz),
    l.trans (((c.test z).mp hz).le.trans (I.hlr z)),(hv z).trans ((I.hadj _ _).mp e).2.1⟩

end
end HKOSNoFlanks

/- A matched deletion and a matched annotated piece suffice at a large end. -/
namespace HKOSNoFlanks
noncomputable section
open SimpleGraph ReconstructionConjecture Finset
open scoped Classical

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {I : PIntervalRep G} {J : PIntervalRep H}
  {a b v d e w : Fin n} {F T : Finset (Fin n)}

lemma remote_of_annot (h : AnnotIso G H F (rim G F) T (rim H T))
    (_hv : v ∈ F) (hw : w ∈ T) (r : RemoteIn G F v)
    (sz : (G.neighborFinset v ∩ rim G F).card = (H.neighborFinset w ∩ rim H T).card) :
    RemoteIn H T w := by
  obtain ⟨f,adj,m,_⟩ := h
  let S := G.neighborFinset v ∩ rim G F
  let U := (rim H T).filter fun c => ∀ u ∈ T, H.Adj c u
  have sub : U ⊆ H.neighborFinset w ∩ rim H T := by
    intro c hc
    obtain ⟨hc,e⟩ := mem_filter.mp hc
    exact mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr (e w hw).symm,hc⟩
  let lift (c : ↥S) : ↥(F ∪ rim G F) := ⟨c.val,mem_union_right _ (mem_inter.mp c.property).2⟩
  have inU (c : ↥S) : (f (lift c)).val ∈ U := by
    obtain ⟨hc,hr⟩ := mem_inter.mp c.property
    refine mem_filter.mpr ⟨(m _).mp hr,?_⟩
    intro u hu
    let y : ↥(T ∪ rim H T) := ⟨u,mem_union_left _ hu⟩
    obtain ⟨x,hx⟩ := f.surjective y
    have k : x.val ∈ F := (mem_union.mp x.property).resolve_right fun e => by
      have g := (m x).mp e
      rw [hx] at g
      exact (mem_sdiff.mp g).2 hu
    change H.Adj _ y.val
    rw [← hx,← adj]
    have he := (mem_neighborFinset _ _ _).mp hc
    by_cases eq : x.val = v
    · rw [eq]; exact he.symm
    exact r _ hr he _ k eq
  let g : ↥S → ↥U := fun c => ⟨_,inU c⟩
  have inj : Function.Injective g := by
    intro x y he
    have hxy : f (lift x) = f (lift y) := Subtype.ext (congrArg (fun t : ↥U => t.val) he)
    have eq : lift x = lift y := f.injective hxy
    exact Subtype.ext (congrArg (fun t : ↥(F ∪ rim G F) => t.val) eq)
  have le : S.card ≤ U.card := by simpa using Fintype.card_le_of_injective g inj
  have eq := eq_of_subset_of_card_le sub (sz.symm.le.trans le)
  intro c hc e u hu _
  have he : c ∈ U := eq.symm ▸ mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr e,hc⟩
  exact (mem_filter.mp he).2 u hu

theorem outer_glue (hn : 4 ≤ n) (σ : Fin n ≃ Fin n)
    (cards : ∀ v, Nonempty (cardGraph G v ≃g cardGraph H (σ v)))
    (p : Peel I a b v) (q : Peel J d e (σ v))
    (hp : 2 ≤ (outerSet G a).card) (hq : 2 ≤ (outerSet H d).card)
    (late : ∀ u, I.l u ≤ I.l v)
    (ann : AnnotIso G H (outerSet G a) (rim G (outerSet G a)) (outerSet H d) (rim H (outerSet H d)))
    (f : cardGraph G v ≃g cardGraph H (σ v))
    (m : ∀ z : away v, z.val ∈ outerSet G a ↔ (f z).val ∈ outerSet H d) :
    Nonempty (G ≃g H) := by
  obtain ⟨y,c⟩ := p.top.crossing (p.base.proper a)
  obtain ⟨y',c'⟩ := q.top.crossing (q.base.proper d)
  have hv := outerSet_mem.mpr p.mem
  have hw := outerSet_mem.mpr q.mem
  have deg := kelly_degrees_eq (by omega) G H σ cards
  have sz := nbhd_R1_card_eq_of_annot (isCleanSep_swap c.cut) (isCleanSep_swap c'.cut)
    ann hv hw (deg v) f m
  have rv := c.remote late
  have rw' := remote_of_annot ann hv hw rv sz
  have e' := patch_map f (.inr (rv.covers hv hp)) (.inr (rw'.covers hw hq)) m
  refine reconst_by_sep c.cut c'.cut ?_ ann
  refine distant_vertex_lemma c.cut c'.cut c.witness c'.witness hv hw rv rw'
    (kelly_nbhd_deg_count_eq (by omega) G H σ cards v) f ?_ ?_
  · intro z
    rw [outside,outside,mem_sdiff,mem_sdiff,e',and_iff_right (mem_univ _),
      and_iff_right (mem_univ _)]
  intro z
  rw [rim,rim,mem_sdiff,mem_sdiff,e',m]

end
end HKOSNoFlanks

/- Recognition of the end that lost its maximum class. -/
namespace HKOSNoFlanks
noncomputable section
open SimpleGraph ReconstructionConjecture Finset
open scoped Classical

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {G : SimpleGraph V} {H : SimpleGraph W} {I : PIntervalRep G} {a b d : V}

/-- A one-sided vertex just below maximum degree, with a closed neighborhood
that is contained in no maximum closed neighborhood. -/
structure LowerEnd (G : SimpleGraph V) (a : V) : Prop where
  degree : G.degree a = pMaxDeg G - 1
  side : ∀ x ∉ pClosedNbhd G a, ∀ y ∉ pClosedNbhd G a, pSideEqv G {a} x y
  free : ∀ b ∈ pVmax G, ¬ pClosedNbhd G a ⊆ pClosedNbhd G b

lemma LowerEnd.map (h : LowerEnd G a) (f : G ≃g H) : LowerEnd H (f a) := by
  refine ⟨by rw [f.degree_eq,← pMaxDeg_iso f,h.degree],?_,?_⟩
  · intro u hu v hv
    obtain ⟨x,rfl⟩ := f.surjective u
    obtain ⟨y,rfl⟩ := f.surjective v
    simpa only [image_singleton] using (pSideEqv_iso f {a} x y).mp
      (h.side x (mt (mem_pClosedNbhd_iso f a x).mp hu) y (mt (mem_pClosedNbhd_iso f a y).mp hv))
  intro u hu sub
  obtain ⟨b,rfl⟩ := f.surjective u
  exact h.free b ((mem_pVmax_iso f _).mpr hu) fun x hx =>
    (mem_pClosedNbhd_iso f _ _).mpr (sub ((mem_pClosedNbhd_iso f _ _).mp hx))

lemma LowerEnd.right (h : LowerEnd G a) (hc : G.Connected) (hb : RightMax (pReflect I) b) :
    ∀ y, I.l y ≤ I.r a := by
  by_cases l : ∀ z, I.l a ≤ I.r z
  · exfalso
    have sub : pClosedNbhd G a ⊆ pClosedNbhd G b ∨ pClosedNbhd G b ⊆ pClosedNbhd G a := by
      rcases le_total (I.r a) (I.r b) with hab|hab
      · exact .inl fun x hx => (mem_pClosedNbhd_overlap I _ _).mpr ⟨neg_le_neg_iff.mp (hb.2 x),
          ((mem_pClosedNbhd_overlap I _ _).mp hx).2.trans hab⟩
      exact .inr fun x hx => (mem_pClosedNbhd_overlap I _ _).mpr ⟨l x,
          ((mem_pClosedNbhd_overlap I _ _).mp hx).2.trans hab⟩
    exact h.free b hb.1 (sub.elim id fun e => (max_closed_eq hb.1 e).symm.subset)
  push Not at l
  obtain ⟨z,hz⟩ := l
  intro y
  by_contra! hy
  have g := lem_flanks_sideEqv I hc (singleton_nonempty a) (singleton_connected G a)
  exact g.2.2.2 ⟨a,mem_singleton_self _,h.degree.ge⟩ z (by simp [hz]) y (by simp [hy])
    (h.side z (fun e => hz.not_ge ((mem_pClosedNbhd_overlap I _ _).mp e).1)
      y (fun e => hy.not_ge ((mem_pClosedNbhd_overlap I _ _).mp e).2))

lemma LowerEnd.twins (h : LowerEnd G a) (k : LowerEnd G d)
    (hc : G.Connected) (hb : RightMax (pReflect I) b) :
    pClosedNbhd G a = pClosedNbhd G d := by
  have sz : (pClosedNbhd G a).card = (pClosedNbhd G d).card := by
    rw [closed_card,closed_card,h.degree,k.degree]
  rcases le_total (I.l a) (I.l d) with e | e
  · exact (eq_of_subset_of_card_le (fun x hx => (mem_pClosedNbhd_overlap I a x).mpr
      ⟨e.trans ((mem_pClosedNbhd_overlap I d x).mp hx).1,h.right hc hb x⟩) sz.le).symm
  exact eq_of_subset_of_card_le (fun x hx => (mem_pClosedNbhd_overlap I d x).mpr
    ⟨e.trans ((mem_pClosedNbhd_overlap I a x).mp hx).1,k.right hc hb x⟩) sz.ge

lemma LowerEnd.make (hc : G.Connected) (deg : G.degree a = pMaxDeg G - 1)
    (r : ∀ y, I.l y ≤ I.r a)
    (free : ∀ b ∈ pVmax G, ¬ pClosedNbhd G a ⊆ pClosedNbhd G b) :
    LowerEnd G a := by
  have left (x : V) (hx : x ∉ pClosedNbhd G a) : I.r x < I.l a :=
    lt_of_not_ge fun e => hx ((mem_pClosedNbhd_overlap I _ _).mpr ⟨e,r x⟩)
  have h := lem_flanks_sideEqv I hc (singleton_nonempty a) (singleton_connected G a)
  exact ⟨deg,fun x hx y hy => h.2.1 x (by simp [left x hx]) y (by simp [left y hy]),free⟩

end
end HKOSNoFlanks

/- Matched large outsider deletions determine the remaining outsiders on both sides. -/
namespace HKOSNoFlanks
noncomputable section
open SimpleGraph ReconstructionConjecture Finset
open scoped Classical

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {I : PIntervalRep G} {J : PIntervalRep H}
  {a b v d e w : Fin n}

lemma Peel.dropped (p : Peel I a b v) (large : 2 ≤ (outerSet G a).card) :
    LowerEnd (cardGraph G v) ⟨a,p.ne⟩ := by
  let A : away v := ⟨a,p.ne⟩
  have h : G.Adj v a := ((mem_pClosedNbhd G _ _).mp (closed_symm p.mem.mem)).resolve_left p.ne
  refine LowerEnd.make (I := cardRep I v) p.conn ?_ (fun y => p.top.2 y.val) ?_
  · have eq : G.degree a = pMaxDeg G := (mem_filter.mp p.top.1).2
    exact (degree_induce_compl G v A).trans ((if_pos h).trans (by rw [p.delta]; exact congrArg (· - 1) eq))
  intro s hs sub
  obtain ⟨u,hu⟩ := p.rest large
  have ha := (closed_induce_iff (G := G) A u).mpr (outerSet_mem.mp hu).mem
  exact ((mem_pF2 _ _).mp (p.exposed u hu) s hs).not_ge
    ((mem_pClosedNbhd_overlap (cardRep I v) s u).mp (sub ha)).2

lemma Peel.remain (p : Peel I a b v) (u : away v) :
    u.val ∈ outerSet G a ↔ OuterAt (cardGraph G v) ⟨a,p.ne⟩ u := by
  rw [outerSet_mem]
  refine ⟨fun h => OuterAt.induce (G := G) (a := ⟨a,p.ne⟩) (o := u) h,?_⟩
  intro h t ht z hz
  by_cases et : t = v
  · subst t; exact p.mem _ (closed_self _ _) hz
  by_cases ez : z = v
  · subst z; exact p.mem.mem
  let T : away v := ⟨t,et⟩
  let Z : away v := ⟨z,ez⟩
  exact (closed_induce_iff (G := G) (⟨a,p.ne⟩ : away v) Z).mp
    (h T ((closed_induce_iff (G := G) u T).mpr ht) ((closed_induce_iff (G := G) T Z).mpr hz))

lemma Peel.matching (p : Peel I a b v) (q : Peel J d e w)
    (hp : 2 ≤ (outerSet G a).card) (hq : 2 ≤ (outerSet H d).card)
    (f : cardGraph G v ≃g cardGraph H w) (z : away v) :
    z.val ∈ outerSet G a ↔ (f z).val ∈ outerSet H d := by
  have he := ((p.dropped hp).map f).twins (q.dropped hq) q.conn q.left
  rw [p.remain, q.remain, outerAt_iso f]
  simp only [OuterAt,he]

theorem large_end (hn : 4 ≤ n) (σ : Fin n ≃ Fin n)
    (cards : ∀ v, Nonempty (cardGraph G v ≃g cardGraph H (σ v)))
    (p : Peel I a b v) (q : Peel J d e (σ v))
    (hp : 2 ≤ (outerSet G a).card) (hq : 2 ≤ (outerSet H d).card)
    (late : ∀ u, I.l u ≤ I.l v)
    (ann : AnnotIso G H (outerSet G a) (rim G (outerSet G a)) (outerSet H d) (rim H (outerSet H d))) :
    Nonempty (G ≃g H) := by
  obtain ⟨f⟩ := cards v
  exact outer_glue hn σ cards p q hp hq late ann f (p.matching q hp hq f)

end
end HKOSNoFlanks

/- Reconstruct from two large classes once the deck matches large outsider deletions. -/
namespace HKOSNoFlanks
noncomputable section
open SimpleGraph ReconstructionConjecture Finset
open scoped Classical

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {I : PIntervalRep G} {J : PIntervalRep H}
  {a b v d e w : Fin n}

def LargeAt (G : SimpleGraph (Fin n)) (v : Fin n) : Prop :=
  ∃ a, EndMax G a ∧ v ∈ outerSet G a ∧ 2 ≤ (outerSet G a).card

lemma outer_twins (ha : RightMax I a) (hb : RightMax I b) : outerSet G a = outerSet G b := by
  ext u
  simp only [outerSet_mem,OuterAt,ha.twins hb]

lemma LargeAt.cases (h : LargeAt G v) (g : Bare I) (ha : RightMax I a)
    (hb : RightMax (pReflect I) b) :
    (v ∈ outerSet G a ∧ 2 ≤ (outerSet G a).card) ∨
    (v ∈ outerSet G b ∧ 2 ≤ (outerSet G b).card) := by
  obtain ⟨u,hu,hv,sz⟩ := h
  rcases hu.either I g.conn with k|k
  · rw [outer_twins k ha] at hv sz
    exact .inl ⟨hv,sz⟩
  · rw [outer_twins k hb] at hv sz
    exact .inr ⟨hv,sz⟩

lemma LargeAt.orient (h : LargeAt G v) (g : Bare I) :
    ∃ (J : PIntervalRep G) (a b : Fin n), Peel J a b v ∧ 2 ≤ (outerSet G a).card := by
  obtain ⟨a,ha⟩ := g.maximum
  obtain ⟨b,hb⟩ := g.reverse.maximum
  rcases h.cases g ha hb with k|k
  · exact ⟨I,a,b,⟨g,ha,hb,outerSet_mem.mp k.1⟩,k.2⟩
  · have ha' : RightMax (pReflect (pReflect I)) a :=
      ⟨ha.1, fun x => neg_le_neg (neg_le_neg (ha.2 x))⟩
    exact ⟨pReflect I,b,a,⟨g.reverse,hb,ha',outerSet_mem.mp k.1⟩,k.2⟩

lemma Peel.size_eq (p : Peel I a b v) (q : Peel J d e w)
    (hp : 2 ≤ (outerSet G a).card) (hq : 2 ≤ (outerSet H d).card)
    (f : cardGraph G v ≃g cardGraph H w) :
    (outerSet G a).card = (outerSet H d).card := by
  have h : ((outerSet G a).erase v).card = ((outerSet H d).erase w).card := by
    refine card_bij (fun u hu => (f ⟨u,(mem_erase.mp hu).1⟩).val) ?_ ?_ ?_
    · intro u hu
      let U : away v := ⟨u,(mem_erase.mp hu).1⟩
      exact mem_erase.mpr ⟨(f U).property,(p.matching q hp hq f U).mp (mem_erase.mp hu).2⟩
    · intro x hx y hy eq
      have he : (⟨x,(mem_erase.mp hx).1⟩ : away v) = ⟨y,(mem_erase.mp hy).1⟩ :=
        f.injective (Subtype.ext eq)
      exact Subtype.ext_iff.mp he
    intro u hu
    let U : away w := ⟨u,(mem_erase.mp hu).1⟩
    obtain ⟨z,hz⟩ := f.surjective U
    have he : (f z).val = u := congrArg Subtype.val hz
    exact ⟨z.val,mem_erase.mpr ⟨z.property,(p.matching q hp hq f z).mpr
      (by rw [he];exact (mem_erase.mp hu).2)⟩,he⟩
  rw [card_erase_of_mem (outerSet_mem.mpr p.mem),card_erase_of_mem (outerSet_mem.mpr q.mem)] at h
  omega

theorem two_large (data : NoFlanks G H) (ha : RightMax data.I a)
    (hb : RightMax (pReflect data.I) b)
    (sa : 2 ≤ (outerSet G a).card) (sb : 2 ≤ (outerSet G b).card)
    (matchL : ∀ u, LargeAt G u → LargeAt H (data.σ u)) :
    Nonempty (G ≃g H) := by
  let : Nonempty (Fin n) := ⟨a⟩
  obtain ⟨v,_,hv⟩ := exists_max_image _ data.I.l univ_nonempty
  have late (u : Fin n) := hv u (mem_univ _)
  have p : Peel data.I a b v := ⟨data.g,ha,hb,ha.outer_latest late⟩
  have hv' := outerSet_mem.mpr p.mem
  obtain ⟨J,d,e,q,sd⟩ := (matchL v ⟨a,ha.endMax data.g.conn,hv',sa⟩).orient data.h
  have ex : ∃ u ∈ outerSet G b, data.σ u ∉ outerSet H d := by
    by_contra! k
    have inc : (outerSet G b).image data.σ ⊆ outerSet H d := image_subset_iff.mpr k
    obtain ⟨u,hu⟩ := hb.outer_nonempty
    have su := inc (mem_image_of_mem data.σ hu)
    have p' : Peel (pReflect data.I) b a u :=
      ⟨data.g.reverse,hb,⟨ha.1,fun z => neg_le_neg (neg_le_neg (ha.2 z))⟩,outerSet_mem.mp hu⟩
    have q' : Peel J d e (data.σ u) := ⟨q.base,q.top,q.opp,outerSet_mem.mp su⟩
    obtain ⟨g⟩ := data.cards u
    have h := p'.size_eq q' sb sd g
    have eq := eq_of_subset_of_card_le inc (by rw [card_image_of_injective _ data.σ.injective,h])
    have inside : data.σ v ∈ (outerSet G b).image data.σ :=
      eq.symm ▸ outerSet_mem.mpr q.mem
    obtain ⟨x,hx,he⟩ := mem_image.mp inside
    exact p.off (outerSet_mem.mp (data.σ.injective he ▸ hx : v ∈ outerSet G b)).mem
  obtain ⟨u,hu,k⟩ := ex
  have l := matchL u ⟨b,hb.endMax data.g.conn,hu,sb⟩
  obtain ⟨su,se⟩ := (l.cases q.base q.top q.opp).resolve_left fun he => k he.1
  have p' : Peel (pReflect data.I) b a u :=
    ⟨data.g.reverse,hb,⟨ha.1,fun z => neg_le_neg (neg_le_neg (ha.2 z))⟩,outerSet_mem.mp hu⟩
  have q' : Peel (pReflect J) e d (data.σ u) :=
    ⟨q.base.reverse,q.opp,⟨q.top.1,fun z => neg_le_neg (neg_le_neg (q.top.2 z))⟩,outerSet_mem.mp su⟩
  obtain ⟨g⟩ := data.cards u
  exact large_end data.hn data.σ data.cards p q sa sd late (p'.opposite q' sb se g)

end
end HKOSNoFlanks

/- Count distinct closed neighborhoods at the maximum, including after deletion. -/
namespace HKOSNoFlanks
noncomputable section
open SimpleGraph ReconstructionConjecture Finset
open scoped Classical

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {K : SimpleGraph V} {L : SimpleGraph W}

def peaks (K : SimpleGraph V) : Finset (Finset V) := (pVmax K).image (pClosedNbhd K)

lemma peaks_mem {S : Finset V} :
    S ∈ peaks K ↔ ∃ x ∈ pVmax K, pClosedNbhd K x = S := mem_image

lemma peaks_iso (f : K ≃g L) : (peaks K).card = (peaks L).card := by
  have h (x : V) : (pClosedNbhd K x).image f = pClosedNbhd L (f x) := by
    ext y
    obtain ⟨u,rfl⟩ := f.surjective y
    rw [← mem_pClosedNbhd_iso f]
    exact ⟨fun e => by obtain ⟨z,hz,hzu⟩ := mem_image.mp e; exact f.injective hzu ▸ hz,
      mem_image_of_mem f⟩
  have eq : (peaks K).image (Finset.image f) = peaks L := by
    ext S
    constructor
    · intro e
      obtain ⟨T,m,rfl⟩ := mem_image.mp e
      obtain ⟨x,hx,rfl⟩ := peaks_mem.mp m
      exact peaks_mem.mpr ⟨_,(mem_pVmax_iso f x).mp hx,(h x).symm⟩
    intro e
    obtain ⟨y,hy,rfl⟩ := peaks_mem.mp e
    obtain ⟨x,rfl⟩ := f.surjective y
    exact mem_image.mpr ⟨_,peaks_mem.mpr ⟨x,(mem_pVmax_iso f x).mpr hy,rfl⟩,h x⟩
  rw [← eq,card_image_of_injective _ (Finset.image_injective f.injective)]

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {I : PIntervalRep G} {a b v : Fin n}

lemma peaks_card (h : pMaxDeg (cardGraph G v) = pMaxDeg G) :
    (peaks (cardGraph G v)).card = ((peaks G).filter fun S => v ∉ S).card := by
  let i : away v → Fin n := Subtype.val
  have hi : Function.Injective i := Subtype.val_injective
  have he (x : away v) (hx : v ∉ pClosedNbhd G x.val) :
      (pClosedNbhd (cardGraph G v) x).image i = pClosedNbhd G x.val := by
    ext y
    constructor
    · intro e
      obtain ⟨z,hz,rfl⟩ := mem_image.mp e
      exact (closed_induce_iff (G := G) x z).mp hz
    intro hy
    have ne : y ≠ v := fun e => hx (e ▸ hy)
    exact mem_image.mpr ⟨⟨y,ne⟩,(closed_induce_iff (G := G) x ⟨y,ne⟩).mpr hy,rfl⟩
  have eq : (peaks (cardGraph G v)).image (Finset.image i) =
      (peaks G).filter fun S => v ∉ S := by
    ext S
    constructor
    · intro e
      obtain ⟨T,m,rfl⟩ := mem_image.mp e
      obtain ⟨x,hx,rfl⟩ := peaks_mem.mp m
      obtain ⟨hm,hn⟩ := (keep_max h _).mp hx
      have miss : v ∉ pClosedNbhd G x.val := fun t =>
        hn (((mem_pClosedNbhd G _ _).mp (closed_symm t)).resolve_left x.property)
      rw [he x miss]
      exact mem_filter.mpr ⟨peaks_mem.mpr ⟨_,hm,rfl⟩,miss⟩
    intro e
    obtain ⟨m,miss⟩ := mem_filter.mp e
    obtain ⟨x,hx,rfl⟩ := peaks_mem.mp m
    have ne : x ≠ v := fun t => miss (t ▸ closed_self _ _)
    let z : away v := ⟨x,ne⟩
    have hz : z ∈ pVmax (cardGraph G v) := (keep_max h _).mpr
      ⟨hx,fun t => miss ((mem_pClosedNbhd G _ _).mpr (.inr t.symm))⟩
    exact mem_image.mpr ⟨_,peaks_mem.mpr ⟨z,hz,rfl⟩,he z miss⟩
  rw [← eq,card_image_of_injective _ (Finset.image_injective hi)]

def losses (G : SimpleGraph (Fin n)) (v : Fin n) := (peaks G).filter fun S => v ∈ S

lemma loss_count (h : pMaxDeg (cardGraph G v) = pMaxDeg G) :
    (losses G v).card + (peaks (cardGraph G v)).card = (peaks G).card := by
  rw [peaks_card h]
  exact card_filter_add_card_filter_not _

lemma Peel.loss (p : Peel I a b v) : losses G v = {pClosedNbhd G a} := by
  ext S
  rw [losses,mem_filter,mem_singleton]
  constructor
  · rintro ⟨hm,h⟩
    obtain ⟨x,hx,rfl⟩ := peaks_mem.mp hm
    exact (p.mem.max_iff hx).mp (closed_symm h)
  rintro rfl
  exact ⟨peaks_mem.mpr ⟨a,p.top.1,rfl⟩,p.mem.mem⟩

end
end HKOSNoFlanks

/- The deck determines the number of maximum twin classes and the number lost. -/
namespace HKOSNoFlanks
noncomputable section
open SimpleGraph ReconstructionConjecture Finset
open scoped Classical

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {I : PIntervalRep G} {J : PIntervalRep H}
  {a b v d e w : Fin n}

def NoFlanks.rev (D : NoFlanks G H) : NoFlanks H G where
  hn := D.hn
  I := D.J
  J := D.I
  g := D.h
  h := D.g
  maxG := D.maxG.trans_eq D.delta
  delta := D.delta.symm
  σ := D.σ.symm
  cards := by
    intro y
    obtain ⟨x,rfl⟩ := D.σ.surjective y
    rw [D.σ.symm_apply_apply]
    exact (D.cards x).map fun f => f.symm

lemma NoFlanks.degree (D : NoFlanks G H) (v : Fin n) :
    G.degree v = H.degree (D.σ v) :=
  kelly_degrees_eq (le_trans (by decide) D.hn) G H D.σ D.cards v

lemma NoFlanks.card_delta (D : NoFlanks G H)
    (h : pMaxDeg (cardGraph G v) = pMaxDeg G) :
    pMaxDeg (cardGraph H (D.σ v)) = pMaxDeg H := by
  obtain ⟨f⟩ := D.cards v
  exact (pMaxDeg_iso f).symm.trans (h.trans D.delta)

lemma NoFlanks.peak_le (D : NoFlanks G H) : (peaks G).card ≤ (peaks H).card := by
  obtain ⟨a,ha⟩ := D.g.maximum
  obtain ⟨b,hb⟩ := D.g.reverse.maximum
  obtain ⟨v,hv⟩ := ha.outer_nonempty
  have p : Peel D.I a b v := ⟨D.g,ha,hb,outerSet_mem.mp hv⟩
  have h := kelly_nbhd_deg_count_eq (le_trans (by decide) D.hn) G H D.σ D.cards v (pMaxDeg G)
  have pos : 0 < ((G.neighborFinset v).filter fun u => G.degree u = pMaxDeg G).card :=
    card_pos.mpr ⟨a,mem_filter.mpr ⟨(mem_neighborFinset _ _ _).mpr
      (((mem_pClosedNbhd _ _ _).mp (closed_symm p.mem.mem)).resolve_left p.ne),
      (mem_filter.mp ha.1).2⟩⟩
  rw [h,D.delta] at pos
  obtain ⟨y,hy⟩ := card_pos.mp pos
  obtain ⟨hy1,hy2⟩ := mem_filter.mp hy
  have m : y ∈ pVmax H := mem_filter.mpr ⟨mem_univ _,hy2⟩
  have hit : 0 < (losses H (D.σ v)).card :=
    card_pos.mpr ⟨_,mem_filter.mpr ⟨peaks_mem.mpr ⟨y,m,rfl⟩,
      (mem_pClosedNbhd H _ _).mpr (.inr ((mem_neighborFinset _ _ _).mp hy1).symm)⟩⟩
  obtain ⟨f⟩ := D.cards v
  rw [← loss_count p.delta,← loss_count (D.card_delta p.delta),peaks_iso f,p.loss,card_singleton]
  exact Nat.add_le_add_right hit _

lemma NoFlanks.peak_eq (D : NoFlanks G H) : (peaks G).card = (peaks H).card :=
  le_antisymm D.peak_le D.rev.peak_le

lemma NoFlanks.loss_eq (D : NoFlanks G H) (h : pMaxDeg (cardGraph G v) = pMaxDeg G) :
    (losses G v).card = (losses H (D.σ v)).card := by
  obtain ⟨f⟩ := D.cards v
  have t := D.peak_eq
  rw [← loss_count h,← loss_count (D.card_delta h),peaks_iso f] at t
  exact Nat.add_right_cancel t

lemma NoFlanks.peel_loss (D : NoFlanks G H) (p : Peel I a b v) :
    (losses H (D.σ v)).card = 1 := by
  rw [← D.loss_eq p.delta,p.loss,card_singleton]

end
end HKOSNoFlanks

/- A card with an exposed lower end and just one lost class must have hit an end. -/
namespace HKOSNoFlanks
noncomputable section
open SimpleGraph ReconstructionConjecture Finset
open scoped Classical

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {I : PIntervalRep G} {J : PIntervalRep H}
  {a b v d e w : Fin n}

lemma LowerEnd.conflict {V : Type} [Fintype V] [DecidableEq V] {K : SimpleGraph V}
    {T : PIntervalRep K} {x y z : V} (h : LowerEnd K z) (hc : K.Connected)
    (hx : RightMax T x) (hy : RightMax (pReflect T) y) : False := by
  apply h.free x hx.1
  rcases le_total (T.l x) (T.l z) with l|l
  · exact fun t ht => (mem_pClosedNbhd_overlap T _ _).mpr
      ⟨l.trans ((mem_pClosedNbhd_overlap T _ _).mp ht).1,hx.2 t⟩
  exact (max_closed_eq hx.1 (b := z) fun t ht => (mem_pClosedNbhd_overlap T _ _).mpr
    ⟨l.trans ((mem_pClosedNbhd_overlap T _ _).mp ht).1,h.right hc hy t⟩).symm.subset

structure OneLoss (I : PIntervalRep G) (a b v : Fin n) : Prop where
  base : Bare I
  top : RightMax I a
  opp : RightMax (pReflect I) b
  low : G.degree v < pMaxDeg G
  hit : v ∈ pClosedNbhd G a
  only : losses G v = {pClosedNbhd G a}

lemma OneLoss.ne (p : OneLoss I a b v) : a ≠ v :=
  fun t => p.low.ne (t ▸ (mem_filter.mp p.top.1).2)

lemma OneLoss.miss (p : OneLoss I a b v) {s : Fin n} (hs : s ∈ pVmax G)
    (diff : pClosedNbhd G s ≠ pClosedNbhd G a) : v ∉ pClosedNbhd G s := by
  intro h
  have m : pClosedNbhd G s ∈ losses G v := mem_filter.mpr ⟨peaks_mem.mpr ⟨_,hs,rfl⟩,h⟩
  rw [p.only,mem_singleton] at m
  exact diff m

lemma OneLoss.off (p : OneLoss I a b v) : v ∉ pClosedNbhd G b :=
  p.miss p.opp.1 (p.base.distinct p.top p.opp)

lemma OneLoss.other (p : OneLoss I a b v) : b ≠ v :=
  fun e => p.off ((mem_pClosedNbhd _ _ _).mpr (.inl e.symm))

lemma OneLoss.delta (p : OneLoss I a b v) : pMaxDeg (cardGraph G v) = pMaxDeg G :=
  max_of_survivor p.opp.1 p.off

lemma OneLoss.left (p : OneLoss I a b v) :
    RightMax (pReflect (cardRep I v)) ⟨b,p.other⟩ :=
  ⟨(keep_max p.delta _).mpr ⟨p.opp.1,fun h => p.off ((mem_pClosedNbhd _ _ _).mpr (.inr h.symm))⟩,
    fun x => p.opp.2 x.val⟩

lemma OneLoss.orient (g : Bare I) (low : G.degree v < pMaxDeg G)
    (m : (losses G v).card = 1) (hc : (cardGraph G v).Connected)
    {z : away v} (h : LowerEnd (cardGraph G v) z) :
    ∃ (T : PIntervalRep G) (x y : Fin n), OneLoss T x y v := by
  have only (x : Fin n) (hx : x ∈ pVmax G) (hv : v ∈ pClosedNbhd G x) :
      losses G v = {pClosedNbhd G x} := by
    obtain ⟨S,hS⟩ := card_eq_one.mp m
    have hs : pClosedNbhd G x ∈ losses G v := mem_filter.mpr ⟨peaks_mem.mpr ⟨_,hx,rfl⟩,hv⟩
    rw [hS,mem_singleton] at hs
    rw [hS,hs]
  obtain ⟨a,ha⟩ := g.maximum
  obtain ⟨b,hb⟩ := g.reverse.maximum
  by_cases l : v ∈ pClosedNbhd G a
  · exact ⟨I,a,b,g,ha,hb,low,l,only a ha.1 l⟩
  by_cases r : v ∈ pClosedNbhd G b
  · exact ⟨pReflect I,b,a,g.reverse,hb,⟨ha.1,fun x => neg_le_neg (neg_le_neg (ha.2 x))⟩,
      low,r,only b hb.1 r⟩
  have stay (s : Fin n) (hs : s ∈ pVmax G) (hv : v ∉ pClosedNbhd G s) :
      ∃ u ∈ pVmax (cardGraph G v), u.val = s := by
    have ne : s ≠ v := fun e => hv ((mem_pClosedNbhd _ _ _).mpr (.inl e.symm))
    exact ⟨⟨s,ne⟩,(keep_max (max_of_survivor hs hv) _).mpr
      ⟨hs,fun e => hv ((mem_pClosedNbhd _ _ _).mpr (.inr e.symm))⟩,rfl⟩
  obtain ⟨x,hx,hxe⟩ := stay _ ha.1 l
  obtain ⟨y,hy,hye⟩ := stay _ hb.1 r
  exact (h.conflict (T := cardRep I v) hc (x := x) (y := y)
    ⟨hx,fun u => show I.l u.val ≤ I.r x.val by rw [hxe]; exact ha.2 _⟩
    ⟨hy,fun u => show -I.r u.val ≤ -I.l y.val by rw [hye]; exact hb.2 _⟩).elim

end
end HKOSNoFlanks

/- A singleton end would expose another maximum. The hit end must therefore be large. -/
namespace HKOSNoFlanks
noncomputable section
open SimpleGraph ReconstructionConjecture Finset
open scoped Classical

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {I : PIntervalRep G} {J : PIntervalRep H}
  {a b v d e w : Fin n}

lemma OneLoss.single (p : OneLoss I a b v) (s : outerSet G a = {w}) : v = w := by
  obtain ⟨y,c⟩ := p.top.crossing (p.base.proper a)
  obtain ⟨hm,t,ht,eq⟩ := c.singleton s
  have diff : pClosedNbhd G y ≠ pClosedNbhd G a := by
    intro e
    apply ht
    rw [← e,eq]
    exact mem_insert_self _ _
  by_contra h
  apply p.miss hm diff
  rw [eq]
  exact mem_insert_of_mem (mem_erase.mpr ⟨h,p.hit⟩)

lemma OneLoss.large (p : OneLoss I a b v) (hc : (cardGraph G v).Connected)
    {z : away v} (h : LowerEnd (cardGraph G v) z) :
    2 ≤ (outerSet G a).card := by
  have pos := card_pos.mpr p.top.outer_nonempty
  by_contra! k
  obtain ⟨w,hw⟩ := card_eq_one.mp (show (outerSet G a).card = 1 by omega)
  have eq := p.single hw
  subst w
  have q : Peel I a b v := ⟨p.base,p.top,p.opp,outerSet_mem.mp (by rw [hw];simp)⟩
  obtain ⟨u,hu⟩ := q.next hw
  exact h.conflict hc hu p.left

lemma OneLoss.dropped (p : OneLoss I a b v) (hc : (cardGraph G v).Connected)
    (l : 2 ≤ (outerSet G a).card) : LowerEnd (cardGraph G v) ⟨a,p.ne⟩ := by
  let A : away v := ⟨a,p.ne⟩
  have h : G.Adj v a := ((mem_pClosedNbhd G _ _).mp (closed_symm p.hit)).resolve_left p.ne
  refine LowerEnd.make (I := cardRep I v) hc ?_ (fun y => p.top.2 y.val) ?_
  · have eq : G.degree a = pMaxDeg G := (mem_filter.mp p.top.1).2
    exact (degree_induce_compl G v A).trans ((if_pos h).trans (by rw [p.delta]; exact congrArg (· - 1) eq))
  intro s hs sub
  obtain ⟨u,hu,ne⟩ := exists_mem_ne l v
  let U : away v := ⟨u,ne⟩
  have ma := (closed_induce_iff (G := G) A U).mpr (outerSet_mem.mp hu).mem
  have ms := (closed_induce_iff (G := G) s U).mp (sub ma)
  obtain ⟨hm,hn⟩ := (keep_max p.delta s).mp hs
  have eq := ((outerSet_mem.mp hu).max_iff hm).mp (closed_symm ms)
  have hit : v ∈ pClosedNbhd G s.val := eq.symm ▸ p.hit
  exact hn (((mem_pClosedNbhd G _ _).mp (closed_symm hit)).resolve_left s.property)

lemma NoFlanks.force (D : NoFlanks G H) (p : Peel I a b v) (l : 2 ≤ (outerSet G a).card) :
    ∃ (T : PIntervalRep H) (x y : Fin n), OneLoss T x y (D.σ v) ∧ 2 ≤ (outerSet H x).card := by
  obtain ⟨f⟩ := D.cards v
  have low : H.degree (D.σ v) < pMaxDeg H := by
    rw [← D.degree,← D.delta]
    exact p.mem.lt p.base.conn (p.base.proper a)
  have hc := f.connected_iff.mp p.conn
  have h := (p.dropped l).map f
  obtain ⟨T,x,y,q⟩ := OneLoss.orient D.h low (D.peel_loss p) hc h
  exact ⟨T,x,y,q,q.large hc h⟩

end
end HKOSNoFlanks

/- Compare all surviving outsiders under the card isomorphism. -/
namespace HKOSNoFlanks
noncomputable section
open SimpleGraph ReconstructionConjecture Finset
open scoped Classical

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {I : PIntervalRep G} {J : PIntervalRep H}
  {a b v d e w : Fin n}

lemma outer_cases (g : Bare I) (ha : RightMax I a) (hb : RightMax (pReflect I) b) :
    v ∈ outsiders G ↔ v ∈ outerSet G a ∨ v ∈ outerSet G b := by
  rw [mem_outsiders]
  constructor
  · rintro ⟨x,hx,hv⟩
    rcases hx.either I g.conn with r|l
    · exact .inl (outer_twins r ha ▸ outerSet_mem.mpr hv)
    · exact .inr (outer_twins l hb ▸ outerSet_mem.mpr hv)
  rintro (h|h)
  · exact ⟨a,ha.endMax g.conn,outerSet_mem.mp h⟩
  exact ⟨b,hb.endMax g.conn,outerSet_mem.mp h⟩

lemma Peel.includes (p : Peel I a b v) (q : OneLoss J d e w)
    (hp : 2 ≤ (outerSet G a).card) (hq : 2 ≤ (outerSet H d).card)
    (f : cardGraph G v ≃g cardGraph H w) (z : away v)
    (hz : (f z).val ∈ outsiders H) : z.val ∈ outsiders G := by
  have hc := f.connected_iff.mp p.conn
  rcases (outer_cases q.base q.top q.opp).mp hz with r|l
  · have h := ((p.dropped hp).map f).twins (q.dropped hc hq) hc q.left
    apply (outer_cases p.base p.top p.opp).mpr
    left
    rw [p.remain,outerAt_iso f]
    have t : OuterAt (cardGraph H w) ⟨d,q.ne⟩ (f z) :=
      OuterAt.induce (G := H) (a := ⟨d,q.ne⟩) (o := f z) (outerSet_mem.mp r)
    simpa only [OuterAt,h] using t
  · apply (outer_cases p.base p.top p.opp).mpr
    right
    rw [← p.visible hp,outsiders_iso f,mem_outsiders]
    exact ⟨_,q.left.endMax hc,OuterAt.induce (G := H) (a := ⟨e,q.other⟩)
      (o := f z) (outerSet_mem.mp l)⟩

lemma Peel.compare (p : Peel I a b v) (q : OneLoss J d e w)
    (hp : 2 ≤ (outerSet G a).card) (hq : 2 ≤ (outerSet H d).card)
    (f : cardGraph G v ≃g cardGraph H w) :
    ((outsiders H).erase w).card ≤ ((outsiders G).erase v).card := by
  let S := (outsiders H).erase w
  let i (u : ↥S) : away w := ⟨u.val,(mem_erase.mp u.property).1⟩
  change S.card ≤ _
  rw [← card_attach]
  apply card_le_card_of_injOn (fun u : ↥S => (f.symm (i u)).val)
  · intro u _
    refine mem_erase.mpr ⟨(f.symm (i u)).property,p.includes q hp hq f _ ?_⟩
    rw [f.apply_symm_apply]
    exact (mem_erase.mp u.property).2
  intro x _ y _ eq
  have h : i x = i y := f.symm.injective (Subtype.ext eq)
  exact Subtype.ext (congrArg (fun t : away w => t.val) h)

lemma NoFlanks.out_le (D : NoFlanks G H) (h : LargeAt G v) :
    (outsiders H).card ≤ (outsiders G).card := by
  obtain ⟨T,x,y,p,hp⟩ := h.orient D.g
  obtain ⟨U,d,e,q,hq⟩ := D.force p hp
  obtain ⟨f⟩ := D.cards v
  have m := p.compare q hp hq f
  have hv : v ∈ outsiders G := (mem_outsiders _).mpr ⟨_,p.top.endMax p.base.conn,p.mem⟩
  have pos := card_pos.mpr (show (outsiders G).Nonempty from ⟨_,hv⟩)
  rw [card_erase_of_mem hv] at m
  by_cases he : D.σ v ∈ outsiders H
  · rw [card_erase_of_mem he] at m
    omega
  rw [erase_eq_of_notMem he] at m
  omega

end
end HKOSNoFlanks

/- Large outsider deletions match in both directions, giving HKOS Lemma 51 for two large ends. -/
namespace HKOSNoFlanks
noncomputable section
open SimpleGraph ReconstructionConjecture Finset
open scoped Classical

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {I : PIntervalRep G} {J : PIntervalRep H}
  {a b v d e w : Fin n}

lemma NoFlanks.outer_eq (D : NoFlanks G H) (h : LargeAt G v) :
    (outsiders G).card = (outsiders H).card := by
  obtain ⟨T,x,y,p,hp⟩ := h.orient D.g
  obtain ⟨U,d,e,q,hq⟩ := D.force p hp
  obtain ⟨u,hu⟩ := q.top.outer_nonempty
  have l : LargeAt H u := ⟨d,q.top.endMax q.base.conn,hu,hq⟩
  exact le_antisymm (D.rev.out_le l) (D.out_le h)

lemma NoFlanks.matches (D : NoFlanks G H) (v : Fin n) (h : LargeAt G v) :
    LargeAt H (D.σ v) := by
  obtain ⟨T,x,y,p,hp⟩ := h.orient D.g
  obtain ⟨U,d,e,q,hq⟩ := D.force p hp
  obtain ⟨f⟩ := D.cards v
  have m := p.compare q hp hq f
  have hv : v ∈ outsiders G := (mem_outsiders _).mpr ⟨_,p.top.endMax p.base.conn,p.mem⟩
  have pos := card_pos.mpr (show (outsiders G).Nonempty from ⟨_,hv⟩)
  have hw : D.σ v ∈ outsiders H := by
    by_contra he
    rw [card_erase_of_mem hv,erase_eq_of_notMem he,← D.outer_eq h] at m
    omega
  have k := (outer_cases q.base q.top q.opp).mp hw
  exact ⟨d,q.top.endMax q.base.conn,k.resolve_right (fun u => q.off (outerSet_mem.mp u).mem),hq⟩

lemma NoFlanks.large_iff (D : NoFlanks G H) (v : Fin n) :
    LargeAt G v ↔ LargeAt H (D.σ v) := by
  refine ⟨D.matches v,fun h => ?_⟩
  have m := D.rev.matches _ h
  change LargeAt G (D.σ.symm (D.σ v)) at m
  rwa [D.σ.symm_apply_apply] at m

theorem both_large (D : NoFlanks G H) (ha : RightMax D.I a)
    (hb : RightMax (pReflect D.I) b)
    (sa : 2 ≤ (outerSet G a).card) (sb : 2 ≤ (outerSet G b).card) :
    Nonempty (G ≃g H) :=
  two_large D ha hb sa sb D.matches

end
end HKOSNoFlanks

/- The neighborhood runs used to distinguish singleton deletions (HKOS Lemma 46). -/
namespace HKOSNoFlanks
noncomputable section
open SimpleGraph ReconstructionConjecture Finset
open scoped Classical

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {I : PIntervalRep G} {J : PIntervalRep H}
  {a b v d e w : Fin n}

variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
  {K : SimpleGraph V} {L : SimpleGraph W} {x y t : V}

/-- A move adds at most one new vertex to the closed neighborhood. -/
def Move (K : SimpleGraph V) (x y : V) : Prop :=
  ∃ u, ∀ z ∈ pClosedNbhd K y, z ≠ u → z ∈ pClosedNbhd K x

inductive Run (K : SimpleGraph V) (x : V) : V → Prop
  | start (h : x ∈ pVmax K) : Run K x x
  | step {y z : V} (r : Run K x y) (hz : z ∈ pVmax K) (e : Move K y z) : Run K x z

lemma Run.top (h : Run K x y) : y ∈ pVmax K := by cases h with
  | start m => exact m
  | step _ m _ => exact m

lemma Run.chain (h : Run K x y) (g : Run K y t) : Run K x t := by
  induction g with
  | start => exact h
  | step _ m e ih => exact ih.step m e

lemma Run.iso (h : Run K x y) (f : K ≃g L) : Run L (f x) (f y) := by
  induction h with
  | start m => exact .start ((mem_pVmax_iso f _).mp m)
  | step _ m e ih =>
    obtain ⟨u,hu⟩ := e
    refine ih.step ((mem_pVmax_iso f _).mp m) ⟨f u,?_⟩
    intro z hz ne
    obtain ⟨w,rfl⟩ := f.surjective z
    exact (mem_pClosedNbhd_iso f _ _).mp (hu w ((mem_pClosedNbhd_iso f _ _).mpr hz)
      (fun t => ne (congrArg f t)))

def sheltered (K : SimpleGraph V) : Finset V :=
  univ.filter fun u => ∃ x, EndMax K x ∧ ∀ t ∈ pClosedNbhd K u, ∀ z ∈ pClosedNbhd K t,
    ∃ y, Run K x y ∧ z ∈ pClosedNbhd K y

lemma sheltered_mem :
    t ∈ sheltered K ↔ ∃ x, EndMax K x ∧ ∀ u ∈ pClosedNbhd K t, ∀ z ∈ pClosedNbhd K u,
      ∃ y, Run K x y ∧ z ∈ pClosedNbhd K y := by simp [sheltered]

lemma sheltered_map (f : K ≃g L) (h : t ∈ sheltered K) : f t ∈ sheltered L := by
  obtain ⟨x,hx,g⟩ := sheltered_mem.mp h
  refine sheltered_mem.mpr ⟨_,(endMax_iso f x).mp hx,?_⟩
  intro u hu z hz
  obtain ⟨r,rfl⟩ := f.surjective u
  obtain ⟨s,rfl⟩ := f.surjective z
  obtain ⟨y,m,k⟩ := g r ((mem_pClosedNbhd_iso f _ _).mpr hu) s ((mem_pClosedNbhd_iso f _ _).mpr hz)
  exact ⟨_,m.iso f,(mem_pClosedNbhd_iso f _ _).mp k⟩

lemma Peel.sheltered (p : Peel I a b v) : v ∈ HKOSNoFlanks.sheltered G :=
  sheltered_mem.mpr ⟨a,p.top.endMax p.base.conn,fun u hu _ hz =>
    ⟨a,.start p.top.1,p.mem u hu hz⟩⟩

end
end HKOSNoFlanks

/- Lift a card run back to the original graph after deleting an outsider. -/
namespace HKOSNoFlanks
noncomputable section
open SimpleGraph ReconstructionConjecture Finset
open scoped Classical

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {I : PIntervalRep G} {J : PIntervalRep H}
  {a b v d e w : Fin n}

variable {x y : away v}
lemma Move.reverse (ha : a ∈ pVmax G) (hb : b ∈ pVmax G) (m : Move G a b) : Move G b a := by
  obtain ⟨u,hu⟩ := m
  by_cases sub : pClosedNbhd G a ⊆ pClosedNbhd G b
  · exact ⟨u,fun _ h _ => sub h⟩
  obtain ⟨z,hz,nz⟩ := not_subset.mp sub
  have inc : (pClosedNbhd G b).erase u ⊆ (pClosedNbhd G a).erase z := by
    intro t ht
    obtain ⟨ne,h⟩ := mem_erase.mp ht
    exact mem_erase.mpr ⟨fun e => nz (e ▸ h),hu t h ne⟩
  have eq := eq_of_subset_of_card_le inc (by
    have e : (pClosedNbhd G a).card = (pClosedNbhd G b).card := by
      rw [closed_card,closed_card,(show G.degree a = pMaxDeg G from (mem_filter.mp ha).2),
        (show G.degree b = pMaxDeg G from (mem_filter.mp hb).2)]
    rw [card_erase_of_mem hz,e]
    by_cases h : u ∈ pClosedNbhd G b
    · rw [card_erase_of_mem h]
    rw [erase_eq_of_notMem h]
    omega)
  refine ⟨z,fun t ht ne => ?_⟩
  have h : t ∈ (pClosedNbhd G a).erase z := mem_erase.mpr ⟨ne,ht⟩
  rw [← eq] at h
  exact (mem_erase.mp h).2

lemma run_free (h : pMaxDeg (cardGraph G v) = pMaxDeg G)
    (m : x ∈ pVmax (cardGraph G v)) : v ∉ pClosedNbhd G x.val :=
  fun e => ((keep_max h _).mp m).2
    (((mem_pClosedNbhd _ _ _).mp (closed_symm e)).resolve_left x.property)

lemma Run.lift_card (r : Run (cardGraph G v) x y)
    (h : pMaxDeg (cardGraph G v) = pMaxDeg G) : Run G x.val y.val := by
  induction r with
  | start m => exact .start ((keep_max h _).mp m).1
  | @step u z _ m e ih =>
    obtain ⟨t,ht⟩ := e
    refine ih.step ((keep_max h _).mp m).1 ⟨t.val,?_⟩
    intro w hw ne
    have nw : w ≠ v := fun g => run_free h m (g ▸ hw)
    let W : away v := ⟨w,nw⟩
    exact (closed_induce_iff (G := G) u W).mp
      (ht W ((closed_induce_iff (G := G) z W).mpr hw) (fun k => ne (congrArg Subtype.val k)))

lemma RightMax.before {s : Fin n} (ha : RightMax I a) (hs : s ∈ pVmax G)
    (ne : pClosedNbhd G s ≠ pClosedNbhd G a) : I.l s ≤ I.l a := by
  by_contra! e
  exact ne (max_closed_eq hs fun t ht => (mem_pClosedNbhd_overlap I _ _).mpr
    ⟨e.le.trans ((mem_pClosedNbhd_overlap I _ _).mp ht).1,ha.2 t⟩)

lemma Peel.origin (p : Peel I a b v) (h : EndMax (cardGraph G v) x) :
    ∃ s, EndMax G s ∧ Run G s x.val := by
  have hm := ((keep_max p.delta x).mp h.1).1
  rcases h.either (cardRep I v) p.conn with r|l
  · have le := p.top.before hm ((p.survives _).mp h.1).2
    refine ⟨a,p.top.endMax p.base.conn,(Run.start p.top.1).step hm (Move.reverse hm p.top.1 ⟨v,?_⟩)⟩
    intro z hz ne
    exact (mem_pClosedNbhd_overlap I _ _).mpr
      ⟨le.trans ((mem_pClosedNbhd_overlap I _ _).mp hz).1,r.2 ⟨z,ne⟩⟩
  · refine ⟨b,p.opp.endMax p.base.conn,(Run.start p.opp.1).step hm ⟨v,?_⟩⟩
    intro z hz ne
    let Z : away v := ⟨z,ne⟩
    have t := (closed_induce_iff (G := G) x Z).mpr hz
    rw [l.twins p.left] at t
    exact (closed_induce_iff (G := G) _ Z).mp t

lemma Peel.covers (p : Peel I a b v) {s : Fin n} (hs : EndMax G s)
    (h : ∀ z ∈ pClosedNbhd G a, z ≠ v → ∃ y, Run G s y ∧ z ∈ pClosedNbhd G y) :
    Run G s a := by
  let S := univ.filter (Run G s)
  obtain ⟨y,hy,le⟩ := exists_max_image S I.r ⟨s,mem_filter.mpr ⟨mem_univ _,.start hs.1⟩⟩
  have r : Run G s y := (mem_filter.mp hy).2
  by_cases eq : pClosedNbhd G y = pClosedNbhd G a
  · exact r.step p.top.1 ⟨v,fun z hz _ => eq.symm ▸ hz⟩
  refine r.step p.top.1 ⟨v,?_⟩
  intro z hz ne
  obtain ⟨u,hu,m⟩ := h z hz ne
  exact (mem_pClosedNbhd_overlap I _ _).mpr
    ⟨(p.top.before r.top eq).trans ((mem_pClosedNbhd_overlap I _ _).mp hz).1,
      ((mem_pClosedNbhd_overlap I _ _).mp m).2.trans (le u (mem_filter.mpr ⟨mem_univ _,hu⟩))⟩

lemma Peel.lift_shelter (p : Peel I a b v) (h : x ∈ HKOSNoFlanks.sheltered (cardGraph G v)) :
    x.val ∈ HKOSNoFlanks.sheltered G := by
  obtain ⟨u,hu,m⟩ := sheltered_mem.mp h
  obtain ⟨s,hs,r⟩ := p.origin hu
  have keep (t : Fin n) (ht : t ∈ pClosedNbhd G x.val) (nt : t ≠ v)
      (z : Fin n) (hz : z ∈ pClosedNbhd G t) (nz : z ≠ v) :
      ∃ y, Run G s y ∧ z ∈ pClosedNbhd G y := by
    let T : away v := ⟨t,nt⟩
    let Z : away v := ⟨z,nz⟩
    obtain ⟨y,ry,hy⟩ := m T ((closed_induce_iff (G := G) x T).mpr ht)
      Z ((closed_induce_iff (G := G) T Z).mpr hz)
    exact ⟨_,r.chain (ry.lift_card p.delta),(closed_induce_iff (G := G) y Z).mp hy⟩
  have close (hx : x.val ∈ pClosedNbhd G a) : Run G s a :=
    p.covers hs (keep a (closed_symm hx) p.ne)
  refine sheltered_mem.mpr ⟨s,hs,?_⟩
  intro t ht z hz
  by_cases nt : t = v
  · subst t
    exact ⟨a,close (p.mem v (closed_self _ _) (closed_symm ht)),p.mem v (closed_self _ _) hz⟩
  by_cases nz : z = v
  · subst z
    exact ⟨a,close (p.mem t (closed_symm hz) (closed_symm ht)),p.mem.mem⟩
  exact keep t ht nt z hz nz

end
end HKOSNoFlanks

/- Runs retain their coverage, apart from the deletion, when both ends survive. -/
namespace HKOSNoFlanks
noncomputable section
open SimpleGraph ReconstructionConjecture Finset
open scoped Classical

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {I : PIntervalRep G} {J : PIntervalRep H}
  {a b v d e w : Fin n}

structure InteriorLoss (G : SimpleGraph (Fin n)) (v : Fin n) : Prop where
  delta : pMaxDeg (cardGraph G v) = pMaxDeg G
  conn : (cardGraph G v).Connected
  loss : (losses G v).card = 1
  low : G.degree v < pMaxDeg G
  interior : ∀ x, EndMax G x → v ∉ pClosedNbhd G x

lemma InteriorLoss.same (p : InteriorLoss G v) {x y : Fin n}
    (hx : x ∈ pVmax G) (hy : y ∈ pVmax G)
    (mx : v ∈ pClosedNbhd G x) (my : v ∈ pClosedNbhd G y) :
    pClosedNbhd G x = pClosedNbhd G y := by
  have ex : pClosedNbhd G x ∈ losses G v := mem_filter.mpr ⟨peaks_mem.mpr ⟨_,hx,rfl⟩,mx⟩
  have ey : pClosedNbhd G y ∈ losses G v := mem_filter.mpr ⟨peaks_mem.mpr ⟨_,hy,rfl⟩,my⟩
  obtain ⟨S,e⟩ := card_eq_one.mp p.loss
  rw [e,mem_singleton] at ex ey
  exact ex.trans ey.symm

lemma InteriorLoss.stay (p : InteriorLoss G v) (ha : a ∈ pVmax G)
    (m : v ∉ pClosedNbhd G a) :
    ∃ x : away v, x ∈ pVmax (cardGraph G v) ∧ x.val = a := by
  have ne : a ≠ v := fun e => m ((mem_pClosedNbhd _ _ _).mpr (.inl e.symm))
  exact ⟨⟨a,ne⟩,(keep_max p.delta _).mpr
    ⟨ha,fun e => m ((mem_pClosedNbhd _ _ _).mpr (.inr e.symm))⟩,rfl⟩

lemma InteriorLoss.project (p : InteriorLoss G v) {x : away v}
    (hx : x ∈ pVmax (cardGraph G v)) (r : Run G x.val a) :
    ∃ y, Run (cardGraph G v) x y ∧
      ∀ z ∈ pClosedNbhd G a, z ≠ v → z ∈ pClosedNbhd G y.val := by
  induction r with
  | start => exact ⟨x,.start hx,fun _ h _ => h⟩
  | @step t u rt m e ih =>
    obtain ⟨y,ry,h⟩ := ih
    obtain ⟨s,hs⟩ := e
    by_cases hit : v ∈ pClosedNbhd G u
    · refine ⟨y,ry,?_⟩
      intro z hz nz
      by_cases g : v ∈ pClosedNbhd G t
      · rw [p.same m rt.top hit g] at hz
        exact h z hz nz
      have eq : s = v := by_contra fun k => g (hs v hit (Ne.symm k))
      exact h z (hs z hz (eq.symm ▸ nz)) nz
    obtain ⟨w,hw,ew⟩ := p.stay m hit
    refine ⟨w,ry.step hw ?_,fun z hz _ => by rw [ew];exact hz⟩
    let S : away v := if ne : s = v then x else ⟨s,ne⟩
    refine ⟨S,?_⟩
    intro z hz ne
    have nz : z.val ≠ s := by
      intro eq
      have ns : s ≠ v := eq ▸ (show z.val ≠ v from z.property)
      apply ne
      unfold S
      rw [dif_neg ns]
      exact Subtype.ext eq
    have mem := (closed_induce_iff (G := G) w z).mp hz
    rw [ew] at mem
    exact (closed_induce_iff (G := G) y z).mpr (h z.val (hs _ mem nz) z.property)

lemma InteriorLoss.persist (p : InteriorLoss G v) (g : Bare I)
    (u : away v) (hu : u.val ∈ sheltered G) : u ∈ sheltered (cardGraph G v) := by
  obtain ⟨a,ha,h⟩ := sheltered_mem.mp hu
  obtain ⟨x,hx,rfl⟩ := p.stay ha.1 (p.interior _ ha)
  have endx : EndMax (cardGraph G v) x := by
    rcases ha.either I g.conn with l|l
    · exact RightMax.endMax (I := cardRep I v) ⟨hx,fun y => l.2 y.val⟩ p.conn
    exact RightMax.endMax (I := pReflect (cardRep I v)) ⟨hx,fun y => l.2 y.val⟩ p.conn
  refine sheltered_mem.mpr ⟨x,endx,?_⟩
  intro t ht z hz
  obtain ⟨y,ry,hy⟩ := h t.val ((closed_induce_iff (G := G) u t).mp ht) z.val
    ((closed_induce_iff (G := G) t z).mp hz)
  obtain ⟨w,rw',m⟩ := p.project hx ry
  exact ⟨w,rw',(closed_induce_iff (G := G) w z).mpr (m _ hy z.property)⟩

end
end HKOSNoFlanks

/- A unit move cannot jump from one side of the deleted vertex to the other. -/
namespace HKOSNoFlanks
noncomputable section
open SimpleGraph ReconstructionConjecture Finset
open scoped Classical

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {I : PIntervalRep G} {J : PIntervalRep H}
  {a b v d e w : Fin n}

variable {x y z : Fin n}

lemma InteriorLoss.ne (p : InteriorLoss G v) (m : x ∈ pVmax G) : x ≠ v :=
  fun e => p.low.ne (e ▸ (mem_filter.mp m).2)

lemma InteriorLoss.no_skip (p : InteriorLoss G v) (m : x ∈ pVmax G)
    (hit : v ∈ pClosedNbhd G x) (hy : y ∈ pVmax G)
    (r : I.r v < I.l z) (l : I.r y < I.l v) (h : Move G z y) : False := by
  obtain ⟨u,hu⟩ := h
  have gap := l.trans_le (I.hlr v) |>.trans r
  have eq : y = u := by_contra fun ne =>
    gap.not_ge ((mem_pClosedNbhd_overlap I z y).mp (hu y (closed_self _ _) ne)).1
  subst u
  have miss : v ∉ pClosedNbhd G y :=
    fun t => l.not_ge ((mem_pClosedNbhd_overlap I y v).mp t).2
  have q := (mem_pClosedNbhd_overlap I x v).mp hit
  have sub : (pClosedNbhd G y).erase y ⊆ (pClosedNbhd G x).erase v := by
    intro t ht
    obtain ⟨ne,mem⟩ := mem_erase.mp ht
    have left := (mem_pClosedNbhd_overlap I y t).mp mem
    have right := (mem_pClosedNbhd_overlap I z t).mp (hu _ mem ne)
    exact mem_erase.mpr ⟨fun e => miss (e ▸ mem),(mem_pClosedNbhd_overlap I x t).mpr
      ⟨q.1.trans (r.le.trans right.1),left.2.trans (l.le.trans q.2)⟩⟩
  have same := eq_of_subset_of_card_le sub (by
    rw [card_erase_of_mem hit,card_erase_of_mem (closed_self _ _),closed_card,closed_card,
      (show G.degree x = pMaxDeg G from (mem_filter.mp m).2),
      (show G.degree y = pMaxDeg G from (mem_filter.mp hy).2)])
  have t : x ∈ (pClosedNbhd G y).erase y := same.symm ▸ mem_erase.mpr ⟨p.ne m,closed_self _ _⟩
  have u : y ∈ (pClosedNbhd G x).erase v :=
    mem_erase.mpr ⟨p.ne hy,closed_symm (mem_erase.mp t).2⟩
  rw [← same] at u
  exact (mem_erase.mp u).1 rfl

structure BeforeLoss (I : PIntervalRep G) (v x : Fin n) : Prop where
  hit : v ∈ pClosedNbhd G x
  near : ∃ y, y ∈ pVmax G ∧ I.r v < I.l y ∧
    ∀ z ∈ pClosedNbhd G x, z ≠ v → z ∈ pClosedNbhd G y

lemma InteriorLoss.side (p : InteriorLoss G v) (ha : RightMax I a) (hc : G.Connected)
    (m : x ∈ pVmax G) (hit : v ∈ pClosedNbhd G x) (run : Run G a z) :
    I.r v < I.l z ∨ BeforeLoss I v z := by
  induction run with
  | start => exact .inl (ha.left_of (p.interior _ (ha.endMax hc)))
  | @step t u rt mu step ih =>
    by_cases h : v ∈ pClosedNbhd G u
    · right
      refine ⟨h,?_⟩
      rcases ih with r|r
      · obtain ⟨s,hs⟩ := step
        have eq : v = s := by_contra fun ne =>
          r.not_ge ((mem_pClosedNbhd_overlap I t v).mp (hs v h ne)).1
        subst s
        exact ⟨t,rt.top,r,hs⟩
      rw [p.same mu rt.top h r.hit]
      exact r.near
    left
    by_contra! he
    have l : I.r u < I.l v :=
      lt_of_not_ge fun g => h ((mem_pClosedNbhd_overlap I _ _).mpr ⟨he,g⟩)
    rcases ih with r|r
    · exact p.no_skip m hit mu r l step
    obtain ⟨y,my,ry,sub⟩ := r.near
    have ty := sub t (closed_self _ _) (p.ne rt.top)
    obtain ⟨s,hs⟩ := Move.reverse rt.top mu step
    have eq : v = s := by_contra fun ne => h (hs v r.hit ne)
    subst s
    have uy := hs y (closed_symm ty) (p.ne my)
    exact (l.trans_le (I.hlr v) |>.trans ry).not_ge ((mem_pClosedNbhd_overlap I u y).mp uy).2

end
end HKOSNoFlanks

/- An interior deletion hitting just one maximum class cannot be sheltered. -/
namespace HKOSNoFlanks
noncomputable section
open SimpleGraph ReconstructionConjecture Finset
open scoped Classical

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {I : PIntervalRep G} {J : PIntervalRep H}
  {a b v d e w : Fin n}

lemma InteriorLoss.escape (p : InteriorLoss G v) (hc : G.Connected)
    (ha : RightMax I a)
    (h : ∀ t ∈ pClosedNbhd G v, ∀ z ∈ pClosedNbhd G t,
      ∃ y, Run G a y ∧ z ∈ pClosedNbhd G y) : False := by
  obtain ⟨x,rx,hit⟩ := h v (closed_self _ _) v (closed_self _ _)
  have m := rx.top
  have side := fun {z} (r : Run G a z) => p.side ha hc m hit r
  obtain ⟨y,my,right,sub⟩ := ((side rx).resolve_left
    (fun e => e.not_ge ((mem_pClosedNbhd_overlap I x v).mp hit).1)).near
  have hx := (mem_pClosedNbhd_overlap I x v).mp hit
  have bound (t : Fin n) (ht : t ∈ pClosedNbhd G v) (z : Fin n) (hz : z ∈ pClosedNbhd G t) :
      I.l x ≤ I.r z := by
    obtain ⟨s,r,ms⟩ := h t ht z hz
    rcases side r with l|l
    · exact hx.1.trans (l.le.trans ((mem_pClosedNbhd_overlap I _ _).mp ms).1)
    rw [p.same r.top m l.hit hit] at ms
    exact ((mem_pClosedNbhd_overlap I _ _).mp ms).1
  have step (t z : Fin n) (ht : I.l x ≤ I.r t) (adj : G.Adj t z) : I.l x ≤ I.r z := by
    by_contra! l
    have tz := (mem_pClosedNbhd G t z).mpr (.inr adj)
    have lt := ((mem_pClosedNbhd_overlap I t z).mp tz).1.trans l.le
    have tx := (mem_pClosedNbhd_overlap I x t).mpr ⟨ht,lt.trans (I.hlr x)⟩
    have tv : t ∈ pClosedNbhd G v := by
      by_cases ne : t = v
      · exact (mem_pClosedNbhd _ _ _).mpr (.inl ne)
      have ry := ((mem_pClosedNbhd_overlap I y t).mp (sub t tx ne)).1
      exact (mem_pClosedNbhd_overlap I v t).mpr
        ⟨(I.hlr v).trans (right.le.trans ry),lt.trans hx.1⟩
    exact l.not_ge (bound t tv z tz)
  have travel (s t : Fin n) (walk : G.Walk s t) : I.l x ≤ I.r s → I.l x ≤ I.r t := by
    induction walk with
    | nil => exact id
    | cons e _ ih => exact fun h' => ih (step _ _ h' e)
  have left : RightMax (pReflect I) x := by
    refine ⟨m,fun t => ?_⟩
    obtain ⟨walk⟩ := hc.preconnected x t
    exact neg_le_neg (travel _ _ walk (I.hlr x))
  exact p.interior _ (left.endMax hc) hit

lemma InteriorLoss.outside (p : InteriorLoss G v) (g : Bare I) : v ∉ sheltered G := by
  intro e
  obtain ⟨a,ha,h⟩ := sheltered_mem.mp e
  rcases ha.either I g.conn with l|l
  · exact p.escape g.conn l h
  exact p.escape g.conn l h

end
end HKOSNoFlanks

/- Singleton ends exist on both sides of a deck match or on neither side. -/
namespace HKOSNoFlanks
noncomputable section
open SimpleGraph ReconstructionConjecture Finset
open scoped Classical

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {I : PIntervalRep G} {J : PIntervalRep H}
  {a b v d e w : Fin n}

def SmallAt (G : SimpleGraph (Fin n)) (v : Fin n) : Prop :=
  v ∈ outsiders G ∧ ¬ LargeAt G v

lemma SmallAt.orient (h : SmallAt G v) (g : Bare I) :
    ∃ (T : PIntervalRep G) (x y : Fin n), Peel T x y v ∧ outerSet G x = {v} := by
  have single (x : Fin n) (hx : EndMax G x) (m : v ∈ outerSet G x) :
      outerSet G x = {v} := by
    have pos := card_pos.mpr (show (outerSet G x).Nonempty from ⟨_,m⟩)
    have k : ¬ 2 ≤ (outerSet G x).card := fun l => h.2 ⟨x,hx,m,l⟩
    obtain ⟨w,hw⟩ := card_eq_one.mp (show (outerSet G x).card = 1 by omega)
    rw [hw,mem_singleton] at m
    rwa [m]
  obtain ⟨a,ha⟩ := g.maximum
  obtain ⟨b,hb⟩ := g.reverse.maximum
  rcases (outer_cases g ha hb).mp h.1 with l|l
  · exact ⟨I,a,b,⟨g,ha,hb,outerSet_mem.mp l⟩,single _ (ha.endMax g.conn) l⟩
  exact ⟨pReflect I,b,a,⟨g.reverse,hb,⟨ha.1,fun z => neg_le_neg (neg_le_neg (ha.2 z))⟩,
    outerSet_mem.mp l⟩,single _ (hb.endMax g.conn) l⟩

lemma hit_end_small (g : Bare I) (ha : RightMax I a) (hb : RightMax (pReflect I) b)
    (lo : G.degree v < pMaxDeg G) (loss : (losses G v).card = 1)
    (hc : (cardGraph G v).Connected) (no : ¬ ∃ z, LowerEnd (cardGraph G v) z)
    (hit : v ∈ pClosedNbhd G a) : v ∈ outsiders G := by
  have m : pClosedNbhd G a ∈ losses G v := mem_filter.mpr ⟨peaks_mem.mpr ⟨_,ha.1,rfl⟩,hit⟩
  obtain ⟨S,e⟩ := card_eq_one.mp loss
  rw [e,mem_singleton] at m
  have p : OneLoss I a b v := ⟨g,ha,hb,lo,hit,by rw [e,m]⟩
  have pos := card_pos.mpr ha.outer_nonempty
  have k : ¬ 2 ≤ (outerSet G a).card := fun l => no ⟨_,p.dropped hc l⟩
  obtain ⟨w,hw⟩ := card_eq_one.mp (show (outerSet G a).card = 1 by omega)
  exact (outer_cases g ha hb).mpr (.inl (by rw [hw,mem_singleton]; exact p.single hw))

lemma NoFlanks.dichotomy (D : NoFlanks G H) (h : SmallAt G v) :
    SmallAt H (D.σ v) ∨ InteriorLoss H (D.σ v) := by
  obtain ⟨T,a,b,p,s⟩ := h.orient D.g
  obtain ⟨f⟩ := D.cards v
  have lo : H.degree (D.σ v) < pMaxDeg H := by
    rw [← D.degree,← D.delta]
    exact p.mem.lt p.base.conn (p.base.proper a)
  have hc := f.connected_iff.mp p.conn
  have loss := D.peel_loss p
  have no : ¬ ∃ z, LowerEnd (cardGraph H (D.σ v)) z := by
    rintro ⟨z,hz⟩
    obtain ⟨x,hx⟩ := p.next s
    exact (hz.map f.symm).conflict p.conn hx p.left
  by_cases k : D.σ v ∈ outsiders H
  · exact .inl ⟨k,mt (D.large_iff v).mpr h.2⟩
  right
  refine ⟨D.card_delta p.delta,hc,loss,lo,?_⟩
  intro x hx hit
  apply k
  rcases hx.either D.J D.h.conn with r|r
  · obtain ⟨y,hy⟩ := D.h.reverse.maximum
    exact hit_end_small D.h r hy lo loss hc no hit
  obtain ⟨y,hy⟩ := D.h.reverse.reverse.maximum
  exact hit_end_small D.h.reverse r hy lo loss hc no hit

end
end HKOSNoFlanks

/- An interior match would strictly decrease the count, in either direction. -/
namespace HKOSNoFlanks
noncomputable section
open SimpleGraph ReconstructionConjecture Finset
open scoped Classical

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {I : PIntervalRep G} {J : PIntervalRep H}
  {a b v d e w : Fin n}

lemma NoFlanks.decrease (D : NoFlanks G H) (h : SmallAt G v)
    (p : InteriorLoss H (D.σ v)) : (sheltered H).card < (sheltered G).card := by
  obtain ⟨T,a,b,q,_⟩ := h.orient D.g
  obtain ⟨f⟩ := D.cards v
  have ne (u : ↥(sheltered H)) : u.val ≠ D.σ v :=
    fun e => p.outside D.h (e ▸ u.property)
  let i (u : ↥(sheltered H)) : away (D.σ v) := ⟨u.val,ne u⟩
  apply lt_of_le_of_lt _ (card_erase_lt_of_mem q.sheltered)
  rw [← card_attach]
  apply card_le_card_of_injOn (fun u : ↥(sheltered H) => (f.symm (i u)).val)
  · intro u _
    exact mem_erase.mpr ⟨(f.symm (i u)).property,q.lift_shelter
      (sheltered_map f.symm (p.persist D.h (i u) u.property))⟩
  intro x _ y _ eq
  have t : i x = i y := f.symm.injective (Subtype.ext eq)
  exact Subtype.ext (congrArg (fun z : away (D.σ v) => z.val) t)

lemma Bare.two (g : Bare I) (k : ¬ ∃ x, LargeAt G x) : (outsiders G).card = 2 := by
  obtain ⟨a,ha⟩ := g.maximum
  obtain ⟨b,hb⟩ := g.reverse.maximum
  have size (x : Fin n) (hx : EndMax G x) (m : (outerSet G x).Nonempty) :
      (outerSet G x).card = 1 := by
    have pos := card_pos.mpr m
    obtain ⟨u,hu⟩ := m
    have h : ¬ 2 ≤ (outerSet G x).card := fun l => k ⟨u,x,hx,hu,l⟩
    omega
  have eq : outsiders G = outerSet G a ∪ outerSet G b := by
    ext u
    rw [mem_union,outer_cases g ha hb]
  have dis : Disjoint (outerSet G a) (outerSet G b) :=
    disjoint_left.mpr fun _ h1 h2 => g.miss ha hb (outerSet_mem.mp h1) (outerSet_mem.mp h2).mem
  rw [eq,card_union_of_disjoint dis,size a (ha.endMax g.conn) ha.outer_nonempty,
    size b (hb.endMax g.conn) hb.outer_nonempty]

lemma NoFlanks.outsider_count (D : NoFlanks G H) : (outsiders G).card = (outsiders H).card := by
  by_cases g : ∃ x, LargeAt G x
  · obtain ⟨x,h⟩ := g
    exact D.outer_eq h
  have k : ¬ ∃ y, LargeAt H y := by
    rintro ⟨y,l⟩
    exact g ⟨_,D.rev.matches y l⟩
  exact (D.g.two g).trans (D.h.two k).symm

lemma NoFlanks.outsider_match (D : NoFlanks G H) (h : v ∈ outsiders G) :
    D.σ v ∈ outsiders H := by
  by_contra bad
  have small : SmallAt G v := by
    refine ⟨h,fun l => ?_⟩
    obtain ⟨y,hy,m,_⟩ := D.matches v l
    exact bad ((mem_outsiders _).mpr ⟨_,hy,outerSet_mem.mp m⟩)
  have drop := D.decrease small ((D.dichotomy small).resolve_left (fun e => bad e.1))
  have sub : (outsiders H).image D.σ.symm ⊆ outsiders G := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    by_cases l : LargeAt H y
    · obtain ⟨t,ht,m,_⟩ := D.rev.matches y l
      exact (mem_outsiders _).mpr ⟨_,ht,outerSet_mem.mp m⟩
    have s : SmallAt H y := ⟨hy,l⟩
    exact ((D.rev.dichotomy s).resolve_right (fun e => drop.asymm (D.rev.decrease s e))).1
  have eq := eq_of_subset_of_card_le sub (by
    rw [card_image_of_injective _ D.σ.symm.injective,D.outsider_count])
  obtain ⟨y,hy,he⟩ := mem_image.mp (eq.symm ▸ h : v ∈ (outsiders H).image D.σ.symm)
  exact bad (by rw [← he,D.σ.apply_symm_apply];exact hy)

theorem NoFlanks.small_match (D : NoFlanks G H) (h : SmallAt G v) :
    SmallAt H (D.σ v) :=
  ⟨D.outsider_match h.1,mt (D.large_iff _).mpr h.2⟩

end
end HKOSNoFlanks

/- Reduce H3 to a pair of aligned singleton deletions. Orient the singleton on the right. -/
namespace HKOSNoFlanks
noncomputable section
open SimpleGraph ReconstructionConjecture Finset
open scoped Classical

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {I : PIntervalRep G} {J : PIntervalRep H}
  {a b v d e w : Fin n}

structure Solo (I : PIntervalRep G) (a b v : Fin n) : Prop extends Peel I a b v where
  single : outerSet G a = {v}

lemma Solo.of_small (h : SmallAt G v) (g : Bare I) :
    ∃ (T : PIntervalRep G) (x y : Fin n), Solo T x y v := by
  obtain ⟨T,x,y,p,s⟩ := h.orient g
  exact ⟨T,x,y,p,s⟩

lemma Solo.small (p : Solo I a b v) : SmallAt G v := by
  refine ⟨(mem_outsiders _).mpr ⟨_,p.top.endMax p.base.conn,p.mem⟩,fun l => ?_⟩
  rcases l.cases p.base p.top p.opp with l|l
  · simp [p.single] at l
  exact p.off (outerSet_mem.mp l.1).mem

lemma Solo.rest_iff (p : Solo I a b v) (u : Fin n) :
    u ∈ outerSet G b ↔ u ∈ outsiders G ∧ u ≠ v := by
  rw [outer_cases p.base p.top p.opp,p.single,mem_singleton]
  refine ⟨fun h => ⟨.inr h,?_⟩,fun h => h.1.resolve_left h.2⟩
  rintro rfl
  exact p.off (outerSet_mem.mp h).mem

lemma Solo.last (p : Solo I a b v) (t : Fin n) : I.l t ≤ I.l v := by
  let : Nonempty (Fin n) := ⟨v⟩
  obtain ⟨x,_,hx⟩ := exists_max_image _ I.l univ_nonempty
  have m := outerSet_mem.mpr (p.top.outer_latest (o := x) (fun u => hx u (mem_univ _)))
  rw [p.single,mem_singleton] at m
  exact m ▸ hx t (mem_univ _)

lemma NoFlanks.paired (D : NoFlanks G H) (p : Solo I a b v) (q : Solo J d e (D.σ v))
    (u : Fin n) : u ∈ outerSet G b ↔ D.σ u ∈ outerSet H e := by
  simp only [p.rest_iff,q.rest_iff,ne_eq,Equiv.apply_eq_iff_eq]
  refine and_congr_left fun _ => ⟨D.outsider_match,fun m => ?_⟩
  have t := D.rev.outsider_match m
  change D.σ.symm (D.σ u) ∈ outsiders G at t
  rwa [D.σ.symm_apply_apply] at t

lemma NoFlanks.paired_size (D : NoFlanks G H) (p : Solo I a b v) (q : Solo J d e (D.σ v)) :
    (outerSet G b).card = (outerSet H e).card := by
  have eq : (outerSet G b).image D.σ = outerSet H e := by
    ext y
    obtain ⟨x,rfl⟩ := D.σ.surjective y
    rw [← D.paired p q]
    exact ⟨fun h => by obtain ⟨t,ht,he⟩ := mem_image.mp h; exact D.σ.injective he ▸ ht,
      mem_image_of_mem D.σ⟩
  rw [← eq,card_image_of_injective _ D.σ.injective]

lemma small_of_one (g : Bare I) (ha : RightMax I a) (hb : RightMax (pReflect I) b)
    (s : ¬ 2 ≤ (outerSet G a).card) : ∃ v, SmallAt G v := by
  have pos := card_pos.mpr ha.outer_nonempty
  obtain ⟨x,hx⟩ := card_eq_one.mp (show (outerSet G a).card = 1 by omega)
  have p : Solo I a b x := ⟨⟨g,ha,hb,outerSet_mem.mp (by rw [hx];simp)⟩,hx⟩
  exact ⟨x,p.small⟩

theorem from_solos
    (mixed : ∀ {n} {G H : SimpleGraph (Fin n)} {I : PIntervalRep G} {J : PIntervalRep H}
      {a b v d e}, ∀ (D : NoFlanks G H), Solo I a b v → Solo J d e (D.σ v) →
      2 ≤ (outerSet G b).card → 2 ≤ (outerSet H e).card → Nonempty (G ≃g H))
    (both : ∀ {n} {G H : SimpleGraph (Fin n)} {I : PIntervalRep G} {J : PIntervalRep H}
      {a b v d e u}, ∀ (D : NoFlanks G H), Solo I a b v → Solo J d e (D.σ v) →
      Solo (pReflect I) b a u → Solo (pReflect J) e d (D.σ u) → Nonempty (G ≃g H)) :
    OMA.R_ReconstructionConjecture_reconstruction_conjecture_R1_H1_R1_H2_R2.H3 := by
  apply from_bare
  intro n G H D
  obtain ⟨a,ha⟩ := D.g.maximum
  obtain ⟨b,hb⟩ := D.g.reverse.maximum
  by_cases h : ∃ v, SmallAt G v
  · obtain ⟨v,hv⟩ := h
    obtain ⟨I,x,y,p⟩ := Solo.of_small hv D.g
    obtain ⟨J,d,e,q⟩ := Solo.of_small (D.small_match hv) D.h
    have size := D.paired_size p q
    by_cases l : 2 ≤ (outerSet G y).card
    · exact mixed D p q l (l.trans_eq size)
    have pos := card_pos.mpr p.opp.outer_nonempty
    obtain ⟨u,hu⟩ := card_eq_one.mp (show (outerSet G y).card = 1 by omega)
    have m : u ∈ outerSet G y := by rw [hu];simp
    have t := (D.paired p q u).mp m
    obtain ⟨w,hw⟩ := card_eq_one.mp (show (outerSet H e).card = 1 by omega)
    have eq := t
    rw [hw,mem_singleton] at eq
    exact both D p q
      ⟨⟨p.base.reverse,p.opp,⟨p.top.1,fun z => neg_le_neg (neg_le_neg (p.top.2 z))⟩,
        outerSet_mem.mp m⟩,hu⟩
      ⟨⟨q.base.reverse,q.opp,⟨q.top.1,fun z => neg_le_neg (neg_le_neg (q.top.2 z))⟩,
        outerSet_mem.mp t⟩,by rw [eq,hw]⟩
  exact both_large D ha hb (by_contra fun s => h (small_of_one D.g ha hb s))
    (by_contra fun s => h (small_of_one D.g.reverse hb
      ⟨ha.1,fun z => neg_le_neg (neg_le_neg (ha.2 z))⟩ s))

end
end HKOSNoFlanks

/- The annotated piece at the opposite end survives an outsider deletion. -/

namespace HKOSNoFlanks
noncomputable section
open SimpleGraph ReconstructionConjecture Finset
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {K : SimpleGraph V}
  {a b v : V}

/-- An outsider must avoid the closed neighborhood of every other maximum class. -/
lemma OuterAt.avoids_max (p : OuterAt K a v) (m : b ∈ pVmax K)
    (ne : pClosedNbhd K b ≠ pClosedNbhd K a) : v ∉ pClosedNbhd K b :=
  fun h => ne ((p.max_iff m).mp (closed_symm h))

lemma retained (p : OuterAt K a v)
    (b' : dbl v)
    (guard : ∀ z : dbl v, OuterAt (eraseOne K v) b' z → z.val ∉ pClosedNbhd K a)
    (z : dbl v) : OuterAt (eraseOne K v) b' z ↔ OuterAt K b'.val z.val := by
  refine ⟨fun h t ht r hr => ?_,OuterAt.induce⟩
  have nt : t ≠ v := by
    rintro rfl
    exact guard z h (p _ (closed_self _ _) (closed_symm ht))
  have nr : r ≠ v := by
    rintro rfl
    exact guard z h (p _ (closed_symm hr) (closed_symm ht))
  exact (closed_induce_iff (G := K) b' ⟨r,nr⟩).mp
    (h ⟨t,nt⟩ ((closed_induce_iff (G := K) z ⟨t,nt⟩).mpr ht)
      ((closed_induce_iff (G := K) ⟨t,nt⟩ ⟨r,nr⟩).mpr hr))

end
end HKOSNoFlanks

/- Align extreme vertices on deletions matched in both the original and shortened graphs. -/
namespace HKOSNoFlanks
noncomputable section
open SimpleGraph Finset ReconstructionConjecture
open scoped Classical

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {I : PIntervalRep G} {J : PIntervalRep H}
  {a b x y v w : Fin n}

lemma align_card (early : ∀ z, I.r x ≤ I.r z)
    (ha : a ≠ x) (hb : b ≠ y)
    (f : cardGraph G x ≃g cardGraph H y)
    (hf : f ⟨a,ha⟩ = ⟨b,hb⟩)
    (g : cardGraph G a ≃g cardGraph H b) :
    ∃ q : cardGraph G a ≃g cardGraph H b, q ⟨x,ha.symm⟩ = ⟨y,hb.symm⟩ := by
  obtain ⟨e,he,he'⟩ := Shift.restore x y f.toEquiv
  have ef (z : away x) : e z.val = (f z).val := he' z
  have ea : e a = b := (ef ⟨a,ha⟩).trans (congrArg Subtype.val hf)
  have h (z : Fin n) : z ∈ ({a}ᶜ : Set (Fin n)) ↔ e z ∈ ({b}ᶜ : Set (Fin n)) := by
    change z ≠ a ↔ e z ≠ b
    rw [← ea,e.injective.ne_iff]
  let r : away a ≃ away b := e.subtypeEquiv h
  refine Shift.point (x := (⟨x,ha.symm⟩ : away a)) (z := (⟨y,hb.symm⟩ : away b)) (cardRep I a) (fun z => early z.val) g r (Subtype.ext he) ?_
  intro z hz w hw
  let z' : away x := ⟨z.val,fun e => hz (Subtype.ext e)⟩
  let w' : away x := ⟨w.val,fun e => hw (Subtype.ext e)⟩
  rw [closed_induce_iff (G := H),closed_induce_iff (G := G)]
  change e w'.val ∈ pClosedNbhd H (e z'.val) ↔ w'.val ∈ pClosedNbhd G z'.val
  rw [ef,ef,← closed_induce_iff (G := H) (f z') (f w'),
    ← closed_induce_iff (G := G) z' w',mem_pClosedNbhd_iso f]

lemma single_miss (h : Tall G) (m : a ∈ pVmax G) (off : x ∉ pClosedNbhd G a)
    (z : Fin n) : z ∈ pClosedNbhd G a ↔ z ≠ x := by
  have eq : pClosedNbhd G a = univ.erase x := by
    apply eq_of_subset_of_card_le
    · exact fun u hu => mem_erase.mpr ⟨fun e => off (e ▸ hu),mem_univ _⟩
    have d : G.degree a = pMaxDeg G := (mem_filter.mp m).2
    rw [closed_card,d,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    unfold Tall at h
    omega
  rw [eq,mem_erase,and_iff_left (mem_univ _)]

lemma Peel.short_of_large (p : Peel I a b v) (l : 2 ≤ (outerSet G a).card) : ¬ Tall G := by
  intro h
  obtain ⟨z,hz⟩ := p.rest l
  exact p.base.miss p.top p.opp (outerSet_mem.mp hz)
    ((single_miss h p.opp.1 p.off _).mpr z.property)

lemma Solo.separate (p : Solo I a b v) (short : ¬ Tall G)
    {y : away v} (hy : RightMax (cardRep I v) y) :
    pClosedNbhd (cardGraph G v) y ≠ pClosedNbhd (cardGraph G v) ⟨b,p.other⟩ := by
  intro e
  have eq : pClosedNbhd G b = univ.erase v := by
    ext z
    rw [mem_erase,and_iff_left (mem_univ _)]
    refine ⟨fun hz h => p.off (h ▸ hz),fun hz => ?_⟩
    let Z : away v := ⟨z,hz⟩
    let B : away v := ⟨b,p.other⟩
    have k : Z ∈ pClosedNbhd (cardGraph G v) B := by
      by_cases h : I.l y.val ≤ I.r z
      · exact e ▸ (mem_pClosedNbhd_overlap (cardRep I v) y Z).mpr ⟨h,hy.2 _⟩
      have yb : y ∈ pClosedNbhd (cardGraph G v) B := e ▸ closed_self _ _
      have le : I.l y.val ≤ I.r b := ((mem_pClosedNbhd_overlap (cardRep I v) B y).mp yb).2
      exact (mem_pClosedNbhd_overlap (cardRep I v) B Z).mpr
        ⟨neg_le_neg_iff.mp (p.opp.2 z),(I.hlr z).trans ((le_of_not_ge h).trans le)⟩
    exact (closed_induce_iff (G := G) B Z).mp k
  have c := congrArg Finset.card eq
  rw [closed_card,(show G.degree b = pMaxDeg G from (mem_filter.mp p.opp.1).2),
    card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at c
  apply short
  unfold Tall
  omega

lemma Solo.stays (p : Solo I a b v) (short : ¬ Tall G) (z : away v) :
    OuterAt (cardGraph G v) ⟨b,p.other⟩ z ↔ z.val ∈ outerSet G b := by
  rw [outerSet_mem]
  apply retained p.mem
  intro t ht h
  obtain ⟨y,hy⟩ := p.next p.single
  have le := p.top.before ((p.survives _).mp hy.1).1 ((p.survives _).mp hy.1).2
  exact ht.avoids_max hy.1 (p.separate short hy)
    ((mem_pClosedNbhd_overlap (cardRep I v) y t).mpr
      ⟨le.trans ((mem_pClosedNbhd_overlap I _ _).mp h).1,hy.2 t⟩)

end
end HKOSNoFlanks

/- Align the end opposite a singleton using one marked vertex. -/

namespace HKOSNoFlanks
noncomputable section
open SimpleGraph ReconstructionConjecture Finset
open scoped Classical

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {I : PIntervalRep G} {J : PIntervalRep H}
  {a b v d e w u x : Fin n}

lemma Solo.across (p : Solo I a b v) (m : u ∈ outerSet G b) : Peel (pReflect I) b a u :=
  ⟨p.base.reverse,p.opp,⟨p.top.1,fun z => neg_le_neg (neg_le_neg (p.top.2 z))⟩,outerSet_mem.mp m⟩

lemma Solo.marked (p : Solo I a b v) (q : Solo J d e w)
    (s : ¬ Tall G) (t : ¬ Tall H)
    (f : cardGraph G v ≃g cardGraph H w)
    (U : away v) (hu : U.val ∈ outerSet G b) (hx : (f U).val ∈ outerSet H e)
    (z : away v) : z.val ∈ outerSet G b ↔ (f z).val ∈ outerSet H e := by
  let B : away v := ⟨b,p.other⟩
  have left : RightMax (pReflect (cardRep J w)) (f B) := by
    rcases ((endMax_iso f B).mp (p.left.endMax p.conn)).either (cardRep J w) q.conn with h|h
    · have m := (outerAt_iso f B U).mp ((p.stays s U).mpr hu)
      exact False.elim (((q.stays t (f U)).mpr hx).avoids_max h.1 (q.separate t h) m.mem)
    exact h
  rw [← p.stays s,← q.stays t,outerAt_iso f]
  simp only [OuterAt,show pClosedNbhd (cardGraph H w) (f ⟨b,p.other⟩) =
    pClosedNbhd (cardGraph H w) ⟨e,q.other⟩ from left.twins q.left]

lemma Solo.align_large (p : Solo I a b v) (q : Solo J d e w)
    (m : u ∈ outerSet G b) (k : x ∈ outerSet H e)
    (l : 2 ≤ (outerSet G b).card) (r : 2 ≤ (outerSet H e).card)
    (early : ∀ z, I.r u ≤ I.r z)
    (f : cardGraph G u ≃g cardGraph H x) (g : cardGraph G v ≃g cardGraph H w) :
    ∃ h : cardGraph G v ≃g cardGraph H w, ∀ z : away v,
      z.val ∈ outerSet G b ↔ (h z).val ∈ outerSet H e := by
  have P := p.across m
  have Q := q.across k
  have vu := ((p.rest_iff _).mp m).2.symm
  have wx := ((q.rest_iff _).mp k).2.symm
  let V : away u := ⟨v,vu⟩
  have mv := (P.visible l V).mpr (outerSet_mem.mpr p.mem)
  have j := (Q.visible r (f V)).mp ((outsiders_iso f V).mp mv)
  rw [q.single,mem_singleton] at j
  obtain ⟨h,he⟩ := align_card (I := I) early vu wx f (Subtype.ext j) g
  exact ⟨h,p.marked q (P.short_of_large l) (Q.short_of_large r) h ⟨u,vu.symm⟩ m
    (by rw [he];exact k)⟩

end
end HKOSNoFlanks

/- The mixed case of Lemma 51. -/

namespace HKOSNoFlanks
noncomputable section
open SimpleGraph ReconstructionConjecture Finset
open scoped Classical

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {I : PIntervalRep G} {J : PIntervalRep H}
  {a b v d e w u x : Fin n}

lemma Peel.annotated (p : Peel I a b v) (q : Peel J d e w)
    (f : cardGraph G v ≃g cardGraph H w)
    (he : ∀ z : away v, z.val ∈ outerSet G b ↔ (f z).val ∈ outerSet H e) :
    AnnotIso G H (outerSet G b) (rim G (outerSet G b)) (outerSet H e) (rim H (outerSet H e)) := by
  refine annot_of_card f p.outside q.outside he ?_
  intro z hz
  obtain ⟨m,k⟩ := mem_sdiff.mp hz
  obtain ⟨u,hu,hm⟩ := mem_biUnion.mp m
  have ne : u ≠ v := fun eq => p.outside (eq ▸ mem_biUnion.mpr ⟨u,hu,closed_self _ _⟩)
  let U : away v := ⟨u,ne⟩
  have hz' : (f z).val ∈ rim H (outerSet H e) := by
    refine mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨f U,(he U).mp hu,?_⟩,mt (he z).mpr k⟩
    exact (closed_induce_iff (G := H) (f U) (f z)).mp ((mem_pClosedNbhd_iso f _ _).mp
      ((closed_induce_iff (G := G) U z).mpr hm))
  exact (p.intact z hz).symm.trans ((f.degree_eq z).symm.trans (q.intact (f z) hz'))

theorem mixed_case (D : NoFlanks G H) (p : Solo I a b v) (q : Solo J d e (D.σ v))
    (l : 2 ≤ (outerSet G b).card) (r : 2 ≤ (outerSet H e).card) : Nonempty (G ≃g H) := by
  let : Nonempty (Fin n) := ⟨v⟩
  obtain ⟨u,_,hu⟩ := exists_min_image _ I.r univ_nonempty
  have early (z : Fin n) := hu z (mem_univ _)
  have late (z : Fin n) : (pReflect I).l z ≤ (pReflect I).l u := neg_le_neg (early z)
  have m := outerSet_mem.mpr (p.opp.outer_latest late)
  have k := (D.paired p q u).mp m
  obtain ⟨f⟩ := D.cards u
  obtain ⟨g⟩ := D.cards v
  obtain ⟨h,he⟩ := p.align_large q m k l r early f g
  exact large_end D.hn D.σ D.cards (p.across m) (q.across k) l r late
    (p.toPeel.annotated q.toPeel h he)

end
end HKOSNoFlanks

/- When Δ = n−2, one matched pair consisting of an outsider and a
maximum missing that outsider suffices. -/

namespace HKOSNoFlanks
noncomputable section
open SimpleGraph ReconstructionConjecture Finset
open scoped Classical

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {I : PIntervalRep G} {J : PIntervalRep H}
  {a b v d e w u x : Fin n}

lemma almost_all (h : Tall G) (m : a ∈ pVmax G) (off : v ∉ pClosedNbhd G a)
    (av : a ≠ v) (z : away a) : G.Adj a z.val ↔ z ≠ (⟨v,av.symm⟩ : away a) := by
  have q := single_miss h m off z.val
  rw [mem_pClosedNbhd,or_iff_right (show z.val ≠ a from z.property)] at q
  rw [q,ne_eq,ne_eq,Subtype.ext_iff]

lemma Solo.tall_pair (p : Solo I a b v) (g : Tall G) (h : Tall H)
    (mx : x ∈ pVmax H) (miss : w ∉ pClosedNbhd H x)
    (f : cardGraph G v ≃g cardGraph H w) (k : cardGraph G b ≃g cardGraph H x) :
    Nonempty (G ≃g H) := by
  have xw : x ≠ w := fun e => miss ((mem_pClosedNbhd _ _ _).mpr (.inl e.symm))
  let B : away v := ⟨b,p.other⟩
  let X : away w := ⟨x,xw⟩
  have eq : pClosedNbhd (cardGraph H w) (f B) = pClosedNbhd (cardGraph H w) X := by
    ext z
    obtain ⟨t,rfl⟩ := f.surjective z
    rw [← mem_pClosedNbhd_iso f,closed_induce_iff (G := G),closed_induce_iff (G := H)]
    exact iff_of_true ((single_miss g p.opp.1 p.off _).mpr t.property)
      ((single_miss h mx miss _).mpr (f t).property)
  obtain ⟨j,hj⟩ := swap_twins eq
  obtain ⟨q,hq⟩ := align_card (I := pReflect I) (fun z => neg_le_neg (p.last z))
    p.other xw (f.trans j) hj k
  apply Shift.add_vertex q
  intro z
  rw [almost_all g p.opp.1 p.off p.other,almost_all h mx miss xw,← hq,q.injective.ne_iff]

lemma NoFlanks.high (D : NoFlanks G H) (z : Fin n) :
    z ∈ pVmax G ↔ D.σ z ∈ pVmax H := by
  simp only [pVmax,mem_filter,mem_univ,true_and,D.delta,
    kelly_degrees_eq (le_trans (by decide) D.hn) G H D.σ D.cards]

lemma NoFlanks.tall (D : NoFlanks G H) (g : Tall G) : Tall H := by
  unfold Tall
  rw [← D.delta]
  exact g

lemma Solo.crossed (p : Solo I a b v) (D : NoFlanks G H) (q : Solo J d e (D.σ v))
    (g : Tall G) (no : ¬ Nonempty (G ≃g H)) :
    pClosedNbhd H (D.σ b) = pClosedNbhd H d := by
  have mx := (D.high _).mp p.opp.1
  apply (q.mem.max_iff mx).mp
  apply closed_symm
  by_contra miss
  exact no (p.tall_pair g (D.tall g) mx miss (D.cards v).some (D.cards b).some)

end
end HKOSNoFlanks

/- In a crossed deck match the two outsiders have equal degrees. -/

namespace HKOSNoFlanks
noncomputable section
open SimpleGraph ReconstructionConjecture Finset
open scoped Classical

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {I : PIntervalRep G} {J : PIntervalRep H}
  {a b v d e w u x : Fin n}

lemma NoFlanks.missed_degree (D : NoFlanks G H) (g : Tall G)
    (m : b ∈ pVmax G) (off : v ∉ pClosedNbhd G b)
    (miss : D.σ u ∉ pClosedNbhd H (D.σ b)) : G.degree v = G.degree u := by
  by_contra ne
  have deg := kelly_degrees_eq (le_trans (by decide) D.hn) G H D.σ D.cards
  let S := (G.neighborFinset b).filter fun z => G.degree z = G.degree v
  let T := (H.neighborFinset (D.σ b)).filter fun z => H.degree z = G.degree v
  have sub : S.image D.σ ⊆ T := by
    refine image_subset_iff.mpr ?_
    intro z hz
    obtain ⟨a,e⟩ := mem_filter.mp hz
    have zu : z ≠ u := fun h => ne (e.symm.trans (congrArg (fun i => G.degree i) h))
    have bz := (mem_neighborFinset _ _ _).mp a
    have cl := (single_miss (D.tall g) ((D.high _).mp m) miss (D.σ z)).mpr
      (D.σ.injective.ne zu)
    exact mem_filter.mpr ⟨(mem_neighborFinset _ _ _).mpr
      (((mem_pClosedNbhd _ _ _).mp cl).resolve_left (D.σ.injective.ne bz.ne.symm)),
      (deg z).symm.trans e⟩
  have eq := eq_of_subset_of_card_le sub (by
    rw [card_image_of_injective _ D.σ.injective]
    exact (kelly_nbhd_deg_count_eq (le_trans (by decide) D.hn) G H D.σ D.cards b _).ge)
  have vb : v ≠ b := fun h => off ((mem_pClosedNbhd _ _ _).mpr (.inl h))
  have cl := (single_miss (D.tall g) ((D.high _).mp m) miss (D.σ v)).mpr
    (D.σ.injective.ne (fun h => ne (congrArg (fun i => G.degree i) h)))
  have mem : D.σ v ∈ T := mem_filter.mpr ⟨(mem_neighborFinset _ _ _).mpr
    (((mem_pClosedNbhd _ _ _).mp cl).resolve_left (D.σ.injective.ne vb)),(deg v).symm⟩
  rw [← eq,mem_image] at mem
  obtain ⟨z,hz,e⟩ := mem
  have a := (mem_neighborFinset _ _ _).mp (mem_filter.mp hz).1
  exact off ((mem_pClosedNbhd _ _ _).mpr (.inr (D.σ.injective e ▸ a)))

lemma Solo.gap_other (p : Solo I a b v) (r : Solo (pReflect I) b a u) : Gap G u v :=
  fun _ hz h => p.avoids (outerSet_mem.mpr r.mem) _ hz (closed_symm h)

lemma Solo.balance (p : Solo I a b v) (D : NoFlanks G H) (q : Solo J d e (D.σ v))
    (s : Solo (pReflect J) e d (D.σ u)) (g : Tall G) (no : ¬ Nonempty (G ≃g H)) :
    G.degree v = G.degree u := by
  apply D.missed_degree g p.opp.1 p.off
  rw [p.crossed D q g no]
  exact s.off

end
end HKOSNoFlanks

/- In a balanced crossed match the two outsiders cannot be near maximum.
After deleting a maximum only original maxima can attain Δ−1. -/

namespace HKOSNoFlanks
noncomputable section
open SimpleGraph ReconstructionConjecture Finset
open scoped Classical

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {I : PIntervalRep G} {J : PIntervalRep H}
  {a b v d e w u x : Fin n}

lemma Solo.low (p : Solo I a b v) (r : Solo (pReflect I) b a u)
    (g : Tall G) (hi : 3 ≤ pMaxDeg G) (eq : G.degree v = G.degree u) :
    G.degree v + 1 < pMaxDeg G := by
  have dj : Disjoint (pClosedNbhd G u) (pClosedNbhd G v) :=
    disjoint_left.mpr (p.gap_other r)
  have le := card_le_univ (pClosedNbhd G u ∪ pClosedNbhd G v)
  rw [card_union_of_disjoint dj,closed_card,closed_card,Fintype.card_fin] at le
  unfold Tall at g
  omega

lemma Solo.max_hole (p : Solo I a b v) (r : Solo (pReflect I) b a u)
    (g : Tall G) (m : x ∈ pVmax G) (off : w ∉ pClosedNbhd G x) :
    w = v ∨ w = u := by
  by_cases h : v ∈ pClosedNbhd G x
  · have eq := (p.mem.max_iff m).mp (closed_symm h)
    rw [eq,single_miss g p.top.1 r.off] at off
    exact .inr (not_not.mp off)
  rw [single_miss g m h] at off
  exact .inl (not_not.mp off)

lemma tall_card_deg (g : Tall G) (m : x ∈ pVmax G) (off : v ∉ pClosedNbhd G x)
    (z : away x) : (cardGraph G x).degree z =
      if z.val = v then G.degree z.val else G.degree z.val - 1 := by
  rw [degree_induce_compl]
  have e : G.Adj x z.val ↔ z.val ≠ v := by
    rw [← single_miss g m off,mem_pClosedNbhd,or_iff_right (show z.val ≠ x from z.property)]
  split_ifs <;> tauto

lemma tall_card_top
    (g : Tall G) (m : x ∈ pVmax G) (off : v ∉ pClosedNbhd G x)
    (lo : G.degree v + 1 < pMaxDeg G) (z : away x) :
    (cardGraph G x).degree z + 1 = pMaxDeg G ↔ z.val ∈ pVmax G := by
  rw [tall_card_deg g m off]
  simp only [pVmax,mem_filter,mem_univ,true_and]
  split_ifs with e
  · rw [e];omega
  omega

lemma Solo.find_missed (p : Solo I a b v) (r : Solo (pReflect I) b a u)
    (g : Tall G) (hi : 3 ≤ pMaxDeg G) (eq : G.degree v = G.degree u)
    (m : x ∈ pVmax G) (off : v ∉ pClosedNbhd G x)
    (z t : away x) (ht : (cardGraph G x).degree t + 1 = pMaxDeg G)
    (miss : z ∉ pClosedNbhd (cardGraph G x) t)
    (hz : (cardGraph G x).degree z = G.degree v) : z.val = v := by
  have low := p.low r g hi eq
  have h := p.max_hole r g ((tall_card_top g m off low t).mp ht)
    (mt (closed_induce_iff (G := G) t z).mpr miss)
  refine h.resolve_right fun e => ?_
  rw [tall_card_deg g m off z,if_neg (fun h => gap_ne (p.gap_other r) (e.symm.trans h)),e] at hz
  have pos : 0 < G.degree u := by
    rw [← card_neighborFinset_eq_degree]
    exact card_pos.mpr ⟨b,(mem_neighborFinset _ _ _).mpr
      (((mem_pClosedNbhd _ _ _).mp (closed_symm r.mem.mem)).resolve_left r.ne)⟩
  omega

end
end HKOSNoFlanks

/- In a remaining tall counterexample the maximum at either end is unique. -/

namespace HKOSNoFlanks
noncomputable section
open SimpleGraph ReconstructionConjecture Finset
open scoped Classical

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {I : PIntervalRep G} {J : PIntervalRep H}
  {a b v d e w u x : Fin n}

lemma Solo.flip (p : Solo I a b v) : Solo (pReflect (pReflect I)) a b v :=
  ⟨⟨p.base.reverse.reverse,⟨p.top.1,fun z => neg_le_neg (neg_le_neg (p.top.2 z))⟩,
    ⟨p.opp.1,fun z => neg_le_neg (neg_le_neg (p.opp.2 z))⟩,p.mem⟩,p.single⟩

lemma match_hole (g : Tall G) (h : Tall H) (m : b ∈ pVmax G) (l : e ∈ pVmax H)
    (off : v ∉ pClosedNbhd G b) (miss : w ∉ pClosedNbhd H e)
    (bv : b ≠ v) (ew : e ≠ w)
    (f : cardGraph G b ≃g cardGraph H e) (hf : (f ⟨v,bv.symm⟩).val = w) :
    Nonempty (G ≃g H) := by
  have eq : f ⟨v,bv.symm⟩ = ⟨w,ew.symm⟩ := Subtype.ext hf
  apply Shift.add_vertex f
  intro z
  rw [almost_all g m off bv,almost_all h l miss ew,← eq,f.injective.ne_iff]

structure EndsPair (D : NoFlanks G H) (I : PIntervalRep G) (J : PIntervalRep H)
    (a b v d e u : Fin n) : Prop where
  p : Solo I a b v
  q : Solo J d e (D.σ v)
  r : Solo (pReflect I) b a u
  s : Solo (pReflect J) e d (D.σ u)

variable {D : NoFlanks G H}

lemma EndsPair.rev (P : EndsPair D I J a b v d e u) :
    EndsPair D (pReflect I) (pReflect J) b a u e d v :=
  ⟨P.r,P.s,P.p.flip,P.q.flip⟩

lemma EndsPair.eqH (P : EndsPair D I J a b v d e u)
    (g : Tall G) (no : ¬ Nonempty (G ≃g H)) :
    H.degree (D.σ u) = H.degree (D.σ v) := by
  have deg := kelly_degrees_eq (le_trans (by decide) D.hn) G H D.σ D.cards
  rw [← deg,← deg]
  exact (P.p.balance D P.q P.s g no).symm

lemma EndsPair.unique (P : EndsPair D I J a b v d e u)
    (g : Tall G) (no : ¬ Nonempty (G ≃g H))
    (m : x ∈ pVmax G) (off : v ∉ pClosedNbhd G x) : x = b := by
  by_contra ne
  have hi := D.maxG.trans_eq D.delta
  have h := D.tall g
  have eq := P.p.balance D P.q P.s g no
  have mb := P.p.opp.1
  have mx := (D.high _).mp mb
  have miss : D.σ u ∉ pClosedNbhd H (D.σ b) := by
    rw [P.p.crossed D P.q g no]
    exact P.s.off
  have bu : D.σ b ≠ D.σ u := fun e => miss ((mem_pClosedNbhd _ _ _).mpr (.inl e.symm))
  obtain ⟨f⟩ := D.cards b
  let V : away b := ⟨v,P.p.other.symm⟩
  let X : away b := ⟨x,ne⟩
  have ht := (tall_card_top g mb P.p.off (P.p.low P.r g D.maxG eq) X).mpr m
  have hz : (cardGraph G b).degree V = G.degree v := by
    rw [tall_card_deg g mb P.p.off V,if_pos (show V.val = v from rfl)]
  have dz := kelly_degrees_eq (le_trans (by decide) D.hn) G H D.σ D.cards v
  apply no
  refine match_hole g h mb mx P.p.off miss P.p.other bu f ?_
  refine P.s.find_missed P.q.flip h hi (P.eqH g no) mx miss (f V) (f X) ?_ ?_ ?_
  · rw [f.degree_eq,ht,D.delta]
  · rw [← mem_pClosedNbhd_iso f,closed_induce_iff (G := G)]
    exact off
  rw [f.degree_eq,hz,dz,P.eqH g no]

end
end HKOSNoFlanks

/- Rigidity at the two maxima in a hypothetical tall counterexample. -/

namespace HKOSNoFlanks
noncomputable section
open SimpleGraph ReconstructionConjecture Finset
open scoped Classical

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {I : PIntervalRep G} {J : PIntervalRep H}
  {a b v d e w u x : Fin n}

structure CrossPair (D : NoFlanks G H) (I : PIntervalRep G) (J : PIntervalRep H)
    (a b v d e u : Fin n) : Prop extends EndsPair D I J a b v d e u where
  tall : Tall G
  bad : ¬ Nonempty (G ≃g H)

namespace CrossPair
variable {D : NoFlanks G H} (P : CrossPair D I J a b v d e u)
include P

lemma rev : CrossPair D (pReflect I) (pReflect J) b a u e d v :=
  ⟨P.toEndsPair.rev,P.tall,P.bad⟩

lemma symm : CrossPair D.rev J I d e (D.σ v) a b (D.σ u) := by
  refine ⟨⟨P.q,?_,P.s,?_⟩,D.tall P.tall,fun h => P.bad (h.map fun f => f.symm)⟩
  · change Solo I a b (D.σ.symm (D.σ v))
    rw [D.σ.symm_apply_apply];exact P.p
  change Solo (pReflect I) b a (D.σ.symm (D.σ u))
  rw [D.σ.symm_apply_apply];exact P.r

lemma cross : D.σ b = d := by
  apply P.symm.toEndsPair.rev.unique P.symm.tall P.symm.bad ((D.high _).mp P.p.opp.1)
  rw [P.p.crossed D P.q P.tall P.bad]
  exact P.s.off

lemma ab : a ≠ b := by
  intro h
  exact P.p.off (h ▸ P.p.mem.mem)

lemma low : G.degree v + 1 < pMaxDeg G :=
  P.p.low P.r P.tall D.maxG (P.p.balance D P.q P.s P.tall P.bad)

lemma high (m : x ∈ pVmax G) : x = a ∨ x = b := by
  by_cases h : v ∈ pClosedNbhd G x
  · left
    apply P.toEndsPair.rev.unique P.tall P.bad m
    rw [(P.p.mem.max_iff m).mp (closed_symm h)]
    exact P.r.off
  exact .inr (P.toEndsPair.unique P.tall P.bad m h)

lemma only (z : away b) : (cardGraph G b).degree z + 1 = pMaxDeg G ↔ z.val = a := by
  rw [tall_card_top P.tall P.p.opp.1 P.p.off P.low]
  exact ⟨fun h => (P.high h).resolve_right z.property,fun e => e.symm ▸ P.p.top.1⟩

lemma crossed_card : Nonempty (cardGraph G b ≃g cardGraph H d) := by
  rw [← P.cross]
  exact D.cards b

lemma align_max (f : cardGraph G b ≃g cardGraph H d) :
    f ⟨a,P.ab⟩ = ⟨e,P.symm.rev.ab⟩ := by
  apply Subtype.ext
  apply (P.symm.rev.only _).mp
  rw [f.degree_eq,← D.delta,P.only]

lemma align_left (f : cardGraph G b ≃g cardGraph H d) :
    (f ⟨u,P.r.ne.symm⟩).val = D.σ v := by
  let U : away b := ⟨u,P.r.ne.symm⟩
  by_contra h
  have m := (single_miss P.symm.tall P.q.opp.1 P.q.off (f U).val).mpr h
  have k := (closed_induce_iff (G := H) (⟨e,P.symm.rev.ab⟩ : away d) (f U)).mpr m
  rw [← P.align_max f,← mem_pClosedNbhd_iso f,closed_induce_iff (G := G)] at k
  exact P.r.off k

end CrossPair

end
end HKOSNoFlanks

/- Every vertex of degree Δ−1 misses both outsiders. -/

namespace HKOSNoFlanks
noncomputable section
open SimpleGraph ReconstructionConjecture Finset
open scoped Classical

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {I : PIntervalRep G} {J : PIntervalRep H}
  {a b v d e w u x : Fin n}

namespace CrossPair
variable {D : NoFlanks G H} (P : CrossPair D I J a b v d e u)
include P

lemma last_pair (near : G.degree x + 1 = pMaxDeg G) (hit : x ∈ pClosedNbhd G u)
    (miss : w ∉ pClosedNbhd G x) (ne : w ≠ v) : TwoLate I v w := by
  have off := P.p.avoids (outerSet_mem.mpr P.r.mem) x hit
  have eq : pClosedNbhd G x = (univ.erase v).erase w := by
    apply eq_of_subset_of_card_le
    · exact fun z hz => mem_erase.mpr ⟨fun e => miss (e ▸ hz),
        mem_erase.mpr ⟨fun e => off (e ▸ hz),mem_univ _⟩⟩
    rw [closed_card,card_erase_of_mem (mem_erase.mpr ⟨ne,mem_univ _⟩),
      card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    have g := P.tall
    unfold Tall at g
    omega
  have early : I.l x ≤ I.r w :=
    ((mem_pClosedNbhd_overlap I u x).mp hit).2.trans (neg_le_neg_iff.mp (P.r.last w))
  have le : I.r x < I.l w := lt_of_not_ge fun h =>
    miss ((mem_pClosedNbhd_overlap I x w).mpr ⟨early,h⟩)
  intro z zv zw
  have m : z ∈ pClosedNbhd G x := by
    rw [eq];exact mem_erase.mpr ⟨zw,mem_erase.mpr ⟨zv,mem_univ _⟩⟩
  exact ⟨P.p.last z,((mem_pClosedNbhd_overlap I x z).mp m).2.trans le.le⟩

lemma preimage (f : cardGraph G b ≃g cardGraph H d) (z : away b)
    (hz : (f z).val = D.σ u) :
    z.val ≠ v ∧ (cardGraph G b).degree z = (cardGraph G b).degree ⟨v,P.p.other.symm⟩ := by
  constructor
  · intro h
    apply P.bad
    apply match_hole P.tall P.symm.tall P.p.opp.1 P.q.top.1 P.p.off P.s.off
      P.p.other P.s.other f
    rw [← show z = ⟨v,P.p.other.symm⟩ from Subtype.ext h]
    exact hz
  rw [← f.degree_eq,tall_card_deg P.symm.tall P.q.top.1 P.s.off,
    tall_card_deg P.tall P.p.opp.1 P.p.off,hz,if_pos rfl,if_pos rfl,
    P.eqH P.tall P.bad]
  exact (kelly_degrees_eq (le_trans (by decide) D.hn) G H D.σ D.cards v).symm

lemma no_near (near : G.degree x + 1 = pMaxDeg G) : x ∉ pClosedNbhd G u := by
  intro hit
  obtain ⟨f⟩ := P.crossed_card
  obtain ⟨z,hz⟩ := f.surjective (⟨D.σ u,P.s.other.symm⟩ : away d)
  have he : (f z).val = D.σ u := congrArg Subtype.val hz
  obtain ⟨nv,deg⟩ := P.preimage f z he
  have nb : x ≠ b := by
    intro h
    have m : G.degree b = pMaxDeg G := (mem_filter.mp P.p.opp.1).2
    rw [h,m] at near;omega
  let X : away b := ⟨x,nb⟩
  let U : away b := ⟨u,P.r.ne.symm⟩
  have fm : (f X).val ∈ pClosedNbhd H (D.σ v) := by
    rw [← P.align_left f]
    exact (closed_induce_iff (G := H) (f U) (f X)).mp ((mem_pClosedNbhd_iso f U X).mp
      ((closed_induce_iff (G := G) U X).mpr hit))
  have miss : z.val ∉ pClosedNbhd G x := by
    intro h
    have m := (closed_induce_iff (G := H) (f X) (f z)).mp
      ((mem_pClosedNbhd_iso f X z).mp ((closed_induce_iff (G := G) X z).mpr h))
    rw [he] at m
    exact P.s.avoids (outerSet_mem.mpr P.q.mem) _ fm m
  let V : away b := ⟨v,P.p.other.symm⟩
  have last : TwoLate (cardRep I b) V z := fun t tv tz =>
    P.last_pair near hit miss nv t.val (fun g => tv (Subtype.ext g)) (fun g => tz (Subtype.ext g))
  obtain ⟨j,hj⟩ := last.interchange deg.symm
  apply P.bad
  apply match_hole P.tall P.symm.tall P.p.opp.1 P.q.top.1 P.p.off P.s.off
    P.p.other P.s.other (j.trans f)
  change (f (j V)).val = _
  rw [hj,he]

end CrossPair

end
end HKOSNoFlanks

/- Match both maxima in the card at u. The maximum missing v may acquire
new twins, so normalize the isomorphism within that class. -/

namespace HKOSNoFlanks
noncomputable section
open SimpleGraph ReconstructionConjecture Finset
open scoped Classical

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {I : PIntervalRep G} {J : PIntervalRep H}
  {a b v d e w u x : Fin n}

namespace CrossPair
variable {D : NoFlanks G H} (P : CrossPair D I J a b v d e u)
include P

lemma universal (z : away u) : z ∈ pVmax (cardGraph G u) ↔ z.val = a := by
  rw [P.r.survives]
  constructor
  · rintro ⟨m,h⟩
    exact (P.high m).resolve_right (fun e => h (by rw [e]))
  intro h
  rw [h]
  exact ⟨P.p.top.1,Ne.symm (P.p.base.distinct P.p.top P.p.opp)⟩

lemma second_degree : (cardGraph G u).degree ⟨b,P.r.ne⟩ + 1 = pMaxDeg G := by
  have h := degree_induce_compl G u (⟨b,P.r.ne⟩ : away u)
  have adj : G.Adj u b :=
    ((mem_pClosedNbhd G u b).mp (closed_symm P.r.mem.mem)).resolve_left P.r.ne
  have eb : G.degree b = pMaxDeg G := (mem_filter.mp P.p.opp.1).2
  have hi := D.maxG
  rw [h,if_pos adj]
  dsimp only
  omega

lemma almost (z : away u) (deg : (cardGraph G u).degree z + 1 = pMaxDeg G) :
    pClosedNbhd (cardGraph G u) z =
      pClosedNbhd (cardGraph G u) ⟨b,P.r.ne⟩ := by
  have m : v ∉ pClosedNbhd G z.val := by
    have h := degree_induce_compl G u z
    change (cardGraph G u).degree z = _ at h
    split_ifs at h with hz
    · have hi := D.maxG
      have m : z.val ∈ pVmax G := mem_filter.mpr ⟨mem_univ _,by omega⟩
      rcases P.high m with e|e
      · exact False.elim (P.r.off (e ▸ (mem_pClosedNbhd G _ _).mpr (.inr hz.symm)))
      rw [e];exact P.p.off
    exact fun k => P.rev.no_near (x := z.val) (by omega) (closed_symm k)
  have db := P.second_degree
  apply eq_of_subset_of_card_le
  · intro t ht
    rw [closed_induce_iff (G := G)]
    exact (single_miss P.tall P.p.opp.1 P.p.off _).mpr (fun e =>
      m (e ▸ (closed_induce_iff (G := G) z t).mp ht))
  rw [closed_card,closed_card]
  exact (db.trans deg.symm).le

lemma normalize : ∃ f : cardGraph G u ≃g cardGraph H (D.σ u),
    (f ⟨a,P.r.other⟩).val = d ∧ (f ⟨b,P.r.ne⟩).val = e := by
  obtain ⟨f⟩ := D.cards u
  let B : away u := ⟨b,P.r.ne⟩
  have h := P.symm.almost (f B) (by rw [f.degree_eq,← D.delta];exact P.second_degree)
  obtain ⟨j,hj⟩ := swap_twins h
  refine ⟨f.trans j,?_,congrArg Subtype.val hj⟩
  rw [← P.symm.universal,← mem_pVmax_iso,P.universal]

end CrossPair

end
end HKOSNoFlanks

/- Remove the two maxima. Their crossed cards determine an isomorphism of
the remaining interval graphs. The normalized outsider cards determine a
second bijection on the same vertex sets, preserving all edges away from u. -/

namespace HKOSNoFlanks
noncomputable section
open SimpleGraph ReconstructionConjecture Finset
open scoped Classical

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {I : PIntervalRep G} {J : PIntervalRep H}
  {a b v d e w u x : Fin n}

def flattenPair (A : away b) : dbl A ≃ {z : Fin n // z ≠ b ∧ z ≠ A.val} where
  toFun z := ⟨z.val.val,z.val.property,fun e => z.property (Subtype.ext e)⟩
  invFun z := ⟨⟨z.val,z.property.1⟩,fun e => z.property.2 (congrArg Subtype.val e)⟩
  left_inv _ := rfl
  right_inv _ := rfl

def transportPair (A : away b) (B : away e) (l : Fin n ≃ Fin n)
    (h : ∀ z, (z ≠ b ∧ z ≠ A.val) ↔ (l z ≠ e ∧ l z ≠ B.val)) : dbl A ≃ dbl B :=
  ((flattenPair A).trans (l.subtypeEquiv h)).trans (flattenPair B).symm

namespace CrossPair
variable {D : NoFlanks G H} (P : CrossPair D I J a b v d e u)
include P

abbrev core (P : CrossPair D I J a b v d e u) :=
  eraseOne (cardGraph G b) (⟨a,P.ab⟩ : away b)

lemma core_iso : Nonempty (P.core ≃g P.symm.core) := by
  obtain ⟨f⟩ := P.crossed_card
  obtain ⟨l,hb,hl⟩ := Shift.restore b d f.toEquiv
  have eq (z : away b) : l z.val = (f z).val := hl z
  have ha : l a = e := (eq ⟨a,P.ab⟩).trans (congrArg Subtype.val (P.align_max f))
  have h (z : Fin n) : (z ≠ b ∧ z ≠ a) ↔ (l z ≠ e ∧ l z ≠ d) := by
    rw [← ha,← hb,l.injective.ne_iff,l.injective.ne_iff,and_comm]
  refine ⟨⟨transportPair (⟨a,P.ab⟩ : away b) (⟨d,P.symm.ab⟩ : away e) l h,?_⟩⟩
  intro z t
  change H.Adj (l z.val.val) (l t.val.val) ↔ G.Adj z.val.val t.val.val
  rw [eq,eq]
  exact f.map_rel_iff

abbrev mark (P : CrossPair D I J a b v d e u) : dbl (⟨a,P.ab⟩ : away b) :=
  ⟨⟨u,P.r.ne.symm⟩,fun h => P.r.other (congrArg Subtype.val h).symm⟩

lemma core_marked : ∃ j : P.core ≃g P.symm.core, j P.mark = P.symm.mark := by
  obtain ⟨g⟩ := P.core_iso
  obtain ⟨f,fa,fb⟩ := P.normalize
  obtain ⟨l,hu,hl⟩ := Shift.restore u (D.σ u) f.toEquiv
  have eq (z : away u) : l z.val = (f z).val := hl z
  have ha : l a = d := (eq ⟨a,P.r.other⟩).trans fa
  have hb : l b = e := (eq ⟨b,P.r.ne⟩).trans fb
  have h (z : Fin n) : (z ≠ b ∧ z ≠ a) ↔ (l z ≠ e ∧ l z ≠ d) := by
    rw [← ha,← hb,l.injective.ne_iff,l.injective.ne_iff]
  let A : away b := ⟨a,P.ab⟩
  let B : away e := ⟨d,P.symm.ab⟩
  let k := transportPair A B l h
  let L : PIntervalRep P.core := (cardRep I b).induce (dbl A)
  refine Shift.point (x := P.mark) (z := P.symm.mark) L
    (fun t => neg_le_neg_iff.mp (P.r.last t.val.val)) g k
    (Subtype.ext (Subtype.ext hu)) ?_
  intro z hz t ht
  let Z : away u := ⟨z.val.val,fun e => hz (Subtype.ext (Subtype.ext e))⟩
  let T : away u := ⟨t.val.val,fun e => ht (Subtype.ext (Subtype.ext e))⟩
  rw [closed_induce_iff (G := cardGraph H e),closed_induce_iff (G := cardGraph G b),
    closed_induce_iff (G := H),closed_induce_iff (G := G)]
  change l T.val ∈ pClosedNbhd H (l Z.val) ↔ T.val ∈ pClosedNbhd G Z.val
  rw [eq,eq,← closed_induce_iff (G := H) (f Z) (f T),← closed_induce_iff (G := G) Z T,
    mem_pClosedNbhd_iso f]

end CrossPair

end
end HKOSNoFlanks

/- Insert one maximum, then point the remaining card and insert the other.
This leaves only the non-tall two-singleton case of HKOS Lemma 51. -/

namespace HKOSNoFlanks
noncomputable section
open SimpleGraph ReconstructionConjecture Finset
open scoped Classical

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {I : PIntervalRep G} {J : PIntervalRep H}
  {a b v d e w u x : Fin n}

namespace CrossPair
variable {D : NoFlanks G H} (P : CrossPair D I J a b v d e u)
include P

lemma at_mark (z : dbl (⟨a,P.ab⟩ : away b)) :
    (cardGraph G b).Adj ⟨a,P.ab⟩ z.val ↔ z ≠ P.mark := by
  have ne : z.val.val ≠ a := fun h => z.property (Subtype.ext h)
  have t := single_miss P.tall P.p.top.1 P.r.off z.val.val
  rw [mem_pClosedNbhd,or_iff_right ne] at t
  change G.Adj a z.val.val ↔ _
  rw [t,ne_eq,ne_eq,Subtype.ext_iff,Subtype.ext_iff]

lemma uncross : Nonempty (cardGraph G b ≃g cardGraph H e) := by
  obtain ⟨j,hj⟩ := P.core_marked
  apply Shift.add_vertex (G := cardGraph G b) (H := cardGraph H e)
    (x := (⟨a,P.ab⟩ : away b)) (z := (⟨d,P.symm.ab⟩ : away e)) j
  intro z
  rw [P.at_mark,P.symm.at_mark,← hj,j.injective.ne_iff]

lemma impossible : False := by
  obtain ⟨k⟩ := P.uncross
  exact P.bad (P.p.tall_pair P.tall P.symm.tall P.q.opp.1 P.q.off (D.cards v).some k)

end CrossPair

theorem from_short_solos
    (short : ∀ {n} {G H : SimpleGraph (Fin n)} {I : PIntervalRep G} {J : PIntervalRep H}
      {a b v d e u} {D : NoFlanks G H}, EndsPair D I J a b v d e u →
      ¬ Tall G → ¬ Tall H → Nonempty (G ≃g H)) :
    OMA.R_ReconstructionConjecture_reconstruction_conjecture_R1_H1_R1_H2_R2.H3 := by
  apply from_solos
  · exact fun D p q => mixed_case D p q
  intro n G H I J a b v d e u D p q r s
  have P : EndsPair D I J a b v d e u := ⟨p,q,r,s⟩
  by_cases g : Tall G
  · by_contra bad
    exact (show CrossPair D I J a b v d e u from ⟨P,g,bad⟩).impossible
  exact short P g fun h => g (D.rev.tall h)

end
end HKOSNoFlanks

/- The right strip beyond the new left maximum after deleting u. -/
namespace HKOSNoFlanks
noncomputable section
open SimpleGraph ReconstructionConjecture Finset
open scoped Classical

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {I : PIntervalRep G} {J : PIntervalRep H}
  {a b v d e w u x c k : Fin n}

structure InnerStrip (I : PIntervalRep G) (u c : Fin n) : Prop where
  high : c ∈ pVmax G
  early : I.r u < I.l c
  start : ∀ z, z ≠ u → I.l c ≤ I.r z

def strip (I : PIntervalRep G) (c : Fin n) := univ.filter fun z => I.r c < I.l z

lemma strip_mem (z : Fin n) : z ∈ strip I c ↔ I.r c < I.l z :=
  mem_filter.trans (and_iff_right (mem_univ _))

lemma Solo.strip_exists (p : Solo I a b v) (r : Solo (pReflect I) b a u)
    (short : ¬ Tall G) : ∃ c, InnerStrip I u c ∧ v ∈ strip I c := by
  obtain ⟨y,hy⟩ := r.next r.single
  have m := ((keep_max r.delta y).mp hy.1).1
  have miss := run_free r.delta hy.1
  have h : I.r u < I.l y.val := by
    by_contra! le
    exact miss ((mem_pClosedNbhd_overlap I _ _).mpr
      ⟨le,(I.hlr u).trans ((neg_le_neg_iff.mp (r.last y.val)))⟩)
  refine ⟨y.val,⟨m,h,fun z hz => neg_le_neg_iff.mp (hy.2 ⟨z,hz⟩)⟩, (strip_mem _).mpr ?_⟩
  by_contra! le
  have l := neg_le_neg_iff.mp (hy.2 ⟨v,(gap_ne (p.gap_other r)).symm⟩)
  have hv := (mem_pClosedNbhd_overlap I y.val v).mpr
    ⟨l,le⟩
  have he := (p.mem.max_iff m).mp (closed_symm hv)
  apply r.separate short hy
  ext z
  rw [closed_induce_iff (G := G),closed_induce_iff (G := G)]
  change z.val ∈ pClosedNbhd G y.val ↔ z.val ∈ pClosedNbhd G a
  rw [he]

namespace InnerStrip
variable (p : InnerStrip I u c)
include p

lemma miss : u ∉ pClosedNbhd G c :=
  fun h => p.early.not_ge ((mem_pClosedNbhd_overlap I _ _).mp h).1

lemma ne : c ≠ u := fun h => p.miss ((mem_pClosedNbhd _ _ _).mpr (.inl h.symm))

lemma misses (z : Fin n) : z ∈ strip I c ↔ z ≠ u ∧ z ∉ pClosedNbhd G c := by
  rw [strip_mem]
  refine ⟨fun h => ⟨?_,fun e => h.not_ge ((mem_pClosedNbhd_overlap I _ _).mp e).2⟩,?_⟩
  · rintro rfl
    exact h.not_ge ((I.hlr _).trans (p.early.le.trans (I.hlr _)))
  exact fun h => lt_of_not_ge fun e =>
    h.2 ((mem_pClosedNbhd_overlap I _ _).mpr ⟨p.start _ h.1,e⟩)

lemma room (hn : pMaxDeg G + 4 ≤ n) : 2 ≤ (strip I c).card := by
  have eq : strip I c = (univ \ pClosedNbhd G c).erase u := by
    ext z
    rw [p.misses,mem_erase,mem_sdiff,and_iff_right (mem_univ _)]
  have h : G.degree c = pMaxDeg G := (mem_filter.mp p.high).2
  rw [eq,card_erase_of_mem (mem_sdiff.mpr ⟨mem_univ _,p.miss⟩),
    card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,closed_card,h]
  omega

lemma gap (hv : v ∈ strip I c) : Gap G u v :=
  no_bridge I p.high p.early ((strip_mem _).mp hv)

lemma off : u ∉ pClosedNbhdSet G (strip I c) := by
  intro h
  obtain ⟨v,hv,e⟩ := mem_biUnion.mp h
  exact p.gap hv u (closed_self _ _) e

end InnerStrip
end
end HKOSNoFlanks

/- In the card missing v, test for vertices across a surviving maximum from u. -/
namespace HKOSNoFlanks
noncomputable section
open SimpleGraph ReconstructionConjecture Finset
open scoped Classical

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {I : PIntervalRep G} {J : PIntervalRep H}
  {a b v d e w u x c k : Fin n}

def acrossMax {V : Type} [Fintype V] [DecidableEq V] (K : SimpleGraph V) (s z : V) :=
  ∃ y ∈ pVmax K, s ∉ pClosedNbhd K y ∧ z ∉ pClosedNbhd K y ∧ ¬ pSideEqv K {y} s z

lemma acrossMax_iso {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {K : SimpleGraph V} {L : SimpleGraph W} (f : K ≃g L) (s z : V) :
    acrossMax K s z ↔ acrossMax L (f s) (f z) := by
  unfold acrossMax
  rw [← f.toEquiv.exists_congr_right]
  simp only [show ⇑f.toEquiv = ⇑f from rfl,← mem_pVmax_iso f,← mem_pClosedNbhd_iso f,
    pSideEqv_iso f,image_singleton]

namespace InnerStrip
variable (p : InnerStrip I u c) (q : InnerStrip J x k)
include p

lemma beyond_max (hm : a ∈ pVmax G) (miss : u ∉ pClosedNbhd G a)
    (h : I.r a < I.l v) : v ∈ strip I c := by
  have ne : v ≠ u := by
    intro e
    subst v
    exact (p.start a (fun e => miss ((mem_pClosedNbhd _ _ _).mpr (.inl e.symm)))).not_gt
      (h.trans_le ((I.hlr _).trans p.early.le))
  apply (p.misses _).mpr
  refine ⟨ne,fun e => ?_⟩
  have eq : pClosedNbhd G a = pClosedNbhd G c := by
    refine max_closed_eq hm fun z hz => (mem_pClosedNbhd_overlap I _ _).mpr
      ⟨p.start z (fun g => miss (g ▸ hz)),?_⟩
    exact ((mem_pClosedNbhd_overlap I _ _).mp hz).2.trans
      (h.le.trans ((mem_pClosedNbhd_overlap I _ _).mp e).2)
  rw [← eq] at e
  exact h.not_ge ((mem_pClosedNbhd_overlap I _ _).mp e).2

lemma test (s : Solo I a b v) (r : Solo (pReflect I) b a u)
    (hv : v ∈ strip I c) (z : away v) :
    z.val ∈ strip I c ↔ acrossMax (cardGraph G v) ⟨u,gap_ne (p.gap hv)⟩ z := by
  let U : away v := ⟨u,gap_ne (p.gap hv)⟩
  constructor
  · intro h
    have m := ((p.misses _).mp hv).2
    let C : away v := ⟨c,fun e => m ((mem_pClosedNbhd _ _ _).mpr (.inl e.symm))⟩
    have hi := (keep_max s.delta C).mpr
      ⟨p.high,fun e => m ((mem_pClosedNbhd _ _ _).mpr (.inr e.symm))⟩
    exact ⟨C,hi,mt (closed_induce_iff (G := G) C U).mp p.miss,
      (opposite_iff (I := cardRep I v) (z := U) s.conn hi p.early z).mp ((strip_mem _).mp h)⟩
  rintro ⟨y,hy,miss,h⟩
  have m := mt (closed_induce_iff (G := G) y U).mpr miss
  have l : I.r u < I.l y.val := lt_of_not_ge fun e => m
    ((mem_pClosedNbhd_overlap I _ _).mpr ⟨e,(I.hlr u).trans (neg_le_neg_iff.mp (r.last _))⟩)
  exact p.beyond_max ((keep_max s.delta y).mp hy).1 m
    ((opposite_iff (I := cardRep I v) (z := U) s.conn hy l z).mpr h)

end InnerStrip
end
end HKOSNoFlanks

/- The boundary of the right piece is a clean clique separator. -/
namespace HKOSNoFlanks
noncomputable section
open SimpleGraph Finset ReconstructionConjecture
open scoped Classical

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {I : PIntervalRep G} {J : PIntervalRep H}
  {a b c x y v w : Fin n} {F T : Finset (Fin n)}

lemma InnerStrip.cut (p : InnerStrip I x a) (hv : v ∈ strip I a) :
    IsCleanSep G (outside G (strip I a)) (rim G (strip I a)) (strip I a) := by
  let B := strip I a
  let A := outside G B
  obtain ⟨u,hu,h⟩ := exists_min_image B I.l ⟨v,hv⟩
  have xu : x ∈ A := mem_sdiff.mpr ⟨mem_univ _,p.off⟩
  obtain ⟨z,hz,k⟩ := exists_max_image A I.r ⟨x,xu⟩
  have bound (b : Fin n) (hb : b ∉ B) : I.l b ≤ I.r a :=
    le_of_not_gt (mt (strip_mem b).mpr hb)
  have out (b : Fin n) (hb : b ∈ A) : b ∉ B :=
    fun e => (mem_sdiff.mp hb).2 (in_patch e)
  have au := (strip_mem u).mp hu
  have zu : I.r z < I.l u := lt_of_not_ge fun e => (mem_sdiff.mp hz).2
    (mem_biUnion.mpr ⟨u,hu,(mem_pClosedNbhd_overlap I _ _).mpr
      ⟨e,(bound z (out z hz)).trans (au.le.trans (I.hlr u))⟩⟩)
  obtain ⟨r,hr,hr'⟩ := exists_between (max_lt au zu)
  refine isCleanSep_of_cutpoint I _ _ _ r
    (disjoint_left.mpr fun _ e g => (mem_sdiff.mp e).2 (mem_sdiff.mp g).1)
    (disjoint_left.mpr fun _ e => (mem_sdiff.mp e).2)
    (disjoint_left.mpr fun b => out b) ?_
    (fun b hb => (k _ hb).trans_lt ((le_max_right _ _).trans_lt hr)) ?_
    (fun b hb => hr'.trans_le (h b hb))
  · ext b
    simp only [mem_union,outside,rim,mem_sdiff,mem_univ,true_and]
    tauto
  intro c hc
  obtain ⟨m,nc⟩ := mem_sdiff.mp hc
  obtain ⟨b,hb,he⟩ := mem_biUnion.mp m
  exact ⟨(bound c nc).trans ((le_max_left _ _).trans hr.le),
    hr'.le.trans ((h b hb).trans ((mem_pClosedNbhd_overlap I _ _).mp he).1)⟩

lemma InnerStrip.witness (p : InnerStrip I x a) (c : Fin n) (hc : c ∈ rim G (strip I a)) :
    ∃ z ∈ outside G (strip I a), G.Adj c z := by
  obtain ⟨m,nc⟩ := mem_sdiff.mp hc
  obtain ⟨b,hb,he⟩ := mem_biUnion.mp m
  have na : a ∉ pClosedNbhdSet G (strip I a) := by
    intro e
    obtain ⟨u,hu,he'⟩ := mem_biUnion.mp e
    exact ((p.misses u).mp hu).2 (closed_symm he')
  refine ⟨a,mem_sdiff.mpr ⟨mem_univ _,na⟩, (I.hadj _ _).mpr ⟨?_,?_,?_⟩⟩
  · exact fun e => na (e ▸ (mem_sdiff.mp hc).1)
  · exact le_of_not_gt (mt (strip_mem c).mpr nc)
  exact (I.hlr a).trans (((strip_mem b).mp hb).le.trans ((mem_pClosedNbhd_overlap I _ _).mp he).1)

lemma strip_remote (l : ∀ z, I.l z ≤ I.l v) : RemoteIn G (strip I a) v := by
  intro c hc e z hz _
  have h := (strip_mem _).mp hz
  have nc := (mem_sdiff.mp hc).2
  have ca : I.l c ≤ I.r a := le_of_not_gt fun g => nc ((strip_mem _).mpr g)
  exact (I.hadj _ _).mpr ⟨fun he => nc (he.symm ▸ hz),
    ca.trans (h.le.trans (I.hlr z)),(l z).trans ((I.hadj _ _).mp e).2.1⟩

end
end HKOSNoFlanks

/- Marking v on the u-card also determines the strip, with boundary degrees. -/
namespace HKOSNoFlanks
noncomputable section
open SimpleGraph ReconstructionConjecture Finset
open scoped Classical

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {I : PIntervalRep G} {J : PIntervalRep H}
  {a b v d e w u x c k : Fin n}

namespace InnerStrip
variable (p : InnerStrip I u c) (q : InnerStrip J x k)
include p

lemma left_card : RightMax (pReflect (cardRep I u)) ⟨c,p.ne⟩ :=
  ⟨(keep_max (max_of_survivor p.high p.miss) _).mpr
    ⟨p.high,fun e => p.miss ((mem_pClosedNbhd _ _ _).mpr (.inr e.symm))⟩,
    fun z => neg_le_neg (p.start _ z.property)⟩

lemma in_card (z : away u) :
    z.val ∈ strip I c ↔ z ∉ pClosedNbhd (cardGraph G u) ⟨c,p.ne⟩ := by
  rw [p.misses,closed_induce_iff (G := G),and_iff_right (show z.val ≠ u from z.property)]

lemma degree (z : away u) (h : z.val ∈ pClosedNbhdSet G (strip I c)) :
    (cardGraph G u).degree z = G.degree z.val := by
  obtain ⟨t,ht,e⟩ := mem_biUnion.mp h
  exact (degree_induce_compl G u z).trans (if_neg fun g =>
    p.gap ht _ ((mem_pClosedNbhd _ _ _).mpr (.inr g)) e)

include q

lemma marked (hc : (cardGraph G u).Connected)
    (f : cardGraph G u ≃g cardGraph H x)
    (t : Solo J d e w)
    (V : away u) (hv : V.val ∈ strip I c) (he : (f V).val = w)
    (z : away u) : z.val ∈ strip I c ↔ (f z).val ∈ strip J k := by
  let C : away u := ⟨c,p.ne⟩
  have left : RightMax (pReflect (cardRep J x)) (f C) := by
    rcases ((endMax_iso f C).mp (p.left_card.endMax hc)).either (cardRep J x)
        (f.connected_iff.mp hc) with h|h
    · apply False.elim
      apply (p.in_card _).mp hv
      apply (mem_pClosedNbhd_iso f C V).mpr
      exact (h.outer_latest (o := f V) (fun y => show J.l y.val ≤ J.l (f V).val by
        rw [he]; exact t.last _)).mem
    exact h
  rw [p.in_card,q.in_card,mem_pClosedNbhd_iso f,left.twins q.left_card]

lemma annot (f : cardGraph G u ≃g cardGraph H x)
    (m : ∀ z : away u, z.val ∈ strip I c ↔ (f z).val ∈ strip J k) :
    AnnotIso G H (strip I c) (rim G (strip I c)) (strip J k) (rim H (strip J k)) := by
  apply annot_of_card f p.off q.off m
  intro z hz
  have h := (mem_sdiff.mp hz).1
  have safe := patch_map f (.inl (fun r => p.off (in_patch r)))
    (.inl (fun r => q.off (in_patch r))) m z
  rw [← p.degree z h, ← q.degree _ (safe.mp h), f.degree_eq]

end InnerStrip
end
end HKOSNoFlanks

/- A marked opposite endpoint suffices if Δ ≤ n−4. -/
namespace HKOSNoFlanks
noncomputable section
open SimpleGraph ReconstructionConjecture Finset
open scoped Classical

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {I : PIntervalRep G} {J : PIntervalRep H}
  {a b v d e w u x c k : Fin n}

variable {D : NoFlanks G H}

theorem EndsPair.strip_glue (P : EndsPair D I J a b v d e u)
    (hn : pMaxDeg G + 4 ≤ n)
    (f : cardGraph G v ≃g cardGraph H (D.σ v))
    (hf : (f ⟨u,gap_ne (P.p.gap_other P.r)⟩).val = D.σ u) : Nonempty (G ≃g H) := by
  have hn' : pMaxDeg H + 4 ≤ n := D.delta ▸ hn
  obtain ⟨c,p,hv⟩ := P.p.strip_exists P.r (by unfold Tall;omega)
  obtain ⟨k,q,hw⟩ := P.q.strip_exists P.s (by unfold Tall;omega)
  have uv := gap_ne (p.gap hv)
  have xw := gap_ne (q.gap hw)
  have eq : f ⟨u,uv⟩ = ⟨D.σ u,xw⟩ := Subtype.ext hf
  have m (z : away v) : z.val ∈ strip I c ↔ (f z).val ∈ strip J k := by
    rw [p.test P.p P.r hv,q.test P.q P.s hw,acrossMax_iso f,eq]
  obtain ⟨j,hj⟩ := align_card (I := pReflect I) (fun z => neg_le_neg (P.p.last z))
    uv xw f eq (D.cards u).some
  let V : away u := ⟨v,uv.symm⟩
  have ann := p.annot q j (p.marked q P.r.conn j P.q V hv (congrArg Subtype.val hj))
  have lv := strip_remote (a := c) P.p.last
  have lw := strip_remote (a := k) P.q.last
  have patch := patch_map f (.inr (lv.covers hv (p.room hn)))
    (.inr (lw.covers hw (q.room hn'))) m
  refine reconst_by_sep (p.cut hv) (q.cut hw) ?_ ann
  refine distant_vertex_lemma (p.cut hv) (q.cut hw) p.witness q.witness hv hw lv lw
    (kelly_nbhd_deg_count_eq (le_trans (by decide) D.hn) G H D.σ D.cards v) f ?_ ?_
  · intro z
    rw [outside,outside,mem_sdiff,mem_sdiff,patch,and_iff_right (mem_univ _),
      and_iff_right (mem_univ _)]
  intro z
  rw [rim,rim,mem_sdiff,mem_sdiff,patch,m]

end
end HKOSNoFlanks

/- If the opposite outsider is not marked, the new right end has a unique outsider. -/
namespace HKOSNoFlanks
noncomputable section
open SimpleGraph ReconstructionConjecture Finset
open scoped Classical

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {I : PIntervalRep G} {J : PIntervalRep H}
  {a b v d e w u x c k : Fin n}

structure SecondOut (I : PIntervalRep G) (a b v : Fin n) (y : away v) : Prop where
  solo : Solo I a b v
  short : ¬ Tall G
  next : ∃ t, RightMax (cardRep I v) t ∧ outerSet (cardGraph G v) t = {y}

lemma Solo.second (p : Solo I a b v) (r : Solo (pReflect I) b a u)
    (q : Solo J d e w) (s : Solo (pReflect J) e d x)
    (sh : ¬ Tall G) (th : ¬ Tall H)
    (f : cardGraph G v ≃g cardGraph H w)
    (bad : (f ⟨u,gap_ne (p.gap_other r)⟩).val ≠ x) :
    SecondOut I a b v (f.symm ⟨x,gap_ne (q.gap_other s)⟩) := by
  let B : away v := ⟨b,p.other⟩
  let E : away w := ⟨e,q.other⟩
  let U : away v := ⟨u,gap_ne (p.gap_other r)⟩
  let X : away w := ⟨x,gap_ne (q.gap_other s)⟩
  have one (z : away w) : OuterAt (cardGraph H w) E z ↔ z = X := by
    rw [q.stays th,s.single,mem_singleton,Subtype.ext_iff]
  have right : RightMax (cardRep I v) (f.symm E) := by
    apply (((endMax_iso f.symm E).mp (q.left.endMax q.conn)).either
      (cardRep I v) p.conn).resolve_right
    intro h
    have ou : OuterAt (cardGraph G v) B U := (p.stays sh U).mpr (outerSet_mem.mpr r.mem)
    have hu : OuterAt (cardGraph G v) (f.symm E) U := by
      intro z hz
      rw [h.twins p.left]
      exact ou z hz
    have k := (outerAt_iso f _ _).mp hu
    rw [f.apply_symm_apply] at k
    exact bad (congrArg Subtype.val ((one _).mp k))
  refine ⟨p,sh,f.symm E,right,?_⟩
  ext z
  rw [outerSet_mem,outerAt_iso f,f.apply_symm_apply,one,mem_singleton,← f.eq_symm_apply]

namespace SecondOut
variable {y : away v} (t : SecondOut I a b v y)
include t

lemma late (z : away v) : I.l z.val ≤ I.l y.val := by
  obtain ⟨m,hm,h⟩ := t.next
  obtain ⟨s,_,hs⟩ := exists_max_image univ (cardRep I v).l ⟨y,mem_univ _⟩
  have e := outerSet_mem.mpr (hm.outer_latest (o := s) (fun w => hs w (mem_univ _)))
  rw [h,mem_singleton] at e
  exact e ▸ hs z (mem_univ _)

lemma miss : y.val ∉ pClosedNbhd G b := by
  obtain ⟨m,hm,h⟩ := t.next
  have o : OuterAt (cardGraph G v) m y := outerSet_mem.mp (by rw [h];simp)
  exact mt (closed_induce_iff (G := G) ⟨b,t.solo.other⟩ y).mpr
    (o.avoids_max t.solo.left.1 (Ne.symm (t.solo.separate t.short hm)))

lemma delta : pMaxDeg (cardGraph G y.val) = pMaxDeg G :=
  max_of_survivor t.solo.opp.1 t.miss

end SecondOut
end
end HKOSNoFlanks

/- Deleting the next outsider exposes exactly the original one. -/
namespace HKOSNoFlanks
noncomputable section
open SimpleGraph ReconstructionConjecture Finset
open scoped Classical

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {I : PIntervalRep G} {J : PIntervalRep H}
  {a b v d e w u x c k : Fin n}

namespace SecondOut
variable {y : away v} (t : SecondOut I a b v y)
include t

lemma before (z : away y.val) (hz : z ∈ pVmax (cardGraph G y.val)) :
    I.r z.val < I.l y.val := by
  have h := t.solo
  have m := ((keep_max t.delta _).mp hz).1
  have l : I.l z.val ≤ I.l y.val := t.late
    ⟨z.val,fun e => (h.mem.lt h.base.conn (h.base.proper a)).ne (e ▸ (mem_filter.mp m).2)⟩
  exact lt_of_not_ge fun e => run_free t.delta hz
    ((mem_pClosedNbhd_overlap I _ _).mpr ⟨l.trans (I.hlr _),e⟩)

lemma right : (⟨v,Ne.symm y.property⟩ : away y.val) ∈ pF2 (cardRep I y.val) :=
  (mem_pF2 _ _).mpr fun z hz => (t.before z hz).trans_le (t.solo.last _)

lemma cover : ∃ z ∈ pVmax (cardGraph G y.val), ∀ s : away y.val,
    s.val ≠ v → I.l s.val ≤ I.r z.val := by
  obtain ⟨m,hm,h⟩ := t.next
  let U : away v := ⟨b,t.solo.other⟩
  obtain ⟨s,hs⟩ := not_subset.mp (show ¬ pClosedNbhd (cardGraph G v) U ⊆
      pClosedNbhd (cardGraph G v) m from fun h =>
    t.solo.separate t.short hm (max_closed_eq t.solo.left.1 h).symm)
  obtain ⟨z,hz⟩ := hm.crossing ⟨s,hs.2⟩
  have hi := (hz.singleton h).1
  have ny : y ∉ pClosedNbhd (cardGraph G v) z := fun e =>
    ((hz.test _).mp (h.symm ▸ mem_singleton_self y)).not_ge
      ((mem_pClosedNbhd_overlap (cardRep I v) _ _).mp e).2
  have miss := mt (closed_induce_iff (G := G) z y).mpr ny
  let Z : away y.val := ⟨z.val,fun e => miss ((mem_pClosedNbhd _ _ _).mpr (.inl e.symm))⟩
  refine ⟨Z,(keep_max t.delta Z).mpr ⟨((keep_max t.solo.delta z).mp hi).1,
    fun e => miss ((mem_pClosedNbhd _ _ _).mpr (.inr e.symm))⟩,?_⟩
  intro w nw
  apply le_of_not_gt
  intro e
  have r := (hz.test ⟨w.val,nw⟩).mpr e
  rw [h,mem_singleton] at r
  exact w.property (congrArg Subtype.val r)

lemma flank (hc : (cardGraph G y.val).Connected) (z : away y.val) :
    z ∈ pFlankVerts (cardGraph G y.val) ↔ z.val = v := by
  rw [(split_raw (cardRep I y.val) hc).cover]
  refine ⟨fun h => ?_,fun e =>
    .inr ((show (⟨v,Ne.symm y.property⟩ : away y.val) = z from Subtype.ext e.symm) ▸ t.right)⟩
  rcases h with l|r
  · have ex : Exposes I y.val := ⟨t.delta,_,t.right⟩
    have m := (ex.left_iff t.solo.base.tidy t.solo.base.right z).mp l
    rw [t.solo.base.left] at m
    exact False.elim (notMem_empty _ m)
  obtain ⟨s,hs,k⟩ := t.cover
  exact Classical.byContradiction fun ne => ((mem_pF2 _ _).mp r s hs).not_ge (k z ne)

end SecondOut
end
end HKOSNoFlanks

/- Choose the deletion so that the tip still has a neighbor. -/
namespace HKOSNoFlanks
noncomputable section
open SimpleGraph Finset ReconstructionConjecture
open scoped Classical

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {I : PIntervalRep G} {J : PIntervalRep H}
  {a b c x y v w : Fin n} {F T : Finset (Fin n)}

lemma add_tip_conn {s : away y} (h : (eraseOne (cardGraph H y) s).Connected)
    (a : Fin n) (ha : H.Adj y a) (ne : a ≠ s.val) :
    (cardGraph H s.val).Connected := by
  let Y : away s.val := ⟨y,Ne.symm s.property⟩
  let A : away s.val := ⟨a,ne⟩
  let i : eraseOne (cardGraph H y) s →g cardGraph H s.val :=
    ⟨fun z => ⟨z.val.val,fun e => z.property (Subtype.ext e)⟩,fun e => e⟩
  let b : dbl s := ⟨⟨a,(H.ne_of_adj ha).symm⟩,fun e => ne (congrArg Subtype.val e)⟩
  have reach (z : away s.val) : (cardGraph H s.val).Reachable A z := by
    by_cases e : z.val = y
    · rw [show z = Y from Subtype.ext e]
      exact (show (cardGraph H s.val).Adj A Y from ha.symm).reachable
    let c : dbl s := ⟨⟨z.val,e⟩,fun g => z.property (congrArg Subtype.val g)⟩
    exact (h.preconnected b c).map i
  exact { preconnected := fun u z => (reach u).symm.trans (reach z), nonempty := ⟨A⟩ }

namespace SecondOut
variable {y : away v} (t : SecondOut I a b v y)
include t

lemma connected (h : 3 ≤ pMaxDeg G)
    (le : (cardGraph G v).degree y ≤ G.degree v) : (cardGraph G y.val).Connected := by
  obtain ⟨m,hm,k⟩ := t.next
  have o : OuterAt (cardGraph G v) m y := outerSet_mem.mp (by rw [k];simp)
  have ne : m ≠ y := by
    intro e
    have hi := hm.1
    rw [e] at hi
    obtain ⟨z,hz⟩ := not_subset.mp (show ¬ pClosedNbhd (cardGraph G v) ⟨b,t.solo.other⟩ ⊆
        pClosedNbhd (cardGraph G v) m from fun sub =>
      t.solo.separate t.short hm (max_closed_eq t.solo.left.1 sub).symm)
    exact (o.lt t.solo.conn ⟨z,hz.2⟩).ne (mem_filter.mp hi).2
  have hc := dominated_delete t.solo.conn ne (o _ (closed_self _ _))
  by_cases e : a = y.val
  · have big : 2 ≤ (G.neighborFinset v).card := by
      rw [card_neighborFinset_eq_degree]
      apply le_trans _ le
      rw [degree_induce_compl,← e,
        (show G.degree a = pMaxDeg G from (mem_filter.mp t.solo.top.1).2)]
      split <;> omega
    obtain ⟨z,hz,nz⟩ := exists_mem_ne big y.val
    exact add_tip_conn hc z ((mem_neighborFinset _ _ _).mp hz) nz
  exact add_tip_conn hc a
    (((mem_pClosedNbhd _ _ _).mp (closed_symm t.solo.mem.mem)).resolve_left t.solo.ne) e

lemma recognize (z : Fin n) (hd : pMaxDeg (cardGraph G z) = pMaxDeg G)
    (fl : (pF2 (cardRep I z)).Nonempty)
    (one : ∀ r s, r ∈ pF2 (cardRep I z) → s ∈ pF2 (cardRep I z) → r = s) : z = y.val := by
  have ex : Exposes I z := ⟨hd,fl⟩
  have nz : z ≠ v := by
    intro e
    subst z
    obtain ⟨m,hm,_⟩ := t.next
    obtain ⟨s,hs⟩ := fl
    exact ((mem_pF2 _ _).mp hs m hm.1).not_ge (hm.2 s)
  by_contra ne
  have far (s : away z) (le : I.l z ≤ I.l s.val) : s ∈ pF2 (cardRep I z) :=
    (mem_pF2 _ _).mpr fun w hw => (ex.right t.solo.base.right hw).trans_le le
  have eq := one ⟨v,nz.symm⟩ ⟨y.val,Ne.symm ne⟩ (far _ (t.solo.last z)) (far _ (t.late ⟨z,nz⟩))
  exact y.property (congrArg Subtype.val eq.symm)

end SecondOut
end
end HKOSNoFlanks

/- Compare double deletions, allowing either order. -/
namespace HKOSNoFlanks
noncomputable section
open SimpleGraph ReconstructionConjecture Finset
open scoped Classical

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {I : PIntervalRep G} {J : PIntervalRep H}
  {a b v d e w u x c k : Fin n}

abbrev twice (G : SimpleGraph (Fin n)) (v : Fin n) (y : away v) :=
  eraseOne (cardGraph G v) y

def turnPair (G : SimpleGraph (Fin n)) (v : Fin n) (y : away v) :
    twice G v y ≃g twice G y.val ⟨v,Ne.symm y.property⟩ :=
  ⟨transportPair y ⟨v,Ne.symm y.property⟩ (Equiv.refl _) (fun _ => and_comm),Iff.rfl⟩

def cutPair (f : cardGraph G v ≃g cardGraph H w) (y : away v) (z : away w)
    (h : f y = z) : twice G v y ≃g twice H w z :=
  f.induce (by
    subst z
    refine ⟨fun u hu e => hu (f.injective e),f.injective.injOn,?_⟩
    intro t ht
    obtain ⟨r,rfl⟩ := f.surjective t
    exact ⟨r,fun e => ht (congrArg f e),rfl⟩)

lemma pointPair (f : cardGraph G v ≃g cardGraph H w) (y : away v) (z : away w)
    (early : ∀ r, I.r y.val ≤ I.r r)
    (k : twice G v y ≃g twice H w z) : ∃ j : cardGraph G v ≃g cardGraph H w, j y = z := by
  obtain ⟨l,hy,hl⟩ := Shift.restore y z k.toEquiv
  have eq (s : dbl y) : l s.val = k s := hl s
  refine Shift.point (cardRep I v) (fun r => early r.val) f l hy ?_
  intro r hr s hs
  let R : dbl y := ⟨r,hr⟩
  let S : dbl y := ⟨s,hs⟩
  change l S.val ∈ pClosedNbhd _ (l R.val) ↔ S.val ∈ pClosedNbhd _ R.val
  rw [eq,eq,← closed_induce_iff (G := cardGraph H w) (k R) (k S),
    ← closed_induce_iff (G := cardGraph G v) R S,mem_pClosedNbhd_iso k]

namespace SecondOut
variable {y : away v} (t : SecondOut I a b v y)
include t

lemma pull {z : away w} (s : SecondOut J d e w z) (hc : (cardGraph G y.val).Connected)
    (f : cardGraph G y.val ≃g cardGraph H z.val) :
    Nonempty (twice G v y ≃g twice H w z) := by
  let V : away y.val := ⟨v,Ne.symm y.property⟩
  let W : away z.val := ⟨w,Ne.symm z.property⟩
  have h : f V = W := Subtype.ext ((s.flank (f.connected_iff.mp hc) _).mp
    ((mem_pFlankVerts_iso f _).mp ((t.flank hc V).mpr rfl)))
  exact ⟨((turnPair G v y).trans (cutPair f V W h)).trans (turnPair H w z).symm⟩

end SecondOut
end
end HKOSNoFlanks

/- Match a second deletion with one on either side by the singleton flank test. -/
namespace HKOSNoFlanks
noncomputable section
open SimpleGraph ReconstructionConjecture Finset
open scoped Classical

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {I : PIntervalRep G} {J : PIntervalRep H}
  {a b v d e w u x c k : Fin n}

namespace SecondOut
variable {y : away v} (t : SecondOut I a b v y)
include t

lemma partner {z : away w} {s : away x} (r : SecondOut J d e w z)
    (l : SecondOut (pReflect J) e d x s)
    (hc : (cardGraph G y.val).Connected) (hd : pMaxDeg G = pMaxDeg H)
    (i : Fin n) (hf : Nonempty (cardGraph G y.val ≃g cardGraph H i)) :
    Nonempty (twice G v y ≃g twice H w z) ∨ Nonempty (twice G v y ≃g twice H x s) := by
  obtain ⟨f⟩ := hf
  have hh := f.connected_iff.mp hc
  have hi := (pMaxDeg_iso f).symm.trans (t.delta.trans hd)
  let V : away y.val := ⟨v,Ne.symm y.property⟩
  have single (b : away i) : b ∈ pFlankVerts (cardGraph H i) ↔ b = f V := by
    obtain ⟨a,rfl⟩ := f.surjective b
    rw [← mem_pFlankVerts_iso f,t.flank hc,f.injective.eq_iff,Subtype.ext_iff]
  have cover := (split_raw (cardRep J i) hh).cover
  have one (a b : away i) (ha : a ∈ pFlankVerts (cardGraph H i))
      (hb : b ∈ pFlankVerts (cardGraph H i)) : a = b :=
    ((single a).mp ha).trans ((single b).mp hb).symm
  rcases (cover _).mp ((single _).mpr rfl) with left|right
  · have : Nonempty (away i) := ⟨f V⟩
    have eq : pF2 (cardRep (pReflect J) i) = pF1 (cardRep J i) := pF2_reflect (cardRep J i)
    have h := l.recognize i hi ⟨_,eq.symm ▸ left⟩ fun a b ha hb =>
      one a b ((cover a).mpr (.inl (eq ▸ ha))) ((cover b).mpr (.inl (eq ▸ hb)))
    subst i
    exact .inr (t.pull l hc f)
  have h := r.recognize i hi ⟨_,right⟩ fun a b ha hb =>
    one a b ((cover a).mpr (.inr ha)) ((cover b).mpr (.inr hb))
  subst i
  exact .inl (t.pull r hc f)

end SecondOut
end
end HKOSNoFlanks

/- Both first deletions cannot force a reversal. Under reversal the
double card obtained from either end by two successive deletions
is the opposite graph with both endpoints deleted. Matching just one
second deletion thus identifies the double cards with both endpoints gone. -/
namespace HKOSNoFlanks
noncomputable section
open SimpleGraph ReconstructionConjecture Finset
open scoped Classical

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {I : PIntervalRep G} {J : PIntervalRep H}
  {a b v d e w u x c k : Fin n}

namespace EndsPair
variable {D : NoFlanks G H} (P : EndsPair D I J a b v d e u)
include P

lemma pointed_of_le (sh : ¬ Tall G) (th : ¬ Tall H) (le : G.degree u ≤ G.degree v) :
    ∃ f : cardGraph G v ≃g cardGraph H (D.σ v),
      f ⟨u,gap_ne (P.p.gap_other P.r)⟩ = ⟨D.σ u,gap_ne (P.q.gap_other P.s)⟩ := by
  obtain ⟨f⟩ := D.cards v
  obtain ⟨g⟩ := D.cards u
  have uv := gap_ne (P.p.gap_other P.r)
  have xw := gap_ne (P.q.gap_other P.s)
  let U : away v := ⟨u,uv⟩
  let X : away (D.σ v) := ⟨D.σ u,xw⟩
  let V : away u := ⟨v,uv.symm⟩
  let W : away (D.σ u) := ⟨D.σ v,xw.symm⟩
  by_cases e : f U = X
  · exact ⟨f,e⟩
  by_cases j : g V = W
  · exact align_card (I := I) (fun z => neg_le_neg_iff.mp (P.r.last z))
      uv.symm xw.symm g j f
  have t := P.p.second P.r P.q P.s sh th f (fun h => e (Subtype.ext h))
  have r := P.q.second P.s P.p P.r th sh f.symm
    (fun h => e ((congrArg f (show U = f.symm X from Subtype.ext h.symm)).trans (f.apply_symm_apply X)))
  have l := P.s.second P.q.flip P.r P.p.flip th sh g.symm
    (fun h => j ((congrArg g (show V = g.symm W from Subtype.ext h.symm)).trans (g.apply_symm_apply W)))
  have hd : (cardGraph G v).degree (f.symm X) ≤ G.degree v := by
    rw [f.symm.degree_eq,((gap_weight H X).mp (P.q.gap_other P.s)).1]
    exact (kelly_degrees_eq (le_trans (by decide) D.hn) G H D.σ D.cards u).symm.le.trans le
  have hc := t.connected D.maxG hd
  let b := cutPair f.symm X (f.symm X) rfl
  have k : Nonempty (twice G v U ≃g twice H (D.σ v) X) := by
    rcases t.partner r l hc D.delta _ (D.cards (f.symm X).val) with ⟨⟨i⟩⟩|⟨⟨i⟩⟩
    · exact ⟨((cutPair f U (f U) rfl).trans i.symm).trans b.symm⟩
    exact ⟨(((turnPair G v U).trans (cutPair g V (g V) rfl)).trans i.symm).trans b.symm⟩
  exact pointPair (I := I) f U X (fun z => neg_le_neg_iff.mp (P.r.last z)) k.some

lemma pointed (sh : ¬ Tall G) (th : ¬ Tall H) :
    ∃ f : cardGraph G v ≃g cardGraph H (D.σ v),
      f ⟨u,gap_ne (P.p.gap_other P.r)⟩ = ⟨D.σ u,gap_ne (P.q.gap_other P.s)⟩ := by
  rcases le_total (G.degree u) (G.degree v) with l|l
  · exact P.pointed_of_le sh th l
  obtain ⟨g,hg⟩ := P.rev.pointed_of_le sh th l
  exact align_card (I := I) (fun z => neg_le_neg_iff.mp (P.r.last z))
    (gap_ne (P.p.gap_other P.r)).symm (gap_ne (P.q.gap_other P.s)).symm g hg (D.cards v).some

lemma wide (hn : pMaxDeg G + 4 ≤ n) : Nonempty (G ≃g H) := by
  have hd := D.delta
  obtain ⟨f,hf⟩ := P.pointed (by unfold Tall;omega) (by unfold Tall;omega)
  exact P.strip_glue hn f (congrArg Subtype.val hf)

end EndsPair
end
end HKOSNoFlanks

/- When Δ = n−3, read the sum of the degrees of the two missed vertices. -/
namespace HKOSNoFlanks
noncomputable section
open SimpleGraph ReconstructionConjecture Finset
open scoped Classical

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {I : PIntervalRep G} {J : PIntervalRep H}
  {a b v d e w u x c k : Fin n}

def Holes (G : SimpleGraph (Fin n)) (a u v : Fin n) :=
  ∀ z, z ∈ pClosedNbhd G a ↔ z ≠ u ∧ z ≠ v

lemma two_holes (nt : NearTop G) (ha : a ∈ pVmax G)
    (ne : u ≠ v) (hu : u ∉ pClosedNbhd G a) (hv : v ∉ pClosedNbhd G a) :
    Holes G a u v := by
  have eq : pClosedNbhd G a = (univ.erase u).erase v := by
    apply eq_of_subset_of_card_le
    · intro z hz
      exact mem_erase.mpr ⟨fun e => hv (e ▸ hz),mem_erase.mpr
        ⟨fun e => hu (e ▸ hz),mem_univ _⟩⟩
    have hd : G.degree a = pMaxDeg G := (mem_filter.mp ha).2
    rw [closed_card,hd,card_erase_of_mem (mem_erase.mpr ⟨ne.symm,mem_univ _⟩),
      card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    unfold NearTop at nt
    omega
  intro z
  rw [eq,mem_erase,mem_erase,and_iff_left (mem_univ _),and_comm]

lemma another_hole (nt : NearTop G) (ha : a ∈ pVmax G) (_hu : u ∉ pClosedNbhd G a) :
    ∃ z, u ≠ z ∧ z ∉ pClosedNbhd G a := by
  have size : (univ \ pClosedNbhd G a).card = 2 := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,closed_card,
      (show G.degree a = pMaxDeg G from (mem_filter.mp ha).2)]
    unfold NearTop at nt
    omega
  obtain ⟨z,hz,ne⟩ := exists_mem_ne size.ge u
  exact ⟨z,ne.symm,(mem_sdiff.mp hz).2⟩

lemma Holes.total (h : Holes G a u v) (ne : u ≠ v) :
    ∑ z, G.degree z = weight G a + G.degree a + G.degree u + G.degree v := by
  have ha := (h a).mp (closed_self _ _)
  have eq : ((univ.erase v).erase u).erase a = G.neighborFinset a := by
    ext z
    rw [mem_erase,mem_erase,mem_erase,and_iff_left (mem_univ _),mem_neighborFinset]
    have m := h z
    rw [mem_pClosedNbhd] at m
    have n : G.Adj a z → z ≠ a := fun e => e.ne.symm
    tauto
  rw [← sum_erase_add _ _ (mem_univ v),
    ← sum_erase_add _ _ (mem_erase.mpr ⟨ne,mem_univ u⟩),
    ← sum_erase_add _ _ (mem_erase.mpr ⟨ha.1,mem_erase.mpr ⟨ha.2,mem_univ a⟩⟩),eq]
  rfl

lemma NoFlanks.weight_match (D : NoFlanks G H) (x : Fin n) : weight G x = weight H (D.σ x) := by
  have h (K : SimpleGraph (Fin n)) (z : Fin n) :
      weight K z = ∑ i ∈ range n, i * ((K.neighborFinset z).filter (fun u => K.degree u = i)).card := by
    unfold weight
    rw [← sum_fiberwise_of_maps_to (s := K.neighborFinset z) (t := range n)
      (g := fun u => K.degree u) (f := fun u => K.degree u)
      (fun u _ => mem_range.mpr (by simpa using K.degree_lt_card_verts u))]
    refine sum_congr rfl fun i _ => ?_
    exact (sum_congr rfl (g := fun _ => i) (fun u hu => (mem_filter.mp hu).2)).trans
      (by rw [sum_const,smul_eq_mul,mul_comm])
  rw [h,h]
  exact sum_congr rfl fun i _ => congrArg (i * ·)
    (kelly_nbhd_deg_count_eq (le_trans (by decide) D.hn) G H D.σ D.cards x i)

lemma NoFlanks.hole_match (D : NoFlanks G H) (p : Holes G a u v) (ne : u ≠ v)
    (q : Holes H (D.σ a) (D.σ u) x) (nx : D.σ u ≠ x) : H.degree x = H.degree (D.σ v) := by
  have h := kelly_degrees_eq (le_trans (by decide) D.hn) G H D.σ D.cards
  have eq : ∑ z, G.degree z = ∑ z, H.degree z :=
    Fintype.sum_equiv D.σ _ _ h
  rw [p.total ne,q.total nx,D.weight_match,h,h,h] at eq
  exact (Nat.add_left_cancel eq).symm

end
end HKOSNoFlanks

/- For an end maximum, the second missed vertex sees the middle
maximum and every neighbor of the missed outsider except possibly itself. -/
namespace HKOSNoFlanks
noncomputable section
open SimpleGraph ReconstructionConjecture Finset
open scoped Classical

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {I : PIntervalRep G} {J : PIntervalRep H}
  {a b v d e w u x c k : Fin n}

structure NearEnds (I : PIntervalRep G) (a b v u : Fin n) : Prop where
  p : Solo I a b v
  r : Solo (pReflect I) b a u
  nt : NearTop G
  hi : 3 ≤ pMaxDeg G

namespace NearEnds
variable (t : NearEnds I a b v u)
include t

lemma middle : ∃ m ∈ pVmax G, Holes G m u v := by
  have nt := t.nt
  obtain ⟨m,p,h⟩ := t.p.strip_exists t.r (by unfold Tall;unfold NearTop at nt;omega)
  exact ⟨m,p.high,two_holes nt p.high (gap_ne (t.p.gap_other t.r)) p.miss ((p.misses _).mp h).2⟩

lemma ends_cover (z : Fin n) : z ∈ pClosedNbhd G a ∨ z ∈ pClosedNbhd G b := by
  by_contra! h
  have left := t.p.top.left_of h.1
  have right : I.r b < I.l z := neg_lt_neg_iff.mp (t.p.opp.left_of h.2)
  have bu := t.r.mem.mem
  have n : z ≠ u := fun e => h.2 (e.symm ▸ bu)
  have eq := two_holes t.nt t.p.top.1 n h.1 t.r.off
  have m := (eq b).mpr ⟨fun e => h.2 (e ▸ closed_self _ _),t.r.ne⟩
  exact left.not_ge (((mem_pClosedNbhd_overlap I _ _).mp m).1.trans
    (right.le.trans (I.hlr z)))

lemma gap (hz : x ∉ pClosedNbhd G a) : Gap G x v :=
  fun s hs he => hz (t.p.mem s he (closed_symm hs))

lemma include_neighbors (nx : u ≠ x) (hz : x ∉ pClosedNbhd G a)
    (z : Fin n) (m : z ∈ pClosedNbhd G u) (nz : z ≠ u) : z ∈ pClosedNbhd G x := by
  by_cases e : z = x
  · exact (mem_pClosedNbhd _ _ _).mpr (.inl e)
  have le : I.l z ≤ I.r x := ((mem_pClosedNbhd_overlap I _ _).mp m).2.trans
    (neg_le_neg_iff.mp (t.r.last x))
  have h := (two_holes t.nt t.p.top.1 nx t.r.off hz z).mpr ⟨nz,e⟩
  exact (mem_pClosedNbhd_overlap I _ _).mpr
    ⟨(I.hlr _).trans ((t.p.top.left_of hz).le.trans
      ((mem_pClosedNbhd_overlap I _ _).mp h).1),le⟩

lemma compare (nx : u ≠ x) (hz : x ∉ pClosedNbhd G a) : G.degree u ≤ G.degree x := by
  obtain ⟨m,_,h⟩ := t.middle
  have ne : x ≠ v := fun e => hz (e.symm ▸ t.p.mem.mem)
  have hm := closed_symm ((h _).mpr ⟨nx.symm,ne⟩)
  have sub : (pClosedNbhd G u).erase u ⊆ (pClosedNbhd G x).erase m := by
    intro z h'
    obtain ⟨nz,mem⟩ := mem_erase.mp h'
    refine mem_erase.mpr ⟨?_,t.include_neighbors nx hz z mem nz⟩
    rintro rfl
    exact ((h u).mp (closed_symm mem)).1 rfl
  have k := card_le_card sub
  rw [card_erase_of_mem (closed_self _ _),card_erase_of_mem hm,closed_card,closed_card] at k
  omega

end NearEnds
end
end HKOSNoFlanks

/- If an end maximum misses two vertices of the same degrees as the
two outsiders, both missed vertices have degree below Δ−1. -/
namespace HKOSNoFlanks
noncomputable section
open SimpleGraph ReconstructionConjecture Finset
open scoped Classical

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {I : PIntervalRep G} {J : PIntervalRep H}
  {a b v d e w u x c k : Fin n}

namespace NearEnds
variable (t : NearEnds I a b v u)
include t

lemma low (nx : u ≠ x) (hz : x ∉ pClosedNbhd G a) (eq : G.degree x = G.degree v) :
    G.degree x + 1 < pMaxDeg G := by
  have dj := disjoint_left.mpr (t.gap hz)
  have le := card_le_univ (pClosedNbhd G x ∪ pClosedNbhd G v)
  rw [card_union_of_disjoint dj,closed_card,closed_card,Fintype.card_fin] at le
  have nt := t.nt
  unfold NearTop at nt
  have hi := t.hi
  by_contra! bad
  have small : G.degree x = 2 := by omega
  have cover := eq_of_subset_of_card_le (subset_univ (pClosedNbhd G x ∪ pClosedNbhd G v))
    (by rw [card_union_of_disjoint dj,closed_card,closed_card,card_univ,Fintype.card_fin];omega)
  have ux : u ∈ pClosedNbhd G x := by
    have h : u ∈ pClosedNbhd G x ∪ pClosedNbhd G v := cover.symm ▸ mem_univ _
    exact (mem_union.mp h).resolve_right (t.p.gap_other t.r _ (closed_self _ _))
  obtain ⟨m,hm,h⟩ := t.middle
  have nm : m ≠ x := fun e => (show G.degree x ≠ pMaxDeg G by omega)
    (e ▸ (mem_filter.mp hm).2)
  have nb : b ≠ x := fun e => (show G.degree x ≠ pMaxDeg G by omega)
    (e ▸ (mem_filter.mp t.r.top.1).2)
  have mu : u ∉ pClosedNbhd G m := fun e => ((h _).mp e).1 rfl
  have mb : m ≠ b := fun e => mu (e.symm ▸ t.r.mem.mem)
  have um : u ≠ m := fun e => mu ((mem_pClosedNbhd _ _ _).mpr (.inl e))
  have mx := closed_symm ((h x).mpr ⟨nx.symm,fun e => hz (e.symm ▸ t.p.mem.mem)⟩)
  have bx := closed_symm ((t.ends_cover x).resolve_left hz)
  have s : ({u,m,b} : Finset (Fin n)) ⊆ G.neighborFinset x := by
    simp only [insert_subset_iff,singleton_subset_iff,mem_neighborFinset]
    exact ⟨((mem_pClosedNbhd _ _ _).mp ux).resolve_left nx,
      ((mem_pClosedNbhd _ _ _).mp mx).resolve_left nm,
      ((mem_pClosedNbhd _ _ _).mp bx).resolve_left nb⟩
  have k := card_le_card s
  rw [card_neighborFinset_eq_degree,card_insert_of_notMem (by simp [um,t.r.ne.symm]),
    card_insert_of_notMem (by simp [mb]),card_singleton] at k
  omega

lemma lost (hc : c ∈ pVmax G) (hv : v ∈ pClosedNbhd G c)
    (nx : u ≠ x) (hz : x ∉ pClosedNbhd G c) (eq : G.degree x = G.degree v)
    (z : away c) (big : pMaxDeg G ≤ (cardGraph G c).degree z + 1) : z.val ∈ pVmax G := by
  have he := (t.p.mem.max_iff hc).mp (closed_symm hv)
  have h := two_holes t.nt hc nx (by rw [he]; exact t.r.off) hz
  rw [he] at hz
  have lo := t.low nx hz eq
  have le := t.compare nx hz
  have e := degree_induce_compl G c z
  change (cardGraph G c).degree z = _ at e
  have hi := t.hi
  by_cases g : G.Adj c z.val
  · rw [if_pos g] at e
    exact (mem_pVmax_iff _ _).mpr fun y => (degree_le_pMaxDeg G y).trans (by omega)
  rw [if_neg g] at e
  have miss : z.val ∉ pClosedNbhd G c := fun r =>
    g (((mem_pClosedNbhd _ _ _).mp r).resolve_left z.property)
  rw [h,not_and_or,not_not,not_not] at miss
  rcases miss with k|k <;> rw [k] at e <;> omega

end NearEnds
end
end HKOSNoFlanks

/- Count the maximum vertices in the two end classes. Each has
a partner in the other class with which it dominates the graph. -/
namespace HKOSNoFlanks
noncomputable section
open SimpleGraph ReconstructionConjecture Finset
open scoped Classical

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {I : PIntervalRep G} {J : PIntervalRep H}
  {a b v d e w u x c k : Fin n}

def capPeaks (G : SimpleGraph (Fin n)) (v : Fin n) :=
  (G.neighborFinset v).filter (fun z => G.degree z = pMaxDeg G)

def endPeaks (G : SimpleGraph (Fin n)) (v u : Fin n) := capPeaks G v ∪ capPeaks G u

lemma Solo.cap (p : Solo I a b v) (z : Fin n) :
    z ∈ capPeaks G v ↔ z ∈ pVmax G ∧ v ∈ pClosedNbhd G z := by
  simp only [capPeaks,mem_filter,mem_neighborFinset,pVmax,mem_univ,true_and,mem_pClosedNbhd]
  constructor
  · exact fun h => ⟨h.2,.inr h.1.symm⟩
  rintro ⟨m,h⟩
  exact ⟨(h.resolve_left (fun e => (p.mem.lt p.base.conn (p.base.proper a)).ne
    (e.symm ▸ m))).symm,m⟩

lemma Solo.end_count (p : Solo I a b v) (r : Solo (pReflect I) b a u) :
    (endPeaks G v u).card = (capPeaks G v).card + (capPeaks G u).card := by
  apply card_union_of_disjoint
  refine disjoint_left.mpr fun z hz hu => ?_
  exact p.gap_other r z (closed_symm ((r.cap z).mp hu).2) (closed_symm ((p.cap z).mp hz).2)

lemma EndsPair.count {D : NoFlanks G H} (P : EndsPair D I J a b v d e u) :
    (endPeaks G v u).card = (endPeaks H (D.σ v) (D.σ u)).card := by
  rw [P.p.end_count P.r,P.q.end_count P.s]
  have eq := kelly_nbhd_deg_count_eq (le_trans (by decide) D.hn) G H D.σ D.cards
  unfold capPeaks
  rw [D.delta,eq v,eq u]

namespace NearEnds
variable (t : NearEnds I a b v u)
include t

lemma peak (z : Fin n) : z ∈ endPeaks G v u ↔ z ∈ pVmax G ∧
    (v ∈ pClosedNbhd G z ∨ u ∈ pClosedNbhd G z) := by
  rw [endPeaks,mem_union,t.p.cap,t.r.cap,and_or_left]

lemma pair (m : x ∈ endPeaks G v u) :
    ∃ z ∈ endPeaks G v u, ∀ w, w ∈ pClosedNbhd G x ∨ w ∈ pClosedNbhd G z := by
  obtain ⟨h,hv|hu⟩ := (t.peak _).mp m
  · refine ⟨b,(t.peak _).mpr ⟨t.r.top.1,.inr t.r.mem.mem⟩,fun w => ?_⟩
    rw [(t.p.mem.max_iff h).mp (closed_symm hv)]
    exact t.ends_cover w
  refine ⟨a,(t.peak _).mpr ⟨t.p.top.1,.inl t.p.mem.mem⟩,fun w => ?_⟩
  rw [(t.r.mem.max_iff h).mp (closed_symm hu),or_comm]
  exact t.ends_cover w

lemma partner_cap (m : x ∈ pVmax G) (cv : c ≠ v) (cu : c ≠ u)
    (dom : ∀ z, z ≠ c → z ∈ pClosedNbhd G x ∨ z ∈ pClosedNbhd G k)
    : x ∈ endPeaks G v u := by
  apply (t.peak x).mpr
  refine ⟨m,?_⟩
  by_contra! bad
  have j := (dom v cv.symm).resolve_left bad.1
  have i := (dom u cu.symm).resolve_left bad.2
  exact t.p.gap_other t.r k (closed_symm i) (closed_symm j)

end NearEnds
end
end HKOSNoFlanks

/- A card of a middle maximum cannot match a card of an end maximum.
Otherwise all end maxima inject into the surviving end maxima. -/
namespace HKOSNoFlanks
noncomputable section
open SimpleGraph ReconstructionConjecture Finset
open scoped Classical

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {I : PIntervalRep G} {J : PIntervalRep H}
  {a b v d e w u x c k : Fin n}

variable {D : NoFlanks G H}

lemma Solo.not_top (p : Solo I a b v) (m : c ∈ pVmax G) : c ≠ v :=
  fun e => (p.mem.lt p.base.conn (p.base.proper a)).ne (e ▸ (mem_filter.mp m).2)

lemma EndsPair.misses (P : EndsPair D I J a b v d e u) (nt : NearTop G)
    (m : c ∈ pVmax G) (h : Holes G c u v) : D.σ v ∉ pClosedNbhd H (D.σ c) := by
  intro hv
  have s : NearEnds I a b v u := ⟨P.p,P.r,nt,D.maxG⟩
  have t : NearEnds J d e (D.σ v) (D.σ u) :=
    ⟨P.q,P.s,by unfold NearTop;rw [← D.delta];exact nt,D.maxG.trans_eq D.delta⟩
  have hi := (D.high _).mp m
  have hu : D.σ u ∉ pClosedNbhd H (D.σ c) := by
    rw [(P.q.mem.max_iff hi).mp (closed_symm hv)]
    exact P.s.off
  obtain ⟨z,nz,hz⟩ := another_hole t.nt hi hu
  have eq := D.hole_match h (gap_ne (P.p.gap_other P.r)) (two_holes t.nt hi nz hu hz) nz
  have miss : c ∉ endPeaks G v u := by
    rw [s.peak,h,h]
    simp
  obtain ⟨f⟩ := D.cards c
  obtain ⟨l,hc,hl⟩ := Shift.restore c (D.σ c) f.toEquiv
  have ef (x : away c) : l x.val = (f x).val := hl x
  have sub : (endPeaks G v u).image l ⊆ endPeaks H (D.σ v) (D.σ u) := by
    refine image_subset_iff.mpr ?_
    intro i h'
    let A : away c := ⟨i,fun g => miss (g ▸ h')⟩
    have mi : (f A).val ∈ pVmax H := by
      refine t.lost hi hv nz hz eq _ ?_
      have di : G.degree A.val = pMaxDeg G := (mem_filter.mp ((s.peak _).mp h').1).2
      rw [f.degree_eq,← D.delta,degree_induce_compl,di]
      split <;> omega
    obtain ⟨j,mj,dom⟩ := s.pair h'
    let B : away c := ⟨j,fun g => miss (g ▸ mj)⟩
    change l A.val ∈ _
    rw [ef]
    apply t.partner_cap (k := (f B).val) mi (P.q.not_top hi) (P.s.not_top hi)
    intro w nw
    obtain ⟨r,hr⟩ := f.surjective ⟨w,nw⟩
    have e : (f r).val = w := congrArg Subtype.val hr
    rw [← e,← closed_induce_iff (G := H) (f A) (f r),
      ← closed_induce_iff (G := H) (f B) (f r),← mem_pClosedNbhd_iso f,
      ← mem_pClosedNbhd_iso f,closed_induce_iff (G := G),closed_induce_iff (G := G)]
    exact dom r.val
  have all := eq_of_subset_of_card_le sub (by rw [card_image_of_injective _ l.injective,P.count])
  have hit := (t.peak _).mpr ⟨hi,.inl hv⟩
  rw [← all,mem_image] at hit
  obtain ⟨w,hw,he⟩ := hit
  exact miss (l.injective (he.trans hc.symm) ▸ hw)

end
end HKOSNoFlanks

/- Reattach a vertex with precisely two missing neighbors at the two ends. -/
namespace HKOSNoFlanks
noncomputable section
open SimpleGraph Finset ReconstructionConjecture
open scoped Classical

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {I : PIntervalRep G} {J : PIntervalRep H}
  {a b x y v w : Fin n}

lemma restore_middle (early : ∀ z, I.r x ≤ I.r z) (lv : ∀ z, I.l z ≤ I.l v)
    (ha : a ≠ x) (hb : b ≠ y) (hv : a ≠ v) (hw : b ≠ w) (hx : x ≠ v) (hy : y ≠ w)
    (f : cardGraph G x ≃g cardGraph H y) (hf : f ⟨a,ha⟩ = ⟨b,hb⟩)
    (g : cardGraph G v ≃g cardGraph H w) (hg : g ⟨a,hv⟩ = ⟨b,hw⟩)
    (gx : g ⟨x,hx⟩ = ⟨y,hy⟩) (j : cardGraph G a ≃g cardGraph H b)
    (ma : ∀ z, z ∈ pClosedNbhd G a ↔ z ≠ x ∧ z ≠ v)
    (mb : ∀ z, z ∈ pClosedNbhd H b ↔ z ≠ y ∧ z ≠ w) : Nonempty (G ≃g H) := by
  obtain ⟨q,hq⟩ := align_card (I := I) early ha hb f hf j
  obtain ⟨e,he,he'⟩ := Shift.restore v w g.toEquiv
  have ef (z : away v) : e z.val = (g z).val := he' z
  have ea : e a = b := (ef ⟨a,hv⟩).trans (congrArg Subtype.val hg)
  have h (z : Fin n) : z ∈ ({a}ᶜ : Set (Fin n)) ↔ e z ∈ ({b}ᶜ : Set (Fin n)) := by
    change z ≠ a ↔ e z ≠ b
    rw [← ea,e.injective.ne_iff]
  let r : away a ≃ away b := e.subtypeEquiv h
  let X : away a := ⟨x,ha.symm⟩
  let U : away a := ⟨v,hv.symm⟩
  let W : away b := ⟨w,hw.symm⟩
  have mix : r X = q X := by
    rw [show q X = ⟨y,hb.symm⟩ from hq]
    exact Subtype.ext ((ef ⟨x,hx⟩).trans (congrArg Subtype.val gx))
  have keep (z : away a) (hz : z ≠ U) (k : away a) (hk : k ≠ U) :
      r k ∈ pClosedNbhd (cardGraph H b) (r z) ↔ k ∈ pClosedNbhd (cardGraph G a) z := by
    let z' : away v := ⟨z.val,fun e => hz (Subtype.ext e)⟩
    let k' : away v := ⟨k.val,fun e => hk (Subtype.ext e)⟩
    rw [closed_induce_iff (G := H),closed_induce_iff (G := G)]
    change e k'.val ∈ pClosedNbhd H (e z'.val) ↔ k'.val ∈ pClosedNbhd G z'.val
    rw [ef,ef,← closed_induce_iff (G := H) (g z') (g k'),
      ← closed_induce_iff (G := G) z' k',mem_pClosedNbhd_iso g]
  obtain ⟨l,hl,hl'⟩ := Shift.point_fixed (x := U) (z := W) X
    (fun e => hx (congrArg Subtype.val e)) (pReflect (cardRep I a))
    (fun z => neg_le_neg (lv z.val)) q r mix (Subtype.ext he) keep
  have ly : l X = ⟨y,hb.symm⟩ := hl'.trans hq
  apply Shift.add_vertex l
  intro z
  have az := ma z.val
  have bz := mb (l z).val
  rw [mem_pClosedNbhd,or_iff_right (show z.val ≠ a from z.property)] at az
  rw [mem_pClosedNbhd,or_iff_right (show (l z).val ≠ b from (l z).property)] at bz
  rw [az,bz]
  have eq (r s : away a) : r.val ≠ s.val ↔ (l r).val ≠ (l s).val := by
    simp only [ne_eq,← Subtype.ext_iff,l.injective.eq_iff]
  have i := eq z X
  have j' := eq z U
  rw [ly] at i
  rw [hl] at j'
  exact and_congr i j'

lemma mark_middle (ha : a ≠ v) (hb : b ≠ w) (hx : x ≠ v) (hy : y ≠ w)
    (ma : Holes G a x v) (mb : Holes H b y w)
    (g : cardGraph G v ≃g cardGraph H w) (gx : g ⟨x,hx⟩ = ⟨y,hy⟩) :
    ∃ f : cardGraph G v ≃g cardGraph H w,
      f ⟨a,ha⟩ = ⟨b,hb⟩ ∧ f ⟨x,hx⟩ = ⟨y,hy⟩ := by
  let A : away v := ⟨a,ha⟩
  let B : away w := ⟨b,hb⟩
  let X : away v := ⟨x,hx⟩
  let Y : away w := ⟨y,hy⟩
  have left (z : away v) : z ∈ pClosedNbhd (cardGraph G v) A ↔ z ≠ X := by
    rw [closed_induce_iff (G := G)]
    exact (ma z.val).trans ((and_iff_left (show z.val ≠ v from z.property)).trans
      (not_congr ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩))
  have right (z : away w) : z ∈ pClosedNbhd (cardGraph H w) B ↔ z ≠ Y := by
    rw [closed_induce_iff (G := H)]
    exact (mb z.val).trans ((and_iff_left (show z.val ≠ w from z.property)).trans
      (not_congr ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩))
  have eq : pClosedNbhd (cardGraph H w) (g A) = pClosedNbhd (cardGraph H w) B := by
    ext z
    obtain ⟨t,rfl⟩ := g.surjective z
    rw [← mem_pClosedNbhd_iso g,left,right,show Y = g X from gx.symm,g.injective.ne_iff]
  obtain ⟨j,hj⟩ := swap_twins eq
  let f := g.trans j
  refine ⟨f,hj,?_⟩
  have m := mem_pClosedNbhd_iso f A X
  rw [left,show f A = B from hj,right] at m
  exact Classical.byContradiction fun e => (m.mpr e) rfl

end
end HKOSNoFlanks

/- Restore the middle maximum with two marked nonneighbors, then
assemble the cases of Lemma 51. -/
namespace HKOSNoFlanks
noncomputable section
open SimpleGraph ReconstructionConjecture Finset
open scoped Classical

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {I : PIntervalRep G} {J : PIntervalRep H}
  {a b v d e w u x c k : Fin n}

variable {D : NoFlanks G H}

lemma EndsPair.near (P : EndsPair D I J a b v d e u) (nt : NearTop G) : Nonempty (G ≃g H) := by
  have s : NearEnds I a b v u := ⟨P.p,P.r,nt,D.maxG⟩
  have nt' : NearTop H := by unfold NearTop;rw [← D.delta];exact nt
  have sh : ¬ Tall G := by unfold NearTop at nt;unfold Tall;omega
  have th : ¬ Tall H := by unfold NearTop at nt';unfold Tall;omega
  obtain ⟨m,hm,h⟩ := s.middle
  have h' : Holes G m v u := fun z => (h z).trans and_comm
  have hi := (D.high _).mp hm
  have uv := gap_ne (P.p.gap_other P.r)
  have xw := gap_ne (P.q.gap_other P.s)
  have k := two_holes nt' hi xw (P.rev.misses nt hm h') (P.misses nt hm h)
  have k' : Holes H (D.σ m) (D.σ v) (D.σ u) := fun z => (k z).trans and_comm
  obtain ⟨f,hf⟩ := P.pointed sh th
  obtain ⟨g,hg⟩ := P.rev.pointed sh th
  obtain ⟨l,hl,hx⟩ := mark_middle (P.p.not_top hm) (P.q.not_top hi) uv xw h k f hf
  obtain ⟨j,hj,_⟩ := mark_middle (P.r.not_top hm) (P.s.not_top hi) uv.symm xw.symm h' k' g hg
  exact restore_middle (I := I) (fun z => neg_le_neg_iff.mp (P.r.last z)) P.p.last
    (P.r.not_top hm) (P.s.not_top hi) (P.p.not_top hm) (P.q.not_top hi)
    uv xw j hj l hl hx (D.cards m).some h k

theorem no_flanks : OMA.R_ReconstructionConjecture_reconstruction_conjecture_R1_H1_R1_H2_R2.H3 := by
  apply from_short_solos
  intro n G H I J a b v d e u D P sh _
  have le : (pClosedNbhd G b).card ≤ (univ.erase v).card :=
    card_le_card fun z hz => mem_erase.mpr ⟨fun t => P.p.off (t ▸ hz),mem_univ _⟩
  rw [closed_card,(show G.degree b = pMaxDeg G from (mem_filter.mp P.p.opp.1).2),
    card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at le
  by_cases nt : NearTop G
  · exact P.near nt
  unfold NearTop at nt
  unfold Tall at sh
  exact P.wide (by omega)

end
end HKOSNoFlanks

theorem OMA.solution : OMA.R_ReconstructionConjecture_reconstruction_conjecture_R1_H1_R1_H2_R2.H3 :=
  HKOSNoFlanks.no_flanks
