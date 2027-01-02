import OMAStatements.S_mo_381756_c2
import Mathlib

/-!
Credit: @asieke (reusing the Kummer p-adic valuation step from the merged v1 `mo-381756` proof)
-/

open Finset Polynomial SimpleGraph
open OMA.S_mo_381756_c2

private lemma reachable_iff_deleteEdges_singleton {V : Type} (H : SimpleGraph V)
    {u v : V} (huv : H.Adj u v) (x y : V) :
    H.Reachable x y ↔
      (H.deleteEdges {s(u, v)}).Reachable x y ∨
      ((H.deleteEdges {s(u, v)}).Reachable x u ∧ (H.deleteEdges {s(u, v)}).Reachable v y) ∨
      ((H.deleteEdges {s(u, v)}).Reachable x v ∧ (H.deleteEdges {s(u, v)}).Reachable u y) := by
  set H' := H.deleteEdges {s(u, v)}
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => exact Or.inl (.refl _)
    | @cons a b c hab p' ih =>
      by_cases he : s(a, b) = s(u, v)
      · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases ih with hvc | ⟨_, hvc⟩ | ⟨_, huc⟩
          · exact Or.inr (Or.inl ⟨.refl _, hvc⟩)
          · exact Or.inr (Or.inl ⟨.refl _, hvc⟩)
          · exact Or.inl huc
        · rcases ih with huc | ⟨_, hvc⟩ | ⟨_, huc⟩
          · exact Or.inr (Or.inr ⟨.refl _, huc⟩)
          · exact Or.inl hvc
          · exact Or.inr (Or.inr ⟨.refl _, huc⟩)
      · have hab' : H'.Reachable a b :=
          SimpleGraph.Adj.reachable (by simp [H', SimpleGraph.deleteEdges_adj, hab, he])
        rcases ih with hbc | ⟨hbu, hvc⟩ | ⟨hbv, huc⟩
        · exact Or.inl (hab'.trans hbc)
        · exact Or.inr (Or.inl ⟨hab'.trans hbu, hvc⟩)
        · exact Or.inr (Or.inr ⟨hab'.trans hbv, huc⟩)
  · have hle : H' ≤ H := SimpleGraph.deleteEdges_le _
    rintro (hxy | ⟨hxu, hvy⟩ | ⟨hxv, huy⟩)
    · exact hxy.mono hle
    · exact (hxu.mono hle).trans (huv.reachable.trans (hvy.mono hle))
    · exact (hxv.mono hle).trans (huv.symm.reachable.trans (huy.mono hle))

private lemma card_connectedComponent_deleteEdges_bridge {V : Type} [Fintype V]
    (H : SimpleGraph V) {u v : V} (huv : H.Adj u v) (hbr : H.IsBridge s(u, v)) :
    Nat.card H.ConnectedComponent + 1 =
      Nat.card (H.deleteEdges {s(u, v)}).ConnectedComponent := by
  classical
  set H' := H.deleteEdges {s(u, v)}
  have : Finite H.ConnectedComponent :=
    Finite.of_surjective H.connectedComponentMk (fun c => ConnectedComponent.ind (fun w => ⟨w, rfl⟩) c)
  have : Finite H'.ConnectedComponent :=
    Finite.of_surjective H'.connectedComponentMk (fun c => ConnectedComponent.ind (fun w => ⟨w, rfl⟩) c)
  let : Fintype H.ConnectedComponent := Fintype.ofFinite H.ConnectedComponent
  let : Fintype H'.ConnectedComponent := Fintype.ofFinite H'.ConnectedComponent
  let f : H'.ConnectedComponent → H.ConnectedComponent :=
    ConnectedComponent.map (Hom.ofLE (SimpleGraph.deleteEdges_le _))
  set cu := H'.connectedComponentMk u
  set cv := H'.connectedComponentMk v
  have hne : cu ≠ cv := by
    intro h
    exact (SimpleGraph.isBridge_iff.mp hbr) (ConnectedComponent.eq.mp h)
  have hfeq : f cu = f cv := by
    simp only [f, cu, cv, ConnectedComponent.map_mk, Hom.ofLE_apply]
    exact ConnectedComponent.sound huv.reachable
  have hf_iff : ∀ a b : H'.ConnectedComponent,
      f a = f b ↔ a = b ∨ (a = cu ∧ b = cv) ∨ (a = cv ∧ b = cu) := by
    intro a b
    refine ConnectedComponent.ind (fun x => ConnectedComponent.ind (fun y => ?_) b) a
    simp only [f, cu, cv, ConnectedComponent.map_mk, Hom.ofLE_apply, ConnectedComponent.eq]
    rw [reachable_iff_deleteEdges_singleton H huv x y]
    exact ⟨by rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
              · exact Or.inl h
              · exact Or.inr (Or.inl ⟨h1, h2.symm⟩)
              · exact Or.inr (Or.inr ⟨h1, h2.symm⟩),
           by rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
              · exact Or.inl h
              · exact Or.inr (Or.inl ⟨h1, h2.symm⟩)
              · exact Or.inr (Or.inr ⟨h1, h2.symm⟩)⟩
  let g : {a : H'.ConnectedComponent // ¬ a = cv} → H.ConnectedComponent := fun a => f a.1
  have hg_inj : Function.Injective g := by
    intro a b hab
    have h := (hf_iff a.1 b.1).mp hab
    rcases h with h1 | ⟨_, h2⟩ | ⟨h1, _⟩
    · exact Subtype.ext h1
    · exact absurd h2 b.2
    · exact absurd h1 a.2
  have hg_surj : Function.Surjective g := by
    intro y
    refine ConnectedComponent.ind (fun w => ?_) y
    by_cases h : H'.connectedComponentMk w = cv
    · refine ⟨⟨cu, hne⟩, ?_⟩
      change f cu = H.connectedComponentMk w
      rw [hfeq, ← h]
      simp [f, ConnectedComponent.map_mk]
    · refine ⟨⟨H'.connectedComponentMk w, h⟩, ?_⟩
      simp [g, f, ConnectedComponent.map_mk]
  have hcard1 : Fintype.card {a : H'.ConnectedComponent // ¬ a = cv} =
      Fintype.card H.ConnectedComponent :=
    Fintype.card_congr (Equiv.ofBijective g ⟨hg_inj, hg_surj⟩)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hcompl := Fintype.card_subtype_compl (fun a : H'.ConnectedComponent => a = cv)
  have huniq : Fintype.card {a : H'.ConnectedComponent // a = cv} = 1 :=
    Fintype.card_unique
  have hpos : 1 ≤ Fintype.card H'.ConnectedComponent :=
    Fintype.card_pos_iff.mpr ⟨cv⟩
  omega

private lemma acyclic_card_components_add_edges {V : Type} [Fintype V] [DecidableEq V] :
    ∀ (m : ℕ) (H : SimpleGraph V) [Fintype H.edgeSet],
      H.IsAcyclic → H.edgeFinset.card = m →
      Nat.card H.ConnectedComponent + m = Fintype.card V := by
  intro m
  induction m with
  | zero =>
    intro H _ _ hm
    have hempty : H.edgeSet = ∅ := by
      ext e
      simp only [Set.mem_empty_iff_false, iff_false]
      intro he
      have hmem : e ∈ H.edgeFinset := (SimpleGraph.mem_edgeFinset).mpr he
      rw [Finset.card_eq_zero.mp hm] at hmem
      exact Finset.notMem_empty e hmem
    have hbij : Function.Bijective H.connectedComponentMk := by
      constructor
      · intro x y hxy
        rcases ConnectedComponent.eq.mp hxy with ⟨p⟩
        cases p with
        | nil => rfl
        | cons hab _ =>
          have : s(x, _) ∈ H.edgeSet := hab
          rw [hempty] at this
          exact this.elim
      · intro c
        exact ConnectedComponent.ind (fun v => ⟨v, rfl⟩) c
    rw [add_zero, (Nat.card_congr (Equiv.ofBijective _ hbij)).symm, Nat.card_eq_fintype_card]
  | succ m ih =>
    intro H _ hH hm
    classical
    have hne : H.edgeFinset.Nonempty := Finset.card_pos.mp (by omega)
    rcases hne with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have he_set : s(u, v) ∈ H.edgeSet := (SimpleGraph.mem_edgeFinset).mp he
      have huv : H.Adj u v := he_set
      have hbr : H.IsBridge s(u, v) := (SimpleGraph.isAcyclic_iff_forall_isBridge.mp hH) he_set
      set H' := H.deleteEdges {s(u, v)}
      have hH' : H'.IsAcyclic := hH.anti (SimpleGraph.deleteEdges_le _)
      have hcard' : H'.edgeFinset.card = m := by
        have hfin : H'.edgeFinset = H.edgeFinset.erase s(u, v) := by
          ext x
          simp only [H', SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges,
            Set.mem_sdiff, Set.mem_singleton_iff, Finset.mem_erase, and_comm]
        rw [hfin, Finset.card_erase_of_mem he, hm]
        omega
      have hstep : Nat.card H.ConnectedComponent + 1 = Nat.card H'.ConnectedComponent :=
        card_connectedComponent_deleteEdges_bridge H huv hbr
      have hih := ih H' hH' hcard'
      omega

theorem OMA.solution : type_of% @OMA.S_mo_381756_c2.main := by
  intro V _ _ G _ hG
  dsimp only
  set c := Nat.card G.ConnectedComponent
  set n := G.edgeFinset.card
  have hG_euler : c + n = Fintype.card V :=
    acyclic_card_components_add_edges n G hG rfl
  have hchrom : chromaticPoly G = X ^ c * (X - 1) ^ n := by
    unfold chromaticPoly
    have hterm : ∀ A ∈ G.edgeFinset.powerset,
        (-1 : ℤ[X]) ^ A.card * X ^ numComponents A =
        X ^ c * ((-1 : ℤ[X]) ^ A.card * X ^ (G.edgeFinset \ A).card) := by
      intro A hA
      classical
      have hsub : A ⊆ G.edgeFinset := Finset.mem_powerset.mp hA
      set H := spanningSubgraph A
      have hH_edgeSet : H.edgeSet = (A : Set (Sym2 V)) := by
        ext e
        simp only [H, spanningSubgraph, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff,
          Finset.mem_coe]
        constructor
        · exact And.left
        · intro heA
          refine ⟨heA, ?_⟩
          have heG : e ∈ G.edgeSet := (SimpleGraph.mem_edgeFinset).mp (hsub heA)
          exact G.not_isDiag_of_mem_edgeSet heG
      have hH_le : H ≤ G := by
        intro x y hxy
        have hx : s(x, y) ∈ H.edgeSet := hxy
        rw [hH_edgeSet] at hx
        exact (SimpleGraph.mem_edgeFinset).mp (hsub hx)
      have hH_acyc : H.IsAcyclic := hG.anti hH_le
      have hH_fin : H.edgeFinset = A := by
        ext e
        simp only [SimpleGraph.mem_edgeFinset, hH_edgeSet, Finset.mem_coe]
      have hH_euler : numComponents A + A.card = Fintype.card V := by
        unfold numComponents
        exact acyclic_card_components_add_edges A.card H hH_acyc (by rw [hH_fin])
      have hcard_le : A.card ≤ n := Finset.card_le_card hsub
      have hnc : numComponents A = c + (n - A.card) := by omega
      have hsdiff : (G.edgeFinset \ A).card = n - A.card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
      rw [hnc, hsdiff, pow_add]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    congr 1
    have hprod := Finset.prod_add (fun _ => (-1 : ℤ[X])) (fun _ => (X : ℤ[X])) G.edgeFinset
    simp only [Finset.prod_const] at hprod
    rw [show (-1 : ℤ[X]) + X = X - 1 by ring] at hprod
    exact hprod.symm
  refine ⟨hchrom, ?_⟩
  intro p k b hp hk hb
  have : Fact p.Prime := ⟨hp⟩
  rw [hchrom]
  have he : Int.natAbs ((X ^ c * (X - 1) ^ n : ℤ[X]).coeff (c + (n - k))) = n.choose k := by
    rw [add_comm c, coeff_X_pow_mul,
      show (X - 1 : ℤ[X]) = X + C (-1) by simp [sub_eq_add_neg],
      coeff_X_add_C_pow]
    simp [Nat.choose_symm hk, Int.natAbs_mul, Int.natAbs_pow]
  rw [he]
  exact padicValNat_choose hk hb
