import OMAReductions.R_Erdos128_erdos_128_R39
import Mathlib
/-!
This class is intrinsic and has no bound on its size, number of components,
chromatic witnesses, length of odd cycles, or paired-shore rank. Suppose a
finite graph has a stable set meeting every odd simple cycle in at least
two distinct vertices. It has a floor-half spanning at most n^2/50 edges.
Equivalently, deleting the set gives a bipartite graph and restoring ANY
ONE of its vertices stays bipartite. We prove that these are exactly the
graphs admitting a homomorphism to a paired-shore template of some rank.
Different restored vertices may require incompatible two-colourings; store
their bits simultaneously in the outside vertices' labels, then take bit
complements across an outside edge. There is no common orientation premise.
The converse is proved by separately colouring against each word. Triangle-
free graphs also qualify if each outside edge's endpoint neighbourhoods in
a nonempty stable A have cardinality sum >= |A|. For odd n it suffices to
delete one arbitrary vertex into the class; at even n one deletion works
whenever the deleted vertex has 50deg(x)+1 <= 2n.

The fixed-rank-independent numerical sparse-half inequality for the paired
host family is NOT new: conventional work by Javier Nunez Gallego-Albertos,
formal proof by @gaogentleman-beep with @Brian-Otten's arithmetic, @damred's
#384092, and @iskamag's finite form of Razborov's independence bound.
This submission proves the graph-theoretic characterization, degree-sum
sufficient condition, and one-vertex extension before splitting the original
3-colour residual into its genuine distance-one and distance-at-least-two
cases. No result or priority is claimed for arbitrary triangle-free graphs.
-/
-- Credit: @damred, @gaogentleman-beep, @Brian-Otten, @iskamag
namespace OMA.R_Erdos128_erdos_128_R39_H1_R1
open scoped Classical
noncomputable section
open scoped Classical
-- Credit: @iskamag (finite two-fifths lemma, after Razborov).
namespace ErdosA4Palette30
open Finset SimpleGraph
set_option maxHeartbeats 6000000 in
lemma two_mul_induce_edgeSet_ncard {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    2 * (G.induce (S : Set V)).edgeSet.ncard = ∑ u ∈ S, #(S.filter (G.Adj u)) := by
  classical
  have h1 : (G.induce (S : Set V)).edgeSet.ncard = #(G.induce (S : Set V)).edgeFinset := by
    rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
  rw [h1, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
  rw [← Finset.sum_coe_sort S (fun u => #(S.filter (G.Adj u)))]
  apply Finset.sum_congr rfl
  intro u _
  rw [SimpleGraph.degree, ← Finset.card_map (Function.Embedding.subtype (· ∈ S))]
  congr 1
  ext v
  simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj,
    Function.Embedding.coe_subtype, Subtype.exists, Finset.mem_filter]
  constructor
  · rintro ⟨w, hw, hadj, rfl⟩
    exact ⟨hw, hadj⟩
  · rintro ⟨hv, hadj⟩
    exact ⟨v, hv, hadj, rfl⟩

set_option maxHeartbeats 6000000 in
lemma sum_adj_union_indep {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {I S : Finset V}
    (hdisj : Disjoint I S)
    (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) :
    ∑ u ∈ I ∪ S, #((I ∪ S).filter (G.Adj u)) =
      2 * (∑ w ∈ S, #(I.filter (G.Adj w))) + ∑ u ∈ S, #(S.filter (G.Adj u)) := by
  rw [Finset.sum_union hdisj]
  have hfilter : ∀ u, #((I ∪ S).filter (G.Adj u)) = #(I.filter (G.Adj u)) + #(S.filter (G.Adj u)) := by
    intro u
    rw [Finset.filter_union, Finset.card_union_of_disjoint
      (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  simp_rw [hfilter, Finset.sum_add_distrib]
  have hII : ∑ u ∈ I, #(I.filter (G.Adj u)) = 0 := by
    apply Finset.sum_eq_zero
    intro u hu
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v hv
    exact hI u hu v hv
  have hIS : ∑ u ∈ I, #(S.filter (G.Adj u)) = ∑ w ∈ S, #(I.filter (G.Adj w)) := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro w _
    apply Finset.sum_congr rfl
    intro u _
    simp [G.adj_comm]
  omega

set_option maxHeartbeats 6000000 in
lemma card_powersetCard_mem {V : Type} [DecidableEq V]
    (R : Finset V) {r : ℕ} {w : V} (hw : w ∈ R) (hr : 1 ≤ r) :
    #((R.powersetCard r).filter (w ∈ ·)) = (#R - 1).choose (r - 1) := by
  have hbij : #((R.powersetCard r).filter (w ∈ ·)) = #((R.erase w).powersetCard (r - 1)) := by
    refine Finset.card_bij (fun S _ => S.erase w) ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_powersetCard] at hS ⊢
      exact ⟨Finset.erase_subset_erase w hS.1.1, by rw [Finset.card_erase_of_mem hS.2, hS.1.2]⟩
    · intro S₁ hS₁ S₂ hS₂ heq
      simp only [Finset.mem_filter] at hS₁ hS₂
      rw [← Finset.insert_erase hS₁.2, ← Finset.insert_erase hS₂.2, heq]
    · intro T hT
      simp only [Finset.mem_powersetCard] at hT
      have hwT : w ∉ T := fun h => (Finset.mem_erase.mp (hT.1 h)).1 rfl
      refine ⟨insert w T, ?_, Finset.erase_insert hwT⟩
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_insert, true_or, and_true]
      refine ⟨Finset.insert_subset hw (hT.1.trans (Finset.erase_subset _ _)), ?_⟩
      rw [Finset.card_insert_of_notMem hwT, hT.2]
      omega
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hw]

set_option maxHeartbeats 6000000 in
lemma card_powersetCard_mem_pair {V : Type} [DecidableEq V]
    (R : Finset V) {r : ℕ} {u v : V}
    (hu : u ∈ R) (hv : v ∈ R) (huv : u ≠ v) (hr : 2 ≤ r) :
    #((R.powersetCard r).filter (fun S => u ∈ S ∧ v ∈ S)) = (#R - 2).choose (r - 2) := by
  have hv' : v ∈ R.erase u := Finset.mem_erase.mpr ⟨huv.symm, hv⟩
  have hbij : #((R.powersetCard r).filter (fun S => u ∈ S ∧ v ∈ S)) =
      #(((R.erase u).erase v).powersetCard (r - 2)) := by
    refine Finset.card_bij (fun S _ => (S.erase u).erase v) ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_powersetCard] at hS ⊢
      have hvS : v ∈ S.erase u := Finset.mem_erase.mpr ⟨huv.symm, hS.2.2⟩
      refine ⟨Finset.erase_subset_erase v (Finset.erase_subset_erase u hS.1.1), ?_⟩
      rw [Finset.card_erase_of_mem hvS, Finset.card_erase_of_mem hS.2.1, hS.1.2]
      omega
    · intro S₁ hS₁ S₂ hS₂ heq
      simp only [Finset.mem_filter] at hS₁ hS₂
      have hv1 : v ∈ S₁.erase u := Finset.mem_erase.mpr ⟨huv.symm, hS₁.2.2⟩
      have hv2 : v ∈ S₂.erase u := Finset.mem_erase.mpr ⟨huv.symm, hS₂.2.2⟩
      have heq1 : S₁.erase u = S₂.erase u := by
        rw [← Finset.insert_erase hv1, ← Finset.insert_erase hv2, heq]
      rw [← Finset.insert_erase hS₁.2.1, ← Finset.insert_erase hS₂.2.1, heq1]
    · intro T hT
      simp only [Finset.mem_powersetCard] at hT
      have hvT : v ∉ T := fun h => (Finset.mem_erase.mp (hT.1 h)).1 rfl
      have huT : u ∉ insert v T := by
        intro h
        rcases Finset.mem_insert.mp h with rfl | h'
        · exact huv rfl
        · exact (Finset.mem_erase.mp (Finset.mem_erase.mp (hT.1 h')).2).1 rfl
      refine ⟨insert u (insert v T), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_insert, true_or, or_true, and_true]
        refine ⟨Finset.insert_subset hu (Finset.insert_subset hv
          (hT.1.trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)))), ?_⟩
        rw [Finset.card_insert_of_notMem huT, Finset.card_insert_of_notMem hvT, hT.2]
        omega
      · rw [Finset.erase_insert huT, Finset.erase_insert hvT]
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hv', Finset.card_erase_of_mem hu,
    show #R - 1 - 1 = #R - 2 by omega]

set_option maxHeartbeats 6000000 in
lemma avg_indep_union_ge {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {I R : Finset V} {r T : ℕ}
    (hdisj : Disjoint I R)
    (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y)
    (hr1 : 1 ≤ r) (hrR : r ≤ #R) (hR2 : 2 ≤ #R)
    (hbound : ∀ S ∈ R.powersetCard r, T ≤ 2 * (G.induce ((I ∪ S : Finset V) : Set V)).edgeSet.ncard) :
    T * #R * (#R - 1) ≤
      2 * r * (#R - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) +
      r * (r - 1) * (∑ u ∈ R, #(R.filter (G.Adj u))) := by
  have hsum_le : (#R).choose r * T ≤
      ∑ S ∈ R.powersetCard r, 2 * (G.induce ((I ∪ S : Finset V) : Set V)).edgeSet.ncard := by
    calc (#R).choose r * T
        = ∑ _S ∈ R.powersetCard r, T := by rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum hbound
  have hsum_eq : ∑ S ∈ R.powersetCard r, 2 * (G.induce ((I ∪ S : Finset V) : Set V)).edgeSet.ncard =
      2 * (#R - 1).choose (r - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) +
      (if 2 ≤ r then (#R - 2).choose (r - 2) * (∑ u ∈ R, #(R.filter (G.Adj u))) else 0) := by
    have hstep : ∀ S ∈ R.powersetCard r,
        2 * (G.induce ((I ∪ S : Finset V) : Set V)).edgeSet.ncard =
        2 * (∑ w ∈ S, #(I.filter (G.Adj w))) + ∑ u ∈ S, #(S.filter (G.Adj u)) := by
      intro S hS
      rw [two_mul_induce_edgeSet_ncard]
      exact sum_adj_union_indep G (hdisj.mono_right (Finset.mem_powersetCard.mp hS).1) hI
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    · have h1 : ∑ S ∈ R.powersetCard r, ∑ w ∈ S, #(I.filter (G.Adj w)) =
          ∑ w ∈ R, #((R.powersetCard r).filter (w ∈ ·)) * #(I.filter (G.Adj w)) := by
        calc ∑ S ∈ R.powersetCard r, ∑ w ∈ S, #(I.filter (G.Adj w))
            = ∑ S ∈ R.powersetCard r, ∑ w ∈ R, if w ∈ S then #(I.filter (G.Adj w)) else 0 := by
              apply Finset.sum_congr rfl
              intro S hS
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
                Finset.inter_eq_right.mpr (Finset.mem_powersetCard.mp hS).1]
          _ = ∑ w ∈ R, ∑ S ∈ R.powersetCard r, if w ∈ S then #(I.filter (G.Adj w)) else 0 := Finset.sum_comm
          _ = _ := by
              apply Finset.sum_congr rfl
              intro w _
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      rw [h1, mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w hw
      rw [card_powersetCard_mem R hw hr1]
    · by_cases hr2 : 2 ≤ r
      · rw [if_pos hr2]
        have h2 : ∑ S ∈ R.powersetCard r, ∑ u ∈ S, #(S.filter (G.Adj u)) =
            ∑ u ∈ R, ∑ v ∈ R.filter (G.Adj u), #((R.powersetCard r).filter (fun S => u ∈ S ∧ v ∈ S)) := by
          calc ∑ S ∈ R.powersetCard r, ∑ u ∈ S, #(S.filter (G.Adj u))
              = ∑ S ∈ R.powersetCard r, ∑ u ∈ R, ∑ v ∈ R.filter (G.Adj u),
                  if u ∈ S ∧ v ∈ S then 1 else 0 := by
                apply Finset.sum_congr rfl
                intro S hS
                have hSR := (Finset.mem_powersetCard.mp hS).1
                calc ∑ u ∈ S, #(S.filter (G.Adj u))
                    = ∑ u ∈ R, if u ∈ S then #(S.filter (G.Adj u)) else 0 := by
                      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hSR]
                  _ = ∑ u ∈ R, ∑ v ∈ R.filter (G.Adj u), if u ∈ S ∧ v ∈ S then 1 else 0 := by
                      apply Finset.sum_congr rfl
                      intro u _
                      by_cases hu : u ∈ S
                      · simp only [hu, true_and, if_true, ← Finset.card_filter]
                        congr 1
                        ext v
                        simp only [Finset.mem_filter]
                        exact ⟨fun ⟨hv, hadj⟩ => ⟨⟨hSR hv, hadj⟩, hv⟩, fun ⟨⟨_, hadj⟩, hv⟩ => ⟨hv, hadj⟩⟩
                      · simp [hu]
            _ = ∑ u ∈ R, ∑ S ∈ R.powersetCard r, ∑ v ∈ R.filter (G.Adj u),
                  if u ∈ S ∧ v ∈ S then 1 else 0 := Finset.sum_comm
            _ = ∑ u ∈ R, ∑ v ∈ R.filter (G.Adj u), ∑ S ∈ R.powersetCard r,
                  if u ∈ S ∧ v ∈ S then 1 else 0 := by
                apply Finset.sum_congr rfl
                intro u _
                exact Finset.sum_comm
            _ = _ := by
                apply Finset.sum_congr rfl
                intro u _
                apply Finset.sum_congr rfl
                intro v _
                rw [← Finset.card_filter]
        rw [h2, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro u hu
        have hinner : ∑ v ∈ R.filter (G.Adj u), #((R.powersetCard r).filter (fun S => u ∈ S ∧ v ∈ S)) =
            ∑ _v ∈ R.filter (G.Adj u), (#R - 2).choose (r - 2) := by
          apply Finset.sum_congr rfl
          intro v hv
          have hv' := Finset.mem_filter.mp hv
          exact card_powersetCard_mem_pair R hu hv'.1 (G.ne_of_adj hv'.2) hr2
        rw [hinner, Finset.sum_const, smul_eq_mul, mul_comm]
      · rw [if_neg hr2]
        have hr_eq : r = 1 := by omega
        apply Finset.sum_eq_zero
        intro S hS
        have hScard : #S = 1 := by rw [(Finset.mem_powersetCard.mp hS).2, hr_eq]
        obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hScard
        simp
  rw [hsum_eq] at hsum_le
  have hpos : 0 < (#R).choose r := Nat.choose_pos hrR
  have hc1 : (#R).choose r * r = #R * (#R - 1).choose (r - 1) := by
    have := Nat.add_one_mul_choose_eq (#R - 1) (r - 1)
    rw [show #R - 1 + 1 = #R by omega, show r - 1 + 1 = r by omega] at this
    linarith
  have hc2 : 2 ≤ r → (#R).choose r * r * (r - 1) = #R * (#R - 1) * (#R - 2).choose (r - 2) := by
    intro hr2
    have hstep1 : (#R - 1).choose (r - 1) * (r - 1) = (#R - 1) * (#R - 2).choose (r - 2) := by
      have := Nat.add_one_mul_choose_eq (#R - 2) (r - 2)
      rw [show #R - 2 + 1 = #R - 1 by omega, show r - 2 + 1 = r - 1 by omega] at this
      linarith
    calc (#R).choose r * r * (r - 1)
        = (#R * (#R - 1).choose (r - 1)) * (r - 1) := by rw [hc1]
      _ = #R * ((#R - 1).choose (r - 1) * (r - 1)) := by ring
      _ = #R * ((#R - 1) * (#R - 2).choose (r - 2)) := by rw [hstep1]
      _ = #R * (#R - 1) * (#R - 2).choose (r - 2) := by ring
  have hmul := Nat.mul_le_mul_left (#R * (#R - 1)) hsum_le
  by_cases hr2 : 2 ≤ r
  · rw [if_pos hr2] at hmul
    have hkey : (#R).choose r * (T * #R * (#R - 1)) ≤
        (#R).choose r * (2 * r * (#R - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) +
          r * (r - 1) * (∑ u ∈ R, #(R.filter (G.Adj u)))) := by
      calc (#R).choose r * (T * #R * (#R - 1))
          = #R * (#R - 1) * ((#R).choose r * T) := by ring
        _ ≤ #R * (#R - 1) * (2 * (#R - 1).choose (r - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) +
              (#R - 2).choose (r - 2) * (∑ u ∈ R, #(R.filter (G.Adj u)))) := hmul
        _ = 2 * (#R * (#R - 1).choose (r - 1)) * (#R - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) +
            (#R * (#R - 1) * (#R - 2).choose (r - 2)) * (∑ u ∈ R, #(R.filter (G.Adj u))) := by ring
        _ = 2 * ((#R).choose r * r) * (#R - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) +
            ((#R).choose r * r * (r - 1)) * (∑ u ∈ R, #(R.filter (G.Adj u))) := by rw [← hc1, ← hc2 hr2]
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left hkey hpos
  · rw [if_neg hr2, add_zero] at hmul
    have hr_eq : r = 1 := by omega
    subst hr_eq
    have hkey : (#R).choose 1 * (T * #R * (#R - 1)) ≤
        (#R).choose 1 * (2 * 1 * (#R - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) +
          1 * (1 - 1) * (∑ u ∈ R, #(R.filter (G.Adj u)))) := by
      calc (#R).choose 1 * (T * #R * (#R - 1))
          = #R * (#R - 1) * ((#R).choose 1 * T) := by ring
        _ ≤ #R * (#R - 1) * (2 * (#R - 1).choose (1 - 1) * (∑ w ∈ R, #(I.filter (G.Adj w)))) := hmul
        _ = 2 * (#R * (#R - 1).choose (1 - 1)) * (#R - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) := by ring
        _ = 2 * ((#R).choose 1 * 1) * (#R - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) := by rw [← hc1]
        _ = _ := by simp; ring
    exact Nat.le_of_mul_le_mul_left hkey hpos

set_option maxHeartbeats 6000000 in
lemma avg_indep_union_gt {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {I R : Finset V} {r T : ℕ}
    (hdisj : Disjoint I R)
    (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y)
    (hr1 : 1 ≤ r) (hrR : r ≤ #R) (hR2 : 2 ≤ #R)
    (hbound : ∀ S ∈ R.powersetCard r, T < 2 * (G.induce ((I ∪ S : Finset V) : Set V)).edgeSet.ncard) :
    T * #R * (#R - 1) <
      2 * r * (#R - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) +
      r * (r - 1) * (∑ u ∈ R, #(R.filter (G.Adj u))) := by
  have hge := avg_indep_union_ge G hdisj hI hr1 hrR hR2 (fun S hS => Nat.succ_le_of_lt (hbound S hS))
  have hpos : 0 < #R * (#R - 1) := Nat.mul_pos (by omega) (by omega)
  nlinarith

set_option maxHeartbeats 6000000 in
lemma not_adj_of_cliqueFree_three {V : Type} {G : SimpleGraph V}
    (hTF : G.CliqueFree 3) {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c) :
    False := by
  classical
  have hne_ab : a ≠ b := G.ne_of_adj hab
  have hne_bc : b ≠ c := G.ne_of_adj hbc
  have hne_ac : a ≠ c := G.ne_of_adj hac
  apply hTF {a, b, c}
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first | exact (hxy rfl).elim | exact hab | exact hab.symm | exact hbc | exact hbc.symm | exact hac | exact hac.symm
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hne_bc]
    · simp [hne_ab, hne_ac]

set_option maxHeartbeats 6000000 in
lemma filter_adj_indep {V : Type} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hTF : G.CliqueFree 3) (A : Finset V) (v : V) :
    ∀ x ∈ A.filter (G.Adj v), ∀ y ∈ A.filter (G.Adj v), ¬ G.Adj x y := by
  intro x hx y hy hxy
  exact not_adj_of_cliqueFree_three hTF (Finset.mem_filter.mp hx).2 hxy (Finset.mem_filter.mp hy).2

set_option maxHeartbeats 6000000 in
theorem five_mul_indep_lt_two_mul_card {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (I₀ : Set V) (hI₀ : G.IsIndepSet I₀) :
    5 * I₀.ncard < 2 * Fintype.card V := by
  classical
  by_contra hge
  push Not at hge
  set n := Fintype.card V
  set k := n / 2
  have hk_cond : ∀ S : Finset V, #S = k → 50 * (G.induce (S : Set V)).edgeSet.ncard > n ^ 2 := by
    intro S hS
    apply hH (S : Set V)
    rw [Set.ncard_coe_finset, hS]
    omega
  
  let indepSets : Finset (Finset V) :=
    Finset.univ.filter (fun S => ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y)
  have hI₀_mem : I₀.toFinset ∈ indepSets := by
    simp only [indepSets, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset]
    intro x hx y hy hadj
    exact hI₀ hx hy (G.ne_of_adj hadj) hadj
  obtain ⟨I, hI_mem, hI_max⟩ := Finset.exists_max_image indepSets Finset.card ⟨I₀.toFinset, hI₀_mem⟩
  have hI : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y := (Finset.mem_filter.mp hI_mem).2
  have hI_le : ∀ J : Finset V, (∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y) → #J ≤ #I := by
    intro J hJ
    exact hI_max J (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJ⟩)
  set α := #I
  have h5a : 2 * n ≤ 5 * α := by
    have hcard : I₀.ncard = #I₀.toFinset := Set.ncard_eq_toFinset_card' I₀
    have hle : #I₀.toFinset ≤ α := hI_max I₀.toFinset hI₀_mem
    omega
  
  have hα_lt_k : α < k := by
    by_contra hka
    push Not at hka
    obtain ⟨S, hSI, hScard⟩ := Finset.exists_subset_card_eq hka
    have hpos := hk_cond S hScard
    have hzero : 2 * (G.induce (S : Set V)).edgeSet.ncard = 0 := by
      rw [two_mul_induce_edgeSet_ncard]
      apply Finset.sum_eq_zero
      intro u hu
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v hv
      exact hI u (hSI hu) v (hSI hv)
    omega
  set r := k - α
  have hr1 : 1 ≤ r := by omega
  have hα_pos : 0 < α := by omega
  
  have h_gt_ar : ∀ S : Finset V, #S = k → α * r < 2 * (G.induce (S : Set V)).edgeSet.ncard := by
    intro S hS
    have h50 := hk_cond S hS
    have h50ar : 50 * (α * r) ≤ 2 * n ^ 2 := by
      have h2r : 2 * r + 2 * α ≤ n := by omega
      have h1 : (0 : ℤ) ≤ (5 * (α : ℤ) - 2 * n) * (10 * α - n) :=
        mul_nonneg (by omega) (by omega)
      zify
      nlinarith
    omega
  
  let R₁ : Finset V := (Finset.univ \ I).filter (fun v => α < 2 * #(I.filter (G.Adj v)))
  let R₀ : Finset V := (Finset.univ \ I).filter (fun v => 2 * #(I.filter (G.Adj v)) ≤ α)
  have hR₁_indep : ∀ u ∈ R₁, ∀ v ∈ R₁, ¬ G.Adj u v := by
    intro u hu v hv huv
    have hu' := (Finset.mem_filter.mp hu).2
    have hv' := (Finset.mem_filter.mp hv).2
    have hdisj : Disjoint (I.filter (G.Adj u)) (I.filter (G.Adj v)) := by
      rw [Finset.disjoint_left]
      intro x hxu hxv
      exact not_adj_of_cliqueFree_three hTF huv (Finset.mem_filter.mp hxv).2 (Finset.mem_filter.mp hxu).2
    have hunion : #(I.filter (G.Adj u)) + #(I.filter (G.Adj v)) ≤ #I := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    omega
  set m₁ := #R₁
  set m₀ := #R₀
  have hm₁_le : m₁ ≤ α := hI_le R₁ hR₁_indep
  have hdisj_IR₀ : Disjoint I R₀ := by
    rw [Finset.disjoint_left]
    intro x hx hx0
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx0).1).2 hx
  have hdisj_IR₁ : Disjoint I R₁ := by
    rw [Finset.disjoint_left]
    intro x hx hx1
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx1).1).2 hx
  have hdisj_R₁R₀ : Disjoint R₁ R₀ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx0
    have h1 := (Finset.mem_filter.mp hx1).2
    have h0 := (Finset.mem_filter.mp hx0).2
    omega
  have hpart : α + m₁ + m₀ = n := by
    have hR : m₁ + m₀ = #(Finset.univ \ I) := by
      rw [← Finset.card_union_of_disjoint hdisj_R₁R₀]
      congr 1
      ext x
      simp only [R₁, R₀, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        by_cases h : α < 2 * #(I.filter (G.Adj x))
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨hx, by omega⟩
    have hsdiff : #(Finset.univ \ I) + α = n := by
      rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I), Finset.card_univ]
    omega
  set r₁ := k - m₁
  have hr_le_r₁ : r ≤ r₁ := by omega
  have hr_sum : r + r₁ ≤ m₀ := by omega
  have hm₀_ge_2r : 2 * r ≤ m₀ := by omega
  
  let indepR₀ : Finset (Finset V) :=
    R₀.powerset.filter (fun S => ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y)
  have hEmpty_R₀ : (∅ : Finset V) ∈ indepR₀ := by
    simp [indepR₀]
  obtain ⟨J, hJ_mem, hJ_max⟩ := Finset.exists_max_image indepR₀ Finset.card ⟨∅, hEmpty_R₀⟩
  have hJ_sub : J ⊆ R₀ := Finset.mem_powerset.mp (Finset.mem_filter.mp hJ_mem).1
  have hJ_indep : ∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y := (Finset.mem_filter.mp hJ_mem).2
  set β := #J
  
  by_cases hβ : r ≤ β
  · obtain ⟨S, hSJ, hScard⟩ := Finset.exists_subset_card_eq hβ
    have hSR₀ : S ⊆ R₀ := hSJ.trans hJ_sub
    have hS_indep : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y := fun x hx y hy => hJ_indep x (hSJ hx) y (hSJ hy)
    have hcard_IS : #(I ∪ S) = k := by
      rw [Finset.card_union_of_disjoint (hdisj_IR₀.mono_right hSR₀), hScard]
      omega
    have hgt := h_gt_ar (I ∪ S) hcard_IS
    rw [two_mul_induce_edgeSet_ncard, sum_adj_union_indep G (hdisj_IR₀.mono_right hSR₀) hI] at hgt
    have hSS : ∑ u ∈ S, #(S.filter (G.Adj u)) = 0 := by
      apply Finset.sum_eq_zero
      intro u hu
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v hv
      exact hS_indep u hu v hv
    have hIS : 2 * ∑ w ∈ S, #(I.filter (G.Adj w)) ≤ r * α := by
      calc 2 * ∑ w ∈ S, #(I.filter (G.Adj w))
          = ∑ w ∈ S, 2 * #(I.filter (G.Adj w)) := Finset.mul_sum _ _ _
        _ ≤ ∑ _w ∈ S, α := Finset.sum_le_sum (fun w hw => (Finset.mem_filter.mp (hSR₀ hw)).2)
        _ = r * α := by rw [Finset.sum_const, hScard, smul_eq_mul]
    nlinarith
  
  · push Not at hβ
    
    have hβ_pos : 1 ≤ β := by
      have hm₀_pos : 0 < #R₀ := by omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hm₀_pos
      have hw_mem : ({w} : Finset V) ∈ indepR₀ := by
        simp only [indepR₀, Finset.mem_filter, Finset.mem_powerset, Finset.singleton_subset_iff,
          Finset.mem_singleton]
        refine ⟨hw, ?_⟩
        rintro _ rfl _ rfl
        exact G.loopless.irrefl _
      have := hJ_max {w} hw_mem
      simpa using this
    have hr2 : 2 ≤ r := by omega
    have hm₀2 : 2 ≤ m₀ := by omega
    set e₁ := ∑ w ∈ R₀, #(I.filter (G.Adj w))
    set e₂ := ∑ w ∈ R₀, #(R₁.filter (G.Adj w))
    set d₀ := ∑ u ∈ R₀, #(R₀.filter (G.Adj u))
    
    have hF1 : e₁ + e₂ + d₀ ≤ m₀ * α := by
      have hsum : e₁ + e₂ + d₀ =
          ∑ w ∈ R₀, (#(I.filter (G.Adj w)) + #(R₁.filter (G.Adj w)) + #(R₀.filter (G.Adj w))) := by
        simp only [e₁, e₂, d₀, Finset.sum_add_distrib]
      rw [hsum]
      calc ∑ w ∈ R₀, (#(I.filter (G.Adj w)) + #(R₁.filter (G.Adj w)) + #(R₀.filter (G.Adj w)))
          ≤ ∑ _w ∈ R₀, α := by
            apply Finset.sum_le_sum
            intro w _
            have hd1 : Disjoint (I.filter (G.Adj w)) (R₁.filter (G.Adj w)) :=
              hdisj_IR₁.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
            have hd2 : Disjoint (I.filter (G.Adj w) ∪ R₁.filter (G.Adj w)) (R₀.filter (G.Adj w)) :=
              (Finset.disjoint_union_left.mpr ⟨hdisj_IR₀, hdisj_R₁R₀⟩).mono
                (Finset.union_subset_union (Finset.filter_subset _ _) (Finset.filter_subset _ _))
                (Finset.filter_subset _ _)
            rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2]
            have hsub : I.filter (G.Adj w) ∪ R₁.filter (G.Adj w) ∪ R₀.filter (G.Adj w) ⊆
                Finset.univ.filter (G.Adj w) := by
              intro x hx
              simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
              rcases hx with (⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩ <;> exact h
            exact (Finset.card_le_card hsub).trans (hI_le _ (filter_adj_indep hTF Finset.univ w))
        _ = m₀ * α := by rw [Finset.sum_const, smul_eq_mul]
    
    have hF2 : e₁ ≤ α * (r - 1) := by
      have hswap : e₁ = ∑ x ∈ I, #(R₀.filter (G.Adj x)) := by
        simp only [e₁, Finset.card_filter]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro w _
        simp [G.adj_comm]
      rw [hswap]
      calc ∑ x ∈ I, #(R₀.filter (G.Adj x))
          ≤ ∑ _x ∈ I, (r - 1) := by
            apply Finset.sum_le_sum
            intro x _
            have hmem : R₀.filter (G.Adj x) ∈ indepR₀ :=
              Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
                filter_adj_indep hTF R₀ x⟩
            have hle := hJ_max _ hmem
            omega
        _ = α * (r - 1) := by rw [Finset.sum_const, smul_eq_mul]
    
    have hF3_raw : α * r * m₀ * (m₀ - 1) < 2 * r * (m₀ - 1) * e₁ + r * (r - 1) * d₀ := by
      refine avg_indep_union_gt G hdisj_IR₀ hI hr1 (by omega) hm₀2 ?_
      intro S hS
      apply h_gt_ar (I ∪ S)
      rw [Finset.card_union_of_disjoint (hdisj_IR₀.mono_right (Finset.mem_powersetCard.mp hS).1),
        (Finset.mem_powersetCard.mp hS).2]
      omega
    have hF3 : α * m₀ * (m₀ - 1) < 2 * (m₀ - 1) * e₁ + (r - 1) * d₀ := by
      have hrpos : 0 < r := by omega
      nlinarith
    
    have hF4 : α * r * m₀ * (m₀ - 1) < 2 * r₁ * (m₀ - 1) * e₂ + r₁ * (r₁ - 1) * d₀ := by
      refine avg_indep_union_gt G hdisj_R₁R₀ hR₁_indep (by omega) (by omega) hm₀2 ?_
      intro S hS
      apply h_gt_ar (R₁ ∪ S)
      rw [Finset.card_union_of_disjoint (hdisj_R₁R₀.mono_right (Finset.mem_powersetCard.mp hS).1),
        (Finset.mem_powersetCard.mp hS).2]
      omega
    
    have hfinal : False := by
      have hA : (0 : ℤ) < (α : ℤ) := Nat.cast_pos.mpr hα_pos
      have hR : (2 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr2
      have hRR1 : (r : ℤ) ≤ (r₁ : ℤ) := Nat.cast_le.mpr hr_le_r₁
      have hsumR : (r : ℤ) + (r₁ : ℤ) ≤ (m₀ : ℤ) := by exact_mod_cast hr_sum
      have hD0 : (0 : ℤ) ≤ (d₀ : ℤ) := Nat.cast_nonneg d₀
      have h1z : (e₁ : ℤ) + (e₂ : ℤ) + (d₀ : ℤ) ≤ (m₀ : ℤ) * (α : ℤ) := by exact_mod_cast hF1
      have h2z : (e₁ : ℤ) ≤ (α : ℤ) * ((r : ℤ) - 1) := by
        have : (e₁ : ℤ) ≤ ((α * (r - 1) : ℕ) : ℤ) := Nat.cast_le.mpr hF2
        rw [Nat.cast_mul, Nat.cast_sub (by omega)] at this
        simpa using this
      have h3z : (α : ℤ) * (m₀ : ℤ) * ((m₀ : ℤ) - 1) <
          2 * ((m₀ : ℤ) - 1) * (e₁ : ℤ) + ((r : ℤ) - 1) * (d₀ : ℤ) := by
        have : ((α * m₀ * (m₀ - 1) : ℕ) : ℤ) < ((2 * (m₀ - 1) * e₁ + (r - 1) * d₀ : ℕ) : ℤ) :=
          Nat.cast_lt.mpr hF3
        push_cast [Nat.cast_sub (show 1 ≤ m₀ by omega), Nat.cast_sub (show 1 ≤ r by omega)] at this
        simpa using this
      have h4z : (α : ℤ) * (r : ℤ) * (m₀ : ℤ) * ((m₀ : ℤ) - 1) <
          2 * (r₁ : ℤ) * ((m₀ : ℤ) - 1) * (e₂ : ℤ) + (r₁ : ℤ) * ((r₁ : ℤ) - 1) * (d₀ : ℤ) := by
        have : ((α * r * m₀ * (m₀ - 1) : ℕ) : ℤ) <
            ((2 * r₁ * (m₀ - 1) * e₂ + r₁ * (r₁ - 1) * d₀ : ℕ) : ℤ) :=
          Nat.cast_lt.mpr hF4
        push_cast [Nat.cast_sub (show 1 ≤ m₀ by omega), Nat.cast_sub (show 1 ≤ r₁ by omega)] at this
        simpa using this
      set A : ℤ := (α : ℤ)
      set M : ℤ := (m₀ : ℤ)
      set R : ℤ := (r : ℤ)
      set R1 : ℤ := (r₁ : ℤ)
      set E1 : ℤ := (e₁ : ℤ)
      set E2 : ℤ := (e₂ : ℤ)
      set D0 : ℤ := (d₀ : ℤ)
      have hM1 : 0 < M - 1 := by linarith
      have hMpos : 0 < M := by linarith
      have hR1pos : 0 < R1 := by linarith
      have hR1m : 0 < R - 1 := by linarith
      have hw1 : 0 < R1 * (M + R - 1) := mul_pos hR1pos (by linarith)
      have hc1 := mul_lt_mul_of_pos_left h3z hw1
      have hc2 := mul_lt_mul_of_pos_left h4z hR1m
      have hadd : R1 * (M + R - 1) * (A * M * (M - 1)) + (R - 1) * (A * R * M * (M - 1)) <
          R1 * (M + R - 1) * (2 * (M - 1) * E1 + (R - 1) * D0) +
          (R - 1) * (2 * R1 * (M - 1) * E2 + R1 * (R1 - 1) * D0) := add_lt_add hc1 hc2
      have hnn1 : 0 ≤ 2 * (M - 1) * R1 * (R - 1) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM1.le) hR1pos.le) hR1m.le
      have hnn2 : 0 ≤ 2 * (M - 1) * R1 * M :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM1.le) hR1pos.le) hMpos.le
      have hnn3 : 0 ≤ (R - 1) * R1 * D0 :=
        mul_nonneg (mul_nonneg hR1m.le hR1pos.le) hD0
      have hterm1 : 2 * (M - 1) * R1 * (R - 1) * (E1 + E2 + D0) ≤
          2 * (M - 1) * R1 * (R - 1) * (M * A) := mul_le_mul_of_nonneg_left h1z hnn1
      have hterm2 : 2 * (M - 1) * R1 * M * E1 ≤ 2 * (M - 1) * R1 * M * (A * (R - 1)) :=
        mul_le_mul_of_nonneg_left h2z hnn2
      have hterm3 : (R - 1) * R1 * D0 * (R + R1 - M) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hnn3 (by linarith)
      have hrhs : R1 * (M + R - 1) * (2 * (M - 1) * E1 + (R - 1) * D0) +
          (R - 1) * (2 * R1 * (M - 1) * E2 + R1 * (R1 - 1) * D0) ≤
          4 * A * M * (M - 1) * R1 * (R - 1) := by
        have hid : R1 * (M + R - 1) * (2 * (M - 1) * E1 + (R - 1) * D0) +
            (R - 1) * (2 * R1 * (M - 1) * E2 + R1 * (R1 - 1) * D0) =
            2 * (M - 1) * R1 * (R - 1) * (E1 + E2 + D0) +
            2 * (M - 1) * R1 * M * E1 +
            (R - 1) * R1 * D0 * (R + R1 - M) := by ring
        have hsum4 : 2 * (M - 1) * R1 * (R - 1) * (M * A) +
            2 * (M - 1) * R1 * M * (A * (R - 1)) = 4 * A * M * (M - 1) * R1 * (R - 1) := by ring
        linarith
      have hcore : 0 < R1 * (M - 3 * R + 3) + R * (R - 1) := by
        have hdecomp : R1 * (M - 3 * R + 3) + R * (R - 1) =
            (R1 - R) ^ 2 + R1 * (M - R - R1) + 2 * R + 3 * (R1 - R) := by ring
        have hnonneg1 : 0 ≤ (R1 - R) ^ 2 := sq_nonneg _
        have hnonneg2 : 0 ≤ R1 * (M - R - R1) := mul_nonneg hR1pos.le (by linarith)
        linarith
      have hlhs : 4 * A * M * (M - 1) * R1 * (R - 1) <
          R1 * (M + R - 1) * (A * M * (M - 1)) + (R - 1) * (A * R * M * (M - 1)) := by
        have hid2 : R1 * (M + R - 1) * (A * M * (M - 1)) + (R - 1) * (A * R * M * (M - 1)) -
            4 * A * M * (M - 1) * R1 * (R - 1) =
            (A * M * (M - 1)) * (R1 * (M - 3 * R + 3) + R * (R - 1)) := by ring
        have hpos_f : 0 < A * M * (M - 1) := mul_pos (mul_pos hA hMpos) hM1
        have := mul_pos hpos_f hcore
        linarith
      linarith
    exact hfinal

end ErdosA4Palette30
-- Credit: @gaogentleman-beep
-- Arbitrarily many paired shores in Erdős 128.
-- Problem: https://www.erdosproblems.com/128
-- Reduction by @damred: https://github.com/lefttosolve2/open-math-agents/pull/384092
-- Conventional result by Javier Núñez Gallego-Albertos, Spectral Inertia,
-- Linear Balance, and Structural Restrictions on Minimal Counterexamples,
-- section on arbitrary shores and antineighborhoods.
--
-- The arithmetic below adapts and reuses @Brian-Otten's three-pair proofs:
-- https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos128.erdos_128.R2.H3.R5.H2.R1.H2.R1.H2.lean
-- https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos128.erdos_128.R2.H3.R5.H2.R1.H2.R1.H4.lean
-- See also the edge boxes and cyclic quotas in PRs 376543 and 376761.
-- We keep the two largest minority shores, aggregating all other pairs
-- into two classes. A word sees at most the total majority mass f there.
-- Each tail majority vertex sees at most e tail minority vertices, even
-- when their total k exceeds e. This cap is crucial in the new k > e case.
-- In the four word cells the two bits select respectively the large/large,
-- small/large, large/small and small/small shores of the leading pairs.

namespace ErdosPairedMerged31
open Finset SimpleGraph
open scoped Classical

private def cost (x y z t a b c e f k o : ℕ) :=
  a*(b+x+z) + b*(y+t) + c*(e+x+y) + e*(z+t) + f*k +
    (o+f)*(x+y+z+t) + k*(x+z)

private def Demand (n x y z t a b c e f k o : ℕ) : Prop :=
  ∀ X Y Z T A B C E F K O : ℕ,
    X ≤ x ∧ Y ≤ y ∧ Z ≤ z ∧ T ≤ t ∧ A ≤ a ∧ B ≤ b ∧ C ≤ c ∧ E ≤ e ∧
      F ≤ f ∧ K ≤ k ∧ O ≤ o ∧ K ≤ F ∧ (F = f ∨ F = 0) →
    n/2 ≤ X+Y+Z+T+A+B+C+E+F+K+O →
    n^2 < 50 * cost X Y Z T A B C E F (min e K) O

private def dir (i j : Fin 11) : Bool :=
  match i.val with
  | 4 => j == 5 || j == 0 || j == 2
  | 5 => j == 1 || j == 3
  | 6 => j == 7 || j == 0 || j == 1
  | 7 => j == 2 || j == 3
  | 8 => j == 9
  | 10 => decide (j.val < 4)
  | _ => false

private def cnt {V : Type} [Fintype V] (p : V → Fin 11) (i : Fin 11) : ℕ :=
  (univ.filter fun v => p v = i).card

private def Good {V : Type} [Fintype V] (G : SimpleGraph V) (p : V → Fin 11) : Prop :=
  (∀ v w, G.Adj v w → dir (p v) (p w) = true ∨ dir (p w) (p v) = true ∨
    ((p v).val < 4 ∧ (p w = 8 ∨ p w = 9)) ∨ ((p w).val < 4 ∧ (p v = 8 ∨ p v = 9))) ∧
  (∀ v, p v = 8 → (univ.filter fun w => p w = 9 ∧ G.Adj v w).card ≤ cnt p 7) ∧
  (∀ v, (p v).val < 4 → (univ.filter fun w => (p w = 8 ∨ p w = 9) ∧ G.Adj v w).card ≤ cnt p 8) ∧
  cnt p 5 ≤ cnt p 4 ∧ cnt p 7 ≤ cnt p 6 ∧ cnt p 9 ≤ cnt p 8 ∧ cnt p 7 ≤ cnt p 5

private abbrev Label (k : ℕ) := Option (Fin k × Bool) ⊕ (Fin k → Bool)

private def touch {k : ℕ} (u v : Label k) : Prop :=
  match u, v with
  | .inl none, .inr _ => True
  | .inr _, .inl none => True
  | .inl (some (i,a)), .inl (some (j,b)) => i=j ∧ a≠b
  | .inr w, .inl (some (i,a)) => w i=a
  | .inl (some (i,a)), .inr w => a=w i
  | _, _ => False

-- Pad by two empty coordinates so that both distinguished positions always exist.
private abbrev Board (I : Type) := Option (I × Bool) ⊕ (I → Bool)

private def padded {k : ℕ} : Label k → Board (Fin k ⊕ Bool)
  | .inl none => .inl none
  | .inl (some (i,t)) => .inl (some (.inl i, t))
  | .inr w => .inr (Sum.elim w (fun _ => false))

private def boardAdj {I : Type} (u v : Board I) : Prop :=
  match u, v with
  | .inl none, .inr _ => True
  | .inr _, .inl none => True
  | .inl (some (i,a)), .inl (some (j,b)) => i = j ∧ a ≠ b
  | .inr w, .inl (some (i,a)) => w i = a
  | .inl (some (i,a)), .inr w => a = w i
  | _, _ => False

private lemma padAdj {k : ℕ} (u v : Label k) (h : touch u v) :
    boardAdj (padded u) (padded v) := by
  rcases u with (_ | ⟨i,t⟩) | w <;> rcases v with (_ | ⟨j,r⟩) | z <;>
    simp [touch, padded, boardAdj] at h ⊢ <;> exact h

section
variable {I V : Type} [Fintype V]

private def orientBoard (s : I → Bool) : Board I → Board I
  | .inl none => .inl none
  | .inl (some (i,t)) => .inl (some (i, decide (t = s i)))
  | .inr w => .inr (fun i => decide (w i = s i))

private lemma orientAdj (s : I → Bool) (u v : Board I) (h : boardAdj u v) :
    boardAdj (orientBoard s u) (orientBoard s v) := by
  rcases u with (_ | ⟨i,t⟩) | w <;> rcases v with (_ | ⟨j,r⟩) | z <;>
    simp only [boardAdj] at h <;> try contradiction
  · exact True.intro
  · rcases h with ⟨rfl, h⟩
    simp only [orientBoard, boardAdj]
    refine ⟨True.intro, ?_⟩
    cases t <;> cases r <;> cases hs : s i <;> simp_all
  · simp [orientBoard, boardAdj, h]
  · exact True.intro
  · simp [orientBoard, boardAdj, h]

variable [Fintype I] [DecidableEq I]

private def shore (f : V → Board I) (i : I) (t : Bool) : Finset V :=
  univ.filter fun v => f v = .inl (some (i,t))

-- Arrange that the true shore is always at least as large as the false shore.
private lemma bigFirst (G : SimpleGraph V) (f : V → Board I)
    (hf : ∀ v w, G.Adj v w → boardAdj (f v) (f w)) :
    ∃ g : V → Board I, (∀ v w, G.Adj v w → boardAdj (g v) (g w)) ∧
      ∀ i, (shore g i false).card ≤ (shore g i true).card := by
  let s := fun i => decide ((shore f i false).card ≤ (shore f i true).card)
  let g := fun v => orientBoard s (f v)
  refine ⟨g, fun v w h => orientAdj s _ _ (hf v w h), ?_⟩
  intro i
  have rel (t : Bool) : shore g i t = shore f i (if t then s i else !(s i)) := by
    ext v
    simp only [shore, mem_filter, mem_univ, true_and, g]
    rcases f v with (_ | ⟨j,r⟩) | z
    · simp [orientBoard]
    · by_cases h : j = i
      · subst j
        cases t <;> cases r <;> cases hs : s i <;> simp [orientBoard, hs]
      · simp [orientBoard, h]
    · simp [orientBoard]
  rw [rel, rel]
  by_cases h : (shore f i false).card ≤ (shore f i true).card
  · simp [s, h]
  · simpa [s, h] using (le_of_not_ge h)

end

section
variable {I : Type} [DecidableEq I]

private def place (a b : I) : Board I → Fin 11
  | .inl none => 10
  | .inl (some (i,t)) =>
      if i = a then (if t then 4 else 5)
      else if i = b then (if t then 6 else 7)
      else if t then 8 else 9
  | .inr w =>
      if w a then (if w b then 0 else 2) else (if w b then 1 else 3)

private abbrev allowedTag (i j : Fin 11) : Prop :=
  dir i j = true ∨ dir j i = true ∨
    (i.val < 4 ∧ (j = 8 ∨ j = 9)) ∨ (j.val < 4 ∧ (i = 8 ∨ i = 9))

private lemma wordTag (a b : I) (w : I → Bool) (i : I) :
    allowedTag (place a b (.inl (some (i, w i)))) (place a b (.inr w)) := by
  by_cases ha : i = a
  · subst i
    simp only [place]
    split_ifs <;> decide
  by_cases hb : i = b
  · subst i
    simp only [place, if_neg ha]
    split_ifs <;> decide
  simp only [place, if_neg ha, if_neg hb]
  split_ifs <;> decide

private lemma placeAdj (a b : I) (u v : Board I) (h : boardAdj u v) :
    allowedTag (place a b u) (place a b v) := by
  rcases u with (_ | ⟨i,t⟩) | w <;> rcases v with (_ | ⟨j,r⟩) | z <;>
    simp only [boardAdj] at h <;> try contradiction
  · simp only [place]
    split_ifs <;> decide
  · rcases h with ⟨rfl, h⟩
    cases t <;> cases r <;> try contradiction
    all_goals simp only [place, Bool.false_eq_true, if_false, if_true]
    all_goals split_ifs <;> decide
  · subst t
    exact wordTag a b z i
  · simp only [place]
    split_ifs <;> decide
  · subst r
    have h' := wordTag a b w j
    unfold allowedTag at *
    tauto

set_option maxHeartbeats 1200000 in
private lemma decodePlace {a b : I} (hab : a ≠ b) (u : Board I) :
    (place a b u = 4 ↔ u = .inl (some (a,true))) ∧
    (place a b u = 5 ↔ u = .inl (some (a,false))) ∧
    (place a b u = 6 ↔ u = .inl (some (b,true))) ∧
    (place a b u = 7 ↔ u = .inl (some (b,false))) ∧
    (place a b u = 8 ↔ ∃ i, u = .inl (some (i,true)) ∧ i ≠ a ∧ i ≠ b) ∧
    (place a b u = 9 ↔ ∃ i, u = .inl (some (i,false)) ∧ i ≠ a ∧ i ≠ b) ∧
    ((place a b u).val < 4 ↔ ∃ w, u = .inr w) := by
  rcases u with (_ | ⟨i,t⟩) | w
  · simp [place]
  · by_cases ha : i = a
    · subst i
      cases t <;> simp [place, hab]
    by_cases hb : i = b
    · subst i
      cases t <;> simp [place, hab.symm]
    cases t <;> simp [place, ha, hb]
  · cases h : w a <;> cases j : w b <;> simp [place, h, j]

-- A word meets one shore per remaining pair, bounded by the union of the big shores.
variable {V : Type} [Fintype V] [Fintype I]
private lemma shoreBound (g : V → Board I)
    (big : ∀ i, (shore g i false).card ≤ (shore g i true).card)
    (s : Finset I) (w : I → Bool) :
    (s.biUnion fun i => shore g i (w i)).card ≤
      (s.biUnion fun i => shore g i true).card := by
  have disj : (s : Set I).PairwiseDisjoint (fun i => shore g i true) := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro v hv hw
    have eq := (mem_filter.mp hv).2.symm.trans (mem_filter.mp hw).2
    exact hij (by simpa using eq)
  rw [card_biUnion disj]
  refine card_biUnion_le.trans (sum_le_sum fun i _ => ?_)
  cases w i
  · exact big i
  · exact le_rfl

set_option maxHeartbeats 1800000 in
private lemma gatherPairs (G : SimpleGraph V) (g : V → Board I)
    (hg : ∀ v w, G.Adj v w → boardAdj (g v) (g w))
    (big : ∀ i, (shore g i false).card ≤ (shore g i true).card)
    (a b : I) (hab : a ≠ b)
    (hba : (shore g b false).card ≤ (shore g a false).card)
    (hmax : ∀ i, i ≠ a → (shore g i false).card ≤ (shore g b false).card) :
    ∃ p : V → Fin 11, Good G p := by
  let p := fun v => place a b (g v)
  let s := univ.filter fun i : I => i ≠ a ∧ i ≠ b
  have ds (v : V) := decodePlace hab (g v)
  have c4 : cnt p 4 = (shore g a true).card := by
    unfold cnt shore
    congr 1
    ext v
    simp only [mem_filter, mem_univ, true_and, p, (ds v).1]
  have c5 : cnt p 5 = (shore g a false).card := by
    unfold cnt shore
    congr 1
    ext v
    simp only [mem_filter, mem_univ, true_and, p, (ds v).2.1]
  have c6 : cnt p 6 = (shore g b true).card := by
    unfold cnt shore
    congr 1
    ext v
    simp only [mem_filter, mem_univ, true_and, p, (ds v).2.2.1]
  have c7 : cnt p 7 = (shore g b false).card := by
    unfold cnt shore
    congr 1
    ext v
    simp only [mem_filter, mem_univ, true_and, p, (ds v).2.2.2.1]
  have tag8 (v : V) : p v = 8 ↔ ∃ i, g v = .inl (some (i,true)) ∧ i ≠ a ∧ i ≠ b :=
    (ds v).2.2.2.2.1
  have tag9 (v : V) : p v = 9 ↔ ∃ i, g v = .inl (some (i,false)) ∧ i ≠ a ∧ i ≠ b :=
    (ds v).2.2.2.2.2.1
  have c8 : cnt p 8 = (s.biUnion fun i => shore g i true).card := by
    unfold cnt
    congr 1
    ext v
    simp only [mem_filter, mem_univ, true_and, tag8, mem_biUnion, s, shore]
    exact exists_congr fun _ => and_comm
  refine ⟨p, fun v w h => placeAdj a b _ _ (hg v w h), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨i, hi, ia, _⟩ := (tag8 v).mp hv
    rw [c7]
    refine le_trans (card_le_card ?_) (hmax i ia)
    intro u hu
    obtain ⟨hu, h⟩ := (mem_filter.mp hu).2
    obtain ⟨j, hj, _, _⟩ := (tag9 u).mp hu
    have e := hg v u h
    rw [hi, hj] at e
    have ij : i = j := e.1
    exact mem_filter.mpr ⟨mem_univ _, ij.symm ▸ hj⟩
  · intro v hv
    obtain ⟨w, hw⟩ := (ds v).2.2.2.2.2.2.mp hv
    rw [c8]
    refine le_trans (card_le_card ?_) (shoreBound g big s w)
    intro u hu
    obtain ⟨hu, h⟩ := (mem_filter.mp hu).2
    have put (i : I) (t : Bool) (hi : g u = .inl (some (i,t))) (ia : i ≠ a) (ib : i ≠ b) :
        u ∈ s.biUnion fun j => shore g j (w j) := by
      have e := hg v u h
      rw [hw, hi] at e
      have eq : w i = t := e
      refine mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, ia, ib⟩, ?_⟩
      exact mem_filter.mpr ⟨mem_univ _, by rw [eq]; exact hi⟩
    rcases hu with h8 | h9
    · obtain ⟨i, hi, ia, ib⟩ := (tag8 u).mp h8
      exact put i true hi ia ib
    · obtain ⟨i, hi, ia, ib⟩ := (tag9 u).mp h9
      exact put i false hi ia ib
  · rw [c5, c4]
    exact big a
  · rw [c7, c6]
    exact big b
  · rw [c8]
    refine le_trans (card_le_card ?_) (shoreBound g big s (fun _ => false))
    intro v hv
    obtain ⟨i, hi, ia, ib⟩ := (tag9 v).mp (mem_filter.mp hv).2
    exact mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, ia, ib⟩, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  · rw [c7, c5]
    exact hba
end

private lemma makeTags {V : Type} [Fintype V] (G : SimpleGraph V) {k : ℕ} (f : V → Label k)
    (hf : ∀ v w, G.Adj v w → touch (f v) (f w)) : ∃ p : V → Fin 11, Good G p := by
  obtain ⟨g, hg, big⟩ := bigFirst G (fun v => padded (f v)) (fun v w h => padAdj _ _ (hf v w h))
  let size := fun i => (shore g i false).card
  obtain ⟨a, _, ha⟩ := exists_max_image univ size ⟨.inr false, mem_univ _⟩
  have hn : (univ.erase a).Nonempty := by
    by_cases e : Sum.inr false = a
    · exact ⟨.inr true, mem_erase.mpr ⟨by rw [← e]; simp, mem_univ _⟩⟩
    · exact ⟨.inr false, mem_erase.mpr ⟨e, mem_univ _⟩⟩
  obtain ⟨b, hb, htop⟩ := exists_max_image (univ.erase a) size hn
  exact gatherPairs G g hg big a b (mem_erase.mp hb).1.symm (ha b (mem_univ _))
    (fun i h => htop i (mem_erase.mpr ⟨h, mem_univ _⟩))

private lemma noTouchTriple {k : ℕ} :
    ∀ u v w : Label k, touch u v → touch v w → touch u w → False := by
  rintro ((_ | ⟨i,a⟩) | x) ((_ | ⟨j,b⟩) | y) ((_ | ⟨l,c⟩) | z) h₁ h₂ h₃
  all_goals simp only [touch] at h₁ h₂ h₃
  · cases a <;> cases b <;> cases c <;> simp_all
  · rcases h₁ with ⟨rfl, hab⟩
    exact hab (h₃.trans h₂.symm)
  · rcases h₃ with ⟨rfl, hac⟩
    exact hac (h₁.trans h₂)
  · rcases h₂ with ⟨rfl, hbc⟩
    exact hbc (h₁.symm.trans h₃)

-- The independent-set bound and the directed edge calculation are from
-- @iskamag's R2, which is imported by the target.
set_option maxHeartbeats 1200000 in
private lemma outerBound {V : Type} [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (f : V → Label k) (hf : ∀ v w, G.Adj v w → touch (f v) (f w))
    (p : V → Fin 11) (hp : Good G p)
    (bad : ¬ ∃ T : Finset V, T.card = Fintype.card V / 2 ∧
      50 * (G.induce (T : Set V)).edgeSet.ncard ≤ (Fintype.card V)^2) :
    5 * (cnt p 0 + cnt p 1 + cnt p 2 + cnt p 3) ≤ 2 * Fintype.card V := by
  classical
  have hTF : G.CliqueFree 3 := by
    by_contra h
    let φ := SimpleGraph.topEmbeddingOfNotCliqueFree h
    have edge (i j : Fin 3) (hij : i ≠ j) : G.Adj (φ i) (φ j) :=
      φ.map_adj_iff.mpr ((top_adj i j).mpr hij)
    exact noTouchTriple _ _ _ (hf _ _ (edge 0 1 (by decide)))
      (hf _ _ (edge 1 2 (by decide))) (hf _ _ (edge 0 2 (by decide)))
  have hH : ∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2 := by
    intro S hs
    by_contra! h
    have hsz : Fintype.card V / 2 ≤ S.toFinset.card := by
      rw [← Set.ncard_eq_toFinset_card']
      omega
    obtain ⟨T, ht, hcard⟩ := exists_subset_card_eq hsz
    apply bad
    refine ⟨T, hcard, ?_⟩
    have h₁ := ErdosA4Palette30.two_mul_induce_edgeSet_ncard G T
    have h₂ := ErdosA4Palette30.two_mul_induce_edgeSet_ncard G S.toFinset
    rw [Set.coe_toFinset] at h₂
    have hle : ∑ u ∈ T, (T.filter (G.Adj u)).card ≤
        ∑ u ∈ S.toFinset, (S.toFinset.filter (G.Adj u)).card :=
      (sum_le_sum (fun u _ => card_le_card (filter_subset_filter _ ht))).trans
        (sum_le_sum_of_subset ht)
    omega
  let D : Finset (Fin 11) := {0,1,2,3}
  let I := univ.filter fun v => p v ∈ D
  have none : ∀ i j : Fin 11, i ∈ D → j ∈ D →
      ¬ (dir i j = true ∨ dir j i = true ∨
       (i.val < 4 ∧ (j = 8 ∨ j = 9)) ∨ (j.val < 4 ∧ (i = 8 ∨ i = 9))) := by
    unfold D
    decide +kernel
  have hI : G.IsIndepSet (I : Set V) := by
    intro v hv w hw _ hvw
    exact none (p v) (p w) (mem_filter.mp hv).2 (mem_filter.mp hw).2 (hp.1 v w hvw)
  have hin := ErdosA4Palette30.five_mul_indep_lt_two_mul_card G hTF hH _ hI
  have heq : (I : Set V).ncard = cnt p 0 + cnt p 1 + cnt p 2 + cnt p 3 := by
    rw [Set.ncard_coe_finset]
    change (univ.filter fun v => p v ∈ D).card = _
    rw [← sum_card_fiberwise_eq_card_filter]
    change ∑ i ∈ D, cnt p i = _
    unfold D
    rw [sum_insert (show (0 : Fin 11) ∉ {1,2,3} by decide),
      sum_insert (show (1 : Fin 11) ∉ {2,3} by decide),
      sum_insert (show (2 : Fin 11) ∉ {3} by decide), sum_singleton]
    omega
  rw [heq] at hin
  exact hin.le

-- Count possible edges from their initial endpoint. A word sees at
-- most one side of each tail pair. A large-side tail vertex only
-- sees the opposite small side among the selected tail vertices.
private def perHead (u : Fin 11 → ℕ) (e : ℕ) (i : Fin 11) : ℕ :=
  if i.val < 4 then u 8
  else if i = 8 then min e (u 9)
  else ∑ j, if dir i j then u j else 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma billTail (u : Fin 11 → ℕ) (e : ℕ) :
    (∑ i, u i * perHead u e i) ≤
      cost (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) (u 6) (u 7) (u 8) (min e (u 9)) (u 10) := by
  unfold cost
  refine le_trans ?_ (Nat.le_add_right _ _)
  apply le_of_eq
  simp [Fin.sum_univ_succ, perHead, dir]
  ring

private lemma dirStart : ∀ i j : Fin 11, dir i j = true →
    ¬ i.val < 4 ∧ (i = 8 → j = 9) := by
  decide +kernel

-- Adapt the edge boxes of @Brian-Otten to individual neighbor sets.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma testTail {V : Type} [Fintype V] (G : SimpleGraph V) (p : V → Fin 11)
    (hp : Good G p)
    (bad : ¬ ∃ T : Finset V, T.card = Fintype.card V / 2 ∧
      50 * (G.induce (T : Set V)).edgeSet.ncard ≤ (Fintype.card V)^2)
    (u : Fin 11 → ℕ) (hu : ∀ i, u i ≤ cnt p i)
    (hk : u 9 ≤ u 8) (hf : u 8 = cnt p 8 ∨ u 8 = 0)
    (hs : Fintype.card V / 2 ≤ ∑ i, u i) :
    (Fintype.card V)^2 < 50 * cost (u 0) (u 1) (u 2) (u 3) (u 4) (u 5)
      (u 6) (u 7) (u 8) (min (cnt p 7) (u 9)) (u 10) := by
  classical
  unfold cnt at hu
  choose B hB hsize using fun i => exists_subset_card_eq (hu i)
  have col {i : Fin 11} {x : V} (h : x ∈ B i) : p x = i :=
    (mem_filter.mp (hB i h)).2
  have hd : (↑(univ : Finset (Fin 11)) : Set (Fin 11)).PairwiseDisjoint B := by
    intro i _ j _ hij
    exact disjoint_left.mpr fun x hx hy => hij ((col hx).symm.trans (col hy))
  have hs' : Fintype.card V / 2 ≤ (univ.biUnion B).card := by
    rw [card_biUnion hd]
    simpa only [hsize] using hs
  obtain ⟨T, ht, ht'⟩ := exists_subset_card_eq hs'
  have tagged (v : ↥(T : Set V)) : v.val ∈ B (p v.val) := by
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp (ht v.property)
    rwa [col hi]
  let reach := fun (i : Fin 11) (v : V) =>
    if i.val < 4 then (B 8 ∪ B 9).filter (G.Adj v)
    else if i = 8 then (B 9).filter (G.Adj v)
    else univ.biUnion fun j => if dir i j then B j else ∅
  have reachDir (v w : ↥(T : Set V)) (g : G.Adj v.val w.val)
      (h : dir (p v.val) (p w.val) = true) : w.val ∈ reach (p v.val) v.val := by
    obtain ⟨h₀,h₁⟩ := dirStart _ _ h
    simp only [reach, if_neg h₀]
    by_cases h8 : p v.val = 8
    · rw [if_pos h8]
      have hw := tagged w
      rw [h₁ h8] at hw
      exact mem_filter.mpr ⟨hw,g⟩
    · rw [if_neg h8]
      refine mem_biUnion.mpr ⟨p w.val, mem_univ _, ?_⟩
      rw [if_pos h]
      exact tagged w
  have reachWord (v w : ↥(T : Set V)) (g : G.Adj v.val w.val)
      (h : (p v.val).val < 4 ∧ (p w.val = 8 ∨ p w.val = 9)) :
      w.val ∈ reach (p v.val) v.val := by
    simp only [reach, if_pos h.1]
    refine mem_filter.mpr ⟨mem_union.mpr ?_,g⟩
    have hw := tagged w
    rcases h.2 with h8 | h9
    · rw [h8] at hw
      exact .inl hw
    · rw [h9] at hw
      exact .inr hw
  let L : Finset (Sym2 V) := univ.biUnion fun i =>
    (B i).biUnion fun v => (reach i v).image fun w => s(v,w)
  have inL (v w : ↥(T : Set V)) (h : w.val ∈ reach (p v.val) v.val) :
      s(v.val,w.val) ∈ L :=
    mem_biUnion.mpr ⟨p v.val, mem_univ _, mem_biUnion.mpr
      ⟨v.val, tagged v, mem_image.mpr ⟨w.val,h,rfl⟩⟩⟩
  let emb := Sym2.map (fun v : ↥(T : Set V) => v.val)
  have hin : emb '' (G.induce (T : Set V)).edgeSet ⊆ (L : Set (Sym2 V)) := by
    rintro _ ⟨e, he, rfl⟩
    induction e using Sym2.ind with
    | _ v w =>
      change s(v.val,w.val) ∈ L
      have g : G.Adj v.val w.val := he
      rcases hp.1 v.val w.val g with h | h | h | h
      · exact inL v w (reachDir v w g h)
      · rw [Sym2.eq_swap]
        exact inL w v (reachDir w v g.symm h)
      · exact inL v w (reachWord v w g h)
      · rw [Sym2.eq_swap]
        exact inL w v (reachWord w v g.symm h)
  have le : (G.induce (T : Set V)).edgeSet.ncard ≤ L.card := by
    have h := Set.ncard_le_ncard hin
    rw [Set.ncard_image_of_injective _ (show Function.Injective emb from
      Sym2.map.injective Subtype.val_injective), Set.ncard_coe_finset] at h
    exact h
  have bound (i : Fin 11) (v : V) (hv : v ∈ B i) :
      (reach i v).card ≤ perHead u (cnt p 7) i := by
    dsimp only [reach, perHead]
    by_cases hi : i.val < 4
    · rw [if_pos hi, if_pos hi]
      rcases hf with hf | hf
      · rw [hf]
        refine le_trans (card_le_card ?_) (hp.2.2.1 v (by rwa [col hv]))
        intro w hw
        obtain ⟨hu',g⟩ := mem_filter.mp hw
        exact mem_filter.mpr ⟨mem_univ _, (mem_union.mp hu').imp (fun a => col a) (fun a => col a), g⟩
      · have h8 : B 8 = ∅ := card_eq_zero.mp ((hsize 8).trans hf)
        have h9 : B 9 = ∅ := card_eq_zero.mp ((hsize 9).trans (by omega))
        simp [h8,h9]
    · rw [if_neg hi, if_neg hi]
      by_cases h8 : i = 8
      · rw [if_pos h8, if_pos h8]
        refine le_min ?_ ?_
        · refine le_trans (card_le_card ?_) (hp.2.1 v ((col hv).trans h8))
          intro w hw
          obtain ⟨hw',g⟩ := mem_filter.mp hw
          exact mem_filter.mpr ⟨mem_univ _, col hw', g⟩
        · exact (card_filter_le ..).trans (hsize 9).le
      · rw [if_neg h8, if_neg h8]
        refine card_biUnion_le.trans (sum_le_sum fun j _ => ?_)
        by_cases h : dir i j = true <;> simp [h,hsize]
  have budget : L.card ≤ ∑ i, u i * perHead u (cnt p 7) i := by
    refine card_biUnion_le.trans (sum_le_sum fun i _ => ?_)
    refine card_biUnion_le.trans ((sum_le_sum fun v hv =>
      card_image_le.trans (bound i v hv)).trans ?_)
    simp [hsize]
  by_contra! h
  exact bad ⟨T, ht', (Nat.mul_le_mul_left 50 (le.trans (budget.trans (billTail u _)))).trans h⟩

set_option maxHeartbeats 1000000 in
private lemma boxes {V : Type} [Fintype V] (G : SimpleGraph V) (p : V → Fin 11)
    (hp : Good G p)
    (bad : ¬ ∃ T : Finset V, T.card = Fintype.card V / 2 ∧
      50 * (G.induce (T : Set V)).edgeSet.ncard ≤ (Fintype.card V)^2) :
    Demand (Fintype.card V) (cnt p 0) (cnt p 1) (cnt p 2) (cnt p 3)
      (cnt p 4) (cnt p 5) (cnt p 6) (cnt p 7) (cnt p 8) (cnt p 9) (cnt p 10) := by
  intro X Y Z T A B C E F K O caps sz
  obtain ⟨hx,hy,hz,ht,ha,hb,hc,he,hf,hk,ho,hkf,hfull⟩ := caps
  apply testTail G p hp bad ![X,Y,Z,T,A,B,C,E,F,K,O]
  · intro i
    fin_cases i
    · exact hx
    · exact hy
    · exact hz
    · exact ht
    · exact ha
    · exact hb
    · exact hc
    · exact he
    · exact hf
    · exact hk
    · exact ho
  · exact hkf
  · exact hfull
  · simpa [Fin.sum_univ_succ, add_assoc] using sz

-- Two leading pairs and a capped tail. The cyclic quotas and the two
-- walls follow the three-coordinate proofs cited above.
-- A request for r cells with capacity x+y can be split integrally.
private lemma splitCell {r x y : ℕ} (h : r ≤ x+y) :
    ∃ i j : ℕ, i ≤ x ∧ j ≤ y ∧ i+j=r := by
  refine ⟨min x r, r-min x r, min_le_left _ _, ?_, ?_⟩ <;> omega


-- Two factors of controlled weighted sum.
private lemma product_bound {n a b : ℕ} (h : 5*(2*a+b) ≤ 2*n) :
    50*a*b ≤ n^2 := by
  have hh := Nat.mul_le_mul h h
  zify at hh ⊢
  linarith only [hh, sq_nonneg (2*(a:ℤ)-b)]

-- Distribute a total of p vertices among the three smaller directions.
-- Cyclically permuting the counts gives an exact average, even if 3 ∤ p.
set_option maxHeartbeats 1500000 in
private lemma triples {n p a b c e f k : ℕ}
    (kb : k ≤ b) (ke : k ≤ e) (kp : p ≤ 3*k)
    (pn : 5*p ≤ n) (size : 2*(a+c+f+p) ≤ n)
    (h : ∀ i j l : ℕ, i ≤ b → j ≤ e → l ≤ k → p ≤ i+j+l →
      n^2 < 50*(a*i+c*j+f*l)) : False := by
  let i := p/3
  let j := (p+1)/3
  let l := p-i-j
  have hi : i ≤ k := by unfold i; omega
  have hj : j ≤ k := by unfold j; omega
  have hl : l ≤ k := by unfold l j i; omega
  have eq : p = i+j+l := by unfold l j i; omega
  have ha := h i j l (hi.trans kb) (hj.trans ke) hl (by omega)
  have hc := h j l i (hj.trans kb) (hl.trans ke) hi (by omega)
  have hf := h l i j (hl.trans kb) (hi.trans ke) hj (by omega)
  have mid : 3*n^2 < 50*p*(a+c+f) := by
    linarith only [ha, hc, hf, congrArg (fun u => u*(a+c+f)) eq]
  have sub : 25*n*p ≤ 3*n^2+50*p^2 := by
    have h₀ : 10*p ≤ 3*n := by omega
    zify at h₀ pn ⊢
    linarith only [mul_nonneg (sub_nonneg.mpr h₀) (sub_nonneg.mpr pn)]
  linarith only [mid, sub, Nat.mul_le_mul_left p size]

-- When a full selection from the third direction is preferable, average
-- two choices for the rest. The second estimate averages two linear
-- upper bounds so that the resulting quadratic has a double root.
set_option maxHeartbeats 1500000 in
private lemma doubles {n q a c f k o : ℕ}
    (hk : 2*k ≤ q) (size : 2*(a+c+f+k+o+q) ≤ n)
    (branch : 10*q ≤ n ∨ (q ≤ f+o ∧ 5*(q+k) ≤ n))
    (h₁ : n^2 < 50*(a*q+f*k)) (h₂ : n^2 < 50*(c*q+f*k)) : False := by
  rcases branch with h | ⟨h, p⟩
  · have sub : 25*n*q ≤ 2*n^2+50*q^2 := by
      have h₀ : 5*q ≤ 2*n := by omega
      zify at h₀ h ⊢
      linarith only [mul_nonneg (sub_nonneg.mpr h₀) (sub_nonneg.mpr h)]
    linarith only [h₁, h₂, sub, Nat.mul_le_mul_left q size,
      Nat.mul_le_mul_left f hk, Nat.zero_le (q*o), Nat.zero_le (q*k)]
  · have ext : 2*(f+o)*k + q*q ≤ q*(f+o)+2*q*k := by
      zify at h hk ⊢
      linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hk)]
    have bound : 100*(a*q+c*q+2*f*k)+225*q^2 ≤ 60*n*q := by
      linarith only [ext, Nat.mul_le_mul_left q size, Nat.mul_le_mul_left q p,
        Nat.mul_le_mul_left q hk, Nat.zero_le (o*k)]
    zify at bound h₁ h₂
    linarith only [bound, h₁, h₂, sq_nonneg (15*(q:ℤ)-2*n)]

-- Comparing the other three orientations bounds the number W of
-- neighbours of the second direction left by the main selection.
set_option maxHeartbeats 3000000 in
private lemma exposure (N q b e L α m p x y z t l A B C D W : ℚ)
    (em : 0 ≤ e) (eb : e ≤ b) (ln : 0 ≤ l)
    (al : 0 < α) (defα : α = 2*N^2-b*L-e*(L+q-N))
    (qN : N ≤ q) (mL : m ≤ L) (sum : m+p ≤ 2*L) (Lq : L < q)
    (row : x+z = q+m) (other : y+t = q+p)
    (hA : 2*N^2 < b*m+e*A) (a₀ : A=y ∨ A+z=y+m)
    (hB : 2*N^2 < b*m+e*B) (b₀ : t ≤ B) (b₁ : B=t ∨ B+x=t+m)
    (hC : 2*N^2 < b*p+e*C) (c₀ : C=x ∨ C+t=x+p)
    (hD : 2*N^2 < b*p+e*D) (d₀ : D=z ∨ D+y=z+p)
    (w₀ : y ≤ W) (w₁ : W=y ∨ W+z+l=y+m) : e*W+α ≤ e*N := by
  have pair (u v : ℚ) (hu : 2*N^2 < b*m+e*u) (hv : 2*N^2 < b*p+e*v) :
      2*e*L+2*α+2*e*(q-N) < e*(u+v) := by
    linarith only [hu, hv, defα, mul_le_mul_of_nonneg_left sum (em.trans eb)]
  have reject (u v : ℚ) (h : 2*e*L+2*α+2*e*(q-N) < e*(u+v))
      (s : u+v ≤ 2*L) : False := by
    linarith only [h, al, mul_le_mul_of_nonneg_left s em, mul_le_mul_of_nonneg_left qN em]
  have ok (u v : ℚ) (h : 2*e*L+2*α+2*e*(q-N) < e*(u+v))
      (s : u+v+W ≤ 2*L+q) : e*W+α ≤ e*N := by
    linarith only [h, al, mul_le_mul_of_nonneg_left s em, mul_le_mul_of_nonneg_left qN em]
  rcases w₁ with hw | hw
  · rcases b₁ with hb | hb
    · have he : W+B+m ≤ 2*L+q := by linarith only [hw, hb, other, sum]
      linarith only [hB, defα, mul_le_mul_of_nonneg_left he em,
        mul_nonneg (sub_nonneg.mpr eb) (sub_nonneg.mpr mL)]
    · rcases c₀ with hc | hc
      · exact ok B C (pair B C hB hC) (by linarith only [hb, hc, hw, other, sum])
      · exact False.elim (reject B C (pair B C hB hC) (by linarith only [hb, hc, sum]))
  · have hz : z ≤ m := by linarith only [hw, w₀, ln]
    have hb : B=t := by
      rcases b₁ with h | h
      · exact h
      · linarith only [h, b₀, hz, row, mL, Lq]
    rcases d₀ with hd | hd
    · exact ok B D (pair B D hB hD) (by linarith only [hb, hd, hw, other, sum, ln])
    · exfalso
      apply reject A D (pair A D hA hD)
      rcases a₀ with ha | ha <;> linarith only [ha, hd, hz, sum]

-- The upper bound on W, combined with the two possible lower bounds
-- on c, rules out every value of the remaining row size.
set_option maxHeartbeats 4000000 in
private lemma balance (N q d b c e k m l W : ℚ)
    (np : 0 < N) (qp : N < q) (dp : N < d)
    (em : 0 ≤ e) (eb : e ≤ b) (ed : e ≤ d)
    (rel : b+e = q+d) (kl : 2*k ≤ q) (ll : 0 ≤ l)
    (ml : 2*(m+q)+d ≤ 5*N)
    (lm : l=m ∨ l+e=c) (le : l ≤ m)
    (conditions : (e ≤ q ∧ 2*N^2+e*q < (c+k+q)*q) ∨
      (q ≤ e ∧ 2*N^2 < (c+k)*q ∧ k+3*N ≤ 3*q))
    (main : 2*N^2 < b*(m-l)+(e+l)*W)
    (bound : e*W+(2*N^2-b*((5*N-d)/2-q)-e*((5*N-d)/2-N)) ≤ e*N) : False := by
  let L := (5*N-d)/2-q
  let w := d-N
  let r := q-N
  let α := 2*N^2-b*L-e*(L+q-N)
  let H := 2*N-e-L
  have wp : 0 ≤ w := sub_nonneg.mpr dp.le
  have rp : 0 ≤ r := sub_nonneg.mpr qp.le
  have hL : m ≤ L := by unfold L; linarith only [ml]
  have be : b = N+w/2+H := by unfold w H L; linarith only [rel]
  have hp : r ≤ 2*H := by unfold r H L; linarith only [rel, eb]
  have alpha : 2*α = w^2+w*r+2*(d-e)*r+2*r^2 := by
    unfold α L w r
    rw [show b = q+d-e by linarith only [rel]]
    ring
  have ap : 0 < α := by
    linarith only [alpha, mul_nonneg wp rp, mul_nonneg (sub_nonneg.mpr ed) rp,
      sq_nonneg r, sq_pos_of_pos (show 0 < w from sub_pos.mpr dp)]
  have bw : e*W+α ≤ e*N := by
    unfold α L
    linarith only [bound]
  have wn : W ≤ N := by
    by_contra! h
    linarith only [bw, ap, mul_le_mul_of_nonneg_left h.le em]
  have goal : 2*N^2+α < b*(m-l)+(e+l)*N := by
    linarith only [main, bw, mul_le_mul_of_nonneg_left wn ll]
  have bn : 2*N^2+α < b*(L-l)+(e+l)*N := by
    linarith only [goal, mul_le_mul_of_nonneg_left hL (em.trans eb)]
  have Np : 0 ≤ N := np.le
  rcases lm with h | h
  · rw [← h] at goal
    linarith only [goal, ap, mul_le_mul_of_nonneg_left (show e+l ≤ 2*N by
      unfold L at hL; linarith only [rel, eb, qp, h, hL]) Np]
  let u := L-l
  have up : 0 ≤ u := sub_nonneg.mpr (le.trans hL)
  have ul : u ≤ L := sub_le_self _ ll
  have basic : 2*N*H+2*α < (w+2*H)*u := by
    have hu : L-l = u := rfl
    rw [hu, be] at bn
    have hl : l = 2*N-e-H-u := by unfold u H; ring
    rw [hl] at bn
    linarith only [bn]
  have tangent : (2*N-2*r)*q ≤ 2*N^2 := by
    unfold r
    linarith only [sq_nonneg (q-N)]
  have pq : 0 < q := np.trans qp
  have lu : u+l=L := by unfold u; ring
  have Lw : 2*L+w+2*r=2*N := by unfold L w r; ring
  have rq : q=N+r := by unfold r; ring
  have Lh : H+e+L=2*N := by unfold H; ring
  rcases conditions with ⟨eq,hc⟩ | ⟨qe,hc,hk⟩
  · have cl : 2*N-2*r+e ≤ c+k+q := by
      apply le_of_mul_le_mul_right _ pq
      linarith only [hc, tangent]
    have ub : 2*u ≤ N+5*r-w := by
      linarith only [h, lu, Lw, rq, cl, kl]
    have uh : w ≤ 2*H := by unfold w H L; linarith only [eq]
    have un : u ≤ N := by linarith only [ul, Lw, wp, rp]
    linarith only [basic, alpha, mul_nonneg (sub_nonneg.mpr uh) (sub_nonneg.mpr un),
      mul_le_mul_of_nonneg_left ub wp, sq_nonneg (w-r), mul_nonneg (sub_nonneg.mpr ed) rp]
  · have cl : 2*N-2*r ≤ c+k := by
      apply le_of_mul_le_mul_right _ pq
      linarith only [hc, tangent]
    have ub : 2*u ≤ 9*r := by
      linarith only [h, lu, Lh, rq, cl, hk, hp]
    have un : 4*u ≤ 3*N := by
      have wr : r ≤ w := by unfold r w; linarith only [qe, ed]
      linarith only [ub, ul, Lw, wr]
    have ub₂ : u^2 ≤ 4*N*r := by
      linarith only [mul_le_mul ub un (by positivity) (by positivity),
        mul_nonneg Np rp]
    have al : (w+r)^2 ≤ 2*α := by
      have hh : w ≤ r+2*(d-e) := by unfold w r; linarith only [rel, eb]
      linarith only [alpha, mul_le_mul_of_nonneg_right hh rp]
    linarith only [basic, ub₂, al, sq_nonneg (u-2*(w+r)),
      mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr (show u ≤ N by linarith only [un, Np]))]

-- An exterior test takes b vertices in one direction, and j vertices
-- in a direction from the other pair. Leave the opposite corner intact.
private def Test (n d x y z b c : ℕ) : Prop :=
  ∀ j X Y Z : ℕ, j ≤ c → X ≤ x → Y ≤ y → Z ≤ z →
    x+y+z+d ≤ b+j+X+Y+Z → n^2 < 50*(b*(X+Z)+j*(X+Y))

private lemma row_size {n d q x y z t b c e : ℕ}
    (c₁ : Test n d x y z b c) (c₂ : Test n d z t x b e)
    (ord : e ≤ b) (ce : e ≤ c) (eq : b+e=q+d)
    (half : x+y+z+t+d = n/2) : q ≤ x+z := by
  by_contra! h
  let Y := min y (x+y+z+t-q)
  let T := x+y+z+t-q-Y
  have hc := c₁ e 0 Y 0 ce (Nat.zero_le _) (by unfold Y; omega) (Nat.zero_le _)
    (by unfold Y; omega)
  have he := c₂ e 0 T 0 le_rfl (Nat.zero_le _) (by unfold T Y; omega) (Nat.zero_le _)
    (by unfold T Y; omega)
  simp at hc he
  by_cases large : x+y+z+t ≤ q
  · have hy : Y=0 := by unfold Y; omega
    simp [hy] at hc
  have lo : 2*(2*e+Y+T) ≤ n := by unfold T Y; omega
  have ub : 32*e*(Y+T) ≤ n^2 := by
    have hh := Nat.mul_le_mul lo lo
    zify at hh ⊢
    linarith only [hh, sq_nonneg (2*(e:ℤ)-Y-T)]
  linarith only [hc, he, ub, Nat.zero_le (n^2)]

private lemma select_row {n d q x y z b c e m : ℕ}
    (test : Test n d x y z b c) (eq : b+e=q+d) (row : x+z=q+m)
    (l : ℕ) (hl : l ≤ m) (hc : e+l ≤ c) :
    n^2 < 50*(b*(m-l)+(e+l)*(y+(m-l-z))) := by
  let X := m-l-z
  let Z := m-l-X
  have hs : X+Z=m-l := by unfold Z X; omega
  have h := test (e+l) X y Z hc (by unfold X; omega) le_rfl (by unfold Z X; omega)
    (by omega)
  rw [hs, add_comm X y] at h
  exact h

-- Keep each truncated subtraction out of the larger inequality context.
private lemma spill (a b c : ℕ) :
    a + (b-c) = a ∨ a + (b-c) + c = a+b := by omega

private lemma spill_more (a b c l : ℕ) :
    a + (b-l-c) = a ∨ a + (b-l-c) + c + l = a+b := by omega

private lemma inc_cases (m c e : ℕ) (he : e ≤ c) :
    min m (c-e) = m ∨ min m (c-e)+e = c := by omega

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private lemma lighter {n d q x y z t b c e m p k : ℕ}
    (xx : Test n d x y z b c) (zz : Test n d z t x b e)
    (yy : Test n d y x t b c) (tt : Test n d t z y b e)
    (ord : e ≤ b) (ce : e ≤ c) (ed : e ≤ d) (eq : b+e=q+d)
    (half : x+y+z+t+d=n/2) (row : x+z=q+m) (other : y+t=q+p) (mp : m ≤ p)
    (nn : 0 < n) (nq : n < 10*q) (nd : n < 10*d) (kq : 2*k ≤ q)
    (alt : (e ≤ q ∧ n^2+50*e*q < 50*(c+k+q)*q) ∨
      (q ≤ e ∧ n^2 < 50*(c+k)*q ∧ 10*k+3*n ≤ 30*q)) : False := by
  let l := min m (c-e)
  have lm : l ≤ m := min_le_left _ _
  have lc : e+l ≤ c := by clear * - ce; unfold l; omega
  let A := y+(m-z)
  let B := t+(m-x)
  let C := x+(p-t)
  let D := z+(p-y)
  let W := y+(m-l-z)
  have hA : n^2 < 50*(b*m+e*A) := by
    simpa [A] using select_row xx eq row 0 (Nat.zero_le _) (by simpa using ce)
  have hB : n^2 < 50*(b*m+e*B) := by
    simpa [B] using select_row zz eq ((add_comm z x).trans row) 0 (Nat.zero_le _) (by simp)
  have hC : n^2 < 50*(b*p+e*C) := by
    simpa [C] using select_row yy eq other 0 (Nat.zero_le _) (by simpa using ce)
  have hD : n^2 < 50*(b*p+e*D) := by
    simpa [D] using select_row tt eq ((add_comm t y).trans other) 0 (Nat.zero_le _) (by simp)
  have hW : n^2 < 50*(b*(m-l)+(e+l)*W) := select_row xx eq row l lm lc
  let N := (n : ℚ)/10
  let L := (5*N-d)/2-q
  let α := 2*N^2-b*L-e*(L+q-N)
  have np : 0 < N := by unfold N; positivity
  have qp : N < q := by
    have hn : (n : ℚ) < 10*(q:ℚ) := by exact_mod_cast nq
    unfold N
    linarith only [hn]
  have dp : N < d := by
    have hn : (n : ℚ) < 10*(d:ℚ) := by exact_mod_cast nd
    unfold N
    linarith only [hn]
  have em : (0 : ℚ) ≤ (e:ℚ) := by positivity
  have eb : (e : ℚ) ≤ b := by exact_mod_cast ord
  have de : (e : ℚ) ≤ d := by exact_mod_cast ed
  have rel : (b:ℚ)+e=(q:ℚ)+d := by exact_mod_cast eq
  have sum : (m:ℚ)+p ≤ 2*L := by
    have h : (2:ℚ)*((m:ℚ)+p+2*(q:ℚ)+d) ≤ n := by
      exact_mod_cast (show 2*(m+p+2*q+d) ≤ n by clear * - half row other; omega)
    unfold L N
    linarith only [h]
  have mL : (m:ℚ) ≤ L := by
    have h : (m:ℚ) ≤ p := by exact_mod_cast mp
    linarith only [sum, h]
  have al : 0 < α := by
    have alpha : 2*α = ((d:ℚ)-N)^2+((d:ℚ)-N)*(q-N)+2*(d-(e:ℚ))*(q-N)+2*((q:ℚ)-N)^2 := by
      unfold α L
      rw [show (b:ℚ)=q+(d:ℚ)-e by linarith only [rel]]
      ring
    linarith only [alpha, mul_nonneg (sub_nonneg.mpr dp.le) (sub_nonneg.mpr qp.le),
      mul_nonneg (sub_nonneg.mpr de) (sub_nonneg.mpr qp.le),
      sq_nonneg ((q:ℚ)-N), sq_pos_of_pos (sub_pos.mpr dp)]
  have scale (r s u : ℕ) (h : n^2 < 50*(b*r+s*u)) :
      2*N^2 < b*(r:ℚ)+s*(u:ℚ) := by
    have h' : (n:ℚ)^2 < 50*(b*(r:ℚ)+s*(u:ℚ)) := by exact_mod_cast h
    unfold N
    linarith only [h']
  have bw := exposure N q b e L α m p x y z t l A B C D W em eb (by positivity)
    al rfl qp.le mL sum (by unfold L; linarith only [dp, qp, np])
    (by exact_mod_cast row) (by exact_mod_cast other)
    (scale m e A hA) (by exact_mod_cast (spill y m z))
    (scale m e B hB) (by exact_mod_cast (show t ≤ B from Nat.le_add_right _ _))
    (by exact_mod_cast (spill t m x))
    (scale p e C hC) (by exact_mod_cast (spill x p t))
    (scale p e D hD) (by exact_mod_cast (spill z p y))
    (by exact_mod_cast (show y ≤ W from Nat.le_add_right _ _))
    (by exact_mod_cast (spill_more y m z l))
  refine balance N q d b c e k m l W np qp dp em eb de rel (by exact_mod_cast kq)
    (by positivity) (by unfold L at mL; linarith only [mL])
    (by exact_mod_cast (inc_cases m c e ce))
    (by exact_mod_cast lm) ?_ ?_ ?_
  · rcases alt with ⟨le,h⟩ | ⟨le,h,hk⟩
    · have h' : (n:ℚ)^2+50*(e:ℚ)*q < 50*((c:ℚ)+k+q)*q := by exact_mod_cast h
      left
      refine ⟨by exact_mod_cast le, ?_⟩
      unfold N
      linarith only [h']
    · have h' : (n:ℚ)^2 < 50*((c:ℚ)+k)*q := by exact_mod_cast h
      have hk' : (10:ℚ)*k+3*(n:ℚ) ≤ 30*(q:ℚ) := by exact_mod_cast hk
      right
      refine ⟨by exact_mod_cast le, ?_, ?_⟩
      · unfold N
        linarith only [h']
      · unfold N
        linarith only [hk']
  · have hs := scale (m-l) (e+l) W hW
    rw [Nat.cast_sub lm, Nat.cast_add] at hs
    exact hs
  · unfold α L at bw
    linarith only [bw]


-- Both uses of the threshold n/10 reduce to the same quadratic.
private lemma threshold {n d : ℕ} (h : 10*d ≤ n) :
    25*n*d ≤ 2*n^2+50*d^2 := by
  have h₀ : 5*d ≤ 2*n := by omega
  zify at h₀ h ⊢
  linarith only [mul_nonneg (sub_nonneg.mpr h₀) (sub_nonneg.mpr h)]

private lemma large {n d x y z t a b c e f k o : ℕ}
    (demand : Demand n x y z t a b c e f k o)
    (half : x+y+z+t+d = n/2) (ab : b ≤ a) (hb : d ≤ b) : n < 10*d := by
  have h₁ := demand x y z t d 0 0 0 0 0 0
    ⟨le_rfl, le_rfl, le_rfl, le_rfl, hb.trans ab, Nat.zero_le _, Nat.zero_le _,
      Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, le_rfl, Or.inr rfl⟩ (by simpa using half.ge)
  have h₂ := demand x y z t 0 d 0 0 0 0 0
    ⟨le_rfl, le_rfl, le_rfl, le_rfl, Nat.zero_le _, hb, Nat.zero_le _,
      Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, le_rfl, Or.inr rfl⟩ (by simpa using half.ge)
  simp [cost] at h₁ h₂
  by_contra! h
  linarith only [h₁, h₂, threshold h, Nat.mul_le_mul_left d
    (show 2*(x+y+z+t+d) ≤ n by omega)]

private lemma mixed {n Q x y z t a b c e f k o : ℕ}
    (demand : Demand n x y z t a b c e f k o)
    (ce : e ≤ c) (kf : k ≤ f)
    (sz : a+c+f+o+k+Q=n/2) (room : n/2+Q ≤ x+y+z+t+b+e) :
    n^2 + 50*min e Q*(f+o) < 50*(c*Q+f*(min e k)+(f+o)*Q) := by
  have enough : Q ≤ min e Q+y+t := by
    by_contra! h
    have hh := demand x 0 z 0 0 b 0 0 0 0 0
      ⟨le_rfl, Nat.zero_le _, le_rfl, Nat.zero_le _, Nat.zero_le _, le_rfl, Nat.zero_le _,
        Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, le_rfl, Or.inr rfl⟩ (by omega)
    simp [cost] at hh
  obtain ⟨Y,T,hy,ht,hyt⟩ := splitCell (show Q-min e Q ≤ y+t by omega)
  have h : Y+T+min e Q = Q := by omega
  have hh := demand 0 Y 0 T a 0 c (min e Q) f k o
    ⟨Nat.zero_le _, hy, Nat.zero_le _, ht, le_rfl, Nat.zero_le _, le_rfl,
      min_le_left _ _, le_rfl, le_rfl, le_rfl, kf, Or.inl rfl⟩ (by omega)
  simp [cost] at hh
  linarith only [hh, Nat.mul_le_mul_right T ((min_le_left e Q).trans ce),
    congrArg (fun u => (c+f+o)*u) h]

private lemma no_small {n a c e f k o Q : ℕ}
    (fit : 2*(a+c+f+o+k+Q) ≤ n)
    (ca : n^2 < 50*(a*Q+f*k))
    (cb : n^2+50*min e Q*(f+o) < 50*(c*Q+f*k+(f+o)*Q))
    (r : f+o ≤ Q) (jk : k ≤ min e Q) : n < 10*Q := by
  by_contra! h
  linarith only [ca, cb, threshold h, Nat.mul_le_mul_left Q fit,
    Nat.mul_le_mul_right (f+o) jk, Nat.mul_le_mul_left k r, Nat.zero_le (o*k)]

private lemma alternatives {n a c e f k o Q q : ℕ}
    (fit : 2*(a+c+f+o+k+Q) ≤ n)
    (ca : n^2 < 50*(a*Q+f*k))
    (cb : n^2+50*min e Q*(f+o) < 50*(c*Q+f*k+(f+o)*Q))
    (r : f+o ≤ Q) (Qk : 2*k ≤ Q) (bottom : n < 10*Q)
    (hn : 0 < n) (qQ : Q ≤ q) :
    (e ≤ q ∧ n^2+50*e*q < 50*(c+k+q)*q) ∨
    (q ≤ e ∧ n^2 < 50*(c+k)*q ∧ 10*k+3*n ≤ 30*q) := by
  have cc := Nat.mul_le_mul_left c qQ
  have fk := Nat.mul_le_mul_right k (show f ≤ q by omega)
  rcases le_total e q with h | h
  · left
    refine ⟨h, ?_⟩
    have rect : (f+o)*Q+e*q ≤ (f+o)*min e Q+q*q := by
      by_cases le : e ≤ Q
      · rw [min_eq_left le]
        have rq : f+o ≤ q := r.trans qQ
        zify at rq h qQ ⊢
        linarith only [mul_nonneg (sub_nonneg.mpr rq) (sub_nonneg.mpr h),
          mul_le_mul_of_nonneg_left qQ (show 0 ≤ (f:ℤ)+o by positivity)]
      · rw [min_eq_right (show Q ≤ e by omega)]
        linarith only [Nat.mul_le_mul_right q h]
    linarith only [cb, cc, fk, rect]
  · rw [min_eq_right (qQ.trans h)] at cb
    right
    refine ⟨h, by linarith only [cb, cc, fk], ?_⟩
    have ub : 2*n^2+50*Q*k+50*Q^2 < 25*n*Q := by
      linarith only [ca, cb, Nat.mul_le_mul_left Q fit,
        Nat.mul_le_mul_right (f+o) Qk, Nat.zero_le (o*k)]
    apply le_of_mul_le_mul_left _ hn
    have sq : 20*n*Q ≤ n^2+100*Q^2 := by
      zify
      linarith only [sq_nonneg ((n:ℤ)-10*Q)]
    linarith only [sq, ub, Nat.mul_le_mul_right k bottom.le, Nat.mul_le_mul_left n qQ]

set_option maxHeartbeats 1500000 in
private lemma outside {n d q x y z t a b c e f k o : ℕ}
    (demand : Demand n x y z t a b c e f k o)
    (half : x+y+z+t+d = n/2)
    (ab : b ≤ a) (eb : e ≤ b) (ce : e ≤ c) (ed : e ≤ d)
    (rel : b+e=q+d) (hn : 0 < n) (nq : n < 10*q) (nd : n < 10*d) (kq : 2*k ≤ q)
    (alt : (e ≤ q ∧ n^2+50*e*q < 50*(c+k+q)*q) ∨
      (q ≤ e ∧ n^2 < 50*(c+k)*q ∧ 10*k+3*n ≤ 30*q)) : False := by
  have xx : Test n d x y z b c := by
    intro J X Y Z cj hx hy hz size
    have hh := demand X Y Z t b 0 J 0 0 0 0
      ⟨hx,hy,hz,le_rfl,ab,Nat.zero_le _,cj,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,
        Nat.zero_le _,le_rfl, Or.inr rfl⟩ (by clear * - half size; omega)
    simpa [cost] using hh
  have zz : Test n d z t x b e := by
    intro J X Y Z cj hx hy hz size
    have hh := demand Z y X Y b 0 0 J 0 0 0
      ⟨hz,le_rfl,hx,hy,ab,Nat.zero_le _,Nat.zero_le _,cj,Nat.zero_le _,Nat.zero_le _,
        Nat.zero_le _,le_rfl, Or.inr rfl⟩ (by clear * - half size; omega)
    simpa [cost, add_comm, add_left_comm, add_assoc] using hh
  have yy : Test n d y x t b c := by
    intro J X Y Z cj hx hy hz size
    have hh := demand Y X z Z 0 b J 0 0 0 0
      ⟨hy,hx,le_rfl,hz,Nat.zero_le _,le_rfl,cj,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,
        Nat.zero_le _,le_rfl, Or.inr rfl⟩ (by clear * - half size; omega)
    simpa [cost, add_comm, add_left_comm, add_assoc] using hh
  have tt : Test n d t z y b e := by
    intro J X Y Z cj hx hy hz size
    have hh := demand x Z Y X 0 b 0 J 0 0 0
      ⟨le_rfl,hz,hy,hx,Nat.zero_le _,le_rfl,Nat.zero_le _,cj,Nat.zero_le _,Nat.zero_le _,
        Nat.zero_le _,le_rfl, Or.inr rfl⟩ (by clear * - half size; omega)
    simpa [cost, add_comm, add_left_comm, add_assoc] using hh
  have flipped : y+x+t+z+d = n/2 := by clear * - half; omega
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (row_size xx zz eb ce rel half)
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le (row_size yy tt eb ce rel flipped)
  rcases le_total u v with h | h
  · exact lighter xx zz yy tt eb ce ed rel half hu hv h hn nq nd kq alt
  · exact lighter yy tt xx zz eb ce ed rel flipped hv hu h hn nq nd kq alt

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 8192 in
private lemma innerCase (n x y z t a b c e f k o : ℕ)
    (tot : x+y+z+t+a+b+c+e+f+k+o = n)
    (ab : b ≤ a) (ce : e ≤ c) (kf : k ≤ f) (eb : e ≤ b) (alpha : 5*(x+y+z+t) ≤ 2*n)
    (wall : 2*(x+y+z+t+e) ≤ n)
    (demand : Demand n x y z t a b c e f k o) : False := by
  let d := n/2-(x+y+z+t)
  have half : x+y+z+t+d = n/2 := by unfold d; omega
  let D := n - n/2 - (x+y+z+t)
  have eqD : x+y+z+t+D+n/2 = n := by unfold D; omega
  have ed : e ≤ d := by omega
  have dD : d ≤ D := by omega
  have deficit : a+c+f+o < n/2 := by
    by_contra! h
    have hh := demand 0 0 0 0 a 0 c 0 f 0 o
      ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, le_rfl, Nat.zero_le _,
        le_rfl, Nat.zero_le _, le_rfl, Nat.zero_le _, le_rfl, Nat.zero_le _, Or.inl rfl⟩ (by simpa using h)
    simp [cost] at hh
  let p := n/2-(a+c+f+o)
  have ep : a+c+f+o+p = n/2 := by unfold p; omega
  have sp : p+D = b+e+k := by omega
  have inner (i j l : ℕ) (ib : i ≤ b) (je : j ≤ e) (lk : l ≤ k) (sz : p ≤ i+j+l) :
      n^2 < 50*(a*i+c*j+f*l) := by
    have h := demand 0 0 0 0 a i c j f l o
      ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, le_rfl, ib, le_rfl,
        je, le_rfl, lk, le_rfl, lk.trans kf, Or.inl rfl⟩ (by clear * - ep sz; omega)
    simp [cost] at h
    exact lt_of_lt_of_le h (by gcongr; exact min_le_right _ _)
  have hd : d ≤ b → n < 10*d := large demand half ab
  have sm (h : 10*D ≤ n) : b < d := by
    by_contra! hb
    have hh := hd hb
    omega
  have pn : 5*p ≤ n := by omega
  -- Unlike the three-pair case, the total k of the remaining minorities
  -- may exceed the second largest minority e. Each large-side vertex
  -- still has at most e neighbors on the small side of the tail.
  by_cases ke : k ≤ e
  case neg =>
    by_cases pk : p ≤ 3*e
    · exact triples eb le_rfl pk pn (by omega) (fun i j l hi hj hl =>
        inner i j l hi hj (by omega))
    by_cases full : p ≤ k+e
    · have hh := demand 0 0 0 0 a 0 c e f k o (by omega) (by omega)
      simp [cost, min_eq_left (show e ≤ k by omega)] at hh
      have h₀ : 10*p ≤ 3*n := by omega
      have sub : 25*n*p ≤ 3*n^2+50*p^2 := by
        zify at h₀ pn ⊢
        linarith only [mul_nonneg (sub_nonneg.mpr h₀) (sub_nonneg.mpr pn)]
      linarith only [sub, hh, Nat.mul_le_mul_left (c+f) (show 3*e ≤ p by omega),
        Nat.mul_le_mul_left p (show 2*(c+f+p) ≤ n by omega)]
    let Q := p-k
    have eq : Q+k = p := by unfold Q; omega
    have nd := hd (by omega)
    have cb := mixed (Q := Q) demand ce kf (by omega) (by omega)
    rw [min_eq_left (show e ≤ k by omega), min_eq_left (show e ≤ Q by omega)] at cb
    have z₀ := product_bound (n := n) (a := Q) (b := c+f+o) (by omega)
    linarith only [cb, z₀, Nat.zero_le (e*o)]
  by_cases pk : p ≤ 3*k
  · exact triples (ke.trans eb) ke pk pn (by omega) inner
  let Q := p-k
  have eq : Q+k = p := by unfold Q; omega
  have Qk : 2*k ≤ Q := by omega
  have sz : a+c+f+o+k+Q=n/2 := by omega
  have fit : 2*(a+c+f+o+k+Q) ≤ n := by omega
  have ca : n^2 < 50*(a*Q+f*k) := by
    simpa using inner Q 0 k (by omega) (Nat.zero_le _) le_rfl (by omega)
  have low (qe : Q ≤ e) (hbr : 10*Q ≤ n ∨ (Q ≤ f+o ∧ 5*(Q+k) ≤ n)) : False := by
    have h₂ := inner 0 Q k (Nat.zero_le _) qe le_rfl (by omega)
    simp only [mul_zero, zero_add] at h₂
    exact doubles Qk (by omega) hbr ca h₂
  by_cases small : 10*D ≤ n
  · have hb := sm small
    exact low (by omega) (.inl (by omega))
  have cb := mixed (Q := Q) demand ce kf sz (by omega)
  rw [min_eq_right ke] at cb
  by_cases r : Q ≤ f+o
  · by_cases qe : Q ≤ e
    · exact low qe (.inr ⟨r, by omega⟩)
    rw [min_eq_left (show e ≤ Q by omega)] at cb
    obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le ce
    have z₀ := product_bound (n := n) (a := Q) (b := f+o+k+v) (by omega)
    have cross : e*Q+k*(f+o) ≤ e*(f+o)+k*Q := by
      zify at ke r ⊢
      linarith only [mul_nonneg (sub_nonneg.mpr r) (sub_nonneg.mpr ke)]
    linarith only [cb, z₀, cross, Nat.zero_le (o*k), congrArg (fun s => s*Q) hv]
  have rq : f+o ≤ Q := by omega
  have bottom := no_small fit ca cb rq (le_min ke (by omega))
  -- The outer construction removes q vertices. At odd n this is one
  -- more than Q, because the construction starts on the opposite side.
  let q := b+e-d
  have rel : b+e=q+d := by unfold q; omega
  have nd : n < 10*d := by
    by_cases h : d ≤ b
    · exact hd h
    · omega
  have qQ : Q ≤ q := by omega
  have hn : 0 < n := by omega
  have alt := alternatives fit ca cb rq Qk bottom hn qQ
  exact outside demand half ab eb ce ed rel hn (by omega) nd (by omega) alt

-- x touches both chosen directions, y only the first, z only the second,
-- t neither. The two chosen directions do not meet each other.
private def Obstruction (n d x y z t a b : ℕ) : Prop :=
  ∀ i j X Y Z T : ℕ, i ≤ a → j ≤ b → X ≤ x → Y ≤ y → Z ≤ z → T ≤ t →
    x+y+z+t+d ≤ i+j+X+Y+Z+T → n^2 < 50 * (i*(X+Y)+j*(X+Z))

private lemma squares (a b : ℕ) : 2*a*b ≤ a^2+b^2 := by
  zify
  nlinarith [sq_nonneg ((a : ℤ) - b)]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma cell {n d x y z t a b : ℕ}
    (h : Obstruction n d x y z t a b) (ha : d ≤ a) (hb : d ≤ b)
    (hs : 2*(x+y+z+t+d) ≤ n) (hd : n < 10*d) (lower : 2*d ≤ x+y+z+t)
    (order : x ≤ t ∨ x < d) : 10*t < n := by
  by_cases hx : d ≤ x
  · have hxt : x ≤ t := by omega
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hx
    have hc := h d d r y z t ha hb (by omega) le_rfl le_rfl le_rfl (by omega)
    have h₀ : 2*(2*r+y+z+3*d) ≤ n := by omega
    have h₁ := Nat.mul_le_mul_left d h₀
    -- (10d-n)(15d-n) is nonnegative.
    have cross : 25*n*d ≤ 150*d^2+n^2 := by
      obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le (show n ≤ 10*d by omega)
      obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le (show n ≤ 15*d by omega)
      nlinarith only [Nat.zero_le (u*v), congrArg (fun k => k*v) hu,
        congrArg (fun k => k*n) hv, congrArg (fun k => k*d) hv]
    nlinarith only [hc, h₁, cross]
  · let T := min t (x+y+z+t-d)
    let Y := min y (x+y+z+t-d-T)
    let Z := x+y+z+t-d-T-Y
    have hc := h d d 0 Y Z T ha hb (Nat.zero_le _)
      (by unfold Y; omega) (by unfold Z Y T; omega) (by unfold T; omega)
      (by unfold Z Y T; omega)
    have hyz : 0 < Y+Z := by
      by_contra! h₀
      have hY : Y = 0 := by omega
      have hZ : Z = 0 := by omega
      simp [hY, hZ] at hc
    have hh : 2*(Y+Z+2*d+t) ≤ n := by dsimp only [Z, Y, T] at hyz ⊢; omega
    by_contra! ht
    nlinarith only [hc, Nat.mul_le_mul_left d hh,
      Nat.mul_le_mul_left d ht, squares n (10*d)]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma charge {n d x y z t a b : ℕ}
    (h : Obstruction n d x y z t a b) (ha : d ≤ a) (hb : d ≤ b)
    (hx : 10*x < n) (hy : 10*y < n) (hz : 10*z < n)
    (hd : n < 10*d) (upper : 6*d ≤ n) :
    n^2 + 50*a^2 + 10*n*d < 50*d*(x+y+z) + 10*n*a := by
  have ha' : a < x+y := by
    by_contra! hc
    have ht := h (x+y) d 0 0 z t hc hb (Nat.zero_le _) (Nat.zero_le _)
      le_rfl le_rfl (by omega)
    nlinarith only [ht, Nat.mul_le_mul upper (show 10*z ≤ n by omega)]
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le ha'.le
  have he := h a d 0 r z t le_rfl hb (Nat.zero_le _) (by omega) le_rfl le_rfl (by omega)
  obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le ha
  have hxy : 5*(x+y) ≤ n := by omega
  nlinarith only [he, Nat.mul_le_mul_left w hxy, congrArg (fun k => k*a) hr,
    congrArg (fun k => k*(x+y)) hw, congrArg (fun k => k*n) hw]


-- The two complementary candidates delete d vertices in one of the
-- first two inner pairs. Use the larger of the two pair sums.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma algebra (n d s a b c e f k o : ℚ)
    (hn : 0 ≤ n) (hs : 0 ≤ s) (hd : n < 10*d)
    (fa : 0 ≤ f) (ka : 0 ≤ k) (oa : 0 ≤ o)
    (tot : s+a+b+c+e+f+k+o = n) (sl : 2*(s+d) ≤ n)
    (ab : b ≤ a) (ce : e ≤ c) (db : d ≤ b) (de : d ≤ e)
    (agg : 4*n^2+50*(a^2+b^2+c^2+e^2)+40*n*d < 150*d*s+10*n*(a+b+c+e))
    (h₁ : n^2+50*a*d < 50*(a*b+c*e+f*k))
    (h₂ : n^2+50*c*d < 50*(a*b+c*e+f*k)) : False := by
  let D := 10*d-n
  let M := a+b+c+e-4*d
  let L := n-2*(s+d)
  have dp : 0 ≤ D := by unfold D; linarith
  have mp : 0 ≤ M := by unfold M; linarith
  have lp : 0 ≤ L := by unfold L; linarith
  have ll : L ≤ n := by unfold L; linarith
  have sum4 : (a+b+c+e)^2 ≤ 4*(a^2+b^2+c^2+e^2) := by
    linarith only [sq_nonneg (a-b), sq_nonneg (c-e), sq_nonneg (a+b-c-e)]
  have pow : 100*M^2+80*D*M+28*D^2+60*n*L+60*D*L < 4*n*D := by
    unfold M D L
    linarith only [agg, sum4]
  have bd : 7*D ≤ n := by
    by_contra! h
    linarith only [pow, mul_nonneg dp (sub_nonneg.mpr h.le), sq_nonneg M,
      mul_nonneg dp mp, mul_nonneg hn lp, mul_nonneg dp lp]
  have bm : 25*M ≤ n := by
    by_contra! h
    linarith only [pow, sq_nonneg (n-14*D), mul_nonneg dp mp,
      mul_nonneg hn lp, mul_nonneg dp lp, sq_nonneg n,
      mul_nonneg (sub_nonneg.mpr h.le) (show 0 ≤ 25*M+n by linarith)]
  have pair : 4*f*k ≤ (f+k+o)^2 := by
    linarith only [sq_nonneg (f-k), mul_nonneg oa (show 0 ≤ 2*f+2*k+o by linarith)]
  have upper : n^2*8 < 50*((4*d+M)*(2*d+M)+2*(f+k+o)^2) := by
    unfold M at bm ⊢
    rcases le_total (c+e) (a+b) with h | h
    · have hp : 0 ≤ 2*d-(a+b-(c+e)) := by linarith
      linarith only [h₁, pair, sq_nonneg (a-b), sq_nonneg (c-e),
        mul_nonneg (sub_nonneg.mpr h) hp,
        mul_nonneg (show 0 ≤ d by linarith) (sub_nonneg.mpr ab)]
    · have hp : 0 ≤ 2*d-(c+e-(a+b)) := by linarith
      linarith only [h₂, pair, sq_nonneg (a-b), sq_nonneg (c-e),
        mul_nonneg (sub_nonneg.mpr h) hp,
        mul_nonneg (show 0 ≤ d by linarith) (sub_nonneg.mpr ce)]
  have fk : f+k+o = n/5-3*D/10-M+L/2 := by unfold M D L; linarith
  have dd : d = (D+n)/10 := by unfold D; ring
  rw [fk, dd] at upper
  linarith only [upper, pow, mul_nonneg mp (sub_nonneg.mpr bm),
    mul_nonneg mp (sub_nonneg.mpr bd), mul_nonneg lp (sub_nonneg.mpr ll),
    sq_nonneg D, mul_nonneg hn dp, mul_nonneg hn mp, mul_nonneg hn lp,
    mul_nonneg dp lp, mul_nonneg mp lp]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma outerCase (n d x y z t a b c e f k o : ℕ)
    (tot : x+y+z+t+a+b+c+e+f+k+o = n) (half : x+y+z+t+d = n/2)
    (wall : n ≤ 2*(x+y+z+t+e))
    (ab : b ≤ a) (ce : e ≤ c) (eb : e ≤ b) (de : d ≤ e)
    (h₁ : Obstruction n d x z y t a c)
    (h₂ : Obstruction n d y x t z c b)
    (h₃ : Obstruction n d t y z x b e)
    (h₄ : Obstruction n d z t x y e a)
    (core₁ : n^2 < 50*(a*(b-d)+c*e+f*k))
    (core₂ : n^2 < 50*(a*b+c*(e-d)+f*k)) : False := by
  have da : d ≤ a := by omega
  have db : d ≤ b := by omega
  have dc : d ≤ c := by omega
  have lower : 2*d ≤ x+y+z+t := by omega
  have upper : 6*d ≤ n := by omega
  have sl : 2*(x+y+z+t+d) ≤ n := by omega
  have hd : n < 10*d := by
    by_contra! hk
    have hu := h₁ d 0 x z y t da (Nat.zero_le _) le_rfl le_rfl le_rfl le_rfl (by omega)
    have hv := h₃ d 0 t y z x db (Nat.zero_le _) le_rfl le_rfl le_rfl le_rfl (by omega)
    have cross : 25*n*d ≤ 2*n^2+50*d^2 := by
      zify at hk ⊢
      linarith only [mul_nonneg (sub_nonneg.mpr hk)
        (show 0 ≤ 2*(n : ℤ)-5*d by linarith)]
    linarith only [hu, hv, cross, Nat.mul_le_mul_left d sl]
  have hxt : 10*x < n ∧ 10*t < n := by
    rcases le_total x t with h | h
    · have ht := cell h₁ da dc (by omega) hd (by omega) (.inl h)
      omega
    · have hx := cell h₃ db de (by omega) hd (by omega) (.inl h)
      omega
  have hyz : 10*y < n ∧ 10*z < n := by
    rcases le_total y z with h | h
    · have hz := cell h₂ dc db (by omega) hd (by omega) (.inl h)
      omega
    · have hy := cell h₄ de da (by omega) hd (by omega) (.inl h)
      omega
  have agg : 4*n^2+50*(a^2+b^2+c^2+e^2)+40*n*d <
      150*d*(x+y+z+t)+10*n*(a+b+c+e) := by
    linarith only [charge h₁ da dc hxt.1 hyz.2 hyz.1 hd upper,
      charge h₂ dc db hyz.1 hxt.1 hxt.2 hd upper,
      charge h₃ db de hxt.2 hyz.1 hyz.2 hd upper,
      charge h₄ de da hyz.2 hxt.2 hxt.1 hd upper]
  have hc : n^2+50*a*d < 50*(a*b+c*e+f*k) := by
    have he : a*b = a*(b-d)+a*d := by rw [← mul_add, Nat.sub_add_cancel db]
    linarith only [he, core₁]
  have he : n^2+50*c*d < 50*(a*b+c*e+f*k) := by
    have hm : c*e = c*(e-d)+c*d := by rw [← mul_add, Nat.sub_add_cancel de]
    linarith only [hm, core₂]
  exact algebra n d (x+y+z+t) a b c e f k o
    (by positivity) (by positivity) (by exact_mod_cast hd)
    (by positivity) (by positivity) (by positivity)
    (by exact_mod_cast tot) (by exact_mod_cast sl) (by exact_mod_cast ab)
    (by exact_mod_cast ce) (by exact_mod_cast db) (by exact_mod_cast de)
    (by exact_mod_cast agg) (by exact_mod_cast hc) (by exact_mod_cast he)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private lemma countAll (n x y z t a b c e f k o : ℕ)
    (tot : x+y+z+t+a+b+c+e+f+k+o = n)
    (ab : b ≤ a) (ce : e ≤ c) (kf : k ≤ f) (eb : e ≤ b) (alpha : 5*(x+y+z+t) ≤ 2*n)
    (demand : Demand n x y z t a b c e f k o) : False := by
  rcases le_total (2*(x+y+z+t+e)) n with wall | wall
  · exact innerCase n x y z t a b c e f k o tot ab ce kf eb alpha wall demand
  let d := n/2 - (x+y+z+t)
  have half : x+y+z+t+d = n/2 := by unfold d; omega
  have de : d ≤ e := by omega
  refine outerCase n d x y z t a b c e f k o tot half wall ab ce eb de ?_ ?_ ?_ ?_ ?_ ?_
  · intro i j X Y Z T hi hj hX hY hZ hT hcard
    have hh := demand X Z Y T i 0 j 0 0 0 0 (by omega) (by omega)
    simpa [cost] using hh
  · intro i j X Y Z T hi hj hX hY hZ hT hcard
    have hh := demand Y X T Z 0 j i 0 0 0 0 (by omega) (by omega)
    simpa [cost, add_comm, add_left_comm, add_assoc] using hh
  · intro i j X Y Z T hi hj hX hY hZ hT hcard
    have hh := demand T Y Z X 0 i 0 j 0 0 0 (by omega) (by omega)
    simpa [cost, add_comm, add_left_comm, add_assoc] using hh
  · intro i j X Y Z T hi hj hX hY hZ hT hcard
    have hh := demand Z T X Y j 0 0 i 0 0 0 (by omega) (by omega)
    simpa [cost, add_comm, add_left_comm, add_assoc] using hh
  · have hh := demand 0 0 0 0 a (b-d) c e f k o (by omega) (by omega)
    simp [cost] at hh
    exact lt_of_lt_of_le hh (by gcongr; exact min_le_right _ _)
  · have hh := demand 0 0 0 0 a b c (e-d) f k o (by omega) (by omega)
    simp [cost] at hh
    exact lt_of_lt_of_le hh (by gcongr; exact min_le_right _ _)

end ErdosPairedMerged31

open ErdosPairedMerged31 Finset SimpleGraph

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
theorem ErdosPairedMerged31.solve : ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (k : ℕ) (f : V → Label k), (∀v w,G.Adj v w→touch (f v) (f w))→∃T:Finset V,T.card=Fintype.card V/2∧50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := by
  classical
  intro V _ G k f hf
  have adj : ∀ v w, G.Adj v w → touch (f v) (f w) := hf
  obtain ⟨p, hp⟩ := makeTags G f adj
  by_contra bad
  have tot : cnt p 0 + cnt p 1 + cnt p 2 + cnt p 3 + cnt p 4 + cnt p 5 +
      cnt p 6 + cnt p 7 + cnt p 8 + cnt p 9 + cnt p 10 = Fintype.card V := by
    have h : ∑ i, cnt p i = Fintype.card V := by
      unfold cnt
      rw [sum_card_fiberwise_eq_card_filter]
      simp
    simpa [Fin.sum_univ_succ, add_assoc] using h
  obtain ⟨ab, ce, kf, eb⟩ := hp.2.2.2
  exact countAll _ _ _ _ _ _ _ _ _ _ _ _ tot ab ce kf eb
    (outerBound G f adj p hp bad) (boxes G p hp bad)


/-! An intrinsic characterization of preimages of arbitrary-rank paired shores.
Odd cycles need to meet one stable set at least twice, not just once.
The proof chooses a possibly different bicolouring upon restoring each vertex.
These choices can be made consistently as *coordinates*, not as a global recolouring. -/
namespace StableOddCutJan2
open Finset SimpleGraph
open scoped Classical
private abbrev Board (k:ℕ) := Option (Fin k×Bool) ⊕ (Fin k→Bool)
private def edge {k:ℕ} : Board k→Board k→Prop
 | .inl none,.inr _ => True
 | .inr _,.inl none => True
 | .inl (some (i,b)),.inl (some (j,c)) => i=j ∧ b≠c
 | .inl (some (i,b)),.inr f => b=f i
 | .inr f,.inl (some (i,b)) => f i=b
 | _,_ => False
private def BoardMap {V:Type} (G:SimpleGraph V) : Prop :=
 ∃(k:ℕ)(f:V→Board k),∀u v,G.Adj u v → edge (f u) (f v)
private def Restore {V:Type} (G:SimpleGraph V) (A:Set V) : Prop :=
 G.IsIndepSet A ∧ (G.induce Aᶜ).Colorable 2 ∧ ∀a∈A,(G.induce (insert a Aᶜ)).Colorable 2
private def uPred {V:Type}(G:SimpleGraph V)(A:Set V)(s:V→Bool):Prop:=∀u∉A,∀v∉A,G.Adj u v → s u≠s v
private theorem sameBit : ∀u v x y:Bool, u≠v → x≠y → decide (u=x)=decide (v=y) :=by decide
private theorem d0 : ∀u v:Fin 2, u≠v → decide (u=0)≠decide (v=0) :=by decide
private theorem d1 : ∀u v z:Fin 2, u≠v → decide (u≠z)≠decide (v≠z) :=by decide
/-- Coordinate normalisation of a family of compatible edge separators. -/
theorem board_of_cuts {V:Type}[Fintype V](G:SimpleGraph V)(A:Set V)(ind:G.IsIndepSet A)
 (ref:V→Bool)(flip:∀u∉A,∀v∉A,G.Adj u v → ref u≠ref v)
 (sig:A→V→Bool)(alt:∀a,uPred G A (sig a))
 (hit:∀a:A,∀v∉A,G.Adj (a:V) v → sig a v=true): BoardMap G :=by
 classical
 let I:=A→Bool
 let e:=Fintype.equivFin I
 let form (v:V):I:=fun a=>decide (sig a v=ref v)
 let f:V→Board (Fintype.card I):=fun v=>if h:v∈A then .inr (fun j=>e.symm j ⟨v,h⟩) else .inl (some (e (form v),ref v))
 refine ⟨_,f,?_⟩
 intro u v uv
 by_cases hu:u∈A
 · by_cases hv:v∈A
   · exact False.elim ((ind hu hv uv.ne) uv)
   · simp only[f,dif_pos hu,dif_neg hv,edge,Equiv.symm_apply_apply]
     change decide (sig ⟨u,hu⟩ v=ref v)=ref v
     rw[hit _ _ hv uv];cases ref v <;> decide
 · by_cases hv:v∈A
   · simp only[f,dif_neg hu,dif_pos hv,edge,Equiv.symm_apply_apply]
     change ref u=decide (sig ⟨v,hv⟩ u=ref u)
     rw[hit _ _ hu uv.symm];cases ref u <;> decide
   · simp only[f,dif_neg hu,dif_neg hv,edge]
     refine ⟨congrArg e ?_,flip _ hu _ hv uv⟩
     funext a
     exact sameBit _ _ _ _ (alt a u hu v hv uv) (flip _ hu _ hv uv)
/-- The outside two-colouring need not agree with the colours after a vertex is restored. -/
theorem ofRestore {V:Type}[Fintype V](G:SimpleGraph V)(A:Set V)(hyp:Restore G A):BoardMap G:=by
 classical
 obtain ⟨ind,⟨c⟩,cols⟩:=hyp
 let ref (v:V):Bool:=if h:v∉A then decide (c ⟨v,h⟩=0) else false
 have flip (u)(hu:u∉A)(v)(hv:v∉A)(uv:G.Adj u v):ref u≠ref v:=by
  simp only [ref,dif_pos hu,dif_pos hv]
  have no:=c.valid (show (G.induce Aᶜ).Adj ⟨u,hu⟩ ⟨v,hv⟩ from uv)
  exact d0 _ _ no
 let col (a:A):=Classical.choice (cols a a.property)
 let sig (a:A)(v:V):Bool:= if hv:v∈insert (a:V) Aᶜ then
   decide (col a ⟨v,hv⟩≠col a ⟨a,Set.mem_insert _ _⟩) else false
 apply board_of_cuts G A ind ref flip sig
 · intro a u hu v hv uv
   have iu:u∈insert (a:V) Aᶜ:=Set.mem_insert_of_mem _ hu
   have iv:v∈insert (a:V) Aᶜ:=Set.mem_insert_of_mem _ hv
   simp only[sig,dif_pos iu,dif_pos iv]
   have no:col a ⟨u,iu⟩≠col a ⟨v,iv⟩:=(col a).valid uv
   exact d1 _ _ _ no
 · intro a v hv uv
   have iv:v∈insert (a:V) Aᶜ:=Set.mem_insert_of_mem _ hv
   simp only[sig,dif_pos iv,decide_eq_true_eq]
   exact ((col a).valid (show (G.induce (insert (a:V) Aᶜ)).Adj ⟨(a:V),Set.mem_insert _ _⟩ ⟨v,iv⟩ from uv)).symm
end StableOddCutJan2
namespace StableOddCutJan2
open Finset SimpleGraph
open scoped Classical
private def bitInk : Bool → Fin 2 | false=>0 | true=>1
private theorem injInk:Function.Injective bitInk:=by decide
private def paint {k:ℕ}(w:Fin k→Bool):Board k→Bool
 | .inl none=>true | .inl (some (i,b))=>decide (b=w i) | .inr _=>false
private theorem oppositeEqual : ∀u v x:Bool,u≠v → decide (u=x)≠decide (v=x):=by decide
private theorem paintEdge {k:ℕ}(w:Fin k→Bool)(x y:Board k)(h:edge x y)
 (hx:∀t,x=Sum.inr t → t=w)(hy:∀t,y=Sum.inr t → t=w):paint w x≠paint w y:=by
 rcases x with (_|⟨i,b⟩)|p <;> rcases y with (_|⟨j,c⟩)|q <;> simp only[edge,paint] at h ⊢ <;> try contradiction
 · decide
 · obtain ⟨rfl,d⟩:=h;exact oppositeEqual _ _ _ d
 · have eq:=hy q rfl;subst q;simp[h]
 · decide
 · have eq:=hx p rfl;subst p;simp[h]
private theorem colorRegion {V:Type}{k:ℕ}(G:SimpleGraph V)(f:V→Board k)(adm:∀u v,G.Adj u v → edge (f u) (f v))
 (B:Set V)(w:Fin k→Bool)(words:∀v∈B,∀t,f v=Sum.inr t → t=w):(G.induce B).Colorable 2:=by
 refine ⟨Coloring.mk (fun v=>bitInk (paint w (f v))) ?_⟩
 intro u v uv eq
 exact paintEdge w (f u) (f v) (adm u v uv) (words u u.property) (words v v.property) (injInk eq)
theorem restore_of_board {V:Type}(G:SimpleGraph V)(hyp:BoardMap G):∃A:Set V,Restore G A:=by
 classical
 obtain ⟨k,f,hf⟩:=hyp
 let A:Set V:={u|∃w,f u=Sum.inr w}
 refine ⟨A,?_,?_,?_⟩
 · intro u hu v hv _ uv
   obtain ⟨w,uw⟩:=hu;obtain ⟨t,vt⟩:=hv
   have h:=hf u v uv;rw[uw,vt]at h;exact h
 · apply colorRegion G f hf Aᶜ (fun _=>false)
   intro v nv t hv;exact (nv ⟨t,hv⟩).elim
 · intro a ha;obtain ⟨w,hw⟩:=ha
   apply colorRegion G f hf (insert a Aᶜ) w
   intro v iv t hv;rcases Set.mem_insert_iff.mp iv with rfl|outside
   · exact Sum.inr.inj (hv.symm.trans hw)
   · exact (outside ⟨t,hv⟩).elim
theorem board_iff_restore {V:Type}[Fintype V](G:SimpleGraph V):
 BoardMap G ↔ ∃A:Set V,Restore G A:= ⟨restore_of_board G,fun ⟨A,h⟩=>ofRestore G A h⟩
/-- Each odd closed walk must use two distinct members of the stable set. -/
theorem board_of_odd_walks {V:Type}[Fintype V](G:SimpleGraph V)(A:Set V)
 (ind:G.IsIndepSet A)
 (h:∀B:Set V,(A∩B).ncard≤1 → ∀v,∀w:(G.induce B).Walk v v,Even w.length):
 BoardMap G:=by
 apply ofRestore G A
 refine ⟨ind,two_colorable_iff_forall_loop_even.mpr (h Aᶜ ?_),?_⟩
 · simp
 · intro a _
   apply two_colorable_iff_forall_loop_even.mpr;apply h
   have sub:A∩insert a Aᶜ⊆({a}:Set V):=by
    intro u hu;rcases Set.mem_insert_iff.mp hu.2 with eq|no
    · exact eq
    · exact False.elim (no hu.1)
   have b:=Set.ncard_le_ncard sub;simpa using b
end StableOddCutJan2
namespace StableOddCutJan2
open Finset SimpleGraph
open scoped Classical
noncomputable section
/-- Degree sum within the stable set on the endpoints of every outside edge.
This is only required edgewise, not pointwise for all outside vertices. -/
theorem board_of_neighbor_sum {V:Type}[Fintype V](G:SimpleGraph V)(tri:G.CliqueFree 3)
 (A:Finset V)(non:A.Nonempty)(ind:G.IsIndepSet (A:Set V))
 (sum:∀u∉A,∀v∉A,G.Adj u v → A.card≤ (A.filter (G.Adj u)).card+(A.filter (G.Adj v)).card):BoardMap G:=by
 classical
 obtain ⟨a0,ha0⟩:=non
 let sig (a:(A:Set V))(v:V):Bool:= decide (G.Adj v (a:V))
 have alt (a:(A:Set V))(u)(nu:u∉A)(v)(nv:v∉A)(uv:G.Adj u v):sig a u≠sig a v:=by
  let L:=A.filter (G.Adj u)
  let R:=A.filter (G.Adj v)
  have dis:Disjoint L R:=by
   apply Finset.disjoint_left.mpr
   intro x hx hy
   exact tri {u,v,x} (is3Clique_triple_iff.mpr ⟨uv,(Finset.mem_filter.mp hx).2,(Finset.mem_filter.mp hy).2⟩)
  have sub:L∪R⊆A:=Finset.union_subset (Finset.filter_subset _ A) (Finset.filter_subset _ A)
  have eq:L∪R=A:=Finset.eq_of_subset_of_card_le sub (by rw[Finset.card_union_of_disjoint dis];exact sum u nu v nv uv)
  have has:(a:V)∈L∪R:=eq.symm▸a.property
  have notBoth:¬(G.Adj u (a:V) ∧ G.Adj v (a:V)):=fun p=>tri {u,v,(a:V)} (is3Clique_triple_iff.mpr ⟨uv,p.1,p.2⟩)
  rcases Finset.mem_union.mp has with hl|hr
  · have l: G.Adj u (a:V):=(Finset.mem_filter.mp hl).2
    have r:¬G.Adj v (a:V):=fun r=>notBoth ⟨l,r⟩
    simp [sig,l,r]
  · have r: G.Adj v (a:V):=(Finset.mem_filter.mp hr).2
    have l:¬G.Adj u (a:V):=fun l=>notBoth ⟨l,r⟩
    simp [sig,l,r]
 apply board_of_cuts G A ind (sig ⟨a0,ha0⟩) (alt ⟨a0,ha0⟩) sig (fun a=>alt a)
 intro a v _ e;exact decide_eq_true e.symm
theorem board_of_majority {V:Type}[Fintype V](G:SimpleGraph V)(tri:G.CliqueFree 3)
 (A:Finset V)(non:A.Nonempty)(ind:G.IsIndepSet (A:Set V))
 (maj:∀u∉A,A.card≤2*(A.filter (G.Adj u)).card):BoardMap G:=by
 apply board_of_neighbor_sum G tri A non ind
 intro u hu v hv _
 have h:=maj u hu;have j:=maj v hv;omega
end
end StableOddCutJan2
namespace StableOddCutJan2
open Finset SimpleGraph
open scoped Classical
noncomputable section
private def HalfFin {V:Type}[Fintype V](G:SimpleGraph V):Prop:=∃S:Finset V,S.card=Fintype.card V/2 ∧ 50*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2
private theorem appendBudget {V:Type}[Fintype V](G:SimpleGraph V)(S:Finset V)(x:V):
 (G.induce (↑(insert x S):Set V)).edgeSet.ncard≤(G.induce (S:Set V)).edgeSet.ncard+G.degree x:=by
 classical
 let es (B:Finset V):Finset (Sym2 V):=G.edgeFinset.filter (fun e=>e.toFinset⊆B)
 have count (B:Finset V): (G.induce (B:Set V)).edgeSet.ncard=(es B).card:=by
  rw[Set.ncard_eq_toFinset_card']; exact (SimpleGraph.card_filter_edgeFinset_toFinset_subset (G:=G) B).symm
 have inc:es (insert x S)⊆es S∪G.incidenceFinset x:=by
  intro e he
  obtain ⟨isE,h⟩:=Finset.mem_filter.mp he
  by_cases has:x∈e
  · exact Finset.mem_union_right _ ((G.mem_incidenceFinset x e).mpr ⟨G.mem_edgeFinset.mp isE,has⟩)
  · apply Finset.mem_union_left;apply Finset.mem_filter.mpr;refine ⟨isE,?_⟩
    intro v hv;rcases Finset.mem_insert.mp (h hv) with eq|yes
    · exact (has (eq▸Sym2.mem_toFinset.mp hv)).elim
    · exact yes
 have total:=(Finset.card_le_card inc).trans (Finset.card_union_le _ _)
 rw[G.card_incidenceFinset_eq_degree] at total
 simpa only[count] using total
private theorem imageEdges {V:Type}[Fintype V](G:SimpleGraph V)(B:Set V)(S:Finset B):
 ((G.induce B).induce (S:Set B)).edgeSet.ncard=(G.induce (↑(S.image (fun v:B=>(v:V))):Set V)).edgeSet.ncard:=by
 classical
 let X:=S.image (fun v:B=>(v:V))
 let lift : ↥S→ ↥X:=fun a=>⟨(a.val:V),Finset.mem_image_of_mem _ a.property⟩
 have inj:Function.Injective lift:=by intro a b eq;apply Subtype.ext;apply Subtype.ext;exact congrArg (fun z:↥X=>(z:V)) eq
 have sur:Function.Surjective lift:=by
  rintro ⟨v,hv⟩;obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hv;exact ⟨⟨u,hu⟩,rfl⟩
 let iso:((G.induce B).induce (S:Set B))≃g (G.induce (X:Set V)):={toEquiv:=Equiv.ofBijective lift ⟨inj,sur⟩,map_rel_iff':=Iff.rfl}
 rw[←Set.fintypeCard_eq_ncard,←Set.fintypeCard_eq_ncard]
 exact Fintype.card_congr iso.mapEdgeSet
/-- Removing one vertex costs no cardinality for odd orders. For even orders a
degree budget pays for putting the vertex back into the chosen half. -/
theorem fillOne {V:Type}[Fintype V](G:SimpleGraph V)(x:V)(h:HalfFin (G.induce ({x}:Set V)ᶜ))
 (budget:Odd (Fintype.card V) ∨ 50*G.degree x+1≤2*Fintype.card V):HalfFin G:=by
 classical
 let B:Set V:=({x}:Set V)ᶜ
 have n:Fintype.card B+1=Fintype.card V:=by
  change Fintype.card {v:V//¬v∈({x}:Set V)}+1=_
  rw[Fintype.card_subtype_compl]
  have one:Fintype.card ({x}:Set V)=1:=by simp
  have pos:0<Fintype.card V:=Fintype.card_pos_iff.mpr ⟨x⟩
  change Fintype.card V - Fintype.card (↥({x}:Set V))+1=Fintype.card V
  rw[one];omega
 obtain ⟨S,hs,es⟩:=h
 let X:=S.image (fun v:B=>(v:V))
 have xc:X.card=Fintype.card B/2:=by rw[Finset.card_image_of_injective _ Subtype.val_injective];exact hs
 have spent:50*(G.induce (X:Set V)).edgeSet.ncard≤(Fintype.card B)^2:=by rw[←imageEdges G B S];exact es
 have notx:x∉X:=by intro hx;obtain ⟨v,_,eq⟩:=Finset.mem_image.mp hx;exact v.property (Set.mem_singleton_iff.mpr eq)
 by_cases o:Odd (Fintype.card V)
 · obtain ⟨k,hk⟩:=o;exact ⟨X,by omega,spent.trans (Nat.pow_le_pow_left (by omega) _)⟩
 · obtain hyp|cap:=budget
   · exact (o hyp).elim
   · have ev:=Nat.not_odd_iff_even.mp o;obtain ⟨k,hk⟩:=ev
     refine ⟨insert x X,by rw[Finset.card_insert_of_notMem notx];omega,?_⟩
     have e:=appendBudget G X x
     rw[←n]at cap ⊢
     nlinarith only [cap,e,spent]
end
end StableOddCutJan2
namespace StableOddCutJan2
open SimpleGraph SimpleGraph.Walk
open scoped Classical
/-- A shortest odd closed walk is a simple odd cycle. We split at repeated
vertices between positions 1 and n, allowing position n itself. -/
theorem exists_odd_cycle {V:Type}{G:SimpleGraph V}{u:V}(s:G.Walk u u)(odd:Odd s.length):
 ∃v,(∃w:G.Walk v v,w.IsCycle ∧ Odd w.length):=by
 classical
 let P (n:ℕ):Prop:=∃v,∃p:G.Walk v v,p.length=n ∧ Odd p.length
 have ex:∃n,P n:=⟨_,u,s,rfl,odd⟩
 obtain ⟨v,p,len,po⟩:=Nat.find_spec ex
 have minimal {z:V}(q:G.Walk z z)(lt:q.length< p.length):Even q.length:=by
  apply Nat.not_odd_iff_even.mp;intro qo
  exact Nat.find_min ex (len▸lt) ⟨z,q,rfl,qo⟩
 have three:3≤ p.length:=by
  have one:p.length≠1:=fun e=>(Walk.adj_of_length_eq_one e).ne rfl
  rcases po with ⟨n,h⟩;omega
 have different {i j:ℕ}(ip:0< i)(lt:i< j)(endj:j≤ p.length):p.getVert i≠p.getVert j:=by
  intro eq
  have move:(p.drop i).getVert (j-i)=p.getVert i:=by rw[Walk.drop_getVert,Nat.add_sub_of_le lt.le];exact eq.symm
  let mid:=((p.drop i).take (j-i)).copy rfl move
  let wrap: G.Walk v v:=(p.take i).append ((p.drop j).copy eq.symm rfl)
  have m:mid.length=j-i:=by simp only[mid,Walk.length_copy,Walk.take_length,Walk.drop_length];omega
  have t:wrap.length=i+(p.length-j):=by simp only[wrap,Walk.length_append,Walk.length_copy,Walk.take_length,Walk.drop_length];omega
  have eo:=minimal mid (by omega);have et:=minimal wrap (by omega)
  rcases eo with ⟨a,ha⟩;rcases et with ⟨b,hb⟩;rcases po with ⟨c,hc⟩;omega
 refine ⟨v,p,Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_,three⟩,po⟩
 apply p.tail.isPath_iff_injective_get_support.mpr
 intro i j eq
 have iL:=i.isLt;have jL:=j.isLt
 have sup:=p.tail.length_support;have tls:=p.length_tail
 have same:p.getVert (i.val+1)=p.getVert (j.val+1):=by
  simpa only[List.get_eq_getElem,Walk.support_getElem_eq_getVert,Walk.getVert_tail] using eq
 apply Fin.ext
 by_contra no
 rcases lt_or_gt_of_ne no with h|h
 · exact different (i:=i.val+1) (j:=j.val+1) (by omega) (by omega) (by omega) same
 · exact different (i:=j.val+1) (j:=i.val+1) (by omega) (by omega) (by omega) same.symm
/-- Standard cycle-theoretic hypothesis: at least two distinct members
of A lie on each odd *simple* cycle of G. -/
theorem board_of_odd_cycles {V:Type}[Fintype V](G:SimpleGraph V)(A:Set V)(ind:G.IsIndepSet A)
 (hit:∀u,∀w:G.Walk u u,w.IsCycle → Odd w.length →
   ∃a∈A, a∈w.support ∧ ∃b∈A, b∈w.support ∧ a≠b):BoardMap G:=by
 classical
 apply board_of_odd_walks G A ind
 intro B card u p
 apply Nat.not_odd_iff_even.mp;intro odd
 obtain ⟨v,q,simple,oddq⟩:=exists_odd_cycle p odd
 let f: G.induce B ↪g G:=SimpleGraph.Embedding.induce B
 have simpQ:(q.map f.toHom).IsCycle:=(Walk.isCycle_map_iff_of_injective f.injective).mpr simple
 obtain ⟨a,ha,sa,b,hb,sb,ab⟩:=hit (f.toHom v) (q.map f.toHom) simpQ (by rw[Walk.length_map];exact oddq)
 have inside (x:V)(h:x∈(q.map f.toHom).support):x∈B:=by
  rw[Walk.support_map]at h
  obtain ⟨z,_,rfl⟩:=List.mem_map.mp h;exact z.property
 exact ab ((Set.ncard_le_one_iff_subsingleton.mp card) ⟨ha,inside a sa⟩ ⟨hb,inside b sb⟩)
end StableOddCutJan2
namespace StableOddCutJan2
open Finset SimpleGraph
open scoped Classical
noncomputable section
/-- Uniform bridge to the published finite arbitrary-rank paired shore bound. -/
theorem boardHalf {V:Type}[Fintype V](G:SimpleGraph V)(h:BoardMap G):HalfFin G:=by
 obtain ⟨k,f,h⟩:=h
 apply ErdosPairedMerged31.solve V G k f
 intro u v uv
 have e:=h u v uv
 generalize hu:f u=x at e ⊢
 generalize hv:f v=y at e ⊢
 rcases x with (_|⟨i,b⟩)|w <;> rcases y with (_|⟨j,c⟩)|t <;> exact e
theorem finiteGraph {V:Type}[Fintype V](G:SimpleGraph V)(A:Set V)(restore:Restore G A):HalfFin G:=
 boardHalf G (ofRestore G A restore)
theorem finiteGraphCycles {V:Type}[Fintype V](G:SimpleGraph V)(A:Set V)(ind:G.IsIndepSet A)
 (hit:∀u,∀w:G.Walk u u,w.IsCycle → Odd w.length →
   ∃a∈A, a∈w.support ∧ ∃b∈A, b∈w.support ∧ a≠b):HalfFin G:=
 boardHalf G (board_of_odd_cycles G A ind hit)
theorem finiteGraphNeighborSum {V:Type}[Fintype V](G:SimpleGraph V)(tri:G.CliqueFree 3)
 (A:Finset V)(non:A.Nonempty)(ind:G.IsIndepSet (A:Set V))
 (sum:∀u∉A,∀v∉A,G.Adj u v → A.card≤ (A.filter (G.Adj u)).card+(A.filter (G.Adj v)).card):HalfFin G:=
 boardHalf G (board_of_neighbor_sum G tri A non ind sum)
theorem finiteGraphOneHole {V:Type}[Fintype V](G:SimpleGraph V)(x:V)
 (board:BoardMap (G.induce ({x}:Set V)ᶜ))(budget:Odd (Fintype.card V) ∨ 50*G.degree x+1≤2*Fintype.card V):HalfFin G:=
 fillOne G x (boardHalf _ board) budget
end
end StableOddCutJan2
open Finset SimpleGraph StableOddCutJan2
open scoped Classical
private def goal {V:Type}[Fintype V](G:SimpleGraph V):Prop:=∃S:Set V,2*S.ncard+1≥ Fintype.card V ∧ 50*(G.induce S).edgeSet.ncard≤(Fintype.card V)^2
private def inc {V:Type}[Fintype V](G:SimpleGraph V)(A B D:Finset V):ℕ:=(∑x∈A,(D.filter (G.Adj x)).card)+(∑x∈B,(D.filter (G.Adj x)).card)+(G.induce (D:Set V)).edgeSet.ncard
private def low {V:Type}[Fintype V](G:SimpleGraph V):Prop:=∃A B D:Finset V,Disjoint A B ∧ Disjoint A D ∧ Disjoint B D ∧ A∪B∪D=univ ∧ (∀x∈A,∀y∈A,¬G.Adj x y) ∧ (∀x∈B,∀y∈B,¬G.Adj x y) ∧ 25*inc G A B D≤2*(Fintype.card V)^2
private def dropped {V:Type}(G:SimpleGraph V)(x:V):Prop:=BoardMap (G.induce ({x}:Set V)ᶜ)
private def residual (near:Bool):Prop:=∀(V:Type)[Fintype V](G:SimpleGraph V),G.CliqueFree 3 → G.Colorable 3 → 3*(Fintype.card V)^2<25*G.edgeSet.ncard → ¬low G → ¬BoardMap G →
 (if near then (∃x,dropped G x) ∧ Even (Fintype.card V) ∧ (∀x,dropped G x → 2*Fintype.card V<50*G.degree x+1) else ∀x,¬dropped G x) → goal G
private theorem finish {V:Type}[Fintype V](G:SimpleGraph V)(h:HalfFin G):goal G:=by
 obtain ⟨S,sz,e⟩:=h;refine ⟨S,?_,e⟩;rw[Set.ncard_coe_finset,sz];omega
/-- The distance-one residual is even, and each eligible removed vertex is too costly for the one-vertex bound. -/
def H1 : Prop := residual true
/-- No single vertex deletion takes the graph into the stable double-odd-transversal class. -/
def H2 : Prop := residual false
theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R39.H1:=by
 classical
 intro first second V fi G tri col dense lowG
 by_cases exactBoard:BoardMap G
 · exact finish G (boardHalf G exactBoard)
 by_cases near:∃x,dropped G x
 · by_cases affordable:∃x,dropped G x ∧ (Odd (Fintype.card V) ∨ 50*G.degree x+1≤2*Fintype.card V)
   · obtain ⟨x,h,b⟩:=affordable;exact finish G (finiteGraphOneHole G x h b)
   · obtain ⟨one,hole⟩:=near
     have even:=Nat.not_odd_iff_even.mp (fun o=> affordable ⟨one,hole,Or.inl o⟩)
     have high (x)(h:dropped G x):2*Fintype.card V<50*G.degree x+1:=lt_of_not_ge (fun cheap=> affordable ⟨x,h,Or.inr cheap⟩)
     exact first V G tri col dense lowG exactBoard (by simpa only[if_true] using And.intro ⟨one,hole⟩ (And.intro even high))
 · exact second V G tri col dense lowG exactBoard (by simpa only[Bool.false_eq_true,if_false] using (not_exists.mp near))

end
end OMA.R_Erdos128_erdos_128_R39_H1_R1
