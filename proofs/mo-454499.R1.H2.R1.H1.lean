import OMAReductions.R_mo_454499_R1_H2_R1

-- Credit: @vavo

open Set Filter Topology TopologicalSpace

namespace ChartCover

-- A point-countable open cover by separable sets has countable
-- intersection components. Give each member a number inside its component.
private theorem numberPieces {I X : Type} [TopologicalSpace X] (V : I → Set X)
    (ho : ∀ i, IsOpen (V i)) (hs : ∀ i, IsSeparable (V i))
    (hp : ∀ x, {i | x ∈ V i}.Countable) :
    ∃ c : I → ℕ, ∀ i j k, (V i ∩ V j).Nonempty → (V i ∩ V k).Nonempty →
      c j = c k → j = k := by
  classical
  let adj (i j : I) := (V i ∩ V j).Nonempty
  have near (i : I) : {j | adj i j}.Countable := by
    obtain ⟨D, hD, hd⟩ := hs i
    apply (hD.biUnion (fun x _ => hp x)).mono
    rintro j ⟨x, hi, hj⟩
    obtain ⟨y, hy, hdy⟩ := mem_closure_iff.mp (hd hi) (V j) (ho j) hj
    exact mem_biUnion hdy hy
  let grow (S : Set I) := S ∪ ⋃ i ∈ S, {j | adj i j}
  let stable (S : Set I) := grow S ⊆ S
  let comp (i : I) := {j | ∀ S, stable S → i ∈ S → j ∈ S}
  have self (i : I) : i ∈ comp i := fun _ _ hi => hi
  have same (i j : I) (h : adj i j) : comp i = comp j := by
    have rev : adj j i := by
      obtain ⟨x,hx,hy⟩ := h
      exact ⟨x,hy,hx⟩
    ext k
    constructor
    · intro hk S hS hj
      exact hk S hS (hS (Or.inr (mem_biUnion hj rev)))
    · intro hk S hS hi
      exact hk S hS (hS (Or.inr (mem_biUnion hi h)))
  have small (i : I) : (comp i).Countable := by
    let B (n : ℕ) := grow^[n] ({i} : Set I)
    have step (n : ℕ) : B (n+1) = grow (B n) := Function.iterate_succ_apply' _ _ _
    have cnt (n : ℕ) : (B n).Countable := by
      induction n with
      | zero => exact countable_singleton _
      | succ n ih =>
        rw [step]
        exact ih.union (ih.biUnion (fun j _ => near j))
    apply (countable_iUnion cnt).mono
    intro j hj
    apply hj (⋃ n, B n) _ (mem_iUnion.mpr ⟨0, mem_singleton i⟩)
    rintro k (hk | hk)
    · exact hk
    obtain ⟨u, hu, hv⟩ := mem_iUnion₂.mp hk
    obtain ⟨n, hn⟩ := mem_iUnion.mp hu
    exact mem_iUnion.mpr ⟨n+1, by rw [step]; exact Or.inr (mem_biUnion hn hv)⟩
  have number (S : Set I) : ∃ f : I → ℕ, S.Countable → InjOn f S := by
    by_cases h : S.Countable
    · let := h.to_subtype
      obtain ⟨g, hg⟩ := Countable.exists_injective_nat S
      refine ⟨fun i => if hi : i ∈ S then g ⟨i,hi⟩ else 0, fun _ i hi j hj he => ?_⟩
      simp only [dif_pos hi, dif_pos hj] at he
      exact congrArg Subtype.val (hg he)
    · exact ⟨fun _ => 0, fun h' => (h h').elim⟩
  choose f hf using number
  refine ⟨fun i => f (comp i) i, ?_⟩
  intro i j k hj hk he
  have eq := (same i j hj).symm.trans (same i k hk)
  change f (comp j) j = f (comp k) k at he
  rw [← eq] at he
  exact hf _ (small j) (self j) (eq.symm ▸ self k) he

private theorem pieces {X : Type} [TopologicalSpace X] [T4Space X] [LocallyCompactSpace X]
    (W : Set X) (hw : IsOpen W) (hm : MetrizableSpace W) :
    ∃ v : W → Set X, (∀ i, IsOpen (v i)) ∧ (∀ i, IsSeparable (v i)) ∧
      (∀ i, closure (v i) ⊆ W) ∧ (∀ x ∈ W, ∃ i, x ∈ v i) ∧
      ∀ x, {i | x ∈ v i}.Finite := by
  let : MetrizableSpace W := hm
  let : LocallyCompactSpace W := hw.locallyCompactSpace
  let : PseudoMetricSpace W := pseudoMetrizableSpacePseudoMetric W
  choose K hc hn using fun x : W => exists_compact_mem_nhds x
  have cover : (⋃ i, interior (K i)) = univ :=
    iUnion_eq_univ_iff.mpr fun x => ⟨x, mem_interior_iff_mem_nhds.mpr (hn x)⟩
  obtain ⟨V, ho, hu, hf, hv⟩ :=
    precise_refinement (fun i => interior (K i)) (fun i => isOpen_interior) cover
  have sub (i : W) : Subtype.val '' V i ⊆ (Subtype.val '' K i : Set X) :=
    image_mono ((hv i).trans interior_subset)
  refine ⟨fun i => Subtype.val '' V i, fun i => hw.isOpenMap_subtype_val _ (ho i), ?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨D,hd,hs⟩ := (hc i).isSeparable.image continuous_subtype_val
    exact ⟨D, hd, (sub i).trans hs⟩
  · intro i
    apply (closure_minimal (sub i) ((hc i).image continuous_subtype_val).isClosed).trans
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  · intro x hx
    obtain ⟨i,hi⟩ := iUnion_eq_univ_iff.mp hu ⟨x,hx⟩
    exact ⟨i, ⟨x,hx⟩, hi, rfl⟩
  · intro x
    by_cases hx : x ∈ W
    · apply (hf.point_finite ⟨x,hx⟩).subset
      rintro i ⟨y, hy, he⟩
      have eq : y = (⟨x,hx⟩ : W) := Subtype.ext he
      exact eq ▸ hy
    · apply finite_empty.subset
      rintro i ⟨y, _, rfl⟩
      exact (hx y.property).elim

theorem shrink {X : Type} [TopologicalSpace X] [T4Space X] [LocallyCompactSpace X]
    (U : ℕ → Set X) (hmono : Monotone U) (ho : ∀ n, IsOpen (U n))
    (hm : ∀ n, MetrizableSpace (U n)) (hu : (⋃ n, U n) = univ) :
    ∃ C : ℕ → Set X, (∀ n, IsClosed (C n)) ∧ (∀ n, C n ⊆ U n) ∧
      (⋃ n, C n) = univ := by
  choose v vo vs vc vu vf using fun n => pieces (U n) (ho n) (hm n)
  let I := Σ n, U n
  let V : I → Set X := fun i => v i.1 i.2
  have point (x : X) : {i | x ∈ V i}.Countable := by
    apply (countable_iUnion (fun n => ((vf n x).countable.image
      (fun y : U n => (⟨n,y⟩ : I))))).mono
    rintro ⟨n,i⟩ hx
    exact mem_iUnion.mpr ⟨n, i, hx, rfl⟩
  have covers (x : X) : ∃ i, x ∈ V i := by
    obtain ⟨n,hx⟩ := iUnion_eq_univ_iff.mp hu x
    obtain ⟨j,hj⟩ := vu n x hx
    exact ⟨⟨n,j⟩,hj⟩
  obtain ⟨c,hc⟩ := numberPieces V (fun i => vo i.1 i.2) (fun i => vs i.1 i.2) point
  let rank (i : I) := Nat.pair i.1 (c i)
  let A (n : ℕ) := {x | ∃ i, rank i = n ∧ x ∈ V i}
  refine ⟨fun n => closure (A n), fun _ => isClosed_closure, ?_, ?_⟩
  · intro n x hx
    obtain ⟨i, hi⟩ := covers x
    have op : IsOpen (V i) := vo i.1 i.2
    obtain ⟨y, hy, j, hj, hxy⟩ := mem_closure_iff.mp hx (V i) op hi
    have inJ : x ∈ closure (V j) := by
      apply mem_closure_iff.mpr
      intro W hW hw
      obtain ⟨z, ⟨hz,hzi⟩, k, hk, hzk⟩ :=
        mem_closure_iff.mp hx (W ∩ V i) (hW.inter op) ⟨hw,hi⟩
      have eq := hc i j k ⟨y,hy,hxy⟩ ⟨z,hzi,hzk⟩
        (Nat.pair_eq_pair.mp (hj.trans hk.symm)).2
      exact ⟨z,hz,eq.symm ▸ hzk⟩
    have le : j.1 ≤ n := hj ▸ Nat.left_le_pair j.1 (c j)
    exact hmono le (vc j.1 j.2 inJ)
  · apply iUnion_eq_univ_iff.mpr
    intro x
    obtain ⟨i,hi⟩ := covers x
    exact ⟨rank i, subset_closure (s := A (rank i)) ⟨i,rfl,hi⟩⟩

end ChartCover

theorem OMA.solution : OMA.R_mo_454499_R1_H2_R1.H1 := by
  intro X _ _ _ U hmono ho hm hu
  exact ChartCover.shrink U hmono ho hm hu
