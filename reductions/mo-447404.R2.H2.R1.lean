import OMAReductions.R_mo_447404_R2

-- Credit: @KoukiHama
/-!
# A continuum obstruction to arcs of transitive points

At a large scale on an interval, retain a smaller interval separated
from a fixed Julia point. Uniformly bounded re-expansion would allow
arbitrarily long avoidance of a neighbourhood of that point, contradicting
compactness and pointwise hitting. Arbitrarily long quiet windows therefore
exist. Passing to the Vietoris hyperspace gives a continuum that stays small
for all future times, in the closure of the images of subintervals of the
given arc. The construction works at every sufficiently small scale in
any spherical coordinate system.

The residual problem still needs the complex dynamics input. For the
fixed point statement in degree at least two, see J. Milnor, Dynamics in
One Complex Variable, section 9 on the holomorphic fixed point formula.
-/

namespace OMA.R_mo_447404_R2_H2_R1
open Set
section Intervals
variable {I : Type} [ConditionallyCompleteLinearOrder I] [TopologicalSpace I]
  [OrderTopology I] [DenselyOrdered I] {Y : Type} [MetricSpace Y]

-- Take the first crossing of a positive level, in either orientation.
private lemma first_level (g : I → ℝ) (cg : Continuous g) {r : ℝ} {x y : I}
    (hx : g x < r) (hy : r ≤ g y) :
    ∃ z, z ∈ uIcc x y ∧ g z = r ∧ ∀ t ∈ uIcc x z, g t ≤ r := by
  have closed : IsClosed {t | g t = r} := isClosed_eq cg continuous_const
  rcases le_total x y with h | h
  · obtain ⟨w, hw, he⟩ := intermediate_value_Icc h cg.continuousOn
      (show r ∈ Icc (g x) (g y) from ⟨hx.le, hy⟩)
    obtain ⟨z, hz, least⟩ := (isCompact_Icc.inter_right closed).exists_isLeast
      (show (Icc x y ∩ {t | g t = r}).Nonempty from ⟨w, hw, he⟩)
    refine ⟨z, by rw [uIcc_of_le h]; exact hz.1, hz.2, ?_⟩
    rw [uIcc_of_le hz.1.1]
    intro t ht
    by_contra! high
    obtain ⟨v, hv, ev⟩ := intermediate_value_Icc ht.1 cg.continuousOn
      (show r ∈ Icc (g x) (g t) from ⟨hx.le, high.le⟩)
    have zv := least (show v ∈ Icc x y ∩ {s | g s = r} from
      ⟨⟨hv.1, hv.2.trans (ht.2.trans hz.1.2)⟩, ev⟩)
    have tv : t = v := le_antisymm (ht.2.trans zv) hv.2
    rw [tv, ev] at high
    exact (lt_irrefl _ high)
  · obtain ⟨w, hw, he⟩ := intermediate_value_Icc' h cg.continuousOn
      (show r ∈ Icc (g x) (g y) from ⟨hx.le, hy⟩)
    obtain ⟨z, hz, greatest⟩ := (isCompact_Icc.inter_right closed).exists_isGreatest
      (show (Icc y x ∩ {t | g t = r}).Nonempty from ⟨w, hw, he⟩)
    refine ⟨z, by rw [uIcc_of_ge h]; exact hz.1, hz.2, ?_⟩
    rw [uIcc_of_ge hz.1.2]
    intro t ht
    by_contra! high
    obtain ⟨v, hv, ev⟩ := intermediate_value_Icc' ht.2 cg.continuousOn
      (show r ∈ Icc (g x) (g t) from ⟨hx.le, high.le⟩)
    have vz := greatest (show v ∈ Icc y x ∩ {s | g s = r} from
      ⟨⟨hz.1.1.trans (ht.1.trans hv.1), hv.2⟩, ev⟩)
    have tv : t = v := le_antisymm hv.1 (vz.trans ht.1)
    rw [tv, ev] at high
    exact (lt_irrefl _ high)

-- At an expansion time retain an entire subinterval of controlled size,
-- uniformly separated from the marked fixed point in the observation space.
private lemma retain (F : I → Y) (cF : Continuous F) (p : Y) {r : ℝ} (hr : 0 < r)
    {x y : I} (big : 4 * r ≤ dist (F x) (F y)) :
    ∃ s t, uIcc s t ⊆ uIcc x y ∧ dist (F s) (F t) = r ∧
      ∀ u ∈ uIcc s t, dist (F s) (F u) ≤ r ∧ r ≤ dist (F u) p := by
  have takeSide (a b : I) (ab : 4 * r ≤ dist (F a) (F b))
      (far : 2 * r ≤ dist (F a) p) :
      ∃ s t, uIcc s t ⊆ uIcc a b ∧ dist (F s) (F t) = r ∧
        ∀ u ∈ uIcc s t, dist (F s) (F u) ≤ r ∧ r ≤ dist (F u) p := by
    obtain ⟨z, hz, eq, cap⟩ := first_level (fun u => dist (F a) (F u))
      (continuous_const.dist cF) (x := a) (y := b) (r := r)
      (by simpa using hr) (by linarith)
    refine ⟨a, z, uIcc_subset_uIcc left_mem_uIcc hz, eq, ?_⟩
    intro u hu
    have bound : dist (F a) (F u) ≤ r := cap u hu
    exact ⟨bound, by linarith [dist_triangle (F a) (F u) p]⟩
  by_cases h : 2 * r ≤ dist (F x) p
  · exact takeSide x y big h
  rw [uIcc_comm x y]
  have tri := dist_triangle (F x) p (F y)
  rw [dist_comm p (F y)] at tri
  exact takeSide y x (by rw [dist_comm]; exact big) (by linarith)

variable {X : Type} [TopologicalSpace X] [CompactSpace I]

omit [ConditionallyCompleteLinearOrder I] [OrderTopology I] [DenselyOrdered I] in
private lemma uniform_hit (f : X → X) (cf : Continuous f) (γ : I → X)
    (cγ : Continuous γ) (p : X)
    (hits : ∀ u, p ∈ closure {z | ∃ n : ℕ, 1 ≤ n ∧ z = f^[n] (γ u)})
    (U : Set X) (op : IsOpen U) (hp : p ∈ U) :
    ∃ N : ℕ, ∀ u, ∃ n ≤ N, f^[n] (γ u) ∈ U := by
  let B (n : ℕ) := {u | f^[n] (γ u) ∈ U}
  have opened (n) : IsOpen (B n) := op.preimage ((cf.iterate n).comp cγ)
  have covered : (univ : Set I) ⊆ ⋃ n, B n := by
    intro u _
    obtain ⟨z, hz, n, _, eq⟩ := (mem_closure_iff.mp (hits u)) U op hp
    exact mem_iUnion.mpr ⟨n, show f^[n] (γ u) ∈ U from eq ▸ hz⟩
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover B opened covered
  refine ⟨S.sup id, fun u => ?_⟩
  obtain ⟨n, hn⟩ := mem_iUnion.mp (hS (mem_univ u))
  obtain ⟨ns, hit⟩ := mem_iUnion.mp hn
  exact ⟨n, Finset.le_sup (f := id) ns, hit⟩

private lemma window (f : X → X) (cf : Continuous f) (p : X) (fixed : f p = p)
    (g : X → Y) (cg : Continuous g) (r : ℝ) (hr : 0 < r) (M : ℕ) :
    ∃ U : Set X, IsOpen U ∧ p ∈ U ∧
      ∀ z ∈ U, ∀ j ≤ M, dist (g (f^[j] z)) (g p) < r := by
  let B (i : Fin (M+1)) := {z | dist (g (f^[i.val] z)) (g p) < r}
  have opened (i) : IsOpen (B i) :=
    isOpen_lt ((cg.comp (cf.iterate i.val)).dist continuous_const) continuous_const
  refine ⟨⋂ i, B i, isOpen_iInter_of_finite opened, mem_iInter.mpr ?_, ?_⟩
  · intro i
    change dist (g (f^[i.val] p)) (g p) < r
    simpa [Function.iterate_fixed fixed] using hr
  · intro z hz j h
    exact mem_iInter.mp hz ⟨j, by omega⟩

-- If every retained interval re-expanded in at most L more steps, one
-- could stay out of a suitable neighbourhood of p for arbitrarily long.
set_option maxHeartbeats 1000000 in
private lemma slow (f : X → X) (cf : Continuous f) (γ : I → X) (cγ : Continuous γ)
    (p : X) (fixed : f p = p)
    (hits : ∀ u, p ∈ closure {z | ∃ n : ℕ, 1 ≤ n ∧ z = f^[n] (γ u)})
    (g : X → Y) (cg : Continuous g) (r : ℝ) (hr : 0 < r)
    (b : ℕ) (x y : I) (big : 4*r ≤ dist (g (f^[b] (γ x))) (g (f^[b] (γ y))))
    (L : ℕ) :
    let F := fun n u => g (f^[n] (γ u))
    ∃ k ≥ b, ∃ s t, dist (F k s) (F k t) = r ∧
      (∀ u ∈ uIcc s t, dist (F k s) (F k u) ≤ r ∧ r ≤ dist (F k u) (g p)) ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ L → ∀ u ∈ uIcc s t, ∀ v ∈ uIcc s t,
        dist (F (k+j) u) (F (k+j) v) < 4*r := by
  intro F
  have cF (n : ℕ) : Continuous (F n) := cg.comp ((cf.iterate n).comp cγ)
  obtain ⟨U, op, pin, trap⟩ := window f cf p fixed g cg r hr (max b L)
  obtain ⟨N, bound⟩ := uniform_hit f cf γ cγ p hits U op pin
  have avoid (k m : ℕ) (mk : m ≤ k) (diff : k-m ≤ max b L) (u : I)
      (far : r ≤ dist (F k u) (g p)) : f^[m] (γ u) ∉ U := by
    intro ins
    have small := trap _ ins (k-m) diff
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel mk] at small
    exact (not_lt_of_ge far) small
  by_contra none
  have repeatable (n : ℕ) :
      ∃ k ≥ b, n ≤ k ∧ ∃ s t, dist (F k s) (F k t) = r ∧
        (∀ u ∈ uIcc s t, dist (F k s) (F k u) ≤ r ∧ r ≤ dist (F k u) (g p)) ∧
        ∀ u ∈ uIcc s t, ∀ m ≤ k, f^[m] (γ u) ∉ U := by
    induction n with
    | zero =>
      obtain ⟨s, t, _, sep, good⟩ := retain (F b) (cF b) (g p) hr (x := x) (y := y) big
      exact ⟨b, le_rfl, Nat.zero_le _, s, t, sep, good,
        fun u hu m hm => avoid b m hm (by omega) u (good u hu).2⟩
    | succ n ih =>
      obtain ⟨k, bk, nk, s, t, sep, good, previous⟩ := ih
      have rise : ∃ j : ℕ, 1 ≤ j ∧ j ≤ L ∧ ∃ u ∈ uIcc s t, ∃ v ∈ uIcc s t,
          4*r ≤ dist (F (k+j) u) (F (k+j) v) := by
        by_contra! flat
        exact none ⟨k, bk, s, t, sep, good, flat⟩
      obtain ⟨j, hj, jl, u, hu, v, hv, expanded⟩ := rise
      obtain ⟨a, c, sub, ac, kept⟩ := retain (F (k+j)) (cF _) (g p) hr expanded
      refine ⟨k+j, by omega, by omega, a, c, ac, kept, ?_⟩
      intro w hw m hm
      by_cases old : m ≤ k
      · exact previous w (uIcc_subset_uIcc hu hv (sub hw)) m old
      · exact avoid (k+j) m hm (by omega) w (kept w hw).2
  obtain ⟨k, _, kn, s, t, _, _, escaped⟩ := repeatable N
  obtain ⟨m, mn, atU⟩ := bound s
  exact escaped s left_mem_uIcc m (mn.trans kn) atU

end Intervals

section Limits
open TopologicalSpace
variable {X : Type} [TopologicalSpace X] [T2Space X] [NormalSpace X]
  {Y : Type} [MetricSpace Y]

-- A compact set split by two relatively disjoint open sets can be separated
-- by two globally disjoint open sets. This separation persists in Vietoris.
private lemma connected_limit {S : Set (Compacts X)} {K : Compacts X}
    (hK : K ∈ closure S) (hs : ∀ M ∈ S, IsPreconnected (M : Set X)) :
    IsPreconnected (K : Set X) := by
  intro U V hU hV cov hitU hitV
  by_contra missing
  have dj : Disjoint ((K : Set X) \ U) ((K : Set X) \ V) := by
    rw [disjoint_left]
    intro x hx hy
    exact (cov hx.1).elim hx.2 hy.2
  obtain ⟨A, B, a, b, subA, subB, dis⟩ :=
    normal_separation (K.isCompact.isClosed.inter hU.isClosed_compl) (K.isCompact.isClosed.inter hV.isClosed_compl) dj
  have cab : (K : Set X) ⊆ A ∪ B := by
    intro x hx
    by_cases hu : x ∈ U
    · exact Or.inr (subB ⟨hx, fun hv => missing ⟨x, hx, hu, hv⟩⟩)
    · exact Or.inl (subA ⟨hx, hu⟩)
  obtain ⟨x, hx, xu⟩ := hitU
  obtain ⟨y, hy, yv⟩ := hitV
  have meetsA : ((K : Set X) ∩ A).Nonempty :=
    ⟨y, hy, subA ⟨hy, fun yu => missing ⟨y, hy, yu, yv⟩⟩⟩
  have meetsB : ((K : Set X) ∩ B).Nonempty :=
    ⟨x, hx, subB ⟨hx, fun xv => missing ⟨x, hx, xu, xv⟩⟩⟩
  have op := (Compacts.isOpen_subsets_of_isOpen (a.union b)).inter
    ((Compacts.isOpen_inter_nonempty_of_isOpen a).inter
      (Compacts.isOpen_inter_nonempty_of_isOpen b))
  obtain ⟨M, ⟨m, ma, mb⟩, ms⟩ := (mem_closure_iff.mp hK) _ op ⟨cab, meetsA, meetsB⟩
  obtain ⟨z, _, za, zb⟩ := (hs M ms) A B a b m ma mb
  exact disjoint_left.mp dis za zb

omit [T2Space X] [NormalSpace X] in
private lemma all_pairs_limit {S : Set (Compacts X)} {K : Compacts X}
    (hK : K ∈ closure S) (F : X → Y) (cf : Continuous F) (r : ℝ)
    (hs : ∀ M ∈ S, ∀ x ∈ (M : Set X), ∀ y ∈ (M : Set X), dist (F x) (F y) ≤ r) :
    ∀ x ∈ (K : Set X), ∀ y ∈ (K : Set X), dist (F x) (F y) ≤ r := by
  let R := {z : X × X | dist (F z.1) (F z.2) ≤ r}
  have cr : IsClosed R :=
    isClosed_le ((cf.comp continuous_fst).dist (cf.comp continuous_snd)) continuous_const
  have closed : IsClosed {M : Compacts X | ((M ×ˢ M : Compacts (X × X)) : Set (X × X)) ⊆ R} :=
    (Compacts.isClosed_subsets_of_isClosed cr).preimage
      (Compacts.continuous_prod.comp (continuous_id.prodMk continuous_id))
  have sub : S ⊆ {M : Compacts X | ((M ×ˢ M : Compacts (X × X)) : Set (X × X)) ⊆ R} := by
    intro M hm z hz
    exact hs M hm z.1 hz.1 z.2 hz.2
  intro x hx y hy
  exact (closure_minimal sub closed hK) (show (x,y) ∈ ((K ×ˢ K : Compacts (X × X)) : Set (X × X)) from ⟨hx,hy⟩)

omit [T2Space X] [NormalSpace X] in
private lemma witness_limit {S : Set (Compacts X)} {K : Compacts X}
    (hK : K ∈ closure S) (F : X → Y) (cf : Continuous F) (r : ℝ)
    (hs : ∀ M ∈ S, ∃ x ∈ (M : Set X), ∃ y ∈ (M : Set X), dist (F x) (F y) = r) :
    ∃ x ∈ (K : Set X), ∃ y ∈ (K : Set X), dist (F x) (F y) = r := by
  let R := {z : X × X | dist (F z.1) (F z.2) = r}
  have cr : IsClosed R :=
    isClosed_eq ((cf.comp continuous_fst).dist (cf.comp continuous_snd)) continuous_const
  have closed : IsClosed {M : Compacts X |
      (((M ×ˢ M : Compacts (X × X)) : Set (X × X)) ∩ R).Nonempty} :=
    (Compacts.isClosed_inter_nonempty_of_isClosed cr).preimage
      (Compacts.continuous_prod.comp (continuous_id.prodMk continuous_id))
  have sub : S ⊆ {M : Compacts X |
      (((M ×ˢ M : Compacts (X × X)) : Set (X × X)) ∩ R).Nonempty} := by
    intro M hm
    obtain ⟨x, hx, y, hy, sep⟩ := hs M hm
    exact ⟨(x,y), ⟨hx,hy⟩, sep⟩
  obtain ⟨z, hz, h⟩ := closure_minimal sub closed hK
  exact ⟨z.1, hz.1, z.2, hz.2, h⟩

variable [CompactSpace X]

-- The limit can be required to lie in the closure of every tail.
private lemma stable_limit (f : X → X) (cf : Continuous f) (p : X)
    (g : X → Y) (cg : Continuous g) (r : ℝ) (C : ℕ → Compacts X)
    (con : ∀ i, IsPreconnected (C i : Set X))
    (sep : ∀ i, ∃ x ∈ (C i : Set X), ∃ y ∈ (C i : Set X), dist (g x) (g y) = r)
    (far : ∀ i, ∀ x ∈ (C i : Set X), r ≤ dist (g x) (g p))
    (flat : ∀ i j, j ≤ i → ∀ x ∈ (C i : Set X), ∀ y ∈ (C i : Set X),
      dist (g (f^[j] x)) (g (f^[j] y)) ≤ 4*r) :
    ∃ K : Compacts X, (∀ n : ℕ, K ∈ closure (C '' Ici n)) ∧ IsPreconnected (K : Set X) ∧
      (∃ x ∈ (K : Set X), ∃ y ∈ (K : Set X), dist (g x) (g y) = r) ∧
      (∀ x ∈ (K : Set X), r ≤ dist (g x) (g p)) ∧
      ∀ j : ℕ, ∀ x ∈ (K : Set X), ∀ y ∈ (K : Set X),
        dist (g (f^[j] x)) (g (f^[j] y)) ≤ 4*r := by
  let T (n : ℕ) : Set (Compacts X) := closure (C '' Ici n)
  have down (n : ℕ) : T (n+1) ⊆ T n :=
    closure_mono (image_mono (Ici_subset_Ici.mpr (Nat.le_succ n)))
  have nonempty (n : ℕ) : (T n).Nonempty :=
    ⟨C n, subset_closure ⟨n, mem_Ici.mpr (le_refl n), rfl⟩⟩
  obtain ⟨K, hK⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    T down nonempty isClosed_closure.isCompact (fun _ => isClosed_closure)
  have tail (n : ℕ) : K ∈ closure (C '' Ici n) := mem_iInter.mp hK n
  refine ⟨K, tail, connected_limit (tail 0) ?_, witness_limit (tail 0) g cg r ?_, ?_, ?_⟩
  · rintro _ ⟨i, _, rfl⟩
    exact con i
  · rintro _ ⟨i, _, rfl⟩
    exact sep i
  · have cl : IsClosed {x | r ≤ dist (g x) (g p)} :=
      isClosed_le continuous_const (cg.dist continuous_const)
    have sub : C '' Ici 0 ⊆ {M : Compacts X | (M : Set X) ⊆ {x | r ≤ dist (g x) (g p)}} := by
      rintro _ ⟨i, _, rfl⟩ x hx
      exact far i x hx
    intro x hx
    exact closure_minimal sub (Compacts.isClosed_subsets_of_isClosed cl) (tail 0) hx
  · intro j
    apply all_pairs_limit (tail j) (g ∘ f^[j]) (cg.comp (cf.iterate j)) (4*r)
    rintro _ ⟨i, hi, rfl⟩
    exact flat i j hi

variable {I : Type} [ConditionallyCompleteLinearOrder I] [TopologicalSpace I]
  [OrderTopology I] [DenselyOrdered I] [CompactSpace I]

-- Subinterval images approximate a nondegenerate continuum which stays
-- small forever. The conclusion is relative to the chosen observation g.
set_option maxHeartbeats 1400000 in
private lemma obstruction (f : X → X) (cf : Continuous f) (γ : I → X) (cγ : Continuous γ)
    (p : X) (fixed : f p = p)
    (hits : ∀ u, p ∈ closure {z | ∃ n : ℕ, 1 ≤ n ∧ z = f^[n] (γ u)})
    (J : Set X) (closed : IsClosed J)
    (inc : ∀ u, ∀ n : ℕ, 1 ≤ n → f^[n] (γ u) ∈ J)
    (g : X → Y) (cg : Continuous g) (r : ℝ) (hr : 0 < r)
    (b : ℕ) (hb : 1 ≤ b) (x y : I)
    (big : 4*r ≤ dist (g (f^[b] (γ x))) (g (f^[b] (γ y)))) :
    ∃ K : Compacts X, IsConnected (K : Set X) ∧
      (∀ j : ℕ, ∀ z ∈ (K : Set X), f^[j] z ∈ J) ∧
      (∃ z ∈ (K : Set X), ∃ w ∈ (K : Set X), dist (g z) (g w) = r) ∧
      (∀ z ∈ (K : Set X), r ≤ dist (g z) (g p)) ∧
      (∀ j : ℕ, ∀ z ∈ (K : Set X), ∀ w ∈ (K : Set X),
        dist (g (f^[j] z)) (g (f^[j] w)) ≤ 4*r) ∧
      K ∈ closure {M : Compacts X | ∃ k ≥ b, ∃ a c : I,
        (M : Set X) = (f^[k] ∘ γ) '' uIcc a c} := by
  choose k bk s t sep held small using
    (fun L => slow f cf γ cγ p fixed hits g cg r hr b x y big L)
  let F (i : ℕ) := f^[k i] ∘ γ
  have cF (i) : Continuous (F i) := (cf.iterate (k i)).comp cγ
  let C (i : ℕ) : Compacts X :=
    ⟨F i '' uIcc (s i) (t i), isCompact_uIcc.image (cF i)⟩
  have con (i) : IsPreconnected (C i : Set X) :=
    isPreconnected_uIcc.image _ (cF i).continuousOn
  have exactr (i) : ∃ z ∈ (C i : Set X), ∃ w ∈ (C i : Set X), dist (g z) (g w) = r :=
    ⟨F i (s i), ⟨s i, left_mem_uIcc, rfl⟩, F i (t i), ⟨t i, right_mem_uIcc, rfl⟩, sep i⟩
  have far (i) : ∀ z ∈ (C i : Set X), r ≤ dist (g z) (g p) := by
    rintro _ ⟨u, hu, rfl⟩
    exact (held i u hu).2
  have flat (i j : ℕ) (ji : j ≤ i) : ∀ z ∈ (C i : Set X), ∀ w ∈ (C i : Set X),
      dist (g (f^[j] z)) (g (f^[j] w)) ≤ 4*r := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    by_cases h : j = 0
    · subst j
      change dist (g (F i u)) (g (F i v)) ≤ 4*r
      have a : dist (g (F i (s i))) (g (F i u)) ≤ r := (held i u hu).1
      have d : dist (g (F i (s i))) (g (F i v)) ≤ r := (held i v hv).1
      rw [dist_comm] at a
      linarith [dist_triangle (g (F i u)) (g (F i (s i))) (g (F i v))]
    · have bd := small i j (by omega) ji u hu v hv
      dsimp only at bd
      rw [Nat.add_comm (k i) j, Function.iterate_add_apply, Function.iterate_add_apply] at bd
      exact bd.le
  obtain ⟨K, lim, conn, eq, away, future⟩ :=
    stable_limit f cf p g cg r C con exactr far flat
  refine ⟨K, ⟨?_, conn⟩, ?_, eq, away, future, closure_mono ?_ (lim 0)⟩
  · obtain ⟨z, hz, _⟩ := eq
    exact ⟨z, hz⟩
  · intro j z hz
    have sub : C '' Ici 0 ⊆ {M : Compacts X | (M : Set X) ⊆ f^[j] ⁻¹' J} := by
      rintro _ ⟨i, _, rfl⟩ _ ⟨u, _, rfl⟩
      change f^[j] (f^[k i] (γ u)) ∈ J
      rw [← Function.iterate_add_apply]
      exact inc u _ (by have := bk i; omega)
    exact closure_minimal sub
      (Compacts.isClosed_subsets_of_isClosed (closed.preimage (cf.iterate j))) (lim 0) hz
  · rintro _ ⟨i, _, rfl⟩
    exact ⟨k i, bk i, s i, t i, rfl⟩

end Limits

open TopologicalSpace OMA.S_mo_447404


section Sphere
open Polynomial Filter Topology Bornology OnePoint

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f4b916ceca249cd5887a9202ad0537975638d741/proofs/mo-372786.lean#L759-L774 (via LTS Wiki)
-- Credit: @magician-blue
-- Adapted to an anonymous function in the one-point model.
private lemma reciprocal : Continuous (fun z : ℂ =>
    if z = 0 then (∞ : OnePoint ℂ) else ((z⁻¹ : ℂ) : OnePoint ℂ)) := by
  refine continuous_iff_continuousAt.mpr fun value => ?_
  by_cases hvalue : value = 0
  · subst value
    rw [continuousAt_iff_punctured_nhds]
    have h : Tendsto (fun v : ℂ => ((v⁻¹ : ℂ) : OnePoint ℂ)) (𝓝[≠] 0) (𝓝 ∞) := by
      refine tendsto_coe_infty.comp ?_
      rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
      exact tendsto_inv₀_nhdsNE_zero
    simp only [if_true]
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (if_neg (show z ≠ 0 from hz)).symm
  · refine (continuous_coe.continuousAt.comp (continuousAt_inv₀ hvalue)).congr ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds hvalue] with z hz
    exact (if_neg (show z ≠ 0 from hz)).symm

private lemma switch_chart (P Q : Polynomial ℂ) {z : ℂ} (h : P.eval z ≠ 0) :
    ratMap P Q (z : OnePoint ℂ) =
      (if Q.eval z / P.eval z = 0 then (∞ : OnePoint ℂ)
       else (((Q.eval z / P.eval z)⁻¹ : ℂ) : OnePoint ℂ)) := by
  by_cases hz : Q.eval z = 0
  · simp [ratMap, hz]
  · simp [ratMap, hz, div_ne_zero hz h, inv_div]

private lemma continuous_finite (P Q : Polynomial ℂ) (cop : IsCoprime P Q) :
    Continuous fun z : ℂ => ratMap P Q (z : OnePoint ℂ) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases h : Q.eval z = 0
  · have hP : P.eval z ≠ 0 := by
      have hc : IsCoprime (P.eval z) (Q.eval z) := cop.map (evalRingHom z)
      exact hc.ne_zero_or_ne_zero.resolve_right (not_not.mpr h)
    apply (reciprocal.continuousAt.comp
      (Q.continuous.continuousAt.div P.continuous.continuousAt hP)).congr_of_eventuallyEq
    filter_upwards [P.continuous.continuousAt.eventually_ne hP] with w hw
    exact switch_chart P Q hw
  · apply (OnePoint.continuous_coe.continuousAt.comp
      (P.continuous.continuousAt.div Q.continuous.continuousAt h)).congr_of_eventuallyEq
    filter_upwards [Q.continuous.continuousAt.eventually_ne h] with w hw
    simp [Function.comp, ratMap, hw]

private lemma limit_equal (P Q : Polynomial ℂ) (deg : P.degree = Q.degree) :
    Tendsto (fun z : ℂ => P.eval z / Q.eval z) (cobounded ℂ)
      (𝓝 (P.leadingCoeff / Q.leadingCoeff)) := by
  have eq := (isEquivalent_cobounded_leading_monomial (P := P)).div
    (isEquivalent_cobounded_leading_monomial (P := Q))
  apply eq.symm.tendsto_nhds
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ne_cobounded (0 : ℂ)] with z hz
  change P.leadingCoeff / Q.leadingCoeff =
    P.leadingCoeff * z ^ P.natDegree / (Q.leadingCoeff * z ^ Q.natDegree)
  rw [natDegree_eq_of_degree_eq deg, mul_div_mul_right _ _ (pow_ne_zero _ hz)]

private lemma eval_away {P : Polynomial ℂ} (nz : P ≠ 0) :
    ∀ᶠ z : ℂ in cobounded ℂ, P.eval z ≠ 0 := by
  rw [Metric.cobounded_eq_cocompact]
  exact (eventually_cofinite_not_isRoot nz).filter_mono cocompact_le_cofinite

private lemma rational_continuous {P Q : Polynomial ℂ} (cop : IsCoprime P Q) :
    Continuous (ratMap P Q) := by
  refine (OnePoint.continuous_iff _).mpr ⟨?_, continuous_finite P Q cop⟩
  rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
  rcases lt_trichotomy P.degree Q.degree with lt | eq | gt
  · rw [show ratMap P Q ∞ = ((0 : ℂ) : OnePoint ℂ) by simp [ratMap, lt]]
    have t := (isLittleO_cobounded_of_degree_lt lt).tendsto_div_nhds_zero
    refine (OnePoint.continuous_coe.continuousAt.tendsto.comp t).congr' ?_
    filter_upwards [eval_away (ne_zero_of_degree_gt lt)] with z hz
    simp [Function.comp, ratMap, hz]
  · have nq : Q ≠ 0 := by
      intro h
      subst Q
      have hp : P = 0 := degree_eq_bot.mp (by simpa using eq)
      exact cop.ne_zero_or_ne_zero.elim (fun h => h hp) (fun h => h rfl)
    rw [show ratMap P Q ∞ =
      ((P.leadingCoeff / Q.leadingCoeff : ℂ) : OnePoint ℂ) by simp [ratMap, eq]]
    refine (OnePoint.continuous_coe.continuousAt.tendsto.comp (limit_equal P Q eq)).congr' ?_
    filter_upwards [eval_away nq] with z hz
    simp [Function.comp, ratMap, hz]
  · rw [show ratMap P Q ∞ = ∞ by simp [ratMap, gt.ne', gt.not_gt]]
    have t := (isLittleO_cobounded_of_degree_lt gt).tendsto_div_nhds_zero
    have lim := (reciprocal.tendsto (0 : ℂ)).comp t
    simp only [if_true] at lim
    refine lim.congr' ?_
    filter_upwards [eval_away (ne_zero_of_degree_gt gt)] with z hz
    exact (switch_chart P Q hz).symm

end Sphere

private lemma julia_closed (f : OnePoint ℂ → OnePoint ℂ) : IsClosed (julia f) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro w hw
  change ¬ (∀ U : Set (OnePoint ℂ), IsOpen U → w ∈ U → ¬ NormalOn f U) at hw
  push Not at hw
  obtain ⟨U, op, inside, normal⟩ := hw
  exact ⟨U, fun z hz h => h U op hz normal, op, inside⟩

-- The first image really does have positive diameter. The algebraic
-- finite-fibre argument and uncountability of arcs are in the parent.
private lemma first_spread {P Q : Polynomial ℂ} (cop : IsCoprime P Q)
    (unc : ¬ (julia (ratMap P Q)).Countable)
    {A : Set ℂ} (e : A ≃ₜ Icc (0 : ℝ) 1) :
    ∃ u v : Icc (0 : ℝ) 1,
      ratMap P Q ((e.symm u).val : OnePoint ℂ) ≠ ratMap P Q ((e.symm v).val : OnePoint ℂ) := by
  by_contra! same
  let a : Icc (0 : ℝ) 1 := ⟨0, by simp⟩
  let w := ratMap P Q ((e.symm a).val : OnePoint ℂ)
  have huge : A.Infinite := fun fin => OMA.R_mo_447404_R2.arc_not_countable e fin.countable
  have fibre : {z : ℂ | ratMap P Q (z : OnePoint ℂ) = w}.Infinite := by
    apply huge.mono
    intro z hz
    change ratMap P Q (z : OnePoint ℂ) = w
    simpa only [Homeomorph.symm_apply_apply] using same (e ⟨z,hz⟩) a
  obtain ⟨_, c⟩ := OMA.R_mo_447404_R2.ratMap_const cop fibre
  rw [OMA.R_mo_447404_R2.julia_const c] at unc
  exact unc countable_empty

/-- The analytic input for the sphere model, including the low-degree cases. -/
def H1 : Prop :=
  ∀ P Q : Polynomial ℂ, IsCoprime P Q → ¬ (julia (ratMap P Q)).Countable →
    Continuous (ratMap P Q) → ∃ p ∈ julia (ratMap P Q), ratMap P Q p = p

/-- For every subarc and every marked Julia fixed point, positive images of
smaller intervals must approach stable continua at all sufficiently small scales. -/
def H2 : Prop :=
  ∀ P Q : Polynomial ℂ, IsCoprime P Q → ¬ (julia (ratMap P Q)).Countable →
    ∀ A : Set ℂ, Nonempty (A ≃ₜ Set.Icc (0 : ℝ) 1) →
      (∀ U : Set (OnePoint ℂ), IsOpen U → (U ∩ julia (ratMap P Q)).Nonempty →
        ¬ (U ∩ julia (ratMap P Q) ⊆
          ⋃ n : ℕ, (ratMap P Q)^[n] '' ((fun z : ℂ => (z : OnePoint ℂ)) '' A))) →
      let f := ratMap P Q
      Continuous f → (∃ p ∈ julia f, f p = p) →
      (∀ p ∈ julia f, f p = p → ∀ B : Set ℂ, B ⊆ A → ∀ e : B ≃ₜ Set.Icc (0 : ℝ) 1,
        let γ := fun u => ((e.symm u).val : OnePoint ℂ)
        ∀ g : OnePoint ℂ ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r ≤ δ →
        ∃ K : Compacts (OnePoint ℂ), IsConnected (K : Set (OnePoint ℂ)) ∧
          (∀ j : ℕ, ∀ z ∈ (K : Set (OnePoint ℂ)), f^[j] z ∈ julia f) ∧
          (∃ z ∈ (K : Set (OnePoint ℂ)), ∃ w ∈ (K : Set (OnePoint ℂ)), dist (g z) (g w) = r) ∧
          (∀ z ∈ (K : Set (OnePoint ℂ)), r ≤ dist (g z) (g p)) ∧
          (∀ j : ℕ, ∀ z ∈ (K : Set (OnePoint ℂ)), ∀ w ∈ (K : Set (OnePoint ℂ)),
            dist (g (f^[j] z)) (g (f^[j] w)) ≤ 4*r) ∧
          K ∈ closure {M : Compacts (OnePoint ℂ) | ∃ k : ℕ, 1 ≤ k ∧ ∃ a c : Icc (0 : ℝ) 1,
            (M : Set (OnePoint ℂ)) = (f^[k] ∘ γ) '' uIcc a c}) →
      ¬ (A ⊆ denseOrbitSet (ratMap P Q))

theorem main : H1 → H2 → OMA.R_mo_447404_R2.H2 := by
  intro analytic core P Q cop unc A arc thin dense
  have cf := rational_continuous cop
  refine core P Q cop unc A arc thin cf (analytic P Q cop unc cf) ?_ dense
  intro p pj fixed B sub e _ g
  let f := ratMap P Q
  let γ := fun u => ((e.symm u).val : OnePoint ℂ)
  have cγ : Continuous γ := OnePoint.continuous_coe.comp
    (continuous_subtype_val.comp e.symm.continuous)
  have dense' (u) : closure {z | ∃ n : ℕ, 1 ≤ n ∧ z = f^[n] (γ u)} = julia f :=
    dense (sub (e.symm u).property)
  have hits (u) : p ∈ closure {z | ∃ n : ℕ, 1 ≤ n ∧ z = f^[n] (γ u)} := by
    rw [dense' u]
    exact pj
  have inc (u) (n : ℕ) (hn : 1 ≤ n) : f^[n] (γ u) ∈ julia f := by
    rw [← dense' u]
    exact subset_closure ⟨n, hn, rfl⟩
  obtain ⟨u, v, ne⟩ := first_spread cop unc e
  have pos : 0 < dist (g (f (γ u))) (g (f (γ v))) :=
    dist_pos.mpr (g.injective.ne ne)
  refine ⟨dist (g (f (γ u))) (g (f (γ v))) / 4, by positivity, ?_⟩
  intro r hr h
  apply obstruction f cf γ cγ p fixed hits (julia f) (julia_closed f) inc g g.continuous
    r hr 1 le_rfl u v
  simpa only [Function.iterate_one] using (show 4*r ≤ dist (g (f (γ u))) (g (f (γ v))) by linarith)

end OMA.R_mo_447404_R2_H2_R1
