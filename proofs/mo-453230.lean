import OMAStatements.S_mo_453230

namespace MO453230

open Set MeasureTheory PiNat Encodable OMA.S_mo_453230

private abbrev Baire := ℕ → ℕ

universe u

private def cyl (l : List ℕ) : Set Baire := {z | res z l.length = l}

private theorem res_lc (n : ℕ) : IsLocallyConstant fun z : Baire => res z n :=
  (IsLocallyConstant.iff_exists_open _).mpr fun z => ⟨_, isOpen_cylinder _ z n, self_mem_cylinder z n,
    fun _ hw => (cylinder_eq_res z n ▸ hw :)⟩

private theorem cyl_open (l : List ℕ) : IsOpen (cyl l) := (res_lc _).isOpen_fiber _

private theorem exists_cyl_subset {u : Set Baire} {y : Baire} (hy : y ∈ u) (hu : IsOpen u) :
    ∃ n, cyl (res y n) ⊆ u := by
  obtain ⟨n, hn⟩ := exists_disjoint_cylinder hu.isClosed_compl (not_not_intro hy)
  exact ⟨n, by simpa [cyl, ← cylinder_eq_res] using disjoint_compl_left_iff_subset.mp hn⟩

private def branchSet {X : Type*} (a : List ℕ → Set X) : Set X :=
  {x | ∃ y : Baire, ∀ n, x ∉ a (res y n)}

private theorem open_scheme {X : Type*} [TopologicalSpace X] [T2Space X] {s : Set X} (hs : AnalyticSet s) :
    ∃ a : List ℕ → Set X, (∀ l, IsOpen (a l)) ∧ s = branchSet a := by
  rw [AnalyticSet] at hs
  obtain rfl | ⟨f, hf, rfl⟩ := hs
  · exact ⟨fun _ => univ, fun _ => isOpen_univ, by simp [branchSet]⟩
  refine ⟨fun l => (closure (f '' cyl l))ᶜ, fun _ => isClosed_closure.isOpen_compl, ?_⟩
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y, fun n h => h (subset_closure (mem_image_of_mem f (by simp [cyl])))⟩
  · rintro ⟨y, hy⟩
    refine ⟨y, by_contra fun hne => ?_⟩
    obtain ⟨U, V, hU, hV, hyU, hxV, hd⟩ := t2_separation hne
    obtain ⟨n, hn⟩ := exists_cyl_subset (mem_preimage.mpr hyU) (hU.preimage hf)
    refine hy n fun h => ?_
    obtain ⟨_, hw, z, hz, rfl⟩ := mem_closure_iff.mp h V hV hxV
    exact disjoint_left.mp hd (hn hz) hw

private theorem branch_null {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {a : List ℕ → Set X} (ha : ∀ l, NullMeasurableSet (a l) μ) : NullMeasurableSet (branchSet a) μ := by
  let R (l : List ℕ) : Set X := {x | ∃ y ∈ cyl l, ∀ n, x ∉ a (res y n)}
  let H l := toMeasurable μ (R l) \ a l
  have hH l : NullMeasurableSet (H l) μ := (measurableSet_toMeasurable _ _).nullMeasurableSet.diff (ha l)
  have hRH l : R l ⊆ H l := fun x ⟨y, hy, h⟩ => ⟨subset_toMeasurable _ _ ⟨y, hy, h⟩, hy ▸ h _⟩
  have hE l : μ (H l \ ⋃ j, H (j :: l)) = 0 := by
    obtain ⟨t, hsub, ht, heq⟩ := ((hH l).diff (.iUnion fun j : ℕ => hH (j :: l))).exists_measurable_subset_ae_eq
    have hd : R l ∩ t = ∅ := eq_empty_iff_forall_notMem.mpr fun x ⟨⟨y, hy, h⟩, hx⟩ =>
      (hsub hx).2 (mem_iUnion.mpr ⟨y l.length, hRH _ ⟨y, by simpa [cyl] using hy, h⟩⟩)
    rw [← measure_congr heq, ← inter_eq_right.mpr fun x hx => (hsub hx).1.1,
      Measure.measure_toMeasurable_inter ht (measure_ne_top _ _), hd, measure_empty]
  refine (hH []).congr (ae_eq_set.mpr ⟨measure_mono_null ?_ (measure_iUnion_null hE), ?_⟩)
  · rintro x ⟨hx, hn⟩
    by_contra hbad
    have step (l : {l // x ∈ H l}) : ∃ j, x ∈ H (j :: l.1) :=
      mem_iUnion.mp (by_contra fun h => hbad (mem_iUnion.mpr ⟨l.1, l.2, h⟩))
    choose next hnext using step
    let nodes : ℕ → {l // x ∈ H l} := Nat.rec ⟨[], hx⟩ fun _ l => ⟨next l :: l.1, hnext l⟩
    let y : Baire := fun n => next (nodes n)
    have hnodes n : (nodes n).1 = res y n := by
      induction n with
      | zero => rfl
      | succ n ih => exact congrArg (y n :: ·) ih
    exact hn ⟨y, fun n => hnodes n ▸ (nodes n).2.2⟩
  · rw [sdiff_eq_empty.mpr, measure_empty]
    rintro x ⟨y, h⟩
    exact hRH [] ⟨y, rfl, h⟩

private theorem analytic_null {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {s : Set X} (hs : AnalyticSet s) (μ : Measure X) [IsFiniteMeasure μ] :
    NullMeasurableSet s μ := by
  obtain ⟨a, ha, rfl⟩ := open_scheme hs
  exact branch_null μ fun l => (ha l).measurableSet.nullMeasurableSet

private def Good (s : Set Baire) : Prop :=
  ∃ a : List ℕ → Set Baire, (∀ l, AnalyticSet (a l)) ∧ s = branchSet a

private theorem good_scheme {ι : Type*} [Countable ι] (u a : ι → Set Baire) (hu : ∀ i, IsOpen (u i))
    (ha : ∀ i, AnalyticSet (a i)) : Good {x | ∃ y : Baire, ∀ i, y ∈ u i → x ∉ a i} := by
  refine ⟨fun l => ⋃ i : {i // cyl l ⊆ u i}, a i, fun _ => .iUnion fun _ => ha _, ?_⟩
  ext x
  refine exists_congr fun y => ?_
  simp only [mem_iUnion, not_exists, Subtype.forall]
  refine ⟨fun h n i hi => h i (hi (by simp [cyl])), fun h i hi => ?_⟩
  obtain ⟨n, hn⟩ := exists_cyl_subset hi (hu i)
  exact h n i hn

private theorem good_analytic {s : Set Baire} (hs : AnalyticSet s) : Good s := by
  obtain ⟨a, ha, h⟩ := open_scheme hs
  exact ⟨a, fun l => by simpa using (ha l).analyticSet_image continuous_id, h⟩

private theorem good_compl {s : Set Baire} (hs : AnalyticSet s) : Good sᶜ := by
  simpa [compl_def] using good_scheme (fun _ : Unit => univ) (fun _ => s) (fun _ => isOpen_univ) fun _ => hs

private theorem good_iInter {s : ℕ → Set Baire} (hs : ∀ i, Good (s i)) : Good (⋂ i, s i) := by
  choose a ha heq using hs
  convert good_scheme (fun q : ℕ × List ℕ => (fun (y : Baire) n => y (Nat.pair q.1 n)) ⁻¹' cyl q.2)
    (fun q => a q.1 q.2) (fun _ => (cyl_open _).preimage (by fun_prop)) (fun _ => ha _ _) using 1
  ext x
  simp only [mem_iInter, heq, branchSet, mem_ofPred_eq]
  constructor
  · intro hx
    choose ys hys using hx
    refine ⟨fun k => ys k.unpair.1 k.unpair.2, fun q hq => ?_⟩
    simp [cyl] at hq
    exact hq ▸ hys _ _
  · rintro ⟨y, hy⟩ i
    exact ⟨_, fun n => hy (i, res (fun n => y (Nat.pair i n)) n) (by simp [cyl])⟩

private theorem good_iUnion {s : ℕ → Set Baire} (hs : ∀ i, Good (s i)) : Good (⋃ i, s i) := by
  choose a ha heq using hs
  convert good_scheme (fun q : ℕ × List ℕ => {y : Baire | y 0 = q.1} ∩ (fun (y : Baire) n => y (n + 1)) ⁻¹' cyl q.2)
    (fun q => a q.1 q.2) (fun q => ((isOpen_discrete {q.1}).preimage (continuous_apply (A := fun _ => ℕ) 0)).inter
      ((cyl_open _).preimage (by fun_prop))) (fun _ => ha _ _) using 1
  ext x
  simp only [mem_iUnion, heq, branchSet, mem_ofPred_eq]
  constructor
  · rintro ⟨i, y, hy⟩
    refine ⟨fun n => Nat.casesOn n i y, fun q hq => ?_⟩
    obtain ⟨rfl : i = q.1, hq⟩ := hq
    exact hq ▸ hy _
  · rintro ⟨y, hy⟩
    exact ⟨_, _, fun n => hy (y 0, res (fun n => y (n + 1)) n) ⟨rfl, by simp [cyl]⟩⟩

private theorem generated_good {X : Type*} [TopologicalSpace X] [T2Space X] {f : Baire → X} (hf : Continuous f)
    {s : Set X} (hs : MeasurableSet[MeasurableSpace.generateFrom {t | AnalyticSet t}] s) :
    Good (f ⁻¹' s) ∧ Good (f ⁻¹' s)ᶜ := by
  induction hs with
  | basic t ht => exact ⟨good_analytic (ht.preimage hf), good_compl (ht.preimage hf)⟩
  | empty => exact ⟨good_analytic analyticSet_empty, good_compl analyticSet_empty⟩
  | compl t _ ih => exact ⟨ih.2, (compl_compl (f ⁻¹' t)).symm ▸ ih.1⟩
  | iUnion g _ ih =>
    rw [preimage_iUnion, compl_iUnion]
    exact ⟨good_iUnion fun n => (ih n).1, good_iInter fun n => (ih n).2⟩

private def leaf (l : List ℕ) : Set Baire :=
  {x | ∃ y : Baire, ∀ n m, x (encode (l, res y n, res x m)) = 0}

private theorem leaf_analytic (l : List ℕ) : AnalyticSet (leaf l) := by
  have h : IsClosed {q : Baire × Baire | ∀ n m, q.1 (encode (l, res q.2 n, res q.1 m)) = 0} := by
    simp only [ofPred_forall]
    refine isClosed_iInter fun n => isClosed_iInter fun m => isClosed_eq ?_ continuous_const
    exact (continuous_prod_of_discrete_right.mpr continuous_apply : Continuous fun q : Baire × ℕ => q.1 q.2).comp
      (continuous_fst.prodMk (((res_lc n).comp_continuous continuous_snd).comp₂
        ((res_lc m).comp_continuous continuous_fst) fun k k' => encode (l, k, k')).continuous)
  convert h.analyticSet.image_of_continuous continuous_fst
  ext x
  simp [leaf]

private theorem diagonal : ¬ Good (branchSet leaf)ᶜ := by
  rintro ⟨a, ha, heq⟩
  choose b hb hab using fun l => open_scheme (ha l)
  classical
  let p : Baire := fun i => if ∃ l k m, encode (l, k, m) = i ∧ cyl m ⊆ b l k then 1 else 0
  have hp l : p ∈ leaf l ↔ p ∈ a l := by
    rw [hab l]
    refine exists_congr fun y => forall_congr' fun n => ?_
    have h m : p (encode (l, res y n, m)) = 0 ↔ ¬ cyl m ⊆ b l (res y n) := by simp [p]
    simp only [h]
    refine ⟨fun h hm => ?_, fun h m hm => h (hm (by simp [cyl]))⟩
    obtain ⟨m, hm'⟩ := exists_cyl_subset hm (hb l _)
    exact h _ hm'
  have := Set.ext_iff.mp heq p
  simp only [mem_compl_iff, branchSet, mem_ofPred_eq, hp] at this
  exact not_iff_self this

private instance : PolishSpace (ULift.{u} Baire) := Homeomorph.ulift.isClosedEmbedding.polishSpace

private theorem mismatch : MeasurableSpace.generateFrom {s : Set (ULift.{u} Baire) | AnalyticSet s} ≠
    universalCompletion (ULift.{u} Baire) := fun h => by
  refine diagonal (generated_good continuous_uliftUp (s := ULift.down ⁻¹' (branchSet leaf)ᶜ)
    (h ▸ fun μ _ => ?_)).1
  borelize (ULift.{u} Baire)
  exact (branch_null μ fun l => analytic_null ((leaf_analytic l).preimage continuous_uliftDown) μ).compl

end MO453230

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_453230.main) := by
  intro h
  exact MO453230.mismatch (h _)
