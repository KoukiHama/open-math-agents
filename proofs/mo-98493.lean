import OMAStatements.S_mo_98493

-- Problem: The multiplication game on the free group
-- Upstream: formal-conjectures statements/mo-98493.lean:0 (declaration OMA.S_mo_98493.main)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace MO98493Proof

open OMA.S_mo_98493

def FAPSet : Set (Set GroupOfMoves → ℝ) :=
  {m | m ∅ = 0 ∧ m Set.univ = 1 ∧ (∀ s, 0 ≤ m s) ∧
       (∀ s t, Disjoint s t → m (s ∪ t) = m s + m t)}

lemma mass_mem (μ : FinitelyAdditiveProbability) : μ.mass ∈ FAPSet :=
  ⟨μ.empty, μ.univ, μ.nonneg, μ.union⟩

lemma fap_mono {m} (hm : m ∈ FAPSet) : Monotone m := fun s t h => by
  rw [← Set.union_sdiff_cancel h, hm.2.2.2 s _ disjoint_sdiff_self_right]
  exact le_add_of_nonneg_right (hm.2.2.1 _)

lemma fap_le_one {m} (hm : m ∈ FAPSet) (s) : m s ≤ 1 :=
  (fap_mono hm s.subset_univ).trans_eq hm.2.1

noncomputable def dirac (g : GroupOfMoves) (s : Set GroupOfMoves) : ℝ := s.indicator 1 g

lemma dirac_mem (g) : dirac g ∈ FAPSet :=
  ⟨by simp [dirac], by simp [dirac], fun _ => Set.indicator_nonneg (by simp) _,
    fun _ _ h => congrFun (Set.indicator_union_of_disjoint h _) _⟩

lemma fapSet_convex : Convex ℝ FAPSet := by
  intro m h n k a b ha hb hab
  refine ⟨by simp [h.1, k.1], by simp [h.2.1, k.2.1, hab],
    fun s => add_nonneg (mul_nonneg ha (h.2.2.1 s)) (mul_nonneg hb (k.2.2.1 s)), fun s t d => ?_⟩
  simp [h.2.2.2 s t d, k.2.2.2 s t d]
  ring

lemma fapSet_isClosed : IsClosed FAPSet := by
  simp only [FAPSet, Set.ofPred_and, Set.ofPred_forall]
  exact (isClosed_eq (continuous_apply _) continuous_const).inter <|
    (isClosed_eq (continuous_apply _) continuous_const).inter <|
    (isClosed_iInter fun s => isClosed_le continuous_const (continuous_apply s)).inter <|
    isClosed_iInter fun s => isClosed_iInter fun t => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply _) ((continuous_apply s).add (continuous_apply t))

lemma fapSet_isCompact : IsCompact FAPSet :=
  (isCompact_univ_pi fun _ => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    fapSet_isClosed fun _ h s _ => ⟨h.2.2.1 s, fap_le_one h s⟩

noncomputable def evalInt (m : Set GroupOfMoves → ℝ) (f : GroupOfMoves → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, m {y | t < f y}

lemma superlevel_antitone {m} (hm : m ∈ FAPSet) (f : GroupOfMoves → ℝ) :
    Antitone fun t : ℝ => m {y | t < f y} :=
  fun _ _ h => fap_mono hm fun _ hy => h.trans_lt hy

lemma evalInt_const {m} (hm : m ∈ FAPSet) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    evalInt m (fun _ => c) = c := by
  have h : (fun t : ℝ => m {_y | t < c}) = (Set.Iio c).indicator 1 := by
    ext t
    by_cases h : t < c <;> simp [h, hm.1, hm.2.1]
  rw [evalInt, h, intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.integral_indicator_one measurableSet_Iio,
    MeasureTheory.measureReal_restrict_apply measurableSet_Iio,
    show Set.Iio c ∩ Set.Ioc 0 1 = Set.Ioo 0 c by grind,
    Real.volume_real_Ioo_of_le hc0, sub_zero]

lemma evalInt_continuousOn (f : GroupOfMoves → ℝ) :
    ContinuousOn (fun m => evalInt m f) FAPSet := by
  refine continuousOn_of_uniform_approx_of_continuousOn fun u hu => ?_
  obtain ⟨ε, hε, hu⟩ := Metric.mem_uniformity_dist.1 hu
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  have hN : (0 : ℝ) < n + 1 := by positivity
  refine ⟨fun m => (∑ k ∈ Finset.range (n + 1), m {y | ((k : ℝ) + 1) / (n + 1) < f y}) / (n + 1),
    by fun_prop,
    fun m hm => hu ?_⟩
  have hg : AntitoneOn (fun x : ℝ => m {y | x / (n + 1) < f y}) (Set.Icc 0 (0 + (n + 1 : ℕ))) :=
    ((superlevel_antitone hm f).comp_monotone fun _ _ h => by gcongr).antitoneOn _
  have h1 := hg.integral_le_sum
  have h2 := hg.sum_le_integral
  have h3 := Finset.sum_range_sub' (fun k : ℕ => m {y | (k : ℝ) / (n + 1) < f y}) (n + 1)
  simp only [zero_add, Nat.cast_add_one, Nat.cast_zero, zero_div, div_self hN.ne', smul_eq_mul,
    intervalIntegral.integral_comp_div (fun t => m {y | t < f y}) hN.ne', Finset.sum_sub_distrib] at h1 h2 h3
  have h4 := fap_le_one hm {y | 0 < f y}
  have h5 := hm.2.2.1 {y | 1 < f y}
  unfold evalInt
  rw [Real.dist_eq]
  refine lt_of_le_of_lt ?_ hn
  rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add', ← neg_div, ← add_div, ← add_div,
    le_div_iff₀ hN, div_le_iff₀ hN]
  constructor <;> linarith

def rowPayoff (W : Set GroupOfMoves) (m : Set GroupOfMoves → ℝ) (y : GroupOfMoves) : ℝ :=
  m {x | x * y ∈ W}

noncomputable def minRow (W : Set GroupOfMoves) (m : Set GroupOfMoves → ℝ) : ℝ :=
  ⨅ y, rowPayoff W m y

lemma rowPayoff_bddBelow (W) {m} (hm : m ∈ FAPSet) : BddBelow (Set.range (rowPayoff W m)) :=
  ⟨0, Set.forall_mem_range.2 fun _ => hm.2.2.1 _⟩

lemma minRow_le_evalInt (W) {m n} (hm : m ∈ FAPSet) (hn : n ∈ FAPSet) :
    minRow W m ≤ evalInt n (rowPayoff W m) := by
  have h := ciInf_le (rowPayoff_bddBelow W hm)
  refine (evalInt_const hn (le_ciInf fun _ => hm.2.2.1 _ : 0 ≤ minRow W m)
    ((h 1).trans (fap_le_one hm _))).ge.trans ?_
  exact intervalIntegral.integral_mono_on zero_le_one (superlevel_antitone hn _).intervalIntegrable
    (superlevel_antitone hn _).intervalIntegrable fun _ _ =>
    fap_mono hn fun y hy => lt_of_lt_of_le hy (h y)

lemma exists_optimal_col (W : Set GroupOfMoves) (V : ℝ) (hV : ∀ m ∈ FAPSet, minRow W m ≤ V) :
    ∃ ν ∈ FAPSet, ∀ m ∈ FAPSet, evalInt ν (rowPayoff W m) ≤ V := by
  classical
  refine (fapSet_isCompact.inter_iInter_nonempty
    (fun m : FAPSet => FAPSet ∩ {n | evalInt n (rowPayoff W m.1) ≤ V})
    (fun _ => (evalInt_continuousOn _).preimage_isClosed_of_isClosed fapSet_isClosed isClosed_Iic)
    fun F => ?_).imp fun n h => ⟨h.1, fun m hm => (Set.mem_iInter.1 h.2 ⟨m, hm⟩).2⟩
  suffices ∃ n ∈ FAPSet, ∀ m : F, evalInt n (rowPayoff W m.1.1) ≤ V by
    obtain ⟨n, hn, h⟩ := this
    exact ⟨n, hn, Set.mem_iInter₂.2 fun m hm => ⟨hn, h ⟨m, hm⟩⟩⟩
  let Φ : (Set GroupOfMoves → ℝ) → F → ℝ := fun n i => evalInt n (rowPayoff W i.1.1)
  by_contra! hno
  have hdisj : Disjoint (Set.Iic fun _ : F => V) (Φ '' FAPSet) := by
    rw [Set.disjoint_left]
    rintro _ hx ⟨n, hn, rfl⟩
    obtain ⟨i, hi⟩ := hno n hn
    exact hi.not_ge (hx i)
  have hS : Convex ℝ (Φ '' FAPSet) := by
    rintro _ ⟨m, hm, rfl⟩ _ ⟨n, hn, rfl⟩ a b ha hb hab
    refine ⟨_, fapSet_convex hm hn ha hb hab, funext fun i => ?_⟩
    have I := fun {k} (hk : k ∈ FAPSet) =>
      (superlevel_antitone hk (rowPayoff W i.1.1)).intervalIntegrable
        (μ := MeasureTheory.volume) (a := 0) (b := 1)
    simp [Φ, evalInt, intervalIntegral.integral_add ((I hm).const_mul a) ((I hn).const_mul b)]
  obtain ⟨L, u, v, hu, huv, hv⟩ := geometric_hahn_banach_closed_compact (convex_Iic _) isClosed_Iic
    hS (fapSet_isCompact.image_of_continuousOn (continuousOn_pi.2 fun _ => evalInt_continuousOn _))
    hdisj
  let c : F → ℝ := fun i => L fun j => if i = j then 1 else 0
  have hL : ∀ x, L x = ∑ i, x i * c i := L.toLinearMap.pi_apply_eq_sum_univ
  have h1 := hu _ Set.self_mem_Iic
  have hc : ∀ i, 0 ≤ c i := by
    intro i
    by_contra! h
    have := hu ((fun _ => V) - Pi.single i ((L (fun _ => V) - u) / c i))
      (Set.mem_Iic.2 <| sub_le_self _ <| Pi.single_nonneg.2 <| div_nonneg_of_nonpos (by linarith) h.le)
    rw [map_sub, hL (Pi.single _ _)] at this
    simp [Pi.single_apply, h.ne] at this
  have hZ : 0 < ∑ i, c i := by
    refine (Finset.sum_nonneg fun i _ => hc i).lt_of_ne' fun h => ?_
    rw [Fintype.sum_eq_zero_iff_of_nonneg hc] at h
    have h2 := hv _ ⟨_, dirac_mem 1, rfl⟩
    rw [hL] at h1 h2
    simp [h] at h1 h2
    linarith
  rw [hL, ← Finset.mul_sum] at h1
  have hmem := fapSet_convex.centerMass_mem (t := Finset.univ) (fun i _ => hc i) hZ
    fun (i : F) _ => i.1.2
  have h2 : (∑ i, c i)⁻¹ * v ≤ minRow W (Finset.univ.centerMass c fun i : F => i.1.1) :=
    le_ciInf fun y => by
      have h3 := hv _ ⟨_, dirac_mem y, rfl⟩
      rw [hL] at h3
      simp only [rowPayoff, Finset.centerMass, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      gcongr
      refine h3.le.trans_eq (Finset.sum_congr rfl fun i _ => (mul_comm _ _).trans ?_)
      exact congrArg _ (evalInt_const (dirac_mem y) (i.1.2.2.2.1 _) (fap_le_one i.1.2 _))
  have h4 := (inv_mul_le_iff₀ hZ).1 (h2.trans (hV _ hmem))
  linarith

end MO98493Proof

theorem OMA.solution : type_of% @OMA.S_mo_98493.main := by
  intro W
  obtain ⟨μ, hμ, hmax⟩ := (upperSemicontinuousOn_ciInf
    (fun _ => MO98493Proof.rowPayoff_bddBelow W) fun _ =>
      (continuous_apply _).continuousOn.upperSemicontinuousOn).exists_isMaxOn
    ⟨_, MO98493Proof.dirac_mem 1⟩ MO98493Proof.fapSet_isCompact
  obtain ⟨ν, hν, hmin⟩ := MO98493Proof.exists_optimal_col W _ fun _ h => hmax h
  refine ⟨⟨μ, hμ.1, hμ.2.1, hμ.2.2.1, hμ.2.2.2⟩, ⟨ν, hν.1, hν.2.1, hν.2.2.1, hν.2.2.2⟩,
    fun a b => ?_⟩
  have h := (hmin μ hμ).antisymm (MO98493Proof.minRow_le_evalInt W hμ hν)
  exact ⟨(hmin _ (MO98493Proof.mass_mem a)).trans h.ge,
    h.le.trans (MO98493Proof.minRow_le_evalInt W hμ (MO98493Proof.mass_mem b))⟩
