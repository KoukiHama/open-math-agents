import OMAStatements.S_mo_486040
import Mathlib

section

open OMA.S_mo_486040 Set Function

variable {X : Type*} [MetricSpace X]

def Agree (f : (ℕ → Bool) → X) (N : ℕ) (ε : ℝ) : Prop :=
  ∀ s s' : ℕ → Bool, (∀ i < N, s i = s' i) → dist (f s) (f s') ≤ ε

lemma agree_cons {f : (ℕ → Bool) → X} {N : ℕ} {ε : ℝ} (h : Agree f (N + 1) ε) (b : Bool) :
    Agree (fun s => f (Stream'.cons b s)) N ε :=
  fun _ _ hs => h _ _ fun i hi => by cases i; exacts [rfl, hs _ (by omega)]

section

variable (g : ∀ x y : X, Path x y)

noncomputable def gPhi : ℕ → ∀ f : (ℕ → Bool) → X, Path (f fun _ => false) (f fun _ => true)
  | 0, _ => g _ _
  | n + 1, f => ((gPhi n fun s => f (Stream'.cons false s)).trans <| (g _ _).trans <|
      gPhi n fun s => f (Stream'.cons true s)).cast (congrArg f (Stream'.const_eq _)) (congrArg f (Stream'.const_eq _))

lemma gPhi_dense {ε : ℝ} : ∀ n f, Agree f n ε → ∀ s, ∃ t, dist (gPhi g n f t) (f s) ≤ ε
  | 0, f, h, s => ⟨0, by rw [Path.source]; exact h _ _ (by simp)⟩
  | n + 1, f, h, s => by
    obtain ⟨b, r, rfl⟩ : ∃ b r, s = Stream'.cons b r := ⟨_, _, (Stream'.eta s).symm⟩
    obtain ⟨t, ht⟩ := gPhi_dense n _ (agree_cons h b) r
    obtain ⟨u, hu⟩ : gPhi g n (fun s => f (Stream'.cons b s)) t ∈ range (gPhi g (n + 1) f) := by
      simp only [gPhi, Path.trans_range, Path.cast_coe]; cases b <;> simp
    exact ⟨u, by rwa [hu]⟩

variable (hg : ∀ x y t, dist (g x y t) x ≤ dist x y)
include hg

lemma gPhi_near {ε : ℝ} {y : X} (n f) (h : ∀ s, dist (f s) y ≤ ε) (t) : dist (gPhi g n f t) y ≤ 3 * ε := by
  have key : ∀ a b t, dist a y ≤ ε → dist b y ≤ ε → dist (g a b t) y ≤ 3 * ε := fun a b t ha hb => by
    linarith [hg a b t, dist_triangle (g a b t) a y, dist_triangle_right a b y]
  induction n generalizing f t with
  | zero => exact key _ _ _ (h _) (h _)
  | succ n ih =>
    simp only [gPhi, Path.trans_apply, Path.cast_coe]
    split_ifs
    exacts [ih _ (fun _ => h _) _, key _ _ _ (h _) (h _), ih _ (fun _ => h _) _]

lemma gPhi_cauchy {ε : ℝ} : ∀ n f, Agree f n ε → ∀ m, n ≤ m → ∀ t, dist (gPhi g n f t) (gPhi g m f t) ≤ 6 * ε
  | 0, f, h, m, _, t => by
    have h1 := fun s => h s (fun _ => false) (by simp)
    linarith [gPhi_near g hg 0 f h1 t, gPhi_near g hg m f h1 t,
      dist_triangle_right (gPhi g 0 f t) (gPhi g m f t) (f fun _ => false)]
  | n + 1, f, h, m + 1, _, t => by
    simp only [gPhi, Path.trans_apply, Path.cast_coe]
    split_ifs
    on_goal 2 => rw [dist_self]; linarith [dist_nonneg.trans (h (fun _ => true) _ fun _ _ => rfl)]
    all_goals exact gPhi_cauchy n _ (agree_cons h _) m (by omega) _

theorem surj_path [CompactSpace X] [Nonempty X] (a b : X) : ∃ p : Path a b, Surjective p := by
  obtain ⟨f, hfc, hfs⟩ := exists_nat_bool_continuous_surjective_of_compact X
  have unif : ∀ ε > 0, ∃ N, Agree f N ε := fun ε hε => by
    let := PiNat.metricSpaceOfDiscreteUniformity (E := fun _ => Bool) fun _ => rfl
    obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous hfc) ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hδ one_half_lt_one
    exact ⟨N, fun _ _ hs => (h ((PiNat.mem_cylinder_iff_dist_le.1 hs).trans_lt hN)).le⟩
  obtain ⟨F, hF⟩ := cauchySeq_tendsto_of_complete (u := fun n => (gPhi g n f).toContinuousMap) <| by
    refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := unif (ε / 7) (by positivity)
    refine ⟨N, fun n hn => ((ContinuousMap.dist_le (show 0 ≤ 6 * (ε / 7) by positivity)).2 fun t => ?_).trans_lt (by linarith)⟩
    rw [dist_comm]; exact gPhi_cauchy g hg N f hN n hn t
  refine ⟨((g a _).trans ⟨F, rfl, rfl⟩).trans (g _ b), fun x => ?_⟩
  rw [← mem_range, Path.trans_range, Path.trans_range]
  refine .inl (.inr ?_)
  obtain ⟨s, rfl⟩ := hfs x
  show f s ∈ range F
  rw [← (isCompact_range F.continuous).isClosed.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := unif (ε / 8) (by positivity)
  obtain ⟨t, ht⟩ := gPhi_dense g N f hN s
  have := le_of_tendsto (tendsto_const_nhds.dist (((continuous_eval_const t).tendsto F).comp hF))
    ((Filter.eventually_ge_atTop N).mono fun n hn => gPhi_cauchy g hg N f hN n hn t)
  exact ⟨_, mem_range_self t, by linarith [dist_triangle_left (f s) (F t) (gPhi g N f t)]⟩

end

theorem OMA.solution : type_of% @OMA.S_mo_486040.main := by
  intro X _ _ _ n hn hgeo
  split_ifs with h1
  · subst h1
    constructor
    · rintro ⟨η, -, hv, m, tiles, -, hcov, -⟩
      refine Finite.of_surjective (tiles · 0) fun a => ?_
      obtain ⟨j, w, hj⟩ := hcov a
      exact ⟨j, by rw [← hj, Subsingleton.elim w (vertex 0), hv]⟩
    · intro
      obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin X
      exact ⟨fun _ x => x 0, fun _ => uniformContinuous_const, fun x i => by rw [Subsingleton.elim i 0], m,
        fun j _ => e.symm j, fun _ _ _ _ => Subsingleton.elim _ _, fun a => ⟨e a, default, e.symm_apply_apply a⟩,
        fun _ _ _ => disjoint_left.2 fun _ ⟨w, hw, _⟩ => ((hw 0).2.ne (stdSimplex.eq_one_of_unique w 0)).elim⟩
  · constructor
    · rintro ⟨η, -, -, m, tiles, hinj, hcov, -⟩
      obtain ⟨j, -⟩ := hcov (Classical.arbitrary X)
      exact ⟨⟨_, hinj j⟩⟩
    · rintro ⟨e⟩
      have : ∀ x y : X, ∃ g : Path x y, ∀ t, dist (g t) x ≤ dist x y := fun x y => by
        obtain ⟨c, ⟨h0, h1, h⟩, -⟩ := hgeo x y
        refine ⟨⟨⟨c, (LipschitzWith.of_dist_le_mul (K := nndist x y) fun s t => ?_).continuous⟩, h0, h1⟩, fun t => ?_⟩
        · rw [h, coe_nndist, mul_comm]
        · have := h t 0
          rw [h0] at this
          exact this.le.trans (mul_le_of_le_one_left dist_nonneg (Real.dist_le_of_mem_Icc_01 t.2 (by simp)))
      choose g hg using this
      let i0 : Fin n := ⟨0, hn⟩
      let i1 : Fin n := ⟨1, by omega⟩
      have hab : e i1 ≠ e i0 := e.injective.ne (by simp [i0, i1])
      obtain ⟨p, hp⟩ := surj_path g hg (e i0) (e i1)
      classical
      let σ := update (update (surjInv hp) (e i1) 1) (e i0) 0
      have hσ : ∀ x, p (σ x) = x := fun x => by
        simp only [σ, update_apply]
        split_ifs <;> simp [*, surjInv_eq hp]
      refine ⟨fun w x => p.extend (∑ i, w.1 i * σ (x i)), fun x => ?_, fun x i => ?_, 1, fun _ => e,
        fun _ => e.injective, fun z => ?_, fun j k h => absurd (Subsingleton.elim j k) h⟩
      · exact CompactSpace.uniformContinuous_of_continuous (p.continuous_extend.comp
          (continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_subtype_val).mul continuous_const))
      · simp [vertex, Pi.single_apply, hσ]
      · obtain ⟨u, rfl⟩ := hp z
        refine ⟨0, ⟨_, convex_stdSimplex ℝ (Fin n) (single_mem_stdSimplex ℝ i0) (single_mem_stdSimplex ℝ i1)
          (unitInterval.one_minus_nonneg u) u.2.1 (sub_add_cancel 1 _)⟩, ?_⟩
        simp [σ, add_mul, Finset.sum_add_distrib, Pi.single_apply, update_of_ne hab]

end
