import OMAStatements.S_mo_500969

namespace OMA.MO500969

open MeasureTheory Filter Set Topology TopologicalSpace

abbrev BCF (H : Type) [TopologicalSpace H] := BoundedContinuousFunction H ℝ

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [SeparableSpace H]
  [MeasurableSpace H] [BorelSpace H]

noncomputable def atn (f : H → ℝ) (hf : Continuous f) : BCF H :=
  .ofNormedAddCommGroup (fun x => Real.arctan (f x)) (by fun_prop) (Real.pi / 2) fun _ =>
    abs_le.2 ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩

noncomputable def radius : BCF H := atn norm continuous_norm

noncomputable def coordinate (y : H) : BCF H := atn (inner ℝ y) (by fun_prop)

abbrev weakTopology : TopologicalSpace H := ⨅ ℓ : H →L[ℝ] ℝ, .induced ℓ inferInstance

def Weak (h : H → ℝ) : Prop := @Continuous H ℝ weakTopology _ h

theorem weak_comp₂ {u v : H → ℝ} {φ : ℝ → ℝ → ℝ} (hu : Weak u) (hv : Weak v)
    (hφ : Continuous fun z : ℝ × ℝ => φ z.1 z.2) : Weak fun x => φ (u x) (v x) :=
  let _ : TopologicalSpace H := weakTopology
  hφ.comp₂ hu hv

theorem weak_coordinate (y : H) : Weak (coordinate y) :=
  have h : Weak (innerSL ℝ y) := continuous_iInf_dom (i := innerSL ℝ y) continuous_induced_dom
  weak_comp₂ (φ := fun t _ => Real.arctan t) h h (by fun_prop)

-- A dense sequence in the unit ball gives finite weak tests converging from below.
theorem radius_approximants :
    ∃ A : ℕ → BCF H, (∀ n, Weak (A n)) ∧ Monotone A ∧ (∀ n x, A n x ≤ radius x) ∧
      ∀ x, Tendsto (fun n => A n x) atTop (𝓝 (radius x)) := by
  let _ : Nonempty (Metric.closedBall (0 : H) 1) := ⟨⟨0, by simp⟩⟩
  let y := denseSeq (Metric.closedBall (0 : H) 1)
  let v n : BCF H := coordinate (y n : H)
  have hle n x : partialSups v n x ≤ radius x := partialSups_le v n radius (fun i _ x =>
    Real.arctan_strictMono.monotone ((real_inner_le_norm _ _).trans
      (mul_le_of_le_one_left (norm_nonneg x) (mem_closedBall_zero_iff.1 (y i).2)))) x
  refine ⟨partialSups v, fun n => Finset.sup'_induction Finset.nonempty_Iic _ (p := fun w : BCF H => Weak w)
    (fun _ h₁ _ h₂ => weak_comp₂ h₁ h₂ continuous_max) fun _ _ => weak_coordinate _,
    (partialSups v).monotone, hle, fun x => ?_⟩
  refine tendsto_atTop_isLUB (fun _ _ h => (partialSups v).monotone h x)
    ⟨forall_mem_range.2 fun n => hle n x, fun c hc => ?_⟩
  have hz : ‖x‖⁻¹ • x ∈ Metric.closedBall (0 : H) 1 := by simp [norm_smul, inv_mul_le_one]
  have e : inner ℝ (‖x‖⁻¹ • x) x = ‖x‖ := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, pow_two, ← mul_assoc, inv_mul_mul_self]
  exact (congrArg Real.arctan e).ge.trans <| (denseRange_denseSeq _).induction_on
    (p := fun z : Metric.closedBall (0 : H) 1 => coordinate (z : H) x ≤ c) ⟨_, hz⟩
    (isClosed_le (Real.continuous_arctan.comp (by fun_prop)) continuous_const)
    fun i => (le_partialSups v i x).trans (hc ⟨i, rfl⟩)

-- The same multiple of the radius gap controls the error for every index.
def Approx (A : ℕ → BCF H) (g : BCF H) : Prop :=
  ∃ c : ℝ, ∀ n, ∃ v : BCF H, Weak v ∧ g ≤ v ∧ v ≤ g + c • (radius - A n)

theorem approx_sup {A : ℕ → BCF H} (hle : ∀ n x, A n x ≤ radius x) {v w : BCF H} (hv : Approx A v)
    (hw : Approx A w) : Approx A (v ⊔ w) := by
  obtain ⟨c, hv⟩ := hv
  obtain ⟨d, hw⟩ := hw
  refine ⟨max c d, fun n => ?_⟩
  obtain ⟨v', hv', h₁, h₂⟩ := hv n
  obtain ⟨w', hw', h₃, h₄⟩ := hw n
  refine ⟨v' ⊔ w', weak_comp₂ hv' hw' continuous_max, sup_le_sup h₁ h₃, fun x => ?_⟩
  change max (v' x) (w' x) ≤ max (v x) (w x) + max c d * (radius x - A n x)
  rw [max_mul_of_nonneg _ _ (sub_nonneg.2 (hle n x))]
  exact (max_le_max (h₂ x) (h₄ x)).trans max_add_add_le_max_add_max

theorem local_test {A : ℕ → BCF H} (hA : ∀ n, Weak (A n)) (hle : ∀ n x, A n x ≤ radius x)
    (g : BCF H) (y : H) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : BCF H, Approx A v ∧ v ≤ g ∧ g y - ε < v y := by
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.1 (g.continuous.continuousAt (x := y))
    (ε / 2) (by positivity)
  let base : ℝ := -‖g‖ - ε
  let height := g y - ε / 2
  let R := Real.arctan (√(‖y‖ ^ 2 + δ ^ 2 / 2))
  let B := Real.arctan (‖y‖ ^ 2 - δ ^ 2 / 4)
  let c := (height - base) / min (R - radius y) (coordinate y y - B)
  have hg x : base ≤ g x := by dsimp [base]; linarith [g.neg_norm_le_apply x]
  have hm : 0 < min (R - radius y) (coordinate y y - B) := by
    refine lt_min (sub_pos.2 (Real.arctan_strictMono ?_)) (sub_pos.2 (Real.arctan_strictMono ?_))
    · exact (Real.lt_sqrt (norm_nonneg y)).2 (by linarith [pow_pos hδ 2])
    · rw [real_inner_self_eq_norm_sq]; linarith [pow_pos hδ 2]
  have hc : 0 ≤ c := div_nonneg (by dsimp [height, base]; linarith [g.neg_norm_le_apply y]) hm.le
  have hcm : c * min (R - radius y) (coordinate y y - B) = height - base :=
    div_mul_cancel₀ _ hm.ne'
  let K : ℝ → BCF H := BoundedContinuousFunction.const H
  let q := K height ⊓ (K base + c • (coordinate y - K B))
  have hq : Weak q := weak_comp₂ (φ := fun t _ => min height (base + c * (t - B)))
    (weak_coordinate y) (weak_coordinate y) (by fun_prop)
  refine ⟨(K (base + c * R) - c • radius) ⊓ q, ⟨c, fun n => ⟨(K (base + c * R) - c • A n) ⊓ q,
    weak_comp₂ (φ := fun s t => min (base + c * R - c * s) t) (hA n) hq (by fun_prop),
    fun x => ?_, fun x => ?_⟩⟩, fun x => ?_, ?_⟩
  · exact min_le_min_right _ (sub_le_sub_left (mul_le_mul_of_nonneg_left (hle n x) hc) _)
  · change min (base + c * R - c * A n x) (q x) ≤
      min (base + c * R - c * radius x) (q x) + c * (radius x - A n x)
    rw [← min_add_add_right]
    exact min_le_min (by linarith) (by linarith [mul_nonneg hc (sub_nonneg.2 (hle n x))])
  · change min (base + c * R - c * radius x) (min height (base + c * (coordinate y x - B))) ≤ g x
    by_cases h₁ : R ≤ radius x
    · exact (min_le_left _ _).trans (by linarith [mul_le_mul_of_nonneg_left h₁ hc, hg x])
    by_cases h₂ : coordinate y x ≤ B
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans
        (by linarith [mul_le_mul_of_nonneg_left h₂ hc, hg x]))
    -- The two thresholds imply the squared-distance estimate.
    have h₃ := (Real.lt_sqrt (norm_nonneg x)).1 (Real.arctan_strictMono.lt_iff_lt.1 (lt_of_not_ge h₁))
    have h₄ : _ < inner ℝ y x := Real.arctan_strictMono.lt_iff_lt.1 (lt_of_not_ge h₂)
    have hd : dist x y < δ := by
      rw [dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hδ.le, norm_sub_sq_real, real_inner_comm]
      linarith
    have := (abs_lt.1 (hcont hd)).1
    exact (min_le_right _ _).trans ((min_le_left _ _).trans (by dsimp [height]; linarith))
  · change g y - ε < min (base + c * R - c * radius y)
      (min height (base + c * (coordinate y y - B)))
    have h₁ := hcm.ge.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hc)
    have h₂ := hcm.ge.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hc)
    have : g y - ε < height := by dsimp [height]; linarith
    exact lt_min (by linarith) (lt_min this (by linarith))

theorem integral_le (μ : Measure H) [IsProbabilityMeasure μ] {L : BCF H →ₗ[ℝ] ℝ} (hL : Monotone L)
    (hw : ∀ v : BCF H, Weak v → L v = ∫ x, v x ∂μ) (hF : L radius = ∫ x, radius x ∂μ)
    (g : BCF H) : (∫ x, g x ∂μ) ≤ L g := by
  obtain ⟨A, hA, hm, hle, ht⟩ := radius_approximants (H := H)
  have lim {B : ℕ → BCF H} {G : BCF H} (hB : Monotone B)
      (h : ∀ x, Tendsto (fun n => B n x) atTop (𝓝 (G x))) :
      Tendsto (fun n => ∫ x, B n x ∂μ) atTop (𝓝 (∫ x, G x ∂μ)) :=
    integral_tendsto_of_tendsto_of_monotone (fun n => (B n).integrable μ) (G.integrable μ)
      (.of_forall fun x _ _ k => hB k x) (.of_forall h)
  have agree {g : BCF H} (hg : Approx A g) : (∫ x, g x ∂μ) ≤ L g := by
    obtain ⟨c, hg⟩ := hg
    have h0 := (((lim hm ht).const_sub (∫ x, radius x ∂μ)).const_mul c).const_add (L g)
    refine ge_of_tendsto' (by simpa using h0) fun n => ?_
    obtain ⟨v, hv, h₁, h₂⟩ := hg n
    refine (integral_mono (g.integrable μ) (v.integrable μ) h₁).trans ?_
    rw [← hw v hv, ← hF, ← hw _ (hA n), ← map_sub, ← smul_eq_mul, ← map_smul, ← map_add]
    exact hL h₂
  refine le_of_forall_pos_le_add fun ε hε => ?_
  choose v hv hg hy using fun y => local_test hA hle g y hε
  obtain ⟨S, hS, hcover⟩ := countable_cover_nhds (f := fun y => {x | g x - ε < v y x}) fun y =>
    (isOpen_lt (g.continuous.sub continuous_const) (v y).continuous).mem_nhds (hy y)
  have hpoint x : ∃ y ∈ S, g x - ε < v y x := by simpa using hcover.ge (mem_univ x)
  obtain ⟨k, rfl⟩ := hS.exists_eq_range (let ⟨y, hy, _⟩ := hpoint 0; ⟨y, hy⟩)
  let p := partialSups (v ∘ k)
  let gε := g - .const H ε
  have h1 : Tendsto (fun n => ∫ x, (gε ⊓ p n) x ∂μ) atTop (𝓝 (∫ x, gε x ∂μ)) := by
    refine lim (fun _ _ h => inf_le_inf_left _ (p.monotone h)) fun x => ?_
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hpoint x
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop i] with n hn
    exact (min_eq_left (hi.le.trans (le_partialSups_of_le (v ∘ k) hn x))).symm
  have h2 : (∫ x, gε x ∂μ) ≤ L g := le_of_tendsto' h1 fun n => by
    have hp : Approx A (p n) := Finset.sup'_induction Finset.nonempty_Iic _ (p := Approx A)
      (fun _ h₁ _ h₂ => approx_sup hle h₁ h₂) fun i _ => hv (k i)
    exact (integral_mono ((gε ⊓ p n).integrable μ) ((p n).integrable μ) fun _ => min_le_right _ _).trans
      ((agree hp).trans (hL (partialSups_le _ _ _ fun i _ => hg (k i))))
  have h3 : (∫ x, gε x ∂μ) = (∫ x, g x ∂μ) - ε := by
    change (∫ x, (g x - ε) ∂μ) = _
    simp [integral_sub (g.integrable μ) (integrable_const ε)]
  linarith

end OMA.MO500969

-- Problem: mo-500969 (statement written in this run, statements/mo-500969.lean)
-- Credit: @julianibarz

open OMA.MO500969 in
theorem OMA.solution : type_of% @OMA.S_mo_500969.main := by
  intro H _ _ _ _ _ _ _ L μ _ hL hweak hF g
  have lower := integral_le μ (L := L.toLinearMap) ((monotone_iff_map_nonneg L).2 hL) hweak
    (hF radius fun _ => rfl)
  have h := lower (-g)
  simp [MeasureTheory.integral_neg] at h
  exact h.antisymm (lower g)
