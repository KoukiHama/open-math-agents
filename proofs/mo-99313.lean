import OMAStatements.S_mo_99313

section
open MeasureTheory ProbabilityTheory OMA.S_mo_99313

private lemma sum_p_mul_one_sub_le {n : ℕ} (hn : 0 < n) (p : Fin n → ℝ)
    (hsum : ∑ i, p i = 1) :
    ∑ i, p i * (1 - p i) ≤ 1 - 1 / (n : ℝ) := by
  have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := p)
  rw [hsum, one_pow, Finset.card_univ, Fintype.card_fin,
    ← div_le_iff₀' (Nat.cast_pos.2 hn)] at h
  simp only [mul_one_sub, Finset.sum_sub_distrib, hsum, ← sq]
  linarith

private lemma sharpness_witness (n : ℕ) (hn : 2 ≤ n) (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ∃ (Y : Fin n → Fin n → ℝ) (j : Fin n),
      (∀ s k, Y k s ≤ Y s s) ∧
      (a < 1 → ∀ s k, k ≠ s → Y k s < Y s s) ∧
      (0 < ∑ i, uniformVar (Y i)) ∧
      uniformMean (Y j) - uniformMean (fun i => uniformMean (Y i)) =
        a * Real.sqrt (1 - 1 / (n : ℝ)) * Real.sqrt (∑ i, uniformVar (Y i)) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := (two_pos.trans_le hn2).ne'
  let j0 : Fin n := ⟨0, by omega⟩
  let Y : Fin n → Fin n → ℝ := fun i s => (if i = j0 then a else 0) + (if s = i then 1 else 0)
  have hmean : ∀ i, uniformMean (Y i) = (if i = j0 then a else 0) + 1 / (n : ℝ) := fun i => by
    simp [uniformMean, Y, Finset.sum_add_distrib, add_div, ite_div, hn0]
  have hvar : ∀ i, uniformVar (Y i) = (1 - 1 / (n : ℝ)) / n := fun i => by
    rw [uniformVar, hmean]
    simp [uniformMean, Y, sub_sq, ite_pow, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    field_simp
    ring
  have hsum_var : ∑ i, uniformVar (Y i) = 1 - 1 / (n : ℝ) := by
    simp [hvar, mul_div_cancel₀ _ hn0]
  have h1 : 0 ≤ 1 - 1 / (n : ℝ) := sub_nonneg.2 ((div_le_one (by linarith)).2 (by linarith))
  refine ⟨Y, j0, fun s k => ?_, fun _ s k h => ?_, ?_, ?_⟩
  · obtain rfl | h := eq_or_ne k s
    · rfl
    · simp only [Y, if_neg h.symm, add_zero]
      split_ifs <;> linarith
  · simp only [Y, if_neg h.symm, add_zero]
    split_ifs <;> linarith
  · rw [hsum_var, sub_pos, div_lt_one] <;> linarith
  · rw [hsum_var, mul_assoc, Real.mul_self_sqrt h1]
    simp only [hmean]
    simp [uniformMean, Finset.sum_add_distrib, add_div, hn0]
    ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma covariance_sq_le_mul_variance {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    cov[X, Y; μ] ^ 2 ≤ Var[X; μ] * Var[Y; μ] := by
  have h := discrim_le_zero (a := Var[X; μ]) (b := 2 * cov[X, Y; μ]) (c := Var[Y; μ]) fun t => by
    have := variance_nonneg (t • X + Y) μ
    rw [variance_add (hX.const_smul t) hY, variance_smul, covariance_smul_left] at this
    linarith
  rw [discrim] at h
  linarith

private lemma indicator_memLp_two {s : Set Ω} (hs : MeasurableSet s) :
    MemLp (s.indicator (1 : Ω → ℝ)) 2 μ :=
  (memLp_const 1).indicator hs

private lemma variance_indicator_one {s : Set Ω} (hs : MeasurableSet s) :
    Var[s.indicator (1 : Ω → ℝ); μ] = μ.real s * (1 - μ.real s) := by
  rw [variance_eq_sub (indicator_memLp_two hs), sq (s.indicator _), ← Set.inter_indicator_one,
    Set.inter_self, integral_indicator_one hs]
  ring

private lemma covariance_indicator_one {s : Set Ω} (hs : MeasurableSet s)
    {Z : Ω → ℝ} (hZ : MemLp Z 2 μ) :
    cov[s.indicator (1 : Ω → ℝ), Z; μ] =
      (∫ ω, s.indicator (1 : Ω → ℝ) ω * Z ω ∂μ) - μ.real s * ∫ ω, Z ω ∂μ := by
  rw [covariance_eq_sub (indicator_memLp_two hs) hZ, integral_indicator_one hs]
  rfl

variable {n : ℕ} {X : Fin n → Ω → ℝ}

private lemma bound_of_wins (hn : 0 < n) (hX : ∀ i, MemLp (X i) 2 μ)
    {I : Ω → Fin n} (hW : Wins μ X I) (j : Fin n) :
    mean μ X j - ∑ i, mean μ X i * winProb μ I i ≤
      Real.sqrt (1 - 1 / (n : ℝ)) * Real.sqrt (∑ i, variance (X i) μ) := by
  have hmeas i : MeasurableSet {ω | I ω = i} := hW.1 (measurableSet_singleton i)
  have hint i : Integrable (fun ω => {ω | I ω = i}.indicator 1 ω * X i ω) μ :=
    (indicator_memLp_two (hmeas i)).integrable_mul (hX i)
  have hp i : 0 ≤ winProb μ I i * (1 - winProb μ I i) :=
    mul_nonneg measureReal_nonneg (sub_nonneg.2 measureReal_le_one)
  have hsum : ∑ i, winProb μ I i = 1 := by
    simpa [winProb, Set.preimage] using
      sum_measureReal_preimage_singleton (μ := μ) (f := I) Finset.univ fun i _ => hmeas i
  have hmean : mean μ X j ≤ ∑ i, ∫ ω, {ω | I ω = i}.indicator 1 ω * X i ω ∂μ := by
    rw [← integral_finsetSum _ fun i _ => hint i]
    refine integral_mono_ae ((hX j).integrable one_le_two) (integrable_finsetSum _ fun i _ => hint i) ?_
    filter_upwards [hW.2] with ω hω
    simpa [Set.indicator_apply] using hω j
  have hle i : ∫ ω, {ω | I ω = i}.indicator 1 ω * X i ω ∂μ ≤ mean μ X i * winProb μ I i +
      Real.sqrt (winProb μ I i * (1 - winProb μ I i)) * Real.sqrt (variance (X i) μ) := by
    have h := Real.le_sqrt_of_sq_le
      (covariance_sq_le_mul_variance (indicator_memLp_two (μ := μ) (hmeas i)) (hX i))
    rw [variance_indicator_one (hmeas i), covariance_indicator_one (hmeas i) (hX i),
      Real.sqrt_mul' _ (variance_nonneg _ _), mul_comm (μ.real _)] at h
    exact sub_le_iff_le_add'.1 h
  have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hle i
  rw [Finset.sum_add_distrib] at h
  have hcs := Real.sum_sqrt_mul_sqrt_le Finset.univ hp fun i => variance_nonneg (X i) μ
  have hmul := mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt (sum_p_mul_one_sub_le hn (winProb μ I) hsum))
    (Real.sqrt_nonneg (∑ i, variance (X i) μ))
  linarith

private lemma peakProb_bound (hn : 0 < n) (hX : ∀ i, MemLp (X i) 2 μ)
    (hXm : ∀ i, Measurable (X i))
    (huniq : ∀ᵐ ω ∂μ, ∃! i, ∀ j, X j ω ≤ X i ω) (j : Fin n) :
    mean μ X j - Real.sqrt (∑ i, variance (X i) μ) ≤ ∑ i, mean μ X i * peakProb μ X i := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  let I : Ω → Fin n := fun ω => ∑ i, if ∀ k, X k ω ≤ X i ω then i else 0
  have hI : Measurable I := Finset.measurable_sum _ fun i _ => by
    refine Measurable.ite ?_ measurable_const measurable_const
    rw [Set.ofPred_forall]
    exact .iInter fun k => measurableSet_le (hXm k) (hXm i)
  have h : ∀ᵐ ω ∂μ, ∀ i, I ω = i ↔ ∀ k, X k ω ≤ X i ω := by
    filter_upwards [huniq] with ω ⟨a, ha, hu⟩ i
    have e : ∀ b, (∀ k, X k ω ≤ X b ω) ↔ b = a := fun b => ⟨hu b, fun h => h ▸ ha⟩
    simp [I, e, eq_comm]
  have hb := bound_of_wins hn hX ⟨hI, h.mono fun ω h => (h _).1 rfl⟩ j
  have hp : winProb μ I = peakProb μ X :=
    funext fun i => measureReal_congr (h.mono fun ω h => propext (h i))
  rw [hp] at hb
  have := mul_le_of_le_one_left (Real.sqrt_nonneg (∑ i, variance (X i) μ))
    (Real.sqrt_le_one.2 (sub_le_self 1 (show (0 : ℝ) ≤ 1 / n by positivity)))
  linarith

private lemma cantelli_bound (hX : ∀ i, MemLp (X i) 2 μ) {I : Ω → Fin n} (hW : Wins μ X I)
    (i : Fin n) (w : Fin n → ℝ) (hw_nonneg : ∀ j, 0 ≤ w j) (hw_sum : ∑ j, w j = 1)
    (hΔ : 0 ≤ (∑ j, w j * mean μ X j) - mean μ X i) :
    winProb μ I i * ((∑ j, w j * mean μ X j) - mean μ X i) ^ 2 ≤
      (1 - winProb μ I i) * variance (contrast X w i) μ := by
  have hE : MeasurableSet {ω | I ω = i} := hW.1 (measurableSet_singleton i)
  have hZ : MemLp (contrast X w i) 2 μ := memLp_finsetSum _ fun j _ => (hX j).const_mul _
  have hZi : ∫ ω, contrast X w i ω ∂μ = (∑ j, w j * mean μ X j) - mean μ X i := by
    unfold contrast mean
    rw [integral_finsetSum _ fun j _ => ((hX j).integrable one_le_two).const_mul _]
    simp only [integral_const_mul]
    simp [sub_mul]
  have hle : ∫ ω, {ω | I ω = i}.indicator 1 ω * contrast X w i ω ∂μ ≤ 0 := by
    refine integral_nonpos_of_ae ?_
    filter_upwards [hW.2] with ω hω
    by_cases h : I ω = i
    · have := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
        mul_le_mul_of_nonneg_left (h ▸ hω j) (hw_nonneg j)
      rw [← Finset.sum_mul, hw_sum, one_mul] at this
      simpa [h, contrast, sub_mul] using this
    · simp [h]
  have hcs := covariance_sq_le_mul_variance (indicator_memLp_two (μ := μ) hE) hZ
  rw [variance_indicator_one hE, covariance_indicator_one hE hZ, hZi] at hcs
  have hp : 0 ≤ winProb μ I i := measureReal_nonneg
  unfold winProb at hp ⊢
  obtain h | h := hp.eq_or_lt
  · simp [← h, variance_nonneg]
  · refine le_of_mul_le_mul_left ?_ h
    have := mul_nonneg_of_nonpos_of_nonpos hle
      (sub_nonpos.2 (hle.trans (mul_nonneg zero_le_two (mul_nonneg hp hΔ))))
    nlinarith

private lemma contrast_variance_indep (hX : ∀ i, MemLp (X i) 2 μ)
    (i : Fin n) (w : Fin n → ℝ) (hIndep : iIndepFun X μ) :
    variance (contrast X w i) μ =
      ∑ j, (w j - (if j = i then 1 else 0)) ^ 2 * variance (X j) μ := by
  let c : Fin n → ℝ := fun j => w j - if j = i then 1 else 0
  have heq : contrast X w i = ∑ j, fun ω => c j * X j ω := by
    ext ω; simp [contrast, c]
  rw [heq, IndepFun.variance_sum (fun j _ => (hX j).const_mul (c j)) fun j _ k _ h =>
    (hIndep.indepFun h).comp (measurable_const_mul (c j)) (measurable_const_mul (c k))]
  exact Finset.sum_congr rfl fun j _ => variance_const_mul _ _ _

theorem OMA.solution : type_of% @OMA.S_mo_99313.main := by
  exact ⟨fun μ _ n hn X hX => ⟨peakProb_bound hn hX, fun I hW => ⟨bound_of_wins hn hX hW,
    fun i w h0 h1 hΔ => ⟨cantelli_bound hX hW i w h0 h1 hΔ, contrast_variance_indep hX i w⟩⟩⟩,
    sharpness_witness⟩

end
