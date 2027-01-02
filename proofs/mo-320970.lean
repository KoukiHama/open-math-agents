import OMAStatements.S_mo_320970

/-! Disproof of the converse, with `p = 1` (the example of the MathOverflow answer).
`X` takes the value `2 ^ (n + 1)` with probability `2⁻¹ ^ (n + 1)`, and `Y = U⁻¹` with `U`
uniform on `[1, 2]` (density `y ^ (-2)` on `[1/2, 1]`). Then `P(XY > t) = 1 / t` for `t ≥ 1`
and `E[Y] = log 2`, so (iii) holds with `C = 1 / log 2`, while `t * P(X > t)` equals `c` at
`t = c * 2 ^ k` for every `1 ≤ c < 2`, so (i) fails for every `C`. -/

section

open MeasureTheory Filter Topology

/-- Law of `X`: the atom `2 ^ (n + 1)` carries mass `2⁻¹ ^ (n + 1)`. -/
noncomputable def muX : Measure ℝ :=
  Measure.sum fun n : ℕ => (2⁻¹ : ENNReal) ^ (n + 1) • .dirac ((2 : ℝ) ^ (n + 1))

/-- Law of `Y = U⁻¹` with `U` uniform on `[1, 2]`, i.e. density `y ^ (-2)` on `[1/2, 1]`. -/
noncomputable def nuY : Measure ℝ :=
  (volume.restrict (Set.Icc 1 2)).map Inv.inv

theorem tail_sum (m : ℕ) (f : ℕ → ENNReal) (hf : ∀ n, m ≤ n → f n = 2⁻¹ ^ (n + 1)) :
    ∑' n, f n = (∑ n ∈ Finset.range m, f n) + 2⁻¹ ^ m := by
  rw [← ENNReal.summable.sum_add_tsum_nat_add' (k := m)]
  simp [hf _ (Nat.le_add_left m _), add_right_comm _ m, pow_add _ _ m, ENNReal.tsum_mul_right,
    ENNReal.tsum_geometric_add_one, ENNReal.inv_mul_cancel]

theorem muX_apply (s : Set ℝ) (hs : MeasurableSet s) :
    muX s = ∑' n : ℕ, 2⁻¹ ^ (n + 1) * s.indicator 1 ((2 : ℝ) ^ (n + 1)) := by
  simp [muX, Measure.sum_apply _ hs, hs]

instance muX_prob : IsProbabilityMeasure muX :=
  ⟨by simp [muX_apply _ .univ, ENNReal.tsum_geometric_add_one, ENNReal.inv_mul_cancel]⟩

theorem muX_Ioi (c : ℝ) (k : ℕ) (h1 : 1 ≤ c) (h2 : c < 2) :
    muX (Set.Ioi (c * 2 ^ k)) = 2⁻¹ ^ k := by
  have h (n : ℕ) : c * 2 ^ k < 2 ^ (n + 1) ↔ k ≤ n := by
    have p : (0 : ℝ) < 2 ^ k := by positivity
    refine ⟨fun h => Nat.lt_succ_iff.1 ((pow_lt_pow_iff_right₀ (one_lt_two (α := ℝ))).1
      ((le_mul_of_one_le_left p.le h1).trans_lt h)), fun h =>
      lt_of_lt_of_le ?_ (pow_le_pow_right₀ one_le_two (Nat.succ_le_succ h))⟩
    rw [pow_succ']
    exact mul_lt_mul_of_pos_right h2 p
  rw [muX_apply _ measurableSet_Ioi, tail_sum k _ fun n hn => by simp [(h n).2 hn],
    Finset.sum_eq_zero fun n hn => by simp [h, not_le.2 (Finset.mem_range.1 hn)], zero_add]

theorem nuY_apply (s : Set ℝ) (hs : MeasurableSet s) :
    nuY s = volume (Inv.inv ⁻¹' s ∩ Set.Icc 1 2) :=
  (Measure.map_apply measurable_inv hs).trans (Measure.restrict_apply (measurable_inv hs))

instance nuY_prob : IsProbabilityMeasure nuY := ⟨by norm_num [nuY_apply _ .univ]⟩

theorem nuY_null {s : Set ℝ} (hs : MeasurableSet s) (h : ∀ u : ℝ, 1 ≤ u → u⁻¹ ∉ s) :
    nuY s = 0 := by
  rw [nuY_apply s hs]
  exact measure_mono_null (fun u hu => (h u hu.2.1 hu.1).elim) measure_empty

theorem nuY_ac : nuY ≪ volume := by
  refine .mk fun s hs h0 => ?_
  rw [nuY_apply s hs]
  exact measure_mono_null (t := Inv.inv '' (s ∩ {0}ᶜ))
    (fun u hu => ⟨u⁻¹, ⟨hu.1, inv_ne_zero (one_pos.trans_le hu.2.1).ne'⟩, inv_inv u⟩)
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (differentiableOn_inv.mono Set.inter_subset_right)
      (measure_mono_null Set.inter_subset_left h0))

theorem nuY_mul (c t : ℝ) : nuY {y | t < c * y} = volume ({u : ℝ | t < c / u} ∩ Set.Icc 1 2) :=
  nuY_apply _ (measurableSet_lt measurable_const (by fun_prop))

theorem prod_tail (t : ℝ) (ht : 1 ≤ t) :
    ((muX.prod nuY) {z : ℝ × ℝ | t < z.1 * z.2}).toReal = t⁻¹ := by
  obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near ht one_lt_two
  have t0 : 0 < t := by linarith
  have mid : {u : ℝ | t < 2 ^ (k + 1) / u} ∩ Set.Icc 1 2 = Set.Ico 1 (2 ^ (k + 1) / t) := by
    ext u
    exact ⟨fun ⟨h, hu, _⟩ => ⟨hu, (lt_div_comm₀ t0 (one_pos.trans_le hu)).1 h⟩,
      fun ⟨hu, h⟩ => ⟨(lt_div_comm₀ (one_pos.trans_le hu) t0).1 h, hu,
        h.le.trans ((div_le_iff₀ t0).2 (by rw [pow_succ']; linarith))⟩⟩
  rw [Measure.prod_apply (measurableSet_lt measurable_const (by fun_prop)), muX,
    lintegral_sum_measure]
  simp only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  change (∑' n : ℕ, 2⁻¹ ^ (n + 1) * nuY {y | t < 2 ^ (n + 1) * y}).toReal = _
  rw [tail_sum (k + 1) _ fun n hn => by
    rw [nuY_mul, Set.inter_eq_right.2 fun u hu => ?_]
    · norm_num
    · refine (lt_div_iff₀ (one_pos.trans_le hu.1)).2 (lt_of_lt_of_le ?_
        (pow_le_pow_right₀ one_le_two (Nat.succ_le_succ hn)))
      rw [pow_succ]
      nlinarith [hu.2]]
  rw [Finset.sum_range_succ, Finset.sum_eq_zero fun n hn => by
    rw [nuY_null (measurableSet_lt measurable_const (by fun_prop)) fun _ hu =>
      not_lt.2 ((mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hu)).trans
        ((pow_le_pow_right₀ one_le_two (Finset.mem_range.1 hn)).trans hk1)), mul_zero]]
  rw [nuY_mul, mid, Real.volume_Ico, zero_add]
  have := sub_nonneg.2 ((one_le_div t0).2 hk2.le)
  simp (disch := finiteness) [ENNReal.toReal_add, ENNReal.toReal_ofReal this]
  field_simp
  ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_320970.main) := by
  intro h
  have hi := h 1 one_pos muX nuY muX_prob nuY_prob
    (by simp [muX_apply _ measurableSet_Iio])
    (nuY_null measurableSet_Iio fun _ hu => not_lt.2 (inv_nonneg.2 (zero_le_one.trans hu)))
    nuY_ac
    (fun q _ => tendsto_const_nhds.congr' <| (eventually_ge_atTop 1).mono fun t ht => by
      simp [nuY_null measurableSet_Ioi fun u hu => not_lt.2 ((inv_le_one_of_one_le₀ hu).trans ht)])
    (Real.log 2)⁻¹ (by
      rw [show ∫ y, y ^ (1 : ℝ) ∂nuY = Real.log 2 by
        rw [nuY, integral_map (by fun_prop) (by fun_prop), integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le one_le_two]
        simp, inv_mul_cancel₀ (Real.log_pos one_lt_two).ne']
      exact tendsto_const_nhds.congr' <| (eventually_ge_atTop 1).mono fun t ht => by
        simp [prod_tail t ht, (one_pos.trans_le ht).ne'])
  have key := fun c (h1 : 1 ≤ c) (h2 : c < 2) => tendsto_const_nhds_iff.1 ((hi.comp
    ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).const_mul_atTop (one_pos.trans_le h1))).congr
    fun k => show _ = c by simp [muX_Ioi c k h1 h2])
  linarith [key 1 le_rfl one_lt_two, key (3 / 2) (by norm_num) (by norm_num)]

end
