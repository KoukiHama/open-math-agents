import OMAStatements.S_oeis_a226896

-- Problem: A226896: reciprocal harmonic-number error limit
-- Upstream: statements/oeis-a226896.lean (declaration OMA.S_oeis_a226896.main)
-- Credit: @cgaray

open Filter Topology Real in
theorem OMA.solution : type_of% @OMA.S_oeis_a226896.main := by
  have hinv := tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)
  let g : ℝ → ℝ := fun y => y⁻¹/2 - y⁻¹^2/12
  let e : ℕ → ℝ := fun n => harmonic n - eulerMascheroniConstant - log n - g n
  have he : Tendsto e atTop (𝓝 0) := by
    simpa [e, g, sub_right_comm] using (tendsto_harmonic_sub_log.sub_const eulerMascheroniConstant).sub
      ((hinv.div_const 2).sub ((hinv.pow 2).div_const 12))
  have hb : ∀ n ≥ 1, |e n| - (n:ℝ)⁻¹^3 ≤ 0 := by
    intro n hn
    refine (ge_of_tendsto (he.abs.sub (hinv.pow 3))
      ((eventually_ge_atTop n).mono fun m hm => Nat.le_induction le_rfl (fun k hk ih => ih.trans ?_) m hm)).trans_eq (by simp)
    have hk1 : (1:ℝ) ≤ k := mod_cast hn.trans hk
    set x := (k+1:ℝ)⁻¹ with hx
    have hx0 : 0 < x := by positivity
    have h := abs_log_sub_add_sum_range_le (x := x)
      (abs_lt.2 ⟨by linarith, inv_lt_one_of_one_lt₀ (by linarith)⟩) 3
    rw [abs_of_pos hx0, show 1 - x = k/(k+1) by rw [hx]; field_simp; ring,
      log_div (by positivity) (by positivity), abs_le] at h
    norm_num [Finset.sum_range_succ] at h
    have h1 : 0 ≤ g k - g (k+1) - x^2/2 - x^3/3 := by
      simp [g, x]; field_simp; nlinarith
    have h2 : x^4/(k/(k+1)) + (g k - g (k+1) - x^2/2 - x^3/3) ≤ (k:ℝ)⁻¹^3 - x^3 := by
      simp [g, x]; field_simp; nlinarith
    suffices |e k - e (k+1)| ≤ (k:ℝ)⁻¹^3 - x^3 by
      push_cast; linarith [abs_sub_abs_le_abs_sub (e k) (e (k+1))]
    simp only [e, harmonic_succ, abs_le]; push_cast; constructor <;> linarith
  have hw : Tendsto (fun n : ℕ => (n:ℝ)^2 * e n) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ((eventually_ge_atTop 1).mono fun n hn => ?_) hinv
    have := hb n hn
    norm_num
    field_simp at this ⊢; linarith
  have h := ((hw.const_mul 24).const_sub 2).div ((hinv.const_sub 6).add ((hw.mul hinv).const_mul 12))
    (by norm_num)
  norm_num at h
  refine h.congr' ((eventually_ne_atTop 0).mono fun n hn => ?_)
  have := eulerMascheroniConstant_lt_eulerMascheroniSeq' n
  rw [eulerMascheroniSeq', if_neg hn] at this
  have hd := (sub_pos.2 this).ne'
  rw [sub_right_comm] at hd
  simp only [e, Pi.div_apply]
  generalize (harmonic n : ℝ) - _ - _ = d at hd ⊢
  rw [show 6 - (n:ℝ)⁻¹ + 12 * (n^2 * (d - g n) * (n:ℝ)⁻¹) = 12*n*d by simp [g]; field_simp; ring]
  simp [g]; field_simp
  ring
