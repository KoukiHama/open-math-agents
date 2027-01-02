import OMAReductions.R_wp_fatou_conjecture_R1

section
open OMA.S_wp_fatou_conjecture Filter Topology Metric Function

private lemma contDiff_quadIter (p : ℕ) :
    ContDiff ℂ 1 fun q : ℂ × ℂ => (quadMap q.1)^[p] q.2 := by
  induction p with
  | zero => exact contDiff_snd
  | succ p ih =>
    simp only [iterate_succ_apply']
    exact (ih.pow 2).add contDiff_fst

private lemma continuous_quadIter (p : ℕ) (z : ℂ) : Continuous fun c => (quadMap c)^[p] z :=
  (contDiff_quadIter p).continuous.comp₂ continuous_id continuous_const

private lemma quadIter_escape {c w : ℂ} (h3 : 3 ≤ ‖w‖) (hc : ‖c‖ + 1 ≤ ‖w‖) (m : ℕ) :
    ‖w‖ + m ≤ ‖(quadMap c)^[m] w‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iterate_succ_apply']
    refine le_trans ?_ (norm_sub_le_norm_add (((quadMap c)^[m] w) ^ 2) c)
    rw [norm_pow]
    push_cast
    nlinarith [sq_nonneg (‖(quadMap c)^[m] w‖ - 3)]

theorem OMA.solution : OMA.R_wp_fatou_conjecture_R1.H1 := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro c (hesc | ⟨p, z, ⟨hp, hfix, -, hmult⟩, j, horb⟩)
  · obtain ⟨k, hk⟩ := ((tendsto_norm_atTop_iff_cobounded.2 hesc).eventually_gt_atTop (‖c‖ + 3)).exists
    filter_upwards [(continuous_quadIter k 0).norm.continuousAt.eventually_const_lt hk,
      continuous_norm.continuousAt.eventually_lt_const (lt_add_one ‖c‖)] with a ha hac
    refine Or.inl (tendsto_norm_atTop_iff_cobounded.1 ((tendsto_add_atTop_iff_nat k).1 ?_))
    refine tendsto_atTop_mono (fun m => ?_) tendsto_natCast_atTop_atTop
    rw [iterate_add_apply]
    refine le_trans (le_add_of_nonneg_left (norm_nonneg _)) (quadIter_escape ?_ ?_ m) <;>
      linarith [norm_nonneg c]
  · obtain ⟨q, hmq, hq1⟩ := exists_between (show ‖deriv (quadMap c)^[p] z‖₊ < 1 from hmult)
    have hG := contDiff_quadIter p
    have hD (a w : ℂ) : HasDerivAt (quadMap a)^[p]
        (fderiv ℂ (fun q : ℂ × ℂ => (quadMap q.1)^[p] q.2) (a, w) (0, 1)) w :=
      (hG.differentiable one_ne_zero (a, w)).hasFDerivAt.comp_hasDerivAt w
        ((hasDerivAt_const w a).prodMk (hasDerivAt_id w))
    rw [(hD c z).deriv] at hmq
    obtain ⟨r, hr, hD_le⟩ := nhds_basis_closedBall.eventually_iff.1
      ((((hG.continuous_fderiv one_ne_zero).clm_apply continuous_const).nnnorm.tendsto (c, z)).eventually_lt_const hmq)
    obtain ⟨k, hk⟩ := (horb.eventually (ball_mem_nhds z hr)).exists
    have h1 := (continuous_quadIter p z).tendsto c
    rw [hfix] at h1
    filter_upwards [closedBall_mem_nhds c hr,
      h1.eventually (closedBall_mem_nhds z (mul_pos (sub_pos.2 (show (q : ℝ) < 1 from hq1)) hr)),
      (continuous_quadIter (j + p * k) 0).tendsto c (closedBall_mem_nhds_of_mem hk)] with a ha haz horb'
    have hlip : LipschitzOnWith q (quadMap a)^[p] (closedBall z r) :=
      (convex_closedBall z r).lipschitzOnWith_of_nnnorm_hasDerivWithin_le (fun w _ => (hD a w).hasDerivWithinAt)
        fun w hw => (hD_le (x := (a, w)) (max_le ha hw : dist (a, w) (c, z) ≤ r)).le
    have hmaps : Set.MapsTo (quadMap a)^[p] (closedBall z r) (closedBall z r) := fun w hw => by
      have h2 := hlip.dist_le_mul w hw z (mem_closedBall_self hr.le)
      have h3 := mul_le_mul_of_nonneg_left (mem_closedBall.1 hw) q.coe_nonneg
      exact (dist_triangle _ ((quadMap a)^[p] z) _).trans (by linarith)
    obtain ⟨y, hy, hfy, htend, -⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete
      hmaps ⟨hq1, hlip.mapsToRestrict hmaps⟩ horb' (edist_ne_top _ _)
    refine Or.inr ⟨p, y, ⟨hp, hfy, (hD a y).differentiableAt, ?_⟩, j + p * k, htend.congr fun m => ?_⟩
    · rw [(hD a y).deriv]
      exact (hD_le (x := (a, y)) (max_le ha hy : dist (a, y) (c, z) ≤ r)).trans hq1
    · rw [← iterate_mul, ← iterate_add_apply, add_comm (p * m)]

end
