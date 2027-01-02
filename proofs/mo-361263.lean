import OMAStatements.S_mo_361263
import Mathlib

/-!
Disproof for MathOverflow 361263, in dimension 3.

Ω is the open unit ball of the l^1 norm in R^3 (an octahedron, a bounded Lipschitz domain).
Fix a smooth bump Ψ with Ψ = 1 near 0 and support in the ball of radius 2. Put a_k = 4^(-k),
c_k = (1 - a_k) e_0 and b_k(x) = Ψ(8 (x - c_k) / a_k), supported in the closed ball T_k of
centre c_k and radius a_k / 4. The T_k are pairwise disjoint, contained in Ω, and accumulate
only at the boundary point e_0. The function u = sum of the b_k is smooth in Ω (the sum is
locally finite there), the finite sums are test functions, and since
∫ |∇ b_k|^2 ≤ C a_k^(-2) vol(T_k) = C' a_k is summable, the finite sums converge to u in H^1.
But for every w with |w| ≤ 2 the points c_k + (a_k / 8) w lie in T_k, tend to e_0, and u takes the
value Ψ(w) there (1 for w = 0, 0 for w = 2 e_0), so u has no continuous extension to the closure.
-/

namespace OMA.P361263

open Filter Topology Metric Set MeasureTheory
open scoped ContDiff

abbrev E := EuclideanSpace ℝ (Fin 3)

noncomputable def Psi : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩

noncomputable def a (k : ℕ) : ℝ := (1 / 4 : ℝ) ^ k

noncomputable def e0 : E := EuclideanSpace.single 0 1

noncomputable def cen (k : ℕ) : E := (1 - a k) • e0

noncomputable def b (k : ℕ) (x : E) : ℝ := Psi ((a k / 8)⁻¹ • (x - cen k))

def T (k : ℕ) : Set E := closedBall (cen k) (a k / 4)

def Om : Set E := {x | ∑ i, |x i| < 1}

theorem a_pos (k : ℕ) : 0 < a k := by unfold a; positivity

theorem a_anti {k l : ℕ} (h : k ≤ l) : a l ≤ a k :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

theorem a_le_one (k : ℕ) : a k ≤ 1 := (a_anti k.zero_le).trans_eq (pow_zero _)

theorem a_lt {k l : ℕ} (h : k < l) : a l ≤ a k / 4 :=
  (a_anti h).trans_eq (by unfold a; rw [pow_succ]; ring)

theorem a_tendsto : Tendsto a atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem coord0 {k : ℕ} {x : E} (hx : x ∈ T k) : |x 0 - (1 - a k)| ≤ a k / 4 := by
  simpa [cen, e0] using (PiLp.norm_apply_le (x - cen k) 0).trans (mem_closedBall_iff_norm.1 hx)

theorem T_disj {k l : ℕ} {x : E} (hk : x ∈ T k) (hl : x ∈ T l) : k = l := by
  have h1 := abs_le.1 (coord0 hk)
  have h2 := abs_le.1 (coord0 hl)
  rcases lt_trichotomy k l with h | h | h
  · linarith [a_lt h, a_pos k, h1.2, h2.1]
  · exact h
  · linarith [a_lt h, a_pos l, h1.1, h2.2]

theorem T_sub (k : ℕ) : T k ⊆ Om := fun x hx => by
  have h (i) : |x i| ≤ |cen k i| + a k / 4 := sub_le_iff_le_add'.1 <|
    (abs_sub_abs_le_abs_sub _ _).trans <| (PiLp.norm_apply_le (x - cen k) i).trans <|
      mem_closedBall_iff_norm.1 hx
  refine (Finset.sum_le_sum fun i _ => h i).trans_lt ?_
  simp [Fin.sum_univ_three, cen, e0, abs_of_nonneg (sub_nonneg.2 (a_le_one k))]
  linarith [a_pos k]

theorem b_smooth (k : ℕ) : ContDiff ℝ ∞ (b k) := Psi.contDiff.comp (by fun_prop)

theorem b_zero (k : ℕ) (x : E) (hx : x ∉ T k) : b k x = 0 := by
  have := a_pos k
  rw [T, mem_closedBall_iff_norm, not_le] at hx
  refine Psi.zero_of_le_dist ?_
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div,
    le_div_iff₀ (by positivity)]
  show 2 * (a k / 8) ≤ _
  linarith

theorem fderiv_zero (k : ℕ) (x : E) (hx : x ∉ T k) : fderiv ℝ (b k) x = 0 :=
  fderiv_of_notMem_tsupport ℝ fun h => hx <|
    closure_minimal (Function.support_subset_iff'.2 (b_zero k)) isClosed_closedBall h

theorem fderiv_le : ∃ M : ℝ, ∀ k x, ‖fderiv ℝ (b k) x‖ ≤ M / a k := by
  obtain ⟨M, hM⟩ := ((Psi.contDiff (n := 1)).continuous_fderiv (by simp))
    |>.bounded_above_of_compact_support (Psi.hasCompactSupport.fderiv (𝕜 := ℝ))
  refine ⟨8 * M, fun k x => ?_⟩
  have := a_pos k
  have h : fderiv ℝ (b k) x = (a k / 8)⁻¹ • fderiv ℝ Psi ((a k / 8)⁻¹ • (x - cen k)) :=
    (fderiv_comp_sub (f := fun y => Psi ((a k / 8)⁻¹ • y)) (cen k)).trans (fderiv_comp_smul _)
  rw [h, norm_smul, inv_div, Real.norm_of_nonneg (by positivity), mul_div_right_comm]
  exact mul_le_mul_of_nonneg_left (hM _) (by positivity)

/-- Continuous functions supported in the disjoint balls T_k with the natural size: the finite
sums converge in L^2(Ω) to the pointwise sum. -/
theorem key {F : Type*} [NormedAddCommGroup F] (f : ℕ → E → F) (B : ℝ)
    (hf : ∀ k, Continuous (f k)) (h0 : ∀ k x, x ∉ T k → f k x = 0)
    (hB : ∀ k x, ‖f k x‖ ≤ B / a k) :
    Tendsto (fun n => ∫⁻ x in Om, ‖(∑ k ∈ Finset.range n, f k x) - ∑' k, f k x‖ₑ ^ 2)
      atTop (𝓝 0) := by
  have hdisj : ∀ x k l, f k x ≠ 0 → f l x ≠ 0 → k = l := fun x k l hk hl =>
    T_disj (by_contra fun h => hk (h0 k x h)) (by_contra fun h => hl (h0 l x h))
  have hc : ∀ k, ∫⁻ x in Om, ‖f k x‖ₑ ^ 2
      ≤ ENNReal.ofReal (B ^ 2 / 64 * a k) * volume (ball (0 : E) 1) := by
    intro k
    have := a_pos k
    have h1 : (fun x => ‖f k x‖ₑ ^ 2) ≤ (T k).indicator fun _ => ENNReal.ofReal ((B / a k) ^ 2) :=
      le_indicator (fun x _ => by
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hB k x) 2))
        fun x hx => by simp [h0 k x hx]
    refine (setLIntegral_le_lintegral _ _).trans <| (lintegral_mono h1).trans <|
      (lintegral_indicator_const_le _ _).trans_eq ?_
    rw [T, Measure.addHaar_closedBall volume (cen k) (by positivity), ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), finrank_euclideanSpace_fin]
    congr 2
    field_simp
    ring
  have hsum : ∑' k, ENNReal.ofReal (B ^ 2 / 64 * a k) * volume (ball (0 : E) 1) ≠ ⊤ := by
    rw [ENNReal.tsum_mul_right]
    have : Summable a := summable_geometric_of_lt_one (by norm_num) (by norm_num)
    exact ENNReal.mul_ne_top (this.mul_left _).tsum_ofReal_ne_top measure_ball_lt_top.ne
  have hpt : ∀ n x, ‖(∑ k ∈ Finset.range n, f k x) - ∑' k, f k x‖ₑ ^ 2
      ≤ ∑' k, ‖f (k + n) x‖ₑ ^ 2 := by
    intro n x
    have hs : Summable fun k => f k x :=
      summable_of_hasFiniteSupport (Set.Subsingleton.finite fun k hk l hl => hdisj x k l hk hl)
    rw [← hs.sum_add_tsum_nat_add n, sub_add_cancel_left, enorm_neg]
    by_cases h : ∃ k, f (k + n) x ≠ 0
    · obtain ⟨k, hk⟩ := h
      rw [tsum_eq_single k]
      · exact ENNReal.le_tsum (f := fun k => ‖f (k + n) x‖ₑ ^ 2) k
      · exact fun l hl => by_contra fun h' => hl (Nat.add_right_cancel (hdisj x _ _ h' hk))
    · push Not at h
      simp [h]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (ENNReal.tendsto_sum_nat_add _ hsum) (fun _ => bot_le) fun n => (lintegral_mono (hpt n)).trans ?_
  rw [lintegral_tsum fun k => ((hf (k + n)).enorm.measurable.pow_const 2).aemeasurable]
  exact ENNReal.tsum_le_tsum fun k => hc (k + n)

noncomputable def u (x : E) : ℝ := ∑' k, b k x

noncomputable def phi (n : ℕ) (x : E) : ℝ := ∑ k ∈ Finset.range n, b k x

theorem phi_smooth (n : ℕ) : ContDiff ℝ ∞ (phi n) := ContDiff.sum fun k _ => b_smooth k

theorem phi_supp (n : ℕ) : HasCompactSupport (phi n) ∧ tsupport (phi n) ⊆ Om := by
  have hK : IsCompact (⋃ k ∈ Finset.range n, T k) :=
    (Finset.range n).isCompact_biUnion fun _ _ => isCompact_closedBall _ _
  have h1 : tsupport (phi n) ⊆ ⋃ k ∈ Finset.range n, T k :=
    closure_minimal (Function.support_subset_iff'.2 fun x hx =>
      Finset.sum_eq_zero fun k hk => b_zero k x fun h => hx (mem_biUnion hk h)) hK.isClosed
  exact ⟨hK.of_isClosed_subset (isClosed_tsupport _) h1,
    h1.trans (iUnion₂_subset fun k _ => T_sub k)⟩

theorem u_val {k : ℕ} {x : E} (hx : x ∈ T k) : u x = b k x :=
  tsum_eq_single k fun l hl => b_zero l x fun h => hl (T_disj h hx)

theorem u_smooth : ContDiffOn ℝ ∞ u Om := by
  intro x hx
  have hx0 : x 0 < 1 := (le_abs_self _).trans_lt <|
    (Finset.single_le_sum (fun i _ => abs_nonneg (x i)) (Finset.mem_univ 0)).trans_lt hx
  obtain ⟨N, hN⟩ :=
    (a_tendsto.eventually_lt_const (show (0 : ℝ) < (1 - x 0) / 2 by linarith)).exists
  refine ((phi_smooth N).contDiffAt.congr_of_eventuallyEq ?_).contDiffWithinAt
  have hc : ContinuousAt (fun z : E => z 0) x := by fun_prop
  filter_upwards [hc.eventually_lt_const (show x 0 < 1 - 5 / 4 * a N by linarith)] with z hz
  refine tsum_eq_sum fun k hk => b_zero k z fun h => ?_
  linarith [(abs_le.1 (coord0 h)).1, a_anti (show N ≤ k by simpa using hk)]

theorem Om_open : IsOpen Om := isOpen_lt (by fun_prop) continuous_const

theorem Om_convex : Convex ℝ Om := by
  have h (i : Fin 3) := (convexOn_univ_norm (E := ℝ)).comp_linearMap
    (PiLp.projₗ (𝕜 := ℝ) 2 (fun _ => ℝ) i)
  simpa [Om, Fin.sum_univ_three] using (((h 0).add (h 1)).add (h 2)).convex_lt 1

theorem Om_bounded : Bornology.IsBounded Om :=
  isBounded_iff_forall_norm_le.2 ⟨1, fun x (hx : ∑ i, |x i| < 1) => by
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_one]
    exact (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _).trans
      (pow_le_one₀ (by positivity) hx.le)⟩

theorem Om_lip : OMA.S_mo_361263.LipschitzBoundary Om := by
  intro p hp
  obtain ⟨i, hi⟩ : ∃ i, p i ≠ 0 := by
    by_contra! h
    obtain rfl : p = 0 := PiLp.ext h
    exact hp.2 (by rw [Om_open.interior_eq]; simp [Om])
  obtain ⟨σ, hσ, hσp⟩ := RCLike.exists_norm_eq_mul_self (p i)
  refine ⟨|p i|, abs_pos.2 hi, EuclideanSpace.single i σ, by simpa using hσ, _,
    fun z => 1 - ‖WithLp.toLp 1 z.ofLp‖, (LipschitzWith.const 1).sub (lipschitzWith_one_norm.comp
      ((PiLp.lipschitzWith_toLp 1 _).comp (PiLp.lipschitzWith_ofLp 2 _))), fun x hx => ?_⟩
  rw [Real.norm_eq_abs] at hσ
  have hσ2 : σ * σ = 1 := by rw [← abs_mul_abs_self, hσ, one_mul]
  have h1 : 0 < σ * x i := by
    have h2 : |σ * (x i - p i)| < |p i| := by
      rw [abs_mul, hσ, one_mul]
      exact (PiLp.norm_apply_le (x - p) i).trans_lt (mem_ball_iff_norm.1 hx)
    have : |p i| = σ * p i := hσp
    linarith [(abs_lt.1 h2).1]
  have h3 : σ * x i = |x i| := by rw [← abs_of_pos h1, abs_mul, hσ, one_mul]
  have h4 : inner ℝ (EuclideanSpace.single i σ) x = σ * x i := by
    simp [EuclideanSpace.inner_single_left]
  have h6 : ∀ j, |(x - (σ * x i) • EuclideanSpace.single i σ) j|
      = |x j| - if j = i then |x i| else 0 := by
    intro j
    by_cases h : j = i <;> simp [h, mul_right_comm σ, hσ2]
  show ∑ j, |x j| < 1 ↔ _
  simp only [h4, PiLp.norm_eq_of_L1, Real.norm_eq_abs, h6, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  constructor <;> intro <;> linarith

end OMA.P361263

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_361263.main) := by
  open OMA.P361263 MeasureTheory Filter Topology in
  intro h
  have hmem : OMA.S_mo_361263.MemH10 Om u := by
    obtain ⟨M, hM⟩ := fderiv_le
    refine ⟨phi, fun x => ∑' k, fderiv ℝ (b k) x, fun n => ⟨phi_smooth n, phi_supp n⟩,
      key b 1 (fun k => (b_smooth k).continuous) b_zero (fun k x => ?_), ?_⟩
    · rw [b, Real.norm_of_nonneg Psi.nonneg]
      exact Psi.le_one.trans ((one_le_div (a_pos k)).2 (a_le_one k))
    · refine (key (fun k => fderiv ℝ (b k)) M (fun k => (b_smooth k).continuous_fderiv (by simp))
        fderiv_zero hM).congr fun n => lintegral_congr fun x => ?_
      rw [show fderiv ℝ (phi n) x = _ from
        fderiv_fun_sum fun k _ => (b_smooth k).differentiable (by simp) x]
  obtain ⟨v, hv, hvu⟩ := h 3 Om Om_open (Om_convex.isConnected ⟨0, by simp [Om]⟩) Om_bounded
    Om_lip u u_smooth hmem
  have H : ∀ w : E, ‖w‖ ≤ 2 → v e0 = Psi w := by
    intro w hw
    have hm k : cen k + (a k / 8) • w ∈ T k := by
      have := a_pos k
      rw [T, mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity)]
      nlinarith
    have hlim : Tendsto (fun k => cen k + (a k / 8) • w) atTop (𝓝 e0) := by
      simpa [cen] using
        ((a_tendsto.const_sub 1).smul_const e0).add ((a_tendsto.div_const 8).smul_const w)
    have hO k := T_sub k (hm k)
    refine tendsto_nhds_unique ((hv e0 (mem_closure_of_tendsto hlim (.of_forall hO))).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hlim, .of_forall fun k => subset_closure (hO k)⟩))
      (tendsto_const_nhds.congr fun k => ?_)
    have := a_pos k
    rw [Function.comp_apply, hvu _ (hO k), u_val (hm k), b, add_sub_cancel_left,
      inv_smul_smul₀ (by positivity)]
  exact one_ne_zero <|
    ((H 0 (by simp)).trans (Psi.one_of_mem_closedBall (by simp [Psi]))).symm.trans <|
    (H ((2 : ℝ) • e0) (by simp [norm_smul, e0])).trans
      (Psi.zero_of_le_dist (by simp [Psi, norm_smul, e0]))
