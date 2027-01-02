import OMAStatements.S_arxiv_1903_05527_c2
import Mathlib

/-!
Proof of arxiv-1903.05527-c2: the expected angular condition number of the tensor rank decomposition is finite for every
rank. The question and the case of rank two are due to C. Beltran, P. Breiding and N. Vannieuwenhoven,
https://arxiv.org/abs/1903.05527 ; the argument below for all ranks is not taken from the paper.

Idea. Cover `σ_r` by finitely many polynomial charts `F : ℝ^m → tensors`, `m = r Σ`: every rank-one tensor is
`λ • (v_1 ⊗ ... ⊗ v_d)` where each `v_k` has one entry equal to `1` and all its other entries `t` in `[-1, 1]`. The
angular part of the summands depends, up to signs, only on the BOUNDED parameters `t`, in a Lipschitz way.
* Critical values of `F` form a null set for the `m`-dimensional Hausdorff measure (`sard`).
* At a regular point choose the `m` coordinates `I` of the target with the largest minor of the Jacobian matrix. Then `F`
  is locally Lipschitz in terms of `F_I`, so the volume of `σ_r` is at most a constant times `|det DF_I| dx` (`piece`).
* By Cramer's rule `κ_ang * |det DF_I|` is at most a constant times the sum of `|det DF_I|` and of the determinants
  `|det DG|`, where `G` is `F_I` with one component replaced by one of the bounded parameters `t_j` (`core`).
* A polynomial map `G : ℝ^m → ℝ^m` has at most `D` preimages over almost every point (`fibre`, by algebraic dependence
  of `m + 1` polynomials in `m` variables). Hence `∫ |det DG| (g ∘ G) ≤ D ∫ g` (`changeVar`). As the replaced component is
  bounded, the Gaussian weight is at most a constant times a Gaussian function of `G`, and every integral is finite.
For the ordinary condition number the replaced component would be unbounded, and the argument fails, as it must.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace ACN

variable {ι : Type} [Fintype ι] [DecidableEq ι] {κ : Type} [Fintype κ] [DecidableEq κ]

theorem eval_aeval_poly {τ : Type} (p : MvPolynomial τ ℝ) (w : τ → Polynomial ℝ) (t : ℝ) :
    (MvPolynomial.aeval w p).eval t = MvPolynomial.eval (fun i => (w i).eval t) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add a b ha hb => simp [ha, hb]
  | mul_X a i ha => simp [ha]

theorem eval_aeval_mv {τ σ : Type} (p : MvPolynomial τ ℝ) (w : τ → MvPolynomial σ ℝ) (x : σ → ℝ) :
    MvPolynomial.eval x (MvPolynomial.aeval w p) =
      MvPolynomial.eval (fun i => MvPolynomial.eval x (w i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | mul_X a i ha => rw [map_mul, map_mul, map_mul, ha, MvPolynomial.aeval_X, MvPolynomial.eval_X]

theorem null_zeros (p : MvPolynomial ι ℝ) (hp : p ≠ 0) :
    volume {x : ι → ℝ | MvPolynomial.eval x p = 0} = 0 := by
  obtain ⟨v, hv⟩ : ∃ v, MvPolynomial.eval v p ≠ 0 := by
    by_contra h
    push Not at h
    exact hp (MvPolynomial.funext (fun x => by simpa using h x))
  have hcont : Continuous (fun x : ι → ℝ => MvPolynomial.eval x p) := MvPolynomial.continuous_eval p
  have hline : ∀ u : ι → ℝ, volume {t : ℝ | MvPolynomial.eval (v + t • u) p = 0} = 0 := by
    intro u
    let q : Polynomial ℝ :=
      MvPolynomial.aeval (fun i => Polynomial.C (v i) + Polynomial.X * Polynomial.C (u i)) p
    have hq : ∀ t, q.eval t = MvPolynomial.eval (v + t • u) p := by
      intro t
      simp only [q]
      rw [eval_aeval_poly]
      congr 2
      ext i
      simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hq0 : q ≠ 0 := by
      intro h
      apply hv
      have := hq 0
      simpa [h] using this.symm
    have : {t : ℝ | MvPolynomial.eval (v + t • u) p = 0} = {t | q.IsRoot t} := by
      ext t; simp [Polynomial.IsRoot, hq]
    rw [this]
    exact (Polynomial.finite_setOfPred_isRoot hq0).measure_zero _
  have hE : MeasurableSet {z : ℝ × (ι → ℝ) | MvPolynomial.eval (v + z.1 • z.2) p = 0} := by
    apply IsClosed.measurableSet
    exact isClosed_eq (hcont.comp (by fun_prop)) continuous_const
  have h0 : (volume.prod volume : Measure (ℝ × (ι → ℝ)))
      {z : ℝ × (ι → ℝ) | MvPolynomial.eval (v + z.1 • z.2) p = 0} = 0 := by
    rw [Measure.prod_apply_symm hE]
    simp only [preimage_ofPred_eq]
    simp [hline]
  have h1 := Measure.ae_ae_of_ae_prod (measure_eq_zero_iff_ae_notMem.1 h0)
  have h2 : ∀ᵐ t : ℝ, t ≠ 0 := by
    have : volume ({0} : Set ℝ) = 0 := by simp
    exact measure_eq_zero_iff_ae_notMem.1 this
  obtain ⟨t, ht, ht0⟩ := (h1.and h2).exists
  have h3 : volume {x : ι → ℝ | MvPolynomial.eval (v + t • x) p = 0} = 0 :=
    measure_eq_zero_iff_ae_notMem.2 ht
  have h4 : {x : ι → ℝ | MvPolynomial.eval (v + t • x) p = 0} =
      (fun x => t • x) ⁻¹' ((fun x => v + x) ⁻¹' {x : ι → ℝ | MvPolynomial.eval x p = 0}) := rfl
  rw [h4, Measure.addHaar_preimage_smul _ ht0, measure_preimage_add] at h3
  rcases mul_eq_zero.1 h3 with h | h
  · exfalso
    rw [ENNReal.ofReal_eq_zero] at h
    have : 0 < |(t ^ Module.finrank ℝ (ι → ℝ))⁻¹| := by positivity
    linarith
  · exact h

/-- The polynomial map with components `f k`. -/
noncomputable def pmap (f : κ → MvPolynomial ι ℝ) (x : ι → ℝ) : κ → ℝ :=
  fun k => MvPolynomial.eval x (f k)

/-- Its Jacobian matrix. -/
noncomputable def jac (f : κ → MvPolynomial ι ℝ) (x : ι → ℝ) : Matrix κ ι ℝ :=
  Matrix.of fun k i => fderiv ℝ (fun z : ι → ℝ => MvPolynomial.eval z (f k)) x (Pi.single i 1)

theorem fibre (g : ι → MvPolynomial ι ℝ) :
    ∃ D : ℕ, ∀ᵐ y : ι → ℝ, {x | pmap g x = y}.encard ≤ D := by
  have key : ∀ j : ι, ∃ P : Polynomial (MvPolynomial ι ℝ), P ≠ 0 ∧
      ∀ x, Polynomial.eval (x j) (P.map (MvPolynomial.eval (pmap g x))) = 0 := by
    intro j
    have h : ¬ AlgebraicIndependent ℝ
        (fun o : Option ι => o.elim (MvPolynomial.X j : MvPolynomial ι ℝ) g) := by
      intro h
      have := h.cardinalMk_le_trdeg
      rw [MvPolynomial.trdeg_of_isDomain] at this
      simp only [Cardinal.mk_fintype, Fintype.card_option, Cardinal.lift_natCast] at this
      have := Nat.cast_le.1 this
      omega
    rw [algebraicIndependent_iff] at h
    push Not at h
    obtain ⟨p, hp, hp0⟩ := h
    refine ⟨MvPolynomial.optionEquivLeft ℝ ι p, by simpa using hp0, fun x => ?_⟩
    rw [← MvPolynomial.optionEquivLeft_elim_eval]
    have h2 := congrArg (MvPolynomial.eval x) hp
    rw [map_zero, eval_aeval_mv] at h2
    rw [← h2]
    congr 2
    ext o
    cases o <;> simp [pmap]
  choose P hP0 hP using key
  refine ⟨∏ j, (P j).natDegree, ?_⟩
  have hae : ∀ j, ∀ᵐ y : ι → ℝ, (P j).map (MvPolynomial.eval y) ≠ 0 := by
    intro j
    obtain ⟨c, hc⟩ : ∃ c, (P j).coeff c ≠ 0 := by
      by_contra h
      push Not at h
      exact hP0 j (Polynomial.ext (by simpa using h))
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (null_zeros _ hc)] with y hy h
    apply hy
    have := congrArg (fun q => Polynomial.coeff q c) h
    simpa using this
  filter_upwards [ae_all_iff.2 hae] with y hy
  have hsub : {x | pmap g x = y} ⊆
      ↑(Fintype.piFinset fun j => ((P j).map (MvPolynomial.eval y)).roots.toFinset) := by
    intro x hx
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro j
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (hy j)]
    have := hP j x
    rw [hx] at this
    exact this
  refine (encard_le_encard hsub).trans ?_
  rw [encard_coe_eq_coe_finsetCard, Fintype.card_piFinset]
  norm_cast
  refine Finset.prod_le_prod' fun j _ => ?_
  exact (Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans Polynomial.natDegree_map_le)

theorem contDiff_eval (p : MvPolynomial ι ℝ) (n : ℕ∞) :
    ContDiff ℝ n (fun z : ι → ℝ => MvPolynomial.eval z p) :=
  contDiffOn_univ.1 (AnalyticOnNhd.contDiffOn (AnalyticOnNhd.eval_mvPolynomial p) uniqueDiffOn_univ)

theorem cont_jac (f : κ → MvPolynomial ι ℝ) : Continuous (jac f) := by
  apply continuous_matrix
  intro k i
  exact ((contDiff_eval (f k) 1).continuous_fderiv (by norm_num)).clm_apply continuous_const

theorem cont_pmap (f : κ → MvPolynomial ι ℝ) : Continuous (pmap f) :=
  continuous_pi fun k => MvPolynomial.continuous_eval (f k)

theorem hasStrict (f : κ → MvPolynomial ι ℝ) (x : ι → ℝ) :
    HasStrictFDerivAt (pmap f) (Matrix.toLin' (jac f x)).toContinuousLinearMap x := by
  rw [hasStrictFDerivAt_pi']
  intro k
  have h := (contDiff_eval (f k) 1).contDiffAt.hasStrictFDerivAt (x := x) (by norm_num)
  have h2 : (ContinuousLinearMap.proj k).comp (Matrix.toLin' (jac f x)).toContinuousLinearMap =
      fderiv ℝ (fun z : ι → ℝ => MvPolynomial.eval z (f k)) x := by
    ext v
    rw [← ContinuousLinearMap.coe_coe (fderiv ℝ _ x), LinearMap.pi_apply_eq_sum_univ _ v]
    simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
      Matrix.toLin'_apply, ContinuousLinearMap.proj_apply, Matrix.mulVec, dotProduct, jac,
      Matrix.of_apply, smul_eq_mul, ContinuousLinearMap.coe_coe]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm]
    congr 2
    ext j
    simp [Pi.single_apply, eq_comm]
  rw [h2]
  exact h

theorem partition {s : Set (ι → ℝ)} (hs : MeasurableSet s) (Q : Set (ι → ℝ) → Prop)
    (hmono : ∀ a b, a ⊆ b → Q b → Q a) (h0 : Q ∅) (h : ∀ x ∈ s, ∃ u ∈ 𝓝 x, Q u) :
    ∃ t : ℕ → Set (ι → ℝ), (∀ n, MeasurableSet (t n)) ∧ (∀ n, Q (t n)) ∧
      Pairwise (Function.onFun Disjoint t) ∧ ⋃ n, t n = s := by
  have h' : ∀ x, ∃ u, IsOpen u ∧ Q u ∧ (x ∈ s → x ∈ u) := by
    intro x
    by_cases hx : x ∈ s
    · obtain ⟨u, hu, hQ⟩ := h x hx
      exact ⟨interior u, isOpen_interior, hmono _ _ interior_subset hQ,
        fun _ => mem_interior_iff_mem_nhds.2 hu⟩
    · exact ⟨∅, isOpen_empty, h0, fun h => absurd h hx⟩
  choose u huo huQ hux using h'
  obtain ⟨T, hTs, hTc, hT⟩ := TopologicalSpace.countable_cover_nhdsWithin (f := u) (s := s)
    (fun x hx => mem_nhdsWithin_of_mem_nhds ((huo x).mem_nhds (hux x hx)))
  rcases T.eq_empty_or_nonempty with rfl | hne
  · refine ⟨fun _ => ∅, by simp, fun _ => h0, fun i j _ => by simp [Function.onFun], ?_⟩
    simp only [mem_empty_iff_false, iUnion_of_empty, iUnion_empty, subset_empty_iff] at hT
    simp [hT]
  · obtain ⟨e, rfl⟩ := hTc.exists_eq_range hne
    have hcov : s ⊆ ⋃ n, u (e n) := by simpa using hT
    refine ⟨fun n => disjointed (fun n => u (e n)) n ∩ s, ?_, ?_, ?_, ?_⟩
    · intro n
      exact (MeasurableSet.disjointed (fun n => (huo (e n)).measurableSet) n).inter hs
    · intro n
      exact hmono _ _ (inter_subset_left.trans (disjointed_subset _ _)) (huQ (e n))
    · intro i j hij
      exact (disjoint_disjointed (fun n => u (e n)) hij).mono inter_subset_left inter_subset_left
    · rw [← iUnion_inter, iUnion_disjointed]
      exact inter_eq_right.2 hcov

theorem local_compare {E G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f : E → G} {P : E → H} {L : E →L[ℝ] G} {R : E →L[ℝ] H} {x : E}
    (hf : HasStrictFDerivAt f L x) (hP : HasStrictFDerivAt P R x) {a c : ℝ} (ha : 0 ≤ a)
    (hc : 0 < c) (h1 : ∀ v, ‖L v‖ ≤ a * ‖R v‖) (h2 : ∀ v, c * ‖v‖ ≤ ‖R v‖) :
    ∃ u ∈ 𝓝 x, ∀ y ∈ u, ∀ z ∈ u, ‖f y - f z‖ ≤ (a + 1) * ‖P y - P z‖ := by
  set ε := c / (2 * (a + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have e1 := hf.isLittleO.def hε0
  have e2 := hP.isLittleO.def hε0
  have e3 := e1.and e2
  rw [nhds_prod_eq] at e3
  obtain ⟨u, hu, h⟩ := Filter.mem_prod_self_iff.1 e3
  refine ⟨u, hu, fun y hy z hz => ?_⟩
  obtain ⟨k1, k2⟩ := h (mk_mem_prod hy hz)
  simp only at k1 k2
  have l1 : ‖f y - f z‖ ≤ ‖L (y - z)‖ + ε * ‖y - z‖ := by
    have := norm_add_le (f y - f z - L (y - z)) (L (y - z))
    rw [sub_add_cancel] at this
    linarith
  have l2 : ‖R (y - z)‖ ≤ ‖P y - P z‖ + ε * ‖y - z‖ := by
    have := norm_sub_le (P y - P z) (P y - P z - R (y - z))
    rw [sub_sub_cancel] at this
    linarith
  have l3 := h1 (y - z)
  have l4 := h2 (y - z)
  have hw := norm_nonneg (y - z)
  have hεc : ε * (2 * (a + 1)) = c := by rw [hε]; field_simp
  have hεle : ε ≤ c / 2 := by nlinarith
  have l5 : c / 2 * ‖y - z‖ ≤ ‖P y - P z‖ := by nlinarith
  have l6 : (a + 1) * ε * ‖y - z‖ ≤ ‖P y - P z‖ := by
    have : (a + 1) * ε = c / 2 := by linarith
    rw [this]; exact l5
  have l7 : a * ‖R (y - z)‖ ≤ a * (‖P y - P z‖ + ε * ‖y - z‖) := mul_le_mul_of_nonneg_left l2 ha
  nlinarith

theorem inj_lower {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (T : (ι → ℝ) →L[ℝ] H) (hT : ∀ v, T v = 0 → v = 0) : ∃ c > 0, ∀ v, c * ‖v‖ ≤ ‖T v‖ := by
  obtain ⟨K, hK, h⟩ := LinearMap.exists_antilipschitzWith (T : (ι → ℝ) →ₗ[ℝ] H)
    (LinearMap.ker_eq_bot'.2 hT)
  refine ⟨(K : ℝ)⁻¹, by positivity, fun v => ?_⟩
  have := h.le_mul_dist v 0
  simp only [dist_zero_right, map_zero] at this
  rw [inv_mul_le_iff₀ (by positivity)]
  exact this

theorem changeVar (g : ι → MvPolynomial ι ℝ) (φ : (ι → ℝ) → ℝ≥0∞) (hφ : Measurable φ) :
    ∃ D : ℕ, ∫⁻ x, ENNReal.ofReal |(jac g x).det| * φ (pmap g x) ≤ D * ∫⁻ y, φ y := by
  obtain ⟨D, hD⟩ := fibre g
  refine ⟨D, ?_⟩
  set U := {x : ι → ℝ | (jac g x).det ≠ 0} with hU
  have hUo : IsOpen U := isOpen_ne_fun (cont_jac g).matrix_det continuous_const
  obtain ⟨t, htm, htQ, htd, htU⟩ := partition hUo.measurableSet (fun s => InjOn (pmap g) s)
    (fun a b hab h => h.mono hab) (injOn_empty _) (by
      intro x hx
      have hinj : ∀ v, (Matrix.toLin' (jac g x)).toContinuousLinearMap v = 0 → v = 0 := by
        intro v hv
        by_contra hne
        exact hx (Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, hne, by simpa using hv⟩)
      obtain ⟨c, hc, h⟩ := inj_lower _ hinj
      obtain ⟨u, hu, h3⟩ := local_compare (f := fun z : ι → ℝ => z)
        (L := ContinuousLinearMap.id ℝ (ι → ℝ)) (hasStrictFDerivAt_id x) (hasStrict g x)
        (a := c⁻¹) (by positivity) hc (fun v => by
          rw [← div_eq_inv_mul, le_div_iff₀ hc, mul_comm]; exact h v) h
      refine ⟨u, hu, fun y hy z hz hyz => ?_⟩
      have := h3 y hy z hz
      rw [hyz, sub_self, norm_zero, mul_zero] at this
      exact sub_eq_zero.1 (norm_le_zero_iff.1 this))
  have hder : ∀ n, ∀ x ∈ t n, HasFDerivWithinAt (pmap g)
      (Matrix.toLin' (jac g x)).toContinuousLinearMap (t n) x :=
    fun n x _ => (hasStrict g x).hasFDerivAt.hasFDerivWithinAt
  have hdet : ∀ x, ((Matrix.toLin' (jac g x)).toContinuousLinearMap).det = (jac g x).det := by
    intro x
    simp [ContinuousLinearMap.det]
  have him : ∀ n, MeasurableSet (pmap g '' t n) := fun n =>
    measurable_image_of_fderivWithin (htm n) (hder n) (htQ n)
  have e1 : ∫⁻ x, ENNReal.ofReal |(jac g x).det| * φ (pmap g x) =
      ∫⁻ x in U, ENNReal.ofReal |(jac g x).det| * φ (pmap g x) := by
    rw [← lintegral_indicator hUo.measurableSet]
    congr 1
    ext x
    by_cases hx : x ∈ U
    · simp [hx]
    · have : (jac g x).det = 0 := by simpa [hU] using hx
      simp [hx, this]
  rw [e1, ← htU, lintegral_iUnion htm htd]
  have e2 : ∀ n, ∫⁻ x in t n, ENNReal.ofReal |(jac g x).det| * φ (pmap g x) =
      ∫⁻ y, (pmap g '' t n).indicator φ y := by
    intro n
    rw [lintegral_indicator (him n),
      lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (htm n) (hder n) (htQ n)]
    simp [hdet]
  simp_rw [e2]
  rw [← lintegral_tsum (fun n => (hφ.indicator (him n)).aemeasurable),
    ← lintegral_const_mul _ hφ]
  refine lintegral_mono_ae ?_
  filter_upwards [hD] with y hy
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun F => ?_
  classical
  have e3 : ∑ n ∈ F, (pmap g '' t n).indicator φ y =
      ((F.filter fun n => y ∈ pmap g '' t n).card : ℝ≥0∞) * φ y := by
    rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases h : y ∈ pmap g '' t n
    · simp only [indicator_of_mem h, if_pos h]
    · simp only [indicator_of_notMem h, if_neg h]
  rw [e3]
  gcongr
  have hfin : {x | pmap g x = y}.Finite := finite_of_encard_le_coe hy
  have h5 : (F.filter fun n => y ∈ pmap g '' t n).card ≤ hfin.toFinset.card := by
    have hch : ∀ n, ∃ x, y ∈ pmap g '' t n → x ∈ t n ∧ pmap g x = y := by
      intro n
      by_cases h : y ∈ pmap g '' t n
      · obtain ⟨x, hx, hxy⟩ := h
        exact ⟨x, fun _ => ⟨hx, hxy⟩⟩
      · exact ⟨0, fun h' => absurd h' h⟩
    choose w hw using hch
    refine Finset.card_le_card_of_injOn w ?_ ?_
    · intro n hn
      have := hw n (Finset.mem_filter.1 hn).2
      simpa using this.2
    · intro n hn m hm hnm
      by_contra hne
      have h1 := (hw n (Finset.mem_filter.1 hn).2).1
      have h2 := (hw m (Finset.mem_filter.1 hm).2).1
      rw [hnm] at h1
      exact (disjoint_left.1 (htd hne)) h1 h2
  rw [hfin.encard_eq_coe_toFinset_card] at hy
  exact h5.trans (by exact_mod_cast hy)

theorem cramer_id (A : Matrix ι ι ℝ) (b v : ι → ℝ) :
    (b ⬝ᵥ v) * A.det = ∑ i, (A.updateRow i b).det * (A.mulVec v) i := by
  have h := Matrix.mulVec_cramer A.transpose b
  have h2 := congrArg (fun w => w ⬝ᵥ v) h
  simp only [Matrix.mulVec_transpose, Matrix.det_transpose, smul_dotProduct, smul_eq_mul] at h2
  rw [mul_comm, ← h2, ← Matrix.dotProduct_mulVec]
  simp [dotProduct, Matrix.cramer_transpose_apply]

theorem exists_minor (M : Matrix κ ι ℝ) (hM : ∀ v, M.mulVec v = 0 → v = 0) :
    ∃ I : ι → κ, (M.submatrix I id).det ≠ 0 := by
  have hr : M.rank = Fintype.card ι := by
    rw [Matrix.rank]
    have : Function.Injective M.mulVecLin := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro v hv
      exact hM v (by simpa using hv)
    rw [LinearMap.finrank_range_of_inj this]
    simp
  rw [Matrix.rank_eq_finrank_span_row] at hr
  obtain ⟨f, hf, -, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (range M.row)
  choose k hk using hf
  let e : ι ≃ Fin (Module.finrank ℝ (Submodule.span ℝ (range M.row))) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, hr])
  refine ⟨k ∘ e, ?_⟩
  have h1 : LinearIndependent ℝ (M.submatrix (k ∘ e) id).row := by
    have : (M.submatrix (k ∘ e) id).row = f ∘ e := by
      ext i j
      simp only [Matrix.row_apply, Matrix.submatrix_apply, Function.comp, id]
      rw [← hk]
      rfl
    rw [this]
    exact hli.comp _ e.injective
  have h2 := Matrix.linearIndependent_rows_iff_isUnit.1 h1
  exact ((Matrix.isUnit_iff_isUnit_det _).1 h2).ne_zero

theorem maxvol (M : Matrix κ ι ℝ) (I : ι → κ) (h0 : (M.submatrix I id).det ≠ 0)
    (hmax : ∀ I' : ι → κ, |(M.submatrix I' id).det| ≤ |(M.submatrix I id).det|) (v : ι → ℝ) :
    ‖M.mulVec v‖ ≤ Fintype.card ι * ‖(M.submatrix I id).mulVec v‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro k
  have h := cramer_id (M.submatrix I id) (M k) v
  have h3 : ∀ i, (M.submatrix I id).updateRow i (M k) = M.submatrix (Function.update I i k) id := by
    intro i
    ext a b
    simp only [Matrix.updateRow_apply, Matrix.submatrix_apply, Function.update_apply, id]
    split_ifs <;> rfl
  simp_rw [h3] at h
  have h4 : ‖M.mulVec v k‖ * |(M.submatrix I id).det| ≤
      (Fintype.card ι * ‖(M.submatrix I id).mulVec v‖) * |(M.submatrix I id).det| := by
    have : M.mulVec v k = M k ⬝ᵥ v := rfl
    rw [this, Real.norm_eq_abs, ← abs_mul, h]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ i ∈ Finset.univ, |(M.submatrix (Function.update I i k) id).det *
        (M.submatrix I id).mulVec v i| ≤
        |(M.submatrix I id).det| * ‖(M.submatrix I id).mulVec v‖ := by
      intro i _
      rw [abs_mul]
      exact mul_le_mul (hmax _) (norm_le_pi_norm ((M.submatrix I id).mulVec v) i) (abs_nonneg _)
        (abs_nonneg _)
    refine (Finset.sum_le_card_nsmul _ _ _ this).trans ?_
    simp only [Finset.card_univ, nsmul_eq_mul]
    apply le_of_eq; ring
  exact le_of_mul_le_mul_right h4 (abs_pos.2 h0)

theorem flat_map (M : Matrix κ ι ℝ) (v : ι → ℝ) (hv : v ≠ 0) (hMv : M.mulVec v = 0) {ε : ℝ}
    (hε : 0 < ε) : ∃ T : Matrix ι ι ℝ, |T.det| ≤ ε ∧ (∀ w, ‖M.mulVec w‖ ≤ ‖T.mulVec w‖) ∧
      ∀ w, T.mulVec w = 0 → w = 0 := by
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  set u : ι → ℝ := (v j)⁻¹ • v with hu
  have huj : u j = 1 := by simp [hu, hj]
  have hMu : M.mulVec u = 0 := by rw [hu, Matrix.mulVec_smul, hMv, smul_zero]
  have hu0 : u ≠ 0 := fun h => by simp [h] at huj
  set a : ℝ := ‖(Matrix.toLin' M).toContinuousLinearMap‖ + 1 with ha
  have ha0 : 0 < a := by positivity
  let T : ℝ → Matrix ι ι ℝ := fun η =>
    a • (1 - Matrix.vecMulVec u (Pi.single j 1)) + η • Matrix.single j j 1
  have hT : ∀ η w, (T η).mulVec w = a • (w - w j • u) + η • (w j • Pi.single j 1) := by
    intro η w
    ext i
    simp only [T, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
      Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    congr 2
    · congr 1
      simp [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.single_apply, mul_comm]
    · by_cases h : i = j
      · subst h; simp [Matrix.mulVec, dotProduct, Matrix.single_apply]
      · simp [Matrix.mulVec, dotProduct, Matrix.single_apply, h, Ne.symm h, Pi.single_apply]
  have hT0 : (T 0).det = 0 := by
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    exact ⟨u, hu0, by rw [hT]; simp [huj]⟩
  have hcont : Continuous fun η => |(T η).det| := by
    apply Continuous.abs
    apply Continuous.matrix_det
    fun_prop
  have hev : ∀ᶠ η in 𝓝 (0 : ℝ), |(T η).det| < ε := by
    have := hcont.tendsto 0
    rw [hT0, abs_zero] at this
    exact this.eventually (gt_mem_nhds hε)
  obtain ⟨η, hη, hη0⟩ : ∃ η : ℝ, |(T η).det| < ε ∧ 0 < η := by
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 hev
    exact ⟨δ / 2, h (by rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith), by positivity⟩
  refine ⟨T η, hη.le, fun w => ?_, fun w hw => ?_⟩
  · have h1 : M.mulVec w = M.mulVec (w - w j • u) := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hMu, smul_zero, sub_zero]
    have h2 : ‖M.mulVec (w - w j • u)‖ ≤ a * ‖w - w j • u‖ := by
      have := (Matrix.toLin' M).toContinuousLinearMap.le_opNorm (w - w j • u)
      simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply] at this
      refine this.trans ?_
      gcongr
      linarith
    rw [h1]
    refine h2.trans ?_
    rw [← le_div_iff₀' ha0, pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    rw [le_div_iff₀' ha0]
    by_cases h : i = j
    · subst h; simp [huj]
    · have := norm_le_pi_norm ((T η).mulVec w) i
      rw [hT] at this
      simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, h, if_false, smul_eq_mul, mul_zero,
        add_zero, norm_mul, Real.norm_eq_abs, abs_of_pos ha0] at this
      rw [hT]
      exact this
  · rw [hT] at hw
    have h1 := congrFun hw j
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, huj, mul_one, sub_self,
      mul_zero, zero_add, Pi.single_eq_same, Pi.zero_apply] at h1
    have h2 : w j = 0 := by
      rcases mul_eq_zero.1 h1 with h | h
      · exact absurd h hη0.ne'
      · exact h
    rw [h2] at hw
    simpa [ha0.ne'] using hw

theorem gauss_finite {δ : ℝ} (hδ : 0 < δ) :
    ∫⁻ y : ι → ℝ, ENNReal.ofReal (Real.exp (-(δ * ∑ i, y i ^ 2))) < ∞ := by
  have h1 : Integrable (fun y : ι → ℝ => ∏ i, Real.exp (-δ * (y i) ^ 2)) :=
    Integrable.fintype_prod (fun i => integrable_exp_neg_mul_sq hδ)
  have h2 : (fun y : ι → ℝ => Real.exp (-(δ * ∑ i, y i ^ 2))) =
      fun y : ι → ℝ => ∏ i, Real.exp (-δ * (y i) ^ 2) := by
    ext y
    rw [← Real.exp_sum]
    congr 1
    rw [← Finset.mul_sum]; ring
  have h3 := h1.hasFiniteIntegral
  rw [← h2] at h3
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => (Real.exp_pos _).le)] at h3
  exact h3

theorem haus_le {X : Type*} {E H : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup H] [MeasurableSpace H] [BorelSpace H] (F : X → E) (P : X → H) (s : Set X)
    (K : ℝ≥0) (h : ∀ y ∈ s, ∀ z ∈ s, ‖F y - F z‖ ≤ K * ‖P y - P z‖) {d : ℝ} (hd : 0 ≤ d) :
    (Measure.hausdorffMeasure d : Measure E) (F '' s) ≤
      (K : ℝ≥0∞) ^ d * (Measure.hausdorffMeasure d : Measure H) (P '' s) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x0, hx0⟩
  · simp
  have : Nonempty X := ⟨x0⟩
  let ψ : H → E := fun w => F (Function.invFunOn P s w)
  have hψ : LipschitzOnWith K ψ (P '' s) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro a ha b hb
    have h1 := Function.invFunOn_mem ha
    have h2 := Function.invFunOn_mem hb
    have h3 := h _ h1 _ h2
    rw [Function.invFunOn_eq ha, Function.invFunOn_eq hb] at h3
    rw [dist_eq_norm, dist_eq_norm]
    exact h3
  have him : ψ '' (P '' s) = F '' s := by
    rw [image_image]
    apply image_congr
    intro x hx
    have ha : P x ∈ P '' s := mem_image_of_mem _ hx
    have h3 := h _ (Function.invFunOn_mem ha) _ hx
    rw [Function.invFunOn_eq ha, sub_self, norm_zero, mul_zero] at h3
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h3)
  rw [← him]
  exact hψ.hausdorffMeasure_image_le hd

theorem sum_sq_le (w : κ → ℝ) : Real.sqrt (∑ k, ‖w k‖ ^ 2) ≤ ∑ k, |w k| := by
  refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
  rw [sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [sq, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun k => |w k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k))
    (abs_nonneg _)

theorem eucl_le (w : EuclideanSpace ℝ κ) : ‖w‖ ≤ ∑ k, |w k| := by
  rw [EuclideanSpace.norm_eq]
  exact sum_sq_le (fun k => w k)

/-- The polynomial map with values in the Euclidean space. -/
noncomputable def emap (f : κ → MvPolynomial ι ℝ) (x : ι → ℝ) : EuclideanSpace ℝ κ :=
  WithLp.toLp 2 (pmap f x)

theorem emap_sub_le (f : κ → MvPolynomial ι ℝ) (y z : ι → ℝ) :
    ‖emap f y - emap f z‖ ≤ Fintype.card κ * ‖pmap f y - pmap f z‖ := by
  refine (eucl_le _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ ‖pmap f y - pmap f z‖ ?_).trans (by simp)
  intro k _
  exact norm_le_pi_norm (pmap f y - pmap f z) k

theorem le_emap_sub (f : κ → MvPolynomial ι ℝ) (y z : ι → ℝ) :
    ‖pmap f y - pmap f z‖ ≤ ‖emap f y - emap f z‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro k
  exact PiLp.norm_apply_le (emap f y - emap f z) k

theorem cont_emap (f : κ → MvPolynomial ι ℝ) : Continuous (emap f) :=
  (PiLp.continuous_toLp 2 _).comp (cont_pmap f)

theorem sard (f : κ → MvPolynomial ι ℝ) :
    (Measure.hausdorffMeasure (Fintype.card ι : ℝ) : Measure (EuclideanSpace ℝ κ))
      (emap f '' {x | ∀ I : ι → κ, (jac (fun i => f (I i)) x).det = 0}) = 0 := by
  set C := {x : ι → ℝ | ∀ I : ι → κ, (jac (fun i => f (I i)) x).det = 0} with hC
  have hCc : IsClosed C := by
    have : C = ⋂ I : ι → κ, {x | (jac (fun i => f (I i)) x).det = 0} := by
      ext x; simp [hC]
    rw [this]
    exact isClosed_iInter fun I => isClosed_eq (cont_jac _).matrix_det continuous_const
  have hcov : C = ⋃ n : ℕ, C ∩ Metric.ball 0 n := by
    rw [← inter_iUnion, Metric.iUnion_ball_nat, inter_univ]
  rw [hcov, image_iUnion, measure_iUnion_null_iff]
  intro n
  set B := C ∩ Metric.ball (0 : ι → ℝ) n with hB
  have hBm : MeasurableSet B := hCc.measurableSet.inter measurableSet_ball
  have hBf : volume B ≠ ∞ :=
    ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
  set K : ℝ≥0 := (Fintype.card κ : ℝ≥0) * 2 with hK
  have main : ∀ ε : ℝ, 0 < ε →
      (Measure.hausdorffMeasure (Fintype.card ι : ℝ) : Measure (EuclideanSpace ℝ κ)) (emap f '' B) ≤
        ENNReal.ofReal ε * ((K : ℝ≥0∞) ^ (Fintype.card ι : ℝ) * volume B) := by
    intro ε hε
    obtain ⟨t, htm, htQ, htd, htU⟩ := partition hBm
      (fun u => u = ∅ ∨ ∃ T : Matrix ι ι ℝ, |T.det| ≤ ε ∧ ∀ y ∈ u, ∀ z ∈ u,
        ‖emap f y - emap f z‖ ≤ K * ‖T.mulVec y - T.mulVec z‖)
      (fun a b hab h => h.elim (fun h => Or.inl (subset_empty_iff.1 (h ▸ hab)))
        (fun ⟨T, h1, h2⟩ => Or.inr ⟨T, h1, fun y hy z hz => h2 y (hab hy) z (hab hz)⟩))
      (Or.inl rfl) (by
        intro x hx
        have hxC : x ∈ C := hx.1
        have : ∃ v, v ≠ 0 ∧ (jac f x).mulVec v = 0 := by
          by_contra h
          push Not at h
          obtain ⟨I, hI⟩ := exists_minor (jac f x) (fun v hv => by
            by_contra hne
            exact h v hne hv)
          exact hI (hxC I)
        obtain ⟨v, hv, hMv⟩ := this
        obtain ⟨T, hT1, hT2, hT3⟩ := flat_map (jac f x) v hv hMv hε
        obtain ⟨c, hc, h2⟩ := inj_lower (Matrix.toLin' T).toContinuousLinearMap
          (fun v hv => hT3 v (by simpa using hv))
        obtain ⟨u, hu, h3⟩ := local_compare (hasStrict f x)
          (Matrix.toLin' T).toContinuousLinearMap.hasStrictFDerivAt (a := 1) zero_le_one hc
          (fun v => by simpa using hT2 v) h2
        refine ⟨u, hu, Or.inr ⟨T, hT1, fun y hy z hz => ?_⟩⟩
        have h4 := h3 y hy z hz
        simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply] at h4
        refine (emap_sub_le f y z).trans ?_
        rw [hK]
        push_cast
        rw [mul_assoc]
        gcongr
        linarith)
    rw [← htU, image_iUnion]
    refine (measure_iUnion_le _).trans ?_
    have h1 : ∀ n, (Measure.hausdorffMeasure (Fintype.card ι : ℝ) : Measure (EuclideanSpace ℝ κ))
        (emap f '' t n) ≤ ENNReal.ofReal ε * (K : ℝ≥0∞) ^ (Fintype.card ι : ℝ) * volume (t n) := by
      intro n
      rcases htQ n with h | ⟨T, hT1, hT2⟩
      · simp [h]
      refine (haus_le (emap f) (fun y => T.mulVec y) (t n) K hT2 (Nat.cast_nonneg _)).trans ?_
      rw [hausdorffMeasure_pi_real]
      have : volume ((fun y => T.mulVec y) '' t n) = ENNReal.ofReal |T.det| * volume (t n) := by
        have := Measure.addHaar_image_linearMap (volume : Measure (ι → ℝ)) (Matrix.toLin' T) (t n)
        rw [LinearMap.det_toLin'] at this
        exact this
      rw [this, ← mul_assoc, mul_comm ((K : ℝ≥0∞) ^ _)]
      gcongr
    refine (ENNReal.tsum_le_tsum h1).trans ?_
    rw [ENNReal.tsum_mul_left, ← measure_iUnion htd htm, mul_assoc]
  have hA : (K : ℝ≥0∞) ^ (Fintype.card ι : ℝ) * volume B ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (Nat.cast_nonneg _) ENNReal.coe_ne_top) hBf
  have hlim : Tendsto (fun ε : ℝ => ENNReal.ofReal ε *
      ((K : ℝ≥0∞) ^ (Fintype.card ι : ℝ) * volume B)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun ε : ℝ => ENNReal.ofReal ε) (𝓝[>] 0) (𝓝 (ENNReal.ofReal 0)) :=
      (ENNReal.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    have h2 := ENNReal.Tendsto.mul_const h1 (Or.inr hA)
    simpa using h2
  refine le_antisymm (ge_of_tendsto hlim ?_) zero_le
  filter_upwards [self_mem_nhdsWithin] with ε hε using main ε hε

theorem piece (f : κ → MvPolynomial ι ℝ) (I : ι → κ) (t : Set (ι → ℝ)) (htm : MeasurableSet t)
    (K : ℝ≥0) (h : ∀ y ∈ t, ∀ z ∈ t, ‖emap f y - emap f z‖ ≤
      K * ‖pmap (fun i => f (I i)) y - pmap (fun i => f (I i)) z‖)
    (H : EuclideanSpace ℝ κ → ℝ≥0∞) :
    ∫⁻ A in emap f '' t, H A ∂(Measure.hausdorffMeasure (Fintype.card ι : ℝ)) ≤
      (K : ℝ≥0∞) ^ (Fintype.card ι : ℝ) *
        ∫⁻ x in t, ENNReal.ofReal |(jac (fun i => f (I i)) x).det| * H (emap f x) := by
  set g := fun i => f (I i) with hg
  set w : (ι → ℝ) → ℝ≥0∞ := fun x => ENNReal.ofReal |(jac g x).det| with hw
  have hwm : Measurable w :=
    (ENNReal.continuous_ofReal.comp (cont_jac g).matrix_det.abs).measurable
  have hFm : Measurable (emap f) := (cont_emap f).measurable
  have hle : (Measure.hausdorffMeasure (Fintype.card ι : ℝ) :
      Measure (EuclideanSpace ℝ κ)).restrict (emap f '' t) ≤
      ((K : ℝ≥0∞) ^ (Fintype.card ι : ℝ)) • ((volume.restrict t).withDensity w).map (emap f) := by
    refine Measure.le_iff.2 fun E hE => ?_
    rw [Measure.restrict_apply hE, Measure.smul_apply, Measure.map_apply hFm hE,
      withDensity_apply _ (hFm hE), Measure.restrict_restrict (hFm hE), ← image_preimage_inter,
      smul_eq_mul]
    refine (haus_le (emap f) (pmap g) (emap f ⁻¹' E ∩ t) K
      (fun y hy z hz => h y hy.2 z hz.2) (Nat.cast_nonneg _)).trans ?_
    rw [hausdorffMeasure_pi_real]
    gcongr
    have := addHaar_image_le_lintegral_abs_det_fderiv (volume : Measure (ι → ℝ))
      ((hFm hE).inter htm) (f := pmap g)
      (f' := fun x => (Matrix.toLin' (jac g x)).toContinuousLinearMap)
      (fun x _ => (hasStrict g x).hasFDerivAt.hasFDerivWithinAt)
    refine this.trans (le_of_eq ?_)
    simp [hw, ContinuousLinearMap.det]
  calc _ ≤ ∫⁻ A, H A ∂(((K : ℝ≥0∞) ^ (Fintype.card ι : ℝ)) •
        ((volume.restrict t).withDensity w).map (emap f)) := lintegral_mono' hle le_rfl
    _ = (K : ℝ≥0∞) ^ (Fintype.card ι : ℝ) *
        ∫⁻ A, H A ∂(((volume.restrict t).withDensity w).map (emap f)) := by
          rw [lintegral_smul_measure, smul_eq_mul]
    _ ≤ (K : ℝ≥0∞) ^ (Fintype.card ι : ℝ) *
        ∫⁻ x, H (emap f x) ∂((volume.restrict t).withDensity w) := by
          gcongr; exact lintegral_map_le _ _
    _ ≤ _ := by
          refine mul_le_mul' le_rfl ?_
          exact lintegral_withDensity_le_lintegral_mul _ hwm _

theorem jac_update (g : ι → MvPolynomial ι ℝ) (i j : ι) (x : ι → ℝ) :
    jac (Function.update g i (MvPolynomial.X j)) x = (jac g x).updateRow i (Pi.single j 1) := by
  ext a b
  by_cases h : a = i
  · subst h
    simp only [jac, Matrix.of_apply, Function.update_self, MvPolynomial.eval_X,
      Matrix.updateRow_self]
    have : fderiv ℝ (fun z : ι → ℝ => z j) x = ContinuousLinearMap.proj j :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j).fderiv
    rw [this]
    simp [Pi.single_apply, eq_comm]
  · simp [jac, h]

theorem sum_update (g : ι → MvPolynomial ι ℝ) (i j : ι) (x : ι → ℝ) (hx : |x j| ≤ 1) :
    ∑ a, pmap (Function.update g i (MvPolynomial.X j)) x a ^ 2 ≤ ∑ a, pmap g x a ^ 2 + 1 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun a => pmap g x a ^ 2) (Finset.mem_univ i)]
  have e1 : ∑ a ∈ Finset.univ.erase i, pmap (Function.update g i (MvPolynomial.X j)) x a ^ 2 =
      ∑ a ∈ Finset.univ.erase i, pmap g x a ^ 2 := by
    refine Finset.sum_congr rfl fun a ha => ?_
    simp [pmap, Finset.ne_of_mem_erase ha]
  have e2 : pmap (Function.update g i (MvPolynomial.X j)) x i = x j := by simp [pmap]
  have e3 : x j ^ 2 ≤ 1 := by
    rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hx
  rw [e1, e2]
  have e4 := sq_nonneg (pmap g x i)
  linarith

theorem split_step {D B C : ℝ} (hD : 0 < D) (hB : 0 ≤ B) (hC : 0 ≤ C) (w : ℝ≥0∞) :
    ENNReal.ofReal D * (ENNReal.ofReal (C * (B / D + 1)) * w) =
      ENNReal.ofReal C * (ENNReal.ofReal D * w) + ENNReal.ofReal C * (ENNReal.ofReal B * w) := by
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hD.le,
    ← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_mul hC, ← add_mul,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 2
  field_simp
  ring

set_option maxHeartbeats 2000000 in
theorem core (f : κ → MvPolynomial ι ℝ) (J : Finset ι) (K : Set (ι → ℝ)) (hK : MeasurableSet K)
    (hJ : ∀ x ∈ K, ∀ j ∈ J, |x j| ≤ 1) (φ : EuclideanSpace ℝ κ → ℝ≥0∞) (C : ℝ) (hC : 0 ≤ C)
    (hφ : ∀ x ∈ K, (∀ v, (jac f x).mulVec v = 0 → v = 0) → ∀ β, 0 ≤ β →
      (∀ v, ∀ j ∈ J, |v j| ≤ β * ‖(jac f x).mulVec v‖) →
      φ (emap f x) ≤ ENNReal.ofReal (C * (β + 1)) * ENNReal.ofReal (Real.exp (-‖emap f x‖ ^ 2 / 2))) :
    ∫⁻ A in emap f '' K, φ A ∂(Measure.hausdorffMeasure (Fintype.card ι : ℝ)) < ∞ := by
  set Cr := {x : ι → ℝ | ∀ I : ι → κ, (jac (fun i => f (I i)) x).det = 0} with hCr
  let S : (ι → κ) → Set (ι → ℝ) := fun I => {x | x ∈ K ∧ (jac (fun i => f (I i)) x).det ≠ 0 ∧
    ∀ I' : ι → κ, |(jac (fun i => f (I' i)) x).det| ≤ |(jac (fun i => f (I i)) x).det|}
  have hcov : K ⊆ Cr ∪ ⋃ I, S I := by
    intro x hx
    by_cases h : x ∈ Cr
    · exact Or.inl h
    · right
      simp only [hCr, mem_ofPred_eq, not_forall] at h
      obtain ⟨I0, hI0⟩ := h
      have : Nonempty (ι → κ) := ⟨I0⟩
      obtain ⟨I, hI⟩ := Finite.exists_max (fun I : ι → κ => |(jac (fun i => f (I i)) x).det|)
      refine mem_iUnion.2 ⟨I, hx, ?_, hI⟩
      intro h0
      have := hI I0
      rw [h0, abs_zero] at this
      exact hI0 (abs_eq_zero.1 (le_antisymm this (abs_nonneg _)))
  have hcov' : emap f '' K ⊆ emap f '' Cr ∪ ⋃ I, emap f '' S I := by
    rw [← image_iUnion, ← image_union]
    exact image_mono hcov
  refine (lintegral_mono_set hcov').trans_lt ((lintegral_union_le _ _ _).trans_lt ?_)
  rw [setLIntegral_measure_zero _ _ (sard f), zero_add]
  refine (lintegral_iUnion_le _ _).trans_lt ?_
  rw [tsum_fintype, ENNReal.sum_lt_top]
  intro I _
  set g := fun i => f (I i) with hg
  have hdetc : ∀ I' : ι → κ, Continuous fun x => (jac (fun i => f (I' i)) x).det :=
    fun I' => (cont_jac _).matrix_det
  have hSm : MeasurableSet (S I) := by
    have : S I = K ∩ ({x | (jac (fun i => f (I i)) x).det ≠ 0} ∩
        ⋂ I' : ι → κ, {x | |(jac (fun i => f (I' i)) x).det| ≤ |(jac (fun i => f (I i)) x).det|}) := by
      ext x
      simp only [S, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    rw [this]
    refine hK.inter ((isOpen_ne_fun (hdetc I) continuous_const).measurableSet.inter ?_)
    exact MeasurableSet.iInter fun I' => (isClosed_le (hdetc I').abs (hdetc I).abs).measurableSet
  -- the Gaussian weight
  set δ : ℝ := 1 / (2 * (Fintype.card ι + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  set γ : (ι → ℝ) → ℝ≥0∞ := fun y => ENNReal.ofReal (Real.exp (-(δ * ∑ i, y i ^ 2))) with hγ
  have hγm : Measurable γ := by
    apply Continuous.measurable
    exact ENNReal.continuous_ofReal.comp (by fun_prop)
  have hγf : ∫⁻ y, γ y < ∞ := gauss_finite hδ0
  have hfin : ∀ g' : ι → MvPolynomial ι ℝ,
      ∫⁻ x, ENNReal.ofReal |(jac g' x).det| * γ (pmap g' x) < ∞ := by
    intro g'
    obtain ⟨D, hD⟩ := changeVar g' γ hγm
    exact hD.trans_lt (ENNReal.mul_lt_top (ENNReal.natCast_lt_top D) hγf)
  have hmeas : ∀ g' : ι → MvPolynomial ι ℝ,
      Measurable fun x => ENNReal.ofReal |(jac g' x).det| * γ (pmap g' x) := fun g' =>
    (ENNReal.continuous_ofReal.comp (cont_jac g').matrix_det.abs).measurable.mul
      (hγm.comp (cont_pmap g').measurable)
  let G : ι → ι → ι → MvPolynomial ι ℝ := fun j i => Function.update g i (MvPolynomial.X j)
  set Θ : (ι → ℝ) → ℝ≥0∞ := fun x =>
    ENNReal.ofReal C * (ENNReal.ofReal |(jac g x).det| * γ (pmap g x)) +
    ENNReal.ofReal C * (ENNReal.ofReal (Real.exp δ) *
      ∑ j ∈ J, ∑ i, ENNReal.ofReal |(jac (G j i) x).det| * γ (pmap (G j i) x)) with hΘ
  have hΘf : ∫⁻ x, Θ x < ∞ := by
    rw [hΘ, lintegral_add_left ((hmeas g).const_mul _), lintegral_const_mul _ (hmeas g),
      lintegral_const_mul _ (Measurable.const_mul (Finset.measurable_sum _ fun j _ =>
        Finset.measurable_sum _ fun i _ => hmeas _) _),
      lintegral_const_mul _ (Finset.measurable_sum _ fun j _ =>
        Finset.measurable_sum _ fun i _ => hmeas _),
      lintegral_finsetSum _ (fun j _ => Finset.measurable_sum _ fun i _ => hmeas _)]
    refine ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hfin g),
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.sum_lt_top.2 fun j _ => ?_))⟩
    rw [lintegral_finsetSum _ (fun i _ => hmeas _)]
    exact ENNReal.sum_lt_top.2 fun i _ => hfin _
  have hinj : ∀ x ∈ S I, ∀ v, (jac g x).mulVec v = 0 → v = 0 := by
    intro x hx v hv
    by_contra hne
    exact hx.2.1 (Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, hne, hv⟩)
  -- the pointwise bound
  have hpt : ∀ x ∈ S I, ENNReal.ofReal |(jac g x).det| * φ (emap f x) ≤ Θ x := by
    intro x hx
    have hxK := hx.1
    have hd : 0 < |(jac g x).det| := abs_pos.2 hx.2.1
    set B : ℝ := ∑ j ∈ J, ∑ i, |(jac (G j i) x).det| with hB
    have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hsub : ∀ v, ‖(jac g x).mulVec v‖ ≤ ‖(jac f x).mulVec v‖ := by
      intro v
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro i
      exact norm_le_pi_norm ((jac f x).mulVec v) (I i)
    have hβ : ∀ v, ∀ j ∈ J, |v j| ≤ B / |(jac g x).det| * ‖(jac f x).mulVec v‖ := by
      intro v j hj
      rw [div_mul_eq_mul_div, le_div_iff₀ hd, ← abs_mul]
      have h1 := cramer_id (jac g x) (Pi.single j 1) v
      rw [single_dotProduct, one_mul] at h1
      rw [h1]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have h2 : ∀ i ∈ Finset.univ, |((jac g x).updateRow i (Pi.single j 1)).det *
          (jac g x).mulVec v i| ≤ |(jac (G j i) x).det| * ‖(jac f x).mulVec v‖ := by
        intro i _
        have h5 : |(jac g x).mulVec v i| ≤ ‖(jac f x).mulVec v‖ := by
          have := norm_le_pi_norm ((jac g x).mulVec v) i
          rw [Real.norm_eq_abs] at this
          exact this.trans (hsub v)
        have h6 : jac (G j i) x = (jac g x).updateRow i (Pi.single j 1) := jac_update g i j x
        rw [abs_mul, h6]
        exact mul_le_mul_of_nonneg_left h5 (abs_nonneg _)
      refine (Finset.sum_le_sum h2).trans ?_
      rw [← Finset.sum_mul]
      gcongr
      exact Finset.single_le_sum (f := fun j => ∑ i, |(jac (G j i) x).det|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hj
    have h1 := hφ x hxK (fun v hv => hinj x hx v (by
      have := hsub v
      rw [hv, norm_zero] at this
      exact norm_le_zero_iff.1 this)) (B / |(jac g x).det|) (by positivity) hβ
    have hexp : ENNReal.ofReal (Real.exp (-‖emap f x‖ ^ 2 / 2)) ≤ γ (pmap g x) := by
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.2
      have h2 : ∑ i, pmap g x i ^ 2 ≤ Fintype.card ι * ‖emap f x‖ ^ 2 := by
        have : ∀ i ∈ Finset.univ, pmap g x i ^ 2 ≤ ‖emap f x‖ ^ 2 := by
          intro i _
          have := PiLp.norm_apply_le (emap f x) (I i)
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) this 2
        simpa using Finset.sum_le_card_nsmul _ _ _ this
      have h3 : δ * ∑ i, pmap g x i ^ 2 ≤ δ * ((Fintype.card ι + 1) * ‖emap f x‖ ^ 2) := by
        gcongr
        nlinarith [sq_nonneg ‖emap f x‖]
      have h4 : δ * ((Fintype.card ι + 1) * ‖emap f x‖ ^ 2) = ‖emap f x‖ ^ 2 / 2 := by
        rw [hδ]; field_simp
      linarith
    have hshift : ∀ j ∈ J, ∀ i, γ (pmap g x) ≤ ENNReal.ofReal (Real.exp δ) * γ (pmap (G j i) x) := by
      intro j hj i
      rw [hγ, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.2
      have h2 : ∑ a, pmap (G j i) x a ^ 2 ≤ ∑ a, pmap g x a ^ 2 + 1 :=
        sum_update g i j x (hJ x hxK j hj)
      have h3 := mul_le_mul_of_nonneg_left h2 hδ0.le
      rw [mul_add, mul_one] at h3
      linarith only [h3]
    calc ENNReal.ofReal |(jac g x).det| * φ (emap f x)
        ≤ ENNReal.ofReal |(jac g x).det| * (ENNReal.ofReal (C * (B / |(jac g x).det| + 1)) *
          γ (pmap g x)) := by gcongr; exact h1.trans (by gcongr)
      _ = ENNReal.ofReal C * (ENNReal.ofReal |(jac g x).det| * γ (pmap g x)) +
          ENNReal.ofReal C * (ENNReal.ofReal B * γ (pmap g x)) :=
          split_step hd hB0 hC _
      _ ≤ Θ x := by
          rw [hΘ]
          dsimp only
          refine add_le_add le_rfl (mul_le_mul' le_rfl ?_)
          rw [hB, ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _),
            Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_le_sum fun j hj => ?_
          rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _), Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => ?_
          rw [mul_left_comm]
          gcongr
          exact hshift j hj i
  set K0 : ℝ≥0 := (Fintype.card κ : ℝ≥0) * (Fintype.card ι + 1) with hK0
  obtain ⟨t, htm, htQ, htd, htU⟩ := partition hSm
    (fun u => ∀ y ∈ u, ∀ z ∈ u, ‖emap f y - emap f z‖ ≤ K0 * ‖pmap g y - pmap g z‖)
    (fun a b hab h y hy z hz => h y (hab hy) z (hab hz)) (by simp) (by
      intro x hx
      obtain ⟨c, hc, h2⟩ := inj_lower (Matrix.toLin' (jac g x)).toContinuousLinearMap
        (fun v hv => hinj x hx v (by simpa using hv))
      obtain ⟨u, hu, h3⟩ := local_compare (hasStrict f x) (hasStrict g x)
        (a := Fintype.card ι) (Nat.cast_nonneg _) hc
        (fun v => by
          simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply]
          exact maxvol (jac f x) I hx.2.1 hx.2.2 v) h2
      refine ⟨u, hu, fun y hy z hz => ?_⟩
      refine (emap_sub_le f y z).trans ?_
      rw [hK0]
      push_cast
      rw [mul_assoc]
      gcongr
      exact h3 y hy z hz)
  have hsum : ∫⁻ A in emap f '' S I, φ A ∂(Measure.hausdorffMeasure (Fintype.card ι : ℝ)) ≤
      (K0 : ℝ≥0∞) ^ (Fintype.card ι : ℝ) * ∫⁻ x, Θ x := by
    have e0 : emap f '' S I = ⋃ n, emap f '' t n := by rw [← image_iUnion, htU]
    rw [e0]
    refine (lintegral_iUnion_le _ _).trans ?_
    have h1 : ∀ n, ∫⁻ A in emap f '' t n, φ A ∂(Measure.hausdorffMeasure (Fintype.card ι : ℝ)) ≤
        (K0 : ℝ≥0∞) ^ (Fintype.card ι : ℝ) * ∫⁻ x in t n, Θ x := by
      intro n
      refine (piece f I (t n) (htm n) K0 (htQ n) φ).trans ?_
      gcongr 1
      refine setLIntegral_mono' (htm n) fun x hx => hpt x ?_
      rw [← htU]; exact mem_iUnion.2 ⟨n, hx⟩
    refine (ENNReal.tsum_le_tsum h1).trans ?_
    rw [ENNReal.tsum_mul_left, ← lintegral_iUnion htm htd]
    gcongr
    exact Measure.restrict_le_self
  exact hsum.trans_lt (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (Nat.cast_nonneg _)
    ENNReal.coe_ne_top) hΘf)


open OMA.S_arxiv_1903_05527_c2

section tensor

variable {d : ℕ} {n : Fin d → ℕ} {r : ℕ}

/-- Parameters of a chart: for each summand a scale, and the non-normalized entries of the vectors. -/
abbrev Idx (j0 : Fin r → (k : Fin d) → Fin (n k)) : Type :=
  Σ i : Fin r, Option (Σ k : Fin d, {l : Fin (n k) // l ≠ j0 i k})

/-- The entries of the vectors of the chart. -/
noncomputable def vecP (j0 : Fin r → (k : Fin d) → Fin (n k)) (i : Fin r) (k : Fin d) (l : Fin (n k)) :
    MvPolynomial (Idx j0) ℝ :=
  if h : l = j0 i k then 1 else MvPolynomial.X ⟨i, some ⟨k, l, h⟩⟩

/-- The addition map in the chart. -/
noncomputable def chartP (j0 : Fin r → (k : Fin d) → Fin (n k)) (j : (k : Fin d) → Fin (n k)) :
    MvPolynomial (Idx j0) ℝ :=
  ∑ i, MvPolynomial.X ⟨i, none⟩ * ∏ k, vecP j0 i k (j k)

/-- The vectors of the chart. -/
noncomputable def vecs (j0 : Fin r → (k : Fin d) → Fin (n k)) (x : Idx j0 → ℝ) (i : Fin r) (k : Fin d)
    (l : Fin (n k)) : ℝ :=
  if h : l = j0 i k then 1 else x ⟨i, some ⟨k, l, h⟩⟩

/-- The summands of the chart. -/
noncomputable def summand (j0 : Fin r → (k : Fin d) → Fin (n k)) (x : Idx j0 → ℝ) (i : Fin r) : Tensor n :=
  x ⟨i, none⟩ • outer (vecs j0 x i)

/-- The domain of the chart. -/
def dom (j0 : Fin r → (k : Fin d) → Fin (n k)) : Set (Idx j0 → ℝ) :=
  {x | (∀ j ∈ (Finset.univ.filter fun p : Idx j0 => p.2.isSome), |x j| ≤ 1) ∧ ∀ i, x ⟨i, none⟩ ≠ 0}

theorem eval_vecP (j0 : Fin r → (k : Fin d) → Fin (n k)) (x : Idx j0 → ℝ) (i k l) :
    MvPolynomial.eval x (vecP j0 i k l) = vecs j0 x i k l := by
  unfold vecP vecs
  split_ifs <;> simp

theorem outer_apply (u : (k : Fin d) → Fin (n k) → ℝ) (j) : (outer u : Tensor n) j = ∏ k, u k (j k) := rfl

theorem summand_apply (j0 : Fin r → (k : Fin d) → Fin (n k)) (x : Idx j0 → ℝ) (i : Fin r) (j) :
    summand j0 x i j = x ⟨i, none⟩ * ∏ k, vecs j0 x i k (j k) := rfl

theorem emap_chart (j0 : Fin r → (k : Fin d) → Fin (n k)) (x : Idx j0 → ℝ) :
    emap (chartP j0) x = ∑ i, summand j0 x i := by
  ext j
  have h1 : (∑ i, summand j0 x i) j = ∑ i, summand j0 x i j := by
    simp
  rw [h1]
  simp only [summand_apply]
  show MvPolynomial.eval x (chartP j0 j) = _
  simp [chartP, eval_vecP]

theorem vecs_diag (j0 : Fin r → (k : Fin d) → Fin (n k)) (x : Idx j0 → ℝ) (i k) :
    vecs j0 x i k (j0 i k) = 1 := by simp [vecs]

theorem summand_diag (j0 : Fin r → (k : Fin d) → Fin (n k)) (x : Idx j0 → ℝ) (i : Fin r) :
    summand j0 x i (j0 i) = x ⟨i, none⟩ := by
  simp [summand_apply, vecs_diag]

theorem summand_upd (j0 : Fin r → (k : Fin d) → Fin (n k)) (x : Idx j0 → ℝ) (i : Fin r) (k : Fin d)
    (l : Fin (n k)) :
    summand j0 x i (Function.update (j0 i) k l) = x ⟨i, none⟩ * vecs j0 x i k l := by
  rw [summand_apply, Finset.prod_eq_single k]
  · simp
  · intro b _ hb
    rw [Function.update_of_ne hb, vecs_diag]
  · simp

theorem summand_mem (j0 : Fin r → (k : Fin d) → Fin (n k)) (x : Idx j0 → ℝ) (hr : ∀ i, x ⟨i, none⟩ ≠ 0)
    (hd : 0 < d) (i : Fin r) : summand j0 x i ∈ Segre n := by
  let k0 : Fin d := ⟨0, hd⟩
  refine ⟨fun k => if k = k0 then x ⟨i, none⟩ • vecs j0 x i k else vecs j0 x i k, fun k h => ?_, ?_⟩
  · have h2 := congrFun h (j0 i k)
    by_cases hk : k = k0
    · simp only [hk, if_true, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h2
      rw [vecs_diag, mul_one] at h2
      exact hr i h2
    · simp only [hk, if_false, Pi.zero_apply] at h2
      rw [vecs_diag] at h2
      exact one_ne_zero h2
  · ext j
    rw [outer_apply, summand_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k0),
      ← Finset.mul_prod_erase _ (fun k => (if k = k0 then x ⟨i, none⟩ • vecs j0 x i k
        else vecs j0 x i k) (j k)) (Finset.mem_univ k0)]
    have : ∏ k ∈ Finset.univ.erase k0, (if k = k0 then x ⟨i, none⟩ • vecs j0 x i k
        else vecs j0 x i k) (j k) = ∏ k ∈ Finset.univ.erase k0, vecs j0 x i k (j k) :=
      Finset.prod_congr rfl fun k hk => by rw [if_neg (Finset.ne_of_mem_erase hk)]
    rw [this]
    simp [mul_assoc]

/-- The chart coordinates of a tuple of tensors. -/
noncomputable def coord (j0 : Fin r → (k : Fin d) → Fin (n k)) (b : Fin r → Tensor n) : Idx j0 → ℝ :=
  fun p => match p with
  | ⟨i, none⟩ => b i (j0 i)
  | ⟨i, some ⟨k, l⟩⟩ => b i (Function.update (j0 i) k l.1) / b i (j0 i)

theorem summand_coord (j0 : Fin r → (k : Fin d) → Fin (n k)) (b : Fin r → Tensor n)
    (hb : ∀ i, b i ∈ Segre n) (h0 : ∀ i, b i (j0 i) ≠ 0) : summand j0 (coord j0 b) = b := by
  funext i
  obtain ⟨u, hu, hbu⟩ := hb i
  have h1 := h0 i
  ext j
  rw [summand_apply]
  have h2 : ∀ k, u k (j0 i k) ≠ 0 := by
    intro k hk
    apply h1
    rw [hbu, outer_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ k) hk
  have h3 : ∀ k l, vecs j0 (coord j0 b) i k l = u k l / u k (j0 i k) := by
    intro k l
    unfold vecs
    split_ifs with h
    · rw [h, div_self (h2 k)]
    · show b i (Function.update (j0 i) k l) / b i (j0 i) = _
      rw [hbu, outer_apply, outer_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
        ← Finset.mul_prod_erase _ (fun k => u k (j0 i k)) (Finset.mem_univ k)]
      have : ∏ a ∈ Finset.univ.erase k, u a (Function.update (j0 i) k l a) =
          ∏ a ∈ Finset.univ.erase k, u a (j0 i a) :=
        Finset.prod_congr rfl fun a ha => by rw [Function.update_of_ne (Finset.ne_of_mem_erase ha)]
      rw [this, Function.update_self, mul_div_mul_right]
      exact Finset.prod_ne_zero_iff.2 fun a _ => h2 a
  simp_rw [h3]
  show b i (j0 i) * _ = _
  rw [hbu, outer_apply, outer_apply, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [mul_div_cancel₀]
  exact h2 k

theorem coord_summand (j0 : Fin r → (k : Fin d) → Fin (n k)) (x : Idx j0 → ℝ)
    (hr : ∀ i, x ⟨i, none⟩ ≠ 0) : coord j0 (summand j0 x) = x := by
  funext p
  rcases p with ⟨i, _ | ⟨k, l, hl⟩⟩
  · exact summand_diag j0 x i
  · show summand j0 x i (Function.update (j0 i) k l) / summand j0 x i (j0 i) = _
    rw [summand_diag, summand_upd, mul_div_cancel_left₀ _ (hr i)]
    simp [vecs, hl]

theorem coord_cont (j0 : Fin r → (k : Fin d) → Fin (n k)) (a : Fin r → Tensor n)
    (h0 : ∀ i, a i (j0 i) ≠ 0) : ContinuousAt (coord j0) a := by
  have hc : ∀ i j, ContinuousAt (fun b : Fin r → Tensor n => b i j) a := by
    intro i j
    have : Continuous (fun b : Fin r → Tensor n => b i j) := by fun_prop
    exact this.continuousAt
  rw [continuousAt_pi]
  rintro ⟨i, _ | ⟨k, l, hl⟩⟩
  · exact hc i (j0 i)
  · exact (hc i _).div (hc i _) (h0 i)

theorem cover (j : Fin r → Tensor n) (hj : ∀ i, j i ∈ Segre n) :
    ∃ j0 : Fin r → (k : Fin d) → Fin (n k), ∃ x ∈ dom j0, summand j0 x = j := by
  choose u hu hju using hj
  have hmax : ∀ i k, ∃ l, ∀ l', |u i k l'| ≤ |u i k l| := by
    intro i k
    have : Nonempty (Fin (n k)) := by
      by_contra h
      rw [not_nonempty_iff] at h
      exact hu i k (funext fun l => h.elim l)
    exact Finite.exists_max fun l => |u i k l|
  choose j0 hj0 using hmax
  have h1 : ∀ i k, u i k (j0 i k) ≠ 0 := by
    intro i k h
    apply hu i k
    funext l
    have := hj0 i k l
    rw [h, abs_zero] at this
    exact abs_eq_zero.1 (le_antisymm this (abs_nonneg _))
  have h2 : ∀ i, j i (j0 i) ≠ 0 := by
    intro i
    rw [hju, outer_apply]
    exact Finset.prod_ne_zero_iff.2 fun k _ => h1 i k
  refine ⟨j0, coord j0 j, ⟨?_, h2⟩, summand_coord j0 j (fun i => ⟨u i, hu i, hju i⟩) h2⟩
  rintro ⟨i, _ | ⟨k, l, hl⟩⟩ hp
  · simp at hp
  · show |j i (Function.update (j0 i) k l) / j i (j0 i)| ≤ 1
    rw [hju, outer_apply, outer_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
        ← Finset.mul_prod_erase _ (fun k => u i k (j0 i k)) (Finset.mem_univ k)]
    have : ∏ a ∈ Finset.univ.erase k, u i a (Function.update (j0 i) k l a) =
        ∏ a ∈ Finset.univ.erase k, u i a (j0 i a) :=
      Finset.prod_congr rfl fun a ha => by rw [Function.update_of_ne (Finset.ne_of_mem_erase ha)]
    rw [this, Function.update_self, mul_div_mul_right _ _
      (Finset.prod_ne_zero_iff.2 fun a _ => h1 i a), abs_div, div_le_one (abs_pos.2 (h1 i k))]
    exact hj0 i k l

theorem prod_diff {τ : Type} (s : Finset τ) (a b : τ → ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (ha : ∀ k, |a k| ≤ 2) (hb : ∀ k, |b k| ≤ 2) (hab : ∀ k, |a k - b k| ≤ δ) :
    |∏ k ∈ s, a k - ∏ k ∈ s, b k| ≤ s.card * 2 ^ s.card * δ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    have h1 : a i * ∏ k ∈ s, a k - b i * ∏ k ∈ s, b k =
        a i * (∏ k ∈ s, a k - ∏ k ∈ s, b k) + (a i - b i) * ∏ k ∈ s, b k := by ring
    have h2 : |∏ k ∈ s, b k| ≤ 2 ^ s.card := by
      rw [Finset.abs_prod]
      exact (Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun k _ => hb k)).trans (by simp)
    rw [h1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h3 : |a i| * |∏ k ∈ s, a k - ∏ k ∈ s, b k| ≤ 2 * (s.card * 2 ^ s.card * δ) :=
      mul_le_mul (ha i) ih (abs_nonneg _) (by norm_num)
    have h4 : |a i - b i| * |∏ k ∈ s, b k| ≤ δ * 2 ^ s.card :=
      mul_le_mul (hab i) h2 (abs_nonneg _) hδ
    have h5 : 0 ≤ δ * 2 ^ s.card := by positivity
    push_cast
    rw [pow_succ]
    nlinarith

theorem normalize_diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v w : E)
    (hv : 1 ≤ ‖v‖) (hw : 1 ≤ ‖w‖) : ‖‖v‖⁻¹ • v - ‖w‖⁻¹ • w‖ ≤ 2 * ‖v - w‖ := by
  have hv0 : 0 < ‖v‖ := by linarith
  have hw0 : 0 < ‖w‖ := by linarith
  have h1 : ‖v‖⁻¹ • v - ‖w‖⁻¹ • w = ‖v‖⁻¹ • (v - w) + (‖v‖⁻¹ - ‖w‖⁻¹) • w := by
    rw [smul_sub, sub_smul]; abel
  rw [h1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hv0)]
  have h2 : ‖v‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hv
  have h3 : |‖v‖⁻¹ - ‖w‖⁻¹| * ‖w‖ = ‖v‖⁻¹ * |‖w‖ - ‖v‖| := by
    have : ‖v‖⁻¹ - ‖w‖⁻¹ = ‖v‖⁻¹ * ‖w‖⁻¹ * (‖w‖ - ‖v‖) := by field_simp
    rw [this, abs_mul, abs_of_pos (by positivity)]
    field_simp
  rw [h3]
  have h4 : |‖w‖ - ‖v‖| ≤ ‖v - w‖ := by rw [norm_sub_rev]; exact abs_norm_sub_norm_le _ _
  have h5 : ‖v‖⁻¹ * ‖v - w‖ ≤ 1 * ‖v - w‖ := by gcongr
  have h6 : ‖v‖⁻¹ * |‖w‖ - ‖v‖| ≤ 1 * ‖v - w‖ := by gcongr
  linarith

theorem angular_smul (c : ℝ) (hc : c ≠ 0) (A : Tensor n) :
    angular (c • A) = (c / |c|) • angular A := by
  unfold angular
  rw [norm_smul, smul_smul, smul_smul, Real.norm_eq_abs, mul_inv]
  congr 1
  ring

theorem one_le_outer (j0 : Fin r → (k : Fin d) → Fin (n k)) (x : Idx j0 → ℝ) (i : Fin r) :
    1 ≤ ‖(outer (vecs j0 x i) : Tensor n)‖ := by
  have := PiLp.norm_apply_le (outer (vecs j0 x i) : Tensor n) (j0 i)
  rw [outer_apply] at this
  simpa [vecs_diag] using this

/-- The constant of the angular bound. -/
noncomputable def cst (n : Fin d → ℕ) (r : ℕ) : ℝ :=
  r * (2 * (Fintype.card ((k : Fin d) → Fin (n k)) * (d * 2 ^ d)))

theorem ang_bound (j0 : Fin r → (k : Fin d) → Fin (n k)) (x : Idx j0 → ℝ) (hx : x ∈ dom j0)
    (hinj : ∀ v, (jac (chartP j0) x).mulVec v = 0 → v = 0) (β : ℝ) (hβ : 0 ≤ β)
    (h : ∀ v, ∀ j ∈ (Finset.univ.filter fun p : Idx j0 => p.2.isSome),
      |v j| ≤ β * ‖(jac (chartP j0) x).mulVec v‖) :
    angCondAt (summand j0 x) ≤ ENNReal.ofReal (cst n r * (β + 1)) := by
  obtain ⟨hx1, hx0⟩ := hx
  let T : Matrix (Idx j0) (Idx j0) ℝ := Matrix.diagonal fun p => if p.2.isSome then 1 else 0
  have hT : ∀ v p, T.mulVec v p = if p.2.isSome then v p else 0 := by
    intro v p
    simp [T, Matrix.mulVec_diagonal]
  obtain ⟨c, hc, h2⟩ := inj_lower (Matrix.toLin' (jac (chartP j0) x)).toContinuousLinearMap
    (fun v hv => hinj v (by simpa using hv))
  obtain ⟨u, hu, h3⟩ := local_compare
    (Matrix.toLin' T).toContinuousLinearMap.hasStrictFDerivAt (x := x) (hasStrict (chartP j0) x)
    (a := β) hβ hc (fun v => by
      simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply]
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro p
      rw [hT]
      split_ifs with hp
      · exact h v p (by simpa using hp)
      · rw [norm_zero]; positivity) h2
  simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply] at h3
  have ha0 : ∀ i, summand j0 x i (j0 i) ≠ 0 := fun i => by rw [summand_diag]; exact hx0 i
  have hY : Tendsto (coord j0) (𝓝[{b | ∀ i, b i ∈ Segre n} \ {summand j0 x}] (summand j0 x)) (𝓝 x) := by
    have := (coord_cont j0 (summand j0 x) ha0).tendsto
    rw [coord_summand j0 x hx0] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hcoord : ∀ p, Tendsto (fun b => coord j0 b p)
      (𝓝[{b | ∀ i, b i ∈ Segre n} \ {summand j0 x}] (summand j0 x)) (𝓝 (x p)) :=
    fun p => (tendsto_pi_nhds.1 hY) p
  have e1 : ∀ᶠ b in 𝓝[{b | ∀ i, b i ∈ Segre n} \ {summand j0 x}] (summand j0 x), coord j0 b ∈ u :=
    hY hu
  have e2 : ∀ᶠ b in 𝓝[{b | ∀ i, b i ∈ Segre n} \ {summand j0 x}] (summand j0 x),
      ∀ i, 0 < coord j0 b ⟨i, none⟩ * x ⟨i, none⟩ := by
    rw [eventually_all]
    intro i
    have h4 := (hcoord ⟨i, none⟩).mul_const (x ⟨i, none⟩)
    exact h4.eventually (lt_mem_nhds (mul_self_pos.2 (hx0 i)))
  have e3 : ∀ᶠ b in 𝓝[{b | ∀ i, b i ∈ Segre n} \ {summand j0 x}] (summand j0 x),
      ∀ p : Idx j0, p.2.isSome → |coord j0 b p| < 2 := by
    rw [eventually_all]
    intro p
    by_cases hp : p.2.isSome
    · have h4 := (hcoord p).abs
      have h5 : |x p| < 2 := (hx1 p (by simpa using hp)).trans_lt (by norm_num)
      filter_upwards [h4.eventually (gt_mem_nhds h5)] with b hb _ using hb
    · exact Eventually.of_forall fun b hb => absurd hb hp
  refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [e1, e2, e3, self_mem_nhdsWithin] with b hb1 hb2 hb3 hb4
  refine ENNReal.div_le_of_le_mul ?_
  have hcst : 0 ≤ cst n r := by unfold cst; positivity
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  set y := coord j0 b with hy
  have hby : summand j0 y = b := by
    refine summand_coord j0 b hb4.1 fun i hi => ?_
    have := hb2 i
    have h6 : y ⟨i, none⟩ = 0 := hi
    rw [h6, zero_mul] at this
    exact lt_irrefl _ this
  have hxu : x ∈ u := mem_of_mem_nhds hu
  have h7 := h3 y hb1 x hxu
  set Δ := ‖T.mulVec y - T.mulVec x‖ with hΔ
  have hΔ0 : 0 ≤ Δ := norm_nonneg _
  have hcomp : ∀ p : Idx j0, p.2.isSome → |y p - x p| ≤ Δ := by
    intro p hp
    have := norm_le_pi_norm (T.mulVec y - T.mulVec x) p
    rw [Pi.sub_apply, hT, hT, if_pos hp, if_pos hp] at this
    exact this
  have h8 : ∀ i, ‖angular (b i) - angular (summand j0 x i)‖ ≤
      2 * (Fintype.card ((k : Fin d) → Fin (n k)) * (d * 2 ^ d)) * Δ := by
    intro i
    have h9 : angular (b i) - angular (summand j0 x i) = (x ⟨i, none⟩ / |x ⟨i, none⟩|) •
        (angular (outer (vecs j0 y i)) - angular (outer (vecs j0 x i))) := by
      have hy0 : y ⟨i, none⟩ ≠ 0 := fun h => by
        have := hb2 i
        rw [h, zero_mul] at this
        exact lt_irrefl _ this
      have hs : y ⟨i, none⟩ / |y ⟨i, none⟩| = x ⟨i, none⟩ / |x ⟨i, none⟩| := by
        rcases pos_and_pos_or_neg_and_neg_of_mul_pos (hb2 i) with ⟨p1, p2⟩ | ⟨p1, p2⟩
        · rw [abs_of_pos p1, abs_of_pos p2, div_self p1.ne', div_self p2.ne']
        · rw [abs_of_neg p1, abs_of_neg p2, div_neg, div_neg, div_self p1.ne, div_self p2.ne]
      rw [← hby]
      unfold summand
      rw [angular_smul _ hy0, angular_smul _ (hx0 i), hs, smul_sub]
    have h10 : ‖(x ⟨i, none⟩ / |x ⟨i, none⟩|)‖ = 1 := by
      rw [Real.norm_eq_abs, abs_div, abs_abs, div_self (abs_ne_zero.2 (hx0 i))]
    rw [h9, norm_smul, h10, one_mul]
    refine (normalize_diff _ _ (one_le_outer j0 y i) (one_le_outer j0 x i)).trans ?_
    rw [mul_assoc]
    gcongr
    refine (eucl_le _).trans ?_
    have h11 : ∀ j ∈ (Finset.univ : Finset ((k : Fin d) → Fin (n k))),
        |((outer (vecs j0 y i) : Tensor n) - outer (vecs j0 x i)) j| ≤ d * 2 ^ d * Δ := by
      intro j _
      have hvb : ∀ z : Idx j0 → ℝ, (∀ p : Idx j0, p.2.isSome → |z p| ≤ 2) → ∀ k,
          |vecs j0 z i k (j k)| ≤ 2 := by
        intro z hz k
        unfold vecs
        split_ifs with h
        · norm_num
        · exact hz _ rfl
      have := prod_diff Finset.univ (fun k => vecs j0 y i k (j k)) (fun k => vecs j0 x i k (j k)) Δ hΔ0
        (hvb y fun p hp => (hb3 p hp).le)
        (hvb x fun p hp => (hx1 p (by simpa using hp)).trans (by norm_num)) (by
          intro k
          simp only [vecs]
          split_ifs with h
          · simpa using hΔ0
          · exact hcomp _ rfl)
      simpa [outer_apply] using this
    refine (Finset.sum_le_card_nsmul _ _ _ h11).trans (le_of_eq ?_)
    rw [nsmul_eq_mul, Finset.card_univ]
    ring
  have h12 : Real.sqrt (∑ i, ‖angular (b i) - angular (summand j0 x i)‖ ^ 2) ≤ cst n r * Δ := by
    have := sum_sq_le fun i : Fin r => ‖angular (b i) - angular (summand j0 x i)‖
    simp only [norm_norm, abs_norm] at this
    refine this.trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => h8 i).trans (le_of_eq ?_))
    rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, cst]
    ring
  refine h12.trans ?_
  rw [mul_assoc]
  gcongr
  refine h7.trans ?_
  gcongr
  refine (le_emap_sub (chartP j0) y x).trans (le_of_eq ?_)
  rw [emap_chart, emap_chart, hby]

theorem card_idx (j0 : Fin r → (k : Fin d) → Fin (n k)) (hn : ∀ k, 1 ≤ n k) :
    ((Fintype.card (Idx j0) : ℕ) : ℝ) = r * (1 + ∑ k, ((n k : ℝ) - 1)) := by
  have h1 : Fintype.card (Idx j0) = r * (1 + ∑ k, (n k - 1)) := by
    rw [Fintype.card_sigma]
    have : ∀ i : Fin r, Fintype.card (Option (Σ k : Fin d, {l : Fin (n k) // l ≠ j0 i k})) =
        1 + ∑ k, (n k - 1) := by
      intro i
      rw [Fintype.card_option, Fintype.card_sigma, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [Fintype.card_subtype_compl]
    simp [this]
  rw [h1]
  push_cast
  congr 2
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Nat.cast_sub (hn k), Nat.cast_one]

theorem dom_meas (j0 : Fin r → (k : Fin d) → Fin (n k)) : MeasurableSet (dom j0) := by
  have : dom j0 = (⋂ j : Idx j0, ⋂ _ : j ∈ (Finset.univ.filter fun p : Idx j0 => p.2.isSome),
      {x | |x j| ≤ 1}) ∩ ⋂ i : Fin r, {x | x ⟨i, none⟩ ≠ 0} := by
    ext x; simp only [dom, mem_ofPred_eq, mem_inter_iff, mem_iInter]
  rw [this]
  refine MeasurableSet.inter (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_)
    (MeasurableSet.iInter fun i => ?_)
  · exact (isClosed_le (by fun_prop) continuous_const).measurableSet
  · exact (isOpen_ne_fun (by fun_prop) continuous_const).measurableSet

theorem chart_finite (hn : ∀ k, 1 ≤ n k) (φ : Tensor n → ℝ≥0∞) (c : ℝ) (hc : 0 ≤ c)
    (hφ : ∀ A ∈ sigma r n, φ A ≤ (1 + angCondNumber r A) * ENNReal.ofReal (c * Real.exp (-‖A‖ ^ 2 / 2)))
    (hd : 0 < d) :
    ∫⁻ A in sigma r n, φ A ∂(Measure.hausdorffMeasure (r * (1 + ∑ k, ((n k : ℝ) - 1)))) < ∞ := by
  have hcov : sigma r n ⊆ ⋃ j0 : Fin r → (k : Fin d) → Fin (n k), emap (chartP j0) '' dom j0 := by
    rintro A ⟨a, ha, haA⟩
    obtain ⟨j0, x, hx, hxa⟩ := cover a ha
    refine mem_iUnion.2 ⟨j0, x, hx, ?_⟩
    rw [emap_chart, hxa, haA]
  refine (lintegral_mono_set hcov).trans_lt ((lintegral_iUnion_le _ _).trans_lt ?_)
  rw [tsum_fintype, ENNReal.sum_lt_top]
  intro j0 _
  rw [← card_idx j0 hn]
  have hcst : 0 ≤ cst n r := by unfold cst; positivity
  refine core (chartP j0) (Finset.univ.filter fun p : Idx j0 => p.2.isSome) (dom j0) (dom_meas j0)
    (fun x hx => hx.1) φ ((1 + cst n r) * c) (by positivity) ?_
  intro x hx hinj β hβ h
  have hmem : summand j0 x ∈ decompositions r (emap (chartP j0) x) :=
    ⟨summand_mem j0 x hx.2 hd, (emap_chart j0 x).symm⟩
  refine (hφ _ ⟨_, hmem⟩).trans ?_
  have h1 : angCondNumber r (emap (chartP j0) x) ≤ ENNReal.ofReal (cst n r * (β + 1)) :=
    (iInf₂_le _ hmem).trans (ang_bound j0 x hx hinj β hβ h)
  have h2 : (1 : ℝ≥0∞) + angCondNumber r (emap (chartP j0) x) ≤
      ENNReal.ofReal ((1 + cst n r) * (β + 1)) := by
    refine (add_le_add le_rfl h1).trans ?_
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    nlinarith
  refine (mul_le_mul' h2 le_rfl).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul hc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  ring

end tensor

end ACN

open OMA.S_arxiv_1903_05527_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_1903_05527_c2.main := by
  intro d hd n hn r _ hid κ hκ ρ c hρ
  have hn1 : ∀ k, 1 ≤ n k := fun k => by have := hn k; omega
  have hd0 : 0 < d := by omega
  have hρ' : ∀ A ∈ sigma r n, ρ A ≤ ENNReal.ofReal (|c| * Real.exp (-‖A‖ ^ 2 / 2)) := by
    intro A hA
    refine (hρ A hA).trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr
    exact le_abs_self c
  constructor
  · refine ACN.chart_finite hn1 ρ |c| (abs_nonneg c) (fun A hA => ?_) hd0
    refine (hρ' A hA).trans ?_
    exact le_mul_of_one_le_left zero_le le_self_add
  · classical
    have h1 : ∫⁻ A in sigma r n, κ A * ρ A ∂(μH[r * (1 + ∑ k, ((n k : ℝ) - 1))] : Measure (Tensor n)) =
        ∫⁻ A in sigma r n, (if Identifiable r A then κ A * ρ A else 0)
          ∂(μH[r * (1 + ∑ k, ((n k : ℝ) - 1))] : Measure (Tensor n)) := by
      refine lintegral_congr_ae ?_
      filter_upwards [hid] with A hA
      rw [if_pos hA]
    rw [h1]
    refine ACN.chart_finite hn1 _ |c| (abs_nonneg c) (fun A hA => ?_) hd0
    split_ifs with h
    · rw [hκ A hA h]
      exact mul_le_mul' le_add_self (hρ' A hA)
    · exact zero_le
