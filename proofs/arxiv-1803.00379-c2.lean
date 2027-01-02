import OMAStatements.S_arxiv_1803_00379_c2
import Mathlib

/-!
Proof of arxiv-1803.00379-c2. The theorem is due to M. Braukhoff, https://arxiv.org/abs/1803.00379.
The argument here is our own and differs from the source's fixed point in time-dependent norms.
1. The datum minus the equilibrium extends to a bounded holomorphic function on a complex strip (Taylor series).
2. With f = F + exp(-t/τ) h(t, x - t ∇ε(p), p) the equation becomes
   ∂_t h = U exp(-t/τ) ∑_i (∂_i R h) (V_i h), a quadratic equation; h is the sum of a series h_n, where
   h_(n+1) is a time integral of ∑_j B(h_j, h_(n-j)). Cauchy estimates on shrinking strips and the Catalan
   recursion give geometric bounds as soon as τ is small.
3. Uniqueness: the three lines theorem bounds the gradient of the difference w of two solutions by
   a multiple of k M q^(k-1) when |w| ≤ M q^k; integration along the free characteristics gives |w| ≤ M 2^(-k)
   on a short time interval for every k, so w = 0 there, and one repeats.
-/

open MeasureTheory Filter Topology Metric
open scoped ContDiff

namespace BDB

lemma cdiff_of_CR {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] {f : E → ℂ} {L : E →L[ℝ] ℂ} {z : E}
    (h : HasFDerivAt f L z) (hI : ∀ v, L (Complex.I • v) = Complex.I * L v) :
    DifferentiableAt ℂ f z := by
  let M : E →L[ℂ] ℂ :=
    { toFun := L
      map_add' := L.map_add
      map_smul' := fun c v => by
        have h1 : c • v = (c.re : ℝ) • v + (c.im : ℝ) • (Complex.I • v) := by
          rw [← smul_assoc, ← one_smul ℂ v, ← smul_assoc, ← smul_assoc, ← smul_assoc, ← add_smul]
          congr 1
          simp [Complex.re_add_im]
        rw [h1, map_add, map_smul, map_smul, hI]
        simp only [Complex.real_smul, RingHom.id_apply, smul_eq_mul]
        conv_rhs => rw [← Complex.re_add_im c]
        ring
      cont := L.cont }
  have hM : M.restrictScalars ℝ = L := by ext v; rfl
  rw [← hM] at h
  exact (hasFDerivAt_of_restrictScalars ℝ h rfl).differentiableAt

lemma fderiv_slice {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] {H : ℝ × E → ℂ} {w : ℝ × E}
    (h : DifferentiableAt ℝ H w) (hc : DifferentiableAt ℂ (fun z => H (w.1, z)) w.2) (v : E) :
    fderiv ℝ H w (0, v) = fderiv ℂ (fun z => H (w.1, z)) w.2 v := by
  have h1 : HasFDerivAt (fun z => H (w.1, z)) ((fderiv ℝ H w).comp (ContinuousLinearMap.inr ℝ ℝ E)) w.2 :=
    HasFDerivAt.comp (g := H) w.2 (by simpa using h.hasFDerivAt) (hasFDerivAt_prodMk_right w.1 w.2)
  have h2 := h1.unique (hc.hasFDerivAt.restrictScalars ℝ)
  have h3 := congrArg (fun L => L v) h2
  simpa using h3

lemma CR_of_cdiff {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] {H : ℝ × E → ℂ} {w : ℝ × E}
    (h : DifferentiableAt ℝ H w) (hc : DifferentiableAt ℂ (fun z => H (w.1, z)) w.2) (v : E) :
    fderiv ℝ H w (0, Complex.I • v) = Complex.I * fderiv ℝ H w (0, v) := by
  rw [fderiv_slice h hc, fderiv_slice h hc, map_smul, smul_eq_mul]

lemma cdiff_of_CR' {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] {H : ℝ × E → ℂ} {w : ℝ × E} {L : ℝ × E →L[ℝ] ℂ}
    (h : HasFDerivAt H L w) (hI : ∀ v, L (0, Complex.I • v) = Complex.I * L (0, v)) :
    DifferentiableAt ℂ (fun z => H (w.1, z)) w.2 := by
  have h1 : HasFDerivAt (fun z => H (w.1, z)) (L.comp (ContinuousLinearMap.inr ℝ ℝ E)) w.2 :=
    HasFDerivAt.comp (g := H) w.2 (by simpa using h) (hasFDerivAt_prodMk_right w.1 w.2)
  exact cdiff_of_CR h1 (fun v => by simpa using hI v)

section param
variable {W V : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [MeasurableSpace W]
    [BorelSpace W] [SecondCountableTopology W] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [ProperSpace V]

lemma param_fderiv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure W) [IsFiniteMeasureOnCompacts μ] {Q : Set W} (hQ : IsCompact Q)
    {S : Set (W × V)} (hS : IsOpen S) {K : W × V → F} (hK : ContDiffOn ℝ 1 K S) {v : V}
    {O : Set V} (hO : IsOpen O) (hQO : ∀ q ∈ Q, ∀ v ∈ O, (q, v) ∈ S) (hv : v ∈ O) :
    HasFDerivAt (fun v => ∫ q in Q, K (q, v) ∂μ)
      (∫ q in Q, (fderiv ℝ K (q, v)).comp (ContinuousLinearMap.inr ℝ W V) ∂μ) v := by
  have hQm : MeasurableSet Q := hQ.measurableSet
  obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1 hO v hv
  have hcb : closedBall v (r/2) ⊆ O := (closedBall_subset_ball (by linarith)).trans hrO
  have hcD : ContinuousOn (fun x => (fderiv ℝ K x).comp (ContinuousLinearMap.inr ℝ W V)) S :=
    (hK.continuousOn_fderiv_of_isOpen hS le_rfl).clm_comp continuousOn_const
  have hCS : Q ×ˢ closedBall v (r/2) ⊆ S := fun x hx => hQO x.1 hx.1 x.2 (hcb hx.2)
  obtain ⟨M, hM⟩ := (hQ.prod (isCompact_closedBall v (r/2))).exists_bound_of_continuousOn
    (hcD.mono hCS)
  have hslice : ∀ v ∈ O, ContinuousOn (fun q => (q, v)) Q := fun v _ => by fun_prop
  have hKc : ∀ v ∈ O, ContinuousOn (fun q => K (q, v)) Q := fun v hv =>
    hK.continuousOn.comp (hslice v hv) (fun q hq => hQO q hq v hv)
  have : IsFiniteMeasure (μ.restrict Q) := ⟨by simpa using hQ.measure_lt_top⟩
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le (s := ball v (r/2))
    (F' := fun v q => (fderiv ℝ K (q, v)).comp (ContinuousLinearMap.inr ℝ W V))
    (bound := fun _ => M) (ball_mem_nhds v (by linarith))
  · filter_upwards [hO.mem_nhds hv] with x hx
    exact (hKc x hx).aestronglyMeasurable_of_isCompact hQ hQm
  · exact (hKc v hv).integrableOn_compact hQ
  · exact ContinuousOn.aestronglyMeasurable_of_isCompact
      (hcD.comp (hslice v hv) (fun q hq => hQO q hq v hv)) hQ hQm
  · filter_upwards [ae_restrict_mem hQm] with q hq x hx
    exact hM (q, x) ⟨hq, ball_subset_closedBall hx⟩
  · exact integrable_const _
  · filter_upwards [ae_restrict_mem hQm] with q hq x hx
    have h1 : DifferentiableAt ℝ K (q, x) :=
      (hK.differentiableOn one_ne_zero).differentiableAt
        (hS.mem_nhds (hQO q hq x (hcb (ball_subset_closedBall hx))))
    exact h1.hasFDerivAt.comp x (hasFDerivAt_prodMk_right q x)

lemma param_contDiff (μ : Measure W) [IsFiniteMeasureOnCompacts μ] {Q : Set W} (hQ : IsCompact Q)
    {S : Set (W × V)} (hS : IsOpen S) {O : Set V} (hO : IsOpen O)
    (hQO : ∀ q ∈ Q, ∀ v ∈ O, (q, v) ∈ S) :
    ∀ (n : ℕ) (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (K : W × V → F),
      ContDiffOn ℝ ∞ K S → ContDiffOn ℝ n (fun v => ∫ q in Q, K (q, v) ∂μ) O := by
  intro n
  induction n with
  | zero =>
    intro F _ _ K hK
    have h := fun v (hv : v ∈ O) => param_fderiv μ hQ hS (hK.of_le (by norm_num)) hO hQO hv
    exact contDiffOn_zero.2 (fun v hv => (h v hv).continuousAt.continuousWithinAt)
  | succ n ih =>
    intro F _ _ K hK
    have h := fun v (hv : v ∈ O) => param_fderiv μ hQ hS (hK.of_le (by norm_num)) hO hQO hv
    push_cast
    rw [contDiffOn_succ_iff_fderiv_of_isOpen hO]
    refine ⟨fun v hv => (h v hv).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    have h2 := ih (V →L[ℝ] F) (fun x => (fderiv ℝ K x).comp (ContinuousLinearMap.inr ℝ W V))
      ((hK.fderiv_of_isOpen hS (by norm_num)).clm_comp contDiffOn_const)
    exact h2.congr (fun v hv => (h v hv).fderiv)

lemma param_contDiff' (μ : Measure W) [IsFiniteMeasureOnCompacts μ] {Q : Set W} (hQ : IsCompact Q)
    {S : Set (W × V)} (hS : IsOpen S) {O : Set V} (hO : IsOpen O)
    (hQO : ∀ q ∈ Q, ∀ v ∈ O, (q, v) ∈ S) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : W × V → F} (hK : ContDiffOn ℝ ∞ K S) :
    ContDiffOn ℝ ∞ (fun v => ∫ q in Q, K (q, v) ∂μ) O :=
  contDiffOn_infty.2 fun n => param_contDiff μ hQ hS hO hQO n F K hK
end param

lemma param_cdiff {W E : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [MeasurableSpace W]
    [BorelSpace W] [SecondCountableTopology W] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [ProperSpace E]
    (μ : Measure W) [IsFiniteMeasureOnCompacts μ] {Q : Set W} (hQ : IsCompact Q)
    {S : Set (W × (ℝ × E))} (hS : IsOpen S) {K : W × (ℝ × E) → ℂ} (hK : ContDiffOn ℝ ∞ K S)
    {v : ℝ × E} {O : Set (ℝ × E)} (hO : IsOpen O) (hQO : ∀ q ∈ Q, ∀ v ∈ O, (q, v) ∈ S)
    (hv : v ∈ O) (hc : ∀ q ∈ Q, DifferentiableAt ℂ (fun z => K (q, (v.1, z))) v.2) :
    DifferentiableAt ℂ (fun z => ∫ q in Q, K (q, (v.1, z)) ∂μ) v.2 := by
  have hQm : MeasurableSet Q := hQ.measurableSet
  have h := param_fderiv μ hQ hS (hK.of_le (by norm_num)) hO hQO hv
  have hcD : ContinuousOn (fun x => (fderiv ℝ K x).comp (ContinuousLinearMap.inr ℝ W (ℝ × E))) S :=
    ((hK.of_le (m := 1) (by norm_num)).continuousOn_fderiv_of_isOpen hS le_rfl).clm_comp continuousOn_const
  have hint : Integrable (fun q => (fderiv ℝ K (q, v)).comp (ContinuousLinearMap.inr ℝ W (ℝ × E))) (μ.restrict Q) :=
    ContinuousOn.integrableOn_compact hQ (hcD.comp (by fun_prop) (fun q hq => hQO q hq v hv))
  refine cdiff_of_CR' (H := fun v => ∫ q in Q, K (q, v) ∂μ) h (fun u => ?_)
  rw [ContinuousLinearMap.integral_apply hint, ContinuousLinearMap.integral_apply hint,
    ← integral_const_mul]
  refine setIntegral_congr_fun hQm (fun q hq => ?_)
  have h1 : DifferentiableAt ℝ K (q, v) :=
    (hK.differentiableOn (by norm_num)).differentiableAt (hS.mem_nhds (hQO q hq v hv))
  have h2 : HasFDerivAt (fun x => K (q, x)) ((fderiv ℝ K (q, v)).comp (ContinuousLinearMap.inr ℝ W (ℝ × E))) v :=
    h1.hasFDerivAt.comp v (hasFDerivAt_prodMk_right q v)
  have h3 := CR_of_cdiff (H := fun x => K (q, x)) h2.differentiableAt (hc q hq) u
  rw [h2.fderiv] at h3
  exact h3

/-! ### domain -/
abbrev Z (d : ℕ) : Type := (Fin d → ℂ) × (Fin d → ℂ)

def imN {d : ℕ} (y : Fin d → ℂ) : ℝ := ‖fun i => (y i).im‖
def cr {d : ℕ} (x : Fin d → ℝ) : Fin d → ℂ := fun i => (x i : ℂ)
def N {d : ℕ} (K t : ℝ) (z : Z d) : ℝ := imN z.1 + K * (1 + t ^ 2) * imN z.2
def Om (d : ℕ) (K a : ℝ) : Set (ℝ × Z d) := {w | N K w.1 w.2 < a}

lemma imN_nonneg {d : ℕ} (y : Fin d → ℂ) : 0 ≤ imN y := norm_nonneg _
lemma imN_cr {d : ℕ} (x : Fin d → ℝ) : imN (cr x) = 0 := by
  unfold imN cr; simp only [Complex.ofReal_im]; exact norm_zero
lemma le_imN {d : ℕ} (y : Fin d → ℂ) (i : Fin d) : |(y i).im| ≤ imN y :=
  norm_le_pi_norm (fun i => (y i).im) i
lemma imN_le {d : ℕ} {y : Fin d → ℂ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, |(y i).im| ≤ c) : imN y ≤ c :=
  (pi_norm_le_iff_of_nonneg hc).2 h
lemma imN_add {d : ℕ} (y y' : Fin d → ℂ) : imN (y + y') ≤ imN y + imN y' := by
  unfold imN
  have : (fun i => ((y + y') i).im) = (fun i => (y i).im) + fun i => (y' i).im := by
    ext i; simp
  rw [this]; exact norm_add_le _ _
lemma imN_smul_le {d : ℕ} (c : ℂ) (y : Fin d → ℂ) : imN (c • y) ≤ ‖c‖ * ‖y‖ := by
  refine imN_le (by positivity) (fun i => ?_)
  calc |((c • y) i).im| ≤ ‖(c • y) i‖ := Complex.abs_im_le_norm _
    _ ≤ ‖c • y‖ := norm_le_pi_norm _ i
    _ = _ := norm_smul _ _
lemma continuous_imN {d : ℕ} : Continuous (imN : (Fin d → ℂ) → ℝ) := by
  unfold imN; fun_prop
lemma isOpen_Om (d : ℕ) (K a : ℝ) : IsOpen (Om d K a) := by
  have h1 : Continuous fun w : ℝ × Z d => imN w.2.1 := continuous_imN.comp (by fun_prop)
  have h2 : Continuous fun w : ℝ × Z d => imN w.2.2 := continuous_imN.comp (by fun_prop)
  have h3 : Continuous fun w : ℝ × Z d => K * (1 + w.1 ^ 2) := by fun_prop
  exact isOpen_lt (h1.add (h3.mul h2)) continuous_const
lemma N_mono {d : ℕ} {K s t : ℝ} (hK : 0 ≤ K) (h : s ^ 2 ≤ t ^ 2) (z : Z d) : N K s z ≤ N K t z := by
  unfold N
  have := imN_nonneg z.2
  gcongr
lemma N_nonneg {d : ℕ} {K : ℝ} (hK : 0 ≤ K) (t : ℝ) (z : Z d) : 0 ≤ N K t z := by
  unfold N; have := imN_nonneg z.1; have := imN_nonneg z.2; positivity
lemma N_add {d : ℕ} {K : ℝ} (hK : 0 ≤ K) (t : ℝ) (z z' : Z d) : N K t (z + z') ≤ N K t z + N K t z' := by
  unfold N
  have h1 := imN_add z.1 z'.1
  have h2 := imN_add z.2 z'.2
  have h3 : K * (1 + t ^ 2) * imN (z + z').2 ≤ K * (1 + t ^ 2) * (imN z.2 + imN z'.2) := by
    gcongr; exact h2
  have h4 : imN (z + z').1 ≤ imN z.1 + imN z'.1 := h1
  linarith
lemma real_mem {d : ℕ} {K a : ℝ} (ha : 0 < a) (t : ℝ) (x p : Fin d → ℝ) :
    ((t, (cr x, cr p)) : ℝ × Z d) ∈ Om d K a := by
  simp [Om, N, imN_cr, ha]

structure Good (d : ℕ) (K a : ℝ) (H : ℝ × Z d → ℂ) : Prop where
  smooth : ContDiffOn ℝ ∞ H (Om d K a)
  hol : ∀ w ∈ Om d K a, DifferentiableAt ℂ (fun z => H (w.1, z)) w.2
  real : ∀ (t : ℝ) (x p : Fin d → ℝ), (H (t, (cr x, cr p))).im = 0
  per : ∀ (t : ℝ) (y p : Fin d → ℂ) (i : Fin d), H (t, (y, p + Pi.single i 1)) = H (t, (y, p))

lemma Good.diffAt {d : ℕ} {K a : ℝ} {H : ℝ × Z d → ℂ} (h : Good d K a H) {w : ℝ × Z d}
    (hw : w ∈ Om d K a) : DifferentiableAt ℝ H w :=
  (h.smooth.differentiableOn (by norm_num)).differentiableAt ((isOpen_Om d K a).mem_nhds hw)

lemma Good.mul {d : ℕ} {K a : ℝ} {H H' : ℝ × Z d → ℂ} (h : Good d K a H) (h' : Good d K a H') :
    Good d K a (fun w => H w * H' w) where
  smooth := h.smooth.mul h'.smooth
  hol := fun w hw => (h.hol w hw).mul (h'.hol w hw)
  real := fun t x p => by rw [Complex.mul_im, h.real, h'.real]; simp
  per := fun t y p i => by rw [h.per, h'.per]

lemma Good.sub {d : ℕ} {K a : ℝ} {H H' : ℝ × Z d → ℂ} (h : Good d K a H) (h' : Good d K a H') :
    Good d K a (fun w => H w - H' w) where
  smooth := h.smooth.sub h'.smooth
  hol := fun w hw => (h.hol w hw).sub (h'.hol w hw)
  real := fun t x p => by rw [Complex.sub_im, h.real, h'.real]; simp
  per := fun t y p i => by rw [h.per, h'.per]

lemma Good.sum {d : ℕ} {K a : ℝ} {ι : Type} (s : Finset ι) {H : ι → ℝ × Z d → ℂ}
    (h : ∀ i, Good d K a (H i)) : Good d K a (fun w => ∑ i ∈ s, H i w) where
  smooth := ContDiffOn.sum fun i _ => (h i).smooth
  hol := fun w hw => by
    have := DifferentiableAt.fun_sum (𝕜 := ℂ) (u := s) (A := fun i z => H i (w.1, z)) (x := w.2)
      (fun i _ => (h i).hol w hw)
    exact this
  real := fun t x p => by rw [Complex.im_sum]; exact Finset.sum_eq_zero fun i _ => (h i).real t x p
  per := fun t y p i => Finset.sum_congr rfl fun j _ => (h j).per t y p i

lemma good_time {d : ℕ} {K a : ℝ} {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) :
    Good d K a (fun w => (c w.1 : ℂ)) where
  smooth := (Complex.ofRealCLM.contDiff.comp (hc.comp contDiff_fst)).contDiffOn
  hol := fun w _ => by
    change DifferentiableAt ℂ (fun _ : Z d => ((c w.1 : ℝ) : ℂ)) w.2
    exact differentiableAt_const _
  real := fun t x p => Complex.ofReal_im _
  per := fun t y p i => rfl

lemma good_mom {d : ℕ} {K a : ℝ} {ψ : ℂ → ℂ} (hψ : ContDiff ℂ ∞ ψ) (hr : ∀ x : ℝ, (ψ x).im = 0)
    (hp : ∀ w, ψ (w + 1) = ψ w) (i : Fin d) : Good d K a (fun w => ψ (w.2.2 i)) where
  smooth := by
    have h1 : ContDiff ℝ ∞ ψ := hψ.restrict_scalars ℝ
    have h2 : ContDiff ℝ ∞ (fun w : ℝ × Z d => w.2.2 i) := by fun_prop
    exact (h1.comp h2).contDiffOn
  hol := fun w _ => by
    have h1 : Differentiable ℂ ψ := hψ.differentiable (by norm_num)
    have h2 : Differentiable ℂ (fun z : Z d => z.2 i) := by fun_prop
    exact (h1.comp h2).differentiableAt
  real := fun t x p => hr (p i)
  per := fun t y p j => by
    rcases eq_or_ne i j with rfl | h
    · simp [hp]
    · simp [h]

/-! ### directional derivative -/
noncomputable def Dop {d : ℕ} (v : Z d) (H : ℝ × Z d → ℂ) : ℝ × Z d → ℂ := fun w => fderiv ℝ H w (0, v)

lemma Good.dop {d : ℕ} {K a : ℝ} (ha : 0 < a) {H : ℝ × Z d → ℂ} (h : Good d K a H)
    (v1 v2 : Fin d → ℝ) : Good d K a (Dop (cr v1, cr v2) H) where
  smooth := (h.smooth.fderiv_of_isOpen (isOpen_Om d K a) (by norm_num)).clm_apply contDiffOn_const
  hol := fun w hw => by
    have hU := (isOpen_Om d K a).mem_nhds hw
    have hD : DifferentiableAt ℝ (fderiv ℝ H) w :=
      ((h.smooth.fderiv_of_isOpen (m := ∞) (isOpen_Om d K a) (by norm_num)).differentiableOn
        (by norm_num)).differentiableAt hU
    have hsym : IsSymmSndFDerivAt ℝ H w := by
      refine (h.smooth.contDiffAt hU).isSymmSndFDerivAt ?_
      rw [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)
    have hap : ∀ u : ℝ × Z d, HasFDerivAt (fun w => fderiv ℝ H w u) ((fderiv ℝ (fderiv ℝ H) w).flip u) w := by
      intro u
      have := hD.hasFDerivAt.clm_apply (hasFDerivAt_const u w)
      simpa using this
    refine cdiff_of_CR' (hap (0, (cr v1, cr v2))) (fun u => ?_)
    have h1 : (fun w => fderiv ℝ H w (0, Complex.I • u)) =ᶠ[𝓝 w] fun w => Complex.I * fderiv ℝ H w (0, u) := by
      filter_upwards [hU] with w' hw'
      exact CR_of_cdiff (h.diffAt hw') (h.hol w' hw') u
    have h2 := (hap (0, Complex.I • u)).unique
      (((hap (0, u)).const_mul Complex.I).congr_of_eventuallyEq h1)
    have h3 := congrArg (fun L => L (0, (cr v1, cr v2))) h2
    simp only [ContinuousLinearMap.flip_apply, _root_.smul_apply, smul_eq_mul] at h3 ⊢
    rw [hsym.eq, h3, hsym.eq]
  real := fun t x p => by
    have hw := real_mem (K := K) ha t x p
    have h1 := (h.diffAt hw).hasFDerivAt
    have h2 : HasDerivAt (fun s : ℝ => ((t, (cr (x + s • v1), cr (p + s • v2))) : ℝ × Z d))
        (0, (cr v1, cr v2)) 0 := by
      refine (hasDerivAt_const _ _).prodMk (HasDerivAt.prodMk ?_ ?_)
      · refine hasDerivAt_pi.2 fun i => ?_
        have := (((hasDerivAt_id (0:ℝ)).mul_const (v1 i)).const_add (x i)).ofReal_comp
        simpa [cr] using this
      · refine hasDerivAt_pi.2 fun i => ?_
        have := (((hasDerivAt_id (0:ℝ)).mul_const (v2 i)).const_add (p i)).ofReal_comp
        simpa [cr] using this
    have h3 : HasDerivAt (fun s : ℝ => H (t, (cr (x + s • v1), cr (p + s • v2))))
        (fderiv ℝ H (t, (cr x, cr p)) (0, (cr v1, cr v2))) 0 := by
      refine HasFDerivAt.comp_hasDerivAt (l := H) (0:ℝ) ?_ h2
      simpa using h1
    have h4 := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) h3)
    have h5 : (⇑Complex.imCLM ∘ fun s : ℝ => H (t, (cr (x + s • v1), cr (p + s • v2)))) = fun _ => 0 := by
      ext s; exact h.real _ _ _
    rw [h5] at h4
    exact h4.unique (hasDerivAt_const _ _)
  per := fun t y p i => by
    unfold Dop
    have h1 : (fun w : ℝ × Z d => H (w + (0, (0, Pi.single i 1)))) = H := by
      ext w
      obtain ⟨t, y, p⟩ := w
      simpa using h.per t y p i
    have h2 := fderiv_comp_add_right (𝕜 := ℝ) (f := H) (x := (t, (y, p))) (0, (0, Pi.single i 1))
    rw [h1] at h2
    rw [h2]
    simp

/-! ### averaging and time integration -/
structure Vel (K : ℝ) (φ ψ : ℂ → ℂ) : Prop where
  one_le : 1 ≤ K
  smooth : ContDiff ℂ ∞ φ
  real : ∀ x : ℝ, (φ x).im = 0
  per : ∀ w, φ (w + 1) = φ w
  smooth' : ContDiff ℂ ∞ ψ
  real' : ∀ x : ℝ, (ψ x).im = 0
  per' : ∀ w, ψ (w + 1) = ψ w
  deriv : ∀ w, HasDerivAt φ (ψ w) w
  bd : ∀ w : ℂ, |w.im| ≤ 1 → ‖ψ w‖ ≤ K

def sh {d : ℕ} (φ : ℂ → ℂ) (q : Fin d → ℝ) (w : ℝ × Z d) : Z d :=
  (fun i => w.2.1 i + w.1 * φ (w.2.2 i) - w.1 * φ (q i), cr q)

lemma Vel.im_le {K : ℝ} {φ ψ : ℂ → ℂ} (hv : Vel K φ ψ) (w : ℂ) (hw : |w.im| ≤ 1) :
    |(φ w).im| ≤ K * |w.im| := by
  have hconv : Convex ℝ {w : ℂ | |w.im| ≤ 1} := by
    have : {w : ℂ | |w.im| ≤ 1} = Complex.imCLM ⁻¹' (Set.Icc (-1) 1) := by
      ext w; simp [abs_le]
    rw [this]
    exact (convex_Icc _ _).linear_preimage Complex.imCLM.toLinearMap
  have h := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℂ) (f := φ) (f' := ψ) (C := K)
    (fun x _ => (hv.deriv x).hasDerivWithinAt) (fun x hx => hv.bd x hx)
    (x := (w.re : ℂ)) (y := w) (by change |((w.re : ℂ)).im| ≤ 1; simp) hw
  have h1 : (φ w).im = (φ w - φ (w.re : ℂ)).im := by rw [Complex.sub_im, hv.real]; simp
  have h2 : w - (w.re : ℂ) = w.im * Complex.I := by
    apply Complex.ext <;> simp
  rw [h1]
  refine (Complex.abs_im_le_norm _).trans (h.trans ?_)
  rw [h2]; simp

lemma sh_N {d : ℕ} {K a : ℝ} {φ ψ : ℂ → ℂ} (hv : Vel K φ ψ) (ha : a ≤ 1) (q : Fin d → ℝ)
    {w : ℝ × Z d} (hw : w ∈ Om d K a) : N K w.1 (sh φ q w) ≤ N K w.1 w.2 := by
  have hK := hv.one_le
  have hp : imN w.2.2 ≤ 1 := by
    have h1 : N K w.1 w.2 < a := hw
    unfold N at h1
    have := imN_nonneg w.2.1
    have h2 := imN_nonneg w.2.2
    have h3 : 1 ≤ K * (1 + w.1 ^ 2) := by nlinarith [sq_nonneg w.1]
    nlinarith
  unfold N sh
  simp only [imN_cr, mul_zero, add_zero]
  have h2 := imN_nonneg w.2.2
  have h0 := imN_nonneg w.2.1
  refine imN_le (by positivity) (fun i => ?_)
  have e : (w.2.1 i + w.1 * φ (w.2.2 i) - w.1 * φ (q i)).im = (w.2.1 i).im + w.1 * (φ (w.2.2 i)).im := by
    simp [hv.real]
  rw [e]
  have h3 := hv.im_le (w.2.2 i) ((le_imN w.2.2 i).trans hp)
  have h4 := le_imN w.2.2 i
  have h5 := le_imN w.2.1 i
  have h6 : |w.1| ≤ 1 + w.1 ^ 2 := by nlinarith [sq_nonneg (|w.1| - 1), sq_abs w.1, abs_nonneg w.1]
  calc |(w.2.1 i).im + w.1 * (φ (w.2.2 i)).im| ≤ |(w.2.1 i).im| + |w.1| * |(φ (w.2.2 i)).im| := by
        rw [← abs_mul]; exact abs_add_le _ _
    _ ≤ imN w.2.1 + (1 + w.1 ^ 2) * (K * imN w.2.2) := by
        gcongr; exact h3.trans (by gcongr)
    _ = _ := by ring

lemma sh_mem {d : ℕ} {K a : ℝ} {φ ψ : ℂ → ℂ} (hv : Vel K φ ψ) (ha : a ≤ 1) (q : Fin d → ℝ)
    {w : ℝ × Z d} (hw : w ∈ Om d K a) : (w.1, sh φ q w) ∈ Om d K a :=
  lt_of_le_of_lt (sh_N hv ha q hw) hw

noncomputable def Rop {d : ℕ} (φ : ℂ → ℂ) (H : ℝ × Z d → ℂ) : ℝ × Z d → ℂ :=
  fun w => ∫ q in Set.Icc (0 : Fin d → ℝ) 1, H (w.1, sh φ q w)

lemma im_zero_eq {z : ℂ} (h : z.im = 0) : z = ((z.re : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [h]

lemma im_integral_zero {α : Type} [MeasurableSpace α] (μ : Measure α) {f : α → ℂ}
    (h : ∀ x, (f x).im = 0) : (∫ x, f x ∂μ).im = 0 := by
  have h2 : ∫ x, f x ∂μ = ∫ x, (((f x).re : ℝ) : ℂ) ∂μ :=
    integral_congr_ae (ae_of_all _ fun x => im_zero_eq (h x))
  rw [h2, integral_complex_ofReal]; exact Complex.ofReal_im _

lemma contDiff_sh {d : ℕ} {K : ℝ} {φ ψ : ℂ → ℂ} (hv : Vel K φ ψ) :
    ContDiff ℝ ∞ (fun x : (Fin d → ℝ) × (ℝ × Z d) => ((x.2.1, sh φ x.1 x.2) : ℝ × Z d)) := by
  have h1 : ContDiff ℝ ∞ φ := hv.smooth.restrict_scalars ℝ
  have h0 : ContDiff ℝ ∞ (fun r : ℝ => (r : ℂ)) := Complex.ofRealCLM.contDiff
  have hc : ContDiff ℝ ∞ (fun x : (Fin d → ℝ) × (ℝ × Z d) => cr x.1) :=
    contDiff_pi.2 fun i => h0.comp (by fun_prop : ContDiff ℝ ∞ (fun x : (Fin d → ℝ) × (ℝ × Z d) => x.1 i))
  refine ContDiff.prodMk (by fun_prop) (ContDiff.prodMk (contDiff_pi.2 fun i => ?_) hc)
  have ht : ContDiff ℝ ∞ (fun x : (Fin d → ℝ) × (ℝ × Z d) => (x.2.1 : ℂ)) := h0.comp (by fun_prop)
  refine (ContDiff.add (by fun_prop) (ht.mul (h1.comp (by fun_prop)))).sub (ht.mul (h1.comp ?_))
  exact h0.comp (by fun_prop : ContDiff ℝ ∞ (fun x : (Fin d → ℝ) × (ℝ × Z d) => x.1 i))

lemma cdiff_sh {d : ℕ} {K : ℝ} {φ ψ : ℂ → ℂ} (hv : Vel K φ ψ) (q : Fin d → ℝ) (t : ℝ) :
    Differentiable ℂ (fun z : Z d => sh φ q (t, z)) := by
  have h1 : Differentiable ℂ φ := hv.smooth.differentiable (by norm_num)
  unfold sh
  refine Differentiable.prodMk (differentiable_pi.2 fun i => ?_) (differentiable_const _)
  have h2 : Differentiable ℂ (fun z : Z d => φ (z.2 i)) :=
    h1.comp (by fun_prop : Differentiable ℂ (fun z : Z d => z.2 i))
  change Differentiable ℂ fun z : Z d => z.1 i + (t : ℂ) * φ (z.2 i) - (t : ℂ) * φ (q i)
  fun_prop

lemma sh_real {d : ℕ} {K : ℝ} {φ ψ : ℂ → ℂ} (hv : Vel K φ ψ) (q : Fin d → ℝ) (t : ℝ) (x p : Fin d → ℝ) :
    sh φ q (t, (cr x, cr p)) = (cr (fun i => x i + t * (φ (p i)).re - t * (φ (q i)).re), cr q) := by
  unfold sh
  refine Prod.ext (funext fun i => ?_) rfl
  have h1 := im_zero_eq (hv.real (p i))
  have h2 := im_zero_eq (hv.real (q i))
  simp only [cr]
  push_cast
  rw [← h1, ← h2]

lemma Good.rop {d : ℕ} {K a : ℝ} {φ ψ : ℂ → ℂ} (hv : Vel K φ ψ) (ha : a ≤ 1) {H : ℝ × Z d → ℂ}
    (h : Good d K a H) : Good d K a (Rop φ H) := by
  have hS : IsOpen {x : (Fin d → ℝ) × (ℝ × Z d) | (x.2.1, sh φ x.1 x.2) ∈ Om d K a} :=
    (isOpen_Om d K a).preimage (contDiff_sh hv).continuous
  have hK : ContDiffOn ℝ ∞ (fun x : (Fin d → ℝ) × (ℝ × Z d) => H (x.2.1, sh φ x.1 x.2))
      {x : (Fin d → ℝ) × (ℝ × Z d) | (x.2.1, sh φ x.1 x.2) ∈ Om d K a} :=
    h.smooth.comp (contDiff_sh hv).contDiffOn (fun x hx => hx)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact param_contDiff' volume isCompact_Icc hS (isOpen_Om d K a) (fun q _ w hw => sh_mem hv ha q hw) hK
  · intro w hw
    refine param_cdiff volume isCompact_Icc hS hK (isOpen_Om d K a) (fun q _ w hw => sh_mem hv ha q hw) hw
      (fun q _ => ?_)
    exact DifferentiableAt.comp (g := fun z => H (w.1, z)) w.2 (h.hol _ (sh_mem hv ha q hw))
      (cdiff_sh hv q w.1).differentiableAt
  · intro t x p
    refine im_integral_zero _ fun q => ?_
    simp only [sh_real hv]
    exact h.real _ _ _
  · intro t y p i
    unfold Rop
    have : ∀ q : Fin d → ℝ, sh φ q (t, (y, p + Pi.single i 1)) = sh φ q (t, (y, p)) := by
      intro q
      unfold sh
      refine Prod.ext (funext fun j => ?_) rfl
      rcases eq_or_ne j i with rfl | hj
      · simp [hv.per]
      · simp [hj]
    simp only [this]

noncomputable def Top' {d : ℕ} (H : ℝ × Z d → ℂ) : ℝ × Z d → ℂ :=
  fun w => ∫ s in (0:ℝ)..w.1, H (s, w.2)

lemma Top'_eq {d : ℕ} (H : ℝ × Z d → ℂ) (w : ℝ × Z d) :
    Top' H w = (w.1 : ℂ) * ∫ s in Set.Icc (0:ℝ) 1, H (s * w.1, w.2) := by
  unfold Top'
  have := intervalIntegral.smul_integral_comp_mul_right (a := 0) (b := 1) (fun s => H (s, w.2)) w.1
  rw [zero_mul, one_mul] at this
  rw [← this, intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    Complex.real_smul]

lemma Good.top {d : ℕ} {K a : ℝ} (hK0 : 0 ≤ K) {H : ℝ × Z d → ℂ}
    (h : Good d K a H) : Good d K a (Top' H) := by
  have hm : ContDiff ℝ ∞ (fun x : ℝ × (ℝ × Z d) => ((x.1 * x.2.1, x.2.2) : ℝ × Z d)) := by fun_prop
  have hS : IsOpen {x : ℝ × (ℝ × Z d) | (x.1 * x.2.1, x.2.2) ∈ Om d K a} :=
    (isOpen_Om d K a).preimage hm.continuous
  have hQ : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ w ∈ Om d K a, (s * w.1, w.2) ∈ Om d K a := by
    intro s hs w hw
    refine lt_of_le_of_lt (N_mono hK0 ?_ w.2) hw
    rw [mul_pow]
    have : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
    nlinarith [sq_nonneg w.1]
  have hK : ContDiffOn ℝ ∞ (fun x : ℝ × (ℝ × Z d) => H (x.1 * x.2.1, x.2.2))
      {x : ℝ × (ℝ × Z d) | (x.1 * x.2.1, x.2.2) ∈ Om d K a} :=
    h.smooth.comp hm.contDiffOn (fun x hx => hx)
  have h1 : Good d K a (fun w => ∫ s in Set.Icc (0:ℝ) 1, H (s * w.1, w.2)) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact param_contDiff' volume isCompact_Icc hS (isOpen_Om d K a) hQ hK
    · intro w hw
      exact param_cdiff volume isCompact_Icc hS hK (isOpen_Om d K a) hQ hw
        (fun s hs => h.hol (s * w.1, w.2) (hQ s hs w hw))
    · intro t x p
      exact im_integral_zero _ fun q => h.real _ _ _
    · intro t y p i
      simp only [h.per]
  have h2 := (good_time (d := d) (K := K) (a := a) (c := id) contDiff_id).mul h1
  have : Top' H = fun w => ((id w.1 : ℝ) : ℂ) * ∫ s in Set.Icc (0:ℝ) 1, H (s * w.1, w.2) :=
    funext fun w => Top'_eq H w
  rw [this]; exact h2

noncomputable def eY {d : ℕ} (i : Fin d) : Z d := (cr (Pi.single i 1), cr 0)
noncomputable def eP {d : ℕ} (i : Fin d) : Z d := (cr 0, cr (Pi.single i 1))

noncomputable def Vop {d : ℕ} (ψ : ℂ → ℂ) (i : Fin d) (H : ℝ × Z d → ℂ) : ℝ × Z d → ℂ :=
  fun w => Dop (eP i) H w - (w.1 : ℂ) * ψ (w.2.2 i) * Dop (eY i) H w

noncomputable def Bop {d : ℕ} (φ ψ : ℂ → ℂ) (H H' : ℝ × Z d → ℂ) : ℝ × Z d → ℂ :=
  fun w => ∑ i, Dop (eY i) (Rop φ H) w * Vop ψ i H' w

noncomputable def hs {d : ℕ} (φ ψ : ℂ → ℂ) (W : ℝ → ℝ) (G : Z d → ℂ) : ℕ → (ℝ × Z d → ℂ)
  | 0 => fun w => G w.2
  | n + 1 => Top' (fun w => (W w.1 : ℂ) * ∑ j : Fin (n + 1), Bop φ ψ (hs φ ψ W G j) (hs φ ψ W G (n - j)) w)
termination_by n => n
decreasing_by all_goals omega

lemma Good.vop {d : ℕ} {K a : ℝ} {φ ψ : ℂ → ℂ} (hv : Vel K φ ψ) (ha : 0 < a) (i : Fin d)
    {H : ℝ × Z d → ℂ} (h : Good d K a H) : Good d K a (Vop ψ i H) :=
  (h.dop ha _ _).sub (((good_time contDiff_id).mul (good_mom hv.smooth' hv.real' hv.per' i)).mul (h.dop ha _ _))

lemma Good.bop {d : ℕ} {K a : ℝ} {φ ψ : ℂ → ℂ} (hv : Vel K φ ψ) (ha : 0 < a) (ha1 : a ≤ 1)
    {H H' : ℝ × Z d → ℂ} (h : Good d K a H) (h' : Good d K a H') : Good d K a (Bop φ ψ H H') :=
  Good.sum _ fun i => ((h.rop hv ha1).dop ha _ _).mul (h'.vop hv ha i)

noncomputable def Ks {d : ℕ} (φ ψ : ℂ → ℂ) (W : ℝ → ℝ) (G : Z d → ℂ) (n : ℕ) : ℝ × Z d → ℂ :=
  fun w => (W w.1 : ℂ) * ∑ j : Fin (n + 1), Bop φ ψ (hs φ ψ W G j) (hs φ ψ W G (n - j)) w

lemma hs_succ {d : ℕ} (φ ψ : ℂ → ℂ) (W : ℝ → ℝ) (G : Z d → ℂ) (n : ℕ) :
    hs φ ψ W G (n + 1) = Top' (Ks φ ψ W G n) := by
  rw [hs]; rfl

lemma good_Ks {d : ℕ} {K a : ℝ} {φ ψ : ℂ → ℂ} (hv : Vel K φ ψ) (ha : 0 < a) (ha1 : a ≤ 1)
    {W : ℝ → ℝ} (hW : ContDiff ℝ ∞ W) {G : Z d → ℂ} (n : ℕ)
    (hG : ∀ m ≤ n, Good d K a (hs φ ψ W G m)) : Good d K a (Ks φ ψ W G n) :=
  (good_time hW).mul (Good.sum _ fun j : Fin (n+1) =>
    (hG j (by omega)).bop hv ha ha1 (hG (n - j) (by omega)))

lemma good_hs {d : ℕ} {K a : ℝ} {φ ψ : ℂ → ℂ} (hv : Vel K φ ψ) (ha : 0 < a) (ha1 : a ≤ 1)
    {W : ℝ → ℝ} (hW : ContDiff ℝ ∞ W) {G : Z d → ℂ} (hG : Good d K a (fun w => G w.2)) (n : ℕ) :
    Good d K a (hs φ ψ W G n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · rw [hs]; exact hG
    · rw [hs_succ]
      exact (good_Ks hv ha ha1 hW n fun m hm => ih m (by omega)).top (by linarith [hv.one_le])

/-! ### Cauchy estimates -/
lemma cauchy_dop {d : ℕ} {K a : ℝ} {H : ℝ × Z d → ℂ} (h : Good d K a H) {t : ℝ} {z : Z d} (v : Z d)
    {r M : ℝ} (hr : 0 < r) (hO : ∀ ζ : ℂ, ‖ζ‖ ≤ r → (t, z + ζ • v) ∈ Om d K a)
    (hM : ∀ ζ : ℂ, ‖ζ‖ = r → ‖H (t, z + ζ • v)‖ ≤ M) : ‖Dop v H (t, z)‖ ≤ M / r := by
  have hline : ∀ ζ : ℂ, HasDerivAt (fun ζ : ℂ => z + ζ • v) v ζ := fun ζ => by
    simpa using ((hasDerivAt_id ζ).smul_const v).const_add z
  have hd : ∀ ζ : ℂ, ‖ζ‖ ≤ r → DifferentiableAt ℂ (fun ζ : ℂ => H (t, z + ζ • v)) ζ := fun ζ hζ =>
    DifferentiableAt.comp (g := fun z => H (t, z)) ζ (h.hol _ (hO ζ hζ)) (hline ζ).differentiableAt
  have h0 : ((t, z) : ℝ × Z d) ∈ Om d K a := by simpa using hO 0 (by simpa using hr.le)
  have h1 : Dop v H (t, z) = deriv (fun ζ : ℂ => H (t, z + ζ • v)) 0 := by
    have h2 : HasFDerivAt (fun z => H (t, z)) (fderiv ℂ (fun z => H (t, z)) z) (z + (0:ℂ) • v) := by
      simpa using (h.hol _ h0).hasFDerivAt
    have h3 := HasFDerivAt.comp_hasDerivAt (l := fun z => H (t, z)) (0:ℂ) h2 (hline 0)
    unfold Dop
    rw [fderiv_slice (h.diffAt h0) (h.hol _ h0)]
    exact h3.deriv.symm
  rw [h1]
  refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr ?_ (fun ζ hζ => hM ζ (by simpa using hζ))
  refine DifferentiableOn.diffContOnCl fun ζ hζ => (hd ζ ?_).differentiableWithinAt
  rw [closure_ball _ hr.ne'] at hζ
  simpa using hζ

lemma pow8 (j : ℕ) : (((j:ℝ) + 2) / (j + 1)) ^ (2 * j) ≤ 8 := by
  have hj : (0:ℝ) < j + 1 := by positivity
  have h1 : ((j:ℝ) + 2) / (j + 1) ≤ Real.exp (1 / (j + 1)) := by
    have := Real.add_one_le_exp (1 / ((j:ℝ) + 1))
    refine le_trans (le_of_eq ?_) this
    field_simp; ring
  calc (((j:ℝ) + 2) / (j + 1)) ^ (2 * j) ≤ (Real.exp (1 / (j + 1))) ^ (2 * j) := by gcongr
    _ = Real.exp ((2 * j : ℕ) * (1 / ((j:ℝ) + 1))) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp 2 := by
      apply Real.exp_le_exp.2
      push_cast
      rw [mul_one_div, div_le_iff₀ hj]; linarith
    _ = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    _ ≤ 8 := by
      have := Real.exp_one_lt_d9
      have h0 := Real.exp_pos 1
      nlinarith

lemma dop_bound {d : ℕ} {K a : ℝ} (hK : 0 ≤ K) {H : ℝ × Z d → ℂ} (h : Good d K a H) {t : ℝ} {z : Z d}
    (hz : (t, z) ∈ Om d K a) (v : Z d) {L : ℝ} (hL : 0 < L) (hv : ∀ ζ : ℂ, N K t (ζ • v) ≤ ‖ζ‖ * L)
    {A : ℝ} (hA0 : 0 ≤ A) (j : ℕ)
    (hA : ∀ z', (t, z') ∈ Om d K a → ‖H (t, z')‖ ≤ A / (a - N K t z') ^ (2 * j)) :
    ‖Dop v H (t, z)‖ ≤ L * (16 * ((j + 1) * A)) / (a - N K t z) ^ (2 * j + 1) := by
  have hm : 0 < a - N K t z := sub_pos.2 hz
  set m := a - N K t z with hmdef
  have hj2 : (0:ℝ) < j + 2 := by positivity
  have hj1 : (0:ℝ) < j + 1 := by positivity
  have hr : 0 < m / ((j + 2) * L) := by positivity
  have key : ∀ ζ : ℂ, ‖ζ‖ ≤ m / ((j + 2) * L) → m * ((j + 1) / (j + 2)) ≤ a - N K t (z + ζ • v) := by
    intro ζ hζ
    have h1 := N_add hK t z (ζ • v)
    have h2 := hv ζ
    have h3 : ‖ζ‖ * L ≤ m / ((j + 2) * L) * L := by gcongr
    have h4 : m / ((j + 2) * L) * L = m * (1 / (j + 2)) := by field_simp
    have h5 : m * ((j + 1) / (j + 2)) = m - m * (1 / (j + 2)) := by field_simp; ring
    rw [h5]; linarith
  have hpos : 0 < m * (((j:ℝ) + 1) / (j + 2)) := by positivity
  have hmem : ∀ ζ : ℂ, ‖ζ‖ ≤ m / ((j + 2) * L) → (t, z + ζ • v) ∈ Om d K a := fun ζ hζ =>
    sub_pos.1 (lt_of_lt_of_le hpos (key ζ hζ))
  have h1 := cauchy_dop h v hr hmem (M := A / (m * ((j + 1) / (j + 2))) ^ (2 * j)) (fun ζ hζ => by
    refine (hA _ (hmem ζ hζ.le)).trans ?_
    have := key ζ hζ.le
    gcongr)
  refine h1.trans ?_
  have e : A / (m * (((j:ℝ) + 1) / (j + 2))) ^ (2 * j) / (m / ((j + 2) * L)) =
      ((((j:ℝ) + 2) / (j + 1)) ^ (2 * j)) * (j + 2) * L * A / m ^ (2 * j + 1) := by
    rw [mul_pow, div_pow, div_pow, pow_succ]
    field_simp
  rw [e]
  have h8 := pow8 j
  have h9 : (((j:ℝ) + 2) / (j + 1)) ^ (2 * j) * (j + 2) ≤ 16 * (j + 1) := by
    calc _ ≤ 8 * ((j:ℝ) + 2) := by gcongr
      _ ≤ _ := by linarith
  have h10 : (((j:ℝ) + 2) / (j + 1)) ^ (2 * j) * (j + 2) * (L * A) ≤ 16 * (j + 1) * (L * A) := by gcongr
  have h11 : (((j:ℝ) + 2) / (j + 1)) ^ (2 * j) * (j + 2) * L * A ≤ L * (16 * ((j + 1) * A)) := by linarith
  gcongr

lemma rop_bound {d : ℕ} {K a : ℝ} {φ ψ : ℂ → ℂ} (hv : Vel K φ ψ) (ha1 : a ≤ 1) {H : ℝ × Z d → ℂ} {t : ℝ}
    {A : ℝ} (hA0 : 0 ≤ A) (j : ℕ)
    (hA : ∀ z', (t, z') ∈ Om d K a → ‖H (t, z')‖ ≤ A / (a - N K t z') ^ (2 * j)) {z : Z d}
    (hz : (t, z) ∈ Om d K a) :
    ‖Rop φ H (t, z)‖ ≤ A / (a - N K t z) ^ (2 * j) := by
  have hvol : volume (Set.Icc (0 : Fin d → ℝ) 1) = 1 := by
    rw [Real.volume_Icc_pi]; simp
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Icc (0 : Fin d → ℝ) 1)
    (f := fun q => H (t, sh φ q (t, z))) (C := A / (a - N K t z) ^ (2 * j)) (by rw [hvol]; simp)
    (fun q _ => by
      refine (hA _ (sh_mem hv ha1 q hz)).trans ?_
      have h1 : N K t (sh φ q (t, z)) ≤ N K t z := sh_N hv ha1 q hz
      have h2 : 0 < a - N K t z := sub_pos.2 hz
      gcongr)
  have h3 : (volume : Measure (Fin d → ℝ)).real (Set.Icc (0 : Fin d → ℝ) 1) = 1 := by
    simp [Measure.real, hvol]
  rw [h3, mul_one] at h
  exact h

lemma norm_cr_single {d : ℕ} (i : Fin d) : ‖cr (Pi.single i (1:ℝ))‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
  rcases eq_or_ne j i with rfl | h
  · simp [cr]
  · simp [cr, h]

lemma cr_zero {d : ℕ} : cr (0 : Fin d → ℝ) = 0 := by ext; simp [cr]
lemma imN_zero {d : ℕ} : imN (0 : Fin d → ℂ) = 0 := by rw [← cr_zero, imN_cr]

lemma N_eY {d : ℕ} (K t : ℝ) (i : Fin d) (ζ : ℂ) : N K t (ζ • eY i) ≤ ‖ζ‖ * 1 := by
  unfold N eY
  simp only [Prod.smul_mk, cr_zero, smul_zero, imN_zero, mul_zero, add_zero]
  exact (imN_smul_le _ _).trans (by gcongr; exact norm_cr_single i)

lemma N_eP {d : ℕ} {K : ℝ} (hK : 0 ≤ K) (t : ℝ) (i : Fin d) (ζ : ℂ) :
    N K t (ζ • eP i) ≤ ‖ζ‖ * (K * (1 + t ^ 2)) := by
  unfold N eP
  simp only [Prod.smul_mk, cr_zero, smul_zero, imN_zero, zero_add]
  have := (imN_smul_le ζ (cr (Pi.single i (1:ℝ)))).trans
    (mul_le_mul_of_nonneg_left (norm_cr_single i) (norm_nonneg ζ))
  calc _ ≤ K * (1 + t ^ 2) * (‖ζ‖ * 1) := by gcongr
    _ = _ := by ring

lemma psi_bound {d : ℕ} {K a : ℝ} {φ ψ : ℂ → ℂ} (hv : Vel K φ ψ) (ha1 : a ≤ 1) {t : ℝ} {z : Z d}
    (hz : (t, z) ∈ Om d K a) (i : Fin d) : ‖ψ (z.2 i)‖ ≤ K := by
  have hK := hv.one_le
  apply hv.bd
  refine (le_imN _ i).trans ?_
  have h1 : N K t z < a := hz
  unfold N at h1
  have := imN_nonneg z.1
  have h2 := imN_nonneg z.2
  have h3 : 1 ≤ K * (1 + t ^ 2) := by nlinarith [sq_nonneg t]
  nlinarith

lemma vop_bound {d : ℕ} {K a : ℝ} {φ ψ : ℂ → ℂ} (hv : Vel K φ ψ) (ha1 : a ≤ 1)
    {H : ℝ × Z d → ℂ} (h : Good d K a H) {t : ℝ} {z : Z d}
    (hz : (t, z) ∈ Om d K a) (i : Fin d)
    {A : ℝ} (hA0 : 0 ≤ A) (j : ℕ)
    (hA : ∀ z', (t, z') ∈ Om d K a → ‖H (t, z')‖ ≤ A / (a - N K t z') ^ (2 * j)) :
    ‖Vop ψ i H (t, z)‖ ≤ 2 * (K * (1 + t ^ 2)) * (16 * ((j + 1) * A)) / (a - N K t z) ^ (2 * j + 1) := by
  have hK := hv.one_le
  have hK0 : 0 ≤ K := by linarith
  have hκ : 0 < K * (1 + t ^ 2) := by positivity
  have h1 := dop_bound hK0 h hz (eY i) one_pos (N_eY K t i) hA0 j hA
  have h2 := dop_bound hK0 h hz (eP i) hκ (N_eP hK0 t i) hA0 j hA
  have h3 := psi_bound hv ha1 hz i
  have hm : 0 < a - N K t z := sub_pos.2 hz
  have h6 : |t| ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg (|t| - 1), sq_abs t, abs_nonneg t]
  unfold Vop
  simp only
  have hE : 0 ≤ (16 * ((j + 1) * A)) / (a - N K t z) ^ (2 * j + 1) := by positivity
  calc _ ≤ ‖Dop (eP i) H (t, z)‖ + ‖(t:ℂ) * ψ (z.2 i) * Dop (eY i) H (t, z)‖ := norm_sub_le _ _
    _ ≤ (K * (1 + t ^ 2)) * (16 * ((j + 1) * A)) / (a - N K t z) ^ (2 * j + 1) +
        ((1 + t ^ 2) * K) * (1 * (16 * ((j + 1) * A)) / (a - N K t z) ^ (2 * j + 1)) := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      gcongr
    _ = _ := by ring

lemma bop_bound {d : ℕ} {K a : ℝ} {φ ψ : ℂ → ℂ} (hv : Vel K φ ψ) (ha1 : a ≤ 1)
    {H H' : ℝ × Z d → ℂ} (h : Good d K a H) (h' : Good d K a H') {t : ℝ} {z : Z d}
    (hz : (t, z) ∈ Om d K a) {A A' : ℝ} (hA0 : 0 ≤ A) (hA0' : 0 ≤ A') (j k : ℕ)
    (hA : ∀ z', (t, z') ∈ Om d K a → ‖H (t, z')‖ ≤ A / (a - N K t z') ^ (2 * j))
    (hA' : ∀ z', (t, z') ∈ Om d K a → ‖H' (t, z')‖ ≤ A' / (a - N K t z') ^ (2 * k)) :
    ‖Bop φ ψ H H' (t, z)‖ ≤ 512 * d * (K * (1 + t ^ 2)) * (((j + 1) * A) * ((k + 1) * A')) /
      (a - N K t z) ^ (2 * (j + k) + 2) := by
  have hK := hv.one_le
  have hK0 : 0 ≤ K := by linarith
  have hm : 0 < a - N K t z := sub_pos.2 hz
  unfold Bop
  have hterm : ∀ i : Fin d, ‖Dop (eY i) (Rop φ H) (t, z) * Vop ψ i H' (t, z)‖ ≤
      512 * (K * (1 + t ^ 2)) * (((j + 1) * A) * ((k + 1) * A')) / (a - N K t z) ^ (2 * (j + k) + 2) := by
    intro i
    have h1 := dop_bound hK0 (h.rop hv ha1) hz (eY i) one_pos (N_eY K t i) hA0 j
      (fun z' hz' => rop_bound hv ha1 hA0 j hA hz')
    have h2 := vop_bound hv ha1 h' hz i hA0' k hA'
    rw [norm_mul]
    calc _ ≤ (1 * (16 * ((j + 1) * A)) / (a - N K t z) ^ (2 * j + 1)) *
          (2 * (K * (1 + t ^ 2)) * (16 * ((k + 1) * A')) / (a - N K t z) ^ (2 * k + 1)) := by gcongr
      _ = _ := by
        rw [div_mul_div_comm, ← pow_add]
        congr 1
        · ring
        · congr 1; ring
  calc _ ≤ ∑ i : Fin d, ‖Dop (eY i) (Rop φ H) (t, z) * Vop ψ i H' (t, z)‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin d, _ := Finset.sum_le_sum fun i _ => hterm i
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

lemma int_abs {g : ℝ → ℂ} {b : ℝ → ℝ} (hb : Continuous b) (t : ℝ)
    (h : ∀ s, |s| ≤ |t| → 0 ≤ s * t → ‖g s‖ ≤ b |s|) :
    ‖∫ s in (0:ℝ)..t, g s‖ ≤ ∫ s in (0:ℝ)..|t|, b s := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    refine intervalIntegral.norm_integral_le_of_norm_le ht (ae_of_all _ fun s hs => ?_)
      (hb.intervalIntegrable _ _)
    have := h s (by rw [abs_of_nonneg ht, abs_of_nonneg hs.1.le]; exact hs.2) (mul_nonneg hs.1.le ht)
    rwa [abs_of_nonneg hs.1.le] at this
  · rw [abs_of_nonpos ht]
    have e : ∫ s in (0:ℝ)..t, g s = - ∫ s in (0:ℝ)..(-t), g (-s) := by
      rw [intervalIntegral.integral_comp_neg, neg_neg, neg_zero, intervalIntegral.integral_symm]
    rw [e, norm_neg]
    refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) (ae_of_all _ fun s hs => ?_)
      (hb.intervalIntegrable _ _)
    have := h (-s) (by rw [abs_neg, abs_of_nonpos ht, abs_of_nonneg hs.1.le]; exact hs.2)
      (by nlinarith [hs.1])
    rwa [abs_neg, abs_of_nonneg hs.1.le] at this

structure Tm (d : ℕ) (K t₁ : ℝ) (W θ θ' : ℝ → ℝ) : Prop where
  pos : 0 < t₁
  smooth : ContDiff ℝ ∞ W
  deriv : ∀ s, HasDerivAt θ (θ' s) s
  cont : Continuous θ'
  zero : θ 0 = 0
  nonneg : ∀ s, 0 ≤ s → 0 ≤ θ s
  dom : ∀ s, -t₁ ≤ s → |W s| * (512 * d * (K * (1 + s ^ 2))) ≤ θ' |s|

noncomputable def Ac (P : ℝ) (θ : ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ := P * catalan n / (n + 1) * (2 * P * θ |t|) ^ n

lemma Ac_nonneg {P : ℝ} (hP : 0 ≤ P) {θ : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ θ |t|) (n : ℕ) : 0 ≤ Ac P θ n t := by
  unfold Ac; positivity

lemma ks_bound {d : ℕ} {K a P t₁ : ℝ} {φ ψ : ℂ → ℂ} {W θ θ' : ℝ → ℝ} (hv : Vel K φ ψ) (hT : Tm d K t₁ W θ θ')
    (ha : 0 < a) (ha1 : a ≤ 1) (hP : 0 ≤ P) {G : Z d → ℂ} (hG : Good d K a (fun w => G w.2)) (n : ℕ)
    (ih : ∀ m ≤ n, ∀ t, -t₁ ≤ t → ∀ z, (t, z) ∈ Om d K a →
      ‖hs φ ψ W G m (t, z)‖ ≤ Ac P θ m t / (a - N K t z) ^ (2 * m)) {t : ℝ} (ht : -t₁ ≤ t) {z : Z d}
    (hz : (t, z) ∈ Om d K a) :
    ‖Ks φ ψ W G n (t, z)‖ ≤ θ' |t| * (P ^ 2 * catalan (n + 1) * (2 * P * θ |t|) ^ n) /
      (a - N K t z) ^ (2 * n + 2) := by
  have hK := hv.one_le
  have hm : 0 < a - N K t z := sub_pos.2 hz
  have hθ := hT.nonneg |t| (abs_nonneg t)
  have hgood := good_hs hv ha ha1 hT.smooth hG
  have hterm : ∀ j : Fin (n + 1), ‖Bop φ ψ (hs φ ψ W G j) (hs φ ψ W G (n - j)) (t, z)‖ ≤
      512 * d * (K * (1 + t ^ 2)) * (P ^ 2 * (catalan j * catalan (n - j) : ℕ) * (2 * P * θ |t|) ^ n) /
      (a - N K t z) ^ (2 * n + 2) := by
    intro j
    have hjn : (j:ℕ) + (n - j) = n := by omega
    have h := bop_bound hv ha1 (hgood j) (hgood (n - j)) hz (Ac_nonneg hP hθ j) (Ac_nonneg hP hθ (n - j))
      j (n - j) (ih j (by omega) t ht) (ih (n - j) (by omega) t ht)
    rw [hjn] at h
    refine h.trans (le_of_eq ?_)
    have e : ∀ m : ℕ, ((m:ℝ) + 1) * Ac P θ m t = P * catalan m * (2 * P * θ |t|) ^ m := by
      intro m; unfold Ac; field_simp
    rw [e, e]
    have e2 : (2 * P * θ |t|) ^ n = (2 * P * θ |t|) ^ (j:ℕ) * (2 * P * θ |t|) ^ (n - j) := by
      rw [← pow_add, hjn]
    rw [e2]; push_cast; ring
  unfold Ks
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hsum : ‖∑ j : Fin (n + 1), Bop φ ψ (hs φ ψ W G j) (hs φ ψ W G (n - j)) (t, z)‖ ≤
      512 * d * (K * (1 + t ^ 2)) * (P ^ 2 * catalan (n + 1) * (2 * P * θ |t|) ^ n) /
      (a - N K t z) ^ (2 * n + 2) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => hterm j).trans (le_of_eq ?_))
    rw [catalan_succ, ← Finset.sum_div]
    congr 1
    push_cast
    simp only [Finset.mul_sum, Finset.sum_mul]
  calc _ ≤ |W t| * (512 * d * (K * (1 + t ^ 2)) * (P ^ 2 * catalan (n + 1) * (2 * P * θ |t|) ^ n) /
      (a - N K t z) ^ (2 * n + 2)) := by gcongr
    _ = (|W t| * (512 * d * (K * (1 + t ^ 2)))) * (P ^ 2 * catalan (n + 1) * (2 * P * θ |t|) ^ n) /
      (a - N K t z) ^ (2 * n + 2) := by ring
    _ ≤ _ := by
      have := hT.dom t ht
      gcongr

lemma hs_bound {d : ℕ} {K a P t₁ : ℝ} {φ ψ : ℂ → ℂ} {W θ θ' : ℝ → ℝ} (hv : Vel K φ ψ) (hT : Tm d K t₁ W θ θ')
    (ha : 0 < a) (ha1 : a ≤ 1) (hP : 0 ≤ P) {G : Z d → ℂ} (hG : Good d K a (fun w => G w.2))
    (hGP : ∀ z, ((0:ℝ), z) ∈ Om d K a → ‖G z‖ ≤ P) (n : ℕ) :
    ∀ t, -t₁ ≤ t → ∀ z, (t, z) ∈ Om d K a →
      ‖hs φ ψ W G n (t, z)‖ ≤ Ac P θ n t / (a - N K t z) ^ (2 * n) := by
  have hK := hv.one_le
  have hK0 : 0 ≤ K := by linarith
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro t ht z hz
    have hsub : ∀ s, |s| ≤ |t| → N K s z ≤ N K t z := fun s hs => N_mono hK0 (sq_le_sq.2 hs) z
    rcases n with _ | n
    · rw [hs]
      have : ((0:ℝ), z) ∈ Om d K a := lt_of_le_of_lt (hsub 0 (by simp)) hz
      simpa [Ac] using hGP z this
    · rw [hs_succ]
      have hm : 0 < a - N K t z := sub_pos.2 hz
      have hθ := hT.nonneg |t| (abs_nonneg t)
      set c := P ^ 2 * catalan (n + 1) * (2 * P) ^ n / (a - N K t z) ^ (2 * n + 2) with hc
      have hc0 : 0 ≤ c := by positivity
      have hθc : Continuous θ := continuous_iff_continuousAt.2 fun s => (hT.deriv s).continuousAt
      have h1 : ‖∫ s in (0:ℝ)..t, Ks φ ψ W G n (s, z)‖ ≤ ∫ s in (0:ℝ)..|t|, c * (θ s ^ n * θ' s) := by
        refine int_abs (by have := hT.cont; fun_prop) t fun s hs hst => ?_
        have hsz : (s, z) ∈ Om d K a := lt_of_le_of_lt (hsub s hs) hz
        have hst1 : -t₁ ≤ s := by
          have := hT.pos
          rcases le_total 0 s with h | h
          · linarith
          · rcases le_total 0 t with h' | h'
            · have h2 : s = 0 ∨ t = 0 := by
                have : s * t = 0 := le_antisymm (mul_nonpos_of_nonpos_of_nonneg h h') hst
                exact mul_eq_zero.1 this
              rcases h2 with h2 | h2
              · linarith
              · rw [h2, abs_zero] at hs
                have := abs_nonpos_iff.1 hs
                linarith
            · rw [abs_of_nonpos h, abs_of_nonpos h'] at hs; linarith
        have h2 := ks_bound hv hT ha ha1 hP hG n (fun m hm => ih m (by omega)) hst1 hsz
        refine h2.trans ?_
        have h3 := hsub s hs
        have h4 : 0 ≤ θ' |s| := le_trans (by positivity) (hT.dom s hst1)
        have h5 := hT.nonneg |s| (abs_nonneg s)
        calc _ ≤ θ' |s| * (P ^ 2 * catalan (n + 1) * (2 * P * θ |s|) ^ n) / (a - N K t z) ^ (2 * n + 2) := by
              gcongr
          _ = _ := by rw [hc, mul_pow (2 * P)]; ring
      have h2 : ∫ s in (0:ℝ)..|t|, c * (θ s ^ n * θ' s) = c * (θ |t| ^ (n + 1) / (n + 1)) := by
        rw [intervalIntegral.integral_const_mul]
        congr 1
        have h3 : ∀ s ∈ Set.uIcc 0 |t|, HasDerivAt (fun s => θ s ^ (n + 1) / ((n:ℝ) + 1)) (θ s ^ n * θ' s) s := by
          intro s _
          have := ((hT.deriv s).pow (n + 1)).div_const ((n:ℝ) + 1)
          refine this.congr_deriv ?_
          push_cast
          try simp only [Nat.add_sub_cancel]
          field_simp
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h3
          (Continuous.intervalIntegrable (by have := hT.cont; fun_prop) _ _), hT.zero]
        simp
      rw [h2] at h1
      refine h1.trans ?_
      have e1 : c * (θ |t| ^ (n + 1) / (n + 1)) =
          (P ^ 2 * catalan (n + 1) * (2 * P) ^ n * θ |t| ^ (n + 1)) * (1 / (n + 1)) / (a - N K t z) ^ (2 * n + 2) := by
        rw [hc]; ring
      have e2 : Ac P θ (n + 1) t / (a - N K t z) ^ (2 * (n + 1)) =
          (P ^ 2 * catalan (n + 1) * (2 * P) ^ n * θ |t| ^ (n + 1)) * (2 / (n + 2)) / (a - N K t z) ^ (2 * n + 2) := by
        unfold Ac; push_cast
        have : (n:ℝ) + 1 + 1 = n + 2 := by ring
        rw [this, mul_pow (2 * P), pow_succ (2 * P)]
        ring
      rw [e1, e2]
      have h6 : (1:ℝ) / (n + 1) ≤ 2 / (n + 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      gcongr

/-! ### complex extension of the initial datum -/
section ext
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma iter_update (x η w : E) (n : ℕ) : ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (u : E → F),
    ContDiff ℝ ∞ u → ∀ i : Fin (n + 1),
    iteratedFDeriv ℝ (n + 1) u x (Function.update (fun _ => η) i w) =
      iteratedFDeriv ℝ n (fderiv ℝ u) x (fun _ => η) w := by
  induction n with
  | zero =>
    intro F _ _ u hu i
    obtain rfl : i = 0 := Fin.ext (by omega)
    rw [iteratedFDeriv_succ_apply_right]
    simp [Fin.last]
  | succ n ih =>
    intro F _ _ u hu i
    have hDu : ContDiff ℝ ∞ (fderiv ℝ u) := hu.fderiv_right (by norm_num)
    have hDDu : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ u)) := hDu.fderiv_right (by norm_num)
    rw [iteratedFDeriv_succ_apply_right]
    induction i using Fin.lastCases with
    | last =>
      have h1 : Fin.init (Function.update (fun _ : Fin (n + 1 + 1) => η) (Fin.last (n + 1)) w) = fun _ => η := by
        ext j; simp [Fin.init, Fin.castSucc_ne_last]
      rw [h1]; simp
    | cast i =>
      have h1 : Fin.init (Function.update (fun _ : Fin (n + 1 + 1) => η) (Fin.castSucc i) w) =
          Function.update (fun _ => η) i w := by
        rw [Fin.init_update_castSucc]; rfl
      have h2 : Function.update (fun _ : Fin (n + 1 + 1) => η) (Fin.castSucc i) w (Fin.last (n + 1)) = η := by
        rw [Function.update_of_ne (Fin.castSucc_ne_last i).symm]
      have h3 := ih (E →L[ℝ] F) (fderiv ℝ u) hDu i
      rw [h1, h2, h3]
      have h4 : (ContinuousLinearMap.flipₗᵢ ℝ E E F : (E →L[ℝ] E →L[ℝ] F) →L[ℝ] (E →L[ℝ] E →L[ℝ] F)) ∘
          (fderiv ℝ (fderiv ℝ u)) = fderiv ℝ (fderiv ℝ u) := by
        ext y a b
        have hs : IsSymmSndFDerivAt ℝ u y := (hu.contDiffAt).isSymmSndFDerivAt (by
          rw [minSmoothness_of_isRCLikeNormedField]
          exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
        exact hs.eq b a
      have h5 := ContinuousLinearMap.iteratedFDeriv_comp_left (x := x) (i := n) (F := E →L[ℝ] E →L[ℝ] F)
        (G := E →L[ℝ] E →L[ℝ] F) (f := fderiv ℝ (fderiv ℝ u)) (n := ∞)
        (ContinuousLinearMap.flipₗᵢ ℝ E E F : (E →L[ℝ] E →L[ℝ] F) →L[ℝ] (E →L[ℝ] E →L[ℝ] F))
        hDDu.contDiffAt (by exact_mod_cast le_top)
      rw [h4] at h5
      have h6 := congrArg (fun L => L (fun _ => η) w η) h5
      rw [iteratedFDeriv_succ_apply_right]
      exact h6

variable [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [SMulCommClass ℝ ℂ F]

noncomputable def Tx (u : E → F) (n : ℕ) (z : E × E) : F :=
  (Complex.I ^ n / (n.factorial : ℂ)) • iteratedFDeriv ℝ n u z.1 (fun _ => z.2)

noncomputable def Tp (u : E → F) : ℕ → E × E → F
  | 0 => 0
  | n + 1 => Tx u n

lemma iter_hasFDeriv {u : E → F} (hu : ContDiff ℝ ∞ u) (n : ℕ) (z : E × E) :
    ∃ L : E × E →L[ℝ] F, HasFDerivAt (fun z : E × E => iteratedFDeriv ℝ n u z.1 (fun _ => z.2)) L z ∧
      ∀ v w, L (v, w) = iteratedFDeriv ℝ n (fderiv ℝ u) z.1 (fun _ => z.2) v +
        ∑ i : Fin n, iteratedFDeriv ℝ n u z.1 (Function.update (fun _ => z.2) i w) := by
  have h1 : HasFDerivAt (iteratedFDeriv ℝ n u) (fderiv ℝ (iteratedFDeriv ℝ n u) z.1) z.1 :=
    ((hu.differentiable_iteratedFDeriv (m := n) (by exact_mod_cast ENat.natCast_lt_top n)) z.1).hasFDerivAt
  have h2 := (h1.comp z hasFDerivAt_fst).continuousMultilinearMap_apply
    (g := fun (_ : Fin n) (z : E × E) => z.2) (fun _ => hasFDerivAt_snd)
  refine ⟨_, h2, fun v w => ?_⟩
  have h3 := iter_update z.1 z.2 v n F u hu 0
  rw [iteratedFDeriv_succ_apply_left] at h3
  have h4 : Fin.tail (Function.update (fun _ : Fin (n + 1) => z.2) 0 v) = fun _ => z.2 := by
    ext j; simp [Fin.tail]
  rw [h4] at h3
  simp only [Function.update_self] at h3
  rw [← h3]
  simp [ContinuousMultilinearMap.toContinuousLinearMap]

lemma Tx_deriv {u : E → F} (hu : ContDiff ℝ ∞ u) (n : ℕ) (z : E × E) :
    HasFDerivAt (Tx u n) ((Tx (fderiv ℝ u) n z).comp (ContinuousLinearMap.fst ℝ E E) +
      (Complex.I • Tp (fderiv ℝ u) n z).comp (ContinuousLinearMap.snd ℝ E E)) z := by
  obtain ⟨L, hL, hL2⟩ := iter_hasFDeriv hu n z
  have h := hL.const_smul (Complex.I ^ n / (n.factorial : ℂ))
  refine h.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun x => ?_
  obtain ⟨v, w⟩ := x
  rw [_root_.smul_apply, hL2, smul_add]
  congr 1
  rcases n with _ | n
  · simp [Tp]
  · have : ∀ i : Fin (n + 1), iteratedFDeriv ℝ (n + 1) u z.1 (Function.update (fun _ => z.2) i w) =
        iteratedFDeriv ℝ n (fderiv ℝ u) z.1 (fun _ => z.2) w := iter_update z.1 z.2 w n F u hu
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simp only [Tp, Tx, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', _root_.smul_apply]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, smul_smul]
    congr 1
    rw [Nat.factorial_succ, pow_succ]
    have h1 : ((n.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    have h2 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
    push_cast
    field_simp

lemma Tx_norm {u : E → F} {n : ℕ} {B : ℝ} (hB : ∀ x, ‖iteratedFDeriv ℝ n u x‖ ≤ B) (z : E × E) {ν : ℝ}
    (hz : ‖z.2‖ ≤ ν) : ‖Tx u n z‖ ≤ ν ^ n / n.factorial * B := by
  unfold Tx
  have h0 : 0 ≤ B := (norm_nonneg _).trans (hB z.1)
  rw [norm_smul, norm_div, norm_pow, Complex.norm_I, one_pow, Complex.norm_natCast]
  have h1 := (iteratedFDeriv ℝ n u z.1).le_opNorm (fun _ => z.2)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
  have h2 : ‖iteratedFDeriv ℝ n u z.1‖ * ‖z.2‖ ^ n ≤ B * ν ^ n := by
    gcongr; exact hB _
  calc _ ≤ 1 / (n.factorial:ℝ) * (B * ν ^ n) := by gcongr; exact h1.trans h2
    _ = _ := by ring

lemma shift_summable {B : ℕ → ℝ} (hB0 : ∀ n, 0 ≤ B n) {ν ν' : ℝ} (h0 : 0 < ν') (h1 : ν' < ν)
    (hs : Summable fun n => ν ^ n / (n.factorial : ℝ) * B n) :
    Summable fun n => ν' ^ n / (n.factorial : ℝ) * B (n + 1) := by
  have hν : 0 < ν := h0.trans h1
  set r := ν' / ν with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := (div_lt_one hν).2 h1
  have hb : ∀ n : ℕ, ((n:ℝ) + 1) * r ^ n ≤ (1 - r)⁻¹ := by
    intro n
    have h2 : ∑ k ∈ Finset.range (n + 1), r ^ k ≤ (1 - r)⁻¹ := by
      rw [← tsum_geometric_of_lt_one hr0 hr1]
      exact (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _ (fun _ _ => by positivity)
    refine le_trans ?_ h2
    have h3 : ∑ k ∈ Finset.range (n + 1), r ^ n ≤ ∑ k ∈ Finset.range (n + 1), r ^ k :=
      Finset.sum_le_sum fun k hk => pow_le_pow_of_le_one hr0 hr1.le (by simpa [Nat.lt_succ_iff] using hk)
    simpa using h3
  have hs1 := ((summable_nat_add_iff 1).2 hs).mul_left ((1 - r)⁻¹ / ν)
  refine Summable.of_nonneg_of_le (fun n => by have := hB0 (n + 1); positivity) (fun n => ?_) hs1
  have e : ν' ^ n / (n.factorial : ℝ) * B (n + 1) =
      (((n:ℝ) + 1) * r ^ n) / ν * (ν ^ (n + 1) / ((n + 1).factorial : ℝ) * B (n + 1)) := by
    rw [hr, div_pow, Nat.factorial_succ, pow_succ]
    push_cast
    field_simp
  rw [e]
  have h4 : 0 ≤ ν ^ (n + 1) / ((n + 1).factorial : ℝ) * B (n + 1) := by have := hB0 (n + 1); positivity
  gcongr
  exact hb n

end ext

noncomputable def Gx {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedSpace ℂ F] (u : E → F) (z : E × E) : F := ∑' n, Tx u n z

lemma Gx_deriv {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [SMulCommClass ℝ ℂ F] [CompleteSpace F]
    {u : E → F} (hu : ContDiff ℝ ∞ u) {B : ℕ → ℝ} (hB0 : ∀ n, 0 ≤ B n)
    (hB : ∀ n x, ‖iteratedFDeriv ℝ n u x‖ ≤ B n) {ν : ℝ}
    (hs : Summable fun n => ν ^ n / (n.factorial : ℝ) * B n) {z : E × E} (hz : ‖z.2‖ < ν) :
    HasFDerivAt (Gx u) ((Gx (fderiv ℝ u) z).comp (ContinuousLinearMap.fst ℝ E E) +
      (Complex.I • Gx (fderiv ℝ u) z).comp (ContinuousLinearMap.snd ℝ E E)) z := by
  obtain ⟨ν', h1, h2⟩ := exists_between hz
  have h0 : 0 < ν' := (norm_nonneg _).trans_lt h1
  have hS := shift_summable hB0 h0 h2 hs
  have hDB : ∀ n x, ‖iteratedFDeriv ℝ n (fderiv ℝ u) x‖ ≤ B (n + 1) := fun n x => by
    rw [norm_iteratedFDeriv_fderiv]; exact hB _ _
  set b : ℕ → ℝ := fun n => ν' ^ n / (n.factorial : ℝ) * B (n + 1) with hb
  have hb0 : ∀ n, 0 ≤ b n := fun n => by have := hB0 (n + 1); positivity
  let b' : ℕ → ℝ := fun n => Nat.casesOn n 0 b
  have hb' : Summable b' := (summable_nat_add_iff 1).1 hS
  have hT1 : ∀ n (z : E × E), ‖z.2‖ < ν' → ‖Tx (fderiv ℝ u) n z‖ ≤ b n := fun n z hz => Tx_norm (hDB n) z hz.le
  have hT2 : ∀ n (z : E × E), ‖z.2‖ < ν' → ‖Tp (fderiv ℝ u) n z‖ ≤ b' n := by
    intro n z hz
    rcases n with _ | n
    · simp [Tp, b']
    · exact hT1 n z hz
  have hconv : Convex ℝ {z : E × E | ‖z.2‖ < ν'} := by
    have : {z : E × E | ‖z.2‖ < ν'} = (ContinuousLinearMap.snd ℝ E E) ⁻¹' (ball 0 ν') := by
      ext z; simp
    rw [this]
    exact (convex_ball _ _).linear_preimage (ContinuousLinearMap.snd ℝ E E).toLinearMap
  have hopen : IsOpen {z : E × E | ‖z.2‖ < ν'} := isOpen_lt (by fun_prop) continuous_const
  have key := hasFDerivAt_tsum_of_isPreconnected (𝕜 := ℝ) (f := fun n => Tx u n) (x₀ := z) (x := z)
    (u := fun n => b n + b' n) (s := {z : E × E | ‖z.2‖ < ν'})
    (f' := fun n z => (Tx (fderiv ℝ u) n z).comp (ContinuousLinearMap.fst ℝ E E) +
      (Complex.I • Tp (fderiv ℝ u) n z).comp (ContinuousLinearMap.snd ℝ E E))
    (hS.add hb') hopen hconv.isPreconnected
    (fun n x _ => Tx_deriv hu n x) (fun n x hx => by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        calc _ ≤ ‖Tx (fderiv ℝ u) n x‖ * 1 := by gcongr; exact ContinuousLinearMap.norm_fst_le ..
          _ ≤ _ := by rw [mul_one]; exact hT1 n x hx
      · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        calc _ ≤ ‖Complex.I • Tp (fderiv ℝ u) n x‖ * 1 := by gcongr; exact ContinuousLinearMap.norm_snd_le ..
          _ ≤ _ := by rw [mul_one, norm_smul, Complex.norm_I, one_mul]; exact hT2 n x hx)
    h1 (Summable.of_norm_bounded hs (fun n => Tx_norm (hB n) z hz.le)) h1
  have hs1 : Summable fun n => Tx (fderiv ℝ u) n z := Summable.of_norm_bounded hS fun n => hT1 n z h1
  have hs2 : Summable fun n => Tp (fderiv ℝ u) n z := Summable.of_norm_bounded hb' fun n => hT2 n z h1
  refine key.congr_fderiv ?_
  have e2 : ∑' n, Tp (fderiv ℝ u) n z = Gx (fderiv ℝ u) z := by
    rw [hs2.tsum_eq_zero_add]; simp [Tp, Gx]
  let C1 : (E →L[ℝ] F) →L[ℝ] (E × E →L[ℝ] F) := (ContinuousLinearMap.compL ℝ (E × E) E F).flip (ContinuousLinearMap.fst ℝ E E)
  let C2 : (E →L[ℝ] F) →L[ℝ] (E × E →L[ℝ] F) := (ContinuousLinearMap.compL ℝ (E × E) E F).flip (ContinuousLinearMap.snd ℝ E E)
  have s1 : HasSum (fun n => C1 (Tx (fderiv ℝ u) n z)) (C1 (Gx (fderiv ℝ u) z)) := hs1.hasSum.mapL C1
  have s2 : HasSum (fun n => C2 (Complex.I • Tp (fderiv ℝ u) n z)) (C2 (Complex.I • Gx (fderiv ℝ u) z)) := by
    have := (hs2.hasSum.const_smul Complex.I).mapL C2
    rwa [e2] at this
  exact (s1.add s2).tsum_eq

lemma Gx_contDiff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) :
    ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
      [SMulCommClass ℝ ℂ F] [CompleteSpace F] (u : E → F), ContDiff ℝ ∞ u →
    ∀ (B : ℕ → ℝ), (∀ n, 0 ≤ B n) → (∀ n x, ‖iteratedFDeriv ℝ n u x‖ ≤ B n) → ∀ (ν : ℝ),
    (Summable fun n => ν ^ n / (n.factorial : ℝ) * B n) →
    ContDiffOn ℝ k (Gx u) {z : E × E | ‖z.2‖ < ν} := by
  have hopen : ∀ ν, IsOpen {z : E × E | ‖z.2‖ < ν} := fun ν => isOpen_lt (by fun_prop) continuous_const
  induction k with
  | zero =>
    intro F _ _ _ _ _ _ u hu B hB0 hB ν hs
    exact contDiffOn_zero.2 fun z hz => (Gx_deriv hu hB0 hB hs hz).continuousAt.continuousWithinAt
  | succ k ih =>
    intro F _ _ _ _ _ _ u hu B hB0 hB ν hs
    push_cast
    rw [contDiffOn_succ_iff_fderiv_of_isOpen (hopen ν)]
    refine ⟨fun z hz => (Gx_deriv hu hB0 hB hs hz).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    have h1 : ContDiffOn ℝ k (Gx (fderiv ℝ u)) {z : E × E | ‖z.2‖ < ν} := by
      intro z hz
      obtain ⟨ν', h1, h2⟩ := exists_between (show ‖z.2‖ < ν from hz)
      have h0 : 0 < ν' := (norm_nonneg _).trans_lt h1
      have := ih (E →L[ℝ] F) (fderiv ℝ u) (hu.fderiv_right (by norm_num)) (fun n => B (n + 1))
        (fun n => hB0 _) (fun n x => by rw [norm_iteratedFDeriv_fderiv]; exact hB _ _) ν'
        (shift_summable hB0 h0 h2 hs)
      exact ((this.contDiffAt ((hopen ν').mem_nhds h1))).contDiffWithinAt
    have h2 : ContDiffOn ℝ k (fun z => (Gx (fderiv ℝ u) z).comp (ContinuousLinearMap.fst ℝ E E) +
      (Complex.I • Gx (fderiv ℝ u) z).comp (ContinuousLinearMap.snd ℝ E E)) {z : E × E | ‖z.2‖ < ν} :=
      (h1.clm_comp contDiffOn_const).add ((h1.const_smul Complex.I).clm_comp contDiffOn_const)
    exact h2.congr fun z hz => (Gx_deriv hu hB0 hB hs hz).fderiv

def reim {d : ℕ} (z : Z d) : ((Fin d → ℝ) × (Fin d → ℝ)) × ((Fin d → ℝ) × (Fin d → ℝ)) :=
  ((fun i => (z.1 i).re, fun i => (z.2 i).re), (fun i => (z.1 i).im, fun i => (z.2 i).im))

lemma good_ext {d : ℕ} {K a : ℝ} (hK : 1 ≤ K) (ha : 0 < a)
    {u : (Fin d → ℝ) × (Fin d → ℝ) → ℂ} (hu : ContDiff ℝ ∞ u) (hr : ∀ x, (u x).im = 0)
    (hp : ∀ x p i, u (x, p + Pi.single i 1) = u (x, p)) {B : ℕ → ℝ} (hB0 : ∀ n, 0 ≤ B n)
    (hB : ∀ n x, ‖iteratedFDeriv ℝ n u x‖ ≤ B n)
    (hs : Summable fun n => a ^ n / (n.factorial : ℝ) * B n) :
    Good d K a (fun w => Gx u (reim w.2)) ∧ (∀ x p, Gx u (reim (cr x, cr p)) = u (x, p)) ∧
    ∀ w ∈ Om d K a, ‖Gx u (reim w.2)‖ ≤ ∑' n, a ^ n / (n.factorial : ℝ) * B n := by
  have hmem : ∀ w ∈ Om d K a, ‖(reim w.2).2‖ < a := by
    intro w hw
    have h1 : N K w.1 w.2 < a := hw
    unfold N at h1
    have h2 := imN_nonneg w.2.1
    have h3 := imN_nonneg w.2.2
    have h4 : 1 ≤ K * (1 + w.1 ^ 2) := by nlinarith [sq_nonneg w.1]
    have h5 : imN w.2.2 ≤ K * (1 + w.1 ^ 2) * imN w.2.2 := by nlinarith
    refine lt_of_le_of_lt ?_ h1
    exact max_le (by change imN w.2.1 ≤ _; linarith) (by change imN w.2.2 ≤ _; linarith)
  have hreal : ∀ x p, Gx u (reim (cr x, cr p)) = u (x, p) := by
    intro x p
    unfold Gx
    rw [tsum_eq_single 0]
    · simp [Tx, reim, cr]
    · intro n hn
      have : (fun _ : Fin n => (reim ((cr x, cr p) : Z d)).2) = 0 := by
        ext i j <;> simp [reim, cr]
      unfold Tx
      have hn' : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
      rw [this, ContinuousMultilinearMap.map_zero, smul_zero]
  have hL : ContDiff ℝ ∞ (fun w : ℝ × Z d => reim w.2) := by
    have h1 : ∀ (f : ℝ × Z d → ℂ), ContDiff ℝ ∞ f → ContDiff ℝ ∞ (fun w => (f w).re) :=
      fun f hf => Complex.reCLM.contDiff.comp hf
    have h2 : ∀ (f : ℝ × Z d → ℂ), ContDiff ℝ ∞ f → ContDiff ℝ ∞ (fun w => (f w).im) :=
      fun f hf => Complex.imCLM.contDiff.comp hf
    exact ((contDiff_pi.2 fun i => h1 _ (by fun_prop)).prodMk (contDiff_pi.2 fun i => h1 _ (by fun_prop))).prodMk
      ((contDiff_pi.2 fun i => h2 _ (by fun_prop)).prodMk (contDiff_pi.2 fun i => h2 _ (by fun_prop)))
  refine ⟨⟨?_, ?_, ?_, ?_⟩, hreal, ?_⟩
  · refine contDiffOn_infty.2 fun k => ?_
    exact (Gx_contDiff k ℂ u hu B hB0 hB a hs).comp (hL.of_le (by exact_mod_cast le_top)).contDiffOn hmem
  · intro w hw
    let R : Z d →L[ℝ] ((Fin d → ℝ) × (Fin d → ℝ)) × ((Fin d → ℝ) × (Fin d → ℝ)) :=
      LinearMap.toContinuousLinearMap
        { toFun := reim
          map_add' := fun x y => by ext i <;> simp [reim]
          map_smul' := fun c y => by ext i <;> simp [reim] }
    have hR : HasFDerivAt (reim : Z d → _) R w.2 := R.hasFDerivAt
    have h1 := (Gx_deriv hu hB0 hB hs (hmem w hw)).comp w.2 hR
    refine cdiff_of_CR h1 fun v => ?_
    have e1 : (R (Complex.I • v)).1 = -(R v).2 := by
      change (reim (Complex.I • v)).1 = -(reim v).2
      ext i <;> simp [reim]
    have e2 : (R (Complex.I • v)).2 = (R v).1 := by
      change (reim (Complex.I • v)).2 = (reim v).1
      ext i <;> simp [reim]
    simp only [ContinuousLinearMap.comp_apply, _root_.add_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', e1, e2, map_neg, _root_.smul_apply, smul_eq_mul]
    linear_combination (Gx (fderiv ℝ u) (reim w.2)) (R v).2 * (-Complex.I_sq)
  · intro t x p
    change (Gx u (reim (cr x, cr p))).im = 0
    rw [hreal]; exact hr _
  · intro t y p i
    change Gx u (reim (y, p + Pi.single i 1)) = Gx u (reim (y, p))
    have e1 : (reim ((y, p + Pi.single i 1) : Z d)).1 = (reim ((y, p) : Z d)).1 + (0, Pi.single i 1) := by
      refine Prod.ext (by ext j; simp [reim]) ?_
      ext j
      rcases eq_or_ne j i with rfl | h
      · simp [reim]
      · simp [reim, h]
    have e2 : (reim ((y, p + Pi.single i 1) : Z d)).2 = (reim ((y, p) : Z d)).2 := by
      refine Prod.ext (by ext j; simp [reim]) ?_
      ext j
      rcases eq_or_ne j i with rfl | h
      · simp [reim]
      · simp [reim, h]
    have h1 : (fun x => u (x + (0, Pi.single i 1))) = u := by
      ext x; obtain ⟨x, p⟩ := x; simpa using hp x p i
    unfold Gx Tx
    refine tsum_congr fun n => ?_
    rw [e1, e2, ← iteratedFDeriv_comp_add_right, h1]
  · intro w hw
    have h1 : ∀ n, ‖Tx u n (reim w.2)‖ ≤ a ^ n / (n.factorial : ℝ) * B n := fun n =>
      Tx_norm (hB n) _ (hmem w hw).le
    exact tsum_of_norm_bounded hs.hasSum h1

/-! ### summation of the series -/
lemma cat_le (n : ℕ) : (catalan n : ℝ) ≤ 4 ^ n := by
  have h1 : catalan n ≤ 4 ^ n := by
    rw [catalan_eq_centralBinom_div]
    refine (Nat.div_le_self _ _).trans ?_
    rw [Nat.centralBinom_eq_two_mul_choose]
    refine (Nat.choose_le_two_pow _ _).trans (le_of_eq ?_)
    rw [pow_mul]; norm_num
  exact_mod_cast h1

lemma Ac_small {P a θt : ℝ} {θ : ℝ → ℝ} {t m : ℝ} (hθt : θ |t| = θt) (hP : 0 ≤ P) (ha : 0 < a) (h0 : 0 ≤ θt)
    (h : 64 * P * θt ≤ a ^ 2) (hm : a / 2 ≤ m) (n : ℕ) :
    ((n:ℝ) + 1) * Ac P θ n t / m ^ (2 * n) ≤ P * (1 / 2) ^ n := by
  have hm0 : 0 < m := by linarith
  have e : ((n:ℝ) + 1) * Ac P θ n t / m ^ (2 * n) = P * (catalan n * (2 * P * θt / m ^ 2) ^ n) := by
    unfold Ac; rw [hθt, div_pow, pow_mul]; field_simp
  rw [e]
  have h1 : 4 * (2 * P * θt / m ^ 2) ≤ 1 / 2 := by
    have h2 : a ^ 2 / 4 ≤ m ^ 2 := by nlinarith
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  have h3 : (catalan n : ℝ) * (2 * P * θt / m ^ 2) ^ n ≤ (1 / 2) ^ n := by
    calc _ ≤ (4:ℝ) ^ n * (2 * P * θt / m ^ 2) ^ n := by gcongr; exact cat_le n
      _ = (4 * (2 * P * θt / m ^ 2)) ^ n := (mul_pow _ _ _).symm
      _ ≤ _ := by gcongr
  gcongr

structure Sq (d : ℕ) (K a P t₁ : ℝ) (θ : ℝ → ℝ) (H : ℕ → ℝ × Z d → ℂ) : Prop where
  hK : 0 ≤ K
  ha : 0 < a
  hP : 0 ≤ P
  nn : ∀ t, 0 ≤ θ |t|
  sm : ∀ t, 64 * P * θ |t| ≤ a ^ 2
  good : ∀ n, Good d K a (H n)
  bd : ∀ n t, -t₁ ≤ t → ∀ z, (t, z) ∈ Om d K a → ‖H n (t, z)‖ ≤ Ac P θ n t / (a - N K t z) ^ (2 * n)

section Sq
variable {d : ℕ} {K a P t₁ : ℝ} {θ : ℝ → ℝ} {H : ℕ → ℝ × Z d → ℂ} (S : Sq d K a P t₁ θ H)
include S

lemma Sq.half {w : ℝ × Z d} (hw : w ∈ Om d K (a / 2)) : w ∈ Om d K a :=
  lt_trans (show N K w.1 w.2 < a / 2 from hw) (by linarith [S.ha])

lemma Sq.term_le (n : ℕ) {t : ℝ} (ht : -t₁ ≤ t) {z : Z d} (hz : (t, z) ∈ Om d K (a / 2)) :
    ‖H n (t, z)‖ ≤ P * (1 / 2) ^ n := by
  have hz' : N K t z < a / 2 := hz
  have hm : a / 2 ≤ a - N K t z := by linarith
  have h1 := Ac_small (θ := θ) (t := t) rfl S.hP S.ha (S.nn t) (S.sm t) hm n
  refine (S.bd n t ht z (S.half hz)).trans (le_trans ?_ h1)
  have h2 := Ac_nonneg S.hP (S.nn t) n
  have h3 : 0 < a - N K t z := by linarith [S.ha]
  gcongr
  have : (0:ℝ) ≤ n := by positivity
  nlinarith

lemma Sq.dop_le (n : ℕ) {t : ℝ} (ht : -t₁ ≤ t) {z : Z d} (hz : (t, z) ∈ Om d K (a / 2)) (v : Z d) {L : ℝ}
    (hL : 0 < L) (hv : ∀ ζ : ℂ, N K t (ζ • v) ≤ ‖ζ‖ * L) :
    ‖Dop v (H n) (t, z)‖ ≤ L * (32 * P / a) * (1 / 2) ^ n := by
  have hz' : N K t z < a / 2 := hz
  have hm : a / 2 ≤ a - N K t z := by linarith
  have h3 : 0 < a - N K t z := by linarith [S.ha]
  have ha := S.ha
  have h1 := Ac_small (θ := θ) (t := t) rfl S.hP S.ha (S.nn t) (S.sm t) hm n
  have h2 := Ac_nonneg S.hP (S.nn t) n
  refine (dop_bound S.hK (S.good n) (S.half hz) v hL hv h2 n (S.bd n t ht)).trans ?_
  have e : L * (16 * ((n + 1) * Ac P θ n t)) / (a - N K t z) ^ (2 * n + 1) =
      L * 16 * (((n:ℝ) + 1) * Ac P θ n t / (a - N K t z) ^ (2 * n)) / (a - N K t z) := by
    rw [pow_succ]; field_simp
  rw [e]
  have hP := S.hP
  calc _ ≤ L * 16 * (P * (1 / 2) ^ n) / (a / 2) := by gcongr
    _ = _ := by field_simp; ring

lemma Sq.Nv (t : ℝ) (v : Z d) (ζ : ℂ) : N K t (ζ • v) ≤ ‖ζ‖ * ((1 + K * (1 + t ^ 2)) * ‖v‖) := by
  have hK := S.hK
  unfold N
  have h1 := imN_smul_le ζ v.1
  have h2 := imN_smul_le ζ v.2
  have h3 := norm_fst_le v
  have h4 := norm_snd_le v
  calc imN (ζ • v.1) + K * (1 + t ^ 2) * imN (ζ • v.2) ≤ ‖ζ‖ * ‖v‖ + K * (1 + t ^ 2) * (‖ζ‖ * ‖v‖) := by
        gcongr
        · exact h1.trans (by gcongr)
        · exact h2.trans (by gcongr)
    _ = _ := by ring

lemma Sq.dop_le' (n : ℕ) {t : ℝ} (ht : -t₁ ≤ t) {z : Z d} (hz : (t, z) ∈ Om d K (a / 2)) (v : Z d) :
    ‖Dop v (H n) (t, z)‖ ≤ (1 + K * (1 + t ^ 2)) * (32 * P / a) * (1 / 2) ^ n * ‖v‖ := by
  have hK := S.hK
  rcases eq_or_ne v 0 with rfl | hv
  · have : ((0:ℝ), (0 : Z d)) = 0 := rfl
    simp [Dop, this]
  · have := S.dop_le n ht hz v (L := (1 + K * (1 + t ^ 2)) * ‖v‖)
      (mul_pos (by positivity) (norm_pos_iff.2 hv)) (S.Nv t v)
    refine this.trans (le_of_eq ?_); ring

lemma Sq.summable {t : ℝ} (ht : -t₁ ≤ t) {z : Z d} (hz : (t, z) ∈ Om d K (a / 2)) :
    Summable fun n => H n (t, z) :=
  Summable.of_norm_bounded ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left P)
    (fun n => S.term_le n ht hz)

lemma Sq.summable_dop {t : ℝ} (ht : -t₁ ≤ t) {z : Z d} (hz : (t, z) ∈ Om d K (a / 2)) (v : Z d) :
    Summable fun n => ‖Dop v (H n) (t, z)‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => S.dop_le' n ht hz v)
    (((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _).mul_right _)

lemma Sq.norm_tsum_le {t : ℝ} (ht : -t₁ ≤ t) {z : Z d} (hz : (t, z) ∈ Om d K (a / 2)) :
    ‖∑' n, H n (t, z)‖ ≤ 2 * P := by
  have h := ((hasSum_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).mul_left P)
  refine (tsum_of_norm_bounded h (fun n => S.term_le n ht hz)).trans (le_of_eq ?_)
  norm_num; ring

lemma Sq.hasF {t : ℝ} (ht : -t₁ ≤ t) {z : Z d} (hz : (t, z) ∈ Om d K (a / 2)) :
    ∃ L : Z d →L[ℂ] ℂ, HasFDerivAt (fun z => ∑' n, H n (t, z)) L z ∧
      ∀ v, HasSum (fun n => Dop v (H n) (t, z)) (L v) := by
  have hK := S.hK
  have hP := S.hP
  have ha := S.ha
  have hopen : IsOpen {z : Z d | (t, z) ∈ Om d K (a / 2)} :=
    (isOpen_Om d K (a / 2)).preimage (by fun_prop : Continuous fun z : Z d => ((t, z) : ℝ × Z d))
  obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.1 hopen z hz
  have hdop : ∀ n z, (t, z) ∈ Om d K (a / 2) → ∀ v, fderiv ℂ (fun z => H n (t, z)) z v = Dop v (H n) (t, z) :=
    fun n z hz v => (fderiv_slice ((S.good n).diffAt (S.half hz)) ((S.good n).hol _ (S.half hz)) v).symm
  have hb : ∀ n z', z' ∈ ball z r → ‖fderiv ℂ (fun z => H n (t, z)) z'‖ ≤
      (1 + K * (1 + t ^ 2)) * (32 * P / a) * (1 / 2) ^ n := fun n z' hz' => by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [hdop n z' (hrs hz')]
    exact S.dop_le' n ht (hrs hz') v
  have hsum : Summable fun n : ℕ => (1 + K * (1 + t ^ 2)) * (32 * P / a) * (1 / 2 : ℝ) ^ n :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have h1 := hasFDerivAt_tsum_of_isPreconnected (𝕜 := ℂ) (f := fun n z => H n (t, z)) hsum isOpen_ball
    (convex_ball z r).isPreconnected
    (f' := fun n z => fderiv ℂ (fun z => H n (t, z)) z)
    (fun n z' hz' => ((S.good n).hol _ (S.half (hrs hz'))).hasFDerivAt) hb (mem_ball_self hr)
    (S.summable ht hz) (mem_ball_self hr)
  refine ⟨_, h1, fun v => ?_⟩
  have h2 : Summable fun n => fderiv ℂ (fun z => H n (t, z)) z :=
    Summable.of_norm_bounded hsum fun n => hb n z (mem_ball_self hr)
  have h3 := h2.hasSum.mapL (ContinuousLinearMap.apply ℂ ℂ v)
  refine (h3.congr_fun ?_)
  intro n
  exact (hdop n z hz v).symm

end Sq


/-! ### the solution -/
lemma top_deriv {d : ℕ} {K a : ℝ} (hK : 0 ≤ K) {H : ℝ × Z d → ℂ} (h : Good d K a H) {w : ℝ × Z d}
    (hw : w ∈ Om d K a) : fderiv ℝ (Top' H) w (1, 0) = H w := by
  obtain ⟨t, z⟩ := w
  have h1 := ((h.top hK).diffAt hw).hasFDerivAt
  have hc : HasDerivAt (fun s : ℝ => ((s, z) : ℝ × Z d)) (1, 0) t := (hasDerivAt_id t).prodMk (hasDerivAt_const _ _)
  have h2 : HasDerivAt (fun s : ℝ => Top' H (s, z)) (fderiv ℝ (Top' H) (t, z) (1, 0)) t :=
    HasFDerivAt.comp_hasDerivAt (l := Top' H) t h1 hc
  have hO : IsOpen {s : ℝ | (s, z) ∈ Om d K a} :=
    (isOpen_Om d K a).preimage (by fun_prop : Continuous fun s : ℝ => ((s, z) : ℝ × Z d))
  have hcont : ContinuousOn (fun s : ℝ => H (s, z)) {s : ℝ | (s, z) ∈ Om d K a} :=
    h.smooth.continuousOn.comp (by fun_prop) (fun s hs => hs)
  have hsub : Set.uIcc 0 t ⊆ {s : ℝ | (s, z) ∈ Om d K a} := by
    intro s hs
    refine lt_of_le_of_lt (N_mono hK (sq_le_sq.2 ?_) z) hw
    rcases le_total 0 t with h | h
    · rw [Set.uIcc_of_le h] at hs
      rw [abs_of_nonneg hs.1, abs_of_nonneg h]; exact hs.2
    · rw [Set.uIcc_of_ge h] at hs
      rw [abs_of_nonpos hs.2, abs_of_nonpos h]; linarith [hs.1]
  have h3 : HasDerivAt (fun s : ℝ => Top' H (s, z)) (H (t, z)) t :=
    intervalIntegral.integral_hasDerivAt_right ((hcont.mono hsub).intervalIntegrable)
      (hcont.stronglyMeasurableAtFilter hO t hw) (hcont.continuousAt (hO.mem_nhds hw))
  exact h2.unique h3

def Dm (d : ℕ) (K a t₁ : ℝ) : Set (ℝ × Z d) := {w | -t₁ < w.1 ∧ w ∈ Om d K (a / 2)}

lemma isOpen_Dm (d : ℕ) (K a t₁ : ℝ) : IsOpen (Dm d K a t₁) :=
  (isOpen_lt continuous_const continuous_fst).inter (isOpen_Om d K (a / 2))

noncomputable def Kp {d : ℕ} (φ ψ : ℂ → ℂ) (W : ℝ → ℝ) (G : Z d → ℂ) : ℕ → ℝ × Z d → ℂ
  | 0 => 0
  | n + 1 => Ks φ ψ W G n

structure Ctx (d : ℕ) (K a P t₁ D : ℝ) (φ ψ : ℂ → ℂ) (W θ θ' : ℝ → ℝ) (G : Z d → ℂ) : Prop where
  v : Vel K φ ψ
  T : Tm d K t₁ W θ θ'
  ha : 0 < a
  ha1 : a ≤ 1
  hP : 0 ≤ P
  hG : Good d K a (fun w => G w.2)
  hGP : ∀ z, ((0:ℝ), z) ∈ Om d K a → ‖G z‖ ≤ P
  sm : ∀ t, 64 * P * θ |t| ≤ a ^ 2
  hD : ∀ t, θ' |t| ≤ D

lemma im_hasSum {f : ℕ → ℂ} {s : ℂ} (h : HasSum f s) (h0 : ∀ n, (f n).im = 0) : s.im = 0 := by
  have h1 := h.mapL Complex.imCLM
  have h2 : (fun n => Complex.imCLM (f n)) = fun _ => 0 := funext h0
  rw [h2] at h1
  exact h1.unique hasSum_zero

section Ctx
variable {d : ℕ} {K a P t₁ D : ℝ} {φ ψ : ℂ → ℂ} {W θ θ' : ℝ → ℝ} {G : Z d → ℂ}
  (X : Ctx d K a P t₁ D φ ψ W θ θ' G)
include X

lemma Ctx.sq : Sq d K a P t₁ θ (hs φ ψ W G) where
  hK := by linarith [X.v.one_le]
  ha := X.ha
  hP := X.hP
  nn := fun t => X.T.nonneg _ (abs_nonneg t)
  sm := X.sm
  good := good_hs X.v X.ha X.ha1 X.T.smooth X.hG
  bd := fun n => hs_bound X.v X.T X.ha X.ha1 X.hP X.hG X.hGP n

lemma Ctx.sqR : Sq d K a P t₁ θ (fun n => Rop φ (hs φ ψ W G n)) where
  hK := by linarith [X.v.one_le]
  ha := X.ha
  hP := X.hP
  nn := fun t => X.T.nonneg _ (abs_nonneg t)
  sm := X.sm
  good := fun n => (X.sq.good n).rop X.v X.ha1
  bd := fun n t ht z hz => rop_bound X.v X.ha1 (Ac_nonneg X.hP (X.T.nonneg _ (abs_nonneg t)) n) n
    (X.sq.bd n t ht) hz

lemma Ctx.kp_deriv (n : ℕ) {w : ℝ × Z d} (hw : w ∈ Om d K a) :
    fderiv ℝ (hs φ ψ W G n) w (1, 0) = Kp φ ψ W G n w := by
  have hK : 0 ≤ K := by linarith [X.v.one_le]
  rcases n with _ | n
  · have hc : HasDerivAt (fun s : ℝ => ((s, w.2) : ℝ × Z d)) (1, 0) w.1 :=
      (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
    have h2 : HasDerivAt (fun s : ℝ => hs φ ψ W G 0 (s, w.2)) (fderiv ℝ (hs φ ψ W G 0) w (1, 0)) w.1 :=
      HasFDerivAt.comp_hasDerivAt (l := hs φ ψ W G 0) w.1 ((X.sq.good 0).diffAt hw).hasFDerivAt hc
    have h3 : (fun s : ℝ => hs φ ψ W G 0 (s, w.2)) = fun _ => G w.2 := by rw [hs]
    rw [h3] at h2
    exact h2.unique (hasDerivAt_const _ _)
  · rw [hs_succ]
    exact top_deriv hK (good_Ks X.v X.ha X.ha1 X.T.smooth n fun m _ => X.sq.good m) hw

lemma Ctx.kp_bound (n : ℕ) {t : ℝ} (ht : -t₁ ≤ t) {z : Z d} (hz : (t, z) ∈ Om d K (a / 2)) :
    ‖Kp φ ψ W G n (t, z)‖ ≤ D * (32 * P ^ 2 / a ^ 2) * (1 / 2) ^ n := by
  have hP := X.hP
  have ha := X.ha
  have hθ := X.T.nonneg |t| (abs_nonneg t)
  have hz' : N K t z < a / 2 := hz
  have hm : a / 2 ≤ a - N K t z := by linarith
  have hm0 : 0 < a - N K t z := by linarith
  have hK : 0 ≤ K := by linarith [X.v.one_le]
  have hθ' : 0 ≤ θ' |t| := le_trans (by positivity) (X.T.dom t ht)
  have hD : 0 ≤ D := hθ'.trans (X.hD t)
  rcases n with _ | n
  · simp only [Kp, Pi.zero_apply, norm_zero]; positivity
  · refine (ks_bound X.v X.T X.ha X.ha1 X.hP X.hG n (fun m _ => X.sq.bd m) ht (X.sq.half hz)).trans ?_
    set m := a - N K t z with hmd
    have e : θ' |t| * (P ^ 2 * catalan (n + 1) * (2 * P * θ |t|) ^ n) / m ^ (2 * n + 2) =
        θ' |t| * P ^ 2 * (catalan (n + 1) * (2 * P * θ |t| / m ^ 2) ^ n) / m ^ 2 := by
      rw [div_pow, pow_add, pow_mul]; field_simp
    rw [e]
    have h1 : 4 * (2 * P * θ |t| / m ^ 2) ≤ 1 / 2 := by
      have h2 : a ^ 2 / 4 ≤ m ^ 2 := by nlinarith
      have := X.sm t
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith
    have h3 : (catalan (n + 1) : ℝ) * (2 * P * θ |t| / m ^ 2) ^ n ≤ 4 * (1 / 2) ^ n := by
      calc _ ≤ (4:ℝ) ^ (n + 1) * (2 * P * θ |t| / m ^ 2) ^ n := by gcongr; exact cat_le _
        _ = 4 * (4 * (2 * P * θ |t| / m ^ 2)) ^ n := by rw [mul_pow, pow_succ]; ring
        _ ≤ _ := by gcongr
    have h4 : (a / 2) ^ 2 ≤ m ^ 2 := by gcongr
    calc _ ≤ D * P ^ 2 * (4 * (1 / 2) ^ n) / (a / 2) ^ 2 := by
          gcongr
          exact X.hD t
      _ = _ := by rw [pow_succ]; field_simp; ring


lemma Ctx.fd_bound (n : ℕ) {w : ℝ × Z d} (ht : -t₁ ≤ w.1) (hz : w ∈ Om d K (a / 2)) :
    ‖fderiv ℝ (hs φ ψ W G n) w‖ ≤
      (D * (32 * P ^ 2 / a ^ 2) + (1 + K * (1 + w.1 ^ 2)) * (32 * P / a)) * (1 / 2) ^ n := by
  obtain ⟨t, z⟩ := w
  have hP := X.hP
  have ha := X.ha
  have hK : 0 ≤ K := by linarith [X.v.one_le]
  have h1 := X.kp_bound n ht hz
  have hD0 : 0 ≤ D * (32 * P ^ 2 / a ^ 2) * (1 / 2) ^ n := (norm_nonneg _).trans h1
  refine ContinuousLinearMap.opNorm_le_bound _ (by rw [add_mul]; positivity) fun x => ?_
  obtain ⟨s, v⟩ := x
  have e : ((s, v) : ℝ × Z d) = s • (1, 0) + (0, v) := by simp
  have h2 := X.sq.dop_le' n ht hz v
  have h3 : |s| ≤ ‖((s, v) : ℝ × Z d)‖ := norm_fst_le ((s, v) : ℝ × Z d)
  have h4 : ‖v‖ ≤ ‖((s, v) : ℝ × Z d)‖ := norm_snd_le ((s, v) : ℝ × Z d)
  have e2 : fderiv ℝ (hs φ ψ W G n) (t, z) (s, v) =
      s • Kp φ ψ W G n (t, z) + Dop v (hs φ ψ W G n) (t, z) := by
    rw [e, map_add, map_smul, X.kp_deriv n (X.sq.half hz)]; rfl
  rw [e2]
  calc _ ≤ ‖s • Kp φ ψ W G n (t, z)‖ + ‖Dop v (hs φ ψ W G n) (t, z)‖ := norm_add_le _ _
    _ ≤ ‖((s, v) : ℝ × Z d)‖ * (D * (32 * P ^ 2 / a ^ 2) * (1 / 2) ^ n) +
        (1 + K * (1 + t ^ 2)) * (32 * P / a) * (1 / 2) ^ n * ‖((s, v) : ℝ × Z d)‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      gcongr
      exact h2.trans (by gcongr)
    _ = _ := by ring

lemma Ctx.joint {w : ℝ × Z d} (hw : w ∈ Dm d K a t₁) :
    ∃ r > 0, ball w r ⊆ Dm d K a t₁ ∧
      (∀ w' ∈ ball w r, HasFDerivAt (fun w => ∑' n, hs φ ψ W G n w) (∑' n, fderiv ℝ (hs φ ψ W G n) w') w') ∧
      ContinuousOn (fun w => ∑' n, fderiv ℝ (hs φ ψ W G n) w) (ball w r) ∧
      Summable (fun n => fderiv ℝ (hs φ ψ W G n) w) := by
  have hP := X.hP
  have ha := X.ha
  have hK : 0 ≤ K := by linarith [X.v.one_le]
  obtain ⟨r0, hr0, hr0s⟩ := Metric.isOpen_iff.1 (isOpen_Dm d K a t₁) w hw
  have hrs : ball w (min r0 1) ⊆ Dm d K a t₁ := (ball_subset_ball (min_le_left _ _)).trans hr0s
  have hr : 0 < min r0 1 := lt_min hr0 one_pos
  have hb : ∀ n w', w' ∈ ball w (min r0 1) → ‖fderiv ℝ (hs φ ψ W G n) w'‖ ≤
      (D * (32 * P ^ 2 / a ^ 2) + (1 + K * (1 + (|w.1| + 1) ^ 2)) * (32 * P / a)) * (1 / 2) ^ n := by
    intro n w' hw'
    have h1 := hrs hw'
    refine (X.fd_bound n h1.1.le h1.2).trans ?_
    have h2 : |w'.1| ≤ |w.1| + 1 := by
      have h3 : dist w'.1 w.1 ≤ dist w' w := le_max_left _ _
      have h4 : dist w' w < 1 := lt_of_lt_of_le hw' (min_le_right _ _)
      have h5 : |w'.1 - w.1| < 1 := by rw [← Real.dist_eq]; linarith
      have h6 := abs_sub_abs_le_abs_sub w'.1 w.1
      linarith
    have h7 : w'.1 ^ 2 ≤ (|w.1| + 1) ^ 2 := by
      rw [← sq_abs]; gcongr
    gcongr
  have hsum : Summable fun n : ℕ =>
      (D * (32 * P ^ 2 / a ^ 2) + (1 + K * (1 + (|w.1| + 1) ^ 2)) * (32 * P / a)) * (1 / 2 : ℝ) ^ n :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  refine ⟨min r0 1, hr, hrs, fun w' hw' => ?_, ?_, ?_⟩
  · exact hasFDerivAt_tsum_of_isPreconnected (𝕜 := ℝ) hsum isOpen_ball (convex_ball w _).isPreconnected
      (fun n w' hw' => ((X.sq.good n).diffAt (X.sq.half (hrs hw').2)).hasFDerivAt) hb hw'
      (X.sq.summable (hrs hw').1.le (hrs hw').2) hw'
  · refine continuousOn_tsum (fun n => ?_) hsum hb
    refine ContinuousOn.mono ?_ (fun w' hw' => X.sq.half (hrs hw').2)
    exact ((X.sq.good n).smooth.of_le (m := 1) (by norm_num)).continuousOn_fderiv_of_isOpen (isOpen_Om d K a) le_rfl
  · exact Summable.of_norm_bounded hsum fun n => hb n w (mem_ball_self hr)

lemma Ctx.contDiffOn : ContDiffOn ℝ 1 (fun w => ∑' n, hs φ ψ W G n w) (Dm d K a t₁) := by
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from (zero_add 1).symm, contDiffOn_succ_iff_fderiv_of_isOpen (isOpen_Dm d K a t₁)]
  refine ⟨fun w hw => ?_, by simp, contDiffOn_zero.2 fun w hw => ?_⟩
  · obtain ⟨r, hr, -, h1, -⟩ := X.joint hw
    exact (h1 w (mem_ball_self hr)).differentiableAt.differentiableWithinAt
  · obtain ⟨r, hr, -, h1, h2, -⟩ := X.joint hw
    have h3 : ContinuousAt (fun w => ∑' n, fderiv ℝ (hs φ ψ W G n) w) w :=
      h2.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hr))
    refine (h3.congr ?_).continuousWithinAt
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with w' hw'
    exact (h1 w' hw').fderiv.symm

/-- all facts about the sum at a point -/
lemma Ctx.facts {t : ℝ} {z : Z d} (hw : (t, z) ∈ Dm d K a t₁) :
    ∃ (L : ℝ × Z d →L[ℝ] ℂ) (Lc LR : Z d →L[ℂ] ℂ),
      HasFDerivAt (fun w => ∑' n, hs φ ψ W G n w) L (t, z) ∧
      (∀ v, L (0, v) = Lc v) ∧
      HasFDerivAt (fun z => ∑' n, hs φ ψ W G n (t, z)) Lc z ∧
      HasFDerivAt (fun z => ∑' n, Rop φ (hs φ ψ W G n) (t, z)) LR z ∧
      L (1, 0) = (W t : ℂ) * ∑ i, LR (eY i) * (Lc (eP i) - (t : ℂ) * ψ (z.2 i) * Lc (eY i)) ∧
      ((∃ x p, z = (cr x, cr p)) → (∑' n, hs φ ψ W G n (t, z)).im = 0 ∧ (∀ i, (Lc (eY i)).im = 0) ∧
        (∀ i, (Lc (eP i)).im = 0) ∧ ∀ i, (LR (eY i)).im = 0) := by
  have ht : -t₁ ≤ t := hw.1.le
  have hz : (t, z) ∈ Om d K (a / 2) := hw.2
  obtain ⟨r, hr, -, h1, -, hsL⟩ := X.joint hw
  have hL := h1 (t, z) (mem_ball_self hr)
  obtain ⟨Lc, hLc, hLc'⟩ := X.sq.hasF ht hz
  obtain ⟨LR, hLR, hLR'⟩ := X.sqR.hasF ht hz
  have happ : ∀ x, HasSum (fun n => fderiv ℝ (hs φ ψ W G n) (t, z) x) ((∑' n, fderiv ℝ (hs φ ψ W G n) (t, z)) x) :=
    fun x => hsL.hasSum.mapL (ContinuousLinearMap.apply ℝ ℂ x)
  have hgood := X.sq.good
  refine ⟨_, Lc, LR, hL, fun v => ?_, hLc, hLR, ?_, ?_⟩
  · exact (happ (0, v)).unique (hLc' v)
  · have h2 : HasSum (Kp φ ψ W G · (t, z)) ((∑' n, fderiv ℝ (hs φ ψ W G n) (t, z)) (1, 0)) := by
      refine (happ (1, 0)).congr_fun fun n => ?_
      exact (X.kp_deriv n (X.sq.half hz)).symm
    have h3 : HasSum (fun n => Ks φ ψ W G n (t, z)) ((∑' n, fderiv ℝ (hs φ ψ W G n) (t, z)) (1, 0)) := by
      have := (hasSum_nat_add_iff' (f := (Kp φ ψ W G · (t, z))) 1).2 h2
      simpa [Kp] using this
    refine h3.unique ?_
    have hV : ∀ i, HasSum (fun n => Vop ψ i (hs φ ψ W G n) (t, z)) (Lc (eP i) - (t : ℂ) * ψ (z.2 i) * Lc (eY i)) :=
      fun i => (hLc' (eP i)).sub ((hLc' (eY i)).mul_left _)
    have hVn : ∀ i, Summable (fun n => ‖Vop ψ i (hs φ ψ W G n) (t, z)‖) := fun i => by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => norm_sub_le _ _) ?_
      refine (X.sq.summable_dop ht hz (eP i)).add ?_
      simp only [norm_mul]
      exact (X.sq.summable_dop ht hz (eY i)).mul_left _
    have h4 : ∀ i, HasSum (fun n => ∑ k ∈ Finset.range (n + 1), Dop (eY i) (Rop φ (hs φ ψ W G k)) (t, z) *
        Vop ψ i (hs φ ψ W G (n - k)) (t, z)) (LR (eY i) * (Lc (eP i) - (t : ℂ) * ψ (z.2 i) * Lc (eY i))) := fun i => by
      have := hasSum_sum_range_mul_of_summable_norm (X.sqR.summable_dop ht hz (eY i)) (hVn i)
      rwa [(hLR' (eY i)).tsum_eq, (hV i).tsum_eq] at this
    have h5 := (hasSum_sum fun i (_ : i ∈ Finset.univ) => h4 i).mul_left (W t : ℂ)
    refine h5.congr_fun fun n => ?_
    unfold Ks Bop
    simp only
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => (Finset.sum_range (fun k => Dop (eY i) (Rop φ (hs φ ψ W G k)) (t, z) *
      Vop ψ i (hs φ ψ W G (n - k)) (t, z))).symm
  · rintro ⟨x, p, rfl⟩
    refine ⟨im_hasSum (X.sq.summable ht hz).hasSum fun n => (hgood n).real _ _ _, fun i => ?_, fun i => ?_, fun i => ?_⟩
    · exact im_hasSum (hLc' _) fun n => ((hgood n).dop X.ha _ _).real _ _ _
    · exact im_hasSum (hLc' _) fun n => ((hgood n).dop X.ha _ _).real _ _ _
    · exact im_hasSum (hLR' _) fun n => (((hgood n).rop X.v X.ha1).dop X.ha _ _).real _ _ _

lemma Ctx.rop_sum {t : ℝ} (ht : -t₁ ≤ t) {z : Z d} (hz : (t, z) ∈ Om d K (a / 2)) :
    ∑' n, Rop φ (hs φ ψ W G n) (t, z) =
      ∫ q in Set.Icc (0 : Fin d → ℝ) 1, ∑' n, hs φ ψ W G n (t, sh φ q (t, z)) := by
  have hmem : ∀ q : Fin d → ℝ, (t, sh φ q (t, z)) ∈ Om d K (a / 2) := fun q => by
    refine lt_of_le_of_lt (sh_N X.v X.ha1 q (X.sq.half hz)) hz
  have hc : ∀ n, Continuous fun q : Fin d → ℝ => hs φ ψ W G n (t, sh φ q (t, z)) := fun n => by
    have h1 : Continuous fun q : Fin d → ℝ => ((t, sh φ q (t, z)) : ℝ × Z d) :=
      (contDiff_sh X.v).continuous.comp (by fun_prop : Continuous fun q : Fin d → ℝ => ((q, (t, z)) : (Fin d → ℝ) × (ℝ × Z d)))
    exact (X.sq.good n).smooth.continuousOn.comp_continuous h1 fun q => X.sq.half (hmem q)
  have hint : ∀ n, IntegrableOn (fun q : Fin d → ℝ => hs φ ψ W G n (t, sh φ q (t, z))) (Set.Icc 0 1) :=
    fun n => (hc n).continuousOn.integrableOn_compact isCompact_Icc
  refine integral_tsum_of_summable_integral_norm hint ?_
  refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_)
    ((summable_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).mul_left P)
  have h3 : (volume : Measure (Fin d → ℝ)).real (Set.Icc (0 : Fin d → ℝ) 1) = 1 := by
    simp [Measure.real, Real.volume_Icc_pi]
  have h4 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Icc (0 : Fin d → ℝ) 1)
    (f := fun q => ‖hs φ ψ W G n (t, sh φ q (t, z))‖) (C := P * (1 / 2) ^ n) (by simp [Real.volume_Icc_pi])
    (fun q _ => by rw [norm_norm]; exact X.sq.term_le n ht (hmem q))
  rw [h3, mul_one] at h4
  exact (le_abs_self _).trans h4

end Ctx

/-! ### the function f and its equation -/
def bk {d : ℕ} (φ : ℂ → ℂ) (t : ℝ) (z : Z d) : Z d := (fun i => z.1 i - t * φ (z.2 i), z.2)

lemma bk_real {d : ℕ} {K : ℝ} {φ ψ : ℂ → ℂ} (hv : Vel K φ ψ) (t : ℝ) (x p : Fin d → ℝ) :
    bk φ t (cr x, cr p) = (cr (fun i => x i - t * (φ (p i)).re), cr p) := by
  refine Prod.ext (funext fun i => ?_) rfl
  have h1 := im_zero_eq (hv.real (p i))
  simp only [bk, cr]
  push_cast
  rw [← h1]

lemma sh_bk {d : ℕ} (φ : ℂ → ℂ) (t : ℝ) (x p q : Fin d → ℝ) :
    sh φ q (t, bk φ t (cr x, cr p)) = bk φ t (cr x, cr q) := by
  refine Prod.ext (funext fun i => ?_) rfl
  simp only [bk, cr, sh]; ring

lemma N_bk {d : ℕ} {K : ℝ} {φ ψ : ℂ → ℂ} (hv : Vel K φ ψ) (t : ℝ) (z : Z d) (hz : imN z.2 ≤ 1) :
    N K t (bk φ t z) ≤ imN z.1 + 2 * (K * (1 + t ^ 2)) * imN z.2 := by
  have hK := hv.one_le
  have h2 := imN_nonneg z.2
  have h0 := imN_nonneg z.1
  have h6 : |t| ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg (|t| - 1), sq_abs t, abs_nonneg t]
  have h1 : imN (bk φ t z).1 ≤ imN z.1 + K * (1 + t ^ 2) * imN z.2 := by
    refine imN_le (by positivity) (fun i => ?_)
    have e : ((bk φ t z).1 i).im = (z.1 i).im - t * (φ (z.2 i)).im := by simp [bk]
    rw [e]
    have h3 := hv.im_le (z.2 i) ((le_imN z.2 i).trans hz)
    have h4 := le_imN z.2 i
    have h5 := le_imN z.1 i
    calc |(z.1 i).im - t * (φ (z.2 i)).im| ≤ |(z.1 i).im| + |t| * |(φ (z.2 i)).im| := by
          rw [← abs_mul]; exact abs_sub _ _
      _ ≤ imN z.1 + (1 + t ^ 2) * (K * imN z.2) := by
          gcongr; exact h3.trans (by gcongr)
      _ = _ := by ring
  unfold N
  have h7 : (bk φ t z).2 = z.2 := rfl
  rw [h7]; linarith

lemma contDiff_bk {d : ℕ} {K : ℝ} {φ ψ : ℂ → ℂ} (hv : Vel K φ ψ) :
    ContDiff ℝ ∞ (fun x : ℝ × (Fin d → ℝ) × (Fin d → ℝ) => ((x.1, bk φ x.1 (cr x.2.1, cr x.2.2)) : ℝ × Z d)) := by
  have h1 : ContDiff ℝ ∞ φ := hv.smooth.restrict_scalars ℝ
  have h0 : ContDiff ℝ ∞ (fun r : ℝ => (r : ℂ)) := Complex.ofRealCLM.contDiff
  refine ContDiff.prodMk (by fun_prop) (ContDiff.prodMk (contDiff_pi.2 fun i => ?_) (contDiff_pi.2 fun i => ?_))
  · exact (h0.comp (by fun_prop : ContDiff ℝ ∞ (fun x : ℝ × (Fin d → ℝ) × (Fin d → ℝ) => x.2.1 i))).sub
      ((h0.comp (by fun_prop : ContDiff ℝ ∞ (fun x : ℝ × (Fin d → ℝ) × (Fin d → ℝ) => x.1))).mul
      (h1.comp (h0.comp (by fun_prop : ContDiff ℝ ∞ (fun x : ℝ × (Fin d → ℝ) × (Fin d → ℝ) => x.2.2 i)))))
  · exact h0.comp (by fun_prop : ContDiff ℝ ∞ (fun x : ℝ × (Fin d → ℝ) × (Fin d → ℝ) => x.2.2 i))

lemma cdiff_bk {d : ℕ} {K : ℝ} {φ ψ : ℂ → ℂ} (hv : Vel K φ ψ) (t : ℝ) :
    Differentiable ℂ (fun z : Z d => bk φ t z) := by
  have h1 : Differentiable ℂ φ := hv.smooth.differentiable (by norm_num)
  refine Differentiable.prodMk (differentiable_pi.2 fun i => ?_) (by fun_prop)
  have h2 : Differentiable ℂ (fun z : Z d => φ (z.2 i)) :=
    h1.comp (by fun_prop : Differentiable ℂ (fun z : Z d => z.2 i))
  fun_prop

noncomputable def fC {d : ℕ} (φ ψ : ℂ → ℂ) (W : ℝ → ℝ) (G : Z d → ℂ) (τ t : ℝ) (z : Z d) : ℂ :=
  (Real.exp (-t / τ) : ℂ) * ∑' n, hs φ ψ W G n (t, bk φ t z)

lemma line_partial {d : ℕ} {g : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ} (hg : DifferentiableAt ℝ g x) (i : Fin d)
    {D : ℝ} (h : HasDerivAt (fun s : ℝ => g (x + s • Pi.single i (1:ℝ))) D 0) :
    fderiv ℝ g x (Pi.single i 1) = D := by
  have h1 : HasDerivAt (fun s : ℝ => x + s • Pi.single i (1:ℝ)) (Pi.single i (1:ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const (Pi.single i (1:ℝ))).const_add x
  have h2 := HasFDerivAt.comp_hasDerivAt (l := g) (0:ℝ) (by simpa using hg.hasFDerivAt) h1
  exact h2.unique h

section fin
variable {d : ℕ} {K a P t₁ D : ℝ} {φ ψ : ℂ → ℂ} {W θ θ' : ℝ → ℝ} {G : Z d → ℂ}
  (X : Ctx d K a P t₁ D φ ψ W θ θ' G)
include X

lemma Ctx.mem_real {t : ℝ} (ht : -t₁ < t) (x p : Fin d → ℝ) : (t, bk φ t (cr x, cr p)) ∈ Dm d K a t₁ := by
  refine ⟨ht, ?_⟩
  rw [bk_real X.v]
  exact real_mem (by linarith [X.ha]) t _ _

lemma Ctx.f_contDiff (τ : ℝ) : ContDiffOn ℝ 1 (fun z : ℝ × (Fin d → ℝ) × (Fin d → ℝ) =>
    (fC φ ψ W G τ z.1 (cr z.2.1, cr z.2.2)).re) (Set.Ioi (-t₁) ×ˢ Set.univ) := by
  have h1 : ContDiffOn ℝ 1 (fun z : ℝ × (Fin d → ℝ) × (Fin d → ℝ) =>
      ∑' n, hs φ ψ W G n (z.1, bk φ z.1 (cr z.2.1, cr z.2.2))) (Set.Ioi (-t₁) ×ˢ Set.univ) :=
    X.contDiffOn.comp ((contDiff_bk X.v).of_le (by norm_num)).contDiffOn
      (fun z hz => X.mem_real hz.1 z.2.1 z.2.2)
  have h2 : ContDiff ℝ 1 (fun z : ℝ × (Fin d → ℝ) × (Fin d → ℝ) => (Real.exp (-z.1 / τ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (by fun_prop))
  exact Complex.reCLM.contDiff.comp_contDiffOn (h2.contDiffOn.mul h1)

lemma Ctx.density_eq {τ t : ℝ} (ht : -t₁ < t) (x p : Fin d → ℝ) :
    ∫ q in Set.Icc (0 : Fin d → ℝ) 1, (fC φ ψ W G τ t (cr x, cr q)).re =
      ((Real.exp (-t / τ) : ℂ) * ∑' n, Rop φ (hs φ ψ W G n) (t, bk φ t (cr x, cr p))).re := by
  have hm := X.mem_real ht x p
  rw [X.rop_sum hm.1.le hm.2]
  simp only [sh_bk]
  rw [← integral_const_mul]
  have hc : Continuous fun q : Fin d → ℝ => fC φ ψ W G τ t (cr x, cr q) := by
    unfold fC
    refine continuous_const.mul ?_
    have h1 := X.contDiffOn.continuousOn.comp_continuous
      ((contDiff_bk X.v).continuous.comp (by fun_prop : Continuous fun q : Fin d → ℝ => ((t, x, q) : ℝ × (Fin d → ℝ) × (Fin d → ℝ))))
      (fun q => X.mem_real ht x q)
    exact h1
  have hi : IntegrableOn (fun q : Fin d → ℝ => fC φ ψ W G τ t (cr x, cr q)) (Set.Icc 0 1) :=
    hc.continuousOn.integrableOn_compact isCompact_Icc
  exact (Complex.reCLM.integral_comp_comm hi)

lemma Ctx.main_eq {τ U : ℝ} (hW : ∀ t, W t = U * Real.exp (-t / τ)) {t : ℝ} (ht : 0 ≤ t) (x p : Fin d → ℝ) :
    Differentiable ℝ (fun x : Fin d → ℝ => ∫ q in Set.Icc (0 : Fin d → ℝ) 1, (fC φ ψ W G τ t (cr x, cr q)).re) ∧
    HasDerivAt (fun s => (fC φ ψ W G τ s (cr x, cr p)).re)
      (-(fC φ ψ W G τ t (cr x, cr p)).re / τ
        - ∑ i, (φ (p i)).re * fderiv ℝ (fun y : Fin d → ℝ => (fC φ ψ W G τ t (cr y, cr p)).re) x (Pi.single i 1)
        + U * ∑ i, fderiv ℝ (fun x : Fin d → ℝ => ∫ q in Set.Icc (0 : Fin d → ℝ) 1, (fC φ ψ W G τ t (cr x, cr q)).re) x (Pi.single i 1)
          * fderiv ℝ (fun q : Fin d → ℝ => (fC φ ψ W G τ t (cr x, cr q)).re) p (Pi.single i 1)) t := by
  have ht1 : -t₁ < t := by linarith [X.T.pos]
  have hOp : IsOpen (Set.Ioi (-t₁) ×ˢ (Set.univ : Set ((Fin d → ℝ) × (Fin d → ℝ)))) := isOpen_Ioi.prod isOpen_univ
  have hjd : ∀ x p : Fin d → ℝ, DifferentiableAt ℝ (fun z : ℝ × (Fin d → ℝ) × (Fin d → ℝ) =>
      (fC φ ψ W G τ z.1 (cr z.2.1, cr z.2.2)).re) (t, x, p) := fun x p =>
    ((X.f_contDiff τ).differentiableOn one_ne_zero).differentiableAt (hOp.mem_nhds ⟨ht1, trivial⟩)
  have hdx : DifferentiableAt ℝ (fun y : Fin d → ℝ => (fC φ ψ W G τ t (cr y, cr p)).re) x :=
    DifferentiableAt.comp (g := fun z : ℝ × (Fin d → ℝ) × (Fin d → ℝ) =>
      (fC φ ψ W G τ z.1 (cr z.2.1, cr z.2.2)).re) (f := fun y : Fin d → ℝ => (t, y, p)) x (hjd x p) (by fun_prop)
  have hdp : DifferentiableAt ℝ (fun q : Fin d → ℝ => (fC φ ψ W G τ t (cr x, cr q)).re) p :=
    DifferentiableAt.comp (g := fun z : ℝ × (Fin d → ℝ) × (Fin d → ℝ) =>
      (fC φ ψ W G τ z.1 (cr z.2.1, cr z.2.2)).re) (f := fun y : Fin d → ℝ => (t, x, y)) p (hjd x p) (by fun_prop)
  have hρ : ∀ x : Fin d → ℝ, ∫ q in Set.Icc (0 : Fin d → ℝ) 1, (fC φ ψ W G τ t (cr x, cr q)).re =
      ((Real.exp (-t / τ) : ℂ) * ∑' n, Rop φ (hs φ ψ W G n) (t, bk φ t (cr x, cr p))).re :=
    fun x => X.density_eq ht1 x p
  have hdρ : Differentiable ℝ (fun x : Fin d → ℝ => ∫ q in Set.Icc (0 : Fin d → ℝ) 1, (fC φ ψ W G τ t (cr x, cr q)).re) := by
    intro x
    simp only [hρ]
    obtain ⟨L, Lc, LR, -, -, -, hLR, -, -⟩ := X.facts (X.mem_real ht1 x p)
    have h1 : DifferentiableAt ℝ (fun x : Fin d → ℝ => bk φ t (cr x, cr p)) x := by
      have h2 := (contDiff_bk (d := d) X.v).differentiable (by norm_num)
      have h3 : Differentiable ℝ (fun x : Fin d → ℝ => ((t, bk φ t (cr x, cr p)) : ℝ × Z d)) :=
        h2.comp (by fun_prop : Differentiable ℝ (fun x : Fin d → ℝ => ((t, x, p) : ℝ × (Fin d → ℝ) × (Fin d → ℝ))))
      exact (h3 x).snd
    have h4 := (hLR.restrictScalars ℝ).comp x h1.hasFDerivAt
    exact (Complex.reCLM.differentiableAt).comp x (h4.differentiableAt.const_mul _)
  refine ⟨hdρ, ?_⟩
  obtain ⟨L, Lc, LR, hL, hLL, hLc, hLR, hLt, hre⟩ := X.facts (X.mem_real ht1 x p)
  obtain ⟨r0, r1, r2, r3⟩ := hre ⟨_, _, bk_real X.v t x p⟩
  have hE : ∀ s : ℝ, HasDerivAt (fun s : ℝ => (Real.exp (-s / τ) : ℂ)) ((Real.exp (-s / τ) * (-1 / τ) : ℝ) : ℂ) s := by
    intro s
    refine HasDerivAt.ofReal_comp ?_
    exact ((hasDerivAt_id s).neg.div_const τ).exp
  -- x-derivatives
  have hlx : ∀ i, HasDerivAt (fun s : ℝ => bk φ t (cr (x + s • Pi.single i (1:ℝ)), cr p)) (eY i) 0 := fun i => by
    refine HasDerivAt.prodMk (hasDerivAt_pi.2 fun j => ?_) ?_
    · have h1 := (((hasDerivAt_id (0:ℝ)).mul_const ((Pi.single i (1:ℝ) : Fin d → ℝ) j)).const_add (x j)).ofReal_comp
      have h2 := h1.sub_const ((t : ℂ) * φ (p j))
      simpa [cr] using h2
    · rw [cr_zero]; exact hasDerivAt_const _ _
  have hpx : ∀ i, fderiv ℝ (fun y : Fin d → ℝ => (fC φ ψ W G τ t (cr y, cr p)).re) x (Pi.single i 1) =
      ((Real.exp (-t / τ) : ℂ) * Lc (eY i)).re := fun i => by
    refine line_partial hdx i ?_
    have h1 := HasFDerivAt.comp_hasDerivAt (l := fun z => ∑' n, hs φ ψ W G n (t, z)) (0:ℝ)
      (by simpa using hLc.restrictScalars ℝ) (hlx i)
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) (h1.const_mul _)
  have hpρ : ∀ i, fderiv ℝ (fun x : Fin d → ℝ => ∫ q in Set.Icc (0 : Fin d → ℝ) 1, (fC φ ψ W G τ t (cr x, cr q)).re) x (Pi.single i 1) =
      ((Real.exp (-t / τ) : ℂ) * LR (eY i)).re := fun i => by
    refine line_partial (hdρ x) i ?_
    simp only [hρ]
    have h1 := HasFDerivAt.comp_hasDerivAt (l := fun z => ∑' n, Rop φ (hs φ ψ W G n) (t, z)) (0:ℝ)
      (by simpa using hLR.restrictScalars ℝ) (hlx i)
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) (h1.const_mul _)
  have hlp : ∀ i, HasDerivAt (fun s : ℝ => bk φ t (cr x, cr (p + s • Pi.single i (1:ℝ))))
      (eP i - ((t : ℂ) * ψ (p i)) • eY i) 0 := fun i => by
    have h0 : ∀ j, HasDerivAt (fun s : ℝ => cr (p + s • Pi.single i (1:ℝ)) j) (((Pi.single i (1:ℝ) : Fin d → ℝ) j : ℝ) : ℂ) 0 := fun j => by
      have h1 := (((hasDerivAt_id (0:ℝ)).mul_const ((Pi.single i (1:ℝ) : Fin d → ℝ) j)).const_add (p j)).ofReal_comp
      simpa [cr] using h1
    have e : eP i - ((t : ℂ) * ψ (p i)) • eY i =
        ((fun j => -((t : ℂ) * (ψ (p j) * (((Pi.single i (1:ℝ) : Fin d → ℝ) j : ℝ) : ℂ)))), cr (Pi.single i (1:ℝ))) := by
      unfold eP eY
      refine Prod.ext (funext fun j => ?_) ?_
      · rcases eq_or_ne j i with rfl | h
        · simp [cr]
        · simp [cr, h]
      · simp [cr_zero]
    rw [e]
    refine HasDerivAt.prodMk (hasDerivAt_pi.2 fun j => ?_) (hasDerivAt_pi.2 fun j => h0 j)
    have h2 : HasDerivAt (fun s : ℝ => φ (cr (p + s • Pi.single i (1:ℝ)) j)) (ψ (p j) * (((Pi.single i (1:ℝ) : Fin d → ℝ) j : ℝ) : ℂ)) 0 := by
      refine HasDerivAt.comp (h₂ := φ) (0:ℝ) ?_ (h0 j)
      have := X.v.deriv (p j : ℂ)
      simpa [cr] using this
    have h3 := (h2.const_mul (t : ℂ)).const_sub (cr x j)
    exact h3
  have hpp : ∀ i, fderiv ℝ (fun q : Fin d → ℝ => (fC φ ψ W G τ t (cr x, cr q)).re) p (Pi.single i 1) =
      ((Real.exp (-t / τ) : ℂ) * (Lc (eP i) - (t : ℂ) * ψ (p i) * Lc (eY i))).re := fun i => by
    refine line_partial hdp i ?_
    have h1 := HasFDerivAt.comp_hasDerivAt (l := fun z => ∑' n, hs φ ψ W G n (t, z)) (0:ℝ)
      (by simpa using hLc.restrictScalars ℝ) (hlp i)
    have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) (h1.const_mul (Real.exp (-t / τ) : ℂ))
    refine h2.congr_deriv ?_
    simp only [ContinuousLinearMap.coe_restrictScalars', map_sub, map_smul, smul_eq_mul, Complex.reCLM_apply]
  -- time derivative
  have hlt : HasDerivAt (fun s : ℝ => ((s, bk φ s (cr x, cr p)) : ℝ × Z d)) ((1, 0) - (0, ∑ i, φ (p i) • eY i)) t := by
    have e : (((1:ℝ), (0 : Z d)) - (0, ∑ i, φ (p i) • eY i)) = (1, ((fun i => -φ (p i)), 0)) := by
      refine Prod.ext (by simp) (Prod.ext (funext fun j => ?_) ?_)
      · have h : (∑ i, φ (p i) • eY i : Z d).1 j = ∑ i, φ (p i) * (((Pi.single i (1:ℝ) : Fin d → ℝ) j : ℝ) : ℂ) := by
          rw [Prod.fst_sum, Finset.sum_apply]; rfl
        have h' : (∑ i, φ (p i) * (((Pi.single i (1:ℝ) : Fin d → ℝ) j : ℝ) : ℂ)) = φ (p j) := by
          rw [Finset.sum_eq_single j]
          · simp
          · intro b _ hb; simp [Pi.single_apply, hb.symm]
          · simp
        change (0:ℂ) - (∑ i, φ (p i) • eY i : Z d).1 j = -φ (p j)
        rw [h, h', zero_sub]
      · simp [eY, Prod.snd_sum, cr_zero]
    rw [e]
    refine (hasDerivAt_id t).prodMk (HasDerivAt.prodMk (hasDerivAt_pi.2 fun j => ?_) (hasDerivAt_const _ _))
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by simpa using (hasDerivAt_id t).ofReal_comp
    have h2 := (h1.mul_const (φ (p j))).const_sub (cr x j)
    simpa [cr] using h2
  have h1 := HasFDerivAt.comp_hasDerivAt (l := fun w => ∑' n, hs φ ψ W G n w) t hL hlt
  have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t ((hE t).mul h1)
  refine h2.congr_deriv ?_
  simp only [hpx, hpρ, hpp]
  simp only [fC, map_sub, hLt, hLL, map_sum, map_smul, smul_eq_mul, Complex.reCLM_apply, hW,
    Function.comp]
  have hb2 : (bk φ t ((cr x, cr p) : Z d)).2 = cr p := rfl
  simp only [hb2, cr]
  obtain ⟨s, hs'⟩ : ∃ s : ℝ, ∑' n, hs φ ψ W G n (t, bk φ t (cr x, cr p)) = s := ⟨_, im_zero_eq r0⟩
  have y1 : ∀ i, Lc (eY i) = ((Lc (eY i)).re : ℂ) := fun i => im_zero_eq (r1 i)
  have y2 : ∀ i, Lc (eP i) = ((Lc (eP i)).re : ℂ) := fun i => im_zero_eq (r2 i)
  have y3 : ∀ i, LR (eY i) = ((LR (eY i)).re : ℂ) := fun i => im_zero_eq (r3 i)
  have y4 : ∀ i, φ (p i) = ((φ (p i)).re : ℂ) := fun i => im_zero_eq (X.v.real _)
  have y5 : ∀ i, ψ (p i) = ((ψ (p i)).re : ℂ) := fun i => im_zero_eq (X.v.real' _)
  generalize hA1 : (fun i => (Lc (eY i)).re) = A1 at *
  generalize hA2 : (fun i => (Lc (eP i)).re) = A2 at *
  generalize hA3 : (fun i => (LR (eY i)).re) = A3 at *
  generalize hA4 : (fun i => (φ (p i)).re) = A4 at *
  generalize hA5 : (fun i => (ψ (p i)).re) = A5 at *
  have z1 : ∀ i, Lc (eY i) = (A1 i : ℂ) := fun i => by rw [← hA1]; exact y1 i
  have z2 : ∀ i, Lc (eP i) = (A2 i : ℂ) := fun i => by rw [← hA2]; exact y2 i
  have z3 : ∀ i, LR (eY i) = (A3 i : ℂ) := fun i => by rw [← hA3]; exact y3 i
  have z4 : ∀ i, φ (p i) = (A4 i : ℂ) := fun i => by rw [← hA4]; exact y4 i
  have z5 : ∀ i, ψ (p i) = (A5 i : ℂ) := fun i => by rw [← hA5]; exact y5 i
  change (_ : ℂ).re = _
  simp only [hs', z1, z2, z3, z4, z5]
  have e1 : ∑ i, A4 i * ((Real.exp (-t / τ) : ℂ) * (A1 i : ℂ)).re = Real.exp (-t / τ) * ∑ i, A4 i * A1 i := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.ofReal_mul, Complex.ofReal_re]; ring
  have e2 : ∑ i, ((Real.exp (-t / τ) : ℂ) * (A3 i : ℂ)).re * ((Real.exp (-t / τ) : ℂ) * ((A2 i : ℂ) - (t : ℂ) * (A5 i : ℂ) * (A1 i : ℂ))).re =
      Real.exp (-t / τ) * Real.exp (-t / τ) * ∑ i, A3 i * (A2 i - t * A5 i * A1 i) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : ((Real.exp (-t / τ) : ℂ) * ((A2 i : ℂ) - (t : ℂ) * (A5 i : ℂ) * (A1 i : ℂ))) = ((Real.exp (-t / τ) * (A2 i - t * A5 i * A1 i) : ℝ) : ℂ) := by push_cast; ring
    rw [h1, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re]; ring
  have e3 : ∑ i, (A3 i : ℂ) * ((A2 i : ℂ) - (t : ℂ) * (A5 i : ℂ) * (A1 i : ℂ)) = ((∑ i, A3 i * (A2 i - t * A5 i * A1 i) : ℝ) : ℂ) := by push_cast; rfl
  have e4 : ∑ i, (A4 i : ℂ) * (A1 i : ℂ) = ((∑ i, A4 i * A1 i : ℝ) : ℂ) := by push_cast; rfl
  have e5 : ((Real.exp (-t / τ) : ℂ) * (s : ℂ)).re = Real.exp (-t / τ) * s := by
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
  simp only [Complex.ofReal_re]
  rw [e1, e2, e3, e4, e5]
  have e6 : ∀ a b u v : ℝ, ((Real.exp (-t / τ) * (-1 / τ) : ℝ) : ℂ) * (s : ℂ) + (Real.exp (-t / τ) : ℂ) * (((U * Real.exp (-t / τ) : ℝ) : ℂ) * (a : ℂ) - (b : ℂ)) =
      ((Real.exp (-t / τ) * (-1 / τ) * s + Real.exp (-t / τ) * (U * Real.exp (-t / τ) * a - b) : ℝ) : ℂ) := fun a b _ _ => by push_cast; ring
  rw [e6 _ _ 0 0, Complex.ofReal_re]
  ring
lemma Ctx.fC_per (τ t : ℝ) (x p : Fin d → ℝ) (i : Fin d) :
    fC φ ψ W G τ t (cr x, cr (p + Pi.single i (1:ℝ))) = fC φ ψ W G τ t (cr x, cr p) := by
  have h1 : cr (p + Pi.single i (1:ℝ)) = cr p + Pi.single i (1:ℂ) := by
    funext j
    rcases eq_or_ne j i with rfl | h
    · simp [cr]
    · simp [cr, h]
  have h2 : bk φ t (cr x, cr p + Pi.single i (1:ℂ)) = ((bk φ t (cr x, cr p)).1, (bk φ t (cr x, cr p)).2 + Pi.single i 1) := by
    refine Prod.ext (funext fun j => ?_) rfl
    rcases eq_or_ne j i with rfl | h
    · simp [bk, X.v.per]
    · simp [bk, h]
  have h3 : ∀ n, hs φ ψ W G n (t, bk φ t (cr x, cr (p + Pi.single i (1:ℝ)))) = hs φ ψ W G n (t, bk φ t (cr x, cr p)) := by
    intro n
    rw [h1, h2]
    exact (X.sq.good n).per t _ _ i
  simp only [fC, h3]

lemma Ctx.fC_zero (τ : ℝ) (x p : Fin d → ℝ) : fC φ ψ W G τ 0 (cr x, cr p) = G (cr x, cr p) := by
  have hb : bk φ 0 (cr x, cr p) = (cr x, cr p) := by rw [bk_real X.v]; simp
  have h0 : ∀ n, n ≠ 0 → hs φ ψ W G n ((0:ℝ), ((cr x, cr p) : Z d)) = 0 := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [Nat.succ_eq_add_one, hs_succ]
    simp [Top']
  have h1 : hs φ ψ W G 0 ((0:ℝ), ((cr x, cr p) : Z d)) = G (cr x, cr p) := by rw [hs]
  unfold fC
  rw [hb, tsum_eq_single 0 h0, h1]
  simp

end fin

/-! ### uniqueness -/
lemma gi {g : ℂ → ℂ} {ρ M q Θ : ℝ} {k : ℕ} (hρ : 0 < ρ) (hk : 1 ≤ k) (hM : 0 < M) (hq : 0 < q) (hq1 : q ≤ 1)
    (hΘ : 1 ≤ Θ) (hd : ∀ ζ : ℂ, |ζ.im| ≤ ρ → DifferentiableAt ℂ g ζ) (hb : ∀ ζ : ℂ, |ζ.im| ≤ ρ → ‖g ζ‖ ≤ M)
    (hr : ∀ s : ℝ, ‖g s‖ ≤ Θ * (M * q ^ k)) : ‖deriv g 0‖ ≤ Θ * (M * q ^ (k - 1)) * k * (1 / ρ) := by
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have half : ∀ σ : ℝ, |σ| = 1 → ∀ ξ : ℂ, 0 ≤ ξ.re → ξ.re ≤ 1 / k →
      ‖g ((σ * ρ : ℝ) * Complex.I * ξ)‖ ≤ Θ * (M * q ^ (k - 1)) := by
    intro σ hσ ξ h0 h1
    have him : ∀ ξ : ℂ, (((σ * ρ : ℝ) : ℂ) * Complex.I * ξ).im = σ * ρ * ξ.re := fun ξ => by simp
    have him2 : ∀ ξ : ℂ, 0 ≤ ξ.re → ξ.re ≤ 1 → |(((σ * ρ : ℝ) : ℂ) * Complex.I * ξ).im| ≤ ρ := fun ξ h0 h1 => by
      rw [him, abs_mul, abs_mul, hσ, one_mul, abs_of_pos hρ, abs_of_nonneg h0]; nlinarith
    have hinv : (1:ℝ) / k ≤ 1 := by rw [div_le_one hk0]; exact hk1
    have hmap : ∀ ξ : ℂ, DifferentiableAt ℂ (fun ξ : ℂ => ((σ * ρ : ℝ) : ℂ) * Complex.I * ξ) ξ := fun ξ => by fun_prop
    have h3 := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁'
      (f := fun ξ : ℂ => g (((σ * ρ : ℝ) : ℂ) * Complex.I * ξ)) (z := ξ) (a := Θ * (M * q ^ k)) (b := M)
      (by exact ⟨h0, h1.trans hinv⟩)
      (by
        refine DifferentiableOn.diffContOnCl fun z hz => ?_
        have hz' : z ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1 := by
          have hcl : IsClosed (Complex.HadamardThreeLines.verticalClosedStrip 0 1) :=
            isClosed_Icc.preimage Complex.continuous_re
          refine (closure_minimal ?_ hcl) hz
          intro y hy; exact ⟨hy.1.le, hy.2.le⟩
        exact ((hd _ (him2 z hz'.1 hz'.2)).comp z (hmap z)).differentiableWithinAt)
      (by
        refine ⟨M, ?_⟩
        rintro _ ⟨z, hz, rfl⟩
        exact hb _ (him2 z hz.1 hz.2))
      (by
        intro z hz
        have hz0 : z.re = 0 := hz
        have e : ((σ * ρ : ℝ) : ℂ) * Complex.I * z = ((-(σ * ρ * z.im) : ℝ) : ℂ) := by
          apply Complex.ext <;> simp [hz0]
        simp only [e]; exact hr _)
      (by
        intro z hz
        have hz0 : z.re = 1 := hz
        exact hb _ (him2 z (by rw [hz0]; norm_num) hz0.le))
    refine h3.trans ?_
    have hqk : 0 < q ^ k := by positivity
    have hΘ0 : 0 < Θ := by linarith
    have hθ1 : 0 ≤ 1 - ξ.re := by linarith
    have e1 : (Θ * (M * q ^ k)) ^ (1 - ξ.re) * M ^ ξ.re = Θ ^ (1 - ξ.re) * (M * (q ^ k) ^ (1 - ξ.re)) := by
      rw [Real.mul_rpow hΘ0.le (by positivity), Real.mul_rpow hM.le hqk.le]
      have : M ^ (1 - ξ.re) * M ^ ξ.re = M := by
        rw [← Real.rpow_add hM]; simp
      calc _ = Θ ^ (1 - ξ.re) * ((M ^ (1 - ξ.re) * M ^ ξ.re) * (q ^ k) ^ (1 - ξ.re)) := by ring
        _ = _ := by rw [this]
    rw [e1]
    have h4 : Θ ^ (1 - ξ.re) ≤ Θ := by
      calc Θ ^ (1 - ξ.re) ≤ Θ ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le hΘ (by linarith)
        _ = Θ := Real.rpow_one _
    have h5 : (q ^ k) ^ (1 - ξ.re) ≤ q ^ (k - 1) := by
      rw [← Real.rpow_natCast q k, ← Real.rpow_mul hq.le, ← Real.rpow_natCast q (k - 1)]
      refine Real.rpow_le_rpow_of_exponent_ge hq hq1 ?_
      rw [Nat.cast_sub hk]
      have : (k:ℝ) * ξ.re ≤ 1 := by
        calc (k:ℝ) * ξ.re ≤ k * (1 / k) := by gcongr
          _ = 1 := by field_simp
      push_cast; nlinarith
    gcongr
  have hall : ∀ ζ : ℂ, |ζ.im| ≤ ρ / k → ‖g ζ‖ ≤ Θ * (M * q ^ (k - 1)) := by
    intro ζ hζ
    have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
    have hlt : |ζ.im| / ρ ≤ 1 / k := by rw [div_le_iff₀ hρ]; refine hζ.trans (le_of_eq ?_); ring
    rcases le_total 0 ζ.im with h | h
    · have := half 1 (by simp) (ζ / (ρ * Complex.I)) (by
        have : (ζ / (ρ * Complex.I)).re = ζ.im / ρ := by
          rw [show ζ / (ρ * Complex.I) = (-Complex.I * ζ) / (ρ : ℂ) by field_simp; rw [Complex.I_sq]; ring, Complex.div_ofReal_re]; simp
        rw [this]; positivity) (by
        have : (ζ / (ρ * Complex.I)).re = ζ.im / ρ := by
          rw [show ζ / (ρ * Complex.I) = (-Complex.I * ζ) / (ρ : ℂ) by field_simp; rw [Complex.I_sq]; ring, Complex.div_ofReal_re]; simp
        rw [this]; rwa [abs_of_nonneg h] at hlt)
      have e : (((1 * ρ : ℝ) : ℂ) * Complex.I * (ζ / (ρ * Complex.I))) = ζ := by
        push_cast; field_simp
      rwa [e] at this
    · have e0 : (ζ / (-(ρ * Complex.I))).re = -ζ.im / ρ := by
        rw [show ζ / (-(ρ * Complex.I)) = (Complex.I * ζ) / (ρ : ℂ) by field_simp; rw [Complex.I_sq]; ring, Complex.div_ofReal_re]; simp
      have := half (-1) (by simp) (ζ / (-(ρ * Complex.I))) (by
        rw [e0]; exact div_nonneg (by linarith) hρ.le) (by
        rw [e0]; rwa [abs_of_nonpos h] at hlt)
      have e : (((-1 * ρ : ℝ) : ℂ) * Complex.I * (ζ / (-(ρ * Complex.I)))) = ζ := by
        push_cast; field_simp
      rwa [e] at this
  have hρk : 0 < ρ / k := by positivity
  have hle : ρ / k ≤ ρ := div_le_self hρ.le hk1
  have h6 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := 0) (R := ρ / k) (C := Θ * (M * q ^ (k - 1))) (f := g) hρk
    (DifferentiableOn.diffContOnCl fun z hz => by
      rw [closure_ball _ hρk.ne'] at hz
      have hz2 : ‖z‖ ≤ ρ / k := by simpa using hz
      exact (hd z (((Complex.abs_im_le_norm z).trans hz2).trans hle)).differentiableWithinAt)
    (fun z hz => by
      have hz2 : ‖z‖ = ρ / k := by simpa using hz
      exact hall z ((Complex.abs_im_le_norm z).trans hz2.le))
  refine h6.trans (le_of_eq ?_)
  field_simp

open OMA.S_arxiv_1803_00379_c2

lemma strip_open (d : ℕ) (r : ℝ) :
    IsOpen {z : (Fin d → ℂ) × (Fin d → ℂ) | ∀ i, |(z.1 i).im| < r ∧ |(z.2 i).im| < r} := by
  have e : {z : (Fin d → ℂ) × (Fin d → ℂ) | ∀ i, |(z.1 i).im| < r ∧ |(z.2 i).im| < r} =
      ⋂ i, ({z | |(z.1 i).im| < r} ∩ {z | |(z.2 i).im| < r}) := by
    ext z; simp
  rw [e]
  refine isOpen_iInter_of_finite fun i => IsOpen.inter ?_ ?_
  · exact isOpen_lt (f := fun z : (Fin d → ℂ) × (Fin d → ℂ) => |(z.1 i).im|) (by fun_prop) continuous_const
  · exact isOpen_lt (f := fun z : (Fin d → ℂ) × (Fin d → ℂ) => |(z.2 i).im|) (by fun_prop) continuous_const

lemma AB_line {d : ℕ} {r M : ℝ} {h : Sp d → Sp d → ℝ} (hr : 0 < r) (hM : 0 < M) (hA : AnalyticBound r M h)
    {q Θ : ℝ} {k : ℕ} (hk : 1 ≤ k) (hq : 0 < q) (hq1 : q ≤ 1) (hΘ : 1 ≤ Θ)
    (hb : ∀ x p, |h x p| ≤ Θ * (M * q ^ k)) (x p v1 v2 : Fin d → ℝ) (h1 : ∀ i, |v1 i| ≤ 1) (h2 : ∀ i, |v2 i| ≤ 1) :
    ∃ D : ℝ, HasDerivAt (fun s : ℝ => h (x + s • v1) (p + s • v2)) D 0 ∧
      |D| ≤ Θ * (M * q ^ (k - 1)) * k * (2 / r) := by
  obtain ⟨G, hG1, hG2, hG3⟩ := hA
  have hopen := strip_open d r
  let l : ℂ → (Fin d → ℂ) × (Fin d → ℂ) := fun ζ => (fun i => x i + ζ * v1 i, fun i => p i + ζ * v2 i)
  have hl : Differentiable ℂ l := by
    refine Differentiable.prodMk (differentiable_pi.2 fun i => ?_) (differentiable_pi.2 fun i => ?_) <;> fun_prop
  have hlm : ∀ ζ : ℂ, |ζ.im| ≤ r / 2 → ∀ i, |((l ζ).1 i).im| < r ∧ |((l ζ).2 i).im| < r := by
    intro ζ hζ i
    have e1 : ((l ζ).1 i).im = ζ.im * v1 i := by simp [l]
    have e2 : ((l ζ).2 i).im = ζ.im * v2 i := by simp [l]
    rw [e1, e2, abs_mul, abs_mul]
    have := h1 i
    have := h2 i
    have := abs_nonneg ζ.im
    have := abs_nonneg (v1 i)
    have := abs_nonneg (v2 i)
    constructor <;> nlinarith
  have hreal : ∀ s : ℝ, G (l s) = (h (x + s • v1) (p + s • v2) : ℂ) := by
    intro s
    rw [← hG3]
    congr 1
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp [l]
  have hd : ∀ ζ : ℂ, |ζ.im| ≤ r / 2 → DifferentiableAt ℂ (fun ζ => G (l ζ)) ζ := fun ζ hζ =>
    (hG1.differentiableAt (hopen.mem_nhds (hlm ζ hζ))).comp ζ hl.differentiableAt
  have h3 := gi (g := fun ζ => G (l ζ)) (ρ := r / 2) (by positivity) hk hM hq hq1 hΘ hd
    (fun ζ hζ => hG2 _ (hlm ζ hζ)) (fun s => by
      rw [hreal, Complex.norm_real]; exact hb _ _)
  have h4 : HasDerivAt (fun s : ℝ => G (l s)) (deriv (fun ζ => G (l ζ)) 0) (0:ℝ) := by
    have := (hd (((0:ℝ)) : ℂ) (by simp; positivity)).hasDerivAt.comp_ofReal
    simpa using this
  simp only [hreal] at h4
  have h5 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) h4
  refine ⟨_, h5, ?_⟩
  refine (Complex.abs_re_le_norm _).trans (h3.trans (le_of_eq ?_))
  field_simp

lemma AB_diff {d : ℕ} {r M : ℝ} {h : Sp d → Sp d → ℝ} (hr : 0 < r) (hA : AnalyticBound r M h) :
    Differentiable ℝ (fun z : Sp d × Sp d => h z.1 z.2) := by
  obtain ⟨G, hG1, hG2, hG3⟩ := hA
  have hopen := strip_open d r
  intro z
  have h0 : Differentiable ℝ (fun r : ℝ => (r : ℂ)) := Complex.ofRealCLM.differentiable
  have h1 : Differentiable ℝ (fun z : Sp d × Sp d => ((fun i => (z.1 i : ℂ), fun i => (z.2 i : ℂ)) : (Fin d → ℂ) × (Fin d → ℂ))) :=
    Differentiable.prodMk (differentiable_pi.2 fun i => h0.comp (by fun_prop : Differentiable ℝ (fun z : Sp d × Sp d => z.1 i)))
      (differentiable_pi.2 fun i => h0.comp (by fun_prop : Differentiable ℝ (fun z : Sp d × Sp d => z.2 i)))
  have h2 : DifferentiableAt ℝ G ((fun i => (z.1 i : ℂ), fun i => (z.2 i : ℂ)) : (Fin d → ℂ) × (Fin d → ℂ)) :=
    (hG1.differentiableAt (hopen.mem_nhds (fun i => by simp [hr]))).restrictScalars ℝ
  have h3 := Complex.reCLM.differentiableAt.comp z (h2.comp z (h1 z))
  have e : (fun z : Sp d × Sp d => h z.1 z.2) = ⇑Complex.reCLM ∘ (G ∘ fun z : Sp d × Sp d => ((fun i => (z.1 i : ℂ), fun i => (z.2 i : ℂ)) : (Fin d → ℂ) × (Fin d → ℂ))) := by
    funext z; simp [hG3]
  rw [e]; exact h3

lemma single_abs {d : ℕ} (i j : Fin d) : |(Pi.single i (1:ℝ) : Fin d → ℝ) j| ≤ 1 := by
  rcases eq_or_ne j i with rfl | h
  · simp
  · simp [h]

lemma AB_partial {d : ℕ} {r M : ℝ} {h : Sp d → Sp d → ℝ} (hr : 0 < r) (hM : 0 < M) (hA : AnalyticBound r M h)
    {q Θ : ℝ} {k : ℕ} (hk : 1 ≤ k) (hq : 0 < q) (hq1 : q ≤ 1) (hΘ : 1 ≤ Θ)
    (hb : ∀ x p, |h x p| ≤ Θ * (M * q ^ k)) (x p : Fin d → ℝ) (i : Fin d) :
    |partialD i (fun y => h y p) x| ≤ Θ * (M * q ^ (k - 1)) * k * (2 / r) ∧
    |partialD i (h x) p| ≤ Θ * (M * q ^ (k - 1)) * k * (2 / r) := by
  have hd := AB_diff hr hA
  constructor
  · obtain ⟨D, h1, h2⟩ := AB_line hr hM hA hk hq hq1 hΘ hb x p (Pi.single i 1) 0 (single_abs i) (by simp)
    have : partialD i (fun y => h y p) x = D := by
      refine line_partial ?_ i (by simpa using h1)
      exact (hd (x, p)).comp x (by fun_prop : DifferentiableAt ℝ (fun y : Sp d => ((y, p) : Sp d × Sp d)) x)
    rw [this]; exact h2
  · obtain ⟨D, h1, h2⟩ := AB_line hr hM hA hk hq hq1 hΘ hb x p 0 (Pi.single i 1) (by simp) (single_abs i)
    have : partialD i (h x) p = D := by
      refine line_partial ?_ i (by simpa using h1)
      exact (hd (x, p)).comp p (by fun_prop : DifferentiableAt ℝ (fun y : Sp d => ((x, y) : Sp d × Sp d)) p)
    rw [this]; exact h2

lemma dens_der {d : ℕ} {h : Sp d → Sp d → ℝ} (hd : Differentiable ℝ (fun z : Sp d × Sp d => h z.1 z.2))
    (hρ : Differentiable ℝ (density h)) {E : ℝ} (i : Fin d)
    (hE : ∀ x p, |partialD i (fun y => h y p) x| ≤ E) (x : Sp d) : |partialD i (density h) x| ≤ E := by
  have hE0 : 0 ≤ E := (abs_nonneg _).trans (hE x 0)
  have hline : ∀ s : ℝ, HasDerivAt (fun s : ℝ => x + s • Pi.single i (1:ℝ)) (Pi.single i (1:ℝ)) s := fun s => by
    simpa using ((hasDerivAt_id s).smul_const (Pi.single i (1:ℝ))).const_add x
  have h1 : HasDerivAt (fun s : ℝ => density h (x + s • Pi.single i (1:ℝ))) (partialD i (density h) x) 0 :=
    HasFDerivAt.comp_hasDerivAt (l := density h) (0:ℝ) (by simpa using (hρ x).hasFDerivAt) (hline 0)
  refine h1.le_of_lip' hE0 (Filter.Eventually.of_forall fun s => ?_)
  have hint : ∀ x, IntegrableOn (fun p => h x p) (Set.Icc (0 : Sp d) 1) := fun x =>
    (hd.continuous.comp (by fun_prop : Continuous fun p : Sp d => ((x, p) : Sp d × Sp d))).continuousOn.integrableOn_compact isCompact_Icc
  have h3 : (volume : Measure (Fin d → ℝ)).real (Set.Icc (0 : Fin d → ℝ) 1) = 1 := by
    simp [Measure.real, Real.volume_Icc_pi]
  have h4 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Icc (0 : Fin d → ℝ) 1)
    (f := fun p => h (x + s • Pi.single i (1:ℝ)) p - h (x + (0:ℝ) • Pi.single i (1:ℝ)) p) (C := E * ‖s - 0‖) (by simp [Real.volume_Icc_pi])
    (fun p _ => by
      have h5 : ∀ s : ℝ, HasDerivAt (fun s : ℝ => h (x + s • Pi.single i (1:ℝ)) p)
          (partialD i (fun y => h y p) (x + s • Pi.single i (1:ℝ))) s := fun s => by
        have h6 : DifferentiableAt ℝ (fun y => h y p) (x + s • Pi.single i (1:ℝ)) := by
          have h7 := DifferentiableAt.comp (𝕜 := ℝ) (g := fun z : Sp d × Sp d => h z.1 z.2) (f := fun y : Sp d => ((y, p) : Sp d × Sp d))
            (x := x + s • Pi.single i (1:ℝ)) (hd (x + s • Pi.single i (1:ℝ), p)) (by fun_prop)
          exact h7
        exact HasFDerivAt.comp_hasDerivAt (l := fun y => h y p) s h6.hasFDerivAt (hline s)
      exact convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (fun s _ => (h5 s).hasDerivWithinAt)
        (fun s _ => hE _ _) (Set.mem_univ 0) (Set.mem_univ s))
  rw [h3, mul_one, integral_sub (hint _) (hint _)] at h4
  exact h4

lemma char_deriv {d : ℕ} {ε₀ U τ : ℝ} {F : Sp d → ℝ} {f₀ : Sp d → Sp d → ℝ} {f : ℝ → Sp d → Sp d → ℝ}
    (hf : IsGlobalSolution ε₀ U τ F f₀ f) (x p : Sp d) (t : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt (fun s => f s (x + (s - t) • fun i => partialD i (bandEnergy ε₀) p) p)
      ((F p - f s (x + (s - t) • fun i => partialD i (bandEnergy ε₀) p) p) / τ +
        U * ∑ i, partialD i (density (f s)) (x + (s - t) • fun i => partialD i (bandEnergy ε₀) p) *
          partialD i (f s (x + (s - t) • fun i => partialD i (bandEnergy ε₀) p)) p) (Set.Ici 0) s := by
  obtain ⟨-, h1, -, -, h2⟩ := hf
  set v : Sp d := fun i => partialD i (bandEnergy ε₀) p with hv
  set y := x + (s - t) • v with hy
  have hmem : ((s, y, p) : ℝ × Sp d × Sp d) ∈ Set.Ici (0:ℝ) ×ˢ (Set.univ : Set (Sp d × Sp d)) := ⟨hs, trivial⟩
  have hL := (h1.differentiableOn one_ne_zero _ hmem).hasFDerivWithinAt
  set L := fderivWithin ℝ (fun z : ℝ × Sp d × Sp d => f z.1 z.2.1 z.2.2) (Set.Ici 0 ×ˢ Set.univ) (s, y, p) with hLdef
  have h3 : HasDerivWithinAt (fun s => f s y p) (L (1, 0, 0)) (Set.Ici 0) s := by
    have hc : HasDerivWithinAt (fun s : ℝ => ((s, y, p) : ℝ × Sp d × Sp d)) (1, 0, 0) (Set.Ici 0) s :=
      ((hasDerivAt_id s).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_const _ _))).hasDerivWithinAt
    exact HasFDerivWithinAt.comp_hasDerivWithinAt (l := fun z : ℝ × Sp d × Sp d => f z.1 z.2.1 z.2.2) s hL hc (by intro s hs; exact ⟨hs, trivial⟩)
  have h4 : ∀ i, partialD i (fun y => f s y p) y = L (0, Pi.single i 1, 0) := fun i => by
    have hc : HasFDerivWithinAt (fun y : Sp d => ((s, y, p) : ℝ × Sp d × Sp d))
        ((0 : Sp d →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ (Sp d)).prod 0)) Set.univ y :=
      ((hasFDerivAt_const _ _).prodMk ((hasFDerivAt_id y).prodMk (hasFDerivAt_const _ _))).hasFDerivWithinAt
    have h5 := HasFDerivWithinAt.comp (g := fun z : ℝ × Sp d × Sp d => f z.1 z.2.1 z.2.2) y hL hc (by intro y _; exact ⟨hs, trivial⟩)
    rw [hasFDerivWithinAt_univ] at h5
    have h6 := h5.fderiv
    unfold partialD
    change fderiv ℝ ((fun z : ℝ × Sp d × Sp d => f z.1 z.2.1 z.2.2) ∘ fun y => (s, y, p)) y (Pi.single i 1) = _
    rw [h6]; rfl
  have h7 : HasDerivWithinAt (fun s => f s (x + (s - t) • v) p) (L (1, v, 0)) (Set.Ici 0) s := by
    have hc : HasDerivWithinAt (fun s : ℝ => ((s, x + (s - t) • v, p) : ℝ × Sp d × Sp d)) (1, v, 0) (Set.Ici 0) s := by
      refine ((hasDerivAt_id s).prodMk (HasDerivAt.prodMk ?_ (hasDerivAt_const _ _))).hasDerivWithinAt
      simpa using (((hasDerivAt_id s).sub_const t).smul_const v).const_add x
    exact HasFDerivWithinAt.comp_hasDerivWithinAt (l := fun z : ℝ × Sp d × Sp d => f z.1 z.2.1 z.2.2) s hL hc (by intro s hs; exact ⟨hs, trivial⟩)
  refine h7.congr_deriv ?_
  have h8 := h2 s hs y p
  rw [h3.derivWithin ((uniqueDiffOn_Ici 0) s hs)] at h8
  have h9 : L (1, v, 0) = L (1, 0, 0) + ∑ i, v i * L (0, Pi.single i 1, 0) := by
    have e : ((1, v, 0) : ℝ × Sp d × Sp d) = (1, 0, 0) + ∑ i, v i • ((0, Pi.single i 1, 0) : ℝ × Sp d × Sp d) := by
      refine Prod.ext (by simp [Prod.fst_sum]) (Prod.ext ?_ (by simp [Prod.snd_sum]))
      have h := pi_eq_sum_univ' v
      funext j
      simp only [Prod.snd_add, Prod.fst_add, Prod.snd_sum, Prod.fst_sum, Prod.smul_mk, Finset.sum_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply, zero_add]
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb; simp [Pi.single_apply, hb.symm]
      · simp
    rw [e, map_add, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul]
  rw [h9]
  simp only [← h4]
  linarith

lemma AB_sub {d : ℕ} {r M M' : ℝ} {h h' : Sp d → Sp d → ℝ} (hA : AnalyticBound r M h) (hA' : AnalyticBound r M' h') :
    AnalyticBound r (M + M') (fun x p => h x p - h' x p) := by
  obtain ⟨G, h1, h2, h3⟩ := hA
  obtain ⟨G', h1', h2', h3'⟩ := hA'
  refine ⟨fun z => G z - G' z, h1.sub h1', fun z hz => (norm_sub_le _ _).trans (add_le_add (h2 z hz) (h2' z hz)), fun x p => ?_⟩
  simp only [h3, h3']; push_cast; rfl

lemma AB_mono {d : ℕ} {r r' M M' : ℝ} {h : Sp d → Sp d → ℝ} (hA : AnalyticBound r M h) (hr : r' ≤ r) (hM : M ≤ M') :
    AnalyticBound r' M' h := by
  obtain ⟨G, h1, h2, h3⟩ := hA
  have hsub : ∀ z : (Fin d → ℂ) × (Fin d → ℂ), (∀ i, |(z.1 i).im| < r' ∧ |(z.2 i).im| < r') → ∀ i, |(z.1 i).im| < r ∧ |(z.2 i).im| < r :=
    fun z hz i => ⟨(hz i).1.trans_le hr, (hz i).2.trans_le hr⟩
  exact ⟨G, h1.mono hsub, fun z hz => (h2 z (hsub z hz)).trans hM, h3⟩

lemma AB_real {d : ℕ} {r M : ℝ} {h : Sp d → Sp d → ℝ} (hr : 0 < r) (hA : AnalyticBound r M h) (x p : Sp d) : |h x p| ≤ M := by
  obtain ⟨G, h1, h2, h3⟩ := hA
  have := h2 (fun i => (x i : ℂ), fun i => (p i : ℂ)) (fun i => by simp [hr])
  rwa [h3, Complex.norm_real] at this

lemma uniq {d : ℕ} {ε₀ U τ c0 : ℝ} (hU : 0 < U) (hτ : 0 < τ) {f₀ : Sp d → Sp d → ℝ} {f g : ℝ → Sp d → Sp d → ℝ}
    (hf : IsGlobalSolution ε₀ U τ (fun _ => c0) f₀ f) (hg : IsGlobalSolution ε₀ U τ (fun _ => c0) f₀ g)
    (hfa : LocallyUniformlyAnalytic (fun _ => c0) f) (hga : LocallyUniformlyAnalytic (fun _ => c0) g) :
    ∀ t, 0 ≤ t → g t = f t := by
  intro T hT
  obtain ⟨r1, M1, hr1, h1⟩ := hfa (T + 1) (by linarith)
  obtain ⟨r2, M2, hr2, h2⟩ := hga (T + 1) (by linarith)
  set r := min r1 r2 with hr
  have hr0 : 0 < r := lt_min hr1 hr2
  set M := |M1| + |M2| + 1 with hMd
  have hM : 0 < M := by positivity
  have A1 : ∀ t, 0 ≤ t → t ≤ T → AnalyticBound r M (fun x p => f t x p - c0) := fun t h0 hT' =>
    AB_mono (h1 t h0 (by linarith)) (min_le_left _ _) (by have := le_abs_self M1; have := abs_nonneg M2; linarith)
  have A2 : ∀ t, 0 ≤ t → t ≤ T → AnalyticBound r M (fun x p => g t x p - c0) := fun t h0 hT' =>
    AB_mono (h2 t h0 (by linarith)) (min_le_right _ _) (by have := le_abs_self M2; have := abs_nonneg M1; linarith)
  have A3 : ∀ t, 0 ≤ t → t ≤ T → AnalyticBound r M (fun x p => f t x p - g t x p) := fun t h0 hT' => by
    have h3 := AB_sub (AB_mono (h1 t h0 (by linarith)) (min_le_left r1 r2) (le_abs_self M1))
      (AB_mono (h2 t h0 (by linarith)) (min_le_right r1 r2) (le_abs_self M2))
    have h4 := AB_mono h3 le_rfl (by linarith : |M1| + |M2| ≤ M)
    have e : (fun x p => f t x p - c0 - (g t x p - c0)) = fun x p => f t x p - g t x p := by
      funext x p; ring
    rwa [e] at h4
  set A := U * (d * (8 * M / r ^ 2)) + 1 / τ with hA
  have hA0 : 0 < A := by positivity
  set C := 2 * A with hC
  have hC0 : 0 < C := by positivity
  -- one time step
  have step : ∀ t₀, 0 ≤ t₀ → t₀ ≤ T → (∀ x p, f t₀ x p = g t₀ x p) → ∀ t, t₀ ≤ t → t ≤ T → t ≤ t₀ + 1 / (4 * C) →
      ∀ x p, f t x p = g t x p := by
    intro t₀ ht0 ht0T hw0 t1 ht1 ht1T ht1C x1 p1
    set q : ℝ → ℝ := fun t => C * (t - t₀) + 1 / 4 with hq
    have hq0 : ∀ t, t₀ ≤ t → 1 / 4 ≤ q t := fun t ht => by
      have : 0 ≤ C * (t - t₀) := mul_nonneg hC0.le (by linarith)
      simp only [hq]; linarith
    have hq1 : ∀ t, t ≤ t₀ + 1 / (4 * C) → q t ≤ 1 / 2 := fun t ht => by
      have h3 : C * (t - t₀) ≤ C * (1 / (4 * C)) := by gcongr; linarith
      have h4 : C * (1 / (4 * C)) = 1 / 4 := by field_simp
      simp only [hq]; linarith
    have half : ∀ (k : ℕ), 1 ≤ k → ∀ Θ : ℝ, 1 ≤ Θ →
        (∀ t, t₀ ≤ t → t ≤ t1 → ∀ x p, |f t x p - g t x p| ≤ Θ * (M * q t ^ k)) →
        ∀ t, t₀ ≤ t → t ≤ t1 → ∀ x p, |f t x p - g t x p| ≤ Θ / 2 * (M * q t ^ k) := by
      intro k hk Θ hΘ hyp t ht ht' x p
      have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
      set v : Sp d := fun i => partialD i (bandEnergy ε₀) p with hv
      have hcf := fun s (hs : 0 ≤ s) => char_deriv hf x p t hs
      have hcg := fun s (hs : 0 ≤ s) => char_deriv hg x p t hs
      have hWd := fun s (hs : 0 ≤ s) => (hcf s hs).sub (hcg s hs)
      have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (a := t₀) (b := t)
        (f := fun s => f s (x + (s - t) • v) p - g s (x + (s - t) • v) p)
        (f' := fun s => ((c0 - f s (x + (s - t) • v) p) / τ + U * ∑ i, partialD i (density (f s)) (x + (s - t) • v) *
          partialD i (f s (x + (s - t) • v)) p) - ((c0 - g s (x + (s - t) • v) p) / τ + U * ∑ i, partialD i (density (g s)) (x + (s - t) • v) *
          partialD i (g s (x + (s - t) • v)) p))
        (B := fun s => Θ / 2 * (M * q s ^ k)) (B' := fun s => Θ / 2 * (M * (k * q s ^ (k - 1) * C)))
        (fun s hs => ((hWd s (ht0.trans hs.1)).continuousWithinAt).mono (fun y hy => ht0.trans hy.1))
        (fun s hs => (hWd s (ht0.trans hs.1)).mono (fun y hy => (ht0.trans hs.1).trans hy))
        (by
          have := hq0 t₀ le_rfl
          simp only [hw0, sub_self, norm_zero]; positivity)
        (by simp only [hq]; fun_prop)
        (fun s hs => by
          have h3 : HasDerivAt q C s := by
            exact ((((hasDerivAt_id s).sub_const t₀).const_mul C).add_const (1/4)).congr_deriv (by simp)
          exact (((h3.pow k).const_mul M).const_mul (Θ / 2)).hasDerivWithinAt)
        (fun s hs => by
          have hs0 : 0 ≤ s := ht0.trans hs.1
          have hsT : s ≤ T := by linarith [hs.2]
          have hst1 : s ≤ t1 := by linarith [hs.2]
          set y := x + (s - t) • v with hy
          have q0 : 0 < q s := by linarith [hq0 s hs.1]
          have q1 : q s ≤ 1 := by linarith [hq1 s (by linarith)]
          set E := Θ * (M * q s ^ (k - 1)) * k * (2 / r) with hE
          set Q := 2 * M / r with hQ
          have hQ0 : 0 ≤ Q := by positivity
          have hE0 : 0 ≤ E := by positivity
          have hh := fun x p => hyp s hs.1 hst1 x p
          have bw := fun x p i => AB_partial hr0 hM (A3 s hs0 hsT) hk q0 q1 hΘ hh x p i
          have crude : ∀ {h : Sp d → Sp d → ℝ}, AnalyticBound r M h → ∀ x p i, |partialD i (fun y => h y p) x| ≤ Q ∧ |partialD i (h x) p| ≤ Q := by
            intro h hA x p i
            have := AB_partial hr0 hM hA (k := 1) (q := 1) (Θ := 1) le_rfl one_pos le_rfl le_rfl
              (fun x p => by simpa using AB_real hr0 hA x p) x p i
            have e : (1:ℝ) * (M * 1 ^ (1 - 1)) * (1:ℕ) * (2 / r) = Q := by simp [hQ]; ring
            rwa [e] at this
          have cf := crude (A1 s hs0 hsT)
          have cg := crude (A2 s hs0 hsT)
          have df := AB_diff hr0 (A1 s hs0 hsT)
          have dg := AB_diff hr0 (A2 s hs0 hsT)
          have dw := AB_diff hr0 (A3 s hs0 hsT)
          have df' : Differentiable ℝ (fun z : Sp d × Sp d => f s z.1 z.2) := by simpa using df.add_const c0
          have dg' : Differentiable ℝ (fun z : Sp d × Sp d => g s z.1 z.2) := by simpa using dg.add_const c0
          have rf := hf.2.2.2.1 s hs0
          have rg := hg.2.2.2.1 s hs0
          have hintf : ∀ x, IntegrableOn (fun p => f s x p) (Set.Icc (0 : Sp d) 1) := fun x =>
            (df'.continuous.comp (by fun_prop : Continuous fun p : Sp d => ((x, p) : Sp d × Sp d))).continuousOn.integrableOn_compact isCompact_Icc
          have hintg : ∀ x, IntegrableOn (fun p => g s x p) (Set.Icc (0 : Sp d) 1) := fun x =>
            (dg'.continuous.comp (by fun_prop : Continuous fun p : Sp d => ((x, p) : Sp d × Sp d))).continuousOn.integrableOn_compact isCompact_Icc
          have ew : density (fun x p => f s x p - g s x p) = density (f s) - density (g s) := by
            funext x; exact integral_sub (hintf x) (hintg x)
          have b1 : ∀ i, |partialD i (density (f s)) y - partialD i (density (g s)) y| ≤ E := fun i => by
            have h5 := dens_der dw (by rw [ew]; exact rf.sub rg) i (fun x p => (bw x p i).1) y
            have h6 : partialD i (density (fun x p => f s x p - g s x p)) y = partialD i (density (f s)) y - partialD i (density (g s)) y := by
              rw [ew]; unfold partialD; rw [fderiv_sub (rf y) (rg y)]; rfl
            rwa [h6] at h5
          have b2 : ∀ i, |partialD i (density (g s)) y| ≤ Q := fun i => by
            refine dens_der dg' rg i (fun x p => ?_) y
            have h5 := (cg x p i).1
            unfold partialD at h5 ⊢
            rwa [fderiv_sub_const] at h5
          have b3 : ∀ i, |partialD i (f s y) p| ≤ Q := fun i => by
            have h5 := (cf y p i).2
            unfold partialD at h5 ⊢
            have e : (fun p => f s y p - c0) = fun p => (f s y) p - c0 := rfl
            rw [fderiv_sub_const] at h5
            exact h5
          have b4 : ∀ i, |partialD i (f s y) p - partialD i (g s y) p| ≤ E := fun i => by
            have h5 := (bw y p i).2
            have e1 : DifferentiableAt ℝ (f s y) p := (df' (y, p)).comp p (by fun_prop : DifferentiableAt ℝ (fun q : Sp d => ((y, q) : Sp d × Sp d)) p)
            have e2 : DifferentiableAt ℝ (g s y) p := (dg' (y, p)).comp p (by fun_prop : DifferentiableAt ℝ (fun q : Sp d => ((y, q) : Sp d × Sp d)) p)
            have h6 : partialD i (fun q => f s y q - g s y q) p = partialD i (f s y) p - partialD i (g s y) p := by
              unfold partialD; rw [fderiv_fun_sub e1 e2]; rfl
            rwa [h6] at h5
          have hsum : |∑ i, partialD i (density (f s)) y * partialD i (f s y) p - ∑ i, partialD i (density (g s)) y * partialD i (g s y) p| ≤ d * (2 * (E * Q)) := by
            rw [← Finset.sum_sub_distrib]
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            have : ∀ i ∈ Finset.univ, |partialD i (density (f s)) y * partialD i (f s y) p - partialD i (density (g s)) y * partialD i (g s y) p| ≤ 2 * (E * Q) := fun i _ => by
              have e : partialD i (density (f s)) y * partialD i (f s y) p - partialD i (density (g s)) y * partialD i (g s y) p =
                (partialD i (density (f s)) y - partialD i (density (g s)) y) * partialD i (f s y) p +
                partialD i (density (g s)) y * (partialD i (f s y) p - partialD i (g s y) p) := by ring
              rw [e]
              refine (abs_add_le _ _).trans ?_
              rw [abs_mul, abs_mul]
              have h7 := mul_le_mul (b1 i) (b3 i) (abs_nonneg _) hE0
              have h8 := mul_le_mul (b2 i) (b4 i) (abs_nonneg _) hQ0
              linarith
            refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
            simp
          have hw := hh y p
          have hqk : q s ^ k ≤ k * q s ^ (k - 1) := by
            have h9 : q s ^ k ≤ q s ^ (k - 1) := pow_le_pow_of_le_one q0.le q1 (Nat.sub_le _ _)
            have h10 : 0 ≤ q s ^ (k - 1) := by positivity
            nlinarith
          have hw2 : |f s y p - g s y p| ≤ Θ * (M * (k * q s ^ (k - 1))) := hw.trans (by gcongr)
          have e0 : ((c0 - f s y p) / τ + U * ∑ i, partialD i (density (f s)) y * partialD i (f s y) p) -
              ((c0 - g s y p) / τ + U * ∑ i, partialD i (density (g s)) y * partialD i (g s y) p) =
              -((f s y p - g s y p) * (1 / τ)) + U * (∑ i, partialD i (density (f s)) y * partialD i (f s y) p - ∑ i, partialD i (density (g s)) y * partialD i (g s y) p) := by ring
          rw [e0, Real.norm_eq_abs]
          refine (abs_add_le _ _).trans ?_
          rw [abs_neg, abs_mul, abs_mul, abs_of_pos hU, abs_of_pos (by positivity : 0 < 1 / τ)]
          calc _ ≤ Θ * (M * (k * q s ^ (k - 1))) * (1 / τ) + U * (d * (2 * (E * Q))) := by gcongr
            _ = Θ / 2 * (M * (k * q s ^ (k - 1) * C)) := by
              rw [hE, hQ, hC, hA]; field_simp; ring)
      have h3 := key ⟨ht, le_rfl⟩
      simpa using h3
    have allk : ∀ k : ℕ, 1 ≤ k → |f t1 x1 p1 - g t1 x1 p1| ≤ M * (1 / 2) ^ k := by
      intro k hk
      have hdesc : ∀ n : ℕ, (∀ t, t₀ ≤ t → t ≤ t1 → ∀ x p, |f t x p - g t x p| ≤ 2 ^ n * (M * q t ^ k)) →
          ∀ t, t₀ ≤ t → t ≤ t1 → ∀ x p, |f t x p - g t x p| ≤ 1 * (M * q t ^ k) := by
        intro n
        induction n with
        | zero => intro h; simpa using h
        | succ n ih =>
          intro h
          refine ih ?_
          have := half k hk (2 ^ (n + 1)) (one_le_pow₀ (by norm_num)) h
          have e : (2:ℝ) ^ (n + 1) / 2 = 2 ^ n := by rw [pow_succ]; ring
          rwa [e] at this
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (4 ^ k : ℝ) (by norm_num : (1:ℝ) < 2)
      have h3 := hdesc n (fun t ht ht' x p => by
        have h4 := AB_real hr0 (A3 t (ht0.trans ht) (ht'.trans ht1T)) x p
        refine h4.trans ?_
        have h5 : (1 / 4 : ℝ) ^ k ≤ q t ^ k := by gcongr; exact hq0 t ht
        have h6 : (1:ℝ) ≤ 2 ^ n * (1 / 4) ^ k := by
          calc (1:ℝ) = 4 ^ k * (1 / 4) ^ k := by rw [← mul_pow]; norm_num
            _ ≤ _ := by gcongr
        calc M = 1 * M := (one_mul M).symm
          _ ≤ (2 ^ n * (1 / 4) ^ k) * M := by gcongr
          _ = 2 ^ n * (M * (1 / 4) ^ k) := by ring
          _ ≤ _ := by gcongr) t1 ht1 le_rfl x1 p1
      rw [one_mul] at h3
      refine h3.trans ?_
      have := hq0 t1 ht1
      have := hq1 t1 ht1C
      gcongr
    have hlim : Tendsto (fun k : ℕ => M * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul M
    have h3 : |f t1 x1 p1 - g t1 x1 p1| ≤ 0 :=
      ge_of_tendsto hlim (Filter.eventually_atTop.2 ⟨1, fun k hk => allk k hk⟩)
    exact sub_eq_zero.1 (abs_nonpos_iff.1 h3)
  have all : ∀ n : ℕ, ∀ t, 0 ≤ t → t ≤ T → t ≤ n * (1 / (4 * C)) → ∀ x p, f t x p = g t x p := by
    intro n
    induction n with
    | zero =>
      intro t h0 _ h3 x p
      have : t = 0 := le_antisymm (by simpa using h3) h0
      rw [this, hf.1, hg.1]
    | succ n ih =>
      intro t h0 hT' h3 x p
      by_cases h4 : t ≤ n * (1 / (4 * C))
      · exact ih t h0 hT' h4 x p
      · push Not at h4
        have h5 : 0 ≤ (n:ℝ) * (1 / (4 * C)) := by positivity
        refine step (n * (1 / (4 * C))) h5 (by linarith) (ih _ h5 (by linarith) le_rfl) t h4.le hT' ?_ x p
        push_cast at h3; linarith
  obtain ⟨n, hn⟩ := exists_nat_ge (T / (1 / (4 * C)))
  have h3 : T ≤ n * (1 / (4 * C)) := by rwa [div_le_iff₀ (by positivity)] at hn
  funext x p
  exact (all n T hT le_rfl h3 x p).symm

/-! ### constants and data -/
lemma cos_le (z : ℂ) : ‖Complex.cos z‖ ≤ Real.exp |z.im| := by
  have h1 : ‖Complex.exp (z * Complex.I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp]; apply Real.exp_le_exp.2; simp; exact neg_le_abs _
  have h2 : ‖Complex.exp (-z * Complex.I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp]; apply Real.exp_le_exp.2; simp; exact le_abs_self _
  have h3 := norm_add_le (Complex.exp (z * Complex.I)) (Complex.exp (-z * Complex.I))
  rw [Complex.cos, norm_div, Complex.norm_ofNat]
  linarith

noncomputable def φm (ε₀ : ℝ) (w : ℂ) : ℂ := ((4 * Real.pi * ε₀ : ℝ) : ℂ) * Complex.sin ((2 * Real.pi : ℝ) * w)
noncomputable def ψm (ε₀ : ℝ) (w : ℂ) : ℂ := ((8 * Real.pi ^ 2 * ε₀ : ℝ) : ℂ) * Complex.cos ((2 * Real.pi : ℝ) * w)

lemma φm_real (ε₀ x : ℝ) : φm ε₀ x = ((4 * Real.pi * ε₀ * Real.sin (2 * Real.pi * x) : ℝ) : ℂ) := by
  unfold φm; push_cast; ring_nf

lemma vel_main (ε₀ : ℝ) : Vel (max 1 (|8 * Real.pi ^ 2 * ε₀| * Real.exp (2 * Real.pi))) (φm ε₀) (ψm ε₀) where
  one_le := le_max_left _ _
  smooth := contDiff_const.mul (Complex.contDiff_sin.comp (contDiff_const.mul contDiff_id))
  real := fun x => by rw [φm_real]; exact Complex.ofReal_im _
  per := fun w => by
    unfold φm
    have : ((2 * Real.pi : ℝ) : ℂ) * (w + 1) = ((2 * Real.pi : ℝ) : ℂ) * w + 2 * Real.pi := by push_cast; ring
    rw [this, Complex.sin_add_two_pi]
  smooth' := contDiff_const.mul (Complex.contDiff_cos.comp (contDiff_const.mul contDiff_id))
  real' := fun x => by
    have : ψm ε₀ x = ((8 * Real.pi ^ 2 * ε₀ * Real.cos (2 * Real.pi * x) : ℝ) : ℂ) := by
      unfold ψm; push_cast; ring_nf
    rw [this]; exact Complex.ofReal_im _
  per' := fun w => by
    unfold ψm
    have : ((2 * Real.pi : ℝ) : ℂ) * (w + 1) = ((2 * Real.pi : ℝ) : ℂ) * w + 2 * Real.pi := by push_cast; ring
    rw [this, Complex.cos_add_two_pi]
  deriv := fun w => by
    have h1 : HasDerivAt (fun w : ℂ => ((2 * Real.pi : ℝ) : ℂ) * w) ((2 * Real.pi : ℝ) : ℂ) w := by
      simpa using (hasDerivAt_id w).const_mul ((2 * Real.pi : ℝ) : ℂ)
    have h2 := (((Complex.hasDerivAt_sin _).comp w h1).const_mul ((4 * Real.pi * ε₀ : ℝ) : ℂ))
    refine h2.congr_deriv ?_
    unfold ψm; push_cast; ring
  bd := fun w hw => by
    refine le_trans ?_ (le_max_right _ _)
    unfold ψm
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    gcongr
    refine (cos_le _).trans (Real.exp_le_exp.2 ?_)
    have : (((2 * Real.pi : ℝ) : ℂ) * w).im = 2 * Real.pi * w.im := by simp
    rw [this, abs_mul, abs_of_pos Real.two_pi_pos]
    nlinarith [Real.two_pi_pos]

lemma tm_main (d : ℕ) {K U τ : ℝ} (hK : 1 ≤ K) (hU : 0 < U) (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    Tm d K τ (fun s => U * Real.exp (-s / τ))
      (fun s => 512 * d * K * U * 72 * (2 * τ) * (1 - Real.exp (-s / (2 * τ))))
      (fun s => 512 * d * K * U * 72 * Real.exp (-s / (2 * τ))) where
  pos := hτ
  smooth := contDiff_const.mul (Real.contDiff_exp.comp (by fun_prop))
  deriv := fun s => by
    have h1 : HasDerivAt (fun s : ℝ => Real.exp (-s / (2 * τ))) (Real.exp (-s / (2 * τ)) * (-1 / (2 * τ))) s :=
      ((hasDerivAt_id s).neg.div_const (2 * τ)).exp
    refine ((h1.const_sub 1).const_mul (512 * d * K * U * 72 * (2 * τ))).congr_deriv ?_
    field_simp
  cont := by fun_prop
  zero := by simp
  nonneg := fun s hs => by
    have : Real.exp (-s / (2 * τ)) ≤ 1 := Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
    have h2 : 0 ≤ 1 - Real.exp (-s / (2 * τ)) := by linarith
    positivity
  dom := fun s hs => by
    set u := |s| / (2 * τ) with hu
    have hu0 : 0 ≤ u := by positivity
    have hs1 : |s| = 2 * τ * u := by rw [hu]; field_simp
    have e1 : Real.exp (-s / τ) ≤ 8 * Real.exp (-2 * u) := by
      have h1 : -s / τ ≤ 2 + -2 * u := by
        rw [div_le_iff₀ hτ]
        rcases le_total 0 s with h | h
        · rw [abs_of_nonneg h] at hs1
          nlinarith
        · rw [abs_of_nonpos h] at hs1
          nlinarith
      have h2 : Real.exp 2 ≤ 8 := by
        have h3 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        have := Real.exp_one_lt_d9
        have h0 := Real.exp_pos 1
        rw [h3]; nlinarith
      calc _ ≤ Real.exp (2 + -2 * u) := Real.exp_le_exp.2 h1
        _ = Real.exp 2 * Real.exp (-2 * u) := Real.exp_add _ _
        _ ≤ _ := by gcongr
    have e2 : 1 + s ^ 2 ≤ 9 * Real.exp u := by
      have h1 := Real.quadratic_le_exp_of_nonneg hu0
      have h2 : s ^ 2 ≤ 4 * u ^ 2 := by
        rw [← sq_abs, hs1]
        have : τ ^ 2 ≤ 1 := by nlinarith
        nlinarith [sq_nonneg u]
      nlinarith
    have e3 : Real.exp (-2 * u) * Real.exp u = Real.exp (-|s| / (2 * τ)) := by
      rw [← Real.exp_add]; congr 1; rw [hu]; ring
    have h4 : 0 < Real.exp (-s / τ) := Real.exp_pos _
    have h5 : Real.exp (-s / τ) * (1 + s ^ 2) ≤ (8 * Real.exp (-2 * u)) * (9 * Real.exp u) := by gcongr
    have h6 : (8 * Real.exp (-2 * u)) * (9 * Real.exp u) = 72 * Real.exp (-|s| / (2 * τ)) := by rw [← e3]; ring
    rw [h6] at h5
    rw [abs_of_pos (by positivity)]
    calc U * Real.exp (-s / τ) * (512 * d * (K * (1 + s ^ 2))) = 512 * d * K * U * (Real.exp (-s / τ) * (1 + s ^ 2)) := by ring
      _ ≤ 512 * d * K * U * (72 * Real.exp (-|s| / (2 * τ))) := by gcongr
      _ = _ := by ring

open OMA.S_arxiv_1803_00379_c2

lemma norm_data {d : ℕ} {h : Sp d → Sp d → ℝ} {ν ε a : ℝ} (ha : 0 < a) (haν : a ≤ ν) (hε : 0 < ε)
    (hh : ContDiff ℝ ∞ (fun z : Sp d × Sp d => h z.1 z.2))
    (H : analyticNorm ν h ≤ ENNReal.ofReal ε) :
    ∃ B : ℕ → ℝ, (∀ n, 0 ≤ B n) ∧
      (∀ n x, ‖iteratedFDeriv ℝ n (fun z : Sp d × Sp d => ((h z.1 z.2 : ℝ) : ℂ)) x‖ ≤ B n) ∧
      (Summable fun n => a ^ n / (n.factorial : ℝ) * B n) ∧ ∑' n, a ^ n / (n.factorial : ℝ) * B n ≤ ε := by
  have hν : 0 < ν := ha.trans_le haν
  set c : ℕ → ENNReal := fun n => ⨆ z : Sp d × Sp d, ‖iteratedFDeriv ℝ n (fun w : Sp d × Sp d => h w.1 w.2) z‖ₑ with hc
  have hw : ∀ n : ℕ, 0 < ν ^ n / (n.factorial : ℝ) := fun n => by positivity
  have hterm : ∀ n, ENNReal.ofReal (ν ^ n / (n.factorial : ℝ)) * c n ≤ ENNReal.ofReal ε := fun n =>
    (ENNReal.le_tsum n).trans H
  have hct : ∀ n, c n ≠ ⊤ := by
    intro n hn
    have h1 := hterm n
    rw [hn, ENNReal.mul_top (by simpa using hw n)] at h1
    exact absurd h1 (by simp)
  have hB0 : ∀ n, 0 ≤ (c n).toReal := fun n => ENNReal.toReal_nonneg
  have hfin : ∀ s : Finset ℕ, ∑ n ∈ s, a ^ n / (n.factorial : ℝ) * (c n).toReal ≤ ε := by
    intro s
    have h1 : ∑ n ∈ s, a ^ n / (n.factorial : ℝ) * (c n).toReal ≤ ∑ n ∈ s, ν ^ n / (n.factorial : ℝ) * (c n).toReal :=
      Finset.sum_le_sum fun n _ => by have := hB0 n; gcongr
    refine h1.trans ?_
    rw [← ENNReal.ofReal_le_ofReal_iff hε.le, ENNReal.ofReal_sum_of_nonneg fun n _ => mul_nonneg (hw n).le (hB0 n)]
    refine le_trans ?_ H
    refine le_trans (Finset.sum_le_sum fun n _ => ?_) (ENNReal.sum_le_tsum s)
    rw [ENNReal.ofReal_mul (hw n).le, ENNReal.ofReal_toReal (hct n)]
  have hnn : ∀ n, 0 ≤ a ^ n / (n.factorial : ℝ) * (c n).toReal := fun n => by have := hB0 n; positivity
  have hsum := summable_of_sum_le hnn hfin
  refine ⟨fun n => (c n).toReal, hB0, fun n x => ?_, hsum, hsum.tsum_le_of_sum_le hfin⟩
  have h1 := LinearIsometry.norm_iteratedFDeriv_comp_left (𝕜 := ℝ) (i := n) (n := ∞) (x := x) Complex.ofRealLI hh.contDiffAt (by exact_mod_cast le_top)
  have h2 : ‖iteratedFDeriv ℝ n (fun w : Sp d × Sp d => h w.1 w.2) x‖ₑ ≤ c n :=
    le_iSup (fun z : Sp d × Sp d => ‖iteratedFDeriv ℝ n (fun w : Sp d × Sp d => h w.1 w.2) z‖ₑ) x
  have h3 := ENNReal.toReal_mono (hct n) h2
  rw [toReal_enorm] at h3
  exact (le_of_eq h1).trans h3

lemma partial_energy {d : ℕ} (ε₀ : ℝ) (p : Sp d) (i : Fin d) : partialD i (bandEnergy ε₀) p = (φm ε₀ (p i)).re := by
  rw [φm_real, Complex.ofReal_re]
  have hd : DifferentiableAt ℝ (bandEnergy (d := d) ε₀) p := by unfold bandEnergy; fun_prop
  refine line_partial hd i ?_
  have h1 : ∀ j, HasDerivAt (fun s : ℝ => Real.cos (2 * Real.pi * (p + s • (Pi.single i (1:ℝ) : Fin d → ℝ)) j))
      (-Real.sin (2 * Real.pi * p j) * (2 * Real.pi * (Pi.single i (1:ℝ) : Fin d → ℝ) j)) 0 := fun j => by
    have h2 : HasDerivAt (fun s : ℝ => 2 * Real.pi * (p + s • (Pi.single i (1:ℝ) : Fin d → ℝ)) j)
        (2 * Real.pi * (Pi.single i (1:ℝ) : Fin d → ℝ) j) 0 := by
      have := (((hasDerivAt_id (0:ℝ)).mul_const ((Pi.single i (1:ℝ) : Fin d → ℝ) j)).const_add (p j)).const_mul (2 * Real.pi)
      simpa using this
    have := h2.cos
    simpa using this
  have h3 := (HasDerivAt.fun_sum (u := Finset.univ) fun j _ => h1 j).const_mul (-2 * ε₀)
  refine h3.congr_deriv ?_
  rw [Finset.sum_eq_single i]
  · simp; ring
  · intro b _ hb; simp [hb]
  · simp

lemma partial_const_add {d : ℕ} (c : ℝ) (h : Sp d → ℝ) (x : Sp d) (i : Fin d) :
    partialD i (fun y => c + h y) x = fderiv ℝ h x (Pi.single i 1) := by
  unfold partialD; rw [fderiv_const_add]

lemma sol_of_ctx {d : ℕ} {K a P t₁ D : ℝ} {ε₀ : ℝ} {W θ θ' : ℝ → ℝ} {G : Z d → ℂ}
    (X : Ctx d K a P t₁ D (φm ε₀) (ψm ε₀) W θ θ' G) {τ U c0 : ℝ} (hW : ∀ t, W t = U * Real.exp (-t / τ))
    {f₀ : Sp d → Sp d → ℝ} (hG : ∀ x p : Sp d, G (cr x, cr p) = ((f₀ x p - c0 : ℝ) : ℂ))
    {f : ℝ → Sp d → Sp d → ℝ} (hf : ∀ t x p, f t x p = c0 + (fC (φm ε₀) (ψm ε₀) W G τ t (cr x, cr p)).re) :
    IsGlobalSolution ε₀ U τ (fun _ => c0) f₀ f := by
  have hf1 : f = fun t x p => c0 + (fC (φm ε₀) (ψm ε₀) W G τ t (cr x, cr p)).re := by
    funext t x p; exact hf t x p
  have hpos := X.T.pos
  have hdens : ∀ t, 0 ≤ t → density (f t) = fun x => c0 + ∫ q in Set.Icc (0 : Fin d → ℝ) 1, (fC (φm ε₀) (ψm ε₀) W G τ t (cr x, cr q)).re := by
    intro t ht
    funext x
    have h3 : (volume : Measure (Fin d → ℝ)).real (Set.Icc (0 : Fin d → ℝ) 1) = 1 := by
      simp [Measure.real, Real.volume_Icc_pi]
    have hc : Continuous fun q : Fin d → ℝ => (fC (φm ε₀) (ψm ε₀) W G τ t (cr x, cr q)).re :=
      (X.f_contDiff τ).continuousOn.comp_continuous (by fun_prop : Continuous fun q : Fin d → ℝ => ((t, x, q) : ℝ × (Fin d → ℝ) × (Fin d → ℝ)))
        (fun q => ⟨(by linarith : -t₁ < t), trivial⟩)
    unfold density
    simp only [hf]
    rw [integral_add (continuous_const.continuousOn.integrableOn_compact isCompact_Icc) (hc.continuousOn.integrableOn_compact isCompact_Icc),
      setIntegral_const, h3, one_smul]
  refine ⟨fun x p => ?_, ?_, fun t ht x p i => ?_, fun t ht => ?_, fun t ht x p => ?_⟩
  · rw [hf, X.fC_zero, hG, Complex.ofReal_re]; ring
  · have h1 : ContDiffOn ℝ 1 (fun z : ℝ × Sp d × Sp d => c0 + (fC (φm ε₀) (ψm ε₀) W G τ z.1 (cr z.2.1, cr z.2.2)).re) (Set.Ioi (-t₁) ×ˢ Set.univ) :=
      contDiffOn_const.add (X.f_contDiff τ)
    rw [hf1]
    exact h1.mono (Set.prod_mono (fun t ht => lt_of_lt_of_le (by linarith : -t₁ < 0) ht) le_rfl)
  · rw [hf, hf, X.fC_per]
  · rw [hdens t ht]
    exact (X.main_eq hW ht 0 0).1.const_add c0
  · have h1 := (X.main_eq hW ht x p).2
    have h2 := ((h1.const_add c0).hasDerivWithinAt (s := Set.Ici 0)).derivWithin (uniqueDiffOn_Ici 0 t ht)
    have h3 : ∀ i, partialD i (fun y => f t y p) x = fderiv ℝ (fun y : Fin d → ℝ => (fC (φm ε₀) (ψm ε₀) W G τ t (cr y, cr p)).re) x (Pi.single i 1) := fun i => by
      rw [hf1]; exact partial_const_add c0 _ x i
    have h4 : ∀ i, partialD i (density (f t)) x = fderiv ℝ (fun x : Fin d → ℝ => ∫ q in Set.Icc (0 : Fin d → ℝ) 1, (fC (φm ε₀) (ψm ε₀) W G τ t (cr x, cr q)).re) x (Pi.single i 1) := fun i => by
      rw [hdens t ht]; exact partial_const_add c0 _ x i
    have h5 : ∀ i, partialD i (f t x) p = fderiv ℝ (fun q : Fin d → ℝ => (fC (φm ε₀) (ψm ε₀) W G τ t (cr x, cr q)).re) p (Pi.single i 1) := fun i => by
      rw [hf1]; exact partial_const_add c0 _ p i
    have h6 : (fun s => f s x p) = fun s => c0 + (fC (φm ε₀) (ψm ε₀) W G τ s (cr x, cr p)).re := by
      funext s; exact hf s x p
    rw [h6, h2]
    simp only [h3, h4, h5, partial_energy]
    rw [hf t x p]
    ring

set_option maxHeartbeats 1000000 in
theorem main_proof : ∀ (d : ℕ) (ε₀ U η l₀ : ℝ), 0 < U → 0 ≤ η → ∀ ν ε : ℝ, 0 < ν → 0 < ε →
    ∃ τ₀ C c : ℝ, 0 < τ₀ ∧ 0 < c ∧
    ∀ f₀ : Sp d → Sp d → ℝ,
      ContDiff ℝ ∞ (fun z : Sp d × Sp d => f₀ z.1 z.2) → PeriodicMom f₀ →
      analyticNorm ν (fun x p => f₀ x p - fermiDirac η ε₀ l₀ 0 p) ≤ ENNReal.ofReal ε →
      ∀ τ : ℝ, 0 < τ → τ < τ₀ →
      ∃ f : ℝ → Sp d → Sp d → ℝ,
        IsGlobalSolution ε₀ U τ (fermiDirac η ε₀ l₀ 0) f₀ f ∧
        LocallyUniformlyAnalytic (fermiDirac η ε₀ l₀ 0) f ∧
        (∀ t, 0 ≤ t → AnalyticBound (c / (1 + t ^ 2)) (C * Real.exp (-t / τ))
          (fun x p => f t x p - fermiDirac η ε₀ l₀ 0 p)) ∧
        (∀ t, 0 ≤ t → ∀ x p, |f t x p - fermiDirac η ε₀ l₀ 0 p| ≤ C * Real.exp (-t / τ)) ∧
        ∀ g : ℝ → Sp d → Sp d → ℝ,
          IsGlobalSolution ε₀ U τ (fermiDirac η ε₀ l₀ 0) f₀ g →
          LocallyUniformlyAnalytic (fermiDirac η ε₀ l₀ 0) g →
          ∀ t, 0 ≤ t → g t = f t := by
  intro d ε₀ U η l₀ hU hη ν ε hν hε
  set c0 := 1 / (η + Real.exp (-l₀)) with hc0
  have hF : (fermiDirac η ε₀ l₀ 0 : Sp d → ℝ) = fun _ => c0 := by
    funext p; simp [fermiDirac, hc0]
  simp only [hF]
  set K := max 1 (|8 * Real.pi ^ 2 * ε₀| * Real.exp (2 * Real.pi)) with hKd
  have hv : Vel K (φm ε₀) (ψm ε₀) := vel_main ε₀
  have hK : 1 ≤ K := hv.one_le
  have hK0 : 0 < K := by linarith
  set a := min ν 1 with had
  have ha : 0 < a := lt_min hν one_pos
  have ha1 : a ≤ 1 := min_le_right _ _
  set D := 512 * d * K * U * 72 with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨min 1 (a ^ 2 / (128 * ε * D + 1)), 2 * ε, a / (6 * K), lt_min one_pos (by positivity), by positivity, ?_⟩
  intro f₀ hf₀ hper hnorm τ hτ hτ0
  have hτ1 : τ ≤ 1 := hτ0.le.trans (min_le_left _ _)
  have hτ2 : 128 * ε * D * τ ≤ a ^ 2 := by
    have h1 : τ < a ^ 2 / (128 * ε * D + 1) := hτ0.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h1
    nlinarith
  have hu0 : ContDiff ℝ ∞ (fun z : Sp d × Sp d => f₀ z.1 z.2 - c0) := hf₀.sub contDiff_const
  obtain ⟨B, hB0, hB, hBs, hBε⟩ := norm_data (h := fun x p => f₀ x p - c0) ha (min_le_left _ _) hε hu0 hnorm
  set u : Sp d × Sp d → ℂ := fun z => ((f₀ z.1 z.2 - c0 : ℝ) : ℂ) with hu
  obtain ⟨g1, g2, g3⟩ := good_ext hK ha (u := u) (Complex.ofRealCLM.contDiff.comp hu0) (fun x => Complex.ofReal_im _)
    (fun x p i => by simp only [hu, hper x p i]) hB0 hB hBs
  set G : Z d → ℂ := fun z => Gx u (reim z) with hG
  set W : ℝ → ℝ := fun s => U * Real.exp (-s / τ) with hW
  have hT := tm_main d hK hU hτ hτ1
  have X : Ctx d K a ε τ D (φm ε₀) (ψm ε₀) W _ _ G :=
    { v := hv
      T := hT
      ha := ha
      ha1 := ha1
      hP := hε.le
      hG := g1
      hGP := fun z hz => (g3 (0, z) hz).trans hBε
      sm := fun t => by
        have h1 : 0 < Real.exp (-|t| / (2 * τ)) := Real.exp_pos _
        have h2 : D * (2 * τ) * (1 - Real.exp (-|t| / (2 * τ))) ≤ D * (2 * τ) * 1 := by gcongr; linarith
        have h3 : 64 * ε * (D * (2 * τ) * (1 - Real.exp (-|t| / (2 * τ)))) ≤ 64 * ε * (D * (2 * τ) * 1) := by gcongr
        refine h3.trans (le_trans (le_of_eq ?_) hτ2); ring
      hD := fun t => by
        have h1 : Real.exp (-|t| / (2 * τ)) ≤ 1 := Real.exp_le_one_iff.2
          (div_nonpos_of_nonpos_of_nonneg (by have := abs_nonneg t; linarith) (by positivity))
        calc D * Real.exp (-|t| / (2 * τ)) ≤ D * 1 := by gcongr
          _ = D := mul_one _ }
  set g : ℝ → Z d → ℂ := fun t z => fC (φm ε₀) (ψm ε₀) W G τ t z with hg
  have greal : ∀ t, 0 ≤ t → ∀ x p : Sp d, (g t (cr x, cr p)).im = 0 := by
    intro t ht x p
    obtain ⟨L, Lc, LR, -, -, -, -, -, hre⟩ := X.facts (X.mem_real (by linarith : -τ < t) x p)
    have h1 := (hre ⟨_, _, bk_real hv t x p⟩).1
    change ((Real.exp (-t / τ) : ℂ) * _).im = 0
    rw [Complex.im_ofReal_mul, h1, mul_zero]
  set f : ℝ → Sp d → Sp d → ℝ := fun t x p => c0 + (g t (cr x, cr p)).re with hf
  have hr : ∀ t : ℝ, 0 < a / (6 * K) / (1 + t ^ 2) := fun t => by positivity
  have AB : ∀ t, 0 ≤ t → AnalyticBound (a / (6 * K) / (1 + t ^ 2)) (2 * ε * Real.exp (-t / τ)) (fun x p => f t x p - c0) := by
    intro t ht
    have htm : -τ < t := by linarith
    set r := a / (6 * K) / (1 + t ^ 2) with hrd
    have hκ : 1 ≤ K * (1 + t ^ 2) := by nlinarith [sq_nonneg t]
    have hκr : K * (1 + t ^ 2) * r = a / 6 := by rw [hrd]; field_simp
    have hrκ : r ≤ K * (1 + t ^ 2) * r := by nlinarith [hr t]
    have hmem : ∀ z : (Fin d → ℂ) × (Fin d → ℂ), (∀ i, |(z.1 i).im| < r ∧ |(z.2 i).im| < r) →
        (t, bk (φm ε₀) t z) ∈ Dm d K a τ := by
      intro z hz
      have h1 : imN z.1 < r := (pi_norm_lt_iff (hr t)).2 fun i => (hz i).1
      have h2 : imN z.2 < r := (pi_norm_lt_iff (hr t)).2 fun i => (hz i).2
      have h3 := N_bk hv t z (by linarith)
      refine ⟨htm, ?_⟩
      change N K t (bk (φm ε₀) t z) < a / 2
      have h4 : K * (1 + t ^ 2) * imN z.2 ≤ K * (1 + t ^ 2) * r := by gcongr
      linarith
    refine ⟨g t, fun z hz => ?_, fun z hz => ?_, fun x p => ?_⟩
    · obtain ⟨L, Lc, LR, -, -, hLc, -⟩ := X.facts (hmem z hz)
      have h1 := hLc.differentiableAt.comp z (cdiff_bk hv t).differentiableAt
      exact (h1.const_mul (Real.exp (-t / τ) : ℂ)).differentiableWithinAt
    · have h1 := hmem z hz
      have h2 := X.sq.norm_tsum_le h1.1.le h1.2
      change ‖(Real.exp (-t / τ) : ℂ) * _‖ ≤ _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_comm]
      gcongr
    · have h1 := im_zero_eq (greal t ht x p)
      change g t (cr x, cr p) = _
      rw [h1]; simp [hf]
  have hsol : IsGlobalSolution ε₀ U τ (fun _ => c0) f₀ f :=
    sol_of_ctx X (fun _ => rfl) (fun x p => g2 x p) (fun _ _ _ => rfl)
  have hlua : LocallyUniformlyAnalytic (fun _ => c0) f := by
    intro T hT
    refine ⟨a / (6 * K) / (1 + T ^ 2), 2 * ε, hr T, fun t ht htT => AB_mono (AB t ht) ?_ ?_⟩
    · gcongr
    · have : Real.exp (-t / τ) ≤ 1 := Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by linarith) hτ.le)
      nlinarith
  exact ⟨f, hsol, hlua, AB, fun t ht x p => AB_real (hr t) (AB t ht) x p,
    fun g' hg' hga => uniq hU hτ hsol hg' hlua hga⟩

end BDB

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_00379_c2.main := by
  exact BDB.main_proof
