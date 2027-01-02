import OMAStatements.S_mo_380071_c2
import Mathlib

/-
Route. Part (1) is the parent's refutation, copied with its proof from the upstream default branch (PR 208474 by
faddat). Parts (2) and (3): let D(θ) be the distance from x₀ to the frontier of {φ + θψ > 0}.
(a) Near y₀ the perturbed function changes sign along any line y₀ + t v with fderiv φ y₀ v ≠ 0
at t ≈ -θψ(y₀)/(fderiv φ y₀ v), so the frontier has a point there: an upper bound for D(θ).
(b) By compactness and the uniqueness of y₀, closest points y(θ) of the perturbed frontier tend
to y₀; moving from y(θ) along the line through x₀ meets {φ = 0} after a step ≈ θψ(y₀)/c, which
gives the matching lower bound. (c) The Lagrange condition makes fderiv φ y₀ a multiple κ of the
inner product with y₀ - x₀, and the side of x₀ fixes the sign of κ. When x₀ lies on the level
set, the bounds come from the size of φ near x₀ instead.
-/

open OMA.S_mo_380071_c2

abbrev EN (N : ℕ) := EuclideanSpace ℝ (Fin N)

noncomputable abbrev sd {N : ℕ} :
    (EN N → ℝ) → EN N → ℝ :=
  @OMA.S_mo_380071_c2.signedDist N

namespace OMA.P_mo_380071_c2.Parent

open Filter Topology

abbrev E2 := EuclideanSpace ℝ (Fin 2)

noncomputable def Phi (x : E2) : ℝ := -2 * x 0 - x 0 ^ 2 + x 1 ^ 2 - x 1 ^ 4
noncomputable def Psi (x : E2) : ℝ := x 1 ^ 2 / (1 + x 1 ^ 2)

lemma nsq (x : E2) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_two]

lemma coord_cd (i : Fin 2) : ContDiff ℝ 1 (fun x : E2 => x i) := by
  have : ContDiff ℝ 1 (fun x : E2 => (EuclideanSpace.proj i : E2 →L[ℝ] ℝ) x) :=
    (EuclideanSpace.proj i : E2 →L[ℝ] ℝ).contDiff
  simpa using this

lemma Phi_cd : ContDiff ℝ 1 Phi := by
  unfold Phi
  have h0 := coord_cd 0
  have h1 := coord_cd 1
  fun_prop

lemma Psi_cd : ContDiff ℝ 1 Psi := by
  unfold Psi
  have h1 := coord_cd 1
  apply ContDiff.div (by fun_prop) (by fun_prop)
  intro x; positivity

lemma Psi_nn (x : E2) : 0 ≤ Psi x := by unfold Psi; positivity
lemma Psi_lt (x : E2) : Psi x < 1 := by
  unfold Psi; rw [div_lt_one (by positivity)]; linarith

lemma F_cont (θ : ℝ) : Continuous (fun z => Phi z + θ * Psi z) :=
  (Phi_cd.continuous).add (continuous_const.mul Psi_cd.continuous)

/-- the closure of the positivity set lies in {F ≥ 0} -/
lemma closure_sub (f : E2 → ℝ) (hf : Continuous f) : closure {x | 0 < f x} ⊆ {x | 0 ≤ f x} := by
  apply closure_minimal
  · intro x hx; exact le_of_lt (show 0 < f x from hx)
  · exact isClosed_le continuous_const hf

lemma frontier_sub_zero (f : E2 → ℝ) (hf : Continuous f) : frontier {x | 0 < f x} ⊆ {x | f x = 0} := by
  intro x hx
  have h1 := closure_sub f hf hx.1
  have h2 : x ∉ interior {x | 0 < f x} := hx.2
  have hopen : IsOpen {x | 0 < f x} := isOpen_lt continuous_const hf
  rw [hopen.interior_eq] at h2
  simp only [Set.mem_setOf_eq, not_lt] at h2 h1
  simp only [Set.mem_setOf_eq]
  linarith

def X0 : E2 := !₂[1, 0]

lemma X0_0 : X0 0 = 1 := by simp [X0]
lemma X0_1 : X0 1 = 0 := by simp [X0]

lemma signed_eq (θ : ℝ) :
    signedDist (fun z => Phi z + θ * Psi z) X0 =
      Metric.infDist X0 (frontier (omega (fun z => Phi z + θ * Psi z))) := by
  have hc := F_cont θ
  unfold OMA.S_mo_380071_c2.signedDist
  have h1 : X0 ∉ omega (fun z => Phi z + θ * Psi z) := by
    simp only [omega, Set.mem_setOf_eq, not_lt]
    simp only [Phi, Psi, X0_0, X0_1]; norm_num
  have h2 : X0 ∉ frontier (omega (fun z => Phi z + θ * Psi z)) := by
    intro h
    have := frontier_sub_zero _ hc h
    simp only [Set.mem_setOf_eq, Phi, Psi, X0_0, X0_1] at this
    norm_num at this
  simp [h1, h2]

lemma realq (θ : ℝ) (h0 : 0 < θ) (h1 : θ ≤ 1/100) :
    let w := θ / 2
    let g := w - w ^ 2 + θ * (w / (1 + w))
    0 ≤ g ∧ 0 ≤ Real.sqrt (1 + g) - 1 ∧
    2 * (Real.sqrt (1 + g) - 1) ^ 2 + w ^ 2 - θ * (w / (1 + w)) ≤ -θ ^ 2 / 9 := by
  intro w g
  have hw : 0 < w := by positivity
  have hw1 : w ≤ 1/200 := by simp only [w]; linarith
  have hf3 : w - w ^ 2 ≤ w / (1 + w) := by rw [le_div_iff₀ (by positivity)]; nlinarith
  have hfrac2 : w / (1 + w) ≤ w := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hg0 : 0 ≤ g := by simp only [g]; nlinarith
  have hgle : g ≤ w * (1 + θ) := by simp only [g]; nlinarith [hfrac2]
  have hu0 : 0 ≤ Real.sqrt (1 + g) - 1 := by
    have : 1 ≤ Real.sqrt (1 + g) := (Real.one_le_sqrt).2 (by linarith); linarith
  have hu : Real.sqrt (1 + g) - 1 ≤ g / 2 := by
    have : Real.sqrt (1 + g) ≤ 1 + g / 2 := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
    linarith
  refine ⟨hg0, hu0, ?_⟩
  have hu2 := pow_le_pow_left₀ hu0 hu 2
  have hg2 := pow_le_pow_left₀ hg0 hgle 2
  have : θ * (w - w ^ 2) ≤ θ * (w / (1 + w)) := mul_le_mul_of_nonneg_left hf3 h0.le
  have hwθ : w = θ / 2 := rfl
  rw [hwθ] at hg2 this ⊢
  nlinarith [sq_nonneg θ, mul_pos h0 h0, pow_pos h0 3, pow_pos h0 4]

lemma sub_single (p : E2) (δ : ℝ) : (p - EuclideanSpace.single (0 : Fin 2) δ) 0 = p 0 - δ ∧
    (p - EuclideanSpace.single (0 : Fin 2) δ) 1 = p 1 := by
  simp

lemma frontier_pt (θ : ℝ) (p : E2) (hp : Phi p + θ * Psi p = 0) (hp0 : -1 < p 0) :
    p ∈ frontier (omega (fun z => Phi z + θ * Psi z)) := by
  have hc := F_cont θ
  refine ⟨?_, ?_⟩
  · rw [Metric.mem_closure_iff]
    intro ε hε
    set δ : ℝ := min (ε / 2) (p 0 + 1) with hδ
    have hδ0 : 0 < δ := lt_min (by linarith) (by linarith)
    have hδ1 : δ ≤ ε / 2 := min_le_left _ _
    have hδ2 : δ ≤ p 0 + 1 := min_le_right _ _
    refine ⟨p - EuclideanSpace.single (0 : Fin 2) δ, ?_, ?_⟩
    · obtain ⟨h0, h1⟩ := sub_single p δ
      simp only [omega, Set.mem_setOf_eq]
      simp only [Phi, Psi] at hp ⊢
      rw [h0, h1]
      nlinarith
    · rw [dist_eq_norm]
      simp [EuclideanSpace.norm_single]
      rw [abs_of_pos hδ0]; linarith
  · intro h
    have := interior_subset h
    simp only [omega, Set.mem_setOf_eq] at this
    linarith

lemma dist_formula (θ : ℝ) (y : E2) (hy : Phi y + θ * Psi y = 0) :
    ‖X0 - y‖ ^ 2 = 1 + 2 * y 0 ^ 2 + y 1 ^ 4 - θ * Psi y := by
  rw [nsq]
  simp only [Phi] at hy
  simp [X0_0, X0_1]
  nlinarith

lemma q_exists (θ : ℝ) (h0 : 0 < θ) (h1 : θ ≤ 1/100) :
    ∃ q : E2, q ∈ frontier (omega (fun z => Phi z + θ * Psi z)) ∧
      ‖X0 - q‖ ^ 2 ≤ 1 - θ ^ 2 / 9 := by
  obtain ⟨hg0, hu0, hb⟩ := realq θ h0 h1
  set w : ℝ := θ / 2 with hw
  set g : ℝ := w - w ^ 2 + θ * (w / (1 + w)) with hg
  set u : ℝ := Real.sqrt (1 + g) - 1 with hu
  have hwpos : 0 < w := by positivity
  let q : E2 := !₂[u, Real.sqrt w]
  have hq0 : q 0 = u := by simp [q]
  have hq1 : q 1 = Real.sqrt w := by simp [q]
  have hsw : Real.sqrt w ^ 2 = w := Real.sq_sqrt hwpos.le
  have hPsi : Psi q = w / (1 + w) := by
    simp only [Psi, hq1, hsw]
  have hF : Phi q + θ * Psi q = 0 := by
    have hs : Real.sqrt (1 + g) ^ 2 = 1 + g := Real.sq_sqrt (by linarith)
    simp only [Phi, hq0, hq1, hPsi]
    have : Real.sqrt w ^ 4 = w ^ 2 := by
      rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, hsw]
    rw [this]
    simp only [hu]
    nlinarith
  have hpos : 0 < Real.sqrt (1 + g) := Real.sqrt_pos.mpr (by linarith)
  have hqf : q ∈ frontier (omega (fun z => Phi z + θ * Psi z)) :=
    frontier_pt θ q hF (by rw [hq0]; simp only [hu]; linarith)
  refine ⟨q, hqf, ?_⟩
  rw [dist_formula θ q hF, hq0, hPsi]
  have : q 1 ^ 4 = w ^ 2 := by
    rw [hq1, show (4:ℕ) = 2 * 2 from rfl, pow_mul, hsw]
  rw [this]
  linarith

open Filter Topology in
lemma grad_closure (f : E2 → ℝ) (hf : ContDiff ℝ 1 f) (p : E2) (hp : f p = 0)
    (hne : fderiv ℝ f p ≠ 0) : p ∈ closure {x | 0 < f x} := by
  obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ f p v ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hne (ContinuousLinearMap.ext hcon)
  obtain ⟨v', hv'⟩ : ∃ v', 0 < fderiv ℝ f p v' :=
    (lt_or_gt_of_ne hv).elim (fun h => ⟨-v, by simpa using h⟩) (fun h => ⟨v, h⟩)
  have hg : HasDerivAt (fun t : ℝ => f (p + t • v')) (fderiv ℝ f p v') 0 :=
    ((hf.differentiable one_ne_zero) p).hasFDerivAt.comp_hasDerivAt_of_eq 0
      (by simpa using ((hasDerivAt_id (0:ℝ)).smul_const v').const_add p) (by simp)
  have hev : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < f (p + t • v') := by
    filter_upwards [hg.tendsto_slope_zero_right.eventually_const_lt hv', self_mem_nhdsWithin] with t ht ht0
    have : 0 < t⁻¹ * f (p + t • v') := by simpa [hp] using ht
    exact pos_of_mul_pos_right this (inv_nonneg.mpr ht0.le)
  rw [Metric.mem_closure_iff]
  intro ε hε
  have h2 : ∀ᶠ t in 𝓝[>] (0:ℝ), t < ε / (‖v'‖ + 1) :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by positivity))
  obtain ⟨t, htp, htε, ht0⟩ := (hev.and (h2.and self_mem_nhdsWithin)).exists
  refine ⟨p + t • v', htp, ?_⟩
  rw [dist_eq_norm, show p - (p + t • v') = -(t • v') by abel, norm_neg, norm_smul,
    Real.norm_of_nonneg ht0.le]
  nlinarith [norm_nonneg v', (lt_div_iff₀ (by positivity : (0:ℝ) < ‖v'‖ + 1)).mp htε]

lemma Phi_line_val (p e : E2) :
    HasDerivAt (fun t : ℝ => Phi (p + t • e))
      (-2 * e 0 - 2 * p 0 * e 0 + 2 * p 1 * e 1 - 4 * p 1 ^ 3 * e 1) 0 := by
  have ha : HasDerivAt (fun t : ℝ => p 0 + t * e 0) (e 0) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const (e 0)).const_add (p 0)
  have hb : HasDerivAt (fun t : ℝ => p 1 + t * e 1) (e 1) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const (e 1)).const_add (p 1)
  have := (((ha.const_mul (-2)).sub (ha.pow 2)).add (hb.pow 2)).sub (hb.pow 4)
  refine (this.congr_deriv ?_).congr_of_eventuallyEq ?_
  · simp <;> ring
  · exact Filter.Eventually.of_forall (fun t => by simp [Phi] <;> ring)

lemma Phi_line_fd (p e : E2) : HasDerivAt (fun t : ℝ => Phi (p + t • e)) (fderiv ℝ Phi p e) 0 := by
  have hd : DifferentiableAt ℝ Phi p := (Phi_cd.differentiable one_ne_zero) p
  have hline : HasDerivAt (fun t : ℝ => p + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const e).const_add p
  exact hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)

lemma Phi_grad (p : E2) (hp : Phi p = 0) : fderiv ℝ Phi p ≠ 0 := by
  intro h
  have h0 := (Phi_line_fd p (EuclideanSpace.single 0 1)).unique (Phi_line_val p (EuclideanSpace.single 0 1))
  have h1 := (Phi_line_fd p (EuclideanSpace.single 1 1)).unique (Phi_line_val p (EuclideanSpace.single 1 1))
  rw [h] at h0 h1
  simp at h0 h1
  simp only [Phi] at hp
  have ha : p 0 = -1 := by linarith
  have hb : p 1 * (1 - 2 * p 1 ^ 2) = 0 := by linarith
  rcases mul_eq_zero.mp hb with hb | hb
  · rw [ha, hb] at hp; norm_num at hp
  · rw [ha] at hp
    have : p 1 ^ 2 = 1 / 2 := by linarith
    nlinarith

lemma Phi_frontier : frontier (omega Phi) = Phi ⁻¹' {0} := by
  have hc := Phi_cd.continuous
  ext p
  constructor
  · intro h
    exact frontier_sub_zero Phi hc h
  · intro h
    have hp : Phi p = 0 := h
    refine ⟨grad_closure Phi Phi_cd p hp (Phi_grad p hp), ?_⟩
    intro hi
    have := interior_subset hi
    simp only [omega, Set.mem_setOf_eq] at this
    linarith

def O : E2 := !₂[0, 0]
lemma O_0 : O 0 = 0 := by simp [O]
lemma O_1 : O 1 = 0 := by simp [O]

lemma Phi_O : Phi O = 0 := by simp [Phi, O_0, O_1]

lemma O_frontier : O ∈ frontier (omega Phi) := by
  rw [Phi_frontier]; exact Phi_O

lemma norm_X0_O : ‖X0 - O‖ = 1 := by
  have h : ‖X0 - O‖ ^ 2 = 1 := by rw [nsq]; simp [X0_0, X0_1, O_0, O_1]
  have h0 : 0 ≤ ‖X0 - O‖ := norm_nonneg _
  nlinarith

lemma infDist_Phi : Metric.infDist X0 (frontier (omega Phi)) = 1 := by
  apply le_antisymm
  · have := Metric.infDist_le_dist_of_mem (x := X0) O_frontier
    rw [dist_eq_norm, norm_X0_O] at this; exact this
  · rw [Metric.le_infDist ⟨O, O_frontier⟩]
    intro y hy
    rw [Phi_frontier] at hy
    have hy0 : Phi y = 0 := hy
    have hd := dist_formula 0 y (by simp [hy0])
    simp at hd
    rw [dist_eq_norm]
    nlinarith [sq_nonneg (y 0), sq_nonneg (y 1 ^ 2), norm_nonneg (X0 - y)]

lemma bounded_omega : Bornology.IsBounded (omega Phi) := by
  rw [isBounded_iff_forall_norm_le]
  refine ⟨10, fun x hx => ?_⟩
  simp only [omega, Set.mem_setOf_eq, Phi] at hx
  have h1 : x 1 ^ 2 < 2 := by nlinarith [sq_nonneg (x 0 + 1), sq_nonneg (x 1 ^ 2 - 1)]
  have h2 : (x 0 + 1) ^ 2 < 2 := by nlinarith [sq_nonneg (x 1 ^ 2 - 1)]
  have h3 : x 0 ^ 2 < 10 := by nlinarith [sq_nonneg (x 0 + 1)]
  have : ‖x‖ ^ 2 ≤ 10 ^ 2 := by rw [nsq]; nlinarith
  nlinarith [norm_nonneg x]

lemma X0_notin : X0 ∉ closure (omega Phi) := by
  intro h
  have := closure_sub Phi Phi_cd.continuous h
  simp only [Set.mem_setOf_eq, Phi, X0_0, X0_1] at this
  norm_num at this

lemma zero_dist_unique (y : E2) (hy : Phi y = 0) (h : ‖X0 - y‖ = 1) : y = O := by
  have hd := dist_formula 0 y (by simp [hy])
  simp only [zero_mul, sub_zero, h] at hd
  have h0 : y 0 = 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1 ^ 2)]
  have h1 : y 1 = 0 := by
    have : y 1 ^ 4 = 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1 ^ 2)]
    exact pow_eq_zero_iff (by norm_num) |>.mp this
  ext i; fin_cases i
  · simpa [O_0] using h0
  · simpa [O_1] using h1

lemma key (θ : ℝ) (h0 : 0 < θ) (h1 : θ ≤ 1 / 100) (y : E2)
    (hy : y ∈ minSet Phi Psi X0 θ) : θ / 9 ≤ y 1 ^ 2 := by
  obtain ⟨hz, hs⟩ := hy
  rw [signed_eq] at hs
  obtain ⟨q, hq, hqd⟩ := q_exists θ h0 h1
  have h2 : ‖X0 - y‖ ≤ ‖X0 - q‖ := by
    rw [← hs]
    have := Metric.infDist_le_dist_of_mem (x := X0) hq
    rwa [dist_eq_norm] at this
  have h3 : ‖X0 - y‖ ^ 2 ≤ 1 - θ ^ 2 / 9 := by
    have := pow_le_pow_left₀ (norm_nonneg _) h2 2
    linarith
  rw [dist_formula θ y hz] at h3
  have hp : Psi y ≤ y 1 ^ 2 := by
    unfold Psi
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (y 1)]
  have : θ * Psi y ≤ θ * y 1 ^ 2 := mul_le_mul_of_nonneg_left hp h0.le
  have h4 : θ ^ 2 / 9 ≤ θ * y 1 ^ 2 := by
    nlinarith [sq_nonneg (y 0), sq_nonneg (y 1 ^ 2)]
  by_contra hcon
  push_neg at hcon
  nlinarith

theorem part_one :
    ¬ ∀ (N : ℕ), 0 < N →
      ∀ (φ ψ : EN N → ℝ) (x₀ : EN N),
        ContDiff ℝ 1 φ →
        Bornology.IsBounded (omega φ) →
        (frontier (omega φ)).Nonempty →
        φ ⁻¹' {0} = frontier (omega φ) →
        (∀ x ∈ frontier (omega φ), fderiv ℝ φ x ≠ 0) →
        x₀ ∉ closure (omega φ) →
        (∃! y₀, y₀ ∈ frontier (omega φ) ∧
          ‖x₀ - y₀‖ = Metric.infDist x₀ (frontier (omega φ))) →
        ContDiff ℝ 1 ψ →
        (∃ M : ℝ, ∀ x, |ψ x| < M) →
        ∃ θ₀ : ℝ, 0 < θ₀ ∧
          ∃ y : ℝ → EN N,
            (∀ θ ∈ Set.Ico 0 θ₀, y θ ∈ minSet φ ψ x₀ θ) ∧
            ContinuousOn y (Set.Ico 0 θ₀) ∧
            DifferentiableOn ℝ y (Set.Ico 0 θ₀) := by
  intro H
  have hψ : ∃ M : ℝ, ∀ x, |Psi x| < M :=
    ⟨2, fun x => by rw [abs_of_nonneg (Psi_nn x)]; linarith [Psi_lt x]⟩
  have hex : ∃! y₀, y₀ ∈ frontier (omega Phi) ∧
      ‖X0 - y₀‖ = Metric.infDist X0 (frontier (omega Phi)) := by
    refine ⟨O, ⟨O_frontier, by rw [norm_X0_O, infDist_Phi]⟩, ?_⟩
    rintro y ⟨hy1, hy2⟩
    rw [infDist_Phi] at hy2
    rw [Phi_frontier] at hy1
    exact zero_dist_unique y hy1 hy2
  obtain ⟨θ₀, hθ₀, y, hy, hc, hd⟩ := H 2 (by norm_num) Phi Psi X0 Phi_cd bounded_omega
    ⟨O, O_frontier⟩ Phi_frontier.symm
    (fun x hx => Phi_grad x (by rw [Phi_frontier] at hx; exact hx)) X0_notin hex Psi_cd hψ
  have e0 : (fun z => Phi z + 0 * Psi z) = Phi := by funext z; simp
  have hy0 : y 0 = O := by
    obtain ⟨hz, hs⟩ := hy 0 ⟨le_refl _, hθ₀⟩
    rw [signed_eq, e0, infDist_Phi] at hs
    simp only [zero_mul, add_zero] at hz
    exact zero_dist_unique _ hz hs.symm
  set D := derivWithin y (Set.Ico 0 θ₀) 0
  set C : ℝ := ‖D‖ + 1
  have hev1 : ∀ᶠ θ in 𝓝[>] (0:ℝ), ‖y θ - y 0‖ ≤ C * θ := by
    have hlo := (hasDerivWithinAt_iff_isLittleO.mp
      ((hd 0 ⟨le_rfl, hθ₀⟩).hasDerivWithinAt)).def (zero_lt_one' ℝ)
    have hlo' := hlo.filter_mono (nhdsWithin_mono _ (Set.Ioo_subset_Ico_self.trans subset_rfl))
    rw [nhdsWithin_Ioo_eq_nhdsGT hθ₀] at hlo'
    filter_upwards [hlo', self_mem_nhdsWithin] with θ hθ hθ0
    have := norm_add_le (y θ - y 0 - (θ - 0) • D) ((θ - 0) • D)
    have hle : ‖y θ - y 0‖ ≤ ‖y θ - y 0 - (θ - 0) • D‖ + ‖(θ - 0) • D‖ := by simpa using this
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hθ0.le)] at hle
    have hθ' : ‖y θ - y 0 - (θ - 0) • D‖ ≤ ‖θ - 0‖ := by
      simpa [D] using hθ
    have : ‖θ - 0‖ = θ := by rw [sub_zero, Real.norm_of_nonneg hθ0.le]
    nlinarith [norm_nonneg D]
  have hev2 : ∀ᶠ θ in 𝓝[>] (0:ℝ), θ < min (min θ₀ (1 / 100)) (1 / (9 * C ^ 2 + 1)) :=
    nhdsWithin_le_nhds (Iio_mem_nhds (lt_min (lt_min hθ₀ (by norm_num)) (by positivity)))
  obtain ⟨θ, h1, h2, h3⟩ := (hev1.and (hev2.and self_mem_nhdsWithin)).exists
  have hθa : θ < θ₀ := h2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hθb : θ ≤ 1 / 100 := (h2.trans_le ((min_le_left _ _).trans (min_le_right _ _))).le
  have hk := key θ h3 hθb (y θ) (hy θ ⟨h3.le, hθa⟩)
  rw [hy0] at h1
  have hn : ‖y θ - O‖ ^ 2 = (y θ 0) ^ 2 + (y θ 1) ^ 2 := by rw [nsq]; simp [O_0, O_1]
  have h5 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have : (y θ 1) ^ 2 ≤ ‖y θ - O‖ ^ 2 := by rw [hn]; nlinarith [sq_nonneg (y θ 0)]
  have h6 : θ / 9 ≤ (C * θ) ^ 2 := by linarith
  have : θ / 9 ≤ C ^ 2 * θ ^ 2 := by nlinarith
  have h8 : 1 / 9 ≤ C ^ 2 * θ := by
    by_contra hcon; push_neg at hcon
    nlinarith [mul_lt_mul_of_pos_left hcon h3]
  have hθc : θ < 1 / (9 * C ^ 2 + 1) := h2.trans_le (min_le_right _ _)
  rw [lt_div_iff₀ (by positivity)] at hθc
  nlinarith [sq_nonneg C]

end OMA.P_mo_380071_c2.Parent

namespace OMA.P_mo_380071_c2

open Metric Filter Topology

variable {N : ℕ}

lemma omega_open {g : EN N → ℝ} (hg : Continuous g) : IsOpen (omega g) :=
  isOpen_lt continuous_const hg

lemma frontier_zero {g : EN N → ℝ} (hg : Continuous g) {z : EN N} (hz : z ∈ frontier (omega g)) :
    g z = 0 := by
  have h1 : z ∈ closure (omega g) := frontier_subset_closure hz
  have h2 : closure (omega g) ⊆ {x | 0 ≤ g x} := closure_minimal (fun x hx => show 0 ≤ g x from le_of_lt hx)
    (isClosed_le continuous_const hg)
  have h3 : z ∉ omega g := by
    intro h
    rw [frontier, (omega_open hg).interior_eq] at hz
    exact hz.2 h
  have h4 : ¬ 0 < g z := h3
  have := h2 h1
  simp only [Set.mem_setOf_eq] at this
  linarith [not_lt.mp h4]

lemma isClosed_frontier' (g : EN N → ℝ) : IsClosed (frontier (omega g)) := isClosed_frontier

/-- a sign change of `g` along a line segment gives a frontier point -/
lemma cross_aux {g : EN N → ℝ} (hg : Continuous g) (a v : EN N) {r1 r2 : ℝ} (h12 : r1 < r2)
    (h1 : g (a + r1 • v) ≤ 0) (h2 : 0 < g (a + r2 • v)) :
    ∃ r ∈ Set.Icc r1 r2, a + r • v ∈ frontier (omega g) := by
  set S := Set.Icc r1 r2 ∩ {r | g (a + r • v) ≤ 0}
  have hc : Continuous fun r : ℝ => a + r • v := by fun_prop
  have hS : IsClosed S := isClosed_Icc.inter (isClosed_le (hg.comp hc) continuous_const)
  have hbdd : BddAbove S := ⟨r2, fun r hr => hr.1.2⟩
  set r := sSup S
  have hrS : r ∈ S := hS.csSup_mem ⟨r1, ⟨⟨le_rfl, h12.le⟩, h1⟩⟩ hbdd
  have hr2 : r < r2 := by
    rcases lt_or_eq_of_le hrS.1.2 with h | h
    · exact h
    · exfalso; have : g (a + r • v) ≤ 0 := hrS.2; rw [h] at this; linarith
  have hpos : ∀ s, r < s → s ≤ r2 → 0 < g (a + s • v) := fun s hs hs2 =>
    lt_of_not_ge fun hle => (not_le.mpr hs) (le_csSup hbdd ⟨⟨hrS.1.1.trans hs.le, hs2⟩, hle⟩)
  refine ⟨r, hrS.1, ?_⟩
  rw [frontier, (omega_open hg).interior_eq]
  refine ⟨mem_closure_of_tendsto ((hc.tendsto r).mono_left (nhdsWithin_le_nhds (s := Set.Ioi r))) ?_, ?_⟩
  · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hr2), self_mem_nhdsWithin] with s hs1 hs2
    exact hpos s hs2 hs1.le
  · simpa [omega] using hrS.2

lemma cross {g : EN N → ℝ} (hg : Continuous g) (a v : EN N) {r1 r2 : ℝ}
    (h : g (a + r1 • v) * g (a + r2 • v) < 0) :
    ∃ r ∈ Set.uIcc r1 r2, a + r • v ∈ frontier (omega g) := by
  rcases lt_trichotomy r1 r2 with h12 | h12 | h12
  · rcases lt_or_gt_of_ne (show g (a + r1 • v) ≠ 0 by intro h0; rw [h0, zero_mul] at h; exact lt_irrefl _ h) with hn | hp
    · have h2 : 0 < g (a + r2 • v) := by
        by_contra hc; rw [not_lt] at hc; nlinarith
      obtain ⟨r, hr, hf⟩ := cross_aux hg a v h12 hn.le h2
      exact ⟨r, Set.Icc_subset_uIcc hr, hf⟩
    · have h2 : g (a + r2 • v) < 0 := by
        by_contra hc; rw [not_lt] at hc; nlinarith
      obtain ⟨r, hr, hf⟩ := cross_aux hg a (-v) (neg_lt_neg h12)
        (by rw [neg_smul_neg]; exact h2.le) (by rw [neg_smul_neg]; exact hp)
      refine ⟨-r, ?_, by rw [neg_smul, ← smul_neg]; exact hf⟩
      rw [Set.mem_uIcc]; left; constructor <;> linarith [hr.1, hr.2]
  · subst h12; nlinarith [mul_self_nonneg (g (a + r1 • v))]
  · rcases lt_or_gt_of_ne (show g (a + r2 • v) ≠ 0 by intro h0; rw [h0, mul_zero] at h; exact lt_irrefl _ h) with hn | hp
    · have h2 : 0 < g (a + r1 • v) := by
        by_contra hc; rw [not_lt] at hc; nlinarith
      obtain ⟨r, hr, hf⟩ := cross_aux hg a v h12 hn.le h2
      exact ⟨r, Set.Icc_subset_uIcc' hr, hf⟩
    · have h2 : g (a + r1 • v) < 0 := by
        by_contra hc; rw [not_lt] at hc; nlinarith
      obtain ⟨r, hr, hf⟩ := cross_aux hg a (-v) (neg_lt_neg h12)
        (by rw [neg_smul_neg]; exact h2.le) (by rw [neg_smul_neg]; exact hp)
      refine ⟨-r, ?_, by rw [neg_smul, ← smul_neg]; exact hf⟩
      rw [Set.mem_uIcc]; right; constructor <;> linarith [hr.1, hr.2]

/-- uniform first-order estimate near a point for a `C^1` function -/
lemma unif {φ : EN N → ℝ} (hφ : ContDiff ℝ 1 φ) (y₀ : EN N) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ a ∈ ball y₀ δ, ∀ b ∈ ball y₀ δ,
      |φ b - φ a - fderiv ℝ φ y₀ (b - a)| ≤ ε * ‖b - a‖ := by
  have hc : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv one_ne_zero
  obtain ⟨δ, hδ, hδ'⟩ := continuous_iff.mp hc y₀ ε hε
  refine ⟨δ, hδ, fun a ha b hb => ?_⟩
  have := (convex_ball y₀ δ).norm_image_sub_le_of_norm_fderiv_le'
    (f := φ) (φ := fderiv ℝ φ y₀) (C := ε)
    (fun x _ => (hφ.differentiable one_ne_zero) x)
    (fun x hx => by
      have := hδ' x (by simpa [dist_comm] using hx)
      rw [dist_eq_norm] at this; exact this.le) ha hb
  simpa [Real.norm_eq_abs] using this

/-- values of the signed distance -/
lemma sd_pos {g : EN N → ℝ} (x : EN N) (h : 0 < g x) :
    sd g x = -infDist x (frontier (omega g)) := by
  unfold sd OMA.S_mo_380071_c2.signedDist; rw [if_pos (show x ∈ omega g from h)]

lemma sd_neg {g : EN N → ℝ} (hg : Continuous g) (x : EN N) (h : g x < 0) :
    sd g x = infDist x (frontier (omega g)) := by
  unfold sd OMA.S_mo_380071_c2.signedDist
  rw [if_neg (show x ∉ omega g from fun h' => lt_asymm h h'),
    if_neg (fun h' => by have := frontier_zero hg h'; linarith)]

lemma sd_abs {g : EN N → ℝ} (x : EN N) : |sd g x| ≤ infDist x (frontier (omega g)) := by
  unfold sd OMA.S_mo_380071_c2.signedDist
  split_ifs
  · rw [abs_neg, abs_of_nonneg infDist_nonneg]
  · rw [abs_zero]; exact infDist_nonneg
  · rw [abs_of_nonneg infDist_nonneg]


lemma gfun_zero (φ ψ : EN N → ℝ) : (fun z => φ z + (0:ℝ) * ψ z) = φ := by
  funext z; simp

/-- a zero crossing from two approximate values of opposite signs -/
lemma root {g : EN N → ℝ} (hg : Continuous g) (a v : EN N) {c s0 ρ : ℝ} (hc : c ≠ 0) (hρ : 0 < ρ)
    (h1 : |g (a + (s0 - ρ) • v) - (-ρ) * c| ≤ ρ * |c| / 2)
    (h2 : |g (a + (s0 + ρ) • v) - ρ * c| ≤ ρ * |c| / 2) :
    ∃ r, |r - s0| ≤ ρ ∧ a + r • v ∈ frontier (omega g) := by
  set u1 := g (a + (s0 - ρ) • v)
  set u2 := g (a + (s0 + ρ) • v)
  have hcc : 0 < c * c := mul_self_pos.mpr hc
  have hP : |c| * |c| = c * c := abs_mul_abs_self c
  have q1 : u1 * c < 0 := by
    have : (u1 + ρ * c) * c ≤ ρ * |c| / 2 * |c| := by
      calc (u1 + ρ * c) * c ≤ |u1 + ρ * c| * |c| := by
            rw [← abs_mul]; exact le_abs_self _
        _ ≤ ρ * |c| / 2 * |c| := by
            gcongr
            rw [show u1 + ρ * c = u1 - (-ρ) * c by ring]; exact h1
    nlinarith
  have q2 : 0 < u2 * c := by
    have : -(u2 - ρ * c) * c ≤ ρ * |c| / 2 * |c| := by
      calc -(u2 - ρ * c) * c ≤ |-(u2 - ρ * c) * c| := le_abs_self _
        _ = |u2 - ρ * c| * |c| := by rw [abs_mul, abs_neg]
        _ ≤ ρ * |c| / 2 * |c| := by gcongr
    nlinarith
  have hprod : u1 * u2 < 0 := by
    have : (u1 * c) * (u2 * c) < 0 := mul_neg_of_neg_of_pos q1 q2
    by_contra hcon
    rw [not_lt] at hcon
    nlinarith
  obtain ⟨r, hr, hfr⟩ := cross hg a v hprod
  refine ⟨r, ?_, hfr⟩
  rw [Set.uIcc_of_le (by linarith)] at hr
  rw [abs_le]
  constructor <;> linarith [hr.1, hr.2]

/-- a point of the perturbed frontier near `y₀` along the direction `v` -/
lemma upper {φ ψ : EN N → ℝ} (hφ : ContDiff ℝ 1 φ) (hψc : Continuous ψ) {y₀ v : EN N}
    (hy0 : y₀ ∈ frontier (omega φ)) (hc : fderiv ℝ φ y₀ v ≠ 0) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ θ : ℝ, |θ| < δ → ∃ t : ℝ, |t + θ * ψ y₀ / fderiv ℝ φ y₀ v| ≤ η * |θ| ∧
      y₀ + t • v ∈ frontier (omega (fun z => φ z + θ * ψ z)) := by
  set L := fderiv ℝ φ y₀
  set c := L v
  have hφc : Continuous φ := hφ.continuous
  have hφ0 : φ y₀ = 0 := frontier_zero hφc hy0
  have hca : 0 < |c| := abs_pos.mpr hc
  set A := |ψ y₀| / |c| + η
  have hA : 0 < A := by positivity
  set K := A * ‖v‖ + 1
  have hK : 0 < K := by positivity
  set ε := η * |c| / (2 * K)
  have hε : 0 < ε := by positivity
  obtain ⟨δ1, hδ1, h1⟩ := unif hφ y₀ hε
  obtain ⟨δ2, hδ2, h2⟩ := continuous_iff.mp hψc y₀ ε hε
  refine ⟨min δ1 δ2 / K, by positivity, fun θ hθ => ?_⟩
  by_cases hθ0 : θ = 0
  · subst hθ0
    refine ⟨0, by simp, ?_⟩
    rw [gfun_zero, zero_smul, add_zero]; exact hy0
  have hθp : 0 < |θ| := abs_pos.mpr hθ0
  set ρ := η * |θ| with hρdef
  have hρ : 0 < ρ := by positivity
  set s0 := -(θ * ψ y₀) / c
  have hs0 : |s0| = |θ| * |ψ y₀| / |c| := by rw [abs_div, abs_neg, abs_mul]
  have hsc : s0 * c = -(θ * ψ y₀) := div_mul_cancel₀ _ hc
  have hθK : |θ| * K < min δ1 δ2 := by
    have := (lt_div_iff₀ hK).mp hθ; linarith
  -- the estimate of the perturbed function along the line
  have est : ∀ r : ℝ, |r| ≤ A * |θ| →
      |(φ (y₀ + r • v) + θ * ψ (y₀ + r • v)) - (r - s0) * c| ≤ ρ * |c| / 2 := by
    intro r hr
    have hrv : ‖r • v‖ ≤ A * |θ| * ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right hr (norm_nonneg _)
    have hsm : A * |θ| * ‖v‖ < min δ1 δ2 := by
      have : A * |θ| * ‖v‖ ≤ |θ| * K := by
        simp only [K]; nlinarith [norm_nonneg v, abs_nonneg θ]
      linarith
    have hb : y₀ + r • v ∈ ball y₀ δ1 := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact lt_of_le_of_lt hrv (lt_of_lt_of_le hsm (min_le_left _ _))
    have e1 := h1 y₀ (mem_ball_self hδ1) (y₀ + r • v) hb
    rw [add_sub_cancel_left, hφ0, sub_zero, map_smul, smul_eq_mul] at e1
    have e2 : |ψ (y₀ + r • v) - ψ y₀| < ε := by
      have := h2 (y₀ + r • v) (by
        rw [dist_eq_norm, add_sub_cancel_left]
        exact lt_of_le_of_lt hrv (lt_of_lt_of_le hsm (min_le_right _ _)))
      rwa [Real.dist_eq] at this
    have key : (φ (y₀ + r • v) + θ * ψ (y₀ + r • v)) - (r - s0) * c =
        (φ (y₀ + r • v) - r * c) + θ * (ψ (y₀ + r • v) - ψ y₀) := by
      rw [sub_mul, hsc]; ring
    rw [key]
    calc |(φ (y₀ + r • v) - r * c) + θ * (ψ (y₀ + r • v) - ψ y₀)|
        ≤ |φ (y₀ + r • v) - r * c| + |θ| * |ψ (y₀ + r • v) - ψ y₀| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ ε * (A * |θ| * ‖v‖) + |θ| * ε := by
          gcongr
          · exact e1.trans (mul_le_mul_of_nonneg_left hrv hε.le)
      _ = ε * K * |θ| := by simp only [K]; ring
      _ = ρ * |c| / 2 := by simp only [ε, hρdef]; field_simp
  have hr1 : |s0 - ρ| ≤ A * |θ| := by
    calc |s0 - ρ| ≤ |s0| + ρ := by
          rw [sub_eq_add_neg]
          refine (abs_add_le _ _).trans ?_
          rw [abs_neg, abs_of_nonneg hρ.le]
      _ = A * |θ| := by rw [hs0, hρdef]; simp only [A]; field_simp
  have hr2 : |s0 + ρ| ≤ A * |θ| := by
    calc |s0 + ρ| ≤ |s0| + ρ := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_of_nonneg hρ.le]
      _ = A * |θ| := by rw [hs0, hρdef]; simp only [A]; field_simp
  have E1 := est _ hr1
  have E2 := est _ hr2
  have hg : Continuous (fun z => φ z + θ * ψ z) := hφc.add (continuous_const.mul hψc)
  obtain ⟨r, hr, hfr⟩ := root hg y₀ v hc hρ
    (by convert E1 using 3; ring) (by convert E2 using 3; ring)
  refine ⟨r, ?_, hfr⟩
  have : r + θ * ψ y₀ / c = r - s0 := by simp only [s0]; ring
  rw [this]; exact hr


/-- the Lagrange condition at the closest point -/
lemma lagr {φ : EN N → ℝ} (hφ : ContDiff ℝ 1 φ) {x₀ y₀ : EN N} (hfr : φ ⁻¹' {0} = frontier (omega φ))
    (hy0 : y₀ ∈ frontier (omega φ)) (hmin : ‖x₀ - y₀‖ = infDist x₀ (frontier (omega φ)))
    (hne : x₀ ≠ y₀) (hL : fderiv ℝ φ y₀ ≠ 0) :
    ∃ κ : ℝ, ∀ h : EN N, fderiv ℝ φ y₀ h = κ * inner ℝ (y₀ - x₀) h := by
  have hφ0 : φ y₀ = 0 := frontier_zero hφ.continuous hy0
  have hmn : IsMinOn (fun y => ‖y - x₀‖ ^ 2) {y | φ y = φ y₀} y₀ := by
    intro y hy
    simp only [Set.mem_setOf_eq, hφ0] at hy
    have hyF : y ∈ frontier (omega φ) := by rw [← hfr]; exact hy
    have h1 : infDist x₀ (frontier (omega φ)) ≤ dist x₀ y := infDist_le_dist_of_mem hyF
    rw [← hmin, dist_eq_norm] at h1
    simp only [Set.mem_setOf_eq]
    rw [← norm_neg (y₀ - x₀), ← norm_neg (y - x₀), neg_sub, neg_sub]
    gcongr
  have hext : IsLocalExtrOn (fun y => ‖y - x₀‖ ^ 2) {y | φ y = φ y₀} y₀ :=
    Or.inl hmn.localize
  have hf' : HasStrictFDerivAt φ (fderiv ℝ φ y₀) y₀ :=
    hφ.contDiffAt.hasStrictFDerivAt (by norm_num)
  have hg' : HasStrictFDerivAt (fun y => ‖y - x₀‖ ^ 2)
      ((2 • innerSL ℝ (y₀ - x₀)).comp (ContinuousLinearMap.id ℝ (EN N))) y₀ :=
    (hasStrictFDerivAt_norm_sq (y₀ - x₀)).comp y₀ ((hasStrictFDerivAt_id y₀).sub_const x₀)
  obtain ⟨a, b, hab, h⟩ := hext.exists_multipliers_of_hasStrictFDerivAt_1d hf' hg'
  have hh : ∀ k : EN N, a * fderiv ℝ φ y₀ k + b * (2 * inner ℝ (y₀ - x₀) k) = 0 := by
    intro k
    have := congrArg (fun F => F k) h
    simp [two_smul, inner_sub_left] at this ⊢
    linarith
  have ha : a ≠ 0 := by
    intro ha0
    have hb : b ≠ 0 := by
      intro hb0; exact hab (by rw [ha0, hb0]; rfl)
    have := hh (y₀ - x₀)
    rw [ha0, zero_mul, zero_add, real_inner_self_eq_norm_sq] at this
    have h2 : ‖y₀ - x₀‖ ^ 2 = 0 := by
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hb
      · linarith
    have : y₀ - x₀ = 0 := by simpa using h2
    exact hne (sub_eq_zero.mp this).symm
  refine ⟨-(2 * b) / a, fun k => ?_⟩
  have := hh k
  field_simp
  linarith

/-- on which side of `x₀` the function increases -/
lemma side {φ : EN N → ℝ} (hφ : ContDiff ℝ 1 φ) {x₀ y₀ : EN N} (hfr : φ ⁻¹' {0} = frontier (omega φ))
    (hy0 : y₀ ∈ frontier (omega φ)) (hmin : ‖x₀ - y₀‖ = infDist x₀ (frontier (omega φ)))
    (hne : x₀ ≠ y₀) {κ : ℝ} (hκ0 : κ ≠ 0)
    (hκ : ∀ h : EN N, fderiv ℝ φ y₀ h = κ * inner ℝ (y₀ - x₀) h) : φ x₀ * κ < 0 := by
  have hφc := hφ.continuous
  have hφ0 : φ y₀ = 0 := frontier_zero hφc hy0
  set w := y₀ - x₀
  have hD : 0 < ‖w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
  have hx0 : φ x₀ ≠ 0 := by
    intro h
    have hxF : x₀ ∈ frontier (omega φ) := by rw [← hfr]; exact h
    have := infDist_zero_of_mem hxF
    rw [← hmin] at this
    exact hne (sub_eq_zero.mp (norm_eq_zero.mp this))
  by_contra hcon
  have hpos : 0 < φ x₀ * κ := lt_of_le_of_ne (not_lt.mp hcon)
    (Ne.symm (mul_ne_zero hx0 hκ0))
  have hε : 0 < |κ| * ‖w‖ / 2 := by positivity
  obtain ⟨δ, hδ, hu⟩ := unif hφ y₀ hε
  set s := min (1 / 2) (δ / (2 * ‖w‖))
  have hs : 0 < s := by positivity
  have hs1 : s < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hsw : s * ‖w‖ < δ := by
    have : s ≤ δ / (2 * ‖w‖) := min_le_right _ _
    have h2 : δ / (2 * ‖w‖) * ‖w‖ = δ / 2 := by field_simp
    nlinarith
  have hb : y₀ - s • w ∈ ball y₀ δ := by
    rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_pos hs]; exact hsw
  have e := hu y₀ (mem_ball_self hδ) _ hb
  rw [hφ0, sub_zero, sub_sub_cancel_left, map_neg, map_smul, smul_eq_mul, hκ,
    real_inner_self_eq_norm_sq, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hs] at e
  -- the value at y₀ - s w has the sign of -κ
  have hval : φ (y₀ - s • w) * κ < 0 := by
    set P := φ (y₀ - s • w)
    set X := P - -(s * (κ * ‖w‖ ^ 2))
    have hk2 : 0 < κ * κ := mul_self_pos.mpr hκ0
    have hXk : X * κ ≤ |κ| * ‖w‖ / 2 * (s * ‖w‖) * |κ| := by
      calc X * κ ≤ |X * κ| := le_abs_self _
        _ = |X| * |κ| := abs_mul _ _
        _ ≤ |κ| * ‖w‖ / 2 * (s * ‖w‖) * |κ| := by gcongr
    have hkk : |κ| * |κ| = κ * κ := abs_mul_abs_self κ
    have hPX : P * κ = X * κ - s * (κ * κ) * (‖w‖ * ‖w‖) := by simp only [X]; ring
    have hw2 : 0 < ‖w‖ * ‖w‖ := mul_pos hD hD
    have : |κ| * ‖w‖ / 2 * (s * ‖w‖) * |κ| = s * (κ * κ) * (‖w‖ * ‖w‖) / 2 := by
      rw [← hkk]; ring
    have hpos2 : 0 < s * (κ * κ) * (‖w‖ * ‖w‖) := by positivity
    linarith
  have hprod : φ (x₀ + (0:ℝ) • w) * φ (x₀ + (1 - s) • w) < 0 := by
    rw [zero_smul, add_zero]
    have : x₀ + (1 - s) • w = y₀ - s • w := by
      simp only [w, sub_smul, one_smul]; abel
    rw [this]
    have hk2 : 0 < κ * κ := mul_self_pos.mpr hκ0
    by_contra hc; rw [not_lt] at hc
    nlinarith
  obtain ⟨r, hr, hrF⟩ := cross hφc x₀ w hprod
  rw [Set.uIcc_of_le (by linarith)] at hr
  have h1 := infDist_le_dist_of_mem hrF (x := x₀)
  rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hr.1, ← hmin] at h1
  have : r * ‖w‖ < ‖w‖ := by nlinarith [hr.2]
  rw [← norm_neg (x₀ - y₀), neg_sub] at h1
  linarith

/-- near-closest points of the perturbed frontier are near `y₀` -/
lemma conv {φ ψ : EN N → ℝ} (hφc : Continuous φ) (hψc : Continuous ψ) {x₀ y₀ : EN N}
    (hfr : φ ⁻¹' {0} = frontier (omega φ))
    (huniq : ∀ y, y ∈ frontier (omega φ) → ‖x₀ - y‖ = infDist x₀ (frontier (omega φ)) → y = y₀)
    (hmin : ‖x₀ - y₀‖ = infDist x₀ (frontier (omega φ))) {M : ℝ} (hM : ∀ x, |ψ x| < M)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c0 > 0, ∀ (θ : ℝ) (y : EN N), y ∈ frontier (omega (fun z => φ z + θ * ψ z)) →
      ‖x₀ - y‖ < ‖x₀ - y₀‖ + c0 → |θ| * M < c0 → ‖y - y₀‖ < ε := by
  set D := ‖x₀ - y₀‖
  set K := closedBall x₀ (D + 1) ∩ {y | ε ≤ ‖y - y₀‖}
  have hK : IsCompact K := (isCompact_closedBall x₀ (D + 1)).inter_right
    (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
  set F : EN N → ℝ := fun y => max |φ y| (‖x₀ - y‖ - D)
  have hF : Continuous F := (hφc.abs).max ((continuous_const.sub continuous_id).norm.sub continuous_const)
  have hFpos : ∀ y ∈ K, 0 < F y := by
    intro y hy
    by_contra hcon
    rw [not_lt] at hcon
    have h1 : |φ y| ≤ 0 := (le_max_left _ _).trans hcon
    have h2 : ‖x₀ - y‖ - D ≤ 0 := (le_max_right _ _).trans hcon
    have hy0 : φ y = 0 := abs_nonpos_iff.mp h1
    have hyF : y ∈ frontier (omega φ) := by rw [← hfr]; exact hy0
    have h3 : infDist x₀ (frontier (omega φ)) ≤ ‖x₀ - y‖ := by
      rw [← dist_eq_norm]; exact infDist_le_dist_of_mem hyF
    have : y = y₀ := huniq y hyF (le_antisymm (by rw [← hmin]; linarith) h3)
    have := hy.2
    simp only [Set.mem_setOf_eq] at this
    rw [‹y = y₀›, sub_self, norm_zero] at this
    linarith
  obtain ⟨c1, hc1, hc1K⟩ : ∃ c1 > 0, ∀ y ∈ K, c1 ≤ F y := by
    rcases K.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun y hy => by rw [he] at hy; exact absurd hy (Set.notMem_empty y)⟩
    · obtain ⟨m, hm, hmin'⟩ := hK.exists_isMinOn hne hF.continuousOn
      exact ⟨F m, hFpos m hm, fun y hy => hmin' hy⟩
  refine ⟨min 1 c1, by positivity, fun θ y hy h1 h2 => ?_⟩
  by_contra hcon
  rw [not_lt] at hcon
  have hyK : y ∈ K := by
    refine ⟨?_, hcon⟩
    rw [mem_closedBall, dist_comm, dist_eq_norm]
    linarith [min_le_left 1 c1]
  have hg : Continuous (fun z => φ z + θ * ψ z) := hφc.add (continuous_const.mul hψc)
  have hz := frontier_zero hg hy
  have hφy : |φ y| < c1 := by
    have : φ y = -(θ * ψ y) := by linarith
    rw [this, abs_neg, abs_mul]
    have hMp : 0 ≤ M := (abs_nonneg _).trans (hM y).le
    calc |θ| * |ψ y| ≤ |θ| * M := mul_le_mul_of_nonneg_left (hM y).le (abs_nonneg _)
      _ < min 1 c1 := h2
      _ ≤ c1 := min_le_right _ _
  have hd : ‖x₀ - y‖ - D < c1 := by linarith [min_le_right 1 c1]
  have : F y < c1 := max_lt hφy hd
  linarith [hc1K y hyK]


/-- first-order expansion of the unsigned distance when `x₀ ≠ y₀` -/
lemma off_est {φ ψ : EN N → ℝ} (hφ : ContDiff ℝ 1 φ) (hψc : Continuous ψ) {x₀ y₀ : EN N}
    (hfr : φ ⁻¹' {0} = frontier (omega φ))
    (huniq : ∀ y, y ∈ frontier (omega φ) → ‖x₀ - y‖ = infDist x₀ (frontier (omega φ)) → y = y₀)
    (hy0 : y₀ ∈ frontier (omega φ)) (hmin : ‖x₀ - y₀‖ = infDist x₀ (frontier (omega φ)))
    (hne : x₀ ≠ y₀) {M : ℝ} (hM : ∀ x, |ψ x| < M) {κ : ℝ} (hκ0 : κ ≠ 0)
    (hκ : ∀ h : EN N, fderiv ℝ φ y₀ h = κ * inner ℝ (y₀ - x₀) h) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ θ : ℝ, |θ| < δ →
      |infDist x₀ (frontier (omega (fun z => φ z + θ * ψ z))) -
        (‖x₀ - y₀‖ - θ * (ψ y₀ / (κ * ‖y₀ - x₀‖ ^ 2)) * ‖x₀ - y₀‖)| ≤ η * |θ| := by
  have hφc := hφ.continuous
  set L := fderiv ℝ φ y₀
  set w := y₀ - x₀
  set D := ‖x₀ - y₀‖
  have hDw : ‖w‖ = D := norm_sub_rev _ _
  have hD : 0 < D := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  set c := L w
  have hcw : c = κ * ‖w‖ ^ 2 := by simp only [c, hκ, real_inner_self_eq_norm_sq]
  have hc : c ≠ 0 := by rw [hcw]; exact mul_ne_zero hκ0 (pow_ne_zero 2 (by rw [hDw]; exact hD.ne'))
  rw [← hcw]
  set G0 := ψ y₀ / c
  have hca : 0 < |c| := abs_pos.mpr hc
  set η1 := η / (3 * D + 3)
  have hη1 : 0 < η1 := by positivity
  -- upper bound
  obtain ⟨δu, hδu, hup⟩ := upper hφ hψc hy0 hc hη1
  -- uniform estimate
  set ε2 := η1 * |c| / (4 * ((|G0| + 2 * η1) * (D + 1)))
  have hε2 : 0 < ε2 := by positivity
  have hA1 : |G0| + 2 * η1 ≠ 0 := by positivity
  have hD1 : D + 1 ≠ 0 := by positivity
  obtain ⟨δ1, hδ1, hu⟩ := unif hφ y₀ hε2
  -- continuity of the ratio and of the slope
  set G : EN N → ℝ := fun y => ψ y / L (y - x₀)
  have hLc : Continuous fun y => L (y - x₀) := L.continuous.comp (continuous_id.sub continuous_const)
  have hGc : ContinuousAt G y₀ :=
    (hψc.continuousAt).div hLc.continuousAt (by show L (y₀ - x₀) ≠ 0; exact hc)
  obtain ⟨εG, hεG, hG⟩ := continuousAt_iff.mp hGc η1 hη1
  obtain ⟨εL, hεL, hLy⟩ := continuousAt_iff.mp hLc.continuousAt (|c| / 2) (by positivity)
  set ε1 := min (δ1 / 2) (min (min εG εL) (η1 / (|G0| + 1)))
  have hε1 : 0 < ε1 := by positivity
  obtain ⟨c0, hc0, hconv⟩ := conv hφc hψc hfr huniq hmin hM hε1
  set B := (|G0| + 2 * η1 + 1) * (D + 1) + (|M| + 1)
  have hB : 0 < B := by positivity
  refine ⟨min δu (min c0 (min (1 / 2) (δ1 / 2)) / B), by positivity, fun θ hθ => ?_⟩
  have hθu : |θ| < δu := lt_of_lt_of_le hθ (min_le_left _ _)
  have hθB : |θ| * B < min c0 (min (1 / 2) (δ1 / 2)) :=
    (lt_div_iff₀ hB).mp (lt_of_lt_of_le hθ (min_le_right _ _))
  have hθB1 : |θ| * B < c0 := lt_of_lt_of_le hθB (min_le_left _ _)
  have hθB2 : |θ| * B < 1 / 2 :=
    lt_of_lt_of_le hθB ((min_le_right _ _).trans (min_le_left _ _))
  have hθB3 : |θ| * B < δ1 / 2 :=
    lt_of_lt_of_le hθB ((min_le_right _ _).trans (min_le_right _ _))
  have hθ0 : 0 ≤ |θ| := abs_nonneg θ
  have hG0B : (|G0| + 2 * η1) * (D + 1) ≤ B := by
    simp only [B]; nlinarith [abs_nonneg G0, abs_nonneg M]
  have hMB : M ≤ B := by
    simp only [B]; nlinarith [abs_nonneg G0, le_abs_self M]
  have hG1B : |G0| + 2 * η1 ≤ B := by
    have : |G0| + 2 * η1 ≤ (|G0| + 2 * η1) * (D + 1) := by nlinarith [abs_nonneg G0]
    linarith
  have hGDB : (|G0| + η1) * D ≤ B := by
    have : (|G0| + η1) * D ≤ (|G0| + 2 * η1) * (D + 1) := by nlinarith [abs_nonneg G0]
    linarith
  set g := fun z => φ z + θ * ψ z
  have hg : Continuous g := hφc.add (continuous_const.mul hψc)
  set Dθ := infDist x₀ (frontier (omega g))
  -- the upper bound
  obtain ⟨t, ht, htF⟩ := hup θ hθu
  have ht' : |t| ≤ |θ| * (|G0| + η1) := by
    have h1 : |θ * ψ y₀ / c| = |θ| * |G0| := by
      rw [abs_div, abs_mul, mul_div_assoc, ← abs_div]
    calc |t| = |(t + θ * ψ y₀ / c) - θ * ψ y₀ / c| := by ring_nf
      _ ≤ |t + θ * ψ y₀ / c| + |θ * ψ y₀ / c| := abs_sub _ _
      _ ≤ η1 * |θ| + |θ| * |G0| := by rw [h1]; linarith
      _ = |θ| * (|G0| + η1) := by ring
  have ht1 : |t| < 1 / 2 := by
    have : |θ| * (|G0| + η1) ≤ |θ| * B := by
      apply mul_le_mul_of_nonneg_left _ hθ0; linarith
    linarith
  have hzd : ‖x₀ - (y₀ + t • w)‖ = (1 + t) * D := by
    have : x₀ - (y₀ + t • w) = -((1 + t) • w) := by
      simp only [w, add_smul, one_smul]; abel
    rw [this, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [abs_le.mp ht1.le]),
      hDw]
  have hup1 : Dθ ≤ (1 + t) * D := by
    rw [← hzd, ← dist_eq_norm]; exact infDist_le_dist_of_mem htF
  -- the closest point of the perturbed frontier
  have hne' : (frontier (omega g)).Nonempty := ⟨_, htF⟩
  obtain ⟨y, hyF, hyd⟩ := isClosed_frontier.exists_infDist_eq_dist hne' x₀
  rw [dist_eq_norm] at hyd
  have hyd' : Dθ = ‖x₀ - y‖ := hyd
  have hDθ1 : Dθ ≤ D + |θ| * B := by
    have h1 : t * D ≤ |t| * D := mul_le_mul_of_nonneg_right (le_abs_self t) hD.le
    have h2 : |t| * D ≤ |θ| * ((|G0| + η1) * D) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ht' hD.le
    have h3 : |θ| * ((|G0| + η1) * D) ≤ |θ| * B := mul_le_mul_of_nonneg_left hGDB hθ0
    have e : (1 + t) * D = D + t * D := by ring
    linarith
  have hyy : ‖y - y₀‖ < ε1 := by
    refine hconv θ y hyF ?_ ?_
    · rw [← hyd]; linarith
    · calc |θ| * M ≤ |θ| * B := mul_le_mul_of_nonneg_left hMB hθ0
        _ < c0 := hθB1
  have hyδ : ‖y - y₀‖ < δ1 / 2 := lt_of_lt_of_le hyy (min_le_left _ _)
  have hyG : ‖y - y₀‖ < εG := lt_of_lt_of_le hyy ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hyL : ‖y - y₀‖ < εL := lt_of_lt_of_le hyy ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hyη : ‖y - y₀‖ < η1 / (|G0| + 1) := lt_of_lt_of_le hyy ((min_le_right _ _).trans (min_le_right _ _))
  have hGy : |G y - G0| < η1 := by
    have := hG (by rw [dist_eq_norm]; exact hyG)
    rwa [Real.dist_eq] at this
  set w' := y - x₀
  set c' := L w'
  have hc'c : |c' - c| < |c| / 2 := by
    have := hLy (by rw [dist_eq_norm]; exact hyL)
    rwa [Real.dist_eq] at this
  have hc'a : |c| / 2 < |c'| := by
    have := abs_sub_abs_le_abs_sub c c'
    rw [abs_sub_comm] at this; linarith
  have hc' : c' ≠ 0 := by intro h; rw [h, abs_zero] at hc'a; linarith
  have hw' : ‖w'‖ = Dθ := by rw [hyd']; exact norm_sub_rev _ _
  have hDθ1' : Dθ ≤ D + 1 := by linarith
  have hyz : φ y = -(θ * ψ y) := by
    have := frontier_zero hg hyF; simp only [g] at this; linarith
  set s0 := θ * G y
  have hs0c : s0 * c' = θ * ψ y := by
    change θ * (ψ y / c') * c' = θ * ψ y; field_simp
  set ρ := η1 * |θ|
  by_cases hθz : θ = 0
  · -- θ = 0: both distances agree
    subst hθz
    have : g = φ := gfun_zero φ ψ
    simp only [zero_mul, sub_zero, abs_zero, mul_zero]
    rw [show Dθ = infDist x₀ (frontier (omega φ)) by simp only [Dθ, this], ← hmin]
    simp
  have hρ : 0 < ρ := by have := abs_pos.mpr hθz; positivity
  have hGyb : |G y| ≤ |G0| + η1 := by
    have := abs_sub_abs_le_abs_sub (G y) G0; linarith
  have hs0b : |s0| ≤ |θ| * (|G0| + η1) := by
    simp only [s0]; rw [abs_mul]; exact mul_le_mul_of_nonneg_left hGyb hθ0
  have est : ∀ r : ℝ, |r - s0| ≤ ρ →
      |φ (y + r • w') - (r - s0) * c'| ≤ ρ * |c'| / 2 := by
    intro r hr
    have hrb : |r| ≤ |θ| * (|G0| + 2 * η1) := by
      calc |r| = |(r - s0) + s0| := by ring_nf
        _ ≤ |r - s0| + |s0| := abs_add_le _ _
        _ ≤ ρ + |θ| * (|G0| + η1) := by linarith
        _ = |θ| * (|G0| + 2 * η1) := by simp only [ρ]; ring
    have hrw : ‖r • w'‖ ≤ |θ| * ((|G0| + 2 * η1) * (D + 1)) := by
      rw [norm_smul, Real.norm_eq_abs, hw', ← mul_assoc]
      exact mul_le_mul hrb hDθ1' infDist_nonneg (by positivity)
    have hrw2 : ‖r • w'‖ < δ1 / 2 := by
      have : |θ| * ((|G0| + 2 * η1) * (D + 1)) ≤ |θ| * B := mul_le_mul_of_nonneg_left hG0B hθ0
      linarith
    have hb1 : y ∈ ball y₀ δ1 := by rw [mem_ball, dist_eq_norm]; linarith
    have hb2 : y + r • w' ∈ ball y₀ δ1 := by
      rw [mem_ball, dist_eq_norm]
      calc ‖y + r • w' - y₀‖ = ‖(y - y₀) + r • w'‖ := by congr 1; abel
        _ ≤ ‖y - y₀‖ + ‖r • w'‖ := norm_add_le _ _
        _ < δ1 := by linarith
    have e := hu y hb1 _ hb2
    rw [add_sub_cancel_left, map_smul, smul_eq_mul] at e
    have key : φ (y + r • w') - (r - s0) * c' = φ (y + r • w') - φ y - r * c' := by
      rw [sub_mul, hs0c, hyz]; ring
    rw [key]
    calc |φ (y + r • w') - φ y - r * c'| ≤ ε2 * ‖r • w'‖ := e
      _ ≤ ε2 * (|θ| * ((|G0| + 2 * η1) * (D + 1))) := mul_le_mul_of_nonneg_left hrw hε2.le
      _ = ρ * |c| / 4 := by
          simp only [ε2, ρ]; field_simp
      _ ≤ ρ * |c'| / 2 := by
          have := mul_le_mul_of_nonneg_left hc'a.le hρ.le; linarith
  obtain ⟨s, hs, hsF⟩ := root hφc y w' hc' hρ
    (by have := est (s0 - ρ) (by simp [abs_of_pos hρ]); convert this using 3; ring)
    (by have := est (s0 + ρ) (by simp [abs_of_pos hρ]); convert this using 3; ring)
  have hsb : |s| < 1 / 2 := by
    have : |s| ≤ |θ| * (|G0| + 2 * η1) := by
      calc |s| = |(s - s0) + s0| := by ring_nf
        _ ≤ |s - s0| + |s0| := abs_add_le _ _
        _ ≤ ρ + |θ| * (|G0| + η1) := by linarith
        _ = |θ| * (|G0| + 2 * η1) := by simp only [ρ]; ring
    have h2 : |θ| * (|G0| + 2 * η1) ≤ |θ| * B := mul_le_mul_of_nonneg_left hG1B hθ0
    linarith
  have hlow : D ≤ (1 + s) * Dθ := by
    have h1 := infDist_le_dist_of_mem hsF (x := x₀)
    rw [← hmin, dist_eq_norm] at h1
    have : x₀ - (y + s • w') = -((1 + s) • w') := by
      simp only [w', add_smul, one_smul]; abel
    rw [this, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [abs_le.mp hsb.le]), hw'] at h1
    exact h1
  -- combine
  have hsG : |s - θ * G0| ≤ 2 * ρ := by
    calc |s - θ * G0| = |(s - s0) + θ * (G y - G0)| := by simp only [s0]; ring_nf
      _ ≤ |s - s0| + |θ| * |G y - G0| := by rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ ρ + |θ| * η1 := by gcongr
      _ = 2 * ρ := by simp only [ρ]; ring
  have hDD : |Dθ - D| ≤ ‖y - y₀‖ := by
    rw [hyd']
    have := abs_norm_sub_norm_le (x₀ - y) (x₀ - y₀)
    rwa [show x₀ - y - (x₀ - y₀) = -(y - y₀) by abel, norm_neg] at this
  have hfin1 : Dθ - (D - θ * G0 * D) ≤ η1 * |θ| * D := by
    have : t * D ≤ -(θ * G0) * D + η1 * |θ| * D := by
      have h1 : t ≤ -(θ * G0) + η1 * |θ| := by
        have := (abs_le.mp ht).2
        have h2 : θ * ψ y₀ / c = θ * G0 := by simp only [G0]; ring
        linarith
      have := mul_le_mul_of_nonneg_right h1 hD.le
      linarith [show (-(θ * G0) + η1 * |θ|) * D = -(θ * G0) * D + η1 * |θ| * D by ring]
    have e : (1 + t) * D = D + t * D := by ring
    linarith
  have hfin2 : (D - θ * G0 * D) - Dθ ≤ 2 * ρ * (D + 1) + η1 * |θ| := by
    have h1 : (D - θ * G0 * D) - Dθ ≤ (s - θ * G0) * Dθ + θ * G0 * (Dθ - D) := by
      have e1 : (1 + s) * Dθ = Dθ + s * Dθ := by ring
      have e2 : (s - θ * G0) * Dθ + θ * G0 * (Dθ - D) = s * Dθ - θ * G0 * D := by ring
      linarith only [e1, e2, hlow]
    have h2 : (s - θ * G0) * Dθ ≤ 2 * ρ * (D + 1) := by
      calc (s - θ * G0) * Dθ ≤ |s - θ * G0| * Dθ :=
            mul_le_mul_of_nonneg_right (le_abs_self _) infDist_nonneg
        _ ≤ 2 * ρ * (D + 1) := mul_le_mul hsG hDθ1' infDist_nonneg (by positivity)
    have h3 : θ * G0 * (Dθ - D) ≤ η1 * |θ| := by
      calc θ * G0 * (Dθ - D) ≤ |θ * G0 * (Dθ - D)| := le_abs_self _
        _ = |θ| * (|G0| * |Dθ - D|) := by rw [abs_mul, abs_mul]; ring
        _ ≤ |θ| * (|G0| * (η1 / (|G0| + 1))) := by
            gcongr; exact hDD.trans hyη.le
        _ ≤ |θ| * η1 := by
            gcongr
            have h4 : |G0| / (|G0| + 1) ≤ 1 := by
              rw [div_le_one (by positivity)]; linarith only
            calc |G0| * (η1 / (|G0| + 1)) = η1 * (|G0| / (|G0| + 1)) := by ring
              _ ≤ η1 * 1 := mul_le_mul_of_nonneg_left h4 hη1.le
              _ = η1 := mul_one _
        _ = η1 * |θ| := by ring
    linarith
  rw [abs_le]
  have hη1d : η1 * (3 * D + 3) = η := by simp only [η1]; field_simp
  have hηθ : η * |θ| = ρ * (3 * D + 3) := by rw [← hη1d]; simp only [ρ]; ring
  have u1 : ρ * D ≤ ρ * (3 * D + 3) := mul_le_mul_of_nonneg_left (by linarith only [hD]) hρ.le
  have u2 : 2 * ρ * (D + 1) + ρ ≤ ρ * (3 * D + 3) := by
    have := mul_le_mul_of_nonneg_left (show 2 * D + 3 ≤ 3 * D + 3 by linarith only [hD]) hρ.le
    linarith only [this, show 2 * ρ * (D + 1) + ρ = ρ * (2 * D + 3) by ring]
  have hf1 : Dθ - (D - θ * G0 * D) ≤ ρ * D := hfin1
  have hf2 : (D - θ * G0 * D) - Dθ ≤ 2 * ρ * (D + 1) + ρ := hfin2
  constructor
  · linarith only [hf2, u2, hηθ]
  · linarith only [hf1, u1, hηθ]


lemma grad_norm (φ : EN N → ℝ) (y : EN N) : ‖gradient φ y‖ = ‖fderiv ℝ φ y‖ := by
  unfold gradient; exact LinearIsometryEquiv.norm_map _ _

lemma grad_apply (φ : EN N → ℝ) (y h : EN N) : fderiv ℝ φ y h = inner ℝ (gradient φ y) h := by
  unfold gradient; rw [InnerProductSpace.toDual_symm_apply]

/-- first-order expansion of the signed distance when `x₀` lies on the level set -/
lemma on_est {φ ψ : EN N → ℝ} (hφ : ContDiff ℝ 1 φ) (hψc : Continuous ψ) {x₀ : EN N}
    (hx0 : x₀ ∈ frontier (omega φ)) (hL : fderiv ℝ φ x₀ ≠ 0) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ θ : ℝ, |θ| < δ →
      |sd (fun z => φ z + θ * ψ z) x₀ - θ * (-ψ x₀ / ‖gradient φ x₀‖)| ≤ η * |θ| := by
  have hφc := hφ.continuous
  have hφ0 : φ x₀ = 0 := frontier_zero hφc hx0
  set L := fderiv ℝ φ x₀
  set g0 := gradient φ x₀
  set γ := ‖g0‖
  have hγL : γ = ‖L‖ := grad_norm φ x₀
  have hγ : 0 < γ := by rw [hγL]; exact norm_pos_iff.mpr hL
  have hLg : L g0 = γ ^ 2 := by
    rw [grad_apply, real_inner_self_eq_norm_sq]
  have hc : L g0 ≠ 0 := by rw [hLg]; positivity
  set P := |ψ x₀|
  set η1 := η / (γ + 1)
  have hη1 : 0 < η1 := by positivity
  have hη1γ : η1 * γ ≤ η := by
    simp only [η1]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  obtain ⟨δu, hδu, hup⟩ := upper hφ hψc hx0 hc hη1
  set ε := η * γ / (P / γ + η1 * γ + 2)
  have hε : 0 < ε := by positivity
  obtain ⟨δ1, hδ1, hu⟩ := unif hφ x₀ hε
  obtain ⟨δ2, hδ2, h2⟩ := continuous_iff.mp hψc x₀ ε hε
  set B := P / γ + η1 * γ + 1
  have hB : 0 < B := by positivity
  refine ⟨min δu (min δ1 δ2 / B), by positivity, fun θ hθ => ?_⟩
  have hθu : |θ| < δu := lt_of_lt_of_le hθ (min_le_left _ _)
  have hθB : |θ| * B < min δ1 δ2 := (lt_div_iff₀ hB).mp (lt_of_lt_of_le hθ (min_le_right _ _))
  have hθ0 : 0 ≤ |θ| := abs_nonneg θ
  set g := fun z => φ z + θ * ψ z
  have hg : Continuous g := hφc.add (continuous_const.mul hψc)
  set Dθ := infDist x₀ (frontier (omega g))
  obtain ⟨t, ht, htF⟩ := hup θ hθu
  have ht' : |t| ≤ |θ| * (P / γ ^ 2 + η1) := by
    have h1 : |θ * ψ x₀ / L g0| = |θ| * (P / γ ^ 2) := by
      rw [hLg, abs_div, abs_mul, abs_of_pos (by positivity : (0:ℝ) < γ ^ 2)]; ring
    calc |t| = |(t + θ * ψ x₀ / L g0) - θ * ψ x₀ / L g0| := by ring_nf
      _ ≤ |t + θ * ψ x₀ / L g0| + |θ * ψ x₀ / L g0| := abs_sub _ _
      _ ≤ η1 * |θ| + |θ| * (P / γ ^ 2) := by rw [h1]; linarith
      _ = |θ| * (P / γ ^ 2 + η1) := by ring
  have hup1 : Dθ ≤ |θ| * P / γ + η1 * γ * |θ| := by
    have h1 : Dθ ≤ ‖x₀ - (x₀ + t • g0)‖ := by
      rw [← dist_eq_norm]; exact infDist_le_dist_of_mem htF
    rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs] at h1
    have h2 : |t| * γ ≤ |θ| * (P / γ ^ 2 + η1) * γ := mul_le_mul_of_nonneg_right ht' hγ.le
    have h3 : |θ| * (P / γ ^ 2 + η1) * γ = |θ| * P / γ + η1 * γ * |θ| := by
      field_simp
    linarith
  have hDB : Dθ < min δ1 δ2 := by
    have : |θ| * P / γ + η1 * γ * |θ| ≤ |θ| * B := by
      simp only [B]
      have : |θ| * P / γ = |θ| * (P / γ) := by ring
      nlinarith
    linarith
  -- lower bound
  obtain ⟨y, hyF, hyd⟩ := isClosed_frontier.exists_infDist_eq_dist ⟨_, htF⟩ x₀
  rw [dist_eq_norm] at hyd
  have hyd' : Dθ = ‖x₀ - y‖ := hyd
  have hyx : ‖y - x₀‖ = Dθ := by rw [hyd']; exact norm_sub_rev _ _
  have hyb : y ∈ ball x₀ δ1 := by
    rw [mem_ball, dist_eq_norm, hyx]; exact lt_of_lt_of_le hDB (min_le_left _ _)
  have e := hu x₀ (mem_ball_self hδ1) y hyb
  rw [hφ0, sub_zero, hyx] at e
  have hLy : |L (y - x₀)| ≤ γ * Dθ := by
    rw [hγL, ← hyx, ← Real.norm_eq_abs]; exact L.le_opNorm _
  have hyz : φ y = -(θ * ψ y) := by
    have := frontier_zero hg hyF; simp only [g] at this; linarith
  have hψy : P - ε ≤ |ψ y| := by
    have := h2 y (by rw [dist_eq_norm, hyx]; exact lt_of_lt_of_le hDB (min_le_right _ _))
    rw [Real.dist_eq] at this
    have := abs_sub_abs_le_abs_sub (ψ x₀) (ψ y)
    rw [abs_sub_comm] at this
    simp only [P]; linarith
  have hlow : |θ| * (P - ε) ≤ (γ + ε) * Dθ := by
    have h1 : |φ y| ≤ ε * Dθ + γ * Dθ := by
      calc |φ y| = |(φ y - L (y - x₀)) + L (y - x₀)| := by ring_nf
        _ ≤ |φ y - L (y - x₀)| + |L (y - x₀)| := abs_add_le _ _
        _ ≤ ε * Dθ + γ * Dθ := add_le_add e hLy
    rw [hyz, abs_neg, abs_mul] at h1
    have := mul_le_mul_of_nonneg_left hψy hθ0
    linarith
  set A := |θ| * P / γ
  have hA1 : Dθ - A ≤ η * |θ| := by
    have := mul_le_mul_of_nonneg_right hη1γ hθ0
    simp only [A]; linarith
  have hA2 : A - Dθ ≤ η * |θ| := by
    -- γ (A - Dθ) = |θ| P - γ Dθ ≤ ε |θ| + ε Dθ
    have h1 : γ * (A - Dθ) ≤ ε * |θ| + ε * Dθ := by
      have : γ * A = |θ| * P := by simp only [A]; field_simp
      nlinarith
    have h2 : ε * Dθ ≤ ε * (|θ| * (P / γ + η1 * γ)) := by
      apply mul_le_mul_of_nonneg_left _ hε.le
      have : |θ| * P / γ + η1 * γ * |θ| = |θ| * (P / γ + η1 * γ) := by ring
      linarith
    have h3 : ε * |θ| + ε * (|θ| * (P / γ + η1 * γ)) ≤ η * γ * |θ| := by
      have : ε * (P / γ + η1 * γ + 2) = η * γ :=
        div_mul_cancel₀ (η * γ) (by positivity)
      nlinarith
    have : γ * (A - Dθ) ≤ γ * (η * |θ|) := by nlinarith
    exact le_of_mul_le_mul_left this hγ
  have hgx : g x₀ = θ * ψ x₀ := by simp only [g, hφ0, zero_add]
  have hAeq : A = |θ * ψ x₀| / γ := by simp only [A, P]; rw [abs_mul]
  rcases lt_trichotomy (θ * ψ x₀) 0 with hneg | hzero | hpos
  · rw [sd_neg hg x₀ (by rw [hgx]; exact hneg)]
    have : θ * (-ψ x₀ / γ) = A := by
      rw [hAeq, abs_of_neg hneg]; ring
    rw [this, abs_le]; constructor <;> linarith
  · have h0 : θ * (-ψ x₀ / γ) = 0 := by
      rw [mul_div_assoc', mul_neg, hzero, neg_zero, zero_div]
    rw [h0, sub_zero]
    have hA0 : A = 0 := by rw [hAeq, hzero, abs_zero, zero_div]
    exact (sd_abs (g := g) x₀).trans (by linarith)
  · rw [sd_pos x₀ (by rw [hgx]; exact hpos)]
    have : θ * (-ψ x₀ / γ) = -A := by
      rw [hAeq, abs_of_pos hpos]; ring
    rw [this, abs_le]; constructor <;> linarith


lemma hd_of_bound {f : ℝ → ℝ} {f' : ℝ}
    (h : ∀ η > 0, ∃ δ > 0, ∀ θ : ℝ, |θ| < δ → |f θ - f 0 - θ * f'| ≤ η * |θ|) :
    HasDerivAt f f' 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro η hη
  obtain ⟨δ, hδ, hb⟩ := h η hη
  filter_upwards [ball_mem_nhds (0 : ℝ) hδ] with θ hθ
  rw [mem_ball, dist_zero_right, Real.norm_eq_abs] at hθ
  simpa [zero_add, smul_eq_mul, Real.norm_eq_abs] using hb θ hθ

lemma sd_zero (φ ψ : EN N → ℝ) (x : EN N) :
    sd (fun z => φ z + (0:ℝ) * ψ z) x = sd φ x := by rw [gfun_zero]

lemma part_two_deriv {φ ψ : EN N → ℝ} {x₀ : EN N} (hφ : ContDiff ℝ 1 φ)
    (hfr : φ ⁻¹' {0} = frontier (omega φ))
    (hL : ∀ x ∈ frontier (omega φ), fderiv ℝ φ x ≠ 0)
    (huniq : ∃! y₀, y₀ ∈ frontier (omega φ) ∧
      ‖x₀ - y₀‖ = infDist x₀ (frontier (omega φ)))
    (hψ : ContDiff ℝ 1 ψ) (hM : ∃ M : ℝ, ∀ x, |ψ x| < M) (y₀ : EN N)
    (hy0 : y₀ ∈ frontier (omega φ)) (hmin : ‖x₀ - y₀‖ = infDist x₀ (frontier (omega φ))) :
    HasDerivAt (fun θ : ℝ => sd (fun z => φ z + θ * ψ z) x₀)
      (-ψ y₀ / ‖gradient φ y₀‖) 0 := by
  have hψc := hψ.continuous
  have hφc := hφ.continuous
  obtain ⟨M, hM⟩ := hM
  have huniq' : ∀ y, y ∈ frontier (omega φ) → ‖x₀ - y‖ = infDist x₀ (frontier (omega φ)) →
      y = y₀ := by
    intro y hy hy'
    obtain ⟨z, _, hz⟩ := huniq
    exact (hz y ⟨hy, hy'⟩).trans (hz y₀ ⟨hy0, hmin⟩).symm
  apply hd_of_bound
  intro η hη
  by_cases hxy : x₀ = y₀
  · subst hxy
    obtain ⟨δ, hδ, hb⟩ := on_est hφ hψc hy0 (hL _ hy0) hη
    refine ⟨δ, hδ, fun θ hθ => ?_⟩
    have h0 : sd (fun z => φ z + (0:ℝ) * ψ z) x₀ = 0 := by
      rw [sd_zero]; unfold sd OMA.S_mo_380071_c2.signedDist
      have : x₀ ∉ omega φ := by
        intro h; have : 0 < φ x₀ := h; rw [frontier_zero hφc hy0] at this; exact lt_irrefl _ this
      rw [if_neg this, if_pos hy0]
    simp only [h0, sub_zero]
    exact hb θ hθ
  obtain ⟨κ, hκ⟩ := lagr hφ hfr hy0 hmin hxy (hL _ hy0)
  have hκ0 : κ ≠ 0 := by
    intro h0; apply hL _ hy0; ext k; rw [hκ, h0, zero_mul]; rfl
  have hside := side hφ hfr hy0 hmin hxy hκ0 hκ
  set w := y₀ - x₀
  set D := ‖x₀ - y₀‖
  have hDw : ‖w‖ = D := norm_sub_rev _ _
  have hD : 0 < D := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hgrad : ‖gradient φ y₀‖ = |κ| * D := by
    rw [grad_norm]
    have : fderiv ℝ φ y₀ = κ • innerSL ℝ w := by
      ext k; rw [hκ]; simp only [ContinuousLinearMap.smul_apply, innerSL_apply_apply, smul_eq_mul]
    rw [this, norm_smul, innerSL_apply_norm, Real.norm_eq_abs, hDw]
  have hx0ne : φ x₀ ≠ 0 := by intro h; rw [h, zero_mul] at hside; exact lt_irrefl _ hside
  -- small θ keep the sign of the perturbed function at x₀
  have hMp : 0 ≤ M := (abs_nonneg _).trans (hM x₀).le
  obtain ⟨δ, hδ, hb⟩ := off_est hφ hψc hfr huniq' hy0 hmin hxy hM hκ0 hκ hη
  refine ⟨min δ (|φ x₀| / (M + 1)), by positivity, fun θ hθ => ?_⟩
  have hθ1 : |θ| < δ := lt_of_lt_of_le hθ (min_le_left _ _)
  have hθ2 : |θ| * (M + 1) < |φ x₀| :=
    (lt_div_iff₀ (by linarith)).mp (lt_of_lt_of_le hθ (min_le_right _ _))
  have hsmall : |θ * ψ x₀| < |φ x₀| := by
    rw [abs_mul]
    calc |θ| * |ψ x₀| ≤ |θ| * (M + 1) :=
          mul_le_mul_of_nonneg_left (by linarith [hM x₀]) (abs_nonneg θ)
      _ < |φ x₀| := hθ2
  have hb' := hb θ hθ1
  have hgc : ∀ τ : ℝ, Continuous (fun z => φ z + τ * ψ z) :=
    fun τ => hφc.add (continuous_const.mul hψc)
  have hw2 : ‖w‖ ^ 2 = D * D := by rw [hDw]; ring
  rcases lt_or_gt_of_ne hx0ne with hneg | hpos
  · -- x₀ outside: κ > 0
    have hκp : 0 < κ := by
      by_contra h; rw [not_lt] at h
      have := mul_nonneg_of_nonpos_of_nonpos hneg.le h; linarith
    have hg1 : φ x₀ + θ * ψ x₀ < 0 := by
      have := (abs_lt.mp hsmall); rw [abs_of_neg hneg] at this; linarith [this.2]
    rw [sd_neg (hgc θ) x₀ hg1, sd_zero, sd_neg hφc x₀ hneg, ← hmin]
    rw [hgrad, abs_of_pos hκp]
    have : θ * (-ψ y₀ / (κ * D)) = -(θ * (ψ y₀ / (κ * ‖w‖ ^ 2)) * D) := by
      rw [hw2]; field_simp
    rw [show infDist x₀ (frontier (omega (fun z => φ z + θ * ψ z))) - D - θ * (-ψ y₀ / (κ * D))
        = infDist x₀ (frontier (omega (fun z => φ z + θ * ψ z))) -
          (D - θ * (ψ y₀ / (κ * ‖w‖ ^ 2)) * D) by rw [this]; ring]
    exact hb'
  · -- x₀ inside: κ < 0
    have hκn : κ < 0 := by
      by_contra h; rw [not_lt] at h
      have := mul_nonneg hpos.le h; linarith
    have hg1 : 0 < φ x₀ + θ * ψ x₀ := by
      have := (abs_lt.mp hsmall); rw [abs_of_pos hpos] at this; linarith [this.1]
    rw [sd_pos x₀ hg1, sd_zero, sd_pos x₀ hpos, ← hmin]
    rw [hgrad, abs_of_neg hκn]
    have : θ * (-ψ y₀ / (-κ * D)) = θ * (ψ y₀ / (κ * ‖w‖ ^ 2)) * D := by
      rw [hw2]; field_simp
    rw [show -infDist x₀ (frontier (omega (fun z => φ z + θ * ψ z))) - -D - θ * (-ψ y₀ / (-κ * D))
        = -(infDist x₀ (frontier (omega (fun z => φ z + θ * ψ z))) -
          (D - θ * (ψ y₀ / (κ * ‖w‖ ^ 2)) * D)) by rw [this]; ring, abs_neg]
    exact hb'

theorem part_two :
    ∀ (N : ℕ), 0 < N →
      ∀ (φ ψ : EN N → ℝ) (x₀ : EN N),
        ContDiff ℝ 1 φ →
        Bornology.IsBounded (omega φ) →
        (frontier (omega φ)).Nonempty →
        φ ⁻¹' {0} = frontier (omega φ) →
        (∀ x ∈ frontier (omega φ), fderiv ℝ φ x ≠ 0) →
        (∃! y₀, y₀ ∈ frontier (omega φ) ∧
          ‖x₀ - y₀‖ = infDist x₀ (frontier (omega φ))) →
        ContDiff ℝ 1 ψ →
        (∃ M : ℝ, ∀ x, |ψ x| < M) →
        Filter.Tendsto (fun θ : ℝ => sd (fun z => φ z + θ * ψ z) x₀) (nhds 0)
            (nhds (sd φ x₀)) ∧
          ∀ y₀, y₀ ∈ frontier (omega φ) →
            ‖x₀ - y₀‖ = infDist x₀ (frontier (omega φ)) →
            HasDerivAt (fun θ : ℝ => sd (fun z => φ z + θ * ψ z) x₀)
              (-ψ y₀ / ‖gradient φ y₀‖) 0 := by
  intro N _ φ ψ x₀ hφ _ _ hfr hL huniq hψ hM
  refine ⟨?_, fun y₀ hy0 hmin => part_two_deriv hφ hfr hL huniq hψ hM y₀ hy0 hmin⟩
  obtain ⟨y₀, hy0, hmin⟩ := huniq.exists
  have hd := part_two_deriv hφ hfr hL huniq hψ hM y₀ hy0 hmin
  have := hd.continuousAt.tendsto
  rw [sd_zero] at this
  exact this

end OMA.P_mo_380071_c2

theorem OMA.solution : type_of% @OMA.S_mo_380071_c2.main :=
  ⟨OMA.P_mo_380071_c2.Parent.part_one, OMA.P_mo_380071_c2.part_two⟩
