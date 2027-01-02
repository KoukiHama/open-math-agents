import OMAStatements.S_mo_457329_c2
import Mathlib

/-!
The space of analytic associative operations, https://mathoverflow.net/questions/457329
Original theorem / partial answer: Credit: @pankajarm
Formal proof: Credit: @asieke

Proof overview:
1. For any real analytic associative operation `f` with an idempotent `e`, the translation
   homotopy `(x, y) ↦ f (x + s*e, y + s*e) - s*e` joins `f` to an operation `f₀` with `f₀(0, 0) = 0`.
2. The sections `R(x) = f₀(x, 0)` and `L(y) = f₀(0, y)` are real analytic idempotent maps on `ℝ`
   fixing `0`, hence by the intermediate value theorem and the identity principle for real analytic
   functions, each is either identically `0` or the identity map `id`.
3. Thus the Fréchet derivative of `f₀` at `(0, 0)` is `(x, y) ↦ a*x + b*y` with `a, b ∈ {0, 1}`.
   The scaling homotopy `(x, y) ↦ s⁻¹ * f₀(s*x, s*y)` (extended at `s = 0` by `a*x + b*y`) joins
   `f₀` inside `E` to `a*x + b*y`, using first-order differentiability at `(0, 0)` for uniform
   convergence on the unit disc as `s → 0⁺`.
4. Finally, the zero operation `(x, y) ↦ 0` is joined to `(x, y) ↦ x + y` inside `E` via the
   polynomial paths `s*x*y`, `(x + s)*(y + s) - s`, and `x + y + (1 - s)*x*y`.
-/

namespace Proof_mo_457329_c2

open OMA.S_mo_457329_c2

private lemma norm_le_one_of_mem_disc {p : ℝ × ℝ} (hp : p ∈ disc) : ‖p‖ ≤ 1 := by
  change p.1 ^ 2 + p.2 ^ 2 ≤ 1 at hp
  have h1 : p.1 ^ 2 ≤ 1 := by nlinarith [hp, sq_nonneg p.2]
  have h2 : p.2 ^ 2 ≤ 1 := by nlinarith [hp, sq_nonneg p.1]
  have ha1 : |p.1| ≤ 1 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have ha2 : |p.2| ≤ 1 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  rw [Prod.norm_def]
  exact max_le (by simpa [Real.norm_eq_abs] using ha1) (by simpa [Real.norm_eq_abs] using ha2)

private lemma isClosed_disc : IsClosed disc :=
  isClosed_le (by fun_prop) continuous_const

private lemma isCompact_disc : IsCompact disc :=
  (isCompact_closedBall (0 : ℝ × ℝ) 1).of_isClosed_subset isClosed_disc fun p hp => by
    simpa [Metric.mem_closedBall, dist_zero_right] using norm_le_one_of_mem_disc hp

private lemma measurableSet_disc : MeasurableSet disc :=
  isClosed_disc.measurableSet

private lemma analyticOnNhd_fst : AnalyticOnNhd ℝ (fun p : ℝ × ℝ => p.1) Set.univ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticOnNhd Set.univ

private lemma analyticOnNhd_snd : AnalyticOnNhd ℝ (fun p : ℝ × ℝ => p.2) Set.univ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).analyticOnNhd Set.univ

private lemma continuous_of_analyticOnNhd_univ {f : ℝ × ℝ → ℝ} (hf : AnalyticOnNhd ℝ f Set.univ) :
    Continuous f :=
  continuousOn_univ.mp hf.continuousOn

private lemma tendsto_dist1_of_uniform {γ : ℝ → ℝ × ℝ → ℝ} {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hcont : ∀ t ∈ Set.Icc (0 : ℝ) 1, Continuous (γ t))
    (hunif : ∀ ε > 0, ∀ᶠ t in nhdsWithin s (Set.Icc 0 1), ∀ p ∈ disc, |γ t p - γ s p| ≤ ε) :
    Filter.Tendsto (fun t => dist1 (γ t) (γ s)) (nhdsWithin s (Set.Icc 0 1)) (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  set M : ℝ := MeasureTheory.volume.real disc
  have hM : 0 ≤ M := MeasureTheory.measureReal_nonneg
  set ε : ℝ := η / (M + 1)
  have hε : 0 < ε := by positivity
  filter_upwards [hunif ε hε, self_mem_nhdsWithin] with t hbound ht
  have hnonneg : 0 ≤ dist1 (γ t) (γ s) :=
    MeasureTheory.setIntegral_nonneg measurableSet_disc fun _ _ => abs_nonneg _
  have hInt1 : MeasureTheory.IntegrableOn (fun p => |γ t p - γ s p|) disc MeasureTheory.volume :=
    ((hcont t ht).sub (hcont s hs)).abs.continuousOn.integrableOn_compact isCompact_disc
  have hInt2 : MeasureTheory.IntegrableOn (fun _ : ℝ × ℝ => ε) disc MeasureTheory.volume :=
    continuousOn_const.integrableOn_compact isCompact_disc
  have hle : dist1 (γ t) (γ s) ≤ M * ε := by
    calc dist1 (γ t) (γ s)
        = ∫ p in disc, |γ t p - γ s p| := rfl
      _ ≤ ∫ _ in disc, ε :=
          MeasureTheory.setIntegral_mono_on hInt1 hInt2 measurableSet_disc hbound
      _ = M * ε := by simp [M]
  have hlt : M * ε < η := by
    have hM1 : 0 < M + 1 := by linarith
    have : M * (η / (M + 1)) < (M + 1) * (η / (M + 1)) := by
      exact mul_lt_mul_of_pos_right (by linarith) hε
    rwa [mul_div_cancel₀ _ (ne_of_gt hM1)] at this
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  exact lt_of_le_of_lt hle hlt

private lemma tendsto_dist1_of_continuousOn {γ : ℝ → ℝ × ℝ → ℝ} {s : ℝ} {K : Set ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hKs : s ∈ K) (hK_compact : IsCompact K)
    (hK_mem : K ∈ nhdsWithin s (Set.Icc 0 1))
    (hcont : ∀ t ∈ Set.Icc (0 : ℝ) 1, Continuous (γ t))
    (hjoint : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => γ q.1 q.2) (K ×ˢ disc)) :
    Filter.Tendsto (fun t => dist1 (γ t) (γ s)) (nhdsWithin s (Set.Icc 0 1)) (nhds 0) := by
  refine tendsto_dist1_of_uniform hs hcont fun ε hε => ?_
  have huc : UniformContinuousOn (fun q : ℝ × (ℝ × ℝ) => γ q.1 q.2) (K ×ˢ disc) :=
    (hK_compact.prod isCompact_disc).uniformContinuousOn_of_continuous hjoint
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hdist⟩ := huc ε hε
  have hball : {t : ℝ | dist t s < δ} ∈ nhdsWithin s (Set.Icc 0 1) :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds s hδ)
  filter_upwards [hK_mem, hball] with t htK hts p hp
  have hq : dist (t, p) (s, p) < δ := by
    simpa [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using hts
  have hlt := hdist (t, p) ⟨htK, hp⟩ (s, p) ⟨hKs, hp⟩ hq
  rw [Real.dist_eq] at hlt
  exact le_of_lt hlt

private lemma joinedBy_of_continuousOn {γ : ℝ → ℝ × ℝ → ℝ} {f g : ℝ × ℝ → ℝ}
    (h0 : γ 0 = f) (h1 : γ 1 = g)
    (hE : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∈ E)
    (hjoint : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => γ q.1 q.2) (Set.Icc (0 : ℝ) 1 ×ˢ disc)) :
    JoinedBy E f g :=
  ⟨γ, h0, h1, hE, fun _ hs =>
    tendsto_dist1_of_continuousOn hs hs isCompact_Icc self_mem_nhdsWithin
      (fun t ht => continuous_of_analyticOnNhd_univ (hE t ht).1.1) hjoint⟩

private lemma joinedBy_symm {S : Set (ℝ × ℝ → ℝ)} {f g : ℝ × ℝ → ℝ}
    (h : JoinedBy S f g) : JoinedBy S g f := by
  rcases h with ⟨γ, h0, h1, hS, hcont⟩
  refine ⟨fun t => γ (1 - t), by simp [h1], by simp [h0], fun s hs => ?_, fun s hs => ?_⟩
  · exact hS (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
  · have h1s : 1 - s ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hmap : Filter.Tendsto (fun t : ℝ => 1 - t)
        (nhdsWithin s (Set.Icc 0 1)) (nhdsWithin (1 - s) (Set.Icc 0 1)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (((continuous_const.sub continuous_id).tendsto s).mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
    exact (hcont (1 - s) h1s).comp hmap

private lemma joinedBy_trans {S : Set (ℝ × ℝ → ℝ)} {f g h : ℝ × ℝ → ℝ}
    (h1 : JoinedBy S f g) (h2 : JoinedBy S g h) : JoinedBy S f h := by
  rcases h1 with ⟨γ₁, h10, h11, h1S, h1c⟩
  rcases h2 with ⟨γ₂, h20, h21, h2S, h2c⟩
  let γ : ℝ → ℝ × ℝ → ℝ := fun t => if t ≤ 1 / 2 then γ₁ (2 * t) else γ₂ (2 * t - 1)
  have hγ_half : γ (1 / 2) = g := by
    change (if (1 / 2 : ℝ) ≤ 1 / 2 then γ₁ (2 * (1 / 2)) else γ₂ (2 * (1 / 2) - 1)) = g
    norm_num [h11]
  refine ⟨γ, ?_, ?_, ?_, ?_⟩
  · change (if (0 : ℝ) ≤ 1 / 2 then γ₁ (2 * 0) else γ₂ (2 * 0 - 1)) = f
    norm_num [h10]
  · change (if (1 : ℝ) ≤ 1 / 2 then γ₁ (2 * 1) else γ₂ (2 * 1 - 1)) = h
    norm_num [h21]
  · intro s hs
    by_cases hle : s ≤ 1 / 2
    · simp only [γ, hle, ↓reduceIte]
      exact h1S (2 * s) ⟨by linarith [hs.1], by linarith⟩
    · simp only [γ, hle, ↓reduceIte]
      exact h2S (2 * s - 1) ⟨by linarith, by linarith [hs.2]⟩
  · intro s hs
    rcases lt_trichotomy s (1 / 2) with hlt | rfl | hgt
    · have hev : ∀ᶠ t in nhdsWithin s (Set.Icc 0 1), dist1 (γ t) (γ s) = dist1 (γ₁ (2 * t)) (γ₁ (2 * s)) := by
        have hIio : Set.Iio (1 / 2 : ℝ) ∈ nhdsWithin s (Set.Icc 0 1) :=
          nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hlt)
        filter_upwards [hIio] with t ht
        have ht' : t ≤ 1 / 2 := le_of_lt ht
        have hs' : s ≤ 1 / 2 := le_of_lt hlt
        simp only [γ, ht', hs', ↓reduceIte]
      rw [Filter.tendsto_congr' hev]
      have hmap : Filter.Tendsto (fun t : ℝ => 2 * t)
          (nhdsWithin s (Set.Icc 0 1)) (nhdsWithin (2 * s) (Set.Icc 0 1)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (((continuous_const.mul continuous_id).tendsto s).mono_left nhdsWithin_le_nhds) ?_
        have hIio : Set.Iio (1 / 2 : ℝ) ∈ nhdsWithin s (Set.Icc 0 1) :=
          nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hlt)
        filter_upwards [self_mem_nhdsWithin, hIio] with t ht htlt
        exact ⟨by linarith [ht.1], by linarith [Set.mem_Iio.mp htlt]⟩
      exact (h1c (2 * s) ⟨by linarith [hs.1], by linarith⟩).comp hmap
    · have hunion : Set.Icc (0 : ℝ) 1 = Set.Icc 0 (1 / 2) ∪ Set.Icc (1 / 2) 1 := by
        ext x; constructor
        · intro hx
          by_cases hle : x ≤ 1 / 2
          · exact Or.inl ⟨hx.1, hle⟩
          · exact Or.inr ⟨le_of_not_ge hle, hx.2⟩
        · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩) <;> exact ⟨by linarith, by linarith⟩
      rw [hunion, nhdsWithin_union, Filter.tendsto_sup]
      constructor
      · have hev : ∀ᶠ t in nhdsWithin (1 / 2 : ℝ) (Set.Icc 0 (1 / 2)),
            dist1 (γ t) (γ (1 / 2)) = dist1 (γ₁ (2 * t)) (γ₁ 1) := by
          filter_upwards [self_mem_nhdsWithin] with t ht
          have hle : t ≤ 1 / 2 := ht.2
          simp only [γ, hle, ↓reduceIte, hγ_half, h11]
        rw [Filter.tendsto_congr' hev]
        have hmap : Filter.Tendsto (fun t : ℝ => 2 * t)
            (nhdsWithin (1 / 2 : ℝ) (Set.Icc 0 (1 / 2))) (nhdsWithin 1 (Set.Icc 0 1)) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · have hlim : Filter.Tendsto (fun t : ℝ => 2 * t) (nhds (1 / 2 : ℝ)) (nhds (2 * (1 / 2))) :=
              (continuous_const.mul continuous_id).tendsto (1 / 2)
            norm_num at hlim
            exact hlim.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with t ht
            exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
        exact (h1c 1 ⟨by norm_num, le_rfl⟩).comp hmap
      · have hev : ∀ᶠ t in nhdsWithin (1 / 2 : ℝ) (Set.Icc (1 / 2) 1),
            dist1 (γ t) (γ (1 / 2)) = dist1 (γ₂ (2 * t - 1)) (γ₂ 0) := by
          filter_upwards [self_mem_nhdsWithin] with t ht
          have hγt : γ t = γ₂ (2 * t - 1) := by
            by_cases hle : t ≤ 1 / 2
            · have heq : t = 1 / 2 := le_antisymm hle ht.1
              subst heq
              rw [hγ_half]
              norm_num [h20]
            · simp only [γ, hle, ↓reduceIte]
          rw [hγt, hγ_half, h20]
        rw [Filter.tendsto_congr' hev]
        have hmap : Filter.Tendsto (fun t : ℝ => 2 * t - 1)
            (nhdsWithin (1 / 2 : ℝ) (Set.Icc (1 / 2) 1)) (nhdsWithin 0 (Set.Icc 0 1)) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · have hlim : Filter.Tendsto (fun t : ℝ => 2 * t - 1) (nhds (1 / 2 : ℝ)) (nhds (2 * (1 / 2) - 1)) :=
              ((continuous_const.mul continuous_id).sub continuous_const).tendsto (1 / 2)
            norm_num at hlim
            exact hlim.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with t ht
            exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
        exact (h2c 0 ⟨le_rfl, by norm_num⟩).comp hmap
    · have hev : ∀ᶠ t in nhdsWithin s (Set.Icc 0 1),
          dist1 (γ t) (γ s) = dist1 (γ₂ (2 * t - 1)) (γ₂ (2 * s - 1)) := by
        have hIoi : Set.Ioi (1 / 2 : ℝ) ∈ nhdsWithin s (Set.Icc 0 1) :=
          nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hgt)
        filter_upwards [hIoi] with t ht
        have ht' : ¬ t ≤ 1 / 2 := not_le.mpr ht
        have hs' : ¬ s ≤ 1 / 2 := not_le.mpr hgt
        simp only [γ, ht', hs', ↓reduceIte]
      rw [Filter.tendsto_congr' hev]
      have hmap : Filter.Tendsto (fun t : ℝ => 2 * t - 1)
          (nhdsWithin s (Set.Icc 0 1)) (nhdsWithin (2 * s - 1) (Set.Icc 0 1)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((((continuous_const.mul continuous_id).sub continuous_const).tendsto s).mono_left nhdsWithin_le_nhds) ?_
        have hIoi : Set.Ioi (1 / 2 : ℝ) ∈ nhdsWithin s (Set.Icc 0 1) :=
          nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hgt)
        filter_upwards [self_mem_nhdsWithin, hIoi] with t ht htgt
        exact ⟨by linarith [Set.mem_Ioi.mp htgt], by linarith [ht.2]⟩
      exact (h2c (2 * s - 1) ⟨by linarith, by linarith [hs.2]⟩).comp hmap

private lemma shift_mem_A {f : ℝ × ℝ → ℝ} (hf : f ∈ A) (a : ℝ) :
    (fun p : ℝ × ℝ => f (p.1 + a, p.2 + a) - a) ∈ A := by
  refine ⟨?_, ?_⟩
  · exact (hf.1.comp ((analyticOnNhd_fst.add analyticOnNhd_const).prod
      (analyticOnNhd_snd.add analyticOnNhd_const)) (Set.mapsTo_univ _ _)).sub analyticOnNhd_const
  · intro x y z
    simp only [sub_add_cancel]
    rw [hf.2]

private lemma joinedBy_shift {f : ℝ × ℝ → ℝ} (hf : f ∈ A) {e : ℝ} (he : f (e, e) = e) :
    JoinedBy E f (fun p => f (p.1 + e, p.2 + e) - e) := by
  let γ : ℝ → ℝ × ℝ → ℝ := fun s p => f (p.1 + s * e, p.2 + s * e) - s * e
  refine joinedBy_of_continuousOn (γ := γ) ?_ ?_ ?_ ?_
  · ext p; simp [γ]
  · ext p; simp [γ]
  · intro s _
    refine ⟨shift_mem_A hf (s * e), (1 - s) * e, ?_⟩
    have hsum : (1 - s) * e + s * e = e := by ring
    simp only [γ, hsum, he]
    ring
  · have hfcont : Continuous f := continuous_of_analyticOnNhd_univ hf.1
    have hcont : Continuous (fun q : ℝ × (ℝ × ℝ) => γ q.1 q.2) := by
      dsimp only [γ]
      exact (hfcont.comp ((continuous_fst.comp continuous_snd).add
        (continuous_fst.mul continuous_const) |>.prodMk
        ((continuous_snd.comp continuous_snd).add (continuous_fst.mul continuous_const)))).sub
        (continuous_fst.mul continuous_const)
    exact hcont.continuousOn

private lemma analytic_idempotent_eq_zero_or_id {g : ℝ → ℝ}
    (hg : AnalyticOnNhd ℝ g Set.univ) (hidem : ∀ x, g (g x) = g x) (h0 : g 0 = 0) :
    (∀ x, g x = 0) ∨ (∀ x, g x = x) := by
  by_cases hzero : ∀ x, g x = 0
  · exact Or.inl hzero
  · right
    push Not at hzero
    obtain ⟨x₀, hx₀⟩ := hzero
    have hcont : Continuous g := continuousOn_univ.mp hg.continuousOn
    have hpre : IsPreconnected (Set.range g) := by
      rw [← Set.image_univ]
      exact isPreconnected_univ.image g hcont.continuousOn
    have hfix : ∀ y ∈ Set.range g, g y = y := by
      rintro y ⟨x, rfl⟩
      exact hidem x
    rcases lt_or_gt_of_ne hx₀ with hlt | hgt
    · have hsub : Set.Icc (g x₀) 0 ⊆ Set.range g :=
        hpre.Icc_subset ⟨x₀, rfl⟩ ⟨0, h0⟩
      let z₀ : ℝ := g x₀ / 2
      have hz₀ : z₀ ∈ Set.Ioo (g x₀) 0 := ⟨by dsimp only [z₀]; linarith, by dsimp only [z₀]; linarith⟩
      have hev : g =ᶠ[nhds z₀] id := by
        filter_upwards [Ioo_mem_nhds hz₀.1 hz₀.2] with y hy
        exact hfix y (hsub (Set.Ioo_subset_Icc_self hy))
      intro x
      exact hg.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_id isPreconnected_univ
        (Set.mem_univ z₀) hev (Set.mem_univ x)
    · have hsub : Set.Icc 0 (g x₀) ⊆ Set.range g :=
        hpre.Icc_subset ⟨0, h0⟩ ⟨x₀, rfl⟩
      let z₀ : ℝ := g x₀ / 2
      have hz₀ : z₀ ∈ Set.Ioo 0 (g x₀) := ⟨by dsimp only [z₀]; linarith, by dsimp only [z₀]; linarith⟩
      have hev : g =ᶠ[nhds z₀] id := by
        filter_upwards [Ioo_mem_nhds hz₀.1 hz₀.2] with y hy
        exact hfix y (hsub (Set.Ioo_subset_Icc_self hy))
      intro x
      exact hg.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_id isPreconnected_univ
        (Set.mem_univ z₀) hev (Set.mem_univ x)

private def linCLM (a b : ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ

private lemma linCLM_apply (a b : ℝ) (p : ℝ × ℝ) : linCLM a b p = a * p.1 + b * p.2 := by
  simp [linCLM]

private lemma exists_fderiv_zero {f : ℝ × ℝ → ℝ} (hf : f ∈ A) (h0 : f (0, 0) = 0) :
    ∃ a b : ℝ, (a = 0 ∨ a = 1) ∧ (b = 0 ∨ b = 1) ∧ HasFDerivAt f (linCLM a b) (0, 0) := by
  have hR_an : AnalyticOnNhd ℝ (fun x : ℝ => f (x, 0)) Set.univ :=
    hf.1.comp (analyticOnNhd_id.prod analyticOnNhd_const) (Set.mapsTo_univ _ _)
  have hR_idem : ∀ x, f (f (x, 0), 0) = f (x, 0) := fun x => by rw [hf.2, h0]
  have hL_an : AnalyticOnNhd ℝ (fun y : ℝ => f (0, y)) Set.univ :=
    hf.1.comp (analyticOnNhd_const.prod analyticOnNhd_id) (Set.mapsTo_univ _ _)
  have hL_idem : ∀ y, f (0, f (0, y)) = f (0, y) := fun y => by rw [← hf.2, h0]
  have hR : ∃ a : ℝ, (a = 0 ∨ a = 1) ∧ ∀ x, f (x, 0) = a * x := by
    rcases analytic_idempotent_eq_zero_or_id hR_an hR_idem h0 with h | h
    · exact ⟨0, Or.inl rfl, fun x => by simp [h x]⟩
    · exact ⟨1, Or.inr rfl, fun x => by simp [h x]⟩
  have hL : ∃ b : ℝ, (b = 0 ∨ b = 1) ∧ ∀ y, f (0, y) = b * y := by
    rcases analytic_idempotent_eq_zero_or_id hL_an hL_idem h0 with h | h
    · exact ⟨0, Or.inl rfl, fun y => by simp [h y]⟩
    · exact ⟨1, Or.inr rfl, fun y => by simp [h y]⟩
  obtain ⟨a, ha, hRa⟩ := hR
  obtain ⟨b, hb, hLb⟩ := hL
  refine ⟨a, b, ha, hb, ?_⟩
  have hdiff : DifferentiableAt ℝ f (0, 0) := (hf.1 (0, 0) (Set.mem_univ _)).differentiableAt
  have hD : HasFDerivAt f (fderiv ℝ f (0, 0)) (0, 0) := hdiff.hasFDerivAt
  set D : ℝ × ℝ →L[ℝ] ℝ := fderiv ℝ f (0, 0)
  have hD1 : D (1, 0) = a := by
    have hi1 : HasDerivAt (fun x : ℝ => (x, (0 : ℝ))) (1, (0 : ℝ)) 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    have hc1 : HasDerivAt (f ∘ fun x : ℝ => (x, (0 : ℝ))) (D (1, 0)) 0 :=
      HasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => (x, (0 : ℝ))) 0 hD hi1
    have hc2 : HasDerivAt (f ∘ fun x : ℝ => (x, (0 : ℝ))) a 0 := by
      have heq : (f ∘ fun x : ℝ => (x, (0 : ℝ))) = fun x => a * x := funext hRa
      rw [heq]
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul a
    exact hc1.unique hc2
  have hD2 : D (0, 1) = b := by
    have hi2 : HasDerivAt (fun y : ℝ => ((0 : ℝ), y)) ((0 : ℝ), 1) 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id (0 : ℝ))
    have hc1 : HasDerivAt (f ∘ fun y : ℝ => ((0 : ℝ), y)) (D (0, 1)) 0 := hD.comp_hasDerivAt 0 hi2
    have hc2 : HasDerivAt (f ∘ fun y : ℝ => ((0 : ℝ), y)) b 0 := by
      have heq : (f ∘ fun y : ℝ => ((0 : ℝ), y)) = fun y => b * y := funext hLb
      rw [heq]
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul b
    exact hc1.unique hc2
  have hDeq : D = linCLM a b := by
    refine ContinuousLinearMap.ext fun p => ?_
    have hp : p = p.1 • ((1 : ℝ), (0 : ℝ)) + p.2 • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    conv_lhs => rw [hp]
    rw [map_add, map_smul, map_smul, hD1, hD2, linCLM_apply]
    simp [smul_eq_mul, mul_comm]
  rwa [hDeq] at hD

private lemma joinedBy_scale {f : ℝ × ℝ → ℝ} (hf : f ∈ A) (h0 : f (0, 0) = 0)
    {a b : ℝ} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
    (hD : HasFDerivAt f (linCLM a b) (0, 0)) :
    JoinedBy E (fun p => a * p.1 + b * p.2) f := by
  let γ : ℝ → ℝ × ℝ → ℝ := fun s p => if s = 0 then a * p.1 + b * p.2 else s⁻¹ * f (s * p.1, s * p.2)
  have hE : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∈ E := by
    intro s _
    by_cases hs : s = 0
    · refine ⟨⟨?_, ?_⟩, 0, ?_⟩
      · have hfun : γ s = fun p => a * p.1 + b * p.2 := by ext p; simp [γ, hs]
        rw [hfun]
        exact (analyticOnNhd_const.mul analyticOnNhd_fst).add
          (analyticOnNhd_const.mul analyticOnNhd_snd)
      · intro x y z
        simp only [γ, hs, ↓reduceIte]
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> ring
      · simp [γ, hs]
    · refine ⟨⟨?_, ?_⟩, 0, ?_⟩
      · have hfun : γ s = fun p => s⁻¹ * f (s * p.1, s * p.2) := by ext p; simp [γ, hs]
        rw [hfun]
        exact analyticOnNhd_const.mul (hf.1.comp
          ((analyticOnNhd_const.mul analyticOnNhd_fst).prod
            (analyticOnNhd_const.mul analyticOnNhd_snd)) (Set.mapsTo_univ _ _))
      · intro x y z
        simp only [γ, hs, ↓reduceIte, mul_inv_cancel_left₀ hs]
        rw [hf.2]
      · simp [γ, hs, h0]
  have hcont : ∀ t ∈ Set.Icc (0 : ℝ) 1, Continuous (γ t) :=
    fun t ht => continuous_of_analyticOnNhd_univ (hE t ht).1.1
  refine ⟨γ, by ext p; simp [γ], by ext p; simp [γ], hE, fun s hs => ?_⟩
  by_cases hs0 : s = 0
  · subst hs0
    refine tendsto_dist1_of_uniform hs hcont fun ε hε => ?_
    have ho := hD.isLittleO.bound hε
    rw [Metric.eventually_nhds_iff] at ho
    obtain ⟨δ, hδ, hbound⟩ := ho
    have hIio : Set.Iio δ ∈ nhdsWithin (0 : ℝ) (Set.Icc 0 1) :=
      nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hδ)
    filter_upwards [self_mem_nhdsWithin, hIio] with t ht htδ p hp
    by_cases ht0 : t = 0
    · simp [ht0, le_of_lt hε]
    · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      have hpnorm : ‖p‖ ≤ 1 := norm_le_one_of_mem_disc hp
      set q : ℝ × ℝ := (t * p.1, t * p.2)
      have hqnorm : ‖q‖ ≤ t := by
        have hqsmul : q = t • p := rfl
        rw [hqsmul, norm_smul, Real.norm_eq_abs, abs_of_pos htpos]
        exact mul_le_of_le_one_right (le_of_lt htpos) hpnorm
      have hqdist : dist q (0, 0) < δ := by
        rw [Prod.mk_zero_zero, dist_zero_right]
        exact lt_of_le_of_lt hqnorm htδ
      have hbq := hbound hqdist
      have h0' : f 0 = 0 := h0
      simp only [Prod.mk_zero_zero, h0', sub_zero, linCLM_apply, Real.norm_eq_abs] at hbq
      have hdiff : γ t p - γ 0 p = t⁻¹ * (f q - (a * q.1 + b * q.2)) := by
        simp only [γ, ht0, ↓reduceIte, q]
        field_simp [ht0]
      rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr htpos)]
      calc t⁻¹ * |f q - (a * q.1 + b * q.2)|
          ≤ t⁻¹ * (ε * ‖q‖) := mul_le_mul_of_nonneg_left hbq (inv_nonneg.mpr (le_of_lt htpos))
        _ ≤ t⁻¹ * (ε * t) := by
            gcongr
        _ = ε := by field_simp [ht0]
  · have hspos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
    let K : Set ℝ := Set.Icc (s / 2) 1
    have hKs : s ∈ K := ⟨by linarith, hs.2⟩
    have hK_mem : K ∈ nhdsWithin s (Set.Icc 0 1) := by
      have hIoi : Set.Ioi (s / 2) ∈ nhdsWithin s (Set.Icc 0 1) :=
        nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (show s / 2 < s by linarith))
      filter_upwards [self_mem_nhdsWithin, hIoi] with t ht htgt
      exact ⟨le_of_lt htgt, ht.2⟩
    have hfcont : Continuous f := continuous_of_analyticOnNhd_univ hf.1
    have hjoint : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => γ q.1 q.2) (K ×ˢ disc) := by
      have hcont' : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => q.1⁻¹ * f (q.1 * q.2.1, q.1 * q.2.2))
          (K ×ˢ disc) := by
        refine ContinuousOn.mul ?_ ?_
        · exact continuousOn_fst.inv₀ fun q hq => by
            have : s / 2 ≤ q.1 := hq.1.1
            linarith
        · exact (hfcont.comp ((continuous_fst.mul (continuous_fst.comp continuous_snd)).prodMk
            (continuous_fst.mul (continuous_snd.comp continuous_snd)))).continuousOn
      refine hcont'.congr fun q hq => ?_
      have hq0 : q.1 ≠ 0 := by
        have : s / 2 ≤ q.1 := hq.1.1
        linarith
      simp [γ, hq0]
    exact tendsto_dist1_of_continuousOn hs hKs isCompact_Icc hK_mem hcont hjoint

private lemma joinedBy_zero_mul :
    JoinedBy E (fun _ : ℝ × ℝ => (0 : ℝ)) (fun p : ℝ × ℝ => p.1 * p.2) := by
  refine joinedBy_of_continuousOn (γ := fun s p => s * p.1 * p.2)
    (by ext p; ring) (by ext p; ring) ?_ ?_
  · intro s _
    refine ⟨⟨?_, fun x y z => by ring⟩, 0, by ring⟩
    exact (analyticOnNhd_const.mul analyticOnNhd_fst).mul analyticOnNhd_snd
  · exact ((continuous_fst.mul (continuous_fst.comp continuous_snd)).mul
      (continuous_snd.comp continuous_snd)).continuousOn

private lemma joinedBy_mul_add_mul :
    JoinedBy E (fun p : ℝ × ℝ => p.1 * p.2) (fun p : ℝ × ℝ => p.1 + p.2 + p.1 * p.2) := by
  refine joinedBy_of_continuousOn (γ := fun s p => (p.1 + s) * (p.2 + s) - s)
    (by ext p; ring) (by ext p; ring) ?_ ?_
  · intro s _
    refine ⟨⟨?_, fun x y z => by ring⟩, -s, by ring⟩
    exact ((analyticOnNhd_fst.add analyticOnNhd_const).mul
      (analyticOnNhd_snd.add analyticOnNhd_const)).sub analyticOnNhd_const
  · exact ((((continuous_fst.comp continuous_snd).add continuous_fst).mul
      ((continuous_snd.comp continuous_snd).add continuous_fst)).sub continuous_fst).continuousOn

private lemma joinedBy_add_mul_add :
    JoinedBy E (fun p : ℝ × ℝ => p.1 + p.2 + p.1 * p.2) (fun p : ℝ × ℝ => p.1 + p.2) := by
  refine joinedBy_of_continuousOn (γ := fun s p => p.1 + p.2 + (1 - s) * p.1 * p.2)
    (by ext p; ring) (by ext p; ring) ?_ ?_
  · intro s _
    refine ⟨⟨?_, fun x y z => by ring⟩, 0, by ring⟩
    exact (analyticOnNhd_fst.add analyticOnNhd_snd).add
      ((analyticOnNhd_const.mul analyticOnNhd_fst).mul analyticOnNhd_snd)
  · exact (((continuous_fst.comp continuous_snd).add (continuous_snd.comp continuous_snd)).add
      (((continuous_const.sub continuous_fst).mul (continuous_fst.comp continuous_snd)).mul
        (continuous_snd.comp continuous_snd))).continuousOn

private lemma joinedBy_zero_add :
    JoinedBy E (fun _ : ℝ × ℝ => (0 : ℝ)) (fun p : ℝ × ℝ => p.1 + p.2) :=
  joinedBy_trans (joinedBy_trans joinedBy_zero_mul joinedBy_mul_add_mul) joinedBy_add_mul_add

end Proof_mo_457329_c2

theorem OMA.solution : type_of% @OMA.S_mo_457329_c2.main := by
  intro f hf
  rcases hf with ⟨hfA, e, he⟩
  let f₀ : ℝ × ℝ → ℝ := fun p => f (p.1 + e, p.2 + e) - e
  have hshift : OMA.S_mo_457329_c2.JoinedBy OMA.S_mo_457329_c2.E f f₀ :=
    Proof_mo_457329_c2.joinedBy_shift hfA he
  have hf₀A : f₀ ∈ OMA.S_mo_457329_c2.A := Proof_mo_457329_c2.shift_mem_A hfA e
  have hf₀0 : f₀ (0, 0) = 0 := by simp [f₀, he]
  obtain ⟨a, b, ha, hb, hD⟩ := Proof_mo_457329_c2.exists_fderiv_zero hf₀A hf₀0
  have hscale : OMA.S_mo_457329_c2.JoinedBy OMA.S_mo_457329_c2.E f₀ (fun p => a * p.1 + b * p.2) :=
    Proof_mo_457329_c2.joinedBy_symm (Proof_mo_457329_c2.joinedBy_scale hf₀A hf₀0 ha hb hD)
  have hcomb : OMA.S_mo_457329_c2.JoinedBy OMA.S_mo_457329_c2.E f (fun p => a * p.1 + b * p.2) :=
    Proof_mo_457329_c2.joinedBy_trans hshift hscale
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · left
    have hfun : (fun p : ℝ × ℝ => (0 : ℝ) * p.1 + (0 : ℝ) * p.2) = fun _ => 0 := by ext p; ring
    rw [hfun] at hcomb
    exact Proof_mo_457329_c2.joinedBy_trans hcomb Proof_mo_457329_c2.joinedBy_zero_add
  · right; right
    have hfun : (fun p : ℝ × ℝ => (0 : ℝ) * p.1 + (1 : ℝ) * p.2) = fun p => p.2 := by ext p; ring
    rwa [hfun] at hcomb
  · right; left
    have hfun : (fun p : ℝ × ℝ => (1 : ℝ) * p.1 + (0 : ℝ) * p.2) = fun p => p.1 := by ext p; ring
    rwa [hfun] at hcomb
  · left
    have hfun : (fun p : ℝ × ℝ => (1 : ℝ) * p.1 + (1 : ℝ) * p.2) = fun p => p.1 + p.2 := by ext p; ring
    rwa [hfun] at hcomb
