import OMAStatements.S_mo_422860

namespace OMA.P_mo_422860

open OMA.S_mo_422860
open scoped InnerProductSpace ComplexOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A nuclear representation of `T`. -/
def Rep (T : H →L[ℂ] H) (x y : ℕ → H) : Prop :=
  Summable (fun n => ‖x n‖ * ‖y n‖) ∧ ∀ v : H, HasSum (fun n => ⟪y n, v⟫_ℂ • x n) (T v)

lemma rep_of {T : H →L[ℂ] H} (hT : IsTraceClass T) : ∃ x y, Rep T x y :=
  let ⟨_, x, y, hs, _, h⟩ := hT
  ⟨x, y, hs, h⟩

lemma trace_rep {T : H →L[ℂ] H} {x y : ℕ → H} (h : Rep T x y) :
    HasSum (fun n => ⟪y n, x n⟫_ℂ) (trace T) ∧
    Summable (fun i => ⟪basis H i, T (basis H i)⟫_ℂ) := by
  obtain ⟨hs, hT⟩ := h
  let f : ℕ × basisIndex H → ℂ := fun p => ⟪y p.1, basis H p.2⟫_ℂ * ⟪basis H p.2, x p.1⟫_ℂ
  have hf : Summable f := by
    refine Summable.of_norm ?_
    rw [summable_prod_of_nonneg (fun _ => norm_nonneg _)]
    have b := fun n => lp.tsum_mul_le_mul_norm (p := 2) (q := 2)
      (by simpa using Real.HolderConjugate.two_two) ((basis H).repr (y n)) ((basis H).repr (x n))
    simp only [(basis H).repr_apply_apply, LinearIsometryEquiv.norm_map,
      norm_inner_symm (basis H _) (y _)] at b
    simp only [f, norm_mul]
    exact ⟨fun n => (b n).1, Summable.of_nonneg_of_le (fun n => tsum_nonneg fun _ => by positivity)
      (fun n => (b n).2) (by simpa only [mul_comm] using hs)⟩
  have h1 : HasSum (fun n => ⟪y n, x n⟫_ℂ) (∑' p, f p) :=
    hf.hasSum.prod_fiberwise fun n => (basis H).hasSum_inner_mul_inner (y n) (x n)
  have h2 := ((Equiv.prodComm _ _).hasSum_iff.mpr hf.hasSum).prod_fiberwise
    (g := fun i => ⟪basis H i, T (basis H i)⟫_ℂ) fun i => by
      simpa [f, inner_smul_right] using (hT (basis H i)).mapL (innerSL ℂ (basis H i))
  refine ⟨?_, h2.summable⟩
  rwa [trace, h2.tsum_eq]

lemma rep_comp_left (A : H →L[ℂ] H) {T : H →L[ℂ] H} {x y : ℕ → H} (h : Rep T x y) :
    Rep (A * T) (fun n => A (x n)) y := by
  refine ⟨?_, fun v => by simpa using (h.2 v).mapL A⟩
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (h.1.mul_left ‖A‖)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (A.le_opNorm _) (norm_nonneg _)

lemma rep_sandwich {B : H →L[ℂ] H} (hB : ∀ u v : H, ⟪B u, v⟫_ℂ = ⟪u, B v⟫_ℂ)
    {T : H →L[ℂ] H} {x y : ℕ → H} (h : Rep T x y) :
    Rep (B * T * B) (fun n => B (x n)) (fun n => B (y n)) := by
  refine ⟨?_, fun v => by simpa [hB] using (h.2 (B v)).mapL B⟩
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (h.1.mul_left (‖B‖ * ‖B‖))
  rw [mul_mul_mul_comm]
  exact mul_le_mul (B.le_opNorm _) (B.le_opNorm _) (norm_nonneg _) (by positivity)

lemma exists_sqrt {G : H →L[ℂ] H} (hG : G.IsPositive) :
    ∃ B : H →L[ℂ] H, (∀ u v : H, ⟪B u, v⟫_ℂ = ⟪u, B v⟫_ℂ) ∧ B * B = G :=
  ⟨CFC.sqrt G, (CFC.sqrt_nonneg G).isSelfAdjoint.isSymmetric,
    CFC.sqrt_mul_sqrt_self G ((ContinuousLinearMap.nonneg_iff_isPositive G).mpr hG)⟩

/-- `tr (G ρ) = ∑ i, ⟪w i, ρ (w i)⟫` with vectors `w i` depending on `G` only. -/
lemma trace_mul_form {G : H →L[ℂ] H} (hG : G.IsPositive) :
    ∃ w : basisIndex H → H, ∀ ρ : H →L[ℂ] H, IsTraceClass ρ →
      HasSum (fun i => ⟪w i, ρ (w i)⟫_ℂ) (trace (G * ρ)) := by
  obtain ⟨B, hB, rfl⟩ := exists_sqrt hG
  refine ⟨fun i => B (basis H i), fun ρ hρ => ?_⟩
  obtain ⟨x, y, h⟩ := rep_of hρ
  have e := (trace_rep (rep_sandwich hB h)).1
  simp only [hB] at e
  rw [← e.unique (trace_rep (rep_comp_left (B * B) h)).1]
  simpa [hB, trace] using (trace_rep (rep_sandwich hB h)).2.hasSum

lemma trace_add {T S : H →L[ℂ] H} (hT : IsTraceClass T) (hS : IsTraceClass S) :
    trace (T + S) = trace T + trace S := by
  obtain ⟨x, y, h⟩ := rep_of hT
  obtain ⟨x', y', h'⟩ := rep_of hS
  unfold trace
  rw [← (trace_rep h).2.tsum_add (trace_rep h').2]
  simp

lemma trace_smul (c : ℂ) (T : H →L[ℂ] H) : trace (c • T) = c * trace T := by
  simp [trace, tsum_mul_left]

lemma isTraceClass_mul (A : H →L[ℂ] H) {T : H →L[ℂ] H} (hT : IsTraceClass T) :
    IsTraceClass (A * T) := by
  obtain ⟨x, y, h⟩ := rep_of hT
  have h' := rep_comp_left A h
  exact ⟨_, _, _, h'.1, le_rfl, h'.2⟩

lemma cp_form {G : H →L[ℂ] H} (hG : G.IsPositive) (ψ : H) {n : ℕ}
    (ρ : Fin n → Fin n → H →L[ℂ] H) (hρ : ∀ i j, IsTraceClass (ρ i j)) (hpos : MatrixPos ρ) :
    MatrixPos (fun i j => trace (G * ρ i j) • (innerSL ℂ ψ).smulRight ψ) := by
  obtain ⟨w, hw⟩ := trace_mul_form hG
  intro v
  refine ⟨_, norm_nonneg _, Complex.eq_coe_norm_of_nonneg ?_⟩
  have hs := hasSum_sum (s := Finset.univ) fun i _ => hasSum_sum (s := Finset.univ) fun j _ =>
    (hw _ (hρ i j)).mul_left (⟪v i, ψ⟫_ℂ * ⟪ψ, v j⟫_ℂ)
  refine (hs.nonneg fun k => ?_).trans_eq
    (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  · obtain ⟨r, hr, e⟩ := hpos (fun i => ⟪ψ, v i⟫_ℂ • w k)
    refine (Complex.zero_le_real.mpr hr).trans_eq (e.symm.trans ?_)
    simp [mul_comm, mul_left_comm, mul_assoc]
  · simp
    ring

section povm

variable {Ω : Type*} [MeasurableSpace Ω] {E : Set Ω → H →L[ℂ] H}

lemma povm_trace_hasSum (hpos : ∀ F, MeasurableSet F → (E F).IsPositive)
    (hadd : ∀ F : ℕ → Set Ω, (∀ n, MeasurableSet (F n)) →
      Pairwise (fun m n => Disjoint (F m) (F n)) →
      ∀ x y : H, HasSum (fun n => ⟪x, E (F n) y⟫_ℂ) ⟪x, E (⋃ n, F n) y⟫_ℂ)
    (F : ℕ → Set Ω) (hF : ∀ n, MeasurableSet (F n))
    (hd : Pairwise (fun m n => Disjoint (F m) (F n))) {ρ : H →L[ℂ] H} (hρ : IsTraceClass ρ) :
    HasSum (fun k => trace (E (F k) * ρ)) (trace (E (⋃ n, F n) * ρ)) := by
  have fib : ∀ x y : H, Summable (fun k => ‖⟪y, E (F k) x⟫_ℂ‖) ∧
      ∑' k, ‖⟪y, E (F k) x⟫_ℂ‖ ≤ ‖E (⋃ n, F n)‖ * (‖x‖ * ‖y‖) := by
    intro x y
    have hnn : ∀ u : H, ∀ k, 0 ≤ (⟪u, E (F k) u⟫_ℂ).re := fun u k =>
      (hpos _ (hF k)).re_inner_nonneg_right u
    have hsumre : ∀ u : H, ∀ s : Finset ℕ,
        √(∑ k ∈ s, (⟪u, E (F k) u⟫_ℂ).re) ≤ √‖E (⋃ n, F n)‖ * ‖u‖ := by
      intro u s
      rw [← Real.sqrt_sq (norm_nonneg u), ← Real.sqrt_mul (norm_nonneg _), sq, mul_left_comm]
      refine Real.sqrt_le_sqrt ((sum_le_hasSum s (fun k _ => hnn u k)
        (Complex.reCLM.hasSum (hadd F hF hd u u))).trans ((re_inner_le_norm (𝕜 := ℂ) u _).trans ?_))
      exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    have key : ∀ s : Finset ℕ,
        ∑ k ∈ s, ‖⟪y, E (F k) x⟫_ℂ‖ ≤ ‖E (⋃ n, F n)‖ * (‖x‖ * ‖y‖) := by
      intro s
      have cs : ∀ k ∈ s, ‖⟪y, E (F k) x⟫_ℂ‖ ≤
          √((⟪y, E (F k) y⟫_ℂ).re) * √((⟪x, E (F k) x⟫_ℂ).re) := by
        intro k _
        obtain ⟨B, hB, e⟩ := exists_sqrt (hpos _ (hF k))
        have e' : ∀ u v : H, ⟪u, E (F k) v⟫_ℂ = ⟪B u, B v⟫_ℂ := fun u v => by simp [← e, hB]
        simp only [e', ← RCLike.re_to_complex]
        simpa only [norm_eq_sqrt_re_inner (𝕜 := ℂ)] using norm_inner_le_norm (𝕜 := ℂ) (B y) (B x)
      refine (Finset.sum_le_sum cs).trans ((Real.sum_sqrt_mul_sqrt_le s (hnn y) (hnn x)).trans
        ((mul_le_mul (hsumre y s) (hsumre x s) (Real.sqrt_nonneg _) (by positivity)).trans_eq ?_))
      rw [mul_mul_mul_comm, Real.mul_self_sqrt (norm_nonneg _), mul_comm ‖y‖]
    exact ⟨summable_of_sum_le (fun _ => norm_nonneg _) key,
      Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) key⟩
  obtain ⟨x, y, h⟩ := rep_of hρ
  let g : ℕ × ℕ → ℂ := fun p => ⟪y p.1, E (F p.2) (x p.1)⟫_ℂ
  have hg : Summable g := by
    refine Summable.of_norm ?_
    rw [summable_prod_of_nonneg (fun _ => norm_nonneg _)]
    have b := fun n => fib (x n) (y n)
    exact ⟨fun n => (b n).1, Summable.of_nonneg_of_le (fun n => tsum_nonneg fun _ => norm_nonneg _)
      (fun n => (b n).2) (h.1.mul_left _)⟩
  have h1 : HasSum (fun n => ⟪y n, E (⋃ n, F n) (x n)⟫_ℂ) (∑' p, g p) :=
    hg.hasSum.prod_fiberwise fun n => hadd F hF hd (y n) (x n)
  rw [(trace_rep (rep_comp_left _ h)).1.unique h1]
  exact ((Equiv.prodComm _ _).hasSum_iff.mpr hg.hasSum).prod_fiberwise fun k =>
    (trace_rep (rep_comp_left (E (F k)) h)).1

end povm

lemma exists_psi (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    ∃ ψ : H, ‖ψ‖ ≤ 1 ∧
      ∀ T : H →L[ℂ] H, trace (trace T • (innerSL ℂ ψ).smulRight ψ) = trace T := by
  rcases isEmpty_or_nonempty (basisIndex H) with _ | ⟨⟨i⟩⟩
  · exact ⟨0, by simp, fun T => by simp [trace]⟩
  · have h := (basis H).orthonormal.1 i
    refine ⟨_, h.le, fun T => ?_⟩
    have e : trace ((innerSL ℂ (basis H i)).smulRight (basis H i)) = 1 := by
      simpa [trace, inner_smul_right, h] using
        (basis H).tsum_inner_mul_inner (basis H i) (basis H i)
    rw [trace_smul, e, mul_one]

lemma smul_sigma_bound (ψ : H) (hψ : ‖ψ‖ ≤ 1) (c : ℂ) {ε : ℝ} (hc : ‖c‖ ≤ ε) :
    HasTraceNormLE (c • (innerSL ℂ ψ).smulRight ψ) ε := by
  let a : ℕ → H := Pi.single 0 (c • ψ)
  let b : ℕ → H := Pi.single 0 ψ
  have s := hasSum_single (f := fun n => ‖a n‖ * ‖b n‖) 0 fun n hn => by simp [a, hn]
  refine ⟨a, b, s.summable, s.tsum_eq.trans_le ?_, fun v => ?_⟩
  · simp only [a, b, Pi.single_eq_same, norm_smul]
    exact (mul_le_of_le_one_right (by positivity) hψ).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hψ).trans hc)
  · have := hasSum_single (f := fun n => ⟪b n, v⟫_ℂ • a n) 0 fun n hn => by simp [a, hn]
    simpa [a, b, smul_comm c] using this

end OMA.P_mo_422860

open OMA.S_mo_422860 OMA.P_mo_422860 in
open scoped InnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_mo_422860.main := by
  intro H _ _ _ Ω _ E hE
  obtain ⟨hpos, huniv, hadd⟩ := hE
  obtain ⟨ψ, hψ, hψT⟩ := exists_psi H
  refine ⟨fun F ρ => trace (E F * ρ) • (innerSL ℂ ψ).smulRight ψ, ⟨?_, ?_, ?_, fun ρ _ => ?_⟩,
    fun F _ ρ _ => hψT _⟩
  · intro F hF
    refine ⟨fun ρ _ => ⟨_, smul_sigma_bound ψ hψ _ le_rfl⟩, fun ρ σ hρ hσ => ?_,
      fun c ρ _ => ?_, fun n ρ hρ hp => cp_form (hpos F hF) ψ ρ hρ hp⟩
    · show trace (E F * (ρ + σ)) • _ = _
      rw [mul_add, trace_add (isTraceClass_mul _ hρ) (isTraceClass_mul _ hσ), add_smul]
    · show trace (E F * (c • ρ)) • _ = _
      rw [mul_smul_comm, trace_smul, mul_smul]
  · intro F hF hd ρ hρ ε hε
    obtain ⟨N₀, hN⟩ := Metric.tendsto_atTop.mp
      (povm_trace_hasSum hpos hadd F hF hd hρ).tendsto_sum_nat ε hε
    refine ⟨N₀, fun N hNN => ?_⟩
    show HasTraceNormLE (trace _ • _ - ∑ n ∈ Finset.range N, trace _ • _) ε
    rw [← Finset.sum_smul, ← sub_smul]
    exact smul_sigma_bound ψ hψ _ (by rw [← dist_eq_norm, dist_comm]; exact (hN N hNN).le)
  · intro F hF ρ hρ hp
    show (trace (trace (E F * ρ) • _)).re ≤ _
    have hm : ∀ n : ℕ, MeasurableSet (if n = 0 then F else Set.univ) := fun n => by
      split_ifs <;> simp [hF]
    have h := Complex.reCLM.hasSum
      (povm_trace_hasSum hpos hadd _ (.disjointed hm) (disjoint_disjointed _) hρ)
    rw [iUnion_disjointed, Set.eq_univ_of_subset (Set.subset_iUnion _ 1) rfl, huniv, one_mul] at h
    rw [hψT]
    have := le_hasSum h 0 fun n _ => by
      obtain ⟨w, hw⟩ := trace_mul_form (hpos _ (.disjointed hm n))
      exact (Complex.reCLM.hasSum (hw ρ hρ)).nonneg fun i => hp.re_inner_nonneg_right _
    rwa [disjointed_zero] at this
  · show trace (trace (E Set.univ * ρ) • _) = _
    rw [hψT, huniv, one_mul]

