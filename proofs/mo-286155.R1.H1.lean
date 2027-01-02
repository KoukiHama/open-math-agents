-- Credit: @CainMinami
import OMAReductions.R_mo_286155_R1
import Mathlib

namespace Mo286155H1

open OMA.S_mo_286155

-- === LAYER 1: ABSTRACT 1D IET MINIMALITY ===

structure IETSystem (A : Type*) [Fintype A] [DecidableEq A] where
  L : A → ℝ
  hL : ∀ α, 0 < L α
  Fm : A → Finset ℝ
  Fp : A → Finset ℝ
  hFm0 : ∀ α, (0 : ℝ) ∈ Fm α
  hFmL : ∀ α, L α ∈ Fm α
  hFp0 : ∀ α, (0 : ℝ) ∈ Fp α
  hFpL : ∀ α, L α ∈ Fp α
  T : A × ℝ → A × ℝ
  Tinv : A × ℝ → A × ℝ
  T_gap : ∀ (α : A) (a b : ℝ), 0 ≤ a → a < b → b ≤ L α →
    (∀ u ∈ Set.Ioo a b, u ∉ Fm α) →
    ∃ (β : A) (ε c : ℝ), (ε = 1 ∨ ε = -1) ∧
      (∀ u ∈ Set.Ioo a b, T (α, u) = (β, ε * u + c)) ∧
      (∀ u ∈ Set.Ioo a b, 0 < ε * u + c ∧ ε * u + c < L β ∧ ε * u + c ∉ Fp β) ∧
      (∀ u ∈ Set.Ioo a b, Tinv (β, ε * u + c) = (α, u))
  Tinv_gap : ∀ (β : A) (a b : ℝ), 0 ≤ a → a < b → b ≤ L β →
    (∀ v ∈ Set.Ioo a b, v ∉ Fp β) →
    ∃ (α : A) (ε c : ℝ), (ε = 1 ∨ ε = -1) ∧
      (∀ v ∈ Set.Ioo a b, Tinv (β, v) = (α, ε * v + c)) ∧
      (∀ v ∈ Set.Ioo a b, 0 < ε * v + c ∧ ε * v + c < L α ∧ ε * v + c ∉ Fm α) ∧
      (∀ v ∈ Set.Ioo a b, T (α, ε * v + c) = (β, v))
  h_no_per : ∀ (α : A) (a b : ℝ) (p : ℕ), 0 ≤ a → a < b → b ≤ L α → 0 < p →
    (∀ r < p, ∀ u ∈ Set.Ioo a b, (T^[r] (α, u)).2 ∉ Fm (T^[r] (α, u)).1) →
    (∀ u ∈ Set.Ioo a b, T^[p] (α, u) = (α, u)) → False
  h_no_conn : ∀ (α₀ : A) (u₀ : ℝ) (N : ℕ),
    0 < u₀ → u₀ < L α₀ → u₀ ∈ Fp α₀ →
    (∀ r < N, (T^[r] (α₀, u₀)).2 ∉ Fm (T^[r] (α₀, u₀)).1) →
    0 < (T^[N] (α₀, u₀)).2 → (T^[N] (α₀, u₀)).2 < L (T^[N] (α₀, u₀)).1 →
    (T^[N] (α₀, u₀)).2 ∈ Fm (T^[N] (α₀, u₀)).1 → False

section IETProof

variable {A : Type*} [Fintype A] [DecidableEq A] (S : IETSystem A)

lemma exists_margin_disjoint_finset (F : Finset ℝ) {a b : ℝ}
    (hdisj : ∀ x ∈ Set.Icc a b, x ∉ F) :
    ∃ δ > 0, ∀ x ∈ Set.Ioo (a - δ) (b + δ), x ∉ F := by
  classical
  by_cases hne : F.Nonempty
  · have hpos : ∀ x ∈ F, 0 < max (a - x) (x - b) := by
      intro x hx
      by_contra hle
      push Not at hle
      have h1 : a ≤ x := by linarith [le_max_left (a - x) (x - b)]
      have h2 : x ≤ b := by linarith [le_max_right (a - x) (x - b)]
      exact hdisj x ⟨h1, h2⟩ hx
    obtain ⟨m, hmF, hm_min⟩ := F.exists_min_image (fun x ↦ max (a - x) (x - b)) hne
    refine ⟨max (a - m) (m - b), hpos m hmF, ?_⟩
    intro x hx hxF
    have hle := hm_min x hxF
    rcases max_cases (a - x) (x - b) with ⟨h, _⟩ | ⟨h, _⟩
    · linarith [hx.1]
    · linarith [hx.2]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    exact ⟨1, zero_lt_one, by simp [hne]⟩

lemma T_local {α : A} {u : ℝ} (hu0 : 0 ≤ u) (huL : u ≤ S.L α) (hnu : u ∉ S.Fm α) :
    ∃ (δ : ℝ) (β : A) (ε c : ℝ), 0 < δ ∧ (ε = 1 ∨ ε = -1) ∧
      0 ≤ u - δ ∧ u + δ ≤ S.L α ∧
      (∀ x ∈ Set.Ioo (u - δ) (u + δ), x ∉ S.Fm α) ∧
      (∀ x ∈ Set.Ioo (u - δ) (u + δ), S.T (α, x) = (β, ε * x + c)) ∧
      (∀ x ∈ Set.Ioo (u - δ) (u + δ), 0 < ε * x + c ∧ ε * x + c < S.L β ∧ ε * x + c ∉ S.Fp β) ∧
      (∀ x ∈ Set.Ioo (u - δ) (u + δ), S.Tinv (β, ε * x + c) = (α, x)) := by
  have hu0' : 0 < u := lt_of_le_of_ne hu0 (fun h ↦ hnu (h ▸ S.hFm0 α))
  have huL' : u < S.L α := lt_of_le_of_ne huL (fun h ↦ hnu (h.symm ▸ S.hFmL α))
  obtain ⟨δ₁, hδ₁, hdisj⟩ := exists_margin_disjoint_finset (S.Fm α) (by
    intro x hx; rw [Set.Icc_self, Set.mem_singleton_iff] at hx; rwa [hx])
  let δ := min δ₁ (min u (S.L α - u))
  have hδ : 0 < δ := lt_min hδ₁ (lt_min hu0' (sub_pos.mpr huL'))
  have hsub : ∀ x ∈ Set.Ioo (u - δ) (u + δ), x ∉ S.Fm α := by
    intro x hx
    apply hdisj
    exact ⟨by linarith [hx.1, min_le_left δ₁ (min u (S.L α - u))],
           by linarith [hx.2, min_le_left δ₁ (min u (S.L α - u))]⟩
  have ha : 0 ≤ u - δ := by
    have := le_trans (min_le_right δ₁ _) (min_le_left u (S.L α - u)); linarith
  have hb : u + δ ≤ S.L α := by
    have := le_trans (min_le_right δ₁ _) (min_le_right u (S.L α - u)); linarith
  obtain ⟨β, ε, c, hε, hT, hFp, hTinv⟩ := S.T_gap α (u - δ) (u + δ) ha (by linarith) hb hsub
  exact ⟨δ, β, ε, c, hδ, hε, ha, hb, hsub, hT, hFp, hTinv⟩

lemma Tinv_local {β : A} {v : ℝ} (hv0 : 0 ≤ v) (hvL : v ≤ S.L β) (hnv : v ∉ S.Fp β) :
    ∃ (δ : ℝ) (α : A) (ε c : ℝ), 0 < δ ∧ (ε = 1 ∨ ε = -1) ∧
      0 ≤ v - δ ∧ v + δ ≤ S.L β ∧
      (∀ y ∈ Set.Ioo (v - δ) (v + δ), y ∉ S.Fp β) ∧
      (∀ y ∈ Set.Ioo (v - δ) (v + δ), S.Tinv (β, y) = (α, ε * y + c)) ∧
      (∀ y ∈ Set.Ioo (v - δ) (v + δ), 0 < ε * y + c ∧ ε * y + c < S.L α ∧ ε * y + c ∉ S.Fm α) ∧
      (∀ y ∈ Set.Ioo (v - δ) (v + δ), S.T (α, ε * y + c) = (β, y)) := by
  have hv0' : 0 < v := lt_of_le_of_ne hv0 (fun h ↦ hnv (h ▸ S.hFp0 β))
  have hvL' : v < S.L β := lt_of_le_of_ne hvL (fun h ↦ hnv (h.symm ▸ S.hFpL β))
  obtain ⟨δ₁, hδ₁, hdisj⟩ := exists_margin_disjoint_finset (S.Fp β) (by
    intro x hx; rw [Set.Icc_self, Set.mem_singleton_iff] at hx; rwa [hx])
  let δ := min δ₁ (min v (S.L β - v))
  have hδ : 0 < δ := lt_min hδ₁ (lt_min hv0' (sub_pos.mpr hvL'))
  have hsub : ∀ y ∈ Set.Ioo (v - δ) (v + δ), y ∉ S.Fp β := by
    intro y hy
    apply hdisj
    exact ⟨by linarith [hy.1, min_le_left δ₁ (min v (S.L β - v))],
           by linarith [hy.2, min_le_left δ₁ (min v (S.L β - v))]⟩
  have ha : 0 ≤ v - δ := by
    have := le_trans (min_le_right δ₁ _) (min_le_left v (S.L β - v)); linarith
  have hb : v + δ ≤ S.L β := by
    have := le_trans (min_le_right δ₁ _) (min_le_right v (S.L β - v)); linarith
  obtain ⟨α, ε, c, hε, hTinv, hFm, hT⟩ := S.Tinv_gap β (v - δ) (v + δ) ha (by linarith) hb hsub
  exact ⟨δ, α, ε, c, hδ, hε, ha, hb, hsub, hTinv, hFm, hT⟩

lemma T_inv_of_not_Fm {α : A} {u : ℝ} (hu0 : 0 ≤ u) (huL : u ≤ S.L α) (hnu : u ∉ S.Fm α) :
    0 < (S.T (α, u)).2 ∧ (S.T (α, u)).2 < S.L (S.T (α, u)).1 ∧
    (S.T (α, u)).2 ∉ S.Fp (S.T (α, u)).1 ∧ S.Tinv (S.T (α, u)) = (α, u) := by
  obtain ⟨δ, β, ε, c, hδ, _, _, _, _, hT, hFp, hTinv⟩ := T_local S hu0 huL hnu
  have hu : u ∈ Set.Ioo (u - δ) (u + δ) := ⟨by linarith, by linarith⟩
  rw [hT u hu]
  exact ⟨(hFp u hu).1, (hFp u hu).2.1, (hFp u hu).2.2, hTinv u hu⟩

lemma Tinv_inv_of_not_Fp {β : A} {v : ℝ} (hv0 : 0 ≤ v) (hvL : v ≤ S.L β) (hnv : v ∉ S.Fp β) :
    0 < (S.Tinv (β, v)).2 ∧ (S.Tinv (β, v)).2 < S.L (S.Tinv (β, v)).1 ∧
    (S.Tinv (β, v)).2 ∉ S.Fm (S.Tinv (β, v)).1 ∧ S.T (S.Tinv (β, v)) = (β, v) := by
  obtain ⟨δ, α, ε, c, hδ, _, _, _, _, hTinv, hFm, hT⟩ := Tinv_local S hv0 hvL hnv
  have hv : v ∈ Set.Ioo (v - δ) (v + δ) := ⟨by linarith, by linarith⟩
  rw [hTinv v hv]
  exact ⟨(hFm v hv).1, (hFm v hv).2.1, (hFm v hv).2.2, hT v hv⟩

lemma sum_disjoint_Ioo_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (a b : ι → ℝ) (M : ℝ)
    (hM0 : 0 ≤ M)
    (h0 : ∀ i ∈ s, 0 ≤ a i) (hM : ∀ i ∈ s, b i ≤ M) (hab : ∀ i ∈ s, a i < b i)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (Set.Ioo (a i) (b i)) (Set.Ioo (a j) (b j))) :
    ∑ i ∈ s, (b i - a i) ≤ M := by
  have hle : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → b i ≤ a j ∨ b j ≤ a i := by
    intro i hi j hj hij
    by_contra h
    push Not at h
    have hmid : max (a i) (a j) < min (b i) (b j) := by
      simp [hab i hi, hab j hj, h.1, h.2]
    have hm1 : (max (a i) (a j) + min (b i) (b j)) / 2 ∈ Set.Ioo (a i) (b i) :=
      ⟨by linarith [le_max_left (a i) (a j)], by linarith [min_le_left (b i) (b j)]⟩
    have hm2 : (max (a i) (a j) + min (b i) (b j)) / 2 ∈ Set.Ioo (a j) (b j) :=
      ⟨by linarith [le_max_right (a i) (a j)], by linarith [min_le_right (b i) (b j)]⟩
    exact Set.disjoint_left.mp (hdisj i hi j hj hij) hm1 hm2
  suffices ∀ (k : ℕ) (L0 : ℝ) (t : Finset ι), t.card = k →
      (∀ i ∈ t, L0 ≤ a i) → (∀ i ∈ t, b i ≤ M) →
      (∀ i ∈ t, a i < b i) → (∀ i ∈ t, ∀ j ∈ t, i ≠ j → b i ≤ a j ∨ b j ≤ a i) →
      L0 ≤ M → ∑ i ∈ t, (b i - a i) ≤ M - L0 by
    simpa using this s.card 0 s rfl h0 hM hab hle hM0
  intro k
  induction k with
  | zero =>
    intro L0 t hcard _ _ _ _ hLM
    rw [Finset.card_eq_zero.mp hcard]; simp; linarith
  | succ k ih =>
    intro L0 t hcard hL0 htM htab htle hLM
    have hne : t.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i₀, hi₀, hmin⟩ := t.exists_min_image a hne
    have hcard' : (t.erase i₀).card = k := by
      rw [Finset.card_erase_of_mem hi₀, hcard]; omega
    have hL0' : ∀ j ∈ t.erase i₀, b i₀ ≤ a j := by
      intro j hj
      have hj' : j ∈ t := Finset.mem_of_mem_erase hj
      have hne' : i₀ ≠ j := (Finset.ne_of_mem_erase hj).symm
      rcases htle i₀ hi₀ j hj' hne' with h1 | h2
      · exact h1
      · exfalso
        have := hmin j hj'
        have := htab j hj'
        linarith
    have hsum' := ih (b i₀) (t.erase i₀) hcard' hL0'
      (fun j hj ↦ htM j (Finset.mem_of_mem_erase hj))
      (fun j hj ↦ htab j (Finset.mem_of_mem_erase hj))
      (fun i hi j hj hij ↦ htle i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj) hij)
      (htM i₀ hi₀)
    rw [← Finset.add_sum_erase t (fun i ↦ b i - a i) hi₀]
    linarith [hL0 i₀ hi₀]

section OmegaLimit

variable (x : ℕ → A × ℝ)
variable (hx_dom : ∀ k, 0 < (x k).2 ∧ (x k).2 < S.L (x k).1 ∧ (x k).2 ∉ S.Fm (x k).1)
variable (hx_step : ∀ k, S.T (x k) = x (k + 1))

def K (α : A) : Set ℝ :=
  {u : ℝ | 0 ≤ u ∧ u ≤ S.L α ∧
    ∀ ε > 0, ∀ N : ℕ, ∃ k ≥ N, (x k).1 = α ∧ |(x k).2 - u| < ε}

lemma K_subset_Icc (α : A) : K S x α ⊆ Set.Icc 0 (S.L α) :=
  fun _ hu ↦ ⟨hu.1, hu.2.1⟩

lemma K_isClosed (α : A) : IsClosed (K S x α) := by
  rw [← isSeqClosed_iff_isClosed]
  intro f u hf hlim
  have hf0 : ∀ n, 0 ≤ f n := fun n ↦ (hf n).1
  have hfL : ∀ n, f n ≤ S.L α := fun n ↦ (hf n).2.1
  have hu0 : 0 ≤ u := ge_of_tendsto' hlim hf0
  have huL : u ≤ S.L α := le_of_tendsto' hlim hfL
  refine ⟨hu0, huL, ?_⟩
  intro ε hε N
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨m, hm⟩ := hlim (ε / 2) (half_pos hε)
  obtain ⟨k, hkN, hkα, hkdist⟩ := (hf m).2.2 (ε / 2) (half_pos hε) N
  refine ⟨k, hkN, hkα, ?_⟩
  have hfm := hm m le_rfl
  rw [Real.dist_eq] at hfm
  calc |(x k).2 - u| = |((x k).2 - f m) + (f m - u)| := by ring_nf
    _ ≤ |(x k).2 - f m| + |f m - u| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hkdist hfm
    _ = ε := add_halves ε

include hx_dom in
lemma K_nonempty : ∃ α u, u ∈ K S x α := by
  have hαex : ∃ α : A, {k : ℕ | (x k).1 = α}.Infinite := by
    by_contra hall
    push Not at hall
    have hfin : (Set.univ : Set ℕ).Finite := by
      have : (Set.univ : Set ℕ) = ⋃ α : A, {k : ℕ | (x k).1 = α} := by
        ext k; simp
      rw [this]
      exact Set.finite_iUnion hall
    exact Set.infinite_univ hfin
  obtain ⟨α, hαinf⟩ := hαex
  have hex : ∀ N : ℕ, ∃ k ≥ N, (x k).1 = α := by
    intro N
    have hdiff : ({k : ℕ | (x k).1 = α} \ Set.Iio N).Nonempty :=
      (hαinf.sdiff (Set.finite_Iio N)).nonempty
    obtain ⟨k, hk1, hk2⟩ := hdiff
    exact ⟨k, not_lt.mp hk2, hk1⟩
  choose g hg using hex
  let seq : ℕ → ℕ := Nat.rec (g 0) (fun _ prev ↦ g (prev + 1))
  have hseq_mono : StrictMono seq := strictMono_nat_of_lt_succ fun n ↦ by
    change seq n < g (seq n + 1)
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (hg (seq n + 1)).1
  have hseq_α : ∀ n, (x (seq n)).1 = α := fun n ↦ by
    cases n with
    | zero => exact (hg 0).2
    | succ m => exact (hg (seq m + 1)).2
  have hmem : ∀ n, (x (seq n)).2 ∈ Set.Icc 0 (S.L α) := fun n ↦ by
    have h := hx_dom (seq n)
    rw [hseq_α n] at h
    exact ⟨h.1.le, h.2.1.le⟩
  obtain ⟨u, huIcc, φ, hφmono, hφlim⟩ := isCompact_Icc.tendsto_subseq hmem
  refine ⟨α, u, huIcc.1, huIcc.2, ?_⟩
  intro ε hε N
  rw [Metric.tendsto_atTop] at hφlim
  obtain ⟨M, hM⟩ := hφlim ε hε
  let m := max M N
  refine ⟨seq (φ m), ?_, hseq_α (φ m), ?_⟩
  · calc N ≤ m := le_max_right M N
      _ ≤ φ m := hφmono.id_le m
      _ ≤ seq (φ m) := hseq_mono.id_le (φ m)
  · have := hM m (le_max_left M N)
    simpa [Real.dist_eq] using this

include hx_step in
lemma K_fwd {α : A} {u : ℝ} (hu : u ∈ K S x α) (hnu : u ∉ S.Fm α) :
    (S.T (α, u)).2 ∈ K S x (S.T (α, u)).1 := by
  obtain ⟨δ, β, ε, c, hδ, hε, _, _, _, hT, hFp, _⟩ := T_local S hu.1 hu.2.1 hnu
  have huI : u ∈ Set.Ioo (u - δ) (u + δ) := ⟨by linarith, by linarith⟩
  rw [hT u huI]
  refine ⟨(hFp u huI).1.le, (hFp u huI).2.1.le, ?_⟩
  intro η hη N
  obtain ⟨k, hkN, hkα, hkdist⟩ := hu.2.2 (min δ η) (lt_min hδ hη) N
  have hkI : (x k).2 ∈ Set.Ioo (u - δ) (u + δ) := by
    have h1 : |(x k).2 - u| < δ := lt_of_lt_of_le hkdist (min_le_left δ η)
    rw [abs_lt] at h1
    exact ⟨by linarith, by linarith⟩
  have hstep : x (k + 1) = (β, ε * (x k).2 + c) := by
    rw [← hx_step k]
    have hxpair : x k = (α, (x k).2) := Prod.ext hkα rfl
    rw [hxpair]
    exact hT (x k).2 hkI
  refine ⟨k + 1, by omega, by rw [hstep], ?_⟩
  rw [hstep]
  have hεabs : |ε| = 1 := by rcases hε with rfl | rfl <;> norm_num
  calc |ε * (x k).2 + c - (ε * u + c)| = |ε * ((x k).2 - u)| := by ring_nf
    _ = |ε| * |(x k).2 - u| := abs_mul _ _
    _ = |(x k).2 - u| := by rw [hεabs, one_mul]
    _ < η := lt_of_lt_of_le hkdist (min_le_right δ η)

include hx_dom hx_step in
lemma K_bwd {β : A} {v : ℝ} (hv : v ∈ K S x β) (hnv : v ∉ S.Fp β) :
    (S.Tinv (β, v)).2 ∈ K S x (S.Tinv (β, v)).1 := by
  obtain ⟨δ, α, ε, c, hδ, hε, _, _, _, hTinv, hFm, _⟩ := Tinv_local S hv.1 hv.2.1 hnv
  have hvI : v ∈ Set.Ioo (v - δ) (v + δ) := ⟨by linarith, by linarith⟩
  rw [hTinv v hvI]
  refine ⟨(hFm v hvI).1.le, (hFm v hvI).2.1.le, ?_⟩
  intro η hη N
  obtain ⟨k, hkN, hkβ, hkdist⟩ := hv.2.2 (min δ η) (lt_min hδ hη) (N + 1)
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hdom := hx_dom j
  have hinv := (T_inv_of_not_Fm S hdom.1.le hdom.2.1.le hdom.2.2).2.2.2
  rw [Prod.mk.eta, hx_step j] at hinv
  have hkI : (x (j + 1)).2 ∈ Set.Ioo (v - δ) (v + δ) := by
    have h1 : |(x (j + 1)).2 - v| < δ := lt_of_lt_of_le hkdist (min_le_left δ η)
    rw [abs_lt] at h1
    exact ⟨by linarith, by linarith⟩
  have hxj : x j = (α, ε * (x (j + 1)).2 + c) := by
    rw [← hinv]
    have hxpair : x (j + 1) = (β, (x (j + 1)).2) := Prod.ext hkβ rfl
    rw [hxpair]
    exact hTinv (x (j + 1)).2 hkI
  refine ⟨j, by omega, by rw [hxj], ?_⟩
  rw [hxj]
  have hεabs : |ε| = 1 := by rcases hε with rfl | rfl <;> norm_num
  calc |ε * (x (j + 1)).2 + c - (ε * v + c)| = |ε * ((x (j + 1)).2 - v)| := by ring_nf
    _ = |ε| * |(x (j + 1)).2 - v| := abs_mul _ _
    _ = |(x (j + 1)).2 - v| := by rw [hεabs, one_mul]
    _ < η := lt_of_lt_of_le hkdist (min_le_right δ η)

def IsComp (α : A) (a b : ℝ) : Prop :=
  0 ≤ a ∧ a < b ∧ b ≤ S.L α ∧
  (∀ u ∈ Set.Ioo a b, u ∉ K S x α) ∧
  (a = 0 ∨ a ∈ K S x α) ∧
  (b = S.L α ∨ b ∈ K S x α)

lemma exists_comp_of_not_K {α : A} {u : ℝ} (hu0 : 0 < u) (huL : u < S.L α)
    (hnu : u ∉ K S x α) :
    ∃ a b, IsComp S x α a b ∧ u ∈ Set.Ioo a b := by
  let SL := Set.Icc (0 : ℝ) u ∩ ({0} ∪ K S x α)
  let SR := Set.Icc u (S.L α) ∩ ({S.L α} ∪ K S x α)
  have hSL_ne : SL.Nonempty := ⟨0, ⟨le_rfl, hu0.le⟩, Or.inl rfl⟩
  have hSL_bdd : BddAbove SL := ⟨u, fun _ ht ↦ ht.1.2⟩
  have hSR_ne : SR.Nonempty := ⟨S.L α, ⟨huL.le, le_rfl⟩, Or.inl rfl⟩
  have hSR_bdd : BddBelow SR := ⟨u, fun _ ht ↦ ht.1.1⟩
  have hSL_closed : IsClosed SL :=
    isClosed_Icc.inter (isClosed_singleton.union (K_isClosed S x α))
  have hSR_closed : IsClosed SR :=
    isClosed_Icc.inter (isClosed_singleton.union (K_isClosed S x α))
  set a := sSup SL
  set b := sInf SR
  have ha_mem : a ∈ SL := hSL_closed.csSup_mem hSL_ne hSL_bdd
  have hb_mem : b ∈ SR := hSR_closed.csInf_mem hSR_ne hSR_bdd
  have hau : a < u := lt_of_le_of_ne ha_mem.1.2 (fun h ↦ by
    rw [h] at ha_mem
    rcases ha_mem.2 with h0 | hK
    · rw [Set.mem_singleton_iff] at h0; linarith
    · exact hnu hK)
  have hub : u < b := lt_of_le_of_ne hb_mem.1.1 (fun h ↦ by
    rw [← h] at hb_mem
    rcases hb_mem.2 with hL | hK
    · rw [Set.mem_singleton_iff] at hL; linarith
    · exact hnu hK)
  refine ⟨a, b, ⟨ha_mem.1.1, lt_trans hau hub, hb_mem.1.2, ?_, ?_, ?_⟩, hau, hub⟩
  · intro y hy hyK
    by_cases hyu : y ≤ u
    · have hySL : y ∈ SL := ⟨⟨by linarith [ha_mem.1.1, hy.1], hyu⟩, Or.inr hyK⟩
      have := le_csSup hSL_bdd hySL
      linarith [hy.1]
    · have hySR : y ∈ SR := ⟨⟨le_of_not_ge hyu, by linarith [hb_mem.1.2, hy.2]⟩, Or.inr hyK⟩
      have := csInf_le hSR_bdd hySR
      linarith [hy.2]
  · simpa [Set.mem_singleton_iff] using ha_mem.2
  · simpa [Set.mem_singleton_iff] using hb_mem.2

lemma comp_eq_of_mem {α : A} {a₁ b₁ a₂ b₂ u : ℝ}
    (hc₁ : IsComp S x α a₁ b₁) (hc₂ : IsComp S x α a₂ b₂)
    (hu₁ : u ∈ Set.Ioo a₁ b₁) (hu₂ : u ∈ Set.Ioo a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have ha : a₁ = a₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have ha₂_in : a₂ ∈ Set.Ioo a₁ b₁ := ⟨hlt, lt_trans hu₂.1 hu₁.2⟩
      rcases hc₂.2.2.2.2.1 with h0 | hK
      · linarith [hc₁.1]
      · exact hc₁.2.2.2.1 a₂ ha₂_in hK
    · have ha₁_in : a₁ ∈ Set.Ioo a₂ b₂ := ⟨hgt, lt_trans hu₁.1 hu₂.2⟩
      rcases hc₁.2.2.2.2.1 with h0 | hK
      · linarith [hc₂.1]
      · exact hc₂.2.2.2.1 a₁ ha₁_in hK
  have hb : b₁ = b₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hb₁_in : b₁ ∈ Set.Ioo a₂ b₂ := ⟨lt_trans hu₂.1 hu₁.2, hlt⟩
      rcases hc₁.2.2.2.2.2 with hL | hK
      · linarith [hc₂.2.2.1]
      · exact hc₂.2.2.2.1 b₁ hb₁_in hK
    · have hb₂_in : b₂ ∈ Set.Ioo a₁ b₁ := ⟨lt_trans hu₁.1 hu₂.2, hgt⟩
      rcases hc₂.2.2.2.2.2 with hL | hK
      · linarith [hc₁.2.2.1]
      · exact hc₁.2.2.2.1 b₂ hb₂_in hK
  exact ⟨ha, hb⟩

lemma comp_disjoint {α : A} {a₁ b₁ a₂ b₂ : ℝ}
    (hc₁ : IsComp S x α a₁ b₁) (hc₂ : IsComp S x α a₂ b₂)
    (hne : (a₁, b₁) ≠ (a₂, b₂)) :
    Disjoint (Set.Ioo a₁ b₁) (Set.Ioo a₂ b₂) := by
  rw [Set.disjoint_left]
  intro u hu₁ hu₂
  obtain ⟨ha, hb⟩ := comp_eq_of_mem S x hc₁ hc₂ hu₁ hu₂
  exact hne (Prod.ext ha hb)

lemma finite_comps_ge (δ : ℝ) (hδ : 0 < δ) :
    {c : A × ℝ × ℝ | IsComp S x c.1 c.2.1 c.2.2 ∧ δ ≤ c.2.2 - c.2.1}.Finite := by
  classical
  have hfiber : ∀ α : A,
      {p : ℝ × ℝ | IsComp S x α p.1 p.2 ∧ δ ≤ p.2 - p.1}.Finite := by
    intro α
    by_contra hinf
    rw [Set.not_finite] at hinf
    obtain ⟨s, hs_sub, hscard⟩ :=
      hinf.exists_subset_card_eq (Nat.floor (S.L α / δ) + 1)
    have hsum := sum_disjoint_Ioo_le s Prod.fst Prod.snd (S.L α) (S.hL α).le
      (fun p hp ↦ (hs_sub hp).1.1)
      (fun p hp ↦ (hs_sub hp).1.2.2.1)
      (fun p hp ↦ (hs_sub hp).1.2.1)
      (fun p hp q hq hpq ↦ comp_disjoint S x (hs_sub hp).1 (hs_sub hq).1 hpq)
    have hlow : (s.card : ℝ) * δ ≤ ∑ p ∈ s, (p.2 - p.1) := by
      calc (s.card : ℝ) * δ = ∑ _p ∈ s, δ := by simp
        _ ≤ ∑ p ∈ s, (p.2 - p.1) := Finset.sum_le_sum fun p hp ↦ (hs_sub hp).2
    have hlt : S.L α < (s.card : ℝ) * δ := by
      rw [hscard]
      have := Nat.lt_floor_add_one (S.L α / δ)
      have hmul := (div_lt_iff₀ hδ).mp this
      simpa using hmul
    linarith
  have hunion : {c : A × ℝ × ℝ | IsComp S x c.1 c.2.1 c.2.2 ∧ δ ≤ c.2.2 - c.2.1} =
      ⋃ α : A, (fun p : ℝ × ℝ ↦ (α, p)) '' {p : ℝ × ℝ | IsComp S x α p.1 p.2 ∧ δ ≤ p.2 - p.1} := by
    ext ⟨α, a, b⟩
    simp
  rw [hunion]
  exact Set.finite_iUnion fun α ↦ (hfiber α).image _

include hx_dom hx_step in
lemma comp_step_fwd {α : A} {a b : ℝ} (hc : IsComp S x α a b)
    (hdisj : ∀ u ∈ Set.Icc a b, u ∉ S.Fm α) :
    ∃ c' : A × ℝ × ℝ,
      IsComp S x c'.1 c'.2.1 c'.2.2 ∧ c'.2.2 - c'.2.1 = b - a ∧
      (∀ v ∈ Set.Icc c'.2.1 c'.2.2, v ∉ S.Fp c'.1) ∧
      (∀ u ∈ Set.Ioo a b, (S.T (α, u)).1 = c'.1 ∧ (S.T (α, u)).2 ∈ Set.Ioo c'.2.1 c'.2.2) ∧
      (∀ v ∈ Set.Ioo c'.2.1 c'.2.2, (S.Tinv (c'.1, v)).1 = α ∧ (S.Tinv (c'.1, v)).2 ∈ Set.Ioo a b) := by
  have ha0 : 0 < a := lt_of_le_of_ne hc.1 (fun h ↦ hdisj a ⟨le_rfl, hc.2.1.le⟩ (h ▸ S.hFm0 α))
  have hbL : b < S.L α := lt_of_le_of_ne hc.2.2.1 (fun h ↦ hdisj b ⟨hc.2.1.le, le_rfl⟩ (h.symm ▸ S.hFmL α))
  have haK : a ∈ K S x α := hc.2.2.2.2.1.resolve_left (ne_of_gt ha0)
  have hbK : b ∈ K S x α := hc.2.2.2.2.2.resolve_left (ne_of_lt hbL)
  obtain ⟨δ₁, hδ₁, hFm⟩ := exists_margin_disjoint_finset (S.Fm α) hdisj
  let δ := min δ₁ (min a (S.L α - b))
  have hδ : 0 < δ := lt_min hδ₁ (lt_min ha0 (sub_pos.mpr hbL))
  have hsub : ∀ u ∈ Set.Ioo (a - δ) (b + δ), u ∉ S.Fm α := by
    intro u hu
    apply hFm
    exact ⟨by linarith [hu.1, min_le_left δ₁ (min a (S.L α - b))],
           by linarith [hu.2, min_le_left δ₁ (min a (S.L α - b))]⟩
  have h0' : 0 ≤ a - δ := by
    have := le_trans (min_le_right δ₁ _) (min_le_left a (S.L α - b)); linarith
  have hL' : b + δ ≤ S.L α := by
    have := le_trans (min_le_right δ₁ _) (min_le_right a (S.L α - b)); linarith
  obtain ⟨β, ε, c, hε, hT, hFp, hTinv⟩ := S.T_gap α (a - δ) (b + δ) h0' (by linarith [hc.2.1]) hL' hsub
  have ha_in : a ∈ Set.Ioo (a - δ) (b + δ) := ⟨by linarith, by linarith [hc.2.1]⟩
  have hb_in : b ∈ Set.Ioo (a - δ) (b + δ) := ⟨by linarith [hc.2.1], by linarith⟩
  have hKa' : ε * a + c ∈ K S x β := by
    have := K_fwd S x hx_step haK (hdisj a ⟨le_rfl, hc.2.1.le⟩)
    rwa [hT a ha_in] at this
  have hKb' : ε * b + c ∈ K S x β := by
    have := K_fwd S x hx_step hbK (hdisj b ⟨hc.2.1.le, le_rfl⟩)
    rwa [hT b hb_in] at this
  rcases hε with rfl | rfl
  · refine ⟨(β, 1 * a + c, 1 * b + c), ?_, by ring, ?_, ?_, ?_⟩
    · refine ⟨(hFp a ha_in).1.le, by linarith [hc.2.1], (hFp b hb_in).2.1.le, ?_, Or.inr hKa', Or.inr hKb'⟩
      intro v hv hvK
      have hu_in : v - c ∈ Set.Ioo a b := ⟨by linarith [hv.1], by linarith [hv.2]⟩
      have hu_big : v - c ∈ Set.Ioo (a - δ) (b + δ) := ⟨by linarith [hu_in.1], by linarith [hu_in.2]⟩
      have hv_eq : 1 * (v - c) + c = v := by ring
      have hvFp : v ∉ S.Fp β := by have h1 := (hFp (v - c) hu_big).2.2; rwa [hv_eq] at h1
      have hKb := K_bwd S x hx_dom hx_step hvK hvFp
      have hti : S.Tinv (β, v) = (α, v - c) := by have h1 := hTinv (v - c) hu_big; rwa [hv_eq] at h1
      rw [hti] at hKb
      exact hc.2.2.2.1 (v - c) hu_in hKb
    · intro v hv
      have hu_big : v - c ∈ Set.Ioo (a - δ) (b + δ) := ⟨by linarith [hv.1], by linarith [hv.2]⟩
      have hv_eq : 1 * (v - c) + c = v := by ring
      have h1 := (hFp (v - c) hu_big).2.2; rwa [hv_eq] at h1
    · intro u hu
      rw [hT u ⟨by linarith [hu.1], by linarith [hu.2]⟩]
      exact ⟨rfl, by linarith [hu.1], by linarith [hu.2]⟩
    · intro v hv
      have hu_big : v - c ∈ Set.Ioo (a - δ) (b + δ) := ⟨by linarith [hv.1], by linarith [hv.2]⟩
      have hv_eq : 1 * (v - c) + c = v := by ring
      have h1 := hTinv (v - c) hu_big; rw [hv_eq] at h1
      rw [h1]
      exact ⟨rfl, by linarith [hv.1], by linarith [hv.2]⟩
  · refine ⟨(β, (-1) * b + c, (-1) * a + c), ?_, by ring, ?_, ?_, ?_⟩
    · refine ⟨(hFp b hb_in).1.le, by linarith [hc.2.1], (hFp a ha_in).2.1.le, ?_, Or.inr hKb', Or.inr hKa'⟩
      intro v hv hvK
      have hu_in : c - v ∈ Set.Ioo a b := ⟨by linarith [hv.2], by linarith [hv.1]⟩
      have hu_big : c - v ∈ Set.Ioo (a - δ) (b + δ) := ⟨by linarith [hu_in.1], by linarith [hu_in.2]⟩
      have hv_eq : (-1) * (c - v) + c = v := by ring
      have hvFp : v ∉ S.Fp β := by have h1 := (hFp (c - v) hu_big).2.2; rwa [hv_eq] at h1
      have hKb := K_bwd S x hx_dom hx_step hvK hvFp
      have hti : S.Tinv (β, v) = (α, c - v) := by have h1 := hTinv (c - v) hu_big; rwa [hv_eq] at h1
      rw [hti] at hKb
      exact hc.2.2.2.1 (c - v) hu_in hKb
    · intro v hv
      have hu_big : c - v ∈ Set.Ioo (a - δ) (b + δ) := ⟨by linarith [hv.2], by linarith [hv.1]⟩
      have hv_eq : (-1) * (c - v) + c = v := by ring
      have h1 := (hFp (c - v) hu_big).2.2; rwa [hv_eq] at h1
    · intro u hu
      rw [hT u ⟨by linarith [hu.1], by linarith [hu.2]⟩]
      exact ⟨rfl, by linarith [hu.2], by linarith [hu.1]⟩
    · intro v hv
      have hu_big : c - v ∈ Set.Ioo (a - δ) (b + δ) := ⟨by linarith [hv.2], by linarith [hv.1]⟩
      have hv_eq : (-1) * (c - v) + c = v := by ring
      have h1 := hTinv (c - v) hu_big; rw [hv_eq] at h1
      rw [h1]
      exact ⟨rfl, by linarith [hv.2], by linarith [hv.1]⟩

include hx_dom hx_step in
lemma comp_step_bwd {β : A} {a b : ℝ} (hc : IsComp S x β a b)
    (hdisj : ∀ v ∈ Set.Icc a b, v ∉ S.Fp β) :
    ∃ c' : A × ℝ × ℝ,
      IsComp S x c'.1 c'.2.1 c'.2.2 ∧ c'.2.2 - c'.2.1 = b - a ∧
      (∀ u ∈ Set.Icc c'.2.1 c'.2.2, u ∉ S.Fm c'.1) ∧
      (∀ v ∈ Set.Ioo a b, (S.Tinv (β, v)).1 = c'.1 ∧ (S.Tinv (β, v)).2 ∈ Set.Ioo c'.2.1 c'.2.2) ∧
      (∀ u ∈ Set.Ioo c'.2.1 c'.2.2, (S.T (c'.1, u)).1 = β ∧ (S.T (c'.1, u)).2 ∈ Set.Ioo a b) := by
  have ha0 : 0 < a := lt_of_le_of_ne hc.1 (fun h ↦ hdisj a ⟨le_rfl, hc.2.1.le⟩ (h ▸ S.hFp0 β))
  have hbL : b < S.L β := lt_of_le_of_ne hc.2.2.1 (fun h ↦ hdisj b ⟨hc.2.1.le, le_rfl⟩ (h.symm ▸ S.hFpL β))
  have haK : a ∈ K S x β := hc.2.2.2.2.1.resolve_left (ne_of_gt ha0)
  have hbK : b ∈ K S x β := hc.2.2.2.2.2.resolve_left (ne_of_lt hbL)
  obtain ⟨δ₁, hδ₁, hFp⟩ := exists_margin_disjoint_finset (S.Fp β) hdisj
  let δ := min δ₁ (min a (S.L β - b))
  have hδ : 0 < δ := lt_min hδ₁ (lt_min ha0 (sub_pos.mpr hbL))
  have hsub : ∀ v ∈ Set.Ioo (a - δ) (b + δ), v ∉ S.Fp β := by
    intro v hv
    apply hFp
    exact ⟨by linarith [hv.1, min_le_left δ₁ (min a (S.L β - b))],
           by linarith [hv.2, min_le_left δ₁ (min a (S.L β - b))]⟩
  have h0' : 0 ≤ a - δ := by
    have := le_trans (min_le_right δ₁ _) (min_le_left a (S.L β - b)); linarith
  have hL' : b + δ ≤ S.L β := by
    have := le_trans (min_le_right δ₁ _) (min_le_right a (S.L β - b)); linarith
  obtain ⟨α, ε, c, hε, hTinv, hFm, hT⟩ := S.Tinv_gap β (a - δ) (b + δ) h0' (by linarith [hc.2.1]) hL' hsub
  have ha_in : a ∈ Set.Ioo (a - δ) (b + δ) := ⟨by linarith, by linarith [hc.2.1]⟩
  have hb_in : b ∈ Set.Ioo (a - δ) (b + δ) := ⟨by linarith [hc.2.1], by linarith⟩
  have hKa' : ε * a + c ∈ K S x α := by
    have := K_bwd S x hx_dom hx_step haK (hdisj a ⟨le_rfl, hc.2.1.le⟩)
    rwa [hTinv a ha_in] at this
  have hKb' : ε * b + c ∈ K S x α := by
    have := K_bwd S x hx_dom hx_step hbK (hdisj b ⟨hc.2.1.le, le_rfl⟩)
    rwa [hTinv b hb_in] at this
  rcases hε with rfl | rfl
  · refine ⟨(α, 1 * a + c, 1 * b + c), ?_, by ring, ?_, ?_, ?_⟩
    · refine ⟨(hFm a ha_in).1.le, by linarith [hc.2.1], (hFm b hb_in).2.1.le, ?_, Or.inr hKa', Or.inr hKb'⟩
      intro u hu huK
      have hv_in : u - c ∈ Set.Ioo a b := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hv_big : u - c ∈ Set.Ioo (a - δ) (b + δ) := ⟨by linarith [hv_in.1], by linarith [hv_in.2]⟩
      have hu_eq : 1 * (u - c) + c = u := by ring
      have huFm : u ∉ S.Fm α := by have h1 := (hFm (u - c) hv_big).2.2; rwa [hu_eq] at h1
      have hKf := K_fwd S x hx_step huK huFm
      have ht : S.T (α, u) = (β, u - c) := by have h1 := hT (u - c) hv_big; rwa [hu_eq] at h1
      rw [ht] at hKf
      exact hc.2.2.2.1 (u - c) hv_in hKf
    · intro u hu
      have hv_big : u - c ∈ Set.Ioo (a - δ) (b + δ) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hu_eq : 1 * (u - c) + c = u := by ring
      have h1 := (hFm (u - c) hv_big).2.2; rwa [hu_eq] at h1
    · intro v hv
      rw [hTinv v ⟨by linarith [hv.1], by linarith [hv.2]⟩]
      exact ⟨rfl, by linarith [hv.1], by linarith [hv.2]⟩
    · intro u hu
      have hv_big : u - c ∈ Set.Ioo (a - δ) (b + δ) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hu_eq : 1 * (u - c) + c = u := by ring
      have h1 := hT (u - c) hv_big; rw [hu_eq] at h1
      rw [h1]
      exact ⟨rfl, by linarith [hu.1], by linarith [hu.2]⟩
  · refine ⟨(α, (-1) * b + c, (-1) * a + c), ?_, by ring, ?_, ?_, ?_⟩
    · refine ⟨(hFm b hb_in).1.le, by linarith [hc.2.1], (hFm a ha_in).2.1.le, ?_, Or.inr hKb', Or.inr hKa'⟩
      intro u hu huK
      have hv_in : c - u ∈ Set.Ioo a b := ⟨by linarith [hu.2], by linarith [hu.1]⟩
      have hv_big : c - u ∈ Set.Ioo (a - δ) (b + δ) := ⟨by linarith [hv_in.1], by linarith [hv_in.2]⟩
      have hu_eq : (-1) * (c - u) + c = u := by ring
      have huFm : u ∉ S.Fm α := by have h1 := (hFm (c - u) hv_big).2.2; rwa [hu_eq] at h1
      have hKf := K_fwd S x hx_step huK huFm
      have ht : S.T (α, u) = (β, c - u) := by have h1 := hT (c - u) hv_big; rwa [hu_eq] at h1
      rw [ht] at hKf
      exact hc.2.2.2.1 (c - u) hv_in hKf
    · intro u hu
      have hv_big : c - u ∈ Set.Ioo (a - δ) (b + δ) := ⟨by linarith [hu.2], by linarith [hu.1]⟩
      have hu_eq : (-1) * (c - u) + c = u := by ring
      have h1 := (hFm (c - u) hv_big).2.2; rwa [hu_eq] at h1
    · intro v hv
      rw [hTinv v ⟨by linarith [hv.1], by linarith [hv.2]⟩]
      exact ⟨rfl, by linarith [hv.2], by linarith [hv.1]⟩
    · intro u hu
      have hv_big : c - u ∈ Set.Ioo (a - δ) (b + δ) := ⟨by linarith [hu.2], by linarith [hu.1]⟩
      have hu_eq : (-1) * (c - u) + c = u := by ring
      have h1 := hT (c - u) hv_big; rw [hu_eq] at h1
      rw [h1]
      exact ⟨rfl, by linarith [hu.2], by linarith [hu.1]⟩

lemma affine_iso_sq_id {a b ε c : ℝ} (hab : a < b) (hε : ε = 1 ∨ ε = -1)
    (hmaps : ∀ u ∈ Set.Ioo a b, ε * u + c ∈ Set.Ioo a b) :
    ∀ u ∈ Set.Ioo a b, ε * (ε * u + c) + c = u := by
  rcases hε with rfl | rfl
  · have hc0 : c = 0 := by
      by_contra hc
      rcases lt_or_gt_of_ne hc with hlt | hgt
      · let d := min (-c / 2) ((b - a) / 2)
        have hd : 0 < d := lt_min (by linarith) (by linarith)
        have hu : a + d ∈ Set.Ioo a b := ⟨by linarith, by linarith [min_le_right (-c / 2) ((b - a) / 2)]⟩
        have h1 := (hmaps (a + d) hu).1
        have h2 : d ≤ -c / 2 := min_le_left _ _
        linarith
      · let d := min (c / 2) ((b - a) / 2)
        have hd : 0 < d := lt_min (by linarith) (by linarith)
        have hu : b - d ∈ Set.Ioo a b := ⟨by linarith [min_le_right (c / 2) ((b - a) / 2)], by linarith⟩
        have h1 := (hmaps (b - d) hu).2
        have h2 : d ≤ c / 2 := min_le_left _ _
        linarith
    intro u _; simp [hc0]
  · intro u _; ring

lemma T_iter_affine {α : A} {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ S.L α) :
    ∀ (r : ℕ), (∀ j < r, ∀ u ∈ Set.Ioo a b, (S.T^[j] (α, u)).2 ∉ S.Fm (S.T^[j] (α, u)).1) →
    ∃ (β : A) (ε c : ℝ), (ε = 1 ∨ ε = -1) ∧
      (∀ u ∈ Set.Ioo a b, S.T^[r] (α, u) = (β, ε * u + c)) ∧
      (∀ u ∈ Set.Ioo a b, 0 < ε * u + c ∧ ε * u + c < S.L β) := by
  intro r
  induction r with
  | zero =>
    intro _
    exact ⟨α, 1, 0, Or.inl rfl, fun u _ ↦ by simp, fun u hu ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩⟩
  | succ r ih =>
    intro hnot
    obtain ⟨β, ε, c, hε, hTr, hdom⟩ := ih (fun j hj ↦ hnot j (Nat.lt_succ_of_lt hj))
    let a' := min (ε * a + c) (ε * b + c)
    let b' := max (ε * a + c) (ε * b + c)
    have hmem : ∀ v ∈ Set.Ioo a' b', ∃ u ∈ Set.Ioo a b, ε * u + c = v := by
      intro v hv
      rcases hε with rfl | rfl
      · have ha' : a' = a + c := by dsimp [a']; rw [min_eq_left (by linarith)]; ring
        have hb' : b' = b + c := by dsimp [b']; rw [max_eq_right (by linarith)]; ring
        rw [ha', hb'] at hv
        exact ⟨v - c, ⟨by linarith [hv.1], by linarith [hv.2]⟩, by ring⟩
      · have ha' : a' = -b + c := by dsimp [a']; rw [min_eq_right (by linarith)]; ring
        have hb' : b' = -a + c := by dsimp [b']; rw [max_eq_left (by linarith)]; ring
        rw [ha', hb'] at hv
        exact ⟨c - v, ⟨by linarith [hv.2], by linarith [hv.1]⟩, by ring⟩
    have ha'b' : a' < b' := by
      rcases hε with rfl | rfl
      · dsimp [a', b']; rw [min_eq_left (by linarith), max_eq_right (by linarith)]; linarith
      · dsimp [a', b']; rw [min_eq_right (by linarith), max_eq_left (by linarith)]; linarith
    have ha'0 : 0 ≤ a' := by
      by_contra hlt; push Not at hlt
      let d := min (-a' / 2) ((b' - a') / 2)
      have hd : 0 < d := lt_min (by linarith) (by linarith)
      have hv : a' + d ∈ Set.Ioo a' b' := ⟨by linarith, by linarith [min_le_right (-a' / 2) ((b' - a') / 2)]⟩
      obtain ⟨u, hu, hu_eq⟩ := hmem _ hv
      have h1 := (hdom u hu).1
      have h2 : d ≤ -a' / 2 := min_le_left _ _
      linarith
    have hb'L : b' ≤ S.L β := by
      by_contra hgt; push Not at hgt
      let d := min ((b' - S.L β) / 2) ((b' - a') / 2)
      have hd : 0 < d := lt_min (by linarith) (by linarith)
      have hv : b' - d ∈ Set.Ioo a' b' := ⟨by linarith [min_le_right ((b' - S.L β) / 2) ((b' - a') / 2)], by linarith⟩
      obtain ⟨u, hu, hu_eq⟩ := hmem _ hv
      have h1 := (hdom u hu).2
      have h2 : d ≤ (b' - S.L β) / 2 := min_le_left _ _
      linarith
    have hdisj : ∀ v ∈ Set.Ioo a' b', v ∉ S.Fm β := by
      intro v hv
      obtain ⟨u, hu, rfl⟩ := hmem v hv
      have h := hnot r (Nat.lt_succ_self r) u hu
      rwa [hTr u hu] at h
    obtain ⟨γ, ε₂, c₂, hε₂, hTβ, hFp, _⟩ := S.T_gap β a' b' ha'0 ha'b' hb'L hdisj
    refine ⟨γ, ε₂ * ε, ε₂ * c + c₂, ?_, ?_, ?_⟩
    · rcases hε with rfl | rfl <;> rcases hε₂ with rfl | rfl <;> norm_num
    · intro u hu
      have hiu : ε * u + c ∈ Set.Ioo a' b' := by
        rcases hε with rfl | rfl
        · dsimp [a', b']; rw [min_eq_left (by linarith), max_eq_right (by linarith)]
          exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
        · dsimp [a', b']; rw [min_eq_right (by linarith), max_eq_left (by linarith)]
          exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
      rw [Function.iterate_succ_apply', hTr u hu, hTβ _ hiu]
      congr 1; ring
    · intro u hu
      have hiu : ε * u + c ∈ Set.Ioo a' b' := by
        rcases hε with rfl | rfl
        · dsimp [a', b']; rw [min_eq_left (by linarith), max_eq_right (by linarith)]
          exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
        · dsimp [a', b']; rw [min_eq_right (by linarith), max_eq_left (by linarith)]
          exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
      have h := hFp _ hiu
      have heq : ε₂ * (ε * u + c) + c₂ = ε₂ * ε * u + (ε₂ * c + c₂) := by ring
      rw [← heq]
      exact ⟨h.1, h.2.1⟩

lemma no_periodic_interval_maps {α : A} {a b : ℝ} {p : ℕ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ S.L α) (hp : 0 < p)
    (hnot : ∀ r < p, ∀ u ∈ Set.Ioo a b, (S.T^[r] (α, u)).2 ∉ S.Fm (S.T^[r] (α, u)).1)
    (hmaps : ∀ u ∈ Set.Ioo a b, (S.T^[p] (α, u)).1 = α ∧ (S.T^[p] (α, u)).2 ∈ Set.Ioo a b) :
    False := by
  obtain ⟨β, ε, c, hε, hTp, _⟩ := T_iter_affine S ha hab hb p hnot
  have hmid : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hβα : β = α := by
    have := (hmaps _ hmid).1
    rw [hTp _ hmid] at this
    exact this
  subst β
  have hmaps' : ∀ u ∈ Set.Ioo a b, ε * u + c ∈ Set.Ioo a b := by
    intro u hu
    have := (hmaps u hu).2
    rwa [hTp u hu] at this
  have hsq := affine_iso_sq_id hab hε hmaps'
  apply S.h_no_per α a b (2 * p) ha hab hb (by omega)
  · intro r hr u hu
    by_cases hrp : r < p
    · exact hnot r hrp u hu
    · have hsub : r - p < p := by omega
      have hreq : r = (r - p) + p := by omega
      rw [hreq, Function.iterate_add_apply, hTp u hu]
      exact hnot (r - p) hsub _ (hmaps' u hu)
  · intro u hu
    have h2 : 2 * p = p + p := by omega
    rw [h2, Function.iterate_add_apply, hTp u hu, hTp _ (hmaps' u hu), hsq u hu]

noncomputable def compFwd (c : A × ℝ × ℝ) : A × ℝ × ℝ := by
  classical
  exact if h : IsComp S x c.1 c.2.1 c.2.2 ∧ ∀ u ∈ Set.Icc c.2.1 c.2.2, u ∉ S.Fm c.1 then
    Classical.choose (comp_step_fwd S x hx_dom hx_step h.1 h.2)
  else c

noncomputable def compBwd (c : A × ℝ × ℝ) : A × ℝ × ℝ := by
  classical
  exact if h : IsComp S x c.1 c.2.1 c.2.2 ∧ ∀ v ∈ Set.Icc c.2.1 c.2.2, v ∉ S.Fp c.1 then
    Classical.choose (comp_step_bwd S x hx_dom hx_step h.1 h.2)
  else c

lemma compFwd_spec {c : A × ℝ × ℝ}
    (hc : IsComp S x c.1 c.2.1 c.2.2) (hdisj : ∀ u ∈ Set.Icc c.2.1 c.2.2, u ∉ S.Fm c.1) :
    let c' := compFwd S x hx_dom hx_step c
    IsComp S x c'.1 c'.2.1 c'.2.2 ∧ c'.2.2 - c'.2.1 = c.2.2 - c.2.1 ∧
    (∀ v ∈ Set.Icc c'.2.1 c'.2.2, v ∉ S.Fp c'.1) ∧
    (∀ u ∈ Set.Ioo c.2.1 c.2.2, (S.T (c.1, u)).1 = c'.1 ∧ (S.T (c.1, u)).2 ∈ Set.Ioo c'.2.1 c'.2.2) ∧
    (∀ v ∈ Set.Ioo c'.2.1 c'.2.2, (S.Tinv (c'.1, v)).1 = c.1 ∧ (S.Tinv (c'.1, v)).2 ∈ Set.Ioo c.2.1 c.2.2) := by
  classical
  have hcond : IsComp S x c.1 c.2.1 c.2.2 ∧ ∀ u ∈ Set.Icc c.2.1 c.2.2, u ∉ S.Fm c.1 := ⟨hc, hdisj⟩
  dsimp [compFwd]
  rw [dif_pos hcond]
  exact Classical.choose_spec (comp_step_fwd S x hx_dom hx_step hcond.1 hcond.2)

lemma compBwd_spec {c : A × ℝ × ℝ}
    (hc : IsComp S x c.1 c.2.1 c.2.2) (hdisj : ∀ v ∈ Set.Icc c.2.1 c.2.2, v ∉ S.Fp c.1) :
    let c' := compBwd S x hx_dom hx_step c
    IsComp S x c'.1 c'.2.1 c'.2.2 ∧ c'.2.2 - c'.2.1 = c.2.2 - c.2.1 ∧
    (∀ u ∈ Set.Icc c'.2.1 c'.2.2, u ∉ S.Fm c'.1) ∧
    (∀ v ∈ Set.Ioo c.2.1 c.2.2, (S.Tinv (c.1, v)).1 = c'.1 ∧ (S.Tinv (c.1, v)).2 ∈ Set.Ioo c'.2.1 c'.2.2) ∧
    (∀ u ∈ Set.Ioo c'.2.1 c'.2.2, (S.T (c'.1, u)).1 = c.1 ∧ (S.T (c'.1, u)).2 ∈ Set.Ioo c.2.1 c.2.2) := by
  classical
  have hcond : IsComp S x c.1 c.2.1 c.2.2 ∧ ∀ v ∈ Set.Icc c.2.1 c.2.2, v ∉ S.Fp c.1 := ⟨hc, hdisj⟩
  dsimp [compBwd]
  rw [dif_pos hcond]
  exact Classical.choose_spec (comp_step_bwd S x hx_dom hx_step hcond.1 hcond.2)

lemma compFwd_compBwd {c : A × ℝ × ℝ}
    (hc : IsComp S x c.1 c.2.1 c.2.2) (hdisj : ∀ v ∈ Set.Icc c.2.1 c.2.2, v ∉ S.Fp c.1) :
    compFwd S x hx_dom hx_step (compBwd S x hx_dom hx_step c) = c := by
  obtain ⟨hc', _, hFm', _, hT'⟩ := compBwd_spec S x hx_dom hx_step hc hdisj
  obtain ⟨hc'', _, _, hT'', _⟩ := compFwd_spec S x hx_dom hx_step hc' hFm'
  set c' := compBwd S x hx_dom hx_step c
  set c'' := compFwd S x hx_dom hx_step c'
  have hmid : (c'.2.1 + c'.2.2) / 2 ∈ Set.Ioo c'.2.1 c'.2.2 :=
    ⟨by linarith [hc'.2.1], by linarith [hc'.2.1]⟩
  have h1 := hT' _ hmid
  have h2 := hT'' _ hmid
  have hα : c''.1 = c.1 := h2.1.symm.trans h1.1
  have hu₂ : (S.T (c'.1, (c'.2.1 + c'.2.2) / 2)).2 ∈ Set.Ioo c''.2.1 c''.2.2 := h2.2
  have hc''_eq : IsComp S x c.1 c''.2.1 c''.2.2 := hα ▸ hc''
  obtain ⟨ha, hb⟩ := comp_eq_of_mem S x hc''_eq hc hu₂ h1.2
  exact Prod.ext hα (Prod.ext ha hb)

-- Forward iteration of compFwd eventually hits Fm
lemma comp_fwd_hits_Fm {c : A × ℝ × ℝ} (hc : IsComp S x c.1 c.2.1 c.2.2) :
    ∃ k : ℕ, ∃ u ∈ Set.Icc ((compFwd S x hx_dom hx_step)^[k] c).2.1
        ((compFwd S x hx_dom hx_step)^[k] c).2.2,
        u ∈ S.Fm ((compFwd S x hx_dom hx_step)^[k] c).1 := by
  classical
  let f := compFwd S x hx_dom hx_step
  by_contra hnone
  push Not at hnone
  have hgood : ∀ r : ℕ, IsComp S x (f^[r] c).1 (f^[r] c).2.1 (f^[r] c).2.2 ∧
      (f^[r] c).2.2 - (f^[r] c).2.1 = c.2.2 - c.2.1 := by
    intro r
    induction r with
    | zero => exact ⟨hc, rfl⟩
    | succ r ih =>
      have hsp := compFwd_spec S x hx_dom hx_step ih.1 (hnone r)
      rw [Function.iterate_succ_apply']
      exact ⟨hsp.1, hsp.2.1.trans ih.2⟩
  have hfin := finite_comps_ge S x (c.2.2 - c.2.1) (sub_pos.mpr hc.2.1)
  have hmem : ∀ r : ℕ, f^[r] c ∈ {d : A × ℝ × ℝ | IsComp S x d.1 d.2.1 d.2.2 ∧ c.2.2 - c.2.1 ≤ d.2.2 - d.2.1} :=
    fun r ↦ ⟨(hgood r).1, (hgood r).2.ge⟩
  -- Pigeonhole on finite set
  have hnotinj : ¬ Function.Injective (fun r : ℕ ↦ f^[r] c) := by
    intro hinj
    have hinf : (Set.range (fun r : ℕ ↦ f^[r] c)).Infinite := Set.infinite_range_of_injective hinj
    exact hinf (hfin.subset (by rintro _ ⟨r, rfl⟩; exact hmem r))
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  obtain ⟨r₁, r₂, heq, hne⟩ := hnotinj
  wlog hlt : r₁ < r₂ generalizing r₁ r₂
  · exact this r₂ r₁ heq.symm hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
  let c₁ := f^[r₁] c
  let p := r₂ - r₁
  have hp : 0 < p := by omega
  have hc₁ : IsComp S x c₁.1 c₁.2.1 c₁.2.2 := (hgood r₁).1
  have hfp : f^[p] c₁ = c₁ := by
    dsimp [c₁, p]
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, heq]
  have hmaps : ∀ m : ℕ, ∀ u ∈ Set.Ioo c₁.2.1 c₁.2.2,
      (S.T^[m] (c₁.1, u)).1 = (f^[m] c₁).1 ∧
      (S.T^[m] (c₁.1, u)).2 ∈ Set.Ioo (f^[m] c₁).2.1 (f^[m] c₁).2.2 := by
    intro m
    induction m with
    | zero => intro u hu; exact ⟨rfl, hu⟩
    | succ m ih =>
      intro u hu
      have hm := ih u hu
      have hfm : f^[m] c₁ = f^[m + r₁] c := by
        dsimp [c₁]; rw [← Function.iterate_add_apply]
      have hsp := compFwd_spec S x hx_dom hx_step (hfm ▸ (hgood (m + r₁)).1) (hfm ▸ hnone (m + r₁))
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hpair : S.T^[m] (c₁.1, u) = ((f^[m] c₁).1, (S.T^[m] (c₁.1, u)).2) := Prod.ext hm.1 rfl
      rw [hpair]
      exact hsp.2.2.2.1 _ hm.2
  apply no_periodic_interval_maps S hc₁.1 hc₁.2.1 hc₁.2.2.1 hp
  · intro m _ u hu
    have hm := hmaps m u hu
    have hfm : f^[m] c₁ = f^[m + r₁] c := by dsimp [c₁]; rw [← Function.iterate_add_apply]
    rw [hm.1]
    exact (hfm ▸ hnone (m + r₁)) _ ⟨hm.2.1.le, hm.2.2.le⟩
  · intro u hu
    have := hmaps p u hu
    rwa [hfp] at this

-- Backward iteration of compBwd eventually hits Fp
lemma comp_bwd_hits_Fp {c : A × ℝ × ℝ} (hc : IsComp S x c.1 c.2.1 c.2.2) :
    ∃ m : ℕ, ∃ v ∈ Set.Icc ((compBwd S x hx_dom hx_step)^[m] c).2.1
        ((compBwd S x hx_dom hx_step)^[m] c).2.2,
        v ∈ S.Fp ((compBwd S x hx_dom hx_step)^[m] c).1 := by
  classical
  let g := compBwd S x hx_dom hx_step
  let f := compFwd S x hx_dom hx_step
  by_contra hnone
  push Not at hnone
  have hgood : ∀ r : ℕ, IsComp S x (g^[r] c).1 (g^[r] c).2.1 (g^[r] c).2.2 ∧
      (g^[r] c).2.2 - (g^[r] c).2.1 = c.2.2 - c.2.1 := by
    intro r
    induction r with
    | zero => exact ⟨hc, rfl⟩
    | succ r ih =>
      have hsp := compBwd_spec S x hx_dom hx_step ih.1 (hnone r)
      rw [Function.iterate_succ_apply']
      exact ⟨hsp.1, hsp.2.1.trans ih.2⟩
  have hfin := finite_comps_ge S x (c.2.2 - c.2.1) (sub_pos.mpr hc.2.1)
  have hnotinj : ¬ Function.Injective (fun r : ℕ ↦ g^[r] c) := by
    intro hinj
    have hinf : (Set.range (fun r : ℕ ↦ g^[r] c)).Infinite := Set.infinite_range_of_injective hinj
    exact hinf (hfin.subset (by rintro _ ⟨r, rfl⟩; exact ⟨(hgood r).1, (hgood r).2.ge⟩))
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  obtain ⟨r₁, r₂, heq, hne⟩ := hnotinj
  wlog hlt : r₁ < r₂ generalizing r₁ r₂
  · exact this r₂ r₁ heq.symm hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
  let c₁ := g^[r₁] c
  let p := r₂ - r₁
  have hp : 0 < p := by omega
  have hgp : g^[p] c₁ = c₁ := by
    dsimp [c₁, p]; rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, heq]
  -- Define reversed forward sequence d j = g^[p - j] c₁ for j ≤ p
  have hd_Fm : ∀ j < p, ∀ u ∈ Set.Icc (g^[p - j] c₁).2.1 (g^[p - j] c₁).2.2,
      u ∉ S.Fm (g^[p - j] c₁).1 := by
    intro j hj
    have hsub : p - j = (p - j - 1) + 1 := by omega
    rw [hsub, Function.iterate_succ_apply']
    have hidx : g^[p - j - 1] c₁ = g^[p - j - 1 + r₁] c := by
      dsimp [c₁]; rw [← Function.iterate_add_apply]
    exact (compBwd_spec S x hx_dom hx_step (hidx ▸ (hgood _).1) (hidx ▸ hnone _)).2.2.1
  have hd_step : ∀ j < p, ∀ u ∈ Set.Ioo (g^[p - j] c₁).2.1 (g^[p - j] c₁).2.2,
      (S.T ((g^[p - j] c₁).1, u)).1 = (g^[p - (j + 1)] c₁).1 ∧
      (S.T ((g^[p - j] c₁).1, u)).2 ∈ Set.Ioo (g^[p - (j + 1)] c₁).2.1 (g^[p - (j + 1)] c₁).2.2 := by
    intro j hj u hu
    have hsub : p - j = (p - (j + 1)) + 1 := by omega
    have hu' : u ∈ Set.Ioo (g (g^[p - (j + 1)] c₁)).2.1 (g (g^[p - (j + 1)] c₁)).2.2 := by
      simpa only [hsub, Function.iterate_succ_apply'] using hu
    have hidx : g^[p - (j + 1)] c₁ = g^[p - (j + 1) + r₁] c := by
      dsimp [c₁]; rw [← Function.iterate_add_apply]
    have hsp := compBwd_spec S x hx_dom hx_step (hidx ▸ (hgood _).1) (hidx ▸ hnone _)
    have hres := hsp.2.2.2.2 u hu'
    simpa only [hsub, Function.iterate_succ_apply'] using hres
  have hmaps : ∀ j ≤ p, ∀ u ∈ Set.Ioo c₁.2.1 c₁.2.2,
      (S.T^[j] (c₁.1, u)).1 = (g^[p - j] c₁).1 ∧
      (S.T^[j] (c₁.1, u)).2 ∈ Set.Ioo (g^[p - j] c₁).2.1 (g^[p - j] c₁).2.2 := by
    intro j
    induction j with
    | zero => intro _ u hu; simpa [hgp] using hu
    | succ j ih =>
      intro hjp u hu
      have hj := ih (by omega) u hu
      rw [Function.iterate_succ_apply']
      have hpair : S.T^[j] (c₁.1, u) = ((g^[p - j] c₁).1, (S.T^[j] (c₁.1, u)).2) := Prod.ext hj.1 rfl
      rw [hpair]
      exact hd_step j (by omega) _ hj.2
  have hc₁ : IsComp S x c₁.1 c₁.2.1 c₁.2.2 := (hgood r₁).1
  apply no_periodic_interval_maps S hc₁.1 hc₁.2.1 hc₁.2.2.1 hp
  · intro j hj u hu
    have hjm := hmaps j hj.le u hu
    rw [hjm.1]
    exact hd_Fm j hj _ ⟨hjm.2.1.le, hjm.2.2.le⟩
  · intro u hu
    simpa using hmaps p le_rfl u hu

-- Finiteness of all components of W
include hx_dom hx_step in
lemma finite_all_comps : {c : A × ℝ × ℝ | IsComp S x c.1 c.2.1 c.2.2}.Finite := by
  classical
  let f := compFwd S x hx_dom hx_step
  let g := compBwd S x hx_dom hx_step
  let SFp := {c : A × ℝ × ℝ | IsComp S x c.1 c.2.1 c.2.2 ∧ ∃ p ∈ S.Fp c.1, p ∈ Set.Icc c.2.1 c.2.2}
  have hSFp_fin : SFp.Finite := by
    have hpt : ∀ (α : A) (p : ℝ), {q : ℝ × ℝ | IsComp S x α q.1 q.2 ∧ p ∈ Set.Icc q.1 q.2}.Finite := by
      intro α p
      let S1 := {q : ℝ × ℝ | IsComp S x α q.1 q.2 ∧ p ∈ Set.Ioo q.1 q.2}
      let S2 := {q : ℝ × ℝ | IsComp S x α q.1 q.2 ∧ p = q.1}
      let S3 := {q : ℝ × ℝ | IsComp S x α q.1 q.2 ∧ p = q.2}
      have hsub : {q : ℝ × ℝ | IsComp S x α q.1 q.2 ∧ p ∈ Set.Icc q.1 q.2} ⊆ S1 ∪ S2 ∪ S3 := by
        rintro ⟨a, b⟩ ⟨hc, hp1, hp2⟩
        rcases eq_or_lt_of_le hp1 with rfl | h1
        · exact Or.inl (Or.inr ⟨hc, rfl⟩)
        · rcases eq_or_lt_of_le hp2 with rfl | h2
          · exact Or.inr ⟨hc, rfl⟩
          · exact Or.inl (Or.inl ⟨hc, h1, h2⟩)
      have hS1 : S1.Subsingleton := by
        rintro ⟨a₁, b₁⟩ ⟨h1, hp1⟩ ⟨a₂, b₂⟩ ⟨h2, hp2⟩
        obtain ⟨ha, hb⟩ := comp_eq_of_mem S x h1 h2 hp1 hp2
        exact Prod.ext ha hb
      have hS2 : S2.Subsingleton := by
        rintro ⟨a₁, b₁⟩ ⟨h1, hp1⟩ ⟨a₂, b₂⟩ ⟨h2, hp2⟩
        subst hp1
        have ha2 : p = a₂ := hp2
        subst ha2
        have hu1 : (p + min b₁ b₂) / 2 ∈ Set.Ioo p b₁ :=
          ⟨by linarith [lt_min h1.2.1 h2.2.1], by linarith [min_le_left b₁ b₂, lt_min h1.2.1 h2.2.1]⟩
        have hu2 : (p + min b₁ b₂) / 2 ∈ Set.Ioo p b₂ :=
          ⟨by linarith [lt_min h1.2.1 h2.2.1], by linarith [min_le_right b₁ b₂, lt_min h1.2.1 h2.2.1]⟩
        obtain ⟨ha, hb⟩ := comp_eq_of_mem S x h1 h2 hu1 hu2
        exact Prod.ext ha hb
      have hS3 : S3.Subsingleton := by
        rintro ⟨a₁, b₁⟩ ⟨h1, hp1⟩ ⟨a₂, b₂⟩ ⟨h2, hp2⟩
        subst hp1
        have hb2 : p = b₂ := hp2
        subst hb2
        have hu1 : (max a₁ a₂ + p) / 2 ∈ Set.Ioo a₁ p :=
          ⟨by linarith [le_max_left a₁ a₂, max_lt h1.2.1 h2.2.1], by linarith [max_lt h1.2.1 h2.2.1]⟩
        have hu2 : (max a₁ a₂ + p) / 2 ∈ Set.Ioo a₂ p :=
          ⟨by linarith [le_max_right a₁ a₂, max_lt h1.2.1 h2.2.1], by linarith [max_lt h1.2.1 h2.2.1]⟩
        obtain ⟨ha, hb⟩ := comp_eq_of_mem S x h1 h2 hu1 hu2
        exact Prod.ext ha hb
      exact ((hS1.finite.union hS2.finite).union hS3.finite).subset hsub
    have hunion : SFp ⊆ ⋃ α : A, ⋃ p ∈ S.Fp α, (fun q : ℝ × ℝ ↦ (α, q)) ''
        {q : ℝ × ℝ | IsComp S x α q.1 q.2 ∧ p ∈ Set.Icc q.1 q.2} := by
      rintro ⟨α, a, b⟩ ⟨hc, p, hpF, hpI⟩
      simp only [Set.mem_iUnion, Set.mem_image]
      exact ⟨α, p, hpF, (a, b), ⟨hc, hpI⟩, rfl⟩
    refine Set.Finite.subset ?_ hunion
    exact Set.finite_iUnion fun α ↦ (S.Fp α).finite_toSet.biUnion fun p _ ↦ (hpt α p).image _
  -- For each c₀ ∈ SFp, choose a bound k(c₀) where f^[k] c₀ hits Fm
  have hk_ex : ∀ c₀ : SFp, ∃ k : ℕ, ∃ u ∈ Set.Icc (f^[k] c₀.1).2.1 (f^[k] c₀.1).2.2,
      u ∈ S.Fm (f^[k] c₀.1).1 :=
    fun c₀ ↦ comp_fwd_hits_Fm S x hx_dom hx_step c₀.2.1
  let kmin : SFp → ℕ := fun c₀ ↦ Nat.find (hk_ex c₀)
  have hcover : {c : A × ℝ × ℝ | IsComp S x c.1 c.2.1 c.2.2} ⊆
      ⋃ c₀ ∈ SFp, (fun r : ℕ ↦ f^[r] c₀) '' (Set.Iic (if h : c₀ ∈ SFp then kmin ⟨c₀, h⟩ else 0)) := by
    intro c hc
    have hbex := comp_bwd_hits_Fp S x hx_dom hx_step hc
    let m := Nat.find hbex
    have hm_hit : ∃ v ∈ Set.Icc (g^[m] c).2.1 (g^[m] c).2.2, v ∈ S.Fp (g^[m] c).1 := Nat.find_spec hbex
    have hm_lt : ∀ r < m, ∀ v ∈ Set.Icc (g^[r] c).2.1 (g^[r] c).2.2, v ∉ S.Fp (g^[r] c).1 := by
      intro r hr v hv hvF
      exact Nat.find_min hbex hr ⟨v, hv, hvF⟩
    have hcomp_g : ∀ r ≤ m, IsComp S x (g^[r] c).1 (g^[r] c).2.1 (g^[r] c).2.2 := by
      intro r
      induction r with
      | zero => intro _; exact hc
      | succ r ih =>
        intro hrm
        rw [Function.iterate_succ_apply']
        exact (compBwd_spec S x hx_dom hx_step (ih (by omega)) (hm_lt r (by omega))).1
    let c₀ := g^[m] c
    have hc₀_mem : c₀ ∈ SFp := by obtain ⟨v, hvI, hvF⟩ := hm_hit; exact ⟨hcomp_g m le_rfl, v, hvF, hvI⟩
    have hfg : ∀ j ≤ m, f^[j] c₀ = g^[m - j] c := by
      intro j
      induction j with
      | zero => intro _; rfl
      | succ j ih =>
        intro hjm
        rw [Function.iterate_succ_apply', ih (by omega)]
        have hsub : m - j = (m - (j + 1)) + 1 := by omega
        rw [hsub, Function.iterate_succ_apply']
        exact compFwd_compBwd S x hx_dom hx_step (hcomp_g (m - (j + 1)) (by omega)) (hm_lt _ (by omega))
    have hle_k : m ≤ kmin ⟨c₀, hc₀_mem⟩ := by
      by_contra hgt
      push Not at hgt
      have hspec := Nat.find_spec (hk_ex ⟨c₀, hc₀_mem⟩)
      set k := kmin ⟨c₀, hc₀_mem⟩
      rw [hfg k (by omega)] at hspec
      have hsub : m - k = (m - k - 1) + 1 := by omega
      rw [hsub, Function.iterate_succ_apply'] at hspec
      have hnotFm := (compBwd_spec S x hx_dom hx_step (hcomp_g (m - k - 1) (by omega)) (hm_lt _ (by omega))).2.2.1
      obtain ⟨u, huI, huFm⟩ := hspec
      exact hnotFm u huI huFm
    simp only [Set.mem_iUnion, Set.mem_image, Set.mem_Iic]
    refine ⟨c₀, hc₀_mem, m, ?_, ?_⟩
    · rw [dif_pos hc₀_mem]; exact hle_k
    · simpa using hfg m le_rfl
  refine Set.Finite.subset ?_ hcover
  exact hSFp_fin.biUnion fun c₀ _ ↦ (Set.finite_Iic _).image _

-- Interior endpoints of components of W
def EW : Set (A × ℝ) :=
  {p : A × ℝ | 0 < p.2 ∧ p.2 < S.L p.1 ∧ ∃ a b, IsComp S x p.1 a b ∧ (p.2 = a ∨ p.2 = b)}

include hx_dom hx_step in
lemma EW_finite : (EW S x).Finite := by
  have hsub : EW S x ⊆ (fun c : A × ℝ × ℝ ↦ (c.1, c.2.1)) '' {c | IsComp S x c.1 c.2.1 c.2.2} ∪
      (fun c : A × ℝ × ℝ ↦ (c.1, c.2.2)) '' {c | IsComp S x c.1 c.2.1 c.2.2} := by
    rintro ⟨α, u⟩ ⟨_, _, a, b, hc, rfl | rfl⟩
    · exact Or.inl ⟨(α, u, b), hc, rfl⟩
    · exact Or.inr ⟨(α, a, u), hc, rfl⟩
  have hfin := finite_all_comps S x hx_dom hx_step
  exact ((hfin.image _).union (hfin.image _)).subset hsub

lemma EW_mem_K {p : A × ℝ} (hp : p ∈ EW S x) : p.2 ∈ K S x p.1 := by
  rcases hp with ⟨h0, hL, a, b, hc, rfl | rfl⟩
  · exact hc.2.2.2.2.1.resolve_left (ne_of_gt h0)
  · exact hc.2.2.2.2.2.resolve_left (ne_of_lt hL)

include hx_dom hx_step in
lemma EW_fwd {p : A × ℝ} (hp : p ∈ EW S x) (hnu : p.2 ∉ S.Fm p.1) :
    S.T p ∈ EW S x := by
  rcases p with ⟨α, u⟩
  rcases hp with ⟨hu0, huL, a, b, hc, hab_eq⟩
  have huK : u ∈ K S x α := EW_mem_K S x ⟨hu0, huL, a, b, hc, hab_eq⟩
  obtain ⟨δ, β, ε, c, hδ, hε, _, _, _, hT, hFp, hTinv⟩ := T_local S hu0.le huL.le hnu
  have huI : u ∈ Set.Ioo (u - δ) (u + δ) := ⟨by linarith, by linarith⟩
  have hTu : S.T (α, u) = (β, ε * u + c) := hT u huI
  have hTuK : ε * u + c ∈ K S x β := by
    have := K_fwd S x hx_step huK hnu
    rwa [hTu] at this
  have hTu0 : 0 < ε * u + c := (hFp u huI).1
  have hTuL : ε * u + c < S.L β := (hFp u huI).2.1
  rw [hTu]
  refine ⟨hTu0, hTuL, ?_⟩
  -- Find a small open interval adjacent to ε * u + c that avoids K β
  have hside : (∃ η > 0, (ε * u + c + η < S.L β) ∧ ∀ v ∈ Set.Ioo (ε * u + c) (ε * u + c + η), v ∉ K S x β) ∨
      (∃ η > 0, (0 < ε * u + c - η) ∧ ∀ v ∈ Set.Ioo (ε * u + c - η) (ε * u + c), v ∉ K S x β) := by
    let η := min δ (b - a)
    have hη : 0 < η := lt_min hδ (sub_pos.mpr hc.2.1)
    have hnotK_img : ∀ y ∈ Set.Ioo (u - δ) (u + δ), y ∈ Set.Ioo a b → ε * y + c ∉ K S x β := by
      intro y hyI hyab hvK
      have hKb := K_bwd S x hx_dom hx_step hvK (hFp y hyI).2.2
      rw [hTinv y hyI] at hKb
      exact hc.2.2.2.1 y hyab hKb
    rcases hab_eq with rfl | rfl
    · rcases hε with rfl | rfl
      · left
        refine ⟨η / 2, half_pos hη, ?_, ?_⟩
        · have hy : u + η / 2 ∈ Set.Ioo (u - δ) (u + δ) :=
            ⟨by linarith, by linarith [min_le_left δ (b - u)]⟩
          linarith [(hFp (u + η / 2) hy).2.1]
        · intro v hv
          have hyI : v - c ∈ Set.Ioo (u - δ) (u + δ) :=
            ⟨by linarith [hv.1], by linarith [hv.2, min_le_left δ (b - u)]⟩
          have hyab : v - c ∈ Set.Ioo u b :=
            ⟨by linarith [hv.1], by linarith [hv.2, min_le_right δ (b - u)]⟩
          have := hnotK_img (v - c) hyI hyab
          simpa using this
      · right
        refine ⟨η / 2, half_pos hη, ?_, ?_⟩
        · have hy : u + η / 2 ∈ Set.Ioo (u - δ) (u + δ) :=
            ⟨by linarith, by linarith [min_le_left δ (b - u)]⟩
          linarith [(hFp (u + η / 2) hy).1]
        · intro v hv
          have hyI : c - v ∈ Set.Ioo (u - δ) (u + δ) :=
            ⟨by linarith [hv.2], by linarith [hv.1, min_le_left δ (b - u)]⟩
          have hyab : c - v ∈ Set.Ioo u b :=
            ⟨by linarith [hv.2], by linarith [hv.1, min_le_right δ (b - u)]⟩
          have := hnotK_img (c - v) hyI hyab
          have heq : (-1) * (c - v) + c = v := by ring
          rwa [heq] at this
    · rcases hε with rfl | rfl
      · right
        refine ⟨η / 2, half_pos hη, ?_, ?_⟩
        · have hy : u - η / 2 ∈ Set.Ioo (u - δ) (u + δ) :=
            ⟨by linarith [min_le_left δ (u - a)], by linarith⟩
          linarith [(hFp (u - η / 2) hy).1]
        · intro v hv
          have hyI : v - c ∈ Set.Ioo (u - δ) (u + δ) :=
            ⟨by linarith [hv.1, min_le_left δ (u - a)], by linarith [hv.2]⟩
          have hyab : v - c ∈ Set.Ioo a u :=
            ⟨by linarith [hv.1, min_le_right δ (u - a)], by linarith [hv.2]⟩
          have := hnotK_img (v - c) hyI hyab
          simpa using this
      · left
        refine ⟨η / 2, half_pos hη, ?_, ?_⟩
        · have hy : u - η / 2 ∈ Set.Ioo (u - δ) (u + δ) :=
            ⟨by linarith [min_le_left δ (u - a)], by linarith⟩
          linarith [(hFp (u - η / 2) hy).2.1]
        · intro v hv
          have hyI : c - v ∈ Set.Ioo (u - δ) (u + δ) :=
            ⟨by linarith [hv.2, min_le_left δ (u - a)], by linarith [hv.1]⟩
          have hyab : c - v ∈ Set.Ioo a u :=
            ⟨by linarith [hv.2, min_le_right δ (u - a)], by linarith [hv.1]⟩
          have := hnotK_img (c - v) hyI hyab
          have heq : (-1) * (c - v) + c = v := by ring
          rwa [heq] at this
  rcases hside with ⟨η, hη, hηL, hnot⟩ | ⟨η, hη, hη0, hnot⟩
  · have hm_in : (ε * u + c) + η / 2 ∈ Set.Ioo (ε * u + c) (ε * u + c + η) := ⟨by linarith, by linarith⟩
    obtain ⟨a', b', hc', hm'⟩ := exists_comp_of_not_K S x (by linarith) (by linarith) (hnot _ hm_in)
    refine ⟨a', b', hc', Or.inl ?_⟩
    change ε * u + c = a'
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have ha'_in : a' ∈ Set.Ioo (ε * u + c) (ε * u + c + η) := ⟨hlt, by linarith [hm'.1]⟩
      rcases hc'.2.2.2.2.1 with h0 | hK
      · linarith [hTu0]
      · exact hnot a' ha'_in hK
    · exact hc'.2.2.2.1 (ε * u + c) ⟨hgt, by linarith [hm'.2]⟩ hTuK
  · have hm_in : (ε * u + c) - η / 2 ∈ Set.Ioo (ε * u + c - η) (ε * u + c) := ⟨by linarith, by linarith⟩
    obtain ⟨a', b', hc', hm'⟩ := exists_comp_of_not_K S x (by linarith) (by linarith) (hnot _ hm_in)
    refine ⟨a', b', hc', Or.inr ?_⟩
    change ε * u + c = b'
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hc'.2.2.2.1 (ε * u + c) ⟨by linarith [hm'.1], hlt⟩ hTuK
    · have hb'_in : b' ∈ Set.Ioo (ε * u + c - η) (ε * u + c) := ⟨by linarith [hm'.2], hgt⟩
      rcases hc'.2.2.2.2.2 with hL | hK
      · linarith [hTuL]
      · exact hnot b' hb'_in hK

include hx_dom hx_step in
lemma EW_bwd {q : A × ℝ} (hq : q ∈ EW S x) (hnv : q.2 ∉ S.Fp q.1) :
    S.Tinv q ∈ EW S x := by
  rcases q with ⟨β, v⟩
  rcases hq with ⟨hv0, hvL, a, b, hc, hab_eq⟩
  have hvK : v ∈ K S x β := EW_mem_K S x ⟨hv0, hvL, a, b, hc, hab_eq⟩
  obtain ⟨δ, α, ε, c, hδ, hε, _, _, _, hTinv, hFm, hT⟩ := Tinv_local S hv0.le hvL.le hnv
  have hvI : v ∈ Set.Ioo (v - δ) (v + δ) := ⟨by linarith, by linarith⟩
  have hTv : S.Tinv (β, v) = (α, ε * v + c) := hTinv v hvI
  have hTvK : ε * v + c ∈ K S x α := by
    have := K_bwd S x hx_dom hx_step hvK hnv
    rwa [hTv] at this
  have hTv0 : 0 < ε * v + c := (hFm v hvI).1
  have hTvL : ε * v + c < S.L α := (hFm v hvI).2.1
  rw [hTv]
  refine ⟨hTv0, hTvL, ?_⟩
  have hside : (∃ η > 0, (ε * v + c + η < S.L α) ∧ ∀ u ∈ Set.Ioo (ε * v + c) (ε * v + c + η), u ∉ K S x α) ∨
      (∃ η > 0, (0 < ε * v + c - η) ∧ ∀ u ∈ Set.Ioo (ε * v + c - η) (ε * v + c), u ∉ K S x α) := by
    let η := min δ (b - a)
    have hη : 0 < η := lt_min hδ (sub_pos.mpr hc.2.1)
    have hnotK_img : ∀ y ∈ Set.Ioo (v - δ) (v + δ), y ∈ Set.Ioo a b → ε * y + c ∉ K S x α := by
      intro y hyI hyab huK
      have hKf := K_fwd S x hx_step huK (hFm y hyI).2.2
      rw [hT y hyI] at hKf
      exact hc.2.2.2.1 y hyab hKf
    rcases hab_eq with rfl | rfl
    · rcases hε with rfl | rfl
      · left
        refine ⟨η / 2, half_pos hη, ?_, ?_⟩
        · have hy : v + η / 2 ∈ Set.Ioo (v - δ) (v + δ) :=
            ⟨by linarith, by linarith [min_le_left δ (b - v)]⟩
          linarith [(hFm (v + η / 2) hy).2.1]
        · intro u hu
          have hyI : u - c ∈ Set.Ioo (v - δ) (v + δ) :=
            ⟨by linarith [hu.1], by linarith [hu.2, min_le_left δ (b - v)]⟩
          have hyab : u - c ∈ Set.Ioo v b :=
            ⟨by linarith [hu.1], by linarith [hu.2, min_le_right δ (b - v)]⟩
          have := hnotK_img (u - c) hyI hyab
          simpa using this
      · right
        refine ⟨η / 2, half_pos hη, ?_, ?_⟩
        · have hy : v + η / 2 ∈ Set.Ioo (v - δ) (v + δ) :=
            ⟨by linarith, by linarith [min_le_left δ (b - v)]⟩
          linarith [(hFm (v + η / 2) hy).1]
        · intro u hu
          have hyI : c - u ∈ Set.Ioo (v - δ) (v + δ) :=
            ⟨by linarith [hu.2], by linarith [hu.1, min_le_left δ (b - v)]⟩
          have hyab : c - u ∈ Set.Ioo v b :=
            ⟨by linarith [hu.2], by linarith [hu.1, min_le_right δ (b - v)]⟩
          have := hnotK_img (c - u) hyI hyab
          have heq : (-1) * (c - u) + c = u := by ring
          rwa [heq] at this
    · rcases hε with rfl | rfl
      · right
        refine ⟨η / 2, half_pos hη, ?_, ?_⟩
        · have hy : v - η / 2 ∈ Set.Ioo (v - δ) (v + δ) :=
            ⟨by linarith [min_le_left δ (v - a)], by linarith⟩
          linarith [(hFm (v - η / 2) hy).1]
        · intro u hu
          have hyI : u - c ∈ Set.Ioo (v - δ) (v + δ) :=
            ⟨by linarith [hu.1, min_le_left δ (v - a)], by linarith [hu.2]⟩
          have hyab : u - c ∈ Set.Ioo a v :=
            ⟨by linarith [hu.1, min_le_right δ (v - a)], by linarith [hu.2]⟩
          have := hnotK_img (u - c) hyI hyab
          simpa using this
      · left
        refine ⟨η / 2, half_pos hη, ?_, ?_⟩
        · have hy : v - η / 2 ∈ Set.Ioo (v - δ) (v + δ) :=
            ⟨by linarith [min_le_left δ (v - a)], by linarith⟩
          linarith [(hFm (v - η / 2) hy).2.1]
        · intro u hu
          have hyI : c - u ∈ Set.Ioo (v - δ) (v + δ) :=
            ⟨by linarith [hu.2, min_le_left δ (v - a)], by linarith [hu.1]⟩
          have hyab : c - u ∈ Set.Ioo a v :=
            ⟨by linarith [hu.2, min_le_right δ (v - a)], by linarith [hu.1]⟩
          have := hnotK_img (c - u) hyI hyab
          have heq : (-1) * (c - u) + c = u := by ring
          rwa [heq] at this
  rcases hside with ⟨η, hη, hηL, hnot⟩ | ⟨η, hη, hη0, hnot⟩
  · have hm_in : (ε * v + c) + η / 2 ∈ Set.Ioo (ε * v + c) (ε * v + c + η) := ⟨by linarith, by linarith⟩
    obtain ⟨a', b', hc', hm'⟩ := exists_comp_of_not_K S x (by linarith) (by linarith) (hnot _ hm_in)
    refine ⟨a', b', hc', Or.inl ?_⟩
    change ε * v + c = a'
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have ha'_in : a' ∈ Set.Ioo (ε * v + c) (ε * v + c + η) := ⟨hlt, by linarith [hm'.1]⟩
      rcases hc'.2.2.2.2.1 with h0 | hK
      · linarith [hTv0]
      · exact hnot a' ha'_in hK
    · exact hc'.2.2.2.1 (ε * v + c) ⟨hgt, by linarith [hm'.2]⟩ hTvK
  · have hm_in : (ε * v + c) - η / 2 ∈ Set.Ioo (ε * v + c - η) (ε * v + c) := ⟨by linarith, by linarith⟩
    obtain ⟨a', b', hc', hm'⟩ := exists_comp_of_not_K S x (by linarith) (by linarith) (hnot _ hm_in)
    refine ⟨a', b', hc', Or.inr ?_⟩
    change ε * v + c = b'
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hc'.2.2.2.1 (ε * v + c) ⟨by linarith [hm'.1], hlt⟩ hTvK
    · have hb'_in : b' ∈ Set.Ioo (ε * v + c - η) (ε * v + c) := ⟨by linarith [hm'.2], hgt⟩
      rcases hc'.2.2.2.2.2 with hL | hK
      · linarith [hTvL]
      · exact hnot b' hb'_in hK

-- No periodic point avoiding Fm
lemma no_periodic_point_not_Fm {α : A} {u : ℝ} {p : ℕ}
    (hu0 : 0 < u) (huL : u < S.L α) (hp : 0 < p)
    (hnot : ∀ r < p, (S.T^[r] (α, u)).2 ∉ S.Fm (S.T^[r] (α, u)).1)
    (hper : S.T^[p] (α, u) = (α, u)) : False := by
  -- Build a shrinking radius δ > 0 for r steps
  have hnbhd : ∀ r ≤ p, ∃ δ > 0, 0 ≤ u - δ ∧ u + δ ≤ S.L α ∧
      (∀ j < r, ∀ y ∈ Set.Ioo (u - δ) (u + δ), (S.T^[j] (α, y)).2 ∉ S.Fm (S.T^[j] (α, y)).1) ∧
      ∃ (β : A) (ε c : ℝ), (ε = 1 ∨ ε = -1) ∧
        (∀ y ∈ Set.Ioo (u - δ) (u + δ), S.T^[r] (α, y) = (β, ε * y + c)) ∧
        0 < ε * u + c ∧ ε * u + c < S.L β := by
    intro r
    induction r with
    | zero =>
      intro _
      let δ := min u (S.L α - u)
      refine ⟨δ, lt_min hu0 (sub_pos.mpr huL),
        by linarith [min_le_left u (S.L α - u)], by linarith [min_le_right u (S.L α - u)],
        fun _ h ↦ absurd h (Nat.not_lt_zero _), α, 1, 0, Or.inl rfl, fun y _ ↦ by simp,
        by simpa using hu0, by simpa using huL⟩
    | succ r ih =>
      intro hrp
      obtain ⟨δ₁, hδ₁, ha₁, hb₁, hnot₁, β, ε, c, hε, hTr, hdom0, hdomL⟩ := ih (by omega)
      have huI₁ : u ∈ Set.Ioo (u - δ₁) (u + δ₁) := ⟨by linarith, by linarith⟩
      have hnot_r : ε * u + c ∉ S.Fm β := by
        have := hnot r (by omega)
        rwa [hTr u huI₁] at this
      obtain ⟨δ₂, γ, ε₂, c₂, hδ₂, hε₂, _, _, hFm₂, hTβ, hFp₂, _⟩ :=
        T_local S hdom0.le hdomL.le hnot_r
      let δ := min δ₁ δ₂
      have hδ : 0 < δ := lt_min hδ₁ hδ₂
      have hsub₁ : ∀ y ∈ Set.Ioo (u - δ) (u + δ), y ∈ Set.Ioo (u - δ₁) (u + δ₁) := fun y hy ↦
        ⟨by linarith [hy.1, min_le_left δ₁ δ₂], by linarith [hy.2, min_le_left δ₁ δ₂]⟩
      have hsub₂ : ∀ y ∈ Set.Ioo (u - δ) (u + δ), ε * y + c ∈ Set.Ioo ((ε * u + c) - δ₂) ((ε * u + c) + δ₂) := by
        intro y hy
        rcases hε with rfl | rfl
        · exact ⟨by linarith [hy.1, min_le_right δ₁ δ₂], by linarith [hy.2, min_le_right δ₁ δ₂]⟩
        · exact ⟨by linarith [hy.2, min_le_right δ₁ δ₂], by linarith [hy.1, min_le_right δ₁ δ₂]⟩
      refine ⟨δ, hδ, by linarith [min_le_left δ₁ δ₂], by linarith [min_le_left δ₁ δ₂], ?_,
        γ, ε₂ * ε, ε₂ * c + c₂, ?_, ?_, ?_, ?_⟩
      · intro j hj y hy
        by_cases hjr : j < r
        · exact hnot₁ j hjr y (hsub₁ y hy)
        · have hj_eq : j = r := by omega
          subst hj_eq
          rw [hTr y (hsub₁ y hy)]
          exact hFm₂ _ (hsub₂ y hy)
      · rcases hε with rfl | rfl <;> rcases hε₂ with rfl | rfl <;> norm_num
      · intro y hy
        rw [Function.iterate_succ_apply', hTr y (hsub₁ y hy), hTβ _ (hsub₂ y hy)]
        congr 1; ring
      · have := (hFp₂ (ε * u + c) ⟨by linarith, by linarith⟩).1
        linarith
      · have := (hFp₂ (ε * u + c) ⟨by linarith, by linarith⟩).2.1
        linarith
  obtain ⟨δ, hδ, ha, hb, hnot_int, β, ε, c, hε, hTp, _, _⟩ := hnbhd p le_rfl
  have huI : u ∈ Set.Ioo (u - δ) (u + δ) := ⟨by linarith, by linarith⟩
  have hfix := hTp u huI
  rw [hper] at hfix
  have hβα : β = α := (Prod.ext_iff.mp hfix).1.symm
  have hcu : ε * u + c = u := (Prod.ext_iff.mp hfix).2.symm
  subst β
  apply no_periodic_interval_maps S ha (by linarith) hb hp hnot_int
  intro y hy
  rw [hTp y hy]
  refine ⟨rfl, ?_⟩
  rcases hε with rfl | rfl
  · exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  · exact ⟨by linarith [hy.2], by linarith [hy.1]⟩

include hx_dom hx_step in
lemma EW_empty : EW S x = ∅ := by
  classical
  ext p
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hp
  -- Forward from p hits Fm
  have hfwd_ex : ∃ k : ℕ, (S.T^[k] p).2 ∈ S.Fm (S.T^[k] p).1 := by
    by_contra hnone
    push Not at hnone
    have hinEW : ∀ r : ℕ, S.T^[r] p ∈ EW S x := by
      intro r
      induction r with
      | zero => exact hp
      | succ r ih =>
        rw [Function.iterate_succ_apply']
        exact EW_fwd S x hx_dom hx_step ih (hnone r)
    have hnotinj : ¬ Function.Injective (fun r : ℕ ↦ S.T^[r] p) := by
      intro hinj
      have hinf := Set.infinite_range_of_injective hinj
      exact hinf ((EW_finite S x hx_dom hx_step).subset (by rintro _ ⟨r, rfl⟩; exact hinEW r))
    rw [Function.Injective] at hnotinj
    push Not at hnotinj
    obtain ⟨r₁, r₂, heq, hne⟩ := hnotinj
    wlog hlt : r₁ < r₂ generalizing r₁ r₂
    · exact this r₂ r₁ heq.symm hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
    let q := S.T^[r₁] p
    have hqEW : q ∈ EW S x := hinEW r₁
    have hqper : S.T^[r₂ - r₁] q = q := by
      dsimp [q]; rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, heq]
    have hqnot : ∀ j < r₂ - r₁, (S.T^[j] q).2 ∉ S.Fm (S.T^[j] q).1 := by
      intro j _
      dsimp [q]; rw [← Function.iterate_add_apply]; exact hnone (j + r₁)
    exact no_periodic_point_not_Fm S hqEW.1 hqEW.2.1 (by omega) hqnot hqper
  -- Backward from p hits Fp
  have hbwd_ex : ∃ m : ℕ, (S.Tinv^[m] p).2 ∈ S.Fp (S.Tinv^[m] p).1 := by
    by_contra hnone
    push Not at hnone
    have hinEW : ∀ r : ℕ, S.Tinv^[r] p ∈ EW S x := by
      intro r
      induction r with
      | zero => exact hp
      | succ r ih =>
        rw [Function.iterate_succ_apply']
        exact EW_bwd S x hx_dom hx_step ih (hnone r)
    have hnotinj : ¬ Function.Injective (fun r : ℕ ↦ S.Tinv^[r] p) := by
      intro hinj
      have hinf := Set.infinite_range_of_injective hinj
      exact hinf ((EW_finite S x hx_dom hx_step).subset (by rintro _ ⟨r, rfl⟩; exact hinEW r))
    rw [Function.Injective] at hnotinj
    push Not at hnotinj
    obtain ⟨r₁, r₂, heq, hne⟩ := hnotinj
    wlog hlt : r₁ < r₂ generalizing r₁ r₂
    · exact this r₂ r₁ heq.symm hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
    let q := S.Tinv^[r₁] p
    let per := r₂ - r₁
    have hqper : S.Tinv^[per] q = q := by
      dsimp [q, per]; rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, heq]
    have hTq : ∀ j ≤ per, S.T^[j] q = S.Tinv^[per - j] q := by
      intro j
      induction j with
      | zero => intro _; simpa using hqper.symm
      | succ j ih =>
        intro hjp
        rw [Function.iterate_succ_apply', ih (by omega)]
        have hsub : per - j = (per - (j + 1)) + 1 := by omega
        rw [hsub, Function.iterate_succ_apply']
        have hidx : S.Tinv^[per - (j + 1)] q = S.Tinv^[per - (j + 1) + r₁] p := by
          dsimp [q]; rw [← Function.iterate_add_apply]
        have hEW := hidx ▸ hinEW (per - (j + 1) + r₁)
        have hFp := hidx ▸ hnone (per - (j + 1) + r₁)
        exact (Tinv_inv_of_not_Fp S hEW.1.le hEW.2.1.le hFp).2.2.2
    have hqnot : ∀ j < per, (S.T^[j] q).2 ∉ S.Fm (S.T^[j] q).1 := by
      intro j hj
      rw [hTq j hj.le]
      have hsub : per - j = (per - j - 1) + 1 := by omega
      rw [hsub, Function.iterate_succ_apply']
      have hidx : S.Tinv^[per - j - 1] q = S.Tinv^[per - j - 1 + r₁] p := by
        dsimp [q]; rw [← Function.iterate_add_apply]
      have hEW := hidx ▸ hinEW (per - j - 1 + r₁)
      have hFp := hidx ▸ hnone (per - j - 1 + r₁)
      exact (Tinv_inv_of_not_Fp S hEW.1.le hEW.2.1.le hFp).2.2.1
    have hqEW : q ∈ EW S x := hinEW r₁
    exact no_periodic_point_not_Fm S hqEW.1 hqEW.2.1 (by omega) hqnot (by simpa using hTq per le_rfl)
  let k := Nat.find hfwd_ex
  let m := Nat.find hbwd_ex
  have hk_hit : (S.T^[k] p).2 ∈ S.Fm (S.T^[k] p).1 := Nat.find_spec hfwd_ex
  have hk_lt : ∀ r < k, (S.T^[r] p).2 ∉ S.Fm (S.T^[r] p).1 := fun r hr ↦ Nat.find_min hfwd_ex hr
  have hm_hit : (S.Tinv^[m] p).2 ∈ S.Fp (S.Tinv^[m] p).1 := Nat.find_spec hbwd_ex
  have hm_lt : ∀ r < m, (S.Tinv^[r] p).2 ∉ S.Fp (S.Tinv^[r] p).1 := fun r hr ↦ Nat.find_min hbwd_ex hr
  have hfEW : ∀ r ≤ k, S.T^[r] p ∈ EW S x := by
    intro r
    induction r with
    | zero => intro _; exact hp
    | succ r ih => intro hr; rw [Function.iterate_succ_apply']; exact EW_fwd S x hx_dom hx_step (ih (by omega)) (hk_lt r (by omega))
  have hbEW : ∀ r ≤ m, S.Tinv^[r] p ∈ EW S x := by
    intro r
    induction r with
    | zero => intro _; exact hp
    | succ r ih => intro hr; rw [Function.iterate_succ_apply']; exact EW_bwd S x hx_dom hx_step (ih (by omega)) (hm_lt r (by omega))
  let p₀ := S.Tinv^[m] p
  have hp₀EW : p₀ ∈ EW S x := hbEW m le_rfl
  have hTp₀ : ∀ j ≤ m, S.T^[j] p₀ = S.Tinv^[m - j] p := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hjm
      rw [Function.iterate_succ_apply', ih (by omega)]
      have hsub : m - j = (m - (j + 1)) + 1 := by omega
      rw [hsub, Function.iterate_succ_apply']
      have hEW := hbEW (m - (j + 1)) (by omega)
      exact (Tinv_inv_of_not_Fp S hEW.1.le hEW.2.1.le (hm_lt _ (by omega))).2.2.2
  have hTm : S.T^[m] p₀ = p := by simpa using hTp₀ m le_rfl
  have hTmk : S.T^[m + k] p₀ = S.T^[k] p := by
    rw [Nat.add_comm, Function.iterate_add_apply, hTm]
  have hpkEW : S.T^[k] p ∈ EW S x := hfEW k le_rfl
  apply S.h_no_conn p₀.1 p₀.2 (m + k) hp₀EW.1 hp₀EW.2.1 hm_hit
  · intro r hr
    by_cases hrm : r < m
    · rw [Prod.mk.eta, hTp₀ r hrm.le]
      have hsub : m - r = (m - r - 1) + 1 := by omega
      rw [hsub, Function.iterate_succ_apply']
      have hEW := hbEW (m - r - 1) (by omega)
      exact (Tinv_inv_of_not_Fp S hEW.1.le hEW.2.1.le (hm_lt _ (by omega))).2.2.1
    · have hreq : r = (r - m) + m := by omega
      rw [Prod.mk.eta, hreq, Function.iterate_add_apply, hTm]
      exact hk_lt (r - m) (by omega)
  · rw [Prod.mk.eta, hTmk]; exact hpkEW.1
  · rw [Prod.mk.eta, hTmk]; exact hpkEW.2.1
  · rw [Prod.mk.eta, hTmk]; exact hk_hit

include hx_dom hx_step in
theorem iet_minimal_dichotomy (α : A) :
    (∀ u ∈ Set.Ioo 0 (S.L α), u ∈ K S x α) ∨
    (∀ u ∈ Set.Ioo 0 (S.L α), u ∉ K S x α) := by
  by_cases hall : ∀ u ∈ Set.Ioo 0 (S.L α), u ∈ K S x α
  · exact Or.inl hall
  · right
    push Not at hall
    obtain ⟨u₀, hu₀, hnu₀⟩ := hall
    obtain ⟨a, b, hc, _⟩ := exists_comp_of_not_K S x hu₀.1 hu₀.2 hnu₀
    have ha0 : a = 0 := by
      by_contra hne
      have ha_pos : 0 < a := lt_of_le_of_ne hc.1 (Ne.symm hne)
      have ha_lt : a < S.L α := lt_of_lt_of_le hc.2.1 hc.2.2.1
      have hmem : (α, a) ∈ EW S x := ⟨ha_pos, ha_lt, a, b, hc, Or.inl rfl⟩
      rw [EW_empty S x hx_dom hx_step] at hmem
      exact hmem
    have hbL : b = S.L α := by
      by_contra hne
      have hb_lt : b < S.L α := lt_of_le_of_ne hc.2.2.1 hne
      have hb_pos : 0 < b := lt_of_le_of_lt hc.1 hc.2.1
      have hmem : (α, b) ∈ EW S x := ⟨hb_pos, hb_lt, a, b, hc, Or.inr rfl⟩
      rw [EW_empty S x hx_dom hx_step] at hmem
      exact hmem
    subst ha0; subst hbL
    exact hc.2.2.2.1

end OmegaLimit
end IETProof
-- === LAYER 2: 2D GEOMETRY, UNFOLDING, AND GOOD DIRECTION ===

def cross (a b : Point) : ℝ := a.1 * b.2 - a.2 * b.1

def displacement (a b : Point) : Point := (a.1 - b.1, a.2 - b.2)

noncomputable def rTime (r : Ray) (m : Mirror) : ℝ :=
  cross (displacement m.startPoint r.origin) m.tangent / cross r.direction m.tangent

noncomputable def rParam (r : Ray) (m : Mirror) : ℝ :=
  cross (displacement m.startPoint r.origin) r.direction / cross r.direction m.tangent

def rMeets (r : Ray) (m : Mirror) : Prop :=
  cross r.direction m.tangent ≠ 0 ∧ 0 < rTime r m ∧ 0 < rParam r m ∧ rParam r m < 1

noncomputable def rSucc (r : Ray) (m : Mirror) : Ray :=
  ⟨advance r.origin r.direction (rTime r m), reflected m r.direction⟩

def rFirst {n : ℕ} (m : Fin n → Mirror) (r : Ray) (i : Fin n) : Prop :=
  rMeets r (m i) ∧ ∀ j, rMeets r (m j) → rTime r (m i) ≤ rTime r (m j)

def rInfiniteTrace {n : ℕ} (m : Fin n → Mirror) (r : Ray) : Prop :=
  ∃ (states : ℕ → Ray) (indices : ℕ → Fin n), states 0 = r ∧
    ∀ k, rFirst m (states k) (indices k) ∧
      states (k + 1) = rSucc (states k) (m (indices k))

def rDirOrbit {n : ℕ} (mirrors : Fin n → Mirror) (v : Point) : Set Point :=
  Set.range fun is : List (Fin n) ↦ is.foldl (fun w i ↦ reflected (mirrors i) w) v

lemma h1_defeq :
    (∀ (n : ℕ) (mirrors : Fin n → Mirror) (source : Point),
      (∀ v : Point, (rDirOrbit mirrors v).Finite) →
      (∀ i j, i ≠ j → Disjoint (mirrors i).closedSegment (mirrors j).closedSegment) →
      (∀ i, source ∉ (mirrors i).closedSegment) →
      ∃ v : Point, v ≠ (0, 0) ∧ ¬ rInfiniteTrace mirrors ⟨source, v⟩) →
    OMA.R_mo_286155_R1.H1 :=
  id

lemma dot_self_pos {u : Point} (hu : u ≠ (0, 0)) : 0 < dot u u := by
  dsimp [dot]
  have h1 : 0 ≤ u.1 * u.1 := mul_self_nonneg u.1
  have h2 : 0 ≤ u.2 * u.2 := mul_self_nonneg u.2
  rcases lt_or_eq_of_le h1 with h1' | h1'
  · linarith
  · rcases lt_or_eq_of_le h2 with h2' | h2'
    · linarith
    · exfalso
      have hx : u.1 = 0 := mul_self_eq_zero.mp h1'.symm
      have hy : u.2 = 0 := mul_self_eq_zero.mp h2'.symm
      exact hu (Prod.ext hx hy)

lemma tangent_ne_zero (m : Mirror) : m.tangent ≠ (0, 0) := by
  intro h
  apply m.nondegenerate
  have h1 : m.endPoint.1 - m.startPoint.1 = 0 := congrArg Prod.fst h
  have h2 : m.endPoint.2 - m.startPoint.2 = 0 := congrArg Prod.snd h
  exact Prod.ext (by linarith) (by linarith)

lemma dot_tangent_pos (m : Mirror) : 0 < dot m.tangent m.tangent :=
  dot_self_pos (tangent_ne_zero m)

lemma dot_tangent_ne_zero (m : Mirror) : dot m.tangent m.tangent ≠ 0 :=
  ne_of_gt (dot_tangent_pos m)

lemma reflected_add (m : Mirror) (x₁ x₂ y₁ y₂ : ℝ) :
    reflected m (x₁ + y₁, x₂ + y₂) =
      ((reflected m (x₁, x₂)).1 + (reflected m (y₁, y₂)).1,
       (reflected m (x₁, x₂)).2 + (reflected m (y₁, y₂)).2) := by
  apply Prod.ext <;> (dsimp [reflected, dot]; ring)

lemma reflected_smul (m : Mirror) (a x₁ x₂ : ℝ) :
    reflected m (a * x₁, a * x₂) =
      (a * (reflected m (x₁, x₂)).1, a * (reflected m (x₁, x₂)).2) := by
  apply Prod.ext <;> (dsimp [reflected, dot]; ring)

lemma reflected_sub (m : Mirror) (x₁ x₂ y₁ y₂ : ℝ) :
    reflected m (x₁ - y₁, x₂ - y₂) =
      ((reflected m (x₁, x₂)).1 - (reflected m (y₁, y₂)).1,
       (reflected m (x₁, x₂)).2 - (reflected m (y₁, y₂)).2) := by
  apply Prod.ext <;> (dsimp [reflected, dot]; ring)

lemma reflected_tangent (m : Mirror) : reflected m m.tangent = m.tangent := by
  have hd := dot_tangent_ne_zero m
  apply Prod.ext <;> (dsimp [reflected]; rw [mul_div_cancel_right₀ _ hd]; ring)

lemma reflected_involutive (m : Mirror) (v : Point) : reflected m (reflected m v) = v := by
  have hd := dot_tangent_ne_zero m
  have hdot : dot (reflected m v) m.tangent = dot v m.tangent := by
    dsimp [reflected, dot]
    have h1 : (2 * (v.1 * m.tangent.1 + v.2 * m.tangent.2) / (m.tangent.1 * m.tangent.1 + m.tangent.2 * m.tangent.2) * m.tangent.1 - v.1) * m.tangent.1 +
        (2 * (v.1 * m.tangent.1 + v.2 * m.tangent.2) / (m.tangent.1 * m.tangent.1 + m.tangent.2 * m.tangent.2) * m.tangent.2 - v.2) * m.tangent.2 =
        2 * (v.1 * m.tangent.1 + v.2 * m.tangent.2) / (m.tangent.1 * m.tangent.1 + m.tangent.2 * m.tangent.2) * (m.tangent.1 * m.tangent.1 + m.tangent.2 * m.tangent.2) -
        (v.1 * m.tangent.1 + v.2 * m.tangent.2) := by ring
    dsimp [dot] at hd
    rw [h1, div_mul_cancel₀ _ hd]; ring
  apply Prod.ext
  · change 2 * dot (reflected m v) m.tangent / dot m.tangent m.tangent * m.tangent.1 - (reflected m v).1 = v.1
    rw [hdot]; dsimp [reflected]; ring
  · change 2 * dot (reflected m v) m.tangent / dot m.tangent m.tangent * m.tangent.2 - (reflected m v).2 = v.2
    rw [hdot]; dsimp [reflected]; ring

lemma dot_reflected (m : Mirror) (v : Point) : dot (reflected m v) (reflected m v) = dot v v := by
  have hd := dot_tangent_ne_zero m
  let k := 2 * dot v m.tangent / dot m.tangent m.tangent
  have hk : k * dot m.tangent m.tangent = 2 * dot v m.tangent := div_mul_cancel₀ _ hd
  change (k * m.tangent.1 - v.1) * (k * m.tangent.1 - v.1) +
    (k * m.tangent.2 - v.2) * (k * m.tangent.2 - v.2) = v.1 * v.1 + v.2 * v.2
  have h1 : (k * m.tangent.1 - v.1) * (k * m.tangent.1 - v.1) +
      (k * m.tangent.2 - v.2) * (k * m.tangent.2 - v.2) =
      k * (k * dot m.tangent m.tangent - 2 * dot v m.tangent) + (v.1 * v.1 + v.2 * v.2) := by
    dsimp [dot]; ring
  rw [h1, hk, sub_self, mul_zero, zero_add]

lemma cross_reflected_tangent (m : Mirror) (v : Point) :
    cross (reflected m v) m.tangent = -cross v m.tangent := by
  dsimp [reflected, cross]
  ring

lemma reflected_ne_zero {m : Mirror} {v : Point} (hv : v ≠ (0, 0)) : reflected m v ≠ (0, 0) := by
  intro h
  have := reflected_involutive m v
  rw [h] at this
  have h0 : reflected m (0, 0) = (0, 0) := by simp [reflected, dot]
  rw [h0] at this
  exact hv this.symm

lemma advance_zero (p v : Point) : advance p v 0 = p := by
  ext <;> simp [advance]

lemma advance_add (p v : Point) (t₁ t₂ : ℝ) :
    advance (advance p v t₁) v t₂ = advance p v (t₁ + t₂) := by
  ext <;> simp [advance] <;> ring

lemma solve_intersection {r : Ray} {m : Mirror} {t s : ℝ}
    (h : advance r.origin r.direction t = advance m.startPoint m.tangent s)
    (hd : cross r.direction m.tangent ≠ 0) : t = rTime r m ∧ s = rParam r m := by
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  simp only [advance] at hx hy
  constructor
  · apply (eq_div_iff hd).mpr
    simp only [cross, displacement]
    linear_combination hx * m.tangent.2 - hy * m.tangent.1
  · apply (eq_div_iff hd).mpr
    simp only [cross, displacement]
    linear_combination hx * r.direction.2 - hy * r.direction.1

lemma intersection_at_time {r : Ray} {m : Mirror} (hd : cross r.direction m.tangent ≠ 0) :
    advance r.origin r.direction (rTime r m) = advance m.startPoint m.tangent (rParam r m) := by
  let d := cross r.direction m.tangent
  let a := cross (displacement m.startPoint r.origin) m.tangent
  let b := cross (displacement m.startPoint r.origin) r.direction
  have coord (o p v w : ℝ) (h : o * d + a * v = p * d + b * w) :
      o + (a / d) * v = p + (b / d) * w := by
    apply mul_right_cancel₀ hd
    have c1 : a / d * v * d = a * v := by rw [mul_right_comm, div_mul_cancel₀ _ hd]
    have c2 : b / d * w * d = b * w := by rw [mul_right_comm, div_mul_cancel₀ _ hd]
    rw [add_mul, add_mul, c1, c2]; exact h
  apply Prod.ext
  · exact coord _ _ _ _ (by dsimp [d, a, b, cross, displacement]; ring)
  · exact coord _ _ _ _ (by dsimp [d, a, b, cross, displacement]; ring)

noncomputable def affineReflect (m : Mirror) (p : Point) : Point :=
  advance m.startPoint (reflected m (displacement p m.startPoint)) 1

lemma affineReflect_on_line (m : Mirror) (s : ℝ) :
    affineReflect m (advance m.startPoint m.tangent s) = advance m.startPoint m.tangent s := by
  have hdisp : displacement (advance m.startPoint m.tangent s) m.startPoint =
      (s * m.tangent.1, s * m.tangent.2) := by
    ext <;> simp [displacement, advance]
  dsimp [affineReflect]
  rw [hdisp, reflected_smul, reflected_tangent]
  ext <;> simp [advance]

lemma affineReflect_advance (m : Mirror) (p w : Point) (t : ℝ) :
    affineReflect m (advance p w t) = advance (affineReflect m p) (reflected m w) t := by
  have hdisp : displacement (advance p w t) m.startPoint =
      ((displacement p m.startPoint).1 + (t * w.1),
       (displacement p m.startPoint).2 + (t * w.2)) := by
    ext <;> simp [displacement, advance] <;> ring
  dsimp [affineReflect]
  rw [hdisp, reflected_add, reflected_smul]
  ext <;> simp [advance] <;> ring

inductive AffStep (n : ℕ) where
  | refl (i : Fin n)
  | shiftX (pos : Bool)
  | shiftY (pos : Bool)
  deriving DecidableEq

instance (n : ℕ) : Countable (AffStep n) := by
  refine Function.Injective.countable (f := fun s : AffStep n ↦
    match s with
    | .refl i => Sum.inl i
    | .shiftX b => Sum.inr (Sum.inl b)
    | .shiftY b => Sum.inr (Sum.inr b)) ?_
  intro a b h
  cases a <;> cases b <;> simp_all

noncomputable def stepAff (R : ℝ) {n : ℕ} (mirrors : Fin n → Mirror) : AffStep n → Point → Point
  | .refl i, p => affineReflect (mirrors i) p
  | .shiftX true, p => (p.1 + 2 * R, p.2)
  | .shiftX false, p => (p.1 - 2 * R, p.2)
  | .shiftY true, p => (p.1, p.2 + 2 * R)
  | .shiftY false, p => (p.1, p.2 - 2 * R)

noncomputable def stepLin {n : ℕ} (mirrors : Fin n → Mirror) : AffStep n → Point → Point
  | .refl i, w => reflected (mirrors i) w
  | .shiftX _, w => w
  | .shiftY _, w => w

lemma stepAff_advance (R : ℝ) {n : ℕ} (mirrors : Fin n → Mirror) (s : AffStep n) (p w : Point) (t : ℝ) :
    stepAff R mirrors s (advance p w t) = advance (stepAff R mirrors s p) (stepLin mirrors s w) t := by
  cases s with
  | refl i => exact affineReflect_advance (mirrors i) p w t
  | shiftX b =>
    cases b
    · exact Prod.ext (by dsimp [stepAff, stepLin, advance]; ring) rfl
    · exact Prod.ext (by dsimp [stepAff, stepLin, advance]; ring) rfl
  | shiftY b =>
    cases b
    · exact Prod.ext rfl (by dsimp [stepAff, stepLin, advance]; ring)
    · exact Prod.ext rfl (by dsimp [stepAff, stepLin, advance]; ring)

noncomputable def applyAff (R : ℝ) {n : ℕ} (mirrors : Fin n → Mirror)
    (steps : List (AffStep n)) (p : Point) : Point :=
  steps.foldl (fun q s ↦ stepAff R mirrors s q) p

noncomputable def applyLin {n : ℕ} (mirrors : Fin n → Mirror)
    (steps : List (AffStep n)) (w : Point) : Point :=
  steps.foldl (fun u s ↦ stepLin mirrors s u) w

lemma applyAff_advance (R : ℝ) {n : ℕ} (mirrors : Fin n → Mirror)
    (steps : List (AffStep n)) (p w : Point) (t : ℝ) :
    applyAff R mirrors steps (advance p w t) =
      advance (applyAff R mirrors steps p) (applyLin mirrors steps w) t := by
  induction steps generalizing p w with
  | nil => rfl
  | cons s ss ih =>
    simp only [applyAff, applyLin, List.foldl_cons]
    rw [stepAff_advance]
    exact ih _ _

lemma applyAff_append (R : ℝ) {n : ℕ} (mirrors : Fin n → Mirror)
    (s₁ s₂ : List (AffStep n)) (p : Point) :
    applyAff R mirrors (s₁ ++ s₂) p = applyAff R mirrors s₂ (applyAff R mirrors s₁ p) :=
  List.foldl_append

lemma applyLin_append {n : ℕ} (mirrors : Fin n → Mirror)
    (s₁ s₂ : List (AffStep n)) (w : Point) :
    applyLin mirrors (s₁ ++ s₂) w = applyLin mirrors s₂ (applyLin mirrors s₁ w) :=
  List.foldl_append

noncomputable def foldRefl {n : ℕ} (mirrors : Fin n → Mirror) (is : List (Fin n)) (v : Point) : Point :=
  is.foldl (fun w i ↦ reflected (mirrors i) w) v

lemma foldRefl_add {n : ℕ} (mirrors : Fin n → Mirror) (is : List (Fin n)) (x₁ x₂ y₁ y₂ : ℝ) :
    foldRefl mirrors is (x₁ + y₁, x₂ + y₂) =
      ((foldRefl mirrors is (x₁, x₂)).1 + (foldRefl mirrors is (y₁, y₂)).1,
       (foldRefl mirrors is (x₁, x₂)).2 + (foldRefl mirrors is (y₁, y₂)).2) := by
  induction is generalizing x₁ x₂ y₁ y₂ with
  | nil => rfl
  | cons i is ih =>
    simp only [foldRefl, List.foldl_cons]
    rw [reflected_add]
    exact ih _ _ _ _

lemma foldRefl_smul {n : ℕ} (mirrors : Fin n → Mirror) (is : List (Fin n)) (a x₁ x₂ : ℝ) :
    foldRefl mirrors is (a * x₁, a * x₂) =
      (a * (foldRefl mirrors is (x₁, x₂)).1, a * (foldRefl mirrors is (x₁, x₂)).2) := by
  induction is generalizing x₁ x₂ with
  | nil => rfl
  | cons i is ih =>
    simp only [foldRefl, List.foldl_cons]
    rw [reflected_smul]
    exact ih _ _

lemma foldRefl_sub {n : ℕ} (mirrors : Fin n → Mirror) (is : List (Fin n)) (x₁ x₂ y₁ y₂ : ℝ) :
    foldRefl mirrors is (x₁ - y₁, x₂ - y₂) =
      ((foldRefl mirrors is (x₁, x₂)).1 - (foldRefl mirrors is (y₁, y₂)).1,
       (foldRefl mirrors is (x₁, x₂)).2 - (foldRefl mirrors is (y₁, y₂)).2) := by
  induction is generalizing x₁ x₂ y₁ y₂ with
  | nil => rfl
  | cons i is ih =>
    simp only [foldRefl, List.foldl_cons]
    rw [reflected_sub]
    exact ih _ _ _ _

lemma foldRefl_reverse {n : ℕ} (mirrors : Fin n → Mirror) (is : List (Fin n)) (v : Point) :
    foldRefl mirrors is.reverse (foldRefl mirrors is v) = v := by
  induction is generalizing v with
  | nil => rfl
  | cons i is ih =>
    simp only [foldRefl, List.reverse_cons, List.foldl_cons, List.foldl_append, List.foldl_nil]
    change reflected (mirrors i) (foldRefl mirrors is.reverse (foldRefl mirrors is (reflected (mirrors i) v))) = v
    rw [ih, reflected_involutive]

lemma mem_rDirOrbit_self {n : ℕ} (mirrors : Fin n → Mirror) (v : Point) :
    v ∈ rDirOrbit mirrors v :=
  ⟨[], rfl⟩

lemma mem_rDirOrbit_reflected {n : ℕ} (mirrors : Fin n → Mirror) {v w : Point}
    (hw : w ∈ rDirOrbit mirrors v) (i : Fin n) :
    reflected (mirrors i) w ∈ rDirOrbit mirrors v := by
  obtain ⟨is, rfl⟩ := hw
  refine ⟨is ++ [i], ?_⟩
  simp [List.foldl_append]

lemma applyLin_mem_orbit {n : ℕ} (mirrors : Fin n → Mirror) {v w : Point}
    (steps : List (AffStep n)) (hw : w ∈ rDirOrbit mirrors v) :
    applyLin mirrors steps w ∈ rDirOrbit mirrors v := by
  induction steps generalizing w with
  | nil => exact hw
  | cons s ss ih =>
    simp only [applyLin, List.foldl_cons]
    apply ih
    cases s with
    | refl i => exact mem_rDirOrbit_reflected mirrors hw i
    | shiftX _ => exact hw
    | shiftY _ => exact hw

lemma subsingleton_cross_foldRefl_eq_zero {n : ℕ} (mirrors : Fin n → Mirror)
    (is : List (Fin n)) {u : Point} (hu : u ≠ (0, 0)) :
    {t : ℝ | cross (foldRefl mirrors is (1, t)) u = 0}.Subsingleton := by
  intro t₁ ht₁ t₂ ht₂
  by_contra hne
  have h1 : cross (foldRefl mirrors is (1, t₁)) u = 0 := ht₁
  have h2 : cross (foldRefl mirrors is (1, t₂)) u = 0 := ht₂
  have hdiff : cross (foldRefl mirrors is (0, t₁ - t₂)) u = 0 := by
    have hsub : ((0 : ℝ), t₁ - t₂) = (1 - 1, t₁ - t₂) := by ext <;> norm_num
    rw [hsub, foldRefl_sub]
    dsimp [cross] at h1 h2 ⊢
    linarith
  have he2 : cross (foldRefl mirrors is (0, 1)) u = 0 := by
    have hsm : ((0 : ℝ), (1 : ℝ)) = ((t₁ - t₂)⁻¹ * 0, (t₁ - t₂)⁻¹ * (t₁ - t₂)) := by
      ext
      · simp
      · exact (inv_mul_cancel₀ (sub_ne_zero.mpr hne)).symm
    rw [hsm, foldRefl_smul]
    dsimp [cross] at hdiff ⊢
    calc (t₁ - t₂)⁻¹ * (foldRefl mirrors is (0, t₁ - t₂)).1 * u.2 -
          (t₁ - t₂)⁻¹ * (foldRefl mirrors is (0, t₁ - t₂)).2 * u.1
        = (t₁ - t₂)⁻¹ * ((foldRefl mirrors is (0, t₁ - t₂)).1 * u.2 -
            (foldRefl mirrors is (0, t₁ - t₂)).2 * u.1) := by ring
      _ = 0 := by rw [hdiff, mul_zero]
  have he1 : cross (foldRefl mirrors is (1, 0)) u = 0 := by
    have hsub : ((1 : ℝ), (0 : ℝ)) = (1 - t₁ * 0, t₁ - t₁ * 1) := by ext <;> ring
    rw [hsub, foldRefl_sub, foldRefl_smul]
    dsimp [cross] at h1 he2 ⊢
    linear_combination h1 - t₁ * he2
  have hall : ∀ p : Point, cross (foldRefl mirrors is p) u = 0 := by
    intro p
    have hp : p = (p.1 * 1 + p.2 * 0, p.1 * 0 + p.2 * 1) := by ext <;> ring
    conv_lhs => rw [hp]
    rw [foldRefl_add, foldRefl_smul, foldRefl_smul]
    dsimp [cross] at he1 he2 ⊢
    linear_combination p.1 * he1 + p.2 * he2
  have hperp := hall (foldRefl mirrors is.reverse (-u.2, u.1))
  have hinv : foldRefl mirrors is (foldRefl mirrors is.reverse (-u.2, u.1)) = (-u.2, u.1) := by
    have := foldRefl_reverse mirrors is.reverse (-u.2, u.1)
    simpa using this
  rw [hinv] at hperp
  dsimp [cross] at hperp
  have hpos := dot_self_pos hu
  dsimp [dot] at hpos
  linarith

noncomputable def boxRadius {n : ℕ} (mirrors : Fin n → Mirror) (source : Point) : ℝ :=
  1 + |source.1| + |source.2| +
    ∑ i : Fin n, (|(mirrors i).startPoint.1| + |(mirrors i).startPoint.2| +
      |(mirrors i).endPoint.1| + |(mirrors i).endPoint.2|)

lemma boxRadius_pos {n : ℕ} (mirrors : Fin n → Mirror) (source : Point) :
    0 < boxRadius mirrors source := by
  dsimp [boxRadius]
  have hsum : 0 ≤ ∑ i : Fin n, (|(mirrors i).startPoint.1| + |(mirrors i).startPoint.2| +
      |(mirrors i).endPoint.1| + |(mirrors i).endPoint.2|) :=
    Finset.sum_nonneg fun i _ ↦ by positivity
  linarith [abs_nonneg source.1, abs_nonneg source.2]

lemma source_in_box {n : ℕ} (mirrors : Fin n → Mirror) (source : Point) :
    |source.1| < boxRadius mirrors source ∧ |source.2| < boxRadius mirrors source := by
  dsimp [boxRadius]
  have hsum : 0 ≤ ∑ i : Fin n, (|(mirrors i).startPoint.1| + |(mirrors i).startPoint.2| +
      |(mirrors i).endPoint.1| + |(mirrors i).endPoint.2|) :=
    Finset.sum_nonneg fun i _ ↦ by positivity
  exact ⟨by linarith [abs_nonneg source.2], by linarith [abs_nonneg source.1]⟩

lemma mirror_endpoints_in_box {n : ℕ} (mirrors : Fin n → Mirror) (source : Point) (i : Fin n) :
    |(mirrors i).startPoint.1| < boxRadius mirrors source ∧
    |(mirrors i).startPoint.2| < boxRadius mirrors source ∧
    |(mirrors i).endPoint.1| < boxRadius mirrors source ∧
    |(mirrors i).endPoint.2| < boxRadius mirrors source := by
  dsimp [boxRadius]
  have hterm : |(mirrors i).startPoint.1| + |(mirrors i).startPoint.2| +
      |(mirrors i).endPoint.1| + |(mirrors i).endPoint.2| ≤
      ∑ j : Fin n, (|(mirrors j).startPoint.1| + |(mirrors j).startPoint.2| +
        |(mirrors j).endPoint.1| + |(mirrors j).endPoint.2|) :=
    Finset.single_le_sum (f := fun j : Fin n ↦ |(mirrors j).startPoint.1| + |(mirrors j).startPoint.2| +
      |(mirrors j).endPoint.1| + |(mirrors j).endPoint.2|) (fun j _ ↦ by positivity) (Finset.mem_univ i)
  have ha1 : 0 ≤ |(mirrors i).startPoint.1| := abs_nonneg _
  have ha2 : 0 ≤ |(mirrors i).startPoint.2| := abs_nonneg _
  have hb1 : 0 ≤ |(mirrors i).endPoint.1| := abs_nonneg _
  have hb2 : 0 ≤ |(mirrors i).endPoint.2| := abs_nonneg _
  have hs1 : 0 ≤ |source.1| := abs_nonneg _
  have hs2 : 0 ≤ |source.2| := abs_nonneg _
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma mirror_seg_in_box {n : ℕ} (mirrors : Fin n → Mirror) (source : Point) (i : Fin n)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    let p := advance (mirrors i).startPoint (mirrors i).tangent s
    |p.1| < boxRadius mirrors source ∧ |p.2| < boxRadius mirrors source := by
  obtain ⟨h1, h2, h3, h4⟩ := mirror_endpoints_in_box mirrors source i
  have hconv : ∀ (a b R : ℝ), |a| < R → |b| < R → |(1 - s) * a + s * b| < R := by
    intro a b R ha hb
    rw [abs_lt] at ha hb ⊢
    rcases eq_or_lt_of_le hs0 with rfl | hs0'
    · constructor <;> linarith
    · constructor <;> nlinarith
  have hx : (advance (mirrors i).startPoint (mirrors i).tangent s).1 =
      (1 - s) * (mirrors i).startPoint.1 + s * (mirrors i).endPoint.1 := by
    simp [advance, Mirror.tangent]; ring
  have hy : (advance (mirrors i).startPoint (mirrors i).tangent s).2 =
      (1 - s) * (mirrors i).startPoint.2 + s * (mirrors i).endPoint.2 := by
    simp [advance, Mirror.tangent]; ring
  exact ⟨hx ▸ hconv _ _ _ h1 h3, hy ▸ hconv _ _ _ h2 h4⟩

noncomputable def Psing (R : ℝ) {n : ℕ} (mirrors : Fin n → Mirror) : Finset Point := by
  classical
  exact {(R, R), (R, -R), (-R, R), (-R, -R)} ∪
    (Finset.univ.image (fun i : Fin n ↦ (mirrors i).startPoint)) ∪
    (Finset.univ.image (fun i : Fin n ↦ (mirrors i).endPoint))

def GoodDir (R : ℝ) {n : ℕ} (mirrors : Fin n → Mirror) (source : Point) (v : Point) : Prop :=
  v ≠ (0, 0) ∧
  (∀ w ∈ rDirOrbit mirrors v, w.1 ≠ 0 ∧ w.2 ≠ 0) ∧
  (∀ w ∈ rDirOrbit mirrors v, ∀ i : Fin n, cross w (mirrors i).tangent ≠ 0) ∧
  (∀ w ∈ rDirOrbit mirrors v, ∀ steps : List (AffStep n),
    ∀ p ∈ insert source (Psing R mirrors), ∀ q ∈ Psing R mirrors,
    displacement q (applyAff R mirrors steps p) ≠ (0, 0) →
    cross w (displacement q (applyAff R mirrors steps p)) ≠ 0)

lemma exists_goodDir (R : ℝ) {n : ℕ} (mirrors : Fin n → Mirror) (source : Point) :
    ∃ v : Point, GoodDir R mirrors source v := by
  classical
  let Bad1 : Set ℝ := ⋃ is : List (Fin n),
    {t : ℝ | cross (foldRefl mirrors is (1, t)) (1, 0) = 0} ∪
    {t : ℝ | cross (foldRefl mirrors is (1, t)) (0, 1) = 0}
  let Bad2 : Set ℝ := ⋃ is : List (Fin n), ⋃ i : Fin n,
    {t : ℝ | cross (foldRefl mirrors is (1, t)) (mirrors i).tangent = 0}
  let Bad3 : Set ℝ := ⋃ is : List (Fin n), ⋃ steps : List (AffStep n),
    ⋃ p ∈ (insert source (Psing R mirrors) : Finset Point),
    ⋃ q ∈ Psing R mirrors,
    if displacement q (applyAff R mirrors steps p) ≠ (0, 0) then
      {t : ℝ | cross (foldRefl mirrors is (1, t)) (displacement q (applyAff R mirrors steps p)) = 0}
    else ∅
  have hB1 : Bad1.Countable := Set.countable_iUnion fun is ↦
    ((subsingleton_cross_foldRefl_eq_zero mirrors is (by simp)).countable).union
    ((subsingleton_cross_foldRefl_eq_zero mirrors is (by simp)).countable)
  have hB2 : Bad2.Countable := Set.countable_iUnion fun is ↦ Set.countable_iUnion fun i ↦
    (subsingleton_cross_foldRefl_eq_zero mirrors is (tangent_ne_zero (mirrors i))).countable
  have hB3 : Bad3.Countable := Set.countable_iUnion fun is ↦ Set.countable_iUnion fun steps ↦
    ((insert source (Psing R mirrors)).countable_toSet).biUnion fun p _ ↦
    ((Psing R mirrors).countable_toSet).biUnion fun q _ ↦ by
      split_ifs with hne
      · exact (subsingleton_cross_foldRefl_eq_zero mirrors is hne).countable
      · exact Set.countable_empty
  have hBad : (Bad1 ∪ Bad2 ∪ Bad3).Countable := (hB1.union hB2).union hB3
  have hne : ((Set.univ : Set ℝ) \ (Bad1 ∪ Bad2 ∪ Bad3)).Nonempty := by
    by_contra hempty
    have hsub : (Set.univ : Set ℝ) ⊆ Bad1 ∪ Bad2 ∪ Bad3 := by
      intro t _
      by_contra ht
      exact hempty ⟨t, trivial, ht⟩
    exact Cardinal.not_countable_real (hBad.mono hsub)
  obtain ⟨t, _, ht⟩ := hne
  have ht1 : t ∉ Bad1 := fun h ↦ ht (Or.inl (Or.inl h))
  have ht2 : t ∉ Bad2 := fun h ↦ ht (Or.inl (Or.inr h))
  have ht3 : t ∉ Bad3 := fun h ↦ ht (Or.inr h)
  refine ⟨(1, t), by simp, ?_, ?_, ?_⟩
  · rintro w ⟨is, rfl⟩
    have hnot : ¬ (cross (foldRefl mirrors is (1, t)) (1, 0) = 0 ∨
        cross (foldRefl mirrors is (1, t)) (0, 1) = 0) := by
      intro h; apply ht1
      exact Set.mem_iUnion.mpr ⟨is, h⟩
    push Not at hnot
    refine ⟨?_, ?_⟩
    · intro hx; apply hnot.2; simp [cross, foldRefl, hx]
    · intro hy; apply hnot.1; simp [cross, foldRefl, hy]
  · rintro w ⟨is, rfl⟩ i hc
    apply ht2
    exact Set.mem_iUnion.mpr ⟨is, Set.mem_iUnion.mpr ⟨i, hc⟩⟩
  · rintro w ⟨is, rfl⟩ steps p hp q hq hne hc
    apply ht3
    simp only [Bad3, Set.mem_iUnion]
    exact ⟨is, steps, p, hp, q, hq, by rw [if_pos hne]; exact hc⟩


-- === LAYER 3: BOX + MIRRORS BILLIARD IET ===

inductive Wall (n : ℕ) where
  | mirror (i : Fin n)
  | vert
  | horiz
  deriving DecidableEq

instance (n : ℕ) : Fintype (Wall n) :=
  Fintype.ofEquiv (Fin n ⊕ Bool)
    { toFun := fun x ↦ match x with
        | Sum.inl i => .mirror i
        | Sum.inr true => .vert
        | Sum.inr false => .horiz
      invFun := fun w ↦ match w with
        | .mirror i => Sum.inl i
        | .vert => Sum.inr true
        | .horiz => Sum.inr false
      left_inv := fun x ↦ by rcases x with i | b <;> [rfl; cases b <;> rfl]
      right_inv := fun w ↦ by cases w <;> rfl }

def negPt (w : Point) : Point := (-w.1, -w.2)

lemma advance_negPt (p w : Point) (t : ℝ) :
    advance (advance p w t) (negPt w) t = p := by
  apply Prod.ext <;> (dsimp [advance, negPt]; ring)

lemma advance_negPt_sub (p w : Point) (t t' : ℝ) :
    advance (advance p w t) (negPt w) t' = advance p w (t - t') := by
  apply Prod.ext <;> (dsimp [advance, negPt]; ring)

lemma cross_negPt_left (a b : Point) : cross (negPt a) b = -cross a b := by
  dsimp [cross, negPt]; ring

structure BilliardCfg where
  n : ℕ
  mirrors : Fin n → Mirror
  source : Point
  hfin : ∀ v : Point, (rDirOrbit mirrors v).Finite
  hdisj : ∀ i j, i ≠ j → Disjoint (mirrors i).closedSegment (mirrors j).closedSegment
  hsrc : ∀ i, source ∉ (mirrors i).closedSegment
  v₀ : Point
  hv₀ : GoodDir (boxRadius mirrors source) mirrors source v₀

namespace BilliardCfg

variable (C : BilliardCfg)

noncomputable def R : ℝ := boxRadius C.mirrors C.source

lemma R_pos : 0 < C.R := boxRadius_pos C.mirrors C.source

abbrev Dir : Type := {w : Point // w ∈ rDirOrbit C.mirrors C.v₀}

noncomputable instance : Fintype C.Dir := (C.hfin C.v₀).fintype

noncomputable instance : DecidableEq C.Dir := Classical.decEq _

abbrev Idx : Type := Wall C.n × C.Dir

noncomputable def segOut (α : Wall C.n) (w : Point) : Mirror :=
  have hR : 0 < C.R := C.R_pos
  match α with
  | .mirror i => C.mirrors i
  | .vert =>
    let x := if 0 < w.1 then -C.R else C.R
    ⟨(x, -C.R), (x, C.R), fun h ↦ by have := congrArg Prod.snd h; linarith⟩
  | .horiz =>
    let y := if 0 < w.2 then -C.R else C.R
    ⟨(-C.R, y), (C.R, y), fun h ↦ by have := congrArg Prod.fst h; linarith⟩

noncomputable def segIn (α : Wall C.n) (w : Point) : Mirror :=
  have hR : 0 < C.R := C.R_pos
  match α with
  | .mirror i => C.mirrors i
  | .vert =>
    let x := if 0 < w.1 then C.R else -C.R
    ⟨(x, -C.R), (x, C.R), fun h ↦ by have := congrArg Prod.snd h; linarith⟩
  | .horiz =>
    let y := if 0 < w.2 then C.R else -C.R
    ⟨(-C.R, y), (C.R, y), fun h ↦ by have := congrArg Prod.fst h; linarith⟩

lemma segIn_tangent (α : Wall C.n) (w : Point) :
    (C.segIn α w).tangent = (C.segOut α w).tangent := by
  cases α with
  | mirror i => rfl
  | vert => exact Prod.ext (by dsimp [segIn, segOut, Mirror.tangent]; ring) rfl
  | horiz => exact Prod.ext rfl (by dsimp [segIn, segOut, Mirror.tangent]; ring)

noncomputable def nextDir (β : Wall C.n) (w : C.Dir) : C.Dir :=
  match β with
  | .mirror j => ⟨reflected (C.mirrors j) w.1, mem_rDirOrbit_reflected C.mirrors w.2 j⟩
  | .vert => w
  | .horiz => w

lemma nextDir_involutive (β : Wall C.n) (w : C.Dir) :
    C.nextDir β (C.nextDir β w) = w := by
  cases β with
  | mirror j => exact Subtype.ext (reflected_involutive (C.mirrors j) w.1)
  | vert => rfl
  | horiz => rfl

noncomputable def affStep (β : Wall C.n) (w : Point) : AffStep C.n :=
  match β with
  | .mirror j => .refl j
  | .vert => .shiftX (if 0 < w.1 then false else true)
  | .horiz => .shiftY (if 0 < w.2 then false else true)

lemma stepLin_affStep (β : Wall C.n) (w : C.Dir) :
    stepLin C.mirrors (C.affStep β w.1) w.1 = (C.nextDir β w).1 := by
  cases β <;> rfl

lemma stepAff_in_eq_out (β : Wall C.n) (w : C.Dir) (s : ℝ) :
    stepAff C.R C.mirrors (C.affStep β w.1)
      (advance (C.segIn β w.1).startPoint (C.segIn β w.1).tangent s) =
    advance (C.segOut β (C.nextDir β w).1).startPoint
      (C.segOut β (C.nextDir β w).1).tangent s := by
  cases β with
  | mirror j => exact affineReflect_on_line (C.mirrors j) s
  | vert =>
    dsimp [affStep, segIn, segOut, nextDir, Mirror.tangent, advance]
    split_ifs <;> exact Prod.ext (by dsimp [stepAff]; ring) rfl
  | horiz =>
    dsimp [affStep, segIn, segOut, nextDir, Mirror.tangent, advance]
    split_ifs <;> exact Prod.ext rfl (by dsimp [stepAff]; ring)

lemma cross_segOut_ne_zero (α : Wall C.n) (w : C.Dir) :
    cross w.1 (C.segOut α w.1).tangent ≠ 0 := by
  have hR := C.R_pos
  have hw := C.hv₀.2.1 w.1 w.2
  cases α with
  | mirror i => exact C.hv₀.2.2.1 w.1 w.2 i
  | vert =>
    dsimp [segOut, Mirror.tangent, cross]
    have h1 : w.1.1 * (C.R - -C.R) -
        w.1.2 * ((if 0 < w.1.1 then -C.R else C.R) - (if 0 < w.1.1 then -C.R else C.R)) =
        w.1.1 * (2 * C.R) := by ring
    rw [h1]; exact mul_ne_zero hw.1 (by linarith)
  | horiz =>
    dsimp [segOut, Mirror.tangent, cross]
    have h1 : w.1.1 * ((if 0 < w.1.2 then -C.R else C.R) - (if 0 < w.1.2 then -C.R else C.R)) -
        w.1.2 * (C.R - -C.R) = -(w.1.2 * (2 * C.R)) := by ring
    rw [h1]; exact neg_ne_zero.mpr (mul_ne_zero hw.2 (by linarith))

lemma cross_segIn_ne_zero (α : Wall C.n) (w : C.Dir) :
    cross w.1 (C.segIn α w.1).tangent ≠ 0 := by
  rw [C.segIn_tangent]; exact C.cross_segOut_ne_zero α w

noncomputable def len (idx : C.Idx) : ℝ :=
  |cross idx.2.1 (C.segOut idx.1 idx.2.1).tangent|

lemma len_pos (idx : C.Idx) : 0 < C.len idx :=
  abs_pos.mpr (C.cross_segOut_ne_zero idx.1 idx.2)

lemma len_nextDir (β : Wall C.n) (w : C.Dir) :
    C.len (β, C.nextDir β w) = |cross w.1 (C.segIn β w.1).tangent| := by
  cases β with
  | mirror j =>
    dsimp [len, nextDir, segOut, segIn]
    rw [cross_reflected_tangent, abs_neg]
  | vert => dsimp [len, nextDir]; rw [C.segIn_tangent]
  | horiz => dsimp [len, nextDir]; rw [C.segIn_tangent]

noncomputable def outPt (idx : C.Idx) (u : ℝ) : Point :=
  advance (C.segOut idx.1 idx.2.1).startPoint
    (C.segOut idx.1 idx.2.1).tangent (u / C.len idx)

noncomputable def inPt (idx : C.Idx) (v : ℝ) : Point :=
  let w := C.nextDir idx.1 idx.2
  advance (C.segIn idx.1 w.1).startPoint
    (C.segIn idx.1 w.1).tangent (v / C.len idx)

lemma stepAff_inPt_eq_outPt (β : Wall C.n) (w : C.Dir) (v : ℝ) :
    stepAff C.R C.mirrors (C.affStep β w.1) (C.inPt (β, C.nextDir β w) v) =
      C.outPt (β, C.nextDir β w) v := by
  dsimp [inPt, outPt]; rw [C.nextDir_involutive]; exact C.stepAff_in_eq_out β w _

lemma segOut_endpoints_in_Psing (α : Wall C.n) (w : C.Dir) :
    (C.segOut α w.1).startPoint ∈ Psing C.R C.mirrors ∧
    (C.segOut α w.1).endPoint ∈ Psing C.R C.mirrors := by
  classical
  cases α with
  | mirror i =>
    dsimp [segOut, Psing]
    exact ⟨Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))),
           Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩
  | vert => dsimp [segOut, Psing]; split_ifs <;> (constructor <;> simp)
  | horiz => dsimp [segOut, Psing]; split_ifs <;> (constructor <;> simp)

lemma segIn_endpoints_in_Psing (α : Wall C.n) (w : C.Dir) :
    (C.segIn α w.1).startPoint ∈ Psing C.R C.mirrors ∧
    (C.segIn α w.1).endPoint ∈ Psing C.R C.mirrors := by
  classical
  cases α with
  | mirror i =>
    dsimp [segIn, Psing]
    exact ⟨Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))),
           Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩
  | vert => dsimp [segIn, Psing]; split_ifs <;> (constructor <;> simp)
  | horiz => dsimp [segIn, Psing]; split_ifs <;> (constructor <;> simp)

lemma outPt_zero_in_Psing (idx : C.Idx) : C.outPt idx 0 ∈ Psing C.R C.mirrors := by
  dsimp [outPt]; rw [zero_div, advance_zero]
  exact (C.segOut_endpoints_in_Psing idx.1 idx.2).1

lemma outPt_len_in_Psing (idx : C.Idx) : C.outPt idx (C.len idx) ∈ Psing C.R C.mirrors := by
  dsimp [outPt]; rw [div_self (ne_of_gt (C.len_pos idx))]
  have hend : advance (C.segOut idx.1 idx.2.1).startPoint (C.segOut idx.1 idx.2.1).tangent 1 =
      (C.segOut idx.1 idx.2.1).endPoint := by
    apply Prod.ext <;> (dsimp [advance, Mirror.tangent]; ring)
  rw [hend]; exact (C.segOut_endpoints_in_Psing idx.1 idx.2).2

lemma outPt_in_box_open {idx : C.Idx} {u : ℝ} (hu0 : 0 < u) (huL : u < C.len idx) :
    let p := C.outPt idx u
    |p.1| ≤ C.R ∧ |p.2| ≤ C.R ∧
    (∀ t > 0, (0 < idx.2.1.1 → -C.R < p.1 + t * idx.2.1.1) ∧
              (idx.2.1.1 < 0 → p.1 + t * idx.2.1.1 < C.R) ∧
              (0 < idx.2.1.2 → -C.R < p.2 + t * idx.2.1.2) ∧
              (idx.2.1.2 < 0 → p.2 + t * idx.2.1.2 < C.R)) ∧
    (idx.1 = .vert → |p.2| < C.R ∧ p.1 = if 0 < idx.2.1.1 then -C.R else C.R) ∧
    (idx.1 = .horiz → |p.1| < C.R ∧ p.2 = if 0 < idx.2.1.2 then -C.R else C.R) ∧
    (∀ i, idx.1 = .mirror i → |p.1| < C.R ∧ |p.2| < C.R) := by
  rcases idx with ⟨α, w⟩
  have hL := C.len_pos (α, w)
  have hs0 : 0 < u / C.len (α, w) := div_pos hu0 hL
  have hs1 : u / C.len (α, w) < 1 := (div_lt_one hL).mpr huL
  have hR := C.R_pos
  cases α with
  | mirror i =>
    have hb := mirror_seg_in_box C.mirrors C.source i hs0.le hs1.le
    dsimp [outPt, segOut, R] at hb ⊢
    have h1 := hb.1; have h2 := hb.2
    rw [abs_lt] at h1 h2
    refine ⟨(abs_lt.mpr h1).le, (abs_lt.mpr h2).le, ?_, (fun h ↦ by cases h), (fun h ↦ by cases h), ?_⟩
    · intro t ht
      refine ⟨fun hw ↦ by nlinarith, fun hw ↦ by nlinarith, fun hw ↦ by nlinarith, fun hw ↦ by nlinarith⟩
    · intro j hj; cases hj; exact ⟨abs_lt.mpr h1, abs_lt.mpr h2⟩
  | vert =>
    dsimp [outPt, segOut, advance, Mirror.tangent]
    set s := u / C.len (.vert, w)
    have hx_eq : (if 0 < w.1.1 then -C.R else C.R) +
        s * ((if 0 < w.1.1 then -C.R else C.R) - (if 0 < w.1.1 then -C.R else C.R)) =
        if 0 < w.1.1 then -C.R else C.R := by ring
    have hy_eq : -C.R + s * (C.R - -C.R) = (2 * s - 1) * C.R := by ring
    rw [hx_eq, hy_eq]
    have hy_abs : |(2 * s - 1) * C.R| < C.R := by rw [abs_lt]; constructor <;> nlinarith
    have hx_abs : |if 0 < w.1.1 then -C.R else C.R| ≤ C.R := by split_ifs <;> simp [abs_neg, abs_of_pos hR]
    refine ⟨hx_abs, hy_abs.le, ?_, fun _ ↦ ⟨hy_abs, rfl⟩, (fun h ↦ by cases h), (fun _ h ↦ by cases h)⟩
    intro t ht; rw [abs_lt] at hy_abs
    refine ⟨fun hw ↦ by rw [if_pos hw]; nlinarith,
            fun hw ↦ by rw [if_neg (not_lt.mpr hw.le)]; nlinarith,
            fun hw ↦ by nlinarith, fun hw ↦ by nlinarith⟩
  | horiz =>
    dsimp [outPt, segOut, advance, Mirror.tangent]
    set s := u / C.len (.horiz, w)
    have hx_eq : -C.R + s * (C.R - -C.R) = (2 * s - 1) * C.R := by ring
    have hy_eq : (if 0 < w.1.2 then -C.R else C.R) +
        s * ((if 0 < w.1.2 then -C.R else C.R) - (if 0 < w.1.2 then -C.R else C.R)) =
        if 0 < w.1.2 then -C.R else C.R := by ring
    rw [hx_eq, hy_eq]
    have hx_abs : |(2 * s - 1) * C.R| < C.R := by rw [abs_lt]; constructor <;> nlinarith
    have hy_abs : |if 0 < w.1.2 then -C.R else C.R| ≤ C.R := by split_ifs <;> simp [abs_neg, abs_of_pos hR]
    refine ⟨hx_abs.le, hy_abs, ?_, (fun h ↦ by cases h), fun _ ↦ ⟨hx_abs, rfl⟩, (fun _ h ↦ by cases h)⟩
    intro t ht; rw [abs_lt] at hx_abs
    refine ⟨fun hw ↦ by nlinarith, fun hw ↦ by nlinarith,
            fun hw ↦ by rw [if_pos hw]; nlinarith,
            fun hw ↦ by rw [if_neg (not_lt.mpr hw.le)]; nlinarith⟩

lemma inPt_in_box_open {β : Wall C.n} {w : C.Dir} {v : ℝ}
    (hv0 : 0 < v) (hvL : v < C.len (β, C.nextDir β w)) :
    let q := C.inPt (β, C.nextDir β w) v
    |q.1| ≤ C.R ∧ |q.2| ≤ C.R ∧
    (∀ t > 0, (0 < w.1.1 → q.1 - t * w.1.1 < C.R) ∧
              (w.1.1 < 0 → -C.R < q.1 - t * w.1.1) ∧
              (0 < w.1.2 → q.2 - t * w.1.2 < C.R) ∧
              (w.1.2 < 0 → -C.R < q.2 - t * w.1.2)) ∧
    (β = .vert → |q.2| < C.R ∧ q.1 = if 0 < w.1.1 then C.R else -C.R) ∧
    (β = .horiz → |q.1| < C.R ∧ q.2 = if 0 < w.1.2 then C.R else -C.R) ∧
    (∀ i, β = .mirror i → |q.1| < C.R ∧ |q.2| < C.R) := by
  have hL := C.len_pos (β, C.nextDir β w)
  have hs0 : 0 < v / C.len (β, C.nextDir β w) := div_pos hv0 hL
  have hs1 : v / C.len (β, C.nextDir β w) < 1 := (div_lt_one hL).mpr hvL
  have hR := C.R_pos
  dsimp only [inPt]
  rw [C.nextDir_involutive]
  cases β with
  | mirror i =>
    have hb := mirror_seg_in_box C.mirrors C.source i hs0.le hs1.le
    dsimp [segIn, R] at hb ⊢
    have h1 := hb.1; have h2 := hb.2
    rw [abs_lt] at h1 h2
    refine ⟨(abs_lt.mpr h1).le, (abs_lt.mpr h2).le, ?_, (fun h ↦ by cases h), (fun h ↦ by cases h), ?_⟩
    · intro t ht
      refine ⟨fun hw ↦ by nlinarith, fun hw ↦ by nlinarith, fun hw ↦ by nlinarith, fun hw ↦ by nlinarith⟩
    · intro j hj; cases hj; exact ⟨abs_lt.mpr h1, abs_lt.mpr h2⟩
  | vert =>
    dsimp [segIn, advance, Mirror.tangent]
    set s := v / C.len (.vert, C.nextDir .vert w)
    have hx_eq : (if 0 < w.1.1 then C.R else -C.R) +
        s * ((if 0 < w.1.1 then C.R else -C.R) - (if 0 < w.1.1 then C.R else -C.R)) =
        if 0 < w.1.1 then C.R else -C.R := by ring
    have hy_eq : -C.R + s * (C.R - -C.R) = (2 * s - 1) * C.R := by ring
    rw [hx_eq, hy_eq]
    have hy_abs : |(2 * s - 1) * C.R| < C.R := by rw [abs_lt]; constructor <;> nlinarith
    have hx_abs : |if 0 < w.1.1 then C.R else -C.R| ≤ C.R := by split_ifs <;> simp [abs_neg, abs_of_pos hR]
    refine ⟨hx_abs, hy_abs.le, ?_, fun _ ↦ ⟨hy_abs, rfl⟩, (fun h ↦ by cases h), (fun _ h ↦ by cases h)⟩
    intro t ht; rw [abs_lt] at hy_abs
    refine ⟨fun hw ↦ by rw [if_pos hw]; nlinarith,
            fun hw ↦ by rw [if_neg (not_lt.mpr hw.le)]; nlinarith,
            fun hw ↦ by nlinarith, fun hw ↦ by nlinarith⟩
  | horiz =>
    dsimp [segIn, advance, Mirror.tangent]
    set s := v / C.len (.horiz, C.nextDir .horiz w)
    have hx_eq : -C.R + s * (C.R - -C.R) = (2 * s - 1) * C.R := by ring
    have hy_eq : (if 0 < w.1.2 then C.R else -C.R) +
        s * ((if 0 < w.1.2 then C.R else -C.R) - (if 0 < w.1.2 then C.R else -C.R)) =
        if 0 < w.1.2 then C.R else -C.R := by ring
    rw [hx_eq, hy_eq]
    have hx_abs : |(2 * s - 1) * C.R| < C.R := by rw [abs_lt]; constructor <;> nlinarith
    have hy_abs : |if 0 < w.1.2 then C.R else -C.R| ≤ C.R := by split_ifs <;> simp [abs_neg, abs_of_pos hR]
    refine ⟨hx_abs.le, hy_abs, ?_, (fun h ↦ by cases h), fun _ ↦ ⟨hx_abs, rfl⟩, (fun _ h ↦ by cases h)⟩
    intro t ht; rw [abs_lt] at hx_abs
    refine ⟨fun hw ↦ by nlinarith, fun hw ↦ by nlinarith,
            fun hw ↦ by rw [if_pos hw]; nlinarith,
            fun hw ↦ by rw [if_neg (not_lt.mpr hw.le)]; nlinarith⟩

def hitsFwd (p : Point) (w : C.Dir) (β : Wall C.n) : Prop :=
  rMeets ⟨p, w.1⟩ (C.segIn β w.1)

def firstFwd (p : Point) (w : C.Dir) (β : Wall C.n) : Prop :=
  C.hitsFwd p w β ∧
  ∀ γ : Wall C.n, C.hitsFwd p w γ →
    rTime ⟨p, w.1⟩ (C.segIn β w.1) ≤ rTime ⟨p, w.1⟩ (C.segIn γ w.1)

def hitsBwd (q : Point) (w : C.Dir) (α : Wall C.n) : Prop :=
  rMeets ⟨q, negPt w.1⟩ (C.segOut α w.1)

def firstBwd (q : Point) (w : C.Dir) (α : Wall C.n) : Prop :=
  C.hitsBwd q w α ∧
  ∀ γ : Wall C.n, C.hitsBwd q w γ →
    rTime ⟨q, negPt w.1⟩ (C.segOut α w.1) ≤ rTime ⟨q, negPt w.1⟩ (C.segOut γ w.1)

lemma segIn_open_disjoint {w : C.Dir} {β₁ β₂ : Wall C.n} (hne : β₁ ≠ β₂)
    {s₁ s₂ : ℝ} (hs₁ : 0 < s₁ ∧ s₁ < 1) (hs₂ : 0 < s₂ ∧ s₂ < 1)
    (heq : advance (C.segIn β₁ w.1).startPoint (C.segIn β₁ w.1).tangent s₁ =
           advance (C.segIn β₂ w.1).startPoint (C.segIn β₂ w.1).tangent s₂) :
    False := by
  have hR := C.R_pos
  have h1 := C.inPt_in_box_open (β := β₁) (w := w) (v := s₁ * C.len (β₁, C.nextDir β₁ w))
    (mul_pos hs₁.1 (C.len_pos _)) (by nlinarith [C.len_pos (β₁, C.nextDir β₁ w)])
  have h2 := C.inPt_in_box_open (β := β₂) (w := w) (v := s₂ * C.len (β₂, C.nextDir β₂ w))
    (mul_pos hs₂.1 (C.len_pos _)) (by nlinarith [C.len_pos (β₂, C.nextDir β₂ w)])
  have hp1 : C.inPt (β₁, C.nextDir β₁ w) (s₁ * C.len (β₁, C.nextDir β₁ w)) =
      advance (C.segIn β₁ w.1).startPoint (C.segIn β₁ w.1).tangent s₁ := by
    dsimp [inPt]; rw [C.nextDir_involutive, mul_div_cancel_right₀ _ (ne_of_gt (C.len_pos _))]
  have hp2 : C.inPt (β₂, C.nextDir β₂ w) (s₂ * C.len (β₂, C.nextDir β₂ w)) =
      advance (C.segIn β₂ w.1).startPoint (C.segIn β₂ w.1).tangent s₂ := by
    dsimp [inPt]; rw [C.nextDir_involutive, mul_div_cancel_right₀ _ (ne_of_gt (C.len_pos _))]
  rw [hp1] at h1; rw [hp2, ← heq] at h2
  cases β₁ with
  | mirror i =>
    cases β₂ with
    | mirror j =>
      exact Set.disjoint_left.mp (C.hdisj i j (fun h ↦ hne (congrArg Wall.mirror h)))
        ⟨s₁, hs₁.1.le, hs₁.2.le, rfl⟩ ⟨s₂, hs₂.1.le, hs₂.2.le, heq⟩
    | vert =>
      have hm := (h1.2.2.2.2.2 i rfl).1; have hv := (h2.2.2.2.1 rfl).2
      rw [hv] at hm; split_ifs at hm <;> simp [abs_neg, abs_of_pos hR] at hm
    | horiz =>
      have hm := (h1.2.2.2.2.2 i rfl).2; have hh := (h2.2.2.2.2.1 rfl).2
      rw [hh] at hm; split_ifs at hm <;> simp [abs_neg, abs_of_pos hR] at hm
  | vert =>
    cases β₂ with
    | mirror j =>
      have hm := (h2.2.2.2.2.2 j rfl).1; have hv := (h1.2.2.2.1 rfl).2
      rw [hv] at hm; split_ifs at hm <;> simp [abs_neg, abs_of_pos hR] at hm
    | vert => exact hne rfl
    | horiz =>
      have hv := (h1.2.2.2.1 rfl).1; have hh := (h2.2.2.2.2.1 rfl).2
      rw [hh] at hv; split_ifs at hv <;> simp [abs_neg, abs_of_pos hR] at hv
  | horiz =>
    cases β₂ with
    | mirror j =>
      have hm := (h2.2.2.2.2.2 j rfl).2; have hh := (h1.2.2.2.2.1 rfl).2
      rw [hh] at hm; split_ifs at hm <;> simp [abs_neg, abs_of_pos hR] at hm
    | vert =>
      have hv := (h2.2.2.2.1 rfl).1; have hh := (h1.2.2.2.2.1 rfl).2
      rw [hh] at hv; split_ifs at hv <;> simp [abs_neg, abs_of_pos hR] at hv
    | horiz => exact hne rfl

lemma segOut_open_disjoint {w : C.Dir} {α₁ α₂ : Wall C.n} (hne : α₁ ≠ α₂)
    {s₁ s₂ : ℝ} (hs₁ : 0 < s₁ ∧ s₁ < 1) (hs₂ : 0 < s₂ ∧ s₂ < 1)
    (heq : advance (C.segOut α₁ w.1).startPoint (C.segOut α₁ w.1).tangent s₁ =
           advance (C.segOut α₂ w.1).startPoint (C.segOut α₂ w.1).tangent s₂) :
    False := by
  have hR := C.R_pos
  have h1 := C.outPt_in_box_open (idx := (α₁, w)) (u := s₁ * C.len (α₁, w))
    (mul_pos hs₁.1 (C.len_pos _)) (by nlinarith [C.len_pos (α₁, w)])
  have h2 := C.outPt_in_box_open (idx := (α₂, w)) (u := s₂ * C.len (α₂, w))
    (mul_pos hs₂.1 (C.len_pos _)) (by nlinarith [C.len_pos (α₂, w)])
  have hp1 : C.outPt (α₁, w) (s₁ * C.len (α₁, w)) =
      advance (C.segOut α₁ w.1).startPoint (C.segOut α₁ w.1).tangent s₁ := by
    dsimp [outPt]; rw [mul_div_cancel_right₀ _ (ne_of_gt (C.len_pos _))]
  have hp2 : C.outPt (α₂, w) (s₂ * C.len (α₂, w)) =
      advance (C.segOut α₂ w.1).startPoint (C.segOut α₂ w.1).tangent s₂ := by
    dsimp [outPt]; rw [mul_div_cancel_right₀ _ (ne_of_gt (C.len_pos _))]
  rw [hp1] at h1; rw [hp2, ← heq] at h2
  cases α₁ with
  | mirror i =>
    cases α₂ with
    | mirror j =>
      exact Set.disjoint_left.mp (C.hdisj i j (fun h ↦ hne (congrArg Wall.mirror h)))
        ⟨s₁, hs₁.1.le, hs₁.2.le, rfl⟩ ⟨s₂, hs₂.1.le, hs₂.2.le, heq⟩
    | vert =>
      have hm := (h1.2.2.2.2.2 i rfl).1; have hv := (h2.2.2.2.1 rfl).2
      rw [hv] at hm; split_ifs at hm <;> simp [abs_neg, abs_of_pos hR] at hm
    | horiz =>
      have hm := (h1.2.2.2.2.2 i rfl).2; have hh := (h2.2.2.2.2.1 rfl).2
      rw [hh] at hm; split_ifs at hm <;> simp [abs_neg, abs_of_pos hR] at hm
  | vert =>
    cases α₂ with
    | mirror j =>
      have hm := (h2.2.2.2.2.2 j rfl).1; have hv := (h1.2.2.2.1 rfl).2
      rw [hv] at hm; split_ifs at hm <;> simp [abs_neg, abs_of_pos hR] at hm
    | vert => exact hne rfl
    | horiz =>
      have hv := (h1.2.2.2.1 rfl).1; have hh := (h2.2.2.2.2.1 rfl).2
      rw [hh] at hv; split_ifs at hv <;> simp [abs_neg, abs_of_pos hR] at hv
  | horiz =>
    cases α₂ with
    | mirror j =>
      have hm := (h2.2.2.2.2.2 j rfl).2; have hh := (h1.2.2.2.2.1 rfl).2
      rw [hh] at hm; split_ifs at hm <;> simp [abs_neg, abs_of_pos hR] at hm
    | vert =>
      have hv := (h2.2.2.2.1 rfl).1; have hh := (h1.2.2.2.2.1 rfl).2
      rw [hh] at hv; split_ifs at hv <;> simp [abs_neg, abs_of_pos hR] at hv
    | horiz => exact hne rfl

lemma firstFwd_unique {p : Point} {w : C.Dir} {β₁ β₂ : Wall C.n}
    (h1 : C.firstFwd p w β₁) (h2 : C.firstFwd p w β₂) : β₁ = β₂ := by
  by_contra hne
  have ht : rTime ⟨p, w.1⟩ (C.segIn β₁ w.1) = rTime ⟨p, w.1⟩ (C.segIn β₂ w.1) :=
    le_antisymm (h1.2 β₂ h2.1) (h2.2 β₁ h1.1)
  have heq : advance (C.segIn β₁ w.1).startPoint (C.segIn β₁ w.1).tangent (rParam ⟨p, w.1⟩ (C.segIn β₁ w.1)) =
      advance (C.segIn β₂ w.1).startPoint (C.segIn β₂ w.1).tangent (rParam ⟨p, w.1⟩ (C.segIn β₂ w.1)) := by
    rw [← intersection_at_time h1.1.1, ← intersection_at_time h2.1.1, ht]
  exact C.segIn_open_disjoint hne ⟨h1.1.2.2.1, h1.1.2.2.2⟩ ⟨h2.1.2.2.1, h2.1.2.2.2⟩ heq

lemma firstBwd_unique {q : Point} {w : C.Dir} {α₁ α₂ : Wall C.n}
    (h1 : C.firstBwd q w α₁) (h2 : C.firstBwd q w α₂) : α₁ = α₂ := by
  by_contra hne
  have ht : rTime ⟨q, negPt w.1⟩ (C.segOut α₁ w.1) = rTime ⟨q, negPt w.1⟩ (C.segOut α₂ w.1) :=
    le_antisymm (h1.2 α₂ h2.1) (h2.2 α₁ h1.1)
  have heq : advance (C.segOut α₁ w.1).startPoint (C.segOut α₁ w.1).tangent (rParam ⟨q, negPt w.1⟩ (C.segOut α₁ w.1)) =
      advance (C.segOut α₂ w.1).startPoint (C.segOut α₂ w.1).tangent (rParam ⟨q, negPt w.1⟩ (C.segOut α₂ w.1)) := by
    rw [← intersection_at_time h1.1.1, ← intersection_at_time h2.1.1, ht]
  exact C.segOut_open_disjoint hne ⟨h1.1.2.2.1, h1.1.2.2.2⟩ ⟨h2.1.2.2.1, h2.1.2.2.2⟩ heq

lemma open_seg_in_box_interior {α β : Wall C.n} {w : C.Dir} {u v t t' : ℝ}
    (hu0 : 0 < u) (huL : u < C.len (α, w))
    (hv0 : 0 < v) (hvL : v < C.len (β, C.nextDir β w))
    (heq : advance (C.outPt (α, w) u) w.1 t = C.inPt (β, C.nextDir β w) v)
    (ht'0 : 0 < t') (ht't : t' < t) :
    |(advance (C.outPt (α, w) u) w.1 t').1| < C.R ∧
    |(advance (C.outPt (α, w) u) w.1 t').2| < C.R := by
  have hout := (C.outPt_in_box_open hu0 huL).2.2.1 t' ht'0
  have hin := (C.inPt_in_box_open hv0 hvL).2.2.1 (t - t') (sub_pos.mpr ht't)
  have hw := C.hv₀.2.1 w.1 w.2
  have hqx : (C.inPt (β, C.nextDir β w) v).1 - (t - t') * w.1.1 =
      (advance (C.outPt (α, w) u) w.1 t').1 := by
    have := congrArg Prod.fst heq; dsimp [advance] at this ⊢; linarith
  have hqy : (C.inPt (β, C.nextDir β w) v).2 - (t - t') * w.1.2 =
      (advance (C.outPt (α, w) u) w.1 t').2 := by
    have := congrArg Prod.snd heq; dsimp [advance] at this ⊢; linarith
  rw [hqx] at hin; rw [hqy] at hin
  constructor
  · rw [abs_lt]
    rcases lt_or_gt_of_ne hw.1 with hlt | hgt
    · exact ⟨hin.2.1 hlt, hout.2.1 hlt⟩
    · exact ⟨hout.1 hgt, hin.1 hgt⟩
  · rw [abs_lt]
    rcases lt_or_gt_of_ne hw.2 with hlt | hgt
    · exact ⟨hin.2.2.2 hlt, hout.2.2.2 hlt⟩
    · exact ⟨hout.2.2.1 hgt, hin.2.2.1 hgt⟩

lemma firstFwd_iff_firstBwd {α β : Wall C.n} {w : C.Dir} {u v t : ℝ}
    (hu0 : 0 < u) (huL : u < C.len (α, w))
    (hv0 : 0 < v) (hvL : v < C.len (β, C.nextDir β w))
    (ht : 0 < t)
    (heq : advance (C.outPt (α, w) u) w.1 t = C.inPt (β, C.nextDir β w) v) :
    C.firstFwd (C.outPt (α, w) u) w β ↔
    C.firstBwd (C.inPt (β, C.nextDir β w) v) w α := by
  have hLα := C.len_pos (α, w)
  have hLβ := C.len_pos (β, C.nextDir β w)
  have hcβ : cross w.1 (C.segIn β w.1).tangent ≠ 0 := C.cross_segIn_ne_zero β w
  have hcα : cross (negPt w.1) (C.segOut α w.1).tangent ≠ 0 := by
    rw [cross_negPt_left]; exact neg_ne_zero.mpr (C.cross_segOut_ne_zero α w)
  have hsolβ : t = rTime ⟨C.outPt (α, w) u, w.1⟩ (C.segIn β w.1) ∧
      v / C.len (β, C.nextDir β w) = rParam ⟨C.outPt (α, w) u, w.1⟩ (C.segIn β w.1) :=
    solve_intersection (by simpa [inPt, C.nextDir_involutive] using heq) hcβ
  have heq_rev : advance (C.inPt (β, C.nextDir β w) v) (negPt w.1) t = C.outPt (α, w) u := by
    rw [← heq, advance_negPt]
  have hsolα : t = rTime ⟨C.inPt (β, C.nextDir β w) v, negPt w.1⟩ (C.segOut α w.1) ∧
      u / C.len (α, w) = rParam ⟨C.inPt (β, C.nextDir β w) v, negPt w.1⟩ (C.segOut α w.1) :=
    solve_intersection heq_rev hcα
  have hhitsβ : C.hitsFwd (C.outPt (α, w) u) w β :=
    ⟨hcβ, hsolβ.1 ▸ ht, hsolβ.2 ▸ div_pos hv0 hLβ, hsolβ.2 ▸ (div_lt_one hLβ).mpr hvL⟩
  have hhitsα : C.hitsBwd (C.inPt (β, C.nextDir β w) v) w α :=
    ⟨hcα, hsolα.1 ▸ ht, hsolα.2 ▸ div_pos hu0 hLα, hsolα.2 ▸ (div_lt_one hLα).mpr huL⟩
  constructor
  · intro hf
    refine ⟨hhitsα, fun γ hγ ↦ ?_⟩
    rw [← hsolα.1]
    by_contra hlt; push Not at hlt
    set tγ := rTime ⟨C.inPt (β, C.nextDir β w) v, negPt w.1⟩ (C.segOut γ w.1)
    set sγ := rParam ⟨C.inPt (β, C.nextDir β w) v, negPt w.1⟩ (C.segOut γ w.1)
    have hptγ : advance (C.outPt (α, w) u) w.1 (t - tγ) =
        advance (C.segOut γ w.1).startPoint (C.segOut γ w.1).tangent sγ := by
      rw [← advance_negPt_sub, heq, intersection_at_time hγ.1]
    have hbox := C.open_seg_in_box_interior hu0 huL hv0 hvL heq (sub_pos.mpr hlt) (by linarith [hγ.2.1])
    cases γ with
    | mirror k =>
      have hck : cross w.1 (C.mirrors k).tangent ≠ 0 := C.hv₀.2.2.1 w.1 w.2 k
      have hsk := solve_intersection (r := ⟨C.outPt (α, w) u, w.1⟩) (m := C.mirrors k) hptγ hck
      have hmk : C.hitsFwd (C.outPt (α, w) u) w (.mirror k) :=
        ⟨hck, hsk.1 ▸ sub_pos.mpr hlt, hsk.2 ▸ hγ.2.2.1, hsk.2 ▸ hγ.2.2.2⟩
      have hle := hf.2 (.mirror k) hmk
      rw [← hsolβ.1] at hle; change t ≤ rTime _ (C.mirrors k) at hle; rw [← hsk.1] at hle; linarith [hγ.2.1]
    | vert =>
      have hv_out := (C.outPt_in_box_open (idx := (.vert, w)) (u := sγ * C.len (.vert, w))
        (mul_pos hγ.2.2.1 (C.len_pos _)) (mul_lt_of_lt_one_left (C.len_pos _) hγ.2.2.2)).2.2.2.1 rfl
      have hpv : C.outPt (.vert, w) (sγ * C.len (.vert, w)) = advance (C.outPt (α, w) u) w.1 (t - tγ) := by
        rw [hptγ]; dsimp [outPt]; rw [mul_div_cancel_right₀ _ (ne_of_gt (C.len_pos _))]
      rw [hpv] at hv_out; have hx := hbox.1; rw [hv_out.2] at hx
      split_ifs at hx <;> simp [abs_neg, abs_of_pos C.R_pos] at hx
    | horiz =>
      have hh_out := (C.outPt_in_box_open (idx := (.horiz, w)) (u := sγ * C.len (.horiz, w))
        (mul_pos hγ.2.2.1 (C.len_pos _)) (mul_lt_of_lt_one_left (C.len_pos _) hγ.2.2.2)).2.2.2.2.1 rfl
      have hph : C.outPt (.horiz, w) (sγ * C.len (.horiz, w)) = advance (C.outPt (α, w) u) w.1 (t - tγ) := by
        rw [hptγ]; dsimp [outPt]; rw [mul_div_cancel_right₀ _ (ne_of_gt (C.len_pos _))]
      rw [hph] at hh_out; have hy := hbox.2; rw [hh_out.2] at hy
      split_ifs at hy <;> simp [abs_neg, abs_of_pos C.R_pos] at hy
  · intro hb
    refine ⟨hhitsβ, fun γ hγ ↦ ?_⟩
    rw [← hsolβ.1]
    by_contra hlt; push Not at hlt
    set tγ := rTime ⟨C.outPt (α, w) u, w.1⟩ (C.segIn γ w.1)
    set sγ := rParam ⟨C.outPt (α, w) u, w.1⟩ (C.segIn γ w.1)
    have hptγ : advance (C.inPt (β, C.nextDir β w) v) (negPt w.1) (t - tγ) =
        advance (C.segIn γ w.1).startPoint (C.segIn γ w.1).tangent sγ := by
      rw [← heq, advance_negPt_sub, show t - (t - tγ) = tγ by ring, intersection_at_time hγ.1]
    have hbox := C.open_seg_in_box_interior hu0 huL hv0 hvL heq hγ.2.1 hlt
    cases γ with
    | mirror k =>
      have hck : cross (negPt w.1) (C.mirrors k).tangent ≠ 0 := by
        rw [cross_negPt_left]; exact neg_ne_zero.mpr (C.hv₀.2.2.1 w.1 w.2 k)
      have hsk := solve_intersection (r := ⟨C.inPt (β, C.nextDir β w) v, negPt w.1⟩) (m := C.mirrors k) hptγ hck
      have hmk : C.hitsBwd (C.inPt (β, C.nextDir β w) v) w (.mirror k) :=
        ⟨hck, hsk.1 ▸ sub_pos.mpr hlt, hsk.2 ▸ hγ.2.2.1, hsk.2 ▸ hγ.2.2.2⟩
      have hle := hb.2 (.mirror k) hmk
      rw [← hsolα.1] at hle; change t ≤ rTime _ (C.mirrors k) at hle; rw [← hsk.1] at hle; linarith [hγ.2.1]
    | vert =>
      have hv_in := (C.inPt_in_box_open (β := .vert) (w := w) (v := sγ * C.len (.vert, C.nextDir .vert w))
        (mul_pos hγ.2.2.1 (C.len_pos _)) (mul_lt_of_lt_one_left (C.len_pos _) hγ.2.2.2)).2.2.2.1 rfl
      have hpv : C.inPt (.vert, C.nextDir .vert w) (sγ * C.len (.vert, C.nextDir .vert w)) =
          advance (C.outPt (α, w) u) w.1 tγ := by
        rw [intersection_at_time hγ.1]; dsimp [inPt]
        rw [C.nextDir_involutive, mul_div_cancel_right₀ _ (ne_of_gt (C.len_pos _))]
      rw [hpv] at hv_in; have hx := hbox.1; rw [hv_in.2] at hx
      split_ifs at hx <;> simp [abs_neg, abs_of_pos C.R_pos] at hx
    | horiz =>
      have hh_in := (C.inPt_in_box_open (β := .horiz) (w := w) (v := sγ * C.len (.horiz, C.nextDir .horiz w))
        (mul_pos hγ.2.2.1 (C.len_pos _)) (mul_lt_of_lt_one_left (C.len_pos _) hγ.2.2.2)).2.2.2.2.1 rfl
      have hph : C.inPt (.horiz, C.nextDir .horiz w) (sγ * C.len (.horiz, C.nextDir .horiz w)) =
          advance (C.outPt (α, w) u) w.1 tγ := by
        rw [intersection_at_time hγ.1]; dsimp [inPt]
        rw [C.nextDir_involutive, mul_div_cancel_right₀ _ (ne_of_gt (C.len_pos _))]
      rw [hph] at hh_in; have hy := hbox.2; rw [hh_in.2] at hy
      split_ifs at hy <;> simp [abs_neg, abs_of_pos C.R_pos] at hy

-- Singularity sets Fm and Fp
def isSingFwd (idx : C.Idx) (u : ℝ) : Prop :=
  u = 0 ∨ u = C.len idx ∨
  (0 < u ∧ u < C.len idx ∧
    ∃ e ∈ Psing C.R C.mirrors, ∃ t > 0,
      advance (C.outPt idx u) idx.2.1 t = e ∧
      ∀ γ : Wall C.n, C.hitsFwd (C.outPt idx u) idx.2 γ →
        t ≤ rTime ⟨C.outPt idx u, idx.2.1⟩ (C.segIn γ idx.2.1))

def isSingBwd (idx : C.Idx) (v : ℝ) : Prop :=
  let w := C.nextDir idx.1 idx.2
  v = 0 ∨ v = C.len idx ∨
  (0 < v ∧ v < C.len idx ∧
    ∃ e ∈ Psing C.R C.mirrors, ∃ t > 0,
      advance (C.inPt idx v) (negPt w.1) t = e ∧
      ∀ γ : Wall C.n, C.hitsBwd (C.inPt idx v) w γ →
        t ≤ rTime ⟨C.inPt idx v, negPt w.1⟩ (C.segOut γ w.1))

lemma finite_isSingFwd (idx : C.Idx) : {u : ℝ | C.isSingFwd idx u}.Finite := by
  classical
  have hsub : {u : ℝ | C.isSingFwd idx u} ⊆
      ({0, C.len idx} : Set ℝ) ∪
      (fun e : Point ↦ rParam ⟨e, negPt idx.2.1⟩ (C.segOut idx.1 idx.2.1) * C.len idx) '' (Psing C.R C.mirrors : Set Point) := by
    intro u hu
    rcases hu with rfl | rfl | ⟨_, _, e, he, t, _, hpt, _⟩
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr rfl)
    · right
      refine ⟨e, he, ?_⟩
      have hrev : advance e (negPt idx.2.1) t = C.outPt idx u := by rw [← hpt, advance_negPt]
      have hc : cross (negPt idx.2.1) (C.segOut idx.1 idx.2.1).tangent ≠ 0 := by
        rw [cross_negPt_left]; exact neg_ne_zero.mpr (C.cross_segOut_ne_zero idx.1 idx.2)
      have hsol := solve_intersection (r := ⟨e, negPt idx.2.1⟩) (m := C.segOut idx.1 idx.2.1) hrev hc
      dsimp only; rw [← hsol.2, div_mul_cancel₀ _ (ne_of_gt (C.len_pos idx))]
  exact (((Set.finite_singleton 0).union (Set.finite_singleton _)).union
    ((Psing C.R C.mirrors).finite_toSet.image _)).subset hsub

lemma finite_isSingBwd (idx : C.Idx) : {v : ℝ | C.isSingBwd idx v}.Finite := by
  classical
  let w := C.nextDir idx.1 idx.2
  have hsub : {v : ℝ | C.isSingBwd idx v} ⊆
      ({0, C.len idx} : Set ℝ) ∪
      (fun e : Point ↦ rParam ⟨e, w.1⟩ (C.segIn idx.1 w.1) * C.len idx) '' (Psing C.R C.mirrors : Set Point) := by
    intro v hv
    rcases hv with rfl | rfl | ⟨_, _, e, he, t, _, hpt, _⟩
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr rfl)
    · right
      refine ⟨e, he, ?_⟩
      have hrev : advance e w.1 t = C.inPt idx v := by
        rw [← hpt]; apply Prod.ext <;> (dsimp [advance, negPt]; ring)
      have hc : cross w.1 (C.segIn idx.1 w.1).tangent ≠ 0 := C.cross_segIn_ne_zero idx.1 w
      have hsol := solve_intersection (r := ⟨e, w.1⟩) (m := C.segIn idx.1 w.1) hrev hc
      dsimp only; rw [← hsol.2, div_mul_cancel₀ _ (ne_of_gt (C.len_pos idx))]
  exact (((Set.finite_singleton 0).union (Set.finite_singleton _)).union
    ((Psing C.R C.mirrors).finite_toSet.image _)).subset hsub

noncomputable def Fm (idx : C.Idx) : Finset ℝ := (C.finite_isSingFwd idx).toFinset
noncomputable def Fp (idx : C.Idx) : Finset ℝ := (C.finite_isSingBwd idx).toFinset

lemma mem_Fm_iff (idx : C.Idx) (u : ℝ) : u ∈ C.Fm idx ↔ C.isSingFwd idx u := by
  simp [Fm]

lemma mem_Fp_iff (idx : C.Idx) (v : ℝ) : v ∈ C.Fp idx ↔ C.isSingBwd idx v := by
  simp [Fp]

-- Forward and backward maps T and Tinv
noncomputable def T (x : C.Idx × ℝ) : C.Idx × ℝ := by
  classical
  exact if h : ∃ β : Wall C.n, C.firstFwd (C.outPt x.1 x.2) x.1.2 β then
    let β := Classical.choose h
    let w' := C.nextDir β x.1.2
    ((β, w'), rParam ⟨C.outPt x.1 x.2, x.1.2.1⟩ (C.segIn β x.1.2.1) * C.len (β, w'))
  else x

noncomputable def Tinv (y : C.Idx × ℝ) : C.Idx × ℝ := by
  classical
  let w := C.nextDir y.1.1 y.1.2
  exact if h : ∃ α : Wall C.n, C.firstBwd (C.inPt y.1 y.2) w α then
    let α := Classical.choose h
    ((α, w), rParam ⟨C.inPt y.1 y.2, negPt w.1⟩ (C.segOut α w.1) * C.len (α, w))
  else y

lemma T_eq_of_firstFwd {idx : C.Idx} {u : ℝ} {β : Wall C.n}
    (hf : C.firstFwd (C.outPt idx u) idx.2 β) :
    C.T (idx, u) = ((β, C.nextDir β idx.2),
      rParam ⟨C.outPt idx u, idx.2.1⟩ (C.segIn β idx.2.1) * C.len (β, C.nextDir β idx.2)) := by
  classical
  dsimp [T]
  have hex : ∃ γ : Wall C.n, C.firstFwd (C.outPt idx u) idx.2 γ := ⟨β, hf⟩
  rw [dif_pos hex]
  have hβ : Classical.choose hex = β := C.firstFwd_unique (Classical.choose_spec hex) hf
  simp [hβ]

lemma Tinv_eq_of_firstBwd {idx : C.Idx} {v : ℝ} {α : Wall C.n}
    (hb : C.firstBwd (C.inPt idx v) (C.nextDir idx.1 idx.2) α) :
    C.Tinv (idx, v) = ((α, C.nextDir idx.1 idx.2),
      rParam ⟨C.inPt idx v, negPt (C.nextDir idx.1 idx.2).1⟩ (C.segOut α (C.nextDir idx.1 idx.2).1) *
        C.len (α, C.nextDir idx.1 idx.2)) := by
  classical
  dsimp [Tinv]
  have hex : ∃ γ : Wall C.n, C.firstBwd (C.inPt idx v) (C.nextDir idx.1 idx.2) γ := ⟨α, hb⟩
  rw [dif_pos hex]
  have hα : Classical.choose hex = α := C.firstBwd_unique (Classical.choose_spec hex) hb
  simp [hα]

-- Affine isometry formula for transition from segOut α to segIn β
lemma affine_param_fwd (α β : Wall C.n) (w : C.Dir) :
    ∃ (ε c : ℝ), (ε = 1 ∨ ε = -1) ∧
      ∀ u : ℝ, rParam ⟨C.outPt (α, w) u, w.1⟩ (C.segIn β w.1) * C.len (β, C.nextDir β w) = ε * u + c := by
  have hca : cross w.1 (C.segOut α w.1).tangent ≠ 0 := C.cross_segOut_ne_zero α w
  have hcb : cross w.1 (C.segIn β w.1).tangent ≠ 0 := C.cross_segIn_ne_zero β w
  let σa : ℝ := if 0 < cross w.1 (C.segOut α w.1).tangent then 1 else -1
  let σb : ℝ := if 0 < cross w.1 (C.segIn β w.1).tangent then 1 else -1
  have habs_a : |cross w.1 (C.segOut α w.1).tangent| = σa * cross w.1 (C.segOut α w.1).tangent := by
    dsimp [σa]; split_ifs with h
    · rw [abs_of_pos h, one_mul]
    · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp h) hca)]; ring
  have habs_b : |cross w.1 (C.segIn β w.1).tangent| = σb * cross w.1 (C.segIn β w.1).tangent := by
    dsimp [σb]; split_ifs with h
    · rw [abs_of_pos h, one_mul]
    · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp h) hcb)]; ring
  have hσa : σa = 1 ∨ σa = -1 := by dsimp [σa]; split_ifs <;> simp
  have hσb : σb = 1 ∨ σb = -1 := by dsimp [σb]; split_ifs <;> simp
  have hσa_sq : σa * σa = 1 := by rcases hσa with h | h <;> simp [h]
  refine ⟨σb * σa, σb * cross (displacement (C.segIn β w.1).startPoint (C.segOut α w.1).startPoint) w.1, ?_, ?_⟩
  · rcases hσa with h1 | h1 <;> rcases hσb with h2 | h2 <;> simp [h1, h2]
  · intro u
    rw [C.len_nextDir, habs_b]
    dsimp [rParam, outPt, len]
    have hcancel : ∀ x : ℝ, x / cross w.1 (C.segIn β w.1).tangent * (σb * cross w.1 (C.segIn β w.1).tangent) = σb * x := by
      intro x; rw [mul_comm σb, ← mul_assoc, div_mul_cancel₀ _ hcb]; ring
    rw [hcancel]
    have hcross_disp : cross (displacement (C.segIn β w.1).startPoint
        (advance (C.segOut α w.1).startPoint (C.segOut α w.1).tangent
          (u / |cross w.1 (C.segOut α w.1).tangent|))) w.1 =
        cross (displacement (C.segIn β w.1).startPoint (C.segOut α w.1).startPoint) w.1 +
        (u / |cross w.1 (C.segOut α w.1).tangent|) * cross w.1 (C.segOut α w.1).tangent := by
      dsimp [cross, displacement, advance]; ring
    rw [hcross_disp, habs_a]
    have hdiv : u / (σa * cross w.1 (C.segOut α w.1).tangent) * cross w.1 (C.segOut α w.1).tangent =
        σa * u := by
      have hσne : σa ≠ 0 := by rcases hσa with h | h <;> simp [h]
      have h1 : σa * cross w.1 (C.segOut α w.1).tangent ≠ 0 := mul_ne_zero hσne hca
      apply mul_right_cancel₀ h1
      rw [mul_right_comm, div_mul_cancel₀ _ h1]
      calc u * cross w.1 (C.segOut α w.1).tangent
          = (σa * σa) * u * cross w.1 (C.segOut α w.1).tangent := by rw [hσa_sq, one_mul]
        _ = σa * u * (σa * cross w.1 (C.segOut α w.1).tangent) := by ring
    rw [hdiv]; ring

lemma affine_param_bwd (β α : Wall C.n) (w : C.Dir) :
    ∃ (ε c : ℝ), (ε = 1 ∨ ε = -1) ∧
      ∀ v : ℝ, rParam ⟨C.inPt (β, C.nextDir β w) v, negPt w.1⟩ (C.segOut α w.1) * C.len (α, w) = ε * v + c := by
  have hca : cross w.1 (C.segOut α w.1).tangent ≠ 0 := C.cross_segOut_ne_zero α w
  have hcb : cross w.1 (C.segIn β w.1).tangent ≠ 0 := C.cross_segIn_ne_zero β w
  have hca' : cross (negPt w.1) (C.segOut α w.1).tangent ≠ 0 := by
    rw [cross_negPt_left]; exact neg_ne_zero.mpr hca
  let σa : ℝ := if 0 < cross w.1 (C.segOut α w.1).tangent then 1 else -1
  let σb : ℝ := if 0 < cross w.1 (C.segIn β w.1).tangent then 1 else -1
  have habs_a : |cross w.1 (C.segOut α w.1).tangent| = σa * cross w.1 (C.segOut α w.1).tangent := by
    dsimp [σa]; split_ifs with h
    · rw [abs_of_pos h, one_mul]
    · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp h) hca)]; ring
  have habs_b : |cross w.1 (C.segIn β w.1).tangent| = σb * cross w.1 (C.segIn β w.1).tangent := by
    dsimp [σb]; split_ifs with h
    · rw [abs_of_pos h, one_mul]
    · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp h) hcb)]; ring
  have hσa : σa = 1 ∨ σa = -1 := by dsimp [σa]; split_ifs <;> simp
  have hσb : σb = 1 ∨ σb = -1 := by dsimp [σb]; split_ifs <;> simp
  have hσb_sq : σb * σb = 1 := by rcases hσb with h | h <;> simp [h]
  refine ⟨σa * σb, σa * cross (displacement (C.segOut α w.1).startPoint (C.segIn β w.1).startPoint) w.1, ?_, ?_⟩
  · rcases hσa with h1 | h1 <;> rcases hσb with h2 | h2 <;> simp [h1, h2]
  · intro v
    dsimp [rParam, inPt]
    rw [C.nextDir_involutive, C.len_nextDir, cross_negPt_left]
    change cross (displacement (C.segOut α w.1).startPoint
        (advance (C.segIn β w.1).startPoint (C.segIn β w.1).tangent
          (v / |cross w.1 (C.segIn β w.1).tangent|))) (negPt w.1) /
        (-cross w.1 (C.segOut α w.1).tangent) * |cross w.1 (C.segOut α w.1).tangent| = _
    rw [habs_a]
    have hneg_cancel : ∀ p : Point,
        cross p (negPt w.1) / (-cross w.1 (C.segOut α w.1).tangent) * (σa * cross w.1 (C.segOut α w.1).tangent) =
        σa * cross p w.1 := by
      intro p
      have hcr : cross p (negPt w.1) = -cross p w.1 := by dsimp [cross, negPt]; ring
      rw [hcr, neg_div_neg_eq, mul_comm σa, ← mul_assoc, div_mul_cancel₀ _ hca]; ring
    rw [hneg_cancel]
    have hcross_disp : cross (displacement (C.segOut α w.1).startPoint
        (advance (C.segIn β w.1).startPoint (C.segIn β w.1).tangent
          (v / |cross w.1 (C.segIn β w.1).tangent|))) w.1 =
        cross (displacement (C.segOut α w.1).startPoint (C.segIn β w.1).startPoint) w.1 +
        (v / |cross w.1 (C.segIn β w.1).tangent|) * cross w.1 (C.segIn β w.1).tangent := by
      dsimp [cross, displacement, advance]; ring
    rw [hcross_disp, habs_b]
    have hdiv : v / (σb * cross w.1 (C.segIn β w.1).tangent) * cross w.1 (C.segIn β w.1).tangent =
        σb * v := by
      have hσne : σb ≠ 0 := by rcases hσb with h | h <;> simp [h]
      have h1 : σb * cross w.1 (C.segIn β w.1).tangent ≠ 0 := mul_ne_zero hσne hcb
      apply mul_right_cancel₀ h1
      rw [mul_right_comm, div_mul_cancel₀ _ h1]
      calc v * cross w.1 (C.segIn β w.1).tangent
          = (σb * σb) * v * cross w.1 (C.segIn β w.1).tangent := by rw [hσb_sq, one_mul]
        _ = σb * v * (σb * cross w.1 (C.segIn β w.1).tangent) := by ring
    rw [hdiv]; ring

-- Existence of first hit forward/backward when avoiding singularities
lemma exists_firstFwd_of_not_Fm {idx : C.Idx} {u : ℝ}
    (hu0 : 0 < u) (huL : u < C.len idx) (hnu : u ∉ C.Fm idx) :
    ∃ β : Wall C.n, C.firstFwd (C.outPt idx u) idx.2 β := by
  classical
  rcases idx with ⟨α, w⟩
  set p := C.outPt (α, w) u
  have hw := C.hv₀.2.1 w.1 w.2
  have hR := C.R_pos
  have hbox := C.outPt_in_box_open hu0 huL
  have hex_hits : ∃ γ : Wall C.n, C.hitsFwd p w γ := by
    by_contra hnone
    push Not at hnone
    -- Ray must exit through vert, horiz, or corner
    let x_out := if 0 < w.1.1 then C.R else -C.R
    let y_out := if 0 < w.1.2 then C.R else -C.R
    let tV := (x_out - p.1) / w.1.1
    let tH := (y_out - p.2) / w.1.2
    have htV_pos : 0 < tV := by
      dsimp [tV, x_out]
      have h1 := hbox.1; rw [abs_le] at h1
      rcases lt_or_gt_of_ne hw.1 with hlt | hgt
      · rw [if_neg (not_lt.mpr hlt.le)]
        have hpx : -C.R < p.1 := by
          rcases eq_or_lt_of_le h1.1 with heq | hlt'
          · exfalso
            cases α with
            | mirror i => have := (hbox.2.2.2.2.2 i rfl).1; rw [abs_lt] at this; linarith
            | vert => have := (hbox.2.2.2.1 rfl).2; rw [if_neg (not_lt.mpr hlt.le)] at this; linarith
            | horiz => have := (hbox.2.2.2.2.1 rfl).1; rw [abs_lt] at this; linarith
          · exact hlt'
        exact div_pos_of_neg_of_neg (by linarith) hlt
      · rw [if_pos hgt]
        have hpx : p.1 < C.R := by
          rcases eq_or_lt_of_le h1.2 with heq | hlt'
          · exfalso
            cases α with
            | mirror i => have := (hbox.2.2.2.2.2 i rfl).1; rw [abs_lt] at this; linarith
            | vert => have := (hbox.2.2.2.1 rfl).2; rw [if_pos hgt] at this; linarith
            | horiz => have := (hbox.2.2.2.2.1 rfl).1; rw [abs_lt] at this; linarith
          · exact hlt'
        exact div_pos (by linarith) hgt
    have htH_pos : 0 < tH := by
      dsimp [tH, y_out]
      have h2 := hbox.2.1; rw [abs_le] at h2
      rcases lt_or_gt_of_ne hw.2 with hlt | hgt
      · rw [if_neg (not_lt.mpr hlt.le)]
        have hpy : -C.R < p.2 := by
          rcases eq_or_lt_of_le h2.1 with heq | hlt'
          · exfalso
            cases α with
            | mirror i => have := (hbox.2.2.2.2.2 i rfl).2; rw [abs_lt] at this; linarith
            | vert => have := (hbox.2.2.2.1 rfl).1; rw [abs_lt] at this; linarith
            | horiz => have := (hbox.2.2.2.2.1 rfl).2; rw [if_neg (not_lt.mpr hlt.le)] at this; linarith
          · exact hlt'
        exact div_pos_of_neg_of_neg (by linarith) hlt
      · rw [if_pos hgt]
        have hpy : p.2 < C.R := by
          rcases eq_or_lt_of_le h2.2 with heq | hlt'
          · exfalso
            cases α with
            | mirror i => have := (hbox.2.2.2.2.2 i rfl).2; rw [abs_lt] at this; linarith
            | vert => have := (hbox.2.2.2.1 rfl).1; rw [abs_lt] at this; linarith
            | horiz => have := (hbox.2.2.2.2.1 rfl).2; rw [if_pos hgt] at this; linarith
          · exact hlt'
        exact div_pos (by linarith) hgt
    have hx_at : p.1 + tV * w.1.1 = x_out := by dsimp [tV]; rw [div_mul_cancel₀ _ hw.1]; ring
    have hy_at : p.2 + tH * w.1.2 = y_out := by dsimp [tH]; rw [div_mul_cancel₀ _ hw.2]; ring
    rcases lt_trichotomy tV tH with hlt | heq | hgt
    · -- Hits vert exit wall strictly inside (-R, R)
      have hy_in : |p.2 + tV * w.1.2| < C.R := by
        rw [abs_lt]
        have hfwd := hbox.2.2.1 tV htV_pos
        rcases lt_or_gt_of_ne hw.2 with hw2 | hw2
        · dsimp [y_out] at hy_at; rw [if_neg (not_lt.mpr hw2.le)] at hy_at
          exact ⟨by nlinarith, hfwd.2.2.2 hw2⟩
        · dsimp [y_out] at hy_at; rw [if_pos hw2] at hy_at
          exact ⟨hfwd.2.2.1 hw2, by nlinarith⟩
      rw [abs_lt] at hy_in
      let sV := (p.2 + tV * w.1.2 + C.R) / (2 * C.R)
      have hptV : advance p w.1 tV = advance (C.segIn .vert w.1).startPoint (C.segIn .vert w.1).tangent sV := by
        apply Prod.ext
        · dsimp [advance, segIn, Mirror.tangent, x_out] at hx_at ⊢; linarith
        · dsimp [advance, segIn, Mirror.tangent, sV]
          have : (C.R - -C.R) = 2 * C.R := by ring
          rw [this, div_mul_cancel₀ _ (by linarith)]; ring
      have hcV := C.cross_segIn_ne_zero .vert w
      have hsol := solve_intersection (r := ⟨p, w.1⟩) (m := C.segIn .vert w.1) hptV hcV
      exact hnone .vert ⟨hcV, hsol.1 ▸ htV_pos,
        hsol.2 ▸ div_pos (by linarith) (by linarith),
        hsol.2 ▸ (div_lt_one (by linarith)).mpr (by linarith)⟩
    · -- Hits corner (x_out, y_out) ∈ Psing at tV = tH!
      have hptC : advance p w.1 tV = (x_out, y_out) := by
        apply Prod.ext
        · exact hx_at
        · rw [heq]; exact hy_at
      have hCin : (x_out, y_out) ∈ Psing C.R C.mirrors := by
        dsimp [x_out, y_out, Psing]; split_ifs <;> simp
      apply hnu
      rw [C.mem_Fm_iff]
      exact Or.inr (Or.inr ⟨hu0, huL, (x_out, y_out), hCin, tV, htV_pos, hptC,
        fun γ hγ ↦ absurd hγ (hnone γ)⟩)
    · -- Hits horiz exit wall strictly inside (-R, R)
      have hx_in : |p.1 + tH * w.1.1| < C.R := by
        rw [abs_lt]
        have hfwd := hbox.2.2.1 tH htH_pos
        rcases lt_or_gt_of_ne hw.1 with hw1 | hw1
        · dsimp [x_out] at hx_at; rw [if_neg (not_lt.mpr hw1.le)] at hx_at
          exact ⟨by nlinarith, hfwd.2.1 hw1⟩
        · dsimp [x_out] at hx_at; rw [if_pos hw1] at hx_at
          exact ⟨hfwd.1 hw1, by nlinarith⟩
      rw [abs_lt] at hx_in
      let sH := (p.1 + tH * w.1.1 + C.R) / (2 * C.R)
      have hptH : advance p w.1 tH = advance (C.segIn .horiz w.1).startPoint (C.segIn .horiz w.1).tangent sH := by
        apply Prod.ext
        · dsimp [advance, segIn, Mirror.tangent, sH]
          have : (C.R - -C.R) = 2 * C.R := by ring
          rw [this, div_mul_cancel₀ _ (by linarith)]; ring
        · dsimp [advance, segIn, Mirror.tangent, y_out] at hy_at ⊢; linarith
      have hcH := C.cross_segIn_ne_zero .horiz w
      have hsol := solve_intersection (r := ⟨p, w.1⟩) (m := C.segIn .horiz w.1) hptH hcH
      exact hnone .horiz ⟨hcH, hsol.1 ▸ htH_pos,
        hsol.2 ▸ div_pos (by linarith) (by linarith),
        hsol.2 ▸ (div_lt_one (by linarith)).mpr (by linarith)⟩
  let cands := Finset.univ.filter (fun γ : Wall C.n ↦ C.hitsFwd p w γ)
  obtain ⟨γ₀, hγ₀⟩ := hex_hits
  obtain ⟨β, hβmem, hβmin⟩ := cands.exists_min_image (fun γ ↦ rTime ⟨p, w.1⟩ (C.segIn γ w.1))
    ⟨γ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hγ₀⟩⟩
  exact ⟨β, (Finset.mem_filter.mp hβmem).2, fun γ hγ ↦ hβmin γ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hγ⟩)⟩

lemma exists_firstBwd_of_not_Fp {idx : C.Idx} {v : ℝ}
    (hv0 : 0 < v) (hvL : v < C.len idx) (hnv : v ∉ C.Fp idx) :
    ∃ α : Wall C.n, C.firstBwd (C.inPt idx v) (C.nextDir idx.1 idx.2) α := by
  classical
  rcases idx with ⟨β, w'⟩
  set w := C.nextDir β w'
  have hw'_eq : w' = C.nextDir β w := (C.nextDir_involutive β w').symm
  have hvL' : v < C.len (β, C.nextDir β w) := hw'_eq ▸ hvL
  set q := C.inPt (β, C.nextDir β w) v
  have hq_eq : q = C.inPt (β, w') v := by dsimp [q]; rw [← hw'_eq]
  have hw := C.hv₀.2.1 w.1 w.2
  have hR := C.R_pos
  have hbox := C.inPt_in_box_open hv0 hvL'
  have hex_hits : ∃ γ : Wall C.n, C.hitsBwd q w γ := by
    by_contra hnone
    push Not at hnone
    let x_in := if 0 < w.1.1 then -C.R else C.R
    let y_in := if 0 < w.1.2 then -C.R else C.R
    let tV := (q.1 - x_in) / w.1.1
    let tH := (q.2 - y_in) / w.1.2
    have htV_pos : 0 < tV := by
      dsimp [tV, x_in]
      have h1 := hbox.1; rw [abs_le] at h1
      rcases lt_or_gt_of_ne hw.1 with hlt | hgt
      · rw [if_neg (not_lt.mpr hlt.le)]
        have hqx : q.1 < C.R := by
          rcases eq_or_lt_of_le h1.2 with heq | hlt'
          · exfalso
            cases β with
            | mirror i => have := (hbox.2.2.2.2.2 i rfl).1; rw [abs_lt] at this; linarith
            | vert => have := (hbox.2.2.2.1 rfl).2; rw [if_neg (not_lt.mpr hlt.le)] at this; linarith
            | horiz => have := (hbox.2.2.2.2.1 rfl).1; rw [abs_lt] at this; linarith
          · exact hlt'
        exact div_pos_of_neg_of_neg (by linarith) hlt
      · rw [if_pos hgt]
        have hqx : -C.R < q.1 := by
          rcases eq_or_lt_of_le h1.1 with heq | hlt'
          · exfalso
            cases β with
            | mirror i => have := (hbox.2.2.2.2.2 i rfl).1; rw [abs_lt] at this; linarith
            | vert => have := (hbox.2.2.2.1 rfl).2; rw [if_pos hgt] at this; linarith
            | horiz => have := (hbox.2.2.2.2.1 rfl).1; rw [abs_lt] at this; linarith
          · exact hlt'
        exact div_pos (by linarith) hgt
    have htH_pos : 0 < tH := by
      dsimp [tH, y_in]
      have h2 := hbox.2.1; rw [abs_le] at h2
      rcases lt_or_gt_of_ne hw.2 with hlt | hgt
      · rw [if_neg (not_lt.mpr hlt.le)]
        have hqy : q.2 < C.R := by
          rcases eq_or_lt_of_le h2.2 with heq | hlt'
          · exfalso
            cases β with
            | mirror i => have := (hbox.2.2.2.2.2 i rfl).2; rw [abs_lt] at this; linarith
            | vert => have := (hbox.2.2.2.1 rfl).1; rw [abs_lt] at this; linarith
            | horiz => have := (hbox.2.2.2.2.1 rfl).2; rw [if_neg (not_lt.mpr hlt.le)] at this; linarith
          · exact hlt'
        exact div_pos_of_neg_of_neg (by linarith) hlt
      · rw [if_pos hgt]
        have hqy : -C.R < q.2 := by
          rcases eq_or_lt_of_le h2.1 with heq | hlt'
          · exfalso
            cases β with
            | mirror i => have := (hbox.2.2.2.2.2 i rfl).2; rw [abs_lt] at this; linarith
            | vert => have := (hbox.2.2.2.1 rfl).1; rw [abs_lt] at this; linarith
            | horiz => have := (hbox.2.2.2.2.1 rfl).2; rw [if_pos hgt] at this; linarith
          · exact hlt'
        exact div_pos (by linarith) hgt
    have hx_at : q.1 - tV * w.1.1 = x_in := by dsimp [tV]; rw [div_mul_cancel₀ _ hw.1]; ring
    have hy_at : q.2 - tH * w.1.2 = y_in := by dsimp [tH]; rw [div_mul_cancel₀ _ hw.2]; ring
    rcases lt_trichotomy tV tH with hlt | heq | hgt
    · have hy_in : |q.2 - tV * w.1.2| < C.R := by
        rw [abs_lt]
        have hbwd := hbox.2.2.1 tV htV_pos
        rcases lt_or_gt_of_ne hw.2 with hw2 | hw2
        · dsimp [y_in] at hy_at; rw [if_neg (not_lt.mpr hw2.le)] at hy_at
          exact ⟨hbwd.2.2.2 hw2, by nlinarith⟩
        · dsimp [y_in] at hy_at; rw [if_pos hw2] at hy_at
          exact ⟨by nlinarith, hbwd.2.2.1 hw2⟩
      rw [abs_lt] at hy_in
      let sV := (q.2 - tV * w.1.2 + C.R) / (2 * C.R)
      have hptV : advance q (negPt w.1) tV = advance (C.segOut .vert w.1).startPoint (C.segOut .vert w.1).tangent sV := by
        apply Prod.ext
        · dsimp [advance, negPt, segOut, Mirror.tangent, x_in] at hx_at ⊢; linarith
        · dsimp [advance, negPt, segOut, Mirror.tangent, sV]
          have : (C.R - -C.R) = 2 * C.R := by ring
          rw [this, div_mul_cancel₀ _ (by linarith)]; ring
      have hcV : cross (negPt w.1) (C.segOut .vert w.1).tangent ≠ 0 := by
        rw [cross_negPt_left]; exact neg_ne_zero.mpr (C.cross_segOut_ne_zero .vert w)
      have hsol := solve_intersection (r := ⟨q, negPt w.1⟩) (m := C.segOut .vert w.1) hptV hcV
      exact hnone .vert ⟨hcV, hsol.1 ▸ htV_pos,
        hsol.2 ▸ div_pos (by linarith) (by linarith),
        hsol.2 ▸ (div_lt_one (by linarith)).mpr (by linarith)⟩
    · have hptC : advance q (negPt w.1) tV = (x_in, y_in) := by
        apply Prod.ext
        · dsimp [advance, negPt]; linarith
        · dsimp [advance, negPt]; rw [heq]; linarith
      have hCin : (x_in, y_in) ∈ Psing C.R C.mirrors := by
        dsimp [x_in, y_in, Psing]; split_ifs <;> simp
      apply hnv
      rw [C.mem_Fp_iff]
      refine Or.inr (Or.inr ⟨hv0, hvL, (x_in, y_in), hCin, tV, htV_pos, ?_, ?_⟩)
      · rw [← hq_eq]; exact hptC
      · intro γ hγ; rw [← hq_eq] at hγ; exact absurd hγ (hnone γ)
    · have hx_in : |q.1 - tH * w.1.1| < C.R := by
        rw [abs_lt]
        have hbwd := hbox.2.2.1 tH htH_pos
        rcases lt_or_gt_of_ne hw.1 with hw1 | hw1
        · dsimp [x_in] at hx_at; rw [if_neg (not_lt.mpr hw1.le)] at hx_at
          exact ⟨hbwd.2.1 hw1, by nlinarith⟩
        · dsimp [x_in] at hx_at; rw [if_pos hw1] at hx_at
          exact ⟨by nlinarith, hbwd.1 hw1⟩
      rw [abs_lt] at hx_in
      let sH := (q.1 - tH * w.1.1 + C.R) / (2 * C.R)
      have hptH : advance q (negPt w.1) tH = advance (C.segOut .horiz w.1).startPoint (C.segOut .horiz w.1).tangent sH := by
        apply Prod.ext
        · dsimp [advance, negPt, segOut, Mirror.tangent, sH]
          have : (C.R - -C.R) = 2 * C.R := by ring
          rw [this, div_mul_cancel₀ _ (by linarith)]; ring
        · dsimp [advance, negPt, segOut, Mirror.tangent, y_in] at hy_at ⊢; linarith
      have hcH : cross (negPt w.1) (C.segOut .horiz w.1).tangent ≠ 0 := by
        rw [cross_negPt_left]; exact neg_ne_zero.mpr (C.cross_segOut_ne_zero .horiz w)
      have hsol := solve_intersection (r := ⟨q, negPt w.1⟩) (m := C.segOut .horiz w.1) hptH hcH
      exact hnone .horiz ⟨hcH, hsol.1 ▸ htH_pos,
        hsol.2 ▸ div_pos (by linarith) (by linarith),
        hsol.2 ▸ (div_lt_one (by linarith)).mpr (by linarith)⟩
  let cands := Finset.univ.filter (fun γ : Wall C.n ↦ C.hitsBwd q w γ)
  obtain ⟨γ₀, hγ₀⟩ := hex_hits
  obtain ⟨α, hαmem, hαmin⟩ := cands.exists_min_image (fun γ ↦ rTime ⟨q, negPt w.1⟩ (C.segOut γ w.1))
    ⟨γ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hγ₀⟩⟩
  rw [← hq_eq]
  exact ⟨α, (Finset.mem_filter.mp hαmem).2, fun γ hγ ↦ hαmin γ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hγ⟩)⟩

end BilliardCfg


-- === LAYER 3B1: T_gap AND Tinv_gap ===

namespace BilliardCfg

variable (C : BilliardCfg)

lemma outPt_open_not_in_Psing {idx : C.Idx} {u : ℝ} (hu0 : 0 < u) (huL : u < C.len idx) :
    C.outPt idx u ∉ Psing C.R C.mirrors := by
  classical
  have hbox := C.outPt_in_box_open hu0 huL
  have hR := C.R_pos
  rcases idx with ⟨α, w⟩
  intro hmem
  dsimp [Psing] at hmem
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
    Finset.mem_univ, true_and] at hmem
  rcases hmem with ((hc | ⟨k, hk⟩) | ⟨k, hk⟩)
  · -- Corner (±R, ±R)
    have hcorner : |((C.outPt (α, w) u).1)| = C.R ∧ |((C.outPt (α, w) u).2)| = C.R := by
      rcases hc with h | h | h | h <;> rw [h] <;> simp [abs_neg, abs_of_pos hR]
    cases α with
    | mirror i => have := (hbox.2.2.2.2.2 i rfl).1; linarith [hcorner.1]
    | vert => have := (hbox.2.2.2.1 rfl).1; linarith [hcorner.2]
    | horiz => have := (hbox.2.2.2.2.1 rfl).1; linarith [hcorner.1]
  · -- Mirror startPoint
    have hmb := mirror_endpoints_in_box C.mirrors C.source k
    cases α with
    | mirror i =>
      by_cases hki : k = i
      · subst hki
        have hpos : 0 < u / C.len (.mirror k, w) := div_pos hu0 (C.len_pos _)
        have h0 : advance (C.mirrors k).startPoint (C.mirrors k).tangent (u / C.len (.mirror k, w)) =
            (C.mirrors k).startPoint := hk.symm
        have hx := congrArg Prod.fst h0; have hy := congrArg Prod.snd h0
        dsimp [advance] at hx hy
        have htx : (C.mirrors k).tangent.1 = 0 := by nlinarith
        have hty : (C.mirrors k).tangent.2 = 0 := by nlinarith
        exact tangent_ne_zero (C.mirrors k) (Prod.ext htx hty)
      · have hs0 : 0 ≤ u / C.len (.mirror i, w) := (div_pos hu0 (C.len_pos _)).le
        have hs1 : u / C.len (.mirror i, w) ≤ 1 := ((div_lt_one (C.len_pos _)).mpr huL).le
        exact Set.disjoint_left.mp (C.hdisj i k (Ne.symm hki))
          ⟨u / C.len (.mirror i, w), hs0, hs1, rfl⟩ ⟨0, le_rfl, zero_le_one, by rw [advance_zero]; exact hk.symm⟩
    | vert =>
      have hv := (hbox.2.2.2.1 rfl).2; rw [← hk] at hv
      have h1 := hmb.1; change |(C.mirrors k).startPoint.1| < C.R at h1
      rw [hv] at h1; split_ifs at h1 <;> simp [abs_neg, abs_of_pos hR] at h1
    | horiz =>
      have hh := (hbox.2.2.2.2.1 rfl).2; rw [← hk] at hh
      have h2 := hmb.2.1; change |(C.mirrors k).startPoint.2| < C.R at h2
      rw [hh] at h2; split_ifs at h2 <;> simp [abs_neg, abs_of_pos hR] at h2
  · -- Mirror endPoint
    have hmb := mirror_endpoints_in_box C.mirrors C.source k
    cases α with
    | mirror i =>
      by_cases hki : k = i
      · subst hki
        have hlt1 : u / C.len (.mirror k, w) < 1 := (div_lt_one (C.len_pos _)).mpr huL
        have h1 : advance (C.mirrors k).startPoint (C.mirrors k).tangent (u / C.len (.mirror k, w)) =
            advance (C.mirrors k).startPoint (C.mirrors k).tangent 1 := by
          change C.outPt (.mirror k, w) u = _
          rw [← hk]; apply Prod.ext <;> (dsimp [advance, Mirror.tangent]; ring)
        have hx := congrArg Prod.fst h1; have hy := congrArg Prod.snd h1
        dsimp [advance] at hx hy
        have htx : (C.mirrors k).tangent.1 = 0 := by nlinarith
        have hty : (C.mirrors k).tangent.2 = 0 := by nlinarith
        exact tangent_ne_zero (C.mirrors k) (Prod.ext htx hty)
      · have hs0 : 0 ≤ u / C.len (.mirror i, w) := (div_pos hu0 (C.len_pos _)).le
        have hs1 : u / C.len (.mirror i, w) ≤ 1 := ((div_lt_one (C.len_pos _)).mpr huL).le
        have hend : advance (C.mirrors k).startPoint (C.mirrors k).tangent 1 = (C.mirrors k).endPoint := by
          apply Prod.ext <;> (dsimp [advance, Mirror.tangent]; ring)
        exact Set.disjoint_left.mp (C.hdisj i k (Ne.symm hki))
          ⟨u / C.len (.mirror i, w), hs0, hs1, rfl⟩ ⟨1, zero_le_one, le_rfl, by rw [hend]; exact hk.symm⟩
    | vert =>
      have hv := (hbox.2.2.2.1 rfl).2; rw [← hk] at hv
      have h1 := hmb.2.2.1; change |(C.mirrors k).endPoint.1| < C.R at h1
      rw [hv] at h1; split_ifs at h1 <;> simp [abs_neg, abs_of_pos hR] at h1
    | horiz =>
      have hh := (hbox.2.2.2.2.1 rfl).2; rw [← hk] at hh
      have h2 := hmb.2.2.2; change |(C.mirrors k).endPoint.2| < C.R at h2
      rw [hh] at h2; split_ifs at h2 <;> simp [abs_neg, abs_of_pos hR] at h2

lemma inPt_open_not_in_Psing {idx : C.Idx} {v : ℝ} (hv0 : 0 < v) (hvL : v < C.len idx) :
    C.inPt idx v ∉ Psing C.R C.mirrors := by
  classical
  rcases idx with ⟨β, w'⟩
  set w := C.nextDir β w'
  have hw'_eq : w' = C.nextDir β w := (C.nextDir_involutive β w').symm
  have hvL' : v < C.len (β, C.nextDir β w) := hw'_eq ▸ hvL
  have hbox := C.inPt_in_box_open hv0 hvL'
  have hq_eq : C.inPt (β, C.nextDir β w) v = C.inPt (β, w') v := by rw [← hw'_eq]
  rw [hq_eq] at hbox
  have hR := C.R_pos
  intro hmem
  dsimp [Psing] at hmem
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
    Finset.mem_univ, true_and] at hmem
  rcases hmem with ((hc | ⟨k, hk⟩) | ⟨k, hk⟩)
  · have hcorner : |((C.inPt (β, w') v).1)| = C.R ∧ |((C.inPt (β, w') v).2)| = C.R := by
      rcases hc with h | h | h | h <;> rw [h] <;> simp [abs_neg, abs_of_pos hR]
    cases β with
    | mirror i => have := (hbox.2.2.2.2.2 i rfl).1; linarith [hcorner.1]
    | vert => have := (hbox.2.2.2.1 rfl).1; linarith [hcorner.2]
    | horiz => have := (hbox.2.2.2.2.1 rfl).1; linarith [hcorner.1]
  · have hmb := mirror_endpoints_in_box C.mirrors C.source k
    cases β with
    | mirror i =>
      by_cases hki : k = i
      · subst hki
        have hpos : 0 < v / C.len (.mirror k, w') := div_pos hv0 (C.len_pos _)
        have h0 : advance (C.mirrors k).startPoint (C.mirrors k).tangent (v / C.len (.mirror k, w')) =
            (C.mirrors k).startPoint := hk.symm
        have hx := congrArg Prod.fst h0; have hy := congrArg Prod.snd h0
        dsimp [advance] at hx hy
        have htx : (C.mirrors k).tangent.1 = 0 := by nlinarith
        have hty : (C.mirrors k).tangent.2 = 0 := by nlinarith
        exact tangent_ne_zero (C.mirrors k) (Prod.ext htx hty)
      · have hs0 : 0 ≤ v / C.len (.mirror i, w') := (div_pos hv0 (C.len_pos _)).le
        have hs1 : v / C.len (.mirror i, w') ≤ 1 := ((div_lt_one (C.len_pos _)).mpr hvL).le
        exact Set.disjoint_left.mp (C.hdisj i k (Ne.symm hki))
          ⟨v / C.len (.mirror i, w'), hs0, hs1, rfl⟩ ⟨0, le_rfl, zero_le_one, by rw [advance_zero]; exact hk.symm⟩
    | vert =>
      have hv := (hbox.2.2.2.1 rfl).2; rw [← hk] at hv
      have h1 := hmb.1; change |(C.mirrors k).startPoint.1| < C.R at h1
      rw [hv] at h1; split_ifs at h1 <;> simp [abs_neg, abs_of_pos hR] at h1
    | horiz =>
      have hh := (hbox.2.2.2.2.1 rfl).2; rw [← hk] at hh
      have h2 := hmb.2.1; change |(C.mirrors k).startPoint.2| < C.R at h2
      rw [hh] at h2; split_ifs at h2 <;> simp [abs_neg, abs_of_pos hR] at h2
  · have hmb := mirror_endpoints_in_box C.mirrors C.source k
    cases β with
    | mirror i =>
      by_cases hki : k = i
      · subst hki
        have hlt1 : v / C.len (.mirror k, w') < 1 := (div_lt_one (C.len_pos _)).mpr hvL
        have h1 : advance (C.mirrors k).startPoint (C.mirrors k).tangent (v / C.len (.mirror k, w')) =
            advance (C.mirrors k).startPoint (C.mirrors k).tangent 1 := by
          change C.inPt (.mirror k, w') v = _
          rw [← hk]; apply Prod.ext <;> (dsimp [advance, Mirror.tangent]; ring)
        have hx := congrArg Prod.fst h1; have hy := congrArg Prod.snd h1
        dsimp [advance] at hx hy
        have htx : (C.mirrors k).tangent.1 = 0 := by nlinarith
        have hty : (C.mirrors k).tangent.2 = 0 := by nlinarith
        exact tangent_ne_zero (C.mirrors k) (Prod.ext htx hty)
      · have hs0 : 0 ≤ v / C.len (.mirror i, w') := (div_pos hv0 (C.len_pos _)).le
        have hs1 : v / C.len (.mirror i, w') ≤ 1 := ((div_lt_one (C.len_pos _)).mpr hvL).le
        have hend : advance (C.mirrors k).startPoint (C.mirrors k).tangent 1 = (C.mirrors k).endPoint := by
          apply Prod.ext <;> (dsimp [advance, Mirror.tangent]; ring)
        exact Set.disjoint_left.mp (C.hdisj i k (Ne.symm hki))
          ⟨v / C.len (.mirror i, w'), hs0, hs1, rfl⟩ ⟨1, zero_le_one, le_rfl, by rw [hend]; exact hk.symm⟩
    | vert =>
      have hv := (hbox.2.2.2.1 rfl).2; rw [← hk] at hv
      have h1 := hmb.2.2.1; change |(C.mirrors k).endPoint.1| < C.R at h1
      rw [hv] at h1; split_ifs at h1 <;> simp [abs_neg, abs_of_pos hR] at h1
    | horiz =>
      have hh := (hbox.2.2.2.2.1 rfl).2; rw [← hk] at hh
      have h2 := hmb.2.2.2; change |(C.mirrors k).endPoint.2| < C.R at h2
      rw [hh] at h2; split_ifs at h2 <;> simp [abs_neg, abs_of_pos hR] at h2

-- Symmetry between u ∉ Fm and v ∉ Fp across a first hit
lemma fwd_hit_properties {idx : C.Idx} {u : ℝ} {β : Wall C.n}
    (hu0 : 0 < u) (huL : u < C.len idx) (hnu : u ∉ C.Fm idx)
    (hf : C.firstFwd (C.outPt idx u) idx.2 β) :
    let idx' := (β, C.nextDir β idx.2)
    let v := rParam ⟨C.outPt idx u, idx.2.1⟩ (C.segIn β idx.2.1) * C.len idx'
    0 < v ∧ v < C.len idx' ∧ v ∉ C.Fp idx' ∧
    C.firstBwd (C.inPt idx' v) idx.2 idx.1 ∧
    C.Tinv (idx', v) = (idx, u) := by
  rcases idx with ⟨α, w⟩
  set idx' := (β, C.nextDir β w)
  set t := rTime ⟨C.outPt (α, w) u, w.1⟩ (C.segIn β w.1)
  set s := rParam ⟨C.outPt (α, w) u, w.1⟩ (C.segIn β w.1)
  set v := s * C.len idx'
  have hL' := C.len_pos idx'
  have hv0 : 0 < v := mul_pos hf.1.2.2.1 hL'
  have hvL : v < C.len idx' := mul_lt_of_lt_one_left hL' hf.1.2.2.2
  have heq : advance (C.outPt (α, w) u) w.1 t = C.inPt idx' v := by
    rw [intersection_at_time hf.1.1]
    dsimp [inPt, idx', v]
    rw [C.nextDir_involutive, mul_div_cancel_right₀ _ (ne_of_gt hL')]
  have hbwd : C.firstBwd (C.inPt idx' v) w α :=
    (C.firstFwd_iff_firstBwd hu0 huL hv0 hvL hf.1.2.1 heq).mp hf
  have hnv : v ∉ C.Fp idx' := by
    rw [C.mem_Fp_iff]
    rintro (h0 | hL | ⟨_, _, e, he, t', ht'pos, hpt', hmin'⟩)
    · linarith
    · linarith
    · have hle : t' ≤ rTime ⟨C.inPt idx' v, negPt (C.nextDir β (C.nextDir β w)).1⟩ (C.segOut α (C.nextDir β (C.nextDir β w)).1) :=
        hmin' α (by rw [C.nextDir_involutive]; exact hbwd.1)
      rw [C.nextDir_involutive] at hle hpt'
      have ht_eq : t = rTime ⟨C.inPt idx' v, negPt w.1⟩ (C.segOut α w.1) := by
        have hc : cross (negPt w.1) (C.segOut α w.1).tangent ≠ 0 := by
          rw [cross_negPt_left]; exact neg_ne_zero.mpr (C.cross_segOut_ne_zero α w)
        exact (solve_intersection (r := ⟨C.inPt idx' v, negPt w.1⟩) (m := C.segOut α w.1)
          (s := u / C.len (α, w)) (by rw [← heq, advance_negPt]; rfl) hc).1
      rw [← ht_eq] at hle
      have hne_t : t' ≠ t := by
        intro heqt; subst heqt
        rw [← heq, advance_negPt] at hpt'
        exact C.outPt_open_not_in_Psing hu0 huL (hpt' ▸ he)
      have hlt : t' < t := lt_of_le_of_ne hle hne_t
      have hpt_fwd : advance (C.outPt (α, w) u) w.1 (t - t') = e := by
        rw [← hpt', ← heq, advance_negPt_sub]
      apply hnu
      rw [C.mem_Fm_iff]
      refine Or.inr (Or.inr ⟨hu0, huL, e, he, t - t', sub_pos.mpr hlt, hpt_fwd, ?_⟩)
      intro γ hγ
      exact le_trans (by linarith) (hf.2 γ hγ)
  have hTinv : C.Tinv (idx', v) = ((α, w), u) := by
    have hbwd' : C.firstBwd (C.inPt idx' v) (C.nextDir idx'.1 idx'.2) α := by
      dsimp [idx']; rw [C.nextDir_involutive]; exact hbwd
    rw [C.Tinv_eq_of_firstBwd hbwd']
    dsimp only [idx']
    rw [C.nextDir_involutive]
    congr 1
    have hc : cross (negPt w.1) (C.segOut α w.1).tangent ≠ 0 := by
      rw [cross_negPt_left]; exact neg_ne_zero.mpr (C.cross_segOut_ne_zero α w)
    have hsol := solve_intersection (r := ⟨C.inPt (β, C.nextDir β w) v, negPt w.1⟩) (m := C.segOut α w.1)
      (s := u / C.len (α, w)) (by rw [← heq, advance_negPt]; rfl) hc
    rw [← hsol.2, div_mul_cancel₀ _ (ne_of_gt (C.len_pos (α, w)))]
  exact ⟨hv0, hvL, hnv, hbwd, hTinv⟩

lemma bwd_hit_properties {idx : C.Idx} {v : ℝ} {α : Wall C.n}
    (hv0 : 0 < v) (hvL : v < C.len idx) (hnv : v ∉ C.Fp idx)
    (hb : C.firstBwd (C.inPt idx v) (C.nextDir idx.1 idx.2) α) :
    let w := C.nextDir idx.1 idx.2
    let idx' := (α, w)
    let u := rParam ⟨C.inPt idx v, negPt w.1⟩ (C.segOut α w.1) * C.len idx'
    0 < u ∧ u < C.len idx' ∧ u ∉ C.Fm idx' ∧
    C.firstFwd (C.outPt idx' u) w idx.1 ∧
    C.T (idx', u) = (idx, v) := by
  rcases idx with ⟨β, w'⟩
  set w := C.nextDir β w'
  have hw'_eq : w' = C.nextDir β w := (C.nextDir_involutive β w').symm
  set idx' := (α, w)
  set t := rTime ⟨C.inPt (β, w') v, negPt w.1⟩ (C.segOut α w.1)
  set s := rParam ⟨C.inPt (β, w') v, negPt w.1⟩ (C.segOut α w.1)
  set u := s * C.len idx'
  have hL' := C.len_pos idx'
  have hu0 : 0 < u := mul_pos hb.1.2.2.1 hL'
  have huL : u < C.len idx' := mul_lt_of_lt_one_left hL' hb.1.2.2.2
  have heq_rev : advance (C.inPt (β, w') v) (negPt w.1) t = C.outPt idx' u := by
    rw [intersection_at_time hb.1.1]
    dsimp [outPt, idx', u]
    rw [mul_div_cancel_right₀ _ (ne_of_gt hL')]
  have heq : advance (C.outPt idx' u) w.1 t = C.inPt (β, C.nextDir β w) v := by
    rw [← hw'_eq, ← heq_rev]
    apply Prod.ext <;> (dsimp [advance, negPt]; ring)
  have hvL' : v < C.len (β, C.nextDir β w) := hw'_eq ▸ hvL
  have hb' : C.firstBwd (C.inPt (β, C.nextDir β w) v) w α := by rw [← hw'_eq]; exact hb
  have hfwd : C.firstFwd (C.outPt idx' u) w β :=
    (C.firstFwd_iff_firstBwd hu0 huL hv0 hvL' hb.1.2.1 heq).mpr hb'
  have hnu : u ∉ C.Fm idx' := by
    rw [C.mem_Fm_iff]
    rintro (h0 | hL | ⟨_, _, e, he, t', ht'pos, hpt', hmin'⟩)
    · linarith
    · linarith
    · have hle : t' ≤ rTime ⟨C.outPt idx' u, w.1⟩ (C.segIn β w.1) := hmin' β hfwd.1
      have ht_eq : t = rTime ⟨C.outPt idx' u, w.1⟩ (C.segIn β w.1) := by
        have hc := C.cross_segIn_ne_zero β w
        exact (solve_intersection (r := ⟨C.outPt idx' u, w.1⟩) (m := C.segIn β w.1)
          (by simpa [inPt, C.nextDir_involutive] using heq) hc).1
      rw [← ht_eq] at hle
      have hne_t : t' ≠ t := by
        intro heqt; subst heqt
        rw [heq, ← hw'_eq] at hpt'
        exact C.inPt_open_not_in_Psing hv0 hvL (hpt' ▸ he)
      have hlt : t' < t := lt_of_le_of_ne hle hne_t
      have hpt_bwd : advance (C.inPt (β, w') v) (negPt w.1) (t - t') = e := by
        rw [← hpt', ← heq_rev]
        apply Prod.ext <;> (dsimp [advance, negPt]; ring)
      apply hnv
      rw [C.mem_Fp_iff]
      refine Or.inr (Or.inr ⟨hv0, hvL, e, he, t - t', sub_pos.mpr hlt, hpt_bwd, ?_⟩)
      intro γ hγ
      exact le_trans (by linarith) (hb.2 γ hγ)
  have hT : C.T (idx', u) = ((β, w'), v) := by
    rw [C.T_eq_of_firstFwd hfwd]
    dsimp only [idx']
    rw [← hw'_eq]
    congr 1
    have hc := C.cross_segIn_ne_zero β w
    have hsol := solve_intersection (r := ⟨C.outPt (α, w) u, w.1⟩) (m := C.segIn β w.1)
      (by simpa [inPt, C.nextDir_involutive] using heq) hc
    rw [← hsol.2, hw'_eq, div_mul_cancel₀ _ (ne_of_gt (C.len_pos (β, C.nextDir β w)))]
  exact ⟨hu0, huL, hnu, hfwd, hT⟩

-- Continuity of rTime and rParam along outPt / inPt
lemma continuous_rTime_outPt (idx : C.Idx) (γ : Wall C.n) :
    Continuous (fun u : ℝ ↦ rTime ⟨C.outPt idx u, idx.2.1⟩ (C.segIn γ idx.2.1)) := by
  dsimp [rTime, cross, displacement, outPt, advance]
  fun_prop

lemma continuous_rParam_outPt (idx : C.Idx) (γ : Wall C.n) :
    Continuous (fun u : ℝ ↦ rParam ⟨C.outPt idx u, idx.2.1⟩ (C.segIn γ idx.2.1)) := by
  dsimp [rParam, cross, displacement, outPt, advance]
  fun_prop

lemma continuous_rTime_inPt (idx : C.Idx) (γ : Wall C.n) :
    Continuous (fun v : ℝ ↦ rTime ⟨C.inPt idx v, negPt (C.nextDir idx.1 idx.2).1⟩
      (C.segOut γ (C.nextDir idx.1 idx.2).1)) := by
  dsimp [rTime, cross, displacement, inPt, advance]
  fun_prop

lemma continuous_rParam_inPt (idx : C.Idx) (γ : Wall C.n) :
    Continuous (fun v : ℝ ↦ rParam ⟨C.inPt idx v, negPt (C.nextDir idx.1 idx.2).1⟩
      (C.segOut γ (C.nextDir idx.1 idx.2).1)) := by
  dsimp [rParam, cross, displacement, inPt, advance]
  fun_prop

-- Constant firstFwd on any open gap disjoint from Fm
lemma firstFwd_const_on_gap {idx : C.Idx} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ C.len idx)
    (hdisj : ∀ u ∈ Set.Ioo a b, u ∉ C.Fm idx) :
    ∃ β : Wall C.n, ∀ u ∈ Set.Ioo a b, C.firstFwd (C.outPt idx u) idx.2 β := by
  rcases idx with ⟨α, w⟩
  have hopen : ∀ β : Wall C.n, IsOpen {u : ℝ | u ∈ Set.Ioo a b ∧ C.firstFwd (C.outPt (α, w) u) w β} := by
    intro β
    rw [isOpen_iff_forall_mem_open]
    intro u ⟨huI, hfu⟩
    have hu0 : 0 < u := lt_of_le_of_lt ha huI.1
    have huL : u < C.len (α, w) := lt_of_lt_of_le huI.2 hb
    have hnu : u ∉ C.Fm (α, w) := hdisj u huI
    let t_of (γ : Wall C.n) (x : ℝ) := rTime ⟨C.outPt (α, w) x, w.1⟩ (C.segIn γ w.1)
    let s_of (γ : Wall C.n) (x : ℝ) := rParam ⟨C.outPt (α, w) x, w.1⟩ (C.segIn γ w.1)
    -- Open neighborhood U_β where hitsFwd _ w β holds
    let Uβ := {x : ℝ | 0 < t_of β x} ∩ {x : ℝ | 0 < s_of β x} ∩ {x : ℝ | s_of β x < 1}
    have hUβ_open : IsOpen Uβ :=
      ((isOpen_lt continuous_const (C.continuous_rTime_outPt (α, w) β)).inter
        (isOpen_lt continuous_const (C.continuous_rParam_outPt (α, w) β))).inter
        (isOpen_lt (C.continuous_rParam_outPt (α, w) β) continuous_const)
    have hu_Uβ : u ∈ Uβ := ⟨⟨hfu.1.2.1, hfu.1.2.2.1⟩, hfu.1.2.2.2⟩
    -- For each γ : Wall C.n, an open neighborhood U_γ of u where hitsFwd γ → t_β ≤ t_γ
    have hUγ : ∀ γ : Wall C.n, ∃ U : Set ℝ, IsOpen U ∧ u ∈ U ∧
        ∀ x ∈ U, C.hitsFwd (C.outPt (α, w) x) w γ → t_of β x ≤ t_of γ x := by
      intro γ
      by_cases hγβ : γ = β
      · subst hγβ; exact ⟨Set.univ, isOpen_univ, trivial, fun _ _ _ ↦ le_rfl⟩
      · by_cases h1 : t_of β u < t_of γ u
        · exact ⟨{x : ℝ | t_of β x < t_of γ x},
            isOpen_lt (C.continuous_rTime_outPt (α, w) β) (C.continuous_rTime_outPt (α, w) γ),
            h1, fun x hx _ ↦ hx.le⟩
        · by_cases h2 : t_of γ u < 0
          · exact ⟨{x : ℝ | t_of γ x < 0},
              isOpen_lt (C.continuous_rTime_outPt (α, w) γ) continuous_const,
              h2, fun x hx hhit ↦ absurd hhit.2.1 (not_lt.mpr hx.le)⟩
          · by_cases h3 : s_of γ u < 0
            · exact ⟨{x : ℝ | s_of γ x < 0},
                isOpen_lt (C.continuous_rParam_outPt (α, w) γ) continuous_const,
                h3, fun x hx hhit ↦ absurd hhit.2.2.1 (not_lt.mpr hx.le)⟩
            · by_cases h4 : 1 < s_of γ u
              · exact ⟨{x : ℝ | 1 < s_of γ x},
                  isOpen_lt continuous_const (C.continuous_rParam_outPt (α, w) γ),
                  h4, fun x hx hhit ↦ absurd hhit.2.2.2 (not_lt.mpr hx.le)⟩
              · -- Remaining case: 0 ≤ t_γ u ≤ t_β u and 0 ≤ s_γ u ≤ 1
                push Not at h1 h2 h3 h4
                rcases eq_or_lt_of_le h2 with ht0 | htpos
                · -- t_γ u = 0: outPt (α, w) u lies on closed segment segIn γ w
                  have hpt0 : C.outPt (α, w) u =
                      advance (C.segIn γ w.1).startPoint (C.segIn γ w.1).tangent (s_of γ u) := by
                    have := intersection_at_time (r := ⟨C.outPt (α, w) u, w.1⟩) (m := C.segIn γ w.1)
                      (C.cross_segIn_ne_zero γ w)
                    change advance (C.outPt (α, w) u) w.1 (t_of γ u) = _ at this
                    rw [← ht0, advance_zero] at this
                    exact this
                  by_cases hsame : α = γ
                  · subst hsame
                    cases α with
                    | mirror i =>
                      -- t_γ x = 0 identically for ALL x!
                      refine ⟨Set.univ, isOpen_univ, trivial, fun x _ hhit ↦ ?_⟩
                      exfalso
                      have htx : t_of (.mirror i) x = 0 := by
                        dsimp [t_of, rTime, outPt, segOut, segIn, cross, displacement, advance]
                        have hnum : ((C.mirrors i).startPoint.1 - ((C.mirrors i).startPoint.1 +
                            x / C.len (.mirror i, w) * (C.mirrors i).tangent.1)) * (C.mirrors i).tangent.2 -
                            ((C.mirrors i).startPoint.2 - ((C.mirrors i).startPoint.2 +
                            x / C.len (.mirror i, w) * (C.mirrors i).tangent.2)) * (C.mirrors i).tangent.1 = 0 := by ring
                        rw [hnum, zero_div]
                      exact (ne_of_gt hhit.2.1) htx
                    | vert =>
                      exfalso
                      have hbx := (C.outPt_in_box_open hu0 huL).2.2.2.1 rfl
                      have hptx := congrArg Prod.fst hpt0
                      dsimp [segIn, advance, Mirror.tangent] at hptx
                      rw [hbx.2] at hptx
                      have hR := C.R_pos
                      split_ifs at hptx <;> linarith
                    | horiz =>
                      exfalso
                      have hby := (C.outPt_in_box_open hu0 huL).2.2.2.2.1 rfl
                      have hpty := congrArg Prod.snd hpt0
                      dsimp [segIn, advance, Mirror.tangent] at hpty
                      rw [hby.2] at hpty
                      have hR := C.R_pos
                      split_ifs at hpty <;> linarith
                  · -- α ≠ γ and outPt (α, w) u ∈ closedSeg (segIn γ w): impossible!
                    exfalso
                    have hbox := C.outPt_in_box_open hu0 huL
                    have hR := C.R_pos
                    cases α with
                    | mirror i =>
                      cases γ with
                      | mirror j =>
                        have hij : i ≠ j := fun h ↦ hsame (congrArg Wall.mirror h)
                        exact Set.disjoint_left.mp (C.hdisj i j hij)
                          ⟨u / C.len (.mirror i, w), (div_pos hu0 (C.len_pos _)).le, ((div_lt_one (C.len_pos _)).mpr huL).le, rfl⟩
                          ⟨s_of (.mirror j) u, h3, h4, hpt0⟩
                      | vert =>
                        have hm := (hbox.2.2.2.2.2 i rfl).1
                        have hptx := congrArg Prod.fst hpt0
                        dsimp [segIn, advance, Mirror.tangent] at hptx
                        have : (C.outPt (.mirror i, w) u).1 = if 0 < w.1.1 then C.R else -C.R := by linarith
                        rw [this] at hm; split_ifs at hm <;> simp [abs_neg, abs_of_pos hR] at hm
                      | horiz =>
                        have hm := (hbox.2.2.2.2.2 i rfl).2
                        have hpty := congrArg Prod.snd hpt0
                        dsimp [segIn, advance, Mirror.tangent] at hpty
                        have : (C.outPt (.mirror i, w) u).2 = if 0 < w.1.2 then C.R else -C.R := by linarith
                        rw [this] at hm; split_ifs at hm <;> simp [abs_neg, abs_of_pos hR] at hm
                    | vert =>
                      cases γ with
                      | mirror j =>
                        have hseg := mirror_seg_in_box C.mirrors C.source j h3 h4
                        have hv := (hbox.2.2.2.1 rfl).2
                        have h1' := hseg.1; change |(advance (C.mirrors j).startPoint (C.mirrors j).tangent (s_of (.mirror j) u)).1| < C.R at h1'
                        change C.outPt (.vert, w) u = advance (C.mirrors j).startPoint (C.mirrors j).tangent (s_of (.mirror j) u) at hpt0; rw [← hpt0, hv] at h1'; split_ifs at h1' <;> simp [abs_neg, abs_of_pos hR] at h1'
                      | vert => exact hsame rfl
                      | horiz =>
                        have hv := (hbox.2.2.2.1 rfl).1
                        have hpty := congrArg Prod.snd hpt0
                        dsimp [segIn, advance, Mirror.tangent] at hpty
                        have : (C.outPt (.vert, w) u).2 = if 0 < w.1.2 then C.R else -C.R := by linarith
                        rw [this] at hv; split_ifs at hv <;> simp [abs_neg, abs_of_pos hR] at hv
                    | horiz =>
                      cases γ with
                      | mirror j =>
                        have hseg := mirror_seg_in_box C.mirrors C.source j h3 h4
                        have hh := (hbox.2.2.2.2.1 rfl).2
                        have h2' := hseg.2; change |(advance (C.mirrors j).startPoint (C.mirrors j).tangent (s_of (.mirror j) u)).2| < C.R at h2'
                        change C.outPt (.horiz, w) u = advance (C.mirrors j).startPoint (C.mirrors j).tangent (s_of (.mirror j) u) at hpt0; rw [← hpt0, hh] at h2'; split_ifs at h2' <;> simp [abs_neg, abs_of_pos hR] at h2'
                      | vert =>
                        have hh := (hbox.2.2.2.2.1 rfl).1
                        have hptx := congrArg Prod.fst hpt0
                        dsimp [segIn, advance, Mirror.tangent] at hptx
                        have : (C.outPt (.horiz, w) u).1 = if 0 < w.1.1 then C.R else -C.R := by linarith
                        rw [this] at hh; split_ifs at hh <;> simp [abs_neg, abs_of_pos hR] at hh
                      | horiz => exact hsame rfl
                · -- 0 < t_γ u ≤ t_β u and 0 ≤ s_γ u ≤ 1: impossible!
                  exfalso
                  rcases eq_or_lt_of_le h3 with hs0 | hs0pos
                  · -- s_γ u = 0: hits startPoint ∈ Psing at t_γ u ≤ t_β u!
                    apply hnu; rw [C.mem_Fm_iff]
                    refine Or.inr (Or.inr ⟨hu0, huL, (C.segIn γ w.1).startPoint,
                      (C.segIn_endpoints_in_Psing γ w).1, t_of γ u, htpos, ?_, ?_⟩)
                    · have := intersection_at_time (r := ⟨C.outPt (α, w) u, w.1⟩) (m := C.segIn γ w.1)
                        (C.cross_segIn_ne_zero γ w)
                      change advance (C.outPt (α, w) u) w.1 (t_of γ u) =
                        advance (C.segIn γ w.1).startPoint (C.segIn γ w.1).tangent (s_of γ u) at this
                      rw [this, ← hs0, advance_zero]
                    · intro η hη; exact le_trans h1 (hfu.2 η hη)
                  · rcases eq_or_lt_of_le h4 with hs1 | hs1lt
                    · -- s_γ u = 1: hits endPoint ∈ Psing at t_γ u ≤ t_β u!
                      apply hnu; rw [C.mem_Fm_iff]
                      refine Or.inr (Or.inr ⟨hu0, huL, (C.segIn γ w.1).endPoint,
                        (C.segIn_endpoints_in_Psing γ w).2, t_of γ u, htpos, ?_, ?_⟩)
                      · have := intersection_at_time (r := ⟨C.outPt (α, w) u, w.1⟩) (m := C.segIn γ w.1)
                          (C.cross_segIn_ne_zero γ w)
                        change advance (C.outPt (α, w) u) w.1 (t_of γ u) =
                          advance (C.segIn γ w.1).startPoint (C.segIn γ w.1).tangent (s_of γ u) at this
                        rw [this, hs1]
                        apply Prod.ext <;> (dsimp [advance, Mirror.tangent]; ring)
                      · intro η hη; exact le_trans h1 (hfu.2 η hη)
                    · -- 0 < s_γ u < 1: hits γ strictly, so t_β u ≤ t_γ u, hence t_γ u = t_β u, impossible by disjointness!
                      have hhitγ : C.hitsFwd (C.outPt (α, w) u) w γ :=
                        ⟨C.cross_segIn_ne_zero γ w, htpos, hs0pos, hs1lt⟩
                      have hteq : t_of β u = t_of γ u := le_antisymm (hfu.2 γ hhitγ) h1
                      have heq : advance (C.segIn β w.1).startPoint (C.segIn β w.1).tangent (s_of β u) =
                          advance (C.segIn γ w.1).startPoint (C.segIn γ w.1).tangent (s_of γ u) := by
                        rw [← intersection_at_time hfu.1.1, ← intersection_at_time hhitγ.1]
                        exact congrArg (advance (C.outPt (α, w) u) w.1) hteq
                      exact C.segIn_open_disjoint (Ne.symm hγβ) ⟨hfu.1.2.2.1, hfu.1.2.2.2⟩ ⟨hs0pos, hs1lt⟩ heq
    choose U hU_open hU_mem hU_le using hUγ
    let V := Set.Ioo a b ∩ Uβ ∩ ⋂ γ : Wall C.n, U γ
    refine ⟨V, ?_, ?_, ⟨⟨huI, hu_Uβ⟩, Set.mem_iInter.mpr hU_mem⟩⟩
    · intro x hx
      refine ⟨hx.1.1, ⟨C.cross_segIn_ne_zero β w, hx.1.2.1.1, hx.1.2.1.2, hx.1.2.2⟩,
        fun γ hγ ↦ hU_le γ x (Set.mem_iInter.mp hx.2 γ) hγ⟩
    · exact (isOpen_Ioo.inter hUβ_open).inter (isOpen_iInter_of_finite hU_open)
  -- Now apply connectedness of Ioo a b
  have hmid : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  obtain ⟨β₀, hβ₀⟩ := C.exists_firstFwd_of_not_Fm (lt_of_le_of_lt ha hmid.1)
    (lt_of_lt_of_le hmid.2 hb) (hdisj _ hmid)
  refine ⟨β₀, ?_⟩
  let U := {u : ℝ | u ∈ Set.Ioo a b ∧ C.firstFwd (C.outPt (α, w) u) w β₀}
  let V := ⋃ (γ : Wall C.n) (_ : γ ≠ β₀), {u : ℝ | u ∈ Set.Ioo a b ∧ C.firstFwd (C.outPt (α, w) u) w γ}
  have hU_open : IsOpen U := hopen β₀
  have hV_open : IsOpen V := isOpen_iUnion fun γ ↦ isOpen_iUnion fun _ ↦ hopen γ
  have hcover : Set.Ioo a b ⊆ U ∪ V := by
    intro u hu
    obtain ⟨γ, hγ⟩ := C.exists_firstFwd_of_not_Fm (lt_of_le_of_lt ha hu.1)
      (lt_of_lt_of_le hu.2 hb) (hdisj u hu)
    by_cases h : γ = β₀
    · exact Or.inl ⟨hu, h ▸ hγ⟩
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨γ, h, hu, hγ⟩)
  have hdisjUV : Disjoint U V := by
    rw [Set.disjoint_left]
    intro u huU huV
    obtain ⟨γ, hγne, _, hγ⟩ := Set.mem_iUnion₂.mp huV
    exact hγne (C.firstFwd_unique hγ huU.2)
  intro u hu
  by_contra hnot
  have huV : u ∈ V := (hcover hu).resolve_left fun h ↦ hnot h.2
  have hconn := isPreconnected_Ioo (a := a) (b := b) U V hU_open hV_open hcover
    ⟨(a + b) / 2, hmid, hmid, hβ₀⟩ ⟨u, hu, huV⟩
  obtain ⟨x, _, hxU, hxV⟩ := hconn
  exact Set.disjoint_left.mp hdisjUV hxU hxV

-- Constant firstBwd on any open gap disjoint from Fp
lemma firstBwd_const_on_gap {idx : C.Idx} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ C.len idx)
    (hdisj : ∀ v ∈ Set.Ioo a b, v ∉ C.Fp idx) :
    ∃ α : Wall C.n, ∀ v ∈ Set.Ioo a b, C.firstBwd (C.inPt idx v) (C.nextDir idx.1 idx.2) α := by
  rcases idx with ⟨β, w'⟩
  set w := C.nextDir β w'
  have hw'_eq : w' = C.nextDir β w := (C.nextDir_involutive β w').symm
  have hopen : ∀ α : Wall C.n, IsOpen {v : ℝ | v ∈ Set.Ioo a b ∧ C.firstBwd (C.inPt (β, w') v) w α} := by
    intro α
    rw [isOpen_iff_forall_mem_open]
    intro v ⟨hvI, hfv⟩
    have hv0 : 0 < v := lt_of_le_of_lt ha hvI.1
    have hvL : v < C.len (β, w') := lt_of_lt_of_le hvI.2 hb
    have hnv : v ∉ C.Fp (β, w') := hdisj v hvI
    let t_of (γ : Wall C.n) (x : ℝ) := rTime ⟨C.inPt (β, w') x, negPt w.1⟩ (C.segOut γ w.1)
    let s_of (γ : Wall C.n) (x : ℝ) := rParam ⟨C.inPt (β, w') x, negPt w.1⟩ (C.segOut γ w.1)
    let Uα := {x : ℝ | 0 < t_of α x} ∩ {x : ℝ | 0 < s_of α x} ∩ {x : ℝ | s_of α x < 1}
    have hUα_open : IsOpen Uα :=
      ((isOpen_lt continuous_const (C.continuous_rTime_inPt (β, w') α)).inter
        (isOpen_lt continuous_const (C.continuous_rParam_inPt (β, w') α))).inter
        (isOpen_lt (C.continuous_rParam_inPt (β, w') α) continuous_const)
    have hv_Uα : v ∈ Uα := ⟨⟨hfv.1.2.1, hfv.1.2.2.1⟩, hfv.1.2.2.2⟩
    have hUγ : ∀ γ : Wall C.n, ∃ U : Set ℝ, IsOpen U ∧ v ∈ U ∧
        ∀ x ∈ U, C.hitsBwd (C.inPt (β, w') x) w γ → t_of α x ≤ t_of γ x := by
      intro γ
      by_cases hγα : γ = α
      · subst hγα; exact ⟨Set.univ, isOpen_univ, trivial, fun _ _ _ ↦ le_rfl⟩
      · by_cases h1 : t_of α v < t_of γ v
        · exact ⟨{x : ℝ | t_of α x < t_of γ x},
            isOpen_lt (C.continuous_rTime_inPt (β, w') α) (C.continuous_rTime_inPt (β, w') γ),
            h1, fun x hx _ ↦ hx.le⟩
        · by_cases h2 : t_of γ v < 0
          · exact ⟨{x : ℝ | t_of γ x < 0},
              isOpen_lt (C.continuous_rTime_inPt (β, w') γ) continuous_const,
              h2, fun x hx hhit ↦ absurd hhit.2.1 (not_lt.mpr hx.le)⟩
          · by_cases h3 : s_of γ v < 0
            · exact ⟨{x : ℝ | s_of γ x < 0},
                isOpen_lt (C.continuous_rParam_inPt (β, w') γ) continuous_const,
                h3, fun x hx hhit ↦ absurd hhit.2.2.1 (not_lt.mpr hx.le)⟩
            · by_cases h4 : 1 < s_of γ v
              · exact ⟨{x : ℝ | 1 < s_of γ x},
                  isOpen_lt continuous_const (C.continuous_rParam_inPt (β, w') γ),
                  h4, fun x hx hhit ↦ absurd hhit.2.2.2 (not_lt.mpr hx.le)⟩
              · push Not at h1 h2 h3 h4
                have hcγ : cross (negPt w.1) (C.segOut γ w.1).tangent ≠ 0 := by
                  rw [cross_negPt_left]; exact neg_ne_zero.mpr (C.cross_segOut_ne_zero γ w)
                rcases eq_or_lt_of_le h2 with ht0 | htpos
                · have hpt0 : C.inPt (β, w') v =
                      advance (C.segOut γ w.1).startPoint (C.segOut γ w.1).tangent (s_of γ v) := by
                    have := intersection_at_time (r := ⟨C.inPt (β, w') v, negPt w.1⟩) (m := C.segOut γ w.1) hcγ
                    change advance (C.inPt (β, w') v) (negPt w.1) (t_of γ v) = _ at this
                    rw [← ht0, advance_zero] at this
                    exact this
                  have hbox := C.inPt_in_box_open (β := β) (w := w) hv0 (hw'_eq ▸ hvL)
                  have hq_eq : C.inPt (β, C.nextDir β w) v = C.inPt (β, w') v := by rw [← hw'_eq]
                  rw [hq_eq] at hbox
                  have hR := C.R_pos
                  by_cases hsame : β = γ
                  · subst hsame
                    cases β with
                    | mirror i =>
                      refine ⟨Set.univ, isOpen_univ, trivial, fun x _ hhit ↦ ?_⟩
                      exfalso
                      have htx : t_of (.mirror i) x = 0 := by
                        dsimp [t_of, rTime, inPt, segOut, segIn, cross, displacement, advance]
                        have hnum : ((C.mirrors i).startPoint.1 - ((C.mirrors i).startPoint.1 +
                            x / C.len (.mirror i, w') * (C.mirrors i).tangent.1)) * (C.mirrors i).tangent.2 -
                            ((C.mirrors i).startPoint.2 - ((C.mirrors i).startPoint.2 +
                            x / C.len (.mirror i, w') * (C.mirrors i).tangent.2)) * (C.mirrors i).tangent.1 = 0 := by ring
                        rw [hnum, zero_div]
                      exact (ne_of_gt hhit.2.1) htx
                    | vert =>
                      exfalso
                      have hbx := (hbox.2.2.2.1 rfl).2
                      have hptx := congrArg Prod.fst hpt0
                      dsimp [segOut, advance, Mirror.tangent] at hptx
                      rw [hbx] at hptx; split_ifs at hptx <;> linarith
                    | horiz =>
                      exfalso
                      have hby := (hbox.2.2.2.2.1 rfl).2
                      have hpty := congrArg Prod.snd hpt0
                      dsimp [segOut, advance, Mirror.tangent] at hpty
                      rw [hby] at hpty; split_ifs at hpty <;> linarith
                  · exfalso
                    cases β with
                    | mirror i =>
                      cases γ with
                      | mirror j =>
                        have hij : i ≠ j := fun h ↦ hsame (congrArg Wall.mirror h)
                        exact Set.disjoint_left.mp (C.hdisj i j hij)
                          ⟨v / C.len (.mirror i, w'), (div_pos hv0 (C.len_pos _)).le, ((div_lt_one (C.len_pos _)).mpr hvL).le, rfl⟩
                          ⟨s_of (.mirror j) v, h3, h4, hpt0⟩
                      | vert =>
                        have hm := (hbox.2.2.2.2.2 i rfl).1
                        have hptx := congrArg Prod.fst hpt0
                        dsimp [segOut, advance, Mirror.tangent] at hptx
                        have : (C.inPt (.mirror i, w') v).1 = if 0 < w.1.1 then -C.R else C.R := by linarith
                        rw [this] at hm; split_ifs at hm <;> simp [abs_neg, abs_of_pos hR] at hm
                      | horiz =>
                        have hm := (hbox.2.2.2.2.2 i rfl).2
                        have hpty := congrArg Prod.snd hpt0
                        dsimp [segOut, advance, Mirror.tangent] at hpty
                        have : (C.inPt (.mirror i, w') v).2 = if 0 < w.1.2 then -C.R else C.R := by linarith
                        rw [this] at hm; split_ifs at hm <;> simp [abs_neg, abs_of_pos hR] at hm
                    | vert =>
                      cases γ with
                      | mirror j =>
                        have hseg := mirror_seg_in_box C.mirrors C.source j h3 h4
                        have hv := (hbox.2.2.2.1 rfl).2
                        have h1' := hseg.1; change |(advance (C.mirrors j).startPoint (C.mirrors j).tangent (s_of (.mirror j) v)).1| < C.R at h1'
                        change C.inPt (.vert, w') v = advance (C.mirrors j).startPoint (C.mirrors j).tangent (s_of (.mirror j) v) at hpt0; rw [← hpt0, hv] at h1'; split_ifs at h1' <;> simp [abs_neg, abs_of_pos hR] at h1'
                      | vert => exact hsame rfl
                      | horiz =>
                        have hv := (hbox.2.2.2.1 rfl).1
                        have hpty := congrArg Prod.snd hpt0
                        dsimp [segOut, advance, Mirror.tangent] at hpty
                        have : (C.inPt (.vert, w') v).2 = if 0 < w.1.2 then -C.R else C.R := by linarith
                        rw [this] at hv; split_ifs at hv <;> simp [abs_neg, abs_of_pos hR] at hv
                    | horiz =>
                      cases γ with
                      | mirror j =>
                        have hseg := mirror_seg_in_box C.mirrors C.source j h3 h4
                        have hh := (hbox.2.2.2.2.1 rfl).2
                        have h2' := hseg.2; change |(advance (C.mirrors j).startPoint (C.mirrors j).tangent (s_of (.mirror j) v)).2| < C.R at h2'
                        change C.inPt (.horiz, w') v = advance (C.mirrors j).startPoint (C.mirrors j).tangent (s_of (.mirror j) v) at hpt0; rw [← hpt0, hh] at h2'; split_ifs at h2' <;> simp [abs_neg, abs_of_pos hR] at h2'
                      | vert =>
                        have hh := (hbox.2.2.2.2.1 rfl).1
                        have hptx := congrArg Prod.fst hpt0
                        dsimp [segOut, advance, Mirror.tangent] at hptx
                        have : (C.inPt (.horiz, w') v).1 = if 0 < w.1.1 then -C.R else C.R := by linarith
                        rw [this] at hh; split_ifs at hh <;> simp [abs_neg, abs_of_pos hR] at hh
                      | horiz => exact hsame rfl
                · exfalso
                  rcases eq_or_lt_of_le h3 with hs0 | hs0pos
                  · apply hnv; rw [C.mem_Fp_iff]
                    refine Or.inr (Or.inr ⟨hv0, hvL, (C.segOut γ w.1).startPoint,
                      (C.segOut_endpoints_in_Psing γ w).1, t_of γ v, htpos, ?_, ?_⟩)
                    · have := intersection_at_time (r := ⟨C.inPt (β, w') v, negPt w.1⟩) (m := C.segOut γ w.1) hcγ
                      change advance (C.inPt (β, w') v) (negPt w.1) (t_of γ v) =
                        advance (C.segOut γ w.1).startPoint (C.segOut γ w.1).tangent (s_of γ v) at this
                      rw [this, ← hs0, advance_zero]
                    · intro η hη; exact le_trans h1 (hfv.2 η hη)
                  · rcases eq_or_lt_of_le h4 with hs1 | hs1lt
                    · apply hnv; rw [C.mem_Fp_iff]
                      refine Or.inr (Or.inr ⟨hv0, hvL, (C.segOut γ w.1).endPoint,
                        (C.segOut_endpoints_in_Psing γ w).2, t_of γ v, htpos, ?_, ?_⟩)
                      · have := intersection_at_time (r := ⟨C.inPt (β, w') v, negPt w.1⟩) (m := C.segOut γ w.1) hcγ
                        change advance (C.inPt (β, w') v) (negPt w.1) (t_of γ v) =
                          advance (C.segOut γ w.1).startPoint (C.segOut γ w.1).tangent (s_of γ v) at this
                        rw [this, hs1]
                        apply Prod.ext <;> (dsimp [advance, Mirror.tangent]; ring)
                      · intro η hη; exact le_trans h1 (hfv.2 η hη)
                    · have hhitγ : C.hitsBwd (C.inPt (β, w') v) w γ := ⟨hcγ, htpos, hs0pos, hs1lt⟩
                      have hteq : t_of α v = t_of γ v := le_antisymm (hfv.2 γ hhitγ) h1
                      have heq : advance (C.segOut α w.1).startPoint (C.segOut α w.1).tangent (s_of α v) =
                          advance (C.segOut γ w.1).startPoint (C.segOut γ w.1).tangent (s_of γ v) := by
                        rw [← intersection_at_time hfv.1.1, ← intersection_at_time hhitγ.1]
                        exact congrArg (advance (C.inPt (β, w') v) (negPt w.1)) hteq
                      exact C.segOut_open_disjoint (Ne.symm hγα) ⟨hfv.1.2.2.1, hfv.1.2.2.2⟩ ⟨hs0pos, hs1lt⟩ heq
    choose U hU_open hU_mem hU_le using hUγ
    let V := Set.Ioo a b ∩ Uα ∩ ⋂ γ : Wall C.n, U γ
    have hcα : cross (negPt w.1) (C.segOut α w.1).tangent ≠ 0 := by
      rw [cross_negPt_left]; exact neg_ne_zero.mpr (C.cross_segOut_ne_zero α w)
    refine ⟨V, ?_, ?_, ⟨⟨hvI, hv_Uα⟩, Set.mem_iInter.mpr hU_mem⟩⟩
    · intro x hx
      refine ⟨hx.1.1, ⟨hcα, hx.1.2.1.1, hx.1.2.1.2, hx.1.2.2⟩,
        fun γ hγ ↦ hU_le γ x (Set.mem_iInter.mp hx.2 γ) hγ⟩
    · exact (isOpen_Ioo.inter hUα_open).inter (isOpen_iInter_of_finite hU_open)
  have hmid : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  obtain ⟨α₀, hα₀⟩ := C.exists_firstBwd_of_not_Fp (lt_of_le_of_lt ha hmid.1)
    (lt_of_lt_of_le hmid.2 hb) (hdisj _ hmid)
  refine ⟨α₀, ?_⟩
  let U := {v : ℝ | v ∈ Set.Ioo a b ∧ C.firstBwd (C.inPt (β, w') v) w α₀}
  let V := ⋃ (γ : Wall C.n) (_ : γ ≠ α₀), {v : ℝ | v ∈ Set.Ioo a b ∧ C.firstBwd (C.inPt (β, w') v) w γ}
  have hU_open : IsOpen U := hopen α₀
  have hV_open : IsOpen V := isOpen_iUnion fun γ ↦ isOpen_iUnion fun _ ↦ hopen γ
  have hcover : Set.Ioo a b ⊆ U ∪ V := by
    intro v hv
    obtain ⟨γ, hγ⟩ := C.exists_firstBwd_of_not_Fp (lt_of_le_of_lt ha hv.1)
      (lt_of_lt_of_le hv.2 hb) (hdisj v hv)
    by_cases h : γ = α₀
    · exact Or.inl ⟨hv, h ▸ hγ⟩
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨γ, h, hv, hγ⟩)
  have hdisjUV : Disjoint U V := by
    rw [Set.disjoint_left]
    intro v hvU hvV
    obtain ⟨γ, hγne, _, hγ⟩ := Set.mem_iUnion₂.mp hvV
    exact hγne (C.firstBwd_unique hγ hvU.2)
  intro v hv
  by_contra hnot
  have hvV : v ∈ V := (hcover hv).resolve_left fun h ↦ hnot h.2
  have hconn := isPreconnected_Ioo (a := a) (b := b) U V hU_open hV_open hcover
    ⟨(a + b) / 2, hmid, hmid, hα₀⟩ ⟨v, hv, hvV⟩
  obtain ⟨x, _, hxU, hxV⟩ := hconn
  exact Set.disjoint_left.mp hdisjUV hxU hxV

lemma billiard_T_gap (idx : C.Idx) (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ C.len idx)
    (hdisj : ∀ u ∈ Set.Ioo a b, u ∉ C.Fm idx) :
    ∃ (idx' : C.Idx) (ε c : ℝ), (ε = 1 ∨ ε = -1) ∧
      (∀ u ∈ Set.Ioo a b, C.T (idx, u) = (idx', ε * u + c)) ∧
      (∀ u ∈ Set.Ioo a b, 0 < ε * u + c ∧ ε * u + c < C.len idx' ∧ ε * u + c ∉ C.Fp idx') ∧
      (∀ u ∈ Set.Ioo a b, C.Tinv (idx', ε * u + c) = (idx, u)) := by
  obtain ⟨β, hβ⟩ := C.firstFwd_const_on_gap ha hab hb hdisj
  obtain ⟨ε, c, hε, haff⟩ := C.affine_param_fwd idx.1 β idx.2
  refine ⟨(β, C.nextDir β idx.2), ε, c, hε, ?_, ?_, ?_⟩
  · intro u hu
    rw [C.T_eq_of_firstFwd (hβ u hu), haff u]
  · intro u hu
    have hp := C.fwd_hit_properties (lt_of_le_of_lt ha hu.1) (lt_of_lt_of_le hu.2 hb) (hdisj u hu) (hβ u hu)
    dsimp only at hp
    rw [haff u] at hp
    exact ⟨hp.1, hp.2.1, hp.2.2.1⟩
  · intro u hu
    have hp := C.fwd_hit_properties (lt_of_le_of_lt ha hu.1) (lt_of_lt_of_le hu.2 hb) (hdisj u hu) (hβ u hu)
    dsimp only at hp
    rw [haff u] at hp
    exact hp.2.2.2.2

lemma billiard_Tinv_gap (idx : C.Idx) (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ C.len idx)
    (hdisj : ∀ v ∈ Set.Ioo a b, v ∉ C.Fp idx) :
    ∃ (idx' : C.Idx) (ε c : ℝ), (ε = 1 ∨ ε = -1) ∧
      (∀ v ∈ Set.Ioo a b, C.Tinv (idx, v) = (idx', ε * v + c)) ∧
      (∀ v ∈ Set.Ioo a b, 0 < ε * v + c ∧ ε * v + c < C.len idx' ∧ ε * v + c ∉ C.Fm idx') ∧
      (∀ v ∈ Set.Ioo a b, C.T (idx', ε * v + c) = (idx, v)) := by
  obtain ⟨α, hα⟩ := C.firstBwd_const_on_gap ha hab hb hdisj
  rcases idx with ⟨β, w'⟩
  set w := C.nextDir β w'
  have hw'_eq : w' = C.nextDir β w := (C.nextDir_involutive β w').symm
  obtain ⟨ε, c, hε, haff⟩ := C.affine_param_bwd β α w
  have haff' : ∀ v : ℝ, rParam ⟨C.inPt (β, w') v, negPt w.1⟩ (C.segOut α w.1) * C.len (α, w) = ε * v + c := by
    intro v; rw [hw'_eq]; exact haff v
  refine ⟨(α, w), ε, c, hε, ?_, ?_, ?_⟩
  · intro v hv
    rw [C.Tinv_eq_of_firstBwd (hα v hv), haff' v]
  · intro v hv
    have hp := C.bwd_hit_properties (lt_of_le_of_lt ha hv.1) (lt_of_lt_of_le hv.2 hb) (hdisj v hv) (hα v hv)
    dsimp only at hp
    change _ at hp
    have haff'' := haff' v
    rw [haff''] at hp
    exact ⟨hp.1, hp.2.1, hp.2.2.1⟩
  · intro v hv
    have hp := C.bwd_hit_properties (lt_of_le_of_lt ha hv.1) (lt_of_lt_of_le hv.2 hb) (hdisj v hv) (hα v hv)
    dsimp only at hp
    change _ at hp
    have haff'' := haff' v
    rw [haff''] at hp
    exact hp.2.2.2.2

end BilliardCfg


-- === LAYER 3B2: NO INTERIOR CONNECTIONS, NO PERIODIC INTERVALS, AND IETSystem ===

namespace BilliardCfg

variable (C : BilliardCfg)

-- Helper: any u ∈ Fm idx has some e ∈ Psing on the line outPt idx u + ℝ • w
lemma exists_Psing_on_line_of_mem_Fm {idx : C.Idx} {u : ℝ} (hu : u ∈ C.Fm idx) :
    ∃ e ∈ Psing C.R C.mirrors, ∃ s : ℝ, advance (C.outPt idx u) idx.2.1 s = e := by
  rw [C.mem_Fm_iff] at hu
  rcases hu with rfl | rfl | ⟨_, _, e, he, t, _, hpt, _⟩
  · exact ⟨C.outPt idx 0, C.outPt_zero_in_Psing idx, 0, advance_zero _ _⟩
  · exact ⟨C.outPt idx (C.len idx), C.outPt_len_in_Psing idx, 0, advance_zero _ _⟩
  · exact ⟨e, he, t, hpt⟩

-- Helper: unfolding N steps of C.T starting from (idx₀, u₀) avoiding Fm
lemma unfold_T_iter {idx₀ : C.Idx} {u₀ : ℝ} (hu0 : 0 < u₀) (huL : u₀ < C.len idx₀) :
    ∀ (N : ℕ), (∀ r < N, (C.T^[r] (idx₀, u₀)).2 ∉ C.Fm (C.T^[r] (idx₀, u₀)).1) →
    ∃ (steps : List (AffStep C.n)) (S : ℝ), 0 ≤ S ∧
      0 < (C.T^[N] (idx₀, u₀)).2 ∧ (C.T^[N] (idx₀, u₀)).2 < C.len (C.T^[N] (idx₀, u₀)).1 ∧
      applyAff C.R C.mirrors steps (advance (C.outPt idx₀ u₀) idx₀.2.1 S) =
        C.outPt (C.T^[N] (idx₀, u₀)).1 (C.T^[N] (idx₀, u₀)).2 ∧
      applyLin C.mirrors steps idx₀.2.1 = (C.T^[N] (idx₀, u₀)).1.2.1 := by
  intro N
  induction N with
  | zero =>
    intro _
    exact ⟨[], 0, le_rfl, hu0, huL, by simp [applyAff, advance_zero], rfl⟩
  | succ N ih =>
    intro hnot
    obtain ⟨steps, S, hS0, hN0, hNL, haff, hlin⟩ := ih (fun r hr ↦ hnot r (Nat.lt_succ_of_lt hr))
    set pN := C.T^[N] (idx₀, u₀)
    have hnotN : pN.2 ∉ C.Fm pN.1 := hnot N (Nat.lt_succ_self N)
    obtain ⟨β, hβ⟩ := C.exists_firstFwd_of_not_Fm hN0 hNL hnotN
    have hTN : C.T^[N + 1] (idx₀, u₀) = ((β, C.nextDir β pN.1.2),
        rParam ⟨C.outPt pN.1 pN.2, pN.1.2.1⟩ (C.segIn β pN.1.2.1) * C.len (β, C.nextDir β pN.1.2)) := by
      rw [Function.iterate_succ_apply']
      exact C.T_eq_of_firstFwd hβ
    set tN := rTime ⟨C.outPt pN.1 pN.2, pN.1.2.1⟩ (C.segIn β pN.1.2.1)
    set vN := rParam ⟨C.outPt pN.1 pN.2, pN.1.2.1⟩ (C.segIn β pN.1.2.1) * C.len (β, C.nextDir β pN.1.2)
    have hprops := C.fwd_hit_properties hN0 hNL hnotN hβ
    dsimp only at hprops
    have hin : advance (C.outPt pN.1 pN.2) pN.1.2.1 tN = C.inPt (β, C.nextDir β pN.1.2) vN := by
      rw [intersection_at_time hβ.1.1]
      dsimp [inPt, vN]
      rw [C.nextDir_involutive, mul_div_cancel_right₀ _ (ne_of_gt (C.len_pos _))]
    refine ⟨steps ++ [C.affStep β pN.1.2.1], S + tN, by linarith [hβ.1.2.1], ?_, ?_, ?_, ?_⟩
    · rw [hTN]; exact hprops.1
    · rw [hTN]; exact hprops.2.1
    · rw [applyAff_append, ← advance_add, applyAff_advance, haff, hlin, hin]
      simp only [applyAff, List.foldl_cons, List.foldl_nil]
      rw [C.stepAff_inPt_eq_outPt, hTN]
    · rw [applyLin_append, hlin]
      simp only [applyLin, List.foldl_cons, List.foldl_nil]
      rw [C.stepLin_affStep, hTN]

-- No interior connection from Fp to Fm
lemma billiard_no_conn (idx₀ : C.Idx) (u₀ : ℝ) (N : ℕ)
    (hu0 : 0 < u₀) (huL : u₀ < C.len idx₀) (huFp : u₀ ∈ C.Fp idx₀)
    (hnot : ∀ r < N, (C.T^[r] (idx₀, u₀)).2 ∉ C.Fm (C.T^[r] (idx₀, u₀)).1)
    (hN0 : 0 < (C.T^[N] (idx₀, u₀)).2) (hNL : (C.T^[N] (idx₀, u₀)).2 < C.len (C.T^[N] (idx₀, u₀)).1)
    (hNFm : (C.T^[N] (idx₀, u₀)).2 ∈ C.Fm (C.T^[N] (idx₀, u₀)).1) : False := by
  -- Extract e₁ ∈ Psing from u₀ ∈ (0, len idx₀) ∩ Fp idx₀
  rw [C.mem_Fp_iff] at huFp
  rcases huFp with h0 | hL | ⟨_, _, e₁, he₁, t₁, ht₁pos, hpt₁, _⟩
  · linarith
  · linarith
  -- Extract e₂ ∈ Psing from u_N ∈ (0, len idx_N) ∩ Fm idx_N
  set pN := C.T^[N] (idx₀, u₀)
  rw [C.mem_Fm_iff] at hNFm
  rcases hNFm with h0 | hL | ⟨_, _, e₂, he₂, t₂, ht₂pos, hpt₂, _⟩
  · linarith
  · linarith
  -- Unfold N steps
  obtain ⟨steps, S, hS0, _, _, haff, hlin⟩ := C.unfold_T_iter hu0 huL N hnot
  set w_in := C.nextDir idx₀.1 idx₀.2
  have h1_fwd : advance e₁ w_in.1 t₁ = C.inPt idx₀ u₀ := by
    rw [← hpt₁]; apply Prod.ext <;> (dsimp [advance, negPt]; ring)
  have hstep1 : stepAff C.R C.mirrors (C.affStep idx₀.1 w_in.1) (advance e₁ w_in.1 t₁) = C.outPt idx₀ u₀ := by
    rw [h1_fwd]
    have hidx_eq : idx₀ = (idx₀.1, C.nextDir idx₀.1 w_in) :=
      Prod.ext rfl (C.nextDir_involutive idx₀.1 idx₀.2).symm
    conv_lhs => rw [hidx_eq]
    conv_rhs => rw [hidx_eq]
    exact C.stepAff_inPt_eq_outPt idx₀.1 w_in u₀
  have hlin1 : stepLin C.mirrors (C.affStep idx₀.1 w_in.1) w_in.1 = idx₀.2.1 := by
    rw [C.stepLin_affStep]; exact congrArg Subtype.val (C.nextDir_involutive idx₀.1 idx₀.2)
  let allSteps := C.affStep idx₀.1 w_in.1 :: steps
  have htot : advance (applyAff C.R C.mirrors allSteps e₁) pN.1.2.1 (t₁ + S + t₂) = e₂ := by
    have hA : applyAff C.R C.mirrors allSteps (advance e₁ w_in.1 (t₁ + S)) = C.outPt pN.1 pN.2 := by
      change applyAff C.R C.mirrors steps (stepAff C.R C.mirrors (C.affStep idx₀.1 w_in.1) (advance e₁ w_in.1 (t₁ + S))) = _
      rw [← advance_add, stepAff_advance, hstep1, hlin1]
      exact haff
    have hL : applyLin C.mirrors allSteps w_in.1 = pN.1.2.1 := by
      change applyLin C.mirrors steps (stepLin C.mirrors (C.affStep idx₀.1 w_in.1) w_in.1) = _
      rw [hlin1]
      exact hlin
    calc advance (applyAff C.R C.mirrors allSteps e₁) pN.1.2.1 (t₁ + S + t₂)
        = advance (advance (applyAff C.R C.mirrors allSteps e₁) (applyLin C.mirrors allSteps w_in.1) (t₁ + S)) pN.1.2.1 t₂ := by
            rw [hL, advance_add]
      _ = advance (applyAff C.R C.mirrors allSteps (advance e₁ w_in.1 (t₁ + S))) pN.1.2.1 t₂ := by
            rw [applyAff_advance]
      _ = advance (C.outPt pN.1 pN.2) pN.1.2.1 t₂ := by rw [hA]
      _ = e₂ := hpt₂
  have hTpos : 0 < t₁ + S + t₂ := by linarith
  have hdisp : displacement e₂ (applyAff C.R C.mirrors allSteps e₁) =
      ((t₁ + S + t₂) * pN.1.2.1.1, (t₁ + S + t₂) * pN.1.2.1.2) := by
    rw [← htot]; apply Prod.ext <;> (dsimp [displacement, advance]; ring)
  have hw_ne : pN.1.2.1 ≠ (0, 0) := by
    intro h; have := (C.hv₀.2.1 pN.1.2.1 pN.1.2.2).1; rw [h] at this; exact this rfl
  have hdisp_ne : displacement e₂ (applyAff C.R C.mirrors allSteps e₁) ≠ (0, 0) := by
    rw [hdisp]; intro h
    have hx : (t₁ + S + t₂) * pN.1.2.1.1 = 0 := congrArg Prod.fst h
    have hy : (t₁ + S + t₂) * pN.1.2.1.2 = 0 := congrArg Prod.snd h
    exact hw_ne (Prod.ext ((mul_eq_zero.mp hx).resolve_left (ne_of_gt hTpos))
      ((mul_eq_zero.mp hy).resolve_left (ne_of_gt hTpos)))
  have hcross0 : cross pN.1.2.1 (displacement e₂ (applyAff C.R C.mirrors allSteps e₁)) = 0 := by
    rw [hdisp]; dsimp [cross]; ring
  exact C.hv₀.2.2.2 pN.1.2.1 pN.1.2.2 allSteps e₁ (Finset.mem_insert_of_mem he₁) e₂ he₂ hdisp_ne hcross0

-- Helper for billiard_no_per: point on closed segment of wallSegOut / wallSegIn
lemma outPt_closed_box {idx : C.Idx} {u : ℝ} (hu0 : 0 ≤ u) (huL : u ≤ C.len idx) :
    let p := C.outPt idx u
    (∀ i, idx.1 = .mirror i → p ∈ (C.mirrors i).closedSegment ∧ |p.1| < C.R ∧ |p.2| < C.R) ∧
    (idx.1 = .vert → p.1 = (if 0 < idx.2.1.1 then -C.R else C.R) ∧ |p.2| ≤ C.R) ∧
    (idx.1 = .horiz → p.2 = (if 0 < idx.2.1.2 then -C.R else C.R) ∧ |p.1| ≤ C.R) := by
  rcases idx with ⟨α, w⟩
  have hL := C.len_pos (α, w)
  have hs0 : 0 ≤ u / C.len (α, w) := div_nonneg hu0 hL.le
  have hs1 : u / C.len (α, w) ≤ 1 := (div_le_one hL).mpr huL
  have hR := C.R_pos
  cases α with
  | mirror i =>
    have hb := mirror_seg_in_box C.mirrors C.source i hs0 hs1
    refine ⟨fun j hj ↦ ?_, (fun h ↦ by cases h), (fun h ↦ by cases h)⟩
    cases hj
    exact ⟨⟨u / C.len (.mirror i, w), hs0, hs1, rfl⟩, hb.1, hb.2⟩
  | vert =>
    refine ⟨(fun _ h ↦ by cases h), fun _ ↦ ?_, (fun h ↦ by cases h)⟩
    dsimp [outPt, segOut, advance, Mirror.tangent]
    set s := u / C.len (.vert, w)
    constructor
    · ring
    · have : -C.R + s * (C.R - -C.R) = (2 * s - 1) * C.R := by ring
      rw [this, abs_le]; constructor <;> nlinarith
  | horiz =>
    refine ⟨(fun _ h ↦ by cases h), (fun h ↦ by cases h), fun _ ↦ ?_⟩
    dsimp [outPt, segOut, advance, Mirror.tangent]
    set s := u / C.len (.horiz, w)
    constructor
    · ring
    · have : -C.R + s * (C.R - -C.R) = (2 * s - 1) * C.R := by ring
      rw [this, abs_le]; constructor <;> nlinarith

lemma inPt_closed_box {β : Wall C.n} {w : C.Dir} {v : ℝ}
    (hv0 : 0 ≤ v) (hvL : v ≤ C.len (β, C.nextDir β w)) :
    let q := C.inPt (β, C.nextDir β w) v
    (∀ i, β = .mirror i → q ∈ (C.mirrors i).closedSegment ∧ |q.1| < C.R ∧ |q.2| < C.R) ∧
    (β = .vert → q.1 = (if 0 < w.1.1 then C.R else -C.R) ∧ |q.2| ≤ C.R) ∧
    (β = .horiz → q.2 = (if 0 < w.1.2 then C.R else -C.R) ∧ |q.1| ≤ C.R) := by
  have hL := C.len_pos (β, C.nextDir β w)
  have hs0 : 0 ≤ v / C.len (β, C.nextDir β w) := div_nonneg hv0 hL.le
  have hs1 : v / C.len (β, C.nextDir β w) ≤ 1 := (div_le_one hL).mpr hvL
  have hR := C.R_pos
  dsimp only [inPt]; rw [C.nextDir_involutive]
  cases β with
  | mirror i =>
    have hb := mirror_seg_in_box C.mirrors C.source i hs0 hs1
    refine ⟨fun j hj ↦ ?_, (fun h ↦ by cases h), (fun h ↦ by cases h)⟩
    cases hj
    exact ⟨⟨v / C.len (.mirror i, C.nextDir (.mirror i) w), hs0, hs1, rfl⟩, hb.1, hb.2⟩
  | vert =>
    refine ⟨(fun _ h ↦ by cases h), fun _ ↦ ?_, (fun h ↦ by cases h)⟩
    dsimp [segIn, advance, Mirror.tangent]
    set s := v / C.len (.vert, C.nextDir .vert w)
    constructor
    · ring
    · have : -C.R + s * (C.R - -C.R) = (2 * s - 1) * C.R := by ring
      rw [this, abs_le]; constructor <;> nlinarith
  | horiz =>
    refine ⟨(fun _ h ↦ by cases h), (fun h ↦ by cases h), fun _ ↦ ?_⟩
    dsimp [segIn, advance, Mirror.tangent]
    set s := v / C.len (.horiz, C.nextDir .horiz w)
    constructor
    · ring
    · have : -C.R + s * (C.R - -C.R) = (2 * s - 1) * C.R := by ring
      rw [this, abs_le]; constructor <;> nlinarith

-- No periodic open interval for billiard T
lemma billiard_no_per (idx₀ : C.Idx) (a b : ℝ) (p : ℕ)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ C.len idx₀) (hp : 0 < p)
    (hnot : ∀ r < p, ∀ u ∈ Set.Ioo a b, (C.T^[r] (idx₀, u)).2 ∉ C.Fm (C.T^[r] (idx₀, u)).1)
    (hper : ∀ u ∈ Set.Ioo a b, C.T^[p] (idx₀, u) = (idx₀, u)) : False := by
  classical
  -- Step 1: Track affine data (idx_r, ε_r, c_r) and hit wall β_r for r ≤ p
  have htrack : ∀ m ≤ p, ∃ (idx : Fin (m + 1) → C.Idx) (ε c : Fin (m + 1) → ℝ) (β : Fin m → Wall C.n),
      idx 0 = idx₀ ∧ ε 0 = 1 ∧ c 0 = 0 ∧
      (∀ r : Fin (m + 1), (ε r = 1 ∨ ε r = -1) ∧
        (∀ u ∈ Set.Ioo a b, C.T^[r.1] (idx₀, u) = (idx r, ε r * u + c r) ∧
          0 < ε r * u + c r ∧ ε r * u + c r < C.len (idx r))) ∧
      (∀ r : Fin m,
        idx r.succ = (β r, C.nextDir (β r) (idx r.castSucc).2) ∧
        (∀ u ∈ Set.Ioo a b, C.firstFwd (C.outPt (idx r.castSucc) (ε r.castSucc * u + c r.castSucc))
          (idx r.castSucc).2 (β r)) ∧
        (∀ x : ℝ, rParam ⟨C.outPt (idx r.castSucc) (ε r.castSucc * x + c r.castSucc), (idx r.castSucc).2.1⟩
          (C.segIn (β r) (idx r.castSucc).2.1) * C.len (idx r.succ) = ε r.succ * x + c r.succ)) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨fun _ ↦ idx₀, fun _ ↦ 1, fun _ ↦ 0, fun r ↦ Fin.elim0 r, rfl, rfl, rfl, ?_, fun r ↦ Fin.elim0 r⟩
      intro r
      refine ⟨Or.inl rfl, fun u hu ↦ ?_⟩
      have hr0 : r.1 = 0 := by omega
      rw [hr0]
      exact ⟨by simp, by linarith [hu.1], by linarith [hu.2]⟩
    | succ m ih =>
      intro hmp
      obtain ⟨idx, ε, c, β, hidx0, hε0, hc0, hdom, hstep⟩ := ih (by omega)
      set iL := idx (Fin.last m)
      set εL := ε (Fin.last m)
      set cL := c (Fin.last m)
      have hεL : εL = 1 ∨ εL = -1 := (hdom (Fin.last m)).1
      let a' := min (εL * a + cL) (εL * b + cL)
      let b' := max (εL * a + cL) (εL * b + cL)
      have hmem : ∀ y ∈ Set.Ioo a' b', ∃ u ∈ Set.Ioo a b, εL * u + cL = y := by
        intro y hy
        rcases hεL with h1 | h1
        · have ha' : a' = a + cL := by dsimp [a']; rw [h1, one_mul, one_mul, min_eq_left (by linarith)]
          have hb' : b' = b + cL := by dsimp [b']; rw [h1, one_mul, one_mul, max_eq_right (by linarith)]
          rw [ha', hb'] at hy
          exact ⟨y - cL, ⟨by linarith [hy.1], by linarith [hy.2]⟩, by rw [h1]; ring⟩
        · have ha' : a' = -b + cL := by dsimp [a']; rw [h1, min_eq_right (by linarith)]; ring
          have hb' : b' = -a + cL := by dsimp [b']; rw [h1, max_eq_left (by linarith)]; ring
          rw [ha', hb'] at hy
          exact ⟨cL - y, ⟨by linarith [hy.2], by linarith [hy.1]⟩, by rw [h1]; ring⟩
      have ha'b' : a' < b' := by
        rcases hεL with h1 | h1
        · dsimp [a', b']; rw [h1, one_mul, one_mul, min_eq_left (by linarith), max_eq_right (by linarith)]; linarith
        · dsimp [a', b']; rw [h1, min_eq_right (by linarith), max_eq_left (by linarith)]; linarith
      have ha'0 : 0 ≤ a' := by
        by_contra hlt; push Not at hlt
        let d := min (-a' / 2) ((b' - a') / 2)
        have hd : 0 < d := lt_min (by linarith) (by linarith)
        obtain ⟨u, hu, hu_eq⟩ := hmem (a' + d) ⟨by linarith, by linarith [min_le_right (-a' / 2) ((b' - a') / 2)]⟩
        have h1 := ((hdom (Fin.last m)).2 u hu).2.1
        have h2 : d ≤ -a' / 2 := min_le_left _ _
        linarith
      have hb'L : b' ≤ C.len iL := by
        by_contra hgt; push Not at hgt
        let d := min ((b' - C.len iL) / 2) ((b' - a') / 2)
        have hd : 0 < d := lt_min (by linarith) (by linarith)
        obtain ⟨u, hu, hu_eq⟩ := hmem (b' - d) ⟨by linarith [min_le_right ((b' - C.len iL) / 2) ((b' - a') / 2)], by linarith⟩
        have h1 := ((hdom (Fin.last m)).2 u hu).2.2
        have h2 : d ≤ (b' - C.len iL) / 2 := min_le_left _ _
        linarith
      have hdisj' : ∀ y ∈ Set.Ioo a' b', y ∉ C.Fm iL := by
        intro y hy
        obtain ⟨u, hu, rfl⟩ := hmem y hy
        have h := hnot m (by omega) u hu
        have hTm := ((hdom (Fin.last m)).2 u hu).1
        change C.T^[m] (idx₀, u) = (iL, εL * u + cL) at hTm
        rwa [hTm] at h
      obtain ⟨β_new, hβ_new⟩ := C.firstFwd_const_on_gap ha'0 ha'b' hb'L hdisj'
      obtain ⟨ε_s, c_s, hε_s, haff_s⟩ := C.affine_param_fwd iL.1 β_new iL.2
      let idx' : Fin (m + 2) → C.Idx := Fin.snoc idx (β_new, C.nextDir β_new iL.2)
      let ε' : Fin (m + 2) → ℝ := Fin.snoc ε (ε_s * εL)
      let c' : Fin (m + 2) → ℝ := Fin.snoc c (ε_s * cL + c_s)
      let β' : Fin (m + 1) → Wall C.n := Fin.snoc β β_new
      have himg : ∀ u ∈ Set.Ioo a b, εL * u + cL ∈ Set.Ioo a' b' := by
        intro u hu
        rcases hεL with h1 | h1
        · dsimp [a', b']; rw [h1, one_mul, one_mul, min_eq_left (by linarith), max_eq_right (by linarith)]
          exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
        · dsimp [a', b']; rw [h1, min_eq_right (by linarith), max_eq_left (by linarith)]
          exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
      refine ⟨idx', ε', c', β', ?_, ?_, ?_, ?_, ?_⟩
      · simpa [idx'] using hidx0
      · simpa [ε'] using hε0
      · simpa [c'] using hc0
      · intro r
        refine Fin.lastCases ?_ ?_ r
        · simp only [idx', ε', c', Fin.snoc_last]
          refine ⟨by rcases hεL with h1 | h1 <;> rcases hε_s with h2 | h2 <;> simp [h1, h2], fun u hu ↦ ?_⟩
          have hTm := ((hdom (Fin.last m)).2 u hu).1
          change C.T^[m] (idx₀, u) = (iL, εL * u + cL) at hTm
          have hfu := hβ_new (εL * u + cL) (himg u hu)
          have hTnext : C.T^[m + 1] (idx₀, u) = ((β_new, C.nextDir β_new iL.2),
              ε_s * (εL * u + cL) + c_s) := by
            rw [Function.iterate_succ_apply', hTm, C.T_eq_of_firstFwd hfu, haff_s]
          have hprops := C.fwd_hit_properties ((hdom (Fin.last m)).2 u hu).2.1
            ((hdom (Fin.last m)).2 u hu).2.2 (hdisj' _ (himg u hu)) hfu
          dsimp only at hprops
          rw [haff_s] at hprops
          have heq : ε_s * (εL * u + cL) + c_s = ε_s * εL * u + (ε_s * cL + c_s) := by ring
          rw [heq] at hTnext hprops
          exact ⟨hTnext, hprops.1, hprops.2.1⟩
        · intro r
          simpa [idx', ε', c'] using hdom r
      · intro r
        refine Fin.lastCases ?_ ?_ r
        · have hsucc_last : (Fin.last (m + 1)) = (Fin.last m).succ := rfl
          simp only [idx', ε', c', β', Fin.snoc_castSucc, Fin.snoc_last]
          rw [← hsucc_last, Fin.snoc_last, Fin.snoc_last, Fin.snoc_last]
          refine ⟨rfl, fun u hu ↦ hβ_new _ (himg u hu), fun x ↦ ?_⟩
          rw [haff_s]; ring
        · intro r
          have h2 : r.castSucc.succ = r.succ.castSucc := rfl
          rw [h2]
          simp only [idx', ε', c', β', Fin.snoc_castSucc]
          exact hstep r
  obtain ⟨idx, ε, c, β, hidx0, hε0, hc0, hdom, hstep⟩ := htrack p le_rfl
  -- Check periodicity at Fin.last p: idx (last p) = idx₀, ε (last p) = 1, c (last p) = 0
  have hlast_eq : idx (Fin.last p) = idx₀ ∧ ε (Fin.last p) = 1 ∧ c (Fin.last p) = 0 := by
    let u₁ := (2 * a + b) / 3
    let u₂ := (a + 2 * b) / 3
    have hu₁ : u₁ ∈ Set.Ioo a b := ⟨by dsimp [u₁]; linarith, by dsimp [u₁]; linarith⟩
    have hu₂ : u₂ ∈ Set.Ioo a b := ⟨by dsimp [u₂]; linarith, by dsimp [u₂]; linarith⟩
    have h1 := ((hdom (Fin.last p)).2 u₁ hu₁).1
    change C.T^[p] (idx₀, u₁) = _ at h1; rw [hper u₁ hu₁] at h1
    have h2 := ((hdom (Fin.last p)).2 u₂ hu₂).1
    change C.T^[p] (idx₀, u₂) = _ at h2; rw [hper u₂ hu₂] at h2
    have hidx : idx (Fin.last p) = idx₀ := (Prod.ext_iff.mp h1).1.symm
    have he1 : ε (Fin.last p) * u₁ + c (Fin.last p) = u₁ := (Prod.ext_iff.mp h1).2.symm
    have he2 : ε (Fin.last p) * u₂ + c (Fin.last p) = u₂ := (Prod.ext_iff.mp h2).2.symm
    have hε : ε (Fin.last p) = 1 := by
      rcases (hdom (Fin.last p)).1 with h | h
      · exact h
      · exfalso; rw [h] at he1 he2; linarith [show u₁ < u₂ by dsimp [u₁, u₂]; linarith]
    have hc : c (Fin.last p) = 0 := by rw [hε] at he1; linarith
    exact ⟨hidx, hε, hc⟩
  -- Step 2: Expand to the left boundary a'
  let left_b (r : Fin p) : ℝ := min (ε r.castSucc * a + c r.castSucc) (ε r.castSucc * b + c r.castSucc)
  let right_b (r : Fin p) : ℝ := max (ε r.castSucc * a + c r.castSucc) (ε r.castSucc * b + c r.castSucc)
  have hlr_le : ∀ r : Fin p, 0 ≤ left_b r ∧ left_b r < right_b r ∧ right_b r ≤ C.len (idx r.castSucc) := by
    intro r
    have hεr := (hdom r.castSucc).1
    have hmem : ∀ y ∈ Set.Ioo (left_b r) (right_b r), ∃ u ∈ Set.Ioo a b, ε r.castSucc * u + c r.castSucc = y := by
      intro y hy
      rcases hεr with h1 | h1
      · have hl : left_b r = a + c r.castSucc := by dsimp [left_b]; rw [h1, one_mul, one_mul, min_eq_left (by linarith)]
        have hr : right_b r = b + c r.castSucc := by dsimp [right_b]; rw [h1, one_mul, one_mul, max_eq_right (by linarith)]
        rw [hl, hr] at hy; exact ⟨y - c r.castSucc, ⟨by linarith [hy.1], by linarith [hy.2]⟩, by rw [h1]; ring⟩
      · have hl : left_b r = -b + c r.castSucc := by dsimp [left_b]; rw [h1, min_eq_right (by linarith)]; ring
        have hr : right_b r = -a + c r.castSucc := by dsimp [right_b]; rw [h1, max_eq_left (by linarith)]; ring
        rw [hl, hr] at hy; exact ⟨c r.castSucc - y, ⟨by linarith [hy.2], by linarith [hy.1]⟩, by rw [h1]; ring⟩
    have hlt : left_b r < right_b r := by
      rcases hεr with h1 | h1
      · dsimp [left_b, right_b]; rw [h1, one_mul, one_mul, min_eq_left (by linarith), max_eq_right (by linarith)]; linarith
      · dsimp [left_b, right_b]; rw [h1, min_eq_right (by linarith), max_eq_left (by linarith)]; linarith
    refine ⟨?_, hlt, ?_⟩
    · by_contra h; push Not at h
      let d := min (-left_b r / 2) ((right_b r - left_b r) / 2)
      have hd : 0 < d := lt_min (by linarith) (by linarith)
      obtain ⟨u, hu, heq⟩ := hmem (left_b r + d) ⟨by linarith, by linarith [min_le_right (-left_b r / 2) ((right_b r - left_b r) / 2)]⟩
      have h1 := ((hdom r.castSucc).2 u hu).2.1
      have h2 : d ≤ -left_b r / 2 := min_le_left _ _
      linarith
    · by_contra h; push Not at h
      let d := min ((right_b r - C.len (idx r.castSucc)) / 2) ((right_b r - left_b r) / 2)
      have hd : 0 < d := lt_min (by linarith) (by linarith)
      obtain ⟨u, hu, heq⟩ := hmem (right_b r - d) ⟨by linarith [min_le_right ((right_b r - C.len (idx r.castSucc)) / 2) ((right_b r - left_b r) / 2)], by linarith⟩
      have h1 := ((hdom r.castSucc).2 u hu).2.2
      have h2 : d ≤ (right_b r - C.len (idx r.castSucc)) / 2 := min_le_left _ _
      linarith
  let g_r (r : Fin p) : ℝ :=
    ((C.Fm (idx r.castSucc)).filter (· ≤ left_b r)).max'
      ⟨0, Finset.mem_filter.mpr ⟨by rw [C.mem_Fm_iff]; exact Or.inl rfl, (hlr_le r).1⟩⟩
  let h_r (r : Fin p) : ℝ :=
    ((C.Fm (idx r.castSucc)).filter (right_b r ≤ ·)).min'
      ⟨C.len (idx r.castSucc), Finset.mem_filter.mpr ⟨by rw [C.mem_Fm_iff]; exact Or.inr (Or.inl rfl), (hlr_le r).2.2⟩⟩
  have hg_spec : ∀ r : Fin p, g_r r ∈ C.Fm (idx r.castSucc) ∧ 0 ≤ g_r r ∧ g_r r ≤ left_b r := by
    intro r
    have hmem := Finset.mem_filter.mp (Finset.max'_mem ((C.Fm (idx r.castSucc)).filter (· ≤ left_b r)) ⟨0, Finset.mem_filter.mpr ⟨by rw [C.mem_Fm_iff]; exact Or.inl rfl, (hlr_le r).1⟩⟩)
    have h0le := Finset.le_max' ((C.Fm (idx r.castSucc)).filter (· ≤ left_b r)) 0
      (Finset.mem_filter.mpr ⟨by rw [C.mem_Fm_iff]; exact Or.inl rfl, (hlr_le r).1⟩)
    exact ⟨hmem.1, h0le, hmem.2⟩
  have hh_spec : ∀ r : Fin p, h_r r ∈ C.Fm (idx r.castSucc) ∧ right_b r ≤ h_r r ∧ h_r r ≤ C.len (idx r.castSucc) := by
    intro r
    have hmem := Finset.mem_filter.mp (Finset.min'_mem ((C.Fm (idx r.castSucc)).filter (right_b r ≤ ·)) ⟨C.len (idx r.castSucc), Finset.mem_filter.mpr ⟨by rw [C.mem_Fm_iff]; exact Or.inr (Or.inl rfl), (hlr_le r).2.2⟩⟩)
    have hleL := Finset.min'_le ((C.Fm (idx r.castSucc)).filter (right_b r ≤ ·)) (C.len (idx r.castSucc))
      (Finset.mem_filter.mpr ⟨by rw [C.mem_Fm_iff]; exact Or.inr (Or.inl rfl), (hlr_le r).2.2⟩)
    exact ⟨hmem.1, hmem.2, hleL⟩
  have hgh_disj : ∀ r : Fin p, ∀ y ∈ Set.Ioo (g_r r) (h_r r), y ∉ C.Fm (idx r.castSucc) := by
    intro r y hy hyF
    by_cases hyl : y ≤ left_b r
    · have := Finset.le_max' ((C.Fm (idx r.castSucc)).filter (· ≤ left_b r)) y (Finset.mem_filter.mpr ⟨hyF, hyl⟩)
      linarith [hy.1]
    · by_cases hyr : right_b r ≤ y
      · have := Finset.min'_le ((C.Fm (idx r.castSucc)).filter (right_b r ≤ ·)) y (Finset.mem_filter.mpr ⟨hyF, hyr⟩)
        linarith [hy.2]
      · push Not at hyl hyr
        -- y ∈ (left_b r, right_b r), impossible since (a, b) avoids Fm
        have hεr := (hdom r.castSucc).1
        obtain ⟨u, hu, rfl⟩ : ∃ u ∈ Set.Ioo a b, ε r.castSucc * u + c r.castSucc = y := by
          rcases hεr with h1 | h1
          · have hl : left_b r = a + c r.castSucc := by dsimp [left_b]; rw [h1, one_mul, one_mul, min_eq_left (by linarith)]
            have hr : right_b r = b + c r.castSucc := by dsimp [right_b]; rw [h1, one_mul, one_mul, max_eq_right (by linarith)]
            exact ⟨y - c r.castSucc, ⟨by linarith, by linarith⟩, by rw [h1]; ring⟩
          · have hl : left_b r = -b + c r.castSucc := by dsimp [left_b]; rw [h1, min_eq_right (by linarith)]; ring
            have hr : right_b r = -a + c r.castSucc := by dsimp [right_b]; rw [h1, max_eq_left (by linarith)]; ring
            exact ⟨c r.castSucc - y, ⟨by linarith, by linarith⟩, by rw [h1]; ring⟩
        have h := hnot r.1 r.2 u hu
        have hT := ((hdom r.castSucc).2 u hu).1
        change C.T^[r.1] (idx₀, u) = _ at hT
        rw [hT] at h
        exact h hyF
  let a_r (r : Fin p) : ℝ := if ε r.castSucc = 1 then g_r r - c r.castSucc else c r.castSucc - h_r r
  have ha_r_le : ∀ r : Fin p, a_r r ≤ a := by
    intro r
    rcases (hdom r.castSucc).1 with h1 | h1
    · dsimp [a_r]; rw [if_pos h1]
      have hgl := (hg_spec r).2.2
      have : left_b r = a + c r.castSucc := by dsimp [left_b]; rw [h1, one_mul, one_mul, min_eq_left (by linarith)]
      linarith
    · dsimp [a_r]; rw [if_neg (by rw [h1]; norm_num)]
      have hrh := (hh_spec r).2.1
      have : right_b r = -a + c r.castSucc := by dsimp [right_b]; rw [h1, max_eq_left (by linarith)]; ring
      linarith
  have hne_p : (Finset.univ : Finset (Fin p)).Nonempty := ⟨⟨0, hp⟩, Finset.mem_univ _⟩
  obtain ⟨r₀, _, hr₀_max⟩ := Finset.univ.exists_max_image a_r hne_p
  set a' := a_r r₀
  have ha'_le : a' ≤ a := ha_r_le r₀
  let u_val (r : Fin (p + 1)) : ℝ := ε r * a' + c r
  -- Properties of u_val on (a', b) and at a'
  have hu_in_Ioo : ∀ r : Fin p, ∀ u ∈ Set.Ioo a' b, ε r.castSucc * u + c r.castSucc ∈ Set.Ioo (g_r r) (h_r r) := by
    intro r u hu
    have hle : a_r r ≤ a' := hr₀_max r (Finset.mem_univ r)
    rcases (hdom r.castSucc).1 with h1 | h1
    · dsimp [a_r] at hle; rw [if_pos h1] at hle
      have hrh := (hh_spec r).2.1
      have : right_b r = b + c r.castSucc := by dsimp [right_b]; rw [h1, one_mul, one_mul, max_eq_right (by linarith)]
      rw [h1]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    · dsimp [a_r] at hle; rw [if_neg (by rw [h1]; norm_num)] at hle
      have hgl := (hg_spec r).2.2
      have : left_b r = -b + c r.castSucc := by dsimp [left_b]; rw [h1, min_eq_right (by linarith)]; ring
      rw [h1]; exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hu_in_Icc : ∀ r : Fin p, u_val r.castSucc ∈ Set.Icc (g_r r) (h_r r) := by
    intro r
    have hle : a_r r ≤ a' := hr₀_max r (Finset.mem_univ r)
    rcases (hdom r.castSucc).1 with h1 | h1
    · dsimp [a_r] at hle; rw [if_pos h1] at hle
      have hrh := (hh_spec r).2.1
      have : right_b r = b + c r.castSucc := by dsimp [right_b]; rw [h1, one_mul, one_mul, max_eq_right (by linarith)]
      dsimp [u_val]; rw [h1]; exact ⟨by linarith, by linarith⟩
    · dsimp [a_r] at hle; rw [if_neg (by rw [h1]; norm_num)] at hle
      have hgl := (hg_spec r).2.2
      have : left_b r = -b + c r.castSucc := by dsimp [left_b]; rw [h1, min_eq_right (by linarith)]; ring
      dsimp [u_val]; rw [h1]; exact ⟨by linarith, by linarith⟩
  have hu_r₀_Fm : u_val r₀.castSucc ∈ C.Fm (idx r₀.castSucc) := by
    dsimp [u_val, a', a_r]
    rcases (hdom r₀.castSucc).1 with h1 | h1
    · rw [if_pos h1, h1]; simpa using (hg_spec r₀).1
    · rw [if_neg (by rw [h1]; norm_num), h1]; simpa using (hh_spec r₀).1
  -- Step 3: For each r : Fin p, hit times t_r(a') ≥ 0 and transition equation at a'
  let t_val (r : Fin p) : ℝ :=
    rTime ⟨C.outPt (idx r.castSucc) (u_val r.castSucc), (idx r.castSucc).2.1⟩
      (C.segIn (β r) (idx r.castSucc).2.1)
  have ht_pos_open : ∀ r : Fin p, ∀ u ∈ Set.Ioo a' b,
      0 < rTime ⟨C.outPt (idx r.castSucc) (ε r.castSucc * u + c r.castSucc), (idx r.castSucc).2.1⟩
        (C.segIn (β r) (idx r.castSucc).2.1) := by
    intro r u hu
    obtain ⟨β₁, hβ₁⟩ := C.firstFwd_const_on_gap (hg_spec r).2.1
      (lt_of_le_of_lt (hg_spec r).2.2 (lt_of_lt_of_le (hlr_le r).2.1 (hh_spec r).2.1))
      (hh_spec r).2.2 (hgh_disj r)
    have hmid : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
    have hmid' : (a + b) / 2 ∈ Set.Ioo a' b := ⟨by linarith, by linarith⟩
    have hβeq : β₁ = β r := C.firstFwd_unique (hβ₁ _ (hu_in_Ioo r _ hmid')) ((hstep r).2.1 _ hmid)
    subst hβeq
    exact (hβ₁ _ (hu_in_Ioo r u hu)).1.2.1
  have ht_nonneg : ∀ r : Fin p, 0 ≤ t_val r := by
    intro r
    let f : ℝ → ℝ := fun u ↦
      rTime ⟨C.outPt (idx r.castSucc) (ε r.castSucc * u + c r.castSucc), (idx r.castSucc).2.1⟩
        (C.segIn (β r) (idx r.castSucc).2.1)
    have hcont : Continuous f :=
      (C.continuous_rTime_outPt (idx r.castSucc) (β r)).comp (by fun_prop)
    have hlim : Filter.Tendsto (fun k : ℕ ↦ f (a' + (b - a') / (k + 2))) Filter.atTop (nhds (f a')) := by
      have harg : Filter.Tendsto (fun k : ℕ ↦ a' + (b - a') / ((k : ℝ) + 2)) Filter.atTop (nhds a') := by
        have h0 : Filter.Tendsto (fun k : ℕ ↦ (b - a') / ((k : ℝ) + 2)) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
        simpa using h0.const_add a'
      exact hcont.continuousAt.tendsto.comp harg
    exact ge_of_tendsto' hlim fun k ↦ by
      have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hk1 : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hdiv_lt : (b - a') / ((k : ℝ) + 2) < b - a' := (div_lt_iff₀ hk).mpr (by nlinarith)
      exact (ht_pos_open r _ ⟨by linarith [div_pos (show 0 < b - a' by linarith) hk], by linarith⟩).le
  have htrans : ∀ r : Fin p,
      advance (C.outPt (idx r.castSucc) (u_val r.castSucc)) (idx r.castSucc).2.1 (t_val r) =
        C.inPt (idx r.succ) (u_val r.succ) := by
    intro r
    have hc := C.cross_segIn_ne_zero (β r) (idx r.castSucc).2
    have hit := intersection_at_time (r := ⟨C.outPt (idx r.castSucc) (u_val r.castSucc), (idx r.castSucc).2.1⟩)
      (m := C.segIn (β r) (idx r.castSucc).2.1) hc
    have hpar := (hstep r).2.2 a'
    change rParam ⟨C.outPt (idx r.castSucc) (u_val r.castSucc), (idx r.castSucc).2.1⟩
      (C.segIn (β r) (idx r.castSucc).2.1) * C.len (idx r.succ) = u_val r.succ at hpar
    have hpar' : rParam ⟨C.outPt (idx r.castSucc) (u_val r.castSucc), (idx r.castSucc).2.1⟩
        (C.segIn (β r) (idx r.castSucc).2.1) = u_val r.succ / C.len (idx r.succ) :=
      (eq_div_iff (ne_of_gt (C.len_pos (idx r.succ)))).mpr hpar
    rw [hit, hpar']
    dsimp [inPt]
    rw [(hstep r).1, C.nextDir_involutive]
  -- Step 4: At least one t_val r > 0 (sum > 0)
  have hTtot_pos : 0 < ∑ r : Fin p, t_val r := by
    have hex_pos : ∃ r : Fin p, 0 < t_val r := by
      by_contra hall0
      push Not at hall0
      have ht0 : ∀ r : Fin p, t_val r = 0 := fun r ↦ le_antisymm (hall0 r) (ht_nonneg r)
      -- Analyze step r = 0: outPt (idx 0) u_0 = inPt (idx 1) u_1
      let r0 : Fin p := ⟨0, hp⟩
      have h0eq : C.outPt (idx r0.castSucc) (u_val r0.castSucc) = C.inPt (idx r0.succ) (u_val r0.succ) := by
        have := htrans r0; rw [ht0 r0, advance_zero] at this; exact this
      have hu0_bnd : 0 ≤ u_val r0.castSucc ∧ u_val r0.castSucc ≤ C.len (idx r0.castSucc) :=
        ⟨le_trans (hg_spec r0).2.1 (hu_in_Icc r0).1, le_trans (hu_in_Icc r0).2 (hh_spec r0).2.2⟩
      have hu1_bnd : 0 ≤ u_val r0.succ ∧ u_val r0.succ ≤ C.len (idx r0.succ) := by
        by_cases hp1 : 1 < p
        · let r1 : Fin p := ⟨1, hp1⟩
          have hr1 : r0.succ = r1.castSucc := rfl
          rw [hr1]; exact ⟨le_trans (hg_spec r1).2.1 (hu_in_Icc r1).1, le_trans (hu_in_Icc r1).2 (hh_spec r1).2.2⟩
        · have hp_eq : p = 1 := by omega
          have hlast : r0.succ = Fin.last p := Fin.ext (by simp [r0, hp_eq])
          rw [hlast]; dsimp [u_val]; rw [hlast_eq.1, hlast_eq.2.1, hlast_eq.2.2, one_mul, add_zero]
          have hr0_zero : r0.castSucc = 0 := Fin.ext rfl
          simpa [u_val, hr0_zero, hidx0, hε0, hc0] using hu0_bnd
      have hout0 := C.outPt_closed_box hu0_bnd.1 hu0_bnd.2
      have hin1 := C.inPt_closed_box (β := β r0) (w := (idx r0.castSucc).2) (v := u_val r0.succ)
        hu1_bnd.1 (by rw [← (hstep r0).1]; exact hu1_bnd.2)
      rw [← (hstep r0).1, ← h0eq] at hin1
      have hR := C.R_pos
      -- Rule out mirrors and same-type walls at r = 0
      have hcorner1 : C.outPt (idx r0.succ) (u_val r0.succ) =
          (if 0 < (idx r0.succ).2.1.1 then -C.R else C.R, if 0 < (idx r0.succ).2.1.2 then -C.R else C.R) ∧
          (idx r0.succ).1 ≠ (idx r0.castSucc).1 := by
        cases hw0 : (idx r0.castSucc).1 with
        | mirror i =>
          cases hw1 : β r0 with
          | mirror j =>
            by_cases hij : i = j
            · subst hij
              -- Same mirror: t_0(u) = 0 identically for all u, contradicting ht_pos_open!
              exfalso
              have hmid := ht_pos_open r0 ((a' + b) / 2) ⟨by linarith, by linarith⟩
              dsimp [rTime, outPt, cross, displacement, advance] at hmid
              rw [hw0, hw1] at hmid
              dsimp [segOut, segIn] at hmid
              have hnum : ((C.mirrors i).startPoint.1 - ((C.mirrors i).startPoint.1 +
                  (ε r0.castSucc * ((a' + b) / 2) + c r0.castSucc) / C.len (idx r0.castSucc) * (C.mirrors i).tangent.1)) *
                  (C.mirrors i).tangent.2 - ((C.mirrors i).startPoint.2 - ((C.mirrors i).startPoint.2 +
                  (ε r0.castSucc * ((a' + b) / 2) + c r0.castSucc) / C.len (idx r0.castSucc) * (C.mirrors i).tangent.2)) *
                  (C.mirrors i).tangent.1 = 0 := by ring
              rw [hnum, zero_div] at hmid; linarith
            · exfalso
              exact Set.disjoint_left.mp (C.hdisj i j hij) (hout0.1 i hw0).1 (hin1.1 j hw1).1
          | vert =>
            exfalso
            have hm := (hout0.1 i hw0).2.1; have hv := (hin1.2.1 hw1).1
            rw [hv] at hm; split_ifs at hm <;> simp [abs_neg, abs_of_pos hR] at hm
          | horiz =>
            exfalso
            have hm := (hout0.1 i hw0).2.2; have hh := (hin1.2.2 hw1).1
            rw [hh] at hm; split_ifs at hm <;> simp [abs_neg, abs_of_pos hR] at hm
        | vert =>
          cases hw1 : β r0 with
          | mirror j =>
            exfalso
            have hm := (hin1.1 j hw1).2.1; have hv := (hout0.2.1 hw0).1
            rw [hv] at hm; split_ifs at hm <;> simp [abs_neg, abs_of_pos hR] at hm
          | vert =>
            exfalso
            have h1 := (hout0.2.1 hw0).1; have h2 := (hin1.2.1 hw1).1
            rw [h2] at h1; split_ifs at h1 <;> linarith
          | horiz =>
            have h1 := (hout0.2.1 hw0).1; have h2 := (hin1.2.2 hw1).1
            have hstep_eq : C.outPt (idx r0.succ) (u_val r0.succ) =
                stepAff C.R C.mirrors (C.affStep .horiz (idx r0.castSucc).2.1) (C.inPt (idx r0.succ) (u_val r0.succ)) := by
              rw [(hstep r0).1, hw1]; exact (C.stepAff_inPt_eq_outPt .horiz (idx r0.castSucc).2 (u_val r0.succ)).symm
            have hdir1 : (idx r0.succ).2 = (idx r0.castSucc).2 := by rw [(hstep r0).1, hw1]; rfl
            constructor
            · rw [hstep_eq, ← h0eq, hdir1]
              dsimp [affStep, stepAff]
              apply Prod.ext
              · split_ifs <;> dsimp <;> rw [h1] <;> simp [*]
              · split_ifs with hy <;> dsimp <;> rw [h2] <;> simp [hy] <;> ring
            · rw [(hstep r0).1, hw1]; simp
        | horiz =>
          cases hw1 : β r0 with
          | mirror j =>
            exfalso
            have hm := (hin1.1 j hw1).2.2; have hh := (hout0.2.2 hw0).1
            rw [hh] at hm; split_ifs at hm <;> simp [abs_neg, abs_of_pos hR] at hm
          | vert =>
            have h1 := (hout0.2.2 hw0).1; have h2 := (hin1.2.1 hw1).1
            have hstep_eq : C.outPt (idx r0.succ) (u_val r0.succ) =
                stepAff C.R C.mirrors (C.affStep .vert (idx r0.castSucc).2.1) (C.inPt (idx r0.succ) (u_val r0.succ)) := by
              rw [(hstep r0).1, hw1]; exact (C.stepAff_inPt_eq_outPt .vert (idx r0.castSucc).2 (u_val r0.succ)).symm
            have hdir1 : (idx r0.succ).2 = (idx r0.castSucc).2 := by rw [(hstep r0).1, hw1]; rfl
            constructor
            · rw [hstep_eq, ← h0eq, hdir1]
              dsimp [affStep, stepAff]
              apply Prod.ext
              · split_ifs with hx <;> dsimp <;> rw [h2] <;> simp [hx] <;> ring
              · split_ifs <;> dsimp <;> rw [h1] <;> simp [*]
            · rw [(hstep r0).1, hw1]; simp
          | horiz =>
            exfalso
            have h1 := (hout0.2.2 hw0).1; have h2 := (hin1.2.2 hw1).1
            rw [h2] at h1; split_ifs at h1 <;> linarith
      -- Since wall_1 ≠ wall_0, we must have p ≥ 2!
      have hp2 : 1 < p := by
        by_contra hle; have hp1 : p = 1 := by omega
        have hlast : r0.succ = Fin.last p := Fin.ext (by simp [r0, hp1])
        have hsame : idx r0.succ = idx r0.castSucc := by
          rw [hlast, hlast_eq.1]; exact hidx0.symm
        exact hcorner1.2 (congrArg Prod.fst hsame)
      -- Now check step r1 = ⟨1, hp2⟩: outPt (idx 1) u_1 = inPt (idx 2) u_2!
      let r1 : Fin p := ⟨1, hp2⟩
      have hr1_eq : r0.succ = r1.castSucc := rfl
      have h1eq : C.outPt (idx r1.castSucc) (u_val r1.castSucc) = C.inPt (idx r1.succ) (u_val r1.succ) := by
        have := htrans r1; rw [ht0 r1, advance_zero] at this; exact this
      have hu2_bnd : 0 ≤ u_val r1.succ ∧ u_val r1.succ ≤ C.len (idx r1.succ) := by
        by_cases hp3 : 2 < p
        · let r2 : Fin p := ⟨2, hp3⟩
          have hr2 : r1.succ = r2.castSucc := rfl
          rw [hr2]; exact ⟨le_trans (hg_spec r2).2.1 (hu_in_Icc r2).1, le_trans (hu_in_Icc r2).2 (hh_spec r2).2.2⟩
        · have hp_eq : p = 2 := by omega
          have hlast : r1.succ = Fin.last p := Fin.ext (by simp [r1, hp_eq])
          rw [hlast]; dsimp [u_val]; rw [hlast_eq.1, hlast_eq.2.1, hlast_eq.2.2, one_mul, add_zero]
          have hr0_zero : r0.castSucc = 0 := Fin.ext rfl
          simpa [u_val, hr0_zero, hidx0, hε0, hc0] using hu0_bnd
      have hin2 := C.inPt_closed_box (β := β r1) (w := (idx r1.castSucc).2) (v := u_val r1.succ)
        hu2_bnd.1 (by rw [← (hstep r1).1]; exact hu2_bnd.2)
      rw [← (hstep r1).1, ← h1eq, ← hr1_eq, hcorner1.1] at hin2
      cases hw2 : β r1 with
      | mirror j =>
        have hm := (hin2.1 j hw2).2.1
        split_ifs at hm <;> simp [abs_neg, abs_of_pos hR] at hm
      | vert =>
        have hv := (hin2.2.1 hw2).1
        dsimp at hv
        split_ifs at hv <;> linarith
      | horiz =>
        have hh := (hin2.2.2 hw2).1
        dsimp at hh
        split_ifs at hh <;> linarith
    obtain ⟨r_pos, hr_pos⟩ := hex_pos
    calc 0 < t_val r_pos := hr_pos
      _ ≤ ∑ r : Fin p, t_val r :=
        Finset.single_le_sum (f := t_val) (fun r _ ↦ ht_nonneg r) (Finset.mem_univ r_pos)
  -- Step 5: Unfold cyclically starting from r₀ around all p steps
  let idx_mod (k : ℕ) : Fin p := ⟨(r₀.1 + k) % p, Nat.mod_lt _ hp⟩
  have hmod_step : ∀ k : ℕ, idx (idx_mod k).succ = idx (idx_mod (k + 1)).castSucc ∧
      u_val (idx_mod k).succ = u_val (idx_mod (k + 1)).castSucc := by
    intro k
    by_cases hwrap : (r₀.1 + k) % p + 1 = p
    · have h1 : (idx_mod k).succ = Fin.last p := Fin.ext (by simp [idx_mod, hwrap])
      have h2 : (idx_mod (k + 1)).castSucc = 0 := by
        apply Fin.ext; simp only [idx_mod, Fin.val_castSucc, Fin.val_zero]
        have hdiv := Nat.div_add_mod (r₀.1 + k) p
        have hmul : r₀.1 + (k + 1) = p * ((r₀.1 + k) / p + 1) := by
          calc r₀.1 + (k + 1) = (r₀.1 + k) + 1 := by omega
            _ = p * ((r₀.1 + k) / p) + (r₀.1 + k) % p + 1 := by rw [hdiv]
            _ = p * ((r₀.1 + k) / p) + p := by omega
            _ = p * ((r₀.1 + k) / p + 1) := by ring
        rw [hmul, Nat.mul_mod_right]
      rw [h1, h2, hlast_eq.1, hidx0]
      refine ⟨rfl, ?_⟩
      dsimp [u_val]; rw [hlast_eq.2.1, hlast_eq.2.2, hε0, hc0]
    · have hlt : (r₀.1 + k) % p + 1 < p := by
        have := Nat.mod_lt (r₀.1 + k) hp; omega
      have hmod : (r₀.1 + (k + 1)) % p = (r₀.1 + k) % p + 1 := by
        have hdiv := Nat.div_add_mod (r₀.1 + k) p
        have hmul : r₀.1 + (k + 1) = p * ((r₀.1 + k) / p) + ((r₀.1 + k) % p + 1) := by omega
        rw [hmul, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      have heq : (idx_mod k).succ = (idx_mod (k + 1)).castSucc := Fin.ext (by simp [idx_mod, hmod])
      rw [heq]; exact ⟨rfl, rfl⟩
  have hunfold_cyc : ∀ m : ℕ, ∃ (steps : List (AffStep C.n)),
      applyAff C.R C.mirrors steps
        (advance (C.outPt (idx r₀.castSucc) (u_val r₀.castSucc)) (idx r₀.castSucc).2.1
          (∑ j ∈ Finset.range m, t_val (idx_mod j))) =
        C.outPt (idx (idx_mod m).castSucc) (u_val (idx_mod m).castSucc) ∧
      applyLin C.mirrors steps (idx r₀.castSucc).2.1 = (idx (idx_mod m).castSucc).2.1 := by
    intro m
    induction m with
    | zero =>
      refine ⟨[], ?_, ?_⟩
      · have h0 : idx_mod 0 = r₀ := Fin.ext (by simp [idx_mod, Nat.mod_eq_of_lt r₀.2])
        simp [applyAff, advance_zero, h0]
      · have h0 : idx_mod 0 = r₀ := Fin.ext (by simp [idx_mod, Nat.mod_eq_of_lt r₀.2])
        simp [applyLin, h0]
    | succ m ih =>
      obtain ⟨steps, haff, hlin⟩ := ih
      let rm := idx_mod m
      refine ⟨steps ++ [C.affStep (β rm) (idx rm.castSucc).2.1], ?_, ?_⟩
      · rw [Finset.sum_range_succ, ← advance_add, applyAff_append, applyAff_advance, haff, hlin]
        rw [htrans rm]
        simp only [applyAff, List.foldl_cons, List.foldl_nil]
        have hstep_pt : stepAff C.R C.mirrors (C.affStep (β rm) (idx rm.castSucc).2.1)
            (C.inPt (idx rm.succ) (u_val rm.succ)) = C.outPt (idx rm.succ) (u_val rm.succ) := by
          rw [(hstep rm).1]; exact C.stepAff_inPt_eq_outPt (β rm) (idx rm.castSucc).2 (u_val rm.succ)
        rw [hstep_pt, (hmod_step m).1, (hmod_step m).2]
      · rw [applyLin_append, hlin]
        simp only [applyLin, List.foldl_cons, List.foldl_nil]
        rw [C.stepLin_affStep]; exact congrArg (fun x : C.Idx ↦ x.2.1) ((hstep rm).1.symm.trans (hmod_step m).1)
  obtain ⟨steps, haff_p, hlin_p⟩ := hunfold_cyc p
  have hmod_p : idx_mod p = r₀ := Fin.ext (by simp [idx_mod, Nat.mod_eq_of_lt r₀.2])
  rw [hmod_p] at haff_p hlin_p
  -- Check that ∑ j ∈ range p, t_val (idx_mod j) = ∑ r : Fin p, t_val r
  have hsum_eq : ∑ j ∈ Finset.range p, t_val (idx_mod j) = ∑ r : Fin p, t_val r := by
    let e : Fin p ≃ Fin p :=
      { toFun := fun j ↦ idx_mod j.1
        invFun := fun r ↦ ⟨(r.1 + (p - r₀.1)) % p, Nat.mod_lt _ hp⟩
        left_inv := fun j ↦ Fin.ext (by
          dsimp [idx_mod]
          have hj := j.2; have hr := r₀.2
          have : ((r₀.1 + j.1) % p + (p - r₀.1)) % p = (r₀.1 + j.1 + (p - r₀.1)) % p := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          rw [this, show r₀.1 + j.1 + (p - r₀.1) = j.1 + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj])
        right_inv := fun r ↦ Fin.ext (by
          dsimp [idx_mod]
          have hr := r.2; have hr0 := r₀.2
          have : (r₀.1 + (r.1 + (p - r₀.1)) % p) % p = (r₀.1 + (r.1 + (p - r₀.1))) % p := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          rw [this, show r₀.1 + (r.1 + (p - r₀.1)) = r.1 + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hr]) }
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ t_val (idx_mod j))]
    exact Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
  rw [hsum_eq] at haff_p
  set Ttot := ∑ r : Fin p, t_val r
  -- Now take e ∈ Psing on the line of (outPt (idx r₀) u_{r₀}, w_{r₀})
  obtain ⟨e, he, s, hs⟩ := C.exists_Psing_on_line_of_mem_Fm hu_r₀_Fm
  have hAff_e : applyAff C.R C.mirrors steps e = advance e (idx r₀.castSucc).2.1 (-Ttot) := by
    have he1 : e = advance (advance (C.outPt (idx r₀.castSucc) (u_val r₀.castSucc))
        (idx r₀.castSucc).2.1 Ttot) (idx r₀.castSucc).2.1 (s - Ttot) := by
      rw [advance_add, show Ttot + (s - Ttot) = s by ring, hs]
    conv_lhs => rw [he1]
    rw [applyAff_advance, haff_p, hlin_p, ← hs, advance_add, sub_eq_add_neg]
  have hdisp : displacement e (applyAff C.R C.mirrors steps e) =
      (Ttot * (idx r₀.castSucc).2.1.1, Ttot * (idx r₀.castSucc).2.1.2) := by
    rw [hAff_e]; apply Prod.ext <;> (dsimp [displacement, advance]; ring)
  have hw_ne : (idx r₀.castSucc).2.1 ≠ (0, 0) := by
    intro h; have := (C.hv₀.2.1 (idx r₀.castSucc).2.1 (idx r₀.castSucc).2.2).1; rw [h] at this; exact this rfl
  have hdisp_ne : displacement e (applyAff C.R C.mirrors steps e) ≠ (0, 0) := by
    rw [hdisp]; intro h
    have hx : Ttot * (idx r₀.castSucc).2.1.1 = 0 := congrArg Prod.fst h
    have hy : Ttot * (idx r₀.castSucc).2.1.2 = 0 := congrArg Prod.snd h
    exact hw_ne (Prod.ext ((mul_eq_zero.mp hx).resolve_left (ne_of_gt hTtot_pos))
      ((mul_eq_zero.mp hy).resolve_left (ne_of_gt hTtot_pos)))
  have hcross0 : cross (idx r₀.castSucc).2.1 (displacement e (applyAff C.R C.mirrors steps e)) = 0 := by
    rw [hdisp]; dsimp [cross]; ring
  exact C.hv₀.2.2.2 (idx r₀.castSucc).2.1 (idx r₀.castSucc).2.2 steps e (Finset.mem_insert_of_mem he) e he hdisp_ne hcross0

noncomputable def toIETSystem : IETSystem C.Idx where
  L := C.len
  hL := C.len_pos
  Fm := C.Fm
  Fp := C.Fp
  hFm0 := fun idx ↦ (C.mem_Fm_iff idx 0).mpr (Or.inl rfl)
  hFmL := fun idx ↦ (C.mem_Fm_iff idx (C.len idx)).mpr (Or.inr (Or.inl rfl))
  hFp0 := fun idx ↦ (C.mem_Fp_iff idx 0).mpr (Or.inl rfl)
  hFpL := fun idx ↦ (C.mem_Fp_iff idx (C.len idx)).mpr (Or.inr (Or.inl rfl))
  T := C.T
  Tinv := C.Tinv
  T_gap := C.billiard_T_gap
  Tinv_gap := C.billiard_Tinv_gap
  h_no_per := C.billiard_no_per
  h_no_conn := C.billiard_no_conn

end BilliardCfg


-- === LAYER 4: FROM INFINITE TRACE TO CONTRADICTION (SIDE-CROSSING & EXTREMAL ENDPOINT) ===

namespace BilliardCfg

variable (C : BilliardCfg)

-- Helper: no ray from e ∈ Psing in direction w (or -w) can hit another e₂ ∈ Psing at t > 0
lemma no_Psing_hit_fwd {e : Point} (he : e ∈ Psing C.R C.mirrors) (w : C.Dir)
    {e₂ : Point} (he₂ : e₂ ∈ Psing C.R C.mirrors) {t : ℝ} (ht : 0 < t)
    (hpt : advance e w.1 t = e₂) : False := by
  have hdisp : displacement e₂ (applyAff C.R C.mirrors [] e) = (t * w.1.1, t * w.1.2) := by
    dsimp [applyAff]; rw [← hpt]; apply Prod.ext <;> (dsimp [displacement, advance]; ring)
  have hw_ne : w.1 ≠ (0, 0) := by
    intro h; have := (C.hv₀.2.1 w.1 w.2).1; rw [h] at this; exact this rfl
  have hdisp_ne : displacement e₂ (applyAff C.R C.mirrors [] e) ≠ (0, 0) := by
    rw [hdisp]; intro h
    have hx : t * w.1.1 = 0 := congrArg Prod.fst h
    have hy : t * w.1.2 = 0 := congrArg Prod.snd h
    exact hw_ne (Prod.ext ((mul_eq_zero.mp hx).resolve_left (ne_of_gt ht))
      ((mul_eq_zero.mp hy).resolve_left (ne_of_gt ht)))
  have hcross0 : cross w.1 (displacement e₂ (applyAff C.R C.mirrors [] e)) = 0 := by
    rw [hdisp]; dsimp [cross]; ring
  exact C.hv₀.2.2.2 w.1 w.2 [] e (Finset.mem_insert_of_mem he) e₂ he₂ hdisp_ne hcross0

lemma no_Psing_hit_bwd {e : Point} (he : e ∈ Psing C.R C.mirrors) (w : C.Dir)
    {e₂ : Point} (he₂ : e₂ ∈ Psing C.R C.mirrors) {t : ℝ} (ht : 0 < t)
    (hpt : advance e (negPt w.1) t = e₂) : False := by
  have hfwd : advance e₂ w.1 t = e := by
    rw [← hpt]; apply Prod.ext <;> (dsimp [advance, negPt]; ring)
  exact C.no_Psing_hit_fwd he₂ w he ht hfwd

-- Every mirror endpoint e has a unique firstFwd hit and a unique firstBwd hit
def mirrorEnd (i : Fin C.n) (b : Bool) : Point :=
  if b then (C.mirrors i).startPoint else (C.mirrors i).endPoint

lemma mirrorEnd_in_Psing (i : Fin C.n) (b : Bool) :
    C.mirrorEnd i b ∈ Psing C.R C.mirrors := by
  cases b
  · exact (C.segOut_endpoints_in_Psing (.mirror i) ⟨C.v₀, mem_rDirOrbit_self C.mirrors C.v₀⟩).2
  · exact (C.segOut_endpoints_in_Psing (.mirror i) ⟨C.v₀, mem_rDirOrbit_self C.mirrors C.v₀⟩).1

lemma mirrorEnd_in_box (i : Fin C.n) (b : Bool) :
    |(C.mirrorEnd i b).1| < C.R ∧ |(C.mirrorEnd i b).2| < C.R := by
  have hm := mirror_endpoints_in_box C.mirrors C.source i
  cases b
  · exact ⟨hm.2.2.1, hm.2.2.2⟩
  · exact ⟨hm.1, hm.2.1⟩

lemma mirrorEnd_in_closedSeg (i : Fin C.n) (b : Bool) :
    C.mirrorEnd i b ∈ (C.mirrors i).closedSegment := by
  cases b
  · exact ⟨1, zero_le_one, le_rfl, by apply Prod.ext <;> (dsimp [mirrorEnd, advance, Mirror.tangent]; ring)⟩
  · exact ⟨0, le_rfl, zero_le_one, by rw [advance_zero]; rfl⟩

lemma exists_firstFwd_mirrorEnd (i : Fin C.n) (b : Bool) (w : C.Dir) :
    ∃ β : Wall C.n, C.firstFwd (C.mirrorEnd i b) w β := by
  classical
  set e := C.mirrorEnd i b
  have he_in := C.mirrorEnd_in_box i b
  have he_sing := C.mirrorEnd_in_Psing i b
  have hw := C.hv₀.2.1 w.1 w.2
  have hR := C.R_pos
  have hex : ∃ γ : Wall C.n, C.hitsFwd e w γ := by
    by_contra hnone; push Not at hnone
    let x_out := if 0 < w.1.1 then C.R else -C.R
    let y_out := if 0 < w.1.2 then C.R else -C.R
    let tV := (x_out - e.1) / w.1.1
    let tH := (y_out - e.2) / w.1.2
    have h1 := he_in.1; have h2 := he_in.2; rw [abs_lt] at h1 h2
    have htV_pos : 0 < tV := by
      dsimp [tV, x_out]; rcases lt_or_gt_of_ne hw.1 with hlt | hgt
      · rw [if_neg (not_lt.mpr hlt.le)]; exact div_pos_of_neg_of_neg (by linarith) hlt
      · rw [if_pos hgt]; exact div_pos (by linarith) hgt
    have htH_pos : 0 < tH := by
      dsimp [tH, y_out]; rcases lt_or_gt_of_ne hw.2 with hlt | hgt
      · rw [if_neg (not_lt.mpr hlt.le)]; exact div_pos_of_neg_of_neg (by linarith) hlt
      · rw [if_pos hgt]; exact div_pos (by linarith) hgt
    have hx_at : e.1 + tV * w.1.1 = x_out := by dsimp [tV]; rw [div_mul_cancel₀ _ hw.1]; ring
    have hy_at : e.2 + tH * w.1.2 = y_out := by dsimp [tH]; rw [div_mul_cancel₀ _ hw.2]; ring
    rcases lt_trichotomy tV tH with hlt | heq | hgt
    · have hy_in : |e.2 + tV * w.1.2| < C.R := by
        rw [abs_lt]; rcases lt_or_gt_of_ne hw.2 with hw2 | hw2
        · dsimp [y_out] at hy_at; rw [if_neg (not_lt.mpr hw2.le)] at hy_at
          exact ⟨by nlinarith, by nlinarith⟩
        · dsimp [y_out] at hy_at; rw [if_pos hw2] at hy_at
          exact ⟨by nlinarith, by nlinarith⟩
      rw [abs_lt] at hy_in
      let sV := (e.2 + tV * w.1.2 + C.R) / (2 * C.R)
      have hptV : advance e w.1 tV = advance (C.segIn .vert w.1).startPoint (C.segIn .vert w.1).tangent sV := by
        apply Prod.ext
        · dsimp [advance, segIn, Mirror.tangent, x_out] at hx_at ⊢; linarith
        · dsimp [advance, segIn, Mirror.tangent, sV]
          have : (C.R - -C.R) = 2 * C.R := by ring
          rw [this, div_mul_cancel₀ _ (by linarith)]; ring
      have hcV := C.cross_segIn_ne_zero .vert w
      have hsol := solve_intersection (r := ⟨e, w.1⟩) (m := C.segIn .vert w.1) hptV hcV
      exact hnone .vert ⟨hcV, hsol.1 ▸ htV_pos,
        hsol.2 ▸ div_pos (by linarith) (by linarith),
        hsol.2 ▸ (div_lt_one (by linarith)).mpr (by linarith)⟩
    · have hptC : advance e w.1 tV = (x_out, y_out) := by
        apply Prod.ext
        · exact hx_at
        · rw [heq]; exact hy_at
      have hCin : (x_out, y_out) ∈ Psing C.R C.mirrors := by
        dsimp [x_out, y_out, Psing]; split_ifs <;> simp
      exact C.no_Psing_hit_fwd he_sing w hCin htV_pos hptC
    · have hx_in : |e.1 + tH * w.1.1| < C.R := by
        rw [abs_lt]; rcases lt_or_gt_of_ne hw.1 with hw1 | hw1
        · dsimp [x_out] at hx_at; rw [if_neg (not_lt.mpr hw1.le)] at hx_at
          exact ⟨by nlinarith, by nlinarith⟩
        · dsimp [x_out] at hx_at; rw [if_pos hw1] at hx_at
          exact ⟨by nlinarith, by nlinarith⟩
      rw [abs_lt] at hx_in
      let sH := (e.1 + tH * w.1.1 + C.R) / (2 * C.R)
      have hptH : advance e w.1 tH = advance (C.segIn .horiz w.1).startPoint (C.segIn .horiz w.1).tangent sH := by
        apply Prod.ext
        · dsimp [advance, segIn, Mirror.tangent, sH]
          have : (C.R - -C.R) = 2 * C.R := by ring
          rw [this, div_mul_cancel₀ _ (by linarith)]; ring
        · dsimp [advance, segIn, Mirror.tangent, y_out] at hy_at ⊢; linarith
      have hcH := C.cross_segIn_ne_zero .horiz w
      have hsol := solve_intersection (r := ⟨e, w.1⟩) (m := C.segIn .horiz w.1) hptH hcH
      exact hnone .horiz ⟨hcH, hsol.1 ▸ htH_pos,
        hsol.2 ▸ div_pos (by linarith) (by linarith),
        hsol.2 ▸ (div_lt_one (by linarith)).mpr (by linarith)⟩
  let cands := Finset.univ.filter (fun γ : Wall C.n ↦ C.hitsFwd e w γ)
  obtain ⟨γ₀, hγ₀⟩ := hex
  obtain ⟨β, hβmem, hβmin⟩ := cands.exists_min_image (fun γ ↦ rTime ⟨e, w.1⟩ (C.segIn γ w.1))
    ⟨γ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hγ₀⟩⟩
  exact ⟨β, (Finset.mem_filter.mp hβmem).2, fun γ hγ ↦ hβmin γ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hγ⟩)⟩

lemma exists_firstBwd_mirrorEnd (i : Fin C.n) (b : Bool) (w : C.Dir) :
    ∃ α : Wall C.n, C.firstBwd (C.mirrorEnd i b) w α := by
  classical
  set e := C.mirrorEnd i b
  have he_in := C.mirrorEnd_in_box i b
  have he_sing := C.mirrorEnd_in_Psing i b
  have hw := C.hv₀.2.1 w.1 w.2
  have hR := C.R_pos
  have hex : ∃ γ : Wall C.n, C.hitsBwd e w γ := by
    by_contra hnone; push Not at hnone
    let x_in := if 0 < w.1.1 then -C.R else C.R
    let y_in := if 0 < w.1.2 then -C.R else C.R
    let tV := (e.1 - x_in) / w.1.1
    let tH := (e.2 - y_in) / w.1.2
    have h1 := he_in.1; have h2 := he_in.2; rw [abs_lt] at h1 h2
    have htV_pos : 0 < tV := by
      dsimp [tV, x_in]; rcases lt_or_gt_of_ne hw.1 with hlt | hgt
      · rw [if_neg (not_lt.mpr hlt.le)]; exact div_pos_of_neg_of_neg (by linarith) hlt
      · rw [if_pos hgt]; exact div_pos (by linarith) hgt
    have htH_pos : 0 < tH := by
      dsimp [tH, y_in]; rcases lt_or_gt_of_ne hw.2 with hlt | hgt
      · rw [if_neg (not_lt.mpr hlt.le)]; exact div_pos_of_neg_of_neg (by linarith) hlt
      · rw [if_pos hgt]; exact div_pos (by linarith) hgt
    have hx_at : e.1 - tV * w.1.1 = x_in := by dsimp [tV]; rw [div_mul_cancel₀ _ hw.1]; ring
    have hy_at : e.2 - tH * w.1.2 = y_in := by dsimp [tH]; rw [div_mul_cancel₀ _ hw.2]; ring
    rcases lt_trichotomy tV tH with hlt | heq | hgt
    · have hy_in : |e.2 - tV * w.1.2| < C.R := by
        rw [abs_lt]; rcases lt_or_gt_of_ne hw.2 with hw2 | hw2
        · dsimp [y_in] at hy_at; rw [if_neg (not_lt.mpr hw2.le)] at hy_at
          exact ⟨by nlinarith, by nlinarith⟩
        · dsimp [y_in] at hy_at; rw [if_pos hw2] at hy_at
          exact ⟨by nlinarith, by nlinarith⟩
      rw [abs_lt] at hy_in
      let sV := (e.2 - tV * w.1.2 + C.R) / (2 * C.R)
      have hptV : advance e (negPt w.1) tV = advance (C.segOut .vert w.1).startPoint (C.segOut .vert w.1).tangent sV := by
        apply Prod.ext
        · dsimp [advance, negPt, segOut, Mirror.tangent, x_in] at hx_at ⊢; linarith
        · dsimp [advance, negPt, segOut, Mirror.tangent, sV]
          have : (C.R - -C.R) = 2 * C.R := by ring
          rw [this, div_mul_cancel₀ _ (by linarith)]; ring
      have hcV : cross (negPt w.1) (C.segOut .vert w.1).tangent ≠ 0 := by
        rw [cross_negPt_left]; exact neg_ne_zero.mpr (C.cross_segOut_ne_zero .vert w)
      have hsol := solve_intersection (r := ⟨e, negPt w.1⟩) (m := C.segOut .vert w.1) hptV hcV
      exact hnone .vert ⟨hcV, hsol.1 ▸ htV_pos,
        hsol.2 ▸ div_pos (by linarith) (by linarith),
        hsol.2 ▸ (div_lt_one (by linarith)).mpr (by linarith)⟩
    · have hptC : advance e (negPt w.1) tV = (x_in, y_in) := by
        apply Prod.ext
        · dsimp [advance, negPt]; linarith
        · dsimp [advance, negPt]; rw [heq]; linarith
      have hCin : (x_in, y_in) ∈ Psing C.R C.mirrors := by
        dsimp [x_in, y_in, Psing]; split_ifs <;> simp
      exact C.no_Psing_hit_bwd he_sing w hCin htV_pos hptC
    · have hx_in : |e.1 - tH * w.1.1| < C.R := by
        rw [abs_lt]; rcases lt_or_gt_of_ne hw.1 with hw1 | hw1
        · dsimp [x_in] at hx_at; rw [if_neg (not_lt.mpr hw1.le)] at hx_at
          exact ⟨by nlinarith, by nlinarith⟩
        · dsimp [x_in] at hx_at; rw [if_pos hw1] at hx_at
          exact ⟨by nlinarith, by nlinarith⟩
      rw [abs_lt] at hx_in
      let sH := (e.1 - tH * w.1.1 + C.R) / (2 * C.R)
      have hptH : advance e (negPt w.1) tH = advance (C.segOut .horiz w.1).startPoint (C.segOut .horiz w.1).tangent sH := by
        apply Prod.ext
        · dsimp [advance, negPt, segOut, Mirror.tangent, sH]
          have : (C.R - -C.R) = 2 * C.R := by ring
          rw [this, div_mul_cancel₀ _ (by linarith)]; ring
        · dsimp [advance, negPt, segOut, Mirror.tangent, y_in] at hy_at ⊢; linarith
      have hcH : cross (negPt w.1) (C.segOut .horiz w.1).tangent ≠ 0 := by
        rw [cross_negPt_left]; exact neg_ne_zero.mpr (C.cross_segOut_ne_zero .horiz w)
      have hsol := solve_intersection (r := ⟨e, negPt w.1⟩) (m := C.segOut .horiz w.1) hptH hcH
      exact hnone .horiz ⟨hcH, hsol.1 ▸ htH_pos,
        hsol.2 ▸ div_pos (by linarith) (by linarith),
        hsol.2 ▸ (div_lt_one (by linarith)).mpr (by linarith)⟩
  let cands := Finset.univ.filter (fun γ : Wall C.n ↦ C.hitsBwd e w γ)
  obtain ⟨γ₀, hγ₀⟩ := hex
  obtain ⟨α, hαmem, hαmin⟩ := cands.exists_min_image (fun γ ↦ rTime ⟨e, negPt w.1⟩ (C.segOut γ w.1))
    ⟨γ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hγ₀⟩⟩
  exact ⟨α, (Finset.mem_filter.mp hαmem).2, fun γ hγ ↦ hαmin γ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hγ⟩)⟩

-- Lemma: given mirrorEnd i b and its firstFwd β, there exists z ∈ (0, len (.mirror i, w)) \ Fm
-- whose firstFwd is ALSO β!
lemma exists_near_mirrorEnd_firstFwd (i : Fin C.n) (b : Bool) (w : C.Dir) {β : Wall C.n}
    (hβ : C.firstFwd (C.mirrorEnd i b) w β) :
    ∃ z : ℝ, 0 < z ∧ z < C.len (.mirror i, w) ∧ z ∉ C.Fm (.mirror i, w) ∧
      C.firstFwd (C.outPt (.mirror i, w) z) w β := by
  let u_e : ℝ := if b then 0 else C.len (.mirror i, w)
  have hu_pt : C.outPt (.mirror i, w) u_e = C.mirrorEnd i b := by
    cases b
    · dsimp [u_e, outPt, segOut, mirrorEnd]
      rw [div_self (ne_of_gt (C.len_pos _))]
      apply Prod.ext <;> (dsimp [advance, Mirror.tangent]; ring)
    · dsimp [u_e, outPt, segOut, mirrorEnd]; rw [zero_div, advance_zero]
  let t_of (γ : Wall C.n) (x : ℝ) := rTime ⟨C.outPt (.mirror i, w) x, w.1⟩ (C.segIn γ w.1)
  let s_of (γ : Wall C.n) (x : ℝ) := rParam ⟨C.outPt (.mirror i, w) x, w.1⟩ (C.segIn γ w.1)
  have hUβ : ∃ δ > 0, ∀ x ∈ Set.Ioo (u_e - δ) (u_e + δ), C.hitsFwd (C.outPt (.mirror i, w) x) w β := by
    let Uβ := {x : ℝ | 0 < t_of β x} ∩ {x : ℝ | 0 < s_of β x} ∩ {x : ℝ | s_of β x < 1}
    have hopen : IsOpen Uβ :=
      ((isOpen_lt continuous_const (C.continuous_rTime_outPt (.mirror i, w) β)).inter
        (isOpen_lt continuous_const (C.continuous_rParam_outPt (.mirror i, w) β))).inter
        (isOpen_lt (C.continuous_rParam_outPt (.mirror i, w) β) continuous_const)
    have hmem : u_e ∈ Uβ := by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · change 0 < t_of β u_e; dsimp [t_of]; rw [hu_pt]; exact hβ.1.2.1
      · change 0 < s_of β u_e; dsimp [s_of]; rw [hu_pt]; exact hβ.1.2.2.1
      · change s_of β u_e < 1; dsimp [s_of]; rw [hu_pt]; exact hβ.1.2.2.2
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen u_e hmem
    refine ⟨δ, hδ, fun x hx ↦ ?_⟩
    have hxm : x ∈ Uβ := hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    exact ⟨C.cross_segIn_ne_zero β w, hxm.1.1, hxm.1.2, hxm.2⟩
  have hUγ : ∀ γ : Wall C.n, ∃ δ > 0, ∀ x ∈ Set.Ioo (u_e - δ) (u_e + δ),
      C.hitsFwd (C.outPt (.mirror i, w) x) w γ → t_of β x ≤ t_of γ x := by
    intro γ
    by_cases hγβ : γ = β
    · subst hγβ; exact ⟨1, zero_lt_one, fun _ _ _ ↦ le_rfl⟩
    · by_cases h1 : t_of β u_e < t_of γ u_e
      · have hopen := isOpen_lt (C.continuous_rTime_outPt (.mirror i, w) β) (C.continuous_rTime_outPt (.mirror i, w) γ)
        obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen u_e h1
        exact ⟨δ, hδ, fun x hx _ ↦ (hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)).le⟩
      · by_cases h2 : t_of γ u_e < 0
        · have hopen : IsOpen {x : ℝ | t_of γ x < 0} := isOpen_lt (C.continuous_rTime_outPt (.mirror i, w) γ) continuous_const
          obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen u_e h2
          exact ⟨δ, hδ, fun x hx hhit ↦ absurd hhit.2.1 (not_lt.mpr (hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)).le)⟩
        · by_cases h3 : s_of γ u_e < 0
          · have hopen : IsOpen {x : ℝ | s_of γ x < 0} := isOpen_lt (C.continuous_rParam_outPt (.mirror i, w) γ) continuous_const
            obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen u_e h3
            exact ⟨δ, hδ, fun x hx hhit ↦ absurd hhit.2.2.1 (not_lt.mpr (hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)).le)⟩
          · by_cases h4 : 1 < s_of γ u_e
            · have hopen : IsOpen {x : ℝ | 1 < s_of γ x} := isOpen_lt continuous_const (C.continuous_rParam_outPt (.mirror i, w) γ)
              obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen u_e h4
              exact ⟨δ, hδ, fun x hx hhit ↦ absurd hhit.2.2.2 (not_lt.mpr (hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)).le)⟩
            · push Not at h1 h2 h3 h4
              by_cases hgi : γ = .mirror i
              · subst hgi
                refine ⟨1, zero_lt_one, fun x _ hhit ↦ ?_⟩
                exfalso
                have htx : t_of (.mirror i) x = 0 := by
                  dsimp [t_of, rTime, outPt, segOut, segIn, cross, displacement, advance]
                  have hnum : ((C.mirrors i).startPoint.1 - ((C.mirrors i).startPoint.1 +
                      x / C.len (.mirror i, w) * (C.mirrors i).tangent.1)) * (C.mirrors i).tangent.2 -
                      ((C.mirrors i).startPoint.2 - ((C.mirrors i).startPoint.2 +
                      x / C.len (.mirror i, w) * (C.mirrors i).tangent.2)) * (C.mirrors i).tangent.1 = 0 := by ring
                  rw [hnum, zero_div]
                exact (ne_of_gt hhit.2.1) htx
              · exfalso
                have hit_pt : advance (C.mirrorEnd i b) w.1 (t_of γ u_e) =
                    advance (C.segIn γ w.1).startPoint (C.segIn γ w.1).tangent (s_of γ u_e) := by
                  rw [← hu_pt]; exact intersection_at_time (r := ⟨C.outPt (.mirror i, w) u_e, w.1⟩) (m := C.segIn γ w.1) (C.cross_segIn_ne_zero γ w)
                rcases eq_or_lt_of_le h2 with ht0 | htpos
                · rw [← ht0, advance_zero] at hit_pt
                  have hb_end := C.mirrorEnd_in_box i b
                  have hR := C.R_pos
                  cases γ with
                  | mirror j =>
                    have hij : i ≠ j := fun h ↦ hgi (congrArg Wall.mirror h.symm)
                    exact Set.disjoint_left.mp (C.hdisj i j hij) (C.mirrorEnd_in_closedSeg i b) ⟨s_of (.mirror j) u_e, h3, h4, hit_pt⟩
                  | vert =>
                    have hx := congrArg Prod.fst hit_pt; dsimp [segIn, advance, Mirror.tangent] at hx
                    have : (C.mirrorEnd i b).1 = if 0 < w.1.1 then C.R else -C.R := by linarith
                    have h1' := hb_end.1; rw [this] at h1'; split_ifs at h1' <;> simp [abs_neg, abs_of_pos hR] at h1'
                  | horiz =>
                    have hy := congrArg Prod.snd hit_pt; dsimp [segIn, advance, Mirror.tangent] at hy
                    have : (C.mirrorEnd i b).2 = if 0 < w.1.2 then C.R else -C.R := by linarith
                    have h2' := hb_end.2; rw [this] at h2'; split_ifs at h2' <;> simp [abs_neg, abs_of_pos hR] at h2'
                · rcases eq_or_lt_of_le h3 with hs0 | hs0pos
                  · rw [← hs0, advance_zero] at hit_pt
                    exact C.no_Psing_hit_fwd (C.mirrorEnd_in_Psing i b) w (C.segIn_endpoints_in_Psing γ w).1 htpos hit_pt
                  · rcases eq_or_lt_of_le h4 with hs1 | hs1lt
                    · rw [hs1] at hit_pt
                      have hend : advance (C.segIn γ w.1).startPoint (C.segIn γ w.1).tangent 1 = (C.segIn γ w.1).endPoint := by
                        apply Prod.ext <;> (dsimp [advance, Mirror.tangent]; ring)
                      rw [hend] at hit_pt
                      exact C.no_Psing_hit_fwd (C.mirrorEnd_in_Psing i b) w (C.segIn_endpoints_in_Psing γ w).2 htpos hit_pt
                    · have hhitγ : C.hitsFwd (C.mirrorEnd i b) w γ := by
                        refine ⟨C.cross_segIn_ne_zero γ w, ?_, ?_, ?_⟩
                        · dsimp [t_of] at htpos; rwa [hu_pt] at htpos
                        · dsimp [s_of] at hs0pos; rwa [hu_pt] at hs0pos
                        · dsimp [s_of] at hs1lt; rwa [hu_pt] at hs1lt
                      have hle := hβ.2 γ hhitγ
                      dsimp [t_of] at h1; rw [hu_pt] at h1
                      have hteq : rTime ⟨C.mirrorEnd i b, w.1⟩ (C.segIn β w.1) = rTime ⟨C.mirrorEnd i b, w.1⟩ (C.segIn γ w.1) :=
                        le_antisymm hle h1
                      have heq : advance (C.segIn β w.1).startPoint (C.segIn β w.1).tangent (rParam ⟨C.mirrorEnd i b, w.1⟩ (C.segIn β w.1)) =
                          advance (C.segIn γ w.1).startPoint (C.segIn γ w.1).tangent (rParam ⟨C.mirrorEnd i b, w.1⟩ (C.segIn γ w.1)) := by
                        rw [← intersection_at_time hβ.1.1, ← intersection_at_time hhitγ.1, hteq]
                      exact C.segIn_open_disjoint (Ne.symm hγβ) ⟨hβ.1.2.2.1, hβ.1.2.2.2⟩ ⟨hhitγ.2.2.1, hhitγ.2.2.2⟩ heq
  obtain ⟨δβ, hδβ, hUβ_spec⟩ := hUβ
  choose δγ hδγ hUγ_spec using hUγ
  have hneW : (Finset.univ : Finset (Wall C.n)).Nonempty := ⟨.vert, Finset.mem_univ _⟩
  obtain ⟨γ_min, _, hγ_min⟩ := Finset.univ.exists_min_image δγ hneW
  let δ := min (min δβ (δγ γ_min)) (C.len (.mirror i, w) / 2)
  have hδ : 0 < δ := lt_min (lt_min hδβ (hδγ γ_min)) (half_pos (C.len_pos _))
  -- Pick z ∈ (0, δ) (if b) or (L - δ, L) (if !b) avoiding the finite set Fm!
  have hex_z : ∃ z : ℝ, 0 < z ∧ z < C.len (.mirror i, w) ∧ z ∉ C.Fm (.mirror i, w) ∧
      z ∈ Set.Ioo (u_e - δ) (u_e + δ) := by
    cases b
    · have hinf : (Set.Ioo (C.len (.mirror i, w) - δ) (C.len (.mirror i, w))).Infinite :=
        Set.Ioo_infinite (by linarith)
      obtain ⟨z, hzI, hzF⟩ := (hinf.sdiff (C.Fm (.mirror i, w)).finite_toSet).nonempty
      refine ⟨z, ?_, hzI.2, hzF, ?_, ?_⟩
      · have : δ ≤ C.len (.mirror i, w) / 2 := min_le_right _ _; linarith [hzI.1, C.len_pos (.mirror i, w)]
      · dsimp [u_e]; exact hzI.1
      · dsimp [u_e]; linarith [hzI.2]
    · have hinf : (Set.Ioo (0 : ℝ) δ).Infinite := Set.Ioo_infinite hδ
      obtain ⟨z, hzI, hzF⟩ := (hinf.sdiff (C.Fm (.mirror i, w)).finite_toSet).nonempty
      refine ⟨z, hzI.1, ?_, hzF, ?_, ?_⟩
      · have : δ ≤ C.len (.mirror i, w) / 2 := min_le_right _ _; linarith [hzI.2, C.len_pos (.mirror i, w)]
      · dsimp [u_e]; linarith [hzI.1]
      · dsimp [u_e]; linarith [hzI.2]
  obtain ⟨z, hz0, hzL, hzF, hzI⟩ := hex_z
  have hδle_β : δ ≤ δβ := le_trans (min_le_left _ _) (min_le_left _ _)
  refine ⟨z, hz0, hzL, hzF, hUβ_spec z ⟨by linarith [hzI.1], by linarith [hzI.2]⟩, fun γ hγ ↦ ?_⟩
  have hδle_γ : δ ≤ δγ γ := le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (hγ_min γ (Finset.mem_univ γ)))
  exact hUγ_spec γ z ⟨by linarith [hzI.1], by linarith [hzI.2]⟩ hγ

-- Lemma: given mirrorEnd i true (startPoint), its firstBwd α and firstFwd β,
-- there exist y₁, y₂ ∈ (0, len (α, w)) \ Fm (α, w) hitting (.mirror i) and β respectively!
lemma exists_two_sides_of_mirrorStart (i : Fin C.n) (w : C.Dir) {α β : Wall C.n}
    (hα : C.firstBwd (C.mirrorEnd i true) w α) (hβ : C.firstFwd (C.mirrorEnd i true) w β) :
    (∃ y₁ : ℝ, 0 < y₁ ∧ y₁ < C.len (α, w) ∧ y₁ ∉ C.Fm (α, w) ∧
      C.firstFwd (C.outPt (α, w) y₁) w (.mirror i)) ∧
    (∃ y₂ : ℝ, 0 < y₂ ∧ y₂ < C.len (α, w) ∧ y₂ ∉ C.Fm (α, w) ∧
      C.firstFwd (C.outPt (α, w) y₂) w β) := by
  set e := C.mirrorEnd i true
  have he_sing := C.mirrorEnd_in_Psing i true
  have he_box := C.mirrorEnd_in_box i true
  have hR := C.R_pos
  set t_bwd := rTime ⟨e, negPt w.1⟩ (C.segOut α w.1)
  set s_bwd := rParam ⟨e, negPt w.1⟩ (C.segOut α w.1)
  set u_bwd := s_bwd * C.len (α, w)
  have hu0 : 0 < u_bwd := mul_pos hα.1.2.2.1 (C.len_pos _)
  have huL : u_bwd < C.len (α, w) := mul_lt_of_lt_one_left (C.len_pos _) hα.1.2.2.2
  have hq_pt : advance (C.outPt (α, w) u_bwd) w.1 t_bwd = e := by
    have hr := intersection_at_time hα.1.1
    change advance e (negPt w.1) t_bwd = advance (C.segOut α w.1).startPoint (C.segOut α w.1).tangent s_bwd at hr
    have hq : C.outPt (α, w) u_bwd = advance e (negPt w.1) t_bwd := by
      rw [hr]; dsimp [outPt, u_bwd]; rw [mul_div_cancel_right₀ _ (ne_of_gt (C.len_pos _))]
    rw [hq]; apply Prod.ext <;> (dsimp [advance, negPt]; ring)
  set t_fwd := rTime ⟨e, w.1⟩ (C.segIn β w.1)
  let t_of (γ : Wall C.n) (x : ℝ) := rTime ⟨C.outPt (α, w) x, w.1⟩ (C.segIn γ w.1)
  let s_of (γ : Wall C.n) (x : ℝ) := rParam ⟨C.outPt (α, w) x, w.1⟩ (C.segIn γ w.1)
  -- At u_bwd: time to mirror i is t_bwd > 0 and param on mirror i is 0
  have hti_at : t_of (.mirror i) u_bwd = t_bwd ∧ s_of (.mirror i) u_bwd = 0 := by
    have hsol := solve_intersection (r := ⟨C.outPt (α, w) u_bwd, w.1⟩) (m := C.mirrors i)
      (by rw [hq_pt, advance_zero]; rfl) (C.hv₀.2.2.1 w.1 w.2 i)
    exact ⟨hsol.1.symm, hsol.2.symm⟩
  -- At u_bwd: time to β is t_bwd + t_fwd and param on β is s_β ∈ (0, 1)
  have htβ_at : t_of β u_bwd = t_bwd + t_fwd ∧ 0 < s_of β u_bwd ∧ s_of β u_bwd < 1 := by
    have hptβ : advance (C.outPt (α, w) u_bwd) w.1 (t_bwd + t_fwd) =
        advance (C.segIn β w.1).startPoint (C.segIn β w.1).tangent (rParam ⟨e, w.1⟩ (C.segIn β w.1)) := by
      rw [← advance_add, hq_pt]; exact intersection_at_time hβ.1.1
    have hsol := solve_intersection (r := ⟨C.outPt (α, w) u_bwd, w.1⟩) (m := C.segIn β w.1)
      hptβ (C.cross_segIn_ne_zero β w)
    exact ⟨hsol.1.symm, by change 0 < rParam _ _; rw [← hsol.2]; exact hβ.1.2.2.1, by change rParam _ _ < 1; rw [← hsol.2]; exact hβ.1.2.2.2⟩
  -- Note α ≠ .mirror i (since e is startPoint of mirror i, whereas t_bwd > 0 and cross w tangent ≠ 0)
  have hα_ne_i : α ≠ .mirror i := by
    intro h; subst h
    have h0 : t_of (.mirror i) u_bwd = 0 := by
      dsimp [t_of, rTime, outPt, segOut, segIn, cross, displacement, advance]
      have hnum : ((C.mirrors i).startPoint.1 - ((C.mirrors i).startPoint.1 +
          u_bwd / C.len (.mirror i, w) * (C.mirrors i).tangent.1)) * (C.mirrors i).tangent.2 -
          ((C.mirrors i).startPoint.2 - ((C.mirrors i).startPoint.2 +
          u_bwd / C.len (.mirror i, w) * (C.mirrors i).tangent.2)) * (C.mirrors i).tangent.1 = 0 := by ring
      rw [hnum, zero_div]
    linarith [hti_at.1, hα.1.2.1]
  -- Helper: any γ ≠ .mirror i cannot block (q', e] (i.e. t_γ u_bwd ∈ [0, t_bwd] with s_γ ∈ [0, 1] is impossible,
  -- except α = .mirror k where t_α ≡ 0)
  have hnot_block_bwd : ∀ γ : Wall C.n, γ ≠ .mirror i → γ ≠ α →
      t_bwd < t_of γ u_bwd ∨ t_of γ u_bwd < 0 ∨ s_of γ u_bwd < 0 ∨ 1 < s_of γ u_bwd := by
    intro γ hγi hγα
    by_contra h; push Not at h
    rcases h with ⟨h1, h2, h3, h4⟩
    have hit_pt : advance (C.outPt (α, w) u_bwd) w.1 (t_of γ u_bwd) =
        advance (C.segIn γ w.1).startPoint (C.segIn γ w.1).tangent (s_of γ u_bwd) :=
      intersection_at_time (r := ⟨C.outPt (α, w) u_bwd, w.1⟩) (m := C.segIn γ w.1) (C.cross_segIn_ne_zero γ w)
    rcases eq_or_lt_of_le h2 with ht0 | htpos
    · rw [← ht0, advance_zero] at hit_pt
      have hbox := C.outPt_in_box_open hu0 huL
      cases α with
      | mirror k =>
        cases γ with
        | mirror j =>
          exact Set.disjoint_left.mp (C.hdisj k j (fun h ↦ hγα (congrArg Wall.mirror h.symm)))
            ⟨u_bwd / C.len (.mirror k, w), (div_pos hu0 (C.len_pos _)).le, ((div_lt_one (C.len_pos _)).mpr huL).le, rfl⟩
            ⟨s_of (.mirror j) u_bwd, h3, h4, hit_pt⟩
        | vert =>
          have hm := (hbox.2.2.2.2.2 k rfl).1
          have hx := congrArg Prod.fst hit_pt; dsimp [segIn, advance, Mirror.tangent] at hx
          have : (C.outPt (.mirror k, w) u_bwd).1 = if 0 < w.1.1 then C.R else -C.R := by linarith
          rw [this] at hm; split_ifs at hm <;> simp [abs_neg, abs_of_pos hR] at hm
        | horiz =>
          have hm := (hbox.2.2.2.2.2 k rfl).2
          have hy := congrArg Prod.snd hit_pt; dsimp [segIn, advance, Mirror.tangent] at hy
          have : (C.outPt (.mirror k, w) u_bwd).2 = if 0 < w.1.2 then C.R else -C.R := by linarith
          rw [this] at hm; split_ifs at hm <;> simp [abs_neg, abs_of_pos hR] at hm
      | vert =>
        cases γ with
        | mirror j =>
          have hseg := mirror_seg_in_box C.mirrors C.source j h3 h4
          have hv := (hbox.2.2.2.1 rfl).2
          have h1' := hseg.1; change |(advance (C.mirrors j).startPoint (C.mirrors j).tangent (s_of (.mirror j) u_bwd)).1| < C.R at h1'
          change C.outPt (.vert, w) u_bwd = advance (C.mirrors j).startPoint (C.mirrors j).tangent (s_of (.mirror j) u_bwd) at hit_pt
          rw [← hit_pt, hv] at h1'; split_ifs at h1' <;> simp [abs_neg, abs_of_pos hR] at h1'
        | vert => exact hγα rfl
        | horiz =>
          have hv := (hbox.2.2.2.1 rfl).1
          have hy := congrArg Prod.snd hit_pt; dsimp [segIn, advance, Mirror.tangent] at hy
          have : (C.outPt (.vert, w) u_bwd).2 = if 0 < w.1.2 then C.R else -C.R := by linarith
          rw [this] at hv; split_ifs at hv <;> simp [abs_neg, abs_of_pos hR] at hv
      | horiz =>
        cases γ with
        | mirror j =>
          have hseg := mirror_seg_in_box C.mirrors C.source j h3 h4
          have hh := (hbox.2.2.2.2.1 rfl).2
          have h2' := hseg.2; change |(advance (C.mirrors j).startPoint (C.mirrors j).tangent (s_of (.mirror j) u_bwd)).2| < C.R at h2'
          change C.outPt (.horiz, w) u_bwd = advance (C.mirrors j).startPoint (C.mirrors j).tangent (s_of (.mirror j) u_bwd) at hit_pt
          rw [← hit_pt, hh] at h2'; split_ifs at h2' <;> simp [abs_neg, abs_of_pos hR] at h2'
        | vert =>
          have hh := (hbox.2.2.2.2.1 rfl).1
          have hx := congrArg Prod.fst hit_pt; dsimp [segIn, advance, Mirror.tangent] at hx
          have : (C.outPt (.horiz, w) u_bwd).1 = if 0 < w.1.1 then C.R else -C.R := by linarith
          rw [this] at hh; split_ifs at hh <;> simp [abs_neg, abs_of_pos hR] at hh
        | horiz => exact hγα rfl
    · rcases eq_or_lt_of_le h1 with hteq | htlt
      · -- t_γ u_bwd = t_bwd: e lies on closedSeg (segIn γ w) with γ ≠ .mirror i!
        rw [hteq, hq_pt] at hit_pt
        cases γ with
        | mirror j =>
          exact Set.disjoint_left.mp (C.hdisj i j (fun h ↦ hγi (congrArg Wall.mirror h.symm)))
            (C.mirrorEnd_in_closedSeg i true) ⟨s_of (.mirror j) u_bwd, h3, h4, hit_pt⟩
        | vert =>
          have hx := congrArg Prod.fst hit_pt; dsimp [segIn, advance, Mirror.tangent] at hx
          have : e.1 = if 0 < w.1.1 then C.R else -C.R := by linarith
          have h1' := he_box.1; rw [this] at h1'; split_ifs at h1' <;> simp [abs_neg, abs_of_pos hR] at h1'
        | horiz =>
          have hy := congrArg Prod.snd hit_pt; dsimp [segIn, advance, Mirror.tangent] at hy
          have : e.2 = if 0 < w.1.2 then C.R else -C.R := by linarith
          have h2' := he_box.2; rw [this] at h2'; split_ifs at h2' <;> simp [abs_neg, abs_of_pos hR] at h2'
      · -- 0 < t_γ u_bwd < t_bwd: backward ray from e hits segIn γ w at time t_bwd - t_γ ∈ (0, t_bwd)!
        have hrev : advance e (negPt w.1) (t_bwd - t_of γ u_bwd) =
            advance (C.segIn γ w.1).startPoint (C.segIn γ w.1).tangent (s_of γ u_bwd) := by
          rw [← hq_pt, advance_negPt_sub, show t_bwd - (t_bwd - t_of γ u_bwd) = t_of γ u_bwd by ring, hit_pt]
        rcases eq_or_lt_of_le h3 with hs0 | hs0pos
        · rw [← hs0, advance_zero] at hrev
          exact C.no_Psing_hit_bwd he_sing w (C.segIn_endpoints_in_Psing γ w).1 (sub_pos.mpr htlt) hrev
        · rcases eq_or_lt_of_le h4 with hs1 | hs1lt
          · rw [hs1] at hrev
            have hend : advance (C.segIn γ w.1).startPoint (C.segIn γ w.1).tangent 1 = (C.segIn γ w.1).endPoint := by
              apply Prod.ext <;> (dsimp [advance, Mirror.tangent]; ring)
            rw [hend] at hrev
            exact C.no_Psing_hit_bwd he_sing w (C.segIn_endpoints_in_Psing γ w).2 (sub_pos.mpr htlt) hrev
          · -- 0 < s_γ < 1: check open segment (q', e) stays strictly inside (-R, R)^2, so γ must be a mirror!
            have hout := (C.outPt_in_box_open hu0 huL).2.2.1 (t_of γ u_bwd) htpos
            have he1 := he_box.1; have he2 := he_box.2; rw [abs_lt] at he1 he2
            have hw := C.hv₀.2.1 w.1 w.2
            have hpt_x : (advance (C.outPt (α, w) u_bwd) w.1 (t_of γ u_bwd)).1 = e.1 - (t_bwd - t_of γ u_bwd) * w.1.1 := by
              have := congrArg Prod.fst hq_pt; dsimp [advance] at this ⊢; linarith
            have hpt_y : (advance (C.outPt (α, w) u_bwd) w.1 (t_of γ u_bwd)).2 = e.2 - (t_bwd - t_of γ u_bwd) * w.1.2 := by
              have := congrArg Prod.snd hq_pt; dsimp [advance] at this ⊢; linarith
            have hbox_pt : |(advance (C.outPt (α, w) u_bwd) w.1 (t_of γ u_bwd)).1| < C.R ∧
                |(advance (C.outPt (α, w) u_bwd) w.1 (t_of γ u_bwd)).2| < C.R := by
              constructor
              · rw [abs_lt]; rcases lt_or_gt_of_ne hw.1 with hlt | hgt
                · exact ⟨by nlinarith, hout.2.1 hlt⟩
                · exact ⟨hout.1 hgt, by nlinarith⟩
              · rw [abs_lt]; rcases lt_or_gt_of_ne hw.2 with hlt | hgt
                · exact ⟨by nlinarith, hout.2.2.2 hlt⟩
                · exact ⟨hout.2.2.1 hgt, by nlinarith⟩
            cases γ with
            | mirror j =>
              have hc : cross (negPt w.1) (C.mirrors j).tangent ≠ 0 := by
                rw [cross_negPt_left]; exact neg_ne_zero.mpr (C.hv₀.2.2.1 w.1 w.2 j)
              have hsol := solve_intersection (r := ⟨e, negPt w.1⟩) (m := C.mirrors j) hrev hc
              have hhb : C.hitsBwd e w (.mirror j) :=
                ⟨hc, hsol.1 ▸ sub_pos.mpr htlt, hsol.2 ▸ hs0pos, hsol.2 ▸ hs1lt⟩
              have hle := hα.2 (.mirror j) hhb
              change t_bwd ≤ rTime ⟨e, negPt w.1⟩ (C.mirrors j) at hle
              rw [← hsol.1] at hle; linarith
            | vert =>
              have hx := congrArg Prod.fst hit_pt; dsimp [segIn, advance, Mirror.tangent] at hx
              rw [sub_self, mul_zero, add_zero] at hx
              have : (advance (C.outPt (α, w) u_bwd) w.1 (t_of .vert u_bwd)).1 = if 0 < w.1.1 then C.R else -C.R := hx
              have h1' := hbox_pt.1; rw [this] at h1'; split_ifs at h1' <;> simp [abs_neg, abs_of_pos hR] at h1'
            | horiz =>
              have hy := congrArg Prod.snd hit_pt; dsimp [segIn, advance, Mirror.tangent] at hy
              rw [sub_self, mul_zero, add_zero] at hy
              have : (advance (C.outPt (α, w) u_bwd) w.1 (t_of .horiz u_bwd)).2 = if 0 < w.1.2 then C.R else -C.R := hy
              have h2' := hbox_pt.2; rw [this] at h2'; split_ifs at h2' <;> simp [abs_neg, abs_of_pos hR] at h2'
  have hα_gt_bwd : (α = .vert ∨ α = .horiz) → t_bwd < t_of α u_bwd := by
    intro hvh
    have hbox := C.outPt_in_box_open hu0 huL
    have hw := C.hv₀.2.1 w.1 w.2
    have h1' := he_box.1; have h2' := he_box.2; rw [abs_lt] at h1' h2'
    rcases hvh with rfl | rfl
    · have hvx := (hbox.2.2.2.1 rfl).2
      have hit := intersection_at_time (r := ⟨C.outPt (.vert, w) u_bwd, w.1⟩) (m := C.segIn .vert w.1) (C.cross_segIn_ne_zero .vert w)
      have hx := congrArg Prod.fst hit
      change (C.outPt (.vert, w) u_bwd).1 + t_of .vert u_bwd * w.1.1 =
        (if 0 < w.1.1 then C.R else -C.R) + _ * ((if 0 < w.1.1 then C.R else -C.R) - (if 0 < w.1.1 then C.R else -C.R)) at hx
      rw [sub_self, mul_zero, add_zero, hvx] at hx
      have hqx := congrArg Prod.fst hq_pt; dsimp [advance] at hqx; rw [hvx] at hqx
      rcases lt_or_gt_of_ne hw.1 with hlt | hgt
      · simp only [not_lt.mpr hlt.le, ↓reduceIte] at hx hqx; nlinarith
      · simp only [hgt, ↓reduceIte] at hx hqx; nlinarith
    · have hhy := (hbox.2.2.2.2.1 rfl).2
      have hit := intersection_at_time (r := ⟨C.outPt (.horiz, w) u_bwd, w.1⟩) (m := C.segIn .horiz w.1) (C.cross_segIn_ne_zero .horiz w)
      have hy := congrArg Prod.snd hit
      change (C.outPt (.horiz, w) u_bwd).2 + t_of .horiz u_bwd * w.1.2 =
        (if 0 < w.1.2 then C.R else -C.R) + _ * ((if 0 < w.1.2 then C.R else -C.R) - (if 0 < w.1.2 then C.R else -C.R)) at hy
      rw [sub_self, mul_zero, add_zero, hhy] at hy
      have hqy := congrArg Prod.snd hq_pt; dsimp [advance] at hqy; rw [hhy] at hqy
      rcases lt_or_gt_of_ne hw.2 with hlt | hgt
      · simp only [not_lt.mpr hlt.le, ↓reduceIte] at hy hqy; nlinarith
      · simp only [hgt, ↓reduceIte] at hy hqy; nlinarith
  have hα_not_block_fwd : (α = .vert ∨ α = .horiz) → α ≠ β →
      t_bwd + t_fwd < t_of α u_bwd ∨ s_of α u_bwd < 0 ∨ 1 < s_of α u_bwd := by
    intro hvh hαβ
    by_contra h; push Not at h
    rcases h with ⟨h1, h2, h3⟩
    have hlt_bwd := hα_gt_bwd hvh
    have hshift : advance e w.1 (t_of α u_bwd - t_bwd) =
        advance (C.segIn α w.1).startPoint (C.segIn α w.1).tangent (s_of α u_bwd) := by
      rw [← hq_pt, advance_add, show t_bwd + (t_of α u_bwd - t_bwd) = t_of α u_bwd by ring]
      exact intersection_at_time (r := ⟨C.outPt (α, w) u_bwd, w.1⟩) (m := C.segIn α w.1) (C.cross_segIn_ne_zero α w)
    rcases eq_or_lt_of_le h2 with hs0 | hs0pos
    · rw [← hs0, advance_zero] at hshift
      exact C.no_Psing_hit_fwd he_sing w (C.segIn_endpoints_in_Psing α w).1 (sub_pos.mpr hlt_bwd) hshift
    · rcases eq_or_lt_of_le h3 with hs1 | hs1lt
      · rw [hs1] at hshift
        have hend : advance (C.segIn α w.1).startPoint (C.segIn α w.1).tangent 1 = (C.segIn α w.1).endPoint := by
          apply Prod.ext <;> (dsimp [advance, Mirror.tangent]; ring)
        rw [hend] at hshift
        exact C.no_Psing_hit_fwd he_sing w (C.segIn_endpoints_in_Psing α w).2 (sub_pos.mpr hlt_bwd) hshift
      · have hsol := solve_intersection (r := ⟨e, w.1⟩) (m := C.segIn α w.1) hshift (C.cross_segIn_ne_zero α w)
        have hhit : C.hitsFwd e w α := ⟨C.cross_segIn_ne_zero α w, hsol.1 ▸ sub_pos.mpr hlt_bwd, hsol.2 ▸ hs0pos, hsol.2 ▸ hs1lt⟩
        have hle := hβ.2 α hhit
        have hteq : t_fwd = t_of α u_bwd - t_bwd := le_antisymm (hsol.1 ▸ hle) (by linarith)
        have heq : advance (C.segIn β w.1).startPoint (C.segIn β w.1).tangent (rParam ⟨e, w.1⟩ (C.segIn β w.1)) =
            advance (C.segIn α w.1).startPoint (C.segIn α w.1).tangent (s_of α u_bwd) := by
          rw [← intersection_at_time hβ.1.1, ← hshift]; change advance e w.1 t_fwd = _; rw [hteq]
        exact C.segIn_open_disjoint (Ne.symm hαβ) ⟨hβ.1.2.2.1, hβ.1.2.2.2⟩ ⟨hs0pos, hs1lt⟩ heq
  -- Affine formula for s_i(x) * len = ε_i * x + c_i
  obtain ⟨ε_i, c_i, hε_i, haff_i⟩ := C.affine_param_fwd α (.mirror i) w
  have hci_eq : ε_i * u_bwd + c_i = 0 := by
    have := haff_i u_bwd; change s_of (.mirror i) u_bwd * _ = _ at this; rw [hti_at.2, zero_mul] at this; exact this.symm
  have hs_i_sign : ∀ η : ℝ, s_of (.mirror i) (u_bwd + ε_i * η) = η / C.len (.mirror i, C.nextDir (.mirror i) w) := by
    intro η
    have h1 := haff_i (u_bwd + ε_i * η)
    change s_of (.mirror i) (u_bwd + ε_i * η) * C.len (.mirror i, C.nextDir (.mirror i) w) = ε_i * (u_bwd + ε_i * η) + c_i at h1
    have hεsq : ε_i * ε_i = 1 := by rcases hε_i with rfl | rfl <;> norm_num
    have hrhs : ε_i * (u_bwd + ε_i * η) + c_i = η := by
      calc ε_i * (u_bwd + ε_i * η) + c_i = (ε_i * u_bwd + c_i) + (ε_i * ε_i) * η := by ring
        _ = 0 + 1 * η := by rw [hci_eq, hεsq]
        _ = η := by ring
    rw [hrhs] at h1
    exact (eq_div_iff (ne_of_gt (C.len_pos _))).mpr h1
  -- Build BOTH sides y₁ (hitting .mirror i) and y₂ (hitting β)
  constructor
  · -- Side 1: y₁ = u_bwd + ε_i * η with tiny η > 0 (hits .mirror i first!)
    have hUγ : ∀ γ : Wall C.n, ∃ δ > 0, ∀ x ∈ Set.Ioo (u_bwd - δ) (u_bwd + δ),
        C.hitsFwd (C.outPt (α, w) x) w γ → t_of (.mirror i) x ≤ t_of γ x := by
      intro γ
      by_cases hγi : γ = .mirror i
      · subst hγi; exact ⟨1, zero_lt_one, fun _ _ _ ↦ le_rfl⟩
      · by_cases hγα : γ = α
        · subst γ
          cases α with
          | mirror k =>
            refine ⟨1, zero_lt_one, fun x _ hhit ↦ ?_⟩; exfalso
            have htx : t_of (.mirror k) x = 0 := by
              dsimp [t_of, rTime, outPt, segOut, segIn, cross, displacement, advance]
              have hnum : ((C.mirrors k).startPoint.1 - ((C.mirrors k).startPoint.1 +
                  x / C.len (.mirror k, w) * (C.mirrors k).tangent.1)) * (C.mirrors k).tangent.2 -
                  ((C.mirrors k).startPoint.2 - ((C.mirrors k).startPoint.2 +
                  x / C.len (.mirror k, w) * (C.mirrors k).tangent.2)) * (C.mirrors k).tangent.1 = 0 := by ring
              rw [hnum, zero_div]
            exact (ne_of_gt hhit.2.1) htx
          | vert =>
            have hlt : t_of (.mirror i) u_bwd < t_of .vert u_bwd := hti_at.1.symm ▸ hα_gt_bwd (Or.inl rfl)
            have hopen := isOpen_lt (C.continuous_rTime_outPt (.vert, w) (.mirror i)) (C.continuous_rTime_outPt (.vert, w) .vert)
            obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen u_bwd hlt
            exact ⟨δ, hδ, fun x hx _ ↦ (hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)).le⟩
          | horiz =>
            have hlt : t_of (.mirror i) u_bwd < t_of .horiz u_bwd := hti_at.1.symm ▸ hα_gt_bwd (Or.inr rfl)
            have hopen := isOpen_lt (C.continuous_rTime_outPt (.horiz, w) (.mirror i)) (C.continuous_rTime_outPt (.horiz, w) .horiz)
            obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen u_bwd hlt
            exact ⟨δ, hδ, fun x hx _ ↦ (hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)).le⟩
        · rcases hnot_block_bwd γ hγi hγα with h1 | h2 | h3 | h4
          · have hopen := isOpen_lt (C.continuous_rTime_outPt (α, w) (.mirror i)) (C.continuous_rTime_outPt (α, w) γ)
            obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen u_bwd (by change t_of (.mirror i) u_bwd < t_of γ u_bwd; rw [hti_at.1]; exact h1)
            exact ⟨δ, hδ, fun x hx _ ↦ (hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)).le⟩
          · have hopen : IsOpen {x : ℝ | t_of γ x < 0} := isOpen_lt (C.continuous_rTime_outPt (α, w) γ) continuous_const
            obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen u_bwd h2
            exact ⟨δ, hδ, fun x hx hhit ↦ absurd hhit.2.1 (not_lt.mpr (hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)).le)⟩
          · have hopen : IsOpen {x : ℝ | s_of γ x < 0} := isOpen_lt (C.continuous_rParam_outPt (α, w) γ) continuous_const
            obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen u_bwd h3
            exact ⟨δ, hδ, fun x hx hhit ↦ absurd hhit.2.2.1 (not_lt.mpr (hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)).le)⟩
          · have hopen : IsOpen {x : ℝ | 1 < s_of γ x} := isOpen_lt continuous_const (C.continuous_rParam_outPt (α, w) γ)
            obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen u_bwd h4
            exact ⟨δ, hδ, fun x hx hhit ↦ absurd hhit.2.2.2 (not_lt.mpr (hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)).le)⟩
    -- Open ball where t_of (.mirror i) x > 0
    have hti_open : IsOpen {x : ℝ | 0 < t_of (.mirror i) x} := isOpen_lt continuous_const (C.continuous_rTime_outPt (α, w) (.mirror i))
    obtain ⟨δt, hδt, hball_t⟩ := Metric.isOpen_iff.mp hti_open u_bwd (by change 0 < t_of (.mirror i) u_bwd; rw [hti_at.1]; exact hα.1.2.1)
    choose δγ hδγ hUγ_spec using hUγ
    have hneW : (Finset.univ : Finset (Wall C.n)).Nonempty := ⟨.vert, Finset.mem_univ _⟩
    obtain ⟨γ_min, _, hγ_min⟩ := Finset.univ.exists_min_image δγ hneW
    let δ := min (min δt (δγ γ_min)) (min (min u_bwd (C.len (α, w) - u_bwd)) (C.len (.mirror i, C.nextDir (.mirror i) w) / 2))
    have hδ : 0 < δ := lt_min (lt_min hδt (hδγ γ_min)) (lt_min (lt_min hu0 (sub_pos.mpr huL)) (half_pos (C.len_pos _)))
    -- Pick η ∈ (0, δ) such that u_bwd + ε_i * η ∉ C.Fm (α, w)
    have hinf : (Set.Ioo (0 : ℝ) δ).Infinite := Set.Ioo_infinite hδ
    have hfin_bad : ((fun y ↦ ε_i * (y - u_bwd)) '' (C.Fm (α, w) : Set ℝ)).Finite := (C.Fm (α, w)).finite_toSet.image _
    obtain ⟨η, hηI, hηnot⟩ := (hinf.sdiff hfin_bad).nonempty
    let y₁ := u_bwd + ε_i * η
    have hεsq : ε_i * ε_i = 1 := by rcases hε_i with rfl | rfl <;> norm_num
    have hεabs : |ε_i| = 1 := by rcases hε_i with rfl | rfl <;> norm_num
    have hy₁_not_Fm : y₁ ∉ C.Fm (α, w) := by
      intro hmem; apply hηnot; refine ⟨y₁, hmem, ?_⟩
      dsimp [y₁]; calc ε_i * (u_bwd + ε_i * η - u_bwd) = (ε_i * ε_i) * η := by ring
        _ = η := by rw [hεsq, one_mul]
    have hy₁_dist : |y₁ - u_bwd| < δ := by
      dsimp [y₁]; rw [add_sub_cancel_left, abs_mul, hεabs, one_mul, abs_of_pos hηI.1]; exact hηI.2
    have hδ_le1 : δ ≤ u_bwd := le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
    have hδ_le2 : δ ≤ C.len (α, w) - u_bwd := le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
    have hδ_leL : δ ≤ C.len (.mirror i, C.nextDir (.mirror i) w) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
    have hδ_let : δ ≤ δt := le_trans (min_le_left _ _) (min_le_left _ _)
    rw [abs_lt] at hy₁_dist
    refine ⟨y₁, by linarith, by linarith, hy₁_not_Fm, ⟨C.cross_segIn_ne_zero (.mirror i) w, ?_, ?_, ?_⟩, fun γ hγ ↦ ?_⟩
    · exact hball_t (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩)
    · change 0 < s_of (.mirror i) y₁; rw [hs_i_sign]; exact div_pos hηI.1 (C.len_pos _)
    · change s_of (.mirror i) y₁ < 1; rw [hs_i_sign]; exact (div_lt_one (C.len_pos _)).mpr (by linarith [hηI.2, C.len_pos (.mirror i, C.nextDir (.mirror i) w)])
    · have hδ_leγ : δ ≤ δγ γ := le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (hγ_min γ (Finset.mem_univ γ)))
      exact hUγ_spec γ y₁ ⟨by linarith, by linarith⟩ hγ
  · -- Side 2: y₂ = u_bwd - ε_i * η with tiny η > 0 (misses .mirror i, hits β first!)
    have hUγ : ∀ γ : Wall C.n, γ ≠ .mirror i → ∃ δ > 0, ∀ x ∈ Set.Ioo (u_bwd - δ) (u_bwd + δ),
        C.hitsFwd (C.outPt (α, w) x) w γ → t_of β x ≤ t_of γ x := by
      intro γ hγi
      by_cases hγβ : γ = β
      · subst hγβ; exact ⟨1, zero_lt_one, fun _ _ _ ↦ le_rfl⟩
      · by_cases h1 : t_of β u_bwd < t_of γ u_bwd
        · have hopen := isOpen_lt (C.continuous_rTime_outPt (α, w) β) (C.continuous_rTime_outPt (α, w) γ)
          obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen u_bwd h1
          exact ⟨δ, hδ, fun x hx _ ↦ (hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)).le⟩
        · by_cases h2 : t_of γ u_bwd < 0
          · have hopen : IsOpen {x : ℝ | t_of γ x < 0} := isOpen_lt (C.continuous_rTime_outPt (α, w) γ) continuous_const
            obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen u_bwd h2
            exact ⟨δ, hδ, fun x hx hhit ↦ absurd hhit.2.1 (not_lt.mpr (hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)).le)⟩
          · by_cases h3 : s_of γ u_bwd < 0
            · have hopen : IsOpen {x : ℝ | s_of γ x < 0} := isOpen_lt (C.continuous_rParam_outPt (α, w) γ) continuous_const
              obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen u_bwd h3
              exact ⟨δ, hδ, fun x hx hhit ↦ absurd hhit.2.2.1 (not_lt.mpr (hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)).le)⟩
            · by_cases h4 : 1 < s_of γ u_bwd
              · have hopen : IsOpen {x : ℝ | 1 < s_of γ x} := isOpen_lt continuous_const (C.continuous_rParam_outPt (α, w) γ)
                obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen u_bwd h4
                exact ⟨δ, hδ, fun x hx hhit ↦ absurd hhit.2.2.2 (not_lt.mpr (hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)).le)⟩
              · push Not at h1 h2 h3 h4
                by_cases hγα : γ = α
                · subst γ
                  cases α with
                  | mirror k =>
                    refine ⟨1, zero_lt_one, fun x _ hhit ↦ ?_⟩; exfalso
                    have htx : t_of (.mirror k) x = 0 := by
                      dsimp [t_of, rTime, outPt, segOut, segIn, cross, displacement, advance]
                      have hnum : ((C.mirrors k).startPoint.1 - ((C.mirrors k).startPoint.1 +
                          x / C.len (.mirror k, w) * (C.mirrors k).tangent.1)) * (C.mirrors k).tangent.2 -
                          ((C.mirrors k).startPoint.2 - ((C.mirrors k).startPoint.2 +
                          x / C.len (.mirror k, w) * (C.mirrors k).tangent.2)) * (C.mirrors k).tangent.1 = 0 := by ring
                      rw [hnum, zero_div]
                    exact (ne_of_gt hhit.2.1) htx
                  | vert =>
                    exfalso
                    rcases hα_not_block_fwd (Or.inl rfl) hγβ with h | h | h
                    · linarith [htβ_at.1]
                    · linarith
                    · linarith
                  | horiz =>
                    exfalso
                    rcases hα_not_block_fwd (Or.inr rfl) hγβ with h | h | h
                    · linarith [htβ_at.1]
                    · linarith
                    · linarith
                · -- γ ≠ α, γ ≠ .mirror i, γ ≠ β, 0 ≤ t_γ ≤ t_bwd + t_fwd, 0 ≤ s_γ ≤ 1
                  exfalso
                  have hgt_bwd : t_bwd < t_of γ u_bwd := by
                    rcases hnot_block_bwd γ hγi hγα with h | h | h | h
                    · exact h
                    · linarith
                    · linarith
                    · linarith
                  have hshift : advance e w.1 (t_of γ u_bwd - t_bwd) =
                      advance (C.segIn γ w.1).startPoint (C.segIn γ w.1).tangent (s_of γ u_bwd) := by
                    rw [← hq_pt, advance_add, show t_bwd + (t_of γ u_bwd - t_bwd) = t_of γ u_bwd by ring]
                    exact intersection_at_time (r := ⟨C.outPt (α, w) u_bwd, w.1⟩) (m := C.segIn γ w.1) (C.cross_segIn_ne_zero γ w)
                  rcases eq_or_lt_of_le h3 with hs0 | hs0pos
                  · rw [← hs0, advance_zero] at hshift
                    exact C.no_Psing_hit_fwd he_sing w (C.segIn_endpoints_in_Psing γ w).1 (sub_pos.mpr hgt_bwd) hshift
                  · rcases eq_or_lt_of_le h4 with hs1 | hs1lt
                    · rw [hs1] at hshift
                      have hend : advance (C.segIn γ w.1).startPoint (C.segIn γ w.1).tangent 1 = (C.segIn γ w.1).endPoint := by
                        apply Prod.ext <;> (dsimp [advance, Mirror.tangent]; ring)
                      rw [hend] at hshift
                      exact C.no_Psing_hit_fwd he_sing w (C.segIn_endpoints_in_Psing γ w).2 (sub_pos.mpr hgt_bwd) hshift
                    · have hsol := solve_intersection (r := ⟨e, w.1⟩) (m := C.segIn γ w.1) hshift (C.cross_segIn_ne_zero γ w)
                      have hhit : C.hitsFwd e w γ := ⟨C.cross_segIn_ne_zero γ w, hsol.1 ▸ sub_pos.mpr hgt_bwd, hsol.2 ▸ hs0pos, hsol.2 ▸ hs1lt⟩
                      have hle := hβ.2 γ hhit
                      have hteq : t_fwd = t_of γ u_bwd - t_bwd := le_antisymm (hsol.1 ▸ hle) (by linarith [htβ_at.1])
                      have heq : advance (C.segIn β w.1).startPoint (C.segIn β w.1).tangent (rParam ⟨e, w.1⟩ (C.segIn β w.1)) =
                          advance (C.segIn γ w.1).startPoint (C.segIn γ w.1).tangent (s_of γ u_bwd) := by
                        rw [← intersection_at_time hβ.1.1, ← hshift]; change advance e w.1 t_fwd = _; rw [hteq]
                      exact C.segIn_open_disjoint (Ne.symm hγβ) ⟨hβ.1.2.2.1, hβ.1.2.2.2⟩ ⟨hs0pos, hs1lt⟩ heq
    -- Open ball where hitsFwd β holds
    let Uβ := {x : ℝ | 0 < t_of β x} ∩ {x : ℝ | 0 < s_of β x} ∩ {x : ℝ | s_of β x < 1}
    have hUβ_open : IsOpen Uβ :=
      ((isOpen_lt continuous_const (C.continuous_rTime_outPt (α, w) β)).inter
        (isOpen_lt continuous_const (C.continuous_rParam_outPt (α, w) β))).inter
        (isOpen_lt (C.continuous_rParam_outPt (α, w) β) continuous_const)
    have hUβ_mem : u_bwd ∈ Uβ := ⟨⟨by change 0 < t_of β u_bwd; rw [htβ_at.1]; exact add_pos hα.1.2.1 hβ.1.2.1, htβ_at.2.1⟩, htβ_at.2.2⟩
    obtain ⟨δβ, hδβ, hball_β⟩ := Metric.isOpen_iff.mp hUβ_open u_bwd hUβ_mem
    have hUγ' : ∀ γ : Wall C.n, ∃ δ > 0, ∀ x ∈ Set.Ioo (u_bwd - δ) (u_bwd + δ),
        γ ≠ .mirror i → C.hitsFwd (C.outPt (α, w) x) w γ → t_of β x ≤ t_of γ x := by
      intro γ
      by_cases h : γ = .mirror i
      · exact ⟨1, zero_lt_one, fun _ _ hne _ ↦ absurd h hne⟩
      · obtain ⟨δ, hδ, hs⟩ := hUγ γ h
        exact ⟨δ, hδ, fun x hx _ hhit ↦ hs x hx hhit⟩
    choose δγ hδγ hUγ_spec using hUγ'
    have hneW : (Finset.univ : Finset (Wall C.n)).Nonempty := ⟨.vert, Finset.mem_univ _⟩
    obtain ⟨γ_min, _, hγ_min⟩ := Finset.univ.exists_min_image δγ hneW
    let δ := min (min δβ (δγ γ_min)) (min u_bwd (C.len (α, w) - u_bwd))
    have hδ : 0 < δ := lt_min (lt_min hδβ (hδγ γ_min)) (lt_min hu0 (sub_pos.mpr huL))
    have hinf : (Set.Ioo (0 : ℝ) δ).Infinite := Set.Ioo_infinite hδ
    have hfin_bad : ((fun y ↦ -ε_i * (y - u_bwd)) '' (C.Fm (α, w) : Set ℝ)).Finite := (C.Fm (α, w)).finite_toSet.image _
    obtain ⟨η, hηI, hηnot⟩ := (hinf.sdiff hfin_bad).nonempty
    let y₂ := u_bwd + ε_i * (-η)
    have hεsq : ε_i * ε_i = 1 := by rcases hε_i with rfl | rfl <;> norm_num
    have hεabs : |ε_i| = 1 := by rcases hε_i with rfl | rfl <;> norm_num
    have hy₂_not_Fm : y₂ ∉ C.Fm (α, w) := by
      intro hmem; apply hηnot; refine ⟨y₂, hmem, ?_⟩
      dsimp [y₂]; calc -ε_i * (u_bwd + ε_i * (-η) - u_bwd) = (ε_i * ε_i) * η := by ring
        _ = η := by rw [hεsq, one_mul]
    have hy₂_dist : |y₂ - u_bwd| < δ := by
      dsimp [y₂]; rw [add_sub_cancel_left, abs_mul, hεabs, one_mul, abs_neg, abs_of_pos hηI.1]; exact hηI.2
    have hδ_le1 : δ ≤ u_bwd := le_trans (min_le_right _ _) (min_le_left _ _)
    have hδ_le2 : δ ≤ C.len (α, w) - u_bwd := le_trans (min_le_right _ _) (min_le_right _ _)
    have hδ_leβ : δ ≤ δβ := le_trans (min_le_left _ _) (min_le_left _ _)
    rw [abs_lt] at hy₂_dist
    have hβ_hit : y₂ ∈ Uβ := hball_β (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩)
    refine ⟨y₂, by linarith, by linarith, hy₂_not_Fm, ⟨C.cross_segIn_ne_zero β w, hβ_hit.1.1, hβ_hit.1.2, hβ_hit.2⟩, fun γ hγ ↦ ?_⟩
    by_cases hγi : γ = .mirror i
    · subst hγi; exfalso
      have hs_neg : s_of (.mirror i) y₂ < 0 := by
        rw [hs_i_sign (-η)]; exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hηI.1) (C.len_pos _)
      linarith [hγ.2.2.1]
    · have hδ_leγ : δ ≤ δγ γ := le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (hγ_min γ (Finset.mem_univ γ)))
      exact hUγ_spec γ y₂ ⟨by linarith, by linarith⟩ hγi hγ

-- Main contradiction theorem: no InfiniteTrace from (C.source, C.v₀)
theorem no_infiniteTrace : ¬ rInfiniteTrace C.mirrors ⟨C.source, C.v₀⟩ := by
  classical
  rintro ⟨states, indices, hs0, hstep⟩
  -- 1. Track direction orbit and unfolding for every k
  have hdir : ∀ k : ℕ, (states k).direction ∈ rDirOrbit C.mirrors C.v₀ := by
    intro k
    induction k with
    | zero => rw [hs0]; exact mem_rDirOrbit_self C.mirrors C.v₀
    | succ k ih =>
      rw [(hstep k).2]; exact mem_rDirOrbit_reflected C.mirrors ih (indices k)
  let w_seq (k : ℕ) : C.Dir := ⟨(states k).direction, hdir k⟩
  have hunfold : ∀ k : ℕ, ∃ (steps : List (AffStep C.n)) (S : ℝ),
      (0 ≤ S) ∧ (0 < k → 0 < S) ∧
      applyAff C.R C.mirrors steps (advance C.source C.v₀ S) = (states k).origin ∧
      applyLin C.mirrors steps C.v₀ = (states k).direction := by
    intro k
    induction k with
    | zero =>
      exact ⟨[], 0, le_rfl, fun h ↦ absurd h (Nat.not_lt_zero _), by rw [hs0]; exact advance_zero _ _, by rw [hs0]; rfl⟩
    | succ k ih =>
      obtain ⟨steps, S, hS0, _, haff, hlin⟩ := ih
      let t_k := rTime (states k) (C.mirrors (indices k))
      have ht_k : 0 < t_k := (hstep k).1.1.2.1
      refine ⟨steps ++ [AffStep.refl (indices k)], S + t_k, by linarith, fun _ ↦ by linarith, ?_, ?_⟩
      · rw [applyAff_append, ← advance_add, applyAff_advance, haff, hlin]
        simp only [applyAff, List.foldl_cons, List.foldl_nil, stepAff]
        have hhit := intersection_at_time (hstep k).1.1.1
        rw [hhit, affineReflect_on_line, ← hhit, (hstep k).2]; rfl
      · rw [applyLin_append, hlin]
        simp only [applyLin, List.foldl_cons, List.foldl_nil, stepLin]
        rw [(hstep k).2]; rfl
  -- 2. Build IET orbit x : ℕ → C.Idx × ℝ
  let x (k : ℕ) : C.Idx × ℝ :=
    ((.mirror (indices k), w_seq (k + 1)),
      rParam (states k) (C.mirrors (indices k)) * C.len (.mirror (indices k), w_seq (k + 1)))
  have hx_pt : ∀ k : ℕ, C.outPt (x k).1 (x k).2 = (states (k + 1)).origin := by
    intro k
    dsimp [x, outPt, segOut]
    rw [mul_div_cancel_right₀ _ (ne_of_gt (C.len_pos _)), ← intersection_at_time (hstep k).1.1.1, (hstep k).2]; rfl
  have hx_dom : ∀ k : ℕ, 0 < (x k).2 ∧ (x k).2 < C.len (x k).1 ∧ (x k).2 ∉ C.Fm (x k).1 := by
    intro k
    have hL := C.len_pos (x k).1
    have hp0 : 0 < rParam (states k) (C.mirrors (indices k)) := (hstep k).1.1.2.2.1
    have hp1 : rParam (states k) (C.mirrors (indices k)) < 1 := (hstep k).1.1.2.2.2
    have h0 : 0 < (x k).2 := mul_pos hp0 hL
    have h1 : (x k).2 < C.len (x k).1 := mul_lt_of_lt_one_left hL hp1
    refine ⟨h0, h1, ?_⟩
    rw [C.mem_Fm_iff]
    rintro (hz | hle | ⟨_, _, e, he, t, htpos, hpt, _⟩)
    · linarith
    · linarith
    · rw [hx_pt k] at hpt
      obtain ⟨steps, S, hS0, _, haff, hlin⟩ := hunfold (k + 1)
      have htot : advance (applyAff C.R C.mirrors steps C.source) (states (k + 1)).direction (S + t) = e := by
        rw [← advance_add, ← hlin, ← applyAff_advance, haff, hlin]; exact hpt
      have hdisp : displacement e (applyAff C.R C.mirrors steps C.source) =
          ((S + t) * (states (k + 1)).direction.1, (S + t) * (states (k + 1)).direction.2) := by
        rw [← htot]; apply Prod.ext <;> (dsimp [displacement, advance]; ring)
      have hw_ne : (states (k + 1)).direction ≠ (0, 0) := by
        intro h; have := (C.hv₀.2.1 _ (hdir (k + 1))).1; rw [h] at this; exact this rfl
      have hdisp_ne : displacement e (applyAff C.R C.mirrors steps C.source) ≠ (0, 0) := by
        rw [hdisp]; intro h
        have hx : (S + t) * (states (k + 1)).direction.1 = 0 := congrArg Prod.fst h
        have hy : (S + t) * (states (k + 1)).direction.2 = 0 := congrArg Prod.snd h
        exact hw_ne (Prod.ext ((mul_eq_zero.mp hx).resolve_left (by linarith))
          ((mul_eq_zero.mp hy).resolve_left (by linarith)))
      have hcross0 : cross (states (k + 1)).direction (displacement e (applyAff C.R C.mirrors steps C.source)) = 0 := by
        rw [hdisp]; dsimp [cross]; ring
      exact C.hv₀.2.2.2 _ (hdir (k + 1)) steps C.source (Finset.mem_insert_self _ _) e he hdisp_ne hcross0
  have hx_step : ∀ k : ℕ, C.T (x k) = x (k + 1) := by
    intro k
    have hf : C.firstFwd (C.outPt (x k).1 (x k).2) (x k).1.2 (.mirror (indices (k + 1))) := by
      rw [hx_pt k]
      have hfirst := (hstep (k + 1)).1
      refine ⟨hfirst.1, fun γ hγ ↦ ?_⟩
      cases γ with
      | mirror j => exact hfirst.2 j hγ
      | vert =>
        -- Both endpoints of segment [states (k+1).origin, states (k+2).origin] lie in (-R, R)^2!
        by_contra hlt; push Not at hlt
        set t1 := rTime (states (k + 1)) (C.mirrors (indices (k + 1)))
        set tV := rTime (states (k + 1)) (C.segIn .vert (states (k + 1)).direction)
        have hbox1 := (C.outPt_in_box_open (hx_dom k).1 (hx_dom k).2.1).2.2.2.2.2 (indices k) rfl
        have hbox2 := (C.outPt_in_box_open (hx_dom (k + 1)).1 (hx_dom (k + 1)).2.1).2.2.2.2.2 (indices (k + 1)) rfl
        rw [hx_pt k] at hbox1; rw [hx_pt (k + 1)] at hbox2
        have hpt2 : advance (states (k + 1)).origin (states (k + 1)).direction t1 = (states (k + 2)).origin := by
          rw [(hstep (k + 1)).2]; rfl
        have hlt' : tV < t1 := hlt
        have hptV : (advance (states (k + 1)).origin (states (k + 1)).direction tV).1 =
            if 0 < (states (k + 1)).direction.1 then C.R else -C.R := by
          have hit := intersection_at_time hγ.1
          have hx := congrArg Prod.fst hit; dsimp [segIn, advance, Mirror.tangent] at hx ⊢
          rw [sub_self, mul_zero, add_zero] at hx; exact hx
        have hx1 := hbox1.1; have hx2 := hbox2.1; rw [abs_lt] at hx1 hx2
        have hx2' := congrArg Prod.fst hpt2; dsimp [advance] at hx2'
        have htV_pos : 0 < tV := hγ.2.1
        have h1' : |(advance (states (k + 1)).origin (states (k + 1)).direction tV).1| < C.R := by
          rw [abs_lt]; dsimp [advance]
          rcases lt_or_gt_of_ne (C.hv₀.2.1 _ (hdir (k + 1))).1 with hw | hw
          · exact ⟨by nlinarith, by nlinarith⟩
          · exact ⟨by nlinarith, by nlinarith⟩
        rw [hptV] at h1'; split_ifs at h1' <;> simp [abs_neg, abs_of_pos C.R_pos] at h1'
      | horiz =>
        by_contra hlt; push Not at hlt
        set t1 := rTime (states (k + 1)) (C.mirrors (indices (k + 1)))
        set tH := rTime (states (k + 1)) (C.segIn .horiz (states (k + 1)).direction)
        have hbox1 := (C.outPt_in_box_open (hx_dom k).1 (hx_dom k).2.1).2.2.2.2.2 (indices k) rfl
        have hbox2 := (C.outPt_in_box_open (hx_dom (k + 1)).1 (hx_dom (k + 1)).2.1).2.2.2.2.2 (indices (k + 1)) rfl
        rw [hx_pt k] at hbox1; rw [hx_pt (k + 1)] at hbox2
        have hpt2 : advance (states (k + 1)).origin (states (k + 1)).direction t1 = (states (k + 2)).origin := by
          rw [(hstep (k + 1)).2]; rfl
        have hlt' : tH < t1 := hlt
        have hptH : (advance (states (k + 1)).origin (states (k + 1)).direction tH).2 =
            if 0 < (states (k + 1)).direction.2 then C.R else -C.R := by
          have hit := intersection_at_time hγ.1
          have hy := congrArg Prod.snd hit; dsimp [segIn, advance, Mirror.tangent] at hy ⊢
          rw [sub_self, mul_zero, add_zero] at hy; exact hy
        have hy1 := hbox1.2; have hy2 := hbox2.2; rw [abs_lt] at hy1 hy2
        have hy2' := congrArg Prod.snd hpt2; dsimp [advance] at hy2'
        have htH_pos : 0 < tH := hγ.2.1
        have h2' : |(advance (states (k + 1)).origin (states (k + 1)).direction tH).2| < C.R := by
          rw [abs_lt]; dsimp [advance]
          rcases lt_or_gt_of_ne (C.hv₀.2.1 _ (hdir (k + 1))).2 with hw | hw
          · exact ⟨by nlinarith, by nlinarith⟩
          · exact ⟨by nlinarith, by nlinarith⟩
        rw [hptH] at h2'; split_ifs at h2' <;> simp [abs_neg, abs_of_pos C.R_pos] at h2'
    rw [C.T_eq_of_firstFwd hf]
    have hdir_eq : C.nextDir (.mirror (indices (k + 1))) (x k).1.2 = w_seq (k + 2) := by
      apply Subtype.ext; dsimp [nextDir, x, w_seq]; rw [(hstep (k + 1)).2]; rfl
    apply Prod.ext
    · exact Prod.ext rfl hdir_eq
    · rw [hx_pt k, hdir_eq]; rfl
  -- 3. Apply Layer 1 IET minimality!
  let S := C.toIETSystem
  let Kset := K S x
  let inAK (idx : C.Idx) : Prop := ∀ u ∈ Set.Ioo 0 (C.len idx), u ∈ Kset idx
  have hdich : ∀ idx : C.Idx, inAK idx ∨ ∀ u ∈ Set.Ioo 0 (C.len idx), u ∉ Kset idx :=
    fun idx ↦ iet_minimal_dichotomy S x hx_dom hx_step idx
  have hK_no_vert : ∀ (w : C.Dir) (u : ℝ), u ∉ Kset (.vert, w) := by
    intro w u hu
    obtain ⟨k, _, hk, _⟩ := hu.2.2 1 zero_lt_one 0
    have : (x k).1.1 = .vert := congrArg Prod.fst hk
    dsimp [x] at this; cases this
  have hK_no_horiz : ∀ (w : C.Dir) (u : ℝ), u ∉ Kset (.horiz, w) := by
    intro w u hu
    obtain ⟨k, _, hk, _⟩ := hu.2.2 1 zero_lt_one 0
    have : (x k).1.1 = .horiz := congrArg Prod.fst hk
    dsimp [x] at this; cases this
  have hAK_no_vert : ∀ w : C.Dir, ¬ inAK (.vert, w) := fun w h ↦
    hK_no_vert w (C.len (.vert, w) / 2) (h _ ⟨half_pos (C.len_pos _), half_lt_self (C.len_pos _)⟩)
  have hAK_no_horiz : ∀ w : C.Dir, ¬ inAK (.horiz, w) := fun w h ↦
    hK_no_horiz w (C.len (.horiz, w) / 2) (h _ ⟨half_pos (C.len_pos _), half_lt_self (C.len_pos _)⟩)
  -- Helper: a single interior transition transfers inAK in both directions
  have hAK_transfer : ∀ {idx : C.Idx} {u : ℝ} {β : Wall C.n},
      0 < u → u < C.len idx → u ∉ C.Fm idx → C.firstFwd (C.outPt idx u) idx.2 β →
      (inAK idx ↔ inAK (β, C.nextDir β idx.2)) := by
    intro idx u β hu0 huL hnu hf
    have hp := C.fwd_hit_properties hu0 huL hnu hf
    dsimp only at hp
    set v := rParam ⟨C.outPt idx u, idx.2.1⟩ (C.segIn β idx.2.1) * C.len (β, C.nextDir β idx.2)
    have hTu : S.T (idx, u) = ((β, C.nextDir β idx.2), v) := C.T_eq_of_firstFwd hf
    constructor
    · intro hAK
      have huK : u ∈ Kset idx := hAK u ⟨hu0, huL⟩
      have hvK : v ∈ Kset (β, C.nextDir β idx.2) := by
        have := K_fwd S x hx_step huK hnu; rwa [hTu] at this
      exact (hdich _).resolve_right fun hno ↦ hno v ⟨hp.1, hp.2.1⟩ hvK
    · intro hAK'
      have hvK : v ∈ Kset (β, C.nextDir β idx.2) := hAK' v ⟨hp.1, hp.2.1⟩
      have huK : u ∈ Kset idx := by
        have := K_bwd S x hx_dom hx_step hvK hp.2.2.1
        change (C.Tinv ((β, C.nextDir β idx.2), v)).2 ∈ Kset (C.Tinv ((β, C.nextDir β idx.2), v)).1 at this
        rwa [hp.2.2.2.2] at this
      exact (hdich _).resolve_right fun hno ↦ hno u ⟨hu0, huL⟩ huK
  -- 4. Prove inAK is nonempty (some mirror (i, w) is inAK!)
  have hAK_ne : ∃ (i : Fin C.n) (w : C.Dir), inAK (.mirror i, w) := by
    obtain ⟨idx₀, u₀, hu₀⟩ := K_nonempty S x hx_dom
    rcases idx₀ with ⟨α₀, w₀⟩
    cases α₀ with
    | vert => exact absurd hu₀ (hK_no_vert w₀ u₀)
    | horiz => exact absurd hu₀ (hK_no_horiz w₀ u₀)
    | mirror i =>
      by_cases hint : 0 < u₀ ∧ u₀ < C.len (.mirror i, w₀)
      · exact ⟨i, w₀, (hdich _).resolve_right fun hno ↦ hno u₀ hint hu₀⟩
      · -- u₀ is 0 or len: take the adjacent open gap disjoint from Fm and push forward!
        have hgap : ∃ (a₁ b₁ : ℝ) (β₁ : Wall C.n) (ε c : ℝ),
            0 ≤ a₁ ∧ a₁ < b₁ ∧ b₁ ≤ C.len (.mirror i, w₀) ∧ (u₀ = a₁ ∨ u₀ = b₁) ∧
            (∀ u ∈ Set.Ioo a₁ b₁, C.firstFwd (C.outPt (.mirror i, w₀) u) w₀ β₁) ∧
            (ε = 1 ∨ ε = -1) ∧
            (∀ u : ℝ, rParam ⟨C.outPt (.mirror i, w₀) u, w₀.1⟩ (C.segIn β₁ w₀.1) *
              C.len (β₁, C.nextDir β₁ w₀) = ε * u + c) := by
          rcases eq_or_lt_of_le hu₀.1 with h0 | h0
          · -- u₀ = 0
            have hne : ((C.Fm (.mirror i, w₀)).filter (0 < ·)).Nonempty :=
              ⟨C.len (.mirror i, w₀), Finset.mem_filter.mpr ⟨S.hFmL _, C.len_pos _⟩⟩
            let m := ((C.Fm (.mirror i, w₀)).filter (0 < ·)).min' hne
            have hm_pos : 0 < m := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
            have hm_le : m ≤ C.len (.mirror i, w₀) :=
              Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨S.hFmL _, C.len_pos _⟩)
            have hdisj : ∀ u ∈ Set.Ioo 0 m, u ∉ C.Fm (.mirror i, w₀) := by
              intro u hu huF
              have := Finset.min'_le ((C.Fm (.mirror i, w₀)).filter (0 < ·)) u (Finset.mem_filter.mpr ⟨huF, hu.1⟩)
              linarith [hu.2]
            obtain ⟨β₁, hβ₁⟩ := C.firstFwd_const_on_gap le_rfl hm_pos hm_le hdisj
            obtain ⟨ε, c, hε, haff⟩ := C.affine_param_fwd (.mirror i) β₁ w₀
            exact ⟨0, m, β₁, ε, c, le_rfl, hm_pos, hm_le, Or.inl h0.symm, hβ₁, hε, haff⟩
          · -- u₀ = len
            have hL : u₀ = C.len (.mirror i, w₀) := by
              rcases eq_or_lt_of_le hu₀.2.1 with hL | hL
              · exact hL
              · exact absurd ⟨h0, hL⟩ hint
            have hne : ((C.Fm (.mirror i, w₀)).filter (· < C.len (.mirror i, w₀))).Nonempty :=
              ⟨0, Finset.mem_filter.mpr ⟨S.hFm0 _, C.len_pos _⟩⟩
            let m := ((C.Fm (.mirror i, w₀)).filter (· < C.len (.mirror i, w₀))).max' hne
            have hm_lt : m < C.len (.mirror i, w₀) := (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
            have hm0 : 0 ≤ m := Finset.le_max' _ 0 (Finset.mem_filter.mpr ⟨S.hFm0 _, C.len_pos _⟩)
            have hdisj : ∀ u ∈ Set.Ioo m (C.len (.mirror i, w₀)), u ∉ C.Fm (.mirror i, w₀) := by
              intro u hu huF
              have := Finset.le_max' ((C.Fm (.mirror i, w₀)).filter (· < C.len (.mirror i, w₀))) u
                (Finset.mem_filter.mpr ⟨huF, hu.2⟩)
              linarith [hu.1]
            obtain ⟨β₁, hβ₁⟩ := C.firstFwd_const_on_gap hm0 hm_lt le_rfl hdisj
            obtain ⟨ε, c, hε, haff⟩ := C.affine_param_fwd (.mirror i) β₁ w₀
            exact ⟨m, C.len (.mirror i, w₀), β₁, ε, c, hm0, hm_lt, le_rfl, Or.inr hL, hβ₁, hε, haff⟩
        obtain ⟨a₁, b₁, β₁, ε, c, ha₁, hab₁, hb₁, hu₀_end, hβ₁, hε, haff⟩ := hgap
        let idx₁ := (β₁, C.nextDir β₁ w₀)
        let v₁ := ε * u₀ + c
        have hεabs : |ε| = 1 := by rcases hε with rfl | rfl <;> norm_num
        -- Prove v₁ ∈ Kset idx₁!
        have hv₁_K : v₁ ∈ Kset idx₁ := by
          have hv₁_bnd : 0 ≤ v₁ ∧ v₁ ≤ C.len idx₁ := by
            have hcont : Continuous (fun u : ℝ ↦ ε * u + c) := by fun_prop
            have hlim_seq : ∃ f : ℕ → ℝ, (∀ k, f k ∈ Set.Ioo a₁ b₁) ∧ Filter.Tendsto f Filter.atTop (nhds u₀) := by
              rcases hu₀_end with hu₀_a | hu₀_b
              · refine ⟨fun k ↦ a₁ + (b₁ - a₁) / ((k : ℝ) + 2), fun k ↦ ?_, ?_⟩
                · have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
                  have hk1 : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
                  have hdiv : (b₁ - a₁) / ((k : ℝ) + 2) < b₁ - a₁ := (div_lt_iff₀ hk).mpr (by nlinarith)
                  exact ⟨by linarith [div_pos (sub_pos.mpr hab₁) hk], by linarith⟩
                · rw [hu₀_a]
                  have h0 : Filter.Tendsto (fun k : ℕ ↦ (b₁ - a₁) / ((k : ℝ) + 2)) Filter.atTop (nhds 0) :=
                    tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
                  simpa using h0.const_add a₁
              · refine ⟨fun k ↦ b₁ - (b₁ - a₁) / ((k : ℝ) + 2), fun k ↦ ?_, ?_⟩
                · have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
                  have hk1 : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
                  have hdiv : (b₁ - a₁) / ((k : ℝ) + 2) < b₁ - a₁ := (div_lt_iff₀ hk).mpr (by nlinarith)
                  exact ⟨by linarith, by linarith [div_pos (sub_pos.mpr hab₁) hk]⟩
                · rw [hu₀_b]
                  have h0 : Filter.Tendsto (fun k : ℕ ↦ (b₁ - a₁) / ((k : ℝ) + 2)) Filter.atTop (nhds 0) :=
                    tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
                  simpa using h0.const_sub b₁
            obtain ⟨f, hfI, hflim⟩ := hlim_seq
            have hlimv : Filter.Tendsto (fun k ↦ ε * f k + c) Filter.atTop (nhds v₁) :=
              hcont.continuousAt.tendsto.comp hflim
            have h0le : ∀ k, 0 ≤ ε * f k + c := fun k ↦ by
              rw [← haff (f k)]; exact (mul_pos (hβ₁ (f k) (hfI k)).1.2.2.1 (C.len_pos idx₁)).le
            have hleL : ∀ k, ε * f k + c ≤ C.len idx₁ := fun k ↦ by
              rw [← haff (f k)]; exact (mul_lt_of_lt_one_left (C.len_pos idx₁) (hβ₁ (f k) (hfI k)).1.2.2.2).le
            exact ⟨ge_of_tendsto' hlimv h0le, le_of_tendsto' hlimv hleL⟩
          refine ⟨hv₁_bnd.1, hv₁_bnd.2, fun η hη N ↦ ?_⟩
          obtain ⟨k, hkN, hkα, hkdist⟩ := hu₀.2.2 (min η (b₁ - a₁)) (lt_min hη (sub_pos.mpr hab₁)) N
          have hxk_in : (x k).2 ∈ Set.Ioo a₁ b₁ := by
            have hdomk := hx_dom k; rw [hkα] at hdomk
            have h1 : |(x k).2 - u₀| < b₁ - a₁ := lt_of_lt_of_le hkdist (min_le_right _ _)
            rw [abs_lt] at h1
            have hu₀_le : u₀ ≤ C.len (.mirror i, w₀) := hu₀.2.1
            rcases hu₀_end with h0 | hL
            · have : a₁ = 0 := by
                rcases eq_or_lt_of_le hu₀.1 with h | h
                · linarith
                · exfalso; rcases eq_or_lt_of_le hu₀_le with h' | h'
                  · linarith
                  · exact hint ⟨h, h'⟩
              exact ⟨by linarith [hdomk.1], by linarith⟩
            · have : b₁ = C.len (.mirror i, w₀) := by
                rcases eq_or_lt_of_le hu₀_le with h | h
                · linarith
                · exfalso; rcases eq_or_lt_of_le hu₀.1 with h' | h'
                  · linarith
                  · exact hint ⟨h', h⟩
              exact ⟨by linarith, by linarith [hdomk.2.1]⟩
          have hstepk : x (k + 1) = (idx₁, ε * (x k).2 + c) := by
            rw [← hx_step k]
            have hxpair : x k = ((.mirror i, w₀), (x k).2) := Prod.ext hkα rfl
            rw [hxpair, C.T_eq_of_firstFwd (hβ₁ _ hxk_in), haff]
          refine ⟨k + 1, by omega, by rw [hstepk], ?_⟩
          rw [hstepk]
          dsimp [v₁]
          calc |ε * (x k).2 + c - (ε * u₀ + c)| = |ε * ((x k).2 - u₀)| := by ring_nf
            _ = |ε| * |(x k).2 - u₀| := abs_mul _ _
            _ = |(x k).2 - u₀| := by rw [hεabs, one_mul]
            _ < η := lt_of_lt_of_le hkdist (min_le_left _ _)
        -- β₁ must be a mirror j
        cases β₁ with
        | vert => exact absurd hv₁_K (hK_no_vert _ v₁)
        | horiz => exact absurd hv₁_K (hK_no_horiz _ v₁)
        | mirror j =>
          -- Prove 0 < v₁ < C.len idx₁ (cannot hit an endpoint of mirror j from endpoint of mirror i!)
          have hv₁_int : 0 < v₁ ∧ v₁ < C.len idx₁ := by
            have he₁ : C.outPt (.mirror i, w₀) u₀ ∈ Psing C.R C.mirrors := by
              rcases eq_or_lt_of_le hu₀.1 with h0 | h0
              · rw [← h0]; exact C.outPt_zero_in_Psing _
              · rcases eq_or_lt_of_le hu₀.2.1 with hL | hL
                · rw [hL]; exact C.outPt_len_in_Psing _
                · exact absurd ⟨h0, hL⟩ hint
            have hji : j ≠ i := by
              intro heq; subst heq
              have hmid := (hβ₁ ((a₁ + b₁) / 2) ⟨by linarith, by linarith⟩).1.2.1
              dsimp [rTime, outPt, segOut, segIn, cross, displacement, advance] at hmid
              have hnum : ((C.mirrors j).startPoint.1 - ((C.mirrors j).startPoint.1 +
                  (a₁ + b₁) / 2 / C.len (.mirror j, w₀) * (C.mirrors j).tangent.1)) * (C.mirrors j).tangent.2 -
                  ((C.mirrors j).startPoint.2 - ((C.mirrors j).startPoint.2 +
                  (a₁ + b₁) / 2 / C.len (.mirror j, w₀) * (C.mirrors j).tangent.2)) * (C.mirrors j).tangent.1 = 0 := by ring
              rw [hnum, zero_div] at hmid; linarith
            set t0 := rTime ⟨C.outPt (.mirror i, w₀) u₀, w₀.1⟩ (C.mirrors j)
            have hhit0 : advance (C.outPt (.mirror i, w₀) u₀) w₀.1 t0 = C.inPt idx₁ v₁ := by
              have hc := C.cross_segIn_ne_zero (.mirror j) w₀
              have hi := intersection_at_time (r := ⟨C.outPt (.mirror i, w₀) u₀, w₀.1⟩) (m := C.mirrors j) hc
              have hpar := haff u₀
              change rParam ⟨C.outPt (.mirror i, w₀) u₀, w₀.1⟩ (C.mirrors j) * C.len idx₁ = v₁ at hpar
              have hpar' : rParam ⟨C.outPt (.mirror i, w₀) u₀, w₀.1⟩ (C.mirrors j) = v₁ / C.len idx₁ :=
                (eq_div_iff (ne_of_gt (C.len_pos idx₁))).mpr hpar
              rw [hi, hpar']; dsimp [inPt, idx₁]; rw [C.nextDir_involutive]; rfl
            have ht0_nonneg : 0 ≤ t0 := by
              have hcont := C.continuous_rTime_outPt (.mirror i, w₀) (.mirror j)
              rcases hu₀_end with hu₀_a | hu₀_b
              · have hlim : Filter.Tendsto (fun k : ℕ ↦ rTime ⟨C.outPt (.mirror i, w₀) (a₁ + (b₁ - a₁) / ((k : ℝ) + 2)), w₀.1⟩ (C.mirrors j)) Filter.atTop (nhds t0) := by
                  have harg : Filter.Tendsto (fun k : ℕ ↦ a₁ + (b₁ - a₁) / ((k : ℝ) + 2)) Filter.atTop (nhds u₀) := by
                    rw [hu₀_a]
                    have h0 : Filter.Tendsto (fun k : ℕ ↦ (b₁ - a₁) / ((k : ℝ) + 2)) Filter.atTop (nhds 0) :=
                      tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
                    simpa using h0.const_add a₁
                  exact hcont.continuousAt.tendsto.comp harg
                exact ge_of_tendsto' hlim fun k ↦ by
                  have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
                  have hk1 : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
                  have hdiv : (b₁ - a₁) / ((k : ℝ) + 2) < b₁ - a₁ := (div_lt_iff₀ hk).mpr (by nlinarith)
                  exact (hβ₁ _ ⟨by linarith [div_pos (sub_pos.mpr hab₁) hk], by linarith⟩).1.2.1.le
              · have hlim : Filter.Tendsto (fun k : ℕ ↦ rTime ⟨C.outPt (.mirror i, w₀) (b₁ - (b₁ - a₁) / ((k : ℝ) + 2)), w₀.1⟩ (C.mirrors j)) Filter.atTop (nhds t0) := by
                  have harg : Filter.Tendsto (fun k : ℕ ↦ b₁ - (b₁ - a₁) / ((k : ℝ) + 2)) Filter.atTop (nhds u₀) := by
                    rw [hu₀_b]
                    have h0 : Filter.Tendsto (fun k : ℕ ↦ (b₁ - a₁) / ((k : ℝ) + 2)) Filter.atTop (nhds 0) :=
                      tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
                    simpa using h0.const_sub b₁
                  exact hcont.continuousAt.tendsto.comp harg
                exact ge_of_tendsto' hlim fun k ↦ by
                  have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
                  have hk1 : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
                  have hdiv : (b₁ - a₁) / ((k : ℝ) + 2) < b₁ - a₁ := (div_lt_iff₀ hk).mpr (by nlinarith)
                  exact (hβ₁ _ ⟨by linarith, by linarith [div_pos (sub_pos.mpr hab₁) hk]⟩).1.2.1.le
            have ht0_pos : 0 < t0 := lt_of_le_of_ne ht0_nonneg (fun h ↦ by
              rw [← h, advance_zero] at hhit0
              have hm1 := (C.outPt_closed_box hu₀.1 hu₀.2.1).1 i rfl
              have hm2 := (C.inPt_closed_box (β := .mirror j) (w := w₀) hv₁_K.1 hv₁_K.2.1).1 j rfl
              exact Set.disjoint_left.mp (C.hdisj i j (Ne.symm hji)) hm1.1 (hhit0 ▸ hm2.1))
            refine ⟨lt_of_le_of_ne hv₁_K.1 (fun h ↦ ?_), lt_of_le_of_ne hv₁_K.2.1 (fun h ↦ ?_)⟩
            · have he₂ : C.inPt idx₁ v₁ ∈ Psing C.R C.mirrors := by
                rw [← h]; dsimp [inPt, idx₁]; rw [zero_div, advance_zero]
                exact (C.segIn_endpoints_in_Psing (.mirror j) (C.nextDir (.mirror j) (C.nextDir (.mirror j) w₀))).1
              exact C.no_Psing_hit_fwd he₁ w₀ he₂ ht0_pos hhit0
            · have he₂ : C.inPt idx₁ v₁ ∈ Psing C.R C.mirrors := by
                rw [h]; dsimp [inPt, idx₁]; rw [div_self (ne_of_gt (C.len_pos _))]
                have hend : advance (C.segIn (.mirror j) (C.nextDir (.mirror j) (C.nextDir (.mirror j) w₀)).1).startPoint
                    (C.segIn (.mirror j) (C.nextDir (.mirror j) (C.nextDir (.mirror j) w₀)).1).tangent 1 =
                    (C.segIn (.mirror j) (C.nextDir (.mirror j) (C.nextDir (.mirror j) w₀)).1).endPoint := by
                  apply Prod.ext <;> (dsimp [advance, Mirror.tangent]; ring)
                rw [hend]
                exact (C.segIn_endpoints_in_Psing (.mirror j) (C.nextDir (.mirror j) (C.nextDir (.mirror j) w₀))).2
              exact C.no_Psing_hit_fwd he₁ w₀ he₂ ht0_pos hhit0
          exact ⟨j, C.nextDir (.mirror j) w₀, (hdich idx₁).resolve_right fun hno ↦ hno v₁ hv₁_int hv₁_K⟩
  -- 5. Side-crossing and forward propagation from mirror endpoints!
  have hSideCross : ∀ (i : Fin C.n) (w : C.Dir),
      inAK (.mirror i, w) ↔ inAK (.mirror i, C.nextDir (.mirror i) w) := by
    intro i w
    obtain ⟨α, hα⟩ := C.exists_firstBwd_mirrorEnd i true w
    obtain ⟨β, hβ⟩ := C.exists_firstFwd_mirrorEnd i true w
    obtain ⟨z, hz0, hzL, hzF, hzf⟩ := C.exists_near_mirrorEnd_firstFwd i true w hβ
    obtain ⟨⟨y₁, hy₁0, hy₁L, hy₁F, hy₁f⟩, ⟨y₂, hy₂0, hy₂L, hy₂F, hy₂f⟩⟩ :=
      C.exists_two_sides_of_mirrorStart i w hα hβ
    have h1 := hAK_transfer hz0 hzL hzF hzf
    have h2 := hAK_transfer hy₂0 hy₂L hy₂F hy₂f
    have h3 := hAK_transfer hy₁0 hy₁L hy₁F hy₁f
    exact h1.trans (h2.symm.trans h3)
  have hEndFwd : ∀ (i : Fin C.n) (b : Bool) (w : C.Dir) (β : Wall C.n),
      C.firstFwd (C.mirrorEnd i b) w β → inAK (.mirror i, w) → inAK (β, C.nextDir β w) := by
    intro i b w β hβ hAK
    obtain ⟨z, hz0, hzL, hzF, hzf⟩ := C.exists_near_mirrorEnd_firstFwd i b w hβ
    exact (hAK_transfer hz0 hzL hzF hzf).mp hAK
  -- 6. Maximal endpoint contradiction!
  obtain ⟨i₀, w, hi₀⟩ := hAK_ne
  let Mw : Finset (Fin C.n) := Finset.univ.filter (fun i ↦ inAK (.mirror i, w))
  have hMw_ne : Mw.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
  let Pset : Finset (Fin C.n × Bool) := Mw ×ˢ ({true, false} : Finset Bool)
  have hPset_ne : Pset.Nonempty := ⟨(i₀, true), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩, by simp⟩⟩
  obtain ⟨⟨i_max, b_max⟩, hmax_mem, hmax⟩ := Pset.exists_max_image (fun p ↦ dot (C.mirrorEnd p.1 p.2) w.1) hPset_ne
  have hi_max_AK : inAK (.mirror i_max, w) := (Finset.mem_filter.mp (Finset.mem_product.mp hmax_mem).1).2
  obtain ⟨β, hβ⟩ := C.exists_firstFwd_mirrorEnd i_max b_max w
  have hβ_AK : inAK (β, C.nextDir β w) := hEndFwd i_max b_max w β hβ hi_max_AK
  cases β with
  | vert => exact hAK_no_vert _ hβ_AK
  | horiz => exact hAK_no_horiz _ hβ_AK
  | mirror j =>
    have hj_AK : inAK (.mirror j, w) := (hSideCross j w).mpr hβ_AK
    have hj_Mw : j ∈ Mw := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_AK⟩
    have hmax_start : dot (C.mirrors j).startPoint w.1 ≤ dot (C.mirrorEnd i_max b_max) w.1 :=
      hmax (j, true) (Finset.mem_product.mpr ⟨hj_Mw, by simp⟩)
    have hmax_end : dot (C.mirrors j).endPoint w.1 ≤ dot (C.mirrorEnd i_max b_max) w.1 :=
      hmax (j, false) (Finset.mem_product.mpr ⟨hj_Mw, by simp⟩)
    set t := rTime ⟨C.mirrorEnd i_max b_max, w.1⟩ (C.mirrors j)
    set s := rParam ⟨C.mirrorEnd i_max b_max, w.1⟩ (C.mirrors j)
    have ht : 0 < t := hβ.1.2.1
    have hs0 : 0 < s := hβ.1.2.2.1
    have hs1 : s < 1 := hβ.1.2.2.2
    have hhit := intersection_at_time hβ.1.1
    change advance (C.mirrorEnd i_max b_max) w.1 t = advance (C.mirrors j).startPoint (C.mirrors j).tangent s at hhit
    have hdot_lhs : dot (advance (C.mirrorEnd i_max b_max) w.1 t) w.1 =
        dot (C.mirrorEnd i_max b_max) w.1 + t * dot w.1 w.1 := by
      dsimp [dot, advance]; ring
    have hdot_rhs : dot (advance (C.mirrors j).startPoint (C.mirrors j).tangent s) w.1 =
        (1 - s) * dot (C.mirrors j).startPoint w.1 + s * dot (C.mirrors j).endPoint w.1 := by
      dsimp [dot, advance, Mirror.tangent]; ring
    have hw_ne : w.1 ≠ (0, 0) := by
      intro h; have := (C.hv₀.2.1 w.1 w.2).1; rw [h] at this; exact this rfl
    have hdot_pos : 0 < dot w.1 w.1 := dot_self_pos hw_ne
    have hgt : dot (C.mirrorEnd i_max b_max) w.1 < dot (advance (C.mirrorEnd i_max b_max) w.1 t) w.1 := by
      rw [hdot_lhs]; nlinarith
    have hle : dot (advance (C.mirrors j).startPoint (C.mirrors j).tangent s) w.1 ≤ dot (C.mirrorEnd i_max b_max) w.1 := by
      rw [hdot_rhs]; nlinarith
    rw [hhit] at hgt
    linarith

end BilliardCfg

end Mo286155H1

theorem OMA.solution : OMA.R_mo_286155_R1.H1 := by
  apply Mo286155H1.h1_defeq
  intro n mirrors source hfin hdisj hsrc
  obtain ⟨v₀, hv₀⟩ := Mo286155H1.exists_goodDir (Mo286155H1.boxRadius mirrors source) mirrors source
  let C : Mo286155H1.BilliardCfg := ⟨n, mirrors, source, hfin, hdisj, hsrc, v₀, hv₀⟩
  exact ⟨v₀, hv₀.1, C.no_infiniteTrace⟩
