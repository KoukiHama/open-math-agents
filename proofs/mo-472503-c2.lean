import OMAStatements.S_mo_472503_c2
import Mathlib

namespace MO472503Proof

open scoped ComplexOrder Matrix
open Matrix OMA.S_mo_472503_c2

theorem minimal {n : ℕ} (i0 : Fin n) (P : Matrix (Fin n) (Fin n) ℂ) (hP : IsProj P)
    (hPE : P * single i0 i0 (1 : ℂ) = P) : P = 0 ∨ P = single i0 i0 (1 : ℂ) := by
  have hcol : ∀ i j, j ≠ i0 → P i j = 0 := by
    intro i j hj
    have := congrFun (congrFun hPE i) j
    rw [mul_single_apply_of_ne (hbj := hj)] at this
    exact this.symm
  have hrow : ∀ i j, i ≠ i0 → P i j = 0 := by
    intro i j hi
    have h1 := congrFun (congrFun hP.1 i) j
    rw [conjTranspose_apply, hcol j i hi, star_zero] at h1
    exact h1.symm
  set c := P i0 i0 with hc
  have hcc : c * c = c := by
    have := congrFun (congrFun hP.2 i0) i0
    rw [mul_apply, Finset.sum_eq_single i0] at this
    · exact this
    · intro k _ hk
      rw [hcol i0 k hk, zero_mul]
    · simp
  have hform : ∀ c' : ℂ, c = c' → P = single i0 i0 c' := by
    intro c' hc'
    ext i j
    by_cases hi : i = i0
    · by_cases hj : j = i0
      · subst hi hj; rw [single_apply_same, ← hc', hc]
      · rw [hcol i j hj, single_apply_of_col_ne _ _ (Ne.symm hj)]
    · rw [hrow i j hi, single_apply_of_row_ne (Ne.symm hi)]
  have : c = 0 ∨ c = 1 := by
    have : c * (c - 1) = 0 := by rw [mul_sub, hcc, mul_one, sub_self]
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  rcases this with h | h
  · left; rw [hform 0 h, single_zero]
  · right; exact hform 1 h

theorem trace_cfc {n : ℕ} {ρ : Matrix (Fin n) (Fin n) ℂ} (h : ρ.IsHermitian) (f : ℝ → ℝ) :
    (cfc f ρ).trace = ((∑ i, f (h.eigenvalues i) : ℝ) : ℂ) := by
  rw [h.cfc_eq f, IsHermitian.cfc, Unitary.conjStarAlgAut_apply, trace_mul_comm, ← mul_assoc]
  simp [trace_diagonal]

theorem mul_cfc {n : ℕ} {ρ : Matrix (Fin n) (Fin n) ℂ} (h : ρ.IsHermitian) (f : ℝ → ℝ) :
    ρ * cfc f ρ = cfc (fun x => x * f x) ρ := by
  have hs : IsSelfAdjoint ρ := h
  have hfin : (spectrum ℝ ρ).Finite := finite_real_spectrum
  rw [cfc_mul (fun x => x) f ρ (hfin.continuousOn _) (hfin.continuousOn _), cfc_id' ℝ ρ]

theorem entropy_eq {n : ℕ} {ρ : Matrix (Fin n) (Fin n) ℂ} (h : ρ.IsHermitian) :
    S ρ = -∑ i, h.eigenvalues i * Real.log (h.eigenvalues i) := by
  rw [S, mul_cfc h, trace_cfc h, Complex.ofReal_re]

theorem mixed_eq (n : ℕ) :
    mixed n = algebraMap ℝ (Matrix (Fin n) (Fin n) ℂ) ((n : ℝ)⁻¹) := by
  ext i j
  simp [mixed, algebraMap_matrix_apply, one_apply]

theorem log_mixed (n : ℕ) :
    cfc Real.log (mixed n) = (((-Real.log n : ℝ)) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  rw [mixed_eq, cfc_algebraMap, Real.log_inv]
  ext i j
  simp [algebraMap_matrix_apply, one_apply]

theorem key {m x : ℝ} (hm : 0 < m) (hx : 0 ≤ x) :
    x - m⁻¹ ≤ x * Real.log x + x * Real.log m ∧
      (x * Real.log x + x * Real.log m = x - m⁻¹ → x = m⁻¹) := by
  rcases hx.eq_or_lt with rfl | hx
  · have := inv_pos.mpr hm
    constructor
    · simp [this.le]
    · intro h; simp at h; linarith
  · have hy : 0 < (m * x)⁻¹ := by positivity
    have hl : Real.log (m * x)⁻¹ = -(Real.log m + Real.log x) := by
      rw [Real.log_inv, Real.log_mul hm.ne' hx.ne']
    have hxy : x * (m * x)⁻¹ = m⁻¹ := by field_simp
    constructor
    · have h1 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hy) hx.le
      rw [hl, mul_sub, hxy] at h1
      linarith
    · intro h
      by_contra hne
      have hy1 : (m * x)⁻¹ ≠ 1 := by
        intro h1
        rw [h1, mul_one] at hxy
        exact hne hxy
      have h1 := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos hy hy1) hx
      rw [hl, mul_sub, hxy] at h1
      linarith

theorem sum_eig {n : ℕ} {ρ : Matrix (Fin n) (Fin n) ℂ} (h : ρ.IsHermitian) (ht : ρ.trace = 1) :
    ∑ i, h.eigenvalues i = 1 := by
  have := h.trace_eq_sum_eigenvalues
  rw [ht] at this
  have h2 : ((∑ i, h.eigenvalues i : ℝ) : ℂ) = 1 := by rw [this]; push_cast; rfl
  exact_mod_cast h2

theorem gibbs {n : ℕ} (hn : 0 < n) {ρ : Matrix (Fin n) (Fin n) ℂ} (hρ : IsDensity ρ) :
    S ρ ≤ Real.log n ∧ (S ρ = Real.log n → ρ = mixed n) := by
  have h := hρ.1.isHermitian
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs := sum_eig h hρ.2
  have hk := fun i => key hn' (hρ.1.eigenvalues_nonneg i)
  have e1 : ∑ i, (h.eigenvalues i - (n : ℝ)⁻¹) = 0 := by
    rw [Finset.sum_sub_distrib, hs]
    simp [hn'.ne']
  have e2 : ∑ i, (h.eigenvalues i * Real.log (h.eigenvalues i) + h.eigenvalues i * Real.log n) =
      -S ρ + Real.log n := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hs, entropy_eq h]
    ring
  have hle := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => (hk i).1
  constructor
  · rw [e1, e2] at hle
    linarith
  · intro hS
    have heq := (Finset.sum_eq_sum_iff_of_le fun i (_ : i ∈ Finset.univ) => (hk i).1).1
      (by rw [e1, e2, hS]; ring)
    have hev : ∀ i, h.eigenvalues i = (n : ℝ)⁻¹ := fun i => (hk i).2 (heq i (Finset.mem_univ i)).symm
    have hs' : IsSelfAdjoint ρ := h
    have hc : cfc (fun x : ℝ => x) ρ = cfc (fun _ : ℝ => (n : ℝ)⁻¹) ρ := by
      refine cfc_congr fun x hx => ?_
      rw [h.spectrum_real_eq_range_eigenvalues] at hx
      obtain ⟨i, rfl⟩ := hx
      exact hev i
    rw [cfc_id' ℝ ρ, cfc_const _ ρ] at hc
    rw [hc, mixed_eq]

theorem formula {n : ℕ} {ρ : Matrix (Fin n) (Fin n) ℂ} (hρ : IsDensity ρ) :
    S ρ - Real.log n = -D ρ (mixed n) := by
  rw [D, log_mixed, mul_sub, trace_sub, Matrix.mul_smul, mul_one, trace_smul, hρ.2, S]
  generalize Real.log (n : ℝ) = L
  simp
  ring

theorem mixed_density {n : ℕ} (hn : 0 < n) : IsDensity (mixed n) := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  refine ⟨?_, by simp [mixed, hn']⟩
  refine PosSemidef.smul PosSemidef.one ?_
  simp

theorem mixed_entropy {n : ℕ} (hn : 0 < n) : S (mixed n) = Real.log n := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [S, log_mixed, Matrix.mul_smul, mul_one, trace_smul, (mixed_density hn).2]
  generalize Real.log (n : ℝ) = L
  simp

theorem centre {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (h : ∀ B, A * B = B * A) :
    ∃ c : ℂ, A = c • 1 := by
  obtain ⟨c, hc⟩ := mem_range_scalar_of_commute_single (M := A) fun i j _ => (h _).symm
  exact ⟨c, by rw [← hc]; simp [smul_one_eq_diagonal]⟩

end MO472503Proof

open scoped ComplexOrder Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_472503_c2.main := by
  intro n hn
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  refine ⟨MO472503Proof.centre, ⟨?_, ?_, ?_, ?_⟩,
    ⟨MO472503Proof.mixed_density hn, fun A => ?_, MO472503Proof.mixed_entropy hn⟩,
    fun ρ hρ => ⟨MO472503Proof.formula hρ, MO472503Proof.gibbs hn hρ⟩, ?_⟩
  · simp only [OMA.S_mo_472503_c2.τ, Matrix.trace_one, Fintype.card_fin]
    exact div_self hn'
  · intro A B
    simp only [OMA.S_mo_472503_c2.τ, Matrix.trace_mul_comm A B]
  · intro A
    have h1 : 0 ≤ (Aᴴ * A).trace := (Matrix.posSemidef_conjTranspose_mul_self A).trace_nonneg
    have h2 : (0 : ℂ) ≤ ((n : ℝ)⁻¹ : ℝ) := Complex.zero_le_real.mpr (by positivity)
    have e : OMA.S_mo_472503_c2.τ n (Aᴴ * A) = (Aᴴ * A).trace * (((n : ℝ)⁻¹ : ℝ) : ℂ) := by
      simp [OMA.S_mo_472503_c2.τ, div_eq_mul_inv]
    rw [e]
    exact mul_nonneg h1 h2
  · intro A hA
    simp only [OMA.S_mo_472503_c2.τ, div_eq_zero_iff, hn', or_false] at hA
    exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hA
  · simp [OMA.S_mo_472503_c2.τ, OMA.S_mo_472503_c2.mixed, div_eq_inv_mul]
  · refine ⟨Matrix.single ⟨0, hn⟩ ⟨0, hn⟩ 1, ⟨?_, ?_⟩, ?_, fun P hP hPE =>
      MO472503Proof.minimal _ P hP hPE⟩
    · simp
    · simp
    · intro h
      have := congrFun (congrFun h ⟨0, hn⟩) ⟨0, hn⟩
      simp at this
