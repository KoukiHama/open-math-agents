import OMAStatements.S_mo_443809_c2
import Mathlib

/-!
Background result on the trace-log determinant series for complex matrices,
from https://mathoverflow.net/questions/443809 (including fedja's remark on
eigenvalues ±1, ±i and the positive definite case).
Credit: @pankajarm
Credit: @asieke
-/

namespace MO443809C2

open scoped ComplexOrder
open OMA.S_mo_443809_c2

private lemma mem_spectrum_iff_det_eq_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) :
    μ ∈ spectrum ℂ M ↔ (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - M).det = 0 := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
      Algebra.algebraMap_eq_smul_one]

private lemma scalar_eq_smul_one {n : ℕ} (c : ℂ) :
    Matrix.scalar (Fin n) c = c • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.scalar_apply, h]

private lemma exists_upperTriangular : ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ),
    ∃ P Q U : Matrix (Fin n) (Fin n) ℂ,
      P * Q = 1 ∧ Q * P = 1 ∧ U.BlockTriangular id ∧ P * U * Q = M
  | 0, M => by
    refine ⟨1, 1, M, by simp, by simp, ?_, by simp⟩
    intro i
    exact Fin.elim0 i
  | n + 1, M => by
    have hdeg : M.charpoly.degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree M.charpoly_monic.ne_zero,
          Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
      intro h
      exact Nat.succ_ne_zero n (WithBot.coe_eq_coe.mp h)
    obtain ⟨lam, hlam⟩ := IsAlgClosed.exists_root M.charpoly hdeg
    have hdet : (Matrix.scalar (Fin (n + 1)) lam - M).det = 0 := by
      rw [← Matrix.eval_charpoly]
      exact hlam
    obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hv_eig : M.mulVec v = lam • v := by
      rw [scalar_eq_smul_one, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          sub_eq_zero] at hv_eq
      exact hv_eq.symm
    have ⟨i0, hi0⟩ : ∃ i0, v i0 ≠ 0 := by
      by_contra h
      push Not at h
      exact hv_ne (funext h)
    let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 i0
    let S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
      Matrix.of fun i j => if i = σ j then 1 else 0
    have hSS : S * S = 1 := by
      ext i j
      simp only [Matrix.mul_apply, S, Matrix.of_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single (σ j)]
      · simp [σ]
      · intro k _ hk
        simp [hk]
      · intro h
        exact absurd (Finset.mem_univ _) h
    let M0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := S * M * S
    let w : Fin (n + 1) → ℂ := S.mulVec v
    have hw0 : w 0 ≠ 0 := by
      have h0 : w 0 = v i0 := by
        simp only [w, Matrix.mulVec, dotProduct, S, Matrix.of_apply]
        rw [Finset.sum_eq_single i0]
        · simp [σ]
        · intro k _ hk
          have hne : (0 : Fin (n + 1)) ≠ σ k := by
            intro heq
            apply hk
            have h1 := congr_arg σ heq
            simpa [σ] using h1.symm
          simp [hne]
        · intro h
          exact absurd (Finset.mem_univ _) h
      rw [h0]
      exact hi0
    have hw_eig : M0.mulVec w = lam • w := by
      simp only [M0, w]
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc S M S, Matrix.mul_assoc S (M * S) S,
          Matrix.mul_assoc M S S, hSS, mul_one, ← Matrix.mulVec_mulVec, hv_eig, Matrix.mulVec_smul]
    let P1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.of fun i j =>
      if j = 0 then w i else if i = j then 1 else 0
    let Q1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.of fun i j =>
      if j = 0 then (if i = 0 then (w 0)⁻¹ else -(w 0)⁻¹ * w i)
      else if i = j then 1 else 0
    have hP1Q1 : P1 * Q1 = 1 := by
      ext i j
      simp only [Matrix.mul_apply, P1, Q1, Matrix.of_apply, Matrix.one_apply]
      by_cases hj : j = 0
      · subst hj
        rw [Fin.sum_univ_succ]
        simp only [↓reduceIte, Fin.succ_ne_zero]
        by_cases hi : i = 0
        · subst hi
          have hzero : ∀ x : Fin n, (0 : Fin (n + 1)) ≠ x.succ :=
            fun x => (Fin.succ_ne_zero x).symm
          simp [mul_inv_cancel₀ hw0, hzero]
        · obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.mpr hi
          rw [Finset.sum_eq_single i']
          · simp only [↓reduceIte, Fin.succ_ne_zero, one_mul]
            ring
          · intro k _ hk
            have : Fin.succ i' ≠ Fin.succ k := by
              intro h; exact hk (Fin.succ_inj.mp h).symm
            simp [this]
          · intro h
            exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_single j]
        · simp [hj]
        · intro k _ hk
          simp [hj, hk]
        · intro h
          exact absurd (Finset.mem_univ _) h
    have hQ1P1 : Q1 * P1 = 1 := by
      ext i j
      simp only [Matrix.mul_apply, P1, Q1, Matrix.of_apply, Matrix.one_apply]
      by_cases hj : j = 0
      · subst hj
        rw [Fin.sum_univ_succ]
        simp only [↓reduceIte, Fin.succ_ne_zero]
        by_cases hi : i = 0
        · subst hi
          have hzero : ∀ x : Fin n, (0 : Fin (n + 1)) ≠ x.succ :=
            fun x => (Fin.succ_ne_zero x).symm
          simp [inv_mul_cancel₀ hw0, hzero]
        · obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.mpr hi
          rw [Finset.sum_eq_single i']
          · simp only [↓reduceIte, Fin.succ_ne_zero, one_mul]
            have hmul : -(w 0)⁻¹ * w (Fin.succ i') * w 0 = -w (Fin.succ i') := by
              calc -(w 0)⁻¹ * w (Fin.succ i') * w 0
                  = -((w 0)⁻¹ * w 0) * w (Fin.succ i') := by ring
                _ = -1 * w (Fin.succ i') := by rw [inv_mul_cancel₀ hw0]
                _ = -w (Fin.succ i') := by ring
            rw [hmul, neg_add_cancel]
          · intro k _ hk
            have : Fin.succ i' ≠ Fin.succ k := by
              intro h; exact hk (Fin.succ_inj.mp h).symm
            simp [this]
          · intro h
            exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_single j]
        · simp [hj]
        · intro k _ hk
          simp [hj, hk]
        · intro h
          exact absurd (Finset.mem_univ _) h
    have hM0P1 : ∀ k, (M0 * P1) k 0 = lam * P1 k 0 := by
      intro k
      have hk := congr_fun hw_eig k
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, P1] using hk
    let M1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Q1 * M0 * P1
    have hM1_col0 : ∀ i : Fin (n + 1), i ≠ 0 → M1 i 0 = 0 := by
      intro i hi
      simp only [M1]
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      have hsum : ∑ k, Q1 i k * (M0 * P1) k 0 = lam * (Q1 * P1) i 0 := by
        rw [Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hM0P1 k]
        ring
      rw [hsum, hQ1P1, Matrix.one_apply_ne hi, mul_zero]
    let M' : Matrix (Fin n) (Fin n) ℂ := M1.submatrix Fin.succ Fin.succ
    obtain ⟨P', Q', U', hP'Q', hQ'P', hU'_tri, hM'⟩ := exists_upperTriangular n M'
    have hU'_eq : Q' * M' * P' = U' := by
      rw [← hM', ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQ'P', one_mul, Matrix.mul_assoc,
          hQ'P', mul_one]
    let P2 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.of fun i j =>
      Fin.cases (Fin.cases 1 (fun _ => 0) j) (fun i' => Fin.cases 0 (fun j' => P' i' j') j) i
    let Q2 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.of fun i j =>
      Fin.cases (Fin.cases 1 (fun _ => 0) j) (fun i' => Fin.cases 0 (fun j' => Q' i' j') j) i
    have hP2Q2 : P2 * Q2 = 1 := by
      ext i j
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · simp [Matrix.mul_apply, Fin.sum_univ_succ, P2, Q2]
      · simp [Matrix.mul_apply, Fin.sum_univ_succ, P2, Q2, (Fin.succ_ne_zero j').symm]
      · simp [Matrix.mul_apply, Fin.sum_univ_succ, P2, Q2]
      · have hij : (P' * Q') i' j' = (1 : Matrix (Fin n) (Fin n) ℂ) i' j' := by rw [hP'Q']
        simpa [Matrix.mul_apply, Fin.sum_univ_succ, P2, Q2, Matrix.one_apply] using hij
    have hQ2P2 : Q2 * P2 = 1 := by
      ext i j
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · simp [Matrix.mul_apply, Fin.sum_univ_succ, P2, Q2]
      · simp [Matrix.mul_apply, Fin.sum_univ_succ, P2, Q2, (Fin.succ_ne_zero j').symm]
      · simp [Matrix.mul_apply, Fin.sum_univ_succ, P2, Q2]
      · have hij : (Q' * P') i' j' = (1 : Matrix (Fin n) (Fin n) ℂ) i' j' := by rw [hQ'P']
        simpa [Matrix.mul_apply, Fin.sum_univ_succ, P2, Q2, Matrix.one_apply] using hij
    let U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Q2 * M1 * P2
    have hU_tri : U.BlockTriangular id := by
      intro i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · intro hji
        exact absurd hji (Fin.not_lt_zero j)
      · refine Fin.cases ?_ (fun j' => ?_) j
        · intro _
          simp only [U, Matrix.mul_assoc, Matrix.mul_apply, Fin.sum_univ_succ, P2, Q2,
                     Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add]
          refine Finset.sum_eq_zero fun k _ => ?_
          rw [hM1_col0 (Fin.succ k) (Fin.succ_ne_zero k)]
          simp
        · intro hlt
          have hlt' : j' < i' := Fin.succ_lt_succ_iff.mp hlt
          have hsub : U (Fin.succ i') (Fin.succ j') = (Q' * M' * P') i' j' := by
            simp only [U, Matrix.mul_apply, Fin.sum_univ_succ, P2, Q2, Matrix.of_apply,
                       Fin.cases_zero, Fin.cases_succ, mul_zero, zero_mul, zero_add, M',
                       Matrix.submatrix_apply]
          rw [hsub, hU'_eq]
          exact hU'_tri hlt'
    refine ⟨S * P1 * P2, Q2 * Q1 * S, U, ?_, ?_, hU_tri, ?_⟩
    · calc (S * P1 * P2) * (Q2 * Q1 * S)
          = S * P1 * (P2 * Q2) * Q1 * S := by simp only [Matrix.mul_assoc]
        _ = S * (P1 * Q1) * S := by rw [hP2Q2, mul_one]; simp only [Matrix.mul_assoc]
        _ = S * S := by rw [hP1Q1, mul_one]
        _ = 1 := hSS
    · calc (Q2 * Q1 * S) * (S * P1 * P2)
          = Q2 * Q1 * (S * S) * P1 * P2 := by simp only [Matrix.mul_assoc]
        _ = Q2 * (Q1 * P1) * P2 := by rw [hSS, mul_one]; simp only [Matrix.mul_assoc]
        _ = Q2 * P2 := by rw [hQ1P1, mul_one]
        _ = 1 := hQ2P2
    · calc (S * P1 * P2) * U * (Q2 * Q1 * S)
          = S * P1 * (P2 * Q2) * M1 * (P2 * Q2) * Q1 * S := by
              simp only [U, Matrix.mul_assoc]
        _ = S * P1 * M1 * Q1 * S := by rw [hP2Q2, mul_one, mul_one]
        _ = S * (P1 * Q1) * M0 * (P1 * Q1) * S := by
              simp only [M1, Matrix.mul_assoc]
        _ = S * M0 * S := by rw [hP1Q1, mul_one, mul_one]
        _ = (S * S) * M * (S * S) := by simp only [M0, Matrix.mul_assoc]
        _ = M := by rw [hSS, one_mul, mul_one]

private lemma upperTriangular_pow_diag {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U.BlockTriangular id) : ∀ (m : ℕ) (i : Fin n), (U ^ m) i i = (U i i) ^ m
  | 0, i => by simp
  | m + 1, i => by
    rw [pow_succ, pow_succ, Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [upperTriangular_pow_diag hU m i]
    · intro k _ hki
      rcases lt_or_gt_of_ne hki with hlt | hgt
      · rw [(hU.pow m) hlt, zero_mul]
      · rw [hU hgt, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h

private lemma conj_pow {n : ℕ} {P Q U : Matrix (Fin n) (Fin n) ℂ}
    (hQP : Q * P = 1) (hPQ : P * Q = 1) : ∀ m : ℕ, (P * U * Q) ^ m = P * U ^ m * Q
  | 0 => by simp [hPQ]
  | m + 1 => by
    rw [pow_succ, pow_succ, conj_pow hQP hPQ m]
    calc P * U ^ m * Q * (P * U * Q)
        = P * U ^ m * (Q * P) * U * Q := by simp only [Matrix.mul_assoc]
      _ = P * (U ^ m * U) * Q := by rw [hQP, mul_one]; simp only [Matrix.mul_assoc]

private lemma conj_det {n : ℕ} {P Q M : Matrix (Fin n) (Fin n) ℂ}
    (hPQ : P * Q = 1) : (P * M * Q).det = M.det := by
  rw [Matrix.det_mul, Matrix.det_mul]
  have h1 : P.det * Q.det = 1 := by
    rw [← Matrix.det_mul, hPQ, Matrix.det_one]
  calc P.det * M.det * Q.det = M.det * (P.det * Q.det) := by ring
    _ = M.det := by rw [h1, mul_one]

private lemma conj_upperTriangular_spectrum {n : ℕ} {P Q U B : Matrix (Fin n) (Fin n) ℂ}
    (hPQ : P * Q = 1) (hU : U.BlockTriangular id) (hB : P * U * Q = B) (μ : ℂ) :
    μ ∈ spectrum ℂ B ↔ ∃ i : Fin n, μ = U i i := by
  rw [mem_spectrum_iff_det_eq_zero]
  have hsub : μ • (1 : Matrix (Fin n) (Fin n) ℂ) - B = P * (μ • 1 - U) * Q := by
    rw [← hB, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        mul_one, hPQ]
  have htri : (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - U).BlockTriangular id := by
    have h1 : (μ • (1 : Matrix (Fin n) (Fin n) ℂ)).BlockTriangular id := by
      intro i j hij
      have hne : i ≠ j := ne_of_gt hij
      simp only [Matrix.smul_apply, smul_eq_mul]
      rw [Matrix.one_apply_ne hne, mul_zero]
    exact h1.sub hU
  rw [hsub, conj_det hPQ, Matrix.det_of_isUpperTriangular htri]
  simp [Finset.prod_eq_zero_iff, sub_eq_zero]

private lemma hasSum_pow_div_succ {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ => z ^ (k + 1) / ((k : ℂ) + 1)) (-Complex.log (1 - z)) := by
  have h := (hasSum_nat_add_iff' 1).mpr (Complex.hasSum_taylorSeries_neg_log hz)
  simpa using h

private lemma exp_neg_tsum_pow_div_succ {z : ℂ} (hz : ‖z‖ < 1) :
    Complex.exp (-∑' k : ℕ, z ^ (k + 1) / ((k : ℂ) + 1)) = 1 - z := by
  rw [(hasSum_pow_div_succ hz).tsum_eq, neg_neg]
  apply Complex.exp_log
  intro h
  have h1 : z = 1 := (sub_eq_zero.mp h).symm
  rw [h1, norm_one] at hz
  exact lt_irrefl 1 hz

private lemma part1 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hGood : Good A) :
    Summable (term A) ∧ A.det = Complex.exp (-∑' k, term A k) := by
  obtain ⟨P, Q, U, hPQ, hQP, hU, hB⟩ := exists_upperTriangular n (1 - A)
  have hnorm : ∀ i : Fin n, ‖U i i‖ < 1 := fun i =>
    hGood (U i i) ((conj_upperTriangular_spectrum hPQ hU hB (U i i)).mpr ⟨i, rfl⟩)
  have hterm : ∀ k : ℕ, term A k = ∑ i : Fin n, (U i i) ^ (k + 1) / ((k : ℂ) + 1) := by
    intro k
    unfold term
    have htr : ((1 - A) ^ (k + 1)).trace = ∑ i : Fin n, (U i i) ^ (k + 1) := by
      rw [← hB, conj_pow hQP hPQ (k + 1), Matrix.trace_mul_comm, ← Matrix.mul_assoc,
          hQP, one_mul]
      simp only [Matrix.trace, Matrix.diag]
      exact Finset.sum_congr rfl fun i _ => upperTriangular_pow_diag hU (k + 1) i
    rw [htr, Finset.sum_div]
  have hsum_i : ∀ i : Fin n, Summable (fun k : ℕ => (U i i) ^ (k + 1) / ((k : ℂ) + 1)) :=
    fun i => (hasSum_pow_div_succ (hnorm i)).summable
  have hfun : term A = fun k : ℕ => ∑ i : Fin n, (U i i) ^ (k + 1) / ((k : ℂ) + 1) := by
    ext k
    exact hterm k
  have hsum : Summable (term A) := by
    rw [hfun]
    exact summable_sum fun i _ => hsum_i i
  refine ⟨hsum, ?_⟩
  have htsum : ∑' k, term A k = ∑ i : Fin n, ∑' k : ℕ, (U i i) ^ (k + 1) / ((k : ℂ) + 1) := by
    rw [hfun]
    exact Summable.tsum_finsetSum fun i _ => hsum_i i
  rw [htsum, ← Finset.sum_neg_distrib, Complex.exp_sum]
  have hprod : ∏ i : Fin n, Complex.exp (-∑' k : ℕ, (U i i) ^ (k + 1) / ((k : ℂ) + 1)) =
      ∏ i : Fin n, (1 - U i i) :=
    Finset.prod_congr rfl fun i _ => exp_neg_tsum_pow_div_succ (hnorm i)
  rw [hprod]
  have hA : A = P * (1 - U) * Q := by
    have h1 : A = 1 - (1 - A) := by abel
    rw [h1, ← hB, Matrix.mul_sub, Matrix.sub_mul, mul_one, hPQ]
  have h1U : (1 - U).BlockTriangular id :=
    Matrix.blockTriangular_one.sub hU
  rw [hA, conj_det hPQ, Matrix.det_of_isUpperTriangular h1U]
  simp

private lemma one_sub_mul_mem_spectrum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (c μ : ℂ) (hμ : μ ∈ spectrum ℂ A) : 1 - c * μ ∈ spectrum ℂ (1 - c • A) := by
  rw [mem_spectrum_iff_det_eq_zero] at hμ ⊢
  have heq : (1 - c * μ) • (1 : Matrix (Fin n) (Fin n) ℂ) - (1 - c • A) =
      (-c) • (μ • 1 - A) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> ring
  rw [heq, Matrix.det_smul, hμ, mul_zero]

private lemma mem_spectrum_one_sub_smul_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    {c : ℂ} (hc : c ≠ 0) (ν : ℂ) :
    ν ∈ spectrum ℂ (1 - c • A) ↔ (1 - ν) / c ∈ spectrum ℂ A := by
  rw [mem_spectrum_iff_det_eq_zero, mem_spectrum_iff_det_eq_zero]
  have heq : ν • (1 : Matrix (Fin n) (Fin n) ℂ) - (1 - c • A) =
      (-c) • (((1 - ν) / c) • 1 - A) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> field_simp [hc] <;> ring
  rw [heq, Matrix.det_smul, mul_eq_zero]
  have hcn : (-c) ^ Fintype.card (Fin n) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr hc)
  exact or_iff_right hcn

private lemma part2 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    (∃ c : ℂ, Good (c • A)) ↔ ∃ w : ℂ, ∀ μ ∈ spectrum ℂ A, 0 < (w * μ).re := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, fun μ hμ => ?_⟩
    have hlt : ‖1 - c * μ‖ < 1 := hc (1 - c * μ) (one_sub_mul_mem_spectrum A c μ hμ)
    have hsq : Complex.normSq (1 - c * μ) < 1 := by
      rw [Complex.normSq_eq_norm_sq]
      nlinarith [norm_nonneg (1 - c * μ)]
    rw [Complex.normSq_apply] at hsq
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub] at hsq
    nlinarith [sq_nonneg (c * μ).re, sq_nonneg (c * μ).im]
  · rintro ⟨w, hw⟩
    obtain ⟨P, Q, U, hPQ, _, hU, hA⟩ := exists_upperTriangular n A
    let S : Finset ℂ := Finset.univ.image fun i : Fin n => U i i
    have hS_mem : ∀ μ, μ ∈ S ↔ μ ∈ spectrum ℂ A := by
      intro μ
      rw [conj_upperTriangular_spectrum hPQ hU hA]
      simp [S, eq_comm]
    by_cases hS : S.Nonempty
    · let m : ℝ := S.inf' hS fun μ => (w * μ).re
      have hm_pos : 0 < m :=
        (Finset.lt_inf'_iff hS).mpr fun μ hμ => hw μ ((hS_mem μ).mp hμ)
      let M : ℝ := 1 + ∑ μ ∈ S, Complex.normSq (w * μ)
      have hM_pos : 0 < M := by
        have hnn : 0 ≤ ∑ μ ∈ S, Complex.normSq (w * μ) :=
          Finset.sum_nonneg fun μ _ => Complex.normSq_nonneg _
        linarith
      let t : ℝ := m / M
      have ht_pos : 0 < t := div_pos hm_pos hM_pos
      have hw_ne : w ≠ 0 := by
        obtain ⟨μ0, hμ0⟩ := hS
        have h0 := hw μ0 ((hS_mem μ0).mp hμ0)
        intro h
        rw [h, zero_mul, Complex.zero_re] at h0
        exact lt_irrefl 0 h0
      let c : ℂ := (t : ℂ) * w
      have hc_ne : c ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr ht_pos.ne') hw_ne
      refine ⟨c, fun ν hν => ?_⟩
      have hμ : (1 - ν) / c ∈ spectrum ℂ A :=
        (mem_spectrum_one_sub_smul_iff A hc_ne ν).mp hν
      set μ := (1 - ν) / c
      have hμS : μ ∈ S := (hS_mem μ).mpr hμ
      set z := w * μ
      have hν_eq : ν = 1 - (t : ℂ) * z := by
        have h1 : c * μ = 1 - ν := mul_div_cancel₀ (1 - ν) hc_ne
        calc ν = 1 - c * μ := by linear_combination h1
          _ = 1 - (t : ℂ) * z := by simp [c, z, mul_assoc]
      have hre : m ≤ z.re := Finset.inf'_le (fun u => (w * u).re) hμS
      have hnsq_lt : Complex.normSq z < M := by
        have hle : Complex.normSq (w * μ) ≤ ∑ u ∈ S, Complex.normSq (w * u) :=
          Finset.single_le_sum (f := fun u => Complex.normSq (w * u))
            (fun u _ => Complex.normSq_nonneg _) hμS
        linarith
      have hsq : Complex.normSq ν < 1 := by
        rw [hν_eq, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
                   Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_im, Complex.one_im,
                   Complex.mul_im, zero_sub, add_zero]
        have hnsq : z.re * z.re + z.im * z.im = Complex.normSq z :=
          (Complex.normSq_apply z).symm
        have htM : t * M = m := div_mul_cancel₀ m hM_pos.ne'
        have hstep : t * (z.re * z.re + z.im * z.im) < m := by
          rw [hnsq, ← htM]
          exact mul_lt_mul_of_pos_left hnsq_lt ht_pos
        nlinarith
      rw [Complex.normSq_eq_norm_sq] at hsq
      nlinarith [norm_nonneg ν]
    · refine ⟨1, fun ν hν => ?_⟩
      have hμ : (1 - ν) / 1 ∈ spectrum ℂ A :=
        (mem_spectrum_one_sub_smul_iff A one_ne_zero ν).mp hν
      exact absurd ⟨(1 - ν) / 1, (hS_mem _).mpr hμ⟩ hS

private lemma part3 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hspec : ∀ μ ∈ ({1, -1, Complex.I, -Complex.I} : Set ℂ), μ ∈ spectrum ℂ A) :
    ¬ ∃ c : ℂ, Good (c • A) := by
  intro hc
  obtain ⟨w, hw⟩ := (part2 A).mp hc
  have h1 : 0 < (w * 1).re := hw 1 (hspec 1 (by simp))
  have h2 : 0 < (w * (-1)).re := hw (-1) (hspec (-1) (by simp))
  simp only [mul_one, mul_neg, Complex.neg_re] at h1 h2
  linarith

private lemma part4 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hn : 0 < n) (hA : A.PosDef) :
    Good (A.trace⁻¹ • A) ∧ Summable (term (A.trace⁻¹ • A)) ∧
      A.det = A.trace ^ n * Complex.exp (-∑' k, term (A.trace⁻¹ • A) k) := by
  have hH : A.IsHermitian := hA.isHermitian
  let ev : Fin n → ℝ := hH.eigenvalues
  have hev_pos : ∀ i : Fin n, 0 < ev i := hA.eigenvalues_pos
  let T : ℝ := ∑ i : Fin n, ev i
  have htr : A.trace = (T : ℂ) := by
    rw [hH.trace_eq_sum_eigenvalues]
    simp only [T, Complex.ofReal_sum]
    rfl
  have hT_pos : 0 < T := by
    have hle : ev ⟨0, hn⟩ ≤ T :=
      Finset.single_le_sum (fun i _ => (hev_pos i).le) (Finset.mem_univ (⟨0, hn⟩ : Fin n))
    exact lt_of_lt_of_le (hev_pos ⟨0, hn⟩) hle
  have htr_ne : A.trace ≠ 0 := by
    rw [htr]
    exact Complex.ofReal_ne_zero.mpr hT_pos.ne'
  have hspec_A : ∀ μ ∈ spectrum ℂ A, ∃ i : Fin n, μ = (ev i : ℂ) := by
    intro μ hμ
    have hst := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hst
    let Uu : Matrix (Fin n) (Fin n) ℂ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
    have hPQ : Uu * star Uu = 1 :=
      Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
    let D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (RCLike.ofReal ∘ ev)
    have hD_tri : D.BlockTriangular id := Matrix.blockTriangular_diagonal _
    have hspec_iff := conj_upperTriangular_spectrum hPQ hD_tri hst.symm μ
    obtain ⟨i, hi⟩ := hspec_iff.mp hμ
    exact ⟨i, by simpa [D] using hi⟩
  have hGood : Good (A.trace⁻¹ • A) := by
    intro ν hν
    have hμ : (1 - ν) / A.trace⁻¹ ∈ spectrum ℂ A :=
      (mem_spectrum_one_sub_smul_iff A (inv_ne_zero htr_ne) ν).mp hν
    obtain ⟨i, hi⟩ := hspec_A _ hμ
    have hν_eq : ν = ((1 - ev i / T : ℝ) : ℂ) := by
      have h1 : A.trace⁻¹ * ((1 - ν) / A.trace⁻¹) = 1 - ν :=
        mul_div_cancel₀ (1 - ν) (inv_ne_zero htr_ne)
      have h2 : ν = 1 - A.trace⁻¹ * (ev i : ℂ) := by
        rw [hi] at h1
        linear_combination h1
      rw [h2, htr]
      push_cast
      ring
    rw [hν_eq, Complex.norm_real, Real.norm_eq_abs]
    have hdiv_pos : 0 < ev i / T := div_pos (hev_pos i) hT_pos
    have hle_T : ev i ≤ T :=
      Finset.single_le_sum (fun j _ => (hev_pos j).le) (Finset.mem_univ i)
    have hdiv_le : ev i / T ≤ 1 := (div_le_one hT_pos).mpr hle_T
    rw [abs_of_nonneg (by linarith)]
    linarith
  obtain ⟨hsum, hdet⟩ := part1 (A.trace⁻¹ • A) hGood
  refine ⟨hGood, hsum, ?_⟩
  rw [Matrix.det_smul, Fintype.card_fin] at hdet
  calc A.det = (A.trace * A.trace⁻¹) ^ n * A.det := by
        rw [mul_inv_cancel₀ htr_ne, one_pow, one_mul]
    _ = A.trace ^ n * ((A.trace⁻¹) ^ n * A.det) := by
        rw [mul_pow, mul_assoc]
    _ = A.trace ^ n * Complex.exp (-∑' k, term (A.trace⁻¹ • A) k) := by
        rw [hdet]

end MO443809C2

theorem OMA.solution : type_of% @OMA.S_mo_443809_c2.main := by
  intro n A
  exact ⟨MO443809C2.part1 A, MO443809C2.part2 A, MO443809C2.part3 A, MO443809C2.part4 A⟩
