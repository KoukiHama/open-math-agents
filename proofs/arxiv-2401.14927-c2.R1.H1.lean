import OMAReductions.R_arxiv_2401_14927_c2_R1
import Mathlib

-- Proof of arxiv-2401.14927-c2.R1.H1: symmetric Eulerian digraphs (Proposition 5.2 of arXiv:2401.14927).

namespace OMA.P_arxiv_2401_14927_c2_R1_H1

open OMA.S_arxiv_2401_14927_c2 Polynomial

lemma reducedLaplacian_symm {n : ℕ} (A : Fin (n + 1) → Fin (n + 1) → ℕ)
    (hsym : ∀ i j, A i j = A j i) (i j : Fin n) :
    reducedLaplacian A j i = reducedLaplacian A i j := by
  simp only [reducedLaplacian, laplacian]
  by_cases h : i = j
  · subst h; simp
  · have hj : j.succ ≠ i.succ := fun hc => h (Fin.succ_injective _ hc).symm
    have hi : i.succ ≠ j.succ := fun hc => h (Fin.succ_injective _ hc)
    rw [if_neg hj, if_neg hi, hsym]

lemma alexander_symm {n : ℕ} (A : Fin (n + 1) → Fin (n + 1) → ℕ)
    (hsym : ∀ i j, A i j = A j i) :
    alexander A = C (reducedLaplacian A).det * (1 + X) ^ n := by
  dsimp only [alexander]
  have hmat :
      (fun i j : Fin n =>
        (C (reducedLaplacian A i j) + X * C (reducedLaplacian A j i) : ℤ[X])) =
      (1 + X : ℤ[X]) • (reducedLaplacian A).map (C : ℤ →+* ℤ[X]) := by
    ext i j
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      reducedLaplacian_symm A hsym i j]
    ring
  rw [hmat, Matrix.det_smul, Fintype.card_fin]
  have hdet : ((reducedLaplacian A).map (C : ℤ →+* ℤ[X])).det = C (reducedLaplacian A).det := by
    simpa using (RingHom.map_det (C : ℤ →+* ℤ[X]) (reducedLaplacian A)).symm
  rw [hdet, mul_comm]

lemma coeff_alexander_symm {n : ℕ} (A : Fin (n + 1) → Fin (n + 1) → ℕ)
    (hsym : ∀ i j, A i j = A j i) (k : ℕ) :
    (alexander A).coeff k = (reducedLaplacian A).det * (n.choose k : ℤ) := by
  rw [alexander_symm A hsym, coeff_C_mul]
  have hexp : (1 + X : ℤ[X]) ^ n = (X + 1) ^ n := by rw [add_comm]
  rw [hexp, coeff_X_add_one_pow]

lemma choose_log_concave (n k : ℕ) :
    n.choose k * n.choose (k + 2) ≤ n.choose (k + 1) ^ 2 := by
  by_cases h : k + 2 ≤ n
  · have h1 : (k + 1) * n.choose (k + 1) = (n - k) * n.choose k := by
      have := Nat.choose_succ_right_eq n k
      linarith
    have h2 : (k + 2) * n.choose (k + 2) = (n - (k + 1)) * n.choose (k + 1) := by
      have := Nat.choose_succ_right_eq n (k + 1)
      linarith
    have hlhs : (k + 2) * (n - k) * (n.choose k * n.choose (k + 2)) =
        (k + 1) * (n - (k + 1)) * (n.choose (k + 1) ^ 2) := by
      calc (k + 2) * (n - k) * (n.choose k * n.choose (k + 2))
          = ((n - k) * n.choose k) * ((k + 2) * n.choose (k + 2)) := by ring
        _ = ((k + 1) * n.choose (k + 1)) * ((n - (k + 1)) * n.choose (k + 1)) := by
            rw [← h1, h2]
        _ = (k + 1) * (n - (k + 1)) * (n.choose (k + 1) ^ 2) := by ring
    have hcmp : (k + 1) * (n - (k + 1)) ≤ (k + 2) * (n - k) := by
      have hs : n - (k + 1) ≤ n - k := by omega
      exact Nat.mul_le_mul (by omega) hs
    have hpos : 0 < (k + 2) * (n - k) := Nat.mul_pos (by omega) (by omega)
    nlinarith
  · have hzero : n.choose (k + 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [hzero, mul_zero]
    exact Nat.zero_le _

end OMA.P_arxiv_2401_14927_c2_R1_H1

theorem OMA.solution : OMA.R_arxiv_2401_14927_c2_R1.H1 := by
  intro n A _hE hsym
  refine ⟨?_, ?_⟩
  · intro k
    simp only [OMA.P_arxiv_2401_14927_c2_R1_H1.coeff_alexander_symm A hsym]
    have hlc : (n.choose k : ℤ) * (n.choose (k + 2) : ℤ) ≤ (n.choose (k + 1) : ℤ) ^ 2 := by
      exact_mod_cast OMA.P_arxiv_2401_14927_c2_R1_H1.choose_log_concave n k
    have hsq : 0 ≤ (OMA.S_arxiv_2401_14927_c2.reducedLaplacian A).det ^ 2 := sq_nonneg _
    have hmul := mul_le_mul_of_nonneg_left hlc hsq
    linarith
  · intro i j l hij hjl hi hl
    rw [OMA.P_arxiv_2401_14927_c2_R1_H1.coeff_alexander_symm A hsym] at hi hl ⊢
    have hdet : (OMA.S_arxiv_2401_14927_c2.reducedLaplacian A).det ≠ 0 :=
      left_ne_zero_of_mul hi
    have hcl : n.choose l ≠ 0 := by
      intro hz
      exact hl (by rw [hz]; simp)
    have hl_le : l ≤ n := by
      by_contra hgt
      exact hcl (Nat.choose_eq_zero_of_lt (by omega))
    have hcj : n.choose j ≠ 0 := (Nat.choose_pos (by omega)).ne'
    exact mul_ne_zero hdet (by exact_mod_cast hcj)
