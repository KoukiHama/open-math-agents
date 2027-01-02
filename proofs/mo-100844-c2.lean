import OMAStatements.S_mo_100844_c2
import Mathlib
open OMA.S_mo_100844_c2
open scoped BigOperators

lemma det_sub0 {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) :
    Matrix.det (A.submatrix Fin.succ (Fin.succAbove (0 : Fin 4))) =
      A 1 1 * A 2 2 * A 3 3 - A 1 1 * A 2 3 * A 3 2
      - A 1 2 * A 2 1 * A 3 3 + A 1 2 * A 2 3 * A 3 1
      + A 1 3 * A 2 1 * A 3 2 - A 1 3 * A 2 2 * A 3 1 := by
  rw [Matrix.det_fin_three]
  rfl

lemma det_sub1 {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) :
    Matrix.det (A.submatrix Fin.succ (Fin.succAbove (1 : Fin 4))) =
      A 1 0 * A 2 2 * A 3 3 - A 1 0 * A 2 3 * A 3 2
      - A 1 2 * A 2 0 * A 3 3 + A 1 2 * A 2 3 * A 3 0
      + A 1 3 * A 2 0 * A 3 2 - A 1 3 * A 2 2 * A 3 0 := by
  rw [Matrix.det_fin_three]
  rfl

lemma det_sub2 {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) :
    Matrix.det (A.submatrix Fin.succ (Fin.succAbove (2 : Fin 4))) =
      A 1 0 * A 2 1 * A 3 3 - A 1 0 * A 2 3 * A 3 1
      - A 1 1 * A 2 0 * A 3 3 + A 1 1 * A 2 3 * A 3 0
      + A 1 3 * A 2 0 * A 3 1 - A 1 3 * A 2 1 * A 3 0 := by
  rw [Matrix.det_fin_three]
  rfl

lemma det_sub3 {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) :
    Matrix.det (A.submatrix Fin.succ (Fin.succAbove (3 : Fin 4))) =
      A 1 0 * A 2 1 * A 3 2 - A 1 0 * A 2 2 * A 3 1
      - A 1 1 * A 2 0 * A 3 2 + A 1 1 * A 2 2 * A 3 0
      + A 1 2 * A 2 0 * A 3 1 - A 1 2 * A 2 1 * A 3 0 := by
  rw [Matrix.det_fin_three]
  rfl

set_option maxHeartbeats 2000000 in
lemma det_four {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) :
    A.det = A 0 0 * Matrix.det (A.submatrix Fin.succ (Fin.succAbove (0 : Fin 4)))
      - A 0 1 * Matrix.det (A.submatrix Fin.succ (Fin.succAbove (1 : Fin 4)))
      + A 0 2 * Matrix.det (A.submatrix Fin.succ (Fin.succAbove (2 : Fin 4)))
      - A 0 3 * Matrix.det (A.submatrix Fin.succ (Fin.succAbove (3 : Fin 4))) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  rw [det_sub0, det_sub1, det_sub2, det_sub3]
  norm_num
  ring

lemma entry_mul_alt {R : Type*} [CommRing R]
    (B M : Matrix (Fin 4) (Fin 4) R) (hM : IsAlt M) (i j : Fin 4) :
    (B * M * B.transpose) i j =
      (B i 0 * B j 1 - B i 1 * B j 0) * M 0 1
      + (B i 0 * B j 2 - B i 2 * B j 0) * M 0 2
      + (B i 0 * B j 3 - B i 3 * B j 0) * M 0 3
      + (B i 1 * B j 2 - B i 2 * B j 1) * M 1 2
      + (B i 1 * B j 3 - B i 3 * B j 1) * M 1 3
      + (B i 2 * B j 3 - B i 3 * B j 2) * M 2 3 := by
  have h00 : M 0 0 = 0 := hM.1 0
  have h11 : M 1 1 = 0 := hM.1 1
  have h22 : M 2 2 = 0 := hM.1 2
  have h33 : M 3 3 = 0 := hM.1 3
  have hskew : ∀ i j : Fin 4, M j i = - M i j := by
    intro i j
    have h := congrArg (fun X : Matrix (Fin 4) (Fin 4) R => X i j) hM.2
    simpa [Matrix.transpose_apply] using h
  have h10 : M 1 0 = - M 0 1 := hskew 0 1
  have h20 : M 2 0 = - M 0 2 := hskew 0 2
  have h30 : M 3 0 = - M 0 3 := hskew 0 3
  have h21 : M 2 1 = - M 1 2 := hskew 1 2
  have h31 : M 3 1 = - M 1 3 := hskew 1 3
  have h32 : M 3 2 = - M 2 3 := hskew 2 3
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
    h00, h11, h22, h33, h10, h20, h30, h21, h31, h32]
  ring

set_option maxHeartbeats 2000000 in
lemma pf_transform {R : Type*} [CommRing R]
    (B M : Matrix (Fin 4) (Fin 4) R) (hM : IsAlt M) :
    pf (B * M * B.transpose) = B.det * pf M := by
  have h01 := entry_mul_alt B M hM 0 1
  have h23 := entry_mul_alt B M hM 2 3
  have h02 := entry_mul_alt B M hM 0 2
  have h13 := entry_mul_alt B M hM 1 3
  have h03 := entry_mul_alt B M hM 0 3
  have h12 := entry_mul_alt B M hM 1 2
  unfold pf
  rw [h01, h23, h02, h13, h03, h12]
  rw [det_four B]
  rw [det_sub0 B, det_sub1 B, det_sub2 B, det_sub3 B]
  ring

set_option maxHeartbeats 2000000 in
lemma pf_square {R : Type*} [CommRing R]
    (M : Matrix (Fin 4) (Fin 4) R) (hM : IsAlt M) :
    pf M ^ 2 = M.det := by
  have h00 : M 0 0 = 0 := hM.1 0
  have h11 : M 1 1 = 0 := hM.1 1
  have h22 : M 2 2 = 0 := hM.1 2
  have h33 : M 3 3 = 0 := hM.1 3
  have hskew : ∀ i j : Fin 4, M j i = - M i j := by
    intro i j
    have h := congrArg (fun X : Matrix (Fin 4) (Fin 4) R => X i j) hM.2
    simpa [Matrix.transpose_apply] using h
  have h10 : M 1 0 = - M 0 1 := hskew 0 1
  have h20 : M 2 0 = - M 0 2 := hskew 0 2
  have h30 : M 3 0 = - M 0 3 := hskew 0 3
  have h21 : M 2 1 = - M 1 2 := hskew 1 2
  have h31 : M 3 1 = - M 1 3 := hskew 1 3
  have h32 : M 3 2 = - M 2 3 := hskew 2 3
  rw [det_four M]
  rw [det_sub0 M, det_sub1 M, det_sub2 M, det_sub3 M]
  unfold pf
  simp only [h00, h11, h22, h33, h10, h20, h30, h21, h31, h32]
  ring

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_100844_c2.main := by
  intro R inst B M N hM hN
  have htrans : ∀ (A : Matrix (Fin 4) (Fin 4) R), IsAlt A →
      pf (B * A * B.transpose) = B.det * pf A := by
    intro A hA
    exact pf_transform B A hA
  have hsquare : ∀ (A : Matrix (Fin 4) (Fin 4) R), IsAlt A →
      pf A ^ 2 = A.det := by
    intro A hA
    exact pf_square A hA
  have hskewM : ∀ i j : Fin 4, M j i = - M i j := by
    intro i j
    have h := congrArg (fun X : Matrix (Fin 4) (Fin 4) R => X i j) hM.2
    simpa [Matrix.transpose_apply] using h
  have hskewN : ∀ i j : Fin 4, N j i = - N i j := by
    intro i j
    have h := congrArg (fun X : Matrix (Fin 4) (Fin 4) R => X i j) hN.2
    simpa [Matrix.transpose_apply] using h
  have hlin : ∀ x y : R, IsAlt (x • M - y • N) := by
    intro x y
    constructor
    · intro i
      simp [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hM.1 i, hN.1 i]
    · ext i j
      simp only [Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.neg_apply, smul_eq_mul]
      rw [hskewM i j, hskewN i j]
      ring
  refine ⟨htrans M hM, hsquare M hM, ?_, ?_⟩
  · intro hdet
    rw [htrans M hM, hdet]
    simp
  · intro hdet x y
    rw [htrans (x • M - y • N) (hlin x y), hdet]
    simp
