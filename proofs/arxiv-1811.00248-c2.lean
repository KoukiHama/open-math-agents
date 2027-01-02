import OMAStatements.S_arxiv_1811_00248_c2
import Mathlib

namespace HankelCat
open Finset Matrix OMA.S_arxiv_1811_00248_c2

/-- Ballot numbers: coordinates of `x^n` in the orthogonal polynomials of the shifted Catalan moments. -/
def b (n k : ℕ) : ℚ := (2 * n + 1).choose (n + k + 1) - (2 * n + 1).choose (n + k + 2)

lemma b_zero_of_lt {n k : ℕ} (h : n < k) : b n k = 0 := by
  simp (disch := omega) [b, Nat.choose_eq_zero_of_lt]

lemma b_diag (n : ℕ) : b n n = 1 := by
  simp [b, two_mul]

lemma P (N m : ℕ) : ((N + 2).choose (m + 2) : ℚ) =
    N.choose m + 2 * N.choose (m + 1) + N.choose (m + 2) := by
  simp only [Nat.choose_succ_succ']; push_cast; ring

lemma b_succ_succ (n k : ℕ) : b (n + 1) (k + 1) = b n k + 2 * b n (k + 1) + b n (k + 2) := by
  unfold b
  rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 2 by ring, show n + 1 + (k + 1) + 1 = n + k + 1 + 2 by ring,
    show n + 1 + (k + 1) + 2 = n + k + 2 + 2 by ring, P, P]
  ring_nf

lemma b_succ_zero (n : ℕ) : b (n + 1) 0 = 2 * b n 0 + b n 1 := by
  unfold b
  rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 2 by ring, show n + 1 + 0 + 1 = n + 2 by ring,
    show n + 1 + 0 + 2 = n + 1 + 2 by ring, P, P,
    Nat.choose_symm_of_eq_add (show 2 * n + 1 = n + (n + 1) by ring)]
  ring_nf

/-- closed form of the coefficients as a difference of two binomials -/
lemma cf (r k : ℕ) : coeff (r + 1) k = (2 * k + r).choose (k + r) - (2 * k + r).choose (k + r + 1) := by
  have h := congrArg (Nat.cast : ℕ → ℚ) (Nat.choose_succ_right_eq (2 * k + r) (k + r))
  rw [show 2 * k + r - (k + r) = k by omega] at h
  unfold coeff
  rw [← add_assoc, Nat.choose_symm_of_eq_add (show 2 * k + r + 1 = k + (k + r + 1) by ring),
    Nat.choose_succ_succ', div_mul_eq_mul_div, div_eq_iff (by positivity)]
  push_cast at h ⊢
  linear_combination 2 * h

/-- tridiagonal Toeplitz entries -/
def J (c : ℚ) (l k : ℕ) : ℚ :=
  (if l = k then c else 0) + (if k + 1 = l then 1 else 0) + (if l + 1 = k then 1 else 0)

lemma b_row (c : ℚ) {n i k : ℕ} (hi : i < n) (hk : k < n) :
    ∑ l ∈ range n, b i l * J c l k = b (i + 1) k + (c - 2) * b i k := by
  have e : (if k + 1 < n then b i (k + 1) else 0) = b i (k + 1) :=
    ite_eq_left_iff.2 fun h => (b_zero_of_lt (by omega)).symm
  cases k with
  | zero => simp [J, mul_add, sum_add_distrib, hk, e, b_succ_zero]; ring
  | succ k => simp [J, mul_add, sum_add_distrib, hk, e, b_succ_succ, Nat.lt_of_succ_lt hk]; ring

def B (n : ℕ) : Matrix (Fin n) (Fin n) ℚ := fun i k => b i k
def Jm (c : ℚ) (n : ℕ) : Matrix (Fin n) (Fin n) ℚ := fun i k => J c i k

lemma Jsymm (c : ℚ) (n : ℕ) : (Jm c n)ᵀ = Jm c n := by
  ext i k; simp only [transpose_apply, Jm, J, eq_comm (a := (k : ℕ))]; ring

lemma BJ (c : ℚ) {n : ℕ} (i k : Fin n) : (B n * Jm c n) i k = b (i + 1) k + (c - 2) * b i k :=
  (Fin.sum_univ_eq_sum_range (fun l => b i l * J c l k) n).trans (b_row c i.2 k.2)

lemma gram (N i : ℕ) : ∀ j, i + j < N → ∑ k ∈ range N, b i k * b j k = b (i + j) 0 := by
  induction i with
  | zero =>
    intro j h
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt h
    simp [sum_range_succ', b_diag, b_zero_of_lt]
  | succ i ih =>
    intro j h
    have e : (B N * Jm 2 N * (B N)ᵀ)ᵀ = B N * Jm 2 N * (B N)ᵀ := by simp [Jsymm, Matrix.mul_assoc]
    have s := congrFun₂ e ⟨j, by omega⟩ ⟨i, by omega⟩
    simp only [transpose_apply, mul_apply (M := B N * _), BJ, sub_self, zero_mul, add_zero, B] at s
    rw [Fin.sum_univ_eq_sum_range (fun k => b (i + 1) k * b j k),
      Fin.sum_univ_eq_sum_range (fun k => b (j + 1) k * b i k)] at s
    simp_rw [s, mul_comm (b (j + 1) _)]
    rw [ih _ (by omega), add_right_comm, add_assoc]

lemma gram' {n i j : ℕ} (hi : i < n) : ∑ k : Fin n, b i k * b j k = b (i + j) 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => b i k * b j k), ← gram (n + i + j) i j (by omega)]
  exact sum_subset (range_subset_range.2 (by omega)) fun k _ hk => by
    rw [b_zero_of_lt (show i < k by simp at hk; omega), zero_mul]

lemma BJBt (c : ℚ) {n : ℕ} (i j : Fin n) :
    (B n * Jm c n * (B n)ᵀ) i j = b (i + j + 1) 0 + (c - 2) * b (i + j) 0 := by
  rw [show (i : ℕ) + j + 1 = j + (i + 1) by ring, ← gram' j.2, ← gram' i.2, mul_sum, ← sum_add_distrib, mul_apply]
  exact sum_congr rfl fun k _ => by rw [BJ]; simp only [transpose_apply, B]; ring

lemma hankel_of {r n : ℕ} (S : Matrix (Fin n) (Fin n) ℚ)
    (h : ∀ i j : Fin n, (B n * S * (B n)ᵀ) i j = coeff r (i + j)) : hankel r n = S.det := by
  have hB : (B n).det = 1 :=
    (det_of_isLowerTriangular _ fun _ _ h => b_zero_of_lt h).trans (prod_eq_one fun i _ => b_diag i)
  have e : (B n * S * (B n)ᵀ).det = S.det := by simp [hB]
  rw [← e]; exact congrArg det (Matrix.ext h).symm

lemma hankel_two (n : ℕ) : hankel 2 n = 1 :=
  (hankel_of 1 fun i j => by rw [mul_one]; exact (gram' i.2).trans (cf 1 _).symm).trans det_one

lemma hankel_three (n : ℕ) : hankel 3 n = (Jm 1 n).det :=
  hankel_of _ fun i j => by
    rw [BJBt, cf 2, b_succ_zero]
    unfold b
    rw [show 2 * ((i : ℕ) + j) + 2 = 2 * (i + j) + 1 + 1 by ring]
    simp only [Nat.choose_succ_succ']
    push_cast; ring_nf

/-- the corner correction -/
def E (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ := diagonal (Pi.single (Fin.last n) 1)

lemma hankel_four (n : ℕ) : hankel 4 (n + 1) = (Jm 2 (n + 1) * Jm 0 (n + 1) + E n).det :=
  hankel_of _ fun i j => by
    have h3 (i : Fin (n + 1)) : b (i + 1) (n + 1) = b i n := by
      rw [b_succ_succ, b_zero_of_lt i.2, b_zero_of_lt (i.2.trans (n + 1).lt_succ_self)]; ring
    have h1 := gram' (n := n + 2) (i := i + 1) (j := j + 1) (by omega)
    rw [Fin.sum_univ_castSucc] at h1
    simp only [Fin.val_castSucc, Fin.val_last, h3] at h1
    have hE : (B (n + 1) * E n * (B (n + 1))ᵀ) i j = b i n * b j n := by
      simp [E, B, mul_apply (N := (B _)ᵀ), mul_diagonal, Pi.single_apply]
    have h2 : B (n + 1) * (Jm 2 (n + 1) * Jm 0 (n + 1)) * (B (n + 1))ᵀ =
        B (n + 1) * Jm 2 (n + 1) * (B (n + 1) * Jm 0 (n + 1))ᵀ := by simp [Jsymm, Matrix.mul_assoc]
    have h4 : (B (n + 1) * Jm 2 (n + 1) * (B (n + 1) * Jm 0 (n + 1))ᵀ) i j =
        ∑ k : Fin (n + 1), b (i + 1) k * b (j + 1) k - 2 * ∑ k : Fin (n + 1), b j k * b (i + 1) k := by
      rw [mul_apply, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun k _ => by rw [transpose_apply, BJ, BJ]; ring
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, hE, h2, h4, gram' j.2, cf 3]
    have h5 := b_succ_zero (i + j + 1)
    rw [show (i : ℕ) + 1 + (j + 1) = i + j + 1 + 1 by ring] at h1
    rw [show (j : ℕ) + (i + 1) = i + j + 1 by ring]
    change _ = b (i + j + 1) 1
    linear_combination h1 + h5

lemma det_J (c : ℚ) (n : ℕ) : (Jm c (n + 2)).det = c * (Jm c (n + 1)).det - (Jm c n).det := by
  have h (n) : (Jm c (n + 1)).submatrix Fin.succ Fin.succ = Jm c n := by ext; simp [Jm, J]
  have h' : ((Jm c (n + 2)).submatrix Fin.succ (Fin.succAbove (Fin.succ 0))).submatrix
      (Fin.succAbove 0) Fin.succ = Jm c n := by
    ext; simp [Jm, J, Fin.succAbove]
  rw [det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ,
    det_succ_column_zero ((Jm c (n + 2)).submatrix Fin.succ (Fin.succAbove (Fin.succ 0))),
    Fin.sum_univ_succ, h', Fin.succAbove_zero, h]
  simp [Jm, J, Fin.succAbove]
  ring

lemma det_J0 (c : ℚ) : (Jm c 0).det = 1 := det_isEmpty
lemma det_J1 (c : ℚ) : (Jm c 1).det = c := by simp [Jm, J]

lemma det_two (n : ℕ) : (Jm 2 n).det = n + 1 ∧ (Jm 2 (n + 1)).det = n + 2 := by
  induction n with
  | zero => rw [det_J0, det_J1]; norm_num
  | succ n ih => refine ⟨by rw [ih.2]; push_cast; ring, ?_⟩; rw [det_J, ih.1, ih.2]; push_cast; ring

lemma det_zero (n j : ℕ) : (Jm 0 (j + n * 2)).det = (-1) ^ n * (Jm 0 j).det :=
  Function.Antiperiodic.add_nat_mul_eq (f := fun m => (Jm 0 m).det) (fun m => by simp [det_J]) n

lemma det_one' (n j : ℕ) : (Jm 1 (j + n * 3)).det = (-1) ^ n * (Jm 1 j).det :=
  Function.Antiperiodic.add_nat_mul_eq (f := fun m => (Jm 1 m).det)
    (fun m => by simp only [det_J]; ring) n

lemma corner (n : ℕ) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) :
    (M + E n).det = M.det + (M.submatrix Fin.castSucc Fin.castSucc).det := by
  have h1 : M + E n = M.updateRow (Fin.last n) (M (Fin.last n) + Pi.single (Fin.last n) 1) := by
    ext i j
    by_cases hi : i = Fin.last n
    · subst hi; simp [E, diagonal_apply, Pi.single_apply, eq_comm]
    · simp [E, diagonal_apply, hi]
  rw [h1, det_updateRow_add, updateRow_eq_self, ← adjugate_apply, adjugate_fin_succ_eq_det_submatrix]
  simp [Fin.succAbove_last, ← two_mul]

lemma trunc (n : ℕ) : (Jm 2 (n + 2) * Jm 0 (n + 2)).submatrix Fin.castSucc Fin.castSucc =
    Jm 2 (n + 1) * Jm 0 (n + 1) + E n := by
  ext i j
  rw [submatrix_apply, mul_apply, Fin.sum_univ_castSucc, Matrix.add_apply, mul_apply]
  congr 1
  have hi := i.2
  have hj := j.2
  simp [Jm, J, E, diagonal_apply, Pi.single_apply, Fin.ext_iff, show (i : ℕ) ≠ n + 1 by omega,
    show n + 1 + 1 ≠ (i : ℕ) by omega, show n + 1 ≠ (j : ℕ) by omega, show n + 1 + 1 ≠ (j : ℕ) by omega]
  split_ifs <;> simp_all

lemma h4_rec (n : ℕ) : hankel 4 (n + 2) = (n + 3) * (Jm 0 (n + 2)).det + hankel 4 (n + 1) := by
  rw [hankel_four (n + 1), corner, det_mul, trunc, ← hankel_four, (det_two _).1]; push_cast; ring

lemma h4_odd (n : ℕ) : hankel 4 (2 * n + 1) = (-1) ^ n * (n + 1) := by
  induction n with
  | zero => simp [hankel, coeff]
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 2 by ring, h4_rec, h4_rec, ih,
      show 2 * n + 1 + 2 = 1 + (n + 1) * 2 by ring, det_zero,
      show 2 * n + 1 + 1 = 0 + (n + 1) * 2 by ring, det_zero, det_J1, det_J0]
    push_cast; ring

lemma h4_even (n : ℕ) : hankel 4 (2 * n + 2) = -(-1) ^ n * (n + 2) := by
  rw [h4_rec, h4_odd, show 2 * n + 2 = 0 + (n + 1) * 2 by ring, det_zero, det_J0]; push_cast; ring

lemma h3 (n : ℕ) : hankel 3 (3 * n + 1) = (-1) ^ n ∧ hankel 3 (3 * n + 2) = 0 ∧
    hankel 3 (3 * n + 3) = -(-1) ^ n := by
  have e (j) : 3 * n + j = j + n * 3 := by ring
  have h2 : (Jm 1 2).det = 0 := by rw [det_J, det_J0, det_J1]; ring
  have h3 : (Jm 1 3).det = -1 := by rw [det_J, h2, det_J1]; ring
  simp [hankel_three, e, det_one', det_J1, h2, h3, -det_unique]

lemma rep0 (c : ℚ) (hc : c ≠ 0) {f : ℕ → ℚ} (h : ∀ n, f n = c) : represented 0 f :=
  ⟨.C c, Polynomial.degree_C hc, by simp [h]⟩

lemma rep1 (a c : ℚ) (ha : a ≠ 0) {f : ℕ → ℚ} (h : ∀ n : ℕ, f n = a * n + c) : represented 1 f :=
  ⟨Polynomial.C a * Polynomial.X + Polynomial.C c, Polynomial.degree_linear ha, by simp [h]⟩

end HankelCat

open HankelCat in
theorem OMA.solution : type_of% @OMA.S_arxiv_1811_00248_c2.main := by
  refine ⟨⟨rep0 1 one_ne_zero fun n => ?_, rep0 (-1) (by norm_num) fun n => ?_,
    rep0 1 one_ne_zero fun n => hankel_two _, rep1 1 1 one_ne_zero fun n => ?_,
    rep1 (-1) (-2) (by norm_num) fun n => ?_⟩,
    fun n => ⟨(h3 n).1, (h3 n).2.1, (h3 n).2.2, hankel_two _, h4_odd n, h4_even n⟩⟩
  · simp [(h3 n).1, ← mul_pow]
  · simp [(h3 n).2.2, ← mul_pow]
  · simp [h4_odd, ← mul_assoc, ← mul_pow]
  · simp [h4_even, ← mul_assoc, ← mul_pow]; ring
