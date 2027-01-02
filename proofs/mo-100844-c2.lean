import OMAStatements.S_mo_100844_c2
import Mathlib

namespace OMA.MO100844C2

open OMA.S_mo_100844_c2

open OMA.S_mo_100844_c2

theorem mo100_det4 {R : Type} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) :
    A.det = A 0 0 * (A 1 1 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) - A 1 2 * (A 2 1 * A 3 3 - A 2 3 * A 3 1)
        + A 1 3 * (A 2 1 * A 3 2 - A 2 2 * A 3 1))
      - A 0 1 * (A 1 0 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) - A 1 2 * (A 2 0 * A 3 3 - A 2 3 * A 3 0)
        + A 1 3 * (A 2 0 * A 3 2 - A 2 2 * A 3 0))
      + A 0 2 * (A 1 0 * (A 2 1 * A 3 3 - A 2 3 * A 3 1) - A 1 1 * (A 2 0 * A 3 3 - A 2 3 * A 3 0)
        + A 1 3 * (A 2 0 * A 3 1 - A 2 1 * A 3 0))
      - A 0 3 * (A 1 0 * (A 2 1 * A 3 2 - A 2 2 * A 3 1) - A 1 1 * (A 2 0 * A 3 2 - A 2 2 * A 3 0)
        + A 1 2 * (A 2 0 * A 3 1 - A 2 1 * A 3 0)) := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove]
  ring

theorem mo100_alt {R : Type} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) (hM : IsAlt M) :
    (∀ i, M i i = 0) ∧ ∀ i j, M j i = - M i j := by
  refine ⟨hM.1, fun i j => ?_⟩
  have h := congrFun (congrFun hM.2 i) j
  simpa [Matrix.transpose_apply] using h

theorem mo100_key {R : Type} [CommRing R] (B M : Matrix (Fin 4) (Fin 4) R) (hM : IsAlt M) :
    pf (B * M * B.transpose) = B.det * pf M := by
  obtain ⟨hd, hs⟩ := mo100_alt M hM
  rw [mo100_det4]
  unfold pf
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
  rw [hs 0 1, hs 0 2, hs 0 3, hs 1 2, hs 1 3, hs 2 3, hd 0, hd 1, hd 2, hd 3]
  ring

theorem mo100_sq {R : Type} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) (hM : IsAlt M) :
    pf M ^ 2 = M.det := by
  obtain ⟨hd, hs⟩ := mo100_alt M hM
  rw [mo100_det4]
  unfold pf
  rw [hs 0 1, hs 0 2, hs 0 3, hs 1 2, hs 1 3, hs 2 3, hd 0, hd 1, hd 2, hd 3]
  ring

theorem mo100_pencil {R : Type} [CommRing R] (M N : Matrix (Fin 4) (Fin 4) R) (hM : IsAlt M)
    (hN : IsAlt N) (x y : R) : IsAlt (x • M - y • N) := by
  obtain ⟨hd, hs⟩ := hM
  obtain ⟨hd', hs'⟩ := hN
  refine ⟨fun i => by simp [hd i, hd' i], ?_⟩
  rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_smul, hs, hs', smul_neg,
    smul_neg]
  abel

theorem main' : 
    ∀ (R : Type) [CommRing R] (B M N : Matrix (Fin 4) (Fin 4) R),
      IsAlt M → IsAlt N →
      pf (B * M * B.transpose) = B.det * pf M ∧
      pf M ^ 2 = M.det ∧
      (B.det = 1 → pf (B * M * B.transpose) = pf M) ∧
      (B.det = 1 → ∀ x y : R,
        pf (B * (x • M - y • N) * B.transpose) = pf (x • M - y • N))
    := by
  intro R _ B M N hM hN
  refine ⟨mo100_key B M hM, mo100_sq M hM, fun hB => ?_, fun hB x y => ?_⟩
  · rw [mo100_key B M hM, hB, one_mul]
  · rw [mo100_key B _ (mo100_pencil M N hM hN x y), hB, one_mul]

end OMA.MO100844C2

theorem OMA.solution : type_of% @OMA.S_mo_100844_c2.main := by
  exact OMA.MO100844C2.main'
