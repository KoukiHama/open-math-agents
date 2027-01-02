import OMAStatements.S_mo_445329_c2

open Matrix OMA.S_mo_445329_c2
open scoped Matrix.Norms.L2Operator
namespace Slot35
variable {n : ℕ}

lemma hsAdj (W X Y : Matrix (Fin n) (Fin n) ℂ) : hs (S W X) Y = hs (F W Y) X := by
  have tr (P Q : Matrix (Fin n) (Fin n) ℂ) : hs P Q = Matrix.trace (Pᴴ * Q) := by
    simp only [hs, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact Finset.sum_comm
  rw [tr, tr, S, F, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_mul W, Matrix.conjTranspose_conjTranspose,
    ← Matrix.mul_assoc Wᴴ X W⁻¹, Matrix.mul_assoc (Wᴴ * X) W⁻¹ Y,
    Matrix.trace_mul_comm (Wᴴ * X), Matrix.mul_assoc (W⁻¹ * Y) Wᴴ X]

lemma equation {W : Matrix (Fin n) (Fin n) ℂ} (hu : IsUnit W) (t : ℝ)
    (A C : Matrix (Fin n) (Fin n) ℂ) :
    S W (F W (W * C)) + (t : ℂ) • (W * C) = A * W ↔
      A = (Wᴴ)⁻¹ * C * Wᴴ + (t : ℂ) • (W * C * W⁻¹) := by
  have hd := W.isUnit_iff_isUnit_det.mp hu
  have he : S W (F W (W * C)) + (t : ℂ) • (W * C) =
      ((Wᴴ)⁻¹ * C * Wᴴ + (t : ℂ) • (W * C * W⁻¹)) * W := by
    rw [S, F, W.nonsing_inv_mul_cancel_left C hd, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_nonsing_inv, Matrix.conjTranspose_mul W,
      Matrix.conjTranspose_conjTranspose, ← Matrix.mul_assoc (Wᴴ)⁻¹ C Wᴴ,
      Matrix.add_mul, Matrix.smul_mul, W.nonsing_inv_mul_cancel_right (W * C) hd]
  rw [he]
  constructor
  · intro h
    have e := congrArg (fun Z => Z * W⁻¹) h.symm
    simpa only [W.mul_nonsing_inv_cancel_right _ hd] using e
  · intro h
    rw [h]

end Slot35

open scoped ComplexInnerProductSpace
open ContinuousLinearMap
namespace Slot35

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

lemma topVector (C : H →L[ℂ] H) (hc : C ≠ 0) :
    ∃ x : H, x ≠ 0 ∧ star C (C x) = ((‖C‖ ^ 2 : ℝ) : ℂ) • x := by
  let : Nontrivial (H →L[ℂ] H) := ⟨C, 0, hc⟩
  have h := CStarAlgebra.norm_mem_spectrum_of_nonneg (star_mul_self_nonneg C)
  rw [CStarRing.norm_star_mul_self, ← pow_two] at h
  have hs : ((‖C‖ ^ 2 : ℝ) : ℂ) ∈ spectrum ℂ (star C * C) :=
    spectrum.algebraMap_mem ℂ h
  rw [ContinuousLinearMap.spectrum_eq] at hs
  obtain ⟨x, hx⟩ := (Module.End.hasEigenvalue_iff_mem_spectrum.mpr hs).exists_hasEigenvector
  exact ⟨x, hx.2, hx.apply_eq_smul⟩

lemma moveStar (T : H →L[ℂ] H) (x y : H) : ⟪x, star T y⟫ = ⟪T x, y⟫ :=
  adjoint_inner_right T x y

-- 在 Cᴴ C 的最大特征向量 x 上，将方程与 C x 取内积。
lemma estimate (W A C : H →L[ℂ] H) (hw : IsUnit W) (t : ℝ) (ht : 0 < t)
    (eqn : star W * A * W = C * star W * W + (t : ℂ) • (star W * W * C)) :
    2 * √t * ‖C‖ ≤ ‖A‖ := by
  by_cases hc : C = 0
  · simp [hc]
  obtain ⟨x, hx, he⟩ := topVector C hc
  have inj := (ContinuousLinearMap.isUnit_iff_bijective.mp hw).1
  have px : 0 < ‖W x‖ := norm_pos_iff.mpr fun h => hx (inj (h.trans (map_zero W).symm))
  have cn : C x ≠ 0 := by
    intro h
    rw [h, map_zero] at he
    exact (smul_ne_zero (by exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hc) :
      ((‖C‖ ^ 2 : ℝ) : ℂ) ≠ 0) hx) he.symm
  have py : 0 < ‖W (C x)‖ := norm_pos_iff.mpr fun h => cn (inj (h.trans (map_zero W).symm))
  have ev := DFunLike.congr_fun eqn x
  change star W (A (W x)) = C (star W (W x)) + (t : ℂ) • star W (W (C x)) at ev
  have ident : ⟪W (C x), A (W x)⟫.re =
      ‖C‖ ^ 2 * ‖W x‖ ^ 2 + t * ‖W (C x)‖ ^ 2 := by
    rw [← moveStar W, ev, inner_add_right, ← adjoint_inner_left C, inner_smul_right]
    change (⟪star C (C x), star W (W x)⟫ + (t : ℂ) * ⟪C x, star W (W (C x))⟫).re = _
    rw [he, inner_smul_left, moveStar, moveStar]
    simp [Complex.mul_re, pow_two]
  apply le_of_mul_le_mul_right _ (mul_pos px py)
  calc
    _ ≤ ‖C‖ ^ 2 * ‖W x‖ ^ 2 + t * ‖W (C x)‖ ^ 2 := by
      have h := sq_nonneg (‖C‖ * ‖W x‖ - √t * ‖W (C x)‖)
      nlinarith only [h, congrArg (fun r : ℝ => r * ‖W (C x)‖ ^ 2) (Real.sq_sqrt ht.le)]
    _ = _ := ident.symm
    _ ≤ ‖W (C x)‖ * ‖A (W x)‖ := re_inner_le_norm (𝕜 := ℂ) _ _
    _ ≤ ‖W (C x)‖ * (‖A‖ * ‖W x‖) := mul_le_mul_of_nonneg_left (A.le_opNorm _) py.le
    _ = _ := by ring

end Slot35

open Slot35

theorem OMA.solution : type_of% @OMA.S_mo_445329_c2.main := by
  intro n W hu
  have hd := W.isUnit_iff_isUnit_det.mp hu
  refine ⟨fun B => ?_, hsAdj W, ?_, ?_⟩
  · rw [S, W.mul_nonsing_inv_cancel_right B hd]
  · intro T
    constructor
    · intro h
      exact ⟨T 1, fun X => by simpa only [Matrix.mul_one] using h X 1⟩
    · rintro ⟨C, h⟩ B X
      rw [h, h, Matrix.mul_assoc]
  intro t ht A
  let L : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    { toFun := fun C => (Wᴴ)⁻¹ * C * Wᴴ + (t : ℂ) • (W * C * W⁻¹)
      map_add' := by
        intro X Y
        simp only [Matrix.mul_add, Matrix.add_mul, smul_add]
        abel
      map_smul' := by
        intro z X
        simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul, smul_add]
        rw [smul_comm (t : ℂ) z] }
  have bound (C) : 2 * √t * ‖C‖ ≤ ‖L C‖ := by
    have hd' := (Wᴴ).isUnit_iff_isUnit_det.mp (W.isUnit_conjTranspose.mpr hu)
    have e : star W * L C * W = C * star W * W + (t : ℂ) • (star W * W * C) := by
      change Wᴴ * ((Wᴴ)⁻¹ * C * Wᴴ + (t : ℂ) • (W * C * W⁻¹)) * W =
        C * Wᴴ * W + (t : ℂ) • (Wᴴ * W * C)
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc (Wᴴ)⁻¹,
        (Wᴴ).mul_nonsing_inv_cancel_left _ hd', Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_assoc Wᴴ, W.nonsing_inv_mul_cancel_right _ hd, Matrix.mul_assoc Wᴴ]
    let E := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)
    apply estimate (E W) (E (L C)) (E C) (hu.map E) t ht
    simpa only [map_mul, map_add, map_smul, map_star] using congrArg E e
  have inj : Function.Injective L := by
    intro X Y h
    have b := bound (X - Y)
    rw [map_sub, h, sub_self, norm_zero] at b
    by_contra hn
    exact (not_lt_of_ge b) (mul_pos (by positivity) (norm_pos_iff.mpr (sub_ne_zero.mpr hn)))
  obtain ⟨C, hC⟩ := (LinearMap.injective_iff_surjective.mp inj) A
  refine ⟨C, (equation hu t A C).mpr hC.symm, ?_, hC.symm, hC ▸ bound C⟩
  intro D hD
  exact inj (((equation hu t A D).mp hD).symm.trans hC.symm)
