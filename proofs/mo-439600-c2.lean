import OMAStatements.S_mo_439600_c2
import Mathlib

/-!
Proof of the partial answer for `GL₂` in:
Derived subgroup of rational points vs. rational points of derived subgroups,
https://mathoverflow.net/questions/439600
Original statement credit: @pankajarm (former edition: @yhay81)
Credit: @asieke
-/

open Matrix

namespace SL2PerfectProof

private def slU {F : Type} [Field F] (t : F) : SpecialLinearGroup (Fin 2) F :=
  ⟨!![1, t; 0, 1], by simp [Matrix.det_fin_two]⟩

private def slL {F : Type} [Field F] (t : F) : SpecialLinearGroup (Fin 2) F :=
  ⟨!![1, 0; t, 1], by simp [Matrix.det_fin_two]⟩

private def slD {F : Type} [Field F] (a : F) (ha : a ≠ 0) : SpecialLinearGroup (Fin 2) F :=
  ⟨!![a, 0; 0, a⁻¹], by simp [Matrix.det_fin_two, mul_inv_cancel₀ ha]⟩

private lemma slU_mem_commutator {F : Type} [Field F] (a : F) (ha : a ≠ 0) (ha2 : a ^ 2 ≠ 1)
    (t : F) : slU t ∈ commutator (SpecialLinearGroup (Fin 2) F) := by
  have hsub : a ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr ha2
  let x : F := t / (a ^ 2 - 1)
  have hcomm : slD a ha * slU x * (slD a ha)⁻¹ * (slU x)⁻¹ = slU t := by
    rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
    apply Subtype.ext
    change !![a, 0; 0, a⁻¹] * !![1, x; 0, 1] =
      !![1, t; 0, 1] * !![1, x; 0, 1] * !![a, 0; 0, a⁻¹]
    simp only [Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [x]
    field_simp [ha, hsub]
    ring
  have hmem := Subgroup.commutator_mem_commutator
    (Subgroup.mem_top (slD a ha)) (Subgroup.mem_top (slU x))
  rw [commutatorElement_def, ← commutator_def, hcomm] at hmem
  exact hmem

private lemma slL_mem_commutator {F : Type} [Field F] (a : F) (ha : a ≠ 0) (ha2 : a ^ 2 ≠ 1)
    (t : F) : slL t ∈ commutator (SpecialLinearGroup (Fin 2) F) := by
  have hsub : a ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr ha2
  have hainv : a⁻¹ ≠ 0 := inv_ne_zero ha
  let x : F := t / (a ^ 2 - 1)
  have hcomm : slD a⁻¹ hainv * slL x * (slD a⁻¹ hainv)⁻¹ * (slL x)⁻¹ = slL t := by
    rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
    apply Subtype.ext
    change !![a⁻¹, 0; 0, (a⁻¹)⁻¹] * !![1, 0; x, 1] =
      !![1, 0; t, 1] * !![1, 0; x, 1] * !![a⁻¹, 0; 0, (a⁻¹)⁻¹]
    simp only [Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [x]
    field_simp [ha, hsub]
    ring
  have hmem := Subgroup.commutator_mem_commutator
    (Subgroup.mem_top (slD a⁻¹ hainv)) (Subgroup.mem_top (slL x))
  rw [commutatorElement_def, ← commutator_def, hcomm] at hmem
  exact hmem

private lemma mem_commutator_of_entry_ne_zero {F : Type} [Field F] (a : F) (ha : a ≠ 0)
    (ha2 : a ^ 2 ≠ 1) (M : SpecialLinearGroup (Fin 2) F) (h10 : M.1 1 0 ≠ 0) :
    M ∈ commutator (SpecialLinearGroup (Fin 2) F) := by
  have hdet : M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 = 1 := by
    rw [← Matrix.det_fin_two]
    exact M.2
  have hq : M.1 0 1 = (M.1 0 0 * M.1 1 1 - 1) / M.1 1 0 := by
    rw [eq_div_iff h10]
    linear_combination -hdet
  have hfac :
      slU ((M.1 0 0 - 1) / M.1 1 0) * slL (M.1 1 0) * slU ((M.1 1 1 - 1) / M.1 1 0) = M := by
    apply Subtype.ext
    change !![1, (M.1 0 0 - 1) / M.1 1 0; 0, 1] * !![1, 0; M.1 1 0, 1] *
        !![1, (M.1 1 1 - 1) / M.1 1 0; 0, 1] = M.1
    simp only [Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    · field_simp [h10]
      ring
    · rw [hq]
      field_simp [h10]
      ring
    · field_simp [h10]
      ring
  rw [← hfac]
  exact Subgroup.mul_mem _
    (Subgroup.mul_mem _ (slU_mem_commutator a ha ha2 _) (slL_mem_commutator a ha ha2 _))
    (slU_mem_commutator a ha ha2 _)

private lemma commutator_sl2_eq_top {F : Type} [Field F] (a : F) (ha : a ≠ 0) (ha2 : a ^ 2 ≠ 1) :
    commutator (SpecialLinearGroup (Fin 2) F) = ⊤ := by
  rw [eq_top_iff]
  intro M _
  by_cases h10 : M.1 1 0 = 0
  · have hdet : M.1 0 0 * M.1 1 1 = 1 := by
      have h := M.2
      rw [Matrix.det_fin_two, h10] at h
      simpa using h
    have h00 : M.1 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hdet
    have hM'10 : (slL (1 : F) * M).1 1 0 ≠ 0 := by
      change (!![(1 : F), 0; 1, 1] * M.1) 1 0 ≠ 0
      simpa [Matrix.mul_apply, Fin.sum_univ_two, h10] using h00
    have hM' : slL (1 : F) * M ∈ commutator (SpecialLinearGroup (Fin 2) F) :=
      mem_commutator_of_entry_ne_zero a ha ha2 (slL 1 * M) hM'10
    exact (Subgroup.mul_mem_cancel_left _ (slL_mem_commutator a ha ha2 1)).mp hM'
  · exact mem_commutator_of_entry_ne_zero a ha ha2 M h10

end SL2PerfectProof

theorem OMA.solution : type_of% @OMA.S_mo_439600_c2.main := by
  intro F _ a ha ha2
  have hsl : commutator (SpecialLinearGroup (Fin 2) F) = ⊤ :=
    SL2PerfectProof.commutator_sl2_eq_top a ha ha2
  have hle1 : commutator (GL (Fin 2) F) ≤
      (GeneralLinearGroup.det : GL (Fin 2) F →* Fˣ).ker :=
    Abelianization.commutator_subset_ker (GeneralLinearGroup.det : GL (Fin 2) F →* Fˣ)
  have hle2 : (GeneralLinearGroup.det : GL (Fin 2) F →* Fˣ).ker ≤
      Subgroup.map SpecialLinearGroup.toGL ⊤ := by
    intro g hg
    rw [MonoidHom.mem_ker] at hg
    have hdet : (g : Matrix (Fin 2) (Fin 2) F).det = 1 := by
      simpa [GeneralLinearGroup.det] using congrArg Units.val hg
    refine ⟨⟨(g : Matrix (Fin 2) (Fin 2) F), hdet⟩, Subgroup.mem_top _, ?_⟩
    ext i j
    rfl
  have hle3 : Subgroup.map SpecialLinearGroup.toGL ⊤ ≤ commutator (GL (Fin 2) F) := by
    rw [← hsl, commutator_def, Subgroup.map_commutator]
    exact Subgroup.commutator_mono le_top le_top
  exact ⟨hsl, le_antisymm hle1 (hle2.trans hle3), le_antisymm (hle1.trans hle2) hle3⟩
