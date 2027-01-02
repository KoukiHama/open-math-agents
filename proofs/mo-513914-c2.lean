import OMAStatements.S_mo_513914_c2

open OMA.S_mo_513914_c2 Matrix

private theorem pick {F : Type} [Field F] {u : Fin 2 → F} (h : u ≠ 0) :
    ∃ i, u i ≠ 0 := by
  by_contra! hn
  exact h (funext hn)

private theorem factorLeft {F : Type} [Field F] {p q u w : Fin 2 → F}
    (h : vecMulVec p q = vecMulVec u w) (hq : q ≠ 0) : ∃ a : F, p = a • u := by
  obtain ⟨j, hj⟩ := pick hq
  refine ⟨w j / q j, funext fun i => ?_⟩
  have e : p i * q j = u i * w j := congrArg (fun M : Matrix (Fin 2) (Fin 2) F => M i j) h
  change p i = w j / q j * u i
  rw [div_mul_eq_mul_div, eq_div_iff hj, mul_comm (w j)]
  exact e

private theorem factorRight {F : Type} [Field F] {p q u w : Fin 2 → F}
    (h : vecMulVec p q = vecMulVec u w) (hp : p ≠ 0) : ∃ b : F, q = b • w := by
  obtain ⟨i, hi⟩ := pick hp
  refine ⟨u i / p i, funext fun j => ?_⟩
  have e : p i * q j = u i * w j := congrArg (fun M : Matrix (Fin 2) (Fin 2) F => M i j) h
  change q j = u i / p i * w j
  rw [div_mul_eq_mul_div, eq_div_iff hi, mul_comm (q j)]
  exact e

theorem OMA.solution : type_of% @OMA.S_mo_513914_c2.main := by
  intro F inst
  have inv (A : SpecialLinearGroup (Fin 2) F) :
      (↑A : Matrix (Fin 2) (Fin 2) F) * (↑(A⁻¹) : Matrix (Fin 2) (Fin 2) F) = 1 := by
    exact (Matrix.SpecialLinearGroup.coe_mul A A⁻¹).symm.trans (congrArg (fun C : SpecialLinearGroup (Fin 2) F => (C : Matrix (Fin 2) (Fin 2) F)) (mul_inv_cancel A))
  have vinv (A : SpecialLinearGroup (Fin 2) F) :
      (↑A⁻¹ : Matrix (Fin 2) (Fin 2) F) * (↑A : Matrix (Fin 2) (Fin 2) F) = 1 := by
    simpa only [inv_inv] using inv A⁻¹
  have col (A : SpecialLinearGroup (Fin 2) F) (u : Fin 2 → F) (hu : u ≠ 0) :
      (↑A : Matrix (Fin 2) (Fin 2) F) *ᵥ u ≠ 0 := by
    intro h
    apply hu
    simpa only [mulVec_mulVec, vinv, one_mulVec, mulVec_zero] using congrArg (fun v => (↑A⁻¹ : Matrix (Fin 2) (Fin 2) F) *ᵥ v) h
  have row (B : SpecialLinearGroup (Fin 2) F) (w : Fin 2 → F) (hw : w ≠ 0) :
      w ᵥ* (↑B : Matrix (Fin 2) (Fin 2) F) ≠ 0 := by
    intro h
    apply hw
    simpa only [vecMul_vecMul, inv, vecMul_one, zero_vecMul] using congrArg (fun v => v ᵥ* (↑B⁻¹ : Matrix (Fin 2) (Fin 2) F)) h
  refine ⟨?_, ?_, ?_⟩
  · intro X hX hd
    have hrow : ∃ i : Fin 2, X i ≠ 0 := by
      by_contra! hn
      exact hX (funext hn)
    obtain ⟨i, j, hij⟩ := hrow.imp fun i hi => pick hi
    let u : Fin 2 → F := fun k => X k j
    let w : Fin 2 → F := fun l => X i l / X i j
    have hu : u ≠ 0 := fun h => hij (congrFun h i)
    have hw : w ≠ 0 := by
      intro h
      have e := congrFun h j
      simp [w, hij] at e
    have he : X = vecMulVec u w := by
      ext k l
      change X k l = X k j * (X i l / X i j)
      rw [← mul_div_assoc, eq_div_iff hij]
      rw [det_fin_two] at hd
      fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> try ring
      · exact (mul_comm _ _).trans ((sub_eq_zero.mp hd).trans (mul_comm _ _))
      · exact (mul_comm _ _).trans ((sub_eq_zero.mp hd).symm.trans (mul_comm _ _))
      · exact (sub_eq_zero.mp hd).symm
      · exact sub_eq_zero.mp hd
    refine ⟨u, w, hu, hw, he, ?_⟩
    intro A B
    rw [he]
    change (∃ t : F, t ≠ 0 ∧ (↑A : Matrix (Fin 2) (Fin 2) F) * vecMulVec u w =
      t • (vecMulVec u w * (↑B : Matrix (Fin 2) (Fin 2) F))) ↔ _
    rw [mul_vecMulVec, vecMulVec_mul]
    constructor
    · rintro ⟨t, ht, e⟩
      rw [← smul_vecMulVec] at e
      obtain ⟨a, ha⟩ := factorLeft e hw
      obtain ⟨b, hb⟩ := factorRight e.symm (smul_ne_zero ht hu)
      exact ⟨⟨a * t, by simpa [smul_smul] using ha⟩, ⟨b, hb⟩⟩
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      have ha0 : a ≠ 0 := by intro h; exact col A u hu (by simp [ha, h])
      have hb0 : b ≠ 0 := by intro h; exact row B w hw (by simp [hb, h])
      refine ⟨a / b, div_ne_zero ha0 hb0, ?_⟩
      rw [ha, hb, smul_vecMulVec, vecMulVec_smul, smul_smul, div_mul_cancel₀ _ hb0]
  · intro X hd A B
    haveI : Invertible X := invertibleOfIsUnitDet X (isUnit_iff_ne_zero.mpr hd)
    have hx : X * X⁻¹ = 1 := mul_nonsing_inv X (isUnit_iff_ne_zero.mpr hd)
    have hxi : X⁻¹ * X = 1 := nonsing_inv_mul X (isUnit_iff_ne_zero.mpr hd)
    constructor
    · rintro ⟨t, _, e⟩
      have d := congrArg Matrix.det e
      simp [det_mul, det_smul, SpecialLinearGroup.det_coe] at d
      have ht : t ^ 2 = 1 := by
        apply mul_right_cancel₀ hd
        simpa using d.symm
      have atx : (↑A : Matrix (Fin 2) (Fin 2) F) = t • (X * (↑B : Matrix (Fin 2) (Fin 2) F) * X⁻¹) := by
        simpa [Matrix.mul_assoc, hx, smul_mul] using congrArg (fun M : Matrix (Fin 2) (Fin 2) F => M * X⁻¹) e
      rcases sq_eq_one_iff.mp ht with h | h
      · exact Or.inl (by simpa [h] using atx)
      · exact Or.inr (by simpa [h] using atx)
    · rintro (e | e)
      · exact ⟨1, one_ne_zero, by simp [e, Matrix.mul_assoc, hxi]⟩
      · exact ⟨-1, neg_ne_zero.mpr one_ne_zero, by simp [e, Matrix.mul_assoc, hxi]⟩
  · intro u hu A B
    obtain ⟨i, hi⟩ := pick hu
    refine ⟨?_, ?_, ?_⟩
    · intro w
      rw [det_fin_two]
      change u 0 * w 0 * (u 1 * w 1) - u 0 * w 1 * (u 1 * w 0) = 0
      ring
    · simp only [mul_vecMulVec, vecMulVec_mul]
      constructor
      · intro h
        obtain ⟨w', e⟩ := h u
        exact factorLeft e (row B⁻¹ u hu)
      · rintro ⟨a, ha⟩ w
        exact ⟨a • (w ᵥ* (↑B⁻¹ : Matrix (Fin 2) (Fin 2) F)), by
          rw [ha, smul_vecMulVec, vecMulVec_smul]⟩
    · simp only [mul_vecMulVec, vecMulVec_mul]
      constructor
      · intro h
        obtain ⟨v', e⟩ := h u
        obtain ⟨b, hb⟩ := factorRight e (col A u hu)
        have hb0 : b ≠ 0 := by intro h; exact row B⁻¹ u hu (by simpa only [h, zero_smul] using hb)
        refine ⟨b⁻¹, ?_⟩
        have ee := congrArg (fun w => w ᵥ* (↑B : Matrix (Fin 2) (Fin 2) F)) hb
        rw [vecMul_vecMul, vinv, vecMul_one, smul_vecMul] at ee
        conv_rhs => rw [ee, smul_smul, inv_mul_cancel₀ hb0, one_smul]
      · rintro ⟨b, hb⟩ v
        have hb0 : b ≠ 0 := by intro h; exact row B u hu (by simp [hb, h])
        have ee := congrArg (fun w => w ᵥ* (↑B⁻¹ : Matrix (Fin 2) (Fin 2) F)) hb
        rw [vecMul_vecMul, inv, vecMul_one, smul_vecMul] at ee
        have hv : u ᵥ* (↑B⁻¹ : Matrix (Fin 2) (Fin 2) F) = b⁻¹ • u := by
          conv_rhs => rw [ee, smul_smul, inv_mul_cancel₀ hb0, one_smul]
        exact ⟨b⁻¹ • ((↑A : Matrix (Fin 2) (Fin 2) F) *ᵥ v), by
          rw [hv, smul_vecMulVec, vecMulVec_smul]⟩
