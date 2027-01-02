import OMAStatements.S_mo_415222

section
open scoped TensorProduct
open OMA.S_mo_415222 MulOpposite

def omaRho {A : Type*} [Ring A] {n : ℕ} (x y : Fin n → A)
    (hc : ∀ b : A, (∑ i, x i * b * y i) ∈ Subring.center A) :
    A →ₗ[Subring.center A] Subring.center A where
  toFun b := ⟨∑ i, x i * b * y i, hc b⟩
  map_add' a b := by ext; simp [mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' z a := by
    ext
    change (∑ i, x i * ((z : A) * a) * y i) = (z : A) * ∑ i, x i * a * y i
    simp only [Finset.mul_sum, ← mul_assoc, Subring.mem_center_iff.1 z.2 (x _)]

lemma omaNonvanish {B : Type*} [Ring B] [IsSimpleRing B] {n : ℕ} (x y : Fin n → B)
    (h1 : (∑ i, x i * y i) = 1) (hc : ∀ b, (∑ i, x i * b * y i) ∈ Subring.center B)
    (h : ∀ c d : B, (∑ i, (∑ j, x j * (c * y i * d) * y j) * x i) = 0) : False := by
  classical
  let : Field (Subring.center B) := (IsSimpleRing.isField_center B).toField
  let b := Module.Free.chooseBasis (Subring.center B) B
  let r := omaRho x y hc
  have H : ∑ i, x i ⊗ₜ[Subring.center B] y i = 0 := by
    refine (TensorProduct.equivFinsuppOfBasisLeft b).injective (Finsupp.ext fun j => ?_)
    simp only [map_sum, Finsupp.finsetSum_apply, TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply,
      map_zero, Finsupp.zero_apply]
    by_contra hne
    let K := TwoSidedIdeal.mk' {w | ∀ c d, r (c * w * d) = 0} (by simp)
      (fun ha hb c d => by simp [mul_add, add_mul, ha c d, hb c d])
      (fun ha c d => by simp [ha c d])
      (fun {x _} hb c d => by simpa only [mul_assoc] using hb (c * x) d)
      (fun {_ y} ha c d => by simpa only [mul_assoc] using ha c (y * d))
    have h2 := IsSimpleRing.one_mem_of_ne_zero_mem K hne ((TwoSidedIdeal.mem_mk' ..).2 fun c d => by
      simpa [Finset.mul_sum, Finset.sum_mul, mul_comm] using
        congrArg (b.coord j) (show ∑ i, r (c * y i * d) • x i = 0 from h c d))
    have h3 := (TwoSidedIdeal.mem_mk' ..).1 h2 1 1
    simp [r, omaRho, h1, Subtype.ext_iff] at h3
  have := congrArg (LinearMap.mul' (Subring.center B) B) H
  simp [h1] at this

theorem OMA.solution : type_of% @OMA.S_mo_415222.main := by
  intro k A _ _ _ e he n x y hxy
  rw [hxy] at he
  have h1 : (∑ i, x i * y i) = 1 := by
    simpa [AlgHom.mulLeftRight_apply] using he.1
  have h (a : A) : (∑ i, (a * x i) ⊗ₜ[k] op (y i)) = ∑ i, x i ⊗ₜ[k] op (y i * a) := by
    simpa [Finset.mul_sum] using he.2 a
  have hc (b : A) : (∑ i, x i * b * y i) ∈ Subalgebra.center k A :=
    Subalgebra.mem_center_iff.2 fun a => by
      simpa [AlgHom.mulLeftRight_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc] using
        congrArg (fun t => AlgHom.mulLeftRight k A t b) (h a)
  let C := ↥(Subring.center A)
  let ρ : A →ₗ[C] C := omaRho x y hc
  let t : A ⊗[C] Aᵐᵒᵖ := ∑ i, x i ⊗ₜ op (y i)
  have hfull : (1 : A ⊗[C] Aᵐᵒᵖ) ∈ TwoSidedIdeal.span {t} := by
    by_contra hI
    let I := TwoSidedIdeal.span {t}
    let l : A →ₐ[C] A ⊗[C] Aᵐᵒᵖ := Algebra.TensorProduct.includeLeft
    have : IsCoatomic (TwoSidedIdeal A) := CompleteLattice.coatomic_of_top_compact fun s u hs hd hu h => by
      have H (x : A) : x ∈ sSup (TwoSidedIdeal.asIdeal '' s) ↔ ∃ J ∈ s, x ∈ J := by
        rw [Submodule.mem_sSup_of_directed (hs.image _) (hd.mono_comp TwoSidedIdeal.asIdeal.monotone),
          Set.exists_mem_image]
        rfl
      let L := sSup (TwoSidedIdeal.asIdeal '' s)
      have : L.IsTwoSided := ⟨fun b ha => by
        obtain ⟨J, hJ, ha⟩ := (H _).1 ha
        exact (H _).2 ⟨J, hJ, J.mul_mem_right _ _ ha⟩⟩
      have h2 : (1 : A) ∈ L.toTwoSided := hu.2 (show L.toTwoSided ∈ upperBounds s from fun J hJ a ha =>
        Ideal.mem_toTwoSided.2 ((H a).2 ⟨J, hJ, ha⟩)) (h trivial)
      obtain ⟨J, hJ, h3⟩ := (H 1).1 (Ideal.mem_toTwoSided.1 h2)
      exact ⟨J, hJ, ((TwoSidedIdeal.one_mem_iff J).1 h3).ge⟩
    have hN : I.comap l ≠ ⊤ := fun hn => hI <| by
      simpa only [map_one] using (TwoSidedIdeal.mem_comap l).1 ((TwoSidedIdeal.one_mem_iff _).2 hn)
    obtain ⟨M, hM, hNM⟩ := (eq_top_or_exists_le_coatom _).resolve_left hN
    have : IsSimpleRing M.ringCon.Quotient := ⟨TwoSidedIdeal.orderIsoRingCon.isSimpleOrder_iff.2 <|
      RingCon.correspondence.isSimpleOrder_iff.1 <| Set.isSimpleOrder_Ici_iff_isCoatom.2 <|
      (TwoSidedIdeal.orderIsoRingCon.isCoatom_iff M).2 hM⟩
    let q := M.ringCon.mk'
    have hq : Function.Surjective q := M.ringCon.mk'_surjective
    refine omaNonvanish (fun i => q (x i)) (fun i => q (y i)) (by simpa using congrArg q h1) (fun b => ?_)
      fun c d => ?_
    · obtain ⟨a, rfl⟩ := hq b
      refine Subring.mem_center_iff.2 fun w => ?_
      obtain ⟨w, rfl⟩ := hq w
      simpa using congrArg q (Subalgebra.mem_center_iff.1 (hc a) w)
    obtain ⟨a, rfl⟩ := hq c
    obtain ⟨b, rfl⟩ := hq d
    have mem : (∑ i, ρ (a * y i * b) • x i) ⊗ₜ[C] (1 : Aᵐᵒᵖ) ∈ I := by
      have h (i) : (ρ (a * y i * b) • x i) ⊗ₜ[C] (1 : Aᵐᵒᵖ) =
          ∑ j, x i ⊗ₜ op (x j * (a * y i * b) * y j) := by
        rw [TensorProduct.smul_tmul, ← Algebra.algebraMap_eq_smul_one, ← TensorProduct.tmul_sum, ← Finset.op_sum]
        rfl
      rw [TensorProduct.sum_tmul, Finset.sum_congr rfl fun i _ => h i, Finset.sum_comm]
      refine sum_mem fun j _ => ?_
      convert I.mul_mem_right _ (1 ⊗ₜ op (x j * a)) (I.mul_mem_left (1 ⊗ₜ op (b * y j)) _
        (TwoSidedIdeal.subset_span (Set.mem_singleton t))) using 1
      simp [t, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    have : q (∑ i, (ρ (a * y i * b) : A) * x i) = 0 :=
      (M.ringCon.eq).2 (hNM ((TwoSidedIdeal.mem_comap l).2 mem))
    simpa [ρ, omaRho] using this
  let P := AlgHom.mulLeftRight C A
  have H : (1 : A ⊗[C] Aᵐᵒᵖ) ∈
      ((LinearMap.range (dualTensorHom C A A)).comap P.toLinearMap).toAddSubgroup := by
    refine (AddSubgroup.closure_le _).2 ?_ (TwoSidedIdeal.mem_span_iff_mem_addSubgroup_closure.1 hfull)
    rintro _ ⟨_, ⟨u, -, _, rfl, rfl⟩, w, -, rfl⟩
    have ht (b : A) : P t b = ρ b • 1 := by
      simp [P, t, Algebra.smul_def]
      rfl
    refine ⟨(ρ ∘ₗ P w) ⊗ₜ P u 1, ?_⟩
    ext a
    simp [ht]
  obtain ⟨s, hs⟩ := H
  obtain ⟨m, φ, v, rfl⟩ := TensorProduct.exists_sum_tmul_eq s
  let Z := ↥(Subalgebra.center k A)
  let σ : A →ₗ[Z] Z := ρ
  let ψ : Fin m → (A →ₗ[Z] Z) := φ
  have hv (a : A) : ∑ j, ψ j a • v j = a :=
    show ∑ j, φ j a • v j = a by simpa using LinearMap.congr_fun hs a
  refine ⟨hc, m, v, ψ, hv, show IsSeparabilityIdempotent k Z
    (∑ i, ∑ j, ψ j (x i) ⊗ₜ[k] op (σ (v j * y i))) from ⟨?_, fun z => ?_⟩⟩
  · simp only [map_sum, LinearMap.sum_apply, AlgHom.mulLeftRight_apply, mul_one, unop_op]
    have hr : σ 1 = 1 := Subtype.ext (show (∑ i, x i * 1 * y i) = 1 by simpa using h1)
    rw [← hr, ← h1, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_rhs => rw [← hv (x i), Finset.sum_mul, map_sum]
    simp [smul_mul_assoc]
  · have H (j : Fin m) : (∑ i, (z * ψ j (x i)) ⊗ₜ[k] op (σ (v j * y i))) =
        ∑ i, ψ j (x i) ⊗ₜ[k] op (σ (v j * y i) * z) := by
      have hf (a : A) : ψ j (z * a) = z * ψ j a := (ψ j).map_smul z a
      have hg (a : A) : σ (v j * (a * z)) = σ (v j * a) * z := by
        rw [← mul_assoc, Subalgebra.mem_center_iff.1 z.2]
        exact (σ.map_smul z _).trans (mul_comm _ _)
      simpa [hf, hg] using congrArg (TensorProduct.map ((ψ j).restrictScalars k)
        ((opLinearEquiv k).arrowCongr (opLinearEquiv k) (σ.restrictScalars k ∘ₗ LinearMap.mulLeft k (v j)))) (h z)
    simp only [Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← op_mul]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun j _ => H j, Finset.sum_comm]

end
