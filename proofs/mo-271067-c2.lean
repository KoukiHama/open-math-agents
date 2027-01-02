import OMAStatements.S_mo_271067_c2

namespace OMA.P_mo_271067_c2

private lemma coeff_mul_single_eq {G : Type} [Group G] [Fintype G]
    (a : MonoidAlgebra ℂ G) (g x : G) (c : ℂ) :
    (a * MonoidAlgebra.single g c).coeff x = a.coeff (x * g⁻¹) * c := by
  classical
  rw [MonoidAlgebra.coeff_mul, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  have h1 : ∀ y : G,
      ((MonoidAlgebra.single g c).coeff.sum fun z r => if y * z = x then a.coeff y * r else 0) =
        if y * g = x then a.coeff y * c else 0 := by
    intro y
    rw [MonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
  simp only [h1]
  rw [Finset.sum_eq_single (x * g⁻¹)]
  · simp
  · intro y _ hne
    rw [if_neg]
    intro heq
    exact hne (by rw [← heq, mul_inv_cancel_right])
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

private lemma coeff_single_mul_eq {G : Type} [Group G] [Fintype G]
    (a : MonoidAlgebra ℂ G) (g x : G) (c : ℂ) :
    (MonoidAlgebra.single g c * a).coeff x = c * a.coeff (g⁻¹ * x) := by
  classical
  rw [MonoidAlgebra.coeff_mul, MonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
  rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
  rw [Finset.sum_eq_single (g⁻¹ * x)]
  · simp
  · intro y _ hne
    rw [if_neg]
    intro heq
    exact hne (by rw [← heq, inv_mul_cancel_left])
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

private lemma coeff_sum_eq {G ι : Type} [Group G] (s : Finset ι) (f : ι → MonoidAlgebra ℂ G) (x : G) :
    (∑ i ∈ s, f i).coeff x = ∑ i ∈ s, (f i).coeff x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, ih]

private noncomputable def centerMonoidAlgebraEquiv {G : Type} [Group G] [Fintype G] :
    Subalgebra.center ℂ (MonoidAlgebra ℂ G) ≃ₗ[ℂ] (ConjClasses G → ℂ) :=
  { toFun := fun a c =>
      Quotient.liftOn' c (fun g => a.val.coeff g) (by
        intro g₁ g₂ h
        rcases h with ⟨k, hk⟩
        have hg₂ : g₂ = (k : G) * g₁ * (k : G)⁻¹ := by
          have : (k : G) * g₁ = g₂ * (k : G) := hk
          rw [this, mul_inv_cancel_right]
        have hcomm : a.val * MonoidAlgebra.single (k : G) (1 : ℂ) =
            MonoidAlgebra.single (k : G) (1 : ℂ) * a.val :=
          (Subalgebra.mem_center_iff.mp a.property (MonoidAlgebra.single (k : G) 1)).symm
        have h1 : (a.val * MonoidAlgebra.single (k : G) (1 : ℂ)).coeff ((k : G) * g₁) =
            a.val.coeff g₂ := by
          rw [coeff_mul_single_eq, hg₂, mul_one]
        have h2 : (MonoidAlgebra.single (k : G) (1 : ℂ) * a.val).coeff ((k : G) * g₁) =
            a.val.coeff g₁ := by
          rw [coeff_single_mul_eq, inv_mul_cancel_left, one_mul]
        have h3 := congrArg (fun f : MonoidAlgebra ℂ G => f.coeff ((k : G) * g₁)) hcomm
        rw [h1, h2] at h3
        exact h3.symm)
    map_add' := fun a b => by
      funext c
      refine Quotient.inductionOn' c fun g => ?_
      change (a.val + b.val).coeff g = a.val.coeff g + b.val.coeff g
      simp
    map_smul' := fun r a => by
      funext c
      refine Quotient.inductionOn' c fun g => ?_
      change (r • a.val).coeff g = r * a.val.coeff g
      simp
    invFun := fun φ =>
      ⟨∑ g : G, MonoidAlgebra.single g (φ (ConjClasses.mk g)), by
        rw [Subalgebra.mem_center_iff]
        intro b
        ext x
        rw [Finset.mul_sum, Finset.sum_mul, coeff_sum_eq, coeff_sum_eq]
        simp only [coeff_mul_single_eq, coeff_single_mul_eq]
        refine Fintype.sum_equiv (MulAut.conj x).toEquiv _ _ fun g => ?_
        have hconj : ConjClasses.mk (x * g * x⁻¹) = ConjClasses.mk g := by
          rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
          exact ⟨x⁻¹, by group⟩
        have hmul : (x * g * x⁻¹)⁻¹ * x = x * g⁻¹ := by group
        change b.coeff (x * g⁻¹) * φ (ConjClasses.mk g) =
          φ (ConjClasses.mk (x * g * x⁻¹)) * b.coeff ((x * g * x⁻¹)⁻¹ * x)
        rw [hconj, hmul, mul_comm]⟩
    left_inv := fun a => by
      ext g
      change (∑ h : G, MonoidAlgebra.single h (a.val.coeff h)).coeff g = a.val.coeff g
      rw [coeff_sum_eq]
      rw [Finset.sum_eq_single g]
      · simp
      · intro h _ hne; simp [MonoidAlgebra.coeff_single, hne]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    right_inv := fun φ => by
      funext c
      refine Quotient.inductionOn' c fun g => ?_
      change (∑ h : G, MonoidAlgebra.single h (φ (ConjClasses.mk h))).coeff g = φ (ConjClasses.mk g)
      rw [coeff_sum_eq]
      rw [Finset.sum_eq_single g]
      · simp
      · intro h _ hne; simp [MonoidAlgebra.coeff_single, hne]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim }

private noncomputable def centerPiMatrixEquiv {n : ℕ} {d : Fin n → ℕ}
    (hd : ∀ i, 0 < d i) :
    Subalgebra.center ℂ ((i : Fin n) → Matrix (Fin (d i)) (Fin (d i)) ℂ) ≃ₗ[ℂ] (Fin n → ℂ) :=
  { toFun := fun M i => M.val i ⟨0, hd i⟩ ⟨0, hd i⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    invFun := fun c =>
      ⟨fun i => Matrix.scalar (Fin (d i)) (c i), by
        rw [Subalgebra.mem_center_iff]
        intro B
        ext i r s
        simp [Matrix.scalar_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]⟩
    left_inv := fun M => by
      ext i r s
      have hmem := Subalgebra.mem_center_iff.mp M.property
      have hcomm : ∀ A : Matrix (Fin (d i)) (Fin (d i)) ℂ,
          A * M.val i = M.val i * A := by
        intro A
        classical
        let B : (j : Fin n) → Matrix (Fin (d j)) (Fin (d j)) ℂ :=
          fun j => if h : j = i then h ▸ A else 0
        have hB := congrFun (hmem B) i
        simpa [B] using hB
      have hdiag : ∀ p q : Fin (d i), p ≠ q → M.val i p q = 0 := by
        intro p q hpq
        have h1 := congrFun (congrFun (hcomm (Matrix.single p p (1 : ℂ))) p) q
        simp [Matrix.mul_apply, Matrix.single, hpq] at h1
        exact h1
      have heq : ∀ p : Fin (d i), M.val i p p = M.val i ⟨0, hd i⟩ ⟨0, hd i⟩ := by
        intro p
        have h1 := congrFun (congrFun (hcomm (Matrix.single ⟨0, hd i⟩ p (1 : ℂ))) ⟨0, hd i⟩) p
        simp [Matrix.mul_apply, Matrix.single] at h1
        exact h1
      by_cases hrs : r = s
      · subst hrs
        simp [Matrix.scalar_apply, heq r]
      · simp [Matrix.scalar_apply, hrs, hdiag r s hrs]
    right_inv := fun c => by
      funext i
      simp [Matrix.scalar_apply] }

end OMA.P_mo_271067_c2

theorem OMA.solution : type_of% @OMA.S_mo_271067_c2.main := by
  intro G _ _
  have : NeZero (Fintype.card G : ℂ) := ⟨Nat.cast_ne_zero.mpr Fintype.card_ne_zero⟩
  obtain ⟨n, d, hd, ⟨e⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed ℂ (MonoidAlgebra ℂ G)
  have hdpos : ∀ i, 0 < d i := fun i => Nat.pos_of_ne_zero (hd i).out
  refine ⟨n, d, hdpos, ⟨e⟩, ?_, ?_⟩
  · have hdim : Module.finrank ℂ (MonoidAlgebra ℂ G) =
        Module.finrank ℂ ((i : Fin n) → Matrix (Fin (d i)) (Fin (d i)) ℂ) :=
      e.toLinearEquiv.finrank_eq
    have hL : Module.finrank ℂ (MonoidAlgebra ℂ G) = Fintype.card G := by
      have heq : MonoidAlgebra ℂ G ≃ₗ[ℂ] (G → ℂ) :=
        { toFun := fun a g => a.coeff g
          map_add' := fun a b => funext fun g => by simp
          map_smul' := fun r a => funext fun g => by simp
          invFun := fun f => ∑ g : G, MonoidAlgebra.single g (f g)
          left_inv := fun a => by
            ext g
            rw [OMA.P_mo_271067_c2.coeff_sum_eq]
            rw [Finset.sum_eq_single g]
            · simp
            · intro h _ hne; simp [MonoidAlgebra.coeff_single, hne]
            · intro hmem; exact (hmem (Finset.mem_univ _)).elim
          right_inv := fun f => by
            funext g
            dsimp only
            rw [OMA.P_mo_271067_c2.coeff_sum_eq]
            rw [Finset.sum_eq_single g]
            · simp
            · intro h _ hne; simp [MonoidAlgebra.coeff_single, hne]
            · intro hmem; exact (hmem (Finset.mem_univ _)).elim }
      rw [heq.finrank_eq, Module.finrank_fintype_fun_eq_card]
    have hR : Module.finrank ℂ ((i : Fin n) → Matrix (Fin (d i)) (Fin (d i)) ℂ) =
        ∑ i : Fin n, (d i) ^ 2 := by
      rw [Module.finrank_pi_fintype]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one, sq]
    omega
  · have eCenter : Subalgebra.center ℂ (MonoidAlgebra ℂ G) ≃ₗ[ℂ]
        Subalgebra.center ℂ ((i : Fin n) → Matrix (Fin (d i)) (Fin (d i)) ℂ) :=
      { toFun := fun x => ⟨e x.val, by
          rw [Subalgebra.mem_center_iff]
          intro y
          have h := Subalgebra.mem_center_iff.mp x.property (e.symm y)
          have h' := congrArg e h
          simpa using h'⟩
        map_add' := fun x y => by ext; simp
        map_smul' := fun r x => by ext; simp
        invFun := fun y => ⟨e.symm y.val, by
          rw [Subalgebra.mem_center_iff]
          intro x
          have h := Subalgebra.mem_center_iff.mp y.property (e x)
          have h' := congrArg e.symm h
          simpa using h'⟩
        left_inv := fun x => by ext; simp
        right_inv := fun y => by ext; simp }
    have hfull : (ConjClasses G → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) :=
      (OMA.P_mo_271067_c2.centerMonoidAlgebraEquiv.symm.trans eCenter).trans
        (OMA.P_mo_271067_c2.centerPiMatrixEquiv hdpos)
    classical
    have : Fintype (ConjClasses G) := Fintype.ofFinite (ConjClasses G)
    have hcard : Fintype.card (ConjClasses G) = n := by
      have hfin := hfull.finrank_eq
      rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
        Fintype.card_fin] at hfin
      exact hfin
    exact ⟨(Fintype.equivFin (ConjClasses G)).trans (finCongr hcard)⟩
