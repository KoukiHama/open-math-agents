import OMAStatements.S_mo_354568_c2

open OMA.S_mo_354568_c2 Polynomial BigOperators

private theorem evalLin {k ι : Type} [Field k] [Fintype ι]
    (a x : ι → k) : MvPolynomial.eval a (linForm x) = ∑ i, a i * x i := by
  simp [linForm, mul_comm]

private theorem linInj {k ι : Type} [Field k] [Fintype ι] :
    Function.Injective (linForm (k := k) (ι := ι)) := by
  classical
  intro x y h
  funext i
  have h' := congrArg (MvPolynomial.eval (fun j => if j = i then (1 : k) else 0)) h
  simpa [evalLin, Finset.sum_ite_eq'] using h'

private theorem renameLin {k ι κ : Type} [Field k] [Fintype ι] [Fintype κ]
    (x : ι → k) (y : κ → k) :
    linForm (Sum.elim x y) =
      MvPolynomial.rename Sum.inl (linForm x) + MvPolynomial.rename Sum.inr (linForm y) := by
  simp [linForm, Fintype.sum_sum_type]

theorem OMA.solution : type_of% @OMA.S_mo_354568_c2.main := by
  constructor
  · intro k ι κ _ _ _ _ S T
    classical
    have hinj : Function.Injective (fun p : (ι → k) × (κ → k) => Sum.elim p.1 p.2) := by
      intro p q h
      exact Prod.ext (funext fun i => congrFun h (Sum.inl i))
        (funext fun i => congrFun h (Sum.inr i))
    let A := (MvPolynomial (ι ⊕ κ) k)[X]
    let f (x : ι → k) : A[X] := X + C (C (MvPolynomial.rename Sum.inl (linForm x)))
    let g (y : κ → k) : A[X] := X + C (C (MvPolynomial.rename Sum.inr (linForm y)))
    have hz : inZ (κ := κ) S = ∏ x ∈ S, f x := by
      simp [inZ, chow, f, Polynomial.map_prod]
    have hs : inShift (ι := ι) T = (∏ y ∈ T, g y).comp (C X - X) := by
      simp [inShift, chow, g, Polynomial.map_prod]
    rw [hz, hs]
    unfold chow prodSet
    rw [Finset.prod_image (fun _ _ _ _ h => hinj h), Finset.prod_product]
    have hf : ∏ x ∈ S, (f x).leadingCoeff ≠ 0 := by
      simp [f]
    rw [Polynomial.resultant_prod_left S f _ _ hf le_rfl]
    apply Finset.prod_congr rfl
    intro x hx
    dsimp [f]
    rw [Polynomial.natDegree_X_add_C, Polynomial.resultant_X_add_C_left _ _ _ le_rfl]
    simp [g, Polynomial.eval_comp, Polynomial.eval_prod, renameLin, add_assoc, add_comm,
      add_left_comm]
  · intro k ι _ _ S
    classical
    constructor
    · intro a₀ a
      simp [chow, Polynomial.eval_prod, evalLin, Finset.prod_eq_zero_iff]
    · intro T h
      have member (U : Finset (ι → k)) (x : ι → k) :
          (chow U).eval (-linForm x) = 0 ↔ x ∈ U := by
        simp only [chow, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X,
          Polynomial.eval_C, Finset.prod_eq_zero_iff, neg_add_eq_zero]
        exact ⟨fun ⟨y, hy, he⟩ => linInj he ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
      ext x
      rw [← member S, ← member T, h]
