import OMAStatements.S_mo_352834

/-!
Disproof of MathOverflow 352834 (simultaneous positive extensions with the same ratio bounds).

Counterexample: `n = 1`, `N = 3`, with `δ_w` the evaluation at `w ∈ 𝕋`,
* `ℓ_0 = (δ_1 + δ_{-1}) / 2`, which equals `(δ_i + δ_{-i}) / 2` on `P_1(𝕋)`,
* `ℓ_1 = (3 δ_1 + δ_{-1}) / 4`,
* `ℓ_2 = (3 δ_i + δ_{-i}) / 4`.
On `P_1(𝕋)`: `(3/2) ℓ_0 - ℓ_1 = δ_{-1} / 2`, `2 ℓ_1 - ℓ_0 = δ_1`, `(3/2) ℓ_0 - ℓ_2 = δ_{-i} / 2`,
`2 ℓ_2 - ℓ_0 = δ_i`, so `A_{1,0} ≤ 3/2`, `A_{0,1} ≤ 2`, `A_{2,0} ≤ 3/2`, `A_{0,2} ≤ 2`.
With `x = Re z`, `y = Im z`, testing the bounds on `(1 + x)^2` and `(1 - x)^2` forces
`L_0(x^2) ≥ 1`, and likewise `L_0(y^2) ≥ 1`, while `L_0(x^2 + y^2) = L_0(1) = 1`.
-/

namespace OMA.P_mo_352834

open OMA.S_mo_352834 ComplexOrder

/-- The point `i` of the unit circle. -/
noncomputable def ptI : Circle := ⟨.I, by simp [Submonoid.unitSphere]⟩

@[simp] lemma coe_ptI : (ptI : ℂ) = .I := rfl

/-- `p ↦ a p(w) + (1 - a) p(-w)` on `P_1(𝕋)`. -/
noncomputable def comb (a : ℝ) (w : Circle) : trigPoly 1 →ₗ[ℂ] ℂ :=
  (a • (ContinuousMap.evalAlgHom ℂ ℂ w).toLinearMap +
    (1 - a) • (ContinuousMap.evalAlgHom ℂ ℂ (-w)).toLinearMap) ∘ₗ (trigPoly 1).subtype

lemma comb_apply (a : ℝ) (w : Circle) (p : trigPoly 1) :
    comb a w p = a • p.1 w + (1 - a) • p.1 (-w) := rfl

lemma comb_pos (a : ℝ) (w : Circle) (ha : 0 ≤ a) (hb : 0 ≤ 1 - a) :
    IsPositiveFunctional (comb a w) :=
  fun _ hp => add_nonneg (smul_nonneg ha (hp _)) (smul_nonneg hb (hp _))

/-- The three functionals of the counterexample. -/
noncomputable def ell : Fin 3 → (trigPoly 1 →ₗ[ℂ] ℂ) :=
  ![comb (1/2) 1, comb (3/4) 1, comb (3/4) ptI]

lemma ell_pos : ∀ j, IsPositiveFunctional (ell j) := fun j => by
  fin_cases j <;> apply comb_pos <;> norm_num

/-- On `P_1(𝕋)`: `p(1) + p(-1) = p(i) + p(-i)`. -/
lemma key_identity : comb (1/2) 1 = comb (1/2) ptI := by
  refine LinearMap.ext_on Submodule.span_span_coe_preimage ?_
  rintro p ⟨m, ⟨_, _⟩, h⟩
  interval_cases m <;> norm_num [comb_apply, ← h, monomial]

/-- `Re (conj w * z)` as a trigonometric polynomial: `x` for `w = 1` and `y` for `w = i`. -/
noncomputable def G (w : ℂ) : C(Circle, ℂ) := (star w / 2) • monomial 1 + (w / 2) • monomial (-1)

lemma G_mem (w : ℂ) : G w ∈ trigPoly 1 :=
  add_mem (Submodule.smul_mem _ _ <| Submodule.subset_span ⟨1, by simp, rfl⟩)
    (Submodule.smul_mem _ _ <| Submodule.subset_span ⟨-1, by simp, rfl⟩)

lemma G_apply (w : ℂ) (z : Circle) : G w z = (star w * z).re := by
  rw [Complex.re_eq_add_conj]
  simp [G, monomial, ← Complex.inv_eq_conj (Circle.norm_coe z)]
  ring

lemma transfer {ℓj ℓk : trigPoly 1 →ₗ[ℂ] ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ p : trigPoly 1, (∀ z, 0 < p.1 z) → (ℓj p).re ≤ c * (ℓk p).re) {u v : ℂ}
    (hv : 0 ≤ v) (hb : ratioSup ℓj ℓk ≠ ⊤ → u ≤ (ratioSup ℓj ℓk).toReal * v) :
    u.re ≤ c * v.re := by
  have hA : ratioSup ℓj ℓk ≤ .ofReal c := iSup₂_le fun p hp => ENNReal.div_le_of_le_mul <| by
    rw [← ENNReal.ofReal_mul hc]; exact ENNReal.ofReal_le_ofReal (h p hp)
  have h1 := (Complex.le_def.1 <| hb <| ne_top_of_le_ne_top ENNReal.ofReal_ne_top hA).1
  rw [Complex.re_ofReal_mul] at h1
  exact h1.trans <| mul_le_mul_of_nonneg_right (ENNReal.toReal_le_of_le_ofReal hc hA)
    (Complex.nonneg_iff.1 hv).1

end OMA.P_mo_352834

open OMA.S_mo_352834 OMA.P_mo_352834 ComplexOrder in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_352834.main) := by
  intro h
  obtain ⟨L, hpos, hext, hbd⟩ := h 1 3 ell ell_pos
  have m1 : (1 : C(Circle, ℂ)) ∈ trigPoly 1 :=
    Submodule.subset_span ⟨0, by simp, by ext; simp [monomial]⟩
  have one : ∀ i a w, ell i = comb a w → L i 1 = 1 := fun i a w hi =>
    (hext i ⟨1, m1⟩).trans (by simp [hi, comb_apply])
  have key : ∀ j (w : Circle), ell j = comb (3/4) w → ell 0 = comb (1/2) w →
      1 ≤ (L 0 (G w * G w)).re := by
    intro j w hj h0
    have R : ∀ p : trigPoly 1, (∀ z, 0 < p.1 z) →
        (ell j p).re ≤ 3/2 * (ell 0 p).re ∧ (ell 0 p).re ≤ 2 * (ell j p).re := fun p hp => by
      have h1 := (Complex.pos_iff.1 (hp w)).1
      have h2 := (Complex.pos_iff.1 (hp (-w))).1
      rw [hj, h0]
      simp [comb_apply]
      constructor <;> linarith
    have sq : ∀ f : C(Circle, ℂ), ∀ z, 0 ≤ (star f * f) z := fun f z => star_mul_self_nonneg (f z)
    have hG : star (G w) = G w := by ext; simp [G_apply]
    have e1 := transfer (by norm_num) (fun p hp => (R p hp).1) (hpos 0 _ (sq (1 + G w)))
      (hbd j 0 · _ (sq (1 + G w)))
    have e2 := transfer zero_le_two (fun p hp => (R p hp).2) (hpos j _ (sq (1 - G w)))
      (hbd 0 j · _ (sq (1 - G w)))
    have g : ∀ i a, ell i = comb a w → L i (G w) = a + (a - 1) := fun i a hi =>
      (hext i ⟨_, G_mem w⟩).trans (by simp [hi, comb_apply, G_apply, Complex.conj_mul', Circle.norm_coe])
    norm_num [hG, add_mul, mul_add, sub_mul, mul_sub, one j _ _ hj, one 0 _ _ h0, g j _ hj, g 0 _ h0] at e1 e2
    linarith
  have h1 : G (1 : Circle) * G (1 : Circle) + G ptI * G ptI = 1 := by
    ext z
    have h := Circle.normSq_coe z
    rw [Complex.normSq_apply] at h
    simp [G_apply]
    exact_mod_cast h
  have a := key 1 1 rfl rfl
  have b := key 2 ptI rfl key_identity
  have c := congrArg (fun f => (L 0 f).re) h1
  simp [one 0 _ _ rfl] at a b c
  linarith
