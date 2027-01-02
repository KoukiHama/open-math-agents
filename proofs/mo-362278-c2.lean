import OMAStatements.S_mo_362278_c2

open Matrix BigOperators ComplexOrder OMA.S_mo_362278_c2

private noncomputable def L {n : ℕ} (R : Fin n → Fin n → Fin n → Fin n → ℂ)
    (w : Fin n → ℂ) (C : ℝ) (G : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  contract R G w + C * len2 w * G.trace.re

private noncomputable def rankOne {n : ℕ} (u : Fin n → ℂ) :
    Matrix (Fin n) (Fin n) ℂ := fun i j => u i * star (u j)

private theorem trace_rankOne {n : ℕ} (u : Fin n → ℂ) :
    (rankOne u).trace.re = len2 u := by
  simp [Matrix.trace, Matrix.diag, rankOne, len2, Complex.mul_re, Complex.normSq,
    Complex.sq_norm]

private theorem contract_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (R : Fin n → Fin n → Fin n → Fin n → ℂ) (G : ι → Matrix (Fin n) (Fin n) ℂ)
    (w : Fin n → ℂ) :
    contract R (∑ p ∈ s, G p) w = ∑ p ∈ s, contract R (G p) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [contract]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha, contract, Matrix.add_apply, mul_add, add_mul,
      Finset.sum_add_distrib, Complex.add_re] at *
    rw [ih]

private theorem contract_smul {n : ℕ} (R : Fin n → Fin n → Fin n → Fin n → ℂ)
    (w : Fin n → ℂ) (r : ℝ) (G : Matrix (Fin n) (Fin n) ℂ) :
    contract R ((r : ℂ) • G) w = r * contract R G w := by
  unfold contract
  simp only [Matrix.smul_apply, smul_eq_mul]
  simp_rw [show ∀ a b c d : ℂ, a * ((r : ℂ) * b) * c * d =
    (r : ℂ) * (a * b * c * d) by intros; ring, ← Finset.mul_sum]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private theorem contract_add {n : ℕ} (R : Fin n → Fin n → Fin n → Fin n → ℂ)
    (w : Fin n → ℂ) (G H : Matrix (Fin n) (Fin n) ℂ) :
    contract R (G + H) w = contract R G w + contract R H w := by
  simp [contract, mul_add, add_mul, Finset.sum_add_distrib, Complex.add_re]

private theorem decomp {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℝ) :
    U * diagonal (fun i => (d i : ℂ)) * star U =
      ∑ p, (d p : ℂ) • rankOne (fun i => U i p) := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.star_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, rankOne]
  apply Finset.sum_congr rfl
  intro p _
  ring

private theorem trace_decomp {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ)
    (hU : U ∈ unitaryGroup (Fin n) ℂ) (d : Fin n → ℝ) :
    (U * diagonal (fun i => (d i : ℂ)) * star U).trace.re = ∑ i, d i := by
  rw [Matrix.trace_mul_comm, ← mul_assoc, Unitary.star_mul_self_of_mem hU, one_mul]
  simp [Matrix.trace, Matrix.diag, Complex.re_sum]

theorem OMA.solution : type_of% @OMA.S_mo_362278_c2.main := by
  intro n R
  classical
  constructor
  · let C : ℝ := ∑ i, ∑ j, ∑ k, ∑ l, ‖R i j k l‖
    have hC : 0 ≤ C := by positivity
    refine ⟨C, hC, ?_⟩
    intro u w
    have pair (v : Fin n → ℂ) (i j : Fin n) : ‖v i‖ * ‖v j‖ ≤ len2 v := by
      have H (p : Fin n) : ‖v p‖ ^ 2 ≤ len2 v :=
        Finset.single_le_sum (fun q _ => sq_nonneg ‖v q‖) (Finset.mem_univ p)
      nlinarith [H i, H j, sq_nonneg (‖v i‖ - ‖v j‖)]
    unfold bisec contract
    rw [← Complex.reCLM_apply, map_sum]
    simp_rw [map_sum, Complex.reCLM_apply]
    have h (i j k l : Fin n) :
        -(‖R i j k l‖ * len2 u * len2 w) ≤
        (R i j k l * (u i * star (u j)) * w k * star (w l)).re := by
      have hr := Complex.abs_re_le_norm
        (R i j k l * (u i * star (u j)) * w k * star (w l))
      rw [abs_le] at hr
      refine le_trans ?_ hr.1
      simp only [norm_mul, norm_star]
      rw [show ‖R i j k l‖ * (‖u i‖ * ‖u j‖) * ‖w k‖ * ‖w l‖ =
          ‖R i j k l‖ * ((‖u i‖ * ‖u j‖) * (‖w k‖ * ‖w l‖)) by ring]
      rw [neg_le_neg_iff, mul_assoc ‖R i j k l‖ (len2 u) (len2 w)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (pair u i j) (pair w k l) (by positivity) (by unfold len2; positivity))
        (norm_nonneg (R i j k l))
    simp only [C, ← Finset.sum_neg_distrib, Finset.sum_mul]
    simpa only [neg_mul] using
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
        Finset.sum_le_sum (fun k _ => Finset.sum_le_sum (fun l _ => h i j k l))))
  have diagInv (U : Matrix (Fin n) (Fin n) ℂ) (hU : U ∈ unitaryGroup (Fin n) ℂ)
      (d : Fin n → ℝ) (hd : ∀ i, 0 < d i) :
      (U * diagonal (fun i => (d i : ℂ)) * star U)⁻¹ =
        U * diagonal (fun i => ((d i)⁻¹ : ℝ) : Fin n → ℂ) * star U := by
    apply Matrix.inv_eq_right_inv
    simp only [mul_assoc]
    rw [← mul_assoc (star U), Unitary.star_mul_self_of_mem hU, one_mul,
      ← mul_assoc (diagonal _), diagonal_mul_diagonal]
    have he : (fun i => (d i : ℂ) * ((d i)⁻¹ : ℝ)) = fun _ => (1 : ℂ) := by
      funext i
      rw [Complex.ofReal_inv, mul_inv_cancel₀ (by exact_mod_cast (hd i).ne')]
    rw [he, diagonal_one, one_mul, Unitary.mul_star_self_of_mem hU]
  have spectral (U : Matrix (Fin n) (Fin n) ℂ) (hU : U ∈ unitaryGroup (Fin n) ℂ)
      (d : Fin n → ℝ) (hd : ∀ i, 0 < d i) :
      ((U * diagonal (fun i => (d i : ℂ)) * star U)⁻¹).trace.re = ∑ i, 1 / d i ∧
      ∀ w, contract R (U * diagonal (fun i => (d i : ℂ)) * star U)⁻¹ w =
        ∑ i, bisec R (fun k => U k i) w / d i := by
    rw [diagInv U hU d hd]
    constructor
    · simpa [one_div] using trace_decomp U hU (fun i => (d i)⁻¹)
    · intro w
      rw [decomp, contract_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [contract_smul, div_eq_mul_inv, mul_comm]
      rfl
  refine ⟨?_, ?_⟩
  · intro C
    constructor
    · intro h A hA w
      have hd := hA.eigenvalues_pos
      let U := hA.isHermitian.eigenvectorUnitary
      have he : A = (U : Matrix (Fin n) (Fin n) ℂ) *
          diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ)) * star (U : Matrix (Fin n) (Fin n) ℂ) := by
        have hs := hA.isHermitian.spectral_theorem
        rw [Unitary.conjStarAlgAut_apply] at hs
        exact hs
      have hlen (i : Fin n) : len2 (fun k => U.val k i) = 1 := by
        have hUU := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => (M i i).re)
          (Unitary.star_mul_self_of_mem U.property)
        simpa [len2, Matrix.mul_apply, Matrix.star_apply, Complex.re_sum,
          Complex.mul_re, Complex.sq_norm, Complex.normSq, Complex.conj_re, Complex.conj_im,
          Complex.star_def, mul_comm] using hUU
      obtain ⟨ht, hc⟩ := spectral U U.property _ hd
      rw [he, ht, hc, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => by
        have hi := h (fun k => U.val k i) w
        rw [hlen, mul_one] at hi
        simpa only [mul_one_div] using div_le_div_of_nonneg_right hi (hd i).le
    · intro h u w
      have hp : (rankOne u).PosSemidef := by
        exact Matrix.posSemidef_vecMulVec_self_star u
      have H (r : ℝ) (hr : 0 < r) :
          0 ≤ L R w C (rankOne u + (r : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) := by
        let B := rankOne u + (r : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)
        have hb : B.PosDef := Matrix.PosDef.posSemidef_add hp
          (Matrix.PosDef.one.smul (Complex.zero_lt_real.mpr hr))
        have hh := h B⁻¹ hb.inv w
        rw [Matrix.nonsing_inv_nonsing_inv B (Matrix.isUnit_iff_isUnit_det B |>.mp hb.isUnit)] at hh
        unfold L
        linarith
      have hh (r : ℝ) (hr : 0 < r) :
          0 ≤ L R w C (rankOne u) + r * L R w C 1 := by
        have hh := H r hr
        simp only [L, contract_add, contract_smul, Matrix.trace_add, Matrix.trace_smul,
          Complex.add_re, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hh ⊢
        linarith
      have hz : 0 ≤ L R w C (rankOne u) := by
        by_contra! hn
        let r := -L R w C (rankOne u) / (|L R w C 1| + 1)
        have hr : 0 < r := div_pos (by linarith) (by positivity)
        have he : r * (|L R w C 1| + 1) = -L R w C (rankOne u) :=
          div_mul_cancel₀ _ (by positivity)
        have hb := mul_le_mul_of_nonneg_left (le_abs_self (L R w C 1)) hr.le
        linarith [hh r hr]
      unfold L at hz
      rw [trace_rankOne] at hz
      change -C * len2 u * len2 w ≤ contract R (rankOne u) w
      nlinarith
  · intro U hU d hd A hA
    subst A
    exact spectral U hU d hd
