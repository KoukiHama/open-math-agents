import OMAStatements.S_mo_80366

namespace SolPB80366

open Matrix OMA.S_mo_80366

private lemma powerDiagonal {n : ℕ} (d : Fin n → ℝ) :
    diagonalColumns (diagonal d) = vandermonde d := by
  ext i k
  simp [diagonalColumns, vandermonde, diagonal_pow]

private lemma combination_diag {n : ℕ} (A : Square n) (c : Fin n → ℝ) :
    (powerCombination A c).diag = diagonalColumns A *ᵥ c := by
  funext i
  simp [powerCombination, diagonalColumns, mulVec, dotProduct, Matrix.sum_apply, mul_comm]

private lemma diagonal_combination {n : ℕ} (d c : Fin n → ℝ) :
    powerCombination (diagonal d) c = diagonal (vandermonde d *ᵥ c) := by
  ext i j
  obtain rfl | hij := eq_or_ne i j
  · simpa [powerDiagonal] using congrFun (combination_diag (diagonal d) c) i
  · simp [powerCombination, Matrix.sum_apply, diagonal_pow, hij]

private lemma power_combination_commutes {n : ℕ} {A B : Square n} (h : Commute A B)
    (c : Fin n → ℝ) : Commute A (powerCombination B c) :=
  Commute.sum_right _ _ _ fun _ _ => (h.pow_right _).smul_right _

private lemma combine_map {n : ℕ} (e : Square n ≃ₐ[ℝ] Square n) (A : Square n) (c : Fin n → ℝ) :
    powerCombination (e A) c = e (powerCombination A c) := by
  simp only [powerCombination, map_sum, map_smul, map_pow]

private lemma simple_decomposition {n : ℕ} {A : Square n} (hA : Simple A) :
    ∃ (e : Square n ≃ₐ[ℝ] Square n) (d : Fin n → ℝ),
      Function.Injective d ∧ A = e (diagonal d) := by
  obtain ⟨h, hd⟩ := hA
  exact ⟨(Unitary.conjStarAlgAut ℝ _ h.eigenvectorUnitary).toAlgEquiv, _, hd,
    h.spectral_theorem⟩

private lemma combination_iff {n : ℕ} {A : Square n} (hA : Simple A) (B : Square n) :
    Commute A B ↔ ∃ c : Fin n → ℝ, powerCombination A c = B := by
  refine ⟨fun h => ?_, fun ⟨c, hc⟩ => hc ▸ power_combination_commutes (.refl A) c⟩
  obtain ⟨e, d, hd, rfl⟩ := simple_decomposition hA
  have hc : Commute (diagonal d) (e.symm B) := by simpa using h.map e.symm
  have hr : e.symm B = diagonal (e.symm B).diag := by
    ext i j
    obtain rfl | hij := eq_or_ne i j
    · simp
    have he := congr($(hc.eq) i j)
    simp [mul_comm (d i), hd.eq_iff, hij] at he
    simp [hij, he]
  refine ⟨(vandermonde d)⁻¹ *ᵥ (e.symm B).diag, ?_⟩
  rw [combine_map, diagonal_combination, mulVec_mulVec,
    mul_nonsing_inv _ (det_vandermonde_ne_zero_iff.mpr hd).isUnit, one_mulVec, ← hr,
    e.apply_symm_apply]

private def entries {n : ℕ} (B : Square n) : Fin n × Fin n → ℝ := fun i => B i.1 i.2

private lemma entries_inj {n : ℕ} : Function.Injective (@entries n) :=
  (Equiv.curry _ _ _).symm.injective

private lemma columns_apply {n : ℕ} (A : Square n) (c : Fin n → ℝ) :
    powerColumns A *ᵥ c = entries (powerCombination A c) := by
  funext i
  simp [powerColumns, entries, powerCombination, mulVec, dotProduct, Matrix.sum_apply, mul_comm]

private lemma gram_det {n : ℕ} {A : Square n} (hA : Simple A) : (powerGram A).det ≠ 0 := by
  refine (PosDef.conjTranspose_mul_self (powerColumns A) fun x y h => ?_).det_pos.ne'
  obtain ⟨e, d, hd, rfl⟩ := simple_decomposition hA
  simp only [columns_apply, entries_inj.eq_iff, combine_map, e.injective.eq_iff,
    diagonal_combination] at h
  exact mulVec_injective_of_det_ne_zero (det_vandermonde_ne_zero_iff.mpr hd) (diagonal_injective h)

private lemma invariant_transpose {n : ℕ} (A : Square n) : (invariant A)ᵀ = invariant A := by
  simp [invariant, powerGram, transpose_nonsing_inv, Matrix.mul_assoc]

private lemma invariant_fixes {n : ℕ} {A : Square n} (hA : Simple A) :
    invariant A * powerColumns A = powerColumns A := by
  rw [invariant, Matrix.mul_assoc]
  exact nonsing_inv_mul_cancel_right _ _ (gram_det hA).isUnit

private lemma fixes_entries {n : ℕ} {A B : Square n} (hA : Simple A) (hAB : Commute A B) :
    invariant A *ᵥ entries B = entries B := by
  obtain ⟨c, rfl⟩ := (combination_iff hA B).mp hAB
  rw [← columns_apply, mulVec_mulVec, invariant_fixes hA]

private lemma invariant_range_subset {n : ℕ} (A : Square n) (z : Fin n × Fin n → ℝ) :
    ∃ c, invariant A *ᵥ z = entries (powerCombination A c) := by
  refine ⟨(powerGram A)⁻¹ *ᵥ ((powerColumns A)ᵀ *ᵥ z), ?_⟩
  simp only [← columns_apply, invariant, ← mulVec_mulVec]

private lemma proj {n : ℕ} {C D : Square n} (hC : Simple C) (h : Commute C D) :
    invariant C * invariant D = invariant D := by
  refine mulVec_injective (funext fun z => ?_)
  obtain ⟨c, hc⟩ := invariant_range_subset D z
  rw [← mulVec_mulVec, hc, fixes_entries hC (power_combination_commutes h c)]

private lemma invariant_iff {n : ℕ} {A B : Square n} (hA : Simple A) (hB : Simple B) :
    invariant A = invariant B ↔ Commute A B := by
  refine ⟨fun he => ?_, fun h => ?_⟩
  · obtain ⟨c, hc⟩ := invariant_range_subset A (entries B)
    rw [he, fixes_entries hB (.refl B)] at hc
    exact (combination_iff hA B).mpr ⟨c, entries_inj hc.symm⟩
  · simpa only [transpose_mul, invariant_transpose, proj hB h.symm] using
      congrArg transpose (proj hA h)

private lemma unique_representative {n : ℕ} {A B : Square n} {d : Fin n → ℝ} (hA : Simple A)
    (hD : (diagonalColumns A).det ≠ 0) (h : Commute A B) (hd : B.diag = d) :
    representative d A = B := by
  obtain ⟨c, rfl⟩ := (combination_iff hA B).mp h
  rw [representative, ← hd, combination_diag, mulVec_mulVec, nonsing_inv_mul _ hD.isUnit,
    one_mulVec]

private lemma commute_via_simple {n : ℕ} {A B C : Square n} (hC : Simple C)
    (hA : Commute C A) (hB : Commute C B) : Commute A B := by
  obtain ⟨a, rfl⟩ := (combination_iff hC A).mp hA
  obtain ⟨b, rfl⟩ := (combination_iff hC B).mp hB
  exact power_combination_commutes (power_combination_commutes (.refl C) a).symm b

private lemma same_chart {n : ℕ} (d : Fin n → ℝ) {A B : Square n}
    (hA : Simple A) (hB : Simple B) (hDA : (diagonalColumns A).det ≠ 0)
    (hDB : (diagonalColumns B).det ≠ 0) (hSA : Simple (representative d A))
    (hSB : Simple (representative d B)) :
    (∀ i j : Fin n, i < j → representative d A i j = representative d B i j) ↔ Commute A B := by
  have diag_rep (C : Square n) (hC : (diagonalColumns C).det ≠ 0) :
      (representative d C).diag = d := by
    rw [representative, combination_diag, mulVec_mulVec, mul_nonsing_inv _ hC.isUnit, one_mulVec]
  have hAR : Commute A (representative d A) := power_combination_commutes (.refl A) _
  have hBR : Commute B (representative d B) := power_combination_commutes (.refl B) _
  refine ⟨fun h => ?_, fun h i j _ => ?_⟩
  · have he : representative d A = representative d B := by
      ext i j
      rcases lt_trichotomy i j with hij | rfl | hij
      · exact h i j hij
      · exact congrFun ((diag_rep A hDA).trans (diag_rep B hDB).symm) i
      · rw [← hSA.1.apply, ← hSB.1.apply, h j i hij]
    exact commute_via_simple hSA hAR.symm (he ▸ hBR).symm
  · rw [unique_representative hA hDA (commute_via_simple hB h.symm hBR) (diag_rep B hDB)]

private lemma simple_diagonal {n : ℕ} (d : Fin n → ℝ) (hd : Function.Injective d) :
    Simple (diagonal d) := by
  have hA := isHermitian_diagonal d
  refine ⟨hA, Fintype.nodup_map_univ_iff_injective.1 ?_⟩
  have he := hA.roots_charpoly_eq_eigenvalues
  simp only [charpoly_diagonal, Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.2
    fun _ _ => Polynomial.X_sub_C_ne_zero _), Polynomial.roots_X_sub_C,
    Multiset.bind_singleton] at he
  exact he ▸ Finset.univ.nodup.map hd

private def plane (a b : ℝ) : Square 2 := !![a, b; b, -a]

private lemma plane_noncommute (a b : ℝ) (h : a ≠ 0 ∨ b ≠ 0) :
    ¬ Commute (plane a b) (plane (-b) a) := by
  intro hc
  have he := congr($(hc.eq) 0 1)
  simp [plane] at he
  exact h.elim (fun h => h (by nlinarith [sq_nonneg b])) fun h => h (by nlinarith [sq_nonneg a])

private lemma plane_simple (a b : ℝ) (h : a ≠ 0 ∨ b ≠ 0) : Simple (plane a b) := by
  have hA : (plane a b).IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  refine ⟨hA, fun i j hij => by_contra fun hn => ?_⟩
  have h01 : hA.eigenvalues 0 = hA.eigenvalues 1 := by
    fin_cases i <;> fin_cases j <;> simp_all
  have t : a + -a = hA.eigenvalues 0 + hA.eigenvalues 1 :=
    (trace_fin_two _).symm.trans (hA.trace_eq_sum_eigenvalues.trans (Fin.sum_univ_two _))
  have h0 : hA.eigenvalues = 0 := by
    ext k
    fin_cases k <;> simp <;> linarith
  rw [hA.eigenvalues_eq_zero_iff] at h0
  exact h.elim (fun h => h congr($h0 0 0)) fun h => h congr($h0 0 1)

private lemma single_invariant_impossible :
    ¬ ∃ f : Square 2 → ℝ, ContinuousOn f {A | Simple A} ∧
      ∀ A B : Square 2, Simple A → Simple B → (f A = f B ↔ Commute A B) := by
  rintro ⟨f, hf, he⟩
  let A (t : ℝ) := plane (1 - t) t
  let B (t : ℝ) := plane (-t) (1 - t)
  have hn (t : ℝ) : 1 - t ≠ 0 ∨ t ≠ 0 := by
    by_cases h : t = 0 <;> simp [h]
  have hA (t : ℝ) : Simple (A t) := plane_simple _ _ (hn t)
  have hB (t : ℝ) : Simple (B t) := plane_simple _ _ (by simpa [or_comm] using hn t)
  let g (t : ℝ) := f (A t) - f (B t)
  have hg : Continuous g :=
    (hf.comp_continuous (by unfold A plane; fun_prop) hA).sub
      (hf.comp_continuous (by unfold B plane; fun_prop) hB)
  have h1 : A 1 = B 0 := by norm_num [A, B]
  have h2 : B 1 = -A 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A, B, plane]
  have h3 : f (A 0) = f (B 1) := (he _ _ (hA 0) (hB 1)).mpr (h2 ▸ (Commute.refl _).neg_right)
  have hE : g 1 = -g 0 := by simp only [g, h1, ← h3, neg_sub]
  obtain ⟨t, ht⟩ : (0 : ℝ) ∈ Set.range g := by
    rcases le_total (g 0) 0 with h | h
    · exact mem_range_of_exists_le_of_exists_ge hg ⟨0, h⟩ ⟨1, by linarith⟩
    · exact mem_range_of_exists_le_of_exists_ge hg ⟨1, by linarith⟩ ⟨0, h⟩
  exact plane_noncommute _ _ (hn t) ((he _ _ (hA t) (hB t)).mp (sub_eq_zero.mp ht))

end SolPB80366

theorem OMA.solution : type_of% @OMA.S_mo_80366.main := by
  exact ⟨fun n A hA => ⟨SolPB80366.gram_det hA, SolPB80366.invariant_transpose A,
      SolPB80366.proj hA (.refl A), fun B => SolPB80366.invariant_iff hA⟩,
    fun n d => ⟨fun hd => by
      have H : (OMA.S_mo_80366.diagonalColumns (Matrix.diagonal d)).det ≠ 0 := by
        rwa [SolPB80366.powerDiagonal, Matrix.det_vandermonde_ne_zero_iff]
      have hs := SolPB80366.simple_diagonal d hd
      exact ⟨hs, H, SolPB80366.unique_representative hs H rfl (Matrix.diag_diagonal d)⟩,
      fun A B => SolPB80366.same_chart d⟩, SolPB80366.single_invariant_impossible⟩
