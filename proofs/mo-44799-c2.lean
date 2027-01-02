import OMAStatements.S_mo_44799_c2

open OMA.S_mo_44799_c2
open Matrix


variable {k : Type} [Field k]

private abbrev Mat (k : Type) := Matrix (Fin 2) (Fin 2) k

private noncomputable def productMap (r : ℕ) :
    MultilinearMap k (fun _ : Fin r => Mat k) (Mat k) :=
  MultilinearMap.mkPiAlgebraFin k r (Mat k)

private noncomputable def standard (r : ℕ) :
    AlternatingMap k (Mat k) (Mat k) (Fin r) :=
  (productMap r).alternatization

private theorem standard_eq {r : ℕ} (x : Fin r → Mat k) :
    standard r x = stdPoly x := by
  rw [standard, MultilinearMap.alternatization_apply, stdPoly]
  rfl

private theorem sum_perm_succ {A : Type} [AddCommMonoid A] {n : ℕ}
    (f : Equiv.Perm (Fin (n + 1)) → A) :
    (∑ σ, f σ) = ∑ p : Fin (n + 1), ∑ τ : Equiv.Perm (Fin n),
      f (Equiv.Perm.decomposeFin.symm (p, τ)) := by
  rw [Finset.univ_perm_fin_succ, Finset.sum_map, Fintype.sum_prod_type]
  rfl

private theorem sum_perm_one {A : Type} [AddCommMonoid A]
    (f : Equiv.Perm (Fin 1) → A) : (∑ σ, f σ) = f 1 := by
  classical
  exact Finset.sum_eq_single_of_mem 1 (Finset.mem_univ _) fun b _ hb =>
    (hb (Subsingleton.elim _ _)).elim

private theorem std_two (x : Fin 2 → Mat k) :
    stdPoly x = x 0 * x 1 - x 1 * x 0 := by
  rw [stdPoly, sum_perm_succ]
  simp [sum_perm_one, Fin.sum_univ_two, List.ofFn_succ, Equiv.swap_apply_def, sub_eq_add_neg]

private theorem std_four_one (x : Fin 4 → Mat k) (h : x 0 = 1) :
    stdPoly x = 0 := by
  rw [stdPoly]
  simp only [sum_perm_one, sum_perm_succ, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Equiv.Perm.decomposeFin.symm_sign, Equiv.Perm.decomposeFin_symm_apply_zero,
    Equiv.Perm.decomposeFin_symm_apply_succ, map_one, mul_one, List.ofFn_succ,
    List.ofFn_zero, List.prod_cons, List.prod_nil]
  simp (disch := decide) [Equiv.swap_apply_def, h]
  norm_num
  abel

private theorem mat_dim : Module.finrank k (Mat k) = 4 := by
  simp [Mat, Module.finrank_matrix]

private theorem std_large {p : ℕ} (hp : 2 ≤ p)
    (x : Fin (2 * p) → Mat k) : stdPoly x = 0 := by
  rw [← standard_eq]
  by_cases he : p = 2
  · subst p
    by_cases hi : LinearIndependent k x
    · have hs := hi.span_eq_top_of_card_eq_finrank (by simp [mat_dim])
      have hmem : (1 : Mat k) ∈ Submodule.span k (Set.range x) := by simp [hs]
      obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem
      have hex : ∃ i, c i ≠ 0 := by
        by_contra! hh
        have hz : c = 0 := by ext i; exact hh i
        simp [hz] at hc
      obtain ⟨i, hi⟩ := hex
      let y := Function.update x i 1
      have hy : standard 4 y = 0 := by
        rw [(standard 4).map_congr_perm y (Equiv.swap 0 i), standard_eq,
          std_four_one, smul_zero]
        simp [y]
      change standard 4 (Function.update x i 1) = 0 at hy
      rw [← hc, Finsupp.sum, AlternatingMap.map_update_sum] at hy
      have hh : (∑ j ∈ c.support, standard 4 (Function.update x i (c j • x j))) =
          c i • standard 4 x := by
        rw [Finset.sum_eq_single_of_mem i (Finsupp.mem_support_iff.mpr hi)]
        · simp [AlternatingMap.map_update_smul, Function.update_eq_self]
        · intro j _ hj
          rw [AlternatingMap.map_update_smul, AlternatingMap.map_update_self _ _ hj.symm, smul_zero]
      exact (smul_eq_zero.mp (hh.symm.trans hy)).resolve_left hi
    · exact (standard 4).map_linearDependent x hi
  · refine (standard (k := k) (2 * p)).map_linearDependent x ?_
    intro hi
    have hh := hi.fintype_card_le_finrank
    simp [mat_dim] at hh
    omega

theorem OMA.solution : type_of% @OMA.S_mo_44799_c2.main := by
  intro k _
  have ht : image k 2 1 = {M | M.trace = 0} := by
    ext M
    constructor
    · rintro ⟨x, rfl⟩
      change (stdPoly x).trace = 0
      rw [std_two, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
    · intro h
      change M.trace = 0 at h
      have hm : M 1 1 = -M 0 0 := by
        simpa [Matrix.trace, Fin.sum_univ_two, eq_neg_iff_add_eq_zero, add_comm] using h
      let a := M 0 0
      let b := M 0 1
      let c := M 1 0
      suffices ∃ A B : Mat k, A * B - B * A = M by
        obtain ⟨A, B, hAB⟩ := this
        exact ⟨![A, B], by simpa [std_two] using hAB⟩
      by_cases hb : M 0 1 = 0
      · by_cases ha : M 0 0 = 0
        · refine ⟨!![0, 0; 0, 1], !![0, 0; c, 0], ?_⟩
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two, hm, a, b, c, ha, hb]
        · refine ⟨!![0, 1; 0, c / a], !![0, 0; a, b], ?_⟩
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two, hm, a, b, c, ha, hb,
              div_mul_cancel₀]
      · refine ⟨!![0, 1; -(c / b), 0], !![0, 0; a, b], ?_⟩
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, hm, a, b, c, hb,
            div_mul_cancel₀, mul_div_cancel₀]
  have hz (p : ℕ) (hp : 2 ≤ p) : image k 2 p = {0} := by
    ext M
    constructor
    · rintro ⟨x, rfl⟩
      simpa using std_large hp x
    · intro h
      have hM : M = 0 := h
      subst M
      exact ⟨fun _ => 0, std_large hp _⟩
  refine ⟨ht, hz, ?_⟩
  intro p hp
  rw [hz (p + 1) (by omega)]
  rcases p with _ | p
  · omega
  rcases p with _ | p
  · rw [ht]
    simp
  · rw [hz _ (by omega)]
