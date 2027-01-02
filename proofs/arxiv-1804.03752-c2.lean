import OMAStatements.S_arxiv_1804_03752_c2

/-!
Self-contained Lean 4 proof of `OMA.S_arxiv_1804_03752_c2.main` covering the core
spectral graph theory results of Elphick and Wocjan (arXiv:1804.03752).
-/

open scoped BigOperators Classical Matrix RealInnerProductSpace
open OMA.S_arxiv_1804_03752_c2

namespace OMA.P_arxiv_1804_03752_c2

/-! ### Section 1: Eigenvalues, `sPlus`, `sMinus`, and trace identities -/

private lemma roots_charpoly_eq_sum_eigs {V : Type} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) :
    A.charpoly.roots = Multiset.map hA.eigenvalues₀ Finset.univ.val := by
  simpa using hA.roots_charpoly_eq_eigenvalues₀

private lemma sum_sq_eigs_pred {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : ℝ → Prop) [DecidablePred P] :
    ((((G.adjMatrix ℝ).charpoly.roots).filter P).map fun r => r ^ 2).sum =
      ∑ i : Fin (Fintype.card V),
        if P ((G.isHermitian_adjMatrix ℝ).eigenvalues₀ i)
        then ((G.isHermitian_adjMatrix ℝ).eigenvalues₀ i) ^ 2 else 0 := by
  rw [roots_charpoly_eq_sum_eigs (G.isHermitian_adjMatrix ℝ), Multiset.filter_map, Multiset.map_map]
  change (Multiset.map ((fun r => r ^ 2) ∘ (G.isHermitian_adjMatrix ℝ).eigenvalues₀)
      (Finset.univ.filter fun i : Fin (Fintype.card V) =>
        P ((G.isHermitian_adjMatrix ℝ).eigenvalues₀ i)).val).sum = _
  rw [← Finset.sum_eq_multiset_sum, Finset.sum_filter]
  rfl

private lemma sPlus_eq_sum_eigs {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    sPlus G =
      ∑ i : Fin (Fintype.card V),
        if 0 < (G.isHermitian_adjMatrix ℝ).eigenvalues₀ i
        then ((G.isHermitian_adjMatrix ℝ).eigenvalues₀ i) ^ 2 else 0 :=
  sum_sq_eigs_pred G (0 < ·)

private lemma sMinus_eq_sum_eigs {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    sMinus G =
      ∑ i : Fin (Fintype.card V),
        if (G.isHermitian_adjMatrix ℝ).eigenvalues₀ i < 0
        then ((G.isHermitian_adjMatrix ℝ).eigenvalues₀ i) ^ 2 else 0 :=
  sum_sq_eigs_pred G (· < 0)

private lemma sPlus_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : 0 ≤ sPlus G := by
  rw [sPlus_eq_sum_eigs]
  exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity

private lemma sMinus_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : 0 ≤ sMinus G := by
  rw [sMinus_eq_sum_eigs]
  exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity

private lemma trace_pow_eq_sum_eigs {V : Type} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) (k : ℕ) :
    (A ^ k).trace = ∑ i : Fin (Fintype.card V), (hA.eigenvalues₀ i) ^ k := by
  let U : Matrix V V ℝ := (hA.eigenvectorUnitary : Matrix V V ℝ)
  let D : Matrix V V ℝ := Matrix.diagonal (hA.eigenvalues)
  have hspec : A = U * D * star U := by
    simpa [U, D, Unitary.conjStarAlgAut_apply, Function.comp_def] using hA.spectral_theorem
  have hU_mul : star U * U = 1 := by
    simpa [U] using Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2
  have hpow : ∀ m : ℕ, A ^ m = U * D ^ m * star U := by
    intro m
    induction m with
    | zero =>
      simp only [pow_zero, Matrix.mul_one]
      simpa [U] using (Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2).symm
    | succ m ih =>
      calc A ^ (m + 1) = A ^ m * A := pow_succ A m
        _ = (U * D ^ m * star U) * (U * D * star U) := by rw [ih, hspec]
        _ = U * D ^ m * (star U * U) * D * star U := by simp only [Matrix.mul_assoc]
        _ = U * (D ^ m * D) * star U := by rw [hU_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * D ^ (m + 1) * star U := by rw [← pow_succ]
  rw [hpow k, Matrix.trace_mul_comm (U * D ^ k) (star U), ← Matrix.mul_assoc, hU_mul,
    Matrix.one_mul]
  rw [show D ^ k = Matrix.diagonal (fun i => (hA.eigenvalues i) ^ k) from
    Matrix.diagonal_pow hA.eigenvalues k]
  rw [Matrix.trace_diagonal]
  unfold Matrix.IsHermitian.eigenvalues
  exact Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
    (fun i => (hA.eigenvalues₀ ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm i)) ^ k)
    (fun j => (hA.eigenvalues₀ j) ^ k) (fun _ => rfl)

private lemma adjMatrix_trace_sq_eq {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ((G.adjMatrix ℝ) ^ 2).trace = 2 * (G.edgeFinset.card : ℝ) := by
  simp_rw [pow_two, Matrix.trace, Matrix.diag_apply, G.adjMatrix_mul_self_apply_self]
  rw [← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges]; push_cast; ring

private lemma adjMatrix_trace_cube_eq {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ((G.adjMatrix ℝ) ^ 3).trace =
      6 * ((Finset.univ.filter fun T : Finset V => G.IsNClique 3 T).card : ℝ) := by
  have htr : ((G.adjMatrix ℝ) ^ 3).trace =
      ((Finset.univ.filter fun p : V × V × V =>
          G.Adj p.1 p.2.1 ∧ G.Adj p.2.1 p.2.2 ∧ G.Adj p.2.2 p.1).card : ℝ) := by
    rw [pow_three]
    have htr_expand : (G.adjMatrix ℝ * (G.adjMatrix ℝ * G.adjMatrix ℝ)).trace =
        ∑ i : V, ∑ j : V, ∑ k : V,
          (if G.Adj i j then (1 : ℝ) else 0) *
          (if G.Adj j k then (1 : ℝ) else 0) *
          (if G.Adj k i then (1 : ℝ) else 0) := by
      rw [Matrix.trace]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Matrix.diag_apply, Matrix.mul_apply, SimpleGraph.adjMatrix_apply,
        Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    rw [htr_expand]
    have hlhs :
        (∑ i : V, ∑ j : V, ∑ k : V,
          (if G.Adj i j then (1 : ℝ) else 0) *
          (if G.Adj j k then (1 : ℝ) else 0) *
          (if G.Adj k i then (1 : ℝ) else 0)) =
        ∑ p : V × V × V,
          if G.Adj p.1 p.2.1 ∧ G.Adj p.2.1 p.2.2 ∧ G.Adj p.2.2 p.1 then (1 : ℝ) else 0 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      by_cases h1 : G.Adj i j <;> by_cases h2 : G.Adj j k <;> by_cases h3 : G.Adj k i <;>
        simp [h1, h2, h3]
    rw [hlhs, Finset.sum_boole]
  rw [htr]
  let tri := Finset.univ.filter fun T : Finset V => G.IsNClique 3 T
  let ord := Finset.univ.filter fun p : V × V × V =>
      G.Adj p.1 p.2.1 ∧ G.Adj p.2.1 p.2.2 ∧ G.Adj p.2.2 p.1
  let f : V × V × V → Finset V := fun p => {p.1, p.2.1, p.2.2}
  have hmaps : ∀ p ∈ ord, f p ∈ tri := by
    intro p hp
    rcases (Finset.mem_filter.mp hp).2 with ⟨h12, h23, h31⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro x hx y hy hxy
      simp only [f, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact absurd rfl hxy
      · exact h12
      · exact h31.symm
      · exact h12.symm
      · exact absurd rfl hxy
      · exact h23
      · exact h31
      · exact h23.symm
      · exact absurd rfl hxy
    · have h12' : p.1 ≠ p.2.1 := h12.ne
      have h23' : p.2.1 ≠ p.2.2 := h23.ne
      have h13' : p.1 ≠ p.2.2 := h31.ne'
      simp [f, h12', h23', h13']
  have hfib : ∀ T ∈ tri, (ord.filter fun p => f p = T).card = 6 := by
    intro T hT
    have hnc : G.IsNClique 3 T := (Finset.mem_filter.mp hT).2
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hnc.card_eq
    have hab_a : G.Adj a b := hnc.isClique (by simp) (by simp) hab
    have hac_a : G.Adj a c := hnc.isClique (by simp) (by simp) hac
    have hbc_a : G.Adj b c := hnc.isClique (by simp) (by simp) hbc
    let s : Finset (V × V × V) :=
      {(a, b, c), (a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)}
    have heq : ord.filter (fun p => f p = {a, b, c}) = s := by
      ext ⟨x, y, z⟩
      simp only [Finset.mem_filter, ord, f, s, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hxy, hyz, hzx⟩, hset⟩
        have hx : x ∈ ({a, b, c} : Finset V) := hset ▸ by simp
        have hy : y ∈ ({a, b, c} : Finset V) := hset ▸ by simp
        have hz : z ∈ ({a, b, c} : Finset V) := hset ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
          rcases hz with rfl | rfl | rfl <;> simp_all
      · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;>
          simp [hab_a, hac_a, hbc_a, hab_a.symm, hac_a.symm, hbc_a.symm, Finset.ext_iff] <;> tauto
    rw [heq]; simp [s, hab, hac, hbc]
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfib, Finset.sum_const,
    smul_eq_mul, mul_comm]
  push_cast; ring

private lemma trace_identities {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    sPlus G + sMinus G = 2 * (G.edgeFinset.card : ℝ) ∧
    ((G.adjMatrix ℝ).charpoly.roots).sum = 0 ∧
    (((G.adjMatrix ℝ).charpoly.roots).map fun r => r ^ 3).sum =
      ((G.adjMatrix ℝ) ^ 3).trace ∧
    ((G.adjMatrix ℝ) ^ 3).trace =
      6 * ((Finset.univ.filter fun T : Finset V => G.IsNClique 3 T).card : ℝ) := by
  let hA := G.isHermitian_adjMatrix ℝ
  have h1 : sPlus G + sMinus G = 2 * (G.edgeFinset.card : ℝ) := by
    rw [sPlus_eq_sum_eigs, sMinus_eq_sum_eigs, ← Finset.sum_add_distrib]
    have hpt : ∀ i : Fin (Fintype.card V),
        (if 0 < hA.eigenvalues₀ i then (hA.eigenvalues₀ i) ^ 2 else 0) +
        (if hA.eigenvalues₀ i < 0 then (hA.eigenvalues₀ i) ^ 2 else 0) =
        (hA.eigenvalues₀ i) ^ 2 := fun i => by
      rcases lt_trichotomy (hA.eigenvalues₀ i) 0 with h | h | h
      · simp [h, not_lt.mpr h.le]
      · simp [h]
      · simp [h, not_lt.mpr h.le]
    rw [Finset.sum_congr rfl fun i _ => hpt i, ← trace_pow_eq_sum_eigs hA 2,
      adjMatrix_trace_sq_eq]
  have h2 : ((G.adjMatrix ℝ).charpoly.roots).sum = 0 := by
    rw [roots_charpoly_eq_sum_eigs hA, ← Finset.sum_eq_multiset_sum]
    have htr1 : ∑ i : Fin (Fintype.card V), hA.eigenvalues₀ i = (G.adjMatrix ℝ).trace := by
      simpa using (trace_pow_eq_sum_eigs hA 1).symm
    rw [htr1, Matrix.trace]
    simp [SimpleGraph.adjMatrix_apply]
  have h3 : (((G.adjMatrix ℝ).charpoly.roots).map fun r => r ^ 3).sum =
      ((G.adjMatrix ℝ) ^ 3).trace := by
    rw [roots_charpoly_eq_sum_eigs hA, Multiset.map_map, ← Finset.sum_eq_multiset_sum]
    simpa [Function.comp_apply] using (trace_pow_eq_sum_eigs hA 3).symm
  exact ⟨h1, h2, h3, adjMatrix_trace_cube_eq G⟩

private lemma largestAdjEig_ge_rayleigh {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : EuclideanSpace ℝ V) :
    inner ℝ x (Matrix.toEuclideanLin (G.adjMatrix ℝ) x) ≤ largestAdjEig G * ‖x‖ ^ 2 := by
  let hA := G.isHermitian_adjMatrix ℝ
  let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  let k0 : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  have hTx : Matrix.toEuclideanLin (G.adjMatrix ℝ) x =
      ∑ j, (hA.eigenvalues₀ j * inner ℝ (b j) x) • b j := by
    conv_lhs => rw [← b.sum_repr' x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul]
    have hev : Matrix.toEuclideanLin (G.adjMatrix ℝ) (b j) = hA.eigenvalues₀ j • b j := by
      simpa [Matrix.IsHermitian.eigenvalues₀, b] using
        hT.apply_eigenvectorBasis finrank_euclideanSpace j
    rw [hev, smul_smul, mul_comm]
  have hray : inner ℝ x (Matrix.toEuclideanLin (G.adjMatrix ℝ) x) =
      ∑ j, hA.eigenvalues₀ j * (inner ℝ (b j) x) ^ 2 := by
    rw [hTx, inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_smul_right, real_inner_comm x (b j)]
    ring
  have hnorm : ‖x‖ ^ 2 = ∑ j, (inner ℝ (b j) x) ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using (b.sum_sq_norm_inner_right x).symm
  rw [hray, hnorm, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  exact mul_le_mul_of_nonneg_right (hA.eigenvalues₀_antitone (Fin.zero_le j)) (sq_nonneg _)

private lemma adj_quad_eq {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : EuclideanSpace ℝ V) :
    inner ℝ x (Matrix.toEuclideanLin (G.adjMatrix ℝ) x) =
      ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, Matrix.toEuclideanLin_apply, dotProduct, Matrix.mulVec,
    SimpleGraph.adjMatrix_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  split_ifs <;> ring

private lemma avg_deg_le_largestAdjEig {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) ≤ largestAdjEig G := by
  let ones : EuclideanSpace ℝ V := WithLp.toLp 2 (fun _ : V => (1 : ℝ))
  have h := largestAdjEig_ge_rayleigh G ones
  have hnorm : ‖ones‖ ^ 2 = (Fintype.card V : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]; simp [ones]
  have hquad : inner ℝ ones (Matrix.toEuclideanLin (G.adjMatrix ℝ) ones) =
      2 * (G.edgeFinset.card : ℝ) := by
    rw [adj_quad_eq]
    have hpt : (∑ u : V, ∑ v : V, if G.Adj u v then ones u * ones v else 0) =
        ∑ u : V, (G.degree u : ℝ) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [ones, WithLp.ofLp_toLp, mul_one, Finset.sum_boole]
      exact Nat.cast_inj.mpr (congrArg Finset.card (by ext v; simp [SimpleGraph.mem_neighborFinset]))
    rw [hpt, ← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges]
    push_cast; ring
  rw [hquad, hnorm] at h
  have hpos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  exact (div_le_iff₀ hpos).mpr h

private lemma largestAdjEig_ge_abs_eig {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : Fin (Fintype.card V)) :
    |(G.isHermitian_adjMatrix ℝ).eigenvalues₀ i| ≤ largestAdjEig G := by
  let hA := G.isHermitian_adjMatrix ℝ
  let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  let x : EuclideanSpace ℝ V := b i
  let y : EuclideanSpace ℝ V := WithLp.toLp 2 (fun v : V => |x v|)
  have hnorm_x : ‖x‖ ^ 2 = 1 := by
    have : ‖x‖ = 1 := b.orthonormal.1 i
    simp [this]
  have hnorm_y : ‖y‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    rw [← hnorm_x, EuclideanSpace.norm_sq_eq]
    simp [y, Real.norm_eq_abs, sq_abs]
  have hray_x : inner ℝ x (Matrix.toEuclideanLin (G.adjMatrix ℝ) x) = hA.eigenvalues₀ i := by
    have hev : Matrix.toEuclideanLin (G.adjMatrix ℝ) x = hA.eigenvalues₀ i • x := by
      simpa [Matrix.IsHermitian.eigenvalues₀, b, x] using
        hT.apply_eigenvectorBasis finrank_euclideanSpace i
    rw [hev, inner_smul_right, real_inner_self_eq_norm_sq, hnorm_x, mul_one]
  have hray_y_ge : |inner ℝ x (Matrix.toEuclideanLin (G.adjMatrix ℝ) x)| ≤
      inner ℝ y (Matrix.toEuclideanLin (G.adjMatrix ℝ) y) := by
    rw [adj_quad_eq, adj_quad_eq]
    calc |∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0|
        ≤ ∑ u : V, |∑ v : V, if G.Adj u v then x u * x v else 0| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ u : V, ∑ v : V, |if G.Adj u v then x u * x v else 0| :=
          Finset.sum_le_sum fun u _ => Finset.abs_sum_le_sum_abs _ _
      _ = ∑ u : V, ∑ v : V, if G.Adj u v then y u * y v else 0 := by
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
          split_ifs <;> simp [y, abs_mul]
  have hray_y_le := largestAdjEig_ge_rayleigh G y
  rw [hnorm_y, mul_one] at hray_y_le
  rw [← hray_x]
  exact hray_y_ge.trans hray_y_le

private lemma largestAdjEig_sq_le_sPlus {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hpos : 0 ≤ largestAdjEig G) :
    (largestAdjEig G) ^ 2 ≤ sPlus G := by
  rw [sPlus_eq_sum_eigs]
  let k0 : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  by_cases h0 : largestAdjEig G = 0
  · rw [h0, zero_pow (by norm_num)]
    exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  · have hlt : 0 < largestAdjEig G := lt_of_le_of_ne hpos (Ne.symm h0)
    have hsingle : (largestAdjEig G) ^ 2 =
        if 0 < (G.isHermitian_adjMatrix ℝ).eigenvalues₀ k0
        then ((G.isHermitian_adjMatrix ℝ).eigenvalues₀ k0) ^ 2 else 0 := by
      change (largestAdjEig G) ^ 2 = if 0 < largestAdjEig G then (largestAdjEig G) ^ 2 else 0
      simp [hlt]
    rw [hsingle]
    exact Finset.single_le_sum
      (f := fun i : Fin (Fintype.card V) =>
        if 0 < (G.isHermitian_adjMatrix ℝ).eigenvalues₀ i
        then ((G.isHermitian_adjMatrix ℝ).eigenvalues₀ i) ^ 2 else 0)
      (fun i _ => by split_ifs <;> positivity) (Finset.mem_univ k0)

private lemma cliqueNum_pos_of_nonempty {V : Type} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) : 1 ≤ G.cliqueNum := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have h1 : G.IsNClique 1 {v} := by
    refine ⟨?_, by simp⟩
    intro x hx y hy hxy
    simp at hx hy; subst hx; subst hy; exact absurd rfl hxy
  exact h1.card_eq ▸ h1.isClique.card_le_cliqueNum

private lemma two_le_cliqueNum_of_edge {V : Type} [Fintype V]
    (G : SimpleGraph V) (he : 0 < G.edgeFinset.card) : 2 ≤ G.cliqueNum := by
  obtain ⟨e, he_mem⟩ := Finset.card_pos.mp he
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : G.Adj u v := G.mem_edgeFinset.mp he_mem
    have h2 : G.IsNClique 2 {u, v} := by
      refine ⟨?_, by simp [hadj.ne]⟩
      intro x hx y hy hxy
      simp at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hxy
      · exact hadj
      · exact hadj.symm
      · exact absurd rfl hxy
    exact h2.card_eq ▸ h2.isClique.card_le_cliqueNum

private lemma card_adj_pairs {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ((Finset.univ : Finset (V × V)).filter fun e => G.Adj e.1 e.2).card =
      2 * G.edgeFinset.card := by
  rw [← G.sum_degrees_eq_twice_card_edges]
  calc ((Finset.univ : Finset (V × V)).filter fun e => G.Adj e.1 e.2).card
      = ∑ e ∈ (Finset.univ.filter fun e : V × V => G.Adj e.1 e.2), 1 := by simp
    _ = ∑ u : V, ∑ v : V, if G.Adj u v then 1 else 0 := by
        rw [Finset.sum_filter, Fintype.sum_prod_type]
    _ = ∑ u : V, G.degree u := Finset.sum_congr rfl fun u _ => by
        rw [Finset.sum_boole, Nat.cast_id]
        exact congrArg Finset.card (by ext v; simp [SimpleGraph.mem_neighborFinset])

/-! ### Section 2: Triangle-free graphs (§3.1, parent verbatim) -/

private lemma triangle_free_bound (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (htf : G.CliqueFree 3) :
    (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - Real.sqrt (sPlus G)) ≤ G.cliqueNum := by
  set n : ℝ := (Fintype.card V : ℝ)
  set m : ℝ := (G.edgeFinset.card : ℝ)
  have hn_pos : 0 < n := by dsimp [n]; exact_mod_cast Fintype.card_pos
  have htr := trace_identities G
  have hsum : sPlus G + sMinus G = 2 * m := htr.1
  by_cases he : G.edgeFinset.card = 0
  · have hm0 : m = 0 := by simp [m, he]
    have hsp0 : sPlus G = 0 := by
      have := sPlus_nonneg G; have := sMinus_nonneg G; linarith
    rw [hsp0, Real.sqrt_zero, sub_zero, div_self hn_pos.ne']
    exact_mod_cast cliqueNum_pos_of_nonempty G
  · have he_pos : 0 < G.edgeFinset.card := Nat.pos_of_ne_zero he
    have hm_pos : 0 < m := by dsimp [m]; exact_mod_cast he_pos
    have hω2 : (2 : ℝ) ≤ (G.cliqueNum : ℝ) := by
      exact_mod_cast two_le_cliqueNum_of_edge G (by convert he_pos)
    let hA := G.isHermitian_adjMatrix ℝ
    set μ := largestAdjEig G
    have hμ_ge : 2 * m / n ≤ μ := avg_deg_le_largestAdjEig G
    have hμ_pos : 0 < μ := lt_of_lt_of_le (by positivity) hμ_ge
    have hcube0 : ∑ i : Fin (Fintype.card V), (hA.eigenvalues₀ i) ^ 3 = 0 := by
      have hnt : (Finset.univ.filter fun T : Finset V => G.IsNClique 3 T) = ∅ := by
        ext T; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        exact htf T
      have h3 := htr.2.2.1.trans htr.2.2.2
      rw [hnt, Finset.card_empty, Nat.cast_zero, mul_zero] at h3
      rw [← trace_pow_eq_sum_eigs hA 3, ← htr.2.2.1]
      exact h3
    have hpos3_le_neg3 :
        μ ^ 3 ≤ ∑ i : Fin (Fintype.card V),
          if hA.eigenvalues₀ i < 0 then (-(hA.eigenvalues₀ i)) ^ 3 else 0 := by
      have hsplit :
          (∑ i : Fin (Fintype.card V),
            if 0 < hA.eigenvalues₀ i then (hA.eigenvalues₀ i) ^ 3 else 0) =
          ∑ i : Fin (Fintype.card V),
            if hA.eigenvalues₀ i < 0 then (-(hA.eigenvalues₀ i)) ^ 3 else 0 := by
        have hdiff :
            (∑ i : Fin (Fintype.card V),
              if 0 < hA.eigenvalues₀ i then (hA.eigenvalues₀ i) ^ 3 else 0) -
            (∑ i : Fin (Fintype.card V),
              if hA.eigenvalues₀ i < 0 then (-(hA.eigenvalues₀ i)) ^ 3 else 0) = 0 := by
          rw [← Finset.sum_sub_distrib]
          trans ∑ i : Fin (Fintype.card V), hA.eigenvalues₀ i ^ 3
          · refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hp : 0 < hA.eigenvalues₀ i
            · rw [if_pos hp, if_neg (not_lt.mpr hp.le)]; ring
            · by_cases hn : hA.eigenvalues₀ i < 0
              · rw [if_neg hp, if_pos hn]; ring
              · have hz : hA.eigenvalues₀ i = 0 := le_antisymm (not_lt.mp hp) (not_lt.mp hn)
                rw [if_neg hp, if_neg hn, hz]; ring
          · exact hcube0
        linarith
      rw [← hsplit]
      let k0 : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
      have hsingle : μ ^ 3 =
          if 0 < hA.eigenvalues₀ k0 then (hA.eigenvalues₀ k0) ^ 3 else 0 := by
        change μ ^ 3 = if 0 < μ then μ ^ 3 else 0
        simp [hμ_pos]
      rw [hsingle]
      exact Finset.single_le_sum
        (f := fun i : Fin (Fintype.card V) =>
          if 0 < hA.eigenvalues₀ i then (hA.eigenvalues₀ i) ^ 3 else 0)
        (fun i _ => by split_ifs with h; positivity; rfl) (Finset.mem_univ k0)
    have hneg3_le :
        (∑ i : Fin (Fintype.card V),
          if hA.eigenvalues₀ i < 0 then (-(hA.eigenvalues₀ i)) ^ 3 else 0) ≤
        μ * sMinus G := by
      rw [sMinus_eq_sum_eigs, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      split_ifs with h
      · have habs : -(hA.eigenvalues₀ i) ≤ μ := by
          have := largestAdjEig_ge_abs_eig G i
          rwa [abs_of_neg h] at this
        have hsq : 0 ≤ (hA.eigenvalues₀ i) ^ 2 := sq_nonneg _
        have : (-(hA.eigenvalues₀ i)) ^ 3 = (-(hA.eigenvalues₀ i)) * (hA.eigenvalues₀ i) ^ 2 := by
          ring
        rw [this]
        exact mul_le_mul_of_nonneg_right habs hsq
      · simp
    have hμ_sq_le : μ ^ 2 ≤ sMinus G := by nlinarith only [hpos3_le_neg3, hneg3_le, hμ_pos]
    have hμ_le_sqrt : μ ≤ Real.sqrt (sMinus G) := by
      rw [Real.le_sqrt hμ_pos.le (sMinus_nonneg G)]
      exact hμ_sq_le
    have hsqrt_sp_le : Real.sqrt (sPlus G) ≤ n / 2 := by
      have h2m_le : 2 * m ≤ n * μ := by linarith [(div_le_iff₀ hn_pos).mp hμ_ge]
      have hamgm : Real.sqrt (sMinus G) * Real.sqrt (sPlus G) ≤ m := by
        have h1 := Real.sq_sqrt (sMinus_nonneg G)
        have h2 := Real.sq_sqrt (sPlus_nonneg G)
        nlinarith only [sq_nonneg (Real.sqrt (sMinus G) - Real.sqrt (sPlus G)), hsum, h1, h2]
      have hstep : 2 * m * Real.sqrt (sPlus G) ≤ n * μ * Real.sqrt (sPlus G) :=
        mul_le_mul_of_nonneg_right h2m_le (Real.sqrt_nonneg _)
      have hstep2 : μ * Real.sqrt (sPlus G) ≤ Real.sqrt (sMinus G) * Real.sqrt (sPlus G) :=
        mul_le_mul_of_nonneg_right hμ_le_sqrt (Real.sqrt_nonneg _)
      nlinarith only [hstep, hstep2, hamgm, hm_pos, hn_pos]
    have hden_pos : 0 < n - Real.sqrt (sPlus G) := by linarith
    have hle2 : n / (n - Real.sqrt (sPlus G)) ≤ 2 := by
      rw [div_le_iff₀ hden_pos]
      linarith
    exact hle2.trans hω2

/-! ### Section 3: Ando–Lin (2015) inertial chromatic bounds -/

/-- General block-matrix Ando–Lin inequality: if `A` is a real Hermitian matrix decomposed as
`A = B - C` with `B = U Uᵀ`, `C = W Wᵀ`, `Uᵀ W = 0`, and all diagonal blocks under `col : V → Fin q`
vanish on `A`, then `tr(B²) ≤ (q - 1) tr(C²)`. -/
private lemma ando_lin_scalar {q : ℕ} (b c d : Fin q → ℝ)
    (hd_nn : ∀ i, 0 ≤ d i) (hd_le_b : ∀ i, d i ≤ b i) (hd_le_c : ∀ i, d i ≤ c i)
    (hb_le : ∀ i, b i ≤ Real.sqrt (d i) * ∑ j : Fin q, Real.sqrt (d j))
    (hcb : ∀ i, (d i) ^ 2 ≤ (c i - d i) * (b i - d i))
    (hsP_pos : 0 < ∑ i : Fin q, b i) :
    ∑ i : Fin q, b i ≤ ((q : ℝ) - 1) * ∑ i : Fin q, c i := by
  let S : ℝ := ∑ j : Fin q, Real.sqrt (d j)
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hsP_le_S2 : ∑ i : Fin q, b i ≤ S ^ 2 := by
    rw [sq, show S * S = ∑ i : Fin q, Real.sqrt (d i) * S by rw [Finset.sum_mul]]
    exact Finset.sum_le_sum fun i _ => hb_le i
  have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (fun h0 => by
    have : S ^ 2 = 0 := by rw [← h0]; norm_num
    linarith)
  let t : Fin q → ℝ := fun i => Real.sqrt (d i) / S
  have ht_nn : ∀ i, 0 ≤ t i := fun i => div_nonneg (Real.sqrt_nonneg _) hS_pos.le
  have hsum_t : ∑ i : Fin q, t i = 1 := by
    dsimp [t]; rw [← Finset.sum_div, div_self hS_pos.ne']
  have ht_lt_one : ∀ i : Fin q, t i < 1 := by
    intro i
    have hle : t i ≤ 1 :=
      (Finset.single_le_sum (fun j _ => ht_nn j) (Finset.mem_univ i)).trans_eq hsum_t
    by_contra hnot
    have heq1 : t i = 1 := le_antisymm hle (not_lt.mp hnot)
    have hsum_other : ∑ j ∈ Finset.univ.erase i, t j = 0 := by
      have := Finset.add_sum_erase Finset.univ t (Finset.mem_univ i); linarith
    have htj0 : ∀ j : Fin q, j ≠ i → t j = 0 := fun j hj =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => ht_nn k)).mp hsum_other j
        (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
    have hdj0 : ∀ j : Fin q, j ≠ i → d j = 0 := fun j hj => by
      have hsr : Real.sqrt (d j) = 0 :=
        (div_eq_zero_iff.mp (htj0 j hj)).resolve_right hS_pos.ne'
      have hsq := Real.sq_sqrt (hd_nn j); rw [hsr] at hsq; linarith
    have hS_eq : S = Real.sqrt (d i) := by
      have := Finset.add_sum_erase Finset.univ (fun j => Real.sqrt (d j)) (Finset.mem_univ i)
      have h0 : ∑ j ∈ Finset.univ.erase i, Real.sqrt (d j) = 0 :=
        Finset.sum_eq_zero fun j hj => by rw [hdj0 j (Finset.ne_of_mem_erase hj), Real.sqrt_zero]
      dsimp [S]; linarith
    have hbi_eq_di : b i = d i := by
      have h1 := hb_le i; rw [show ∑ j : Fin q, Real.sqrt (d j) = S from rfl, hS_eq] at h1
      have hsq := Real.sq_sqrt (hd_nn i); exact le_antisymm (by linarith [show Real.sqrt (d i) * Real.sqrt (d i) = d i by rw [← sq, hsq]]) (hd_le_b i)
    have hdi0 : d i = 0 := by
      have h3 := hcb i; rw [hbi_eq_di, sub_self, mul_zero] at h3
      exact eq_zero_of_pow_eq_zero (le_antisymm h3 (sq_nonneg _))
    have : t i = 0 := by dsimp [t]; rw [hdi0, Real.sqrt_zero, zero_div]
    linarith
  have hq_ge2 : (2 : ℝ) ≤ (q : ℝ) := by
    have hne : ∃ i : Fin q, True := by
      by_contra h; push_neg at h
      have : ∑ i : Fin q, t i = 0 := Finset.sum_eq_zero fun i _ => False.elim (h i)
      linarith
    obtain ⟨i0, _⟩ := hne
    have hq_pos : 0 < q := lt_of_le_of_lt (Nat.zero_le _) i0.2
    have hq_ne1 : q ≠ 1 := by
      intro h1
      have huniv : Finset.univ = ({i0} : Finset (Fin q)) := by
        ext j; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact Fin.ext (by omega)
      have := hsum_t; rw [huniv, Finset.sum_singleton] at this; linarith [ht_lt_one i0]
    exact_mod_cast (by omega : 2 ≤ q)
  have hci_lb : ∀ i : Fin q, S ^ 2 * (t i) ^ 2 / (1 - t i) ≤ c i := by
    intro i
    have h1mt : 0 < 1 - t i := sub_pos.mpr (ht_lt_one i)
    by_cases hti0 : t i = 0
    · rw [hti0, zero_pow (by norm_num), mul_zero, zero_div]
      exact (hd_nn i).trans (hd_le_c i)
    · have hti_pos : 0 < t i := lt_of_le_of_ne (ht_nn i) (Ne.symm hti0)
      have hst : Real.sqrt (d i) = S * t i := by dsimp [t]; exact (mul_div_cancel₀ _ hS_pos.ne').symm
      have hdi_eq : d i = S ^ 2 * (t i) ^ 2 := by
        have hsq := Real.sq_sqrt (hd_nn i); rw [hst] at hsq; linarith [hsq, show (S * t i) ^ 2 = S ^ 2 * (t i) ^ 2 by ring]
      have hbi_le_S : b i ≤ S ^ 2 * t i := by
        have h1 := hb_le i; rw [show ∑ j : Fin q, Real.sqrt (d j) = S from rfl, hst] at h1
        linarith [h1, show S * t i * S = S ^ 2 * t i by ring]
      have hbm_le : b i - d i ≤ S ^ 2 * t i * (1 - t i) := by
        rw [hdi_eq]; linarith [hbi_le_S, show S ^ 2 * t i - S ^ 2 * (t i) ^ 2 = S ^ 2 * t i * (1 - t i) by ring]
      have hcm_lb : S ^ 2 * (t i) ^ 3 / (1 - t i) ≤ c i - d i := by
        rw [div_le_iff₀ h1mt]
        have hstep1 : (d i) ^ 2 ≤ (c i - d i) * (S ^ 2 * t i * (1 - t i)) :=
          (hcb i).trans (mul_le_mul_of_nonneg_left hbm_le (sub_nonneg.mpr (hd_le_c i)))
        have hS2t : 0 < S ^ 2 * t i := mul_pos (sq_pos_of_pos hS_pos) hti_pos
        exact le_of_mul_le_mul_left (by
          calc (S ^ 2 * t i) * (S ^ 2 * (t i) ^ 3) = (S ^ 2 * (t i) ^ 2) ^ 2 := by ring
            _ = (d i) ^ 2 := by rw [hdi_eq]
            _ ≤ (c i - d i) * (S ^ 2 * t i * (1 - t i)) := hstep1
            _ = (S ^ 2 * t i) * ((c i - d i) * (1 - t i)) := by ring) hS2t
      have htot : d i + S ^ 2 * (t i) ^ 3 / (1 - t i) = S ^ 2 * (t i) ^ 2 / (1 - t i) := by
        rw [hdi_eq]; field_simp; ring
      linarith
  have hcs_t : 1 ≤ (∑ i : Fin q, (t i) ^ 2 / (1 - t i)) * ((q : ℝ) - 1) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i : Fin q => t i / Real.sqrt (1 - t i))
      (fun i : Fin q => Real.sqrt (1 - t i))
    have h1 : ∑ i : Fin q, (t i / Real.sqrt (1 - t i)) * Real.sqrt (1 - t i) = 1 :=
      (Finset.sum_congr rfl fun i _ =>
        div_mul_cancel₀ (t i) (Real.sqrt_pos.mpr (sub_pos.mpr (ht_lt_one i))).ne').trans hsum_t
    have h2 : ∑ i : Fin q, (t i / Real.sqrt (1 - t i)) ^ 2 =
        ∑ i : Fin q, (t i) ^ 2 / (1 - t i) :=
      Finset.sum_congr rfl fun i _ => by
        rw [div_pow, Real.sq_sqrt (sub_pos.mpr (ht_lt_one i)).le]
    have h3 : ∑ i : Fin q, (Real.sqrt (1 - t i)) ^ 2 = (q : ℝ) - 1 := by
      rw [Finset.sum_congr rfl fun i _ => Real.sq_sqrt (sub_pos.mpr (ht_lt_one i)).le,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one, hsum_t]
    rw [h1, one_pow, h2, h3] at hcs; exact hcs
  have hsum_ci : S ^ 2 * (∑ i : Fin q, (t i) ^ 2 / (1 - t i)) ≤ ∑ i : Fin q, c i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by simpa [mul_div_assoc] using hci_lb i
  calc ∑ i : Fin q, b i ≤ S ^ 2 := hsP_le_S2
    _ = S ^ 2 * 1 := by ring
    _ ≤ S ^ 2 * ((∑ i : Fin q, (t i) ^ 2 / (1 - t i)) * ((q : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left hcs_t (sq_nonneg _)
    _ = ((q : ℝ) - 1) * (S ^ 2 * ∑ i : Fin q, (t i) ^ 2 / (1 - t i)) := by ring
    _ ≤ ((q : ℝ) - 1) * ∑ i : Fin q, c i := mul_le_mul_of_nonneg_left hsum_ci (by linarith)

private lemma ando_lin_core {V : Type} [Fintype V] [DecidableEq V] {q : ℕ}
    (col : V → Fin q) (A : Matrix V V ℝ)
    (ev : Fin (Fintype.card V) → ℝ)
    (ub : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V))
    (hspec : ∀ u v : V, A u v = ∑ k, ev k * (ub k) u * (ub k) v)
    (hdiag : ∀ u v : V, col u = col v → A u v = 0) :
    (∑ k : Fin (Fintype.card V), if 0 < ev k then (ev k) ^ 2 else 0) ≤
    ((q : ℝ) - 1) * (∑ k : Fin (Fintype.card V), if ev k < 0 then (ev k) ^ 2 else 0) := by
  let sP : ℝ := ∑ k, if 0 < ev k then (ev k) ^ 2 else 0
  let sN : ℝ := ∑ k, if ev k < 0 then (ev k) ^ 2 else 0
  have hsP_nn : 0 ≤ sP := Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  have hsN_nn : 0 ≤ sN := Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  by_cases hsP0 : sP = 0
  · change sP ≤ ((q : ℝ) - 1) * sN
    rw [hsP0]
    by_cases hq0 : q = 0
    · have hcard0 : Fintype.card V = 0 :=
        Fintype.card_eq_zero_iff.mpr ⟨fun v => Fin.elim0 (hq0 ▸ col v)⟩
      have hsN0 : sN = 0 :=
        Finset.sum_eq_zero fun k _ => absurd k.2 (by omega)
      rw [hsN0, mul_zero]
    · have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hq0
      exact mul_nonneg (by linarith) hsN_nn
  have hsP_pos : 0 < sP := lt_of_le_of_ne hsP_nn (Ne.symm hsP0)
  let U : Matrix V (Fin (Fintype.card V)) ℝ :=
    Matrix.of fun v k => Real.sqrt (max (ev k) 0) * (ub k) v
  let W : Matrix V (Fin (Fintype.card V)) ℝ :=
    Matrix.of fun v k => Real.sqrt (max (-ev k) 0) * (ub k) v
  let B : Matrix V V ℝ := U * Uᵀ
  let C : Matrix V V ℝ := W * Wᵀ
  have hB_sym : ∀ u v, B u v = B v u := fun u v => by
    simp only [B, Matrix.mul_apply, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hBC_eq_A : B - C = A := by
    ext u v
    rw [Matrix.sub_apply, hspec u v]
    simp only [B, C, U, W, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hp := Real.sq_sqrt (le_max_right (ev k) 0)
    have hn := Real.sq_sqrt (le_max_right (-ev k) 0)
    have hsub : max (ev k) 0 - max (-ev k) 0 = ev k := by
      rcases le_total (ev k) 0 with h | h
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    calc Real.sqrt (max (ev k) 0) * (ub k) u * (Real.sqrt (max (ev k) 0) * (ub k) v) -
          Real.sqrt (max (-ev k) 0) * (ub k) u * (Real.sqrt (max (-ev k) 0) * (ub k) v)
        = (Real.sqrt (max (ev k) 0) ^ 2 - Real.sqrt (max (-ev k) 0) ^ 2) *
            ((ub k) u * (ub k) v) := by ring
      _ = ev k * (ub k) u * (ub k) v := by rw [hp, hn, hsub]; ring
  have hdiag_BC : ∀ u v, col u = col v → B u v = C u v := by
    intro u v hcol
    have := congrFun (congrFun hBC_eq_A u) v
    rw [Matrix.sub_apply, hdiag u v hcol] at this
    linarith
  have hCB_zero : C * B = 0 := by
    have hWU : Wᵀ * U = 0 := by
      ext k l
      simp only [Matrix.mul_apply, Matrix.transpose_apply, U, W, Matrix.of_apply,
        Matrix.zero_apply]
      have hfactor :
          (∑ v : V, Real.sqrt (max (-ev k) 0) * (ub k) v *
            (Real.sqrt (max (ev l) 0) * (ub l) v)) =
          Real.sqrt (max (-ev k) 0) * Real.sqrt (max (ev l) 0) * inner ℝ (ub k) (ub l) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [star_trivial, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => by ring
      rw [hfactor]
      by_cases hkl : k = l
      · subst hkl
        rcases le_total (ev k) 0 with h | h
        · simp [max_eq_right h]
        · simp [max_eq_right (by linarith : -ev k ≤ 0)]
      · simp [ub.orthonormal.2 hkl]
    calc C * B = W * (Wᵀ * U) * Uᵀ := by simp only [B, C, Matrix.mul_assoc]
      _ = 0 := by rw [hWU, Matrix.mul_zero, Matrix.zero_mul]
  have hgram : ∀ (M : Matrix V (Fin (Fintype.card V)) ℝ)
      (σ : Fin (Fintype.card V) → ℝ),
      (∀ v k, M v k = Real.sqrt (σ k) * (ub k) v) → (∀ k, 0 ≤ σ k) →
      Mᵀ * M = Matrix.diagonal σ := by
    intro M σ hM hσ
    ext k l
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply]
    have hfactor : (∑ v : V, M v k * M v l) =
        Real.sqrt (σ k) * Real.sqrt (σ l) * inner ℝ (ub k) (ub l) := by
      simp_rw [hM]
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [hfactor]
    by_cases hkl : k = l
    · subst hkl; simp [ub.orthonormal.1 k, ← sq, Real.sq_sqrt (hσ k)]
    · simp [ub.orthonormal.2 hkl, hkl]
  have hfrob_of : ∀ (M : Matrix V (Fin (Fintype.card V)) ℝ)
      (σ : Fin (Fintype.card V) → ℝ),
      (∀ v k, M v k = Real.sqrt (σ k) * (ub k) v) → (∀ k, 0 ≤ σ k) →
      ∑ u : V, ∑ v : V, ((M * Mᵀ) u v) ^ 2 = ∑ k, (σ k) ^ 2 := by
    intro M σ hM hσ
    have hsym : ∀ u v, (M * Mᵀ) u v = (M * Mᵀ) v u := fun u v => by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    have htr : ((M * Mᵀ) * (M * Mᵀ)).trace = ∑ u : V, ∑ v : V, ((M * Mᵀ) u v) ^ 2 := by
      rw [Matrix.trace]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [Matrix.diag_apply]
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [hsym v u]
      ring
    rw [← htr]
    calc ((M * Mᵀ) * (M * Mᵀ)).trace = (M * (Mᵀ * M) * Mᵀ).trace := by
          simp only [Matrix.mul_assoc]
      _ = ((Mᵀ * M) * (Mᵀ * M)).trace := by
          rw [Matrix.trace_mul_comm (M * (Mᵀ * M)) Mᵀ, ← Matrix.mul_assoc]
      _ = ∑ k, (σ k) ^ 2 := by
          rw [hgram M σ hM hσ, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
          exact Finset.sum_congr rfl fun k _ => by ring
  have hfrob_B : ∑ u : V, ∑ v : V, (B u v) ^ 2 = sP := by
    have hU : ∀ v k, U v k = Real.sqrt (max (ev k) 0) * (ub k) v := fun _ _ => rfl
    rw [show B = U * Uᵀ from rfl, hfrob_of U (fun k => max (ev k) 0) hU fun k => le_max_right _ _]
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases le_total (ev k) 0 with h | h
    · simp [max_eq_right h, not_lt.mpr h]
    · rcases eq_or_lt_of_le h with heq | hlt
      · rw [← heq]; simp
      · simp [max_eq_left h, hlt]
  have hfrob_C : ∑ u : V, ∑ v : V, (C u v) ^ 2 = sN := by
    have hW : ∀ v k, W v k = Real.sqrt (max (-ev k) 0) * (ub k) v := fun _ _ => rfl
    rw [show C = W * Wᵀ from rfl, hfrob_of W (fun k => max (-ev k) 0) hW fun k => le_max_right _ _]
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases le_total (ev k) 0 with h | h
    · rcases eq_or_lt_of_le h with heq | hlt
      · rw [heq]; simp
      · simp [max_eq_left (by linarith : 0 ≤ -ev k), hlt]
    · simp [max_eq_right (by linarith : -ev k ≤ 0), not_lt.mpr h]
  let grp : Fin q → Finset V := fun i => Finset.univ.filter fun u => col u = i
  let blockB : Fin q → Fin q → ℝ := fun i j => ∑ u ∈ grp i, ∑ v ∈ grp j, (B u v) ^ 2
  let blockC : Fin q → Fin q → ℝ := fun i j => ∑ u ∈ grp i, ∑ v ∈ grp j, (C u v) ^ 2
  let b : Fin q → ℝ := fun i => ∑ j : Fin q, blockB i j
  let c : Fin q → ℝ := fun i => ∑ j : Fin q, blockC i j
  let d : Fin q → ℝ := fun i => blockB i i
  have hpart_sum : ∀ (f : V → ℝ), ∑ i : Fin q, ∑ u ∈ grp i, f u = ∑ u : V, f u := fun f => by
    have := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := col) (fun _ _ => Finset.mem_univ _) f
    simpa [grp] using this
  have hsum_b : ∑ i : Fin q, b i = sP := by
    rw [← hfrob_B]
    calc ∑ i : Fin q, ∑ j : Fin q, ∑ u ∈ grp i, ∑ v ∈ grp j, (B u v) ^ 2
        = ∑ i : Fin q, ∑ u ∈ grp i, ∑ j : Fin q, ∑ v ∈ grp j, (B u v) ^ 2 :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ i : Fin q, ∑ u ∈ grp i, ∑ v : V, (B u v) ^ 2 :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun u _ => hpart_sum _
      _ = ∑ u : V, ∑ v : V, (B u v) ^ 2 := hpart_sum _
  have hsum_c : ∑ i : Fin q, c i = sN := by
    rw [← hfrob_C]
    calc ∑ i : Fin q, ∑ j : Fin q, ∑ u ∈ grp i, ∑ v ∈ grp j, (C u v) ^ 2
        = ∑ i : Fin q, ∑ u ∈ grp i, ∑ j : Fin q, ∑ v ∈ grp j, (C u v) ^ 2 :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ i : Fin q, ∑ u ∈ grp i, ∑ v : V, (C u v) ^ 2 :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun u _ => hpart_sum _
      _ = ∑ u : V, ∑ v : V, (C u v) ^ 2 := hpart_sum _
  have hd_eq_C : ∀ i, blockC i i = d i := fun i => by
    refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
    have hcu : col u = i := (Finset.mem_filter.mp hu).2
    have hcv : col v = i := (Finset.mem_filter.mp hv).2
    rw [hdiag_BC u v (hcu.trans hcv.symm)]
  have hblockB_nn : ∀ i j, 0 ≤ blockB i j := fun i j =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hblockC_nn : ∀ i j, 0 ≤ blockC i j := fun i j =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- Claim 1: blockB i j ≤ sqrt(d i) * sqrt(d j) via shared Gram-matrix helper
  have hgram : ∀ i j : Fin q,
      blockB i j = ∑ k, ∑ l,
        (∑ u ∈ grp i, U u k * U u l) * (∑ v ∈ grp j, U v k * U v l) := by
    intro i j
    calc blockB i j
        = ∑ u ∈ grp i, ∑ v ∈ grp j, (∑ k, U u k * U v k) * (∑ l, U u l * U v l) :=
          Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
            simp only [B, Matrix.mul_apply, Matrix.transpose_apply, sq]
      _ = ∑ u ∈ grp i, ∑ v ∈ grp j, ∑ k, ∑ l, (U u k * U u l) * (U v k * U v l) :=
          Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun l _ => by ring
      _ = ∑ k, ∑ l, (∑ u ∈ grp i, U u k * U u l) * (∑ v ∈ grp j, U v k * U v l) := by
          simp_rw [Finset.sum_comm (s := grp i), Finset.sum_comm (s := grp j),
            Finset.sum_mul, Finset.mul_sum]
  have hclaim1 : ∀ i j : Fin q, blockB i j ≤ Real.sqrt (d i) * Real.sqrt (d j) := by
    intro i j
    let Gi : Fin (Fintype.card V) → Fin (Fintype.card V) → ℝ :=
      fun k l => ∑ u ∈ grp i, U u k * U u l
    let Gj : Fin (Fintype.card V) → Fin (Fintype.card V) → ℝ :=
      fun k l => ∑ v ∈ grp j, U v k * U v l
    have hbij : blockB i j = ∑ k, ∑ l, Gi k l * Gj k l := hgram i j
    have hdi : ∑ k, ∑ l, (Gi k l) ^ 2 = d i := by
      simpa only [Gi, sq] using (hgram i i).symm
    have hdj : ∑ k, ∑ l, (Gj k l) ^ 2 = d j := by
      simpa only [Gj, sq] using (hgram j j).symm
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.univ : Finset (Fin (Fintype.card V) × Fin (Fintype.card V)))
      (fun p => Gi p.1 p.2) (fun p => Gj p.1 p.2)
    have hsq_le : (blockB i j) ^ 2 ≤ d i * d j := by
      rw [hbij, ← hdi, ← hdj]
      simpa only [Fintype.sum_prod_type] using hcs
    have hrhs_nn : 0 ≤ Real.sqrt (d i) * Real.sqrt (d j) := by positivity
    have hrhs_sq : (Real.sqrt (d i) * Real.sqrt (d j)) ^ 2 = d i * d j := by
      rw [mul_pow, Real.sq_sqrt (hblockB_nn i i), Real.sq_sqrt (hblockB_nn j j)]
    nlinarith only [hblockB_nn i j, hsq_le, hrhs_nn, hrhs_sq]
  -- Claim 2: b i ≤ sqrt(d i) * S, hence sP ≤ S^2
  let S : ℝ := ∑ j : Fin q, Real.sqrt (d j)
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hb_le : ∀ i : Fin q, b i ≤ Real.sqrt (d i) * S := fun i => by
    dsimp [b, S]; rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => hclaim1 i j
  have hsP_le_S2 : sP ≤ S ^ 2 := by
    rw [← hsum_b, sq, show S * S = ∑ i : Fin q, Real.sqrt (d i) * S by rw [Finset.sum_mul]]
    exact Finset.sum_le_sum fun i _ => hb_le i
  have hS_pos : 0 < S := by nlinarith only [hsP_pos, hsP_le_S2, hS_nn]
  -- Claim 3: (d i)^2 ≤ (c i - d i) * (b i - d i)
  have hclaim3 : ∀ i : Fin q, (d i) ^ 2 ≤ (c i - d i) * (b i - d i) := by
    intro i
    have htr0 : ∑ u ∈ grp i, (C * B) u u = 0 :=
      Finset.sum_eq_zero fun u _ => by rw [hCB_zero]; rfl
    have hsplit : ∑ u ∈ grp i, (C * B) u u =
        d i + ∑ j ∈ Finset.univ.erase i, ∑ u ∈ grp i, ∑ v ∈ grp j, C u v * B u v := by
      calc ∑ u ∈ grp i, (C * B) u u
          = ∑ u ∈ grp i, ∑ v : V, C u v * B u v := by
            refine Finset.sum_congr rfl fun u _ => ?_
            simp only [Matrix.mul_apply]
            exact Finset.sum_congr rfl fun v _ => by rw [hB_sym v u]
        _ = ∑ u ∈ grp i, ∑ j : Fin q, ∑ v ∈ grp j, C u v * B u v :=
            Finset.sum_congr rfl fun u _ => (hpart_sum _).symm
        _ = ∑ j : Fin q, ∑ u ∈ grp i, ∑ v ∈ grp j, C u v * B u v := Finset.sum_comm
        _ = (∑ u ∈ grp i, ∑ v ∈ grp i, C u v * B u v) +
            ∑ j ∈ Finset.univ.erase i, ∑ u ∈ grp i, ∑ v ∈ grp j, C u v * B u v := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        _ = d i + ∑ j ∈ Finset.univ.erase i, ∑ u ∈ grp i, ∑ v ∈ grp j, C u v * B u v := by
            congr 1
            refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
            have hcu : col u = i := (Finset.mem_filter.mp hu).2
            have hcv : col v = i := (Finset.mem_filter.mp hv).2
            rw [hdiag_BC u v (hcu.trans hcv.symm), sq]
    have hdi_eq : d i = -(∑ j ∈ Finset.univ.erase i, ∑ u ∈ grp i, ∑ v ∈ grp j, C u v * B u v) := by
      linarith
    let offSet : Finset (Fin q × V × V) :=
      Finset.univ.filter fun p => p.1 ≠ i ∧ col p.2.1 = i ∧ col p.2.2 = p.1
    have hoff_sum : ∀ (g : V → V → ℝ),
        ∑ p ∈ offSet, g p.2.1 p.2.2 =
          ∑ j ∈ Finset.univ.erase i, ∑ u ∈ grp i, ∑ v ∈ grp j, g u v := fun g => by
      simp only [offSet, Finset.sum_filter, Fintype.sum_prod_type]
      rw [← Finset.sum_erase (s := Finset.univ) (a := i) (by simp)]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      simp [hji, grp, Finset.sum_filter]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hu : col u = i <;> simp [hu]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq offSet
      (fun p => C p.2.1 p.2.2) (fun p => B p.2.1 p.2.2)
    have hsumC_off : ∑ j ∈ Finset.univ.erase i, blockC i j = c i - d i := by
      have := Finset.add_sum_erase Finset.univ (fun j => blockC i j) (Finset.mem_univ i)
      rw [hd_eq_C i] at this
      linarith
    have hsumB_off : ∑ j ∈ Finset.univ.erase i, blockB i j = b i - d i := by
      have := Finset.add_sum_erase Finset.univ (fun j => blockB i j) (Finset.mem_univ i)
      linarith
    have hlhs : (∑ p ∈ offSet, C p.2.1 p.2.2 * B p.2.1 p.2.2) ^ 2 = (d i) ^ 2 := by
      rw [hoff_sum (fun u v => C u v * B u v), ← neg_sq, ← hdi_eq]
    rw [hlhs, hoff_sum (fun u v => (C u v) ^ 2), hoff_sum (fun u v => (B u v) ^ 2)] at hcs
    simpa only [blockC, blockB, hsumC_off, hsumB_off] using hcs
  -- Finish via standalone `ando_lin_scalar`
  change sP ≤ ((q : ℝ) - 1) * sN
  rw [← hsum_b, ← hsum_c]
  refine ando_lin_scalar b c d (fun i => hblockB_nn i i)
    (fun i => Finset.single_le_sum (fun j _ => hblockB_nn i j) (Finset.mem_univ i))
    (fun i => by rw [← hd_eq_C i]; exact Finset.single_le_sum (fun j _ => hblockC_nn i j) (Finset.mem_univ i))
    hb_le hclaim3 (by rw [hsum_b]; exact hsP_pos)

private lemma ando_lin_bounds (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (hcol : G.Colorable q) :
    sPlus G ≤ ((q : ℝ) - 1) * sMinus G ∧
    sMinus G ≤ ((q : ℝ) - 1) * sPlus G ∧
    (0 < sMinus G →
      1 + sPlus G / sMinus G ≤ (q : ℝ) ∧
      2 * (G.edgeFinset.card : ℝ) / (2 * (G.edgeFinset.card : ℝ) - sPlus G) ≤ (q : ℝ)) ∧
    (0 < sPlus G → 1 + sMinus G / sPlus G ≤ (q : ℝ)) := by
  obtain ⟨f⟩ := hcol
  have hdiag : ∀ u v : V, f u = f v → (G.adjMatrix ℝ) u v = 0 := by
    intro u v h
    have hna : ¬ G.Adj u v := fun hadj => f.valid hadj h
    simp [SimpleGraph.adjMatrix_apply, hna]
  let hA := G.isHermitian_adjMatrix ℝ
  let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  let ub := hT.eigenvectorBasis finrank_euclideanSpace
  have hspec : ∀ u v : V, (G.adjMatrix ℝ) u v = ∑ k, hA.eigenvalues₀ k * (ub k) u * (ub k) v := by
    intro u v
    let eu : EuclideanSpace ℝ V := EuclideanSpace.single u 1
    let evv : EuclideanSpace ℝ V := EuclideanSpace.single v 1
    have h1 : inner ℝ eu (Matrix.toEuclideanLin (G.adjMatrix ℝ) evv) = (G.adjMatrix ℝ) u v := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, eu, evv, Matrix.toEuclideanLin_apply, dotProduct, Matrix.mulVec,
        EuclideanSpace.single_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        mul_one, one_mul]
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have h2 : Matrix.toEuclideanLin (G.adjMatrix ℝ) evv =
        ∑ k, (hA.eigenvalues₀ k * inner ℝ (ub k) evv) • ub k := by
      conv_lhs => rw [← ub.sum_repr' evv]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul]
      have hev : Matrix.toEuclideanLin (G.adjMatrix ℝ) (ub k) = hA.eigenvalues₀ k • ub k := by
        simpa [ub, Matrix.IsHermitian.eigenvalues₀] using
          hT.apply_eigenvectorBasis finrank_euclideanSpace k
      rw [hev, smul_smul, mul_comm]
    rw [← h1, h2, inner_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [inner_smul_right]
    have hiu : inner ℝ eu (ub k) = (ub k) u := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, eu, dotProduct, EuclideanSpace.single_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hiv : inner ℝ (ub k) evv = (ub k) v := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, evv, dotProduct, EuclideanSpace.single_apply, ite_mul, one_mul,
        zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hiu, hiv]; ring
  have h1 : sPlus G ≤ ((q : ℝ) - 1) * sMinus G := by
    rw [sPlus_eq_sum_eigs, sMinus_eq_sum_eigs]
    exact ando_lin_core f (G.adjMatrix ℝ) hA.eigenvalues₀ ub hspec hdiag
  have h2 : sMinus G ≤ ((q : ℝ) - 1) * sPlus G := by
    have hdiag_neg : ∀ u v : V, f u = f v → (-(G.adjMatrix ℝ)) u v = 0 := by
      intro u v h; rw [Matrix.neg_apply, hdiag u v h, neg_zero]
    have hspec_neg : ∀ u v : V,
        (-(G.adjMatrix ℝ)) u v = ∑ k, (-hA.eigenvalues₀ k) * (ub k) u * (ub k) v := fun u v => by
      rw [Matrix.neg_apply, hspec u v, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    have hcore := ando_lin_core f (-(G.adjMatrix ℝ)) (fun k => -hA.eigenvalues₀ k) ub
      hspec_neg hdiag_neg
    have hsp_eq : (∑ k : Fin (Fintype.card V),
        if 0 < -hA.eigenvalues₀ k then (-hA.eigenvalues₀ k) ^ 2 else 0) = sMinus G := by
      rw [sMinus_eq_sum_eigs]
      exact Finset.sum_congr rfl fun k _ => by simp only [neg_pos, neg_sq]
    have hsn_eq : (∑ k : Fin (Fintype.card V),
        if -hA.eigenvalues₀ k < 0 then (-hA.eigenvalues₀ k) ^ 2 else 0) = sPlus G := by
      rw [sPlus_eq_sum_eigs]
      exact Finset.sum_congr rfl fun k _ => by simp only [neg_lt_zero, neg_sq]
    rw [hsp_eq, hsn_eq] at hcore
    exact hcore
  have hsum := (trace_identities G).1
  refine ⟨h1, h2, ?_, ?_⟩
  · intro hsN
    have hdiv : 1 + sPlus G / sMinus G ≤ (q : ℝ) := by
      have : sPlus G / sMinus G ≤ (q : ℝ) - 1 := (div_le_iff₀ hsN).mpr h1
      linarith
    have heq : 2 * (G.edgeFinset.card : ℝ) / (2 * (G.edgeFinset.card : ℝ) - sPlus G) =
        1 + sPlus G / sMinus G := by
      have hden : 2 * (G.edgeFinset.card : ℝ) - sPlus G = sMinus G := by linarith
      rw [hden, ← hsum]
      field_simp
      ring
    exact ⟨hdiv, heq ▸ hdiv⟩
  · intro hsP
    have : sMinus G / sPlus G ≤ (q : ℝ) - 1 := (div_le_iff₀ hsP).mpr h2
    linarith

/-! ### Section 4: Wu–Elphick (2017) Stanley bound on `√s⁺` -/

private lemma wu_elphick_stanley (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Real.sqrt (sPlus G) ≤ (Real.sqrt (8 * (G.edgeFinset.card : ℝ) + 1) - 1) / 2 := by
  let q := Nat.find (⟨Fintype.card V, G.colorable_of_fintype⟩ : ∃ k, G.Colorable k)
  have hcol : G.Colorable q := Nat.find_spec ⟨Fintype.card V, G.colorable_of_fintype⟩
  have hmin : ∀ k < q, ¬ G.Colorable k := fun k hk => Nat.find_min _ hk
  set m : ℝ := (G.edgeFinset.card : ℝ)
  have hm_nn : 0 ≤ m := by positivity
  have hsum : sPlus G + sMinus G = 2 * m := (trace_identities G).1
  by_cases hq1 : q ≤ 1
  · have hsp0 : sPlus G = 0 := by
      have h1 := (ando_lin_bounds V G q hcol).1
      have hqR : (q : ℝ) ≤ 1 := by exact_mod_cast hq1
      nlinarith [sPlus_nonneg G, sMinus_nonneg G]
    rw [hsp0, Real.sqrt_zero]
    have : 1 ≤ Real.sqrt (8 * m + 1) := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
    linarith
  have hq2 : 2 ≤ q := by omega
  -- Between any two distinct color classes there is an edge, so q*(q-1) ≤ 2|E|.
  have ⟨f⟩ := hcol
  have hpair_edge : ∀ i j : Fin q, i ≠ j → ∃ u v : V, f u = i ∧ f v = j ∧ G.Adj u v := by
    intro i j hij
    by_contra h
    push_neg at h
    -- Recolor class j to i, and compress Fin q \ {j} into Fin (q - 1).
    let g : V → Fin (q - 1) := fun v =>
      let c := if f v = j then i else f v
      if hc : c.1 < j.1 then ⟨c.1, by omega⟩ else ⟨c.1 - 1, by
        have hne : c ≠ j := by
          dsimp [c]; split_ifs with hfj
          · exact hij
          · exact hfj
        have : c.1 ≠ j.1 := fun hval => hne (Fin.ext hval)
        omega⟩
    have hvalid : ∀ {u v : V}, G.Adj u v → g u ≠ g v := by
      intro u v hadj heq
      let cu := if f u = j then i else f u
      let cv := if f v = j then i else f v
      have hcu_ne : cu ≠ j := by
        dsimp [cu]; split_ifs with hfu
        · exact hij
        · exact hfu
      have hcv_ne : cv ≠ j := by
        dsimp [cv]; split_ifs with hfv
        · exact hij
        · exact hfv
      have hcu_v : cu.1 ≠ j.1 := fun h => hcu_ne (Fin.ext h)
      have hcv_v : cv.1 ≠ j.1 := fun h => hcv_ne (Fin.ext h)
      have hc_eq : cu = cv := by
        have hval := congrArg Fin.val heq
        have hgu : (g u).1 = if cu.1 < j.1 then cu.1 else cu.1 - 1 := by
          dsimp only [g, cu]; split_ifs <;> rfl
        have hgv : (g v).1 = if cv.1 < j.1 then cv.1 else cv.1 - 1 := by
          dsimp only [g, cv]; split_ifs <;> rfl
        rw [hgu, hgv] at hval
        split_ifs at hval <;> exact Fin.ext (by omega)
      dsimp [cu, cv] at hc_eq
      split_ifs at hc_eq with hfu hfv hfv
      · exact f.valid hadj (hfu.trans hfv.symm)
      · exact h v u hc_eq.symm hfu hadj.symm
      · exact h u v hc_eq hfv hadj
      · exact f.valid hadj hc_eq
    exact hmin (q - 1) (by omega) ⟨⟨g, hvalid⟩⟩
  have hqq : q * (q - 1) ≤ 2 * G.edgeFinset.card := by
    let pairs := (Finset.univ : Finset (Fin q × Fin q)).filter fun p => p.1 ≠ p.2
    have hcard_pairs : pairs.card = q * (q - 1) := by
      have : pairs = Finset.univ.offDiag := by ext p; simp [pairs, Finset.mem_offDiag]
      rw [this, Finset.offDiag_card, Finset.card_fin]
      exact (Nat.mul_sub_left_distrib q q 1).symm ▸ by ring_nf
    let dirEdges := (Finset.univ : Finset (V × V)).filter fun e => G.Adj e.1 e.2
    have hcard_dir : dirEdges.card = 2 * G.edgeFinset.card := card_adj_pairs G
    let emb : Fin q × Fin q → V × V := fun p =>
      if h : p.1 ≠ p.2 then
        let u := (hpair_edge p.1 p.2 h).choose
        let v := (hpair_edge p.1 p.2 h).choose_spec.choose
        (u, v)
      else
        (Classical.choice (by
          obtain ⟨u, _, _, _, _⟩ := hpair_edge ⟨0, by omega⟩ ⟨1, by omega⟩ (by
            intro hc; simp [Fin.ext_iff] at hc)
          exact ⟨u⟩),
         Classical.choice (by
          obtain ⟨u, _, _, _, _⟩ := hpair_edge ⟨0, by omega⟩ ⟨1, by omega⟩ (by
            intro hc; simp [Fin.ext_iff] at hc)
          exact ⟨u⟩))
    have hmaps : ∀ p ∈ pairs, emb p ∈ dirEdges := by
      intro p hp
      have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
      dsimp only [emb]
      rw [dif_pos hne]
      simp only [dirEdges, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hpair_edge p.1 p.2 hne).choose_spec.choose_spec.2.2
    have hinj : Set.InjOn emb pairs := by
      intro p1 hp1 p2 hp2 heq
      have hne1 : p1.1 ≠ p1.2 := (Finset.mem_filter.mp hp1).2
      have hne2 : p2.1 ≠ p2.2 := (Finset.mem_filter.mp hp2).2
      dsimp only [emb] at heq
      rw [dif_pos hne1, dif_pos hne2, Prod.mk.injEq] at heq
      have hs1 := (hpair_edge p1.1 p1.2 hne1).choose_spec.choose_spec
      have hs2 := (hpair_edge p2.1 p2.2 hne2).choose_spec.choose_spec
      exact Prod.ext (by rw [← hs1.1, heq.1, hs2.1]) (by rw [← hs1.2.1, heq.2, hs2.2.1])
    rw [← hcard_pairs, ← hcard_dir]
    exact Finset.card_le_card_of_injOn emb hmaps hinj
  have hqqR : (q : ℝ) * ((q : ℝ) - 1) ≤ 2 * m := by
    have : ((q * (q - 1) : ℕ) : ℝ) ≤ ((2 * G.edgeFinset.card : ℕ) : ℝ) := by exact_mod_cast hqq
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one] at this
    simpa [m] using this
  have hal := (ando_lin_bounds V G q hcol).1
  set x : ℝ := (Real.sqrt (8 * m + 1) - 1) / 2
  have hx_nn : 0 ≤ x := by
    dsimp [x]
    have : 1 ≤ Real.sqrt (8 * m + 1) := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
    linarith
  have hx_id : x * (x + 1) = 2 * m := by
    dsimp [x]
    nlinarith only [Real.sq_sqrt (by linarith : 0 ≤ 8 * m + 1)]
  have hq_le_x1 : (q : ℝ) ≤ x + 1 := by
    nlinarith only [hqqR, hx_id, hx_nn]
  have hsp_le_x2 : sPlus G ≤ x ^ 2 := by
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have h1 : (q : ℝ) * sPlus G ≤ ((q : ℝ) - 1) * (2 * m) := by
      nlinarith only [hal, hsum, hq_pos]
    have h2 : ((q : ℝ) - 1) * (x + 1) ≤ (q : ℝ) * x := by linarith [hq_le_x1]
    have h3 : (q : ℝ) * sPlus G ≤ (q : ℝ) * x ^ 2 := by
      calc (q : ℝ) * sPlus G ≤ ((q : ℝ) - 1) * (2 * m) := h1
        _ = ((q : ℝ) - 1) * (x + 1) * x := by rw [← hx_id]; ring
        _ ≤ (q : ℝ) * x * x := mul_le_mul_of_nonneg_right h2 hx_nn
        _ = (q : ℝ) * x ^ 2 := by ring
    nlinarith only [h3, hq_pos]
  exact Real.sqrt_le_iff.mpr ⟨hx_nn, hsp_le_x2⟩

/-! ### Section 5: Weakly perfect graphs (§3.2) -/

private lemma weakly_perfect_bound (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hwp : G.Colorable G.cliqueNum) :
    (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - Real.sqrt (sPlus G)) ≤ G.cliqueNum := by
  set n : ℝ := (Fintype.card V : ℝ)
  set m : ℝ := (G.edgeFinset.card : ℝ)
  set ω : ℝ := (G.cliqueNum : ℝ)
  have hn_pos : 0 < n := by dsimp [n]; exact_mod_cast Fintype.card_pos
  have hsum : sPlus G + sMinus G = 2 * m := (trace_identities G).1
  by_cases he : G.edgeFinset.card = 0
  · have hm0 : m = 0 := by simp [m, he]
    have hsp0 : sPlus G = 0 := by linarith [sPlus_nonneg G, sMinus_nonneg G]
    rw [hsp0, Real.sqrt_zero, sub_zero, div_self hn_pos.ne']
    dsimp [ω]; exact_mod_cast cliqueNum_pos_of_nonempty G
  · have he_pos : 0 < G.edgeFinset.card := Nat.pos_of_ne_zero he
    have hm_pos : 0 < m := by dsimp [m]; exact_mod_cast he_pos
    have hω2 : (2 : ℝ) ≤ ω := by
      dsimp [ω]; exact_mod_cast two_le_cliqueNum_of_edge G (by convert he_pos)
    have hal := ando_lin_bounds V G G.cliqueNum hwp
    have hsN_pos : 0 < sMinus G := by
      have h1 := hal.1
      nlinarith only [h1, hsum, hm_pos, hω2, sMinus_nonneg G]
    have h2 : 2 * m / (2 * m - sPlus G) ≤ ω := (hal.2.2.1 hsN_pos).2
    have hμ_ge : 2 * m / n ≤ largestAdjEig G := avg_deg_le_largestAdjEig G
    have hμ_pos : 0 < largestAdjEig G := lt_of_lt_of_le (by positivity) hμ_ge
    have hμ_le_sp : largestAdjEig G ≤ Real.sqrt (sPlus G) :=
      Real.le_sqrt hμ_pos.le (sPlus_nonneg G) |>.mpr (largestAdjEig_sq_le_sPlus G hμ_pos.le)
    have h2m_le_n_sp : 2 * m ≤ n * Real.sqrt (sPlus G) := by
      linarith [(div_le_iff₀ hn_pos).mp (hμ_ge.trans hμ_le_sp)]
    have h2m_lt_n2 : 2 * m ≤ n * (n - 1) := by
      have hdeg : ∀ u : V, G.degree u ≤ Fintype.card V - 1 :=
        fun u => Nat.le_sub_one_of_lt (G.degree_lt_card_verts u)
      have hnat : 2 * G.edgeFinset.card ≤ Fintype.card V * (Fintype.card V - 1) := by
        rw [← G.sum_degrees_eq_twice_card_edges]
        calc ∑ u : V, G.degree u ≤ ∑ _u : V, (Fintype.card V - 1) :=
              Finset.sum_le_sum fun u _ => hdeg u
          _ = Fintype.card V * (Fintype.card V - 1) := by simp
      have : ((2 * G.edgeFinset.card : ℕ) : ℝ) ≤
          ((Fintype.card V * (Fintype.card V - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast [Nat.cast_sub (Fintype.card_pos : 1 ≤ Fintype.card V)] at this
      simpa [m, n] using this
    have hsp_lt_n : Real.sqrt (sPlus G) < n := by
      have hsp_lt_2m : sPlus G < 2 * m := by linarith
      have : sPlus G < n ^ 2 := by nlinarith only [hsp_lt_2m, h2m_lt_n2, hn_pos]
      nlinarith only [this, Real.sq_sqrt (sPlus_nonneg G), Real.sqrt_nonneg (sPlus G), hn_pos]
    have h1 : n / (n - Real.sqrt (sPlus G)) ≤ 2 * m / (2 * m - sPlus G) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      have hsq := Real.sq_sqrt (sPlus_nonneg G)
      nlinarith only [h2m_le_n_sp, Real.sqrt_nonneg (sPlus G), hsq, hsp_lt_n]
    exact h1.trans h2

/-! ### Section 6: Exact `charpoly.roots` from 3 orthogonal eigenspaces -/

private lemma charpoly_roots_of_three_orth_eigenspaces {V : Type} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (S₁ S₂ S₃ : Submodule ℝ (EuclideanSpace ℝ V)) (ev₁ ev₂ ev₃ : ℝ)
    (h12 : ∀ x ∈ S₁, ∀ y ∈ S₂, inner ℝ x y = 0)
    (h13 : ∀ x ∈ S₁, ∀ y ∈ S₃, inner ℝ x y = 0)
    (h23 : ∀ x ∈ S₂, ∀ y ∈ S₃, inner ℝ x y = 0)
    (he1 : ∀ x ∈ S₁, Matrix.toEuclideanLin A x = ev₁ • x)
    (he2 : ∀ x ∈ S₂, Matrix.toEuclideanLin A x = ev₂ • x)
    (he3 : ∀ x ∈ S₃, Matrix.toEuclideanLin A x = ev₃ • x)
    (hdim : Module.finrank ℝ S₁ + Module.finrank ℝ S₂ + Module.finrank ℝ S₃ = Fintype.card V) :
    A.charpoly.roots =
      Multiset.replicate (Module.finrank ℝ S₁) ev₁ +
      Multiset.replicate (Module.finrank ℝ S₂) ev₂ +
      Multiset.replicate (Module.finrank ℝ S₃) ev₃ := by
  let d₁ := Module.finrank ℝ S₁
  let d₂ := Module.finrank ℝ S₂
  let d₃ := Module.finrank ℝ S₃
  let b₁ := stdOrthonormalBasis ℝ S₁
  let b₂ := stdOrthonormalBasis ℝ S₂
  let b₃ := stdOrthonormalBasis ℝ S₃
  let ι := Fin d₁ ⊕ (Fin d₂ ⊕ Fin d₃)
  let fv : ι → EuclideanSpace ℝ V := fun i =>
    match i with
    | Sum.inl k => (b₁ k).1
    | Sum.inr (Sum.inl k) => (b₂ k).1
    | Sum.inr (Sum.inr k) => (b₃ k).1
  let μ : ι → ℝ := fun i =>
    match i with
    | Sum.inl _ => ev₁
    | Sum.inr (Sum.inl _) => ev₂
    | Sum.inr (Sum.inr _) => ev₃
  have hcard_ι : Fintype.card ι = Fintype.card V := by
    simp only [ι, Fintype.card_sum, Fintype.card_fin]
    omega
  have hnorm_fv : Orthonormal ℝ fv := by
    refine ⟨?_, ?_⟩
    · intro i
      cases i with
      | inl k => exact b₁.orthonormal.1 k
      | inr j => cases j with
        | inl k => exact b₂.orthonormal.1 k
        | inr k => exact b₃.orthonormal.1 k
    · intro i j hij
      cases i with
      | inl k => cases j with
        | inl l => exact b₁.orthonormal.2 (fun h => hij (by rw [h]))
        | inr r => cases r with
          | inl l => exact h12 _ (b₁ k).2 _ (b₂ l).2
          | inr l => exact h13 _ (b₁ k).2 _ (b₃ l).2
      | inr r => cases r with
        | inl k => cases j with
          | inl l => rw [real_inner_comm]; exact h12 _ (b₁ l).2 _ (b₂ k).2
          | inr s => cases s with
            | inl l => exact b₂.orthonormal.2 (fun h => hij (by rw [h]))
            | inr l => exact h23 _ (b₂ k).2 _ (b₃ l).2
        | inr k => cases j with
          | inl l => rw [real_inner_comm]; exact h13 _ (b₁ l).2 _ (b₃ k).2
          | inr s => cases s with
            | inl l => rw [real_inner_comm]; exact h23 _ (b₂ l).2 _ (b₃ k).2
            | inr l => exact b₃.orthonormal.2 (fun h => hij (by rw [h]))
  have hli : LinearIndependent ℝ fv := hnorm_fv.linearIndependent
  have hfin_eq : Fintype.card ι = Module.finrank ℝ (EuclideanSpace ℝ V) := by
    rw [hcard_ι, finrank_euclideanSpace]
  by_cases hV : IsEmpty V
  · have h0 : Fintype.card V = 0 := Fintype.card_eq_zero
    have hd1 : d₁ = 0 := by omega
    have hd2 : d₂ = 0 := by omega
    have hd3 : d₃ = 0 := by omega
    simp only [Matrix.charpoly, Matrix.det_isEmpty, Polynomial.roots_one,
      show Module.finrank ℝ S₁ = 0 from hd1, show Module.finrank ℝ S₂ = 0 from hd2,
      show Module.finrank ℝ S₃ = 0 from hd3, Multiset.replicate_zero, add_zero, zero_add,
      Multiset.empty_eq_zero]
  haveI : Nonempty V := not_isEmpty_iff.mp hV
  haveI : Nonempty ι := Fintype.card_pos_iff.mp (by rw [hcard_ι]; exact Fintype.card_pos)
  let B : Module.Basis ι ℝ (EuclideanSpace ℝ V) := basisOfLinearIndependentOfCardEqFinrank hli hfin_eq
  have hBeq : ∀ i, B i = fv i := fun i => by simp [B]
  have heig : ∀ i, Matrix.toEuclideanLin A (B i) = μ i • B i := by
    intro i; rw [hBeq]
    cases i with
    | inl k => exact he1 _ (b₁ k).2
    | inr r => cases r with
      | inl k => exact he2 _ (b₂ k).2
      | inr k => exact he3 _ (b₃ k).2
  let e : ι ≃ V := Fintype.equivOfCardEq hcard_ι
  let Bv : Module.Basis V ℝ (V → ℝ) := (B.map (EuclideanSpace.equiv V ℝ)).reindex e
  have hmat : LinearMap.toMatrix Bv Bv (Matrix.toLin' A) = Matrix.diagonal (μ ∘ e.symm) := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    have heigv : Matrix.toLin' A (Bv j) = μ (e.symm j) • Bv j := by
      have h1 : Bv j = (B (e.symm j)).ofLp := by
        simp [Bv, Module.Basis.map_apply, Module.Basis.reindex_apply]; rfl
      rw [h1]
      exact congrArg WithLp.ofLp (heig (e.symm j))
    rw [heigv, map_smul, Finsupp.smul_apply, smul_eq_mul, Bv.repr_self,
      Finsupp.single_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  have hcp : A.charpoly = (Matrix.diagonal (μ ∘ e.symm)).charpoly := by
    rw [← hmat, LinearMap.charpoly_toMatrix, Matrix.charpoly_toLin']
  rw [hcp, Matrix.charpoly_diagonal, Polynomial.roots_prod]
  · simp only [Polynomial.roots_X_sub_C]
    rw [Multiset.bind_singleton, ← Multiset.map_map,
      show Multiset.map (⇑e.symm) Finset.univ.val = Finset.univ.val from by
        change Multiset.map (⇑e.symm.toEmbedding) Finset.univ.val = Finset.univ.val
        rw [← Finset.map_val, Finset.map_univ_equiv],
      ← Multiset.sum_map_singleton (Multiset.map μ (Finset.univ : Finset ι).val),
      Multiset.map_map, ← Finset.sum_eq_multiset_sum]
    simp only [ι, Fintype.sum_sum_type, μ, d₁, d₂, d₃]
    simp [← add_assoc, Multiset.nsmul_singleton]
  · exact Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero ((μ ∘ e.symm) i)

private lemma filter_replicate_pos (n : ℕ) (x : ℝ) :
    (Multiset.replicate n x).filter (fun r => 0 < r) =
      if 0 < x then Multiset.replicate n x else 0 := by
  split_ifs with h
  · exact Multiset.filter_eq_self.mpr fun y hy => (Multiset.eq_of_mem_replicate hy) ▸ h
  · exact Multiset.filter_eq_nil.mpr fun y hy => (Multiset.eq_of_mem_replicate hy) ▸ h

/-! ### Section 7: Complete regular multipartite graphs `K(r, t)` -/

private lemma complete_reg_multipartite_props (r t : ℕ) (hr : 1 ≤ r) (ht : 1 ≤ t) :
    sPlus (completeRegMultipartite r t) = (((r - 1) * t : ℕ) : ℝ) ^ 2 ∧
    (completeRegMultipartite r t).cliqueNum = r ∧
    (Fintype.card (Fin r × Fin t) : ℝ) /
      ((Fintype.card (Fin r × Fin t) : ℝ) - Real.sqrt (sPlus (completeRegMultipartite r t))) =
      (r : ℝ) := by
  let G := completeRegMultipartite r t
  let V := Fin r × Fin t
  -- Clique number = r
  have hω : G.cliqueNum = r := by
    apply le_antisymm
    · obtain ⟨C, hC⟩ := G.exists_isNClique_cliqueNum
      have hinj : Set.InjOn Prod.fst (C : Set V) := by
        intro u hu v hv hfst
        by_contra hne
        exact hC.isClique hu hv hne hfst
      calc G.cliqueNum = C.card := hC.card_eq.symm
        _ = (C.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_le_univ _
        _ = r := Finset.card_fin r
    · let C : Finset V := Finset.univ.image fun i : Fin r => (i, ⟨0, by omega⟩)
      have hC : G.IsNClique r C := by
        refine ⟨?_, ?_⟩
        · intro u hu v hv huv
          simp only [C, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hu hv
          rcases hu with ⟨i, rfl⟩
          rcases hv with ⟨j, rfl⟩
          exact fun hij => huv (Prod.ext hij rfl)
        · rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1), Finset.card_fin]
      have hle := hC.isClique.card_le_cliqueNum
      rw [hC.card_eq] at hle
      exact hle
  -- Exact spectrum via 3 orthogonal eigenspaces
  let ones : EuclideanSpace ℝ V := WithLp.toLp 2 (fun _ : V => (1 : ℝ))
  let S₁ : Submodule ℝ (EuclideanSpace ℝ V) := Submodule.span ℝ {ones}
  let S₂ : Submodule ℝ (EuclideanSpace ℝ V) :=
    { carrier := {x | (∀ i j j', x (i, j) = x (i, j')) ∧ ∑ i : Fin r, x (i, ⟨0, by omega⟩) = 0}
      add_mem' := fun hx hy => ⟨fun i j j' => by simp [hx.1 i j j', hy.1 i j j'],
        by simp [Finset.sum_add_distrib, hx.2, hy.2]⟩
      zero_mem' := ⟨fun _ _ _ => rfl, by simp⟩
      smul_mem' := fun c _ hx => ⟨fun i j j' => by simp [hx.1 i j j'],
        by simp [← Finset.mul_sum, hx.2]⟩ }
  let S₃ : Submodule ℝ (EuclideanSpace ℝ V) :=
    { carrier := {x | ∀ i : Fin r, ∑ j : Fin t, x (i, j) = 0}
      add_mem' := fun hx hy i => by simp [Finset.sum_add_distrib, hx i, hy i]
      zero_mem' := fun _ => by simp
      smul_mem' := fun c _ hx i => by simp [← Finset.mul_sum, hx i] }
  have hinner_ones : ∀ y : EuclideanSpace ℝ V, inner ℝ ones y = ∑ p : V, y p := fun y => by
    simp [ones, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  have h12 : ∀ x ∈ S₁, ∀ y ∈ S₂, inner ℝ x y = 0 := by
    intro x hx y hy
    rw [Submodule.mem_span_singleton] at hx
    rcases hx with ⟨c, rfl⟩
    rw [inner_smul_left, RCLike.conj_to_real, hinner_ones, Fintype.sum_prod_type]
    have : ∑ i : Fin r, ∑ j : Fin t, y (i, j) = (t : ℝ) * ∑ i : Fin r, y (i, ⟨0, by omega⟩) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_congr rfl fun j _ => hy.1 i j ⟨0, by omega⟩, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul]
    rw [this, hy.2, mul_zero, mul_zero]
  have h13 : ∀ x ∈ S₁, ∀ y ∈ S₃, inner ℝ x y = 0 := by
    intro x hx y hy
    rw [Submodule.mem_span_singleton] at hx
    rcases hx with ⟨c, rfl⟩
    rw [inner_smul_left, RCLike.conj_to_real, hinner_ones, Fintype.sum_prod_type,
      Finset.sum_congr rfl fun i _ => hy i, Finset.sum_const_zero, mul_zero]
  have h23 : ∀ x ∈ S₂, ∀ y ∈ S₃, inner ℝ x y = 0 := by
    intro x hx y hy
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct]
    change ∑ p : V, y p * x p = 0
    rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun i _ => ?_
    calc ∑ j : Fin t, y (i, j) * x (i, j)
        = ∑ j : Fin t, y (i, j) * x (i, ⟨0, by omega⟩) :=
          Finset.sum_congr rfl fun j _ => by rw [hx.1 i j ⟨0, by omega⟩]
      _ = (∑ j : Fin t, y (i, j)) * x (i, ⟨0, by omega⟩) := (Finset.sum_mul ..).symm
      _ = 0 := by rw [hy i, zero_mul]
  have hAx : ∀ x : EuclideanSpace ℝ V, ∀ i j,
      (Matrix.toEuclideanLin (G.adjMatrix ℝ) x) (i, j) =
        ∑ i' ∈ Finset.univ.erase i, ∑ j' : Fin t, x (i', j') := by
    intro x i j
    simp only [Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct]
    rw [Fintype.sum_prod_type]
    have h1 : ∀ i' : Fin r,
        (∑ j' : Fin t, G.adjMatrix ℝ (i, j) (i', j') * x (i', j')) =
        if i' ≠ i then ∑ j' : Fin t, x (i', j') else 0 := fun i' => by
      by_cases h : i' = i
      · subst h; simp [SimpleGraph.adjMatrix_apply, G, completeRegMultipartite]
      · simp [SimpleGraph.adjMatrix_apply, G, completeRegMultipartite, h, Ne.symm h]
    calc ∑ i' : Fin r, ∑ j' : Fin t, G.adjMatrix ℝ (i, j) (i', j') * x (i', j')
        = ∑ i' : Fin r, if i' ≠ i then ∑ j' : Fin t, x (i', j') else 0 :=
          Finset.sum_congr rfl fun i' _ => h1 i'
      _ = ∑ i' ∈ Finset.univ.filter (fun i' : Fin r => i' ≠ i), ∑ j' : Fin t, x (i', j') :=
          (Finset.sum_filter _ _).symm
      _ = ∑ i' ∈ Finset.univ.erase i, ∑ j' : Fin t, x (i', j') := by
          congr 1; ext i'; simp
  have he1 : ∀ x ∈ S₁, Matrix.toEuclideanLin (G.adjMatrix ℝ) x = (((r - 1) * t : ℕ) : ℝ) • x := by
    intro x hx
    rw [Submodule.mem_span_singleton] at hx
    rcases hx with ⟨c, rfl⟩
    rw [map_smul, smul_comm]; congr 1
    ext ⟨i, j⟩
    rw [hAx]
    simp [ones, Finset.card_erase_of_mem (Finset.mem_univ i)]
  have he2 : ∀ x ∈ S₂, Matrix.toEuclideanLin (G.adjMatrix ℝ) x = (-(t : ℝ)) • x := by
    intro x hx
    ext ⟨i, j⟩
    rw [hAx, PiLp.smul_apply, smul_eq_mul]
    have : ∑ i' ∈ Finset.univ.erase i, ∑ j' : Fin t, x (i', j') =
        (t : ℝ) * ∑ i' ∈ Finset.univ.erase i, x (i', ⟨0, by omega⟩) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i' _ => ?_
      rw [Finset.sum_congr rfl fun j' _ => hx.1 i' j' ⟨0, by omega⟩, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul]
    rw [this]
    have hs := Finset.add_sum_erase Finset.univ (fun i' => x (i', ⟨0, by omega⟩)) (Finset.mem_univ i)
    rw [hx.2] at hs
    have : ∑ i' ∈ Finset.univ.erase i, x (i', ⟨0, by omega⟩) = -x (i, ⟨0, by omega⟩) := by linarith
    rw [this, ← hx.1 i j ⟨0, by omega⟩]
    ring
  have he3 : ∀ x ∈ S₃, Matrix.toEuclideanLin (G.adjMatrix ℝ) x = (0 : ℝ) • x := by
    intro x hx
    ext ⟨i, j⟩
    rw [hAx, zero_smul]
    exact Finset.sum_eq_zero fun i' _ => hx i'
  have hones_ne : ones ≠ 0 := by
    intro h
    have := congrArg (fun v : EuclideanSpace ℝ V => v (⟨0, by omega⟩, ⟨0, by omega⟩)) h
    simp [ones] at this
  have hdim1 : Module.finrank ℝ S₁ = 1 := finrank_span_singleton hones_ne
  let L1 : (Fin r → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun a => ∑ i : Fin r, a i
      map_add' := fun a b => by simp [Finset.sum_add_distrib]
      map_smul' := fun c a => by simp [← Finset.mul_sum] }
  let e2 : LinearMap.ker L1 ≃ₗ[ℝ] S₂ :=
    { toFun := fun a => ⟨WithLp.toLp 2 (fun p : V => a.1 p.1), ⟨fun _ _ _ => rfl, a.2⟩⟩
      invFun := fun x => ⟨fun i => x.1 (i, ⟨0, by omega⟩), x.2.2⟩
      left_inv := fun _ => by ext i; rfl
      right_inv := fun x => by ext ⟨i, j⟩; exact (x.2.1 i j ⟨0, by omega⟩).symm
      map_add' := fun _ _ => by ext ⟨i, j⟩; rfl
      map_smul' := fun _ _ => by ext ⟨i, j⟩; rfl }
  have hdim2 : Module.finrank ℝ S₂ = r - 1 := by
    rw [← LinearEquiv.finrank_eq e2]
    have hrn := LinearMap.finrank_range_add_finrank_ker L1
    have hsurj : LinearMap.range L1 = ⊤ := by
      refine eq_top_iff.mpr fun c _ => ?_
      refine ⟨Pi.single ⟨0, by omega⟩ c, ?_⟩
      simp [L1]
    rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrn
    omega
  let L3 : EuclideanSpace ℝ V →ₗ[ℝ] (Fin r → ℝ) :=
    { toFun := fun x i => ∑ j : Fin t, x (i, j)
      map_add' := fun x y => by ext i; simp [Finset.sum_add_distrib]
      map_smul' := fun c x => by ext i; simp [← Finset.mul_sum] }
  have hker3 : LinearMap.ker L3 = S₃ := by
    ext x; simp [L3, S₃, funext_iff]
  have hrt : r * (t - 1) + r = r * t := by
    rw [Nat.mul_sub_left_distrib, mul_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right r ht)]
  have hdim3 : Module.finrank ℝ S₃ = r * (t - 1) := by
    rw [← hker3]
    have hrn := LinearMap.finrank_range_add_finrank_ker L3
    have hsurj : LinearMap.range L3 = ⊤ := by
      refine eq_top_iff.mpr fun a _ => ?_
      refine ⟨WithLp.toLp 2 (fun p : V => if p.2 = ⟨0, by omega⟩ then a p.1 else 0), ?_⟩
      ext i; simp [L3]
    rw [hsurj, finrank_top, Module.finrank_fin_fun, finrank_euclideanSpace, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin] at hrn
    omega
  have hdim_sum : Module.finrank ℝ S₁ + Module.finrank ℝ S₂ + Module.finrank ℝ S₃ =
      Fintype.card V := by
    rw [hdim1, hdim2, hdim3, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    omega
  have hroots := charpoly_roots_of_three_orth_eigenspaces S₁ S₂ S₃
    (((r - 1) * t : ℕ) : ℝ) (-(t : ℝ)) 0 h12 h13 h23 he1 he2 he3 hdim_sum
  have hsp : sPlus G = (((r - 1) * t : ℕ) : ℝ) ^ 2 := by
    unfold sPlus
    rw [hroots, hdim1, hdim2, hdim3]
    have hnt : ¬ (0 : ℝ) < -(t : ℝ) := by
      have : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
      linarith
    simp only [Multiset.filter_add, filter_replicate_pos, hnt, lt_self_iff_false,
      ↓reduceIte, Multiset.map_add, Multiset.map_zero, Multiset.sum_add, Multiset.sum_zero,
      add_zero]
    by_cases hr1 : r = 1
    · subst hr1; simp
    · have hpos : (0 : ℝ) < (((r - 1) * t : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_pos (by omega) (by omega)
      simp only [filter_replicate_pos, hpos, ↓reduceIte, Multiset.map_replicate,
        Multiset.sum_replicate, nsmul_eq_mul, Nat.cast_one, one_mul]
  have hratio : (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - Real.sqrt (sPlus G)) = (r : ℝ) := by
    rw [hsp, Real.sqrt_sq (by positivity), Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hr, Nat.cast_one]
    field_simp
    ring
  exact ⟨hsp, hω, hratio⟩

/-! ### Section 8: Kneser graphs `KG_{p, 2}` (`p ≥ 4`) -/

private lemma kneser2_props (p : ℕ) (hp : 4 ≤ p) :
    Fintype.card {s : Finset (Fin p) // s.card = 2} = p.choose 2 ∧
    (kneser2 p).cliqueNum = p / 2 ∧
    sPlus (kneser2 p) = (((p - 2).choose 2 : ℕ) : ℝ) ^ 2 + ((p.choose 2 - p : ℕ) : ℝ) ∧
    (Fintype.card {s : Finset (Fin p) // s.card = 2} : ℝ) /
      ((Fintype.card {s : Finset (Fin p) // s.card = 2} : ℝ) - Real.sqrt (sPlus (kneser2 p))) ≤
      ((p : ℝ) - 1) / 2 ∧
    (Fintype.card {s : Finset (Fin p) // s.card = 2} : ℝ) /
      ((Fintype.card {s : Finset (Fin p) // s.card = 2} : ℝ) - Real.sqrt (sPlus (kneser2 p))) ≤
      ((kneser2 p).cliqueNum : ℝ) := by
  let V := {s : Finset (Fin p) // s.card = 2}
  let G := kneser2 p
  have hcardV : Fintype.card V = p.choose 2 := by
    simpa [V, Fintype.card_fin] using Fintype.card_finset_len (Fin p) 2
  have hω : G.cliqueNum = p / 2 := by
    apply le_antisymm
    · obtain ⟨C, hC⟩ := G.exists_isNClique_cliqueNum
      have hpw : (C : Set V).PairwiseDisjoint (fun s => s.1) := by
        intro s hs t ht hst
        exact hC.isClique hs ht hst
      have hcard_u : (C.biUnion fun s => s.1).card = 2 * C.card := by
        rw [Finset.card_biUnion hpw]
        simp [fun s : V => s.2, mul_comm]
      have hle_p : 2 * C.card ≤ p := by
        calc 2 * C.card = (C.biUnion fun s => s.1).card := hcard_u.symm
          _ ≤ (Finset.univ : Finset (Fin p)).card := Finset.card_le_univ _
          _ = p := Finset.card_fin p
      rw [← hC.card_eq]; omega
    · let mkPair : Fin (p / 2) → V := fun k =>
        ⟨{⟨2 * k.1, by omega⟩, ⟨2 * k.1 + 1, by omega⟩},
          Finset.card_pair (by intro h; simp [Fin.ext_iff] at h)⟩
      let C : Finset V := Finset.univ.image mkPair
      have hinj : Function.Injective mkPair := by
        intro a b hab
        have hmem : (⟨2 * a.1, by omega⟩ : Fin p) ∈ (mkPair b).1 := by
          rw [← hab]; simp [mkPair]
        simp only [mkPair, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hmem
        exact Fin.ext (by omega)
      have hC : G.IsNClique (p / 2) C := by
        refine ⟨?_, by rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]⟩
        intro s hs t ht hst
        simp only [C, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hs ht
        rcases hs with ⟨a, rfl⟩
        rcases ht with ⟨b, rfl⟩
        have hab : a.1 ≠ b.1 := fun h => hst (by rw [Fin.ext h])
        show Disjoint (mkPair a).1 (mkPair b).1
        rw [Finset.disjoint_left]
        intro x hxa hxb
        simp only [mkPair, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hxa hxb
        omega
      exact hC.card_eq ▸ hC.isClique.card_le_cliqueNum
  -- Incidence map Nᵀ : (Fin p → ℝ) → EuclideanSpace ℝ V, (Nᵀ x) s = ∑ i ∈ s.1, x i
  let Nt : (Fin p → ℝ) →ₗ[ℝ] EuclideanSpace ℝ V :=
    { toFun := fun x => WithLp.toLp 2 (fun s : V => ∑ i ∈ s.1, x i)
      map_add' := fun x y => by ext s; simp [Finset.sum_add_distrib]
      map_smul' := fun c x => by ext s; simp [← Finset.mul_sum] }
  have hNt_inj : Function.Injective Nt := by
    intro x y hxy
    have hsum_eq : ∀ a b : Fin p, a ≠ b → x a + x b = y a + y b := by
      intro a b hab
      let s : V := ⟨{a, b}, Finset.card_pair hab⟩
      have := congrArg (fun v : EuclideanSpace ℝ V => v s) hxy
      simpa [Nt, s, Finset.sum_pair hab] using this
    ext a
    obtain ⟨b, hba⟩ : ∃ b : Fin p, b ≠ a := by
      by_cases ha : a.1 = 0
      · exact ⟨⟨1, by omega⟩, by intro h; simp [Fin.ext_iff] at h; omega⟩
      · exact ⟨⟨0, by omega⟩, by intro h; simp [Fin.ext_iff] at h; omega⟩
    obtain ⟨c, hca, hcb⟩ : ∃ c : Fin p, c ≠ a ∧ c ≠ b := by
      let rem := (Finset.univ.erase a).erase b
      have hcard : 0 < rem.card := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hba, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
        omega
      obtain ⟨c, hc⟩ := Finset.card_pos.mp hcard
      exact ⟨c, Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc), Finset.ne_of_mem_erase hc⟩
    have h1 := hsum_eq a b hba.symm
    have h2 := hsum_eq a c hca.symm
    have h3 := hsum_eq b c hcb.symm
    linarith
  let ones : EuclideanSpace ℝ V := WithLp.toLp 2 (fun _ : V => (1 : ℝ))
  let S₁ : Submodule ℝ (EuclideanSpace ℝ V) := Submodule.span ℝ {ones}
  let Z : Submodule ℝ (Fin p → ℝ) :=
    { carrier := {x | ∑ i : Fin p, x i = 0}
      add_mem' := fun {x y} hx hy => by
        change ∑ i, (x i + y i) = 0
        rw [Finset.sum_add_distrib, show ∑ i, x i = 0 from hx, show ∑ i, y i = 0 from hy, add_zero]
      zero_mem' := by simp
      smul_mem' := fun c {x} hx => by
        change ∑ i, c * x i = 0
        rw [← Finset.mul_sum, show ∑ i, x i = 0 from hx, mul_zero] }
  let S₂ : Submodule ℝ (EuclideanSpace ℝ V) := Z.map Nt
  let S₃ : Submodule ℝ (EuclideanSpace ℝ V) :=
    { carrier := {y | ∀ i : Fin p, ∑ s ∈ Finset.univ.filter (fun s : V => i ∈ s.1), y s = 0}
      add_mem' := fun {x y} hx hy i => by
        change ∑ s ∈ Finset.univ.filter (fun s : V => i ∈ s.1), (x s + y s) = 0
        rw [Finset.sum_add_distrib, hx i, hy i, add_zero]
      zero_mem' := fun _ => by simp
      smul_mem' := fun c {x} hx i => by
        change ∑ s ∈ Finset.univ.filter (fun s : V => i ∈ s.1), c * x s = 0
        rw [← Finset.mul_sum, hx i, mul_zero] }
  have hsum_mem_count : ∀ i : Fin p,
      (Finset.univ.filter fun s : V => i ∈ s.1).card = p - 1 := fun i => by
    let rem := (Finset.univ : Finset (Fin p)).erase i
    refine (Finset.card_bij (fun (j : Fin p) (hj : j ∈ rem) =>
        (⟨{i, j}, Finset.card_pair (Finset.ne_of_mem_erase hj).symm⟩ : V)) ?_ ?_ ?_).symm.trans
      (by simp [rem])
    · intro j hj; simp [Finset.mem_filter]
    · intro j1 hj1 j2 hj2 heq
      have hne1 : i ≠ j1 := (Finset.ne_of_mem_erase hj1).symm
      have hmem : j1 ∈ ({i, j2} : Finset (Fin p)) := by
        have hval : ({i, j1} : Finset (Fin p)) = {i, j2} := congrArg Subtype.val heq
        rw [← hval]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      exact hmem.resolve_left hne1.symm
    · intro s hs
      have his : i ∈ s.1 := (Finset.mem_filter.mp hs).2
      have hcard1 : (s.1.erase i).card = 1 := by
        rw [Finset.card_erase_of_mem his, s.2]
      obtain ⟨j, hj_eq⟩ := Finset.card_eq_one.mp hcard1
      have hj_mem : j ∈ s.1.erase i := hj_eq ▸ Finset.mem_singleton_self j
      refine ⟨j, Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hj_mem, Finset.mem_univ _⟩, ?_⟩
      apply Subtype.ext
      ext x
      have : x ∈ s.1 ↔ x = i ∨ x ∈ s.1.erase i := by
        constructor
        · intro hx; by_cases h : x = i; exact Or.inl h; exact Or.inr (Finset.mem_erase.mpr ⟨h, hx⟩)
        · rintro (rfl | hx); exact his; exact Finset.mem_of_mem_erase hx
      rw [this, hj_eq]; simp
  have hsum_disj_count : ∀ s : V,
      (Finset.univ.filter fun t : V => Disjoint s.1 t.1).card = (p - 2).choose 2 := fun s => by
    let rem := (Finset.univ : Finset (Fin p)) \ s.1
    have hcard_rem : rem.card = p - 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin, s.2]
    rw [← hcard_rem, ← Finset.card_powersetCard 2 rem]
    refine Finset.card_bij (fun t _ => t.1) (fun t ht => ?_) (fun _ _ _ _ h => Subtype.ext h) ?_
    · exact Finset.mem_powersetCard.mpr ⟨fun x hx => Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ x, Finset.disjoint_right.mp (Finset.mem_filter.mp ht).2 hx⟩, t.2⟩
    · intro u hu
      obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hu
      exact ⟨⟨u, hcard⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.disjoint_right.mpr fun x hx => (Finset.mem_sdiff.mp (hsub hx)).2⟩, rfl⟩
  have hsum_disj_mem : ∀ (s : V) (i : Fin p), i ∉ s.1 →
      (Finset.univ.filter fun t : V => Disjoint s.1 t.1 ∧ i ∈ t.1).card = p - 3 := fun s i hi => by
    let rem := ((Finset.univ : Finset (Fin p)) \ s.1).erase i
    have hi_rem : i ∈ (Finset.univ : Finset (Fin p)) \ s.1 :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩
    have hcard_rem : rem.card = p - 3 := by
      rw [Finset.card_erase_of_mem hi_rem, Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_fin, s.2]
      omega
    rw [← hcard_rem]
    refine (Finset.card_bij (fun (j : Fin p) (hj : j ∈ rem) =>
        (⟨{i, j}, Finset.card_pair (Finset.ne_of_mem_erase hj).symm⟩ : V)) ?_ ?_ ?_).symm
    · intro j hj
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      have hjs : j ∉ s.1 := (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hj)).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, by simp⟩
      rw [Finset.disjoint_right]
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · intro j1 hj1 j2 hj2 heq
      have hne1 : i ≠ j1 := (Finset.ne_of_mem_erase hj1).symm
      have hmem : j1 ∈ ({i, j2} : Finset (Fin p)) := by
        have hval : ({i, j1} : Finset (Fin p)) = {i, j2} := congrArg Subtype.val heq
        rw [← hval]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      exact hmem.resolve_left hne1.symm
    · intro t ht
      obtain ⟨hdisj, hit⟩ := (Finset.mem_filter.mp ht).2
      have hcard1 : (t.1.erase i).card = 1 := by
        rw [Finset.card_erase_of_mem hit, t.2]
      obtain ⟨j, hj_eq⟩ := Finset.card_eq_one.mp hcard1
      have hj_mem : j ∈ t.1.erase i := hj_eq ▸ Finset.mem_singleton_self j
      have hji : j ≠ i := Finset.ne_of_mem_erase hj_mem
      have hjt : j ∈ t.1 := Finset.mem_of_mem_erase hj_mem
      have hjs : j ∉ s.1 := Finset.disjoint_right.mp hdisj hjt
      refine ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hjs⟩⟩, ?_⟩
      apply Subtype.ext; ext x
      have : x ∈ t.1 ↔ x = i ∨ x ∈ t.1.erase i := by
        constructor
        · intro hx; by_cases h : x = i; exact Or.inl h; exact Or.inr (Finset.mem_erase.mpr ⟨h, hx⟩)
        · rintro (rfl | hx); exact hit; exact Finset.mem_of_mem_erase hx
      rw [this, hj_eq]; simp
  have hinner_Nt : ∀ (x : Fin p → ℝ) (y : EuclideanSpace ℝ V),
      inner ℝ (Nt x) y =
        ∑ i : Fin p, x i * (∑ s ∈ Finset.univ.filter (fun s : V => i ∈ s.1), y s) := by
    intro x y
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, Nt, LinearMap.coe_mk, AddHom.coe_mk, dotProduct, Finset.mul_sum,
      Finset.sum_mul]
    calc ∑ s : V, ∑ i ∈ s.1, y s * x i
        = ∑ s : V, ∑ i : Fin p, if i ∈ s.1 then y s * x i else 0 :=
          Finset.sum_congr rfl fun s _ => by rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
            Finset.univ_inter]
      _ = ∑ i : Fin p, ∑ s : V, if i ∈ s.1 then y s * x i else 0 := Finset.sum_comm
      _ = ∑ i : Fin p, ∑ s ∈ Finset.univ.filter (fun s : V => i ∈ s.1), x i * y s :=
          Finset.sum_congr rfl fun i _ => by
            rw [Finset.sum_filter]
            exact Finset.sum_congr rfl fun s _ => by split_ifs <;> ring
  have h12 : ∀ x ∈ S₁, ∀ y ∈ S₂, inner ℝ x y = 0 := by
    intro x hx y hy
    rw [Submodule.mem_span_singleton] at hx
    rcases hx with ⟨c, rfl⟩
    rcases hy with ⟨z, hz, rfl⟩
    rw [inner_smul_left, real_inner_comm, hinner_Nt]
    simp only [RCLike.conj_to_real, ones, Finset.sum_const, nsmul_eq_mul, mul_one]
    have : ∑ i : Fin p, z i * ((Finset.univ.filter fun s : V => i ∈ s.1).card : ℝ) =
        ((p - 1 : ℕ) : ℝ) * ∑ i : Fin p, z i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [hsum_mem_count i]; ring
    have hz' : ∑ i : Fin p, z i = 0 := hz
    rw [this, hz', mul_zero, mul_zero]
  have h13 : ∀ x ∈ S₁, ∀ y ∈ S₃, inner ℝ x y = 0 := by
    intro x hx y hy
    rw [Submodule.mem_span_singleton] at hx
    rcases hx with ⟨c, rfl⟩
    have hones_eq : ones = ((1 / 2 : ℝ) • Nt (fun _ : Fin p => (1 : ℝ))) := by
      ext s; simp [ones, Nt, s.2]
    rw [inner_smul_left, hones_eq, inner_smul_left, hinner_Nt]
    have hy' : ∀ i : Fin p, ∑ s ∈ Finset.univ.filter (fun s : V => i ∈ s.1), y s = 0 := hy
    simp [hy']
  have h23 : ∀ x ∈ S₂, ∀ y ∈ S₃, inner ℝ x y = 0 := by
    intro x hx y hy
    rcases hx with ⟨z, _, rfl⟩
    rw [hinner_Nt]
    have hy' : ∀ i : Fin p, ∑ s ∈ Finset.univ.filter (fun s : V => i ∈ s.1), y s = 0 := hy
    simp [hy']
  have hAx : ∀ (y : EuclideanSpace ℝ V) (s : V),
      (Matrix.toEuclideanLin (G.adjMatrix ℝ) y) s =
        ∑ t ∈ Finset.univ.filter (fun t : V => Disjoint s.1 t.1), y t := by
    intro y s
    simp only [Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct, Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [SimpleGraph.adjMatrix_apply]
    by_cases hd : Disjoint s.1 t.1
    · have hd' : G.Adj s t := hd
      rw [if_pos hd', if_pos hd, one_mul]
    · have hd' : ¬ G.Adj s t := hd
      rw [if_neg hd', if_neg hd, zero_mul]
  have he1 : ∀ x ∈ S₁,
      Matrix.toEuclideanLin (G.adjMatrix ℝ) x = (((p - 2).choose 2 : ℕ) : ℝ) • x := by
    intro x hx
    rw [Submodule.mem_span_singleton] at hx
    rcases hx with ⟨c, rfl⟩
    rw [map_smul, smul_comm]; congr 1
    ext s; rw [hAx]
    simp [ones, hsum_disj_count s]
  have he2 : ∀ x ∈ S₂,
      Matrix.toEuclideanLin (G.adjMatrix ℝ) x = (-((p - 3 : ℕ) : ℝ)) • x := by
    intro x hx
    rcases hx with ⟨z, hz, rfl⟩
    ext s
    rw [hAx, PiLp.smul_apply, smul_eq_mul]
    have h1 :
        ∑ t ∈ Finset.univ.filter (fun t : V => Disjoint s.1 t.1), ∑ i ∈ t.1, z i =
        ∑ i ∈ Finset.univ \ s.1,
          z i * ((Finset.univ.filter fun t : V => Disjoint s.1 t.1 ∧ i ∈ t.1).card : ℝ) := by
      calc ∑ t ∈ Finset.univ.filter (fun t : V => Disjoint s.1 t.1), ∑ i ∈ t.1, z i
          = ∑ t ∈ Finset.univ.filter (fun t : V => Disjoint s.1 t.1),
              ∑ i ∈ Finset.univ \ s.1, if i ∈ t.1 then z i else 0 := by
            refine Finset.sum_congr rfl fun t ht => ?_
            have hdisj : Disjoint s.1 t.1 := (Finset.mem_filter.mp ht).2
            rw [← Finset.sum_filter]
            congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
              true_and]
            exact ⟨fun hi => ⟨Finset.disjoint_right.mp hdisj hi, hi⟩, fun h => h.2⟩
        _ = ∑ i ∈ Finset.univ \ s.1,
              ∑ t ∈ Finset.univ.filter (fun t : V => Disjoint s.1 t.1),
                if i ∈ t.1 then z i else 0 := Finset.sum_comm
        _ = ∑ i ∈ Finset.univ \ s.1,
              z i * ((Finset.univ.filter fun t : V => Disjoint s.1 t.1 ∧ i ∈ t.1).card : ℝ) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
            congr 1
            exact Nat.cast_inj.mpr (congrArg Finset.card (by ext t; simp [Finset.mem_filter]))
    change (∑ t ∈ Finset.univ.filter (fun t : V => Disjoint s.1 t.1), ∑ i ∈ t.1, z i) =
      -((p - 3 : ℕ) : ℝ) * ∑ i ∈ s.1, z i
    rw [h1]
    have h2 :
        ∑ i ∈ Finset.univ \ s.1,
          z i * ((Finset.univ.filter fun t : V => Disjoint s.1 t.1 ∧ i ∈ t.1).card : ℝ) =
        ((p - 3 : ℕ) : ℝ) * ∑ i ∈ Finset.univ \ s.1, z i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => by
        rw [hsum_disj_mem s i (Finset.mem_sdiff.mp hi).2]; ring
    rw [h2]
    have hpart : (∑ i ∈ s.1, z i) + (∑ i ∈ Finset.univ \ s.1, z i) = ∑ i : Fin p, z i := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
    have hz' : ∑ i : Fin p, z i = 0 := hz
    rw [hz'] at hpart
    have hneg : ∑ i ∈ Finset.univ \ s.1, z i = -∑ i ∈ s.1, z i := by linarith
    rw [hneg]; ring
  have he3 : ∀ y ∈ S₃, Matrix.toEuclideanLin (G.adjMatrix ℝ) y = (1 : ℝ) • y := by
    intro y hy
    ext s
    rw [hAx, one_smul]
    obtain ⟨a, b, hab, hs_eq⟩ := Finset.card_eq_two.mp s.2
    have hsum0 : ∑ t : V, y t = 0 := by
      have : 2 * ∑ t : V, y t =
          ∑ i : Fin p, ∑ t ∈ Finset.univ.filter (fun t : V => i ∈ t.1), y t := by
        calc 2 * ∑ t : V, y t
            = ∑ t : V, (t.1.card : ℝ) * y t := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by rw [t.2]; norm_num
          _ = ∑ t : V, ∑ i : Fin p, if i ∈ t.1 then y t else 0 :=
              Finset.sum_congr rfl fun t _ => by
                rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
                  Finset.sum_const, nsmul_eq_mul]
          _ = ∑ i : Fin p, ∑ t : V, if i ∈ t.1 then y t else 0 := Finset.sum_comm
          _ = ∑ i : Fin p, ∑ t ∈ Finset.univ.filter (fun t : V => i ∈ t.1), y t :=
              Finset.sum_congr rfl fun i _ => (Finset.sum_filter _ _).symm
      rw [Finset.sum_congr rfl fun i _ => hy i, Finset.sum_const_zero] at this
      linarith
    have ha0 : ∑ t ∈ Finset.univ.filter (fun t : V => a ∈ t.1), y t = 0 := hy a
    have hb0 : ∑ t ∈ Finset.univ.filter (fun t : V => b ∈ t.1), y t = 0 := hy b
    have hpt : ∀ t : V,
        (if Disjoint s.1 t.1 then y t else 0) =
        y t - (if a ∈ t.1 then y t else 0) - (if b ∈ t.1 then y t else 0) +
          (if t = s then y t else 0) := by
      intro t
      have hts : t = s ↔ a ∈ t.1 ∧ b ∈ t.1 := by
        constructor
        · rintro rfl; rw [hs_eq]; simp
        · rintro ⟨hat, hbt⟩
          apply Subtype.ext
          have hsub : ({a, b} : Finset (Fin p)) ⊆ t.1 := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          exact (Finset.eq_of_subset_of_card_le hsub (by rw [t.2, Finset.card_pair hab])).symm.trans
            hs_eq.symm
      have hd_iff : Disjoint s.1 t.1 ↔ a ∉ t.1 ∧ b ∉ t.1 := by
        rw [hs_eq, Finset.disjoint_left]
        constructor
        · intro h; exact ⟨h (by simp), h (by simp)⟩
        · rintro ⟨ha, hb⟩ x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
      by_cases hat : a ∈ t.1 <;> by_cases hbt : b ∈ t.1 <;>
        simp [hd_iff, hts, hat, hbt]
    calc ∑ t ∈ Finset.univ.filter (fun t : V => Disjoint s.1 t.1), y t
        = ∑ t : V, if Disjoint s.1 t.1 then y t else 0 := Finset.sum_filter _ _
      _ = ∑ t : V, (y t - (if a ∈ t.1 then y t else 0) - (if b ∈ t.1 then y t else 0) +
            (if t = s then y t else 0)) := Finset.sum_congr rfl fun t _ => hpt t
      _ = (∑ t : V, y t) - (∑ t : V, if a ∈ t.1 then y t else 0) -
          (∑ t : V, if b ∈ t.1 then y t else 0) + (∑ t : V, if t = s then y t else 0) := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = (∑ t : V, y t) - (∑ t ∈ Finset.univ.filter (fun t : V => a ∈ t.1), y t) -
          (∑ t ∈ Finset.univ.filter (fun t : V => b ∈ t.1), y t) + y s := by
          rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_ite_eq',
            if_pos (Finset.mem_univ _)]
      _ = y s := by rw [hsum0, ha0, hb0]; ring
  have hones_ne : ones ≠ 0 := by
    intro h
    let s0 : V := ⟨{⟨0, by omega⟩, ⟨1, by omega⟩},
      Finset.card_pair (by intro hc; simp [Fin.ext_iff] at hc)⟩
    have := congrArg (fun v : EuclideanSpace ℝ V => v s0) h
    simp [ones] at this
  have hdim1 : Module.finrank ℝ S₁ = 1 := finrank_span_singleton hones_ne
  let L1 : (Fin p → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x => ∑ i : Fin p, x i
      map_add' := fun a b => by simp [Finset.sum_add_distrib]
      map_smul' := fun c a => by simp [← Finset.mul_sum] }
  have hdimZ : Module.finrank ℝ Z = p - 1 := by
    have hZeq : Z = LinearMap.ker L1 := rfl
    rw [hZeq]
    have hrn := LinearMap.finrank_range_add_finrank_ker L1
    have hsurj : LinearMap.range L1 = ⊤ := by
      refine eq_top_iff.mpr fun c _ => ⟨Pi.single ⟨0, by omega⟩ c, by simp [L1]⟩
    rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrn
    omega
  have hdim2 : Module.finrank ℝ S₂ = p - 1 := by
    rw [show S₂ = Z.map Nt from rfl,
      ← LinearEquiv.finrank_eq (Submodule.equivMapOfInjective Nt hNt_inj Z), hdimZ]
  have hdim3 : Module.finrank ℝ S₃ = p.choose 2 - p := by
    let N : EuclideanSpace ℝ V →ₗ[ℝ] (Fin p → ℝ) :=
      { toFun := fun y i => ∑ s ∈ Finset.univ.filter (fun s : V => i ∈ s.1), y s
        map_add' := fun x y => by ext i; simp [Finset.sum_add_distrib]
        map_smul' := fun c x => by ext i; simp [← Finset.mul_sum] }
    have hS3_eq : S₃ = LinearMap.ker N := by ext y; simp [S₃, N, funext_iff]
    have hrange_top : LinearMap.range N = ⊤ := by
      refine (Submodule.eq_top_iff_forall_basis_mem (Pi.basisFun ℝ (Fin p))).2 fun i => ?_
      let yi : EuclideanSpace ℝ V := WithLp.toLp 2 fun s => if i ∈ s.1 then (1 : ℝ) else 0
      let y1 : EuclideanSpace ℝ V := WithLp.toLp 2 fun _ => (1 : ℝ)
      have hNi : ∀ j, N yi j = if j = i then ((p - 1 : ℕ) : ℝ) else 1 := by
        intro j
        simp only [N, LinearMap.coe_mk, AddHom.coe_mk, yi]
        by_cases hji : j = i
        · subst hji
          rw [Finset.sum_congr rfl fun s hs => if_pos (Finset.mem_filter.mp hs).2]
          simp [hsum_mem_count]
        · have hcard : (Finset.univ.filter fun s : V => j ∈ s.1 ∧ i ∈ s.1).card = 1 := by
            refine (Finset.card_eq_one).2 ⟨⟨{i, j}, Finset.card_pair (Ne.symm hji)⟩, ?_⟩
            ext s; constructor
            · intro hs
              have hj := (Finset.mem_filter.mp hs).2.1
              have hi := (Finset.mem_filter.mp hs).2.2
              refine Finset.mem_singleton.mpr (Subtype.ext ?_)
              exact (Finset.eq_of_subset_of_card_le (fun x hx => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl <;> assumption)
                (by simp [s.2, Finset.card_pair (Ne.symm hji)])).symm
            · intro hs
              rw [Finset.mem_singleton] at hs
              subst hs
              simp [Finset.mem_filter]
          rw [if_neg hji, Finset.sum_boole, Finset.filter_filter, hcard]
          simp
      have hN1 : ∀ j, N y1 j = ((p - 1 : ℕ) : ℝ) := fun j => by
        simp [N, y1, hsum_mem_count]
      refine ⟨(((p - 2 : ℕ) : ℝ)⁻¹) • (yi - (((p - 1 : ℕ) : ℝ)⁻¹) • y1), ?_⟩
      ext j
      simp only [map_smul, map_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hNi, hN1,
        Pi.basisFun_apply, Pi.single_apply]
      have hp1 : ((p - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : p - 1 ≠ 0)
      have hp2 : ((p - 2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : p - 2 ≠ 0)
      by_cases hji : j = i
      · subst hji; simp [hp1, hp2]; field_simp
        rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_sub (by omega : 2 ≤ p)]; ring
      · simp [hji, hp1, hp2]
    rw [hS3_eq]
    have hrn := LinearMap.finrank_range_add_finrank_ker N
    rw [hrange_top, finrank_top, Module.finrank_fin_fun, finrank_euclideanSpace, hcardV] at hrn
    omega
  have hdim_sum : Module.finrank ℝ S₁ + Module.finrank ℝ S₂ + Module.finrank ℝ S₃ =
      Fintype.card V := by
    rw [hdim1, hdim2, hdim3, hcardV]
    have hch_ge : p ≤ p.choose 2 := by
      rw [Nat.choose_two_right]
      have : p * 2 ≤ p * (p - 1) := Nat.mul_le_mul_left p (by omega)
      omega
    omega
  have hroots := charpoly_roots_of_three_orth_eigenspaces S₁ S₂ S₃
    (((p - 2).choose 2 : ℕ) : ℝ) (-((p - 3 : ℕ) : ℝ)) 1 h12 h13 h23 he1 he2 he3 hdim_sum
  have hsp : sPlus G = (((p - 2).choose 2 : ℕ) : ℝ) ^ 2 + ((p.choose 2 - p : ℕ) : ℝ) := by
    unfold sPlus
    rw [hroots, hdim1, hdim2, hdim3]
    have hpos1 : (0 : ℝ) < (((p - 2).choose 2 : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : 2 ≤ p - 2)
    have hneg2 : ¬ (0 : ℝ) < -((p - 3 : ℕ) : ℝ) := by
      have : (0 : ℝ) < ((p - 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p - 3)
      linarith
    rw [Multiset.filter_add, Multiset.filter_add, filter_replicate_pos, filter_replicate_pos,
      filter_replicate_pos, if_pos hpos1, if_neg hneg2, if_pos zero_lt_one]
    simp
  have hratio_le :
      (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - Real.sqrt (sPlus G)) ≤
        ((p : ℝ) - 1) / 2 := by
    rw [hcardV, hsp]
    have hpR : (4 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hch_p : (p.choose 2 : ℝ) = (p : ℝ) * ((p : ℝ) - 1) / 2 := by
      rw [Nat.choose_two_right]
      have hdvd : 2 ∣ p * (p - 1) := Nat.even_mul_pred_self p |>.two_dvd
      rw [Nat.cast_div hdvd (by norm_num), Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ p),
        Nat.cast_one]
      norm_num
    have hch_p2 : ((p - 2).choose 2 : ℝ) = ((p : ℝ) - 2) * ((p : ℝ) - 3) / 2 := by
      rw [Nat.choose_two_right]
      have hdvd : 2 ∣ (p - 2) * (p - 2 - 1) := Nat.even_mul_pred_self (p - 2) |>.two_dvd
      rw [Nat.cast_div hdvd (by norm_num), Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ p),
        Nat.cast_sub (by omega : 1 ≤ p - 2), Nat.cast_sub (by omega : 2 ≤ p)]
      push_cast; ring
    have hch_ge : p ≤ p.choose 2 := by
      rw [Nat.choose_two_right]
      have : p * 2 ≤ p * (p - 1) := Nat.mul_le_mul_left p (by omega)
      omega
    have hsp_le : (((p - 2).choose 2 : ℕ) : ℝ) ^ 2 + ((p.choose 2 - p : ℕ) : ℝ) ≤
        ((p : ℝ) * ((p : ℝ) - 3) / 2) ^ 2 := by
      rw [Nat.cast_sub hch_ge, hch_p, hch_p2]
      have hdiff : ((p : ℝ) * ((p : ℝ) - 3) / 2) ^ 2 -
          ((((p : ℝ) - 2) * ((p : ℝ) - 3) / 2) ^ 2 +
            ((p : ℝ) * ((p : ℝ) - 1) / 2 - (p : ℝ))) =
          ((p : ℝ) - 3) * (2 * (p : ℝ) ^ 2 - 9 * (p : ℝ) + 6) / 2 := by ring
      have hq_nn : 0 ≤ ((p : ℝ) - 3) * (2 * (p : ℝ) ^ 2 - 9 * (p : ℝ) + 6) :=
        mul_nonneg (by linarith) (by nlinarith)
      linarith
    have hsqrt_le :
        Real.sqrt ((((p - 2).choose 2 : ℕ) : ℝ) ^ 2 + ((p.choose 2 - p : ℕ) : ℝ)) ≤
          (p : ℝ) * ((p : ℝ) - 3) / 2 :=
      Real.sqrt_le_iff.mpr ⟨by nlinarith, hsp_le⟩
    rw [hch_p]
    have hden_pos : 0 < (p : ℝ) * ((p : ℝ) - 1) / 2 -
        Real.sqrt ((((p - 2).choose 2 : ℕ) : ℝ) ^ 2 + ((p.choose 2 - p : ℕ) : ℝ)) := by
      nlinarith
    rw [div_le_iff₀ hden_pos]
    nlinarith
  have hhalf_le : ((p : ℝ) - 1) / 2 ≤ ((p / 2 : ℕ) : ℝ) := by
    have : p - 1 ≤ 2 * (p / 2) := by omega
    have hR : ((p - 1 : ℕ) : ℝ) ≤ ((2 * (p / 2) : ℕ) : ℝ) := by exact_mod_cast this
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at hR
    linarith
  exact ⟨hcardV, hω, hsp, hratio_le, hω ▸ hratio_le.trans hhalf_le⟩

/-! ### Section 9: Motzkin–Straus, Turán, Wilf, and Nikiforov bounds -/

private lemma motzkin_straus_and_friends (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∀ p : V → ℝ, (∀ v, 0 ≤ p v) → ∑ v, p v = 1 →
      (∑ u : V, ∑ v : V, if G.Adj u v then p u * p v else 0) / 2 ≤
        ((G.cliqueNum : ℝ) - 1) / (2 * (G.cliqueNum : ℝ))) ∧
    (Fintype.card V : ℝ) /
      ((Fintype.card V : ℝ) - 2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)) ≤
      (G.cliqueNum : ℝ) ∧
    (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - largestAdjEig G) ≤ (G.cliqueNum : ℝ) ∧
    (0 < G.edgeFinset.card →
      2 * (G.edgeFinset.card : ℝ) /
        (2 * (G.edgeFinset.card : ℝ) - (largestAdjEig G) ^ 2) ≤ (G.cliqueNum : ℝ)) := by
  let F : (V → ℝ) → ℝ := fun p => ∑ u : V, ∑ v : V, if G.Adj u v then p u * p v else 0
  let Δ : Set (V → ℝ) := stdSimplex ℝ V
  have hω_pos : (0 : ℝ) < (G.cliqueNum : ℝ) := by exact_mod_cast cliqueNum_pos_of_nonempty G
  have hMS : ∀ p : V → ℝ, (∀ v, 0 ≤ p v) → ∑ v, p v = 1 →
      F p / 2 ≤ ((G.cliqueNum : ℝ) - 1) / (2 * (G.cliqueNum : ℝ)) := by
    have hcomp : IsCompact Δ := isCompact_stdSimplex ℝ V
    have hne : Δ.Nonempty := by
      obtain ⟨v0⟩ := ‹Nonempty V›
      exact ⟨Pi.single v0 1, ⟨fun v => by by_cases h : v = v0 <;> simp [h], by simp⟩⟩
    have hcont : Continuous F := by
      dsimp [F]
      refine continuous_finset_sum _ fun u _ => continuous_finset_sum _ fun v _ => ?_
      by_cases h : G.Adj u v
      · simp only [h, ↓reduceIte]; exact (continuous_apply u).mul (continuous_apply v)
      · simp only [h, ↓reduceIte]; exact continuous_const
    obtain ⟨pmax, hpmax_mem, hpmax_max⟩ := hcomp.exists_isMaxOn hne hcont.continuousOn
    let supp : (V → ℝ) → Finset V := fun p => Finset.univ.filter fun v => 0 < p v
    let P : ℕ → Prop := fun k => ∃ p ∈ Δ, IsMaxOn F Δ p ∧ (supp p).card = k
    have hex : ∃ k, P k := ⟨(supp pmax).card, pmax, hpmax_mem, hpmax_max, rfl⟩
    let k0 := Nat.find hex
    obtain ⟨p0, hp0_mem, hp0_max, hp0_card⟩ := Nat.find_spec hex
    have hmin_supp : ∀ p ∈ Δ, IsMaxOn F Δ p → k0 ≤ (supp p).card := fun p hp hmp =>
      Nat.find_min' hex ⟨p, hp, hmp, rfl⟩
    have hclique : G.IsClique (supp p0 : Set V) := by
      intro u hu v hv huv
      by_contra hna
      have hpu : 0 < p0 u := (Finset.mem_filter.mp hu).2
      have hpv : 0 < p0 v := (Finset.mem_filter.mp hv).2
      let su : ℝ := ∑ w : V, if G.Adj u w then p0 w else 0
      let sv : ℝ := ∑ w : V, if G.Adj v w then p0 w else 0
      have hshift : ∀ a b : V, a ≠ b → ¬ G.Adj a b → 0 < p0 a → 0 < p0 b →
          (∑ w : V, if G.Adj b w then p0 w else 0) ≤ (∑ w : V, if G.Adj a w then p0 w else 0) →
          False := by
        intro a b hab hnab hpa hpb hsle
        let p' : V → ℝ := fun w => if w = a then p0 a + p0 b else if w = b then 0 else p0 w
        have hp'_mem : p' ∈ Δ := by
          refine ⟨fun w => by dsimp [p']; split_ifs <;> linarith [hp0_mem.1 w], ?_⟩
          have hsum_eq : ∑ w : V, p' w = ∑ w : V, p0 w := by
            have hp'δ : ∀ w, p' w = p0 w + if w = a then p0 b else if w = b then -p0 b else 0 := by
              intro w; dsimp [p']
              by_cases hwa : w = a
              · subst hwa; simp
              · by_cases hwb : w = b
                · subst hwb; simp [hwa]
                · simp [hwa, hwb]
            simp_rw [hp'δ, Finset.sum_add_distrib]
            have hδ : ∑ w : V, (if w = a then p0 b else if w = b then -p0 b else 0) = 0 := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
              have hbmem : b ∈ Finset.univ.erase a :=
                Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
              rw [← Finset.add_sum_erase _ _ hbmem]
              have hrest : ∑ w ∈ (Finset.univ.erase a).erase b,
                  (if w = a then p0 b else if w = b then -p0 b else 0) = 0 :=
                Finset.sum_eq_zero fun w hw => by
                  simp [Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw),
                    Finset.ne_of_mem_erase hw]
              simp [hab.symm, hrest]
            rw [hδ, add_zero]
          rw [hsum_eq]; exact hp0_mem.2
        have hF_diff : F p' - F p0 =
            2 * p0 b * ((∑ w : V, if G.Adj a w then p0 w else 0) -
              (∑ w : V, if G.Adj b w then p0 w else 0)) := by
          let δ : V → ℝ := fun w => if w = a then p0 b else if w = b then -p0 b else 0
          have hp'_eq : ∀ w, p' w = p0 w + δ w := fun w => by
            dsimp [p', δ]
            by_cases hwa : w = a
            · simp [hwa]
            · by_cases hwb : w = b
              · subst hwb; simp [hwa]
              · simp [hwa, hwb]
          have hlin : ∀ (g : V → ℝ),
              ∑ w : V, (if G.Adj w a then g w else 0) =
              ∑ w : V, if G.Adj a w then g w else 0 := fun g =>
            Finset.sum_congr rfl fun w _ => if_congr (G.adj_comm w a) rfl rfl
          have hquad : F p' - F p0 =
              2 * (∑ w : V, ∑ z : V, if G.Adj w z then p0 w * δ z else 0) + F δ := by
            dsimp [F]
            have hexp : ∀ w z : V,
                (if G.Adj w z then p' w * p' z else 0) - (if G.Adj w z then p0 w * p0 z else 0) =
                (if G.Adj w z then p0 w * δ z else 0) +
                (if G.Adj w z then δ w * p0 z else 0) +
                (if G.Adj w z then δ w * δ z else 0) := fun w z => by
              rw [hp'_eq w, hp'_eq z]; split_ifs <;> ring
            rw [← Finset.sum_sub_distrib]
            simp_rw [← Finset.sum_sub_distrib, hexp, Finset.sum_add_distrib]
            have hsym :
                (∑ w : V, ∑ z : V, if G.Adj w z then δ w * p0 z else 0) =
                ∑ w : V, ∑ z : V, if G.Adj w z then p0 w * δ z else 0 := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun z _ => ?_
              rw [if_congr (G.adj_comm z w) rfl rfl]; split_ifs <;> ring
            linarith
          have hFδ0 : F δ = 0 := by
            dsimp [F]
            refine Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun z _ => ?_
            split_ifs with hadj
            · dsimp [δ]
              by_cases hwa : w = a <;> by_cases hzb : z = b <;>
                by_cases hwb : w = b <;> by_cases hza : z = a <;>
                simp_all [G.loopless.irrefl]
              · exact absurd hadj.symm hnab
            · rfl
          have hcross :
              (∑ w : V, ∑ z : V, if G.Adj w z then p0 w * δ z else 0) =
              p0 b * ((∑ w : V, if G.Adj a w then p0 w else 0) -
                (∑ w : V, if G.Adj b w then p0 w else 0)) := by
            calc (∑ w : V, ∑ z : V, if G.Adj w z then p0 w * δ z else 0)
                = ∑ z : V, ∑ w : V, if G.Adj w z then p0 w * δ z else 0 := Finset.sum_comm
              _ = (∑ w : V, if G.Adj w a then p0 w * p0 b else 0) +
                  (∑ w : V, if G.Adj w b then p0 w * (-p0 b) else 0) := by
                  have h1 : ∀ z : V,
                      (∑ w : V, if G.Adj w z then p0 w * δ z else 0) =
                      if z = a then ∑ w : V, if G.Adj w a then p0 w * p0 b else 0
                      else if z = b then ∑ w : V, if G.Adj w b then p0 w * (-p0 b) else 0
                      else 0 := fun z => by
                    dsimp [δ]; split_ifs with h1 h2
                    · subst h1; rfl
                    · subst h2; rfl
                    · simp
                  simp_rw [h1]
                  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_ite_eq',
                    if_pos (by simp [hab.symm] : b ∈ Finset.univ.filter fun x : V => ¬x = a),
                    Finset.filter_eq', if_pos (Finset.mem_univ a), Finset.card_singleton,
                    one_smul]
              _ = p0 b * ((∑ w : V, if G.Adj a w then p0 w else 0) -
                    (∑ w : V, if G.Adj b w then p0 w else 0)) := by
                  have hlin_b : ∑ w : V, (if G.Adj b w then p0 w else 0) =
                      ∑ w : V, if G.Adj w b then p0 w else 0 :=
                    Finset.sum_congr rfl fun w _ => if_congr (G.adj_comm b w) rfl rfl
                  rw [← hlin, hlin_b]
                  have hfa : ∀ w : V, (if G.Adj w a then p0 w * p0 b else 0) =
                      p0 b * (if G.Adj w a then p0 w else 0) := fun w => by split_ifs <;> ring
                  have hfb : ∀ w : V, (if G.Adj w b then p0 w * (-p0 b) else 0) =
                      -(p0 b * (if G.Adj w b then p0 w else 0)) := fun w => by split_ifs <;> ring
                  simp_rw [hfa, hfb]
                  rw [Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
                  ring
          rw [hquad, hFδ0, add_zero, hcross]; ring
        have hp'_max : IsMaxOn F Δ p' := fun q hq =>
          (hp0_max hq).trans (sub_nonneg.mp (by
            rw [hF_diff]; exact mul_nonneg (by linarith [hpb]) (sub_nonneg.mpr hsle)))
        have hss : supp p' ⊂ supp p0 := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
          · intro w hw
            have hpw : 0 < p' w := (Finset.mem_filter.mp hw).2
            dsimp [p'] at hpw
            split_ifs at hpw with hwa hwb
            · subst hwa; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpa⟩
            · linarith
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpw⟩
          · intro heq
            have : b ∈ supp p' := heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpb⟩
            simp [supp, p', hab.symm] at this
        have hlt : (supp p').card < k0 := (Finset.card_lt_card hss).trans_eq hp0_card
        exact not_le_of_gt hlt (hmin_supp p' hp'_mem hp'_max)
      rcases le_total su sv with h | h
      · exact hshift v u huv.symm (fun h' => hna h'.symm) hpv hpu h
      · exact hshift u v huv hna hpu hpv h
    have hcard_le : (supp p0).card ≤ G.cliqueNum :=
      let hnc : G.IsNClique (supp p0).card (supp p0) := ⟨hclique, rfl⟩
      hnc.card_eq ▸ hnc.isClique.card_le_cliqueNum
    have hsum_supp : ∑ u ∈ supp p0, p0 u = 1 := by
      rw [← hp0_mem.2]
      refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu => ?_
      have : ¬ 0 < p0 u := by simpa [supp] using hu
      exact le_antisymm (not_lt.mp this) (hp0_mem.1 u)
    have hFp0 : F p0 = 1 - ∑ u ∈ supp p0, (p0 u) ^ 2 := by
      have h1 : F p0 = ∑ u ∈ supp p0, ∑ v ∈ supp p0, if u ≠ v then p0 u * p0 v else 0 := by
        dsimp [F]
        calc ∑ u : V, ∑ v : V, (if G.Adj u v then p0 u * p0 v else 0)
            = ∑ u ∈ supp p0, ∑ v : V, (if G.Adj u v then p0 u * p0 v else 0) := by
              refine (Finset.sum_subset (Finset.subset_univ _) fun u _ hu => ?_).symm
              have : p0 u = 0 := le_antisymm (not_lt.mp (by simpa [supp] using hu)) (hp0_mem.1 u)
              simp [this]
          _ = ∑ u ∈ supp p0, ∑ v ∈ supp p0, (if G.Adj u v then p0 u * p0 v else 0) := by
              refine Finset.sum_congr rfl fun u _ =>
                (Finset.sum_subset (Finset.subset_univ _) fun v _ hv => ?_).symm
              have : p0 v = 0 := le_antisymm (not_lt.mp (by simpa [supp] using hv)) (hp0_mem.1 v)
              simp [this]
          _ = ∑ u ∈ supp p0, ∑ v ∈ supp p0, (if u ≠ v then p0 u * p0 v else 0) := by
              refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
              by_cases h : u = v
              · subst h; simp [G.loopless.irrefl]
              · simp [h, hclique hu hv h]
      have h2 : ∑ u ∈ supp p0, ∑ v ∈ supp p0, (if u ≠ v then p0 u * p0 v else 0) +
          ∑ u ∈ supp p0, (p0 u) ^ 2 = (∑ u ∈ supp p0, p0 u) ^ 2 := by
        rw [sq, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u hu => ?_
        have hsq_eq : (p0 u) ^ 2 = ∑ v ∈ supp p0, if u = v then p0 u * p0 v else 0 := by
          rw [Finset.sum_ite_eq, if_pos hu, sq]
        rw [hsq_eq, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ => by by_cases h : u = v <;> simp [h]
      rw [hsum_supp, one_pow] at h2
      linarith
    have hk0_pos : (0 : ℝ) < ((supp p0).card : ℝ) := by
      have hne_s : (supp p0).Nonempty := by
        by_contra he
        rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty] at hsum_supp
        norm_num at hsum_supp
      exact_mod_cast hne_s.card_pos
    have hcs : 1 ≤ ((supp p0).card : ℝ) * ∑ u ∈ supp p0, (p0 u) ^ 2 := by
      have := Finset.sum_mul_sq_le_sq_mul_sq (supp p0) (fun _ => (1 : ℝ)) p0
      simpa [hsum_supp] using this
    have hFp0_le : F p0 ≤ ((G.cliqueNum : ℝ) - 1) / (G.cliqueNum : ℝ) := by
      rw [hFp0]
      have h1 : 1 / ((supp p0).card : ℝ) ≤ ∑ u ∈ supp p0, (p0 u) ^ 2 :=
        (div_le_iff₀ hk0_pos).mpr (by linarith)
      have h2 : 1 / (G.cliqueNum : ℝ) ≤ 1 / ((supp p0).card : ℝ) :=
        one_div_le_one_div_of_le hk0_pos (by exact_mod_cast hcard_le)
      have h3 : 1 - 1 / (G.cliqueNum : ℝ) = ((G.cliqueNum : ℝ) - 1) / (G.cliqueNum : ℝ) := by
        field_simp
      linarith
    intro p hp0 hp1
    have hp_le : F p ≤ F p0 := hp0_max ⟨hp0, hp1⟩
    have : F p / 2 ≤ ((G.cliqueNum : ℝ) - 1) / (G.cliqueNum : ℝ) / 2 := by linarith
    simpa [div_div, mul_comm] using this
  -- Turán from Motzkin–Straus at p = 1/n
  set n : ℝ := (Fintype.card V : ℝ)
  set m : ℝ := (G.edgeFinset.card : ℝ)
  set ω : ℝ := (G.cliqueNum : ℝ)
  have hn_pos : 0 < n := by dsimp [n]; exact_mod_cast Fintype.card_pos
  have hTuran : n / (n - 2 * m / n) ≤ ω := by
    have hms := hMS (fun _ => 1 / n) (fun _ => by positivity) (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        show (Fintype.card V : ℝ) = n from rfl, one_div, mul_inv_cancel₀ hn_pos.ne'])
    have hF_unif : F (fun _ => 1 / n) = 2 * m / n ^ 2 := by
      dsimp [F]
      have hpt : (∑ u : V, ∑ v : V, if G.Adj u v then (1 / n) * (1 / n) else 0) =
          (1 / n) ^ 2 * ∑ u : V, (G.degree u : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        trans ∑ v : V, (1 / n) ^ 2 * if G.Adj u v then (1 : ℝ) else 0
        · exact Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
        · rw [← Finset.mul_sum, Finset.sum_boole]
          congr 1
          exact Nat.cast_inj.mpr (congrArg Finset.card (by ext v; simp [SimpleGraph.mem_neighborFinset]))
      rw [hpt, ← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges]
      dsimp [m]; push_cast; ring
    rw [hF_unif] at hms
    have h2m_le : 2 * m / n ^ 2 ≤ (ω - 1) / ω := by
      field_simp at hms ⊢; linarith
    have hden_pos : 0 < n - 2 * m / n := by
      have : 2 * m / n ^ 2 < 1 := by
        have h1 : (ω - 1) / ω < 1 := by rw [div_lt_one hω_pos]; linarith
        linarith
      have : 2 * m / n < n := by
        rw [div_lt_iff₀ hn_pos]; rw [div_lt_one (by positivity)] at this; linarith
      linarith
    rw [div_le_iff₀ hden_pos]
    field_simp at h2m_le ⊢
    nlinarith only [h2m_le, hn_pos, hω_pos]
  -- Nikiforov from Motzkin–Straus at p v = (x v)^2 + Cauchy–Schwarz
  have hNik : 0 < G.edgeFinset.card →
      2 * m / (2 * m - (largestAdjEig G) ^ 2) ≤ ω := by
    intro he
    have hm_pos : 0 < m := by dsimp [m]; exact_mod_cast he
    let hA := G.isHermitian_adjMatrix ℝ
    let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
    let b := hT.eigenvectorBasis finrank_euclideanSpace
    let k0 : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
    let x : EuclideanSpace ℝ V := b k0
    have hnorm_x : ∑ v : V, (x v) ^ 2 = 1 := by
      have h1 : ‖x‖ = 1 := b.orthonormal.1 k0
      have h2 : ‖x‖ ^ 2 = ∑ v : V, (x v) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
      rw [h1, one_pow] at h2
      exact h2.symm
    have hμ_eq : largestAdjEig G = ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
      have hev : Matrix.toEuclideanLin (G.adjMatrix ℝ) x = largestAdjEig G • x := by
        simpa [Matrix.IsHermitian.eigenvalues₀, b, x, largestAdjEig, k0] using
          hT.apply_eigenvectorBasis finrank_euclideanSpace k0
      rw [← adj_quad_eq G x, hev, inner_smul_right, real_inner_self_eq_norm_sq,
        b.orthonormal.1 k0, one_pow, mul_one]
    let edges := (Finset.univ : Finset (V × V)).filter fun e => G.Adj e.1 e.2
    have hcard_edges : (edges.card : ℝ) = 2 * m := by
      have hnat : edges.card = 2 * G.edgeFinset.card := card_adj_pairs G
      dsimp [m]; exact_mod_cast hnat
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq edges (fun _ => (1 : ℝ)) (fun e => x e.1 * x e.2)
    have hμ_sq_le : (largestAdjEig G) ^ 2 ≤ 2 * m * F (fun v => (x v) ^ 2) := by
      have h1 : ∑ e ∈ edges, (1 : ℝ) * (x e.1 * x e.2) = largestAdjEig G := by
        rw [hμ_eq]
        simp only [one_mul, edges, Finset.sum_filter, Fintype.sum_prod_type]
      have h2 : ∑ e ∈ edges, (1 : ℝ) ^ 2 = 2 * m := by
        simp [hcard_edges]
      have h3 : ∑ e ∈ edges, (x e.1 * x e.2) ^ 2 = F (fun v => (x v) ^ 2) := by
        dsimp [F, edges]
        rw [Finset.sum_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
          split_ifs <;> ring
      rw [h1, h2, h3] at hcs
      exact hcs
    have hms := hMS (fun v => (x v) ^ 2) (fun _ => sq_nonneg _) hnorm_x
    have hF_le : F (fun v => (x v) ^ 2) ≤ (ω - 1) / ω := by
      field_simp at hms ⊢; linarith
    have hμ_sq_bound : (largestAdjEig G) ^ 2 ≤ 2 * m * ((ω - 1) / ω) :=
      hμ_sq_le.trans (mul_le_mul_of_nonneg_left hF_le (by linarith))
    have hden_pos : 0 < 2 * m - (largestAdjEig G) ^ 2 := by
      have hlt : (ω - 1) / ω < 1 := by rw [div_lt_one hω_pos]; linarith
      nlinarith
    rw [div_le_iff₀ hden_pos]
    field_simp at hμ_sq_bound ⊢
    linarith
  -- Wilf from Nikiforov (and trivial when |E| = 0)
  have hWilf : n / (n - largestAdjEig G) ≤ ω := by
    by_cases he : G.edgeFinset.card = 0
    · have hA0 : G.adjMatrix ℝ = 0 := by
        ext u v
        have hna : ¬ G.Adj u v := fun hadj => by
          have : s(u, v) ∈ G.edgeFinset := G.mem_edgeFinset.mpr hadj
          exact absurd (Finset.card_pos.mpr ⟨_, this⟩) (by simp [he])
        simp [SimpleGraph.adjMatrix_apply, hna]
      have hμ0 : largestAdjEig G = 0 := by
        have hzero := (G.isHermitian_adjMatrix ℝ).eigenvalues_eq_zero_iff.mpr hA0
        have h0 := congrFun hzero
          ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))) ⟨0, Fintype.card_pos⟩)
        simpa [largestAdjEig, Matrix.IsHermitian.eigenvalues] using h0
      rw [hμ0, sub_zero, div_self hn_pos.ne']
      dsimp [ω]; exact_mod_cast cliqueNum_pos_of_nonempty G
    · have hm_pos : 0 < m := by dsimp [m]; exact_mod_cast Nat.pos_of_ne_zero he
      have hnik := hNik (Nat.pos_of_ne_zero he)
      have hμ_ge : 2 * m / n ≤ largestAdjEig G := avg_deg_le_largestAdjEig G
      have hμ_pos : 0 < largestAdjEig G := lt_of_lt_of_le (by positivity) hμ_ge
      have hμ_lt_n : largestAdjEig G < n := by
        have htr := (trace_identities G).1
        have hμ_sq_lt : (largestAdjEig G) ^ 2 ≤ 2 * m := by
          linarith [largestAdjEig_sq_le_sPlus G hμ_pos.le, sMinus_nonneg G]
        have h2m_le : 2 * m ≤ n * (n - 1) := by
          have hnat : 2 * G.edgeFinset.card ≤ Fintype.card V * (Fintype.card V - 1) := by
            rw [← G.sum_degrees_eq_twice_card_edges]
            calc ∑ u : V, G.degree u ≤ ∑ _u : V, (Fintype.card V - 1) :=
                  Finset.sum_le_sum fun u _ => Nat.le_sub_one_of_lt (G.degree_lt_card_verts u)
              _ = Fintype.card V * (Fintype.card V - 1) := by simp
          have : ((2 * G.edgeFinset.card : ℕ) : ℝ) ≤
              ((Fintype.card V * (Fintype.card V - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
          push_cast [Nat.cast_sub (Fintype.card_pos : 1 ≤ Fintype.card V)] at this
          simpa [m, n] using this
        nlinarith only [hμ_sq_lt, h2m_le, hn_pos, hμ_pos]
      have hden_nik : 0 < 2 * m - (largestAdjEig G) ^ 2 := by
        have hsN_pos : 0 < sMinus G := by
          have hsum0 := (trace_identities G).2.1
          rw [roots_charpoly_eq_sum_eigs (G.isHermitian_adjMatrix ℝ),
            ← Finset.sum_eq_multiset_sum] at hsum0
          by_contra hns
          have hsN0 : sMinus G = 0 := le_antisymm (not_lt.mp hns) (sMinus_nonneg G)
          rw [sMinus_eq_sum_eigs] at hsN0
          have hall_nn : ∀ i : Fin (Fintype.card V),
              0 ≤ (G.isHermitian_adjMatrix ℝ).eigenvalues₀ i := by
            intro i
            by_contra hneg
            have hlt : (G.isHermitian_adjMatrix ℝ).eigenvalues₀ i < 0 := not_le.mp hneg
            have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => by
              split_ifs <;> positivity).mp hsN0 i (Finset.mem_univ i)
            simp [hlt] at h0
            linarith
          have hk0_eq : (G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨0, Fintype.card_pos⟩ = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hall_nn j).mp hsum0
              ⟨0, Fintype.card_pos⟩ (Finset.mem_univ _)
          exact hμ_pos.ne' hk0_eq
        linarith [largestAdjEig_sq_le_sPlus G hμ_pos.le, (trace_identities G).1]
      have hcmp : n / (n - largestAdjEig G) ≤ 2 * m / (2 * m - (largestAdjEig G) ^ 2) := by
        rw [div_le_div_iff₀ (by linarith) hden_nik]
        have h2m_le : 2 * m ≤ n * largestAdjEig G := by
          linarith [(div_le_iff₀ hn_pos).mp hμ_ge]
        nlinarith only [h2m_le, hμ_pos, hμ_lt_n]
      exact hcmp.trans hnik
  exact ⟨hMS, hTuran, hWilf, hNik⟩

end OMA.P_arxiv_1804_03752_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_1804_03752_c2.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact OMA.P_arxiv_1804_03752_c2.triangle_free_bound
  · exact fun V _ _ G _ => OMA.P_arxiv_1804_03752_c2.trace_identities G
  · exact OMA.P_arxiv_1804_03752_c2.ando_lin_bounds
  · exact OMA.P_arxiv_1804_03752_c2.wu_elphick_stanley
  · exact OMA.P_arxiv_1804_03752_c2.weakly_perfect_bound
  · exact OMA.P_arxiv_1804_03752_c2.complete_reg_multipartite_props
  · exact OMA.P_arxiv_1804_03752_c2.kneser2_props
  · exact OMA.P_arxiv_1804_03752_c2.motzkin_straus_and_friends
