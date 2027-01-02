import OMAStatements.S_mo_362150_c3

/-!
Proof of `OMA.S_mo_362150_c3.main`: exact Euclidean volume of the operator-norm unit ball `H n`
of real symmetric `n × n` matrices in upper-triangular entry coordinates.

Method:
1. Identify `Sym2 (Fin n) → ℝ` with upper-triangular coordinates `BE n → ℝ` via a
   measure-preserving coordinate bijection.
2. Characterize `H n` via `-I ≤ M ≤ I` (spectral theorem), shift and scale to the matrix
   interval `0 ≤ X ≤ I`, and show the boundary has measure zero via interior contraction.
3. Evaluate the multivariate Gamma integral `Γ_n(α)` via Cholesky decomposition (adapting
   the Cholesky Jacobian and congruence determinant machinery from `mo-398216-c2`).
4. Express `Γ_n((n + 1)/2)^2` as a double integral over `(U, V) ∈ P × P`, change variables
   `S = U + V` and `U = S^(1/2) X S^(1/2)`, and cancel `Γ_n(n + 1)` to obtain `Vol(0 < X < I)`.
-/

namespace OMA.P_mo_362150_c3

open MeasureTheory Matrix
open scoped ENNReal Pointwise
open Classical

private abbrev BE (q : ℕ) := {p : Fin q × Fin q // p.1 ≤ p.2}
private abbrev SymVec (q : ℕ) := BE q → ℝ

private def symmetricBlock {q : ℕ} (c : SymVec q) : Matrix (Fin q) (Fin q) ℝ :=
  Matrix.of fun i j => if h : i ≤ j then c ⟨(i, j), h⟩ else c ⟨(j, i), le_of_not_ge h⟩

private def oneVec (q : ℕ) : SymVec q :=
  fun p => if p.1.1 = p.1.2 then 1 else 0

private def posDefSet (q : ℕ) : Set (SymVec q) :=
  {c : SymVec q | (symmetricBlock c).PosDef}

private def H_BE (q : ℕ) : Set (SymVec q) :=
  {c : SymVec q | ∀ x : Fin q → ℝ, (symmetricBlock c).mulVec x ⬝ᵥ (symmetricBlock c).mulVec x ≤ x ⬝ᵥ x}

private def K_BE (q : ℕ) : Set (SymVec q) :=
  {c : SymVec q | (symmetricBlock c).PosSemidef ∧ (1 - symmetricBlock c).PosSemidef}

private def U_BE (q : ℕ) : Set (SymVec q) :=
  {c : SymVec q | (symmetricBlock c).PosDef ∧ (1 - symmetricBlock c).PosDef}

private noncomputable def multiGamma (q : ℕ) (α : ℝ) : ℝ :=
  Real.pi ^ ((q : ℝ) * ((q : ℝ) - 1) / 4) * ∏ i : Fin q, Real.Gamma (α - (i.val : ℝ) / 2)

/-! ### Basic properties of `symmetricBlock` -/

private lemma symmetricBlock_isSymm {q : ℕ} (c : SymVec q) :
    (symmetricBlock c).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, symmetricBlock, Matrix.of_apply]
  by_cases h1 : i ≤ j <;> by_cases h2 : j ≤ i
  · have : i = j := le_antisymm h1 h2; subst this; simp
  · simp [h1, h2]
  · simp [h1, h2]
  · exact (h1 (le_of_not_ge h2)).elim

private lemma symmetricBlock_isHermitian {q : ℕ} (c : SymVec q) :
    (symmetricBlock c).IsHermitian := by
  simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (symmetricBlock_isSymm c).eq

private lemma symmetricBlock_apply_le {q : ℕ} (c : SymVec q) (p : BE q) :
    symmetricBlock c p.1.1 p.1.2 = c p := by
  simp [symmetricBlock, p.2]

private lemma symmetricBlock_eq_of_isSymm {q : ℕ} {M : Matrix (Fin q) (Fin q) ℝ}
    (hM : M.IsSymm) :
    symmetricBlock (fun p : BE q => M p.1.1 p.1.2) = M := by
  ext i j
  simp only [symmetricBlock, Matrix.of_apply]
  by_cases h : i ≤ j
  · simp [h]
  · simp only [dif_neg h]
    exact congrFun (congrFun hM i) j

private lemma symmetricBlock_add {q : ℕ} (c d : SymVec q) :
    symmetricBlock (c + d) = symmetricBlock c + symmetricBlock d := by
  ext i j; simp only [symmetricBlock, Matrix.of_apply, Matrix.add_apply, Pi.add_apply]; split_ifs <;> rfl

private lemma symmetricBlock_smul {q : ℕ} (r : ℝ) (c : SymVec q) :
    symmetricBlock (r • c) = r • symmetricBlock c := by
  ext i j; simp only [symmetricBlock, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]; split_ifs <;> rfl

private lemma symmetricBlock_sub {q : ℕ} (c d : SymVec q) :
    symmetricBlock (c - d) = symmetricBlock c - symmetricBlock d := by
  ext i j; simp only [symmetricBlock, Matrix.of_apply, Matrix.sub_apply, Pi.sub_apply]; split_ifs <;> rfl

private lemma symmetricBlock_oneVec (q : ℕ) :
    symmetricBlock (oneVec q) = (1 : Matrix (Fin q) (Fin q) ℝ) := by
  ext i j
  simp only [symmetricBlock, oneVec, Matrix.of_apply, Matrix.one_apply]
  by_cases h : i ≤ j
  · simp [h]
  · have hne1 : i ≠ j := fun he => h (he ▸ le_rfl)
    have hne2 : j ≠ i := hne1.symm
    simp [h, hne1, hne2]

private lemma continuous_symmetricBlock (q : ℕ) :
    Continuous (symmetricBlock (q := q)) :=
  continuous_matrix fun i j => by
    simp only [symmetricBlock, Matrix.of_apply]
    split_ifs <;> exact continuous_apply _

private lemma isOpen_posDef_sym (q : ℕ) :
    IsOpen (posDefSet q) := by
  by_cases hq : q = 0
  · subst hq
    convert isOpen_univ
    ext c; simp only [posDefSet, Set.mem_setOf_eq, Set.mem_univ, iff_true]
    exact Matrix.posDef_iff_dotProduct_mulVec.mpr
      ⟨symmetricBlock_isHermitian c, fun x hx => (hx (funext fun i => i.elim0)).elim⟩
  have hS_closed : IsClosed (Set.univ.pi fun _ : Fin q => Set.Icc (-1 : ℝ) 1) :=
    isClosed_set_pi fun _ _ => isClosed_Icc
  let K : Set (Fin q → ℝ) := {v | ∑ i : Fin q, v i ^ 2 = 1}
  have hK_sub : K ⊆ Set.univ.pi fun _ : Fin q => Set.Icc (-1 : ℝ) 1 := by
    intro v hv i _
    have h1 : v i ^ 2 ≤ 1 := by
      calc v i ^ 2 ≤ ∑ j : Fin q, v j ^ 2 := Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
        _ = 1 := hv
    exact ⟨by nlinarith, by nlinarith⟩
  have hK_closed : IsClosed K :=
    isClosed_eq (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2) continuous_const
  have hK_compact : IsCompact K :=
    (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hK_closed hK_sub
  let F : SymVec q × (Fin q → ℝ) → ℝ :=
    fun p => ∑ i : Fin q, ∑ j : Fin q, p.1 ⟨(min i j, max i j), min_le_max⟩ * p.2 i * p.2 j
  have hF_eq : ∀ (c : SymVec q) (v : Fin q → ℝ), F (c, v) = star v ⬝ᵥ (symmetricBlock c).mulVec v := by
    intro c v
    simp only [F, star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hent : symmetricBlock c i j = c ⟨(min i j, max i j), min_le_max⟩ := by
      simp only [symmetricBlock, Matrix.of_apply]
      by_cases h : i ≤ j
      · simp [h, min_eq_left h, max_eq_right h]
      · have h2 : j ≤ i := le_of_not_ge h
        simp [h, min_eq_right h2, max_eq_left h2]
    rw [hent]; ring
  have hF_cont : Continuous F :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (((continuous_apply (⟨(min i j, max i j), min_le_max⟩ : BE q)).comp continuous_fst).mul
        ((continuous_apply i).comp continuous_snd)).mul
        ((continuous_apply j).comp continuous_snd)
  let bad : Set (SymVec q) := Prod.fst '' ({p : SymVec q × (Fin q → ℝ) | F p ≤ 0} ∩ (Set.univ ×ˢ K))
  have hbad_closed : IsClosed bad := by
    haveI : CompactSpace K := isCompact_iff_compactSpace.mp hK_compact
    let FK : SymVec q × K → ℝ := fun p => F (p.1, p.2.1)
    have hFK_cont : Continuous FK := hF_cont.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
    have hbad_eq : bad = Prod.fst '' {p : SymVec q × K | FK p ≤ 0} := by
      ext c; constructor
      · rintro ⟨⟨c', v⟩, ⟨hle, _, hv⟩, rfl⟩; exact ⟨(c', ⟨v, hv⟩), hle, rfl⟩
      · rintro ⟨⟨c', ⟨v, hv⟩⟩, hle, rfl⟩; exact ⟨(c', v), ⟨hle, trivial, hv⟩, rfl⟩
    rw [hbad_eq]
    exact isClosedMap_fst_of_compactSpace _ (isClosed_le hFK_cont continuous_const)
  rw [show posDefSet q = badᶜ by
    ext c; constructor
    · intro hc hmem
      rcases hmem with ⟨⟨c', v⟩, ⟨hle, _, hvK⟩, rfl⟩
      have hv0 : v ≠ 0 := by intro h0; simp [K, h0] at hvK
      have hp := (Matrix.posDef_iff_dotProduct_mulVec.mp hc).2 hv0
      change F (c', v) ≤ 0 at hle
      rw [← hF_eq] at hp; linarith
    · intro hnot
      refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨symmetricBlock_isHermitian c, fun x hx => ?_⟩
      have hsq_pos : 0 < ∑ i : Fin q, x i ^ 2 := by
        have ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by by_contra h; push Not at h; exact hx (funext h)
        exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
      let s := Real.sqrt (∑ i : Fin q, x i ^ 2)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hsq_pos
      let v : Fin q → ℝ := fun i => x i / s
      have hvK : v ∈ K := by
        simp only [K, Set.mem_setOf_eq, v, div_pow, ← Finset.sum_div]
        change (∑ i : Fin q, x i ^ 2) / s ^ 2 = 1
        rw [show s ^ 2 = ∑ i : Fin q, x i ^ 2 from Real.sq_sqrt (le_of_lt hsq_pos)]
        exact div_self (ne_of_gt hsq_pos)
      by_contra hle; push Not at hle
      have hFv : F (c, v) ≤ 0 := by
        rw [hF_eq]
        have : star v ⬝ᵥ (symmetricBlock c).mulVec v = (s ^ 2)⁻¹ * (star x ⬝ᵥ (symmetricBlock c).mulVec x) := by
          simp only [star_trivial, dotProduct, Matrix.mulVec, v, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        rw [this]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
      exact hnot ⟨(c, v), ⟨hFv, trivial, hvK⟩, rfl⟩]
  exact hbad_closed.isOpen_compl

private lemma isOpen_U_BE (q : ℕ) : IsOpen (U_BE q) := by
  have heq : U_BE q = posDefSet q ∩ (fun c : SymVec q => oneVec q - c) ⁻¹' posDefSet q := by
    ext c
    simp only [U_BE, posDefSet, Set.mem_inter_iff, Set.mem_preimage, Set.mem_setOf_eq,
      symmetricBlock_sub, symmetricBlock_oneVec]
  rw [heq]
  exact (isOpen_posDef_sym q).inter ((isOpen_posDef_sym q).preimage (continuous_const.sub continuous_id))

/-! ### Equivalence between `BE n` and `Sym2 (Fin n)` -/

private def beEquivSym2 (n : ℕ) : BE n ≃ Sym2 (Fin n) where
  toFun p := s(p.1.1, p.1.2)
  invFun := Sym2.lift ⟨fun i j => ⟨(min i j, max i j), min_le_max⟩, fun i j => by
    apply Subtype.ext; exact Prod.ext (min_comm i j) (max_comm i j)⟩
  left_inv p := by
    apply Subtype.ext
    exact Prod.ext (min_eq_left p.2) (max_eq_right p.2)
  right_inv s := by
    induction s using Sym2.ind with
    | _ i j =>
      simp only [Sym2.lift_mk]
      rcases le_total i j with h | h
      · rw [min_eq_left h, max_eq_right h]
      · rw [min_eq_right h, max_eq_left h, Sym2.eq_swap]

private lemma card_BE (n : ℕ) : Fintype.card (BE n) = Nat.choose (n + 1) 2 := by
  rw [Fintype.card_congr (beEquivSym2 n), Sym2.card, Fintype.card_fin]

private lemma volume_H_eq_volume_H_BE (n : ℕ) :
    volume (OMA.S_mo_362150_c3.H n) = volume (H_BE n) := by
  let e := beEquivSym2 n
  let me : SymVec n ≃ᵐ (Sym2 (Fin n) → ℝ) := MeasurableEquiv.piCongrLeft (fun _ => ℝ) e
  have hmp : MeasurePreserving me volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ => ℝ) e
  have hsym : ∀ c : SymVec n, OMA.S_mo_362150_c3.sym (me c) = symmetricBlock c := by
    intro c
    ext i j
    simp only [OMA.S_mo_362150_c3.sym, me, MeasurableEquiv.piCongrLeft,
      MeasurableEquiv.coe_mk, Equiv.piCongrLeft_apply_eq_cast, cast_eq, e, beEquivSym2,
      Equiv.coe_fn_symm_mk, Sym2.lift_mk, symmetricBlock, Matrix.of_apply]
    by_cases h : i ≤ j
    · simp only [dif_pos h]
      congr 1; exact Subtype.ext (Prod.ext (min_eq_left h) (max_eq_right h))
    · simp only [dif_neg h]
      have h2 : j ≤ i := le_of_not_ge h
      congr 1; exact Subtype.ext (Prod.ext (min_eq_right h2) (max_eq_left h2))
  have hpre : me ⁻¹' OMA.S_mo_362150_c3.H n = H_BE n := by
    ext c
    simp only [Set.mem_preimage, OMA.S_mo_362150_c3.H, H_BE, Set.mem_setOf_eq, hsym]
  rw [← hpre, ← hmp.measure_preimage_equiv]

/-! ### Reduction from `H_BE n` to `U_BE n` -/

private lemma mem_H_BE_iff {n : ℕ} (c : SymVec n) :
    c ∈ H_BE n ↔ (1 - symmetricBlock c).PosSemidef ∧ (1 + symmetricBlock c).PosSemidef := by
  set M := symmetricBlock c
  have hH : M.IsHermitian := symmetricBlock_isHermitian c
  let Q : Matrix (Fin n) (Fin n) ℝ := hH.eigenvectorUnitary
  let d : Fin n → ℝ := hH.eigenvalues
  have hspec : M = Q * Matrix.diagonal d * Qᵀ := by
    simpa [Q, d, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hH.spectral_theorem
  have hQ1 : Q * Qᵀ = 1 := by
    simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hQ2 : Qᵀ * Q = 1 := by
    simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hQdot : ∀ u v : Fin n → ℝ, Q.mulVec u ⬝ᵥ Q.mulVec v = u ⬝ᵥ v := by
    intro u v
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.mulVec_mulVec, hQ2, Matrix.one_mulVec]
  have hQtdot : ∀ x : Fin n → ℝ, Qᵀ.mulVec x ⬝ᵥ Qᵀ.mulVec x = x ⬝ᵥ x := by
    intro x
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.transpose_transpose, Matrix.mulVec_mulVec, hQ1, Matrix.one_mulVec]
  have hMnorm : ∀ x : Fin n → ℝ,
      M.mulVec x ⬝ᵥ M.mulVec x = ∑ i : Fin n, d i ^ 2 * (Qᵀ.mulVec x i) ^ 2 := by
    intro x
    have hMx : M.mulVec x = Q.mulVec ((Matrix.diagonal d).mulVec (Qᵀ.mulVec x)) := by
      rw [hspec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    rw [hMx, hQdot]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hMquad : ∀ x : Fin n → ℝ,
      star x ⬝ᵥ M.mulVec x = ∑ i : Fin n, d i * (Qᵀ.mulVec x i) ^ 2 := by
    intro x
    have hMx : M.mulVec x = Q.mulVec ((Matrix.diagonal d).mulVec (Qᵀ.mulVec x)) := by
      rw [hspec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    rw [hMx, Matrix.dotProduct_mulVec, show star x ᵥ* Q = Qᵀ.mulVec x by
      rw [star_trivial, Matrix.mulVec_transpose]]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hxnorm : ∀ x : Fin n → ℝ, x ⬝ᵥ x = ∑ i : Fin n, (Qᵀ.mulVec x i) ^ 2 := by
    intro x
    rw [← hQtdot x]
    simp only [dotProduct, sq]
  have h1mH : (1 - M).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hH.eq]
  have h1pH : (1 + M).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_one, hH.eq]
  have h1m_quad : ∀ x : Fin n → ℝ,
      star x ⬝ᵥ (1 - M).mulVec x = ∑ i : Fin n, (1 - d i) * (Qᵀ.mulVec x i) ^ 2 := by
    intro x
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, star_trivial, hxnorm x,
      show x ⬝ᵥ M.mulVec x = star x ⬝ᵥ M.mulVec x from rfl, hMquad x, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have h1p_quad : ∀ x : Fin n → ℝ,
      star x ⬝ᵥ (1 + M).mulVec x = ∑ i : Fin n, (1 + d i) * (Qᵀ.mulVec x i) ^ 2 := by
    intro x
    rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, star_trivial, hxnorm x,
      show x ⬝ᵥ M.mulVec x = star x ⬝ᵥ M.mulVec x from rfl, hMquad x, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  constructor
  · intro hH_mem
    have hd_sq : ∀ i : Fin n, d i ^ 2 ≤ 1 := by
      intro i
      let x := Q.mulVec (Pi.single i (1 : ℝ))
      have hQx : Qᵀ.mulVec x = Pi.single i (1 : ℝ) := by
        dsimp only [x]; rw [Matrix.mulVec_mulVec, hQ2, Matrix.one_mulVec]
      have hle := hH_mem x
      rw [hMnorm x, hxnorm x, hQx] at hle
      simpa [Pi.single_apply] using hle
    constructor
    · refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨h1mH, fun x => ?_⟩
      rw [h1m_quad x]
      refine Finset.sum_nonneg fun i _ => mul_nonneg ?_ (sq_nonneg _)
      nlinarith [hd_sq i]
    · refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨h1pH, fun x => ?_⟩
      rw [h1p_quad x]
      refine Finset.sum_nonneg fun i _ => mul_nonneg ?_ (sq_nonneg _)
      nlinarith [hd_sq i]
  · rintro ⟨h1m, h1p⟩ x
    have hd_le : ∀ i : Fin n, d i ≤ 1 := by
      intro i
      let v := Q.mulVec (Pi.single i (1 : ℝ))
      have hQv : Qᵀ.mulVec v = Pi.single i (1 : ℝ) := by
        dsimp only [v]; rw [Matrix.mulVec_mulVec, hQ2, Matrix.one_mulVec]
      have hnn := (Matrix.posSemidef_iff_dotProduct_mulVec.mp h1m).2 v
      rw [h1m_quad v, hQv] at hnn
      have : 0 ≤ 1 - d i := by simpa [Pi.single_apply] using hnn
      linarith
    have hd_ge : ∀ i : Fin n, -1 ≤ d i := by
      intro i
      let v := Q.mulVec (Pi.single i (1 : ℝ))
      have hQv : Qᵀ.mulVec v = Pi.single i (1 : ℝ) := by
        dsimp only [v]; rw [Matrix.mulVec_mulVec, hQ2, Matrix.one_mulVec]
      have hnn := (Matrix.posSemidef_iff_dotProduct_mulVec.mp h1p).2 v
      rw [h1p_quad v, hQv] at hnn
      have : 0 ≤ 1 + d i := by simpa [Pi.single_apply] using hnn
      linarith
    rw [hMnorm x, hxnorm x]
    refine Finset.sum_le_sum fun i _ => ?_
    have hsq : d i ^ 2 ≤ 1 := by nlinarith [hd_le i, hd_ge i]
    nlinarith [sq_nonneg (Qᵀ.mulVec x i)]

private lemma posSemidef_smul_iff {n : ℕ} {r : ℝ} (hr : 0 < r) {M : Matrix (Fin n) (Fin n) ℝ} :
    (r • M).PosSemidef ↔ M.PosSemidef := by
  constructor
  · intro h
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x => ?_⟩
    · have hh := h.isHermitian
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial] at hh
      have h1 : r⁻¹ • (r • Mᴴ) = r⁻¹ • (r • M) := congrArg (r⁻¹ • ·) hh
      rw [smul_smul, smul_smul, inv_mul_cancel₀ hr.ne', one_smul, one_smul] at h1
      exact h1
    · have hnn := (Matrix.posSemidef_iff_dotProduct_mulVec.mp h).2 x
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hnn
      nlinarith
  · intro h
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x => ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, h.isHermitian.eq]
    · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      exact mul_nonneg (le_of_lt hr) ((Matrix.posSemidef_iff_dotProduct_mulVec.mp h).2 x)

private lemma H_BE_eq_image_K_BE (n : ℕ) :
    H_BE n = (fun c : SymVec n => (2 : ℝ) • c + (-oneVec n)) '' K_BE n := by
  ext y; constructor
  · intro hy
    rw [mem_H_BE_iff] at hy
    refine ⟨(2 : ℝ)⁻¹ • (y + oneVec n), ?_, ?_⟩
    · simp only [K_BE, Set.mem_setOf_eq, symmetricBlock_smul, symmetricBlock_add,
        symmetricBlock_oneVec]
      constructor
      · rw [posSemidef_smul_iff (by norm_num : (0 : ℝ) < 2⁻¹), add_comm]
        exact hy.2
      · have hsub : 1 - (2 : ℝ)⁻¹ • (symmetricBlock y + 1) = (2 : ℝ)⁻¹ • (1 - symmetricBlock y) := by
          ext i j; simp [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply]; ring
        rw [hsub, posSemidef_smul_iff (by norm_num : (0 : ℝ) < 2⁻¹)]
        exact hy.1
    · funext p; simp
  · rintro ⟨x, hx, rfl⟩
    rw [mem_H_BE_iff]
    have hs : symmetricBlock ((2 : ℝ) • x + -oneVec n) = (2 : ℝ) • symmetricBlock x - 1 := by
      rw [show (2 : ℝ) • x + -oneVec n = (2 : ℝ) • x - oneVec n by abel,
        symmetricBlock_sub, symmetricBlock_smul, symmetricBlock_oneVec]
    rw [hs]
    constructor
    · have h1 : 1 - ((2 : ℝ) • symmetricBlock x - 1) = (2 : ℝ) • (1 - symmetricBlock x) := by
        ext i j; simp [Matrix.sub_apply, Matrix.smul_apply]; ring
      rw [h1, posSemidef_smul_iff (by norm_num : (0 : ℝ) < 2)]
      exact hx.2
    · have h2 : 1 + ((2 : ℝ) • symmetricBlock x - 1) = (2 : ℝ) • symmetricBlock x := by
        ext i j; simp [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply]
      rw [h2, posSemidef_smul_iff (by norm_num : (0 : ℝ) < 2)]
      exact hx.1

private lemma volume_affine_image {n : ℕ} {r : ℝ} (hr : 0 < r) (a : SymVec n) (s : Set (SymVec n)) :
    volume ((fun x : SymVec n => r • x + a) '' s) =
      ENNReal.ofReal (r ^ Nat.choose (n + 1) 2) * volume s := by
  have himg : (fun x : SymVec n => r • x + a) '' s = (fun y : SymVec n => y + (-a)) ⁻¹' (r • s) := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩
      simp only [Set.mem_preimage, add_neg_cancel_right]
      exact ⟨x, hx, rfl⟩
    · intro hy
      rcases hy with ⟨x, hx, hxy⟩
      refine ⟨x, hx, ?_⟩
      change r • x = y + -a at hxy
      calc r • x + a = (y + -a) + a := by rw [hxy]
        _ = y := by abel
  rw [himg, measure_preimage_add_right, Measure.addHaar_smul, abs_of_pos (pow_pos hr _),
    Module.finrank_fintype_fun_eq_card, card_BE]

private lemma volume_K_BE_ne_top (n : ℕ) : volume (K_BE n) ≠ ⊤ := by
  have hsub : K_BE n ⊆ Set.univ.pi fun _ : BE n => Set.Icc (-1 : ℝ) 1 := by
    intro c hc p _
    have h1 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hc.1).2
    have h2 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hc.2).2
    have hdiag : ∀ i : Fin n, 0 ≤ symmetricBlock c i i ∧ symmetricBlock c i i ≤ 1 := by
      intro i
      have ha := h1 (Pi.single i (1 : ℝ))
      have hb := h2 (Pi.single i (1 : ℝ))
      have h1e : star (Pi.single i (1 : ℝ)) ⬝ᵥ (symmetricBlock c).mulVec (Pi.single i 1) =
          symmetricBlock c i i := by
        simp [dotProduct, Matrix.mulVec, Pi.single_apply]
      have h2e : star (Pi.single i (1 : ℝ)) ⬝ᵥ (1 - symmetricBlock c).mulVec (Pi.single i 1) =
          1 - symmetricBlock c i i := by
        simp [dotProduct, Matrix.mulVec, Pi.single_apply]
      rw [h1e] at ha; rw [h2e] at hb
      exact ⟨ha, by linarith⟩
    have hsym := symmetricBlock_isSymm c
    have hij_eq : symmetricBlock c p.1.2 p.1.1 = symmetricBlock c p.1.1 p.1.2 :=
      congrFun (congrFun hsym.eq p.1.1) p.1.2
    have hplus := h1 (Pi.single p.1.1 (1 : ℝ) + Pi.single p.1.2 (1 : ℝ))
    have hminus := h1 (Pi.single p.1.1 (1 : ℝ) - Pi.single p.1.2 (1 : ℝ))
    have hev : ∀ sgn : ℝ,
        star (Pi.single p.1.1 (1 : ℝ) + sgn • Pi.single p.1.2 (1 : ℝ)) ⬝ᵥ
          (symmetricBlock c).mulVec (Pi.single p.1.1 (1 : ℝ) + sgn • Pi.single p.1.2 (1 : ℝ)) =
        symmetricBlock c p.1.1 p.1.1 + 2 * sgn * symmetricBlock c p.1.1 p.1.2 +
          sgn ^ 2 * symmetricBlock c p.1.2 p.1.2 := by
      intro sgn
      simp only [star_trivial, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add,
        add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      have hbase : ∀ a b : Fin n,
          (Pi.single a (1 : ℝ)) ⬝ᵥ (symmetricBlock c).mulVec (Pi.single b (1 : ℝ)) =
            symmetricBlock c a b := fun a b => by
        simp [dotProduct, Matrix.mulVec, Pi.single_apply]
      rw [hbase, hbase, hbase, hbase, hij_eq]
      ring
    have hp1 : 0 ≤ symmetricBlock c p.1.1 p.1.1 + 2 * symmetricBlock c p.1.1 p.1.2 +
        symmetricBlock c p.1.2 p.1.2 := by
      have h := hev 1
      simp only [one_smul, mul_one, one_pow] at h
      linarith [h ▸ hplus]
    have hm1 : 0 ≤ symmetricBlock c p.1.1 p.1.1 - 2 * symmetricBlock c p.1.1 p.1.2 +
        symmetricBlock c p.1.2 p.1.2 := by
      have h := hev (-1)
      have hsub_eq : Pi.single p.1.1 (1 : ℝ) + (-1 : ℝ) • Pi.single p.1.2 (1 : ℝ) =
          Pi.single p.1.1 (1 : ℝ) - Pi.single p.1.2 (1 : ℝ) := by
        funext k; simp; ring
      rw [hsub_eq] at h
      linarith [h ▸ hminus]
    have hd1 := hdiag p.1.1
    have hd2 := hdiag p.1.2
    rw [← symmetricBlock_apply_le c p]
    exact ⟨by linarith, by linarith⟩
  refine ne_of_lt (lt_of_le_of_lt (measure_mono hsub) ?_)
  rw [show (volume : Measure (SymVec n)) = Measure.pi (fun _ => volume) from rfl, Measure.pi_pi]
  exact ENNReal.prod_lt_top fun _ _ => by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top

private lemma volume_U_BE_eq_volume_K_BE (n : ℕ) : volume (U_BE n) = volume (K_BE n) := by
  have hle : volume (U_BE n) ≤ volume (K_BE n) :=
    measure_mono fun c hc => ⟨hc.1.posSemidef, hc.2.posSemidef⟩
  have hge_step : ∀ m : ℕ,
      ENNReal.ofReal ((1 - 1 / ((m : ℝ) + 2)) ^ Nat.choose (n + 1) 2) * volume (K_BE n) ≤
        volume (U_BE n) := by
    intro m
    set t : ℝ := 1 - 1 / ((m : ℝ) + 2)
    have ht0 : 0 < t := by
      have hm : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      have : 1 / ((m : ℝ) + 2) < 1 := by rw [div_lt_one hm]; linarith
      linarith
    have ht1 : t < 1 := by
      have hm : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      have : 0 < 1 / ((m : ℝ) + 2) := by positivity
      linarith
    have hsub : (fun x : SymVec n => t • x + ((1 - t) / 2) • oneVec n) '' K_BE n ⊆ U_BE n := by
      rintro _ ⟨x, hx, rfl⟩
      simp only [U_BE, Set.mem_setOf_eq, symmetricBlock_add, symmetricBlock_smul,
        symmetricBlock_oneVec]
      have hpos : ∀ M : Matrix (Fin n) (Fin n) ℝ, M.PosSemidef →
          (t • M + ((1 - t) / 2) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := by
        intro M hM
        refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun v hv => ?_⟩
        · rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
            Matrix.conjTranspose_smul, Matrix.conjTranspose_one, star_trivial, star_trivial,
            hM.isHermitian.eq]
        · rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
            dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
          have hMv := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 v
          have hv2 : 0 < star v ⬝ᵥ v := by
            have ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by by_contra h; push_neg at h; exact hv (funext h)
            simp only [star_trivial, dotProduct]
            exact Finset.sum_pos' (fun j _ => mul_self_nonneg (v j))
              ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
          have h1 : 0 ≤ t * (star v ⬝ᵥ M.mulVec v) := mul_nonneg (le_of_lt ht0) hMv
          have h2 : 0 < ((1 - t) / 2) * (star v ⬝ᵥ v) := mul_pos (by linarith) hv2
          linarith
      constructor
      · exact hpos (symmetricBlock x) hx.1
      · have heq : 1 - (t • symmetricBlock x + ((1 - t) / 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) =
            t • (1 - symmetricBlock x) + ((1 - t) / 2) • 1 := by
          ext i j; simp [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply]; ring
        rw [heq]
        exact hpos (1 - symmetricBlock x) hx.2
    calc ENNReal.ofReal (t ^ Nat.choose (n + 1) 2) * volume (K_BE n)
        = volume ((fun x : SymVec n => t • x + ((1 - t) / 2) • oneVec n) '' K_BE n) :=
          (volume_affine_image ht0 _ _).symm
      _ ≤ volume (U_BE n) := measure_mono hsub
  have htend_base : Filter.Tendsto (fun m : ℕ => (1 : ℝ) - 1 / ((m : ℝ) + 2))
      Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto (fun m : ℕ => (m : ℝ) + 2) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
    have h2 : Filter.Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 2)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop h1
    simpa using tendsto_const_nhds.sub h2
  have htend_pow : Filter.Tendsto
      (fun m : ℕ => ENNReal.ofReal ((1 - 1 / ((m : ℝ) + 2)) ^ Nat.choose (n + 1) 2) * volume (K_BE n))
      Filter.atTop (nhds (ENNReal.ofReal ((1 : ℝ) ^ Nat.choose (n + 1) 2) * volume (K_BE n))) := by
    refine ENNReal.Tendsto.mul_const ?_ (Or.inr (volume_K_BE_ne_top n))
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (htend_base.pow (Nat.choose (n + 1) 2))
  have hge : volume (K_BE n) ≤ volume (U_BE n) := by
    have hlim := le_of_tendsto htend_pow (Filter.Eventually.of_forall hge_step)
    simpa using hlim
  exact le_antisymm hle hge

private lemma volume_H_eq_scaled_U_BE (n : ℕ) :
    volume (OMA.S_mo_362150_c3.H n) =
      ENNReal.ofReal ((2 : ℝ) ^ Nat.choose (n + 1) 2) * volume (U_BE n) := by
  rw [volume_H_eq_volume_H_BE, H_BE_eq_image_K_BE,
    volume_affine_image (by norm_num : (0 : ℝ) < 2), volume_U_BE_eq_volume_K_BE]

/-! ### Congruence map and determinant on symmetric matrices (adapted from `mo-398216-c2`) -/

private def congMap {q : ℕ} (A : Matrix (Fin q) (Fin q) ℝ) : SymVec q →ₗ[ℝ] SymVec q where
  toFun h p := (Aᵀ * symmetricBlock h * A) p.1.1 p.1.2
  map_add' h₁ h₂ := by
    ext p; simp [symmetricBlock_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' r h := by
    ext p; simp [symmetricBlock_smul, Matrix.mul_smul, Matrix.smul_mul]

private lemma congMap_mul {q : ℕ} (A B : Matrix (Fin q) (Fin q) ℝ) :
    congMap (A * B) = (congMap B).comp (congMap A) := by
  refine LinearMap.ext fun h => funext fun p => ?_
  simp only [LinearMap.comp_apply, congMap, LinearMap.coe_mk, AddHom.coe_mk]
  have hsym : (Aᵀ * symmetricBlock h * A).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      (symmetricBlock_isSymm h).eq, Matrix.mul_assoc]
  rw [symmetricBlock_eq_of_isSymm hsym, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

private lemma symmetricBlock_congMap {q : ℕ} (A : Matrix (Fin q) (Fin q) ℝ) (u : SymVec q) :
    symmetricBlock (congMap A u) = Aᵀ * symmetricBlock u * A := by
  have hsym : (Aᵀ * symmetricBlock u * A).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul (Aᵀ * symmetricBlock u) A,
      Matrix.transpose_mul Aᵀ (symmetricBlock u), Matrix.transpose_transpose,
      (symmetricBlock_isSymm u).eq, Matrix.mul_assoc]
  exact symmetricBlock_eq_of_isSymm hsym

private lemma abs_det_congMap_diagonal {q : ℕ} (d : Fin q → ℝ) :
    |LinearMap.det (congMap (Matrix.diagonal d))| = |(Matrix.diagonal d).det| ^ (q + 1) := by
  let B := Pi.basisFun ℝ (BE q)
  rw [← LinearMap.det_toMatrix B]
  have hmat : LinearMap.toMatrix B B (congMap (Matrix.diagonal d)) =
      Matrix.diagonal (fun p : BE q => d p.1.1 * d p.1.2) := by
    ext p₁ p₂
    rw [LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr]
    simp only [congMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.diagonal_transpose,
      Matrix.mul_apply, Matrix.diagonal_apply, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      ite_mul, zero_mul, mul_ite, mul_zero, symmetricBlock, Matrix.of_apply, Pi.single_apply,
      Matrix.diagonal_apply]
    by_cases h : p₁ = p₂
    · subst h; simp [p₁.2]
    · rw [if_neg h]
      by_cases hle : p₁.1.1 ≤ p₁.1.2
      · have hne' : (⟨(p₁.1.1, p₁.1.2), hle⟩ : BE q) ≠ p₂ := fun heq => h (Subtype.ext (congrArg Subtype.val heq))
        have h1 : (p₁.1.1, p₁.1.2) ≠ p₂.1 := fun heq => hne' (Subtype.ext heq)
        simp [h1, Pi.single_apply, hne']
        intro hlt; exact (not_lt_of_ge p₁.2 hlt).elim
      · exact (hle p₁.2).elim
  rw [hmat, Matrix.det_diagonal, Matrix.det_diagonal]
  have hprod : ∏ p : BE q, d p.1.1 * d p.1.2 = (∏ i : Fin q, d i) ^ (q + 1) := by
    rw [Finset.prod_mul_distrib]
    have hc1 : ∏ p : BE q, d p.1.1 = ∏ i : Fin q, d i ^ (q - i.val) := by
      rw [← Finset.prod_fiberwise_of_maps_to (g := fun p : BE q => p.1.1) (fun _ _ => Finset.mem_univ _)]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hconst : ∏ p ∈ Finset.univ.filter (fun p : BE q => p.1.1 = i), d p.1.1 =
          ∏ _p ∈ Finset.univ.filter (fun p : BE q => p.1.1 = i), d i :=
        Finset.prod_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
      rw [hconst, Finset.prod_const]
      congr 1
      have hcard : (Finset.univ.filter (fun p : BE q => p.1.1 = i)).card =
          (Finset.Ici i).card :=
        Finset.card_bij (fun p _ => p.1.2)
          (fun p hp => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp; exact Finset.mem_Ici.mpr (hp ▸ p.2))
          (fun p₁ hp₁ p₂ hp₂ he => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
            exact Subtype.ext (Prod.ext (hp₁.trans hp₂.symm) he))
          (fun j hj => ⟨⟨(i, j), Finset.mem_Ici.mp hj⟩, by simp, rfl⟩)
      rw [hcard, Fin.card_Ici]
    have hc2 : ∏ p : BE q, d p.1.2 = ∏ i : Fin q, d i ^ (i.val + 1) := by
      rw [← Finset.prod_fiberwise_of_maps_to (g := fun p : BE q => p.1.2) (fun _ _ => Finset.mem_univ _)]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hconst : ∏ p ∈ Finset.univ.filter (fun p : BE q => p.1.2 = i), d p.1.2 =
          ∏ _p ∈ Finset.univ.filter (fun p : BE q => p.1.2 = i), d i :=
        Finset.prod_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
      rw [hconst, Finset.prod_const]
      congr 1
      have hcard : (Finset.univ.filter (fun p : BE q => p.1.2 = i)).card =
          (Finset.Iic i).card :=
        Finset.card_bij (fun p _ => p.1.1)
          (fun p hp => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp; exact Finset.mem_Iic.mpr (hp ▸ p.2))
          (fun p₁ hp₁ p₂ hp₂ he => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
            exact Subtype.ext (Prod.ext he (hp₁.trans hp₂.symm)))
          (fun j hj => ⟨⟨(j, i), Finset.mem_Iic.mp hj⟩, by simp, rfl⟩)
      rw [hcard, Fin.card_Iic]
    rw [hc1, hc2, ← Finset.prod_mul_distrib, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_add, show q - i.val + (i.val + 1) = q + 1 by omega]
  rw [hprod, abs_pow]

private lemma abs_det_congMap_posDef {q : ℕ} {A : Matrix (Fin q) (Fin q) ℝ} (hA : A.PosDef) :
    |LinearMap.det (congMap A)| = A.det ^ (q + 1) := by
  have hH := hA.isHermitian
  let Q : Matrix (Fin q) (Fin q) ℝ := hH.eigenvectorUnitary
  let d : Fin q → ℝ := hH.eigenvalues
  have hspec : A = Q * Matrix.diagonal d * Qᵀ := by
    simpa [Q, d, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hH.spectral_theorem
  have hQ2 : Qᵀ * Q = 1 := by
    simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hdetA : A.det = (Matrix.diagonal d).det := by
    rw [hspec, Matrix.det_mul, Matrix.det_mul, mul_comm _ (Qᵀ).det, ← mul_assoc,
      ← Matrix.det_mul, hQ2, Matrix.det_one, one_mul]
  have hQinv : (congMap Q).comp (congMap Qᵀ) = LinearMap.id := by
    rw [← congMap_mul, hQ2]
    refine LinearMap.ext fun h => funext fun p => ?_
    simp [congMap, symmetricBlock_apply_le]
  have hQdet : LinearMap.det (congMap Q) * LinearMap.det (congMap Qᵀ) = 1 := by
    rw [← LinearMap.det_comp, hQinv, LinearMap.det_id]
  have hstep : |LinearMap.det (congMap A)| = |A.det| ^ (q + 1) := by
    calc |LinearMap.det (congMap A)|
        = |LinearMap.det (congMap (Q * Matrix.diagonal d * Qᵀ))| := by rw [← hspec]
      _ = |LinearMap.det (congMap Qᵀ) * LinearMap.det (congMap (Matrix.diagonal d)) *
            LinearMap.det (congMap Q)| := by
          rw [congMap_mul, congMap_mul, LinearMap.det_comp, LinearMap.det_comp, mul_assoc]
      _ = |(LinearMap.det (congMap Q) * LinearMap.det (congMap Qᵀ)) *
            LinearMap.det (congMap (Matrix.diagonal d))| := by ring_nf
      _ = |LinearMap.det (congMap (Matrix.diagonal d))| := by rw [hQdet, one_mul]
      _ = |A.det| ^ (q + 1) := by rw [abs_det_congMap_diagonal, ← hdetA]
  rwa [abs_of_pos hA.det_pos] at hstep

private lemma posDef_cong {q : ℕ} {A M : Matrix (Fin q) (Fin q) ℝ}
    (hA : IsUnit A.det) (hM : M.PosDef) :
    (Aᵀ * M * A).PosDef := by
  have hMsym : Mᵀ = M := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hM.isHermitian.eq
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul (Aᵀ * M) A, Matrix.transpose_mul Aᵀ M, Matrix.transpose_transpose,
      hMsym]; simp only [Matrix.mul_assoc], fun z hz => ?_⟩
  have hw : A.mulVec z ≠ 0 := by
    intro h0; apply hz
    calc z = (A⁻¹ * A).mulVec z := by rw [Matrix.nonsing_inv_mul _ hA, Matrix.one_mulVec]
      _ = A⁻¹.mulVec (A.mulVec z) := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by simp [h0]
  have hq : star z ⬝ᵥ (Aᵀ * M * A).mulVec z =
      star (A.mulVec z) ⬝ᵥ M.mulVec (A.mulVec z) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    congr 1; funext i; simp [star_trivial, Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
  rw [hq]
  exact (Matrix.posDef_iff_dotProduct_mulVec.mp hM).2 hw

private lemma volume_interval_posDef {n : ℕ} {S : SymVec n} (hS : S ∈ posDefSet n) :
    volume {U : SymVec n | U ∈ posDefSet n ∧ S - U ∈ posDefSet n} =
      ENNReal.ofReal ((symmetricBlock S).det ^ (((n : ℝ) + 1) / 2)) * volume (U_BE n) := by
  have hSh := hS.isHermitian
  let Q : Matrix (Fin n) (Fin n) ℝ := hSh.eigenvectorUnitary
  let d : Fin n → ℝ := hSh.eigenvalues
  have hd_pos : ∀ i : Fin n, 0 < d i := hS.eigenvalues_pos
  have hQ1 : Q * Qᵀ = 1 := by
    simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hSh.eigenvectorUnitary
  have hQ2 : Qᵀ * Q = 1 := by
    simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hSh.eigenvectorUnitary
  have hspec : symmetricBlock S = Q * Matrix.diagonal d * Qᵀ := by
    simpa [Q, d, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hSh.spectral_theorem
  let A : Matrix (Fin n) (Fin n) ℝ :=
    Q * Matrix.diagonal (fun i => Real.sqrt (d i)) * Qᵀ
  have hA_sym : Aᵀ = A := by
    simp only [A, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc]
  have hA_pos : A.PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hA_sym,
      fun x hx => ?_⟩
    have hw : Qᵀ.mulVec x ≠ 0 := by
      intro h0; apply hx
      calc x = (Q * Qᵀ).mulVec x := by rw [hQ1, Matrix.one_mulVec]
        _ = Q.mulVec (Qᵀ.mulVec x) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by simp [h0]
    have heq : star x ⬝ᵥ A.mulVec x =
        ∑ i : Fin n, Real.sqrt (d i) * (Qᵀ.mulVec x i) ^ 2 := by
      have : A.mulVec x = Q.mulVec ((Matrix.diagonal fun i => Real.sqrt (d i)).mulVec (Qᵀ.mulVec x)) := by
        dsimp only [A]; rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      rw [this, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      simp only [star_trivial, dotProduct, Matrix.mulVec_diagonal, sq]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [heq]
    have hpos : ∃ i : Fin n, Qᵀ.mulVec x i ≠ 0 := by
      by_contra h; push_neg at h; exact hw (funext h)
    rcases hpos with ⟨i, hi⟩
    exact Finset.sum_pos' (fun j _ => mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))
      ⟨i, Finset.mem_univ i, mul_pos (Real.sqrt_pos.mpr (hd_pos i)) (sq_pos_of_ne_zero hi)⟩
  have hAA : A * A = symmetricBlock S := by
    have hdiag : Matrix.diagonal (fun i => Real.sqrt (d i)) *
        Matrix.diagonal (fun i => Real.sqrt (d i)) = Matrix.diagonal d := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; funext i; exact Real.mul_self_sqrt (le_of_lt (hd_pos i))
    calc A * A
        = Q * Matrix.diagonal (fun i => Real.sqrt (d i)) * (Qᵀ * Q) *
            Matrix.diagonal (fun i => Real.sqrt (d i)) * Qᵀ := by simp only [A, Matrix.mul_assoc]
      _ = Q * (Matrix.diagonal (fun i => Real.sqrt (d i)) *
            Matrix.diagonal (fun i => Real.sqrt (d i))) * Qᵀ := by
          rw [hQ2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = symmetricBlock S := by rw [hdiag, ← hspec]
  have hdet_pow : A.det ^ (n + 1) = (symmetricBlock S).det ^ (((n : ℝ) + 1) / 2) := by
    have hdetS : (symmetricBlock S).det = A.det ^ 2 := by
      rw [← hAA, Matrix.det_mul, sq]
    rw [hdetS, ← Real.rpow_natCast A.det 2, ← Real.rpow_mul (le_of_lt hA_pos.det_pos),
      show ((2 : ℕ) : ℝ) * (((n : ℝ) + 1) / 2) = ((n + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  have hAunit : IsUnit A.det := isUnit_iff_ne_zero.mpr (ne_of_gt hA_pos.det_pos)
  have hAinv_unit : IsUnit (A⁻¹).det := by
    rw [Matrix.det_nonsing_inv]
    exact hAunit.ringInverse
  have himg : (congMap A) '' U_BE n = {U : SymVec n | U ∈ posDefSet n ∧ S - U ∈ posDefSet n} := by
    ext U; constructor
    · rintro ⟨X, hX, rfl⟩
      simp only [posDefSet, Set.mem_setOf_eq, symmetricBlock_sub, symmetricBlock_congMap]
      constructor
      · exact posDef_cong hAunit hX.1
      · have hsub : symmetricBlock S - Aᵀ * symmetricBlock X * A =
            Aᵀ * (1 - symmetricBlock X) * A := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hA_sym, hAA]
        rw [hsub]
        exact posDef_cong hAunit hX.2
    · rintro ⟨hU, hSU⟩
      refine ⟨congMap A⁻¹ U, ?_, ?_⟩
      · simp only [U_BE, Set.mem_setOf_eq, symmetricBlock_congMap]
        constructor
        · exact posDef_cong hAinv_unit hU
        · have hsub : (1 : Matrix (Fin n) (Fin n) ℝ) - (A⁻¹)ᵀ * symmetricBlock U * A⁻¹ =
              (A⁻¹)ᵀ * (symmetricBlock S - symmetricBlock U) * A⁻¹ := by
            have h1 : (A⁻¹)ᵀ * symmetricBlock S * A⁻¹ = 1 := by
              rw [← hAA, ← Matrix.mul_assoc,
                show (A⁻¹)ᵀ = A⁻¹ by
                  rw [Matrix.transpose_nonsing_inv, hA_sym],
                Matrix.nonsing_inv_mul _ hAunit, Matrix.one_mul,
                Matrix.mul_nonsing_inv _ hAunit]
            rw [Matrix.mul_sub, Matrix.sub_mul, h1]
          rw [hsub]
          have hSU' : (symmetricBlock S - symmetricBlock U).PosDef := by
            simpa [posDefSet, symmetricBlock_sub] using hSU
          exact posDef_cong hAinv_unit hSU'
      · have h1 := congrFun (congrArg DFunLike.coe (congMap_mul A⁻¹ A)) U
        rw [Matrix.nonsing_inv_mul _ hAunit] at h1
        change congMap A (congMap A⁻¹ U) = U
        rw [← LinearMap.comp_apply, ← h1]
        funext p; simp [congMap, symmetricBlock_apply_le]
  have hinj : Set.InjOn (congMap A) (U_BE n) := by
    intro u₁ _ u₂ _ he
    have h1 : congMap A⁻¹ (congMap A u₁) = congMap A⁻¹ (congMap A u₂) := congrArg _ he
    have h2 : ∀ u : SymVec n, congMap A⁻¹ (congMap A u) = u := fun u => by
      have hc := congrFun (congrArg DFunLike.coe (congMap_mul A A⁻¹)) u
      rw [Matrix.mul_nonsing_inv _ hAunit] at hc
      rw [← LinearMap.comp_apply, ← hc]
      funext p; simp [congMap, symmetricBlock_apply_le]
    rwa [h2, h2] at h1
  rw [← himg, ← setLIntegral_one]
  change ∫⁻ _ in (LinearMap.toContinuousLinearMap (congMap A)) '' U_BE n, (1 : ℝ≥0∞) ∂volume = _
  rw [MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    (isOpen_U_BE n).measurableSet
    (fun u _ => (LinearMap.toContinuousLinearMap (congMap A)).hasFDerivAt.hasFDerivWithinAt)
    hinj]
  simp only [mul_one, setLIntegral_const]
  change ENNReal.ofReal |LinearMap.det (congMap A)| * volume (U_BE n) = _
  rw [abs_det_congMap_posDef hA_pos, hdet_pow]

/-! ### Multivariate Gamma integral via Cholesky decomposition (adapted from `mo-398216-c2`) -/

private lemma det_of_isLowerTri {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (hlow : ∀ i j : Fin m, i < j → M i j = 0) :
    M.det = ∏ i : Fin m, M i i := by
  rw [Matrix.det_apply]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin m))]
  · simp
  · intro σ _ hσ
    have hterm : ∏ j : Fin m, M (σ j) j = 0 := by
      have : ∃ j : Fin m, σ j < j := by
        by_contra hall2; push Not at hall2
        have hsum : ∑ j : Fin m, (σ j).val = ∑ j : Fin m, j.val := Equiv.sum_comp σ (fun k => k.val)
        have heq : ∀ j : Fin m, (σ j).val = j.val := fun j => by
          by_contra hne
          have hlt : j.val < (σ j).val := lt_of_le_of_ne (hall2 j) (Ne.symm hne)
          have hls := Finset.sum_lt_sum (s := Finset.univ) (f := fun k : Fin m => k.val)
            (g := fun k : Fin m => (σ k).val) (fun k _ => hall2 k) ⟨j, Finset.mem_univ j, hlt⟩
          omega
        exact hσ (Equiv.ext fun j => Fin.ext (heq j))
      rcases this with ⟨j, hj⟩
      exact Finset.prod_eq_zero (Finset.mem_univ j) (hlow _ _ hj)
    simp [hterm]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma lintegral_gaussian_real :
    ∫⁻ r : ℝ, ENNReal.ofReal (Real.exp (-r ^ 2)) ∂volume = ENNReal.ofReal (Real.sqrt Real.pi) := by
  have hint : Integrable (fun r : ℝ => Real.exp (-r ^ 2)) volume := by
    simpa using integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 by norm_num)
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun r => le_of_lt (Real.exp_pos _))]
  congr 1
  simpa using integral_gaussian (1 : ℝ)

private lemma lintegral_rpow_exp_neg_sq {z : ℝ} (hz : 0 < z) :
    ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (2 * r ^ (2 * z - 1) * Real.exp (-r ^ 2)) ∂volume =
      ENNReal.ofReal (Real.Gamma z) := by
  let g : ℝ → ℝ≥0∞ := fun u => ENNReal.ofReal (u ^ (z - 1) * Real.exp (-u))
  have hsq_eq :
      ∫⁻ u in Set.Ioi (0 : ℝ), g u ∂volume =
        ∫⁻ r in Set.Ioi (0 : ℝ),
          ENNReal.ofReal |2 * r| * g (r ^ 2) ∂volume := by
    have himg : (fun r : ℝ => r ^ 2) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
      ext u; constructor
      · rintro ⟨r, hr, rfl⟩; exact sq_pos_of_pos (Set.mem_Ioi.mp hr)
      · intro hu; exact ⟨Real.sqrt u, Real.sqrt_pos.mpr hu, Real.sq_sqrt (le_of_lt hu)⟩
    rw [← himg]
    have h := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
      measurableSet_Ioi
      (f' := fun r => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (2 * r))
      (fun r _ => by
        have hd : HasDerivAt (fun t : ℝ => t ^ 2) (2 * r) r := by
          simpa [pow_one] using hasDerivAt_pow 2 r
        exact hd.hasFDerivAt.hasFDerivWithinAt)
      (fun r₁ hr₁ r₂ hr₂ he => by
        have h1 : 0 < r₁ := Set.mem_Ioi.mp hr₁
        have h2 : 0 < r₂ := Set.mem_Ioi.mp hr₂
        nlinarith)
      g
    rw [h, himg]
    refine setLIntegral_congr_fun (measurableSet_Ioi (a := (0 : ℝ))) fun r _ => ?_
    have hdet : (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (2 * r)).det = 2 * r := by
      let b1 : Module.Basis Unit ℝ ℝ := Module.Basis.singleton Unit ℝ
      change LinearMap.det (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (2 * r) : ℝ →ₗ[ℝ] ℝ) = 2 * r
      rw [← LinearMap.det_toMatrix b1, Matrix.det_unique]
      simp [b1, LinearMap.toMatrix_apply]
    rw [hdet]
  have hval : ∫⁻ r in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (2 * r ^ (2 * z - 1) * Real.exp (-r ^ 2)) ∂volume =
      ∫⁻ u in Set.Ioi (0 : ℝ), g u ∂volume := by
    rw [hsq_eq]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hrpos : 0 < r := hr
    simp only [g, abs_of_pos (by positivity : 0 < 2 * r),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * r)]
    congr 1
    rw [show (r ^ 2) ^ (z - 1) = r ^ (2 * z - 2) by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_mul (le_of_lt hrpos)]; ring_nf]
    rw [show 2 * r * (r ^ (2 * z - 2) * Real.exp (-r ^ 2)) =
        2 * (r ^ (1 : ℝ) * r ^ (2 * z - 2)) * Real.exp (-r ^ 2) by rw [Real.rpow_one]; ring,
      ← Real.rpow_add hrpos, show (1 : ℝ) + (2 * z - 2) = 2 * z - 1 by ring]
  rw [hval]
  have hint : IntegrableOn (fun u : ℝ => u ^ (z - 1) * Real.exp (-u)) (Set.Ioi 0) volume := by
    by_contra hni
    have h0 : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * u ^ (z - 1) = 0 :=
      MeasureTheory.integral_undef (fun hi => hni (hi.congr (Filter.Eventually.of_forall fun u => mul_comm _ _)))
    exact ne_of_gt (Real.Gamma_pos_of_pos hz) (by rw [Real.Gamma_eq_integral hz, h0])
  have hre : ∫ u in Set.Ioi (0 : ℝ), u ^ (z - 1) * Real.exp (-u) = Real.Gamma z := by
    rw [Real.Gamma_eq_integral hz]
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ => mul_comm _ _
  rw [← hre]
  exact (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => by
      have : 0 < u := hu; positivity)).symm

private lemma lintegral_pi_prod_fin : ∀ (n : ℕ) (g : Fin n → ℝ → ℝ≥0∞),
    (∀ i, Measurable (g i)) →
    ∫⁻ y : Fin n → ℝ, ∏ i : Fin n, g i (y i) ∂volume = ∏ i : Fin n, ∫⁻ r : ℝ, g i r ∂volume
  | 0, _, _ => by
    simp [show (volume : Measure (Fin 0 → ℝ)) = Measure.pi (fun _ => volume) from rfl, Measure.pi_univ]
  | n + 1, g, hg => by
    let mp2 := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have h2 : ∫⁻ y : Fin (n + 1) → ℝ, ∏ j : Fin (n + 1), g j (y j) ∂volume =
        ∫⁻ p : ℝ × (Fin n → ℝ), g 0 p.1 * ∏ j : Fin n, g j.succ (p.2 j) ∂(volume.prod volume) := by
      have hm := mp2.lintegral_comp_emb (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).measurableEmbedding
        (fun p : ℝ × (Fin n → ℝ) => g 0 p.1 * ∏ j : Fin n, g j.succ (p.2 j))
      rw [show (volume : Measure (ℝ × (Fin n → ℝ))) = volume.prod volume from rfl] at hm
      rw [← hm]
      refine lintegral_congr fun y => ?_
      rw [Fin.prod_univ_succ]
      rfl
    have hprod_meas : Measurable (fun z : Fin n → ℝ => ∏ j : Fin n, g j.succ (z j)) :=
      Finset.measurable_prod _ fun j _ => (hg j.succ).comp (measurable_pi_apply j)
    have h3 : ∫⁻ p : ℝ × (Fin n → ℝ), g 0 p.1 * ∏ j : Fin n, g j.succ (p.2 j) ∂(volume.prod volume) =
        (∫⁻ r : ℝ, g 0 r ∂volume) * ∫⁻ z : Fin n → ℝ, ∏ j : Fin n, g j.succ (z j) ∂volume :=
      lintegral_prod_mul (hg 0).aemeasurable hprod_meas.aemeasurable
    rw [h2, h3, lintegral_pi_prod_fin n (fun j => g j.succ) (fun j => hg j.succ), Fin.prod_univ_succ]

private lemma lintegral_pi_prod {ι : Type*} [Fintype ι] (f : ι → ℝ → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : ι → ℝ, ∏ i : ι, f i (x i) ∂volume = ∏ i : ι, ∫⁻ r : ℝ, f i r ∂volume := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let mp := volume_measurePreserving_piCongrLeft (fun _ : Fin (Fintype.card ι) => ℝ) e
  have h1 : ∫⁻ x : ι → ℝ, ∏ i : ι, f i (x i) ∂volume =
      ∫⁻ y : Fin (Fintype.card ι) → ℝ, ∏ j : Fin (Fintype.card ι), f (e.symm j) (y j) ∂volume := by
    have hm := mp.lintegral_comp_emb (MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card ι) => ℝ) e).measurableEmbedding
      (fun y : Fin (Fintype.card ι) → ℝ => ∏ j : Fin (Fintype.card ι), f (e.symm j) (y j))
    rw [← hm]
    refine lintegral_congr fun x => ?_
    rw [← Equiv.prod_comp e.symm (fun i => f i (x i))]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_eq_cast, e]
  rw [h1, lintegral_pi_prod_fin _ (fun j => f (e.symm j)) (fun j => hf (e.symm j))]
  exact Equiv.prod_comp e.symm (fun i => ∫⁻ r : ℝ, f i r ∂volume)

private def upperMat {q : ℕ} (R : SymVec q) : Matrix (Fin q) (Fin q) ℝ :=
  Matrix.of fun i j => if h : i ≤ j then R ⟨(i, j), h⟩ else 0

private def cholMap {q : ℕ} (R : SymVec q) : SymVec q :=
  fun p => ((upperMat R)ᵀ * upperMat R) p.1.1 p.1.2

private def cholDom (q : ℕ) : Set (SymVec q) :=
  {R | ∀ i : Fin q, 0 < R ⟨(i, i), le_rfl⟩}

private lemma cholDom_isOpen (q : ℕ) : IsOpen (cholDom q) := by
  have : cholDom q = ⋂ i : Fin q, {R : SymVec q | 0 < R ⟨(i, i), le_rfl⟩} := by
    ext R; simp [cholDom]
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply _)

private lemma upperMat_det {q : ℕ} (R : SymVec q) :
    (upperMat R).det = ∏ i : Fin q, R ⟨(i, i), le_rfl⟩ := by
  have hlow : (upperMat R)ᵀ.det = ∏ i : Fin q, (upperMat R)ᵀ i i :=
    det_of_isLowerTri _ fun i j hij => by
      simp [upperMat, not_le_of_gt hij]
  rw [← Matrix.det_transpose (upperMat R), hlow]
  refine Finset.prod_congr rfl fun i _ => by simp [upperMat]

private lemma cholMap_symm_eq {q : ℕ} (R : SymVec q) :
    symmetricBlock (cholMap R) = (upperMat R)ᵀ * upperMat R := by
  refine symmetricBlock_eq_of_isSymm ?_
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]

private lemma cholMap_posDef {q : ℕ} {R : SymVec q} (hR : R ∈ cholDom q) :
    (symmetricBlock (cholMap R)).PosDef := by
  rw [cholMap_symm_eq]
  have hdet : (upperMat R).det ≠ 0 := by
    rw [upperMat_det]; exact ne_of_gt (Finset.prod_pos fun i _ => hR i)
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_transpose], fun x hx => ?_⟩
  have hne : (upperMat R).mulVec x ≠ 0 := by
    intro h0; apply hx
    have hunit : IsUnit (upperMat R).det := isUnit_iff_ne_zero.mpr hdet
    calc x = (1 : Matrix (Fin q) (Fin q) ℝ).mulVec x := (Matrix.one_mulVec x).symm
      _ = ((upperMat R)⁻¹ * upperMat R).mulVec x := by rw [Matrix.nonsing_inv_mul _ hunit]
      _ = (upperMat R)⁻¹.mulVec ((upperMat R).mulVec x) := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by simp [h0]
  have heq : star x ⬝ᵥ ((upperMat R)ᵀ * upperMat R).mulVec x =
      ∑ i : Fin q, ((upperMat R).mulVec x i) ^ 2 := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    simp [dotProduct, sq]
  rw [heq]
  have hpos : ∃ i : Fin q, (upperMat R).mulVec x i ≠ 0 := by
    by_contra h; push_neg at h; exact hne (funext h)
  rcases hpos with ⟨i, hi⟩
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩

private lemma cholMap_entry {q : ℕ} (R : SymVec q) (p : BE q) :
    cholMap R p =
      ∑ k : Fin q, if h : k ≤ p.1.1 then
        R ⟨(k, p.1.1), h⟩ * R ⟨(k, p.1.2), h.trans p.2⟩ else 0 := by
  simp only [cholMap, Matrix.mul_apply, Matrix.transpose_apply, upperMat, Matrix.of_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : k ≤ p.1.1
  · simp [h, h.trans p.2]
  · simp [h]

private lemma cholMap_injOn (q : ℕ) : Set.InjOn (cholMap (q := q)) (cholDom q) := by
  intro R₁ hR₁ R₂ hR₂ heq
  have hrow : ∀ m : ℕ, ∀ i : Fin q, i.val < m → ∀ j : Fin q, ∀ hij : i ≤ j,
      R₁ ⟨(i, j), hij⟩ = R₂ ⟨(i, j), hij⟩ := by
    intro m
    induction m with
    | zero => intro i hi; omega
    | succ m ih =>
      intro i hi j hij
      by_cases hlt : i.val < m
      · exact ih i hlt j hij
      · have hival : i.val = m := by omega
        have hsum_eq : ∀ R : SymVec q,
            cholMap R ⟨(i, j), hij⟩ =
              (∑ k ∈ Finset.univ.filter (fun k : Fin q => k < i),
                if h : k ≤ i then R ⟨(k, i), h⟩ * R ⟨(k, j), h.trans hij⟩ else 0) +
              R ⟨(i, i), le_rfl⟩ * R ⟨(i, j), hij⟩ := by
          intro R
          rw [cholMap_entry]
          have huniv : (Finset.univ : Finset (Fin q)) =
              insert i (Finset.univ.filter (fun k : Fin q => k < i) ∪
                        Finset.univ.filter (fun k : Fin q => i < k)) := by
            ext k; rcases lt_trichotomy k i with hlt | heq | hgt
            · simp [hlt, ne_of_lt hlt]
            · simp [heq]
            · simp [hgt, ne_of_gt hgt]
          conv_lhs => rw [huniv]
          rw [Finset.sum_insert (by simp),
              Finset.sum_union (Finset.disjoint_left.mpr fun k h1 h2 => by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; exact lt_asymm h1 h2)]
          have hgt : ∑ k ∈ Finset.univ.filter (fun k : Fin q => i < k),
              (if h : k ≤ i then R ⟨(k, i), h⟩ * R ⟨(k, j), h.trans hij⟩ else 0) = 0 :=
            Finset.sum_eq_zero fun k hk => dif_neg (not_le_of_gt (Finset.mem_filter.mp hk).2)
          rw [hgt, add_zero, dif_pos le_rfl, add_comm]
        have hprev :
            (∑ k ∈ Finset.univ.filter (fun k : Fin q => k < i),
              if h : k ≤ i then R₁ ⟨(k, i), h⟩ * R₁ ⟨(k, j), h.trans hij⟩ else 0) =
            (∑ k ∈ Finset.univ.filter (fun k : Fin q => k < i),
              if h : k ≤ i then R₂ ⟨(k, i), h⟩ * R₂ ⟨(k, j), h.trans hij⟩ else 0) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hki : k < i := (Finset.mem_filter.mp hk).2
          have hkm : k.val < m := by omega
          simp only [dif_pos (le_of_lt hki)]
          rw [ih k hkm i (le_of_lt hki), ih k hkm j ((le_of_lt hki).trans hij)]
        have hc := congrFun heq ⟨(i, j), hij⟩
        rw [hsum_eq R₁, hsum_eq R₂, hprev] at hc
        have hmul : R₁ ⟨(i, i), le_rfl⟩ * R₁ ⟨(i, j), hij⟩ =
            R₂ ⟨(i, i), le_rfl⟩ * R₂ ⟨(i, j), hij⟩ := add_left_cancel hc
        have hdiag : R₁ ⟨(i, i), le_rfl⟩ = R₂ ⟨(i, i), le_rfl⟩ := by
          have hcd := congrFun heq ⟨(i, i), le_rfl⟩
          have hprevd :
              (∑ k ∈ Finset.univ.filter (fun k : Fin q => k < i),
                if h : k ≤ i then R₁ ⟨(k, i), h⟩ * R₁ ⟨(k, i), h⟩ else 0) =
              (∑ k ∈ Finset.univ.filter (fun k : Fin q => k < i),
                if h : k ≤ i then R₂ ⟨(k, i), h⟩ * R₂ ⟨(k, i), h⟩ else 0) := by
            refine Finset.sum_congr rfl fun k hk => ?_
            have hki : k < i := (Finset.mem_filter.mp hk).2
            have hkm : k.val < m := by omega
            simp only [dif_pos (le_of_lt hki)]
            rw [ih k hkm i (le_of_lt hki)]
          have hcd' : cholMap R₁ ⟨(i, i), le_rfl⟩ = cholMap R₂ ⟨(i, i), le_rfl⟩ := hcd
          have hsum_d : ∀ R : SymVec q,
              cholMap R ⟨(i, i), le_rfl⟩ =
                (∑ k ∈ Finset.univ.filter (fun k : Fin q => k < i),
                  if h : k ≤ i then R ⟨(k, i), h⟩ * R ⟨(k, i), h⟩ else 0) +
                R ⟨(i, i), le_rfl⟩ * R ⟨(i, i), le_rfl⟩ := fun R => by
            rw [cholMap_entry]
            have huniv : (Finset.univ : Finset (Fin q)) =
                insert i (Finset.univ.filter (fun k : Fin q => k < i) ∪
                          Finset.univ.filter (fun k : Fin q => i < k)) := by
              ext k; rcases lt_trichotomy k i with hlt | heq | hgt
              · simp [hlt, ne_of_lt hlt]
              · simp [heq]
              · simp [hgt, ne_of_gt hgt]
            conv_lhs => rw [huniv]
            rw [Finset.sum_insert (by simp),
                Finset.sum_union (Finset.disjoint_left.mpr fun k h1 h2 => by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; exact lt_asymm h1 h2)]
            have hgt : ∑ k ∈ Finset.univ.filter (fun k : Fin q => i < k),
                (if h : k ≤ i then R ⟨(k, i), h⟩ * R ⟨(k, i), h⟩ else 0) = 0 :=
              Finset.sum_eq_zero fun k hk => dif_neg (not_le_of_gt (Finset.mem_filter.mp hk).2)
            rw [hgt, add_zero, dif_pos le_rfl, add_comm]
          rw [hsum_d R₁, hsum_d R₂, hprevd] at hcd'
          have hsq : R₁ ⟨(i, i), le_rfl⟩ ^ 2 = R₂ ⟨(i, i), le_rfl⟩ ^ 2 := by
            simpa [sq] using add_left_cancel hcd'
          nlinarith [hR₁ i, hR₂ i]
        rw [hdiag] at hmul
        exact mul_left_cancel₀ (ne_of_gt (hR₂ i)) hmul
  funext ⟨⟨i, j⟩, hij⟩
  exact hrow q i i.isLt j hij

private lemma cholMap_image (q : ℕ) :
    cholMap '' cholDom q = posDefSet q := by
  ext c; constructor
  · rintro ⟨R, hR, rfl⟩; exact cholMap_posDef hR
  · intro hc
    induction q with
    | zero => exact ⟨fun p => p.1.1.elim0, fun i => i.elim0, funext fun p => p.1.1.elim0⟩
    | succ q ih =>
      set T := symmetricBlock c
      have h00 : 0 < T 0 0 := by
        have hp := (Matrix.posDef_iff_dotProduct_mulVec.mp hc).2 (x := Pi.single 0 1)
          (fun h => by have := congrFun h 0; norm_num at this)
        simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using hp
      let r00 : ℝ := Real.sqrt (T 0 0)
      have hr00 : 0 < r00 := Real.sqrt_pos.mpr h00
      let v : Fin q → ℝ := fun j => T 0 j.succ / r00
      let c' : SymVec q := fun p => T p.1.1.succ p.1.2.succ - v p.1.1 * v p.1.2
      have hT'_pos : (symmetricBlock c').PosDef := by
        have hTsymm := symmetricBlock_isSymm c
        refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨symmetricBlock_isHermitian c', fun x hx => ?_⟩
        let z : Fin (q + 1) → ℝ := Fin.cons (-(∑ j : Fin q, v j * x j) / r00) x
        have hz : z ≠ 0 := fun h0 => hx (funext fun (j : Fin q) => by simpa [z] using congrFun h0 j.succ)
        have hp := (Matrix.posDef_iff_dotProduct_mulVec.mp hc).2 hz
        have heq : star z ⬝ᵥ T.mulVec z = star x ⬝ᵥ (symmetricBlock c').mulVec x := by
          have hsym_v : ∀ j : Fin q, T j.succ 0 = T 0 j.succ := fun j =>
            congrFun (congrFun hTsymm 0) j.succ
          have hsym_b : ∀ i j : Fin q, symmetricBlock c' i j = T i.succ j.succ - v i * v j := by
            intro i j; simp only [symmetricBlock, Matrix.of_apply, c']
            by_cases h : i ≤ j
            · simp [h]
            · simp only [dif_neg h]
              have hst := congrFun (congrFun hTsymm.eq j.succ) i.succ
              simp only [Matrix.transpose_apply] at hst
              simp only [T]; rw [← hst]; ring
          simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_succ, z,
            Fin.cons_zero, Fin.cons_succ, hsym_v, hsym_b]
          have hsq0 : r00 ^ 2 = T 0 0 := Real.sq_sqrt (le_of_lt h00)
          have hTv : ∀ j : Fin q, T 0 j.succ = r00 * v j := fun j => by
            simp only [v]; exact (mul_div_cancel₀ _ hr00.ne').symm
          simp_rw [hTv]
          rw [show T 0 0 = r00 ^ 2 from hsq0.symm]
          have hL :
              -(∑ j, v j * x j) / r00 * (r00 ^ 2 * (-(∑ j, v j * x j) / r00) + ∑ j, r00 * v j * x j) +
                ∑ i, x i * (r00 * v i * (-(∑ j, v j * x j) / r00) + ∑ j, T i.succ j.succ * x j) =
              (∑ i, ∑ j, x i * T i.succ j.succ * x j) - (∑ j, v j * x j) ^ 2 := by
            have h1 : r00 ^ 2 * (-(∑ j, v j * x j) / r00) + ∑ j, r00 * v j * x j = 0 := by
              have : ∑ j, r00 * v j * x j = r00 * ∑ j, v j * x j := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
              rw [this]; field_simp [hr00.ne']; ring
            rw [h1, mul_zero, zero_add]
            simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
            have h2 : ∑ i, x i * (r00 * v i * (-(∑ j, v j * x j) / r00)) = -(∑ j, v j * x j) ^ 2 := by
              have : ∀ i, x i * (r00 * v i * (-(∑ j, v j * x j) / r00)) =
                  (v i * x i) * -(∑ j, v j * x j) := fun i => by field_simp [hr00.ne']
              simp_rw [this, ← Finset.sum_mul]; ring
            have h3 : (∑ i, ∑ j, x i * (T i.succ j.succ * x j)) =
                ∑ i, ∑ j, x i * T i.succ j.succ * x j :=
              Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm
            rw [h2, h3]; ring
          have hR : ∑ i, x i * ∑ j, (T i.succ j.succ - v i * v j) * x j =
              (∑ i, ∑ j, x i * T i.succ j.succ * x j) - (∑ j, v j * x j) ^ 2 := by
            simp_rw [sub_mul, Finset.sum_sub_distrib, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
            congr 1
            · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
            · rw [sq, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ => by ring
          rw [hL, hR]
        rwa [← heq]
      rcases ih c' hT'_pos with ⟨R', hR', hR'eq⟩
      let R : SymVec (q + 1) := fun p =>
        Fin.cases (fun j _ => Fin.cases r00 (fun j' => v j') j)
          (fun i j hij =>
            Fin.cases (fun h => (not_le_of_gt (Fin.succ_pos i) h).elim)
              (fun j' h' => R' ⟨(i, j'), Fin.succ_le_succ_iff.mp h'⟩) j hij)
          p.1.1 p.1.2 p.2
      refine ⟨R, fun i => Fin.cases hr00 (fun i' => hR' i') i, ?_⟩
      funext ⟨⟨i, j⟩, hij⟩
      rw [cholMap_entry, Fin.sum_univ_succ]
      cases i using Fin.cases with
      | zero =>
        have htail : ∑ k : Fin q, (if h : k.succ ≤ (0 : Fin (q + 1)) then
            R ⟨(k.succ, 0), h⟩ * R ⟨(k.succ, j), h.trans hij⟩ else 0) = 0 :=
          Finset.sum_eq_zero fun k _ => by simp [not_le_of_gt (Fin.succ_pos k)]
        rw [htail, add_zero]
        cases j using Fin.cases with
        | zero =>
          simp only [le_refl, dite_true, R, Fin.cases_zero, symmetricBlock_apply_le]
          exact Real.mul_self_sqrt (le_of_lt h00)
        | succ j' =>
          simp only [Fin.zero_le, dite_true, R, Fin.cases_zero, Fin.cases_succ,
            symmetricBlock_apply_le, v]
          exact mul_div_cancel₀ _ hr00.ne'
      | succ i' =>
        cases j using Fin.cases with
        | zero => exact (not_le_of_gt (Fin.succ_pos i') hij).elim
        | succ j' =>
          have hij' : i' ≤ j' := Fin.succ_le_succ_iff.mp hij
          have hc'eq := congrFun hR'eq ⟨(i', j'), hij'⟩
          have htail : ∑ k : Fin q, (if h : k.succ ≤ i'.succ then
              R ⟨(k.succ, i'.succ), h⟩ * R ⟨(k.succ, j'.succ), h.trans hij⟩ else 0) =
              cholMap R' ⟨(i', j'), hij'⟩ := by
            rw [cholMap_entry]
            refine Finset.sum_congr rfl fun k _ => ?_
            by_cases hk : k ≤ i'
            · simp [hk, Fin.succ_le_succ_iff.mpr hk, R]
            · simp [hk, show ¬ k.succ ≤ i'.succ from fun h => hk (Fin.succ_le_succ_iff.mp h)]
          rw [htail, hc'eq]
          simp only [Fin.zero_le, dite_true, R, Fin.cases_zero, Fin.cases_succ, c',
            symmetricBlock_apply_le]
          have : T i'.succ j'.succ = c ⟨(i'.succ, j'.succ), hij⟩ := symmetricBlock_apply_le c ⟨(i'.succ, j'.succ), hij⟩
          rw [this]; ring

private noncomputable def cholFDeriv {q : ℕ} (R : SymVec q) : SymVec q →L[ℝ] SymVec q :=
  LinearMap.toContinuousLinearMap
    { toFun := fun H p =>
        ∑ k : Fin q, if h : k ≤ p.1.1 then
          H ⟨(k, p.1.1), h⟩ * R ⟨(k, p.1.2), h.trans p.2⟩ +
            R ⟨(k, p.1.1), h⟩ * H ⟨(k, p.1.2), h.trans p.2⟩
        else 0
      map_add' := fun H₁ H₂ => by
        funext p; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
      map_smul' := fun r H => by
        funext p; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring }

private lemma cholMap_hasFDerivAt {q : ℕ} (R : SymVec q) :
    HasFDerivAt (cholMap (q := q)) (cholFDeriv R) R := by
  have hpi : cholFDeriv R = ContinuousLinearMap.pi fun p : BE q =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : BE q => ℝ) p).comp (cholFDeriv R) := by
    apply ContinuousLinearMap.ext; intro H; funext p; rfl
  rw [hpi, hasFDerivAt_pi]
  intro p
  have hfn : (fun X : SymVec q => cholMap X p) =
      fun X => ∑ k : Fin q, if h : k ≤ p.1.1 then
        X ⟨(k, p.1.1), h⟩ * X ⟨(k, p.1.2), h.trans p.2⟩ else 0 :=
    funext fun X => cholMap_entry X p
  rw [hfn]
  have hterm : ∀ k : Fin q, HasFDerivAt
      (fun X : SymVec q => if h : k ≤ p.1.1 then
        X ⟨(k, p.1.1), h⟩ * X ⟨(k, p.1.2), h.trans p.2⟩ else 0)
      (LinearMap.toContinuousLinearMap
        ({ toFun := fun H => if h : k ≤ p.1.1 then
            H ⟨(k, p.1.1), h⟩ * R ⟨(k, p.1.2), h.trans p.2⟩ +
              R ⟨(k, p.1.1), h⟩ * H ⟨(k, p.1.2), h.trans p.2⟩
          else 0
           map_add' := fun H₁ H₂ => by by_cases h : k ≤ p.1.1 <;> simp [h] <;> ring
           map_smul' := fun (r : ℝ) (H : SymVec q) => by
             by_cases h : k ≤ p.1.1 <;> simp [h, Pi.smul_apply, smul_eq_mul] <;> ring } : SymVec q →ₗ[ℝ] ℝ)) R := by
    intro k
    by_cases h : k ≤ p.1.1
    · simp only [dif_pos h]
      have h1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : BE q => ℝ) ⟨(k, p.1.1), h⟩).hasFDerivAt (x := R)
      have h2 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : BE q => ℝ) ⟨(k, p.1.2), h.trans p.2⟩).hasFDerivAt (x := R)
      refine (h1.mul h2).congr_fderiv (ContinuousLinearMap.ext fun H => ?_)
      simp only [dif_pos h, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
        AddHom.coe_mk, smul_eq_mul]
      ring
    · simp only [dif_neg h]
      refine (hasFDerivAt_const (0 : ℝ) R).congr_fderiv (ContinuousLinearMap.ext fun H => ?_)
      simp [h]
  refine (HasFDerivAt.fun_sum (u := Finset.univ) fun k _ => hterm k).congr_fderiv (ContinuousLinearMap.ext fun H => ?_)
  simp [cholFDeriv, _root_.sum_apply]

private lemma cholFDeriv_abs_det {q : ℕ} {R : SymVec q} (hR : R ∈ cholDom q) :
    |(cholFDeriv R : SymVec q →ₗ[ℝ] SymVec q).det| =
      (2 : ℝ) ^ q * ∏ i : Fin q, R ⟨(i, i), le_rfl⟩ ^ (q - i.val) := by
  let m := Fintype.card (BE q)
  let ord (p : BE q) : ℕ := p.1.1.val * q + p.1.2.val
  have hord_inj : Function.Injective ord := by
    intro p₁ p₂ h
    simp only [ord] at h
    have h1 := p₁.1.2.isLt; have h2 := p₂.1.2.isLt
    have hi : p₁.1.1.val = p₂.1.1.val := by nlinarith
    have hj : p₁.1.2.val = p₂.1.2.val := by rw [hi] at h; omega
    exact Subtype.ext (Prod.ext (Fin.ext hi) (Fin.ext hj))
  let imgs : Finset ℕ := Finset.univ.image ord
  let ls : List ℕ := imgs.sort (· ≤ ·)
  have hls_len : ls.length = m := by
    simp [ls, imgs, m, Finset.card_image_of_injective _ hord_inj]
  have hmem_imgs : ∀ i : Fin m, ls.get (i.cast hls_len.symm) ∈ imgs := fun i =>
    (Finset.mem_sort (· ≤ ·)).mp (List.get_mem _ _)
  let f : Fin m → BE q := fun i => Classical.choose (Finset.mem_image.mp (hmem_imgs i))
  have hf_ord : ∀ i : Fin m, ord (f i) = ls.get (i.cast hls_len.symm) := fun i =>
    (Classical.choose_spec (Finset.mem_image.mp (hmem_imgs i))).2
  have hf_inj : Function.Injective f := by
    intro i j hij
    have he : ls.get (i.cast hls_len.symm) = ls.get (j.cast hls_len.symm) := by
      rw [← hf_ord i, ← hf_ord j, hij]
    have hnd : ls.Nodup := Finset.sort_nodup _ _
    have hv : (i.cast hls_len.symm).val = (j.cast hls_len.symm).val :=
      congrArg Fin.val (hnd.get_inj_iff.mp he)
    exact Fin.ext hv
  have hf_surj : Function.Surjective f := by
    intro p
    have hm : ord p ∈ ls := (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩)
    obtain ⟨k, hk⟩ := List.mem_iff_get.mp hm
    refine ⟨k.cast hls_len, hord_inj ?_⟩
    rw [hf_ord]; simpa using hk
  let e : Fin m ≃ BE q := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  have hmono : ∀ i j : Fin m, i < j → ord (e i) < ord (e j) := by
    intro i j hij
    have hsort : ls.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
    have hle : ord (e i) ≤ ord (e j) := by
      change ord (f i) ≤ ord (f j); rw [hf_ord i, hf_ord j]
      exact List.pairwise_iff_get.mp hsort (i.cast hls_len.symm) (j.cast hls_len.symm) hij
    exact lt_of_le_of_ne hle (fun he => ne_of_lt hij (e.injective (hord_inj he)))
  let B : Module.Basis (Fin m) ℝ (SymVec q) := (Pi.basisFun ℝ (BE q)).reindex e.symm
  rw [← LinearMap.det_toMatrix B]
  let M := LinearMap.toMatrix B B (cholFDeriv R : SymVec q →ₗ[ℝ] SymVec q)
  have hlow : ∀ i j : Fin m, i < j → M i j = 0 := by
    intro i j hij
    have ho : ord (e i) < ord (e j) := hmono i j hij
    have hMeq : M i j = (cholFDeriv R (Pi.single (e j) (1 : ℝ))) (e i) := by
      simp [M, LinearMap.toMatrix_apply, B, Module.Basis.reindex_apply, Module.Basis.repr_reindex,
        Pi.basisFun_apply, Pi.basisFun_repr]
    rw [hMeq]
    simp only [cholFDeriv, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k ≤ (e i).1.1
    · simp only [dif_pos hk]
      have hne1 : (⟨(k, (e i).1.1), hk⟩ : BE q) ≠ e j := by
        intro heq; have h1 : ord ⟨(k, (e i).1.1), hk⟩ = ord (e j) := congrArg ord heq
        simp only [ord] at h1 ho
        have : k.val ≤ (e i).1.1.val := hk
        have : (e i).1.1.val ≤ (e i).1.2.val := (e i).2
        nlinarith
      have hne2 : (⟨(k, (e i).1.2), hk.trans (e i).2⟩ : BE q) ≠ e j := by
        intro heq; have h1 : ord ⟨(k, (e i).1.2), hk.trans (e i).2⟩ = ord (e j) := congrArg ord heq
        simp only [ord] at h1 ho
        have : k.val ≤ (e i).1.1.val := hk
        nlinarith
      simp [Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2]
    · simp [hk]
  have hdiag : ∀ i : Fin m,
      M i i = (if (e i).1.1 = (e i).1.2 then 2 else 1) * R ⟨((e i).1.1, (e i).1.1), le_rfl⟩ := by
    intro i
    have hMeq : M i i = (cholFDeriv R (Pi.single (e i) (1 : ℝ))) (e i) := by
      simp [M, LinearMap.toMatrix_apply, B, Module.Basis.reindex_apply, Module.Basis.repr_reindex,
        Pi.basisFun_apply, Pi.basisFun_repr]
    rw [hMeq]
    simp only [cholFDeriv, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single (e i).1.1]
    · simp only [le_refl, dite_true]
      by_cases he : (e i).1.1 = (e i).1.2
      · have h1 : (⟨((e i).1.1, (e i).1.1), le_rfl⟩ : BE q) = e i :=
          Subtype.ext (Prod.ext rfl he)
        have h2 : (⟨((e i).1.1, (e i).1.2), (e i).2⟩ : BE q) = e i := rfl
        rw [if_pos he, h1, h2, Pi.single_eq_same]; ring
      · have h1 : (⟨((e i).1.1, (e i).1.1), le_rfl⟩ : BE q) ≠ e i := fun hx =>
          he (congrArg (fun p : BE q => p.1.2) hx)
        have h2 : (⟨((e i).1.1, (e i).1.2), (e i).2⟩ : BE q) = e i := rfl
        rw [if_neg he, h2, Pi.single_eq_of_ne h1, Pi.single_eq_same]; ring
    · intro k _ hki
      by_cases hk : k ≤ (e i).1.1
      · simp only [dif_pos hk]
        have hne1 : (⟨(k, (e i).1.1), hk⟩ : BE q) ≠ e i := fun hx => hki (congrArg (fun p : BE q => p.1.1) hx)
        have hne2 : (⟨(k, (e i).1.2), hk.trans (e i).2⟩ : BE q) ≠ e i := fun hx => hki (congrArg (fun p : BE q => p.1.1) hx)
        simp [Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2]
      · simp [hk]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [det_of_isLowerTri M hlow]
  have hprod : ∏ i : Fin m, M i i =
      ∏ p : BE q, (if p.1.1 = p.1.2 then 2 else 1) * R ⟨(p.1.1, p.1.1), le_rfl⟩ := by
    rw [← Equiv.prod_comp e]; exact Finset.prod_congr rfl fun i _ => hdiag i
  rw [hprod, Finset.prod_mul_distrib]
  have h2 : ∏ p : BE q, (if p.1.1 = p.1.2 then (2 : ℝ) else 1) = (2 : ℝ) ^ q := by
    rw [← Finset.prod_filter]
    have hc : (Finset.univ.filter fun p : BE q => p.1.1 = p.1.2).card = q :=
      (Finset.card_bij (fun p _ => p.1.1)
        (fun _ _ => Finset.mem_univ _)
        (fun p₁ hp₁ p₂ hp₂ he => by
          have h1 := (Finset.mem_filter.mp hp₁).2
          have h2 := (Finset.mem_filter.mp hp₂).2
          exact Subtype.ext (Prod.ext he (h1.symm.trans (he.trans h2))))
        (fun i _ => ⟨⟨(i, i), le_rfl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)).trans
        (Finset.card_fin q)
    simp [Finset.prod_const, hc]
  have hRprod : ∏ p : BE q, R ⟨(p.1.1, p.1.1), le_rfl⟩ =
      ∏ i : Fin q, R ⟨(i, i), le_rfl⟩ ^ (q - i.val) := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := fun p : BE q => p.1.1) (fun _ _ => Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hc : (Finset.univ.filter fun p : BE q => p.1.1 = i).card = q - i.val := by
      rw [← Fin.card_Ici i]
      exact Finset.card_bij (fun p _ => p.1.2)
        (fun p hp => Finset.mem_Ici.mpr ((Finset.mem_filter.mp hp).2 ▸ p.2))
        (fun p₁ hp₁ p₂ hp₂ he =>
          Subtype.ext (Prod.ext ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) he))
        (fun j hj => ⟨⟨(i, j), Finset.mem_Ici.mp hj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
    rw [Finset.prod_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2],
      Finset.prod_const, hc]
  rw [h2, hRprod, abs_of_pos (mul_pos (by positivity) (Finset.prod_pos fun i _ => pow_pos (hR i) _))]

private lemma matrix_gamma_integral (q : ℕ) {α : ℝ} (hα : ((q : ℝ) - 1) / 2 < α) :
    ∫⁻ c in posDefSet q,
      ENNReal.ofReal ((symmetricBlock c).det ^ (α - ((q : ℝ) + 1) / 2) *
        Real.exp (-Matrix.trace (symmetricBlock c))) ∂volume =
    ENNReal.ofReal (multiGamma q α) := by
  rw [← cholMap_image q, MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    (cholDom_isOpen q).measurableSet
    (fun R _ => (cholMap_hasFDerivAt R).hasFDerivWithinAt)
    (cholMap_injOn q)]
  have hcongr :
      ∫⁻ R in cholDom q,
        ENNReal.ofReal |(cholFDeriv R).det| *
          ENNReal.ofReal ((symmetricBlock (cholMap R)).det ^ (α - ((q : ℝ) + 1) / 2) *
            Real.exp (-Matrix.trace (symmetricBlock (cholMap R)))) ∂volume =
      ∫⁻ R : SymVec q,
        ∏ p : BE q,
          (if p.1.1 = p.1.2 then
            Set.indicator (Set.Ioi (0 : ℝ))
              (fun r => ENNReal.ofReal (2 * r ^ (2 * (α - (p.1.1.val : ℝ) / 2) - 1) * Real.exp (-r ^ 2)))
              (R p)
          else
            ENNReal.ofReal (Real.exp (-(R p) ^ 2))) ∂volume := by
    rw [← lintegral_indicator (cholDom_isOpen q).measurableSet]
    refine lintegral_congr fun R => ?_
    by_cases hR : R ∈ cholDom q
    · rw [Set.indicator_of_mem hR, cholFDeriv_abs_det hR, cholMap_symm_eq]
      have hdet_eq : ((upperMat R)ᵀ * upperMat R).det = ∏ i : Fin q, R ⟨(i, i), le_rfl⟩ ^ 2 := by
        rw [Matrix.det_mul, Matrix.det_transpose, upperMat_det, ← sq, ← Finset.prod_pow]
      have htr_eq : Matrix.trace ((upperMat R)ᵀ * upperMat R) = ∑ p : BE q, (R p) ^ 2 := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
          upperMat, Matrix.of_apply]
        rw [← Fintype.sum_prod_type']
        have hpart : ∀ ij : Fin q × Fin q,
            (if h : ij.2 ≤ ij.1 then R ⟨(ij.2, ij.1), h⟩ else 0) *
            (if h : ij.2 ≤ ij.1 then R ⟨(ij.2, ij.1), h⟩ else 0) =
            if h : ij.2 ≤ ij.1 then (R ⟨(ij.2, ij.1), h⟩) ^ 2 else 0 := fun ij => by
          split_ifs <;> ring
        simp_rw [hpart]
        rw [show ∑ ij : Fin q × Fin q, (if h : ij.2 ≤ ij.1 then (R ⟨(ij.2, ij.1), h⟩) ^ 2 else 0) =
            ∑ ij ∈ Finset.univ.filter (fun ij : Fin q × Fin q => ij.2 ≤ ij.1),
              if h : ij.2 ≤ ij.1 then (R ⟨(ij.2, ij.1), h⟩) ^ 2 else 0 by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun ij _ => by by_cases h : ij.2 ≤ ij.1 <;> simp [h]]
        refine Finset.sum_bij (fun ij hij => ⟨(ij.2, ij.1), (Finset.mem_filter.mp hij).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ he => Prod.ext (congrArg (fun p : BE q => p.1.2) he)
            (congrArg (fun p : BE q => p.1.1) he))
          (fun p _ => ⟨(p.1.2, p.1.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩, rfl⟩)
          (fun ij hij => by simp [(Finset.mem_filter.mp hij).2])
      have hrhs_eq :
          ∏ p : BE q, (if p.1.1 = p.1.2 then
            Set.indicator (Set.Ioi (0 : ℝ))
              (fun r => ENNReal.ofReal (2 * r ^ (2 * (α - (p.1.1.val : ℝ) / 2) - 1) * Real.exp (-r ^ 2)))
              (R p)
          else ENNReal.ofReal (Real.exp (-(R p) ^ 2))) =
          ENNReal.ofReal ((2 : ℝ) ^ q *
            (∏ i : Fin q, R ⟨(i, i), le_rfl⟩ ^ (2 * (α - (i.val : ℝ) / 2) - 1)) *
            Real.exp (-∑ p : BE q, (R p) ^ 2)) := by
        have hdiag_eq : ∀ p : BE q, p.1.1 = p.1.2 →
            Set.indicator (Set.Ioi (0 : ℝ))
              (fun r => ENNReal.ofReal (2 * r ^ (2 * (α - (p.1.1.val : ℝ) / 2) - 1) * Real.exp (-r ^ 2)))
              (R p) =
            ENNReal.ofReal (2 * R ⟨(p.1.1, p.1.1), le_rfl⟩ ^ (2 * (α - (p.1.1.val : ℝ) / 2) - 1)) *
              ENNReal.ofReal (Real.exp (-(R p) ^ 2)) := by
          intro p hp
          have hp_eq : p = ⟨(p.1.1, p.1.1), le_rfl⟩ := Subtype.ext (Prod.ext rfl hp.symm)
          rw [Set.indicator_of_mem (hp_eq ▸ hR p.1.1), hp_eq,
            ← ENNReal.ofReal_mul (by have := hR p.1.1; positivity)]
        have hsplit : ∀ p : BE q,
            (if p.1.1 = p.1.2 then
              Set.indicator (Set.Ioi (0 : ℝ))
                (fun r => ENNReal.ofReal (2 * r ^ (2 * (α - (p.1.1.val : ℝ) / 2) - 1) * Real.exp (-r ^ 2)))
                (R p)
            else ENNReal.ofReal (Real.exp (-(R p) ^ 2))) =
            (if p.1.1 = p.1.2 then
              ENNReal.ofReal (2 * R ⟨(p.1.1, p.1.1), le_rfl⟩ ^ (2 * (α - (p.1.1.val : ℝ) / 2) - 1))
            else 1) * ENNReal.ofReal (Real.exp (-(R p) ^ 2)) := by
          intro p; split_ifs with hp
          · exact hdiag_eq p hp
          · simp
        simp_rw [hsplit, Finset.prod_mul_distrib]
        rw [show ∏ p : BE q, ENNReal.ofReal (Real.exp (-(R p) ^ 2)) =
            ENNReal.ofReal (Real.exp (-∑ p : BE q, (R p) ^ 2)) by
          rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => le_of_lt (Real.exp_pos _)),
            ← Real.exp_sum, Finset.sum_neg_distrib]]
        rw [← Finset.prod_filter]
        have hf_eq : ∏ p ∈ Finset.univ.filter (fun p : BE q => p.1.1 = p.1.2),
              ENNReal.ofReal (2 * R ⟨(p.1.1, p.1.1), le_rfl⟩ ^ (2 * (α - (p.1.1.val : ℝ) / 2) - 1)) =
            ∏ i : Fin q,
              ENNReal.ofReal (2 * R ⟨(i, i), le_rfl⟩ ^ (2 * (α - (i.val : ℝ) / 2) - 1)) :=
          Finset.prod_bij (fun p _ => p.1.1)
            (fun _ _ => Finset.mem_univ _)
            (fun p₁ hp₁ p₂ hp₂ he => Subtype.ext (Prod.ext he
              ((Finset.mem_filter.mp hp₁).2.symm.trans (he.trans (Finset.mem_filter.mp hp₂).2))))
            (fun i _ => ⟨⟨(i, i), le_rfl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
            (fun _ _ => rfl)
        have hnn_term : ∀ i : Fin q, 0 ≤ 2 * R ⟨(i, i), le_rfl⟩ ^ (2 * (α - (i.val : ℝ) / 2) - 1) :=
          fun i => by have := hR i; positivity
        have hnn_pow : 0 ≤ (2 : ℝ) ^ q * ∏ i : Fin q, R ⟨(i, i), le_rfl⟩ ^ (2 * (α - (i.val : ℝ) / 2) - 1) :=
          mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => by have := hR i; positivity)
        rw [hf_eq, ← ENNReal.ofReal_prod_of_nonneg (fun i _ => hnn_term i),
          Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin,
          ← ENNReal.ofReal_mul hnn_pow]
      rw [hrhs_eq, ← ENNReal.ofReal_mul (mul_nonneg (by positivity)
        (Finset.prod_nonneg fun i _ => pow_nonneg (le_of_lt (hR i)) _))]
      congr 1
      rw [hdet_eq, htr_eq, ← Real.finset_prod_rpow _ _ (fun i _ => sq_nonneg _)]
      rw [show (2 : ℝ) ^ q * (∏ i : Fin q, R ⟨(i, i), le_rfl⟩ ^ (q - i.val)) *
          ((∏ i : Fin q, (R ⟨(i, i), le_rfl⟩ ^ 2) ^ (α - ((q : ℝ) + 1) / 2)) *
            Real.exp (-∑ p : BE q, (R p) ^ 2)) =
          (2 : ℝ) ^ q *
            (∏ i : Fin q, (R ⟨(i, i), le_rfl⟩ ^ (q - i.val) *
              (R ⟨(i, i), le_rfl⟩ ^ 2) ^ (α - ((q : ℝ) + 1) / 2))) *
            Real.exp (-∑ p : BE q, (R p) ^ 2) by
        rw [Finset.prod_mul_distrib]; ring]
      congr 2
      refine Finset.prod_congr rfl fun i _ => ?_
      have hri : 0 < R ⟨(i, i), le_rfl⟩ := hR i
      rw [← Real.rpow_natCast (R ⟨(i, i), le_rfl⟩) (q - i.val),
        ← Real.rpow_natCast (R ⟨(i, i), le_rfl⟩) 2,
        ← Real.rpow_mul (le_of_lt hri), ← Real.rpow_add hri]
      congr 1
      have hsub : ((q - i.val : ℕ) : ℝ) = (q : ℝ) - (i.val : ℝ) := Nat.cast_sub (le_of_lt i.isLt)
      rw [hsub]; push_cast; ring
    · rw [Set.indicator_of_notMem hR]
      simp only [cholDom, Set.mem_setOf_eq, not_forall, not_lt] at hR
      rcases hR with ⟨i, hi⟩
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ (⟨(i, i), le_rfl⟩ : BE q)) ?_
      simp only [dite_true, ite_true]
      exact Set.indicator_of_notMem (not_lt_of_ge hi) _
  let g : BE q → ℝ → ℝ≥0∞ := fun p r =>
    if p.1.1 = p.1.2 then
      Set.indicator (Set.Ioi (0 : ℝ))
        (fun r => ENNReal.ofReal (2 * r ^ (2 * (α - (p.1.1.val : ℝ) / 2) - 1) * Real.exp (-r ^ 2))) r
    else ENNReal.ofReal (Real.exp (-r ^ 2))
  have hpi := lintegral_pi_prod g fun p => by
    show Measurable (g p)
    simp only [g]
    split_ifs
    · exact Measurable.indicator (by measurability) measurableSet_Ioi
    · measurability
  rw [hcongr]
  change (∫⁻ R : BE q → ℝ, ∏ p : BE q, g p (R p) ∂volume) = _
  rw [hpi]
  have hpart : (Finset.univ : Finset (BE q)) =
      Finset.univ.filter (fun p : BE q => p.1.1 = p.1.2) ∪
      Finset.univ.filter (fun p : BE q => p.1.1 ≠ p.1.2) := by
    ext p; by_cases hp : p.1.1 = p.1.2 <;> simp [hp]
  have hdisj : Disjoint (Finset.univ.filter (fun p : BE q => p.1.1 = p.1.2))
      (Finset.univ.filter (fun p : BE q => p.1.1 ≠ p.1.2)) :=
    Finset.disjoint_left.mpr fun p h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  rw [hpart, Finset.prod_union hdisj]
  have hdiag :
      ∏ p ∈ Finset.univ.filter (fun p : BE q => p.1.1 = p.1.2),
        ∫⁻ r : ℝ, g p r ∂volume =
      ENNReal.ofReal (∏ i : Fin q, Real.Gamma (α - (i.val : ℝ) / 2)) := by
    have hbij : ∏ p ∈ Finset.univ.filter (fun p : BE q => p.1.1 = p.1.2),
        ∫⁻ r : ℝ, g p r ∂volume =
        ∏ i : Fin q, ENNReal.ofReal (Real.Gamma (α - (i.val : ℝ) / 2)) :=
      Finset.prod_bij (fun p _ => p.1.1)
        (fun _ _ => Finset.mem_univ _)
        (fun p₁ hp₁ p₂ hp₂ he => Subtype.ext (Prod.ext he
          ((Finset.mem_filter.mp hp₁).2.symm.trans (he.trans (Finset.mem_filter.mp hp₂).2))))
        (fun i _ => ⟨⟨(i, i), le_rfl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
        (fun p hp => by
          have he := (Finset.mem_filter.mp hp).2
          rw [show g p = fun r => Set.indicator (Set.Ioi (0 : ℝ))
              (fun r => ENNReal.ofReal (2 * r ^ (2 * (α - (p.1.1.val : ℝ) / 2) - 1) * Real.exp (-r ^ 2))) r from
            funext fun r => by simp only [g, if_pos he], lintegral_indicator measurableSet_Ioi]
          have hz : 0 < α - (p.1.1.val : ℝ) / 2 := by
            have : (p.1.1.val : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast (by omega : p.1.1.val + 1 ≤ q)
            linarith
          exact lintegral_rpow_exp_neg_sq hz)
    rw [hbij, ← ENNReal.ofReal_prod_of_nonneg fun i _ => by
      have hz : 0 < α - (i.val : ℝ) / 2 := by
        have : (i.val : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast (by omega : i.val + 1 ≤ q)
        linarith
      exact le_of_lt (Real.Gamma_pos_of_pos hz)]
  have hoff :
      ∏ p ∈ Finset.univ.filter (fun p : BE q => p.1.1 ≠ p.1.2),
        ∫⁻ r : ℝ, g p r ∂volume =
      ENNReal.ofReal (Real.pi ^ ((q : ℝ) * ((q : ℝ) - 1) / 4)) := by
    have hval : ∏ p ∈ Finset.univ.filter (fun p : BE q => p.1.1 ≠ p.1.2),
        ∫⁻ r : ℝ, g p r ∂volume =
        ENNReal.ofReal (Real.sqrt Real.pi) ^
          (Finset.univ.filter (fun p : BE q => p.1.1 ≠ p.1.2)).card := by
      rw [Finset.prod_congr rfl fun p hp =>
        show (∫⁻ r : ℝ, g p r ∂volume) = ENNReal.ofReal (Real.sqrt Real.pi) by
          simp only [g, if_neg (Finset.mem_filter.mp hp).2]
          exact lintegral_gaussian_real, Finset.prod_const]
    have hcard_off : 2 * (Finset.univ.filter fun p : BE q => p.1.1 ≠ p.1.2).card = q * (q - 1) := by
      let Slt : Finset (Fin q × Fin q) := Finset.univ.filter fun ij => ij.1 < ij.2
      let Sgt : Finset (Fin q × Fin q) := Finset.univ.filter fun ij => ij.2 < ij.1
      let Seq : Finset (Fin q × Fin q) := Finset.univ.filter fun ij => ij.1 = ij.2
      have hlt_eq : Slt.card = (Finset.univ.filter fun p : BE q => p.1.1 ≠ p.1.2).card :=
        Finset.card_bij (fun ij hij => ⟨ij, le_of_lt (Finset.mem_filter.mp hij).2⟩)
          (fun _ hij => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne_of_lt (Finset.mem_filter.mp hij).2⟩)
          (fun _ _ _ _ he => congrArg Subtype.val he)
          (fun p hp => ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            lt_of_le_of_ne p.2 (Finset.mem_filter.mp hp).2⟩, rfl⟩)
      have hgt_eq : Sgt.card = Slt.card :=
        Finset.card_bij (fun ij _ => (ij.2, ij.1))
          (fun _ hij => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hij).2⟩)
          (fun _ _ _ _ he => Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he))
          (fun ij hij => ⟨(ij.2, ij.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hij).2⟩, rfl⟩)
      have heq_card : Seq.card = q :=
        (Finset.card_bij (fun ij _ => ij.1)
          (fun _ _ => Finset.mem_univ _)
          (fun _ h1 _ h2 he => Prod.ext he
            ((Finset.mem_filter.mp h1).2.symm.trans (he.trans (Finset.mem_filter.mp h2).2)))
          (fun i _ => ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)).trans
          (Finset.card_fin q)
      have hunion : (Slt ∪ Sgt) ∪ Seq = Finset.univ := by
        ext ij; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
          Slt, Sgt, Seq]
        rcases lt_trichotomy ij.1 ij.2 with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
        · exact Or.inl (Or.inr h)
      have hd1 : Disjoint Slt Sgt := Finset.disjoint_left.mpr fun _ h1 h2 =>
        lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hd2 : Disjoint (Slt ∪ Sgt) Seq := Finset.disjoint_left.mpr fun _ h1 h2 => by
        have he := (Finset.mem_filter.mp h2).2
        rcases Finset.mem_union.mp h1 with hl | hg
        · exact (ne_of_lt (Finset.mem_filter.mp hl).2) he
        · exact (ne_of_gt (Finset.mem_filter.mp hg).2) he
      have htot : Slt.card + Sgt.card + Seq.card = q * q := by
        rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2, hunion,
          Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      rw [hgt_eq, hlt_eq, heq_card] at htot
      cases q with
      | zero => simp at htot ⊢
      | succ q =>
        have hsq : (q + 1) * (q + 1) = (q + 1) * q + (q + 1) := by ring
        rw [hsq] at htot
        rw [Nat.add_sub_cancel]
        linarith
    rw [hval, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _)]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt Real.pi_pos)]
    congr 1
    have hc : ((Finset.univ.filter fun p : BE q => p.1.1 ≠ p.1.2).card : ℝ) =
        (q : ℝ) * ((q : ℝ) - 1) / 2 := by
      have hr : 2 * ((Finset.univ.filter fun p : BE q => p.1.1 ≠ p.1.2).card : ℝ) =
          (q : ℝ) * ((q - 1 : ℕ) : ℝ) := by exact_mod_cast hcard_off
      cases q with
      | zero => simp at hr ⊢
      | succ q => push_cast at hr ⊢; linarith
    rw [hc]; ring
  have hdiag_nn : 0 ≤ ∏ i : Fin q, Real.Gamma (α - (i.val : ℝ) / 2) :=
    Finset.prod_nonneg fun i _ => by
      have hz : 0 < α - (i.val : ℝ) / 2 := by
        have : (i.val : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast (by omega : i.val + 1 ≤ q)
        linarith
      exact le_of_lt (Real.Gamma_pos_of_pos hz)
  rw [hdiag, hoff, ← ENNReal.ofReal_mul hdiag_nn, mul_comm]
  rfl

/-! ### Matrix Beta identity and final volume formula -/

private lemma multiGamma_pos (n : ℕ) {α : ℝ} (hα : ((n : ℝ) - 1) / 2 < α) :
    0 < multiGamma n α := by
  unfold multiGamma
  refine mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Finset.prod_pos fun i _ => ?_)
  have hz : 0 < α - (i.val : ℝ) / 2 := by
    have : (i.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : i.val + 1 ≤ n)
    linarith
  exact Real.Gamma_pos_of_pos hz

private lemma matrix_beta_half (n : ℕ) :
    ENNReal.ofReal (multiGamma n (((n : ℝ) + 1) / 2)) ^ 2 =
      volume (U_BE n) * ENNReal.ofReal (multiGamma n ((n : ℝ) + 1)) := by
  let g : SymVec n → ℝ≥0∞ :=
    Set.indicator (posDefSet n) fun c => ENNReal.ofReal (Real.exp (-Matrix.trace (symmetricBlock c)))
  have hcont_tr : Continuous fun c : SymVec n => Matrix.trace (symmetricBlock c) := by
    refine continuous_finsetSum _ fun i _ => ?_
    exact (continuous_apply i).comp ((continuous_apply i).comp (continuous_symmetricBlock n))
  have hmeas_g : Measurable g :=
    (ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp hcont_tr.neg)).measurable.indicator
      (isOpen_posDef_sym n).measurableSet
  have hg_int : ∫⁻ c : SymVec n, g c ∂volume = ENNReal.ofReal (multiGamma n (((n : ℝ) + 1) / 2)) := by
    rw [show ∫⁻ c : SymVec n, g c ∂volume =
        ∫⁻ c in posDefSet n, ENNReal.ofReal (Real.exp (-Matrix.trace (symmetricBlock c))) ∂volume from
      lintegral_indicator (isOpen_posDef_sym n).measurableSet _]
    have h1 := matrix_gamma_integral n (α := ((n : ℝ) + 1) / 2) (by linarith)
    simpa [sub_self, Real.rpow_zero, one_mul] using h1
  let F : SymVec n → SymVec n → ℝ≥0∞ := fun U S =>
    Set.indicator (posDefSet n) (fun _ => (1 : ℝ≥0∞)) U *
      Set.indicator (posDefSet n) (fun _ => (1 : ℝ≥0∞)) (S - U) *
      ENNReal.ofReal (Real.exp (-Matrix.trace (symmetricBlock S)))
  have hF_meas : Measurable (Function.uncurry F) := by
    have hm1 : Measurable fun p : SymVec n × SymVec n =>
        Set.indicator (posDefSet n) (fun _ => (1 : ℝ≥0∞)) p.1 :=
      (measurable_const.indicator (isOpen_posDef_sym n).measurableSet).comp measurable_fst
    have hm2 : Measurable fun p : SymVec n × SymVec n =>
        Set.indicator (posDefSet n) (fun _ => (1 : ℝ≥0∞)) (p.2 - p.1) :=
      (measurable_const.indicator (isOpen_posDef_sym n).measurableSet).comp (measurable_snd.sub measurable_fst)
    have hm3 : Measurable fun p : SymVec n × SymVec n =>
        ENNReal.ofReal (Real.exp (-Matrix.trace (symmetricBlock p.2))) :=
      (ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp (hcont_tr.neg.comp continuous_snd))).measurable
    exact (hm1.mul hm2).mul hm3
  have hstep1 :
      ENNReal.ofReal (multiGamma n (((n : ℝ) + 1) / 2)) ^ 2 =
        ∫⁻ U : SymVec n, ∫⁻ V : SymVec n, g U * g V ∂volume ∂volume := by
    rw [sq, ← hg_int]
    simp_rw [lintegral_const_mul _ hmeas_g]
    rw [lintegral_mul_const _ hmeas_g]
  have hstep2 : ∀ U : SymVec n,
      ∫⁻ V : SymVec n, g U * g V ∂volume = ∫⁻ S : SymVec n, F U S ∂volume := by
    intro U
    have heq : ∀ V : SymVec n, g U * g V = F U (U + V) := by
      intro V
      simp only [g, F, add_sub_cancel_left]
      by_cases hU : U ∈ posDefSet n <;> by_cases hV : V ∈ posDefSet n
      · simp only [Set.indicator_of_mem hU, Set.indicator_of_mem hV, one_mul,
          symmetricBlock_add, Matrix.trace_add, neg_add, Real.exp_add,
          ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _))]
      · simp [hU, hV]
      · simp [hU, hV]
      · simp [hU, hV]
    simp_rw [heq]
    exact MeasureTheory.lintegral_add_left_eq_self (F U) U
  have hstep3 :
      ∫⁻ U : SymVec n, ∫⁻ S : SymVec n, F U S ∂volume ∂volume =
        ∫⁻ S : SymVec n, ∫⁻ U : SymVec n, F U S ∂volume ∂volume :=
    MeasureTheory.lintegral_lintegral_swap hF_meas.aemeasurable
  have hinner : ∀ S : SymVec n,
      ∫⁻ U : SymVec n, F U S ∂volume =
        Set.indicator (posDefSet n)
          (fun S => volume (U_BE n) *
            ENNReal.ofReal ((symmetricBlock S).det ^ (((n : ℝ) + 1) / 2) *
              Real.exp (-Matrix.trace (symmetricBlock S)))) S := by
    intro S
    by_cases hS : S ∈ posDefSet n
    · rw [Set.indicator_of_mem hS]
      have hopenI : IsOpen {U : SymVec n | U ∈ posDefSet n ∧ S - U ∈ posDefSet n} :=
        (isOpen_posDef_sym n).inter ((isOpen_posDef_sym n).preimage (continuous_const.sub continuous_id))
      have hF_eq : ∀ U : SymVec n,
          F U S = Set.indicator {U : SymVec n | U ∈ posDefSet n ∧ S - U ∈ posDefSet n} 1 U *
            ENNReal.ofReal (Real.exp (-Matrix.trace (symmetricBlock S))) := by
        intro U
        by_cases h1 : U ∈ posDefSet n <;> by_cases h2 : S - U ∈ posDefSet n <;> simp [F, h1, h2]
      simp_rw [hF_eq]
      rw [lintegral_mul_const _ (measurable_one.indicator hopenI.measurableSet),
        lintegral_indicator_one hopenI.measurableSet,
        volume_interval_posDef hS, mul_comm (ENNReal.ofReal _), mul_assoc,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (le_of_lt hS.det_pos) _)]
    · rw [Set.indicator_of_notMem hS]
      have hzero : ∀ U : SymVec n, F U S = 0 := by
        intro U
        by_cases hU : U ∈ posDefSet n
        · by_cases hSU : S - U ∈ posDefSet n
          · exfalso
            apply hS
            have hsum : symmetricBlock S = symmetricBlock U + symmetricBlock (S - U) := by
              rw [← symmetricBlock_add, add_sub_cancel]
            change (symmetricBlock S).PosDef
            rw [hsum]
            exact hU.add hSU
          · simp [F, hU, hSU]
        · simp [F, hU]
      simp [hzero]
  rw [hstep1]
  simp_rw [hstep2]
  rw [hstep3]
  simp_rw [hinner]
  rw [lintegral_indicator (isOpen_posDef_sym n).measurableSet,
    lintegral_const_mul' _ _ (ne_of_lt (lt_of_le_of_lt
      (show volume (U_BE n) ≤ volume (K_BE n) by rw [volume_U_BE_eq_volume_K_BE])
      (lt_top_iff_ne_top.mpr (volume_K_BE_ne_top n))))]
  congr 1
  have h2 := matrix_gamma_integral n (α := (n : ℝ) + 1) (by linarith)
  have hexp : ((n : ℝ) + 1) - ((n : ℝ) + 1) / 2 = ((n : ℝ) + 1) / 2 := by ring
  rwa [hexp] at h2

private lemma main_proof : ∀ n : ℕ,
    volume (OMA.S_mo_362150_c3.H n) =
      ENNReal.ofReal
        ((2 : ℝ) ^ Nat.choose (n + 1) 2 *
          Real.pi ^ ((n : ℝ) * ((n : ℝ) - 1) / 4) *
          ∏ k ∈ Finset.Icc 1 n,
            Real.Gamma (((k : ℝ) + 1) / 2) ^ 2 /
              Real.Gamma (((n : ℝ) + (k : ℝ) + 2) / 2)) := by
  intro n
  have hnum_pos : 0 < multiGamma n (((n : ℝ) + 1) / 2) :=
    multiGamma_pos n (by linarith)
  have hden_pos : 0 < multiGamma n ((n : ℝ) + 1) :=
    multiGamma_pos n (by linarith)
  have hU_eq : volume (U_BE n) =
      ENNReal.ofReal (multiGamma n (((n : ℝ) + 1) / 2) ^ 2 / multiGamma n ((n : ℝ) + 1)) := by
    have hbeta := matrix_beta_half n
    have hne0 : ENNReal.ofReal (multiGamma n ((n : ℝ) + 1)) ≠ 0 :=
      ne_of_gt (ENNReal.ofReal_pos.mpr hden_pos)
    have hnetop : ENNReal.ofReal (multiGamma n ((n : ℝ) + 1)) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hmul :
        ENNReal.ofReal (multiGamma n (((n : ℝ) + 1) / 2) ^ 2 / multiGamma n ((n : ℝ) + 1)) *
          ENNReal.ofReal (multiGamma n ((n : ℝ) + 1)) =
        ENNReal.ofReal (multiGamma n (((n : ℝ) + 1) / 2)) ^ 2 := by
      rw [← ENNReal.ofReal_mul (div_nonneg (sq_nonneg _) (le_of_lt hden_pos)),
        div_mul_cancel₀ _ hden_pos.ne', ENNReal.ofReal_pow (le_of_lt hnum_pos)]
    exact (ENNReal.mul_left_inj hne0 hnetop).mp (hbeta.symm.trans hmul.symm)
  rw [volume_H_eq_scaled_U_BE, hU_eq, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [mul_assoc]
  congr 1
  unfold multiGamma
  have hpi_pos : 0 < Real.pi ^ ((n : ℝ) * ((n : ℝ) - 1) / 4) :=
    Real.rpow_pos_of_pos Real.pi_pos _
  rw [mul_pow, ← Finset.prod_pow, mul_div_mul_comm, sq, mul_div_cancel_left₀ _ hpi_pos.ne']
  congr 1
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_bij (fun (i : Fin n) _ => n - i.val)
    (fun i _ => Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun i₁ _ i₂ _ h => Fin.ext (by omega))
    (fun k hk => ?_)
    (fun i _ => ?_)
  · have hk1 := (Finset.mem_Icc.mp hk).1
    have hk2 := (Finset.mem_Icc.mp hk).2
    refine ⟨⟨n - k, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
  · have hcast : ((n - i.val : ℕ) : ℝ) = (n : ℝ) - (i.val : ℝ) := Nat.cast_sub (le_of_lt i.isLt)
    rw [hcast]
    have h1 : (((n : ℝ) + 1) / 2 - (i.val : ℝ) / 2) = (((n : ℝ) - (i.val : ℝ)) + 1) / 2 := by ring
    have h2 : ((n : ℝ) + 1) - (i.val : ℝ) / 2 = ((n : ℝ) + ((n : ℝ) - (i.val : ℝ)) + 2) / 2 := by ring
    rw [h1, h2]

end OMA.P_mo_362150_c3

theorem OMA.solution : type_of% @OMA.S_mo_362150_c3.main :=
  OMA.P_mo_362150_c3.main_proof
