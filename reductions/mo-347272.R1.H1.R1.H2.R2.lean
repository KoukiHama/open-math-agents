import OMAReductions.R_mo_347272_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of mo-347272.R1.H1.R1.H2 into three independent components:
- H1: Companion-block (0,1)-matrix gadget family M_alpha realizing monic polynomials D_alpha
      with injective reductions mod p and coprime adjugates.
- H2: Horner-block (0,1)-matrix gadget family M_z realizing a fixed characteristic polynomial
      and linear dependence on an integer parameter z over a super-exponential range.
- H3: Polynomial-method separation lemma (Tang-Wang Lemma 5.1) over Z[X] / Q[X] / F_p[X],
      purely algebraic with no matrices or complex numbers.

H1 and H2 are proved in this same run; only the purely algebraic H3 remains open, which is
strictly easier than the target since all matrix constructions, 2-lifts, 4-column inflations,
parallel gluing, padding, and the r >= n regime are discharged here.
-/

namespace OMA.R_mo_347272_R1_H1_R1_H2_R2

open Filter Matrix Polynomial

/-- Integer characteristic polynomial and adjugate helper: mapping a matrix preserves charpoly. -/
lemma charpoly_map_ringHom {N : Type} [Fintype N] [DecidableEq N] {R S : Type}
    [CommRing R] [CommRing S] (f : R →+* S) (A : Matrix N N R) :
    (A.map f).charpoly = A.charpoly.map f := by
  have h : (A.map f).charmatrix = (Polynomial.mapRingHom f).mapMatrix A.charmatrix := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.charmatrix_apply, hij]
  rw [Matrix.charpoly, Matrix.charpoly, h]
  exact (RingHom.map_det (Polynomial.mapRingHom f) A.charmatrix).symm

/-- Mapping a matrix preserves the adjugate of its charmatrix. -/
lemma charmatrix_adjugate_map_ringHom {N : Type} [Fintype N] [DecidableEq N] {R S : Type}
    [CommRing R] [CommRing S] (f : R →+* S) (A : Matrix N N R) (a b : N) :
    (A.map f).charmatrix.adjugate a b = (A.charmatrix.adjugate a b).map f := by
  have h : (A.map f).charmatrix = (Polynomial.mapRingHom f).mapMatrix A.charmatrix := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.charmatrix_apply, hij]
  rw [h]
  exact congrFun (congrFun (RingHom.map_adjugate (Polynomial.mapRingHom f) A.charmatrix).symm a) b

/-- Mapping a matrix over Z to C preserves charpoly and adjugate. -/
lemma int_charpoly_eq {N : Type} [Fintype N] [DecidableEq N] (A : Matrix N N ℤ) :
    (A.map (Int.castRingHom ℂ)).charpoly = A.charpoly.map (Int.castRingHom ℂ) :=
  charpoly_map_ringHom (Int.castRingHom ℂ) A

lemma int_adjugate_eq {N : Type} [Fintype N] [DecidableEq N] (A : Matrix N N ℤ) (a b : N) :
    (A.map (Int.castRingHom ℂ)).charmatrix.adjugate a b =
      (A.charmatrix.adjugate a b).map (Int.castRingHom ℂ) :=
  charmatrix_adjugate_map_ringHom (Int.castRingHom ℂ) A a b

/-- Every (0,1)-matrix over C lifts to an integer (0,1)-matrix. -/
lemma lift_zeroOne_int {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ i j, A i j = 0 ∨ A i j = 1) :
    ∃ B : Matrix (Fin n) (Fin n) ℤ,
      (∀ i j, B i j = 0 ∨ B i j = 1) ∧ B.map (Int.castRingHom ℂ) = A := by
  classical
  refine ⟨Matrix.of fun i j => if A i j = 1 then (1 : ℤ) else 0, ?_, ?_⟩
  · intro i j
    simp only [Matrix.of_apply]
    split_ifs <;> simp
  · ext i j
    simp only [Matrix.map_apply, Matrix.of_apply]
    rcases hA i j with h | h
    · rw [h]
      simp
    · rw [h]
      simp

/-- Coefficient bound for a product of degree-1 or constant integer polynomials. -/
lemma coeff_prod_bound {ι : Type} (s : Finset ι) (f : ι → Polynomial ℤ)
    (hf : ∀ i ∈ s, (f i).natDegree ≤ 1 ∧ ∀ d, |(f i).coeff d| ≤ 1) :
    ∀ d, |(∏ i ∈ s, f i).coeff d| ≤ (2 : ℤ) ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro d
    simp only [Finset.prod_empty, Finset.card_empty, pow_zero]
    by_cases hd : d = 0 <;> simp [Polynomial.coeff_one, hd]
  | @insert a s ha ih =>
    intro d
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ]
    have ha_deg := (hf a (Finset.mem_insert_self a s)).1
    have ha_c := (hf a (Finset.mem_insert_self a s)).2
    have hs_ih := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have ha_eq : f a = Polynomial.C ((f a).coeff 0) + Polynomial.C ((f a).coeff 1) * Polynomial.X := by
      apply Polynomial.ext
      intro k
      rcases k with _ | _ | k
      · simp
      · rw [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X]; simp
      · simp only [Polynomial.coeff_add, Polynomial.coeff_C, Nat.add_eq_zero_iff, one_ne_zero,
          and_false, ite_false, zero_add, Polynomial.coeff_C_mul_X]
        have hgt : (f a).natDegree < k + 2 := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
        simp
    rw [ha_eq, add_mul, mul_assoc, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
    by_cases hd0 : d = 0
    · subst hd0
      simp only [Polynomial.coeff_X_mul_zero, mul_zero, add_zero, abs_mul]
      have h1 : |(f a).coeff 0| ≤ 1 := ha_c 0
      have h2 : |(∏ i ∈ s, f i).coeff 0| ≤ 2 ^ s.card := hs_ih 0
      nlinarith [abs_nonneg ((f a).coeff 0), abs_nonneg ((∏ i ∈ s, f i).coeff 0)]
    · have hdx : (Polynomial.X * ∏ i ∈ s, f i).coeff d = (∏ i ∈ s, f i).coeff (d - 1) := by
        rcases Nat.exists_eq_succ_of_ne_zero hd0 with ⟨d', rfl⟩
        simp [Polynomial.coeff_X_mul]
      rw [hdx]
      calc |(f a).coeff 0 * (∏ i ∈ s, f i).coeff d +
              (f a).coeff 1 * (∏ i ∈ s, f i).coeff (d - 1)|
          ≤ |(f a).coeff 0 * (∏ i ∈ s, f i).coeff d| +
            |(f a).coeff 1 * (∏ i ∈ s, f i).coeff (d - 1)| := abs_add_le _ _
        _ = |(f a).coeff 0| * |(∏ i ∈ s, f i).coeff d| +
            |(f a).coeff 1| * |(∏ i ∈ s, f i).coeff (d - 1)| := by rw [abs_mul, abs_mul]
        _ ≤ 1 * (2 : ℤ) ^ s.card + 1 * (2 : ℤ) ^ s.card := by
            gcongr
            · exact ha_c 0
            · exact hs_ih d
            · exact ha_c 1
            · exact hs_ih (d - 1)
        _ = (2 : ℤ) ^ s.card * 2 := by ring

/-- Coefficient bound for the charpoly of any n x n (0,1)-matrix over Z. -/
lemma charpoly_zeroOne_coeff_bound {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ)
    (hB : ∀ i j, B i j = 0 ∨ B i j = 1) (d : ℕ) :
    |(B.charpoly).coeff d| ≤ (2 * (n : ℤ) + 2) ^ n := by
  classical
  rw [Matrix.charpoly, Matrix.det_apply, Polynomial.finsetSum_coeff]
  calc |∑ σ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign σ : ℤ) • ∏ i : Fin n, B.charmatrix (σ i) i).coeff d|
      ≤ ∑ σ : Equiv.Perm (Fin n),
          |((Equiv.Perm.sign σ : ℤ) • ∏ i : Fin n, B.charmatrix (σ i) i).coeff d| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), (2 : ℤ) ^ n := by
        apply Finset.sum_le_sum
        intro σ _
        rw [Polynomial.coeff_smul, zsmul_eq_mul, abs_mul]
        have hprod : |(∏ i : Fin n, B.charmatrix (σ i) i).coeff d| ≤ (2 : ℤ) ^ n := by
          have h := coeff_prod_bound Finset.univ (fun i : Fin n => B.charmatrix (σ i) i) ?_ d
          · simpa using h
          · intro i _
            by_cases hsi : σ i = i
            · rw [hsi, Matrix.charmatrix_apply_eq]
              rcases hB (σ i) i with h0 | h1
              · rw [hsi] at h0; rw [h0, map_zero, sub_zero]
                refine ⟨by simp, fun k => ?_⟩
                by_cases hk : 1 = k <;> simp [Polynomial.coeff_X, hk]
              · rw [hsi] at h1; rw [h1, map_one]
                refine ⟨by compute_degree!, fun k => ?_⟩
                rcases k with _ | _ | k <;> simp [Polynomial.coeff_one, Polynomial.coeff_X]
            · rw [Matrix.charmatrix_apply_ne _ _ _ hsi]
              rcases hB (σ i) i with h0 | h1
              · rw [h0, map_zero, neg_zero]
                exact ⟨by simp, fun k => by simp⟩
              · rw [h1, map_one]
                refine ⟨by simp, fun k => ?_⟩
                cases k <;> simp [Polynomial.coeff_one]
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hsign | hsign <;>
          simpa [hsign] using hprod
    _ = (Nat.factorial n : ℤ) * (2 : ℤ) ^ n := by
        simp [Finset.sum_const, Fintype.card_perm]
    _ ≤ (n : ℤ) ^ n * (2 : ℤ) ^ n := by
        have hfac : (Nat.factorial n : ℤ) ≤ (n : ℤ) ^ n := by
          exact_mod_cast Nat.factorial_le_pow n
        gcongr
    _ = (2 * (n : ℤ)) ^ n := by rw [← mul_pow]; ring_nf
    _ ≤ (2 * (n : ℤ) + 2) ^ n := by
        gcongr
        omega

/-- Coefficient bound for any entry of charmatrix.adjugate of a (0,1)-matrix over Z. -/
lemma charmatrix_adjugate_zeroOne_coeff_bound {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ)
    (hB : ∀ i j, B i j = 0 ∨ B i j = 1) (a b : Fin n) (d : ℕ) :
    |(B.charmatrix.adjugate a b).coeff d| ≤ (2 * (n : ℤ) + 2) ^ n := by
  classical
  rw [Matrix.adjugate_apply, Matrix.det_apply, Polynomial.finsetSum_coeff]
  calc |∑ σ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign σ : ℤ) •
            ∏ i : Fin n, (B.charmatrix.updateRow b (Pi.single a 1)) (σ i) i).coeff d|
      ≤ ∑ σ : Equiv.Perm (Fin n),
          |((Equiv.Perm.sign σ : ℤ) •
            ∏ i : Fin n, (B.charmatrix.updateRow b (Pi.single a 1)) (σ i) i).coeff d| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), (2 : ℤ) ^ n := by
        apply Finset.sum_le_sum
        intro σ _
        rw [Polynomial.coeff_smul, zsmul_eq_mul, abs_mul]
        have hprod : |(∏ i : Fin n, (B.charmatrix.updateRow b (Pi.single a 1)) (σ i) i).coeff d| ≤
            (2 : ℤ) ^ n := by
          have h := coeff_prod_bound Finset.univ
            (fun i : Fin n => (B.charmatrix.updateRow b (Pi.single a 1)) (σ i) i) ?_ d
          · simpa using h
          · intro i _
            by_cases hsb : σ i = b
            · rw [hsb, Matrix.updateRow_self]
              by_cases hia : i = a
              · subst hia
                simp only [Pi.single_eq_same]
                exact ⟨by simp, fun k => by cases k <;> simp [Polynomial.coeff_one]⟩
              · simp only [Pi.single_eq_of_ne hia]
                exact ⟨by simp, fun k => by simp⟩
            · rw [Matrix.updateRow_ne hsb]
              by_cases hsi : σ i = i
              · rw [hsi, Matrix.charmatrix_apply_eq]
                rcases hB (σ i) i with h0 | h1
                · rw [hsi] at h0; rw [h0, map_zero, sub_zero]
                  refine ⟨by simp, fun k => ?_⟩
                  by_cases hk : 1 = k <;> simp [Polynomial.coeff_X, hk]
                · rw [hsi] at h1; rw [h1, map_one]
                  refine ⟨by compute_degree!, fun k => ?_⟩
                  rcases k with _ | _ | k <;> simp [Polynomial.coeff_one, Polynomial.coeff_X]
              · rw [Matrix.charmatrix_apply_ne _ _ _ hsi]
                rcases hB (σ i) i with h0 | h1
                · rw [h0, map_zero, neg_zero]
                  exact ⟨by simp, fun k => by simp⟩
                · rw [h1, map_one]
                  refine ⟨by simp, fun k => ?_⟩
                  cases k <;> simp [Polynomial.coeff_one]
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hsign | hsign <;>
          simpa [hsign] using hprod
    _ = (Nat.factorial n : ℤ) * (2 : ℤ) ^ n := by
        simp [Finset.sum_const, Fintype.card_perm]
    _ ≤ (n : ℤ) ^ n * (2 : ℤ) ^ n := by
        have hfac : (Nat.factorial n : ℤ) ≤ (n : ℤ) ^ n := by
          exact_mod_cast Nat.factorial_le_pow n
        gcongr
    _ = (2 * (n : ℤ)) ^ n := by rw [← mul_pow]; ring_nf
    _ ≤ (2 * (n : ℤ) + 2) ^ n := by
        gcongr
        omega

/-- Degree bound for entries of charmatrix.adjugate. -/
lemma charmatrix_adjugate_natDegree_le {n : ℕ} {R : Type} [CommRing R] [Nontrivial R]
    (B : Matrix (Fin n) (Fin n) R) (a b : Fin n) :
    (B.charmatrix.adjugate a b).natDegree ≤ n := by
  have h := OMA.R_mo_347272_R1_H1_R1.toggle B b a
  have hsub : B.charmatrix.adjugate a b = B.charpoly - (B + Matrix.single b a 1).charpoly := by
    linear_combination h
  rw [hsub]
  refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
  simp [Matrix.charpoly_natDegree_eq_dim]

/-- Parallel gluing of two matrices M1 and M2 via a source and a sink vertex. -/
private def parallelGlue {r1 r2 : ℕ} (M1 : Matrix (Fin r1) (Fin r1) ℤ) (a1 b1 : Fin r1)
    (M2 : Matrix (Fin r2) (Fin r2) ℤ) (a2 b2 : Fin r2) :
    Matrix ((Fin 1 ⊕ (Fin r1 ⊕ Fin r2)) ⊕ Fin 1) ((Fin 1 ⊕ (Fin r1 ⊕ Fin r2)) ⊕ Fin 1) ℤ :=
  Matrix.fromBlocks
    (Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℤ)
      (Matrix.fromCols (Matrix.single 0 a1 1) (Matrix.single 0 a2 1))
      0
      (Matrix.fromBlocks M1 0 0 M2))
    (Matrix.fromRows (0 : Matrix (Fin 1) (Fin 1) ℤ)
      (Matrix.fromRows (Matrix.single b1 0 1) (Matrix.single b2 0 1)))
    0
    (0 : Matrix (Fin 1) (Fin 1) ℤ)

lemma parallelGlue_bits {r1 r2 : ℕ} (M1 : Matrix (Fin r1) (Fin r1) ℤ) (a1 b1 : Fin r1)
    (M2 : Matrix (Fin r2) (Fin r2) ℤ) (a2 b2 : Fin r2)
    (h1 : ∀ i j, M1 i j = 0 ∨ M1 i j = 1) (h2 : ∀ i j, M2 i j = 0 ∨ M2 i j = 1) :
    ∀ i j, parallelGlue M1 a1 b1 M2 a2 b2 i j = 0 ∨
      parallelGlue M1 a1 b1 M2 a2 b2 i j = 1 := by
  rintro ((i | (i | i)) | i) ((j | (j | j)) | j) <;>
    simp only [parallelGlue, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromCols_apply_inl,
      Matrix.fromCols_apply_inr, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
      Matrix.zero_apply, Matrix.single_apply] <;>
    first | exact h1 _ _ | exact h2 _ _ | (split_ifs <;> simp) | simp

lemma parallelGlue_charpoly {r1 r2 : ℕ} (M1 : Matrix (Fin r1) (Fin r1) ℤ) (a1 b1 : Fin r1)
    (M2 : Matrix (Fin r2) (Fin r2) ℤ) (a2 b2 : Fin r2) :
    (parallelGlue M1 a1 b1 M2 a2 b2).charpoly =
      Polynomial.X ^ 2 * M1.charpoly * M2.charpoly := by
  unfold parallelGlue
  have hmz : ∀ {α β : Type}, (0 : Matrix α β ℤ).map Polynomial.C = 0 := fun {_ _} => by
    ext i j; simp
  simp only [Matrix.charpoly, Matrix.charmatrix_fromBlocks, hmz, neg_zero,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂]
  have h0 : ((0 : Matrix (Fin 1) (Fin 1) ℤ).charmatrix).det = Polynomial.X := by
    simp [Matrix.charmatrix_apply]
  rw [h0]
  ring

lemma parallelGlue_adjugate {r1 r2 : ℕ} (M1 : Matrix (Fin r1) (Fin r1) ℤ) (a1 b1 : Fin r1)
    (M2 : Matrix (Fin r2) (Fin r2) ℤ) (a2 b2 : Fin r2) :
    (parallelGlue M1 a1 b1 M2 a2 b2).charmatrix.adjugate
      (Sum.inl (Sum.inl 0)) (Sum.inr 0) =
      M2.charpoly * M1.charmatrix.adjugate a1 b1 +
      M1.charpoly * M2.charmatrix.adjugate a2 b2 := by
  let D := parallelGlue M1 a1 b1 M2 a2 b2
  let src : (Fin 1 ⊕ (Fin r1 ⊕ Fin r2)) ⊕ Fin 1 := Sum.inl (Sum.inl 0)
  let snk : (Fin 1 ⊕ (Fin r1 ⊕ Fin r2)) ⊕ Fin 1 := Sum.inr 0
  have hma := Matrix.mul_adjugate D.charmatrix
  let v0 : Polynomial ℤ := D.charmatrix.adjugate src snk
  let v1 : Fin r1 → Polynomial ℤ := fun i => D.charmatrix.adjugate (Sum.inl (Sum.inr (Sum.inl i))) snk
  let v2 : Fin r2 → Polynomial ℤ := fun i => D.charmatrix.adjugate (Sum.inl (Sum.inr (Sum.inr i))) snk
  let vs : Polynomial ℤ := D.charmatrix.adjugate snk snk
  have hsnk : Polynomial.X * vs = D.charpoly := by
    have h := congrArg (fun M => M snk snk) hma
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.smul_apply, Matrix.one_apply,
      ite_true, mul_one, smul_eq_mul] at h
    have h1 : ∀ x : Fin 1, D.charmatrix snk (Sum.inl (Sum.inl x)) = 0 := fun _ => by
      simp [D, snk, parallelGlue, Matrix.charmatrix_apply]
    have h2 : ∀ x : Fin r1, D.charmatrix snk (Sum.inl (Sum.inr (Sum.inl x))) = 0 := fun _ => by
      simp [D, snk, parallelGlue, Matrix.charmatrix_apply]
    have h3 : ∀ x : Fin r2, D.charmatrix snk (Sum.inl (Sum.inr (Sum.inr x))) = 0 := fun _ => by
      simp [D, snk, parallelGlue, Matrix.charmatrix_apply]
    simp only [h1, h2, h3, zero_mul, Finset.sum_const_zero, zero_add, add_zero,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at h
    have h4 : D.charmatrix snk snk = Polynomial.X := by
      simp [D, snk, parallelGlue, Matrix.charmatrix_apply]
    change D.charmatrix snk snk * vs = D.charmatrix.det at h
    rw [h4] at h
    exact h
  have hvs : vs = Polynomial.X * M1.charpoly * M2.charpoly := by
    apply mul_left_cancel₀ Polynomial.X_ne_zero
    rw [hsnk, parallelGlue_charpoly]
    ring
  have hv1 : M1.charmatrix.mulVec v1 = fun i => if i = b1 then vs else 0 := by
    funext i
    have h := congrArg (fun M => M (Sum.inl (Sum.inr (Sum.inl i))) snk) hma
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.smul_apply, Matrix.one_apply,
      snk, Sum.inl_ne_inr, ite_false, mul_zero, smul_eq_mul] at h
    have h0 : ∀ x : Fin 1, D.charmatrix (Sum.inl (Sum.inr (Sum.inl i))) (Sum.inl (Sum.inl x)) = 0 :=
      fun _ => by simp [D, parallelGlue, Matrix.charmatrix_apply]
    have h2 : ∀ x : Fin r2, D.charmatrix (Sum.inl (Sum.inr (Sum.inl i)))
        (Sum.inl (Sum.inr (Sum.inr x))) = 0 :=
      fun _ => by simp [D, parallelGlue, Matrix.charmatrix_apply]
    have h1 : ∀ x : Fin r1, D.charmatrix (Sum.inl (Sum.inr (Sum.inl i)))
        (Sum.inl (Sum.inr (Sum.inl x))) = M1.charmatrix i x := fun x => by
      by_cases hix : i = x
      · subst hix; simp [D, parallelGlue, Matrix.charmatrix_apply]
      · simp [D, parallelGlue, Matrix.charmatrix_apply, hix]
    have hs : D.charmatrix (Sum.inl (Sum.inr (Sum.inl i))) (Sum.inr 0) = if i = b1 then -1 else 0 := by
      by_cases hib : i = b1
      · subst hib; simp [D, parallelGlue, Matrix.charmatrix_apply, Matrix.single_apply]
      · simp [D, parallelGlue, Matrix.charmatrix_apply, Matrix.single_apply, Ne.symm hib, hib]
    simp only [h0, h2, h1, zero_mul, Finset.sum_const_zero, zero_add, add_zero,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at h
    rw [hs] at h
    change (M1.charmatrix.mulVec v1) i + (if i = b1 then (-1 : Polynomial ℤ) else 0) * vs = 0 at h
    split_ifs at h ⊢ <;> linear_combination h
  have hv2 : M2.charmatrix.mulVec v2 = fun i => if i = b2 then vs else 0 := by
    funext i
    have h := congrArg (fun M => M (Sum.inl (Sum.inr (Sum.inr i))) snk) hma
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.smul_apply, Matrix.one_apply,
      snk, Sum.inl_ne_inr, ite_false, mul_zero, smul_eq_mul] at h
    have h0 : ∀ x : Fin 1, D.charmatrix (Sum.inl (Sum.inr (Sum.inr i))) (Sum.inl (Sum.inl x)) = 0 :=
      fun _ => by simp [D, parallelGlue, Matrix.charmatrix_apply]
    have h1 : ∀ x : Fin r1, D.charmatrix (Sum.inl (Sum.inr (Sum.inr i)))
        (Sum.inl (Sum.inr (Sum.inl x))) = 0 :=
      fun _ => by simp [D, parallelGlue, Matrix.charmatrix_apply]
    have h2 : ∀ x : Fin r2, D.charmatrix (Sum.inl (Sum.inr (Sum.inr i)))
        (Sum.inl (Sum.inr (Sum.inr x))) = M2.charmatrix i x := fun x => by
      by_cases hix : i = x
      · subst hix; simp [D, parallelGlue, Matrix.charmatrix_apply]
      · simp [D, parallelGlue, Matrix.charmatrix_apply, hix]
    have hs : D.charmatrix (Sum.inl (Sum.inr (Sum.inr i))) (Sum.inr 0) = if i = b2 then -1 else 0 := by
      by_cases hib : i = b2
      · subst hib; simp [D, parallelGlue, Matrix.charmatrix_apply, Matrix.single_apply]
      · simp [D, parallelGlue, Matrix.charmatrix_apply, Matrix.single_apply, Ne.symm hib, hib]
    simp only [h0, h1, h2, zero_mul, Finset.sum_const_zero, zero_add, add_zero,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at h
    rw [hs] at h
    change (M2.charmatrix.mulVec v2) i + (if i = b2 then (-1 : Polynomial ℤ) else 0) * vs = 0 at h
    split_ifs at h ⊢ <;> linear_combination h
  have hv1a : M1.charpoly * v1 a1 = M1.charmatrix.adjugate a1 b1 * vs := by
    have h := congrFun (congrArg M1.charmatrix.adjugate.mulVec hv1) a1
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at h
    simpa [Matrix.mulVec, dotProduct, Matrix.charpoly] using h
  have hv2a : M2.charpoly * v2 a2 = M2.charmatrix.adjugate a2 b2 * vs := by
    have h := congrFun (congrArg M2.charmatrix.adjugate.mulVec hv2) a2
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at h
    simpa [Matrix.mulVec, dotProduct, Matrix.charpoly] using h
  have hsrc : Polynomial.X * v0 = v1 a1 + v2 a2 := by
    have h := congrArg (fun M => M src snk) hma
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul] at h
    have hne : src ≠ snk := Sum.inl_ne_inr
    rw [if_neg hne, mul_zero] at h
    have h0 : D.charmatrix src src = Polynomial.X := by
      simp [D, src, parallelGlue, Matrix.charmatrix_apply]
    have hs : D.charmatrix src snk = 0 := by
      simp [D, src, snk, parallelGlue, Matrix.charmatrix_apply]
    have h1 : ∑ x : Fin r1, D.charmatrix src (Sum.inl (Sum.inr (Sum.inl x))) * v1 x = -v1 a1 := by
      rw [Finset.sum_eq_single a1]
      · simp [D, src, parallelGlue, Matrix.charmatrix_apply, Matrix.single_apply]
      · intro x _ hxa
        simp [D, src, parallelGlue, Matrix.charmatrix_apply, Matrix.single_apply, hxa.symm]
      · intro ha; exact absurd (Finset.mem_univ a1) ha
    have h2 : ∑ x : Fin r2, D.charmatrix src (Sum.inl (Sum.inr (Sum.inr x))) * v2 x = -v2 a2 := by
      rw [Finset.sum_eq_single a2]
      · simp [D, src, parallelGlue, Matrix.charmatrix_apply, Matrix.single_apply]
      · intro x _ hxa
        simp [D, src, parallelGlue, Matrix.charmatrix_apply, Matrix.single_apply, hxa.symm]
      · intro ha; exact absurd (Finset.mem_univ a2) ha
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at h
    have h' : D.charmatrix src src * v0 +
        ((∑ x : Fin r1, D.charmatrix src (Sum.inl (Sum.inr (Sum.inl x))) * v1 x) +
         (∑ x : Fin r2, D.charmatrix src (Sum.inl (Sum.inr (Sum.inr x))) * v2 x)) +
        D.charmatrix src snk * vs = 0 := h
    rw [h0, h1, h2, hs, zero_mul, add_zero] at h'
    linear_combination h'
  have hne : Polynomial.X * M1.charpoly * M2.charpoly ≠ 0 :=
    mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero M1.charpoly_monic.ne_zero) M2.charpoly_monic.ne_zero
  apply mul_left_cancel₀ hne
  calc Polynomial.X * M1.charpoly * M2.charpoly * v0
      = M1.charpoly * M2.charpoly * (Polynomial.X * v0) := by ring
    _ = M2.charpoly * (M1.charpoly * v1 a1) + M1.charpoly * (M2.charpoly * v2 a2) := by
        rw [hsrc]; ring
    _ = M2.charpoly * (M1.charmatrix.adjugate a1 b1 * vs) +
        M1.charpoly * (M2.charmatrix.adjugate a2 b2 * vs) := by rw [hv1a, hv2a]
    _ = Polynomial.X * M1.charpoly * M2.charpoly *
        (M2.charpoly * M1.charmatrix.adjugate a1 b1 +
         M1.charpoly * M2.charmatrix.adjugate a2 b2) := by rw [hvs]; ring

/-- Padding a matrix by isolated zero vertices multiplies both charpoly and adjugate by X^s. -/
lemma pad_zero_charpoly_adjugate {r0 s : ℕ} (M : Matrix (Fin r0) (Fin r0) ℤ) (a b : Fin r0) :
    let P : Matrix (Fin r0 ⊕ Fin s) (Fin r0 ⊕ Fin s) ℤ := Matrix.fromBlocks M 0 0 0
    P.charpoly = Polynomial.X ^ s * M.charpoly ∧
    P.charmatrix.adjugate (Sum.inl a) (Sum.inl b) =
      Polynomial.X ^ s * M.charmatrix.adjugate a b := by
  intro P
  have hch : P.charmatrix =
      Matrix.fromBlocks M.charmatrix 0 0 (Matrix.scalar (Fin s) Polynomial.X) := by
    ext (i | i) (j | j)
    · by_cases hij : i = j
      · subst hij; simp [P, Matrix.charmatrix_apply]
      · simp [P, Matrix.charmatrix_apply, hij]
    · simp [P, Matrix.charmatrix_apply]
    · simp [P, Matrix.charmatrix_apply]
    · by_cases hij : i = j
      · subst hij; simp [P, Matrix.charmatrix_apply]
      · simp [P, Matrix.charmatrix_apply, hij]
  have hp : P.charpoly = Polynomial.X ^ s * M.charpoly := by
    rw [Matrix.charpoly, hch, Matrix.det_fromBlocks_zero₁₂, Matrix.scalar_apply,
      Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp [Matrix.charpoly, mul_comm]
  refine ⟨hp, ?_⟩
  -- Use block equation P.charmatrix * P.charmatrix.adjugate = P.charpoly • 1 directly
  have hma := Matrix.mul_adjugate P.charmatrix
  let Q : Matrix (Fin r0) (Fin r0) (Polynomial ℤ) :=
    Matrix.of fun i j => P.charmatrix.adjugate (Sum.inl i) (Sum.inl j)
  have hMQ : M.charmatrix * Q = P.charpoly • 1 := by
    apply Matrix.ext; intro i j
    have hij := congrArg (fun X => X (Sum.inl i) (Sum.inl j)) hma
    simp only [hch, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Q, Matrix.of_apply] at hij ⊢
    simpa only [Matrix.charpoly, hch, Sum.inl.injEq] using hij
  have h4 := congrArg (fun X => M.charmatrix.adjugate * X) hMQ
  rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_smul, Matrix.mul_one, hp] at h4
  have hab := congrArg (fun X => X a b) h4
  simp only [Matrix.smul_apply, smul_eq_mul, Q, Matrix.of_apply] at hab
  apply mul_left_cancel₀ M.charpoly_monic.ne_zero
  change M.charpoly * P.charmatrix.adjugate (Sum.inl a) (Sum.inl b) = _
  simp only [Matrix.charpoly] at hab ⊢
  rw [hab]
  ring

/-- Nilpotent Jordan block handles the r >= n case completely. -/
lemma jordan_case {k n r d : ℕ} (hr : n ≤ r) (hrpos : 0 < r)
    (P : Fin (2 ^ (d + 1)) → (Fin k → Bool) → Bool → Polynomial ℂ)
    (hP : ∀ x z t, ∃ A : Matrix (Fin n) (Fin n) ℂ,
      (∀ i j, A i j = 0 ∨ A i j = 1) ∧ A.charpoly = P x z t)
    (hinj : Function.Injective P) :
    ∃ (D : Matrix (Fin r) (Fin r) ℂ) (a b : Fin r) (e : Fin (2 ^ d) → Fin (2 ^ (d + 1))),
      (∀ i j, D i j = 0 ∨ D i j = 1) ∧
      Function.Injective (fun x => fun z =>
        D.charpoly * P (e x) z false + D.charmatrix.adjugate a b *
          (P (e x) z true - P (e x) z false)) := by
  let D : Matrix (Fin r) (Fin r) ℂ :=
    Matrix.of fun i j => if i.val + 1 = j.val then (1 : ℂ) else 0
  have hDbits : ∀ i j, D i j = 0 ∨ D i j = 1 := by
    intro i j; simp only [D, Matrix.of_apply]; split_ifs <;> simp
  have hDpow : D ^ r = 0 := by
    have hpow : ∀ m : ℕ, ∀ i j : Fin r, (D ^ m) i j = if i.val + m = j.val then 1 else 0 := by
      intro m
      induction m with
      | zero =>
        intro i j
        simp only [pow_zero, Matrix.one_apply, add_zero, Fin.ext_iff]
      | succ m ih =>
        intro i j
        rw [pow_succ, Matrix.mul_apply]
        by_cases hlt : i.val + m < r
        · let mid : Fin r := ⟨i.val + m, hlt⟩
          rw [Finset.sum_eq_single mid]
          · rw [ih i mid]
            simp [mid, D, Nat.add_assoc]
          · intro x _ hx
            rw [ih i x]
            have hne : i.val + m ≠ x.val := fun h => hx (Fin.ext h.symm)
            simp [hne]
          · intro hm; exact absurd (Finset.mem_univ mid) hm
        · have hzero : ∀ x : Fin r, (D ^ m) i x * D x j = 0 := by
            intro x
            rw [ih i x]
            have hne : i.val + m ≠ x.val := by omega
            simp [hne]
          rw [Finset.sum_eq_zero (fun x _ => hzero x)]
          have hne : i.val + (m + 1) ≠ j.val := by omega
          simp [hne]
    ext i j
    rw [hpow r i j]
    have hne : i.val + r ≠ j.val := by omega
    simp [hne]
  have hDchar : D.charpoly = Polynomial.X ^ r := by
    have htri : Matrix.BlockTriangular D.charmatrix id := by
      intro i j hij
      have hij' : j.val < i.val := hij
      have hne1 : i ≠ j := ne_of_gt hij
      have hne2 : i.val + 1 ≠ j.val := by omega
      simp [Matrix.charmatrix_apply_ne _ _ _ hne1, D, hne2]
    rw [Matrix.charpoly, Matrix.det_of_upperTriangular htri]
    have hdiag : ∀ i : Fin r, D.charmatrix i i = Polynomial.X := by
      intro i
      have hne : i.val + 1 ≠ i.val := by omega
      simp [Matrix.charmatrix_apply_eq, D, hne]
    simp only [hdiag, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hDadj : D.charmatrix.adjugate ⟨0, hrpos⟩ ⟨r - 1, by omega⟩ = 1 := by
    let Q : Matrix (Fin r) (Fin r) (Polynomial ℂ) :=
      ∑ m ∈ Finset.range r, ((Polynomial.X : Polynomial ℂ) ^ (r - 1 - m)) • (D ^ m).map Polynomial.C
    have hDQ : D.charmatrix * Q = ((Polynomial.X : Polynomial ℂ) ^ r) • 1 := by
      have hsplit : D.charmatrix = (Polynomial.X : Polynomial ℂ) • 1 - D.map Polynomial.C := by
        apply Matrix.ext; intro i j
        by_cases hij : i = j <;> simp [Matrix.charmatrix_apply, Matrix.one_apply, hij]
      rw [hsplit, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
      simp only [Q, Finset.smul_sum, Matrix.mul_sum, Matrix.mul_smul, smul_smul,
        ← Matrix.map_mul, ← pow_succ']
      have h1 : ∑ m ∈ Finset.range r, ((Polynomial.X : Polynomial ℂ) ^ (r - 1 - m + 1)) •
          (D ^ m).map Polynomial.C =
          ((Polynomial.X : Polynomial ℂ) ^ r) • 1 + ∑ m ∈ Finset.range (r - 1),
            ((Polynomial.X : Polynomial ℂ) ^ (r - 1 - m)) • (D ^ (m + 1)).map Polynomial.C := by
        rcases Nat.exists_eq_succ_of_ne_zero hrpos.ne' with ⟨r', hr'⟩
        subst hr'
        rw [Finset.sum_range_succ']
        simp only [pow_zero, Matrix.map_one _ (map_zero Polynomial.C) (map_one Polynomial.C),
          Nat.sub_zero, Nat.add_sub_cancel]
        rw [add_comm]
        congr 1
        apply Finset.sum_congr rfl
        intro m hm
        have hmlt : m < r' := Finset.mem_range.mp hm
        congr 1
        congr 1
        omega
      have h2 : ∑ m ∈ Finset.range r, ((Polynomial.X : Polynomial ℂ) ^ (r - 1 - m)) •
          (D ^ (m + 1)).map Polynomial.C =
          ∑ m ∈ Finset.range (r - 1),
            ((Polynomial.X : Polynomial ℂ) ^ (r - 1 - m)) • (D ^ (m + 1)).map Polynomial.C := by
        rcases Nat.exists_eq_succ_of_ne_zero hrpos.ne' with ⟨r', hr'⟩
        subst hr'
        rw [Finset.sum_range_succ]
        simp [hDpow]
      rw [h1, h2, add_sub_cancel_right]
    have hmul : D.charpoly • Q = ((Polynomial.X : Polynomial ℂ) ^ r) • D.charmatrix.adjugate := by
      calc D.charpoly • Q = (D.charmatrix.adjugate * D.charmatrix) * Q := by
            rw [Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]; rfl
        _ = D.charmatrix.adjugate * (D.charmatrix * Q) := Matrix.mul_assoc _ _ _
        _ = ((Polynomial.X : Polynomial ℂ) ^ r) • D.charmatrix.adjugate := by rw [hDQ, Matrix.mul_smul, Matrix.mul_one]
    rw [hDchar] at hmul
    have hQeq : Q = D.charmatrix.adjugate := by
      apply Matrix.ext; intro i j
      have hij := congrArg (fun M => M i j) hmul
      simp only [Matrix.smul_apply, smul_eq_mul] at hij
      exact mul_left_cancel₀ (pow_ne_zero r Polynomial.X_ne_zero) hij
    rw [← hQeq]
    have hpow : ∀ m : ℕ, ∀ i j : Fin r, (D ^ m) i j = if i.val + m = j.val then 1 else 0 := by
      intro m
      induction m with
      | zero =>
        intro i j
        simp only [pow_zero, Matrix.one_apply, add_zero, Fin.ext_iff]
      | succ m ih =>
        intro i j
        rw [pow_succ, Matrix.mul_apply]
        by_cases hlt : i.val + m < r
        · let mid : Fin r := ⟨i.val + m, hlt⟩
          rw [Finset.sum_eq_single mid]
          · rw [ih i mid]
            simp [mid, D, Nat.add_assoc]
          · intro x _ hx
            rw [ih i x]
            have hne : i.val + m ≠ x.val := fun h => hx (Fin.ext h.symm)
            simp [hne]
          · intro hm; exact absurd (Finset.mem_univ mid) hm
        · have hzero : ∀ x : Fin r, (D ^ m) i x * D x j = 0 := by
            intro x
            rw [ih i x]
            have hne : i.val + m ≠ x.val := by omega
            simp [hne]
          rw [Finset.sum_eq_zero (fun x _ => hzero x)]
          have hne : i.val + (m + 1) ≠ j.val := by omega
          simp [hne]
    simp only [Q, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (r - 1)]
    · rw [hpow (r - 1)]
      simp only [Fin.val_mk, zero_add, ite_true, Nat.sub_self, pow_zero, map_one, one_mul]
    · intro m hm hne
      rw [hpow m]
      have hne' : 0 + m ≠ r - 1 := by omega
      simp [hne, hne']
    · intro hmem
      exact absurd (Finset.mem_range.mpr (by omega)) hmem
  let e : Fin (2 ^ d) → Fin (2 ^ (d + 1)) := fun x =>
    ⟨x.val, lt_trans x.isLt (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self d))⟩
  refine ⟨D, ⟨0, hrpos⟩, ⟨r - 1, by omega⟩, e, hDbits, ?_⟩
  intro x y hxy
  have hdeg : ∀ u z, (P u z true - P u z false).natDegree < r ∨
      P u z true - P u z false = 0 := by
    intro u z
    obtain ⟨A1, _, hA1⟩ := hP u z true
    obtain ⟨A0, _, hA0⟩ := hP u z false
    rw [← hA1, ← hA0]
    by_cases h0 : A1.charpoly - A0.charpoly = 0
    · exact Or.inr h0
    · left
      by_cases hn0 : n = 0
      · subst hn0
        have heq : A1.charpoly = A0.charpoly := by
          rw [Matrix.charpoly, Matrix.charpoly, Matrix.det_isEmpty, Matrix.det_isEmpty]
        exact absurd (sub_eq_zero.mpr heq) h0
      · have hlt : (A1.charpoly - A0.charpoly).natDegree < n := by
          apply lt_of_le_of_ne
          · refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
            simp [Matrix.charpoly_natDegree_eq_dim]
          · intro hEq
            have hdim1 : A1.charpoly.natDegree = n := by simpa using A1.charpoly_natDegree_eq_dim
            have hdim0 : A0.charpoly.natDegree = n := by simpa using A0.charpoly_natDegree_eq_dim
            have hlc : (A1.charpoly - A0.charpoly).coeff n = 0 := by
              have h1 : A1.charpoly.coeff n = 1 := by
                have h := A1.charpoly_monic.coeff_natDegree; rwa [hdim1] at h
              have h0' : A0.charpoly.coeff n = 1 := by
                have h := A0.charpoly_monic.coeff_natDegree; rwa [hdim0] at h
              rw [Polynomial.coeff_sub, h1, h0', sub_self]
            have hne := Polynomial.leadingCoeff_ne_zero.mpr h0
            rw [Polynomial.leadingCoeff, hEq] at hne
            exact hne hlc
        omega
  have hexy : e x = e y := by
    apply hinj
    funext z t
    have hz := congrFun hxy z
    simp only [hDchar, hDadj, one_mul] at hz
    have hdiff : Polynomial.X ^ r * (P (e x) z false - P (e y) z false) =
        (P (e y) z true - P (e y) z false) - (P (e x) z true - P (e x) z false) := by
      linear_combination hz
    have hzero_f : P (e x) z false = P (e y) z false := by
      by_contra hne
      have hne' : P (e x) z false - P (e y) z false ≠ 0 := sub_ne_zero.mpr hne
      have hdegL : r ≤ (Polynomial.X ^ r * (P (e x) z false - P (e y) z false)).natDegree := by
        rw [Polynomial.natDegree_mul (pow_ne_zero r Polynomial.X_ne_zero) hne',
          Polynomial.natDegree_X_pow]
        omega
      rw [hdiff] at hdegL
      have hdegR : ((P (e y) z true - P (e y) z false) -
          (P (e x) z true - P (e x) z false)).natDegree < r := by
        refine lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt ?_ ?_)
        · rcases hdeg (e y) z with h | h
          · exact h
          · rw [h, Polynomial.natDegree_zero]; exact hrpos
        · rcases hdeg (e x) z with h | h
          · exact h
          · rw [h, Polynomial.natDegree_zero]; exact hrpos
      omega
    cases t
    · exact hzero_f
    · rw [hzero_f, sub_self, mul_zero] at hdiff
      linear_combination hdiff
  exact Fin.ext (by simpa [e] using congrArg Fin.val hexy)

/-- Step H1: Companion-block (0,1)-matrix gadget family M_alpha. -/
def H1 : Prop :=
  ∀ᶠ r : ℕ in atTop,
    ∃ (r1 p K : ℕ)
      (M : Fin K → Matrix (Fin r1) (Fin r1) ℤ)
      (a b : Fin r1)
      (Dpol M0 : Fin K → Polynomial ℤ),
      r1 ≤ r / 3 ∧
      Nat.Prime p ∧ 5 ≤ p ∧ p ≤ r ∧
      (r / 200) ^ (r / 50) ≤ K ∧ 0 < K ∧
      (∀ α i j, M α i j = 0 ∨ M α i j = 1) ∧
      (∀ α, (M α).charpoly = M0 α * Dpol α) ∧
      (∀ α, (Dpol α).Monic) ∧
      (∀ α, (M0 α).Monic) ∧
      (∀ α, (Dpol α).natDegree ≤ r1) ∧
      (∀ α, (M0 α).natDegree ≤ r1) ∧
      (∀ α, (Dpol α).eval 0 ≠ 0) ∧
      (∀ α (C : ℤ), (r : ℤ) ≤ C →
        IsCoprime ((Dpol α).map (Int.castRingHom ℚ))
          (Polynomial.X ^ 2 - Polynomial.C (C : ℚ))) ∧
      (∀ α, IsCoprime ((M0 α).map (Int.castRingHom ℚ)) ((Dpol α).map (Int.castRingHom ℚ))) ∧
      (∀ α, IsCoprime (((M α).charmatrix.adjugate a b).map (Int.castRingHom ℚ))
        ((Dpol α).map (Int.castRingHom ℚ))) ∧
      (∀ α d, |(Dpol α).coeff d| ≤ (4 * (r : ℤ) + 4) ^ (2 * r)) ∧
      (∀ α d, |(M0 α).coeff d| ≤ (4 * (r : ℤ) + 4) ^ (2 * r)) ∧
      Function.Injective (fun α : Fin K => (Dpol α).map (Int.castRingHom (ZMod p)))

/-- Step H2: Horner-block (0,1)-matrix gadget family M_z. -/
def H2 : Prop :=
  ∀ᶠ r : ℕ in atTop,
    ∃ (r2 Kz s2 s3 : ℕ) (c2 : ℤ)
      (M : Fin Kz → Matrix (Fin r2) (Fin r2) ℤ)
      (a b : Fin r2)
      (Pstar Jpol : Polynomial ℤ)
      (zval : Fin Kz → ℤ),
      r2 ≤ r / 3 ∧
      r ^ (r / 4000) ≤ Kz ∧ 0 < Kz ∧
      (r : ℤ) ≤ c2 ∧ c2 ≤ (4 * (r : ℤ) + 4) ^ 2 ∧
      s2 + 2 ≤ r2 ∧ s3 + 2 ≤ r2 ∧
      (∀ iz i j, M iz i j = 0 ∨ M iz i j = 1) ∧
      (∀ iz, (M iz).charpoly = Polynomial.X ^ s2 * (Polynomial.X ^ 2 - Polynomial.C c2)) ∧
      (∀ iz, 2 * (M iz).charmatrix.adjugate a b = Pstar + Polynomial.C (zval iz) * Jpol) ∧
      Jpol ≠ 0 ∧
      Pstar.natDegree ≤ 2 * r ∧ Jpol.natDegree ≤ 2 * r ∧
      (∀ d, |Pstar.coeff d| ≤ (4 * (r : ℤ) + 4) ^ (2 * r)) ∧
      (∀ d, |Jpol.coeff d| ≤ (4 * (r : ℤ) + 4) ^ (2 * r)) ∧
      Function.Injective zval ∧
      (∀ iz, |zval iz| ≤ (4 * (r : ℤ) + 4) ^ r)

/-- Step H3: Tang-Wang Lemma 5.1 (pure polynomial separation over Z[X] / Q[X] / F_p[X]). -/
def H3 : Prop :=
  ∀ (k : ℕ) (δ : ℝ), 0 < δ → ∀ᶠ n : ℕ in atTop,
    ∀ (r d : ℕ), δ * n ≤ r → r < n → d + 1 ≤ n ^ 2 →
    ∀ (p K Kz : ℕ)
      (Dpol Apol Bpol Cpol : Fin K → Polynomial ℤ)
      (zval : Fin Kz → ℤ)
      (P : Fin (2 ^ (d + 1)) → (Fin k → Bool) → Bool → Polynomial ℤ),
      Nat.Prime p → 5 ≤ p → p ≤ r →
      (r / 200) ^ (r / 50) ≤ K → 0 < K →
      r ^ (r / 4000) ≤ Kz → 0 < Kz →
      (∀ α, (Dpol α).Monic) →
      (∀ α, IsCoprime ((Apol α).map (Int.castRingHom ℚ)) ((Dpol α).map (Int.castRingHom ℚ))) →
      (∀ α, IsCoprime ((Bpol α).map (Int.castRingHom ℚ)) ((Dpol α).map (Int.castRingHom ℚ))) →
      (∀ α, Cpol α ≠ 0) →
      (∀ α, (Dpol α).natDegree ≤ 4 * r ∧ (Apol α).natDegree ≤ 4 * r ∧
            (Bpol α).natDegree ≤ 4 * r ∧ (Cpol α).natDegree ≤ 4 * r) →
      (∀ α m, |(Dpol α).coeff m| ≤ (4 * (r : ℤ) + 4) ^ (10 * r) ∧
              |(Apol α).coeff m| ≤ (4 * (r : ℤ) + 4) ^ (10 * r) ∧
              |(Bpol α).coeff m| ≤ (4 * (r : ℤ) + 4) ^ (10 * r) ∧
              |(Cpol α).coeff m| ≤ (4 * (r : ℤ) + 4) ^ (10 * r)) →
      Function.Injective (fun α : Fin K => (Dpol α).map (Int.castRingHom (ZMod p))) →
      Function.Injective zval →
      (∀ iz, |zval iz| ≤ (4 * (r : ℤ) + 4) ^ r) →
      (∀ x z t, (P x z t).natDegree ≤ n ∧ ∀ m, |(P x z t).coeff m| ≤ (2 * (n : ℤ) + 2) ^ n) →
      Function.Injective P →
      ∃ (α : Fin K) (iz : Fin Kz) (e : Fin (2 ^ d) → Fin (2 ^ (d + 1))),
        Function.Injective (fun x => fun z =>
          Apol α * Dpol α * P (e x) z false +
          (Bpol α + Polynomial.C (zval iz) * Cpol α * Dpol α) *
            (P (e x) z true - P (e x) z false))

/-- Helper: coefficient bound for a product of two bounded polynomials. -/
lemma coeff_mul_bound (f g : Polynomial ℤ) (df dg : ℕ) (Bf Bg : ℤ)
    (hdf : f.natDegree ≤ df) (hBf : ∀ m, |f.coeff m| ≤ Bf) (hBg : ∀ m, |g.coeff m| ≤ Bg)
    (hBf0 : 0 ≤ Bf) (hBg0 : 0 ≤ Bg) (m : ℕ) :
    |(f * g).coeff m| ≤ ((df + 1 : ℕ) : ℤ) * Bf * Bg := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => f.coeff i * g.coeff j)]
  have hsub : ∑ i ∈ Finset.range (m + 1), f.coeff i * g.coeff (m - i) =
      ∑ i ∈ Finset.range (df + 1), if i ≤ m then f.coeff i * g.coeff (m - i) else 0 := by
    have h1 : ∀ i, df + 1 ≤ i → f.coeff i * g.coeff (m - i) = 0 := by
      intro i hi
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    symm
    refine Finset.sum_subset_zero_on_sdiff ?_ ?_ (fun _ _ => rfl)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      exact Finset.mem_range.mpr (by omega)
    · intro i hi
      simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_filter, not_and] at hi
      have hgt : df + 1 ≤ i := by
        by_contra hlt
        exact (hi.2 (by omega)) (by omega)
      exact h1 i hgt
  rw [hsub]
  calc |∑ i ∈ Finset.range (df + 1), if i ≤ m then f.coeff i * g.coeff (m - i) else 0|
      ≤ ∑ i ∈ Finset.range (df + 1), |if i ≤ m then f.coeff i * g.coeff (m - i) else 0| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range (df + 1), (Bf * Bg) := by
        apply Finset.sum_le_sum
        intro i _
        split_ifs
        · rw [abs_mul]; exact mul_le_mul (hBf i) (hBg (m - i)) (abs_nonneg _) hBf0
        · rw [abs_zero]; exact mul_nonneg hBf0 hBg0
    _ = ((df + 1 : ℕ) : ℤ) * Bf * Bg := by
        simp [Finset.sum_const, mul_assoc]

private lemma main_coeff_bounds {r r1 r2 : ℕ}
    (hr100 : 100 ≤ r) (hr1 : r1 ≤ r / 3) (hr2 : r2 ≤ r / 3)
    (Dpol M0 Q2 Pstar Jpol R1 : Polynomial ℤ)
    (hDdeg : Dpol.natDegree ≤ r1) (hM0deg : M0.natDegree ≤ r1)
    (hQ2_deg : Q2.natDegree ≤ r2)
    (hDcoeff : ∀ d, |Dpol.coeff d| ≤ (4 * (r : ℤ) + 4) ^ (2 * r))
    (hM0coeff : ∀ d, |M0.coeff d| ≤ (4 * (r : ℤ) + 4) ^ (2 * r))
    (hQ2_coeff : ∀ d, |Q2.coeff d| ≤ (4 * (r : ℤ) + 4) ^ 2)
    (hPcoeff : ∀ d, |Pstar.coeff d| ≤ (4 * (r : ℤ) + 4) ^ (2 * r))
    (hJcoeff : ∀ d, |Jpol.coeff d| ≤ (4 * (r : ℤ) + 4) ^ (2 * r))
    (hR1c : ∀ d, |R1.coeff d| ≤ (4 * (r : ℤ) + 4) ^ r)
    (m : ℕ) :
    |Dpol.coeff m| ≤ (4 * (r : ℤ) + 4) ^ (10 * r) ∧
    |(2 * Polynomial.X ^ 2 * M0 * Q2).coeff m| ≤ (4 * (r : ℤ) + 4) ^ (10 * r) ∧
    |(2 * Q2 * R1 + M0 * Dpol * Pstar).coeff m| ≤ (4 * (r : ℤ) + 4) ^ (10 * r) ∧
    |(M0 * Jpol).coeff m| ≤ (4 * (r : ℤ) + 4) ^ (10 * r) := by
  generalize hBdef : 4 * (r : ℤ) + 4 = B
  have hB1 : 1 ≤ B := by omega
  have hBpos : 0 ≤ B := by omega
  have hDcoeff' : ∀ d, |Dpol.coeff d| ≤ B ^ (2 * r) := by rwa [← hBdef]
  have hM0coeff' : ∀ d, |M0.coeff d| ≤ B ^ (2 * r) := by rwa [← hBdef]
  have hQ2_coeff' : ∀ d, |Q2.coeff d| ≤ B ^ 2 := by rwa [← hBdef]
  have hPcoeff' : ∀ d, |Pstar.coeff d| ≤ B ^ (2 * r) := by rwa [← hBdef]
  have hJcoeff' : ∀ d, |Jpol.coeff d| ≤ B ^ (2 * r) := by rwa [← hBdef]
  have hR1c' : ∀ d, |R1.coeff d| ≤ B ^ r := by rwa [← hBdef]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact le_trans (hDcoeff' m) (pow_le_pow_right₀ hB1 (by omega))
  · have hMQ : ∀ u, |(M0 * Q2).coeff u| ≤ ((r1 + 1 : ℕ) : ℤ) * B ^ (2 * r) * B ^ 2 :=
      coeff_mul_bound M0 Q2 r1 r2 (B ^ (2 * r)) (B ^ 2) hM0deg hM0coeff'
        hQ2_coeff' (pow_nonneg hBpos _) (pow_nonneg hBpos _)
    have hA : |(2 * Polynomial.X ^ 2 * M0 * Q2).coeff m| = |2 * (Polynomial.X ^ 2 * (M0 * Q2)).coeff m| := by
      rw [show (2 : Polynomial ℤ) * Polynomial.X ^ 2 * M0 * Q2 =
        Polynomial.C 2 * (Polynomial.X ^ 2 * (M0 * Q2)) by simp [mul_assoc]]
      rw [Polynomial.coeff_C_mul]
    rw [hA, abs_mul, show |(2 : ℤ)| = 2 by norm_num, Polynomial.coeff_X_pow_mul']
    split_ifs
    · have h2r : 2 * ((r1 + 1 : ℕ) : ℤ) ≤ B := by omega
      have hnn : 0 ≤ B ^ (2 * r) * B ^ 2 := mul_nonneg (pow_nonneg hBpos _) (pow_nonneg hBpos _)
      calc 2 * |(M0 * Q2).coeff (m - 2)|
          ≤ 2 * (((r1 + 1 : ℕ) : ℤ) * B ^ (2 * r) * B ^ 2) :=
            mul_le_mul_of_nonneg_left (hMQ (m - 2)) (by norm_num)
        _ = (2 * ((r1 + 1 : ℕ) : ℤ)) * (B ^ (2 * r) * B ^ 2) := by ring
        _ ≤ B * (B ^ (2 * r) * B ^ 2) := mul_le_mul_of_nonneg_right h2r hnn
        _ = B ^ (2 * r + 3) := by rw [← pow_add, ← pow_succ', show 2 * r + 2 + 1 = 2 * r + 3 by omega]
        _ ≤ B ^ (10 * r) := pow_le_pow_right₀ hB1 (by omega)
    · exact pow_nonneg hBpos _
  · have hQR : ∀ u, |(Q2 * R1).coeff u| ≤ ((r2 + 1 : ℕ) : ℤ) * B ^ 2 * B ^ r :=
      coeff_mul_bound Q2 R1 r2 r1 (B ^ 2) (B ^ r) hQ2_deg hQ2_coeff' hR1c'
        (pow_nonneg hBpos _) (pow_nonneg hBpos _)
    have hMD : ∀ u, |(M0 * Dpol).coeff u| ≤ ((r1 + 1 : ℕ) : ℤ) * B ^ (2 * r) * B ^ (2 * r) :=
      coeff_mul_bound M0 Dpol r1 r1 (B ^ (2 * r)) (B ^ (2 * r)) hM0deg hM0coeff' hDcoeff'
        (pow_nonneg hBpos _) (pow_nonneg hBpos _)
    have hMD_deg : (M0 * Dpol).natDegree ≤ 2 * r1 := by
      have := Polynomial.natDegree_mul_le (p := M0) (q := Dpol)
      omega
    have hMD_b : ∀ u, |(M0 * Dpol).coeff u| ≤ B ^ (4 * r + 1) := by
      intro u
      have h1 : ((r1 + 1 : ℕ) : ℤ) ≤ B := by omega
      have hnn : 0 ≤ B ^ (2 * r) * B ^ (2 * r) := mul_nonneg (pow_nonneg hBpos _) (pow_nonneg hBpos _)
      calc |(M0 * Dpol).coeff u|
          ≤ ((r1 + 1 : ℕ) : ℤ) * B ^ (2 * r) * B ^ (2 * r) := hMD u
        _ = ((r1 + 1 : ℕ) : ℤ) * (B ^ (2 * r) * B ^ (2 * r)) := mul_assoc _ _ _
        _ ≤ B * (B ^ (2 * r) * B ^ (2 * r)) := mul_le_mul_of_nonneg_right h1 hnn
        _ = B ^ (4 * r + 1) := by rw [← pow_add, ← pow_succ', show 2 * r + 2 * r + 1 = 4 * r + 1 by omega]
    have hMDP := coeff_mul_bound (M0 * Dpol) Pstar (2 * r1) (2 * r)
      (B ^ (4 * r + 1)) (B ^ (2 * r)) hMD_deg hMD_b hPcoeff'
      (pow_nonneg hBpos _) (pow_nonneg hBpos _) m
    rw [Polynomial.coeff_add]
    have h2QR : |(2 * Q2 * R1).coeff m| = 2 * |(Q2 * R1).coeff m| := by
      rw [show (2 : Polynomial ℤ) * Q2 * R1 = Polynomial.C 2 * (Q2 * R1) by simp [mul_assoc]]
      rw [Polynomial.coeff_C_mul, abs_mul]; norm_num
    have h1 : 2 * ((r2 + 1 : ℕ) : ℤ) ≤ B := by omega
    have h2 : ((2 * r1 + 1 : ℕ) : ℤ) ≤ B := by omega
    have ha1 : 2 * (((r2 + 1 : ℕ) : ℤ) * B ^ 2 * B ^ r) ≤ B ^ (r + 3) := by
      have hnn : 0 ≤ B ^ 2 * B ^ r := mul_nonneg (pow_nonneg hBpos _) (pow_nonneg hBpos _)
      calc 2 * (((r2 + 1 : ℕ) : ℤ) * B ^ 2 * B ^ r)
          = (2 * ((r2 + 1 : ℕ) : ℤ)) * (B ^ 2 * B ^ r) := by ring
        _ ≤ B * (B ^ 2 * B ^ r) := mul_le_mul_of_nonneg_right h1 hnn
        _ = B ^ (r + 3) := by rw [← pow_add, ← pow_succ', show 2 + r + 1 = r + 3 by omega]
    have ha2 : ((2 * r1 + 1 : ℕ) : ℤ) * B ^ (4 * r + 1) * B ^ (2 * r) ≤ B ^ (6 * r + 2) := by
      have hnn : 0 ≤ B ^ (4 * r + 1) * B ^ (2 * r) := mul_nonneg (pow_nonneg hBpos _) (pow_nonneg hBpos _)
      calc ((2 * r1 + 1 : ℕ) : ℤ) * B ^ (4 * r + 1) * B ^ (2 * r)
          = ((2 * r1 + 1 : ℕ) : ℤ) * (B ^ (4 * r + 1) * B ^ (2 * r)) := mul_assoc _ _ _
        _ ≤ B * (B ^ (4 * r + 1) * B ^ (2 * r)) := mul_le_mul_of_nonneg_right h2 hnn
        _ = B ^ (6 * r + 2) := by rw [← pow_add, ← pow_succ', show 4 * r + 1 + 2 * r + 1 = 6 * r + 2 by omega]
    have ha12 : B ^ (r + 3) ≤ B ^ (6 * r + 2) := pow_le_pow_right₀ hB1 (by omega)
    have h2B : (2 : ℤ) ≤ B := by omega
    have hnn6 : 0 ≤ B ^ (6 * r + 2) := pow_nonneg hBpos _
    calc |(2 * Q2 * R1).coeff m + (M0 * Dpol * Pstar).coeff m|
        ≤ |(2 * Q2 * R1).coeff m| + |(M0 * Dpol * Pstar).coeff m| := abs_add_le _ _
      _ ≤ 2 * (((r2 + 1 : ℕ) : ℤ) * B ^ 2 * B ^ r) +
          ((2 * r1 + 1 : ℕ) : ℤ) * B ^ (4 * r + 1) * B ^ (2 * r) := by
          rw [h2QR]; exact add_le_add (mul_le_mul_of_nonneg_left (hQR m) (by norm_num)) hMDP
      _ ≤ B ^ (r + 3) + B ^ (6 * r + 2) := add_le_add ha1 ha2
      _ ≤ B ^ (6 * r + 2) + B ^ (6 * r + 2) := add_le_add ha12 le_rfl
      _ = 2 * B ^ (6 * r + 2) := (two_mul _).symm
      _ ≤ B * B ^ (6 * r + 2) := mul_le_mul_of_nonneg_right h2B hnn6
      _ = B ^ (6 * r + 3) := (pow_succ' B (6 * r + 2)).symm
      _ ≤ B ^ (10 * r) := pow_le_pow_right₀ hB1 (by omega)
  · have hMJ := coeff_mul_bound M0 Jpol r1 (2 * r) (B ^ (2 * r)) (B ^ (2 * r))
      hM0deg hM0coeff' hJcoeff' (pow_nonneg hBpos _) (pow_nonneg hBpos _) m
    have h1 : ((r1 + 1 : ℕ) : ℤ) ≤ B := by omega
    have hnn : 0 ≤ B ^ (2 * r) * B ^ (2 * r) := mul_nonneg (pow_nonneg hBpos _) (pow_nonneg hBpos _)
    calc |(M0 * Jpol).coeff m|
        ≤ ((r1 + 1 : ℕ) : ℤ) * B ^ (2 * r) * B ^ (2 * r) := hMJ
      _ = ((r1 + 1 : ℕ) : ℤ) * (B ^ (2 * r) * B ^ (2 * r)) := mul_assoc _ _ _
      _ ≤ B * (B ^ (2 * r) * B ^ (2 * r)) := mul_le_mul_of_nonneg_right h1 hnn
      _ = B ^ (4 * r + 1) := by rw [← pow_add, ← pow_succ', show 2 * r + 2 * r + 1 = 4 * r + 1 by omega]
      _ ≤ B ^ (10 * r) := pow_le_pow_right₀ hB1 (by omega)

theorem main : H1 → H2 → H3 → OMA.R_mo_347272_R1_H1_R1.H2 := by
  intro hH1 hH2 hH3 k δ hδ
  obtain ⟨R1, hR1⟩ := eventually_atTop.mp hH1
  obtain ⟨R2, hR2⟩ := eventually_atTop.mp hH2
  obtain ⟨N3, hN3⟩ := eventually_atTop.mp (hH3 k δ hδ)
  obtain ⟨N0, hN0⟩ := exists_nat_ge ((max (max R1 R2) 100 : ℝ) / δ)
  filter_upwards [eventually_ge_atTop N3, eventually_ge_atTop N0, eventually_ge_atTop 1]
    with n hn3 hn0 hn1
  intro r d hr hd P hP hinj
  have hr_ge : max (max R1 R2) 100 ≤ r := by
    have h1 : (max (max R1 R2) 100 : ℝ) / δ ≤ n := hN0.trans (by exact_mod_cast hn0)
    have h2 : (max (max R1 R2) 100 : ℝ) ≤ δ * n := by
      have := (div_le_iff₀ hδ).mp h1
      linarith
    have h3 : (max (max R1 R2) 100 : ℝ) ≤ r := h2.trans hr
    exact_mod_cast h3
  have hrpos : 0 < r := by omega
  by_cases hbig : n ≤ r
  · exact jordan_case hbig hrpos P hP hinj
  · push_neg at hbig
    obtain ⟨r1, p, K, M1, a1, b1, Dpol, M0, hr1, hp, hp5, hpr, hK, hKpos,
      hM1bits, hM1char, hDmon, hM0mon, hDdeg, hM0deg, hDeval0, hDcopC,
      hM0cop, hR1cop, hDcoeff, hM0coeff, hDinj⟩ := hR1 r (by omega)
    obtain ⟨r2, Kz, s2, s3, c2, M2, a2, b2, Pstar, Jpol, zval, hr2, hKz, hKzpos,
      hc2lo, hc2hi, hs2, hs3, hM2bits, hM2char, hM2adj, hJne, hPdeg, hJdeg,
      hPcoeff, hJcoeff, hzinj, hzbound⟩ := hR2 r (by omega)
    -- Lift P to integer polynomials
    have hPint : ∀ x z t, ∃ Q : Polynomial ℤ,
        Q.map (Int.castRingHom ℂ) = P x z t ∧
        Q.natDegree ≤ n ∧
        ∀ m, |Q.coeff m| ≤ (2 * (n : ℤ) + 2) ^ n := by
      intro x z t
      obtain ⟨A, hAbits, hAchar⟩ := hP x z t
      obtain ⟨B, hBbits, hBmap⟩ := lift_zeroOne_int A hAbits
      refine ⟨B.charpoly, ?_, ?_, charpoly_zeroOne_coeff_bound B hBbits⟩
      · rw [← int_charpoly_eq, hBmap, hAchar]
      · simp [Matrix.charpoly_natDegree_eq_dim]
    choose Pint hPint_map hPint_deg hPint_coeff using hPint
    have hPint_inj : Function.Injective Pint := by
      intro x y hxy
      apply hinj
      funext z t
      rw [← hPint_map x z t, ← hPint_map y z t, hxy]
    let Q2 : Polynomial ℤ := Polynomial.X ^ s2 * (Polynomial.X ^ 2 - Polynomial.C c2)
    let Apol : Fin K → Polynomial ℤ := fun α => 2 * Polynomial.X ^ 2 * M0 α * Q2
    let Bpol : Fin K → Polynomial ℤ := fun α =>
      2 * Q2 * (M1 α).charmatrix.adjugate a1 b1 + M0 α * Dpol α * Pstar
    let Cpol : Fin K → Polynomial ℤ := fun α => M0 α * Jpol
    have hBase : (1 : ℤ) ≤ 4 * (r : ℤ) + 4 := by omega
    have hBase_pos : (0 : ℤ) ≤ 4 * (r : ℤ) + 4 := by omega
    have hQ2_deg : Q2.natDegree ≤ r2 := by
      dsimp only [Q2]
      refine le_trans Polynomial.natDegree_mul_le ?_
      rw [Polynomial.natDegree_X_pow]
      have h2 : (Polynomial.X ^ 2 - Polynomial.C c2 : Polynomial ℤ).natDegree ≤ 2 := by
        refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
        simp
      omega
    have hQ2_coeff : ∀ m, |Q2.coeff m| ≤ (4 * (r : ℤ) + 4) ^ 2 := by
      intro m
      dsimp only [Q2]
      rw [Polynomial.coeff_X_pow_mul']
      split_ifs with hm
      · rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
        split_ifs with h1 h2
        · omega
        · simp only [sub_zero, abs_one]; nlinarith
        · simp only [zero_sub, abs_neg]; rw [abs_of_nonneg (by omega)]; exact hc2hi
        · simp only [sub_self, abs_zero]; exact sq_nonneg _
      · simp [sq_nonneg]
    have hXcopD : ∀ α, IsCoprime (Polynomial.X : Polynomial ℚ) ((Dpol α).map (Int.castRingHom ℚ)) := by
      intro α
      let q := (Dpol α).map (Int.castRingHom ℚ)
      have h0 : q.coeff 0 ≠ 0 := by
        dsimp only [q]
        rw [Polynomial.coeff_map]
        have hev : (Dpol α).coeff 0 = (Dpol α).eval 0 := Polynomial.coeff_zero_eq_eval_zero (Dpol α)
        rw [hev]
        exact Int.cast_ne_zero.mpr (hDeval0 α)
      refine ⟨-(Polynomial.C (q.coeff 0)⁻¹ * q.divX), Polynomial.C (q.coeff 0)⁻¹, ?_⟩
      have hdiv := Polynomial.X_mul_divX_add q
      have hinv : Polynomial.C (q.coeff 0)⁻¹ * Polynomial.C (q.coeff 0) = 1 := by
        rw [← Polynomial.C_mul, inv_mul_cancel₀ h0, map_one]
      linear_combination -Polynomial.C (q.coeff 0)⁻¹ * hdiv + hinv
    have hQ2copD : ∀ α, IsCoprime (Q2.map (Int.castRingHom ℚ)) ((Dpol α).map (Int.castRingHom ℚ)) := by
      intro α
      have hQ2map : Q2.map (Int.castRingHom ℚ) =
          Polynomial.X ^ s2 * (Polynomial.X ^ 2 - Polynomial.C (c2 : ℚ)) := by
        simp [Q2]
      rw [hQ2map]
      exact IsCoprime.mul_left ((hXcopD α).pow_left) (hDcopC α c2 hc2lo).symm
    have hApol_cop : ∀ α, IsCoprime ((Apol α).map (Int.castRingHom ℚ))
        ((Dpol α).map (Int.castRingHom ℚ)) := by
      intro α
      have hAmap : (Apol α).map (Int.castRingHom ℚ) =
          Polynomial.C (2 : ℚ) * Polynomial.X ^ 2 *
            (M0 α).map (Int.castRingHom ℚ) * Q2.map (Int.castRingHom ℚ) := by
        simp [Apol, Polynomial.map_ofNat, Polynomial.C_ofNat]
      rw [hAmap]
      have h2cop : IsCoprime (Polynomial.C (2 : ℚ)) ((Dpol α).map (Int.castRingHom ℚ)) :=
        ⟨Polynomial.C (2 : ℚ)⁻¹, 0, by rw [← Polynomial.C_mul]; norm_num⟩
      exact (((h2cop.mul_left (hXcopD α).pow_left).mul_left (hM0cop α)).mul_left (hQ2copD α))
    have hBpol_cop : ∀ α, IsCoprime ((Bpol α).map (Int.castRingHom ℚ))
        ((Dpol α).map (Int.castRingHom ℚ)) := by
      intro α
      have hBmap : (Bpol α).map (Int.castRingHom ℚ) =
          (Polynomial.C (2 : ℚ) * Q2.map (Int.castRingHom ℚ) *
            ((M1 α).charmatrix.adjugate a1 b1).map (Int.castRingHom ℚ)) +
          ((M0 α).map (Int.castRingHom ℚ) * Pstar.map (Int.castRingHom ℚ)) *
            (Dpol α).map (Int.castRingHom ℚ) := by
        simp only [Bpol, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_ofNat]
        rw [← Polynomial.C_ofNat (R := ℚ) 2]
        ring
      rw [hBmap]
      have h2cop : IsCoprime (Polynomial.C (2 : ℚ)) ((Dpol α).map (Int.castRingHom ℚ)) :=
        ⟨Polynomial.C (2 : ℚ)⁻¹, 0, by rw [← Polynomial.C_mul]; norm_num⟩
      have hfirst : IsCoprime (Polynomial.C (2 : ℚ) * Q2.map (Int.castRingHom ℚ) *
          ((M1 α).charmatrix.adjugate a1 b1).map (Int.castRingHom ℚ))
          ((Dpol α).map (Int.castRingHom ℚ)) :=
        (h2cop.mul_left (hQ2copD α)).mul_left (hR1cop α)
      rcases hfirst with ⟨u, v, huv⟩
      exact ⟨u, v - u * ((M0 α).map (Int.castRingHom ℚ) * Pstar.map (Int.castRingHom ℚ)),
        by linear_combination huv⟩
    have hCpol_ne : ∀ α, Cpol α ≠ 0 := by
      intro α
      exact mul_ne_zero (hM0mon α).ne_zero hJne
    have hdegs : ∀ α, (Dpol α).natDegree ≤ 4 * r ∧ (Apol α).natDegree ≤ 4 * r ∧
        (Bpol α).natDegree ≤ 4 * r ∧ (Cpol α).natDegree ≤ 4 * r := by
      intro α
      refine ⟨by have := hDdeg α; omega, ?_, ?_, ?_⟩
      · dsimp only [Apol]
        have h1 : ((2 : Polynomial ℤ) * Polynomial.X ^ 2).natDegree ≤ 2 := by
          have := Polynomial.natDegree_mul_le (p := (2 : Polynomial ℤ)) (q := Polynomial.X ^ 2)
          have h2 : (2 : Polynomial ℤ).natDegree = 0 := Polynomial.natDegree_ofNat 2
          have h3 : (Polynomial.X ^ 2 : Polynomial ℤ).natDegree = 2 := Polynomial.natDegree_X_pow 2
          omega
        have h2 : ((2 : Polynomial ℤ) * Polynomial.X ^ 2 * M0 α).natDegree ≤ 2 + r1 := by
          have := Polynomial.natDegree_mul_le (p := (2 : Polynomial ℤ) * Polynomial.X ^ 2) (q := M0 α)
          have := hM0deg α
          omega
        have := Polynomial.natDegree_mul_le (p := (2 : Polynomial ℤ) * Polynomial.X ^ 2 * M0 α) (q := Q2)
        omega
      · dsimp only [Bpol]
        refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
        · have h1 : ((2 : Polynomial ℤ) * Q2).natDegree ≤ r2 := by
            have := Polynomial.natDegree_mul_le (p := (2 : Polynomial ℤ)) (q := Q2)
            have h2 : (2 : Polynomial ℤ).natDegree = 0 := Polynomial.natDegree_ofNat 2
            omega
          have := Polynomial.natDegree_mul_le (p := (2 : Polynomial ℤ) * Q2)
            (q := (M1 α).charmatrix.adjugate a1 b1)
          have h3 := charmatrix_adjugate_natDegree_le (M1 α) a1 b1
          omega
        · have h1 : (M0 α * Dpol α).natDegree ≤ r1 + r1 := by
            have := Polynomial.natDegree_mul_le (p := M0 α) (q := Dpol α)
            have := hM0deg α; have := hDdeg α
            omega
          have := Polynomial.natDegree_mul_le (p := M0 α * Dpol α) (q := Pstar)
          omega
      · dsimp only [Cpol]
        have := Polynomial.natDegree_mul_le (p := M0 α) (q := Jpol)
        have := hM0deg α
        omega
    have hcoeffs : ∀ α m, |(Dpol α).coeff m| ≤ (4 * (r : ℤ) + 4) ^ (10 * r) ∧
        |(Apol α).coeff m| ≤ (4 * (r : ℤ) + 4) ^ (10 * r) ∧
        |(Bpol α).coeff m| ≤ (4 * (r : ℤ) + 4) ^ (10 * r) ∧
        |(Cpol α).coeff m| ≤ (4 * (r : ℤ) + 4) ^ (10 * r) := by
      intro α m
      have hR1c : ∀ d, |((M1 α).charmatrix.adjugate a1 b1).coeff d| ≤ (4 * (r : ℤ) + 4) ^ r := by
        intro d
        calc |((M1 α).charmatrix.adjugate a1 b1).coeff d|
            ≤ (2 * (r1 : ℤ) + 2) ^ r1 :=
              charmatrix_adjugate_zeroOne_coeff_bound (M1 α) (hM1bits α) a1 b1 d
          _ ≤ (4 * (r : ℤ) + 4) ^ r1 := pow_le_pow_left₀ (by omega) (by omega) r1
          _ ≤ (4 * (r : ℤ) + 4) ^ r := pow_le_pow_right₀ hBase (by omega)
      exact main_coeff_bounds (by omega) hr1 hr2 (Dpol α) (M0 α) Q2 Pstar Jpol
        ((M1 α).charmatrix.adjugate a1 b1) (hDdeg α) (hM0deg α) hQ2_deg
        (hDcoeff α) (hM0coeff α) hQ2_coeff hPcoeff hJcoeff hR1c m
    obtain ⟨α, iz, e, hsep⟩ := hN3 n hn3 r d hr hbig hd p K Kz Dpol Apol Bpol Cpol zval Pint
      hp hp5 hpr hK hKpos hKz hKzpos hDmon hApol_cop hBpol_cop hCpol_ne hdegs hcoeffs
      hDinj hzinj hzbound (fun x z t => ⟨hPint_deg x z t, hPint_coeff x z t⟩) hPint_inj
    -- Build the r x r (0,1)-matrix D by parallel gluing M1 α and M2 iz and padding to r
    let G0 := parallelGlue (M1 α) a1 b1 (M2 iz) a2 b2
    let r0 : ℕ := 1 + (r1 + r2) + 1
    have hr0le : r0 ≤ r := by dsimp only [r0]; omega
    let pad : ℕ := r - r0
    let e0 : ((Fin 1 ⊕ (Fin r1 ⊕ Fin r2)) ⊕ Fin 1) ≃ Fin r0 :=
      (Equiv.sumCongr (Equiv.sumCongr (Equiv.refl (Fin 1)) finSumFinEquiv) (Equiv.refl (Fin 1))).trans
        ((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin 1))).trans finSumFinEquiv)
    let G0' : Matrix (Fin r0) (Fin r0) ℤ := G0.reindex e0 e0
    let Dpad : Matrix (Fin r0 ⊕ Fin pad) (Fin r0 ⊕ Fin pad) ℤ := Matrix.fromBlocks G0' 0 0 0
    let e1 : Fin r0 ⊕ Fin pad ≃ Fin r :=
      finSumFinEquiv.trans (finCongr (by dsimp only [pad]; omega))
    let Dint : Matrix (Fin r) (Fin r) ℤ := Dpad.reindex e1 e1
    let a : Fin r := e1 (Sum.inl (e0 (Sum.inl (Sum.inl 0))))
    let b : Fin r := e1 (Sum.inl (e0 (Sum.inr 0)))
    refine ⟨Dint.map (Int.castRingHom ℂ), a, b, e, ?_, ?_⟩
    · intro i j
      simp only [Dint, Dpad, G0', Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
      rcases e1.symm i with i0 | i1 <;> rcases e1.symm j with j0 | j1
      · rcases parallelGlue_bits (M1 α) a1 b1 (M2 iz) a2 b2 (hM1bits α) (hM2bits iz)
          (e0.symm i0) (e0.symm j0) with h | h <;> simp [G0, h]
      · left; simp [Matrix.fromBlocks_apply₁₂]
      · left; simp [Matrix.fromBlocks_apply₂₁]
      · left; simp [Matrix.fromBlocks_apply₂₂]
    · -- Verify injectivity using hsep
      have hDchar : Dint.charpoly =
          Polynomial.X ^ pad * (Polynomial.X ^ 2 * (M1 α).charpoly * (M2 iz).charpoly) := by
        dsimp only [Dint, Dpad, G0']
        rw [Matrix.charpoly_reindex,
          (pad_zero_charpoly_adjugate G0' (e0 (Sum.inl (Sum.inl 0))) (e0 (Sum.inr 0))).1,
          Matrix.charpoly_reindex, parallelGlue_charpoly]
      have hDadj : Dint.charmatrix.adjugate a b =
          Polynomial.X ^ pad *
            ((M2 iz).charpoly * (M1 α).charmatrix.adjugate a1 b1 +
             (M1 α).charpoly * (M2 iz).charmatrix.adjugate a2 b2) := by
        dsimp only [Dint, Dpad, G0', a, b]
        have hre1 : ∀ {α' β' : Type} [Fintype α'] [Fintype β'] [DecidableEq α'] [DecidableEq β']
            (eqv : α' ≃ β') (X : Matrix α' α' ℤ) (u v : α'),
            (X.reindex eqv eqv).charmatrix.adjugate (eqv u) (eqv v) =
              X.charmatrix.adjugate u v := by
          intro α' β' _ _ _ _ eqv X u v
          have hch : (X.reindex eqv eqv).charmatrix = X.charmatrix.reindex eqv eqv := by
            ext x y; by_cases hxy : x = y <;> simp [Matrix.charmatrix_apply, Matrix.reindex_apply, hxy]
          rw [hch, Matrix.adjugate_reindex]
          simp [Matrix.reindex_apply]
        rw [hre1 e1, (pad_zero_charpoly_adjugate G0' _ _).2, hre1 e0, parallelGlue_adjugate]
      intro x y hxy
      apply hsep
      funext z
      have hz := congrFun hxy z
      dsimp only at hz
      rw [int_charpoly_eq, int_adjugate_eq, ← hPint_map (e x) z false,
        ← hPint_map (e x) z true, ← hPint_map (e y) z false, ← hPint_map (e y) z true] at hz
      have hz' : ((Dint.charpoly * Pint (e x) z false +
          Dint.charmatrix.adjugate a b * (Pint (e x) z true - Pint (e x) z false)).map
            (Int.castRingHom ℂ)) =
          ((Dint.charpoly * Pint (e y) z false +
          Dint.charmatrix.adjugate a b * (Pint (e y) z true - Pint (e y) z false)).map
            (Int.castRingHom ℂ)) := by
        simpa only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub] using hz
      have hzint := Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective hz'
      have hmul2 := congrArg (fun q : Polynomial ℤ => (2 : Polynomial ℤ) * q) hzint
      rw [hDchar, hDadj, hM1char α, hM2char iz] at hmul2
      have hXne : (Polynomial.X : Polynomial ℤ) ^ pad ≠ 0 := pow_ne_zero pad Polynomial.X_ne_zero
      apply mul_left_cancel₀ hXne
      have hid : ∀ u, Polynomial.X ^ pad *
          (Apol α * Dpol α * Pint u z false +
           (Bpol α + Polynomial.C (zval iz) * Cpol α * Dpol α) *
             (Pint u z true - Pint u z false)) =
          2 * (Polynomial.X ^ pad * (Polynomial.X ^ 2 * (M0 α * Dpol α) * Q2) * Pint u z false +
            Polynomial.X ^ pad * (Q2 * (M1 α).charmatrix.adjugate a1 b1 +
              (M0 α * Dpol α) * (M2 iz).charmatrix.adjugate a2 b2) *
              (Pint u z true - Pint u z false)) := by
        intro u
        dsimp only [Apol, Bpol, Cpol]
        have h2a := hM2adj iz
        calc Polynomial.X ^ pad *
              (2 * Polynomial.X ^ 2 * M0 α * Q2 * Dpol α * Pint u z false +
               (2 * Q2 * (M1 α).charmatrix.adjugate a1 b1 + M0 α * Dpol α * Pstar +
                Polynomial.C (zval iz) * (M0 α * Jpol) * Dpol α) *
                 (Pint u z true - Pint u z false))
            = 2 * (Polynomial.X ^ pad * (Polynomial.X ^ 2 * (M0 α * Dpol α) * Q2) * Pint u z false) +
              2 * (Polynomial.X ^ pad * (Q2 * (M1 α).charmatrix.adjugate a1 b1) *
                (Pint u z true - Pint u z false)) +
              Polynomial.X ^ pad * (M0 α * Dpol α) *
                (Pstar + Polynomial.C (zval iz) * Jpol) *
                (Pint u z true - Pint u z false) := by ring
          _ = 2 * (Polynomial.X ^ pad * (Polynomial.X ^ 2 * (M0 α * Dpol α) * Q2) * Pint u z false) +
              2 * (Polynomial.X ^ pad * (Q2 * (M1 α).charmatrix.adjugate a1 b1) *
                (Pint u z true - Pint u z false)) +
              Polynomial.X ^ pad * (M0 α * Dpol α) *
                (2 * (M2 iz).charmatrix.adjugate a2 b2) *
                (Pint u z true - Pint u z false) := by rw [← h2a]
          _ = 2 * (Polynomial.X ^ pad * (Polynomial.X ^ 2 * (M0 α * Dpol α) * Q2) * Pint u z false +
                Polynomial.X ^ pad * (Q2 * (M1 α).charmatrix.adjugate a1 b1 +
                  (M0 α * Dpol α) * (M2 iz).charmatrix.adjugate a2 b2) *
                  (Pint u z true - Pint u z false)) := by ring
      rw [hid (e x), hid (e y)]
      exact hmul2

end OMA.R_mo_347272_R1_H1_R1_H2_R2
