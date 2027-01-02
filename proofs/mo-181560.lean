import OMAStatements.S_mo_181560

namespace OMA.X_mo_181560

open OMA.S_mo_181560
open Multiplicative
open scoped Polynomial

noncomputable section

abbrev A := QuantumSpace 2 2

def x : A := RingQuot.mkAlgHom ℂ _ (.ι ℂ 0)
def y : A := RingQuot.mkAlgHom ℂ _ (.ι ℂ 1)

theorem xy : x * y = 2 * (y * x) := by
  have h := RingQuot.mkAlgHom_rel ℂ (s := QuantumRelations 2 2) ⟨0, 1, by decide, rfl, rfl⟩
  simpa [x, y, Algebra.smul_def, map_ofNat] using h

instance : InvariantBasisNumber A :=
  invariantBasisNumber_iff_matrix.mpr fun n m f g hf hg => by
    let e : A →ₐ[ℂ] ℂ := RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ 0, by
      rintro _ _ ⟨i, j, _, rfl, rfl⟩
      simp⟩
    exact invariantBasisNumber_iff_matrix.mp (inferInstance : InvariantBasisNumber ℂ) n m (f.map e)
      (g.map e) (by simp [← Matrix.map_mul, hf]) (by simp [← Matrix.map_mul, hg])

def a : A := x - 1
def b : A := y - 1

def row : (A × A) →ₗ[A] A := (LinearMap.toSpanSingleton A A a).coprod (.toSpanSingleton A A b)

def sectionMap : A →ₗ[A] A × A := .toSpanSingleton A _ (1 - 2 * y, x - 2)

theorem row_section (r : A) : row (sectionMap r) = r := by
  have h : row (1 - 2 * y, x - 2) = 1 := by
    change (1 - 2 * y) * a + (x - 2) * b = 1
    simp only [a, b, ← one_add_one_eq_two, mul_sub, sub_mul, xy, mul_one, one_mul, add_mul]
    abel
  exact (map_smul row r _).trans (by rw [h, smul_eq_mul, mul_one])

def project : (A × A) →ₗ[A] row.ker :=
  (LinearMap.id - sectionMap.comp row).codRestrict _ fun v => by simp [row_section]

theorem project_subtype : project.comp row.ker.subtype = LinearMap.id :=
  LinearMap.ext fun p => Subtype.ext <| show (p : A × A) - sectionMap (row p) = p by
    rw [show row p = 0 from p.2, map_zero, sub_zero]

theorem finiteKer : Module.Finite A row.ker :=
  .of_surjective project fun p => ⟨p, LinearMap.congr_fun project_subtype p⟩

theorem cyclicKer (h : Module.Free A row.ker) :
    ∃ p : row.ker, ∀ w : row.ker, ∃ r : A, r • p = w := by
  have := finiteKer
  let c := Module.Free.chooseBasis A row.ker
  have := Fintype.ofFinite (Module.Free.ChooseBasisIndex A row.ker)
  have e := ((LinearMap.exact_subtype_ker_map row).splitInjectiveEquiv (M := row.ker)
    (fun r => ⟨_, row_section r⟩) ⟨project, project_subtype⟩).1
  have hc := Fintype.card_congr (((c.prod (.singleton Unit A)).map e.symm).indexEquiv (.finTwoProd A))
  simp at hc
  obtain ⟨_⟩ := Fintype.card_eq_one_iff_nonempty_unique.mp hc
  exact ⟨c default, fun w => ⟨c.repr w default, by simpa using c.sum_repr w⟩⟩

def halve : ℂ[X] ≃ₐ[ℂ] ℂ[X] := (Polynomial.algEquivCMulXAddC 2 0).symm

instance : MulSemiringAction (Multiplicative ℕ) ℂ[X] := .compHom _ (powersHom _ halve)

instance : SMulCommClass (Multiplicative ℕ) ℂ ℂ[X] := ⟨fun n => map_smul (halve ^ n.toAdd)⟩

abbrev S := SkewPolynomial ℂ[X]

def sx : S := SkewPolynomial.CRingHom .X
def sy : S := SkewPolynomial.X

theorem act_X : (ofAdd 1 : Multiplicative ℕ) • (Polynomial.X : ℂ[X]) = .C (1/2) * .X := by
  change (halve ^ 1) _ = _
  simp [halve]

def represent : A →ₐ[ℂ] S :=
  RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ ![sx, sy], by
    rintro _ _ ⟨i, j, h, rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
    have h : sx * sy = 2 * (sy * sx) := by
      rw [sx, sy, SkewPolynomial.CRingHom_eq_C, SkewPolynomial.C_mul_X_eq_monomial,
        ← SkewPolynomial.monomial_zero_left, SkewPolynomial.X_mul_monomial, two_mul,
        ← SkewPolynomial.monomial_add]
      congr 1
      simp only [MulSemiringAction.toRingHom_apply, act_X]
      rw [← add_mul, ← map_add]
      norm_num
    simpa [Algebra.smul_def, map_ofNat] using h⟩

theorem represent_x : represent x = sx := by simp [represent, x]
theorem represent_y : represent y = sy := by simp [represent, y]

def eval : S →ₐ[ℂ] Module.End ℂ ℂ[X] :=
  SkewMonoidAlgebra.liftNCAlgHom (Algebra.lmul ℂ _) (DistribMulAction.toModuleEnd ℂ _)
    fun {p n} => LinearMap.ext fun q => (smul_mul' n p q).symm

theorem eval_monomial (n : ℕ) (c q : ℂ[X]) :
    eval (.monomial n c) q = c * (ofAdd n : Multiplicative ℕ) • q :=
  DFunLike.congr_fun (SkewMonoidAlgebra.liftNC_single _ _ (ofAdd n) c) q

theorem top {f : S} (hf : f ≠ 0) : ∃ n, f.coeff n ≠ 0 ∧ ∀ m, n < m → f.coeff m = 0 := by
  obtain ⟨n, hn, h⟩ := f.support.exists_max_image id (by simpa [Finset.nonempty_iff_ne_empty])
  exact ⟨n, by simpa using hn, fun m hm => by_contra fun hc => hm.not_ge (h m (by simpa))⟩

theorem lead {f g : S} {n : ℕ} (hf : f ≠ 0) (hn : g.coeff n ≠ 0) (hg : ∀ i, n < i → g.coeff i = 0) :
    ∃ m, (f * g).coeff (m + n) ≠ 0 ∧ (((f * g).coeff (m + n)).natDegree = 0 → (g.coeff n).natDegree = 0) := by
  obtain ⟨m, hm, hf'⟩ := top hf
  have h : (f * g).coeff (m + n) = f.coeff m * (ofAdd m : Multiplicative ℕ) • g.coeff n := by
    refine (SkewMonoidAlgebra.coeff_mul f g (ofAdd (m + n))).trans ?_
    refine (Finsupp.sum_eq_single (ofAdd m) (fun i hi hne => Finset.sum_eq_zero fun j hj => if_neg ?_) (by simp)).trans
      ((Finsupp.sum_eq_single (ofAdd n) (fun j hj hne => if_neg ?_) (by simp)).trans (if_pos rfl))
    all_goals
      intro (e : toAdd _ + toAdd _ = m + n)
    · have : toAdd i ≤ m := le_of_not_gt fun h => hi (hf' _ h)
      have : toAdd j ≤ n := le_of_not_gt fun h => (Finsupp.mem_support_iff.mp hj) (hg _ h)
      exact hne (toAdd.injective (by simp; omega))
    · have : toAdd j ≤ n := le_of_not_gt fun h => hj (hg _ h)
      exact hne (toAdd.injective (by simp at e ⊢; omega))
  have h' : (ofAdd m : Multiplicative ℕ) • g.coeff n ≠ 0 :=
    (map_ne_zero_iff _ (halve ^ m).injective).mpr hn
  refine ⟨m, h ▸ mul_ne_zero hm h', fun hd => ?_⟩
  rw [h, Polynomial.natDegree_mul hm h'] at hd
  have := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_add_eq_zero_left hd)
  rw [(halve ^ m).injective (this.trans ((halve ^ m).commutes _).symm)]
  exact Polynomial.natDegree_C _

theorem rep_project (v : A × A) : represent (project v).1.1 =
    represent v.1 - (represent v.1 * (sx - 1) + represent v.2 * (sy - 1)) * (1 - 2 * sy) := by
  change represent (v.1 - (v.1 * a + v.2 * b) * (1 - 2 * y)) = _
  simp [a, b, represent_x, represent_y, map_ofNat]

theorem no_free : ¬ Module.Free A row.ker := by
  intro h
  obtain ⟨p, hp⟩ := cyclicKer h
  obtain ⟨r, hr⟩ := hp (project (1, 0))
  obtain ⟨s, hs⟩ := hp (project (0, 1))
  have he : eval (represent p.1.1) (.X - 1) = 0 := by
    have := congrArg (fun z => eval (represent z) 1) (show p.1.1 * a + p.1.2 * b = 0 from p.2)
    have hx : eval sx 1 = .X := by
      rw [show sx = .monomial 0 .X from rfl, eval_monomial, smul_one, mul_one]
    have hy : eval sy 1 = 1 := by
      rw [show sy = .monomial 1 1 from rfl, eval_monomial, smul_one, mul_one]
    simpa [a, b, represent_x, represent_y, hx, hy] using this
  set u := represent p.1.1
  have hr' : represent r * u = .monomial 0 (2 - .X) + .monomial 1 (2 * .X - 2) := by
    rw [← map_mul]
    refine (congrArg (fun q : row.ker => represent q.1.1) hr).trans ?_
    simp [rep_project, sx, sy, ← SkewPolynomial.C_mul_X_pow_eq_monomial, ← SkewPolynomial.CRingHom_eq_C, map_ofNat]
    simp only [← one_add_one_eq_two, mul_sub, sub_mul, mul_add, add_mul, mul_one, one_mul]
    abel
  have hs' : represent s * u = .monomial 0 1 - .monomial 1 3 + .monomial 2 2 := by
    rw [← map_mul]
    refine (congrArg (fun q : row.ker => represent q.1.1) hs).trans ?_
    simp [rep_project, sx, sy, ← SkewPolynomial.C_mul_X_pow_eq_monomial, ← SkewPolynomial.CRingHom_eq_C, map_ofNat]
    noncomm_ring [mul_smul_comm, smul_mul_assoc]
  have h1 : represent r * u ≠ 0 := fun h => by
    simpa [hr', SkewPolynomial.coeff_monomial] using congrArg (fun z : S => (z.coeff 1).eval 0) h
  have h2 : represent s * u ≠ 0 := fun h => by
    simpa [hs', SkewPolynomial.coeff_monomial] using congrArg (fun z : S => z.coeff 0) h
  have hu0 := right_ne_zero_of_mul h1
  obtain ⟨n, hn, hn'⟩ := top hu0
  obtain ⟨m, hm, -⟩ := lead (left_ne_zero_of_mul h1) hn hn'
  obtain ⟨k, -, hk⟩ := lead (left_ne_zero_of_mul h2) hn hn'
  have h3 : n ≤ 1 := by
    by_contra
    apply hm
    rw [hr', SkewPolynomial.coeff_add, SkewPolynomial.coeff_monomial, SkewPolynomial.coeff_monomial,
      if_neg, if_neg, add_zero] <;> omega
  have h4 : (u.coeff n).natDegree = 0 := hk (by
    simp only [hs', SkewPolynomial.coeff_add, SkewPolynomial.coeff_sub, SkewPolynomial.coeff_monomial]
    split_ifs <;> first | omega | simp)
  have h5 : (u.coeff 1).natDegree = 0 := by
    obtain rfl | h := h3.eq_or_lt
    · exact h4
    · rw [hn' 1 h, Polynomial.natDegree_zero]
  have hu : u = .monomial 0 (u.coeff 0) + .monomial 1 (u.coeff 1) := by
    ext1 i
    obtain _ | _ | i := i <;> simp [SkewPolynomial.coeff_monomial]
    rw [hn' _ (by omega)]
  have hc := Polynomial.eq_C_of_natDegree_eq_zero h5
  rw [hu, hc, map_add, LinearMap.add_apply, eval_monomial, eval_monomial, ofAdd_zero, one_smul, smul_sub, smul_one,
    act_X] at he
  have h6 := congrArg (Polynomial.eval 1) he
  norm_num at h6
  rw [h6, map_zero] at hc he
  rw [zero_mul, add_zero, mul_eq_zero] at he
  rw [hc, he.resolve_right (by simpa using Polynomial.X_sub_C_ne_zero (1 : ℂ))] at hu
  exact hu0 (by simpa using hu)

end

end OMA.X_mo_181560

open OMA.X_mo_181560 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_181560.main) := by
  intro h
  exact no_free (h 2 2 (by norm_num) (by norm_num) row.ker finiteKer (.of_split _ _ project_subtype))
