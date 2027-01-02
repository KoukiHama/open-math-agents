import OMAStatements.S_mo_382555
import Mathlib

-- Reduction mo-382555.R2 of Belyi-like results over function fields of characteristic zero
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_382555_R2

open OMA.S_mo_382555 Polynomial
open scoped IntermediateField

/-!
We reduce to two rational interpolation problems on the projective line.
In both, infinity maps to infinity and the other marks are 0, 1, x, y.
At a finite nonpole the critical point test is p' q - p q' = 0.
A mark may be a pole. All poles use the one place reserved for infinity.

The degree used for descent is the maximum of the degrees of the reduced
numerator and denominator in the ground parameter. These are sufficient
constructions. We make no claim of a converse.
-/

/-- When x has degree at most one, seek at most three finite target values.
    We treat x in the prime field below by an explicit weighted product. -/
def H1 : Prop :=
  ∀ x y : K, max x.num.natDegree x.denom.natDegree ≤ 1 → (¬ ∃ c : ℚ, (c : K) = x) →
    ∃ (p q : K[X]) (T : Finset (AlgebraicClosure K)),
      p.Monic ∧ q ≠ 0 ∧ q.natDegree < p.natDegree ∧ IsCoprime p q ∧ T.card ≤ 3 ∧
      ∀ b : AlgebraicClosure K, aeval b q ≠ 0 →
        ((∃ k : K, (k = 0 ∨ k = 1 ∨ k = x ∨ k = y) ∧ algebraMap K (AlgebraicClosure K) k = b) ∨
          aeval b (derivative p * q - p * derivative q) = 0) →
        aeval b p / aeval b q ∈ T

/-- At higher degree, one can keep four finite values if the degree of
    the first variable mark drops. We handle swapping the marks and the
    displayed quadratic change whenever they already lower the degree. -/
def H2 : Prop :=
  ∀ x y : K, 1 < max x.num.natDegree x.denom.natDegree →
    max x.num.natDegree x.denom.natDegree ≤ max y.num.natDegree y.denom.natDegree →
    (y ≠ 1 → let r := x * (x-y) / (1-y)
             max x.num.natDegree x.denom.natDegree ≤ max r.num.natDegree r.denom.natDegree) →
    ∃ (p q : K[X]) (r s : K), p.Monic ∧ q ≠ 0 ∧ q.natDegree < p.natDegree ∧ IsCoprime p q ∧
      max r.num.natDegree r.denom.natDegree < max x.num.natDegree x.denom.natDegree ∧
      ∀ b : AlgebraicClosure K, aeval b q ≠ 0 →
        ((∃ k : K, (k = 0 ∨ k = 1 ∨ k = x ∨ k = y) ∧ algebraMap K (AlgebraicClosure K) k = b) ∨
          aeval b (derivative p * q - p * derivative q) = 0) →
        ∃ k : K, (k = 0 ∨ k = 1 ∨ k = r ∨ k = s) ∧
          algebraMap K (AlgebraicClosure K) k = aeval b p / aeval b q

variable {F : Type*} [Field F] [Algebra K F] {u : F}

/-! A nonreduced fiber forces its prime into the discriminant.
Reduce the multiplication matrices modulo the prime. The trace of every
multiple of the witness vanishes there. The adjugate of the trace matrix
then detects divisibility of all its coordinates. -/

section Trace

variable {R B J : Type*} [CommRing R] [CommRing B] [Algebra R B]
    [Fintype J] [DecidableEq J]

lemma dvd_trace_of_pow (b : Module.Basis J R B) (z w : B) {p : R} (hp : Prime p)
    (n : ℕ) (he : z^n = p • w) : p ∣ Algebra.trace R B z := by
  let I := Ideal.span ({p} : Set R)
  have hi : I.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  let q := Ideal.Quotient.mk I
  have hq : q p = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Set.mem_singleton p))
  let M := Algebra.leftMulMatrix b
  have hn : IsNilpotent (q.mapMatrix (M z)) := by
    refine ⟨n,?_⟩
    rw [← map_pow, ← map_pow, he, map_smul]
    ext i j
    change q (p * M w i j) = 0
    rw [map_mul,hq,zero_mul]
  have ht := isNilpotent_iff_eq_zero.mp (Matrix.isNilpotent_trace_of_isNilpotent hn)
  rw [Algebra.trace_eq_matrix_trace b, ← Ideal.mem_span_singleton]
  apply (Ideal.Quotient.eq_zero_iff_mem (I := I)).mp
  rw [Matrix.trace, map_sum]
  exact ht

lemma dvd_basis_discr (b : Module.Basis J R B) {p : R} (hp : Prime p)
    (z w : B) (n : ℕ) (he : z^n = p • w) (h : ¬ ∃ y : B, z = p • y) :
    p ∣ Algebra.discr R b := by
  by_contra hn
  have hx (i : J) : p ∣ Algebra.trace R B (z*b i) :=
    dvd_trace_of_pow b _ (w*b i ^ n) hp n (by rw [mul_pow,he,smul_mul_assoc])
  choose x hx using hx
  let T := Algebra.traceMatrix R b
  have ht : T.mulVec (b.equivFun z) = p • x :=
    (Algebra.traceMatrix_of_basis_mulVec b z).trans (funext hx)
  have hd := congrArg (fun y => T.adjugate.mulVec y) ht
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_smul] at hd
  have hc (i : J) : p ∣ b.equivFun z i :=
    (hp.dvd_or_dvd (show p ∣ T.det * b.equivFun z i from
      ⟨(T.adjugate.mulVec x) i, congrFun hd i⟩)).resolve_left hn
  choose y hy using hc
  apply h
  exact ⟨b.equivFun.symm y, b.equivFun.injective (by
    rw [map_smul,LinearEquiv.apply_symm_apply]
    exact funext hy)⟩

end Trace

lemma discr_covers (R L E : Type*) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [Field L] [Field E] [Algebra R L] [IsFractionRing R L] [Algebra R E]
    [Algebra L E] [IsScalarTower R L E] [FiniteDimensional L E] [Algebra.IsSeparable L E] :
    ∃ d : R, d ≠ 0 ∧ ∀ p : R, Prime p →
      ∀ z w : integralClosure R E, ∀ n : ℕ, z^n = p • w →
        (¬ ∃ y : integralClosure R E, z = p • y) → p ∣ d := by
  classical
  let B := integralClosure R E
  have hf : Module.Finite R B := IsIntegralClosure.finite R L E B
  have ht : Module.IsTorsionFree R E := Module.IsTorsionFree.trans_faithfulSMul R L E
  have hf' : Module.Free R B := by
    obtain ⟨s,hs⟩ := hf.fg_top
    exact Module.free_of_finite_type_torsion_free (s := fun i : s => (i : B)) (by simpa using hs)
  have hl := IsIntegralClosure.isLocalization R L E B
  let b := Module.Free.chooseBasis R B
  refine ⟨Algebra.discr R b,?_,fun _ hp => dvd_basis_discr b hp⟩
  intro h
  have hne := Algebra.discr_not_zero_of_basis L
    (b.localizationLocalization L (nonZeroDivisors R) E)
  rw [Algebra.discr_localizationLocalization, h, map_zero] at hne
  exact hne rfl

/-! Identify the rings in the given chart with the polynomial base and
its integral closure, using transcendence to identify the fraction field. -/

lemma int_aeval (u : F) [Algebra K[X] F]
    (he : ∀ p : K[X], algebraMap K[X] F p = aeval u p)
    (z : F) : integralOnChart u z ↔ IsIntegral K[X] z := by
  let A := Algebra.adjoin K ({u} : Set F)
  let g := (aeval u).codRestrict A (fun _ => aeval_mem_adjoin_singleton K u)
  let _ := g.toAlgebra
  have ht : IsScalarTower K[X] A F := IsScalarTower.of_algebraMap_eq he
  have hi : Algebra.IsIntegral K[X] A := by
    constructor
    intro a
    have ha : (a : F) ∈ (aeval (R := K) u).range := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval]
      exact a.property
    obtain ⟨p,hp⟩ := ha
    have hap : algebraMap K[X] A p = a := Subtype.ext hp
    rw [← hap]
    exact isIntegral_algebraMap
  exact ⟨fun hz => isIntegral_trans (A := A) z hz,fun hz => hz.tower_top⟩

lemma frac_of_coord (hu : finiteMap u) [Algebra K[X] K⟮u⟯]
    (he : ∀ p : K[X], (algebraMap K[X] K⟮u⟯ p : F) = aeval u p) :
    IsFractionRing K[X] K⟮u⟯ := by
  have hinj : Function.Injective (algebraMap K[X] K⟮u⟯) := by
    intro p q h
    apply (transcendental_iff_injective.mp hu.1)
    rw [← he,← he,h]
  constructor
  constructor
  · intro p
    exact isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ hinj).mpr
      (mem_nonZeroDivisors_iff_ne_zero.mp p.property))
  · intro z
    obtain ⟨p,q,h⟩ := (IntermediateField.mem_adjoin_simple_iff K (z : F)).mp z.property
    by_cases hq : q = 0
    · have hz : z = 0 := Subtype.ext (by simpa [hq] using h)
      exact ⟨⟨0,1⟩, by simp [hz]⟩
    have hne := (map_ne_zero_iff _ (transcendental_iff_injective.mp hu.1)).mpr hq
    refine ⟨⟨p,⟨q,mem_nonZeroDivisors_iff_ne_zero.mpr hq⟩⟩,Subtype.ext ?_⟩
    change (z : F) * (algebraMap K[X] K⟮u⟯ q : F) = (algebraMap K[X] K⟮u⟯ p : F)
    rw [he, he]
    exact (eq_div_iff hne).mp h
  · intro a b h
    exact ⟨1, by rw [hinj h]⟩

lemma ram_dvd (hu : finiteMap u) :
    ∃ d : K[X], d ≠ 0 ∧ ∀ p : K[X], Irreducible p → ramifiedFiber u p → p ∣ d := by
  let g := (aeval u).codRestrict K⟮u⟯.toSubalgebra
    (fun p => show aeval u p ∈ K⟮u⟯.toSubalgebra from
      (Algebra.adjoin_le (S := K⟮u⟯.toSubalgebra) (Set.singleton_subset_iff.mpr
        (IntermediateField.mem_adjoin_simple_self K u))) (aeval_mem_adjoin_singleton K u))
  let _ := g.toAlgebra
  let _ := (aeval (R := K) u).toAlgebra
  have ht : IsScalarTower K[X] K⟮u⟯ F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hfr : IsFractionRing K[X] K⟮u⟯ := frac_of_coord hu (fun _ => rfl)
  have hf := hu.2
  obtain ⟨d,hd,h⟩ := discr_covers K[X] K⟮u⟯ F
  refine ⟨d,hd,?_⟩
  intro p hp hr
  obtain ⟨v,hv,hn,n,_,w,hw,he⟩ := hr
  let z : integralClosure K[X] F := ⟨v,(int_aeval u (fun _ => rfl) _).mp hv⟩
  let y : integralClosure K[X] F := ⟨w,(int_aeval u (fun _ => rfl) _).mp hw⟩
  apply h p hp.prime z y n
  · exact Subtype.ext he
  · rintro ⟨a,ha⟩
    exact hn ⟨(a : F),(int_aeval u (fun _ => rfl) _).mpr a.property,
      congrArg Subtype.val ha⟩

lemma finite_support (hu : finiteMap u) :
    ∃ s : Finset (AlgebraicClosure K), ∀ a, branchValue u (some a) → a ∈ s := by
  classical
  obtain ⟨d,hd,h⟩ := ram_dvd hu
  refine ⟨(d.aroots (AlgebraicClosure K)).toFinset,fun a ha =>
    Multiset.mem_toFinset.mpr (mem_aroots.mpr ⟨hd,?_⟩)⟩
  exact aeval_eq_zero_of_dvd_aeval_eq_zero (h _ (minpoly.irreducible
    (Algebra.IsIntegral.isIntegral (R := K) a)) ha) (minpoly.aeval K a)

/-! Polynomial changes of coordinate preserve the affine normalization. -/

lemma trans_comp (hu : finiteMap u) {f : K[X]} (hf : 0 < f.natDegree) :
    Transcendental K (aeval u f) :=
  hu.1.aeval f hf.ne' (mem_nonZeroDivisors_iff_ne_zero.mpr
    (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hf)))

lemma eval_int (u : F) (f : K[X]) : integralOnChart u (aeval u f) := by
  let x : Algebra.adjoin K ({u} : Set F) := ⟨aeval u f, aeval_mem_adjoin_singleton K u⟩
  exact isIntegral_algebraMap (x := x)

lemma coord_int (u : F) {f : K[X]} (hf : 0 < f.natDegree) :
    integralOnChart (aeval u f) u := by
  let A := Algebra.adjoin K ({aeval u f} : Set F)
  have hne := ne_zero_of_natDegree_gt hf
  let g := f * C f.leadingCoeff⁻¹
  have hg : g.Monic := monic_mul_leadingCoeff_inv hne
  have hd : g.natDegree ≠ 0 := by
    rw [show g = f * C f.leadingCoeff⁻¹ from rfl, natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr hne))]
    exact hf.ne'
  apply IsIntegral.of_aeval_monic (hg.map (algebraMap K A))
  · rwa [hg.natDegree_map]
  · rw [aeval_map_algebraMap]
    have h : aeval u g ∈ A := by
      rw [show g = f * C f.leadingCoeff⁻¹ from rfl, map_mul, aeval_C]
      exact A.mul_mem (Algebra.subset_adjoin (Set.mem_singleton _)) (A.algebraMap_mem _)
    exact isIntegral_algebraMap (x := (⟨aeval u g,h⟩ : A))

lemma int_mono {A B : Subalgebra K F} (h : A ≤ B) {v : F}
    (hv : IsIntegral A v) : IsIntegral B v := by
  let _ := (Subalgebra.inclusion h).toAlgebra
  have : IsScalarTower A B F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact hv.tower_top

lemma int_back {A B : Subalgebra K F} (h : A ≤ B)
    (h' : ∀ x : B, IsIntegral A (x : F)) {v : F} (hv : IsIntegral B v) :
    IsIntegral A v := by
  let _ := (Subalgebra.inclusion h).toAlgebra
  have ht : IsScalarTower A B F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hi : Algebra.IsIntegral A B :=
    ⟨fun x => IsIntegral.tower_bot (A := B) (B := F)
      (fun _ _ hxy => Subtype.ext hxy) (x := x) (h' x)⟩
  exact isIntegral_trans (R := A) (A := B) v hv

lemma chart_eq (u : F) {f : K[X]} (hf : 0 < f.natDegree) (v : F) :
    integralOnChart (aeval u f) v ↔ integralOnChart u v := by
  let A := Algebra.adjoin K ({aeval u f} : Set F)
  let B := Algebra.adjoin K ({u} : Set F)
  have h : A ≤ B := Algebra.adjoin_le (Set.singleton_subset_iff.mpr
    (aeval_mem_adjoin_singleton K u))
  have h' : B ≤ (integralClosure A F).restrictScalars K :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr (coord_int u hf))
  exact ⟨int_mono h, int_back h (fun x => h' x.property)⟩

lemma finite_larger {A B : IntermediateField K F} (h : A ≤ B)
    [FiniteDimensional A F] : FiniteDimensional B F := by
  let _ := (IntermediateField.inclusion h).toAlgebra
  have : IsScalarTower A B F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact Module.Finite.of_restrictScalars_finite A B F

lemma fin_comp (hu : finiteMap u) {f : K[X]} (hf : 0 < f.natDegree) :
    finiteMap (aeval u f) := by
  refine ⟨trans_comp hu hf, ?_⟩
  let L := K⟮aeval u f⟯
  have hi : IsIntegral L u :=
    int_mono (B := L.toSubalgebra)
      (Algebra.adjoin_le (Set.singleton_subset_iff.mpr
        (IntermediateField.mem_adjoin_simple_self K _))) (coord_int u hf)
  have := IntermediateField.adjoin.finiteDimensional hi
  have := hu.2
  have : FiniteDimensional (IntermediateField.adjoin L {u}) F :=
    finite_larger (A := K⟮u⟯) (B := (IntermediateField.adjoin L {u}).restrictScalars K)
      (IntermediateField.adjoin_simple_le_iff.mpr
        (IntermediateField.mem_adjoin_simple_self L _))
  exact Module.Finite.trans (R := L) (IntermediateField.adjoin L {u}) F

/-! Pass nonreducedness through a squarefree product using Bézout. -/

lemma fiber_div {p q : K[X]} (h : p ∣ q) {v : F}
    (hv : inFiberIdeal u q v) : inFiberIdeal u p v := by
  obtain ⟨r,rfl⟩ := h
  obtain ⟨x,hx,rfl⟩ := hv
  exact ⟨_, (eval_int u r).mul hx, by rw [map_mul, mul_assoc]⟩

lemma fiber_mul {p q : K[X]} (h : IsCoprime p q) {v : F}
    (hp : inFiberIdeal u p v) (hq : inFiberIdeal u q v) : inFiberIdeal u (p*q) v := by
  obtain ⟨a,b,hab⟩ := h
  obtain ⟨x,hx,ex⟩ := hp
  obtain ⟨y,hy,ey⟩ := hq
  refine ⟨_, ((eval_int u a).mul hy).add ((eval_int u b).mul hx), ?_⟩
  have he := congrArg (aeval u) hab
  rw [map_add, map_mul, map_mul, map_one] at he
  rw [map_mul]
  calc
    v = (aeval u a * aeval u p + aeval u b * aeval u q) * v := by rw [he, one_mul]
    _ = aeval u a * aeval u p * (aeval u q * y) +
        aeval u b * aeval u q * (aeval u p * x) := by rw [add_mul, ← ex, ← ey]
    _ = _ := by ring

lemma ram_factor (p : K[X]) (hs : p.Separable) (hr : ramifiedFiber u p) :
    ∃ q : K[X], Irreducible q ∧ q ∣ p ∧ ramifiedFiber u q := by
  induction p using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hs.ne_zero rfl).elim
  | unit p hp =>
    obtain ⟨v,hv,hn,_⟩ := hr
    apply (hn _).elim
    obtain ⟨a,ha⟩ := (hp.dvd : p ∣ (1 : K[X]))
    exact ⟨_, (eval_int u a).mul hv, by rw [← mul_assoc, ← map_mul, ← ha, map_one, one_mul]⟩
  | mul a p _ hp ih =>
    by_cases hrp : ramifiedFiber u p
    · exact ⟨p,hp,dvd_mul_right _ _,hrp⟩
    have hra : ramifiedFiber u a := by
      obtain ⟨v,hv,hn,n,hn',hw⟩ := hr
      have hmem : inFiberIdeal u p v := by
        by_contra h
        exact hrp ⟨v,hv,h,n,hn',fiber_div (dvd_mul_right _ _) hw⟩
      exact ⟨v,hv,fun h => hn (fiber_mul hs.isCoprime hmem h),
        n,hn',fiber_div (dvd_mul_left _ _) hw⟩
    obtain ⟨q,hq,hqa,hrq⟩ := ih (hs.of_dvd (dvd_mul_left _ _)) hra
    exact ⟨q,hq,hqa.trans (dvd_mul_left _ _),hrq⟩

lemma ram_assoc {p q : K[X]} (h : Associated p q) (hr : ramifiedFiber u p) :
    ramifiedFiber u q := by
  obtain ⟨v,hv,hn,n,hn',hw⟩ := hr
  exact ⟨v,hv,fun h' => hn (fiber_div h.dvd h'),n,hn',fiber_div h.symm.dvd hw⟩

lemma ram_root (p : K[X]) (hs : p.Separable) (hr : ramifiedFiber u p) :
    ∃ b : AlgebraicClosure K, aeval b p = 0 ∧ branchValue u (some b) := by
  obtain ⟨q,hq,hd,hrq⟩ := ram_factor p hs hr
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure K) q hq.degree_pos.ne'
  have he := (minpoly.irreducible (Algebra.IsIntegral.isIntegral (R := K) b)).associated_of_dvd
    hq (minpoly.dvd K b hb)
  exact ⟨b,aeval_eq_zero_of_dvd_aeval_eq_zero hd hb,ram_assoc he.symm hrq⟩

/-! For a rational function p/q one needs to invert q on the source
chart. We first identify the localization and clear powers of q from
integral elements. -/

lemma clear_power (A : Subalgebra K F) {d : F} (h₀ : d ≠ 0) (hd : d ∈ A)
    {z : F} (hz : z ∈ Algebra.adjoin A ({d⁻¹} : Set F)) :
    ∃ n : ℕ, z * d^n ∈ A := by
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact ⟨1,by rw [pow_one,inv_mul_cancel₀ h₀]; exact A.one_mem⟩
  | algebraMap a => exact ⟨0,by rw [pow_zero,mul_one]; exact a.property⟩
  | add x y _ _ ix iy =>
    obtain ⟨m,hm⟩ := ix
    obtain ⟨n,hn⟩ := iy
    refine ⟨m+n,?_⟩
    rw [pow_add,add_mul,← mul_assoc,mul_comm (d^m),← mul_assoc]
    exact A.add_mem (A.mul_mem hm (A.pow_mem hd n)) (A.mul_mem hn (A.pow_mem hd m))
  | mul x y _ _ ix iy =>
    obtain ⟨m,hm⟩ := ix
    obtain ⟨n,hn⟩ := iy
    refine ⟨m+n,?_⟩
    rw [pow_add,mul_mul_mul_comm]
    exact A.mul_mem hm hn

lemma clear_integral (A : Subalgebra K F) {d : F} (h₀ : d ≠ 0) (hd : d ∈ A)
    {z : F} (hz : IsIntegral (Algebra.adjoin A ({d⁻¹} : Set F)) z) :
    ∃ n : ℕ, IsIntegral A (d^n * z) := by
  let B := Algebra.adjoin A ({d⁻¹} : Set F)
  let a : A := ⟨d,hd⟩
  have hl : IsLocalization.Away a B := by
    apply IsLocalization.Away.mk
    · exact IsUnit.of_mul_eq_one (⟨d⁻¹,Algebra.subset_adjoin (Set.mem_singleton _)⟩ : B)
        (Subtype.ext (mul_inv_cancel₀ h₀))
    · intro s
      obtain ⟨n,h⟩ := clear_power A h₀ hd s.property
      exact ⟨n,⟨_,h⟩,Subtype.ext (by simp [a])⟩
    · intro x y h
      have hxy : x = y := Subtype.ext (congrArg (fun y : B => (y : F)) h)
      exact ⟨0,by rw [hxy]⟩
  obtain ⟨m,hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
    (Rₘ := B) (Submonoid.powers a) z hz
  obtain ⟨n,hn⟩ := Submonoid.mem_powers_iff _ _ |>.mp m.property
  change IsIntegral A ((m.val : A) • z) at hm
  rw [← hn,Algebra.smul_def,map_pow] at hm
  exact ⟨n,hm⟩

/-! Since p is monic of larger degree than q, the old coordinate is
integral over the new one. This also gives finiteness of the new map. -/

lemma coord_fraction {p q : K[X]} (hp : p.Monic) (hd : q.natDegree < p.natDegree)
    {v : F} (hv : aeval u p = v * aeval u q) : integralOnChart v u := by
  let A := Algebra.adjoin K ({v} : Set F)
  let w : A := ⟨v,Algebra.subset_adjoin (Set.mem_singleton _)⟩
  let g := p.map (algebraMap K A)
  let h := C w * q.map (algebraMap K A)
  have hdeg : h.natDegree < g.natDegree := by
    unfold h g
    rw [hp.natDegree_map]
    exact lt_of_le_of_lt ((natDegree_C_mul_le _ _).trans natDegree_map_le) hd
  refine ⟨g-h,(hp.map _).sub_of_left (degree_lt_degree hdeg),?_⟩
  change aeval u (g-h) = 0
  unfold g h
  rw [map_sub,map_mul,aeval_C,aeval_map_algebraMap,aeval_map_algebraMap]
  exact sub_eq_zero.mpr hv

lemma fin_int (hu : finiteMap u) {v : F} (h : integralOnChart v u) : finiteMap v := by
  constructor
  · intro hv
    have hi : Algebra.IsIntegral K (Algebra.adjoin K ({v} : Set F)) :=
      Algebra.IsIntegral.adjoin (fun x hx => by obtain rfl := Set.mem_singleton_iff.mp hx; exact hv.isIntegral)
    exact hu.1 (isIntegral_trans (R := K) (A := Algebra.adjoin K ({v} : Set F)) u h).isAlgebraic
  · let L := K⟮v⟯
    have hi : IsIntegral L u :=
      int_mono (B := L.toSubalgebra)
        (Algebra.adjoin_le (Set.singleton_subset_iff.mpr
          (IntermediateField.mem_adjoin_simple_self K _))) h
    have := IntermediateField.adjoin.finiteDimensional hi
    have := hu.2
    have : FiniteDimensional (IntermediateField.adjoin L {u}) F :=
      finite_larger (A := K⟮u⟯) (B := (IntermediateField.adjoin L {u}).restrictScalars K)
        (IntermediateField.adjoin_simple_le_iff.mpr
          (IntermediateField.mem_adjoin_simple_self L _))
    exact Module.Finite.trans (R := L) (IntermediateField.adjoin L {u}) F

lemma chart_ext {v z : F} (h : integralOnChart v u) (hz : integralOnChart u z) :
    integralOnChart v z := by
  let A := Algebra.adjoin K ({v} : Set F)
  let B := Algebra.adjoin A ({u} : Set F)
  have huB : u ∈ B := Algebra.subset_adjoin (Set.mem_singleton u)
  have hle : Algebra.adjoin K ({u} : Set F) ≤ B.restrictScalars K :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr huB)
  have hi : Algebra.IsIntegral A B := Algebra.IsIntegral.adjoin
    (fun x hx => by obtain rfl := Set.mem_singleton_iff.mp hx; exact h)
  exact isIntegral_trans (R := A) (A := B) z (int_mono hle hz)

lemma chart_clear {p q : K[X]} {v z : F} (hv : aeval u p = v * aeval u q)
    (hq : aeval u q ≠ 0) (hz : integralOnChart v z) :
    ∃ n : ℕ, integralOnChart u (aeval u q ^ n * z) := by
  let A := Algebra.adjoin K ({u} : Set F)
  let B := Algebra.adjoin A ({(aeval u q)⁻¹} : Set F)
  have hvB : v ∈ B := by
    have he : v = aeval u p * (aeval u q)⁻¹ := by rw [hv,mul_inv_cancel_right₀ hq]
    rw [he]
    exact B.mul_mem (B.algebraMap_mem (⟨aeval u p,aeval_mem_adjoin_singleton K u⟩ : A))
      (Algebra.subset_adjoin (Set.mem_singleton _))
  have hle : Algebra.adjoin K ({v} : Set F) ≤ B.restrictScalars K :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr hvB)
  exact clear_integral A hq (aeval_mem_adjoin_singleton K u) (int_mono hle hz)

/-! Bézout makes q a unit in the new normalization. Multiplying a
nilpotent witness by a sufficiently high power of q preserves nonvanishing
and clears both the witness and its power relation on the old chart. -/

lemma denom_unit {p q : K[X]} {v : F} (hv : aeval u p = v * aeval u q)
    (hi : integralOnChart v u) (hc : IsCoprime p q) :
    ∃ t : F, integralOnChart v t ∧ t * aeval u q = 1 := by
  obtain ⟨a,b,hab⟩ := hc
  have hz : integralOnChart v v := by simpa using eval_int v X
  refine ⟨_,((chart_ext hi (eval_int u a)).mul hz).add (chart_ext hi (eval_int u b)),?_⟩
  have he := congrArg (aeval u) hab
  rw [map_add,map_mul,map_mul,map_one,hv,← mul_assoc,← add_mul] at he
  exact he

lemma ram_quot {p q W m : K[X]} {v : F} (hv : aeval u p = v * aeval u q)
    (hi : integralOnChart v u) (hc : IsCoprime p q)
    (e : ℕ) (hw : aeval u W = aeval v m * aeval u q ^ e)
    (hr : ramifiedFiber v m) : ramifiedFiber u W := by
  obtain ⟨t,ht,htq⟩ := denom_unit hv hi hc
  have hq : aeval u q ≠ 0 := right_ne_zero_of_mul_eq_one htq
  obtain ⟨z,hz,hn,n,hpos,w,hwi,hwe⟩ := hr
  obtain ⟨i,hi'⟩ := chart_clear hv hq hz
  obtain ⟨j,hj⟩ := chart_clear hv hq hwi
  let k := i+j+e
  have hk : integralOnChart u (aeval u q ^ k * z) := by
    rw [show k = j+e+i by unfold k; omega,pow_add,mul_assoc]
    exact ((eval_int u q).pow _).mul hi'
  refine ⟨_,hk,?_,n,hpos,?_⟩
  · rintro ⟨r,hri,he⟩
    apply hn
    refine ⟨_,((ht.pow k).mul ((chart_ext hi (eval_int u q)).pow e)).mul
      (chart_ext hi hri),?_⟩
    calc
      z = t^k * (aeval u q ^ k * z) := by rw [← mul_assoc,← mul_pow,htq,one_pow,one_mul]
      _ = _ := by rw [he,hw]; ring
  · have hle : e+j ≤ k*n :=
      le_trans (by unfold k; omega : e+j ≤ k) (Nat.le_mul_of_pos_right k hpos)
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hle
    refine ⟨_,((eval_int u q).pow a).mul hj,?_⟩
    rw [mul_pow,← pow_mul,hwe,hw,ha,pow_add,pow_add]
    ring

/-! Horner recursion constructs the polynomial W = q^d m(p/q).
Track its derivative at nonpoles and its nonvanishing at poles. -/

lemma horner_value (p q w g : K[X]) (a : K) (e : ℕ) (x z : F)
    (hx : aeval x p = z * aeval x q) (hw : aeval x w = aeval z g * aeval x q ^ e) :
    aeval x (p*w + C a*q^(e+1)) = aeval z (X*g+C a) * aeval x q ^ (e+1) := by
  simp only [map_add,map_mul,map_pow,aeval_C,aeval_X,hx,hw,pow_succ]
  ring

lemma horner_deriv (p q w g : K[X]) (a : K) (e : ℕ) (x z : F)
    (hx : aeval x p = z * aeval x q) (hw : aeval x w = aeval z g * aeval x q ^ e)
    (hd : aeval x q * aeval x (derivative w) =
      (aeval z (derivative g) * (aeval x (derivative p) - z * aeval x (derivative q)) +
        e * aeval z g * aeval x (derivative q)) * aeval x q ^ e) :
    aeval x q * aeval x (derivative (p*w + C a*q^(e+1))) =
      (aeval z (derivative (X*g+C a)) * (aeval x (derivative p) - z * aeval x (derivative q)) +
        ((e+1 : ℕ) : F) * aeval z (X*g+C a) * aeval x (derivative q)) * aeval x q ^ (e+1) := by
  simp only [derivative_add,derivative_mul,derivative_C,derivative_X,derivative_pow,
    Nat.add_sub_cancel,zero_mul,zero_add,one_mul,add_zero]
  simp only [map_add,map_mul,map_pow,aeval_C,aeval_X,hx,hw,pow_succ,map_natCast,map_one,Nat.cast_add,Nat.cast_one]
  linear_combination z * aeval x q * hd

lemma lift_poly (p q : K[X]) (u v : F) (hv : aeval u p = v * aeval u q)
    (e : ℕ) (m : K[X]) (he : m.natDegree = e) (hm : m ≠ 0) :
    ∃ W : K[X], aeval u W = aeval v m * aeval u q ^ e ∧
      (∀ b : AlgebraicClosure K, aeval b q = 0 → aeval b p ≠ 0 → aeval b W ≠ 0) ∧
      ∀ b c : AlgebraicClosure K, aeval b p = c * aeval b q →
        aeval b W = aeval c m * aeval b q ^ e ∧
        aeval b q * aeval b (derivative W) =
          (aeval c (derivative m) * (aeval b (derivative p) - c * aeval b (derivative q)) +
            e * aeval c m * aeval b (derivative q)) * aeval b q ^ e := by
  induction e generalizing m with
  | zero =>
    obtain ⟨a,rfl⟩ : ∃ a, m = C a := ⟨_,eq_C_of_natDegree_eq_zero he⟩
    have ha : a ≠ 0 := fun h => hm (by rw [h,map_zero])
    refine ⟨C a,by simp,?_,?_⟩
    · intro b _ _
      rw [aeval_C]
      exact (map_ne_zero_iff _ (algebraMap K (AlgebraicClosure K)).injective).mpr ha
    · intro b c _
      simp
  | succ e ih =>
    have hne : m.divX ≠ 0 := by
      intro h
      have hc := divX_eq_zero_iff.mp h
      exact (Nat.succ_ne_zero e) (he.symm.trans ((congrArg natDegree hc).trans (natDegree_C _)))
    obtain ⟨w,hw,hwp,hwd⟩ := ih m.divX (by rw [natDegree_divX_eq_natDegree_tsub_one,he]; omega) hne
    refine ⟨p*w+C (m.coeff 0)*q^(e+1),?_,?_,?_⟩
    · simpa only [X_mul_divX_add] using horner_value p q w m.divX (m.coeff 0) e u v hv hw
    · intro b hb hp
      rw [map_add,map_mul,map_mul,map_pow,hb,zero_pow (Nat.succ_ne_zero _),mul_zero,add_zero]
      exact mul_ne_zero hp (hwp b hb hp)
    · intro b c hbc
      obtain ⟨h₁,h₂⟩ := hwd b c hbc
      constructor
      · simpa only [X_mul_divX_add] using horner_value p q w m.divX (m.coeff 0) e b c hbc h₁
      · simpa only [X_mul_divX_add] using horner_deriv p q w m.divX (m.coeff 0) e b c hbc h₁ h₂

/-! Separate a repeated root of the numerator from a branch of the
old coordinate. Transport the resulting conjugate to the requested value. -/

lemma fraction_branch {p q : K[X]} {v : F} (hv : aeval u p = v * aeval u q)
    (hi : integralOnChart v u) (hc : IsCoprime p q)
    {a : AlgebraicClosure K} (ha : branchValue v (some a)) :
    ∃ b : AlgebraicClosure K, aeval b q ≠ 0 ∧ aeval b p / aeval b q = a ∧
      (branchValue u (some b) ∨ aeval b (derivative p * q - p * derivative q) = 0) := by
  let m := minpoly K a
  have hm : Irreducible m := minpoly.irreducible (Algebra.IsIntegral.isIntegral a)
  obtain ⟨W,hw,hwq,hder⟩ := lift_poly p q u v hv m.natDegree m rfl hm.ne_zero
  have hr := ram_quot hv hi hc _ hw ha
  obtain ⟨b,hb,h⟩ : ∃ b : AlgebraicClosure K, aeval b W = 0 ∧
      (branchValue u (some b) ∨ aeval b (derivative W) = 0) := by
    by_cases hs : W.Separable
    · obtain ⟨b,hb,hv⟩ := ram_root W hs hr
      exact ⟨b,hb,.inl hv⟩
    · change ¬ IsCoprime W (derivative W) at hs
      rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed K (AlgebraicClosure K)] at hs
      push Not at hs
      obtain ⟨b,hb,hd⟩ := hs
      exact ⟨b,hb,.inr hd⟩
  have hq : aeval b q ≠ 0 := by
    intro hq
    have hcop := (isCoprime_iff_aeval_ne_zero_of_isAlgClosed K (AlgebraicClosure K) p q).mp hc b
    exact hwq b hq (hcop.resolve_right (not_not.mpr hq)) hb
  let c := aeval b p / aeval b q
  have hbc : aeval b p = c * aeval b q := (div_mul_cancel₀ _ hq).symm
  obtain ⟨hwv,hwd⟩ := hder b c hbc
  have hmc := (mul_eq_zero.mp (hwv.symm.trans hb)).resolve_right (pow_ne_zero _ hq)
  have hcon : IsConjRoot K a c := isConjRoot_def.mpr
    ((minpoly.eq_iff_aeval_minpoly_eq_zero (Algebra.IsIntegral.isIntegral (R := K) a)).mpr hmc)
  obtain ⟨σ,hσ⟩ := hcon.exists_algEquiv
  refine ⟨σ b,?_,?_,?_⟩
  · rw [aeval_algHom_apply]
    exact (map_ne_zero_iff _ σ.injective).mpr hq
  · rw [aeval_algHom_apply,aeval_algHom_apply,← map_div₀]
    exact hσ
  rcases h with h | h
  · left
    change ramifiedFiber u (minpoly K (σ b))
    rw [minpoly.algEquiv_eq]
    exact h
  · right
    have hm' : IsCoprime m (derivative m) := hm.separable
    rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed K (AlgebraicClosure K)] at hm'
    have hne := (hm' c).resolve_left (not_not.mpr hmc)
    rw [h,mul_zero,hmc,mul_zero,zero_mul,add_zero] at hwd
    have hd := sub_eq_zero.mp ((mul_eq_zero.mp
      ((mul_eq_zero.mp hwd.symm).resolve_right (pow_ne_zero _ hq))).resolve_left hne)
    rw [aeval_algHom_apply,map_sub,map_mul,map_mul,hd,hbc]
    ring_nf
    simp

lemma ram_comp (u : F) {f : K[X]} (hf : 0 < f.natDegree) (p : K[X])
    (hr : ramifiedFiber (aeval u f) p) : ramifiedFiber u (p.comp f) := by
  obtain ⟨v,hv,hn,n,hn',w,hw,he⟩ := hr
  refine ⟨v,(chart_eq u hf v).mp hv,?_,n,hn',w,(chart_eq u hf w).mp hw,?_⟩
  · rintro ⟨z,hz,h⟩
    exact hn ⟨z,(chart_eq u hf z).mpr hz,by rwa [aeval_comp] at h⟩
  · rwa [aeval_comp]

/-! For a composite, the pullback of a closed point is either separable
or has a root where the inner polynomial has zero derivative. Transport
a conjugate of the requested value back to that exact value. -/

lemma branch_pre (u : F) {f : K[X]} (hf : 0 < f.natDegree)
    {a : AlgebraicClosure K} (ha : branchValue (aeval u f) (some a)) :
    ∃ b : AlgebraicClosure K, aeval b (minpoly K a |>.comp f) = 0 ∧
      (branchValue u (some b) ∨ aeval b (derivative f) = 0) := by
  let p := minpoly K a
  have hr := ram_comp u hf p ha
  by_cases hs : (p.comp f).Separable
  · obtain ⟨b,hb,hv⟩ := ram_root _ hs hr
    exact ⟨b,hb,.inl hv⟩
  change ¬ IsCoprime (p.comp f) (derivative (p.comp f)) at hs
  rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed K (AlgebraicClosure K)] at hs
  push Not at hs
  obtain ⟨b,hb,hd⟩ := hs
  refine ⟨b,hb,.inr ?_⟩
  rw [derivative_comp, map_mul, aeval_comp] at hd
  rw [aeval_comp] at hb
  have hp : IsCoprime p (derivative p) :=
    (minpoly.irreducible (Algebra.IsIntegral.isIntegral (R := K) a)).separable
  rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed K (AlgebraicClosure K)] at hp
  exact (mul_eq_zero.mp hd).resolve_right ((hp _).resolve_left (not_not.mpr hb))

lemma branch_comp (u : F) {f : K[X]} (hf : 0 < f.natDegree)
    {a : AlgebraicClosure K} (ha : branchValue (aeval u f) (some a)) :
    ∃ b : AlgebraicClosure K, aeval b f = a ∧
      (branchValue u (some b) ∨ aeval b (derivative f) = 0) := by
  obtain ⟨b,hb,h⟩ := branch_pre u hf ha
  rw [aeval_comp] at hb
  have hc : IsConjRoot K a (aeval b f) :=
    isConjRoot_def.mpr ((minpoly.eq_iff_aeval_minpoly_eq_zero
      (Algebra.IsIntegral.isIntegral (R := K) a)).mpr hb)
  obtain ⟨σ,hσ⟩ := hc.exists_algEquiv
  refine ⟨σ b,by rw [aeval_algHom_apply, hσ],?_⟩
  rcases h with h | h
  · left
    change ramifiedFiber u (minpoly K (σ b))
    rw [minpoly.algEquiv_eq]
    exact h
  · right
    rw [aeval_algHom_apply, h, map_zero]

/-! Among coordinates with a minimum number of finite branch values, choose
one minimizing the number outside K. A minimal polynomial of degree d sends
a whole orbit of size d to zero, adding at most d - 1 critical values. -/

lemma ar_card (p : K[X]) : (p.aroots (AlgebraicClosure K)).card = p.natDegree := by
  unfold aroots
  rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots, natDegree_map]

lemma branch_bound (u : F) (s : Finset (AlgebraicClosure K))
    (hs : ∀ a, branchValue u (some a) → a ∈ s)
    {f : K[X]} (hf : 0 < f.natDegree)
    (a : AlgebraicClosure K) (ha : branchValue (aeval u f) (some a)) :
    ∃ b : AlgebraicClosure K, (b ∈ s ∨ b ∈ (derivative f).aroots (AlgebraicClosure K)) ∧
      aeval b f = a := by
  obtain ⟨b,rfl,h⟩ := branch_comp u hf ha
  exact ⟨b,h.imp (hs b) (fun he => mem_aroots.mpr ⟨derivative_ne_zero.mpr hf.ne',he⟩),rfl⟩

lemma orbit_sub (u : F) {a b : AlgebraicClosure K}
    (ha : branchValue u (some a))
    (hn : a ∉ Set.range (algebraMap K (AlgebraicClosure K)))
    (hb : b ∈ (minpoly K a).aroots (AlgebraicClosure K)) :
    branchValue u (some b) ∧ b ∉ Set.range (algebraMap K (AlgebraicClosure K)) := by
  have he := (minpoly.eq_iff_aeval_minpoly_eq_zero
    (Algebra.IsIntegral.isIntegral (R := K) a)).mpr (mem_aroots.mp hb).2
  constructor
  · change ramifiedFiber u (minpoly K b)
    rwa [← he]
  · obtain ⟨σ,hσ⟩ := (isConjRoot_def.mpr he).exists_algEquiv
    rintro ⟨c,rfl⟩
    exact hn ⟨c, (σ.commutes c).symm.trans hσ⟩

lemma count_drop {L : Type*} [DecidableEq L] {s A B : Finset L}
    (h : A ⊆ s) (hc : B.card < A.card) (g : L → L) :
    (((s \ A) ∪ B).image g).card < s.card := by
  have he := Finset.card_sdiff_of_subset h
  have hle := Finset.card_le_card h
  apply lt_of_le_of_lt Finset.card_image_le
  apply lt_of_le_of_lt (Finset.card_union_le _ _)
  omega

open scoped Classical in
lemma orbit_step (u : F) (s : Finset (AlgebraicClosure K))
    (hs : ∀ a, branchValue u (some a) ↔ a ∈ s)
    {a : AlgebraicClosure K} (ha : a ∈ s)
    (hn : a ∉ Set.range (algebraMap K (AlgebraicClosure K))) :
    ∃ t : Finset (AlgebraicClosure K),
      (∀ b, branchValue (aeval u (minpoly K a)) (some b) ↔ b ∈ t) ∧
      t.card ≤ s.card ∧
      (t.filter (· ∉ Set.range (algebraMap K (AlgebraicClosure K)))).card <
        (s.filter (· ∉ Set.range (algebraMap K (AlgebraicClosure K)))).card := by
  let p := minpoly K a
  let A := (p.aroots (AlgebraicClosure K)).toFinset
  let B := ((derivative p).aroots (AlgebraicClosure K)).toFinset
  let g := fun b : AlgebraicClosure K => aeval b p
  let R := Set.range (algebraMap K (AlgebraicClosure K))
  let r := s.filter (· ∉ R)
  have hp : Irreducible p := minpoly.irreducible (Algebra.IsIntegral.isIntegral a)
  have hd : 0 < p.natDegree := hp.natDegree_pos
  have hA : A ⊆ r := by
    intro b hb
    have he := orbit_sub u ((hs a).mpr ha) hn (Multiset.mem_toFinset.mp hb)
    exact Finset.mem_filter.mpr ⟨(hs b).mp he.1,he.2⟩
  have hAs : A ⊆ s := hA.trans (Finset.filter_subset _ _)
  have hc : B.card < A.card := by
    have hnodup : (p.aroots (AlgebraicClosure K)).Nodup :=
      (nodup_aroots_iff_of_splits hp.ne_zero (IsAlgClosed.splits _)).mpr hp.separable
    unfold A B
    rw [Multiset.toFinset_card_of_nodup hnodup, ar_card]
    apply lt_of_le_of_lt (Multiset.toFinset_card_le _)
    rw [ar_card]
    exact natDegree_derivative_lt hd.ne'
  let T := insert (0 : AlgebraicClosure K) (((s \ A) ∪ B).image g)
  let t := T.filter fun b => branchValue (aeval u p) (some b)
  have hT (b : AlgebraicClosure K) (hb : branchValue (aeval u p) (some b)) : b ∈ T := by
    obtain ⟨x,hx,rfl⟩ := branch_bound u s (fun z => (hs z).mp) hd b hb
    by_cases h : x ∈ A
    · exact Finset.mem_insert.mpr (.inl (mem_aroots.mp (Multiset.mem_toFinset.mp h)).2)
    · apply Finset.mem_insert.mpr
      right
      exact Finset.mem_image.mpr ⟨x,Finset.mem_union.mpr
        (hx.imp (fun he => Finset.mem_sdiff.mpr ⟨he,h⟩) Multiset.mem_toFinset.mpr),rfl⟩
  refine ⟨t,fun b => ⟨fun h => Finset.mem_filter.mpr ⟨hT b h,h⟩,
    fun h => (Finset.mem_filter.mp h).2⟩,?_,?_⟩
  · exact le_trans (Finset.card_filter_le _ _) (le_trans (Finset.card_insert_le _ _)
      (count_drop hAs hc g))
  · apply lt_of_le_of_lt _ (count_drop hA hc g)
    apply Finset.card_le_card
    intro b hb
    obtain ⟨hbt,hbn⟩ := Finset.mem_filter.mp hb
    have hbT : b ∈ T := (Finset.mem_filter.mp hbt).1
    rcases Finset.mem_insert.mp hbT with rfl | h
    · exact (hbn ⟨0,map_zero _⟩).elim
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    refine Finset.mem_image.mpr ⟨x,?_,rfl⟩
    rcases Finset.mem_union.mp hx with he | he
    · obtain ⟨hxs,hxA⟩ := Finset.mem_sdiff.mp he
      refine Finset.mem_union.mpr (.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
        ⟨hxs,?_⟩,hxA⟩))
      rintro ⟨c,rfl⟩
      exact hbn ⟨aeval c p, (aeval_algebraMap_apply _ c p).symm⟩
    · exact Finset.mem_union.mpr (.inr he)

lemma best_card
    (h : ∃ u : F, finiteMap u ∧ ∃ s : Finset (AlgebraicClosure K),
      ∀ a, branchValue u (some a) → a ∈ s) :
    ∃ u : F, finiteMap u ∧ ∃ s : Finset (AlgebraicClosure K),
      (∀ a, branchValue u (some a) ↔ a ∈ s) ∧
      (∀ a ∈ s, a ∈ Set.range (algebraMap K (AlgebraicClosure K))) ∧
      ∀ v : F, finiteMap v → ∀ t : Finset (AlgebraicClosure K),
        (∀ a, branchValue v (some a) → a ∈ t) → s.card ≤ t.card := by
  classical
  let P := fun n : ℕ => ∃ u : F, finiteMap u ∧ ∃ s : Finset (AlgebraicClosure K),
    (∀ a, branchValue u (some a) → a ∈ s) ∧ s.card = n
  have hP : ∃ n, P n := by
    obtain ⟨u,hu,s,hs⟩ := h
    exact ⟨_,u,hu,s,hs,rfl⟩
  let R := Set.range (algebraMap K (AlgebraicClosure K))
  let Q := fun n : ℕ => ∃ u : F, finiteMap u ∧ ∃ s : Finset (AlgebraicClosure K),
    (∀ a, branchValue u (some a) ↔ a ∈ s) ∧ s.card = Nat.find hP ∧
      (s.filter (· ∉ R)).card = n
  have hQ : ∃ n, Q n := by
    obtain ⟨v,hv,s,hs,he⟩ := Nat.find_spec hP
    let t := s.filter fun a => branchValue v (some a)
    have ht (a) : branchValue v (some a) ↔ a ∈ t :=
      ⟨fun h => Finset.mem_filter.mpr ⟨hs a h,h⟩,fun h => (Finset.mem_filter.mp h).2⟩
    refine ⟨_,v,hv,t,ht,le_antisymm ?_ ?_,rfl⟩
    · exact le_trans (Finset.card_filter_le _ _) he.le
    · exact Nat.find_min' hP ⟨v,hv,t,fun a => (ht a).mp,rfl⟩
  obtain ⟨u,hu,s,hs,he,hr⟩ := Nat.find_spec hQ
  refine ⟨u,hu,s,hs,?_,fun v hv t ht =>
    he.le.trans (Nat.find_min' hP ⟨v,hv,t,ht,rfl⟩)⟩
  intro a ha
  by_contra hn
  obtain ⟨t,ht,hle,hlt⟩ := orbit_step u s hs ha hn
  have hv := fin_comp hu (minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral (R := K) a))
  have hte : t.card = Nat.find hP := le_antisymm (hle.trans he.le)
    (Nat.find_min' hP ⟨_,hv,t,fun b => (ht b).mp,rfl⟩)
  exact (not_lt.mpr (Nat.find_min' hQ ⟨_,hv,t,ht,hte,rfl⟩)) (lt_of_lt_of_eq hlt hr)

/-! For three rational marks choose the two extremes a, b as zeros.
Their multiplicities make the intermediate mark c a critical point. -/

lemma weighted {a b c : K} (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hc : (m : K) * (c-b) + (n : K) * (c-a) = 0) :
    ∃ f : K[X], 0 < f.natDegree ∧ aeval a f = (0 : K) ∧ aeval b f = (0 : K) ∧
      ∀ w : AlgebraicClosure K, aeval w (derivative f) = 0 →
        w = algebraMap K (AlgebraicClosure K) a ∨ w = algebraMap K (AlgebraicClosure K) b ∨
        w = algebraMap K (AlgebraicClosure K) c := by
  refine ⟨(X - C a)^m * (X - C b)^n,?_,?_,?_,?_⟩
  · rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _))
      (pow_ne_zero _ (X_sub_C_ne_zero _)),natDegree_pow,natDegree_pow,
      natDegree_X_sub_C,natDegree_X_sub_C]
    omega
  · simp [zero_pow hm.ne']
  · simp [zero_pow hn.ne']
  intro w hw
  let ι := algebraMap K (AlgebraicClosure K)
  change w = ι a ∨ w = ι b ∨ w = ι c
  by_cases ha : w = ι a
  · exact .inl ha
  by_cases hb : w = ι b
  · exact .inr (.inl hb)
  right
  right
  have hpow {r : ℕ} (hr : 0 < r) (v : AlgebraicClosure K) :
      v ^ r = v ^ (r-1) * v := by
    conv => lhs; rw [← Nat.sub_add_cancel hr, pow_succ]
  simp only [derivative_mul,derivative_pow,derivative_X_sub_C,mul_one] at hw
  simp only [map_mul,map_add,map_pow,map_sub,aeval_X,aeval_C,map_natCast] at hw
  have he : (w-ι a)^(m-1)*(w-ι b)^(n-1)*((m : AlgebraicClosure K)*(w-ι b)+
      (n : AlgebraicClosure K)*(w-ι a)) = 0 := by
    rw [hpow hm, hpow hn] at hw
    unfold ι
    convert hw using 1
    ring
  have he' := (mul_eq_zero.mp he).resolve_left
    (mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr ha)) (pow_ne_zero _ (sub_ne_zero.mpr hb)))
  have hec := congrArg ι hc
  rw [map_add,map_mul,map_mul,map_natCast,map_natCast,map_sub,map_sub,map_zero] at hec
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show ((m : AlgebraicClosure K) + n) * (w - ι c) = 0 by
    linear_combination he' - hec)).resolve_left
  exact_mod_cast (show m + n ≠ 0 by omega)

lemma weights (x : K) (hx : ∃ q : ℚ, (q : K) = x) :
    ∃ (a b c : K) (m n : ℕ), 0 < m ∧ 0 < n ∧
      (m : K) * (c - b) + (n : K) * (c - a) = 0 ∧
      ∀ z : K, z = 0 ∨ z = 1 ∨ z = x → z = a ∨ z = b ∨ z = c := by
  by_cases he : x = 0 ∨ x = 1
  · refine ⟨0,1,1/2,1,1,by decide,by decide,by norm_num,?_⟩
    intro z hz
    rcases he with rfl | rfl <;> tauto
  obtain ⟨h₀,h₁⟩ := not_or.mp he
  obtain ⟨q,rfl⟩ := hx
  have hd := q.den_pos
  have hdk : (q.den : K) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have he : (q : K) * (q.den : K) = q.num := by
    rw [Rat.cast_def,div_mul_cancel₀ _ hdk]
  have hn : q.num ≠ 0 := by
    intro h
    exact h₀ (by rw [Rat.cast_def,h]; simp)
  have hn' : q.num ≠ (q.den : ℤ) := by
    intro h
    exact h₁ (by rw [Rat.cast_def,h, Int.cast_natCast,div_self hdk])
  by_cases h : q.num < 0
  · refine ⟨q,1,0,(-q.num).toNat,q.den,by omega,hd,?_,?_⟩
    · have hnK : (((-q.num).toNat : ℕ) : K) = -(q.num : K) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega), Int.cast_neg]
      rw [hnK]
      linear_combination -he
    · intro z hz
      tauto
  by_cases h' : q.num < (q.den : ℤ)
  · refine ⟨0,1,q,q.num.toNat,((q.den : ℤ) - q.num).toNat,by omega,by omega,?_,fun _ hz => hz⟩
    rw [← Int.cast_natCast q.num.toNat, Int.toNat_of_nonneg (by omega),
      ← Int.cast_natCast ((q.den : ℤ) - q.num).toNat,
      Int.toNat_of_nonneg (by omega),Int.cast_sub,Int.cast_natCast]
    linear_combination he
  · refine ⟨0,q,1,q.den,(q.num - q.den).toNat,hd,by omega,?_,?_⟩
    · rw [← Int.cast_natCast (q.num - q.den).toNat,
        Int.toNat_of_nonneg (by omega),Int.cast_sub,Int.cast_natCast]
      linear_combination -he
    · intro z hz
      tauto

lemma rational_base (x y : K) (hx : ∃ q : ℚ, (q : K) = x) :
    ∃ (f : K[X]) (t : Finset (AlgebraicClosure K)), 0 < f.natDegree ∧ t.card ≤ 3 ∧
      ∀ a : AlgebraicClosure K, ((∃ b : K, (b = 0 ∨ b = 1 ∨ b = x ∨ b = y) ∧
        algebraMap K (AlgebraicClosure K) b = a) ∨ aeval a (derivative f) = 0) →
        aeval a f ∈ t := by
  classical
  obtain ⟨a,b,c,m,n,hm,hn,hc,hmarks⟩ := weights x hx
  obtain ⟨f,hf,ha,hb,hd⟩ := weighted m n hm hn hc
  let ι := algebraMap K (AlgebraicClosure K)
  let A := aeval (ι c) f
  let B := aeval (ι y) f
  refine ⟨f,{0,A,B},hf,?_,?_⟩
  · have h₁ := Finset.card_insert_le (0 : AlgebraicClosure K) {A,B}
    have h₂ := Finset.card_insert_le A {B}
    have h₃ := Finset.card_singleton B
    omega
  · intro w hw
    have hw' : w = ι a ∨ w = ι b ∨ w = ι c ∨ w = ι y := by
      rcases hw with ⟨z,hz,rfl⟩ | h
      · by_cases hzy : z = y
        · exact .inr (.inr (.inr (congrArg ι hzy)))
        · rcases hmarks z (by tauto) with h | h | h
          · exact .inl (congrArg ι h)
          · exact .inr (.inl (congrArg ι h))
          · exact .inr (.inr (.inl (congrArg ι h)))
      · exact (hd w h).imp_right (fun h => h.imp_right Or.inl)
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rcases hw' with rfl | rfl | rfl | rfl
    · left
      rw [aeval_algebraMap_apply,ha,map_zero]
    · left
      rw [aeval_algebraMap_apply,hb,map_zero]
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)

/-! The quadratic X(X-y)/(1-y) identifies 0 and y and preserves 1.
Its only new critical value comes from y/2. -/

lemma quad_move (x y : K) (hy : y ≠ 1)
    (hc : let r := x * (x-y) / (1-y)
          max r.num.natDegree r.denom.natDegree < max x.num.natDegree x.denom.natDegree) :
    ∃ (f : K[X]) (r s : K), 0 < f.natDegree ∧
      max r.num.natDegree r.denom.natDegree < max x.num.natDegree x.denom.natDegree ∧
      ∀ w : AlgebraicClosure K, ((∃ b : K, (b = 0 ∨ b = 1 ∨ b = x ∨ b = y) ∧
        algebraMap K (AlgebraicClosure K) b = w) ∨ aeval w (derivative f) = 0) →
        ∃ b : K, (b = 0 ∨ b = 1 ∨ b = r ∨ b = s) ∧
          algebraMap K (AlgebraicClosure K) b = aeval w f := by
  let f : K[X] := X * (X - C y) * C (1-y)⁻¹
  have hny : 1 - y ≠ 0 := sub_ne_zero.mpr hy.symm
  refine ⟨f,x*(x-y)/(1-y),aeval (y/2) f,?_,hc,?_⟩
  · unfold f
    rw [natDegree_mul_C (inv_ne_zero hny),natDegree_mul X_ne_zero (X_sub_C_ne_zero _),
      natDegree_X,natDegree_X_sub_C]
    decide
  intro w hw
  rcases hw with ⟨z,hz,rfl⟩ | hd
  · refine ⟨aeval z f,?_,(aeval_algebraMap_apply _ z f).symm⟩
    rcases hz with rfl | rfl | rfl | rfl
    · left
      simp [f]
    · right
      left
      simp [f,hny]
    · right
      right
      left
      simp [f,div_eq_mul_inv]
    · left
      simp [f]
  · let ι := algebraMap K (AlgebraicClosure K)
    have hi : ι (1-y)⁻¹ ≠ 0 := (map_ne_zero_iff _ ι.injective).mpr (inv_ne_zero hny)
    have he : ((w-ι y) + w) * ι (1-y)⁻¹ = 0 := by
      unfold f at hd
      simp only [derivative_mul,derivative_X_sub_C,derivative_X,derivative_C,
        one_mul,mul_one,mul_zero,add_zero] at hd
      rw [map_mul,map_add,map_sub,aeval_X,aeval_C,aeval_C] at hd
      exact hd
    have hw' := (mul_eq_zero.mp he).resolve_right hi
    have hw : w = ι (y/2) := by
      rw [map_div₀,map_ofNat]
      apply (eq_div_iff (by norm_num)).mpr
      linear_combination hw'
    exact ⟨_,.inr (.inr (.inr rfl)),by rw [hw,aeval_algebraMap_apply]⟩

/-! Throughout descent E covers all the other branch values. Postcomposition
can only decrease the size of the image of E. -/

lemma poly_step {x y : K} (hu : finiteMap u) (E : Finset (AlgebraicClosure K))
    (hb : ∀ a, branchValue u (some a) → a ∈ E ∨
      ∃ k : K, (k = 0 ∨ k = 1 ∨ k = x ∨ k = y) ∧ algebraMap K (AlgebraicClosure K) k = a)
    {f : K[X]} (hp : 0 < f.natDegree)
    (P : AlgebraicClosure K → Prop)
    (hf : ∀ b : AlgebraicClosure K, ((∃ k : K,
      (k = 0 ∨ k = 1 ∨ k = x ∨ k = y) ∧ algebraMap K (AlgebraicClosure K) k = b) ∨
      aeval b (derivative f) = 0) → P (aeval b f)) :
    ∃ v : F, finiteMap v ∧ ∃ E' : Finset (AlgebraicClosure K), E'.card ≤ E.card ∧
      ∀ a, branchValue v (some a) → a ∈ E' ∨ P a := by
  classical
  refine ⟨_,fin_comp hu hp,E.image (fun b => aeval b f),Finset.card_image_le,?_⟩
  intro a ha
  obtain ⟨b,rfl,h⟩ := branch_comp u hp ha
  rcases h with h | h
  · rcases hb b h with h | h
    · exact .inl (Finset.mem_image.mpr ⟨b,h,rfl⟩)
    · exact .inr (hf b (.inl h))
  · exact .inr (hf b (.inr h))

lemma frac_step {x y : K} (hu : finiteMap u) (E : Finset (AlgebraicClosure K))
    (hb : ∀ a, branchValue u (some a) → a ∈ E ∨
      ∃ k : K, (k = 0 ∨ k = 1 ∨ k = x ∨ k = y) ∧ algebraMap K (AlgebraicClosure K) k = a)
    {p q : K[X]} (hp : p.Monic) (hq : q ≠ 0) (hd : q.natDegree < p.natDegree)
    (hc : IsCoprime p q) (P : AlgebraicClosure K → Prop)
    (hf : ∀ b : AlgebraicClosure K, aeval b q ≠ 0 →
      ((∃ k : K, (k = 0 ∨ k = 1 ∨ k = x ∨ k = y) ∧ algebraMap K (AlgebraicClosure K) k = b) ∨
      aeval b (derivative p * q - p * derivative q) = 0) → P (aeval b p / aeval b q)) :
    ∃ v : F, finiteMap v ∧ ∃ E' : Finset (AlgebraicClosure K), E'.card ≤ E.card ∧
      ∀ a, branchValue v (some a) → a ∈ E' ∨ P a := by
  classical
  let v := aeval u p / aeval u q
  have hqu := (map_ne_zero_iff _ (transcendental_iff_injective.mp hu.1)).mpr hq
  have he : aeval u p = v * aeval u q := (div_mul_cancel₀ _ hqu).symm
  have hi := coord_fraction hp hd he
  refine ⟨v,fin_int hu hi,E.image (fun b => aeval b p / aeval b q),Finset.card_image_le,?_⟩
  intro a ha
  obtain ⟨b,hq',rfl,h⟩ := fraction_branch he hi hc ha
  rcases h with h | h
  · rcases hb b h with h | h
    · exact .inl (Finset.mem_image.mpr ⟨b,h,rfl⟩)
    · exact .inr (hf b hq' (.inl h))
  · exact .inr (hf b hq' (.inr h))

/-! Perform one degree drop, then iterate it until contraction applies. -/

lemma degree_step (h₂ : H2) (x y : K)
    (hx : 1 < max x.num.natDegree x.denom.natDegree)
    (hu : finiteMap u) (E : Finset (AlgebraicClosure K))
    (hb : ∀ a, branchValue u (some a) → a ∈ E ∨
      ∃ k : K, (k = 0 ∨ k = 1 ∨ k = x ∨ k = y) ∧ algebraMap K (AlgebraicClosure K) k = a) :
    ∃ (r s : K) (v : F) (T : Finset (AlgebraicClosure K)),
      max r.num.natDegree r.denom.natDegree < max x.num.natDegree x.denom.natDegree ∧
      finiteMap v ∧ T.card ≤ E.card ∧ ∀ a, branchValue v (some a) → a ∈ T ∨
        ∃ k : K, (k = 0 ∨ k = 1 ∨ k = r ∨ k = s) ∧ algebraMap K (AlgebraicClosure K) k = a := by
  by_cases hxy : max x.num.natDegree x.denom.natDegree ≤ max y.num.natDegree y.denom.natDegree
  · by_cases hquad : (y ≠ 1 → let r := x * (x-y) / (1-y); max x.num.natDegree x.denom.natDegree ≤ max r.num.natDegree r.denom.natDegree)
    · obtain ⟨p,q,r,s,hp,hq,hd,hc,hr,hm⟩ := h₂ x y hx hxy hquad
      obtain ⟨v,hv,T,ht,h⟩ := frac_step hu E hb hp hq hd hc (fun a =>
        ∃ k : K, (k = 0 ∨ k = 1 ∨ k = r ∨ k = s) ∧ algebraMap K (AlgebraicClosure K) k = a) hm
      exact ⟨r,s,v,T,hr,hv,ht,h⟩
    · have h' := Classical.not_imp.mp hquad
      obtain ⟨f,r,s,hf,hr,hm⟩ := quad_move x y h'.1 (lt_of_not_ge h'.2)
      obtain ⟨v,hv,T,ht,h⟩ := poly_step hu E hb hf (fun a =>
        ∃ k : K, (k = 0 ∨ k = 1 ∨ k = r ∨ k = s) ∧ algebraMap K (AlgebraicClosure K) k = a) hm
      exact ⟨r,s,v,T,hr,hv,ht,h⟩
  · refine ⟨y,x,u,E,lt_of_not_ge hxy,hu,le_rfl,?_⟩
    intro a ha
    rcases hb a ha with h | ⟨k,hk,h⟩
    · exact .inl h
    · exact .inr ⟨k,by tauto,h⟩

lemma normalized (h₁ : H1) (h₂ : H2) (x y : K) (hu : finiteMap u)
    (E : Finset (AlgebraicClosure K))
    (hb : ∀ a, branchValue u (some a) → a ∈ E ∨
      ∃ k : K, (k = 0 ∨ k = 1 ∨ k = x ∨ k = y) ∧ algebraMap K (AlgebraicClosure K) k = a) :
    ∃ v : F, finiteMap v ∧ ∃ t : Finset (AlgebraicClosure K), t.card ≤ E.card + 3 ∧
      ∀ a, branchValue v (some a) → a ∈ t := by
  classical
  generalize he : max x.num.natDegree x.denom.natDegree = n
  induction n using Nat.strong_induction_on generalizing x y u E with
  | h n ih =>
    by_cases h : max x.num.natDegree x.denom.natDegree ≤ 1
    · obtain ⟨T,hT,v,hv,E',hE',h'⟩ :
        ∃ T : Finset (AlgebraicClosure K), T.card ≤ 3 ∧
          ∃ v : F, finiteMap v ∧ ∃ E' : Finset (AlgebraicClosure K), E'.card ≤ E.card ∧
            ∀ a, branchValue v (some a) → a ∈ E' ∨ a ∈ T := by
        by_cases hq : ∃ c : ℚ, (c : K) = x
        · obtain ⟨f,T,hf,hT,hft⟩ := rational_base x y hq
          exact ⟨T,hT,poly_step hu E hb hf (· ∈ T) hft⟩
        · obtain ⟨p,q,T,hp,hq',hd,hc,hT,hf⟩ := h₁ x y h hq
          exact ⟨T,hT,frac_step hu E hb hp hq' hd hc (· ∈ T) hf⟩
      exact ⟨v,hv,E' ∪ T,(Finset.card_union_le _ _).trans (Nat.add_le_add hE' hT),
        fun a ha => Finset.mem_union.mpr (h' a ha)⟩
    · obtain ⟨r,s,v,T,hr,hv,ht,h'⟩ := degree_step h₂ x y (lt_of_not_ge h) hu E hb
      obtain ⟨w,hw,t,ht',h''⟩ := ih _ (hr.trans_eq he) r s hv T h' rfl
      exact ⟨w,hw,t,ht'.trans (Nat.add_le_add_right ht 3),h''⟩

/-! Apply a contraction to four of the marks of a minimal coordinate.
Each of the remaining marks contributes at most one value. Reserve one
place for infinity independently of the behavior of the reciprocal chart. -/

lemma compress (h₁ : H1) (h₂ : H2) (u : F) (hu : finiteMap u)
    (s : Finset (AlgebraicClosure K)) (hs : ∀ a, branchValue u (some a) ↔ a ∈ s)
    (hr : ∀ a ∈ s, a ∈ Set.range (algebraMap K (AlgebraicClosure K)))
    (hmin : ∀ v : F, finiteMap v → ∀ t : Finset (AlgebraicClosure K),
        (∀ a, branchValue v (some a) → a ∈ t) → s.card ≤ t.card) :
    s.card ≤ 3 := by
  classical
  by_contra! hn
  let ι := algebraMap K (AlgebraicClosure K)
  let S := s.preimage ι ι.injective.injOn
  have hS : S.card = s.card := by
    unfold S
    rw [Finset.card_preimage,Finset.filter_true_of_mem hr]
  obtain ⟨A,hA,hc⟩ := Finset.exists_subset_card_eq (show 4 ≤ S.card by omega)
  obtain ⟨a,b,c,d,hab,_,_,_,_,_,rfl⟩ := Finset.card_eq_four.mp hc
  let g : K[X] := (X - C a) * C (b-a)⁻¹
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hg : g.natDegree = 1 := by
    unfold g
    rw [natDegree_mul_C (inv_ne_zero hne),natDegree_X_sub_C]
  have hgd (w : AlgebraicClosure K) : aeval w (derivative g) ≠ 0 := by
    simp [g,derivative_mul]
    rw [← map_sub]
    exact (map_ne_zero_iff _ (algebraMap K (AlgebraicClosure K)).injective).mpr hne
  let A : Finset K := {a,b,c,d}
  let E := (S \ A).image fun k => aeval (ι k) g
  have hsup (w) (hw : branchValue (aeval u g) (some w)) :
      w ∈ E ∨ ∃ k : K, (k = 0 ∨ k = 1 ∨ k = aeval c g ∨ k = aeval d g) ∧ ι k = w := by
    obtain ⟨z,rfl,hz⟩ := branch_comp u (show 0 < g.natDegree by omega) hw
    have hbs := (hs z).mp (hz.resolve_right (hgd z))
    obtain ⟨k,rfl⟩ := hr z hbs
    by_cases hka : k ∈ A
    · right
      refine ⟨aeval k g,?_,(aeval_algebraMap_apply _ k g).symm⟩
      simp only [A,Finset.mem_insert,Finset.mem_singleton] at hka
      rcases hka with rfl | rfl | rfl | rfl
      · left
        simp [g]
      · right
        left
        simp [g,hne]
      · exact .inr (.inr (.inl rfl))
      · exact .inr (.inr (.inr rfl))
    · exact .inl (Finset.mem_image.mpr
        ⟨k,Finset.mem_sdiff.mpr ⟨Finset.mem_preimage.mpr hbs,hka⟩,rfl⟩)
  obtain ⟨v,hv,t,ht,hvt⟩ := normalized h₁ h₂ (aeval c g) (aeval d g)
    (fin_comp hu (show 0 < g.natDegree by omega)) E hsup
  have hbound := hmin v hv t hvt
  have h₃ : (S \ A).card + A.card = S.card := Finset.card_sdiff_add_card_eq_card hA
  have h₄ : E.card ≤ (S \ A).card := Finset.card_image_le
  change A.card = 4 at hc
  omega

lemma finish (h₁ : H1) (h₂ : H2) :
    ∀ (E : Type*) [Field E] [Algebra K E],
    fullConstantField E → (∃ t : E, finiteMap t) →
    ∃ v : E, finiteMap v ∧ ∃ points : Finset (Option (AlgebraicClosure K)),
      points.card ≤ 4 ∧ ∀ a, branchValue v a → a ∈ points := by
  classical
  rintro E _ _ _ ⟨w,hw⟩
  obtain ⟨v,hv,s,hs,hr,hmin⟩ := best_card (F := E) ⟨w,hw,finite_support hw⟩
  have hc := compress h₁ h₂ v hv s hs hr hmin
  refine ⟨v,hv,insert none (s.image some),?_,?_⟩
  · exact (Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right (Finset.card_image_le.trans hc) 1)
  · rintro (_ | a) ha
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a,(hs a).mp ha,rfl⟩)

theorem main : H1 → H2 → type_of% @OMA.S_mo_382555.main := by
  exact finish

end OMA.R_mo_382555_R2
