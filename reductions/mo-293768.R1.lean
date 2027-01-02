import OMAStatements.S_mo_293768
import Mathlib

-- Reduction mo-293768.R1 of Some rational functions on genus two curves
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_293768_R1

open OMA.S_mo_293768 Manifold Set Filter Polynomial
open scoped ContDiff Manifold Topology

universe u v

/-!
On a quintic model y² = h(x), the quadratic equation A t² + B t + D = 0
represents t = (-B + y G) / (2 A) when its discriminant is h G².

H1 is the hyperelliptic model and graph realization. The degree bound
comes from projection to t after removing common factors. The local
equation uses the finite coordinate t-v or the coordinate 1/t at infinity.
It is required only at smooth graph points with nonzero derivative in
that coordinate. There is no assumption on the local multiplicity.

H2 is the regular fibre theorem and the upper bound from Riemann-Hurwitz.
H3 is finite polynomial interpolation for arbitrary squarefree quintics.
The six finite contacts may have coincident values or coincident abscissas.
It is enough that the pairs are distinct. The nonzero derivative conditions
are sufficient conditions for the construction.
-/

def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [SecondCountableTopology M] [ChartedSpace ℂ M]
    [IsManifold CModel ω M], Module.rank ℚ (rationalFirstHomology M) = 4 →
  ∃ h : ℂ[X], h.Monic ∧ h.natDegree = 5 ∧ Squarefree h ∧
  ∀ (n : ℕ) (A B D G : ℂ[X]), A ≠ 0 → A.natDegree ≤ n → B.natDegree ≤ n → D.natDegree ≤ n →
    G ≠ 0 → B^2 - 4*A*D = h*G^2 →
  ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y) (_ : CompactSpace Y)
    (_ : ConnectedSpace Y) (_ : SecondCountableTopology Y) (_ : ChartedSpace ℂ Y)
    (_ : IsManifold CModel ω Y) (f : M → Y) (e : Option ℂ → Y) (π : M → ℂ),
    Module.rank ℚ (rationalFirstHomology Y) = 0 ∧ ContMDiff CModel CModel ω f ∧
    Function.Injective e ∧ (∀ y, {z | f z = y}.ncard ≤ n) ∧
    ∀ (t : Option ℂ) (a : ℂ),
    let P := t.elim A (fun v => D + C v * B + C (v^2) * A)
    let Q := t.elim B (fun v => B + C (2*v) * A)
    let R := t.elim D (fun _ => A)
    P.eval a = 0 → Q.eval a ≠ 0 →
    ∃ z, π z = a ∧ f z = e t ∧
    let c := chartAt ℂ z
    let d := chartAt ℂ (f z)
    let w := fun b => d (f (c.symm b)) - d (f z)
    ∃ x : ℂ → ℂ, AnalyticAt ℂ x (c z) ∧ x (c z) = a ∧
      AnalyticAt ℂ w (c z) ∧ w (c z) = 0 ∧
      ∀ᶠ b in 𝓝 (c z), P.eval (x b) + w b * (Q.eval (x b) + w b * R.eval (x b)) = 0

def H2 : Prop :=
  ∀ (M Y : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [SecondCountableTopology M] [ChartedSpace ℂ M]
    [IsManifold CModel ω M] [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ConnectedSpace Y] [SecondCountableTopology Y] [ChartedSpace ℂ Y]
    [IsManifold CModel ω Y] (f : M → Y),
    Module.rank ℚ (rationalFirstHomology M) = 4 →
    Module.rank ℚ (rationalFirstHomology Y) = 0 → ContMDiff CModel CModel ω f →
    (∃ p q, f p ≠ f q) →
    ∃ (y : Y) (d : ℕ) (r : M → ℕ), HasCardinality {z | f z = y} d ∧
      (∀ z, f z = y → ramificationIndex f z = 1) ∧
      (∀ z, ramificationIndex f z = ↑(r z + 1)) ∧
      ∀ S : Finset M, ∑ z ∈ S, r z ≤ 2 * d + 2

def H3 : Prop :=
  ∀ h : ℂ[X], h.Monic → h.natDegree = 5 → Squarefree h →
    ∃ (A B D G : ℂ[X]) (p : Fin 5 → ℂ) (q v : Fin 6 → ℂ),
    A ≠ 0 ∧ A.natDegree ≤ 16 ∧ B.natDegree ≤ 16 ∧
    D.natDegree ≤ 16 ∧ G ≠ 0 ∧ B^2 - 4*A*D = h*G^2 ∧
    Function.Injective p ∧ Function.Injective (fun j => (q j, v j)) ∧
    (∀ i, (X - C (p i))^3 ∣ A ∧ B.eval (p i) ≠ 0) ∧
    (∀ j, (X - C (q j))^5 ∣ D + C (v j) * B + C (v j ^ 2) * A ∧
      (B + C (2*v j) * A).eval (q j) ≠ 0)

lemma eval_an {x : ℂ → ℂ} {a : ℂ} (hx : AnalyticAt ℂ x a) (P : ℂ[X]) :
    AnalyticAt ℂ (fun b => P.eval (x b)) a := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval_add]
    exact hp.add hq
  | monomial n c =>
    simp only [eval_monomial]
    exact analyticAt_const.mul (hx.pow n)

-- In the implicit equation the factor Q(x)+w R(x) is a unit.
-- This only needs a lower bound on the order of x-x(a).
lemma local_ram_bound {a : ℂ} {w x : ℂ → ℂ} {n : ℕ} {P Q R : ℂ[X]}
    (hx : AnalyticAt ℂ x a) (hw : AnalyticAt ℂ w a) (hw0 : w a = 0)
    (hQ : Q.eval (x a) ≠ 0) (hP : (X - C (x a))^n ∣ P)
    (he : ∀ᶠ b in 𝓝 a, P.eval (x b) + w b * (Q.eval (x b) + w b * R.eval (x b)) = 0) :
    (n : ℕ∞) ≤ analyticOrderAt w a := by
  obtain ⟨T, rfl⟩ := hP
  let u := fun b => x b - x a
  let s := fun b => Q.eval (x b) + w b * R.eval (x b)
  have hu : AnalyticAt ℂ u a := hx.sub analyticAt_const
  have hu0 : u a = 0 := sub_self _
  have hs : AnalyticAt ℂ s a := (eval_an hx Q).add (hw.mul (eval_an hx R))
  have hs0 : s a ≠ 0 := by simpa [s, hw0] using hQ
  have ha : (fun z => w z * s z) =ᶠ[𝓝 a] (u ^ n * -(fun z => T.eval (x z))) := by
    filter_upwards [he] with z hz
    simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C] at hz
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.neg_apply, mul_neg]
    exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hz)
  have heq := analyticOrderAt_congr ha
  change analyticOrderAt (w * s) a = _ at heq
  rw [analyticOrderAt_mul hw hs, analyticOrderAt_eq_zero.mpr (.inr hs0), add_zero,
    analyticOrderAt_mul (hu.pow n) (eval_an hx T).neg, analyticOrderAt_pow hu,
    nsmul_eq_mul] at heq
  have hu1 : 1 ≤ analyticOrderAt u a := by
    exact Order.one_le_iff_pos.mpr (pos_of_ne_zero (by simp [analyticOrderAt_eq_zero, hu, hu0]))
  rw [heq]
  exact le_add_right (by simpa using mul_le_mul_right hu1 (n : ℕ∞))

-- Equality in the total defect bound forces every local inequality
-- to be sharp and every unlisted point to have zero defect.
lemma exhaust_defect {M : Type u} {r : M → ℕ} {d : ℕ}
    (hd : d ≤ 16) (hr : ∀ S : Finset M, ∑ z ∈ S, r z ≤ 2 * d + 2)
    (p : Fin 5 → M) (q : Fin 6 → M)
    (hp : Function.Injective p) (hq : Function.Injective q)
    (hpq : ∀ i j, p i ≠ q j)
    (h3 : ∀ i, 2 ≤ r (p i)) (h5 : ∀ j, 4 ≤ r (q j)) :
    d = 16 ∧ {z | r z = 2} = Set.range p ∧ {z | r z = 4} = Set.range q := by
  classical
  let S := Finset.univ.image p
  let T := Finset.univ.image q
  have hS : ∀ z, z ∈ S ↔ z ∈ Set.range p := by simp [S]
  have hT : ∀ z, z ∈ T ↔ z ∈ Set.range q := by simp [T]
  have hdis : Disjoint S T := by
    refine Finset.disjoint_left.mpr fun z hz hz' => ?_
    obtain ⟨i, rfl⟩ := (hS z).mp hz
    obtain ⟨j, hj⟩ := (hT _).mp hz'
    exact hpq i j hj.symm
  have hsl : ∀ z ∈ S, 2 ≤ r z := by
    intro z hz
    obtain ⟨i, rfl⟩ := (hS z).mp hz
    exact h3 i
  have htl : ∀ z ∈ T, 4 ≤ r z := by
    intro z hz
    obtain ⟨j, rfl⟩ := (hT z).mp hz
    exact h5 j
  have cs : ∑ _z ∈ S, (2 : ℕ) = 10 := by simp [S, Finset.card_image_of_injective _ hp]
  have ct : ∑ _z ∈ T, (4 : ℕ) = 24 := by simp [T, Finset.card_image_of_injective _ hq]
  have sl := Finset.sum_le_sum hsl
  have tl := Finset.sum_le_sum htl
  have hub := hr (S ∪ T)
  rw [Finset.sum_union hdis] at hub
  have es := (Finset.sum_eq_sum_iff_of_le hsl).mp (by omega)
  have et := (Finset.sum_eq_sum_iff_of_le htl).mp (by omega)
  have hout : ∀ z, z ∉ S → z ∉ T → r z = 0 := by
    intro z hz ht
    have hu := hr (insert z (S ∪ T))
    rw [Finset.sum_insert (by simp [hz, ht]), Finset.sum_union hdis] at hu
    omega
  refine ⟨by omega, ?_, ?_⟩
  · ext z
    rw [Set.mem_ofPred_eq, ← hS]
    refine ⟨fun hz => ?_, fun hz => (es z hz).symm⟩
    by_contra h
    by_cases h' : z ∈ T
    · have := et z h'
      omega
    · have := hout z h h'
      omega
  · ext z
    rw [Set.mem_ofPred_eq, ← hT]
    refine ⟨fun hz => ?_, fun hz => (et z hz).symm⟩
    by_contra h
    by_cases h' : z ∈ S
    · have := es z h'
      omega
    · have := hout z h' h
      omega

lemma lift_contact {M Y : Type u} [TopologicalSpace M] [ChartedSpace ℂ M]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] {f : M → Y} {π : M → ℂ} {y : Y}
    {P Q R : ℂ[X]} {a : ℂ} {n : ℕ} (hn : n ≠ 0)
    (hP : (X - C a)^n ∣ P) (hQ : Q.eval a ≠ 0)
    (h : P.eval a = 0 → Q.eval a ≠ 0 →
    ∃ z, π z = a ∧ f z = y ∧
    let c := chartAt ℂ z
    let d := chartAt ℂ (f z)
    let w := fun b => d (f (c.symm b)) - d (f z)
    ∃ x : ℂ → ℂ, AnalyticAt ℂ x (c z) ∧ x (c z) = a ∧
      AnalyticAt ℂ w (c z) ∧ w (c z) = 0 ∧
      ∀ᶠ b in 𝓝 (c z), P.eval (x b) + w b * (Q.eval (x b) + w b * R.eval (x b)) = 0) :
    ∃ z, π z = a ∧ f z = y ∧ (n : ℕ∞) ≤ ramificationIndex f z := by
  have hPa : P.eval a = 0 := by
    obtain ⟨W, he⟩ := hP
    simp [he, hn]
  obtain ⟨z, hz, hf, x, hx, ha, hw, hw0, he⟩ := h hPa hQ
  refine ⟨z, hz, hf, local_ram_bound hx hw hw0 ?_ ?_ he⟩
  · rwa [ha]
  · rwa [ha]

lemma small_case (h₁ : H1) (h₂ : H2) (h₃ : H3)
    (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [SecondCountableTopology M] [ChartedSpace ℂ M] [IsManifold CModel ω M]
    (hM : Module.rank ℚ (rationalFirstHomology M) = 4) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y) (_ : CompactSpace Y)
        (_ : ConnectedSpace Y) (_ : SecondCountableTopology Y)
        (_ : ChartedSpace ℂ Y) (_ : IsManifold CModel ω Y) (f : M → Y),
        Module.rank ℚ (rationalFirstHomology Y) = 0 ∧
        ContMDiff CModel CModel ω f ∧
        (∃ y : Y, HasCardinality {x : M | f x = y} 16 ∧
          ∀ x : M, f x = y → ramificationIndex f x = 1) ∧
        HasCardinality {x : M | ramificationIndex f x = 3} 5 ∧
        HasCardinality {x : M | ramificationIndex f x = 5} 6 ∧
        ∃ y : Y, ∀ x : M, ramificationIndex f x = 3 → f x = y := by
  obtain ⟨h, hm, hd, hs, realize⟩ := h₁ M hM
  obtain ⟨A, B, D, G, p, q, v, hA, hn, hB, hD, hG, heq, hp, hq, h3, h5⟩ := h₃ h hm hd hs
  obtain ⟨Y, tY, sY, kY, cY, bY, aY, mY, f, e, π, hY, hf, he, bound, graph⟩ :=
    realize 16 A B D G hA hn hB hD hG heq
  have poles : ∀ i, ∃ z, π z = p i ∧ f z = e none ∧ (↑(3 : ℕ) : ℕ∞) ≤ ramificationIndex f z :=
    fun i => lift_contact (by decide) (h3 i).1 (h3 i).2 (graph none (p i))
  have fins : ∀ j, ∃ z, π z = q j ∧ f z = e (some (v j)) ∧
      (↑(5 : ℕ) : ℕ∞) ≤ ramificationIndex f z :=
    fun j => lift_contact (by decide) (h5 j).1 (h5 j).2 (graph (some (v j)) (q j))
  choose P hP fp rp using poles
  choose Q hQ fq rq using fins
  have hpi : Function.Injective P := fun i j hij =>
    hp (by rw [← hP, ← hP, hij])
  have hqi : Function.Injective Q := by
    intro i j hij
    apply hq
    apply Prod.ext
    · change q i = q j
      rw [← hQ, ← hQ, hij]
    · have hj : e (some (v i)) = e (some (v j)) := by rw [← fq, ← fq, hij]
      exact Option.some.inj (he hj)
  have hv : ∀ i j, f (P i) ≠ f (Q j) := by
    intro i j
    rw [fp, fq]
    exact he.ne (by simp)
  obtain ⟨y, d, r, hc, hreg, hr, hsum⟩ :=
    h₂ M Y f hM hY hf ⟨P 0, Q 0, hv 0 0⟩
  have hdp : d ≤ 16 := hc.2 ▸ bound y
  have p2 : ∀ i, 2 ≤ r (P i) := by
    intro i
    have hh := rp i
    rw [hr, ENat.natCast_le_natCast] at hh
    omega
  have q4 : ∀ j, 4 ≤ r (Q j) := by
    intro j
    have hh := rq j
    rw [hr, ENat.natCast_le_natCast] at hh
    omega
  obtain ⟨rfl, e2, e4⟩ := exhaust_defect hdp hsum P Q hpi hqi
    (fun i j eq => hv i j (congrArg f eq)) p2 q4
  have ep : {z | ramificationIndex f z = 3} = Set.range P := by
    rw [← e2]
    ext z
    simp only [Set.mem_ofPred_eq, hr]
    change (↑(r z + 1) : ℕ∞) = ↑(3 : ℕ) ↔ _
    rw [ENat.natCast_inj]
    omega
  have eq : {z | ramificationIndex f z = 5} = Set.range Q := by
    rw [← e4]
    ext z
    simp only [Set.mem_ofPred_eq, hr]
    change (↑(r z + 1) : ℕ∞) = ↑(5 : ℕ) ↔ _
    rw [ENat.natCast_inj]
    omega
  refine ⟨Y, tY, sY, kY, cY, bY, aY, mY, f, hY, hf, ⟨y, hc, hreg⟩, ?_, ?_, e none, ?_⟩
  · rw [ep]
    exact ⟨Set.finite_range _, by simp [Set.ncard_range_of_injective hpi]⟩
  · rw [eq]
    exact ⟨Set.finite_range _, by simp [Set.ncard_range_of_injective hqi]⟩
  · intro z hz
    have hz' : z ∈ Set.range P := ep ▸ (show z ∈ {w | ramificationIndex f w = 3} from hz)
    obtain ⟨i, rfl⟩ := hz'
    exact fp i


/-!
A second countable Hausdorff space has a small model. To work with
ordinary small surfaces in the hypotheses, we first compare homology
across universes. The chains on each side have a basis of singular
simplices. Postcomposition with the homeomorphism respects face maps,
and the exact lift functor preserves homology of the resulting complex.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicTopology TopologicalSpace
open scoped Simplicial

lemma chain_basis (X : SSet.{u}) (n : ℕ) :
    let R := ModuleCat.of ℚ (ULift.{u} ℚ)
    ∃ b : ↑((X.chainComplex R).X n) ≃ₗ[ℚ] (X _⦋n⦌ →₀ ℚ),
      ∀ (x : X _⦋n⦌) (r : ℚ),
        b ((X.ιChainComplex (R := R) x) (ULift.up r)) = Finsupp.single x r := by
  intro R
  let V := (X.chainComplex R).X n
  let W := ModuleCat.of ℚ (X _⦋n⦌ →₀ ℚ)
  let ι : X _⦋n⦌ → (R ⟶ V) := fun x => X.ιChainComplex x
  let j : X _⦋n⦌ → (R ⟶ W) := fun x =>
    ModuleCat.ofHom ((Finsupp.lsingle x) ∘ₗ (ULift.moduleEquiv (R := ℚ)).toLinearMap)
  let b : V ⟶ W := Sigma.desc j
  have h : ∀ x, ι x ≫ b = j x := fun x => Sigma.ι_desc j x
  have hb (x : X _⦋n⦌) (r : ℚ) : b.hom ((ι x).hom (ULift.up r)) = Finsupp.single x r := by
    change (ι x ≫ b).hom (ULift.up r) = _
    rw [h]
    rfl
  let a : W ⟶ V := ModuleCat.ofHom (Finsupp.linearCombination ℚ
    (fun x => (ι x).hom (ULift.up 1)))
  have ha (x : X _⦋n⦌) (r : ℚ) : a.hom (Finsupp.single x r) = (ι x).hom (ULift.up r) := by
    have hu : r • (ULift.up 1 : ULift.{u} ℚ) = ULift.up r := by
      change ULift.up (r * 1) = (ULift.up r : ULift.{u} ℚ)
      rw [mul_one]
    exact (Finsupp.linearCombination_single ℚ
      (v := fun t => (ι t).hom (ULift.up 1)) r x).trans
      ((map_smul (ι x).hom r (ULift.up 1)).symm.trans (congrArg (ι x).hom hu))
  have hba : b ≫ a = 𝟙 V := by
    apply SSet.chainComplex_hom_ext
    intro x
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨r⟩
    change a.hom (b.hom ((ι x).hom (ULift.up r))) = (ι x).hom (ULift.up r)
    rw [hb, ha]
  have hab : a ≫ b = 𝟙 W := by
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext
    intro x r
    change b.hom (a.hom (Finsupp.single x r)) = Finsupp.single x r
    rw [ha, hb]
  let e : V ≅ W := ⟨b, a, hba, hab⟩
  exact ⟨e.toLinearEquiv, hb⟩

lemma simplex_eqv {X : TopCat.{u}} {Y : TopCat.{0}} (e : X ≃ₜ Y) :
    let A := TopCat.toSSet.obj X
    let B := TopCat.toSSet.obj Y
    ∃ s : ∀ n : ℕ, A _⦋n⦌ ≃ B _⦋n⦌,
      ∀ (n : ℕ) (i : Fin (n+2)) (x : A _⦋n+1⦌), s n (A.δ i x) = B.δ i (s (n+1) x) := by
  intro A B
  let s (n : ℕ) := (X.toSSetObjEquiv (Opposite.op ⦋n⦌)).trans
    (((Homeomorph.refl _).continuousMapCongr e).trans (Y.toSSetObjEquiv (Opposite.op ⦋n⦌)).symm)
  refine ⟨s, ?_⟩
  intro n i x
  obtain ⟨g,rfl⟩ := (X.toSSetObjEquiv (Opposite.op ⦋n+1⦌)).symm.surjective x
  simp only [s, A, B, Equiv.trans_apply, SimplicialObject.δ,
    TopCat.toSSetObjEquiv_symm_naturality, Equiv.apply_symm_apply]
  rfl

set_option maxHeartbeats 800000 in
lemma chain_iso (A : SSet.{u}) (B : SSet.{0}) (s : ∀ n : ℕ, A _⦋n⦌ ≃ B _⦋n⦌)
    (hs : ∀ (n : ℕ) (i : Fin (n+2)) (x : A _⦋n+1⦌), s n (A.δ i x) = B.δ i (s (n+1) x)) :
    let R := ModuleCat.of ℚ (ULift.{u} ℚ)
    let S := ModuleCat.of ℚ (ULift.{0} ℚ)
    let F := ModuleCat.uliftFunctor.{u,0} ℚ
    Nonempty (((A.chainComplex R).homology 1) ≅ F.obj ((B.chainComplex S).homology 1)) := by
  intro R S F
  let K := A.chainComplex R
  let L := B.chainComplex S
  let e : R ≅ F.obj S := ((ULift.moduleEquiv (R := ℚ)).trans
    ((ULift.moduleEquiv (R := ℚ)).symm.trans (ULift.moduleEquiv (R := ℚ)).symm)).toModuleIso
  have he (n : ℕ) : ∃ f : K.X n ≅ F.obj (L.X n),
      ∀ x : A _⦋n⦌, A.ιChainComplex x ≫ f.hom = e.hom ≫ F.map (B.ιChainComplex (s n x)) := by
    obtain ⟨b, hb⟩ := chain_basis A n
    obtain ⟨c, hc⟩ := chain_basis B n
    let f : ↑(K.X n) ≃ₗ[ℚ] ULift.{u} ↑(L.X n) := b.trans
      ((Finsupp.domLCongr (s n)).trans (c.symm.trans ULift.moduleEquiv.symm))
    refine ⟨f.toModuleIso, ?_⟩
    intro x
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨r⟩
    change ULift.up (c.symm (Finsupp.domLCongr (R := ℚ) (s n)
      (b ((A.ιChainComplex (R := R) x) (ULift.up r))))) =
        (ULift.up ((B.ιChainComplex (R := S) (s n x)) (ULift.up r)) : ULift.{u} ↑(L.X n))
    rw [hb, Finsupp.domLCongr_single, ← hc, c.symm_apply_apply]
  choose f hf using he
  have comm (n : ℕ) : (f (n+1)).hom ≫ F.map (L.d (n+1) n) = K.d (n+1) n ≫ (f n).hom := by
    apply SSet.chainComplex_hom_ext
    intro x
    rw [← Category.assoc, hf, Category.assoc, ← F.map_comp]
    dsimp only [K, L]
    rw [B.ιChainComplex_d, A.ιChainComplex_d_assoc, F.map_sum,
      Preadditive.comp_sum, Preadditive.sum_comp]
    apply Finset.sum_congr rfl
    intro i _
    rw [F.map_zsmul, Preadditive.comp_zsmul, Preadditive.zsmul_comp, hf, hs]
  let iso : K.sc' 2 1 0 ≅ (L.sc' 2 1 0).map F :=
    ShortComplex.isoMk (f 2) (f 1) (f 0) (comm 1) (comm 0)
  exact ⟨K.homologyIsoSc' 2 1 0 (by simp) (by simp) ≪≫
    (ShortComplex.homologyFunctor _).mapIso iso ≪≫ (L.sc' 2 1 0).mapHomologyIso F ≪≫
    F.mapIso (L.homologyIsoSc' 2 1 0 (by simp) (by simp)).symm⟩

set_option maxHeartbeats 800000 in
lemma rank_transfer {X : Type u} {Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (k : ℕ) :
    Module.rank ℚ (rationalFirstHomology X) = k ↔ Module.rank ℚ (rationalFirstHomology Y) = k := by
  obtain ⟨s,hs⟩ := simplex_eqv (X := TopCat.of X) (Y := TopCat.of Y) e
  obtain ⟨I⟩ := chain_iso (TopCat.toSSet.obj (TopCat.of X)) (TopCat.toSSet.obj (TopCat.of Y)) s hs
  let I' : rationalFirstHomology X ≅ (ModuleCat.uliftFunctor.{u,0} ℚ).obj (rationalFirstHomology Y) := I
  let E : ↑(rationalFirstHomology X) ≃ₗ[ℚ] ↑(rationalFirstHomology Y) :=
    I'.toLinearEquiv.trans (ULift.moduleEquiv (R := ℚ) (M := ↑(rationalFirstHomology Y)))
  have h := E.lift_rank_eq
  rw [Cardinal.lift_uzero] at h
  rw [h, ← Cardinal.lift_natCast.{u,0} k, Cardinal.lift_inj]

lemma small_surface (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] :
    ∃ (S : Type) (_ : TopologicalSpace S), Nonempty (M ≃ₜ S) := by
  classical
  obtain ⟨b,hb,_,ht⟩ := exists_countable_basis M
  have : Countable b := hb.to_subtype
  let f : M → Set b := fun x => {s | x ∈ s.val}
  have hf : Function.Injective f := by
    intro x y he
    by_contra hne
    obtain ⟨s,hs,hx,hy⟩ := ht.exists_subset_of_mem_open
      (show x ∈ ({y}ᶜ : Set M) from hne) isClosed_singleton.isOpen_compl
    have hh : (⟨s,hs⟩ : b) ∈ f y := he ▸ (show (⟨s,hs⟩ : b) ∈ f x from hx)
    exact hy hh rfl
  have : Small.{0} M := small_of_injective hf
  let g := (equivShrink.{0} M).symm
  exact ⟨Shrink.{0} M, TopologicalSpace.induced g inferInstance, ⟨g.homeomorph.symm⟩⟩

lemma conn_transfer {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
    [ConnectedSpace M] (e : M ≃ₜ N) : ConnectedSpace N := by
  have := e.surjective.denseRange.preconnectedSpace e.continuous
  exact ⟨e.symm.surjective.nonempty⟩

lemma transport_atlas {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace ℂ M] [IsManifold CModel ω M] (e : M ≃ₜ N) :
    ∃ (_ : ChartedSpace ℂ N) (_ : IsManifold CModel ω N),
      ∀ x, chartAt ℂ (e x) = e.symm.transOpenPartialHomeomorph (chartAt ℂ x) := by
  let c : N → OpenPartialHomeomorph N ℂ := fun y =>
    e.symm.transOpenPartialHomeomorph (chartAt ℂ (e.symm y))
  let t : ChartedSpace ℂ N := ⟨Set.range c, c, fun y => mem_chart_source ℂ (e.symm y),
    fun y => Set.mem_range_self y⟩
  have gr : HasGroupoid N (contDiffGroupoid ω CModel) := by
    constructor
    rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    have h := HasGroupoid.compatible (G := contDiffGroupoid ω CModel)
      (chart_mem_atlas ℂ (e.symm a)) (chart_mem_atlas ℂ (e.symm b))
    apply (contDiffGroupoid ω CModel).mem_of_eqOnSource h
    constructor
    · ext z
      change (z ∈ (chartAt ℂ (e.symm a)).target ∧
        e.symm (e ((chartAt ℂ (e.symm a)).symm z)) ∈ (chartAt ℂ (e.symm b)).source) ↔ _
      rw [e.symm_apply_apply]
      rfl
    · intro z _
      change chartAt ℂ (e.symm b) (e.symm (e _)) = _
      rw [e.symm_apply_apply]
      rfl
  refine ⟨t, IsManifold.mk' _ _ _, ?_⟩
  intro x
  change c (e x) = _
  simp only [c, e.symm_apply_apply]

lemma chart_transfer {M Y : Type u} {S T : Type}
    [TopologicalSpace M] [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace Y]
    [ChartedSpace ℂ M] [ChartedSpace ℂ S] [ChartedSpace ℂ T] [ChartedSpace ℂ Y]
    (e : M ≃ₜ S) (d : T ≃ₜ Y)
    (he : ∀ x, chartAt ℂ (e x) = e.symm.transOpenPartialHomeomorph (chartAt ℂ x))
    (hd : ∀ x, chartAt ℂ (d x) = d.symm.transOpenPartialHomeomorph (chartAt ℂ x))
    (f : S → T) (hf : ContMDiff CModel CModel ω f) :
    let g := fun x => d (f (e x))
    ContMDiff CModel CModel ω g ∧ ∀ x, ramificationIndex g x = ramificationIndex f (e x) := by
  intro g
  have hc (x : M) : chartAt ℂ (e x) (e x) = chartAt ℂ x x := by
    rw [he]
    change chartAt ℂ x (e.symm (e x)) = _
    rw [e.symm_apply_apply]
  have heq (x : M) (z : ℂ) : chartAt ℂ (g x) (g ((chartAt ℂ x).symm z)) =
      chartAt ℂ (f (e x)) (f ((chartAt ℂ (e x)).symm z)) := by
    unfold g
    rw [hd, he]
    change chartAt ℂ (f (e x)) (d.symm (d (f (e ((chartAt ℂ x).symm z))))) = _
    rw [d.symm_apply_apply]
    rfl
  constructor
  · intro x
    rw [contMDiffAt_iff]
    refine ⟨(d.continuous.comp (hf.continuous.comp e.continuous)).continuousAt, ?_⟩
    have h := (contMDiffAt_iff.mp (hf (e x))).2
    change ContDiffWithinAt ℂ ω
      (fun z => chartAt ℂ (g x) (g ((chartAt ℂ x).symm z))) _ (chartAt ℂ x x)
    change ContDiffWithinAt ℂ ω
      (fun z => chartAt ℂ (f (e x)) (f ((chartAt ℂ (e x)).symm z))) _
      (chartAt ℂ (e x) (e x)) at h
    simp only [heq, hc] at *
    exact h
  · intro x
    have hx : chartAt ℂ (g x) (g x) = chartAt ℂ (f (e x)) (f (e x)) := by
      unfold g
      rw [hd]
      change chartAt ℂ (f (e x)) (d.symm (d _)) = _
      rw [d.symm_apply_apply]
    simp only [ramificationIndex, heq, hc, hx]

lemma card_transfer {M : Type u} {S : Type} [TopologicalSpace M] [TopologicalSpace S]
    (e : M ≃ₜ S) {n : ℕ} {P : M → Prop} {Q : S → Prop}
    (h : HasCardinality {y | Q y} n) (hp : ∀ x, P x ↔ Q (e x)) :
    HasCardinality {x | P x} n := by
  have he : {x | P x} = e ⁻¹' {y | Q y} := Set.ext hp
  rw [he]
  refine ⟨h.1.preimage e.injective.injOn, ?_⟩
  rw [← Set.ncard_image_of_injective _ e.injective, Set.image_preimage_eq _ e.surjective]
  exact h.2

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_293768.main := by
  intro h₁ h₂ h₃ M _ _ _ _ _ _ _ hM
  obtain ⟨S, tS, ⟨e⟩⟩ := small_surface M
  have : T2Space S := e.t2Space
  have : CompactSpace S := e.compactSpace
  have : ConnectedSpace S := conn_transfer e
  have : SecondCountableTopology S := e.symm.secondCountableTopology
  obtain ⟨aS, mS, he⟩ := transport_atlas e
  have hS : Module.rank ℚ (rationalFirstHomology S) = 4 := (rank_transfer e 4).mp hM
  obtain ⟨T, tT, sT, kT, cT, bT, aT, mT, f, hT, hf, ⟨y, hy, reg⟩, h3, h5, y₀, hfib⟩ :=
    small_case h₁ h₂ h₃ S hS
  let Y := ULift T
  let d : T ≃ₜ Y := Homeomorph.ulift.symm
  obtain ⟨aY,mY,hd⟩ := transport_atlas d
  let g := fun x => d (f (e x))
  obtain ⟨hg,hr⟩ := chart_transfer e d he hd f hf
  have hY : Module.rank ℚ (rationalFirstHomology Y) = 0 := (rank_transfer d.symm 0).mpr hT
  refine ⟨Y, inferInstance, d.t2Space, d.compactSpace, conn_transfer d,
    d.symm.secondCountableTopology, aY, mY, g, hY, hg, ⟨d y, ?_, ?_⟩, ?_, ?_, d y₀, ?_⟩
  · exact card_transfer e hy fun x => d.injective.eq_iff
  · intro x hx
    rw [show ramificationIndex g x = _ from hr x]
    exact reg (e x) (d.injective hx)
  · exact card_transfer e h3 fun x => by rw [show ramificationIndex g x = _ from hr x]
  · exact card_transfer e h5 fun x => by rw [show ramificationIndex g x = _ from hr x]
  · intro x hx
    change ramificationIndex g x = 3 at hx
    rw [show ramificationIndex g x = _ from hr x] at hx
    exact congrArg d (hfib (e x) hx)

end OMA.R_mo_293768_R1

