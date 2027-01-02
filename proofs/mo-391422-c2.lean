import OMAStatements.S_mo_391422_c2

namespace OMA.P_mo_391422_c2

variable {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

def FE {R J : Type} [Ring R] (A : J → R) : Prop :=
  (∀ i, A i * A i = 1) ∧ ∀ i j, i ≠ j → A i * A j = -(A j * A i)

theorem FE.map {R S J F : Type} [Ring R] [Ring S] [FunLike F R S] [RingHomClass F R S] {A : J → R}
    (h : FE A) (f : F) : FE fun i => f (A i) :=
  ⟨fun i => by rw [← map_mul, h.1, map_one],
    fun i j hij => by rw [← map_mul, h.2 i j hij, map_neg, map_mul]⟩

theorem FE_cons {R : Type} [Ring R] {m : ℕ} {a : R} {C : Fin m → R} (ha : a * a = 1)
    (h : ∀ i, a * C i = -(C i * a)) (hC : FE C) : FE (Fin.cons a C : Fin (m+1) → R) :=
  ⟨Fin.cases ha hC.1, Fin.cases (Fin.cases (fun h => absurd rfl h) fun j _ => h j) fun i =>
    Fin.cases (fun _ => by simp [h]) fun j hij => hC.2 i j (by simpa using hij)⟩

def dbl (I : K) {m : ℕ} (C : Fin m → Module.End K V) : Fin (m+2) → Module.End K (V × V) :=
  let s : Module.End K (V × V) := (LinearEquiv.prodComm K V V).toLinearMap
  Fin.cons (.prodMap 1 (-1)) (Fin.cons s fun i => (I • C i).prodMap (-(I • C i)) * s)

theorem FE_dbl (I : K) (hI : I * I = -1) {m : ℕ} (C : Fin m → Module.End K V) (hC : FE C) :
    FE (dbl I C) := by
  have h1 : ∀ i x, C i (C i x) = x := fun i => LinearMap.congr_fun (hC.1 i)
  refine FE_cons ?_ (Fin.cases ?_ fun i => ?_) (FE_cons ?_ (fun i => ?_) ⟨fun i => ?_, fun i j h => ?last⟩)
  case last =>
    have h2 : ∀ x, C i (C j x) = -(C j (C i x)) := LinearMap.congr_fun (hC.2 i j h)
    exact LinearMap.ext fun ⟨x, y⟩ => by simp [smul_smul, hI, h2]
  all_goals exact LinearMap.ext fun ⟨x, y⟩ => by simp [smul_smul, hI, h1]

theorem halve [FiniteDimensional K V] (I : K) (hI : I * I = -1) {m : ℕ}
    (A : Fin (m+2) → Module.End K V) (hA : FE A) :
    ∃ (P : Submodule K V) (C : Fin m → Module.End K P) (p : (P × P) ≃ₗ[K] V), FE C ∧
      (∀ n, Module.finrank K V = 2^(n+1) → Module.finrank K P = 2^n) ∧
      ∀ i z, A i (p z) = p (dbl I C i z) := by
  have sq : ∀ k v, A k (A k v) = v := fun k => LinearMap.congr_fun (hA.1 k)
  have anti : ∀ k l, k ≠ l → ∀ v, A k (A l v) = -(A l (A k v)) := fun k l h =>
    LinearMap.congr_fun (hA.2 k l h)
  have hb := sq 1
  have hab := anti 0 1 (by simp)
  have hbc := fun i : Fin m => anti 1 i.succ.succ (Fin.succ_succ_ne_one _).symm
  let P := LinearMap.eqLocus (A 0) 1
  have hP : ∀ i : Fin m, ∀ v ∈ P, (I • (A 1 * A i.succ.succ)) v ∈ P := fun i v (hv : A 0 v = v) =>
    show A 0 (I • A 1 (A i.succ.succ v)) = I • A 1 (A i.succ.succ v) by
      rw [map_smul, hab, anti 0 _ (Fin.succ_ne_zero _).symm, hv, map_neg, neg_neg]
  let C : Fin m → Module.End K P := fun i => (I • (A 1 * A i.succ.succ)).restrict (hP i)
  have key : ∀ i j x, (C i (C j x) : V) = A i.succ.succ (A j.succ.succ x) := fun i j x => by
    simp [C, smul_smul, hI, hbc, hb]
  have bij : Function.Bijective (P.subtype.coprod (A 1 ∘ₗ P.subtype)) := by
    refine ⟨(injective_iff_map_eq_zero _).2 ?_, fun v => ?_⟩
    · rintro ⟨⟨x, hx : A 0 x = x⟩, y, hy : A 0 y = y⟩ (h : x + A 1 y = 0)
      have h' : x - A 1 y = 0 := by simpa [hab, hx, hy, sub_eq_add_neg] using congrArg (A 0) h
      have x0 : x = 0 := (smul_eq_zero.1 (show (2:K) • x = 0 by
        linear_combination (norm := module) h + h')).resolve_left two_ne_zero
      have y0 : y = 0 := by simpa [x0, hb] using congrArg (A 1) h
      simp [x0, y0]
    · refine ⟨(⟨(2⁻¹:K) • (v + A 0 v), show A 0 _ = _ by simp [sq, add_comm]⟩,
        ⟨(2⁻¹:K) • A 1 (v - A 0 v), show A 0 _ = _ by simp [hab, sq, sub_eq_neg_add, add_comm]⟩), ?_⟩
      change (2⁻¹:K) • (v + A 0 v) + A 1 ((2⁻¹:K) • A 1 (v - A 0 v)) = v
      rw [map_smul, hb]; module
  let p := LinearEquiv.ofBijective _ bij
  refine ⟨P, C, p, ⟨fun i => ?_, fun i j h => ?_⟩, fun n h => ?_, Fin.cases ?_ (Fin.cases ?_ fun i => ?_)⟩
  · exact LinearMap.ext fun x => Subtype.ext ((key i i x).trans (sq _ _))
  · exact LinearMap.ext fun x => Subtype.ext ((key i j x).trans
      ((anti _ _ (by simpa) _).trans (congrArg Neg.neg (key j i x).symm)))
  · have := p.finrank_eq
    rw [Module.finrank_prod, h, pow_succ] at this
    omega
  all_goals
    rintro ⟨⟨x, hx : A 0 x = x⟩, y, hy : A 0 y = y⟩
    simp [dbl, p, C, smul_smul, hI, hx, hy, hab, hbc, hb, add_comm]

theorem one_dim (h : Module.finrank K V = 1) {a : Module.End K V} (ha : a * a = 1) :
    ∃ c : K, c * c = 1 ∧ a = c • 1 := by
  have := Module.nontrivial_of_finrank_eq_succ h
  obtain ⟨c, rfl, -⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one h a
  exact ⟨c, (algebraMap K (Module.End K V)).injective
    ((map_mul _ _ _).trans (ha.trans (map_one _).symm)), rfl⟩

theorem conj {V' : Type} [AddCommGroup V'] [Module K V'] [FiniteDimensional K V]
    [FiniteDimensional K V'] (I : K) (hI : I * I = -1) (n : ℕ) (h : Module.finrank K V = 2^n)
    (h' : Module.finrank K V' = 2^n) (A : Fin (2*n+1) → Module.End K V)
    (B : Fin (2*n+1) → Module.End K V') (hA : FE A) (hB : FE B) :
    ∃ e : V ≃ₗ[K] V', ∀ i, ∃ c : K, c * c = 1 ∧ ∀ v, e (A i v) = c • B i (e v) := by
  induction n generalizing V V' with
  | zero =>
    obtain ⟨c, hc, e1⟩ := one_dim h (hA.1 0)
    obtain ⟨d, hd, e2⟩ := one_dim h' (hB.1 0)
    refine ⟨.ofFinrankEq _ _ (h.trans h'.symm), fun i =>
      ⟨c * d, by rw [mul_mul_mul_comm, hc, hd, one_mul], fun v => ?_⟩⟩
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    simp [e1, e2, smul_smul, mul_assoc, hd]
  | succ n ih =>
    obtain ⟨P, C, p, hC, dP, hp⟩ := halve I hI (m := 2*n+1) A hA
    obtain ⟨Q, D, q, hD, dQ, hq⟩ := halve I hI (m := 2*n+1) B hB
    obtain ⟨f, hf⟩ := ih (dP n h) (dQ n h') C D hC hD
    refine ⟨p.symm ≪≫ₗ f.prodCongr f ≪≫ₗ q, fun i => ?_⟩
    obtain ⟨c, hc, h2⟩ : ∃ c : K, c * c = 1 ∧
        ∀ z, f.prodCongr f (dbl I C i z) = c • dbl I D i (f.prodCongr f z) := by
      refine Fin.cases ?_ (Fin.cases ?_ fun j => ?_) i
      · exact ⟨1, one_mul 1, fun z => by simp [dbl]⟩
      · exact ⟨1, one_mul 1, fun z => by simp [dbl]⟩
      · obtain ⟨c, hc, h⟩ := hf j
        exact ⟨c, hc, fun z => by simp [dbl, h, smul_comm I c]⟩
    refine ⟨c, hc, fun v => ?_⟩
    obtain ⟨z, rfl⟩ := p.surjective v
    rw [hp]
    simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, h2, hq, map_smul]

theorem exF (I : K) (hI : I * I = -1) : ∀ n,
    ∃ A : Fin (2*n+1) → Module.End K (Fin (2^n) → K), FE A
  | 0 => ⟨1, fun _ => one_mul 1, fun i j h => absurd (Subsingleton.elim (α := Fin 1) i j) h⟩
  | n+1 =>
    let ⟨C, hC⟩ := exF I hI n
    ⟨_, (FE_dbl I hI C hC).map (LinearEquiv.ofFinrankEq _ (Fin (2^(n+1)) → K)
      (by simp [pow_succ, mul_two])).conjRingEquiv⟩

end OMA.P_mo_391422_c2

open OMA.S_mo_391422_c2 OMA.P_mo_391422_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_391422_c2.main := by
  intro ℓ _ n _
  obtain ⟨I, hI⟩ := IsAlgClosed.exists_eq_mul_self (-1 : PadicAlgCl ℓ)
  let := planeAction (PadicAlgCl ℓ) (Fin (2^n))
  obtain ⟨A, hA⟩ := exF I hI.symm n
  refine ⟨⟨_, _, FE.map hA LinearMap.toMatrixAlgEquiv', rfl⟩, ?_⟩
  intro Γ _ _ _ ρ hρ W hW
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨A, hA, rfl⟩ := hW
    rw [finrank_span_eq_card, Fintype.card_fin]
    refine LinearMap.BilinForm.linearIndependent_of_iIsOrtho
      (B := (LinearMap.mul (PadicAlgCl ℓ) _).compr₂ (Matrix.traceLinearMap _ _ _))
      (fun i j h => ?_) fun i => ?_
    · have := congrArg Matrix.trace (hA.2 i j h)
      rw [Matrix.trace_neg, Matrix.trace_mul_comm (A j)] at this
      exact CharZero.eq_neg_self_iff.1 this
    · change Matrix.trace (A i * A i) ≠ 0
      simp [hA.1]
  · intro φ hφ
    obtain ⟨a, ha⟩ := hφ.2
    refine ⟨a • W, ⟨?_, fun γ => ?_⟩, a, ha, rfl⟩
    · obtain ⟨A, hA, rfl⟩ := hW
      refine ⟨_, FE.map hA (MulSemiringAction.toRingHom (ConjAct _) _ (ConjAct.toConjAct a)), ?_⟩
      exact (Submodule.map_span _ _).trans (congrArg _ (Set.range_comp _ _).symm)
    · change ρ γ • a • W = a • W
      rw [ha γ, mul_smul, mul_smul, inv_smul_smul]
      exact congrArg (a • ·) (φ γ).2
  · rintro U ⟨⟨B, hB, rfl⟩, hU⟩
    obtain ⟨A, hA, rfl⟩ := hW
    obtain ⟨e, h⟩ := conj I hI.symm n (by simp) (by simp) _ _
      (FE.map hA Matrix.toLinAlgEquiv') (FE.map hB Matrix.toLinAlgEquiv')
    let a := Matrix.GeneralLinearGroup.toLin.symm (.ofLinearEquiv e)
    have ha : a • Submodule.span (PadicAlgCl ℓ) (Set.range A) = Submodule.span _ (Set.range B) := by
      refine (Submodule.map_span _ _).trans ?_
      rw [← Set.range_comp, Submodule.span_range_eq_iSup, Submodule.span_range_eq_iSup]
      refine iSup_congr fun i => ?_
      obtain ⟨c, hc, h⟩ := h i
      refine (congrArg (Submodule.span _ {·}) ?_).trans
        (Submodule.span_singleton_smul_eq (IsUnit.of_mul_eq_one _ hc) _)
      have := congrArg LinearMap.toMatrixAlgEquiv' (show e.toLinearMap * Matrix.toLinAlgEquiv' (A i) *
        e.symm.toLinearMap = c • Matrix.toLinAlgEquiv' (B i) from
          LinearMap.ext fun v => by simpa using h (e.symm v))
      simp only [map_mul, map_smul, LinearMap.toMatrixAlgEquiv'_toLinAlgEquiv'] at this
      exact this
    have hc : Conjugates a (fun γ => a⁻¹ * ρ γ * a) ρ := fun γ => by group
    refine ⟨fun γ => ⟨a⁻¹ * ρ γ * a, ?_⟩,
      ⟨continuous_induced_rng.2 ((continuous_const.mul hρ).mul continuous_const), a, hc⟩, a, hc, ha⟩
    change (a⁻¹ * ρ γ * a) • _ = _
    rw [mul_smul, mul_smul, ha, show ρ γ • _ = _ from hU γ, inv_smul_eq_iff, ha]
  · rintro φ ψ _ _ - - ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    have ha : ∀ γ, ρ γ = a * (φ γ).1 * a⁻¹ := ha
    have hb : ∀ γ, ρ γ = b * (ψ γ).1 * b⁻¹ := hb
    constructor
    · rintro ⟨h, hh⟩
      refine ⟨b * h * a⁻¹, fun γ => ?_, show (b * h.1 * a⁻¹) • a • W = b • W by
        rw [← mul_smul, inv_mul_cancel_right, mul_smul]; exact congrArg (b • ·) h.2⟩
      conv_rhs => rw [hb γ, show (ψ γ).1 = h.1 * (φ γ).1 * h.1⁻¹ from congrArg Subtype.val (hh γ)]
      rw [ha γ]; group
    · rintro ⟨c, hc, hcW⟩
      refine ⟨⟨b⁻¹ * c * a, ?_⟩, fun γ => Subtype.ext ?_⟩
      · change (b⁻¹ * c * a) • W = W
        rw [mul_smul, mul_smul, show c • a • W = b • W from hcW, inv_smul_smul]
      · change (ψ γ).1 = b⁻¹ * c * a * (φ γ).1 * (b⁻¹ * c * a)⁻¹
        rw [show b⁻¹ * c * a * (φ γ).1 * (b⁻¹ * c * a)⁻¹ =
          b⁻¹ * (c * (a * (φ γ).1 * a⁻¹) * c⁻¹) * b by group, ← ha, hc, mul_inv_cancel_right, hb]
        group
