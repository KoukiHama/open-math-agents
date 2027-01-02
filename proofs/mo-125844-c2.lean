import OMAStatements.S_mo_125844_c2
import Mathlib

namespace W6g

open Polynomial Matrix

variable {r : ℕ}

noncomputable def gen (v : ℤ[X]) : SpecialLinearGroup (Fin 2) ℤ[X] :=
  ⟨!![1 - v * X, X; -v ^ 2 * X, 1 + v * X], by rw [det_fin_two_of]; ring⟩

@[simp] lemma coe_gen (v : ℤ[X]) : (gen v).1 = !![1 - v * X, X; -v ^ 2 * X, 1 + v * X] := rfl

noncomputable def rho : FreeGroup (Fin r) →* SpecialLinearGroup (Fin 2) ℤ[X] :=
  FreeGroup.lift fun x => gen x.val

lemma step (x : Fin r) (b : Bool) (L : List (Fin r × Bool)) :
    let M := (rho (FreeGroup.mk L)).1
    let N := (rho (FreeGroup.mk ((x, b) :: L))).1
    let s := M 1 1 - x.val * M 0 1
    N 0 1 = M 0 1 + C (cond b 1 (-1) : ℤ) * X * s ∧ N 1 1 - x.val * N 0 1 = s := by
  intro M N s
  have h : rho (FreeGroup.mk ((x, b) :: L)) = cond b (gen x.val) (gen x.val)⁻¹ * rho (FreeGroup.mk L) := by
    simp [rho, FreeGroup.lift_mk]
  cases b <;> simp [N, s, M, h, adjugate_fin_two, vecMul, dotProduct, Fin.sum_univ_two] <;> constructor <;> ring

lemma grow {a s : ℤ[X]} {e : ℤ} (he : e * e = 1) (hs : s ≠ 0) (hd : a.natDegree ≤ s.natDegree + 1)
    (h : 0 ≤ e * a.coeff (s.natDegree + 1) * s.leadingCoeff) :
    (a + C e * X * s).natDegree = s.natDegree + 1 ∧
      0 < e * (a + C e * X * s).leadingCoeff * s.leadingCoeff := by
  have h' : 0 < e * (a + C e * X * s).coeff (s.natDegree + 1) * s.leadingCoeff := by
    rw [coeff_add, mul_assoc (C e), coeff_C_mul, coeff_X_mul, coeff_natDegree]
    nlinarith [mul_self_pos.2 (leadingCoeff_ne_zero.2 hs)]
  have hn : (a + C e * X * s).natDegree = s.natDegree + 1 :=
    natDegree_eq_of_le_of_coeff_ne_zero (natDegree_add_le_of_degree_le hd (by compute_degree!; omega))
      fun h0 => by rw [h0, mul_zero, zero_mul] at h'; exact lt_irrefl _ h'
  exact ⟨hn, by rwa [leadingCoeff, hn]⟩

lemma ping (L : List (Fin r × Bool)) : ∀ x b, FreeGroup.IsReduced ((x, b) :: L) →
    let M := (rho (FreeGroup.mk ((x, b) :: L))).1
    (M 0 1).natDegree = (M 1 1 - x.val * M 0 1).natDegree + 1 ∧
      0 < cond b 1 (-1) * (M 0 1).leadingCoeff * (M 1 1 - x.val * M 0 1).leadingCoeff := by
  induction L with
  | nil =>
    intro x b _
    dsimp only
    rw [(step x b []).2, (step x b []).1, ← FreeGroup.one_eq_mk]
    cases b <;> simp
  | cons p L ih =>
    obtain ⟨y, c⟩ := p
    intro x b h
    rw [FreeGroup.isReduced_cons_cons] at h
    obtain ⟨hd, hp⟩ := ih y c h.2
    dsimp only
    rw [(step x b _).2, (step x b _).1]
    generalize (rho (FreeGroup.mk ((y, c) :: L))).1 = M at hd hp ⊢
    have he : (cond b 1 (-1) : ℤ) * cond b 1 (-1) = 1 := by cases b <;> rfl
    by_cases hxy : x = y
    · subst hxy
      obtain rfl := h.1 rfl
      refine grow he (fun h0 => by simp [h0] at hp) hd.le ?_
      rw [← hd, coeff_natDegree]; exact hp.le
    · have hs : (M 1 1 - x.val * M 0 1).natDegree = (M 0 1).natDegree := by
        have := Fin.val_ne_of_ne hxy
        have hv : (y.val : ℤ) - x.val ≠ 0 := by omega
        rw [show M 1 1 - x.val * M 0 1 = C ((y.val : ℤ) - x.val) * M 0 1 + (M 1 1 - y.val * M 0 1) by
          simp; ring, natDegree_add_eq_left_of_natDegree_lt] <;> rw [natDegree_C_mul hv]
        omega
      refine grow he (fun h0 => ?_) (by omega) (by simp [hs])
      rw [h0, natDegree_zero] at hs; omega

lemma central (u : FreeGroup (Fin r)) (hu : u ≠ 1) :
    ∃ (G : Type) (_ : Group G) (φ : FreeGroup (Fin r) →* G),
      (∀ g, Commute (φ u) (φ g)) ∧ ¬IsOfFinOrder (φ u) := by
  classical
  obtain ⟨A, hA⟩ : ∃ A, (rho u).1 = 1 + A := ⟨_, (add_sub_cancel _ _).symm⟩
  have h01 : A 0 1 ≠ 0 := by
    cases h : u.toWord with
    | nil => exact absurd (FreeGroup.toWord_eq_nil_iff.1 h) hu
    | cons p L =>
      have := (ping L p.1 p.2 (h ▸ FreeGroup.isReduced_toWord)).1
      rw [← h, FreeGroup.mk_toWord, hA] at this
      exact fun h0 => by simp [h0] at this
  have hX : ∀ g : FreeGroup (Fin r), ∀ i j, X ∣ ((rho g).1 - 1) i j := fun g i j => by
    have h : (SpecialLinearGroup.map (evalRingHom 0)).comp rho = (1 : FreeGroup (Fin r) →* _) :=
      FreeGroup.ext_hom _ _ fun x => by
        ext i j; fin_cases i <;> fin_cases j <;> simp [rho]
    have h2 : (evalRingHom 0).mapMatrix ((rho g).1 - 1) = 0 := by
      rw [map_sub, map_one, sub_eq_zero]
      exact congrArg Subtype.val (DFunLike.congr_fun h g)
    rw [X_dvd_iff, coeff_zero_eq_eval_zero]
    exact congrFun₂ h2 i j
  have hex : ∃ m, ∃ i j, (A i j).coeff m ≠ 0 :=
    ⟨_, 0, 1, leadingCoeff_ne_zero.2 h01⟩
  obtain ⟨i, j, hij⟩ := Nat.find_spec hex
  have hlow : ∀ i j, X ^ Nat.find hex ∣ A i j := fun i j =>
    X_pow_dvd_iff.2 fun d hd => by_contra fun h => Nat.find_min hex hd ⟨i, j, h⟩
  have h0 : Nat.find hex ≠ 0 := fun h => by
    rw [h] at hij
    exact hij (X_dvd_iff.1 (by simpa [hA] using hX u i j))
  generalize Nat.find hex = m at hij hlow h0
  let q := Ideal.Quotient.mk (Ideal.span {(X : ℤ[X]) ^ (m + 1)})
  have hmul : ∀ Q : Matrix (Fin 2) (Fin 2) ℤ[X], (∀ i j, X ∣ Q i j) →
      q.mapMatrix A * q.mapMatrix Q = 0 ∧ q.mapMatrix Q * q.mapMatrix A = 0 := by
    intro Q hQ
    simp only [← map_mul]
    constructor <;> ext i j <;> refine Ideal.Quotient.eq_zero_iff_mem.2
      (Ideal.mem_span_singleton.2 ?_) <;> rw [mul_apply] <;> refine Finset.dvd_sum fun k _ => ?_
    · rw [pow_succ]; exact mul_dvd_mul (hlow i k) (hQ k j)
    · rw [pow_succ']; exact mul_dvd_mul (hQ i k) (hlow k j)
  refine ⟨_, inferInstance, (SpecialLinearGroup.map q).comp rho, fun g => Subtype.ext ?_, fun h => ?_⟩
  · have h := hmul _ (hX g)
    have c : Commute (q.mapMatrix (1 + A)) (q.mapMatrix (1 + ((rho g).1 - 1))) := by
      simp only [map_add, map_one]
      exact (Commute.one_left _).add_left ((Commute.one_right _).add_right (h.1.trans h.2.symm))
    rw [← hA, add_sub_cancel] at c
    exact c
  · obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.1 h
    have hN := (hmul A fun i j => (dvd_pow_self X h0).trans (hlow i j)).1
    replace h : q.mapMatrix (rho u).1 ^ n = 1 := congrArg Subtype.val h
    rw [hA, map_add, map_one] at h
    generalize hN' : q.mapMatrix A = N at h hN
    have hp : ∀ k : ℕ, (1 + N) ^ k = 1 + k • N := fun k => by
      induction k with
      | zero => simp
      | succ k ih => simp [pow_succ, ih, add_mul, mul_add, mul_assoc, hN, add_assoc]
    rw [hp, add_eq_left] at h
    subst hN'
    have : q (n • A i j) = 0 := by rw [map_nsmul]; exact congrFun₂ h i j
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, X_pow_dvd_iff] at this
    simpa [hij, hn.ne'] using this m (by omega)

end W6g

theorem OMA.solution : type_of% @OMA.S_mo_125844_c2.main := by
  have key : ∀ (r n : ℕ) (a : Fin (n + 1) → FreeGroup (Fin r)) (k : Fin n → ℤ)
      (u : FreeGroup (Fin r)), u ≠ 1 → ∀ (V T : FreeGroup (Fin r)) (l m : ℤ),
      OMA.S_mo_125844_c2.W a k u V = u ^ l → OMA.S_mo_125844_c2.W a k u T = u ^ m → l = m := by
    intro r n a k u hu V T l m h1 h2
    obtain ⟨G, _, φ, hc, hi⟩ := W6g.central u hu
    have hW : ∀ Y, φ (OMA.S_mo_125844_c2.W a k u Y) = φ (OMA.S_mo_125844_c2.W a k u 1) := fun Y => by
      have h : ∀ Z (i : ℤ), (φ Z)⁻¹ * φ u ^ i * φ Z = φ u ^ i := fun Z i =>
        ((hc Z).symm.zpow_right i).inv_mul_cancel
      simp [OMA.S_mo_125844_c2.W, map_list_prod, Function.comp_def, h]
    refine injective_zpow_iff_not_isOfFinOrder.2 hi ?_
    show φ u ^ l = φ u ^ m
    rw [← map_zpow, ← map_zpow, ← h1, ← h2, hW V, hW T]
  refine ⟨key, ?_, ?_⟩
  · rintro r a k u hu hk V T ⟨l, h1⟩ ⟨m, h2⟩
    obtain rfl := key r 1 a k u hu V T l m h1 h2
    have h3 := h1.trans h2.symm
    simp only [OMA.S_mo_125844_c2.W, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
      mul_one] at h3
    have hc : ∀ X : FreeGroup (Fin r), (X⁻¹ * u * X) ^ k 0 = X⁻¹ * u ^ k 0 * X := fun X => by
      simpa using conj_zpow (i := k 0) (a := X⁻¹) (b := u)
    exact zpow_left_injective hk <| (hc V).trans <|
      (mul_left_cancel (mul_right_cancel h3)).trans (hc T).symm
  · have hx : (FreeGroup.of 0 : FreeGroup (Fin 2)) ≠ 1 := FreeGroup.of_ne_one 0
    refine ⟨fun _ => FreeGroup.of 0, fun _ => 0, FreeGroup.of 0, fun _ => hx, hx, rfl,
      fun X => ⟨2, ?_⟩, ?_⟩
    · simp [OMA.S_mo_125844_c2.W, zpow_ofNat, pow_two]
    · refine Set.infinite_of_injective_forall_mem
        (f := fun n : ℤ => (FreeGroup.of 1 ^ n)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1 ^ n)
        (fun n m h => ?_) fun n => ⟨_, rfl⟩
      have := congr(FreeGroup.lift ![Equiv.swap (0 : ℤ) 1, Equiv.addRight 1] $h (-n))
      simp [Equiv.swap_apply_def] at this
      split_ifs at this <;> omega
