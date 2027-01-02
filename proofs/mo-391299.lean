import OMAStatements.S_mo_391299

namespace OMA.P_mo_391299

open Finset Polynomial IntermediateField Differential

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

theorem bell (p : ℕ) [Fact p.Prime] [CharP K p] (d : Derivation k K K) (g : K) :
    (fun f => d f + g * f)^[p] 1 = g ^ p + d^[p - 1] g := by
  have hp := (Fact.out : p.Prime)
  letI : Differential K := ⟨d.restrictScalars ℤ⟩
  let L (P : K[X]) := mapCoeffs P + C g * X * P
  let G (a : ℕ) : K := if a = 0 then 0 else d^[a - 1] g
  have hS (n) : L (L^[n] 1) = L^[n + 1] 1 := (Function.iterate_succ_apply' L n 1).symm
  have hL (Q) : L Q = mapCoeffs Q + C g * X * Q := rfl
  have hT (t : K) (ht : d t = 0) (n) : (L^[n] 1).eval t = (fun f => d f + g * t * f)^[n] 1 := by
    have h : Function.Semiconj (eval t) L (fun f => d f + g * t * f) := fun P => by
      have e : d (eval t P) = eval t (mapCoeffs P) + eval t (derivative P) * d t :=
        deriv_aeval_eq t P
      simp [hL, e, ht]
    simpa using h.iterate_right n 1
  have hc : ∀ n j, n ≤ j → (L^[n] 1).coeff j = if j = n then g ^ n else 0 := by
    intro n
    induction n with
    | zero => simp [coeff_one]
    | succ n ih =>
      rintro (_ | j) hj
      · omega
      · rw [← hS, hL]
        simp [mul_assoc, ih j (by omega), ih (j + 1) (by omega), show j + 1 ≠ n by omega,
          pow_succ']
  have star (n) : derivative (L^[n] 1) =
      ∑ x ∈ antidiagonal n, (n.choose x.1 : K[X]) * (C (G x.1) * L^[x.2] 1) := by
    induction n with
    | zero => simp [G]
    | succ n ih =>
      have h1 : derivative (mapCoeffs (L^[n] 1)) = mapCoeffs (derivative (L^[n] 1)) := by
        ext
        simp [coeff_derivative, mul_comm]
      have h2 : ∀ x ∈ antidiagonal n, (n.choose x.2 : K[X]) * (C (G (x.1 + 1)) * L^[x.2] 1) =
          n.choose x.1 * (C (d (G x.1)) * L^[x.2] 1) +
            n.choose x.1 * (C (if x.1 = 0 then g else 0) * L^[x.2] 1) := by
        rintro ⟨a, b⟩ hab
        have e : G (a + 1) = d (G a) + if a = 0 then g else 0 := by
          cases a <;> simp [G, Function.iterate_succ_apply']
        rw [Nat.choose_symm_of_eq_add (HasAntidiagonal.mem_antidiagonal.mp hab).symm, e, map_add]
        ring
      have h3 : ∑ x ∈ antidiagonal n, (n.choose x.1 : K[X]) *
          (C (if x.1 = 0 then g else 0) * L^[x.2] 1) = C g * L^[n] 1 := by
        simp [Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ']
      have h4 (m : ℕ) (a : K) (Q : K[X]) : mapCoeffs ((m : K[X]) * (C a * Q)) + C g * X * ((m : K[X]) * (C a * Q)) =
          (m : K[X]) * (C a * L Q) + (m : K[X]) * (C (d a) * Q) := by
        have e : mapCoeffs (C a) = C (d a) := mapCoeffs_C a
        simp [hL, e]
        ring
      rw [sum_antidiagonal_choose_succ_mul (fun a b => C (G a) * L^[b] 1), sum_congr rfl h2,
        sum_add_distrib, h3, ← hS, hL, map_add, h1, derivative_mul, derivative_C_mul_X, ih,
        map_sum, mul_sum]
      have h6 := sum_congr rfl fun x (_ : x ∈ antidiagonal n) =>
        h4 (n.choose x.1) (G x.1) (L^[x.2] 1)
      simp only [sum_add_distrib, hS] at h6
      linear_combination h6
  have hd : derivative (L^[p] 1) = C (d^[p - 1] g) := by
    rw [star, sum_eq_single (p, 0)]
    · simp [G, hp.ne_zero]
    · rintro ⟨a, b⟩ hab hne
      rw [HasAntidiagonal.mem_antidiagonal] at hab
      rcases eq_or_ne a 0 with rfl | ha
      · simp [G]
      rw [(CharP.cast_eq_zero_iff K[X] p _).mpr (hp.dvd_choose_self ha (by simp at hne; omega)),
        zero_mul]
    · simp
  have hk : ∀ j < p, (L^[p] 1).coeff j = if j = 1 then d^[p - 1] g else 0 := by
    rintro (_ | _ | j) hj
    · rw [coeff_zero_eq_eval_zero, hT 0 (map_zero d)]
      obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
      simp [iterate_map_zero]
    · simpa [coeff_derivative] using congr(coeff $hd 0)
    have h := congr(coeff $hd (j + 1))
    rw [coeff_derivative, coeff_C, if_neg j.succ_ne_zero] at h
    rw [if_neg (by omega)]
    refine (mul_eq_zero.mp h).resolve_right ?_
    rw [← Nat.cast_succ, CharP.cast_eq_zero_iff K p]
    exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) hj
  have e := hT 1 d.map_one_eq_zero p
  simp only [mul_one] at e
  rw [← e, eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_le_iff_coeff_eq_zero.mpr fun m hm => by
    rw [hc p m hm.le, if_neg hm.ne'])), sum_range_succ,
    sum_congr rfl fun j hj => by rw [hk j (mem_range.mp hj)]]
  simp [hc p p le_rfl, hp.one_lt, add_comm]

theorem kernel (L : K → K) (n : ℕ) (hn : L^[n] 1 = 0) :
    ∃ h : K, h ≠ 0 ∧ L h = 0 := by
  induction n with
  | zero => cases one_ne_zero hn
  | succ n ih =>
    exact (eq_or_ne (L^[n] 1) 0).elim ih fun h0 =>
      ⟨_, h0, (Function.iterate_succ_apply' L n 1).symm.trans hn⟩

theorem span_top (p : ℕ) [Fact p.Prime] [CharP K p] [IsAlgClosed k] (x : K)
    [Algebra.IsSeparable k⟮x⟯ K] (f : K) : ∃ c : ℕ → K, ∑ i ∈ range p, c i ^ p * x ^ i = f := by
  have hp := (Fact.out : p.Prime)
  let F := (frobenius K p).fieldRange
  have hF (y : K) : y ^ p ∈ F := ⟨y, rfl⟩
  let q : F[X] := X ^ p - C ⟨x ^ p, hF x⟩
  have hm : q.Monic := monic_X_pow_sub_C _ hp.ne_zero
  have h0 : aeval x q = 0 := by
    simp only [q, map_sub, map_pow, aeval_X, aeval_C]
    exact sub_self _
  have hk (c : k) : algebraMap k K c ∈ F⟮x⟯.toSubfield := by
    obtain ⟨z, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c hp.pos
    rw [map_pow]
    exact F⟮x⟯.algebraMap_mem ⟨_, hF _⟩
  have hle : k⟮x⟯ ≤ F⟮x⟯.toSubfield.toIntermediateField hk :=
    adjoin_simple_le_iff.mpr (mem_adjoin_simple_self F x)
  have : ExpChar k⟮x⟯ p := .prime hp
  have hf : f ∈ F⟮x⟯ := by
    have h : adjoin k⟮x⟯ ((· ^ p) '' Set.univ) ≤ extendScalars hle := by
      rw [adjoin_le_iff]
      rintro _ ⟨y, -, rfl⟩
      exact F⟮x⟯.algebraMap_mem ⟨_, hF y⟩
    rw [← adjoin_eq_adjoin_pow_expChar_of_isSeparable', adjoin_univ] at h
    exact h trivial
  classical
  rw [← mem_toSubalgebra, adjoin_simple_toSubalgebra_of_isAlgebraic
    (IsIntegral.isAlgebraic ⟨_, hm, h0⟩), ← Subalgebra.mem_toSubmodule,
    ← Submodule.span_range_natDegree_eq_adjoin hm h0, natDegree_X_pow_sub_C, coe_image,
    Submodule.mem_span_image_finset_iff_exists_fun'] at hf
  obtain ⟨c, hc⟩ := hf
  choose e he using fun i => (c i).2
  exact ⟨e, (sum_congr rfl fun i _ => by exact congrArg (· * x ^ i) (he i)).trans hc⟩

open KaehlerDifferential in
theorem core (p : ℕ) [Fact p.Prime] [CharP k p] [CharP K p] [IsAlgClosed k] (x : K)
    [Algebra.IsSeparable k⟮x⟯ K]
    (𝒞 : Ω[K⁄k] →+ Ω[K⁄k]) (h𝒞 : OMA.S_mo_391299.IsCartierOperator p k K 𝒞)
    (ω : Ω[K⁄k]) (hfix : 𝒞 ω = ω) : ∃ f : K, f ≠ 0 ∧ ω = f⁻¹ • D k K f := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨hC1, hC2, hC3⟩ := h𝒞
  have hpow (a : K) : D k K (a ^ p) = 0 := by simp [← Nat.cast_smul_eq_nsmul K]
  have hD (f) : D k K f ∈ K ∙ D k K x := by
    obtain ⟨c, rfl⟩ := span_top (k := k) p x f
    rw [map_sum]
    refine sum_mem fun i _ => ?_
    simp [hpow]
    exact Submodule.smul_mem _ _
      (nsmul_mem (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)) _)
  have hω (ω : Ω[K⁄k]) : ∃ g : K, g • D k K x = ω :=
    Submodule.mem_span_singleton.mp <| Submodule.span_le.mpr (Set.range_subset_iff.mpr hD)
      (span_range_derivation k K ▸ Submodule.mem_top)
  by_cases hx0 : D k K x = 0
  · obtain ⟨g, rfl⟩ := hω ω
    exact ⟨1, one_ne_zero, by simp [hx0]⟩
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one K hx0
  let d : Derivation k K K := φ.compDer (D k K)
  have hdx : d x = 1 := hφ
  have hd (f : K) : d f • D k K x = D k K f := by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hD f)
    simp [d, ← hc, hφ]
  have hfac : ((p - 1).factorial : K) = -1 := by
    rw [← map_natCast (ZMod.castHom dvd_rfl K), ZMod.wilsons_lemma, map_neg, map_one]
  let P (f : K) := ∃ a : K, 𝒞 (f • D k K x) = a • D k K x ∧ a ^ p = -d^[p - 1] f
  have hQ (f) : P f := by
    obtain ⟨c, rfl⟩ := span_top (k := k) p x f
    refine sum_induction _ P ?_ ⟨0, by simp, by simp [hp.ne_zero]⟩ fun i hi => ?_
    · rintro f g ⟨a, ha, ha'⟩ ⟨b, hb, hb'⟩
      exact ⟨a + b, by rw [add_smul, map_add, ha, hb, add_smul],
        by rw [add_pow_char, iterate_map_add, ha', hb', neg_add]⟩
    have hit : d^[p - 1] (c i ^ p * x ^ i) =
        c i ^ p * (i.descFactorial (p - 1) * x ^ (i - (p - 1))) := by
      have h : Function.Semiconj (fun q : k[X] => c i ^ p * aeval x q) derivative d := fun q => by
        simp [hdx, d.map_aeval, mul_comm]
      simpa [iterate_derivative_X_pow_eq_natCast_mul] using (h.iterate_right (p - 1) (X ^ i)).symm
    rcases (Nat.le_sub_one_of_lt (mem_range.mp hi)).eq_or_lt with rfl | hlt
    · exact ⟨c (p - 1), by rw [mul_smul, hC1, hC3], by simp [hit, Nat.descFactorial_self, hfac]⟩
    · have hne : ((i + 1 : ℕ) : k) ≠ 0 := by
        rw [Ne, CharP.cast_eq_zero_iff k p]
        exact Nat.not_dvd_of_pos_of_lt i.succ_pos (by rw [mem_range] at hi; omega)
      have e : x ^ i • D k K x = D k K (((i + 1 : ℕ) : k)⁻¹ • x ^ (i + 1)) := by
        rw [Derivation.map_smul, Derivation.leibniz_pow, Nat.add_sub_cancel,
          ← Nat.cast_smul_eq_nsmul k, smul_smul, inv_mul_cancel₀ hne, one_smul]
      exact ⟨0, by rw [mul_smul, hC1, e, hC2, smul_zero, zero_smul],
        by simp [hit, Nat.descFactorial_of_lt hlt, hp.ne_zero]⟩
  obtain ⟨g, rfl⟩ := hω ω
  obtain ⟨a, ha, hap⟩ := hQ g
  obtain rfl := smul_left_injective K hx0 (ha.symm.trans hfix)
  have hz : (fun f => d f + -a * f)^[p] 1 = 0 := by
    rw [bell p d, iterate_map_neg, show (-a) ^ p = -a ^ p from map_neg (frobenius K p) a, hap]
    ring
  obtain ⟨h, hh0, hh⟩ := kernel _ p hz
  refine ⟨h, hh0, ?_⟩
  rw [← hd h, show d h = a * h by linear_combination hh, smul_smul, mul_comm a,
    inv_mul_cancel_left₀ hh0]

end OMA.P_mo_391299

theorem OMA.solution : type_of% @OMA.S_mo_391299.main := by
  intro p _ k _ _ _ K _ _ _ htr 𝒞 h𝒞 ω hfix
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  obtain ⟨s, hs, hsep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField k K
  have h := hs.cardinalMk_eq_trdeg
  rw [htr, Cardinal.mk_coe_finset, Nat.cast_eq_one] at h
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h
  rw [Finset.coe_singleton] at hsep
  exact OMA.P_mo_391299.core p x 𝒞 h𝒞 ω hfix
