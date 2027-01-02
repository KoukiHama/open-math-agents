import OMAReductions.R_arxiv_2509_07792_R2

-- Step arxiv-2509.07792.R2.H2: hypothesis H2 of reduction arxiv-2509.07792.R2
-- Credit: @CainMinami

open scoped BigOperators

private lemma sum_powerset_neg_one_pow_card {α : Type*} [DecidableEq α] (A : Finset α) :
    (∑ U ∈ A.powerset, (-1 : ℂ) ^ U.card) = if A = ∅ then 1 else 0 := by
  have hprod : (∏ _x ∈ A, ((1 : ℂ) + (-1 : ℂ))) = ∑ U ∈ A.powerset, (-1 : ℂ) ^ U.card := by
    rw [Finset.prod_one_add]
    refine Finset.sum_congr rfl fun U _ => ?_
    simp
  rw [← hprod]
  by_cases hA : A = ∅
  · subst hA
    simp
  · rw [if_neg hA]
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hA
    exact Finset.prod_eq_zero hx (by ring)

private lemma sum_superset_neg_one_pow {k : ℕ} (R : Finset (Fin k)) :
    (∑ S ∈ (Finset.univ : Finset (Fin k)).powerset,
      if R ⊆ S then (-1 : ℂ) ^ (k - S.card) else 0) =
      if R = Finset.univ then 1 else 0 := by
  rw [Finset.powerset_univ]
  let e : Finset (Fin k) ≃ Finset (Fin k) := ⟨compl, compl, compl_compl, compl_compl⟩
  rw [← Equiv.sum_comp e]
  dsimp only [e, Equiv.coe_fn_mk]
  have hrew : (∑ U : Finset (Fin k),
      if R ⊆ Uᶜ then (-1 : ℂ) ^ (k - (Uᶜ).card) else 0) =
      ∑ U ∈ (Rᶜ).powerset, (-1 : ℂ) ^ U.card := by
    have hfilt : (Rᶜ).powerset = Finset.univ.filter (fun U : Finset (Fin k) => U ⊆ Rᶜ) := by
      ext U
      simp [Finset.mem_powerset]
    rw [hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun U _ => ?_
    have hsub : R ⊆ Uᶜ ↔ U ⊆ Rᶜ := by
      simp only [Finset.subset_iff, Finset.mem_compl]
      exact ⟨fun h x hx hR => h hR hx, fun h x hx hU => h hU hx⟩
    have hcard : k - (Uᶜ).card = U.card := by
      have h1 := Finset.card_compl_add_card U
      simp only [Fintype.card_fin] at h1
      omega
    by_cases h : U ⊆ Rᶜ
    · rw [if_pos (hsub.mpr h), if_pos h, hcard]
    · rw [if_neg (mt hsub.mp h), if_neg h]
  rw [hrew, sum_powerset_neg_one_pow_card]
  have hcompl : Rᶜ = ∅ ↔ R = Finset.univ := by simp [Finset.ext_iff]
  by_cases hR : R = Finset.univ
  · rw [if_pos (hcompl.mpr hR), if_pos hR]
  · rw [if_neg (mt hcompl.mp hR), if_neg hR]

private lemma alternating_sum_eq_factorial_mul {k : ℕ} (g : (Fin k → Fin k) → ℂ) (c : ℂ)
    (hg : ∀ σ : Equiv.Perm (Fin k), g σ = c) :
    (∑ S ∈ (Finset.univ : Finset (Fin k)).powerset, (-1 : ℂ) ^ (k - S.card) *
      ∑ f : Fin k → Fin k, if ∀ i, f i ∈ S then g f else 0) =
      (k.factorial : ℂ) * c := by
  classical
  calc
    (∑ S ∈ (Finset.univ : Finset (Fin k)).powerset, (-1 : ℂ) ^ (k - S.card) *
        ∑ f : Fin k → Fin k, if ∀ i, f i ∈ S then g f else 0)
      = ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset,
          ∑ f : Fin k → Fin k,
            g f * (if Finset.univ.image f ⊆ S then (-1 : ℂ) ^ (k - S.card) else 0) := by
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun f _ => ?_
        have hiff : (∀ i, f i ∈ S) ↔ Finset.univ.image f ⊆ S := by
          simp [Finset.subset_iff]
        by_cases h : ∀ i, f i ∈ S
        · rw [if_pos h, if_pos (hiff.mp h), mul_comm]
        · rw [if_neg h, if_neg (mt hiff.mpr h), mul_zero, mul_zero]
    _ = ∑ f : Fin k → Fin k,
          g f * ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset,
            if Finset.univ.image f ⊆ S then (-1 : ℂ) ^ (k - S.card) else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ f : Fin k → Fin k,
          if Finset.univ.image f = Finset.univ then g f else 0 := by
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [sum_superset_neg_one_pow (Finset.univ.image f)]
        split_ifs <;> ring
    _ = ∑ f ∈ (Finset.univ : Finset (Fin k → Fin k)).filter Function.Bijective, g f := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun f _ => ?_
        have hbij : Finset.univ.image f = Finset.univ ↔ Function.Bijective f := by
          rw [← Finite.surjective_iff_bijective]
          simp [Function.Surjective, Finset.ext_iff]
        by_cases h : Function.Bijective f
        · rw [if_pos (hbij.mpr h), if_pos h]
        · rw [if_neg (mt hbij.mp h), if_neg h]
    _ = ∑ σ : Equiv.Perm (Fin k), g σ := by
        symm
        refine Finset.sum_bij (fun σ _ => (σ : Fin k → Fin k)) ?_ ?_ ?_ ?_
        · intro σ _
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.bijective⟩
        · intro σ₁ _ σ₂ _ h
          exact Equiv.coe_fn_injective h
        · intro f hf
          have hbij := (Finset.mem_filter.mp hf).2
          exact ⟨Equiv.ofBijective f hbij, Finset.mem_univ _, rfl⟩
        · intro σ _
          rfl
    _ = (k.factorial : ℂ) * c := by
        simp_rw [hg]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

private lemma sum_pow_eq_sum_fun {k : ℕ} (S : Finset (Fin k)) (a : Fin k → ℂ) :
    (∑ j ∈ S, a j) ^ k =
      ∑ f : Fin k → Fin k, if ∀ i, f i ∈ S then ∏ i, a (f i) else 0 := by
  have hpi : Fintype.piFinset (fun _ : Fin k => S) =
      Finset.univ.filter (fun f : Fin k → Fin k => ∀ i, f i ∈ S) := by
    ext f
    simp [Fintype.mem_piFinset]
  calc
    (∑ j ∈ S, a j) ^ k = ∏ _i : Fin k, ∑ j ∈ S, a j := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = ∑ f ∈ Fintype.piFinset (fun _ : Fin k => S), ∏ i, a (f i) := by
      rw [Finset.prod_univ_sum]
    _ = ∑ f : Fin k → Fin k, if ∀ i, f i ∈ S then ∏ i, a (f i) else 0 := by
      rw [hpi, Finset.sum_filter]

theorem OMA.solution : OMA.R_arxiv_2509_07792_R2.H2 := by
  unfold OMA.R_arxiv_2509_07792_R2.H2
  constructor
  · intro k a
    have h := alternating_sum_eq_factorial_mul (fun f : Fin k → Fin k => ∏ i, a (f i))
      (∏ j, a j) (fun σ => Equiv.prod_comp σ a)
    refine Eq.trans ?_ h
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [sum_pow_eq_sum_fun]
  · intro k n
    have h := alternating_sum_eq_factorial_mul
      (fun f : Fin k → Fin k => (OMA.S_arxiv_2509_07792.leadingConstant (n ∘ f) : ℂ))
      (OMA.S_arxiv_2509_07792.leadingConstant n : ℂ) (by
        intro σ
        congr 1
        unfold OMA.S_arxiv_2509_07792.leadingConstant
        have hsum : (∑ j, (n ∘ σ) j) = ∑ j, n j := Equiv.sum_comp σ n
        have hprod : (∏ j, (((n ∘ σ) j).factorial : ℝ)) = ∏ j, ((n j).factorial : ℝ) :=
          Equiv.prod_comp σ (fun j => ((n j).factorial : ℝ))
        rw [hsum, hprod])
    convert h using 2
