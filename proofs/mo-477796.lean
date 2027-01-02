import OMAStatements.S_mo_477796

open OMA.S_mo_477796 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_477796.main := by
  intro c sq skew anti
  have push : ∀ j l, word c l * c j = (-1 : ℂ)^(l.length + l.count j) • (c j * word c l) := by
    intro j l
    induction l with
    | nil => simp [word]
    | cons i l ih =>
      rw [word, mul_assoc, ih, mul_smul_comm, ← mul_assoc]
      by_cases h : i = j <;> simp [h, anti i j, pow_add, mul_assoc]
  have adj : ∀ l, List.Nodup l → (word c l)ᴴ = (-1 : ℂ)^((l.length+1).choose 2) • word c l := by
    intro l hl
    induction l with
    | nil => simp [word]
    | cons i l ih =>
      rw [List.nodup_cons] at hl
      rw [word, conjTranspose_mul, skew, ih hl.2, smul_mul_assoc, mul_neg, push,
        List.count_eq_zero_of_not_mem hl.1]
      simp [Nat.choose_succ_succ, pow_add, smul_smul, mul_comm]
  have unit : ∀ l, (word c l)ᴴ * word c l = 1 := by
    intro l
    induction l with
    | nil => simp [word]
    | cons i l ih =>
      rw [word, conjTranspose_mul, mul_assoc, ← mul_assoc (c i)ᴴ, skew, neg_mul, sq,
        neg_neg, one_mul, ih]
  have herm : ∀ s : EvenSets, (spinWord c s)ᴴ = spinWord c s := by
    intro s
    have := card_finset_fin_le s.val
    obtain ⟨k, hk⟩ := s.2
    simp [spinWord, adj, smul_smul, hk]
    have : k < 4 := by omega
    interval_cases k <;> norm_num [phase, Nat.choose]
  have comm : ∀ (s : EvenSets) i, spinWord c s * c i =
      (if i ∈ s.val then (-1 : ℂ) else 1) • (c i * spinWord c s) := by
    intro s i
    simp [spinWord, push, pow_add, s.2.neg_one_pow, List.Nodup.count, pow_ite]
  have orth : ∀ s t : EvenSets,
      trace ((spinWord c s)ᴴ * spinWord c t) = if s = t then 8 else 0 := by
    intro s t
    split_ifs with hst
    · subst hst
      rw [spinWord, conjTranspose_smul, smul_mul_smul_comm, unit]
      unfold phase
      split <;> simp
    rw [herm]
    obtain ⟨i, hi⟩ := not_forall.1 (mt (fun h => Subtype.ext (Finset.ext h)) hst)
    generalize hX : spinWord c s * spinWord c t = X
    have hx : X * c i = -(c i * X) := by
      rw [← hX, mul_assoc, comm, mul_smul_comm, ← mul_assoc, comm, smul_mul_assoc, smul_smul,
        mul_assoc]
      by_cases h : i ∈ s.val <;> simp_all
    have h := trace_mul_comm (c i) (X * c i)
    rw [mul_assoc X, sq, hx] at h
    simp [← mul_assoc, sq] at h
    linear_combination h / 2
  have cs : ∀ a : EvenSets → ℂ, spinCoord c (∑ t, a t • spinWord c t) = a := by
    intro a
    funext s
    simp [spinCoord, Matrix.mul_sum, trace_sum, orth]
  have exp : ∀ A : SpinMatrix, A = ∑ s, spinCoord c A s • spinWord c s := by
    intro A
    obtain ⟨a, rfl⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := Fintype.linearCombination ℂ (spinWord c))
      (by simp [Module.finrank_matrix]; decide)).1 (Function.LeftInverse.injective cs) A
    rw [Fintype.linearCombination_apply, cs]
  refine ⟨herm, orth, exp, fun A a => ⟨fun h => by rw [h, cs], fun h => h ▸ exp A⟩,
    fun A hA s => ?_, fun A => by simp [spinCoord, spinWord, emptySet, phase, word]⟩
  have h := trace_conjTranspose (spinWord c s * A)
  rw [conjTranspose_mul, hA, herm, trace_mul_comm] at h
  simp [spinCoord, herm, Complex.conj_eq_iff_im.1 h.symm]
