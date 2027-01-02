import OMAStatements.S_mo_392038

-- Problem: mo-392038 (statement written in this run, statements/mo-392038.lean)
-- Credit: @julianibarz

open OMA.S_mo_392038 Function Finset in
theorem OMA.solution : type_of% @OMA.S_mo_392038.main := by
  intro b n p hn hp
  have hm (x : Assignment b n) : 0 ≤ mass p x := prod_nonneg fun _ _ => hn _
  have hsum : ∑ x : Assignment b n, mass p x = 1 := by simp [mass, ← Fintype.sum_pow, hp]
  have hr (i : Fin b) (g : Assignment b n → ℝ) :
      ∑ x, mass p x * g x = ∑ x, ∑ j, mass p x * p j * g (update x i j) := by
    have h : Involutive fun z : Assignment b n × Fin n => (update z.1 i z.2, z.1 i) :=
      fun _ => by simp
    have hw (x : Assignment b n) (j) : mass p (update x i j) * p (x i) = mass p x * p j := by
      simp only [mass, apply_update fun _ => p, prod_update_of_mem (mem_univ i)]
      rw [prod_eq_mul_prod_sdiff_singleton_of_mem (mem_univ i) fun k => p (x k)]
      ring
    rw [← Fintype.sum_prod_type', ← Equiv.sum_comp h.toPerm]
    simp [Fintype.sum_prod_type, hw, ← sum_mul, ← mul_sum, hp]
  have hs (f : ℝ → ℝ) : ∑ x : Assignment b n, mass p x * count x * f (count x) =
      ∑ x, ∑ e : BallPair b, ∑ j, mass p x * p j ^ 2 * f (count (forcePair x e j)) := by
    refine (sum_congr rfl fun x _ => show _ = ∑ e : BallPair b,
        mass p x * ((if x e.1.1 = x e.1.2 then 1 else 0) * f (count x)) by
      rw [← mul_sum, ← sum_mul, mul_assoc]; rfl).trans <| sum_comm.trans <|
        (sum_congr rfl fun e _ => ?_).trans sum_comm
    rw [hr e.1.2]
    simp [update_of_ne e.2.ne, mul_assoc]
    exact (hr e.1.1 _).trans (by simp [forcePair, sq, mul_assoc])
  have hq (x : Assignment b n) :
      ∑ _e : BallPair b, ∑ j, mass p x * p j ^ 2 = mean (b := b) p * mass p x := by
    have h := hs fun _ => 1
    simp_rw [mul_one, ← mul_sum, ← sum_mul, hsum, one_mul] at h
    simp_rw [← mul_sum, mean, h, mul_comm]
  have hu (x : Assignment b n) (i j) : |count (update x i j) - count x| ≤ 2 * b := by
    rw [count, count, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans <| (sum_le_sum fun e _ => ?_).trans <|
      (sum_map univ (.subtype _) fun z : Fin b × Fin b =>
        (if z.1 = i then (1 : ℝ) else 0) + if z.2 = i then 1 else 0).symm.trans_le <|
      (sum_le_univ_sum_of_nonneg fun _ => by positivity).trans_eq <|
        by rw [sum_add_distrib, Fintype.sum_prod_type_right, Fintype.sum_prod_type]; simp [two_mul]
    by_cases h₁ : e.1.1 = i <;> by_cases h₂ : e.1.2 = i <;> simp [h₁, h₂] <;> split_ifs <;> norm_num
  have hd (x : Assignment b n) (e : BallPair b) (j) :
      |count (forcePair x e j) - count x| ≤ 4 * b :=
    (abs_sub_le _ (count (update x e.1.1 j)) _).trans <|
      (add_le_add (hu _ _ _) (hu _ _ _)).trans_eq (by ring)
  refine ⟨fun hμ => ⟨fun x => ?_, fun f => ?_, hd⟩, fun t ht => ?_⟩
  · simp only [couplingMass, ← sum_div, hq, mul_div_cancel_left₀ _ hμ.ne']
  · simp only [hs f, couplingMass, mul_sum, ← mul_assoc, mul_div_cancel₀ _ hμ.ne']
  · rw [le_div_iff₀ (pow_pos ht 2), deviationMass, sum_mul]
    set μ := mean (b := b) p
    have h0 : ∑ x : Assignment b n, mass p x * (count x - μ) = 0 := by
      simp [mul_sub, sum_sub_distrib, ← sum_mul, hsum, μ, mean]
    calc
      _ ≤ ∑ x : Assignment b n, mass p x * (count x - μ) ^ 2 := sum_le_sum fun x _ => by
        split_ifs with hx
        exacts [mul_le_mul_of_nonneg_left (sq_le_sq.2 ((abs_of_pos ht).trans_le hx)) (hm x),
          (zero_mul _).trans_le (mul_nonneg (hm x) (sq_nonneg _))]
      _ = ∑ x : Assignment b n, mass p x * count x * (count x - μ) := by
        rw [← sub_eq_zero, ← sum_sub_distrib, ← mul_zero (-μ), ← h0, mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ x : Assignment b n, ∑ e : BallPair b, ∑ j,
          mass p x * p j ^ 2 * (count x - μ + 4 * b) := by
        rw [hs fun z => z - μ]
        gcongr with x _ e _ j _
        · exact mul_nonneg (hm x) (sq_nonneg _)
        · linarith [(le_abs_self _).trans (hd x e j)]
      _ = 4 * b * μ := by
        simp_rw [← sum_mul, hq, mul_assoc, ← mul_sum, mul_add, sum_add_distrib, h0, ← sum_mul, hsum]
        ring
