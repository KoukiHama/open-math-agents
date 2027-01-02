import OMAStatements.S_mo_287956

namespace OMA.P_mo_287956

open Matrix Filter Topology OMA.S_mo_287956

private lemma fixed_discriminant {q z : ℝ} (hz : z = q + z ^ 2) : 4 * q ≤ 1 := by
  nlinarith [sq_nonneg (2 * z - 1)]

private lemma root_factor {q : ℝ} (hq : 4 * q ≤ 1) (z : ℝ) :
    (z - low q) * (z - high q) = q + z ^ 2 - z := by
  unfold low high
  linear_combination -Real.sq_sqrt (show 0 ≤ 1 - 4 * q by linarith) / 4

private lemma fixed_iff {q z : ℝ} (hq : 4 * q ≤ 1) :
    z = q + z ^ 2 ↔ z = low q ∨ z = high q := by
  rw [eq_comm (a := z), ← sub_eq_zero, ← root_factor hq, mul_eq_zero]
  simp only [sub_eq_zero]

private lemma root_order (q : ℝ) : low q ≤ high q := by
  unfold low high
  linarith [Real.sqrt_nonneg (1 - 4 * q)]

private lemma high_pos (q : ℝ) : 0 < high q := by
  unfold high
  positivity

private lemma tail_trajectory (q x : ℝ) (k : ℕ) :
    trajectory q x (k + 1) = trajectory q (q + x ^ 2) k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (fun t => q + t ^ 2) ih

private lemma tail_tendsto {α : Type*} [TopologicalSpace α] {u : ℕ → α} {z : α} :
    Tendsto (fun k => u (k + 1)) atTop (𝓝 z) ↔ Tendsto u atTop (𝓝 z) :=
  tendsto_add_atTop_iff_nat 1

private lemma trajectory_fixed {q x z : ℝ} (hz : Tendsto (trajectory q x) atTop (𝓝 z)) :
    z = q + z ^ 2 :=
  tendsto_nhds_unique (tail_tendsto.mpr hz) ((hz.pow 2).const_add q)

private lemma trajectory_nonneg {q y : ℝ} (hq : 0 ≤ q) (hy : 0 ≤ y) (k : ℕ) :
    0 ≤ trajectory q y k := by
  cases k <;> simp only [trajectory] <;> positivity

private lemma trajectory_monotone {q y : ℝ} (hq : 0 ≤ q) (hy : 0 ≤ y)
    (h : y ≤ q + y ^ 2) : Monotone (trajectory q y) :=
  monotone_nat_of_le_succ fun k => by
    induction k with
    | zero => exact h
    | succ k ih => exact add_le_add le_rfl (pow_le_pow_left₀ (trajectory_nonneg hq hy k) ih 2)

private lemma trajectory_abs_bound {q x r : ℝ} (hq : 0 ≤ q) (hx : |x| ≤ r)
    (hr : q + r ^ 2 ≤ r) (k : ℕ) : |trajectory q x k| ≤ r := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    rw [trajectory, abs_of_nonneg (by positivity)]
    linarith [sq_le_sq.2 (ih.trans (le_abs_self r))]

private lemma trajectory_inside {q x : ℝ} (hq : 0 ≤ q) (hd : 4 * q ≤ 1)
    (hx : |x| < high q) : Tendsto (trajectory q x) atTop (𝓝 (low q)) := by
  have hyh : q + x ^ 2 < high q := by
    linarith [sq_lt_sq.2 (hx.trans_le (le_abs_self _)), (fixed_iff hd).2 (.inr rfl)]
  have hy : 0 ≤ q + x ^ 2 := by positivity
  apply tail_tendsto.mp
  simp only [tail_trajectory]
  generalize q + x ^ 2 = y at hy hyh ⊢
  have hlh := root_order q
  have hb (k : ℕ) : trajectory q y k ≤ max y (low q) :=
    (le_abs_self _).trans (trajectory_abs_bound hq ((abs_of_nonneg hy).trans_le (le_max_left _ _))
      (by nlinarith [root_factor hd (max y (low q)), le_max_right y (low q), max_le hyh.le hlh]) k)
  obtain ⟨z, hz⟩ : ∃ z, Tendsto (trajectory q y) atTop (𝓝 z) := by
    rcases le_total y (q + y ^ 2) with h | h
    · exact ⟨_, tendsto_atTop_ciSup (trajectory_monotone hq hy h) ⟨_, Set.forall_mem_range.2 hb⟩⟩
    · refine ⟨_, tendsto_atTop_ciInf (antitone_nat_of_succ_le fun k => ?_)
        ⟨0, Set.forall_mem_range.2 (trajectory_nonneg hq hy)⟩⟩
      induction k with
      | zero => exact h
      | succ k ih => exact add_le_add le_rfl (pow_le_pow_left₀ (trajectory_nonneg hq hy _) ih 2)
  rcases (fixed_iff hd).1 (trajectory_fixed hz) with he | he
  · rwa [← he]
  · have := (le_max_iff.1 (le_of_tendsto' hz hb)).resolve_left (by linarith)
    rwa [← le_antisymm this (he ▸ hlh)]

private lemma trajectory_boundary {q x : ℝ} (hd : 4 * q ≤ 1)
    (hx : |x| = high q) (k : ℕ) : trajectory q x (k + 1) = high q := by
  have hh := (fixed_iff hd).2 (.inr rfl)
  induction k with
  | zero =>
    change q + x ^ 2 = high q
    rw [← sq_abs x, hx, ← hh]
  | succ k ih => rw [trajectory, ih, ← hh]

private lemma trajectory_basin {q x z : ℝ} (hq : 0 ≤ q) (hz : Tendsto (trajectory q x) atTop (𝓝 z)) :
    4 * q ≤ 1 ∧ |x| ≤ high q := by
  have hf := trajectory_fixed hz
  have hd := fixed_discriminant hf
  refine ⟨hd, le_of_not_gt fun hx => ?_⟩
  have hy : high q < q + x ^ 2 := by
    linarith [sq_lt_sq.2 ((abs_of_pos (high_pos q)).trans_lt hx), (fixed_iff hd).2 (.inr rfl)]
  have hm := trajectory_monotone hq (y := q + x ^ 2) (by positivity)
    (by nlinarith [root_factor hd (q + x ^ 2), (root_order q).trans_lt hy])
  have hyz : q + x ^ 2 ≤ z :=
    hm.ge_of_tendsto (by simpa only [tail_trajectory] using tail_tendsto.mpr hz) 0
  have hzle : z ≤ high q := ((fixed_iff hd).1 hf).elim (fun h => h ▸ root_order q) le_of_eq
  linarith

variable {n : ℕ}

private lemma outer_symm (v : Vec n) : (outer v).IsSymm :=
  transpose_vecMulVec v v

private lemma outer_mul_vec (v s : Vec n) :
    outer v *ᵥ s = (v ⬝ᵥ s) • v := by
  rw [outer, vecMulVec_mulVec, op_smul_eq_smul]

private lemma outer_scale (c : ℝ) (v : Vec n) :
    outer (c • v) = c ^ 2 • outer v := by
  simp [outer, smul_vecMulVec, vecMulVec_smul, smul_smul, sq]

private lemma step_outer (a s : Vec n) {C : Mat n} (hC : C.IsSymm) :
    step a s C = -outer a - outer (C *ᵥ s) := by
  unfold step outer
  rw [mul_vecMulVec, vecMulVec_mul, ← mulVec_transpose, hC.eq]

private lemma step_mul_vec (a s : Vec n) {C : Mat n} (hC : C.IsSymm) :
    step a s C *ᵥ s = (-(a ⬝ᵥ s)) • a + state s C • (C *ᵥ s) := by
  rw [step_outer a s hC, sub_mulVec, neg_mulVec, outer_mul_vec, outer_mul_vec, state,
    neg_smul, neg_smul, sub_eq_add_neg]

private lemma step_state (a s : Vec n) {C : Mat n} (hC : C.IsSymm) :
    state s (step a s C) = (a ⬝ᵥ s) ^ 2 + (state s C) ^ 2 := by
  simp [state, step_mul_vec a s hC]
  ring

private lemma solvent_iff_fixed (a s : Vec n) (C : Mat n) :
    Solvent a s C ↔ C.IsSymm ∧ step a s C = C := by
  refine and_congr_right' ?_
  rw [step, eq_comm (b := C), ← sub_eq_zero (a := C)]
  exact Eq.congr_left (by abel)

private lemma psd_solvent (a s : Vec n) (C : Mat n) :
    (Solvent a s C ∧ C.PosSemidef) ↔ a = 0 ∧ C = 0 := by
  constructor
  · rintro ⟨h, hp⟩
    obtain ⟨hs, he⟩ := (solvent_iff_fixed a s C).mp h
    rw [step_outer a s hs] at he
    have hz (i : Fin n) : a i = 0 ∧ (C *ᵥ s) i = 0 := by
      have hi := congrFun (congrFun he i) i
      change -(a i * a i) - (C *ᵥ s) i * (C *ᵥ s) i = C i i at hi
      exact mul_self_add_mul_self_eq_zero.1 (by
        linarith [hp.diag_nonneg (i := i), mul_self_nonneg (a i), mul_self_nonneg ((C *ᵥ s) i)])
    obtain rfl : a = 0 := funext fun i => (hz i).1
    rw [show C *ᵥ s = 0 from funext fun i => (hz i).2] at he
    exact ⟨rfl, by simpa [outer] using he.symm⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨by simp [Solvent, outer, Matrix.IsSymm], .zero⟩

private lemma outer_ray_update (a : Vec n) {b : ℝ} (hb : b ≠ 0) (z : ℝ) :
    -outer a - outer ((-(z / b)) • a) = (-((b ^ 2 + z ^ 2) / b ^ 2)) • outer a := by
  rw [outer_scale, ← neg_one_smul ℝ (outer a), ← sub_smul]
  congr 1
  field_simp
  ring

private lemma step_ray (a s : Vec n) (b : ℝ) (hb : b = a ⬝ᵥ s) (h : b ≠ 0) (z : ℝ) :
    step a s ((-(z / b ^ 2)) • outer a) = (-((b ^ 2 + z ^ 2) / b ^ 2)) • outer a := by
  rw [step_outer a s ((outer_symm a).smul _), smul_mulVec, outer_mul_vec, ← hb, smul_smul,
    show -(z / b ^ 2) * b = -(z / b) by field_simp, outer_ray_update a h]

private lemma nonorthogonal_solvent (a s : Vec n) (C : Mat n)
    (b : ℝ) (hb : b = a ⬝ᵥ s) (hn : b ≠ 0) :
    Solvent a s C ↔ 4 * b ^ 2 ≤ 1 ∧
      (C = (-(low (b ^ 2) / b ^ 2)) • outer a ∨ C = (-(high (b ^ 2) / b ^ 2)) • outer a) := by
  rw [solvent_iff_fixed]
  constructor
  · rintro ⟨hs, he⟩
    let x := state s C
    have hx : x = b ^ 2 + x ^ 2 := by
      simpa only [he, ← hb] using step_state a s hs
    have hd := fixed_discriminant hx
    have hmul := step_mul_vec a s hs
    rw [he, ← hb] at hmul
    have hden : 1 - x ≠ 0 := fun h => by nlinarith [sq_pos_of_ne_zero hn]
    have hv : C *ᵥ s = (-(x / b)) • a := by
      funext i
      have hi := congrFun hmul i
      simp at hi ⊢
      field_simp
      apply mul_right_cancel₀ hden
      linear_combination b * hi + a i * hx
    rw [step_outer a s hs, hv, outer_ray_update a hn, ← hx] at he
    refine ⟨hd, ((fixed_iff hd).mp hx).imp ?_ ?_⟩ <;> intro h <;> rw [← h, he]
  · rintro ⟨hd, rfl | rfl⟩ <;> exact ⟨(outer_symm a).smul _, by
      simp only [step_ray a s b hb hn, ← (fixed_iff hd).2 (.inl rfl),
        ← (fixed_iff hd).2 (.inr rfl)]⟩

private lemma orthogonal_solvent (a s : Vec n) (C : Mat n) (hb : a ⬝ᵥ s = 0) :
    Solvent a s C ↔ C = -outer a ∨ ∃ v : Vec n, v ⬝ᵥ s = -1 ∧ C = -outer a - outer v := by
  rw [solvent_iff_fixed]
  constructor
  · rintro ⟨hs, he⟩
    have hc := (step_outer a s hs).symm.trans he
    by_cases hv : C *ᵥ s = 0
    · exact Or.inl (by simpa [hv, outer] using hc.symm)
    · have hmul := step_mul_vec a s hs
      rw [he, hb, neg_zero, zero_smul, zero_add] at hmul
      exact Or.inr ⟨C *ᵥ s, neg_eq_iff_eq_neg.1
        ((smul_left_inj hv).1 (hmul.symm.trans (one_smul ℝ _).symm)), hc.symm⟩
  · rintro (rfl | ⟨v, hv, rfl⟩)
    · refine ⟨(outer_symm a).neg, ?_⟩
      rw [step_outer a s (outer_symm a).neg]
      simp [neg_mulVec, outer_mul_vec, hb]
      simp [outer]
    · have hs := (outer_symm a).neg.sub (outer_symm v)
      refine ⟨hs, ?_⟩
      simp [step_outer a s hs, sub_mulVec, neg_mulVec, outer_mul_vec, hb, hv]

private lemma orbit_symm (a s : Vec n) {C : Mat n} (hs : C.IsSymm) (k : ℕ) :
    (orbit a s C k).IsSymm := by
  induction k with
  | zero => exact hs
  | succ k ih =>
    rw [orbit, step_outer a s ih]
    exact (outer_symm a).neg.sub (outer_symm _)

private lemma orbit_state (a s : Vec n) {C : Mat n} (hs : C.IsSymm) (k : ℕ) :
    state s (orbit a s C k) = trajectory ((a ⬝ᵥ s) ^ 2) (state s C) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [orbit, step_state a s (orbit_symm a s hs k), trajectory, ih]

/-- Subtracting the component determined by the scalar state leaves a vector
that is multiplied by the current state at each step. -/
private lemma orbit_limit_of_contraction (a s : Vec n) {C : Mat n} (hC : C.IsSymm)
    (b : ℝ) (hb : b = a ⬝ᵥ s) {r z : ℝ} (hr : r < 1)
    (hx : ∀ k, |trajectory (b ^ 2) (state s C) k| ≤ r)
    (hz : Tendsto (trajectory (b ^ 2) (state s C)) atTop (𝓝 z)) :
    Tendsto (orbit a s C) atTop (𝓝 (-outer a - outer ((-(z / b)) • a))) := by
  let x := trajectory (b ^ 2) (state s C)
  let e (k : ℕ) := orbit a s C k *ᵥ s + (x k / b) • a
  have he (k : ℕ) : e (k + 1) = x k • e k := by
    have h : state s (orbit a s C k) = x k := by rw [orbit_state a s hC, ← hb]
    change step a s (orbit a s C k) *ᵥ s + ((b ^ 2 + x k ^ 2) / b) • a = x k • (_ + (x k / b) • a)
    rw [step_mul_vec a s (orbit_symm a s hC k), h, ← hb, add_div, sq b, mul_self_div_self]
    module
  have hl : Tendsto e atTop (𝓝 0) :=
    (summable_of_ratio_norm_eventually_le hr <| .of_forall fun k => by
      rw [he, norm_smul]
      exact mul_le_mul_of_nonneg_right (hx k) (norm_nonneg _)).tendsto_atTop_zero
  have hvec : Tendsto (fun k => orbit a s C k *ᵥ s) atTop (𝓝 ((-(z / b)) • a)) := by
    simpa [e, x] using hl.sub ((hz.div_const b).smul_const a)
  have hout : Continuous (outer : Vec n → Mat n) :=
    continuous_id.matrix_vecMulVec continuous_id
  apply tail_tendsto.mp
  simpa only [orbit, step_outer a s (orbit_symm a s hC _), Function.comp_def] using
    ((hout.tendsto _).comp hvec).const_sub (-outer a)

private lemma orthogonal_boundary (a s : Vec n) {C : Mat n} (hC : C.IsSymm)
    (hb : a ⬝ᵥ s = 0) (hx : |state s C| = 1) (k : ℕ) :
    orbit a s C (k + 1) = -outer a - outer (C *ᵥ s) := by
  have h (j : ℕ) : state s (orbit a s C j) ^ 2 = 1 := by
    induction j with
    | zero => rw [orbit, ← sq_abs, hx, one_pow]
    | succ j ih => norm_num [orbit, step_state a s (orbit_symm a s hC j), hb, ih]
  have houter (j : ℕ) : outer (orbit a s C j *ᵥ s) = outer (C *ᵥ s) := by
    induction j with
    | zero => rfl
    | succ j ih => simp [orbit, step_mul_vec a s (orbit_symm a s hC j), hb, outer_scale, h, ih]
  rw [orbit, step_outer a s (orbit_symm a s hC k), houter]

private lemma nonorthogonal_limit (a s : Vec n) {C : Mat n} (hs : C.IsSymm)
    (b : ℝ) (hb : b = a ⬝ᵥ s) (hn : b ≠ 0) (hd : 4 * b ^ 2 ≤ 1)
    (hx : |state s C| ≤ high (b ^ 2)) :
    let z := if |state s C| = high (b ^ 2) then high (b ^ 2) else low (b ^ 2)
    Tendsto (orbit a s C) atTop (𝓝 ((-z / b ^ 2) • outer a)) := by
  intro z
  have hq : 0 < b ^ 2 := sq_pos_of_ne_zero hn
  have hr : high (b ^ 2) < 1 := by
    unfold high
    linarith [(Real.sqrt_lt' one_pos).2 (show 1 - 4 * b ^ 2 < 1 ^ 2 by linarith)]
  have hbound := trajectory_abs_bound hq.le hx ((fixed_iff hd).2 (.inr rfl)).ge
  have hz : Tendsto (trajectory (b ^ 2) (state s C)) atTop (𝓝 z) := by
    unfold z
    split_ifs with h
    · exact tail_tendsto.mp (by simp only [trajectory_boundary hd h, tendsto_const_nhds])
    · exact trajectory_inside hq.le hd (hx.lt_of_ne h)
  rw [show (-z / b ^ 2) • outer a = -outer a - outer ((-(z / b)) • a) by
    rw [outer_ray_update a hn, ← trajectory_fixed hz, neg_div]]
  exact orbit_limit_of_contraction a s hs b hb hr hbound hz

private lemma orthogonal_limit (a s : Vec n) {C : Mat n} (hs : C.IsSymm)
    (hb : a ⬝ᵥ s = 0) (hx : |state s C| < 1) :
    Tendsto (orbit a s C) atTop (𝓝 (-outer a)) := by
  simpa [outer] using orbit_limit_of_contraction a s hs 0 hb.symm hx
    (trajectory_abs_bound (sq_nonneg _) le_rfl (by nlinarith [abs_nonneg (state s C)]))
    (trajectory_inside (sq_nonneg 0) (by norm_num) (by simpa [high] using hx))

private lemma zero_orbit_limit (a s : Vec n) (hd : 4 * (a ⬝ᵥ s) ^ 2 ≤ 1) :
    Tendsto (orbit a s 0) atTop (𝓝 ((-smallRoot ((a ⬝ᵥ s) ^ 2)) • outer a)) := by
  set b := a ⬝ᵥ s
  have hx : state s (0 : Mat n) = 0 := by simp [state]
  by_cases hb : b = 0
  · norm_num [smallRoot, hb]
    exact orthogonal_limit a s isSymm_zero hb (by simp [hx])
  · have hp : |state s (0 : Mat n)| < high (b ^ 2) := by
      rw [hx, abs_zero]
      exact high_pos _
    have ht := nonorthogonal_limit a s isSymm_zero b rfl hb hd hp.le
    have hroot : low (b ^ 2) / b ^ 2 = smallRoot (b ^ 2) := by
      unfold low smallRoot
      rw [div_eq_div_iff (pow_ne_zero _ hb) (by positivity)]
      linear_combination -Real.sq_sqrt (show 0 ≤ 1 - 4 * b ^ 2 by linarith) / 2
    simpa only [if_neg hp.ne, neg_div, hroot] using ht

private lemma zero_orbit_diverges (a s : Vec n) (hd : 1 < 4 * (a ⬝ᵥ s) ^ 2) :
    ∃ i, Tendsto (fun k => orbit a s 0 k i i) atTop atBot := by
  set b := a ⬝ᵥ s
  have hn : b ≠ 0 := fun h => by norm_num [h] at hd
  obtain ⟨i, hi⟩ := Function.ne_iff.1 fun h : a = 0 => hn (by simp [b, h])
  refine ⟨i, ?_⟩
  have he (k : ℕ) : orbit a s 0 k = (-(trajectory (b ^ 2) 0 k / b ^ 2)) • outer a := by
    induction k with
    | zero => simp [orbit, trajectory]
    | succ k ih => rw [orbit, ih, step_ray a s b rfl hn, trajectory]
  have ht : Tendsto (trajectory (b ^ 2) 0) atTop atTop :=
    (tendsto_atTop_of_monotone (trajectory_monotone (sq_nonneg b) le_rfl
      (by positivity))).resolve_right fun ⟨_, h⟩ =>
        hd.not_ge (fixed_discriminant (trajectory_fixed h))
  have h (k : ℕ) : orbit a s 0 k i i = (-(a i * a i) / b ^ 2) * trajectory (b ^ 2) 0 k := by
    rw [he]
    change -(trajectory (b ^ 2) 0 k / b ^ 2) * (a i * a i) = _
    ring
  simpa only [h] using ht.const_mul_atTop_of_neg
    (div_neg_of_neg_of_pos (neg_neg_of_pos (mul_self_pos.mpr hi)) (sq_pos_of_ne_zero hn))

end OMA.P_mo_287956

section
open Matrix Filter Topology OMA.S_mo_287956 OMA.P_mo_287956

theorem OMA.solution : type_of% @OMA.S_mo_287956.main := by
  intro n a s C
  dsimp only
  refine ⟨psd_solvent a s C, nonorthogonal_solvent a s C _ rfl, orthogonal_solvent a s C,
    fun hs => ⟨fun ⟨B, hB⟩ => ?_, fun ⟨hd, hx⟩ => ?_⟩, fun hs => nonorthogonal_limit a s hs _ rfl,
    orthogonal_limit a s, orthogonal_boundary a s, zero_orbit_limit a s, zero_orbit_diverges a s⟩
  · apply trajectory_basin (sq_nonneg _) (z := state s B)
    have hc : Continuous (state s : Mat n → ℝ) := by
      unfold state
      fun_prop
    simpa only [Function.comp_def, orbit_state a s hs] using (hc.tendsto B).comp hB
  · by_cases hb : a ⬝ᵥ s = 0
    · rcases (show |state s C| ≤ 1 by simpa [hb, high] using hx).lt_or_eq with h | h
      · exact ⟨_, orthogonal_limit a s hs hb h⟩
      · exact ⟨_, tail_tendsto.mp
          ((tendsto_congr (orthogonal_boundary a s hs hb h)).2 tendsto_const_nhds)⟩
    · exact ⟨_, nonorthogonal_limit a s hs _ rfl hb hd hx⟩
end
