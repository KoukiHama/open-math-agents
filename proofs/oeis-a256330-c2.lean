import OMAStatements.S_oeis_a256330_c2
import Mathlib

namespace KB256330
open OMA.S_oeis_a256330_c2 Filter

/-! ### small values -/

instance {N : ℕ} (p : Equiv.Perm (Fin N)) (i j : Fin N) : Decidable (Cross p i j) := by
  unfold Cross; infer_instance
instance {N : ℕ} (p : Equiv.Perm (Fin N)) : Decidable (TwoSided p) := by
  unfold TwoSided; infer_instance

lemma count0 : count 0 = 1 := by
  rw [count, Nat.card_eq_fintype_card]; decide +kernel
lemma count1 : count 1 = 1 := by
  rw [count, Nat.card_eq_fintype_card]; decide +kernel
lemma count3 : count 3 = 14 := by
  rw [count, Nat.card_eq_fintype_card]; decide +kernel

/-! ### upper bound: a matching with its colouring is a word in four letters -/

lemma step {N : ℕ} {p r : Equiv.Perm (Fin N)} {c d : Fin N → Bool}
    (hp : ∀ i, p (p i) = i) (hr : ∀ i, r (r i) = i ∧ r i ≠ i)
    (hc : ∀ i j, Cross p i j → c i ≠ c j) (h1 : ∀ i, i < p i ↔ i < r i)
    (h2 : ∀ i, c (min i (p i)) = d (min i (r i))) (i : Fin N) (hi : p i < i)
    (ih : ∀ j < i, p j < j → p j = r j) : ¬ p i < r i := by
  intro hlt
  have hri : r i < i := lt_of_le_of_ne
    (not_lt.1 (fun h => absurd ((h1 i).2 h) (not_lt.2 hi.le))) (hr i).2
  have ho : r i < p (r i) := (h1 (r i)).2 (by rw [(hr i).1]; exact hri)
  have hc1 : c (p i) = d (r i) := by
    have := h2 i
    rwa [min_eq_right hi.le, min_eq_right hri.le] at this
  have hc2 : c (r i) = d (r i) := by
    have := h2 (r i)
    rwa [min_eq_left ho.le, (hr i).1, min_eq_left hri.le] at this
  rcases lt_trichotomy (p (r i)) i with h | h | h
  · have h3 := ih _ h (by rw [hp]; exact ho)
    rw [hp] at h3
    have h4 := (hr (p (r i))).1
    rw [← h3] at h4
    exact absurd (h4.symm.trans (hr i).1) h.ne
  · have h3 := hp (r i)
    rw [h] at h3
    exact absurd h3 hlt.ne
  · exact hc (p i) (r i) (Or.inl ⟨hlt, by rw [hp]; exact hri, by rw [hp]; exact h⟩)
      (hc1.trans hc2.symm)

lemma unique {N : ℕ} {p r : Equiv.Perm (Fin N)} {c d : Fin N → Bool}
    (hp : ∀ i, p (p i) = i ∧ p i ≠ i) (hr : ∀ i, r (r i) = i ∧ r i ≠ i)
    (hc : ∀ i j, Cross p i j → c i ≠ c j) (hd : ∀ i j, Cross r i j → d i ≠ d j)
    (h1 : ∀ i, i < p i ↔ i < r i)
    (h2 : ∀ i, c (min i (p i)) = d (min i (r i))) : p = r := by
  have key : ∀ i, p i < i → p i = r i := by
    intro i
    induction i using WellFoundedLT.induction with
    | _ i ih =>
      intro hi
      have hri : r i < i := lt_of_le_of_ne
        (not_lt.1 (fun h => absurd ((h1 i).2 h) (not_lt.2 hi.le))) (hr i).2
      refine le_antisymm (not_lt.1 ?_) (not_lt.1 ?_)
      · refine step (fun i => (hr i).1) hp hd (fun i => (h1 i).symm) (fun i => (h2 i).symm) i hri ?_
        intro j hj hj2
        refine (ih j hj (lt_of_le_of_ne (not_lt.1 (fun h => ?_)) (hp j).2)).symm
        exact absurd ((h1 j).1 h) (not_lt.2 hj2.le)
      · exact step (fun i => (hp i).1) hr hc h1 h2 i hi ih
  ext1 i
  rcases lt_or_gt_of_ne (hp i).2 with h | h
  · exact key i h
  · have h3 := key (p i) (by rw [(hp i).1]; exact h)
    rw [(hp i).1] at h3
    have h4 := (hr (p i)).1
    rw [← h3] at h4
    exact h4.symm

lemma upper (n : ℕ) : count n ≤ 16 ^ n := by
  classical
  choose c hc using fun p : {p : Equiv.Perm (Fin (2 * n)) // TwoSided p} => p.2.2
  let F : {p : Equiv.Perm (Fin (2 * n)) // TwoSided p} → (Fin (2 * n) → Bool × Bool) :=
    fun p i => (decide (i < p.1 i), c p (min i (p.1 i)))
  have hF : Function.Injective F := by
    intro p r h
    have h3 := fun i => congrFun h i
    simp only [F, Prod.mk.injEq, decide_eq_decide] at h3
    exact Subtype.ext (unique p.2.1 r.2.1 (hc p) (hc r) (fun i => (h3 i).1) (fun i => (h3 i).2))
  have h := Nat.card_le_card_of_injective F hF
  have h4 : Nat.card (Fin (2 * n) → Bool × Bool) = 16 ^ n := by
    rw [Nat.card_eq_fintype_card]; simp [pow_mul]
  rw [h4] at h
  exact h

/-! ### concatenation -/

def glue (m n : ℕ) : Fin (2 * m) ⊕ Fin (2 * n) ≃ Fin (2 * (m + n)) :=
  finSumFinEquiv.trans (finCongr (by ring))

lemma glue_l (m n : ℕ) (x : Fin (2 * m)) : (glue m n (Sum.inl x)).val = x.val := by simp [glue]
lemma glue_r (m n : ℕ) (x : Fin (2 * n)) : (glue m n (Sum.inr x)).val = 2 * m + x.val := by
  simp [glue]

def cat {m n : ℕ} (p : Equiv.Perm (Fin (2 * m))) (r : Equiv.Perm (Fin (2 * n))) :
    Equiv.Perm (Fin (2 * (m + n))) := (glue m n).permCongr (Equiv.Perm.sumCongr p r)

lemma cat_l {m n : ℕ} (p : Equiv.Perm (Fin (2 * m))) (r : Equiv.Perm (Fin (2 * n))) (x) :
    cat p r (glue m n (Sum.inl x)) = glue m n (Sum.inl (p x)) := by simp [cat]
lemma cat_r {m n : ℕ} (p : Equiv.Perm (Fin (2 * m))) (r : Equiv.Perm (Fin (2 * n))) (x) :
    cat p r (glue m n (Sum.inr x)) = glue m n (Sum.inr (r x)) := by simp [cat]

lemma cat_two {m n : ℕ} {p : Equiv.Perm (Fin (2 * m))} {r : Equiv.Perm (Fin (2 * n))}
    (hp : TwoSided p) (hr : TwoSided r) : TwoSided (cat p r) := by
  obtain ⟨hp, c, hc⟩ := hp
  obtain ⟨hr, d, hd⟩ := hr
  refine ⟨fun i => ?_, fun i => Sum.elim c d ((glue m n).symm i), fun i j => ?_⟩
  · obtain ⟨x | x, rfl⟩ := (glue m n).surjective i
    · rw [cat_l, cat_l, (hp x).1]
      exact ⟨rfl, fun h => (hp x).2 (Sum.inl_injective ((glue m n).injective h))⟩
    · rw [cat_r, cat_r, (hr x).1]
      exact ⟨rfl, fun h => (hr x).2 (Sum.inr_injective ((glue m n).injective h))⟩
  · obtain ⟨x | x, rfl⟩ := (glue m n).surjective i <;>
      obtain ⟨y | y, rfl⟩ := (glue m n).surjective j <;>
      simp only [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, Cross, cat_l, cat_r,
        Fin.lt_def, glue_l, glue_r]
    · exact fun h => hc x y h
    · intro h
      have := x.2; have := (p x).2; omega
    · intro h
      have := y.2; have := (p y).2; omega
    · intro h
      apply hd x y
      simp only [Cross, Fin.lt_def]; omega

lemma super (m n : ℕ) : count m * count n ≤ count (m + n) := by
  rw [count, count, ← Nat.card_prod]
  refine Nat.card_le_card_of_injective
    (fun x => (⟨cat x.1.1 x.2.1, cat_two x.1.2 x.2.2⟩ :
      {p : Equiv.Perm (Fin (2 * (m + n))) // TwoSided p})) ?_
  rintro ⟨⟨p, hp⟩, ⟨r, hr⟩⟩ ⟨⟨p', hp'⟩, ⟨r', hr'⟩⟩ h
  have h1 : cat p r = cat p' r' := congrArg Subtype.val h
  have h2 := Equiv.Perm.sumCongrHom_injective (a₁ := (p, r)) (a₂ := (p', r'))
    ((glue m n).permCongr.injective h1)
  simp only [Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  rfl

lemma pos (n : ℕ) : 1 ≤ count n := by
  induction n with
  | zero => rw [count0]
  | succ n ih =>
    have := super n 1
    rw [count1, mul_one] at this
    omega

/-! ### the limit -/

noncomputable def u (n : ℕ) : ℝ := - Real.log (count n)

lemma cpos (n : ℕ) : (0 : ℝ) < count n := by exact_mod_cast pos n

lemma sub_u : Subadditive u := by
  intro m n
  have h : (count m : ℝ) * count n ≤ count (m + n) := by exact_mod_cast super m n
  have h1 := Real.log_le_log (mul_pos (cpos m) (cpos n)) h
  rw [Real.log_mul (cpos m).ne' (cpos n).ne'] at h1
  simp only [u]; linarith

lemma log_le (n : ℕ) : Real.log (count n) ≤ n * Real.log 16 := by
  rw [← Real.log_pow]
  exact Real.log_le_log (cpos n) (by exact_mod_cast upper n)

lemma low (n : ℕ) : - Real.log 16 ≤ u n / n := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · simp; exact Real.log_nonneg (by norm_num)
  · have h2 : (0 : ℝ) < n := by exact_mod_cast h
    rw [le_div_iff₀ h2, u]
    linarith [log_le n]

lemma bdd : BddBelow (Set.range fun n : ℕ => u n / n) :=
  ⟨- Real.log 16, by rintro _ ⟨n, rfl⟩; exact low n⟩

end KB256330

open KB256330 OMA.S_oeis_a256330_c2 Filter in
theorem OMA.solution : type_of% @OMA.S_oeis_a256330_c2.main := by
  have hlim := sub_u.tendsto_lim bdd
  set L := sub_u.lim with hL
  have hbound : ∀ n, (count n : ℝ) ≤ Real.exp (-L) ^ n := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | h
    · rw [count0]; simp
    · have h1 := sub_u.lim_le_div bdd h.ne'
      have h2 : (0 : ℝ) < n := by exact_mod_cast h
      rw [← hL, le_div_iff₀ h2, u] at h1
      rw [← Real.exp_nat_mul, ← Real.log_le_iff_le_exp (cpos n)]
      linarith
  have hroot : Tendsto (fun n : ℕ => (count n : ℝ) ^ (1 / (n : ℝ))) atTop (nhds (Real.exp (-L))) := by
    refine ((Real.continuous_exp.tendsto _).comp hlim.neg).congr (fun n => ?_)
    rw [Real.rpow_def_of_pos (cpos n)]
    simp only [Function.comp, u]
    congr 1; ring
  refine ⟨Real.exp (-L), Real.exp_pos _, ?_, ?_, hroot, hbound, fun t ht0 ht => ?_, fun t ht hs => ?_⟩
  · have := hbound 3
    rw [count3] at this; exact_mod_cast this
  · rw [← Real.le_log_iff_exp_le (by norm_num)]
    have := ge_of_tendsto' hlim low
    linarith
  · have h1 : t * Real.exp (-L) < 1 := by rwa [lt_div_iff₀ (Real.exp_pos _)] at ht
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (cpos n).le (pow_nonneg ht0 n)) (fun n => ?_)
      (summable_geometric_of_lt_one (mul_nonneg ht0 (Real.exp_pos _).le) h1)
    rw [mul_pow, mul_comm]
    exact mul_le_mul_of_nonneg_left (hbound n) (pow_nonneg ht0 n)
  · have ht0 : 0 < t := lt_trans (by positivity) ht
    have h1 : 1 / t < Real.exp (-L) := by
      rw [div_lt_iff₀ (Real.exp_pos _)] at ht
      rw [div_lt_iff₀ ht0]; linarith
    have h2 := hs.tendsto_atTop_zero.eventually (gt_mem_nhds one_pos)
    obtain ⟨n, h3, h4, h5⟩ := (h2.and ((hroot.eventually (lt_mem_nhds h1)).and
      (eventually_ge_atTop 1))).exists
    have h6 : (1 / t) ^ n < count n := by
      have h7 := pow_lt_pow_left₀ h4 (by positivity) (show n ≠ 0 by omega)
      rwa [one_div (n : ℝ), Real.rpow_inv_natCast_pow (cpos n).le (by omega)] at h7
    rw [one_div, inv_pow, inv_lt_iff_one_lt_mul₀ (pow_pos ht0 n)] at h6
    linarith
