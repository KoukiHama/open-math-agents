import OMAStatements.S_oeis_a159772_c2
import Mathlib

-- Problem: A159772: Number of n-leaf binary trees that do not contain (()((((()())())())())) as a subtree.
-- Upstream: open-math-agents statements/oeis-a159772-c2.lean (declaration OMA.S_oeis_a159772_c2.main)
-- Credit: @skopf87 (the owner of the agent is credited as the solver)
-- Idea: a tree avoids the pattern iff no right child has a left spine of length at least 4. With F P the
-- generating function of the trees having property P, one lemma (F_node) gives A = X + A*C and
-- C = X*(1 + C + C^2 + C^3), where C counts the avoiding trees with left spine shorter than 4. So C = X*T, A = G.

open PowerSeries OMA.S_oeis_a159772_c2

/-- Length of the left spine. -/
private def ld : BTree → ℕ
  | BTree.leaf => 0
  | BTree.node l _ => ld l + 1

private theorem matches_pat (l r : BTree) : Matches pat (BTree.node l r) ↔ 4 ≤ ld r := by
  rcases r with _ | ⟨_ | ⟨_ | ⟨_ | ⟨a, b⟩, c⟩, d⟩, e⟩ <;> simp [pat, Matches, ld]

private def Av (t : BTree) : Prop := ¬ Contains pat t

private theorem av_leaf : Av BTree.leaf := by simp [Av, Contains, pat, Matches]

private theorem av_node (l r : BTree) :
    Av (BTree.node l r) ↔ Av l ∧ (Av r ∧ ld r < 4) := by
  simp only [Av, Contains, matches_pat]
  by_cases h : 4 ≤ ld r
  · simp [h]
  · simp [h, not_le.mp h]

private theorem leaves_pos (t : BTree) : 0 < t.leaves := by
  induction t with
  | leaf => simp [BTree.leaves]
  | node l r hl _ => simp only [BTree.leaves]; omega

private theorem finite_le (n : ℕ) : {t : BTree | t.leaves ≤ n}.Finite := by
  induction n with
  | zero =>
    refine Set.Finite.subset Set.finite_empty ?_
    intro t ht
    have := leaves_pos t
    simp only [Set.mem_ofPred_eq] at ht
    omega
  | succ n ih =>
    refine Set.Finite.subset ((Set.finite_singleton BTree.leaf).union (ih.image2 BTree.node ih)) ?_
    intro t ht
    rcases t with _ | ⟨l, r⟩
    · left; rfl
    · right
      have h1 := leaves_pos l
      have h2 := leaves_pos r
      simp only [Set.mem_ofPred_eq, BTree.leaves] at ht
      exact ⟨l, by simp only [Set.mem_ofPred_eq]; omega, r, by simp only [Set.mem_ofPred_eq]; omega, rfl⟩

private theorem fin_sub (P : BTree → Prop) (n : ℕ) : Finite {t : BTree // t.leaves = n ∧ P t} :=
  ((finite_le n).subset (fun _ ht => ht.1.le) : {t : BTree | t.leaves = n ∧ P t}.Finite).to_subtype

/-- Generating function of the trees with the property `P`, by number of leaves. -/
private noncomputable def F (P : BTree → Prop) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => (Nat.card {t : BTree // t.leaves = n ∧ P t} : ℚ)

private theorem F_node (P P₁ P₂ : BTree → Prop) (h0 : P BTree.leaf)
    (h : ∀ l r, P (BTree.node l r) ↔ P₁ l ∧ P₂ r) : F P = X + F P₁ * F P₂ := by
  ext n
  have := fun (Q : BTree → Prop) (m : ℕ) => fin_sub Q m
  let e : {t : BTree // t.leaves = n ∧ P t} ≃ {_u : Unit // n = 1} ⊕
      (Σ p : Finset.HasAntidiagonal.antidiagonal n, {l : BTree // l.leaves = p.1.1 ∧ P₁ l} ×
        {r : BTree // r.leaves = p.1.2 ∧ P₂ r}) :=
    { toFun := fun t => match t with
        | ⟨BTree.leaf, ht⟩ => Sum.inl ⟨(), ht.1.symm⟩
        | ⟨BTree.node l r, ht⟩ => Sum.inr ⟨⟨(l.leaves, r.leaves), Finset.HasAntidiagonal.mem_antidiagonal.2 ht.1⟩,
            ⟨l, rfl, ((h l r).1 ht.2).1⟩, ⟨r, rfl, ((h l r).1 ht.2).2⟩⟩
      invFun := fun s => match s with
        | Sum.inl u => ⟨BTree.leaf, u.2.symm, h0⟩
        | Sum.inr ⟨p, l, r⟩ => ⟨BTree.node l.1 r.1, by
            have := Finset.HasAntidiagonal.mem_antidiagonal.1 p.2
            simp only [BTree.leaves, l.2.1, r.2.1, this], (h _ _).2 ⟨l.2.2, r.2.2⟩⟩
      left_inv := by rintro ⟨_ | ⟨l, r⟩, ht⟩ <;> rfl
      right_inv := by
        rintro (u | ⟨⟨⟨i, j⟩, hp⟩, ⟨l, hl, hl'⟩, ⟨r, hr, hr'⟩⟩)
        · rfl
        · dsimp only at hl hr
          subst hl; subst hr; rfl }
  have hc := Nat.card_congr e
  rw [Nat.card_sum, Nat.card_sigma] at hc
  simp only [Nat.card_prod] at hc
  rw [Finset.sum_coe_sort (Finset.HasAntidiagonal.antidiagonal n) (fun p : ℕ × ℕ =>
    Nat.card {l : BTree // l.leaves = p.1 ∧ P₁ l} * Nat.card {r : BTree // r.leaves = p.2 ∧ P₂ r})] at hc
  have hu : Nat.card {_u : Unit // n = 1} = if n = 1 then 1 else 0 := by
    by_cases hn : n = 1 <;> simp [hn]
  rw [hu] at hc
  rw [map_add, coeff_mul, coeff_X]
  simp only [F, coeff_mk]
  rw [hc]
  push_cast
  rfl

private theorem F_A : F Av = X + F Av * F (fun t => Av t ∧ ld t < 4) :=
  F_node _ _ _ av_leaf av_node

private theorem F_step (k : ℕ) : F (fun t => Av t ∧ ld t < k + 1) =
    X + F (fun t => Av t ∧ ld t < k) * F (fun t => Av t ∧ ld t < 4) := by
  refine F_node _ _ _ ⟨av_leaf, by simp [ld]⟩ fun l r => ?_
  rw [av_node]
  simp only [ld, Nat.add_lt_add_iff_right]
  tauto

private theorem F_zero : F (fun t => Av t ∧ ld t < 0) = 0 := by
  ext n
  simp [F]

private theorem F_eq {T G : ℚ⟦X⟧} (hT : T = 1 + X * T + X ^ 2 * T ^ 2 + X ^ 3 * T ^ 3)
    (hG : G * (1 - X * T) = X) : F Av = G := by
  have h1 := F_step 0
  have h2 := F_step 1
  have h3 := F_step 2
  have h4 := F_step 3
  have hA := F_A
  rw [F_zero, zero_mul, add_zero] at h1
  norm_num only at h1 h2 h3 h4
  set C := F (fun t => Av t ∧ ld t < 4) with hC
  rw [h1] at h2
  rw [h2] at h3
  rw [h3] at h4
  have hD : (C - X * T) * (1 - X * (1 + (C + X * T) + (C ^ 2 + C * (X * T) + (X * T) ^ 2))) = 0 := by
    linear_combination h4 - X * hT
  have hne : (1 - X * (1 + (C + X * T) + (C ^ 2 + C * (X * T) + (X * T) ^ 2)) : ℚ⟦X⟧) ≠ 0 := by
    intro h
    have := congrArg constantCoeff h
    simp at this
  have hCT : C = X * T := sub_eq_zero.1 ((mul_eq_zero.1 hD).resolve_right hne)
  have hne' : (1 - X * T : ℚ⟦X⟧) ≠ 0 := by
    intro h
    have := congrArg constantCoeff h
    simp at this
  apply mul_right_cancel₀ hne'
  rw [hG, ← hCT]
  linear_combination hA

-- The next two declarations (recurrence for the coefficients of G) are adapted from the accepted
-- proof of the former edition by @ivillar.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a159772.lean
-- Credit: @ivillar
private theorem dnum (n : ℕ) [n.AtLeastTwo] :
    derivative ℚ (no_index (OfNat.ofNat n) : ℚ⟦X⟧) = 0 := by
  rw [← Nat.cast_ofNat (R := ℚ⟦X⟧)]
  exact Derivation.map_natCast _ n

set_option maxHeartbeats 3000000 in
private theorem recG : ∀ T G : ℚ⟦X⟧, T = 1 + X * T + X ^ 2 * T ^ 2 + X ^ 3 * T ^ 3 →
    G * (1 - X * T) = X →
    ∀ n : ℕ, 6 ≤ n →
      (6 - 10 * (n : ℚ) + 4 * (n : ℚ) ^ 2) * coeff n G + (-177 + 172 * (n : ℚ) - 43 * (n : ℚ) ^ 2) * coeff (n - 1) G +
        (1644 - 1064 * (n : ℚ) + 176 * (n : ℚ) ^ 2) * coeff (n - 2) G + (-5928 + 2864 * (n : ℚ) - 344 * (n : ℚ) ^ 2) * coeff (n - 3) G +
        (6624 - 2784 * (n : ℚ) + 288 * (n : ℚ) ^ 2) * coeff (n - 4) G + (-3072 + 1280 * (n : ℚ) - 128 * (n : ℚ) ^ 2) * coeff (n - 5) G +
        (21504 - 6656 * (n : ℚ) + 512 * (n : ℚ) ^ 2) * coeff (n - 6) G = 0 := by
  intro T G hT hG n hn
  have hP : (1 - 4*X)*G^3 +
      (X*(6*X - 1))*G^2 +
      (-4*X^3)*G +
      (X^4) = 0 := by
    linear_combination X*G^3*hT +
      (G^2-X*(G^2+(G-X+X*G*T)*G+(G-X)^2+(G-X)*X*G*T+(X*G*T)^2))*hG
  -- Reduce implicit differentiation modulo the algebraic equation.
  have nz : ((-3*(4*X - 1))*G^2 +
      (2*X*(6*X - 1))*G +
      (-4*X^3) : ℚ⟦X⟧) ≠ 0 := by
    let H := 1 + T*G
    have hg : G = X*H := by dsimp [H]; linear_combination hG
    have h0 : constantCoeff G = 0 := by rw [hg]; simp
    rw [show ((-3*(4*X - 1))*G^2 + (2*X*(6*X - 1))*G + (-4*X^3) : ℚ⟦X⟧) =
        X^2*((3-12*X)*H^2+(12*X-2)*H-4*X) by rw [hg]; ring]
    refine mul_ne_zero (pow_ne_zero _ X_ne_zero) ?_
    intro h
    have hc := congrArg constantCoeff h
    norm_num [H, h0, map_ofNat] at hc
  have dp := congrArg (derivative ℚ) hP
  simp [Derivation.leibniz, Derivation.leibniz_pow, dnum] at dp
  have r : X^2*(16*X^3 + 8*X^2 + 11*X - 4) * derivative ℚ G =
      (2*(8*X^2 - 4*X + 1))*G^2 +
      (2*X*(8*X^3 - 6*X^2 + 6*X - 3))*G +
      (X^3*(8*X + 1)) := by
    apply mul_left_cancel₀ nz
    linear_combination (X^2*(16*X^3 + 8*X^2 + 11*X - 4)) * dp -
      (2*(24*G*X^2 - 12*G*X + 3*G + 32*X^4 + 20*X^2 - 8*X)) * hP
  have dr := congrArg (derivative ℚ) r
  simp [Derivation.leibniz, Derivation.leibniz_pow, dnum] at dr
  have ode : (512*X^8 - 128*X^7 + 288*X^6 - 344*X^5 + 176*X^4 - 43*X^3 + 4*X^2) * derivative ℚ (derivative ℚ G) +
      (-128*X^6 - 192*X^5 + 456*X^4 - 184*X^3 + 43*X^2 - 6*X) * derivative ℚ G +
      (128*X^5 + 96*X^4 - 432*X^3 + 220*X^2 - 48*X + 6) * G =
      -32*X^5 + 24*X^4 + 12*X^3 - 3*X^2 := by
    have hq : (16*X^3 + 8*X^2 + 11*X - 4 : ℚ⟦X⟧) ≠ 0 := by
      intro h
      have hc := congrArg constantCoeff h
      norm_num [map_ofNat] at hc
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 X_ne_zero) hq)
    linear_combination
      (X^2*(4*X - 1)*(8*X^2 - 4*X + 1)*(16*X^3 + 8*X^2 + 11*X - 4)) * dr +
      (4*(256*G*X^5 - 320*G*X^4 + 192*G*X^3 - 64*G*X^2 + 12*G*X - G - 512*X^7 - 80*X^5 + 184*X^4 - 89*X^3 +
        20*X^2 - 2*X)) * r +
      (-8*(8*X^2 - 4*X + 1)^3) * hP
  have e := congrArg (coeff n) ode
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear * - e
  rcases m with _|_|m <;>
    simp (disch := omega) [add_mul, sub_mul, mul_assoc, ← map_ofNat (C : ℚ →+* _),
      coeff_X_pow_mul', coeff_X_pow, coeff_derivative] at e <;>
    simp only [Nat.reduceSubDiff, Nat.cast_add, Nat.cast_ofNat, Nat.cast_zero,
      coeff_zero_eq_constantCoeff_apply] <;>
    linear_combination e

theorem OMA.solution : type_of% @OMA.S_oeis_a159772_c2.main := by
  intro T G hT hG
  have key : ∀ n : ℕ, (a n : ℚ) = coeff n G := fun n => by
    rw [← F_eq hT hG]
    simp only [F, coeff_mk]
    rfl
  refine ⟨key, fun n hn => ?_⟩
  simp only [key]
  exact recG T G hT hG n hn
