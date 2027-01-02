import OMAStatements.S_oeis_a126180_c3

/-!
Proof of `OMA.S_oeis_a126180_c3.main`.

The tree, branch, and sequence definitions come from `oeis-a126180-c2`.
The combinatorial part proves the generating-function equations for the counts of hex trees,
binary vertices, and branches by decomposing `{t : HexTree | t.edges = n}` inductively.
The recurrence part adapts the logarithmic-derivative ODE method from `oeis-a126180` and extracts
coefficient `k + 4` of the resulting second-order differential equation to cover all `n >= 3`.
-/

namespace OMA.P_oeis_a126180_c3

open PowerSeries OMA.S_oeis_a126180_c3
open scoped Classical

noncomputable abbrev D := d⁄dX ℚ

lemma finite_edges : ∀ n : ℕ, ({t : HexTree | t.edges = n}).Finite := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 =>
      have h0 : {t : HexTree | t.edges = 0} = {HexTree.leaf} := by
        ext t
        cases t <;> simp [HexTree.edges]
      rw [h0]
      exact Set.finite_singleton _
    | 1 =>
      have h1 : {t : HexTree | t.edges = 1} =
          ⋃ d : Fin 3, (HexTree.one d) '' {t : HexTree | t.edges = 0} := by
        ext t
        cases t <;> simp [HexTree.edges]
      rw [h1]
      exact Set.finite_iUnion fun _ => (ih 0 (by omega)).image _
    | n + 2 =>
      have h2 : {t : HexTree | t.edges = n + 2} =
          (⋃ d : Fin 3, (HexTree.one d) '' {t : HexTree | t.edges = n + 1}) ∪
          (⋃ p ∈ (Finset.HasAntidiagonal.antidiagonal n : Set (ℕ × ℕ)),
            (fun q : HexTree × HexTree => HexTree.two q.1 q.2) ''
              ({l : HexTree | l.edges = p.1} ×ˢ {r : HexTree | r.edges = p.2})) := by
        ext t
        cases t with
        | leaf => simp [HexTree.edges]
        | one d s => simp [HexTree.edges]
        | two l r =>
          simp only [Set.mem_ofPred_eq, HexTree.edges, Set.mem_union, Set.mem_iUnion,
            Set.mem_image, reduceCtorEq, and_false, exists_false, false_or, Finset.mem_coe,
            Finset.HasAntidiagonal.mem_antidiagonal, Set.mem_prod, Prod.exists, HexTree.two.injEq]
          constructor
          · intro h
            exact ⟨l.edges, r.edges, by omega, l, r, ⟨rfl, rfl⟩, rfl, rfl⟩
          · rintro ⟨i, j, hij, l', r', ⟨rfl, rfl⟩, rfl, rfl⟩
            omega
      rw [h2]
      refine (Set.finite_iUnion fun _ => (ih (n + 1) (by omega)).image _).union ?_
      refine (Finset.HasAntidiagonal.antidiagonal n).finite_toSet.biUnion fun p hp => ?_
      have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_coe.mp hp)
      exact ((ih p.1 (by omega)).prod (ih p.2 (by omega))).image _

noncomputable def trees (n : ℕ) : Finset HexTree := (finite_edges n).toFinset

lemma mem_trees {n : ℕ} {t : HexTree} : t ∈ trees n ↔ t.edges = n :=
  Set.Finite.mem_toFinset _

lemma a_eq_sum (n : ℕ) : a n = ∑ t ∈ trees n, t.branches := by
  unfold a trees
  rw [finsum_mem_eq_finite_toFinset_sum _ (finite_edges n)]

lemma trees_zero : trees 0 = {HexTree.leaf} := by
  ext t
  rw [mem_trees, Finset.mem_singleton]
  cases t <;> simp [HexTree.edges]

lemma trees_one :
    trees 1 = Finset.univ.biUnion (fun d : Fin 3 => (trees 0).image (HexTree.one d)) := by
  ext t
  simp only [mem_trees, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, true_and]
  cases t <;> simp [HexTree.edges]

lemma trees_add_two (n : ℕ) :
    trees (n + 2) =
      (Finset.univ.biUnion (fun d : Fin 3 => (trees (n + 1)).image (HexTree.one d))) ∪
      ((Finset.HasAntidiagonal.antidiagonal n).biUnion fun p =>
        (trees p.1 ×ˢ trees p.2).image (fun q => HexTree.two q.1 q.2)) := by
  ext t
  simp only [mem_trees, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
    Finset.mem_image, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_product, true_and,
    Prod.exists]
  cases t with
  | leaf => simp [HexTree.edges]
  | one d s => simp [HexTree.edges]
  | two l r =>
    simp only [HexTree.edges, reduceCtorEq, and_false, exists_false, false_or, HexTree.two.injEq]
    constructor
    · intro h
      exact ⟨l.edges, r.edges, by omega, l, r, ⟨rfl, rfl⟩, rfl, rfl⟩
    · rintro ⟨i, j, hij, l', r', ⟨rfl, rfl⟩, rfl, rfl⟩
      omega

lemma sum_one_biUnion (m : ℕ) (f : HexTree → ℕ) :
    ∑ t ∈ Finset.univ.biUnion (fun d : Fin 3 => (trees m).image (HexTree.one d)), f t =
      ∑ d : Fin 3, ∑ s ∈ trees m, f (HexTree.one d s) := by
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_image]
    intro x _ y _ hxy
    exact (HexTree.one.inj hxy).2
  · intro d₁ _ d₂ _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro t ht₁ ht₂
    rcases Finset.mem_image.mp ht₁ with ⟨s₁, _, rfl⟩
    rcases Finset.mem_image.mp ht₂ with ⟨s₂, _, h⟩
    exact hne (HexTree.one.inj h).1.symm

lemma sum_two_biUnion (n : ℕ) (f : HexTree → ℕ) :
    ∑ t ∈ (Finset.HasAntidiagonal.antidiagonal n).biUnion (fun p =>
        (trees p.1 ×ˢ trees p.2).image (fun q => HexTree.two q.1 q.2)), f t =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        ∑ l ∈ trees p.1, ∑ r ∈ trees p.2, f (HexTree.two l r) := by
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_image, Finset.sum_product]
    intro q₁ _ q₂ _ hq
    exact Prod.ext (HexTree.two.inj hq).1 (HexTree.two.inj hq).2
  · intro p₁ _ p₂ _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro t ht₁ ht₂
    rcases Finset.mem_image.mp ht₁ with ⟨⟨l₁, r₁⟩, h₁, rfl⟩
    rcases Finset.mem_image.mp ht₂ with ⟨⟨l₂, r₂⟩, h₂, h⟩
    have hl : l₂ = l₁ := (HexTree.two.inj h).1
    have hr : r₂ = r₁ := (HexTree.two.inj h).2
    subst hl; subst hr
    rcases Finset.mem_product.mp h₁ with ⟨hl₁, hr₁⟩
    rcases Finset.mem_product.mp h₂ with ⟨hl₂, hr₂⟩
    rw [mem_trees] at hl₁ hr₁ hl₂ hr₂
    exact hne (Prod.ext (hl₁.symm.trans hl₂) (hr₁.symm.trans hr₂))

lemma sum_trees_zero (f : HexTree → ℕ) : ∑ t ∈ trees 0, f t = f HexTree.leaf := by
  rw [trees_zero, Finset.sum_singleton]

lemma sum_trees_one (f : HexTree → ℕ) :
    ∑ t ∈ trees 1, f t = ∑ d : Fin 3, ∑ s ∈ trees 0, f (HexTree.one d s) := by
  rw [trees_one, sum_one_biUnion]

lemma sum_trees_add_two (n : ℕ) (f : HexTree → ℕ) :
    ∑ t ∈ trees (n + 2), f t =
      (∑ d : Fin 3, ∑ s ∈ trees (n + 1), f (HexTree.one d s)) +
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        ∑ l ∈ trees p.1, ∑ r ∈ trees p.2, f (HexTree.two l r) := by
  rw [trees_add_two, Finset.sum_union, sum_one_biUnion, sum_two_biUnion]
  rw [Finset.disjoint_left]
  intro t ht₁ ht₂
  rcases Finset.mem_biUnion.mp ht₁ with ⟨d, _, hd⟩
  rcases Finset.mem_image.mp hd with ⟨s, _, rfl⟩
  rcases Finset.mem_biUnion.mp ht₂ with ⟨p, _, hp⟩
  rcases Finset.mem_image.mp hp with ⟨q, _, h⟩
  exact HexTree.noConfusion h

noncomputable def tCount (n : ℕ) : ℕ := ∑ _t ∈ trees n, 1

noncomputable def bCount (n : ℕ) : ℕ := ∑ t ∈ trees n, t.binCount

lemma tCount_zero : tCount 0 = 1 := by
  rw [tCount, sum_trees_zero]

lemma tCount_one : tCount 1 = 3 * tCount 0 := by
  rw [tCount, sum_trees_one, tCount]
  simp

lemma tCount_add_two (n : ℕ) :
    tCount (n + 2) = 3 * tCount (n + 1) +
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, tCount p.1 * tCount p.2 := by
  rw [tCount, sum_trees_add_two]
  simp only [tCount, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

lemma bCount_zero : bCount 0 = 0 := by
  simp [bCount, sum_trees_zero, HexTree.binCount]

lemma bCount_one : bCount 1 = 3 * bCount 0 := by
  simp [bCount, sum_trees_one, HexTree.binCount]

lemma bCount_add_two (n : ℕ) :
    bCount (n + 2) =
      3 * bCount (n + 1) +
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
          (bCount p.1 * tCount p.2 + tCount p.1 * bCount p.2 + tCount p.1 * tCount p.2) := by
  simp only [bCount, tCount, sum_trees_add_two, HexTree.binCount, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.mul_sum,
    mul_one]
  ring

lemma a_zero : a 0 = 0 := by
  simp [a_eq_sum, sum_trees_zero, HexTree.branches]

lemma a_succ (n : ℕ) : a (n + 1) = 3 * tCount n + 2 * bCount (n + 1) := by
  cases n with
  | zero =>
    simp [a_eq_sum, tCount_zero, bCount_one, bCount_zero, sum_trees_one, sum_trees_zero,
      HexTree.branches, HexTree.binCount]
  | succ m =>
    rw [a_eq_sum, sum_trees_add_two, bCount, sum_trees_add_two]
    have hmul : ∀ p : ℕ × ℕ,
        (∑ l ∈ trees p.1, ∑ r ∈ trees p.2, (HexTree.two l r).branches) =
        2 * ∑ l ∈ trees p.1, ∑ r ∈ trees p.2, (HexTree.two l r).binCount := by
      intro p
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [HexTree.branches, HexTree.binCount]
      ring
    simp_rw [hmul, ← Finset.mul_sum]
    simp only [tCount, HexTree.branches, HexTree.binCount, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← Finset.mul_sum]
    ring

noncomputable def Tser : ℚ⟦X⟧ := PowerSeries.mk fun n => (tCount n : ℚ)

noncomputable def Bser : ℚ⟦X⟧ := PowerSeries.mk fun n => (bCount n : ℚ)

noncomputable def Aser : ℚ⟦X⟧ := PowerSeries.mk fun n => (a n : ℚ)

lemma coeff_X_mul_eq (f : ℚ⟦X⟧) (n : ℕ) :
    coeff (n + 1) (X * f) = coeff n f := by
  rw [mul_comm, show X = (X : ℚ⟦X⟧) ^ 1 by simp, coeff_mul_X_pow]

lemma coeff_X_sq_mul_eq (f : ℚ⟦X⟧) (n : ℕ) :
    coeff (n + 2) (X ^ 2 * f) = coeff n f := by
  rw [mul_comm, coeff_mul_X_pow]

lemma coeff_X_sq_mul_zero (f : ℚ⟦X⟧) : coeff 0 (X ^ 2 * f) = 0 := by
  rw [mul_comm, coeff_mul_X_pow']
  simp

lemma coeff_X_sq_mul_one (f : ℚ⟦X⟧) : coeff 1 (X ^ 2 * f) = 0 := by
  rw [mul_comm, coeff_mul_X_pow']
  simp

lemma Tser_eq : Tser = 1 + 3 * X * Tser + X ^ 2 * Tser ^ 2 := by
  ext n
  match n with
  | 0 =>
    have h1 : coeff 0 (3 * X * Tser) = 0 := by
      rw [show 3 * X * Tser = C 3 * (X * Tser) by simp only [map_ofNat]; ring, coeff_C_mul]
      simp
    rw [map_add, map_add, coeff_one, if_pos rfl, h1, coeff_X_sq_mul_zero]
    simp [Tser, tCount_zero]
  | 1 =>
    have h1 : coeff 1 (3 * X * Tser) = 3 * coeff 0 Tser := by
      rw [show 3 * X * Tser = C 3 * (X * Tser) by simp only [map_ofNat]; ring,
        coeff_C_mul, coeff_X_mul_eq]
    rw [map_add, map_add, coeff_one, if_neg (by omega), h1, coeff_X_sq_mul_one]
    simp [Tser, tCount_one, tCount_zero]
  | n + 2 =>
    have h1 : coeff (n + 2) (3 * X * Tser) = 3 * coeff (n + 1) Tser := by
      rw [show 3 * X * Tser = C 3 * (X * Tser) by simp only [map_ofNat]; ring,
        coeff_C_mul, coeff_X_mul_eq]
    have h2 : coeff (n + 2) (X ^ 2 * Tser ^ 2) = coeff n (Tser * Tser) := by
      rw [coeff_X_sq_mul_eq, sq]
    rw [map_add, map_add, coeff_one, if_neg (by omega), zero_add, h1, h2, coeff_mul]
    simp only [Tser, coeff_mk]
    have h := congrArg (fun k : ℕ => (k : ℚ)) (tCount_add_two n)
    push_cast at h
    exact h

lemma Bser_eq : Bser = 3 * X * Bser + 2 * X ^ 2 * Bser * Tser + X ^ 2 * Tser ^ 2 := by
  ext n
  match n with
  | 0 =>
    have h0 : coeff 0 (3 * X * Bser) = 0 := by
      rw [show 3 * X * Bser = C 3 * (X * Bser) by simp only [map_ofNat]; ring, coeff_C_mul]
      simp
    have h1 : coeff 0 (2 * X ^ 2 * Bser * Tser) = 0 := by
      rw [show 2 * X ^ 2 * Bser * Tser = C 2 * (X ^ 2 * (Bser * Tser)) by
        simp only [map_ofNat]; ring, coeff_C_mul, coeff_X_sq_mul_zero, mul_zero]
    rw [map_add, map_add, h0, h1, coeff_X_sq_mul_zero]
    simp [Bser, bCount_zero]
  | 1 =>
    have h0 : coeff 1 (3 * X * Bser) = 3 * coeff 0 Bser := by
      rw [show 3 * X * Bser = C 3 * (X * Bser) by simp only [map_ofNat]; ring,
        coeff_C_mul, coeff_X_mul_eq]
    have h1 : coeff 1 (2 * X ^ 2 * Bser * Tser) = 0 := by
      rw [show 2 * X ^ 2 * Bser * Tser = C 2 * (X ^ 2 * (Bser * Tser)) by
        simp only [map_ofNat]; ring, coeff_C_mul, coeff_X_sq_mul_one, mul_zero]
    rw [map_add, map_add, h0, h1, coeff_X_sq_mul_one]
    simp [Bser, bCount_one, bCount_zero]
  | n + 2 =>
    have h1 : coeff (n + 2) (3 * X * Bser) = 3 * coeff (n + 1) Bser := by
      rw [show 3 * X * Bser = C 3 * (X * Bser) by simp only [map_ofNat]; ring,
        coeff_C_mul, coeff_X_mul_eq]
    have h2 : coeff (n + 2) (2 * X ^ 2 * Bser * Tser) = 2 * coeff n (Bser * Tser) := by
      rw [show 2 * X ^ 2 * Bser * Tser = C 2 * (X ^ 2 * (Bser * Tser)) by
        simp only [map_ofNat]; ring, coeff_C_mul, coeff_X_sq_mul_eq]
    have h3 : coeff (n + 2) (X ^ 2 * Tser ^ 2) = coeff n (Tser * Tser) := by
      rw [coeff_X_sq_mul_eq, sq]
    rw [map_add, map_add, h1, h2, h3, coeff_mul, coeff_mul]
    simp only [Bser, Tser, coeff_mk]
    have hcomm := congrArg (coeff n) (mul_comm Bser Tser)
    simp only [coeff_mul, Bser, Tser, coeff_mk] at hcomm
    have h := congrArg (fun k : ℕ => (k : ℚ)) (bCount_add_two n)
    push_cast at h
    rw [h]
    simp only [Finset.sum_add_distrib]
    linarith

lemma Aser_eq : Aser = 3 * X * Tser + 2 * Bser := by
  ext n
  match n with
  | 0 =>
    have h1 : coeff 0 (3 * X * Tser) = 0 := by
      rw [show 3 * X * Tser = C 3 * (X * Tser) by simp only [map_ofNat]; ring, coeff_C_mul]
      simp
    have h2 : coeff 0 (2 * Bser) = 2 * coeff 0 Bser := by
      rw [show 2 * Bser = C 2 * Bser by simp only [map_ofNat], coeff_C_mul]
    rw [map_add, h1, h2]
    simp [Aser, Bser, a_zero, bCount_zero]
  | n + 1 =>
    have h1 : coeff (n + 1) (3 * X * Tser) = 3 * coeff n Tser := by
      rw [show 3 * X * Tser = C 3 * (X * Tser) by simp only [map_ofNat]; ring,
        coeff_C_mul, coeff_X_mul_eq]
    have h2 : coeff (n + 1) (2 * Bser) = 2 * coeff (n + 1) Bser := by
      rw [show 2 * Bser = C 2 * Bser by simp only [map_ofNat], coeff_C_mul]
    rw [map_add, h1, h2]
    simp only [Aser, Tser, Bser, coeff_mk]
    have h := congrArg (fun k : ℕ => (k : ℚ)) (a_succ n)
    push_cast at h
    exact h

noncomputable def Q0 : ℚ⟦X⟧ := 1 - 3 * X - 2 * X ^ 2 * Tser

lemma Q0_sq : Q0 ^ 2 = 1 - 6 * X + 5 * X ^ 2 := by
  unfold Q0
  linear_combination -4 * X ^ 2 * Tser_eq

lemma Q0_constantCoeff : constantCoeff Q0 = 1 := by
  simp [Q0]

lemma Q_unique (Q : ℚ⟦X⟧) (hsq : Q ^ 2 = 1 - 6 * X + 5 * X ^ 2) (hcc : constantCoeff Q = 1) :
    Q = Q0 := by
  have hmul : (Q - Q0) * (Q + Q0) = 0 := by
    linear_combination hsq - Q0_sq
  have hne : Q + Q0 ≠ 0 := by
    intro h
    have hc := congrArg constantCoeff h
    simp only [map_add, map_zero, hcc, Q0_constantCoeff] at hc
    norm_num at hc
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hne)

lemma gf_identity_Q0 :
    2 * X ^ 2 * Q0 * Aser =
      (1 - 3 * X) * (2 - 9 * X + 5 * X ^ 2 - (2 - 3 * X) * Q0) := by
  have hQB : Q0 * Bser = X ^ 2 * Tser ^ 2 := by
    unfold Q0
    linear_combination Bser_eq
  have hdef : 2 * X ^ 2 * Tser = 1 - 3 * X - Q0 := by
    unfold Q0
    ring
  have h1 : 2 * X ^ 2 * Q0 * Aser = 3 * X * Q0 * (2 * X ^ 2 * Tser) + 4 * X ^ 2 * (Q0 * Bser) := by
    rw [Aser_eq]
    ring
  rw [h1, hQB, show 4 * X ^ 2 * (X ^ 2 * Tser ^ 2) = (2 * X ^ 2 * Tser) ^ 2 by ring, hdef]
  linear_combination (1 - 3 * X) * Q0_sq

lemma ode (S V U : ℚ⟦X⟧) (q : U = V * S) :
    2 * S ^ 2 * V * D U = (2 * S ^ 2 * D V + V * D (S ^ 2)) * U := by
  rw [q]
  simp
  ring

lemma recurrence_ge_three (n : ℕ) (hn : 3 ≤ n) :
    (-2 * ((n : ℚ) + 2) * (239 * n - 1252)) * (a n : ℚ)
      + 21 * (220 * (n : ℚ) ^ 2 - 997 * n - 578) * (a (n - 1) : ℚ)
      + (-12902 * (n : ℚ) ^ 2 + 76676 * n - 77157) * (a (n - 2) : ℚ)
      + 15 * ((n : ℚ) - 3) * (584 * n - 2237) * (a (n - 3) : ℚ) = 0 := by
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  set F : ℚ⟦X⟧ := X ^ 2 * Aser
  have hF : F * (2 - 12 * X + 10 * X ^ 2) -
      (-2 + 21 * X - 73 * X ^ 2 + 99 * X ^ 3 - 45 * X ^ 4) =
      (2 - 15 * X + 32 * X ^ 2 - 15 * X ^ 3) * Q0 := by
    have hmul := congrArg (fun u => Q0 * u) gf_identity_Q0
    have hQ := Q0_sq
    dsimp only [F]
    linear_combination hmul - (2 * X ^ 2 * Aser + (1 - 3 * X) * (2 - 3 * X)) * hQ
  have q :
      -C 1912 * D (D F) * X + C 18480 * D (D F) * X ^ 2 - C 51608 * D (D F) * X ^ 3
        + C 35040 * D (D F) * X ^ 4 + C 11928 * D F - C 102228 * D F * X
        + C 255096 * D F * X ^ 2 - C 134220 * D F * X ^ 3 + C 53676 * F - C 308628 * F * X
        + C 198360 * F * X ^ 2 =
      C 72936 * X ^ 2 - C 153936 * X ^ 3 := by
    refine mul_left_cancel₀ (a := (-2 + 39 * X - 304 * X ^ 2 + 1209 * X ^ 3 - 2602 * X ^ 4
        + 2985 * X ^ 5 - 1700 * X ^ 6 + 375 * X ^ 7 : ℚ⟦X⟧))
      (ne_of_apply_ne constantCoeff (by simp [map_ofNat])) ?_
    have h := ode Q0 (2 - 15 * X + 32 * X ^ 2 - 15 * X ^ 3)
      (F * (2 - 12 * X + 10 * X ^ 2) - (-2 + 21 * X - 73 * X ^ 2 + 99 * X ^ 3 - 45 * X ^ 4))
      hF
    have h2 := congrArg D h
    simp [Q0_sq, ← map_ofNat C] at h h2
    simp only [map_ofNat] at h h2 ⊢
    linear_combination (478 * X - 4620 * X ^ 2 + 12902 * X ^ 3 - 8760 * X ^ 4) * h2 +
      (-2982 + 32727 * X - 102004 * X ^ 2 + 77355 * X ^ 3) * h
  have c := congrArg (coeff (k + 4)) q
  have hF_coeff : ∀ m : ℕ, coeff (m + 2) F = (a m : ℚ) := by
    intro m
    dsimp only [F]
    rw [coeff_X_sq_mul_eq]
    simp [Aser]
  have hc5 : coeff (k + 5) F = (a (k + 3) : ℚ) := hF_coeff (k + 3)
  have hc4 : coeff (k + 4) F = (a (k + 2) : ℚ) := hF_coeff (k + 2)
  have hc3 : coeff (k + 3) F = (a (k + 1) : ℚ) := hF_coeff (k + 1)
  have hc2 : coeff (k + 2) F = (a k : ℚ) := hF_coeff k
  simp [coeff_mul_X_pow', coeff_derivative, hc5, hc4, hc3, hc2] at c ⊢
  linear_combination 1 / 4 * c

end OMA.P_oeis_a126180_c3

theorem OMA.solution : type_of% @OMA.S_oeis_a126180_c3.main := by
  refine ⟨⟨OMA.P_oeis_a126180_c3.Q0, ⟨OMA.P_oeis_a126180_c3.Q0_sq,
      OMA.P_oeis_a126180_c3.Q0_constantCoeff⟩,
    fun Q hQ => OMA.P_oeis_a126180_c3.Q_unique Q hQ.1 hQ.2⟩, ?_, ?_⟩
  · intro Q hsq hcc
    rw [OMA.P_oeis_a126180_c3.Q_unique Q hsq hcc]
    exact OMA.P_oeis_a126180_c3.gf_identity_Q0
  · exact OMA.P_oeis_a126180_c3.recurrence_ge_three
