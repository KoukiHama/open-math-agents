import OMAStatements.S_mo_186958_c3

/-!
Proof of Counting Almost-Standard Young Tableaux

This proof settles `OMA.S_mo_186958_c3.main` (MathOverflow 186958; definitions `Cell`,
`lastCell`, `Standard`, and `Almost` follow `mo-186958-c2`):
1. Combinatorial bijection splitting an almost-standard tableau at the added label into a
   sub-partition `u` with `u r = w r`, a standard tableau of shape `u`, and a skew standard
   tableau of shape `w / u`.
2. Aitken determinant formula for skew standard Young tableaux (and Frobenius determinant
   formula for standard Young tableaux as the special case `u = 0`), proved by induction
   on the number of cells via corner removal.
3. Factorization `almostMatrix w r t = P t * Q t` and the Cauchy-Binet identity, reducing
   `(almostMatrix w r t).det` to the polynomial sum over `subpartitions w r`.
4. Elementary Beta integral on `[0, 1]` by integration by parts, yielding the closed
   determinant-integral formula.
5. Comparison with `Standard (extendRow w r)` via direct embedding, surjectivity at row `0`,
   and an explicit non-extended tableau from the rectangular sub-partition when `r.val > 0`.
-/

namespace OMA.P_mo_186958_c3

open OMA.S_mo_186958_c3
open Classical
open scoped BigOperators

noncomputable section

/-! Helper lemmas on cells, finsets, and standard/skew tableaux -/

lemma card_cell {n : ℕ} (w : Fin n → ℕ) : Fintype.card (Cell w) = ∑ i, w i := by
  classical
  let e : Cell w ≃ Σ i : Fin n, Fin (w i) :=
    { toFun := fun x => ⟨x.1.1, ⟨x.1.2.val, x.2⟩⟩
      invFun := fun p =>
        ⟨(p.1, ⟨p.2.val, lt_of_lt_of_le p.2.isLt
          (Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ p.1))⟩),
          p.2.isLt⟩
      left_inv := fun ⟨⟨_, ⟨_, _⟩⟩, _⟩ => rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp

lemma card_skewCell {n : ℕ} (w u : Fin n → ℕ) (hle : ∀ i, u i ≤ w i) :
    Fintype.card (SkewCell w u) = ∑ i, (w i - u i) := by
  classical
  let e : SkewCell w u ≃ Σ i : Fin n, Fin (w i - u i) :=
    { toFun := fun x => ⟨x.1.1, ⟨x.1.2.val - u x.1.1, by have := x.2; omega⟩⟩
      invFun := fun p =>
        ⟨(p.1, ⟨u p.1 + p.2.val, by
          have h1 : w p.1 ≤ ∑ i, w i :=
            Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ p.1)
          have h2 := hle p.1
          have h3 := p.2.isLt
          omega⟩),
          by
          dsimp only
          have h2 := hle p.1
          have h3 := p.2.isLt
          omega⟩
      left_inv := fun x => by
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · apply Fin.ext
          dsimp
          have := x.2
          omega
      right_inv := fun ⟨i, j⟩ => by
        dsimp only
        congr 1
        apply Fin.ext
        dsimp only
        omega }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp

lemma finset_eq_range_card_of_downward_closed (s : Finset ℕ)
    (h : ∀ a b, a < b → b ∈ s → a ∈ s) : s = Finset.range s.card := by
  have hsub : s ⊆ Finset.range s.card := by
    intro b hb
    rw [Finset.mem_range]
    have hrange : Finset.range (b + 1) ⊆ s := by
      intro a ha
      rw [Finset.mem_range] at ha
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp ha) with hlt | rfl
      · exact h a b hlt hb
      · exact hb
    have hc := Finset.card_le_card hrange
    rw [Finset.card_range] at hc
    omega
  exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_range])

lemma standard_equiv_skewStandard_zero {n : ℕ} (u : Fin n → ℕ) :
    Nonempty (Standard u ≃ SkewStandard u (fun _ => 0)) := by
  let eCell : Cell u ≃ SkewCell u (fun _ => 0) :=
    { toFun := fun x => ⟨x.1, ⟨Nat.zero_le _, x.2⟩⟩
      invFun := fun x => ⟨x.1, x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hsum : (∑ i, u i) = ∑ i, (u i - 0) := by simp
  let eFin : Fin (∑ i, u i) ≃ Fin (∑ i, (u i - 0)) := Fin.castOrderIso hsum |>.toEquiv
  refine ⟨{
    toFun := fun t => ⟨fun x => eFin (t.1 (eCell.symm x)), ?_, ?_⟩
    invFun := fun t => ⟨fun x => eFin.symm (t.1 (eCell x)), ?_, ?_⟩
    left_inv := fun t => by
      apply Subtype.ext; funext x; simp [eCell, eFin]
    right_inv := fun t => by
      apply Subtype.ext; funext x; simp [eCell, eFin]
  }⟩
  · intro x y hxy
    have := t.2.1 (eFin.injective hxy)
    exact eCell.symm.injective this
  · intro x y hxy
    have hxy' : eCell.symm x < eCell.symm y := hxy
    exact (Fin.castOrderIso hsum).strictMono (t.2.2 hxy')
  · intro x y hxy
    have := t.2.1 (eFin.symm.injective hxy)
    exact eCell.injective this
  · intro x y hxy
    have hxy' : eCell x < eCell y := hxy
    exact (Fin.castOrderIso hsum).symm.strictMono (t.2.2 hxy')

lemma card_standard_eq_card_skewStandard_zero {n : ℕ} (u : Fin n → ℕ) :
    Fintype.card (Standard u) = Fintype.card (SkewStandard u (fun _ => 0)) := by
  classical
  obtain ⟨e⟩ := standard_equiv_skewStandard_zero u
  exact Fintype.card_congr e

lemma cell_lt_iff {n : ℕ} {w : Fin n → ℕ} (x y : Cell w) :
    x < y ↔ (x.1.1 ≤ y.1.1 ∧ x.1.2.val ≤ y.1.2.val) ∧ (x.1.1 < y.1.1 ∨ x.1.2.val < y.1.2.val) := by
  constructor
  · intro h
    rcases lt_iff_le_and_ne.mp h with ⟨hle, hne⟩
    have hle' : x.1.1 ≤ y.1.1 ∧ x.1.2.val ≤ y.1.2.val := hle
    refine ⟨hle', ?_⟩
    by_contra hc
    push Not at hc
    apply hne
    apply Subtype.ext
    apply Prod.ext
    · exact le_antisymm hle'.1 hc.1
    · exact Fin.ext (le_antisymm hle'.2 hc.2)
  · rintro ⟨⟨h1, h2⟩, hlt⟩
    rw [lt_iff_le_and_ne]
    refine ⟨⟨h1, h2⟩, ?_⟩
    intro heq
    subst heq
    rcases hlt with h | h <;> exact lt_irrefl _ h

lemma skewCell_lt_iff {n : ℕ} {w u : Fin n → ℕ} (x y : SkewCell w u) :
    x < y ↔ (x.1.1 ≤ y.1.1 ∧ x.1.2.val ≤ y.1.2.val) ∧ (x.1.1 < y.1.1 ∨ x.1.2.val < y.1.2.val) := by
  constructor
  · intro h
    rcases lt_iff_le_and_ne.mp h with ⟨hle, hne⟩
    have hle' : x.1.1 ≤ y.1.1 ∧ x.1.2.val ≤ y.1.2.val := hle
    refine ⟨hle', ?_⟩
    by_contra hc
    push Not at hc
    apply hne
    apply Subtype.ext
    apply Prod.ext
    · exact le_antisymm hle'.1 hc.1
    · exact Fin.ext (le_antisymm hle'.2 hc.2)
  · rintro ⟨⟨h1, h2⟩, hlt⟩
    rw [lt_iff_le_and_ne]
    refine ⟨⟨h1, h2⟩, ?_⟩
    intro heq
    subst heq
    rcases hlt with h | h <;> exact lt_irrefl _ h

lemma mem_subpartitions {n : ℕ} {w : Fin n → ℕ} {r : Fin n} {u : Fin n → ℕ} :
    u ∈ subpartitions w r ↔ (∀ i, u i ≤ w i) ∧ Antitone u ∧ u r = w r := by
  unfold subpartitions
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Iic]

/-! Module 1: Combinatorial decomposition of `Almost w a` -/

section Module1

variable {n : ℕ}

def rowSubCount (w : Fin n → ℕ) (a : Cell w) (q : Almost w a) (i : Fin n) : ℕ :=
  letI := Classical.decEq (Cell w)
  (Finset.univ.filter fun x : Cell w => x.1.1 = i ∧ q.1.2 x < q.1.1).card

lemma rowSubCount_spec (w : Fin n → ℕ) (a : Cell w) (q : Almost w a) (x : Cell w) :
    q.1.2 x < q.1.1 ↔ x.1.2.val < rowSubCount w a q x.1.1 := by
  classical
  let i := x.1.1
  let F : Finset (Cell w) := Finset.univ.filter fun y : Cell w => y.1.1 = i ∧ q.1.2 y < q.1.1
  let S : Finset ℕ := F.image (fun y => y.1.2.val)
  have hcard : S.card = rowSubCount w a q i := by
    rw [rowSubCount]
    apply Finset.card_image_of_injOn
    intro y₁ hy₁ y₂ hy₂ heq
    simp only [F, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hy₁ hy₂
    apply Subtype.ext
    apply Prod.ext
    · exact hy₁.1.trans hy₂.1.symm
    · exact Fin.ext heq
  have hdown : ∀ c₁ c₂, c₁ < c₂ → c₂ ∈ S → c₁ ∈ S := by
    intro c₁ c₂ hlt hc₂
    simp only [S, F, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hc₂ ⊢
    rcases hc₂ with ⟨y₂, ⟨hy₂i, hy₂lt⟩, rfl⟩
    have hc₁w : c₁ < w i := by
      have := y₂.2
      rw [hy₂i] at this
      omega
    have hc₁sum : c₁ < ∑ k, w k := lt_trans hlt y₂.1.2.isLt
    refine ⟨⟨(i, ⟨c₁, hc₁sum⟩), hc₁w⟩, ⟨rfl, ?_⟩, rfl⟩
    have hcelllt : (⟨(i, ⟨c₁, hc₁sum⟩), hc₁w⟩ : Cell w) < y₂ := by
      rw [cell_lt_iff]
      refine ⟨⟨le_of_eq hy₂i.symm, le_of_lt hlt⟩, Or.inr hlt⟩
    exact lt_trans (q.2.2.1 hcelllt) hy₂lt
  have hS : S = Finset.range (rowSubCount w a q i) := by
    rw [← hcard]
    exact finset_eq_range_card_of_downward_closed S hdown
  have hmem : x.1.2.val ∈ S ↔ q.1.2 x < q.1.1 := by
    simp only [S, F, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨y, ⟨hyi, hylt⟩, hval⟩
      have hxy : y = x := by
        apply Subtype.ext
        apply Prod.ext
        · exact hyi
        · exact Fin.ext hval
      rwa [← hxy]
    · intro hlt
      exact ⟨x, ⟨rfl, hlt⟩, rfl⟩
  rw [← hmem, hS, Finset.mem_range]

lemma rowSubCount_mem_subpartitions (w : Fin n → ℕ) (hw : Antitone w) (hp : ∀ i, 0 < w i)
    (r : Fin n) (q : Almost w (lastCell w r (hp r))) :
    rowSubCount w (lastCell w r (hp r)) q ∈ subpartitions w r := by
  classical
  let a := lastCell w r (hp r)
  let u := rowSubCount w a q
  have hle : ∀ i, u i ≤ w i := by
    intro i
    by_contra hc
    push Not at hc
    have hF : (Finset.univ.filter fun x : Cell w => x.1.1 = i ∧ q.1.2 x < q.1.1).card ≤
        (Finset.range (w i)).card := by
      apply Finset.card_le_card_of_injOn (fun x => x.1.2.val)
      · intro x hx
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        simp only [Finset.mem_coe, Finset.mem_range]
        rw [← hx.1]; exact x.2
      · intro x₁ hx₁ x₂ hx₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
        apply Subtype.ext; apply Prod.ext (hx₁.1.trans hx₂.1.symm) (Fin.ext heq)
    rw [Finset.card_range] at hF
    change u i ≤ w i at hF
    omega
  have hanti : Antitone u := by
    intro i₁ i₂ hi
    by_contra hc
    push Not at hc
    have hc_lt : u i₁ < w i₂ := lt_of_lt_of_le hc (hle i₂)
    have hsum2 : u i₁ < ∑ k, w k :=
      lt_of_lt_of_le hc_lt (Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₂))
    let x₂ : Cell w := ⟨(i₂, ⟨u i₁, hsum2⟩), hc_lt⟩
    have hx₂lt : q.1.2 x₂ < q.1.1 := (rowSubCount_spec w a q x₂).2 hc
    have hc_w1 : u i₁ < w i₁ := lt_of_lt_of_le hc_lt (hw hi)
    let x₁ : Cell w := ⟨(i₁, ⟨u i₁, hsum2⟩), hc_w1⟩
    have hx₁le : x₁ ≤ x₂ := ⟨hi, le_refl _⟩
    have hx₁lt : q.1.2 x₁ < q.1.1 := lt_of_le_of_lt (q.2.2.1.monotone hx₁le) hx₂lt
    have := (rowSubCount_spec w a q x₁).1 hx₁lt
    exact lt_irrefl _ this
  have hr : u r = w r := by
    have h1 := (rowSubCount_spec w a q a).1 q.2.2.2.2
    have h2 := hle r
    have h3 : a.1.1 = r := rfl
    have h4 : a.1.2.val = w r - 1 := rfl
    rw [h3, h4] at h1
    change w r - 1 < u r at h1
    have hpos := hp r
    omega
  exact mem_subpartitions.mpr ⟨hle, hanti, hr⟩

lemma sum_rowSubCount_eq (w : Fin n → ℕ) (a : Cell w) (q : Almost w a) :
    ∑ i, rowSubCount w a q i = q.1.1.val := by
  classical
  let F : Finset (Cell w) := Finset.univ.filter fun x : Cell w => q.1.2 x < q.1.1
  have h1 : ∑ i, rowSubCount w a q i = F.card := by
    have hpart : F.card = ∑ i : Fin n, (F.filter fun x : Cell w => x.1.1 = i).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext x; simp
      · intro i _ j _ hij
        simp only [Function.onFun, Finset.disjoint_left]
        intro x hx₁ hx₂
        simp only [Finset.mem_filter] at hx₁ hx₂
        exact hij (hx₁.2.symm.trans hx₂.2)
    rw [hpart]
    apply Finset.sum_congr rfl
    intro i _
    rw [rowSubCount]
    congr 1
    ext x
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  rw [h1]
  have himg : Finset.univ.image q.1.2 = Finset.univ.erase q.1.1 := by
    apply Finset.eq_of_subset_of_card_le
    · intro k hk
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hk
      rcases hk with ⟨x, rfl⟩
      exact Finset.mem_erase.mpr ⟨q.2.2.2.1 x, Finset.mem_univ _⟩
    · rw [Finset.card_image_of_injective _ q.2.1, Finset.card_univ, card_cell,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
  have hFimg : F.image q.1.2 = Finset.univ.filter (fun k : Fin ((∑ i, w i) + 1) => k < q.1.1) := by
    ext k
    simp only [F, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hk
      have hkne : k ≠ q.1.1 := ne_of_lt hk
      have hmem : k ∈ Finset.univ.image q.1.2 := by
        rw [himg]; exact Finset.mem_erase.mpr ⟨hkne, Finset.mem_univ _⟩
      rcases Finset.mem_image.mp hmem with ⟨x, _, rfl⟩
      exact ⟨x, hk, rfl⟩
  rw [← Finset.card_image_of_injective F q.2.1, hFimg]
  have hfin : (Finset.univ.filter (fun k : Fin ((∑ i, w i) + 1) => k < q.1.1)).card =
      (Finset.range q.1.1.val).card := by
    apply Finset.card_bij (fun k _ => k.val)
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact Finset.mem_range.mpr hk
    · intro k₁ _ k₂ _ heq; exact Fin.ext heq
    · intro m hm
      rw [Finset.mem_range] at hm
      refine ⟨⟨m, lt_trans hm q.1.1.isLt⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hm
  rw [hfin, Finset.card_range]

def almostFromSub (w : Fin n → ℕ) (hp : ∀ i, 0 < w i) (r : Fin n)
    (u : subpartitions w r) (P : Standard u.1) (Q : SkewStandard w u.1) :
    Almost w (lastCell w r (hp r)) :=
  let hu_mem := mem_subpartitions.mp u.2
  let hle : ∀ i, u.1 i ≤ w i := hu_mem.1
  let hanti : Antitone u.1 := hu_mem.2.1
  let hur : u.1 r = w r := hu_mem.2.2
  let hsum_le : ∑ i, u.1 i ≤ ∑ i, w i := Finset.sum_le_sum fun i _ => hle i
  let hsum_add : (∑ i, u.1 i) + ∑ i, (w i - u.1 i) = ∑ i, w i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Nat.add_sub_of_le (hle i)
  let m := ∑ i, u.1 i
  let q1 : Fin ((∑ i, w i) + 1) := ⟨m, Nat.lt_succ_of_le hsum_le⟩
  let q2 : Cell w → Fin ((∑ i, w i) + 1) := fun x =>
    if hx : x.1.2.val < u.1 x.1.1 then
      let xu : Cell u.1 :=
        ⟨(x.1.1, ⟨x.1.2.val, lt_of_lt_of_le hx
          (Finset.single_le_sum (f := u.1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ x.1.1))⟩), hx⟩
      ⟨(P.1 xu).val, lt_trans (P.1 xu).isLt (Nat.lt_succ_of_le hsum_le)⟩
    else
      let xs : SkewCell w u.1 := ⟨x.1, ⟨Nat.le_of_not_lt hx, x.2⟩⟩
      ⟨m + 1 + (Q.1 xs).val, by have := (Q.1 xs).isLt; omega⟩
  ⟨(q1, q2),
    by
      intro x y hxy
      by_cases hx : x.1.2.val < u.1 x.1.1 <;> by_cases hy : y.1.2.val < u.1 y.1.1
      · simp only [q2, dif_pos hx, dif_pos hy, Fin.mk.injEq] at hxy
        have hP := P.2.1 (Fin.ext hxy)
        apply Subtype.ext; apply Prod.ext
        · exact congrArg (fun z : Cell u.1 => z.1.1) hP
        · exact Fin.ext (congrArg (fun z : Cell u.1 => z.1.2.val) hP)
      · simp only [q2, dif_pos hx, dif_neg hy, Fin.mk.injEq] at hxy
        have hP := Fin.isLt (P.1 ⟨(x.1.1, ⟨x.1.2.val, lt_of_lt_of_le hx
          (Finset.single_le_sum (f := u.1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ x.1.1))⟩), hx⟩)
        omega
      · simp only [q2, dif_neg hx, dif_pos hy, Fin.mk.injEq] at hxy
        have hP := Fin.isLt (P.1 ⟨(y.1.1, ⟨y.1.2.val, lt_of_lt_of_le hy
          (Finset.single_le_sum (f := u.1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ y.1.1))⟩), hy⟩)
        omega
      · simp only [q2, dif_neg hx, dif_neg hy, Fin.mk.injEq] at hxy
        have hQval : (Q.1 ⟨x.1, ⟨Nat.le_of_not_lt hx, x.2⟩⟩).val = (Q.1 ⟨y.1, ⟨Nat.le_of_not_lt hy, y.2⟩⟩).val := by omega
        have hQ := Q.2.1 (Fin.ext hQval)
        apply Subtype.ext
        exact Subtype.mk.inj hQ,
    by
      intro x y hxy
      have hlt := (cell_lt_iff x y).1 hxy
      by_cases hx : x.1.2.val < u.1 x.1.1 <;> by_cases hy : y.1.2.val < u.1 y.1.1
      · simp only [q2, dif_pos hx, dif_pos hy, Fin.lt_def]
        apply P.2.2
        rw [cell_lt_iff]
        exact hlt
      · simp only [q2, dif_pos hx, dif_neg hy, Fin.lt_def]
        have hP := Fin.isLt (P.1 ⟨(x.1.1, ⟨x.1.2.val, lt_of_lt_of_le hx
          (Finset.single_le_sum (f := u.1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ x.1.1))⟩), hx⟩)
        omega
      · exfalso
        have h1 : u.1 y.1.1 ≤ u.1 x.1.1 := hanti hlt.1.1
        omega
      · simp only [q2, dif_neg hx, dif_neg hy, Fin.lt_def]
        have hQ : Q.1 ⟨x.1, ⟨Nat.le_of_not_lt hx, x.2⟩⟩ < Q.1 ⟨y.1, ⟨Nat.le_of_not_lt hy, y.2⟩⟩ := by
          apply Q.2.2
          rw [skewCell_lt_iff]
          exact hlt
        have : (Q.1 ⟨x.1, ⟨Nat.le_of_not_lt hx, x.2⟩⟩).val < (Q.1 ⟨y.1, ⟨Nat.le_of_not_lt hy, y.2⟩⟩).val := hQ
        omega,
    by
      intro x heq
      by_cases hx : x.1.2.val < u.1 x.1.1
      · simp only [q2, q1, dif_pos hx, Fin.mk.injEq] at heq
        have hP := Fin.isLt (P.1 ⟨(x.1.1, ⟨x.1.2.val, lt_of_lt_of_le hx
          (Finset.single_le_sum (f := u.1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ x.1.1))⟩), hx⟩)
        omega
      · simp only [q2, q1, dif_neg hx, Fin.mk.injEq] at heq
        omega,
    by
      have ha : (lastCell w r (hp r)).1.2.val < u.1 (lastCell w r (hp r)).1.1 := by
        change w r - 1 < u.1 r
        rw [hur]
        exact Nat.sub_lt (hp r) Nat.one_pos
      simp only [q2, q1, dif_pos ha, Fin.lt_def]
      exact (P.1 _).isLt⟩

lemma almostFromSub_fst (w : Fin n → ℕ) (hp : ∀ i, 0 < w i) (r : Fin n)
    (u : subpartitions w r) (P : Standard u.1) (Q : SkewStandard w u.1) :
    (almostFromSub w hp r u P Q).1.1.val = ∑ i, u.1 i := rfl

lemma almostFromSub_snd_lt (w : Fin n → ℕ) (hp : ∀ i, 0 < w i) (r : Fin n)
    (u : subpartitions w r) (P : Standard u.1) (Q : SkewStandard w u.1)
    (x : Cell w) (hx : x.1.2.val < u.1 x.1.1) :
    ((almostFromSub w hp r u P Q).1.2 x).val =
      (P.1 ⟨(x.1.1, ⟨x.1.2.val, lt_of_lt_of_le hx
        (Finset.single_le_sum (f := u.1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ x.1.1))⟩), hx⟩).val := by
  unfold almostFromSub
  dsimp only
  rw [dif_pos hx]

lemma almostFromSub_snd_ge (w : Fin n → ℕ) (hp : ∀ i, 0 < w i) (r : Fin n)
    (u : subpartitions w r) (P : Standard u.1) (Q : SkewStandard w u.1)
    (x : Cell w) (hx : ¬ x.1.2.val < u.1 x.1.1) :
    ((almostFromSub w hp r u P Q).1.2 x).val =
      (∑ i, u.1 i) + 1 + (Q.1 ⟨x.1, ⟨Nat.le_of_not_lt hx, x.2⟩⟩).val := by
  unfold almostFromSub
  dsimp only
  rw [dif_neg hx]

lemma sigma_sub_ext {w : Fin n → ℕ} {r : Fin n}
    {u₁ u₂ : subpartitions w r} {p₁ : Standard u₁.1 × SkewStandard w u₁.1}
    {p₂ : Standard u₂.1 × SkewStandard w u₂.1}
    (hu : u₁ = u₂)
    (h1 : ∀ (x : Cell u₁.1) (y : Cell u₂.1), x.1.1 = y.1.1 → x.1.2.val = y.1.2.val → (p₁.1.1 x).val = (p₂.1.1 y).val)
    (h2 : ∀ (x : SkewCell w u₁.1) (y : SkewCell w u₂.1), x.1 = y.1 → (p₁.2.1 x).val = (p₂.2.1 y).val) :
    (⟨u₁, p₁⟩ : Σ u : subpartitions w r, Standard u.1 × SkewStandard w u.1) = ⟨u₂, p₂⟩ := by
  subst hu
  congr 1
  apply Prod.ext
  · apply Subtype.ext; funext x; exact Fin.ext (h1 x x rfl rfl)
  · apply Subtype.ext; funext x; exact Fin.ext (h2 x x rfl)

def almostToSub (w : Fin n → ℕ) (hw : Antitone w) (hp : ∀ i, 0 < w i) (r : Fin n)
    (q : Almost w (lastCell w r (hp r))) :
    Σ u : subpartitions w r, Standard u.1 × SkewStandard w u.1 :=
  let a := lastCell w r (hp r)
  let u : subpartitions w r := ⟨rowSubCount w a q, rowSubCount_mem_subpartitions w hw hp r q⟩
  let hsum : ∑ i, u.1 i = q.1.1.val := sum_rowSubCount_eq w a q
  let hle : ∀ i, u.1 i ≤ w i := (mem_subpartitions.mp u.2).1
  let hsum_add : (∑ i, u.1 i) + ∑ i, (w i - u.1 i) = ∑ i, w i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Nat.add_sub_of_le (hle i)
  let hgt_skew : ∀ z : SkewCell w u.1, q.1.1.val + 1 ≤ (q.1.2 ⟨z.1, z.2.2⟩).val := by
    intro z
    have hge : ¬ q.1.2 ⟨z.1, z.2.2⟩ < q.1.1 := by
      intro hlt
      have hlt2 := (rowSubCount_spec w a q ⟨z.1, z.2.2⟩).1 hlt
      change z.1.2.val < u.1 z.1.1 at hlt2
      have hz1 := z.2.1
      omega
    have hne := q.2.2.2.1 ⟨z.1, z.2.2⟩
    have h1 : q.1.1 ≤ q.1.2 ⟨z.1, z.2.2⟩ := not_lt.mp hge
    have h2 : q.1.1.val < (q.1.2 ⟨z.1, z.2.2⟩).val :=
      lt_of_le_of_ne h1 (fun h => hne (Fin.ext h.symm))
    omega
  let P : Standard u.1 :=
    ⟨fun x =>
      let xw : Cell w :=
        ⟨(x.1.1, ⟨x.1.2.val, lt_of_lt_of_le (lt_of_lt_of_le x.2 (hle x.1.1))
          (Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ x.1.1))⟩),
          lt_of_lt_of_le x.2 (hle x.1.1)⟩
      ⟨(q.1.2 xw).val, by
        have hlt : q.1.2 xw < q.1.1 := (rowSubCount_spec w a q xw).2 x.2
        have hlt' : (q.1.2 xw).val < q.1.1.val := hlt
        omega⟩,
      by
        intro x y hxy
        simp only [Fin.mk.injEq] at hxy
        have hq := q.2.1 (Fin.ext hxy)
        apply Subtype.ext; apply Prod.ext
        · exact congrArg (fun z : Cell w => z.1.1) hq
        · exact Fin.ext (congrArg (fun z : Cell w => z.1.2.val) hq),
      by
        intro x y hxy
        rw [Fin.lt_def]
        apply q.2.2.1
        rw [cell_lt_iff]
        exact (cell_lt_iff x y).1 hxy⟩
  let Q : SkewStandard w u.1 :=
    ⟨fun x =>
      ⟨(q.1.2 ⟨x.1, x.2.2⟩).val - (q.1.1.val + 1), by
        have hlt_top := (q.1.2 ⟨x.1, x.2.2⟩).isLt
        have hgt := hgt_skew x
        omega⟩,
      by
        intro x y hxy
        simp only [Fin.mk.injEq] at hxy
        have hxgt := hgt_skew x
        have hygt := hgt_skew y
        have hval : (q.1.2 ⟨x.1, x.2.2⟩).val = (q.1.2 ⟨y.1, y.2.2⟩).val := by omega
        have hq := q.2.1 (Fin.ext hval)
        apply Subtype.ext
        exact Subtype.mk.inj hq,
      by
        intro x y hxy
        rw [Fin.lt_def]
        dsimp only
        have hq : (q.1.2 ⟨x.1, x.2.2⟩).val < (q.1.2 ⟨y.1, y.2.2⟩).val := by
          apply q.2.2.1
          rw [cell_lt_iff]
          exact (skewCell_lt_iff x y).1 hxy
        have hxgt := hgt_skew x
        have hygt := hgt_skew y
        omega⟩
  ⟨u, (P, Q)⟩

lemma almostToSub_fst (w : Fin n → ℕ) (hw : Antitone w) (hp : ∀ i, 0 < w i) (r : Fin n)
    (q : Almost w (lastCell w r (hp r))) :
    (almostToSub w hw hp r q).1.1 = rowSubCount w (lastCell w r (hp r)) q := rfl

lemma almostToSub_P (w : Fin n → ℕ) (hw : Antitone w) (hp : ∀ i, 0 < w i) (r : Fin n)
    (q : Almost w (lastCell w r (hp r))) (x : Cell (almostToSub w hw hp r q).1.1) :
    ((almostToSub w hw hp r q).2.1.1 x).val =
      (q.1.2 ⟨(x.1.1, ⟨x.1.2.val, lt_of_lt_of_le (lt_of_lt_of_le x.2 ((mem_subpartitions.mp (almostToSub w hw hp r q).1.2).1 x.1.1))
        (Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ x.1.1))⟩),
        lt_of_lt_of_le x.2 ((mem_subpartitions.mp (almostToSub w hw hp r q).1.2).1 x.1.1)⟩).val := rfl

lemma almostToSub_Q (w : Fin n → ℕ) (hw : Antitone w) (hp : ∀ i, 0 < w i) (r : Fin n)
    (q : Almost w (lastCell w r (hp r))) (x : SkewCell w (almostToSub w hw hp r q).1.1) :
    ((almostToSub w hw hp r q).2.2.1 x).val =
      (q.1.2 ⟨x.1, x.2.2⟩).val - (q.1.1.val + 1) := rfl

lemma almostToSub_left_inv (w : Fin n → ℕ) (hw : Antitone w) (hp : ∀ i, 0 < w i) (r : Fin n)
    (q : Almost w (lastCell w r (hp r))) :
    almostFromSub w hp r (almostToSub w hw hp r q).1
      (almostToSub w hw hp r q).2.1 (almostToSub w hw hp r q).2.2 = q := by
  let a := lastCell w r (hp r)
  apply Subtype.ext
  apply Prod.ext
  · apply Fin.ext
    rw [almostFromSub_fst, almostToSub_fst]
    exact sum_rowSubCount_eq w a q
  · funext x
    apply Fin.ext
    by_cases hx : x.1.2.val < rowSubCount w a q x.1.1
    · rw [almostFromSub_snd_lt w hp r (almostToSub w hw hp r q).1
          (almostToSub w hw hp r q).2.1 (almostToSub w hw hp r q).2.2 x hx,
          almostToSub_P]
    · rw [almostFromSub_snd_ge w hp r (almostToSub w hw hp r q).1
          (almostToSub w hw hp r q).2.1 (almostToSub w hw hp r q).2.2 x hx,
          almostToSub_Q]
      have hsum : ∑ i, (almostToSub w hw hp r q).1.1 i = q.1.1.val := sum_rowSubCount_eq w a q
      have hge : ¬ q.1.2 x < q.1.1 := by
        intro hlt; exact hx ((rowSubCount_spec w a q x).1 hlt)
      have hne := q.2.2.2.1 x
      have h1 : q.1.1 ≤ q.1.2 x := not_lt.mp hge
      have h2 : q.1.1.val < (q.1.2 x).val :=
        lt_of_le_of_ne h1 (fun h => hne (Fin.ext h.symm))
      change (∑ i, (almostToSub w hw hp r q).1.1 i) + 1 + ((q.1.2 x).val - (q.1.1.val + 1)) = (q.1.2 x).val
      omega

lemma almostToSub_right_inv (w : Fin n → ℕ) (hw : Antitone w) (hp : ∀ i, 0 < w i) (r : Fin n)
    (p : Σ u : subpartitions w r, Standard u.1 × SkewStandard w u.1) :
    almostToSub w hw hp r (almostFromSub w hp r p.1 p.2.1 p.2.2) = p := by
  rcases p with ⟨u, P, Q⟩
  let a := lastCell w r (hp r)
  have hrow : rowSubCount w a (almostFromSub w hp r u P Q) = u.1 := by
    funext i
    have hle : u.1 i ≤ w i := (mem_subpartitions.mp u.2).1 i
    apply le_antisymm
    · by_contra hc
      push Not at hc
      have hlt_w : u.1 i < w i := by
        have hr2 : rowSubCount w a (almostFromSub w hp r u P Q) i ≤ w i :=
          (mem_subpartitions.mp (rowSubCount_mem_subpartitions w hw hp r (almostFromSub w hp r u P Q))).1 i
        omega
      have hsum : u.1 i < ∑ k, w k :=
        lt_of_lt_of_le hlt_w (Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
      let x : Cell w := ⟨(i, ⟨u.1 i, hsum⟩), hlt_w⟩
      have h1 : (almostFromSub w hp r u P Q).1.2 x < (almostFromSub w hp r u P Q).1.1 :=
        (rowSubCount_spec w a (almostFromSub w hp r u P Q) x).2 hc
      have hge := almostFromSub_snd_ge w hp r u P Q x (lt_irrefl (u.1 i))
      have hfst := almostFromSub_fst w hp r u P Q
      have h1' : ((almostFromSub w hp r u P Q).1.2 x).val < ((almostFromSub w hp r u P Q).1.1).val := h1
      omega
    · by_contra hc
      push Not at hc
      let c := rowSubCount w a (almostFromSub w hp r u P Q) i
      have hcw : c < w i := lt_of_lt_of_le hc hle
      have hsum : c < ∑ k, w k :=
        lt_of_lt_of_le hcw (Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
      let x : Cell w := ⟨(i, ⟨c, hsum⟩), hcw⟩
      have hlt : (almostFromSub w hp r u P Q).1.2 x < (almostFromSub w hp r u P Q).1.1 := by
        rw [Fin.lt_def, almostFromSub_fst, almostFromSub_snd_lt w hp r u P Q x hc]
        exact (P.1 _).isLt
      have h2 := (rowSubCount_spec w a (almostFromSub w hp r u P Q) x).1 hlt
      exact lt_irrefl _ h2
  have hu_eq : (almostToSub w hw hp r (almostFromSub w hp r u P Q)).1 = u := Subtype.ext hrow
  change (⟨(almostToSub w hw hp r (almostFromSub w hp r u P Q)).1,
      (almostToSub w hw hp r (almostFromSub w hp r u P Q)).2⟩ :
      Σ u : subpartitions w r, Standard u.1 × SkewStandard w u.1) = ⟨u, (P, Q)⟩
  apply sigma_sub_ext hu_eq
  · intro x y hrow_xy hcol_xy
    have hx_lt : x.1.2.val < u.1 x.1.1 := by rw [hrow_xy, hcol_xy]; exact y.2
    rw [almostToSub_P, almostFromSub_snd_lt w hp r u P Q _ hx_lt]
    congr 1
    apply congrArg P.1
    apply Subtype.ext; apply Prod.ext hrow_xy (Fin.ext hcol_xy)
  · intro x y hxy
    have hnot : ¬ x.1.2.val < u.1 x.1.1 := by rw [hxy]; exact not_lt.mpr y.2.1
    rw [almostToSub_Q, almostFromSub_fst, almostFromSub_snd_ge w hp r u P Q ⟨x.1, x.2.2⟩ hnot]
    have hQeq : Q.1 ⟨x.1, ⟨Nat.le_of_not_lt hnot, x.2.2⟩⟩ = Q.1 y :=
      congrArg Q.1 (Subtype.ext hxy)
    rw [hQeq]
    dsimp only
    omega

lemma card_almost_eq_sum_subpartitions (w : Fin n → ℕ) (hw : Antitone w) (hp : ∀ i, 0 < w i)
    (r : Fin n) :
    let a := lastCell w r (hp r)
    Fintype.card (Almost w a) =
      ∑ u ∈ subpartitions w r, Fintype.card (Standard u) * Fintype.card (SkewStandard w u) := by
  dsimp only
  let e : Almost w (lastCell w r (hp r)) ≃
      Σ u : subpartitions w r, Standard u.1 × SkewStandard w u.1 :=
    { toFun := almostToSub w hw hp r
      invFun := fun p => almostFromSub w hp r p.1 p.2.1 p.2.2
      left_inv := almostToSub_left_inv w hw hp r
      right_inv := almostToSub_right_inv w hw hp r }
  let fStd : ∀ u : subpartitions w r, Fintype (Standard u.1) := fun _ => inferInstance
  let fSkew : ∀ u : subpartitions w r, Fintype (SkewStandard w u.1) := fun _ => inferInstance
  let fProd : ∀ u : subpartitions w r, Fintype (Standard u.1 × SkewStandard w u.1) :=
    fun u => @instFintypeProd _ _ (fStd u) (fSkew u)
  let fSig : Fintype (Σ u : subpartitions w r, Standard u.1 × SkewStandard w u.1) :=
    @Sigma.instFintype _ _ fProd _
  have h1 : Fintype.card (Almost w (lastCell w r (hp r))) = @Fintype.card _ fSig :=
    @Fintype.card_congr _ _ _ fSig e
  have h2 : @Fintype.card _ fSig = ∑ u : subpartitions w r, @Fintype.card _ (fProd u) :=
    @Fintype.card_sigma _ _ _ fProd
  have h3 : ∀ u : subpartitions w r,
      @Fintype.card _ (fProd u) = Fintype.card (Standard u.1) * Fintype.card (SkewStandard w u.1) :=
    fun u => @Fintype.card_prod _ _ (fStd u) (fSkew u)
  rw [h1, h2, Finset.sum_congr rfl fun u _ => h3 u]
  exact Finset.sum_coe_sort (subpartitions w r)
    (fun u => Fintype.card (Standard u) * Fintype.card (SkewStandard w u))

end Module1

/-! Module 2: Aitken determinant formula for skew standard Young tableaux -/

section Module2

variable {n : ℕ}

lemma invFact_sub_one (z : ℤ) : invFact (z - 1) = (z : ℝ) * invFact z := by
  unfold invFact
  by_cases h1 : 0 ≤ z - 1
  · have h2 : 0 ≤ z := by omega
    rw [if_pos h1, if_pos h2]
    have hnat : z.toNat = (z - 1).toNat + 1 := by omega
    have hzcast : (z : ℝ) = ((z - 1).toNat + 1 : ℕ) := by
      have : z = ((z - 1).toNat + 1 : ℕ) := by omega
      exact_mod_cast this
    rw [hnat, hzcast, Nat.factorial_succ, Nat.cast_mul, mul_inv]
    have hne : (((z - 1).toNat + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hne]
  · rw [if_neg h1]
    by_cases h2 : 0 ≤ z
    · rw [if_pos h2]
      have hz0 : z = 0 := by omega
      simp [hz0]
    · rw [if_neg h2, mul_zero]

lemma invFact_zero : invFact 0 = 1 := by
  simp [invFact]

lemma invFact_of_neg {z : ℤ} (hz : z < 0) : invFact z = 0 := by
  simp [invFact, not_le.mpr hz]

lemma det_eq_zero_of_lower_left_zero (M : Matrix (Fin n) (Fin n) ℝ) (k : Fin n)
    (h : ∀ i j : Fin n, k ≤ i → j ≤ k → M i j = 0) : M.det = 0 := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  apply Finset.sum_eq_zero
  intro σ _
  have hex : ∃ i : Fin n, k ≤ i ∧ σ i ≤ k := by
    by_contra hall
    push Not at hall
    let S : Finset (Fin n) := Finset.univ.filter fun i => k ≤ i
    let T : Finset (Fin n) := Finset.univ.filter fun j => k < j
    have hle : S.card ≤ T.card := by
      apply Finset.card_le_card_of_injOn σ
      · intro i hi
        simp only [S, T, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hall i hi
      · intro i₁ _ i₂ _ heq; exact σ.injective heq
    have hTS : T ⊂ S := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨k, ?_, ?_⟩
        · simp [S]
        · simp [T]
      · intro j hj
        simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact le_of_lt hj
    exact not_lt_of_ge hle (Finset.card_lt_card hTS)
  rcases hex with ⟨i, hi, hσi⟩
  have hprod : ∏ j : Fin n, M.transpose (σ j) j = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by simpa [Matrix.transpose_apply] using h i (σ i) hi hσi)
  rw [hprod, smul_zero]

lemma det_eq_zero_of_upper_right_zero (M : Matrix (Fin n) (Fin n) ℝ) (k : Fin n)
    (h : ∀ i j : Fin n, i ≤ k → k ≤ j → M i j = 0) : M.det = 0 := by
  rw [← Matrix.det_transpose]
  exact det_eq_zero_of_lower_left_zero M.transpose k fun i j hi hj => h j i hj hi

lemma sum_det_update_sub_one (a b : Fin n → ℤ) :
    ∑ k : Fin n, (Matrix.of fun i j => invFact (Function.update a k (a k - 1) i - b j)).det =
      (∑ k : Fin n, ((a k - b k : ℤ) : ℝ)) * (Matrix.of fun i j => invFact (a i - b j)).det := by
  have hstep : ∀ k : Fin n,
      (Matrix.of fun i j => invFact (Function.update a k (a k - 1) i - b j)).det =
        ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ •
          (((a k - b (σ k) : ℤ) : ℝ) * ∏ i : Fin n, invFact (a i - b (σ i))) := by
    intro k
    rw [← Matrix.det_transpose, Matrix.det_apply]
    apply Finset.sum_congr rfl
    intro σ _
    congr 1
    have hmul : ∏ i : Fin n, invFact (Function.update a k (a k - 1) i - b (σ i)) =
        ((a k - b (σ k) : ℤ) : ℝ) * ∏ i : Fin n, invFact (a i - b (σ i)) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
      have hk : invFact (Function.update a k (a k - 1) k - b (σ k)) =
          ((a k - b (σ k) : ℤ) : ℝ) * invFact (a k - b (σ k)) := by
        simp only [Function.update_self]
        have : a k - 1 - b (σ k) = (a k - b (σ k)) - 1 := by ring
        rw [this, invFact_sub_one]
      rw [hk, mul_assoc]
      congr 2
      apply Finset.prod_congr rfl
      intro i hi
      have hik : i ≠ k := (Finset.mem_erase.mp hi).1
      simp [Function.update_of_ne hik]
    simpa [Matrix.transpose_apply] using hmul
  simp_rw [hstep]
  rw [Finset.sum_comm]
  rw [← Matrix.det_transpose, Matrix.det_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  have hsum_perm : ∑ k : Fin n, ((a k - b (σ k) : ℤ) : ℝ) = ∑ k : Fin n, ((a k - b k : ℤ) : ℝ) := by
    simp only [Int.cast_sub, Finset.sum_sub_distrib]
    congr 1
    exact Equiv.sum_comp σ (fun j => (b j : ℝ))
  calc
    ∑ k : Fin n, Equiv.Perm.sign σ • (((a k - b (σ k) : ℤ) : ℝ) * ∏ i, invFact (a i - b (σ i)))
      = Equiv.Perm.sign σ • ∑ k : Fin n, (((a k - b (σ k) : ℤ) : ℝ) * ∏ i, invFact (a i - b (σ i))) := by
          rw [← Finset.smul_sum]
    _ = Equiv.Perm.sign σ • ((∑ k : Fin n, ((a k - b (σ k) : ℤ) : ℝ)) * ∏ i, invFact (a i - b (σ i))) := by
          rw [Finset.sum_mul]
    _ = Equiv.Perm.sign σ • ((∑ k : Fin n, ((a k - b k : ℤ) : ℝ)) * ∏ i, invFact (a i - b (σ i))) := by
          rw [hsum_perm]
    _ = (∑ k : Fin n, ((a k - b k : ℤ) : ℝ)) * Equiv.Perm.sign σ • ∏ i, invFact (a i - b (σ i)) := by
          rw [Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul]; ring

def isSkewCorner (w u : Fin n → ℕ) (k : Fin n) : Prop :=
  u k < w k ∧ ∀ h : k.val + 1 < n, w ⟨k.val + 1, h⟩ < w k

lemma update_sub_one_antitone (w : Fin n → ℕ) (hw : Antitone w) (k : Fin n)
    (hc : ∀ h : k.val + 1 < n, w ⟨k.val + 1, h⟩ < w k) :
    Antitone (Function.update w k (w k - 1)) := by
  intro i j hij
  by_cases hi : i = k <;> by_cases hj : j = k
  · subst i; subst j; exact le_refl _
  · subst i
    simp only [Function.update_self, Function.update_of_ne hj]
    have hlt : k.val < j.val := lt_of_le_of_ne hij (fun h => hj (Fin.ext h.symm))
    have hk1 : k.val + 1 < n := by omega
    have hle1 : (⟨k.val + 1, hk1⟩ : Fin n) ≤ j := Nat.succ_le_of_lt hlt
    have h1 := hw hle1
    have h2 := hc hk1
    omega
  · subst j
    simp only [Function.update_self, Function.update_of_ne hi]
    have := hw hij
    omega
  · simp only [Function.update_of_ne hi, Function.update_of_ne hj]
    exact hw hij

lemma sigma_corner_ext {w u : Fin n → ℕ} {C : Finset (Fin n)}
    {k₁ k₂ : C} {t₁ : SkewStandard (Function.update w k₁.1 (w k₁.1 - 1)) u}
    {t₂ : SkewStandard (Function.update w k₂.1 (w k₂.1 - 1)) u}
    (hk : k₁ = k₂)
    (ht : ∀ (x : SkewCell (Function.update w k₁.1 (w k₁.1 - 1)) u)
            (y : SkewCell (Function.update w k₂.1 (w k₂.1 - 1)) u),
            x.1.1 = y.1.1 → x.1.2.val = y.1.2.val → (t₁.1 x).val = (t₂.1 y).val) :
    (⟨k₁, t₁⟩ : Σ k : C, SkewStandard (Function.update w k.1 (w k.1 - 1)) u) = ⟨k₂, t₂⟩ := by
  subst hk
  congr 1
  apply Subtype.ext; funext x
  exact Fin.ext (ht x x rfl rfl)

lemma card_skewStandard_eq_sum_corners (w u : Fin n → ℕ) (hw : Antitone w) (hu : Antitone u)
    (hle : ∀ i, u i ≤ w i) (m : ℕ) (hm : ∑ i, (w i - u i) = m + 1) :
    Fintype.card (SkewStandard w u) =
      ∑ k ∈ Finset.univ.filter (isSkewCorner w u),
        Fintype.card (SkewStandard (Function.update w k (w k - 1)) u) := by
  classical
  have hbij : ∀ t : SkewStandard w u, Function.Bijective t.1 := by
    intro t
    have hcard : Fintype.card (SkewCell w u) = Fintype.card (Fin (∑ i, (w i - u i))) := by
      rw [card_skewCell w u hle, Fintype.card_fin]
    exact (Fintype.bijective_iff_injective_and_card t.1).mpr ⟨t.2.1, hcard⟩
  let maxVal : Fin (∑ i, (w i - u i)) := ⟨m, by omega⟩
  have hmaxCell : ∀ t : SkewStandard w u, ∃! c : SkewCell w u, t.1 c = maxVal :=
    fun t => (hbij t).existsUnique maxVal
  let topCell : SkewStandard w u → SkewCell w u := fun t => Classical.choose (hmaxCell t)
  have htop_spec : ∀ t : SkewStandard w u, t.1 (topCell t) = maxVal := fun t => (Classical.choose_spec (hmaxCell t)).1
  have htop_corner : ∀ t : SkewStandard w u, isSkewCorner w u (topCell t).1.1 ∧
      (topCell t).1.2.val = w (topCell t).1.1 - 1 := by
    intro t
    set c := topCell t
    have hcol : c.1.2.val = w c.1.1 - 1 := by
      by_contra hne
      have hlt : c.1.2.val + 1 < w c.1.1 := by have := c.2.2; omega
      have hsum : c.1.2.val + 1 < ∑ i, w i :=
        lt_of_lt_of_le hlt (Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ c.1.1))
      let c' : SkewCell w u := ⟨(c.1.1, ⟨c.1.2.val + 1, hsum⟩), ⟨by dsimp only; have := c.2.1; omega, hlt⟩⟩
      have hclt : c < c' := by
        rw [skewCell_lt_iff]
        exact ⟨⟨le_refl _, Nat.le_succ _⟩, Or.inr (Nat.lt_succ_self _)⟩
      have htlt : (t.1 c).val < (t.1 c').val := t.2.2 hclt
      have htc : (t.1 c).val = m := congrArg Fin.val (htop_spec t)
      have htc' := (t.1 c').isLt
      omega
    refine ⟨⟨by have := c.2; omega, ?_⟩, hcol⟩
    intro hk1
    by_contra hc
    push Not at hc
    have hwk1 : w ⟨c.1.1.val + 1, hk1⟩ = w c.1.1 :=
      le_antisymm (hw (show c.1.1 ≤ ⟨c.1.1.val + 1, hk1⟩ from Nat.le_succ _)) hc
    have huk1 : u ⟨c.1.1.val + 1, hk1⟩ ≤ c.1.2.val :=
      le_trans (hu (show c.1.1 ≤ ⟨c.1.1.val + 1, hk1⟩ from Nat.le_succ _)) c.2.1
    let c' : SkewCell w u := ⟨(⟨c.1.1.val + 1, hk1⟩, c.1.2), ⟨huk1, by rw [hwk1]; exact c.2.2⟩⟩
    have hclt : c < c' := by
      rw [skewCell_lt_iff]
      exact ⟨⟨Nat.le_succ _, le_refl _⟩, Or.inl (Nat.lt_succ_self _)⟩
    have htlt : (t.1 c).val < (t.1 c').val := t.2.2 hclt
    have htc : (t.1 c).val = m := congrArg Fin.val (htop_spec t)
    have htc' := (t.1 c').isLt
    omega
  -- Equivalence with sigma over corners
  let C := Finset.univ.filter (isSkewCorner w u)
  have hsum_upd : ∀ k : C, ∑ i, (Function.update w k.1 (w k.1 - 1) i - u i) = m := by
    intro k
    have hk : isSkewCorner w u k.1 := (Finset.mem_filter.mp k.2).2
    have h1 := Finset.add_sum_erase Finset.univ (fun i => Function.update w k.1 (w k.1 - 1) i - u i) (Finset.mem_univ k.1)
    have h2 := Finset.add_sum_erase Finset.univ (fun i => w i - u i) (Finset.mem_univ k.1)
    have heq : ∑ i ∈ Finset.univ.erase k.1, (Function.update w k.1 (w k.1 - 1) i - u i) =
        ∑ i ∈ Finset.univ.erase k.1, (w i - u i) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
    simp only [Function.update_self] at h1
    have hpos := hk.1
    omega
  have hsum_w_upd : ∀ k : C, ∑ i, Function.update w k.1 (w k.1 - 1) i + 1 = ∑ i, w i := by
    intro k
    have hk : isSkewCorner w u k.1 := (Finset.mem_filter.mp k.2).2
    have h1 := Finset.add_sum_erase Finset.univ (Function.update w k.1 (w k.1 - 1)) (Finset.mem_univ k.1)
    have h2 := Finset.add_sum_erase Finset.univ w (Finset.mem_univ k.1)
    have heq : ∑ i ∈ Finset.univ.erase k.1, Function.update w k.1 (w k.1 - 1) i =
        ∑ i ∈ Finset.univ.erase k.1, w i := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
    simp only [Function.update_self] at h1
    have hpos := hk.1
    omega
  let toCorner : SkewStandard w u → Σ k : C, SkewStandard (Function.update w k.1 (w k.1 - 1)) u := fun t =>
    let k : C := ⟨(topCell t).1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (htop_corner t).1⟩⟩
    let w' := Function.update w k.1 (w k.1 - 1)
    let t' : SkewStandard w' u :=
      ⟨fun x =>
        let xw : SkewCell w u :=
          ⟨(x.1.1, ⟨x.1.2.val, by
            have h1 : ∑ i, w' i + 1 = ∑ i, w i := hsum_w_upd k
            have h2 := x.1.2.isLt
            omega⟩),
            ⟨x.2.1, by
              dsimp only
              have := x.2.2
              by_cases hi : x.1.1 = k.1
              · simp only [w', hi, Function.update_self] at this; rw [hi]; omega
              · simp only [w', Function.update_of_ne hi] at this; exact this⟩⟩
        have hne : xw ≠ topCell t := by
          intro heq
          have h1 := congrArg (fun z : SkewCell w u => z.1.1) heq
          have h2 := congrArg (fun z : SkewCell w u => z.1.2.val) heq
          dsimp only [xw] at h1 h2
          have hcol := (htop_corner t).2
          have hlt : x.1.2.val < Function.update w (topCell t).1.1 (w (topCell t).1.1 - 1) x.1.1 := x.2.2
          rw [h1, Function.update_self] at hlt
          omega
        have hlt : (t.1 xw).val < m := by
          have hne_val : t.1 xw ≠ maxVal := by
            intro hv
            exact hne (t.2.1 (hv.trans (htop_spec t).symm))
          have h1 := (t.1 xw).isLt
          have h2 : (t.1 xw).val ≠ m := fun h => hne_val (Fin.ext h)
          omega
        ⟨(t.1 xw).val, by rw [hsum_upd k]; exact hlt⟩,
        by
          intro x y hxy
          simp only [Fin.mk.injEq] at hxy
          have ht := t.2.1 (Fin.ext hxy)
          apply Subtype.ext; apply Prod.ext
          · exact congrArg (fun z : SkewCell w u => z.1.1) ht
          · exact Fin.ext (congrArg (fun z : SkewCell w u => z.1.2.val) ht),
        by
          intro x y hxy
          rw [Fin.lt_def]
          apply t.2.2
          rw [skewCell_lt_iff]
          exact (skewCell_lt_iff x y).1 hxy⟩
    ⟨k, t'⟩
  let fromCorner : (Σ k : C, SkewStandard (Function.update w k.1 (w k.1 - 1)) u) → SkewStandard w u :=
    fun ⟨k, t'⟩ =>
      let w' := Function.update w k.1 (w k.1 - 1)
      have hk : isSkewCorner w u k.1 := (Finset.mem_filter.mp k.2).2
      have hsum_k := hsum_upd k
      let shrink : (x : SkewCell w u) → ¬ (x.1.1 = k.1 ∧ x.1.2.val = w k.1 - 1) → SkewCell w' u :=
        fun x hx =>
          have hlt : x.1.2.val < w' x.1.1 := by
            by_cases hi : x.1.1 = k.1
            · simp only [w', hi, Function.update_self]
              have := x.2.2; rw [hi] at this
              have hne : x.1.2.val ≠ w k.1 - 1 := fun hc => hx ⟨hi, hc⟩
              omega
            · simp only [w', Function.update_of_ne hi]; exact x.2.2
          ⟨(x.1.1, ⟨x.1.2.val, lt_of_lt_of_le hlt
            (Finset.single_le_sum (f := w') (fun _ _ => Nat.zero_le _) (Finset.mem_univ x.1.1))⟩),
            ⟨x.2.1, hlt⟩⟩
      ⟨fun x =>
        if hx : x.1.1 = k.1 ∧ x.1.2.val = w k.1 - 1 then
          maxVal
        else
          ⟨(t'.1 (shrink x hx)).val, by have := (t'.1 (shrink x hx)).isLt; omega⟩,
        by
          intro x y hxy
          by_cases hx : x.1.1 = k.1 ∧ x.1.2.val = w k.1 - 1 <;>
            by_cases hy : y.1.1 = k.1 ∧ y.1.2.val = w k.1 - 1
          · apply Subtype.ext; apply Prod.ext (hx.1.trans hy.1.symm) (Fin.ext (hx.2.trans hy.2.symm))
          · simp only [dif_pos hx, dif_neg hy, Fin.mk.injEq, maxVal] at hxy
            have := (t'.1 (shrink y hy)).isLt; omega
          · simp only [dif_neg hx, dif_pos hy, Fin.mk.injEq, maxVal] at hxy
            have := (t'.1 (shrink x hx)).isLt; omega
          · simp only [dif_neg hx, dif_neg hy, Fin.mk.injEq] at hxy
            have ht' := t'.2.1 (Fin.ext hxy)
            apply Subtype.ext; apply Prod.ext
            · exact congrArg (fun z : SkewCell w' u => z.1.1) ht'
            · exact Fin.ext (congrArg (fun z : SkewCell w' u => z.1.2.val) ht'),
        by
          intro x y hxy
          have hlt := (skewCell_lt_iff x y).1 hxy
          by_cases hx : x.1.1 = k.1 ∧ x.1.2.val = w k.1 - 1
          · exfalso
            have h1 : x.1.1 ≤ y.1.1 := hlt.1.1
            rcases lt_or_eq_of_le h1 with hrow | hrow
            · rw [hx.1] at hrow
              have hk1 : k.1.val + 1 < n := by omega
              have hle1 : (⟨k.1.val + 1, hk1⟩ : Fin n) ≤ y.1.1 := Nat.succ_le_of_lt hrow
              have hw1 := hw hle1
              have hw2 := hk.2 hk1
              have hy2 := y.2.2
              omega
            · have hcol : x.1.2.val < y.1.2.val := by
                rcases hlt.2 with h | h
                · exact absurd hrow (ne_of_lt h)
                · exact h
              have hy2 := y.2.2
              rw [← hrow, hx.1] at hy2
              omega
          · by_cases hy : y.1.1 = k.1 ∧ y.1.2.val = w k.1 - 1
            · simp only [dif_neg hx, dif_pos hy, Fin.lt_def, maxVal]
              have := (t'.1 (shrink x hx)).isLt; omega
            · simp only [dif_neg hx, dif_neg hy, Fin.lt_def]
              apply t'.2.2
              rw [skewCell_lt_iff]
              exact hlt⟩
  let e : SkewStandard w u ≃ Σ k : C, SkewStandard (Function.update w k.1 (w k.1 - 1)) u :=
    { toFun := toCorner
      invFun := fromCorner
      left_inv := fun t => by
        apply Subtype.ext; funext x
        apply Fin.ext
        dsimp only [toCorner, fromCorner]
        by_cases hx : x.1.1 = (topCell t).1.1 ∧ x.1.2.val = w (topCell t).1.1 - 1
        · rw [dif_pos hx]
          have hxeq : x = topCell t := by
            apply Subtype.ext; apply Prod.ext hx.1 (Fin.ext (hx.2.trans (htop_corner t).2.symm))
          rw [hxeq]
          exact (congrArg Fin.val (htop_spec t)).symm
        · rw [dif_neg hx]
      right_inv := fun ⟨k, t'⟩ => by
        have hk : isSkewCorner w u k.1 := (Finset.mem_filter.mp k.2).2
        have hk1 : u k.1 < w k.1 := hk.1
        have hwk_pos : 0 < w k.1 := by omega
        let cornerCell : SkewCell w u :=
          ⟨(k.1, ⟨w k.1 - 1, lt_of_lt_of_le (Nat.sub_lt hwk_pos Nat.one_pos)
            (Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k.1))⟩),
            ⟨by dsimp only; omega, Nat.sub_lt hwk_pos Nat.one_pos⟩⟩
        have htop_eq : topCell (fromCorner ⟨k, t'⟩) = cornerCell := by
          have h1 : (fromCorner ⟨k, t'⟩).1 cornerCell = maxVal := by
            change (if _ : _ then maxVal else _) = maxVal
            rw [dif_pos ⟨rfl, rfl⟩]
          exact (hmaxCell (fromCorner ⟨k, t'⟩)).unique (htop_spec (fromCorner ⟨k, t'⟩)) h1
        have hk_eq : (toCorner (fromCorner ⟨k, t'⟩)).1 = k := by
          apply Subtype.ext
          exact congrArg (fun z : SkewCell w u => z.1.1) htop_eq
        apply sigma_corner_ext hk_eq
        intro x y hrow_xy hcol_xy
        change ((fromCorner ⟨k, t'⟩).1 _).val = (t'.1 y).val
        have hnot : ¬ (x.1.1 = k.1 ∧ x.1.2.val = w k.1 - 1) := by
          rintro ⟨h1, h2⟩
          have hy2 := y.2.2
          rw [← hrow_xy, h1, Function.update_self] at hy2
          omega
        change (if hx : x.1.1 = k.1 ∧ x.1.2.val = w k.1 - 1 then maxVal else _).val = (t'.1 y).val
        rw [dif_neg hnot]
        dsimp only
        congr 1
        apply congrArg t'.1
        apply Subtype.ext; apply Prod.ext hrow_xy (Fin.ext hcol_xy) }
  rw [Fintype.card_congr e, Fintype.card_sigma, ← Finset.sum_coe_sort C]

theorem card_skewStandard_eq_det (w u : Fin n → ℕ) (hw : Antitone w) (hu : Antitone u)
    (hle : ∀ i, u i ≤ w i) :
    (Fintype.card (SkewStandard w u) : ℝ) =
      ((∑ i, (w i - u i)).factorial : ℝ) *
        (Matrix.of fun i j : Fin n => invFact ((w i : ℤ) - u j - i.val + j.val)).det := by
  classical
  suffices haux : ∀ (m : ℕ) (w : Fin n → ℕ), Antitone w → (∀ i, u i ≤ w i) →
      ∑ i, (w i - u i) = m →
      (Fintype.card (SkewStandard w u) : ℝ) =
        (m.factorial : ℝ) *
          (Matrix.of fun i j : Fin n => invFact ((w i : ℤ) - u j - i.val + j.val)).det by
    exact haux (∑ i, (w i - u i)) w hw hle rfl
  intro m
  induction m with
  | zero =>
    intro w hw hle hm_def
    have heq : ∀ i, w i = u i := by
      intro i
      have h0 : w i - u i = 0 :=
        Finset.sum_eq_zero_iff.mp hm_def i (Finset.mem_univ i)
      have := hle i
      omega
    have hempty : IsEmpty (SkewCell w u) :=
      ⟨fun x => by have := x.2; have := heq x.1.1; omega⟩
    have hcard1 : Fintype.card (SkewStandard w u) = 1 := by
      have : Unique (SkewStandard w u) :=
        { default := ⟨fun x => (hempty.false x).elim,
            fun x => (hempty.false x).elim,
            fun x => (hempty.false x).elim⟩
          uniq := fun t => by apply Subtype.ext; funext x; exact (hempty.false x).elim }
      exact Fintype.card_unique
    rw [hcard1, Nat.cast_one, Nat.factorial_zero, Nat.cast_one, one_mul]
    symm
    have htri : (Matrix.of fun i j : Fin n => invFact ((w i : ℤ) - u j - i.val + j.val)).IsUpperTriangular := by
      intro i j hij
      simp only [Matrix.of_apply]
      apply invFact_of_neg
      have h1 : u i ≤ u j := hu (le_of_lt hij)
      have h2 := heq i
      have h3 : (j.val : ℤ) < i.val := by exact_mod_cast hij
      omega
    rw [Matrix.det_of_isUpperTriangular htri]
    apply Finset.prod_eq_one
    intro i _
    simp only [Matrix.of_apply, heq i]
    have : ((u i : ℤ) - u i - i.val + i.val) = 0 := by ring
    rw [this, invFact_zero]
  | succ m ih =>
    intro w hw hle hm_def
    rw [card_skewStandard_eq_sum_corners w u hw hu hle m hm_def]
    rw [Nat.cast_sum]
    let a : Fin n → ℤ := fun i => (w i : ℤ) - i.val
    let b : Fin n → ℤ := fun j => (u j : ℤ) - j.val
    have hmat : (Matrix.of fun i j : Fin n => invFact ((w i : ℤ) - u j - i.val + j.val)) =
        (Matrix.of fun i j : Fin n => invFact (a i - b j)) := by
      ext i j; simp only [Matrix.of_apply, a, b]; congr 1; ring
    rw [hmat, Nat.factorial_succ, Nat.cast_mul, mul_assoc]
    have hsum_ab : ∑ k : Fin n, ((a k - b k : ℤ) : ℝ) = ((m + 1 : ℕ) : ℝ) := by
      have h1 : ∀ k : Fin n, ((a k - b k : ℤ) : ℝ) = ((w k - u k : ℕ) : ℝ) := by
        intro k
        have hle_k := hle k
        have : a k - b k = ((w k - u k : ℕ) : ℤ) := by
          simp only [a, b]; omega
        rw [this, Int.cast_natCast]
      simp_rw [h1, ← Nat.cast_sum, hm_def]
    rw [← hsum_ab, mul_left_comm, ← sum_det_update_sub_one a b, Finset.mul_sum]
    have hfilter_eq :
        ∑ k ∈ Finset.univ.filter (isSkewCorner w u),
          (Fintype.card (SkewStandard (Function.update w k (w k - 1)) u) : ℝ) =
        ∑ k : Fin n,
          (m.factorial : ℝ) * (Matrix.of fun i j => invFact (Function.update a k (a k - 1) i - b j)).det := by
      rw [← Finset.sum_subset (Finset.filter_subset (isSkewCorner w u) Finset.univ)]
      · apply Finset.sum_congr rfl
        intro k hk
        have hck : isSkewCorner w u k := (Finset.mem_filter.mp hk).2
        let w' := Function.update w k (w k - 1)
        have hw' : Antitone w' := update_sub_one_antitone w hw k hck.2
        have hle' : ∀ i, u i ≤ w' i := by
          intro i
          by_cases hi : i = k
          · simp only [w', hi, Function.update_self]; have := hck.1; omega
          · simp only [w', Function.update_of_ne hi]; exact hle i
        have hm' : ∑ i, (w' i - u i) = m := by
          have h1 := Finset.add_sum_erase Finset.univ (fun i => w' i - u i) (Finset.mem_univ k)
          have h2 := Finset.add_sum_erase Finset.univ (fun i => w i - u i) (Finset.mem_univ k)
          have heq : ∑ i ∈ Finset.univ.erase k, (w' i - u i) = ∑ i ∈ Finset.univ.erase k, (w i - u i) := by
            apply Finset.sum_congr rfl
            intro i hi
            simp only [w', Function.update_of_ne (Finset.mem_erase.mp hi).1]
          have hw'k : w' k = w k - 1 := Function.update_self k (w k - 1) w
          rw [hw'k] at h1
          have := hck.1
          omega
        rw [ih w' hw' hle' hm']
        congr 2
        ext i j
        simp only [Matrix.of_apply]
        congr 1
        by_cases hi : i = k
        · subst hi
          simp only [w', Function.update_self, a, b]
          have := hck.1
          omega
        · simp only [w', Function.update_of_ne hi, a, b]
          ring
      · intro k _ hk_not
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk_not
        suffices hzero : (Matrix.of fun i j => invFact (Function.update a k (a k - 1) i - b j)).det = 0 by
          rw [hzero, mul_zero]
        by_cases hrow : ∃ h : k.val + 1 < n, w k ≤ w ⟨k.val + 1, h⟩
        · rcases hrow with ⟨hk1, hwk1⟩
          let k' : Fin n := ⟨k.val + 1, hk1⟩
          have hwk_eq : w k' = w k := le_antisymm (hw (show k ≤ k' from Nat.le_succ _)) hwk1
          have hne : k ≠ k' := fun h => by have := congrArg Fin.val h; dsimp [k'] at this; omega
          apply Matrix.det_zero_of_row_eq hne
          funext j
          simp only [Matrix.of_apply, Function.update_self, Function.update_of_ne hne.symm, a]
          congr 1
          have : (k'.val : ℤ) = (k.val : ℤ) + 1 := by simp [k']
          rw [hwk_eq, this]
          ring
        · push Not at hrow
          have hwu : w k = u k := by
            have hle_k := hle k
            by_contra hne
            exact hk_not ⟨lt_of_le_of_ne hle_k (Ne.symm hne), hrow⟩
          apply det_eq_zero_of_lower_left_zero _ k
          intro i j hi hj
          simp only [Matrix.of_apply]
          apply invFact_of_neg
          have hbj : b k ≤ b j := by
            have h1 : u k ≤ u j := hu hj
            have h2 : (j.val : ℤ) ≤ k.val := by exact_mod_cast hj
            simp only [b]; omega
          have hai : Function.update a k (a k - 1) i ≤ a k - 1 := by
            by_cases hik : i = k
            · simp [hik]
            · rw [Function.update_of_ne hik]
              have hlt : k.val < i.val := lt_of_le_of_ne hi (fun h => hik (Fin.ext h.symm))
              have hk1 : k.val + 1 < n := by omega
              have hle1 : (⟨k.val + 1, hk1⟩ : Fin n) ≤ i := Nat.succ_le_of_lt hlt
              have h1 : w i ≤ w ⟨k.val + 1, hk1⟩ := hw hle1
              have h2 : w ⟨k.val + 1, hk1⟩ < w k := hrow hk1
              simp only [a]; omega
          have hab : a k = b k := by simp only [a, b, hwu]
          omega
    exact hfilter_eq

theorem card_standard_eq_det (u : Fin n → ℕ) (hu : Antitone u) :
    (Fintype.card (Standard u) : ℝ) =
      ((∑ i, u i).factorial : ℝ) *
        (Matrix.of fun i j : Fin n => invFact ((u i : ℤ) - i.val + j.val)).det := by
  rw [card_standard_eq_card_skewStandard_zero]
  have h := card_skewStandard_eq_det u (fun _ => 0) hu (fun _ _ _ => le_refl 0) (fun _ => Nat.zero_le _)
  simpa using h

end Module2

/-! Module 3: Cauchy-Binet and determinant of `almostMatrix` -/

section Module3

lemma strictAnti_eq_of_image_eq {n : ℕ} {ι : Type*} [LinearOrder ι]
    (g₁ g₂ : Fin n → ι) (h₁ : StrictAnti g₁) (h₂ : StrictAnti g₂)
    (himg : Finset.univ.image g₁ = Finset.univ.image g₂) : g₁ = g₂ := by
  have hall : ∀ k : ℕ, ∀ (hk : k < n), g₁ ⟨k, hk⟩ = g₂ ⟨k, hk⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      let i : Fin n := ⟨k, hk⟩
      have hmem1 : g₁ i ∈ Finset.univ.image g₂ := by
        rw [← himg]; exact Finset.mem_image_of_mem g₁ (Finset.mem_univ i)
      rcases Finset.mem_image.mp hmem1 with ⟨j, _, hj⟩
      have hmem2 : g₂ i ∈ Finset.univ.image g₁ := by
        rw [himg]; exact Finset.mem_image_of_mem g₂ (Finset.mem_univ i)
      rcases Finset.mem_image.mp hmem2 with ⟨l, _, hl⟩
      have hjge : i ≤ j := by
        by_contra hlt
        push Not at hlt
        have h1 : g₁ j = g₂ j := ih j.val hlt j.isLt
        rw [← h1] at hj
        exact ne_of_lt hlt (h₁.injective hj)
      have hlge : i ≤ l := by
        by_contra hlt
        push Not at hlt
        have h1 : g₁ l = g₂ l := ih l.val hlt l.isLt
        rw [h1] at hl
        exact ne_of_lt hlt (h₂.injective hl)
      have hle1 : g₁ i ≤ g₂ i := by
        rw [← hj]; exact h₂.antitone hjge
      have hle2 : g₂ i ≤ g₁ i := by
        rw [← hl]; exact h₁.antitone hlge
      exact le_antisymm hle1 hle2
  funext i
  exact hall i.val i.isLt

lemma det_mul_cauchyBinet {n : ℕ} {ι : Type*} [Fintype ι] [LinearOrder ι]
    (P : Matrix (Fin n) ι ℝ) (Q : Matrix ι (Fin n) ℝ) :
    (P * Q).det =
      ∑ g ∈ Finset.univ.filter (fun f : Fin n → ι => StrictAnti f),
        (P.submatrix id g).det * (Q.submatrix g id).det := by
  classical
  have h1 : (P * Q).det = ∑ f : Fin n → ι, (∏ i, Q (f i) i) * (P.submatrix id f).det := by
    rw [Matrix.det_apply]
    simp_rw [Matrix.mul_apply, Fintype.prod_sum, Finset.smul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro f _
    rw [Matrix.det_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    simp only [Matrix.submatrix_apply, id_eq]
    rw [Finset.prod_mul_distrib, Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul]
    ring
  rw [h1]
  have h2 : ∑ f : Fin n → ι, (∏ i, Q (f i) i) * (P.submatrix id f).det =
      ∑ f ∈ Finset.univ.filter (fun f : Fin n → ι => Function.Injective f),
        (∏ i, Q (f i) i) * (P.submatrix id f).det := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro f _ hnot
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
    unfold Function.Injective at hnot
    push Not at hnot
    rcases hnot with ⟨i, j, hij, hne⟩
    have hdet0 : (P.submatrix id f).det = 0 := by
      rw [← Matrix.det_transpose]
      apply Matrix.det_zero_of_row_eq hne
      funext k
      simp [Matrix.transpose_apply, hij]
    rw [hdet0, mul_zero]
  rw [h2]
  let SA := Finset.univ.filter (fun f : Fin n → ι => StrictAnti f)
  let INJ := Finset.univ.filter (fun f : Fin n → ι => Function.Injective f)
  have h3 : ∑ f ∈ INJ, (∏ i, Q (f i) i) * (P.submatrix id f).det =
      ∑ p ∈ SA ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin n))),
        (∏ i, Q (p.1 (p.2 i)) i) * (P.submatrix id (p.1 ∘ p.2)).det := by
    symm
    apply Finset.sum_bij (fun p _ => p.1 ∘ p.2)
    · intro p hp
      simp only [SA, INJ, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp.1.injective.comp p.2.injective
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [SA, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      have himg : Finset.univ.image p₁.1 = Finset.univ.image p₂.1 := by
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩
          refine ⟨p₂.2 (p₁.2.symm i), ?_⟩
          have h := congrFun heq (p₁.2.symm i)
          simpa using h.symm
        · rintro ⟨i, rfl⟩
          refine ⟨p₁.2 (p₂.2.symm i), ?_⟩
          have h := congrFun heq (p₂.2.symm i)
          simpa using h
      have hg : p₁.1 = p₂.1 := strictAnti_eq_of_image_eq p₁.1 p₂.1 hp₁.1 hp₂.1 himg
      have hτ : p₁.2 = p₂.2 := by
        apply Equiv.ext
        intro i
        have h := congrFun heq i
        simp only [Function.comp_apply, hg] at h
        exact hp₂.1.injective h
      exact Prod.ext hg hτ
    · intro f hf
      simp only [INJ, Finset.mem_filter, Finset.mem_univ, true_and] at hf
      let S := Finset.univ.image f
      have hcard : S.card = n := by
        rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
      let iso := S.orderIsoOfFin hcard
      let g : Fin n → ι := fun i => (iso (Fin.rev i)).1
      have hg : StrictAnti g := by
        intro i j hij
        exact iso.strictMono (Fin.rev_lt_rev.mpr hij)
      have hbij : Function.Bijective (fun i : Fin n => (⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩ : S)) := by
        refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
        · intro i j hij
          exact hf (congrArg Subtype.val hij)
        · rw [Fintype.card_fin, Fintype.card_coe, hcard]
      let eS : Fin n ≃ S := Equiv.ofBijective _ hbij
      let τ : Equiv.Perm (Fin n) := (eS.trans iso.toEquiv.symm).trans Fin.revPerm
      refine ⟨(g, τ), ?_, ?_⟩
      · simp only [SA, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hg, trivial⟩
      · funext i
        simp only [Function.comp_apply, g, τ, Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_rev]
        change (iso (iso.symm (eS i))).1 = f i
        simp [eS]
    · intro p _; rfl
  rw [h3, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro g _
  have hterm : ∀ τ : Equiv.Perm (Fin n),
      (∏ i, Q (g (τ i)) i) * (P.submatrix id (g ∘ τ)).det =
        (P.submatrix id g).det * (Equiv.Perm.sign τ • ∏ i, Q (g (τ i)) i) := by
    intro τ
    have hsub : P.submatrix id (g ∘ τ) = (P.submatrix id g).submatrix id τ := by
      ext i j; rfl
    rw [hsub, Matrix.det_permute', Units.smul_def, zsmul_eq_mul]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  rw [Matrix.det_apply]
  rfl

lemma binom_one_sub_sum (m : ℕ) (t : ℝ) :
    ∑ k ∈ Finset.range (m + 1),
      invFact (k : ℤ) * invFact ((m - k : ℕ) : ℤ) * t ^ k * (1 - t) ^ (m - k) =
      invFact (m : ℤ) := by
  have hbinom := add_pow t (1 - t) m
  have h1 : t + (1 - t) = (1 : ℝ) := by ring
  rw [h1, one_pow] at hbinom
  have hfac_ne : (m.factorial : ℝ) ≠ 0 := by positivity
  have hinv : invFact (m : ℤ) = (m.factorial : ℝ)⁻¹ := by simp [invFact]
  rw [hinv]
  apply mul_left_cancel₀ hfac_ne
  rw [mul_inv_cancel₀ hfac_ne, Finset.mul_sum]
  trans (∑ k ∈ Finset.range (m + 1), t ^ k * (1 - t) ^ (m - k) * (m.choose k : ℝ))
  · apply Finset.sum_congr rfl
    intro k hk
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hck : (m.choose k : ℝ) * (k.factorial : ℝ) * ((m - k).factorial : ℝ) = (m.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkm
    have hk_ne : (k.factorial : ℝ) ≠ 0 := by positivity
    have hmk_ne : ((m - k).factorial : ℝ) ≠ 0 := by positivity
    simp only [invFact, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast]
    rw [← hck]
    field_simp [hk_ne, hmk_ne]
  · exact hbinom.symm

lemma det_almostMatrix_eq_sum {n : ℕ} (w : Fin n → ℕ) (hw : Antitone w) (hp : ∀ i, 0 < w i)
    (r : Fin n) (t : ℝ) :
    (almostMatrix w r t).det =
      ∑ u ∈ subpartitions w r,
        (Fintype.card (Standard u) : ℝ) * (Fintype.card (SkewStandard w u) : ℝ) /
          (((∑ i, u i).factorial : ℝ) * ((∑ i, (w i - u i)).factorial : ℝ)) *
          t ^ (∑ i, u i) * (1 - t) ^ (∑ i, (w i - u i)) := by
  classical
  have hn : 0 < n := Nat.pos_of_ne_zero (by intro h; subst h; exact Fin.elim0 r)
  let a : Fin n → ℤ := fun k => (w k : ℤ) - k.val
  have ha_anti : StrictAnti a := by
    intro i j hij
    simp only [a]
    have h1 : w j ≤ w i := hw (le_of_lt hij)
    have h2 : (i.val : ℤ) < j.val := by exact_mod_cast hij
    omega
  let low : ℤ := -((n - 1 : ℕ) : ℤ)
  let top : ℤ := a ⟨0, hn⟩
  let U : Finset ℤ := Finset.Icc low top
  have ha_mem : ∀ k : Fin n, a k ∈ U := by
    intro k
    rw [Finset.mem_Icc]
    refine ⟨?_, ?_⟩
    · simp only [low, a]; omega
    · simp only [top]
      exact ha_anti.antitone (Nat.zero_le k.val)
  let P : Matrix (Fin n) U ℝ := Matrix.of fun i b =>
    if (i < r ∧ a r < b.1) ∨ (i = r ∧ b.1 = a r) ∨ (r < i ∧ b.1 < a r) then
      invFact (a i - b.1) * (1 - t) ^ (a i - b.1).toNat
    else 0
  let Q : Matrix U (Fin n) ℝ := Matrix.of fun b j =>
    invFact (b.1 + j.val) * t ^ (b.1 + j.val).toNat
  have hPQ : P * Q = almostMatrix w r t := by
    ext i j
    simp only [Matrix.mul_apply, almostMatrix, Matrix.of_apply]
    by_cases hlt : i < r
    · rw [if_pos hlt]
      have hcond : ∀ b : U,
          ((i < r ∧ a r < b.1) ∨ (i = r ∧ b.1 = a r) ∨ (r < i ∧ b.1 < a r)) ↔ a r < b.1 := by
        intro b; constructor
        · rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩)
          · exact h
          · exact absurd h (ne_of_lt hlt)
          · exact absurd (lt_trans hlt h) (lt_irrefl _)
        · intro h; exact Or.inl ⟨hlt, h⟩
      trans ∑ b ∈ Finset.Ioc (a r) (a i),
          invFact (a i - b) * (1 - t) ^ (a i - b).toNat *
            (invFact (b + j.val) * t ^ (b + j.val).toNat)
      · have hsub : Finset.Ioc (a r) (a i) ⊆ U := by
          intro b hb
          rw [Finset.mem_Ioc] at hb
          rw [Finset.mem_Icc]
          have h1 := (Finset.mem_Icc.mp (ha_mem r)).1
          have h2 := (Finset.mem_Icc.mp (ha_mem i)).2
          omega
        trans ∑ b ∈ U, if a r < b then
            invFact (a i - b) * (1 - t) ^ (a i - b).toNat *
              (invFact (b + j.val) * t ^ (b + j.val).toNat)
          else 0
        · rw [← Finset.sum_coe_sort U]
          apply Finset.sum_congr rfl
          intro b _
          simp only [P, Q, Matrix.of_apply, hcond b]
          split_ifs <;> ring
        · symm
          rw [← Finset.sum_subset hsub]
          · apply Finset.sum_congr rfl
            intro b hb
            rw [if_pos (Finset.mem_Ioc.mp hb).1]
          · intro b _ hnot
            split_ifs with hgt
            · have hle : a i < b := by
                by_contra hc; push Not at hc
                exact hnot (Finset.mem_Ioc.mpr ⟨hgt, hc⟩)
              rw [invFact_of_neg (by omega), zero_mul, zero_mul]
            · rfl
      · apply Finset.sum_congr rfl
        intro b _; ring
    · rw [if_neg hlt]
      by_cases heq : i = r
      · rw [if_pos heq]
        subst heq
        let br : U := ⟨a i, ha_mem i⟩
        rw [Finset.sum_eq_single br]
        · simp only [P, Q, Matrix.of_apply, br, a, lt_irrefl, false_and, true_and, true_or,
            or_true, ↓reduceIte, sub_self, invFact_zero, Int.toNat_zero, pow_zero, mul_one,
            one_mul]
        · intro b _ hne
          have hval : b.1 ≠ a i := fun h => hne (Subtype.ext h)
          have hP0 : P i b = 0 := by
            have hf : ¬ ((i < i ∧ a i < b.1) ∨ (i = i ∧ b.1 = a i) ∨ (i < i ∧ b.1 < a i)) := by
              simp [hval]
            show (if (i < i ∧ a i < b.1) ∨ (i = i ∧ b.1 = a i) ∨ (i < i ∧ b.1 < a i) then _ else 0) = 0
            rw [if_neg hf]
          rw [hP0, zero_mul]
        · intro h; exact absurd (Finset.mem_univ br) h
      · rw [if_neg heq]
        have hgt : r < i := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
        have hair : a i < a r := ha_anti hgt
        by_cases hnn : 0 ≤ a i + j.val
        · set m := (a i + j.val).toNat with hm_def
          have hm_cast : (m : ℤ) = a i + j.val := Int.toNat_of_nonneg hnn
          change ∑ b : U, P i b * Q b j = invFact (a i + j.val)
          rw [← hm_cast, ← binom_one_sub_sum m t]
          -- Reindex sum over k in range (m+1) via b = k - j.val
          symm
          apply Finset.sum_bij_ne_zero (fun (k : ℕ) hk _ => (⟨(k : ℤ) - j.val, by
            rw [Finset.mem_Icc]
            have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            have htop := (Finset.mem_Icc.mp (ha_mem i)).2
            simp only [low]
            omega⟩ : U))
          · intro _ _ _; exact Finset.mem_univ _
          · intro k₁ _ _ k₂ _ _ h
            have h1 := congrArg Subtype.val h
            dsimp at h1
            omega
          · intro b _ hne
            have hbi : b.1 ≤ a i := by
              by_contra hc; push Not at hc
              apply hne
              simp only [P, Q, Matrix.of_apply]
              split_ifs
              · rw [invFact_of_neg (by omega), zero_mul, zero_mul]
              · rw [zero_mul]
            have hbj : 0 ≤ b.1 + j.val := by
              by_contra hc; push Not at hc
              apply hne
              simp only [P, Q, Matrix.of_apply]
              rw [invFact_of_neg hc, zero_mul, mul_zero]
            refine ⟨(b.1 + j.val).toNat, ?_, ?_, ?_⟩
            · rw [Finset.mem_range]; omega
            · intro hz
              apply hne
              simp only [P, Q, Matrix.of_apply]
              have hbr : b.1 < a r := lt_of_le_of_lt hbi hair
              rw [if_pos (Or.inr (Or.inr ⟨hgt, hbr⟩))]
              have h1 : ((b.1 + j.val).toNat : ℤ) = b.1 + j.val := Int.toNat_of_nonneg hbj
              have h2 : ((m - (b.1 + j.val).toNat : ℕ) : ℤ) = a i - b.1 := by omega
              have h3 : (a i - b.1).toNat = m - (b.1 + j.val).toNat := by omega
              rw [h1, h2] at hz
              rw [h3]
              linear_combination hz
            · apply Subtype.ext; dsimp; omega
          · intro k hk _
            have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            have hbr : (k : ℤ) - j.val < a r := by omega
            have hcond : (i < r ∧ a r < (k : ℤ) - j.val) ∨ (i = r ∧ (k : ℤ) - j.val = a r) ∨
                (r < i ∧ (k : ℤ) - j.val < a r) := Or.inr (Or.inr ⟨hgt, hbr⟩)
            simp only [P, Q, Matrix.of_apply, if_pos hcond]
            have h1 : (k : ℤ) - j.val + j.val = (k : ℤ) := by ring
            have h2 : a i - ((k : ℤ) - j.val) = ((m - k : ℕ) : ℤ) := by omega
            rw [h1, h2, Int.toNat_natCast, Int.toNat_natCast]
            ring
        · change ∑ b : U, P i b * Q b j = invFact (a i + j.val)
          rw [invFact_of_neg (not_le.mp hnn)]
          apply Finset.sum_eq_zero
          intro b _
          simp only [P, Q, Matrix.of_apply]
          by_cases hbj : 0 ≤ b.1 + j.val
          · have hlt_ab : a i - b.1 < 0 := by omega
            split_ifs
            · rw [invFact_of_neg hlt_ab, zero_mul, zero_mul]
            · rw [zero_mul]
          · rw [invFact_of_neg (not_le.mp hbj), zero_mul, mul_zero]
  rw [← hPQ, det_mul_cauchyBinet P Q]
  -- Evaluate each StrictAnti g : Fin n → U
  let SA := Finset.univ.filter (fun f : Fin n → U => StrictAnti f)
  let Good := SA.filter (fun g => (g r).1 = a r ∧ ∀ i, (g i).1 ≤ a i)
  have hrestrict :
      ∑ g ∈ SA, (P.submatrix id g).det * (Q.submatrix g id).det =
      ∑ g ∈ Good, (P.submatrix id g).det * (Q.submatrix g id).det := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro g hgSA hnotGood
    have hg : StrictAnti g := (Finset.mem_filter.mp hgSA).2
    simp only [Finset.mem_filter, hgSA, true_and] at hnotGood
    suffices hP0 : (P.submatrix id g).det = 0 by rw [hP0, zero_mul]
    by_cases hgr : (g r).1 = a r
    · push Not at hnotGood
      rcases hnotGood hgr with ⟨k, hgk⟩
      apply det_eq_zero_of_lower_left_zero _ k
      intro i j hi hj
      simp only [Matrix.submatrix_apply, id_eq, P, Matrix.of_apply]
      split_ifs
      · have h1 : a i ≤ a k := ha_anti.antitone hi
        have h2 : (g k).1 ≤ (g j).1 := hg.antitone hj
        rw [invFact_of_neg (by omega), zero_mul]
      · rfl
    · rcases lt_or_gt_of_ne hgr with hlt | hgt
      · apply det_eq_zero_of_upper_right_zero _ r
        intro i j hi hj
        simp only [Matrix.submatrix_apply, id_eq, P, Matrix.of_apply]
        have hgj : (g j).1 < a r := lt_of_le_of_lt (hg.antitone hj) hlt
        have hf : ¬ ((i < r ∧ a r < (g j).1) ∨ (i = r ∧ (g j).1 = a r) ∨ (r < i ∧ (g j).1 < a r)) := by
          rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩)
          · exact not_lt_of_gt hgj h
          · exact ne_of_lt hgj h
          · exact not_lt_of_ge hi h
        rw [if_neg hf]
      · apply det_eq_zero_of_lower_left_zero _ r
        intro i j hi hj
        simp only [Matrix.submatrix_apply, id_eq, P, Matrix.of_apply]
        have hgj : a r < (g j).1 := lt_of_lt_of_le hgt (hg.antitone hj)
        have hf : ¬ ((i < r ∧ a r < (g j).1) ∨ (i = r ∧ (g j).1 = a r) ∨ (r < i ∧ (g j).1 < a r)) := by
          rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩)
          · exact not_lt_of_ge hi h
          · exact ne_of_gt hgj h
          · exact not_lt_of_gt hgj h
        rw [if_neg hf]
  rw [hrestrict]
  -- Helper: strict antitone on Fin n drops by at least j - i
  have hstep_gen : ∀ (g : Fin n → U), StrictAnti g → ∀ (d : ℕ) (x y : Fin n),
      y.val = x.val + d → (g y).1 + d ≤ (g x).1 := by
    intro g hanti d
    induction d with
    | zero =>
      intro x y hxy
      have : x = y := Fin.ext (by omega)
      subst this; simp
    | succ d ih =>
      intro x y hxy
      let y' : Fin n := ⟨y.val - 1, by omega⟩
      have h1' := ih x y' (by dsimp only [y']; omega)
      have hlt' : y' < y := by rw [Fin.lt_def]; dsimp only [y']; omega
      have h2' : (g y).1 < (g y').1 := hanti hlt'
      omega
  have hg_ge : ∀ g ∈ Good, ∀ k : Fin n, -(k.val : ℤ) ≤ (g k).1 := by
    intro g hg k
    have hanti : StrictAnti g := (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).2
    let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
    have hlast : low ≤ (g lastIdx).1 := (Finset.mem_Icc.mp (g lastIdx).2).1
    have hgap := hstep_gen g hanti (n - 1 - k.val) k lastIdx (by dsimp only [lastIdx]; omega)
    simp only [low] at hlast
    omega
  apply Finset.sum_bij (fun g _ k => ((g k).1 + k.val).toNat)
  · intro g hg
    have hanti_g : StrictAnti g := (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).2
    have hgr : (g r).1 = a r := (Finset.mem_filter.mp hg).2.1
    have hgle : ∀ i, (g i).1 ≤ a i := (Finset.mem_filter.mp hg).2.2
    rw [mem_subpartitions]
    refine ⟨?_, ?_, ?_⟩
    · intro i
      have h1 := hgle i
      have h2 := hg_ge g hg i
      simp only [a] at h1
      omega
    · intro i j hij
      rcases lt_or_eq_of_le hij with hlt | rfl
      · have h3 := hg_ge g hg i
        have h4 := hg_ge g hg j
        have hgap := hstep_gen g hanti_g (j.val - i.val) i j (by omega)
        change ((g j).1 + j.val).toNat ≤ ((g i).1 + i.val).toNat
        omega
      · exact le_refl _
    · have h1 := hg_ge g hg r
      change ((g r).1 + r.val).toNat = w r
      rw [hgr]; simp only [a]; omega
  · intro g₁ hg₁ g₂ hg₂ heq
    funext k
    apply Subtype.ext
    have h1 := hg_ge g₁ hg₁ k
    have h2 := hg_ge g₂ hg₂ k
    have hk := congrFun heq k
    omega
  · intro u hu
    rw [mem_subpartitions] at hu
    have hle : ∀ i, u i ≤ w i := hu.1
    have hanti : Antitone u := hu.2.1
    have hur : u r = w r := hu.2.2
    let g : Fin n → U := fun k => ⟨(u k : ℤ) - k.val, by
      rw [Finset.mem_Icc]
      have h1 : (u k : ℤ) - k.val ≤ a k := by simp only [a]; have := hle k; omega
      have h2 := (Finset.mem_Icc.mp (ha_mem k)).2
      simp only [low]
      omega⟩
    refine ⟨g, ?_, ?_⟩
    · simp only [Good, SA, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_, ?_⟩
      · intro i j hij
        change (u j : ℤ) - j.val < (u i : ℤ) - i.val
        have h1 : u j ≤ u i := hanti (le_of_lt hij)
        have h2 : (i.val : ℤ) < j.val := by exact_mod_cast hij
        omega
      · simp [g, a, hur]
      · intro i; simp only [g, a]; have := hle i; omega
    · funext k; simp only [g]; omega
  · intro g hg
    have hanti_g : StrictAnti g := (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).2
    have hgr : (g r).1 = a r := (Finset.mem_filter.mp hg).2.1
    have hgle : ∀ i, (g i).1 ≤ a i := (Finset.mem_filter.mp hg).2.2
    let u : Fin n → ℕ := fun k => ((g k).1 + k.val).toNat
    have hu_cast : ∀ k : Fin n, (u k : ℤ) = (g k).1 + k.val := fun k =>
      Int.toNat_of_nonneg (by have := hg_ge g hg k; omega)
    have hu_le : ∀ i, u i ≤ w i := by
      intro i
      have h1 := hgle i
      have h2 := hu_cast i
      simp only [a] at h1
      omega
    have hu_anti : Antitone u := by
      intro i j hij
      rcases lt_or_eq_of_le hij with hlt | rfl
      · have hgap := hstep_gen g hanti_g (j.val - i.val) i j (by omega)
        have h1 := hu_cast i; have h2 := hu_cast j
        omega
      · exact le_refl _
    -- Step A: (P.submatrix id g).det = (1 - t)^(∑ (w i - u i)) * det(invFact(a i - g j))
    have hPdet : (P.submatrix id g).det =
        (1 - t) ^ (∑ i, (w i - u i)) *
          (Matrix.of fun i j : Fin n => invFact ((w i : ℤ) - u j - i.val + j.val)).det := by
      rw [← Matrix.det_transpose, Matrix.det_apply, ← Matrix.det_transpose, Matrix.det_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro σ _
      rw [Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul]
      have hcomm : (1 - t) ^ (∑ i, (w i - u i)) * ((((Equiv.Perm.sign σ : ℤ) : ℝ)) *
          ∏ i : Fin n, (Matrix.of fun i j : Fin n => invFact ((w i : ℤ) - u j - i.val + j.val)).transpose (σ i) i) =
          (((Equiv.Perm.sign σ : ℤ) : ℝ)) * ((1 - t) ^ (∑ i, (w i - u i)) *
          ∏ i : Fin n, invFact (a i - (g (σ i)).1)) := by
        have hprod_eq : ∏ i : Fin n, (Matrix.of fun i j : Fin n => invFact ((w i : ℤ) - u j - i.val + j.val)).transpose (σ i) i =
            ∏ i : Fin n, invFact (a i - (g (σ i)).1) := by
          apply Finset.prod_congr rfl
          intro i _
          simp only [Matrix.transpose_apply, Matrix.of_apply, a]
          congr 1
          have := hu_cast (σ i)
          omega
        rw [hprod_eq]; ring
      rw [hcomm]
      congr 1
      by_cases hblock : ∀ i : Fin n, (i < r ∧ σ i < r) ∨ (i = r ∧ σ i = r) ∨ (r < i ∧ r < σ i)
      · have hPterm : ∀ i : Fin n, (P.submatrix id g).transpose (σ i) i =
            invFact (a i - (g (σ i)).1) * (1 - t) ^ (a i - (g (σ i)).1).toNat := by
          intro i
          simp only [Matrix.transpose_apply, Matrix.submatrix_apply, id_eq, P, Matrix.of_apply]
          have hcond : (i < r ∧ a r < (g (σ i)).1) ∨ (i = r ∧ (g (σ i)).1 = a r) ∨ (r < i ∧ (g (σ i)).1 < a r) := by
            rcases hblock i with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨h1, by rw [← hgr]; exact hanti_g h2⟩
            · exact Or.inr (Or.inl ⟨h1, by rw [h2, hgr]⟩)
            · exact Or.inr (Or.inr ⟨h1, by rw [← hgr]; exact hanti_g h2⟩)
          rw [if_pos hcond]
        simp_rw [hPterm, Finset.prod_mul_distrib]
        by_cases hnn : ∀ i : Fin n, 0 ≤ a i - (g (σ i)).1
        · have hpow : ∏ i : Fin n, (1 - t) ^ (a i - (g (σ i)).1).toNat = (1 - t) ^ (∑ i, (w i - u i)) := by
            rw [Finset.prod_pow_eq_pow_sum]
            congr 1
            have hz : ((∑ i : Fin n, (a i - (g (σ i)).1).toNat : ℕ) : ℤ) =
                ((∑ i : Fin n, (w i - u i) : ℕ) : ℤ) := by
              rw [Nat.cast_sum, Nat.cast_sum]
              have hL : ∑ i : Fin n, (((a i - (g (σ i)).1).toNat : ℕ) : ℤ) =
                  ∑ i : Fin n, (a i - (g (σ i)).1) := by
                apply Finset.sum_congr rfl
                intro i _
                exact Int.toNat_of_nonneg (hnn i)
              rw [hL, Finset.sum_sub_distrib, Equiv.sum_comp σ (fun k => (g k).1), ← Finset.sum_sub_distrib]
              apply Finset.sum_congr rfl
              intro i _
              have := hu_cast i; have := hu_le i; simp only [a]; omega
            exact_mod_cast hz
          rw [hpow, mul_comm]
        · push Not at hnn
          rcases hnn with ⟨i₀, hi₀⟩
          have hz : ∏ i : Fin n, invFact (a i - (g (σ i)).1) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i₀) (invFact_of_neg hi₀)
          rw [hz, zero_mul, mul_zero]
      · -- Both products vanish!
        push Not at hblock
        rcases hblock with ⟨i₀, h1, h2, h3⟩
        have hLHS0 : ∏ i : Fin n, (P.submatrix id g).transpose (σ i) i = 0 := by
          apply Finset.prod_eq_zero (Finset.mem_univ i₀)
          simp only [Matrix.transpose_apply, Matrix.submatrix_apply, id_eq, P, Matrix.of_apply]
          have hf : ¬ ((i₀ < r ∧ a r < (g (σ i₀)).1) ∨ (i₀ = r ∧ (g (σ i₀)).1 = a r) ∨
              (r < i₀ ∧ (g (σ i₀)).1 < a r)) := by
            rintro (⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩)
            · have hlt_sig : σ i₀ < r := by
                by_contra hc; push Not at hc
                have hle_g : (g (σ i₀)).1 ≤ (g r).1 := hanti_g.antitone hc
                rw [hgr] at hle_g
                exact not_lt_of_ge hle_g hb
              exact not_lt_of_ge (h1 ha) hlt_sig
            · have : σ i₀ = r := hanti_g.injective (Subtype.ext (hb.trans hgr.symm))
              exact h2 ha this
            · have hgt_sig : r < σ i₀ := by
                by_contra hc; push Not at hc
                have hle_g : (g r).1 ≤ (g (σ i₀)).1 := hanti_g.antitone hc
                rw [hgr] at hle_g
                exact not_lt_of_ge hle_g hb
              exact not_lt_of_ge (h3 ha) hgt_sig
          rw [if_neg hf]
        have hRHS0 : ∏ i : Fin n, invFact (a i - (g (σ i)).1) = 0 := by
          have hex : ∃ j : Fin n, (r < j ∧ σ j ≤ r) ∨ (j = r ∧ σ j < r) := by
            by_contra hno
            push Not at hno
            let Sgt : Finset (Fin n) := Finset.univ.filter fun j => r < j
            have hSgt : Sgt.image σ = Sgt := by
              apply Finset.eq_of_subset_of_card_le
              · intro x hx
                rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
                simp only [Sgt, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
                exact (hno j).1 hj
              · rw [Finset.card_image_of_injective _ σ.injective]
            have hσr_le : σ r ≤ r := by
              by_contra hc; push Not at hc
              have hmem : σ r ∈ Sgt.image σ := by
                rw [hSgt]; simp [Sgt, hc]
              rcases Finset.mem_image.mp hmem with ⟨j, hj, heq⟩
              have := σ.injective heq
              simp only [Sgt, Finset.mem_filter, Finset.mem_univ, true_and] at hj
              rw [this] at hj; exact lt_irrefl _ hj
            have hσr_eq : σ r = r := le_antisymm hσr_le ((hno r).2 rfl)
            have hlt_ok : ∀ j : Fin n, j < r → σ j < r := by
              intro j hj
              have hne : σ j ≠ r := fun heq => ne_of_lt hj (σ.injective (heq.trans hσr_eq.symm))
              have hle : σ j ≤ r := by
                by_contra hc; push Not at hc
                have hmem : σ j ∈ Sgt.image σ := by rw [hSgt]; simp [Sgt, hc]
                rcases Finset.mem_image.mp hmem with ⟨j', hj', heq⟩
                have := σ.injective heq
                simp only [Sgt, Finset.mem_filter, Finset.mem_univ, true_and] at hj'
                rw [this] at hj'; exact lt_irrefl _ (lt_trans hj hj')
              exact lt_of_le_of_ne hle hne
            rcases lt_trichotomy i₀ r with hlt | heq | hgt
            · exact not_lt_of_ge (h1 hlt) (hlt_ok i₀ hlt)
            · exact h2 heq (by rw [heq, hσr_eq])
            · exact not_lt_of_ge (h3 hgt) ((hno i₀).1 hgt)
          rcases hex with ⟨j, ⟨hj1, hj2⟩ | ⟨hj1, hj2⟩⟩
          · apply Finset.prod_eq_zero (Finset.mem_univ j)
            apply invFact_of_neg
            have hA : a j < a r := ha_anti hj1
            have hB : a r ≤ (g (σ j)).1 := by rw [← hgr]; exact hanti_g.antitone hj2
            omega
          · apply Finset.prod_eq_zero (Finset.mem_univ j)
            apply invFact_of_neg
            subst hj1
            have hB : a j < (g (σ j)).1 := by rw [← hgr]; exact hanti_g hj2
            omega
        rw [hLHS0, hRHS0, mul_zero]
    -- Step B: (Q.submatrix g id).det = t^(∑ u i) * det(invFact(u i - i + j))
    have hQdet : (Q.submatrix g id).det =
        t ^ (∑ i, u i) *
          (Matrix.of fun i j : Fin n => invFact ((u i : ℤ) - i.val + j.val)).det := by
      rw [← Matrix.det_transpose, Matrix.det_apply, ← Matrix.det_transpose, Matrix.det_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro σ _
      rw [Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul]
      have hcomm : t ^ (∑ i, u i) * ((((Equiv.Perm.sign σ : ℤ) : ℝ)) *
          ∏ i : Fin n, (Matrix.of fun i j : Fin n => invFact ((u i : ℤ) - i.val + j.val)).transpose (σ i) i) =
          (((Equiv.Perm.sign σ : ℤ) : ℝ)) * (t ^ (∑ i, u i) *
          ∏ i : Fin n, invFact ((g i).1 + (σ i).val)) := by
        have hprod_eq : ∏ i : Fin n, (Matrix.of fun i j : Fin n => invFact ((u i : ℤ) - i.val + j.val)).transpose (σ i) i =
            ∏ i : Fin n, invFact ((g i).1 + (σ i).val) := by
          apply Finset.prod_congr rfl
          intro i _
          simp only [Matrix.transpose_apply, Matrix.of_apply]
          congr 1
          have := hu_cast i
          omega
        rw [hprod_eq]; ring
      rw [hcomm]
      congr 1
      have hQterm : ∀ i : Fin n, (Q.submatrix g id).transpose (σ i) i =
          invFact ((g i).1 + (σ i).val) * t ^ ((g i).1 + (σ i).val).toNat := fun _ => rfl
      simp_rw [hQterm, Finset.prod_mul_distrib]
      by_cases hnn : ∀ i : Fin n, 0 ≤ (g i).1 + (σ i).val
      · have hpow : ∏ i : Fin n, t ^ ((g i).1 + (σ i).val).toNat = t ^ (∑ i, u i) := by
          rw [Finset.prod_pow_eq_pow_sum]
          congr 1
          have hz : ((∑ i : Fin n, ((g i).1 + (σ i).val).toNat : ℕ) : ℤ) = ((∑ i : Fin n, u i : ℕ) : ℤ) := by
            rw [Nat.cast_sum, Nat.cast_sum]
            have hL : ∑ i : Fin n, ((((g i).1 + (σ i).val).toNat : ℕ) : ℤ) =
                ∑ i : Fin n, ((g i).1 + (σ i).val) := by
              apply Finset.sum_congr rfl
              intro i _
              exact Int.toNat_of_nonneg (hnn i)
            rw [hL, Finset.sum_add_distrib, Equiv.sum_comp σ (fun k : Fin n => (k.val : ℤ)),
                ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro i _
            exact (hu_cast i).symm
          exact_mod_cast hz
        rw [hpow, mul_comm]
      · push Not at hnn
        rcases hnn with ⟨i₀, hi₀⟩
        have hz : ∏ i : Fin n, invFact ((g i).1 + (σ i).val) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i₀) (invFact_of_neg hi₀)
        rw [hz, zero_mul, mul_zero]
    change (P.submatrix id g).det * (Q.submatrix g id).det =
      (Fintype.card (Standard u) : ℝ) * (Fintype.card (SkewStandard w u) : ℝ) /
        (((∑ i, u i).factorial : ℝ) * ((∑ i, (w i - u i)).factorial : ℝ)) *
        t ^ (∑ i, u i) * (1 - t) ^ (∑ i, (w i - u i))
    rw [hPdet, hQdet]
    have hstd := card_standard_eq_det u hu_anti
    have hskew := card_skewStandard_eq_det w u hw hu_anti hu_le
    have hne1 : (((∑ i, u i).factorial : ℕ) : ℝ) ≠ 0 := by positivity
    have hne2 : (((∑ i, (w i - u i)).factorial : ℕ) : ℝ) ≠ 0 := by positivity
    have hd1 : (Matrix.of fun i j : Fin n => invFact ((u i : ℤ) - i.val + j.val)).det =
        (Fintype.card (Standard u) : ℝ) / ((∑ i, u i).factorial : ℝ) := by
      rw [hstd]; field_simp [hne1]
    have hd2 : (Matrix.of fun i j : Fin n => invFact ((w i : ℤ) - u j - i.val + j.val)).det =
        (Fintype.card (SkewStandard w u) : ℝ) / ((∑ i, (w i - u i)).factorial : ℝ) := by
      rw [hskew]; field_simp [hne2]
    rw [hd1, hd2]
    field_simp [hne1, hne2]

end Module3

/-! Module 4: Beta integral and determinant-integral formula -/

section Module4

lemma integral_pow_mul_one_sub_pow (a b : ℕ) :
    ∫ t in (0 : ℝ)..1, t ^ a * (1 - t) ^ b =
      ((a.factorial : ℝ) * (b.factorial : ℝ)) / ((a + b + 1).factorial : ℝ) := by
  induction b generalizing a with
  | zero =>
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, add_zero]
    rw [integral_pow]
    have hne : ((a + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hfac : (((a + 1).factorial : ℕ) : ℝ) = ((a + 1 : ℕ) : ℝ) * (a.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    rw [hfac]
    have hne2 : (a.factorial : ℝ) ≠ 0 := by positivity
    simp only [one_pow, zero_pow (Nat.succ_ne_zero a), sub_zero, Nat.cast_add, Nat.cast_one]
    field_simp [hne, hne2]
  | succ b ih =>
    let u : ℝ → ℝ := fun t => (1 - t) ^ (b + 1)
    let u' : ℝ → ℝ := fun t => -(((b + 1 : ℕ) : ℝ) * (1 - t) ^ b)
    let v : ℝ → ℝ := fun t => t ^ (a + 1) / ((a + 1 : ℕ) : ℝ)
    let v' : ℝ → ℝ := fun t => t ^ a
    have hu : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt u (u' t) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
        simpa using (hasDerivAt_id' t).const_sub (1 : ℝ)
      have h2 := h1.pow (b + 1)
      have h3 : ((b + 1 : ℕ) : ℝ) * (1 - t) ^ (b + 1 - 1) * (-1) = u' t := by
        simp only [u', Nat.add_sub_cancel]; ring
      rwa [h3] at h2
    have hv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt v (v' t) t := by
      intro t _
      have h1 := (hasDerivAt_pow (a + 1) t).div_const ((a + 1 : ℕ) : ℝ)
      have hne : ((a + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have h3 : ((a + 1 : ℕ) : ℝ) * t ^ (a + 1 - 1) / ((a + 1 : ℕ) : ℝ) = v' t := by
        simp only [v', Nat.add_sub_cancel]; field_simp [hne]
      rwa [h3] at h1
    have hu' : IntervalIntegrable u' MeasureTheory.volume 0 1 :=
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
    have hv' : IntervalIntegrable v' MeasureTheory.volume 0 1 :=
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
    have hcomm : (∫ t in (0 : ℝ)..1, t ^ a * (1 - t) ^ (b + 1)) =
        ∫ t in (0 : ℝ)..1, u t * v' t := by
      apply intervalIntegral.integral_congr
      intro t _; simp only [u, v']; ring
    rw [hcomm, hibp]
    have hbdry : u 1 * v 1 - u 0 * v 0 = 0 := by
      simp [u, v, zero_pow (Nat.succ_ne_zero b), zero_pow (Nat.succ_ne_zero a)]
    rw [hbdry, zero_sub]
    have hrewrite : ∫ t in (0 : ℝ)..1, u' t * v t =
        -((((b + 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ)) * ∫ t in (0 : ℝ)..1, t ^ (a + 1) * (1 - t) ^ b) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr
      intro t _
      simp only [u', v]
      ring
    rw [hrewrite, neg_neg, ih (a + 1)]
    have hadd : a + 1 + b + 1 = a + (b + 1) + 1 := by omega
    rw [hadd]
    have hfac_a : (((a + 1).factorial : ℕ) : ℝ) = ((a + 1 : ℕ) : ℝ) * (a.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hfac_b : (((b + 1).factorial : ℕ) : ℝ) = ((b + 1 : ℕ) : ℝ) * (b.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    rw [hfac_a, hfac_b]
    have hne1 : ((a + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hne2 : (((a + (b + 1) + 1).factorial : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hne1, hne2]

lemma card_almost_eq_integral_det {n : ℕ} (w : Fin n → ℕ) (hw : Antitone w) (hp : ∀ i, 0 < w i)
    (r : Fin n) :
    let a := lastCell w r (hp r)
    (Fintype.card (Almost w a) : ℝ) =
      (((∑ i, w i) + 1).factorial : ℝ) * ∫ t in (0 : ℝ)..1, (almostMatrix w r t).det := by
  classical
  intro a
  have h1 := card_almost_eq_sum_subpartitions w hw hp r
  rw [h1, Nat.cast_sum]
  have hint_eq : ∫ t in (0 : ℝ)..1, (almostMatrix w r t).det =
      ∫ t in (0 : ℝ)..1, ∑ u ∈ subpartitions w r,
        (Fintype.card (Standard u) : ℝ) * (Fintype.card (SkewStandard w u) : ℝ) /
          (((∑ i, u i).factorial : ℝ) * ((∑ i, (w i - u i)).factorial : ℝ)) *
          (t ^ (∑ i, u i) * (1 - t) ^ (∑ i, (w i - u i))) := by
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [det_almostMatrix_eq_sum w hw hp r t]
    apply Finset.sum_congr rfl
    intro u _; ring
  rw [hint_eq, intervalIntegral.integral_finsetSum]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u hu
    rw [intervalIntegral.integral_const_mul, integral_pow_mul_one_sub_pow]
    have hle : ∀ i, u i ≤ w i := by
      rw [subpartitions, Finset.mem_filter, Fintype.mem_piFinset] at hu
      exact fun i => Finset.mem_Iic.mp (hu.1 i)
    have hsum_add : (∑ i, u i) + ∑ i, (w i - u i) = ∑ i, w i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => Nat.add_sub_of_le (hle i)
    rw [hsum_add, Nat.cast_mul]
    have hne1 : (((∑ i, u i).factorial : ℕ) : ℝ) ≠ 0 := by positivity
    have hne2 : (((∑ i, (w i - u i)).factorial : ℕ) : ℝ) ≠ 0 := by positivity
    have hne3 : ((((∑ i, w i) + 1).factorial : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hne1, hne2, hne3]
  · intro u _
    exact Continuous.intervalIntegrable (by fun_prop) 0 1

end Module4

/-! Module 5: Comparison with `Standard (extendRow w r)` -/

section Module5

lemma skewStandard_nonempty {n : ℕ} (w u : Fin n → ℕ) (hle : ∀ i, u i ≤ w i) :
    Nonempty (SkewStandard w u) := by
  classical
  let L := Fin n ×ₗ Fin (∑ i, w i)
  let mkLex : SkewCell w u → L := fun x => toLex x.1
  have hmkLex_inj : Function.Injective mkLex := fun x y h =>
    Subtype.ext (toLex.injective h)
  let S : Finset L := Finset.univ.image mkLex
  have hcard : S.card = ∑ i, (w i - u i) := by
    rw [Finset.card_image_of_injective _ hmkLex_inj, Finset.card_univ, card_skewCell w u hle]
  let iso := S.orderIsoOfFin hcard
  refine ⟨⟨fun x => iso.symm ⟨mkLex x, Finset.mem_image_of_mem mkLex (Finset.mem_univ x)⟩, ?_, ?_⟩⟩
  · intro x y hxy
    have h1 := iso.symm.injective hxy
    exact hmkLex_inj (Subtype.mk.inj h1)
  · intro x y hxy
    apply iso.symm.strictMono
    have hlt := (skewCell_lt_iff x y).1 hxy
    change mkLex x < mkLex y
    rw [Prod.Lex.lt_iff]
    rcases lt_or_eq_of_le hlt.1.1 with hr | hr
    · exact Or.inl hr
    · refine Or.inr ⟨hr, ?_⟩
      rcases hlt.2 with h1 | h2
      · exact absurd hr (ne_of_lt h1)
      · exact h2

lemma standard_nonempty {n : ℕ} (u : Fin n → ℕ) : Nonempty (Standard u) := by
  obtain ⟨e⟩ := standard_equiv_skewStandard_zero u
  obtain ⟨q⟩ := skewStandard_nonempty u (fun _ => 0) (fun _ => Nat.zero_le _)
  exact ⟨e.symm q⟩

lemma sum_extendRow {n : ℕ} (w : Fin n → ℕ) (r : Fin n) :
    ∑ i, extendRow w r i = (∑ i, w i) + 1 := by
  have h1 := Finset.add_sum_erase Finset.univ (extendRow w r) (Finset.mem_univ r)
  have h2 := Finset.add_sum_erase Finset.univ w (Finset.mem_univ r)
  have heq : ∑ i ∈ Finset.univ.erase r, extendRow w r i = ∑ i ∈ Finset.univ.erase r, w i := by
    apply Finset.sum_congr rfl
    intro i hi
    exact Function.update_of_ne (Finset.mem_erase.mp hi).1 _ _
  have hr : extendRow w r r = w r + 1 := by simp [extendRow]
  omega

lemma comparison_with_extended {n : ℕ} (w : Fin n → ℕ) (hw : Antitone w) (hp : ∀ i, 0 < w i)
    (r : Fin n) (hext : Antitone (extendRow w r)) :
    let a := lastCell w r (hp r)
    Fintype.card (Standard (extendRow w r)) ≤ Fintype.card (Almost w a) ∧
      (Fintype.card (Standard (extendRow w r)) = Fintype.card (Almost w a) ↔ r.val = 0) := by
  classical
  intro a
  have hsum := sum_extendRow w r
  let eFin : Fin (∑ i, extendRow w r i) ≃o Fin ((∑ i, w i) + 1) := Fin.castOrderIso hsum
  let extraCell : Cell (extendRow w r) :=
    ⟨(r, ⟨w r, by
      have h1 : w r + 1 ≤ ∑ i, extendRow w r i := by
        have := Finset.single_le_sum (f := extendRow w r) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
        simpa [extendRow] using this
      omega⟩), by simp [extendRow]⟩
  let incl : Cell w → Cell (extendRow w r) := fun x =>
    ⟨(x.1.1, ⟨x.1.2.val, by have := x.1.2.isLt; omega⟩), by
      by_cases hi : x.1.1 = r
      · simp only [extendRow, hi, Function.update_self]; have := x.2; rw [hi] at this; omega
      · simp only [extendRow, Function.update_of_ne hi]; exact x.2⟩
  let embed : Standard (extendRow w r) → Almost w a := fun t =>
    ⟨(eFin (t.1 extraCell), fun x => eFin (t.1 (incl x))),
      by
        intro x y hxy
        have ht := t.2.1 (eFin.injective hxy)
        apply Subtype.ext; apply Prod.ext
        · exact congrArg (fun z : Cell (extendRow w r) => z.1.1) ht
        · exact Fin.ext (congrArg (fun z : Cell (extendRow w r) => z.1.2.val) ht),
      by
        intro x y hxy
        apply eFin.strictMono
        apply t.2.2
        rw [cell_lt_iff]
        exact (cell_lt_iff x y).1 hxy,
      by
        intro x heq
        have ht := t.2.1 (eFin.injective heq)
        have h1 := congrArg (fun z : Cell (extendRow w r) => z.1.1) ht
        have h2 := congrArg (fun z : Cell (extendRow w r) => z.1.2.val) ht
        dsimp [incl, extraCell] at h1 h2
        have hx := x.2
        rw [h1] at hx
        omega,
      by
        apply eFin.strictMono
        apply t.2.2
        rw [cell_lt_iff]
        refine ⟨⟨le_refl r, Nat.sub_le _ _⟩, Or.inr (Nat.sub_lt (hp r) Nat.one_pos)⟩⟩
  have hembed_inj : Function.Injective embed := by
    intro t₁ t₂ heq
    apply Subtype.ext; funext y
    by_cases hy : y = extraCell
    · subst hy
      have h1 := congrArg (fun q : Almost w a => q.1.1) heq
      exact eFin.injective h1
    · have hy_lt : y.1.2.val < w y.1.1 := by
        by_cases hi : y.1.1 = r
        · have hy2 := y.2
          simp only [extendRow, hi, Function.update_self] at hy2
          have hne : y.1.2.val ≠ w r := by
            intro hcol
            apply hy
            apply Subtype.ext; apply Prod.ext hi (Fin.ext hcol)
          rw [hi]; omega
        · have hy2 := y.2
          simp only [extendRow, Function.update_of_ne hi] at hy2
          exact hy2
      have hysum : y.1.2.val < ∑ i, w i :=
        lt_of_lt_of_le hy_lt (Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ y.1.1))
      let x : Cell w := ⟨(y.1.1, ⟨y.1.2.val, hysum⟩), hy_lt⟩
      have hix : incl x = y := by
        apply Subtype.ext; apply Prod.ext rfl (Fin.ext rfl)
      have h2 := congrFun (congrArg (fun q : Almost w a => q.1.2) heq) x
      rw [← hix]
      exact eFin.injective h2
  refine ⟨Fintype.card_le_of_injective embed hembed_inj, ?_⟩
  constructor
  · intro hcard_eq
    by_contra hr0
    have hrpos : 0 < r.val := Nat.pos_of_ne_zero hr0
    let r' : Fin n := ⟨r.val - 1, by omega⟩
    have hr'lt : r' < r := by rw [Fin.lt_def]; dsimp [r']; omega
    have hwr_lt : w r < w r' := by
      have h1 := hext (le_of_lt hr'lt)
      have hne : r' ≠ r := ne_of_lt hr'lt
      simp only [extendRow, Function.update_self, Function.update_of_ne hne] at h1
      omega
    -- Construct a non-extended almost-standard tableau from rectangle u i = if i ≤ r then w r else 0
    let uFn : Fin n → ℕ := fun i => if i ≤ r then w r else 0
    have hu_mem : uFn ∈ subpartitions w r := by
      rw [subpartitions, Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨?_, ?_, ?_⟩
      · intro i
        rw [Finset.mem_Iic]
        dsimp [uFn]
        split_ifs with hi
        · exact hw hi
        · exact Nat.zero_le _
      · intro i j hij
        dsimp [uFn]
        split_ifs with h1 h2 h2
        · exact le_refl _
        · exact absurd (le_trans hij h1) h2
        · exact Nat.zero_le _
        · exact le_refl _
      · simp [uFn]
    have hu_le : ∀ i, uFn i ≤ w i := by
      rw [subpartitions, Finset.mem_filter, Fintype.mem_piFinset] at hu_mem
      exact fun i => Finset.mem_Iic.mp (hu_mem.1 i)
    obtain ⟨P⟩ := standard_nonempty uFn
    obtain ⟨Q⟩ := skewStandard_nonempty w uFn hu_le
    let q : Almost w a := almostFromSub w hp r ⟨uFn, hu_mem⟩ P Q
    have hnot_surj : ¬ Function.Surjective embed := by
      intro hsurj
      rcases hsurj q with ⟨t, ht⟩
      let above : Cell w :=
        ⟨(r', ⟨w r, lt_of_lt_of_le hwr_lt
          (Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r'))⟩), hwr_lt⟩
      have habove_lt : incl above < extraCell := by
        rw [cell_lt_iff]
        exact ⟨⟨le_of_lt hr'lt, le_refl _⟩, Or.inl hr'lt⟩
      have h1 : (embed t).1.2 above < (embed t).1.1 := eFin.strictMono (t.2.2 habove_lt)
      rw [ht] at h1
      have hnot_u : ¬ above.1.2.val < uFn above.1.1 := by
        have : uFn r' = w r := by simp [uFn, le_of_lt hr'lt]
        change ¬ w r < uFn r'
        rw [this]
        exact lt_irrefl _
      have hge := almostFromSub_snd_ge w hp r ⟨uFn, hu_mem⟩ P Q above hnot_u
      have hfst := almostFromSub_fst w hp r ⟨uFn, hu_mem⟩ P Q
      have h1' : (q.1.2 above).val < q.1.1.val := h1
      dsimp only [q] at h1'
      omega
    have hlt := Fintype.card_lt_of_injective_not_surjective embed hembed_inj hnot_surj
    omega
  · intro hr0
    have hsurj : Function.Surjective embed := by
      intro q
      let tFun : Cell (extendRow w r) → Fin (∑ i, extendRow w r i) := fun y =>
        if hy : y = extraCell then
          eFin.symm q.1.1
        else
          have hy_lt : y.1.2.val < w y.1.1 := by
            by_cases hi : y.1.1 = r
            · have hy2 := y.2
              simp only [extendRow, hi, Function.update_self] at hy2
              have hne : y.1.2.val ≠ w r := fun hcol => hy (Subtype.ext (Prod.ext hi (Fin.ext hcol)))
              rw [hi]; omega
            · have hy2 := y.2
              simp only [extendRow, Function.update_of_ne hi] at hy2
              exact hy2
          have hysum : y.1.2.val < ∑ i, w i :=
            lt_of_lt_of_le hy_lt (Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ y.1.1))
          eFin.symm (q.1.2 ⟨(y.1.1, ⟨y.1.2.val, hysum⟩), hy_lt⟩)
      have ht_inj : Function.Injective tFun := by
        intro y₁ y₂ heq
        by_cases h1 : y₁ = extraCell <;> by_cases h2 : y₂ = extraCell
        · exact h1.trans h2.symm
        · simp only [tFun, dif_pos h1, dif_neg h2] at heq
          exact absurd (eFin.symm.injective heq).symm (q.2.2.2.1 _)
        · simp only [tFun, dif_neg h1, dif_pos h2] at heq
          exact absurd (eFin.symm.injective heq) (q.2.2.2.1 _)
        · simp only [tFun, dif_neg h1, dif_neg h2] at heq
          have hq := q.2.1 (eFin.symm.injective heq)
          apply Subtype.ext; apply Prod.ext
          · exact congrArg (fun z : Cell w => z.1.1) hq
          · exact Fin.ext (congrArg (fun z : Cell w => z.1.2.val) hq)
      have ht_mono : StrictMono tFun := by
        intro y₁ y₂ hlt
        have hlt' := (cell_lt_iff y₁ y₂).1 hlt
        by_cases h1 : y₁ = extraCell
        · exfalso
          subst h1
          have hrow : r ≤ y₂.1.1 := hlt'.1.1
          have hcol : w r ≤ y₂.1.2.val := hlt'.1.2
          have hy2_ne : y₂ ≠ extraCell := ne_of_gt hlt
          have hy2_lt : y₂.1.2.val < w y₂.1.1 := by
            by_cases hi : y₂.1.1 = r
            · have := y₂.2
              simp only [extendRow, hi, Function.update_self] at this
              have hne : y₂.1.2.val ≠ w r := fun hc => hy2_ne (Subtype.ext (Prod.ext hi (Fin.ext hc)))
              rw [hi]; omega
            · have := y₂.2
              simp only [extendRow, Function.update_of_ne hi] at this
              exact this
          have hanti_w := hw hrow
          omega
        · by_cases h2 : y₂ = extraCell
          · subst h2
            simp only [tFun, dif_neg h1, dif_pos rfl]
            apply eFin.symm.strictMono
            have hrow : y₁.1.1 = r := Fin.ext (by
              have hle_row : y₁.1.1.val ≤ r.val := hlt'.1.1
              omega)
            have hy1_lt : y₁.1.2.val < w y₁.1.1 := by
              have := y₁.2
              simp only [extendRow, hrow, Function.update_self] at this
              have hne : y₁.1.2.val ≠ w r := fun hc => h1 (Subtype.ext (Prod.ext hrow (Fin.ext hc)))
              rw [hrow]; omega
            have hcol : y₁.1.2.val ≤ w r - 1 := by
              rw [hrow] at hy1_lt
              omega
            have hy1_sum : y₁.1.2.val < ∑ i, w i :=
              lt_of_lt_of_le hy1_lt (Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ y₁.1.1))
            have hle_a : (⟨(y₁.1.1, ⟨y₁.1.2.val, hy1_sum⟩), hy1_lt⟩ : Cell w) ≤ a :=
              ⟨le_of_eq hrow, hcol⟩
            exact lt_of_le_of_lt (q.2.2.1.monotone hle_a) q.2.2.2.2
          · simp only [tFun, dif_neg h1, dif_neg h2]
            apply eFin.symm.strictMono
            apply q.2.2.1
            rw [cell_lt_iff]
            exact hlt'
      refine ⟨⟨tFun, ht_inj, ht_mono⟩, ?_⟩
      apply Subtype.ext; apply Prod.ext
      · simp [embed, tFun]
      · funext x
        have hne : incl x ≠ extraCell := by
          intro h
          have h1 := congrArg (fun z : Cell (extendRow w r) => z.1.1) h
          have h2 := congrArg (fun z : Cell (extendRow w r) => z.1.2.val) h
          dsimp [incl, extraCell] at h1 h2
          have := x.2; rw [h1] at this; omega
        simp only [embed, tFun, dif_neg hne, OrderIso.apply_symm_apply]
        rfl
    exact Fintype.card_congr (Equiv.ofBijective embed ⟨hembed_inj, hsurj⟩)

end Module5

end

end OMA.P_mo_186958_c3

theorem OMA.solution : type_of% @OMA.S_mo_186958_c3.main := by
  intro n w hw hp r
  exact ⟨OMA.P_mo_186958_c3.card_almost_eq_integral_det w hw hp r,
    OMA.P_mo_186958_c3.card_almost_eq_sum_subpartitions w hw hp r,
    OMA.P_mo_186958_c3.comparison_with_extended w hw hp r⟩
