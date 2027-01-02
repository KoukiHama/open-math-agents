import OMAStatements.S_mo_261128_c3

open OMA.S_mo_261128_c3

namespace OMA.P_mo_261128_c3

/-!
Proof of NP-hardness of finding the largest triangular submatrix in binary matrices
(MathOverflow 261128). The four-variant predicate `triangular` in the statement is adapted
from `mo-261128-c2`.
-/

/-!  Section 1: Reduction definition and combinatorial equivalence -/

def clauseLit (c : Literal × Literal × Literal) : Fin 3 → Literal
  | ⟨0, _⟩ => c.1
  | ⟨1, _⟩ => c.2.1
  | ⟨2, _⟩ => c.2.2

def litAt (φ : ThreeCNF) (u : Fin (3 * φ.clauses.length)) : Literal :=
  clauseLit (φ.clauses[u.val / 3]'(by omega)) ⟨u.val % 3, Nat.mod_lt _ (by omega)⟩

def conflictLit (l₁ l₂ : Literal) : Bool :=
  decide (l₁.var = l₂.var ∧ l₁.pos ≠ l₂.pos)

def conflictAdj (φ : ThreeCNF) (u v : Fin (3 * φ.clauses.length)) : Bool :=
  decide (u ≠ v ∧ (u.val / 3 = v.val / 3 ∨ conflictLit (litAt φ u) (litAt φ v) = true))

lemma list_getElem_congr {α : Type*} {l : List α} {i j : ℕ} (hi : i < l.length) (hj : j < l.length)
    (h : i = j) : l[i]'hi = l[j]'hj := by
  subst h; rfl

lemma div_lt_of_fin_mul {a b : ℕ} (x : Fin (a * b)) : x.val / b < a :=
  Nat.div_lt_of_lt_mul (Nat.mul_comm a b ▸ x.isLt)

lemma litAt_eq (φ : ThreeCNF) (u : Fin (3 * φ.clauses.length))
    (j : Fin φ.clauses.length) (p : Fin 3)
    (hd : u.val / 3 = j.val) (hm : u.val % 3 = p.val) :
    litAt φ u = clauseLit (φ.clauses[j.val]'j.isLt) p := by
  unfold litAt
  have hp : (⟨u.val % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3) = p := Fin.ext hm
  rw [hp]
  congr 1
  exact list_getElem_congr _ _ hd

lemma conflictLit_symm (l₁ l₂ : Literal) : conflictLit l₁ l₂ = conflictLit l₂ l₁ := by
  unfold conflictLit
  by_cases h : l₁.var = l₂.var ∧ l₁.pos ≠ l₂.pos
  · rcases h with ⟨h1, h2⟩
    have h' : l₂.var = l₁.var ∧ l₂.pos ≠ l₁.pos := ⟨h1.symm, h2.symm⟩
    rw [decide_eq_true ⟨h1, h2⟩, decide_eq_true h']
  · have h' : ¬ (l₂.var = l₁.var ∧ l₂.pos ≠ l₁.pos) := by
      rintro ⟨h1, h2⟩; exact h ⟨h1.symm, h2.symm⟩
    rw [decide_eq_false h, decide_eq_false h']

lemma conflictAdj_irrefl (φ : ThreeCNF) (u : Fin (3 * φ.clauses.length)) :
    conflictAdj φ u u = false := by
  simp [conflictAdj]

lemma conflictAdj_symm (φ : ThreeCNF) (u v : Fin (3 * φ.clauses.length)) :
    conflictAdj φ u v = conflictAdj φ v u := by
  unfold conflictAdj
  have hcl := conflictLit_symm (litAt φ u) (litAt φ v)
  by_cases h : u ≠ v ∧ (u.val / 3 = v.val / 3 ∨ conflictLit (litAt φ u) (litAt φ v) = true)
  · rcases h with ⟨hne, hdisj⟩
    have h' : v ≠ u ∧ (v.val / 3 = u.val / 3 ∨ conflictLit (litAt φ v) (litAt φ u) = true) := by
      refine ⟨hne.symm, ?_⟩
      rcases hdisj with hd | hd
      · left; exact hd.symm
      · right; rw [← hcl]; exact hd
    rw [decide_eq_true ⟨hne, hdisj⟩, decide_eq_true h']
  · have h' : ¬ (v ≠ u ∧ (v.val / 3 = u.val / 3 ∨ conflictLit (litAt φ v) (litAt φ u) = true)) := by
      rintro ⟨hne, hdisj⟩
      apply h
      refine ⟨hne.symm, ?_⟩
      rcases hdisj with hd | hd
      · left; exact hd.symm
      · right; rw [hcl]; exact hd
    rw [decide_eq_false h, decide_eq_false h']

def redEntry (φ : ThreeCNF) (u v : Fin (3 * φ.clauses.length))
    (a b : Fin (3 * φ.clauses.length + 1)) : Bool :=
  if u = v then decide (a = b) else conflictAdj φ u v

def redMatrix (φ : ThreeCNF) :
    Matrix (Fin (3 * φ.clauses.length * (3 * φ.clauses.length + 1)))
      (Fin (3 * φ.clauses.length * (3 * φ.clauses.length + 1))) (Fin 2) :=
  let N := 3 * φ.clauses.length
  let W := 3 * φ.clauses.length + 1
  fun r c =>
    let u : Fin N := ⟨r.val / W, div_lt_of_fin_mul r⟩
    let v : Fin N := ⟨c.val / W, div_lt_of_fin_mul c⟩
    let a : Fin W := ⟨r.val % W, Nat.mod_lt _ (Nat.succ_pos _)⟩
    let b : Fin W := ⟨c.val % W, Nat.mod_lt _ (Nat.succ_pos _)⟩
    if redEntry φ u v a b then 1 else 0

def reduce (φ : ThreeCNF) : TriInstance where
  m := 3 * φ.clauses.length * (3 * φ.clauses.length + 1)
  n := 3 * φ.clauses.length * (3 * φ.clauses.length + 1)
  k := φ.clauses.length * (3 * φ.clauses.length + 1)
  hk := by
    simp only [min_self]
    exact Nat.mul_le_mul_right _ (by omega)
  A := redMatrix φ

lemma hasTriangularOfSize_iff_upper {m n k : ℕ} (A : Matrix (Fin m) (Fin n) (Fin 2)) :
    HasTriangularOfSize A k ↔
      ∃ (r : Fin k → Fin m) (c : Fin k → Fin n),
        Function.Injective r ∧ Function.Injective c ∧
        (∀ i, A (r i) (c i) = 1) ∧ (∀ i j, j < i → A (r i) (c j) = 0) := by
  constructor
  · rintro ⟨r, c, hr, hc, htri⟩
    rcases htri with ⟨hdiag, hlow | hup⟩ | ⟨hadiag, halow | haup⟩
    · exact ⟨r, c, hr, hc, hdiag, hlow⟩
    · refine ⟨r ∘ Fin.rev, c ∘ Fin.rev, hr.comp Fin.rev_injective, hc.comp Fin.rev_injective, ?_, ?_⟩
      · intro i; exact hdiag i.rev
      · intro i j hji; exact hup i.rev j.rev (Fin.rev_lt_rev.mpr hji)
    · refine ⟨r ∘ Fin.rev, c, hr.comp Fin.rev_injective, hc, ?_, ?_⟩
      · intro i
        simpa [Fin.rev_rev] using hadiag i.rev
      · intro i j hji
        apply halow i.rev j
        simpa [Fin.rev_rev] using hji
    · refine ⟨r, c ∘ Fin.rev, hr, hc.comp Fin.rev_injective, ?_, ?_⟩
      · intro i; exact hadiag i
      · intro i j hji; exact haup i j.rev (Fin.rev_lt_rev.mpr hji)
  · rintro ⟨r, c, hr, hc, hdiag, hlow⟩
    exact ⟨r, c, hr, hc, Or.inl ⟨hdiag, Or.inl hlow⟩⟩

lemma sat_implies_tri (φ : ThreeCNF) (hsat : Satisfiable φ) :
    HasTriangularAtLeast (reduce φ) := by
  rcases hsat with ⟨σ, hσ⟩
  let m := φ.clauses.length
  let N := 3 * m
  let W := 3 * m + 1
  have hm_eq : m = φ.clauses.length := rfl
  have hN_eq : N = 3 * m := rfl
  have hW_eq : W = 3 * m + 1 := rfl
  have hpick : ∀ j : Fin m, ∃ p : Fin 3, evalLit σ (clauseLit (φ.clauses[j.val]'j.isLt) p) = true := by
    intro j
    have hc := hσ (φ.clauses[j.val]'j.isLt) (List.getElem_mem j.isLt)
    unfold evalClause at hc
    simp only [Bool.or_eq_true] at hc
    rcases hc with (h0 | h1) | h2
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
    · exact ⟨2, h2⟩
  choose p hp using hpick
  let sel : Fin m → Fin N := fun j => ⟨3 * j.val + (p j).val, by have := (p j).isLt; omega⟩
  have hsel_div : ∀ j : Fin m, (sel j).val / 3 = j.val := by
    intro j; dsimp [sel]; have := (p j).isLt; omega
  have hsel_mod : ∀ j : Fin m, (sel j).val % 3 = (p j).val := by
    intro j; dsimp [sel]; have := (p j).isLt; omega
  have hsel_lit : ∀ j : Fin m, evalLit σ (litAt φ (sel j)) = true := by
    intro j
    rw [litAt_eq φ (sel j) j (p j) (hsel_div j) (hsel_mod j)]
    exact hp j
  have hsel_inj : Function.Injective sel := by
    intro j₁ j₂ heq
    have h1 := congrArg (fun x : Fin N => x.val / 3) heq
    rw [hsel_div, hsel_div] at h1
    exact Fin.ext h1
  let r : Fin (m * W) → Fin (N * W) := fun idx =>
    let j : Fin m := ⟨idx.val / W, div_lt_of_fin_mul idx⟩
    let a : Fin W := ⟨idx.val % W, Nat.mod_lt _ (Nat.succ_pos _)⟩
    ⟨(sel j).val * W + a.val, by
      have h1 : (sel j).val + 1 ≤ N := (sel j).isLt
      have h2 : a.val < W := a.isLt
      calc (sel j).val * W + a.val
          < (sel j).val * W + W := Nat.add_lt_add_left h2 _
        _ = ((sel j).val + 1) * W := by ring
        _ ≤ N * W := Nat.mul_le_mul_right W h1⟩
  have hr_div : ∀ idx : Fin (m * W),
      (r idx).val / W = (sel ⟨idx.val / W, div_lt_of_fin_mul idx⟩).val := by
    intro idx
    dsimp [r]
    rw [Nat.mul_comm _ W, Nat.mul_add_div (Nat.succ_pos _), Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.succ_pos _)), Nat.add_zero]
  have hr_mod : ∀ idx : Fin (m * W), (r idx).val % W = idx.val % W := by
    intro idx
    dsimp [r]
    rw [Nat.mul_comm _ W, Nat.mul_add_mod, Nat.mod_mod]
  have hr_inj : Function.Injective r := by
    intro i₁ i₂ heq
    have hd := congrArg (fun x : Fin (N * W) => x.val / W) heq
    have hm := congrArg (fun x : Fin (N * W) => x.val % W) heq
    rw [hr_div, hr_div] at hd
    rw [hr_mod, hr_mod] at hm
    have hj : (⟨i₁.val / W, div_lt_of_fin_mul i₁⟩ : Fin m) =
              ⟨i₂.val / W, div_lt_of_fin_mul i₂⟩ :=
      hsel_inj (Fin.ext hd)
    have hdiv : i₁.val / W = i₂.val / W := congrArg Fin.val hj
    apply Fin.ext
    have h1 := Nat.div_add_mod i₁.val W
    have h2 := Nat.div_add_mod i₂.val W
    rw [hdiv, hm] at h1
    omega
  refine ⟨m * W, le_rfl, (hasTriangularOfSize_iff_upper (redMatrix φ)).mpr ⟨r, r, hr_inj, hr_inj, ?_, ?_⟩⟩
  · intro i
    dsimp [redMatrix, redEntry]
    simp
  · intro i j hji
    dsimp only [redMatrix]
    let ui : Fin N := ⟨(r i).val / W, div_lt_of_fin_mul (r i)⟩
    let uj : Fin N := ⟨(r j).val / W, div_lt_of_fin_mul (r j)⟩
    let ai : Fin W := ⟨(r i).val % W, Nat.mod_lt _ (Nat.succ_pos _)⟩
    let aj : Fin W := ⟨(r j).val % W, Nat.mod_lt _ (Nat.succ_pos _)⟩
    change (if redEntry φ ui uj ai aj then (1 : Fin 2) else 0) = 0
    unfold redEntry
    by_cases huv : ui = uj
    · have ha : ai ≠ aj := by
        intro hae
        have hri : r i = r j := by
          apply Fin.ext
          have h1 := Nat.div_add_mod (r i).val W
          have h2 := Nat.div_add_mod (r j).val W
          have hd : (r i).val / W = (r j).val / W := congrArg Fin.val huv
          have hm : (r i).val % W = (r j).val % W := congrArg Fin.val hae
          rw [hd, hm] at h1
          omega
        exact ne_of_gt hji (hr_inj hri)
      simp [huv, ha]
    · have hci : conflictAdj φ ui uj = false := by
        let ji : Fin m := ⟨i.val / W, div_lt_of_fin_mul i⟩
        let jj : Fin m := ⟨j.val / W, div_lt_of_fin_mul j⟩
        have hui : ui = sel ji := Fin.ext (hr_div i)
        have huj : uj = sel jj := Fin.ext (hr_div j)
        have hjj : ji ≠ jj := by
          intro hjeq; apply huv; rw [hui, huj, hjeq]
        unfold conflictAdj
        rw [decide_eq_false_iff_not]
        rintro ⟨_, hcls | hconf⟩
        · rw [hui, huj, hsel_div, hsel_div] at hcls
          exact hjj (Fin.ext hcls)
        · rw [hui, huj] at hconf
          unfold conflictLit at hconf
          rw [decide_eq_true_eq] at hconf
          rcases hconf with ⟨hvar, hpos⟩
          have h1 := hsel_lit ji
          have h2 := hsel_lit jj
          unfold evalLit at h1 h2
          rw [hvar] at h1
          cases hp1 : (litAt φ (sel ji)).pos <;> cases hp2 : (litAt φ (sel jj)).pos <;>
            simp_all
      simp [huv, hci]

lemma tri_implies_sat (φ : ThreeCNF) (htri : HasTriangularAtLeast (reduce φ)) :
    Satisfiable φ := by
  rcases htri with ⟨K, hK, hsz⟩
  rw [hasTriangularOfSize_iff_upper] at hsz
  rcases hsz with ⟨r, c, hr, hc, hdiag, hlow⟩
  let m := φ.clauses.length
  let N := 3 * m
  let W := 3 * m + 1
  have hm_eq : m = φ.clauses.length := rfl
  have hN_eq : N = 3 * m := rfl
  have hW_eq : W = 3 * m + 1 := rfl
  let u : Fin K → Fin N := fun i => ⟨(r i).val / W, div_lt_of_fin_mul (r i)⟩
  let v : Fin K → Fin N := fun i => ⟨(c i).val / W, div_lt_of_fin_mul (c i)⟩
  let a : Fin K → Fin W := fun i => ⟨(r i).val % W, Nat.mod_lt _ (Nat.succ_pos _)⟩
  let D : Finset (Fin K) := Finset.univ.filter fun i => u i = v i
  let X : Finset (Fin K) := Finset.univ.filter fun i => u i ≠ v i
  have hDX : D.card + X.card = K := by
    have hdisj : Disjoint D X := by
      rw [Finset.disjoint_left]
      intro i hiD hiX
      exact (Finset.mem_filter.mp hiX).2 (Finset.mem_filter.mp hiD).2
    have hunion : D ∪ X = Finset.univ := by
      ext i; simp only [D, X, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact em (u i = v i)
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hentry_one : ∀ i j : Fin K, redMatrix φ (r i) (c j) = 1 ↔
      redEntry φ (u i) (v j) (a i) ⟨(c j).val % W, Nat.mod_lt _ (Nat.succ_pos _)⟩ = true := by
    intro i j
    dsimp [redMatrix, u, v, a]
    cases redEntry φ ⟨(r i).val / W, div_lt_of_fin_mul (r i)⟩ ⟨(c j).val / W, div_lt_of_fin_mul (c j)⟩
      ⟨(r i).val % W, Nat.mod_lt _ (Nat.succ_pos _)⟩ ⟨(c j).val % W, Nat.mod_lt _ (Nat.succ_pos _)⟩ <;> simp
  have hentry_zero : ∀ i j : Fin K, redMatrix φ (r i) (c j) = 0 ↔
      redEntry φ (u i) (v j) (a i) ⟨(c j).val % W, Nat.mod_lt _ (Nat.succ_pos _)⟩ = false := by
    intro i j
    dsimp [redMatrix, u, v, a]
    cases redEntry φ ⟨(r i).val / W, div_lt_of_fin_mul (r i)⟩ ⟨(c j).val / W, div_lt_of_fin_mul (c j)⟩
      ⟨(r i).val % W, Nat.mod_lt _ (Nat.succ_pos _)⟩ ⟨(c j).val % W, Nat.mod_lt _ (Nat.succ_pos _)⟩ <;> simp
  -- Step 1: u is injective on X, so X.card ≤ N
  have hX_inj : Set.InjOn u X := by
    intro i hi j hj heq
    by_contra hne
    have hlt : j < i ∨ i < j := lt_or_gt_of_ne (Ne.symm hne)
    have haux : ∀ p q : Fin K, p ∈ X → q ∈ X → u p = u q → q < p → False := by
      intro p q hp hq hpq hltqp
      have hqne : u q ≠ v q := (Finset.mem_filter.mp hq).2
      have hqd := (hentry_one q q).mp (hdiag q)
      unfold redEntry at hqd
      rw [if_neg hqne] at hqd
      have hlowpq := (hentry_zero p q).mp (hlow p q hltqp)
      unfold redEntry at hlowpq
      rw [hpq, if_neg hqne] at hlowpq
      rw [hqd] at hlowpq
      exact Bool.noConfusion hlowpq
    rcases hlt with hji | hij
    · exact haux i j hi hj heq hji
    · exact haux j i hj hi heq.symm hij
  have hX_le : X.card ≤ N := by
    calc X.card = (X.image u).card := (Finset.card_image_of_injOn hX_inj).symm
      _ ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = N := by simp
  -- Step 2: S = D.image u is an independent set and D.card ≤ S.card * W
  let S : Finset (Fin N) := D.image u
  have hD_le : D.card ≤ S.card * W := by
    let f : Fin K → Fin N × Fin W := fun i => (u i, a i)
    have hf_inj : Function.Injective f := by
      intro i₁ i₂ heq
      have h1 : (r i₁).val / W = (r i₂).val / W := congrArg (fun p => p.1.val) heq
      have h2 : (r i₁).val % W = (r i₂).val % W := congrArg (fun p => p.2.val) heq
      apply hr
      apply Fin.ext
      have hd1 := Nat.div_add_mod (r i₁).val W
      have hd2 := Nat.div_add_mod (r i₂).val W
      rw [h1, h2] at hd1
      omega
    have hsub : D.image f ⊆ S ×ˢ (Finset.univ : Finset (Fin W)) := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨i, hi, rfl⟩, Finset.mem_univ _⟩
    calc D.card = (D.image f).card := (Finset.card_image_of_injective D hf_inj).symm
      _ ≤ (S ×ˢ (Finset.univ : Finset (Fin W))).card := Finset.card_le_card hsub
      _ = S.card * W := by simp [Finset.card_product]
  have hS_indep : ∀ x ∈ S, ∀ y ∈ S, conflictAdj φ x y = false := by
    intro x hx y hy
    by_cases hxy : x = y
    · subst hxy; exact conflictAdj_irrefl φ x
    · rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
      have hiv : u i = v i := (Finset.mem_filter.mp hi).2
      have hjv : u j = v j := (Finset.mem_filter.mp hj).2
      have hij : i ≠ j := fun h => hxy (congrArg u h)
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have h0 := (hentry_zero j i).mp (hlow j i hlt)
        unfold redEntry at h0
        rw [← hiv, if_neg (Ne.symm hxy)] at h0
        rw [conflictAdj_symm]; exact h0
      · have h0 := (hentry_zero i j).mp (hlow i j hgt)
        unfold redEntry at h0
        rw [← hjv, if_neg hxy] at h0
        exact h0
  -- Step 3: Arithmetic gives m ≤ S.card
  have hm_le_S : m ≤ S.card := by
    have hK' : m * W ≤ K := hK
    have hbound : m * (N + 1) ≤ S.card * (N + 1) + N := by
      have : K ≤ S.card * W + N := by omega
      simpa [W] using le_trans hK' this
    by_contra hlt
    have hle : S.card + 1 ≤ m := by omega
    have hmul : (S.card + 1) * (N + 1) ≤ m * (N + 1) := Nat.mul_le_mul_right _ hle
    have : (S.card + 1) * (N + 1) = S.card * (N + 1) + N + 1 := by ring
    omega
  -- Step 4: S covers every clause uniquely; extract satisfying assignment
  let cls : Fin N → Fin m := fun x => ⟨x.val / 3, by omega⟩
  have hcls_inj : Set.InjOn cls S := by
    intro x hx y hy heq
    by_contra hne
    have hdiv : x.val / 3 = y.val / 3 := congrArg Fin.val heq
    have hconf : conflictAdj φ x y = true := by
      unfold conflictAdj
      exact decide_eq_true ⟨hne, Or.inl hdiv⟩
    have hno := hS_indep x hx y hy
    rw [hconf] at hno
    exact Bool.noConfusion hno
  have himg_eq : S.image cls = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn hcls_inj, Fintype.card_fin]
    have hle : S.card ≤ m := by
      calc S.card = (S.image cls).card := (Finset.card_image_of_injOn hcls_inj).symm
        _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = m := by simp
    omega
  let σ : ℕ → Bool := fun var =>
    decide (∃ x ∈ S, (litAt φ x).var = var ∧ (litAt φ x).pos = true)
  refine ⟨σ, ?_⟩
  intro c hc
  rcases List.mem_iff_getElem.mp hc with ⟨idx, hidx, rfl⟩
  have hj_mem : (⟨idx, hidx⟩ : Fin m) ∈ S.image cls := by rw [himg_eq]; exact Finset.mem_univ _
  rcases Finset.mem_image.mp hj_mem with ⟨x, hxS, hxcls⟩
  have hxdiv : x.val / 3 = idx := congrArg Fin.val hxcls
  have hlit_true : evalLit σ (litAt φ x) = true := by
    unfold evalLit
    cases hpos : (litAt φ x).pos
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true']
      dsimp [σ]
      rw [decide_eq_false_iff_not]
      rintro ⟨y, hyS, hyvar, hypos⟩
      have hne : x ≠ y := by
        intro hxy; subst hxy; rw [hpos] at hypos; exact Bool.noConfusion hypos
      have hconf : conflictAdj φ x y = true := by
        unfold conflictAdj conflictLit
        refine decide_eq_true ⟨hne, Or.inr (decide_eq_true ⟨hyvar.symm, ?_⟩)⟩
        rw [hpos, hypos]; decide
      have hno := hS_indep x hxS y hyS
      rw [hconf] at hno
      exact Bool.noConfusion hno
    · simp only [↓reduceIte]
      dsimp [σ]
      exact decide_eq_true ⟨x, hxS, rfl, hpos⟩
  have hlit_eq : litAt φ x = clauseLit (φ.clauses[idx]'hidx) ⟨x.val % 3, Nat.mod_lt _ (by omega)⟩ :=
    litAt_eq φ x ⟨idx, hidx⟩ ⟨x.val % 3, Nat.mod_lt _ (by omega)⟩ hxdiv rfl
  rw [hlit_eq] at hlit_true
  unfold evalClause
  have hmod : x.val % 3 = 0 ∨ x.val % 3 = 1 ∨ x.val % 3 = 2 := by omega
  rcases hmod with hm | hm | hm
  · have : (⟨x.val % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3) = 0 := Fin.ext hm
    rw [this] at hlit_true
    dsimp [clauseLit] at hlit_true
    simp [hlit_true]
  · have : (⟨x.val % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3) = 1 := Fin.ext hm
    rw [this] at hlit_true
    dsimp [clauseLit] at hlit_true
    simp [hlit_true]
  · have : (⟨x.val % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3) = 2 := Fin.ext hm
    rw [this] at hlit_true
    dsimp [clauseLit] at hlit_true
    simp [hlit_true]

theorem satisfiable_iff_hasTriangularAtLeast (φ : ThreeCNF) :
    Satisfiable φ ↔ HasTriangularAtLeast (reduce φ) :=
  ⟨sat_implies_tri φ, tri_implies_sat φ⟩

/-!  Section 2: Pure list specification of `encodeTriInstance (reduce φ)` -/

def clauseLits (c : Literal × Literal × Literal) : List Literal :=
  [c.1, c.2.1, c.2.2]

def allLits (cs : List (Literal × Literal × Literal)) : List Literal :=
  cs.flatMap clauseLits

def encClause (c : Literal × Literal × Literal) : List Bool :=
  encodeLiteral c.1 ++ encodeLiteral c.2.1 ++ encodeLiteral c.2.2

def encClauses (cs : List (Literal × Literal × Literal)) : List Bool :=
  cs.flatMap encClause

lemma encClauses_eq_flatMap (cs : List (Literal × Literal × Literal)) :
    encClauses cs = (allLits cs).flatMap encodeLiteral := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have h1 : encClauses (c :: cs) = encClause c ++ encClauses cs := rfl
    have h2 : allLits (c :: cs) = [c.1, c.2.1, c.2.2] ++ allLits cs := rfl
    rw [h1, h2, List.flatMap_append, ← ih]
    simp [encClause, List.append_assoc]

lemma list_flatMap_eq_flatten_map {α β : Type*} (l : List α) (f : α → List β) :
    l.flatMap f = (l.map f).flatten := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, ih]

lemma list_flatMap_flatMap {α β γ : Type*} (l : List α) (f : α → List β) (g : β → List γ) :
    (l.flatMap f).flatMap g = l.flatMap (fun x => (f x).flatMap g) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, List.flatMap_append, ih]

lemma list_flatten_flatMap {α β : Type*} (l : List α) (f : α → List (List β)) :
    (l.flatMap f).flatten = l.flatMap (fun x => (f x).flatten) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, List.flatten_append, ih]

lemma list_flatMap_pmap {α β γ : Type*} {p : α → Prop} (f : ∀ a, p a → β) (l : List α)
    (hl : ∀ a ∈ l, p a) (g : β → List γ) :
    (l.pmap f hl).flatMap g = l.attach.flatMap (fun x => g (f x.1 (hl x.1 x.2))) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp [List.pmap_cons, List.flatMap_cons, ih (fun a ha => hl a (List.mem_cons_of_mem x ha)),
      List.attach_cons, List.flatMap_map]

lemma length_allLits (cs : List (Literal × Literal × Literal)) :
    (allLits cs).length = 3 * cs.length := by
  induction cs with
  | nil => simp [allLits]
  | cons c cs ih =>
    simp [allLits, clauseLits, ih]; omega

lemma allLits_getElem (φ : ThreeCNF) (u : Fin (3 * φ.clauses.length)) :
    (allLits φ.clauses)[u.val]'(by rw [length_allLits]; exact u.isLt) = litAt φ u := by
  have hgen : ∀ (cs : List (Literal × Literal × Literal)) (i : ℕ) (hi : i < 3 * cs.length),
      (allLits cs)[i]'(by rw [length_allLits]; exact hi) =
        clauseLit (cs[i / 3]'(by omega)) ⟨i % 3, Nat.mod_lt _ (by omega)⟩ := by
    intro cs
    induction cs with
    | nil => intro i hi; simp at hi
    | cons c cs ih =>
      intro i hi
      have hdef : allLits (c :: cs) = [c.1, c.2.1, c.2.2] ++ allLits cs := rfl
      by_cases h0 : i = 0
      · subst h0; rfl
      · by_cases h1 : i = 1
        · subst h1; rfl
        · by_cases h2 : i = 2
          · subst h2; rfl
          · have hge : 3 ≤ i := by omega
            have hlt : i - 3 < 3 * cs.length := by simp at hi; omega
            have hidx : (allLits (c :: cs))[i]'(by rw [length_allLits]; exact hi) =
                (allLits cs)[i - 3]'(by rw [length_allLits]; exact hlt) := by
              simp only [hdef]
              rw [List.getElem_append_right (by simp; omega)]
              simp
            rw [hidx, ih (i - 3) hlt]
            have hd : i / 3 = (i - 3) / 3 + 1 := by omega
            have hm : i % 3 = (i - 3) % 3 := by omega
            have hget : (c :: cs)[i / 3]'(by simp only [List.length_cons] at hi ⊢; omega) =
                cs[(i - 3) / 3]'(by omega) := by
              have := list_getElem_congr (l := c :: cs) (i := i / 3) (j := (i - 3) / 3 + 1)
                (by simp only [List.length_cons] at hi ⊢; omega)
                (by simp only [List.length_cons] at hi ⊢; omega) hd
              rw [this, List.getElem_cons_succ]
            rw [hget]
            congr 1
            exact Fin.ext hm.symm
  exact hgen φ.clauses u.val u.isLt

def selfRowBits (W a : ℕ) : List Bool :=
  List.replicate a false ++ [true] ++ List.replicate (W - 1 - a) false

def selfClauseBits (W a : ℕ) (p₁ : Fin 3) : List Bool :=
  (if p₁ = 0 then selfRowBits W a else List.replicate W true) ++
  (if p₁ = 1 then selfRowBits W a else List.replicate W true) ++
  (if p₁ = 2 then selfRowBits W a else List.replicate W true)

def conflictRowBits (W : ℕ) (uLit : Literal) (vs : List Literal) : List Bool :=
  vs.flatMap fun vLit => List.replicate W (conflictLit uLit vLit)

def litRowBits (W a : ℕ) (before after : List (Literal × Literal × Literal))
    (p₁ : Fin 3) (uLit : Literal) : List Bool :=
  conflictRowBits W uLit (allLits before) ++
  selfClauseBits W a p₁ ++
  conflictRowBits W uLit (allLits after)

def litBlockBits (W : ℕ) (before after : List (Literal × Literal × Literal))
    (p₁ : Fin 3) (uLit : Literal) : List Bool :=
  (List.range W).flatMap fun a => litRowBits W a before after p₁ uLit

def clauseBlockBits (W : ℕ) (before : List (Literal × Literal × Literal))
    (c : Literal × Literal × Literal) (after : List (Literal × Literal × Literal)) : List Bool :=
  litBlockBits W before after 0 c.1 ++
  litBlockBits W before after 1 c.2.1 ++
  litBlockBits W before after 2 c.2.2

def allClausesBits (W : ℕ) :
    List (Literal × Literal × Literal) → List (Literal × Literal × Literal) → List Bool
  | _, [] => []
  | before, c :: after =>
      clauseBlockBits W before c after ++ allClausesBits W (before ++ [c]) after

def targetBits (φ : ThreeCNF) : List Bool :=
  let m := φ.clauses.length
  let W := 3 * m + 1
  unary (3 * m * W) ++ unary (3 * m * W) ++ unary (m * W) ++ allClausesBits W [] φ.clauses

lemma finRange_mul_flatMap {α : Type*} (N W : ℕ) (f : Fin (N * W) → α) :
    (List.finRange (N * W)).map f =
      (List.finRange N).flatMap fun u =>
        (List.finRange W).map fun a =>
          f ⟨u.val * W + a.val, by
            have h1 : u.val + 1 ≤ N := u.isLt
            calc u.val * W + a.val < u.val * W + W := Nat.add_lt_add_left a.isLt _
              _ = (u.val + 1) * W := by ring
              _ ≤ N * W := Nat.mul_le_mul_right W h1⟩ := by
  apply List.ext_getElem
  · simp [List.length_flatMap, List.sum_replicate]
  · intro i hi1 hi2
    have hi : i < N * W := by simpa using hi1
    have hW : 0 < W := by
      by_contra h0
      have : W = 0 := by omega
      subst this; simp at hi
    rw [List.getElem_map, List.getElem_finRange]
    have hflat : ∀ (k : ℕ) (g : Fin k → List α) (hg : ∀ x, (g x).length = W),
        ∀ j (hj : j < ((List.finRange k).flatMap g).length),
          ((List.finRange k).flatMap g)[j]'hj =
            (g ⟨j / W, by
              have hlen : ((List.finRange k).flatMap g).length = k * W := by
                simp [List.length_flatMap, hg]
              have : j < k * W := hlen ▸ hj
              exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact this)⟩)[j % W]'(by
              rw [hg]; exact Nat.mod_lt _ hW) := by
      intro k g hlen
      induction k with
      | zero => intro j hj; simp at hj
      | succ k ih =>
        intro j hj
        have hfr : List.finRange (k + 1) =
            (List.finRange k).map Fin.castSucc ++ [Fin.last k] := by
          apply List.ext_getElem
          · simp
          · intro idx h1 h2
            simp only [List.getElem_finRange]
            by_cases hlt : idx < k
            · rw [List.getElem_append_left (by simp; exact hlt), List.getElem_map, List.getElem_finRange]
              rfl
            · have heq : idx = k := by simp at h1; omega
              subst heq
              rw [List.getElem_append_right (by simp)]
              simp [Fin.last]
        have hsplit : (List.finRange (k + 1)).flatMap g =
            (List.finRange k).flatMap (g ∘ Fin.castSucc) ++ g (Fin.last k) := by
          rw [hfr, List.flatMap_append, List.flatMap_map, List.flatMap_singleton]; rfl
        have hleft_len : ((List.finRange k).flatMap (g ∘ Fin.castSucc)).length = k * W := by
          simp [List.length_flatMap, Function.comp, hlen]
        by_cases hlt : j < k * W
        · have h1 : ((List.finRange (k + 1)).flatMap g)[j]'hj =
              ((List.finRange k).flatMap (g ∘ Fin.castSucc))[j]'(by rw [hleft_len]; exact hlt) := by
            simp only [hsplit]
            rw [List.getElem_append_left (by rw [hleft_len]; exact hlt)]
          rw [h1, ih (g ∘ Fin.castSucc) (fun x => hlen x.castSucc) j (by rw [hleft_len]; exact hlt)]
          rfl
        · have hdiv : j / W = k := by
            have htot : ((List.finRange (k + 1)).flatMap g).length = (k + 1) * W := by
              simp [List.length_flatMap, hlen]
            have hlt2 : j < (k + 1) * W := htot ▸ hj
            have hge : k * W ≤ j := by omega
            have h1 : k ≤ j / W := (Nat.le_div_iff_mul_le hW).mpr hge
            have h2 : j / W < k + 1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt2)
            omega
          have h1 : ((List.finRange (k + 1)).flatMap g)[j]'hj =
              (g (Fin.last k))[j - k * W]'(by
                rw [hlen]
                have htot : ((List.finRange (k + 1)).flatMap g).length = (k + 1) * W := by
                  simp [List.length_flatMap, hlen]
                have : j < (k + 1) * W := htot ▸ hj
                have : (k + 1) * W = k * W + W := by ring
                omega) := by
            simp only [hsplit]
            rw [List.getElem_append_right (by rw [hleft_len]; omega)]
            simp only [hleft_len]
          rw [h1]
          have hsub : j - k * W = j % W := by
            have hdm := Nat.div_add_mod j W
            rw [hdiv] at hdm
            have : W * k = k * W := Nat.mul_comm W k
            omega
          have hfin : (⟨j / W, by
              have htot : ((List.finRange (k + 1)).flatMap g).length = (k + 1) * W := by
                simp [List.length_flatMap, hlen]
              have : j < (k + 1) * W := htot ▸ hj
              exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact this)⟩ : Fin (k + 1)) =
              Fin.last k := Fin.ext hdiv
          have hcongr : ∀ (x y : Fin (k + 1)) (a b : ℕ) ha hb, x = y → a = b →
              (g x)[a]'ha = (g y)[b]'hb := by
            rintro _ _ _ _ _ _ rfl rfl; rfl
          exact hcongr _ _ _ _ _ _ hfin.symm hsub
    rw [hflat N _ (fun _ => by simp) i hi2, List.getElem_map, List.getElem_finRange]
    congr 1
    apply Fin.ext
    have hdm := Nat.div_add_mod i W
    rw [Nat.mul_comm] at hdm
    exact hdm.symm

lemma selfRowBits_eq (W : ℕ) (a : Fin W) :
    (List.finRange W).map (fun b : Fin W => decide (a = b)) = selfRowBits W a.val := by
  have hW : 0 < W := Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt
  apply List.ext_getElem
  · simp [selfRowBits]; omega
  · intro j hj1 hj2
    have hjW : j < W := by simpa using hj1
    have haW : a.val < W := a.isLt
    rw [List.getElem_map, List.getElem_finRange]
    simp only [selfRowBits] at hj2 ⊢
    by_cases hlt : j < a.val
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; exact hlt),
        List.getElem_replicate]
      have : a ≠ ⟨j, hjW⟩ := fun h => by have hv : a.val = j := congrArg Fin.val h; omega
      simp [this]
    · by_cases heq : j = a.val
      · subst heq
        rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
        simp
      · have hgt : a.val < j := by omega
        rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
        have : a ≠ ⟨j, hjW⟩ := fun h => by have hv : a.val = j := congrArg Fin.val h; omega
        simp [this]

lemma map_finRange_eq_range_map {α : Type*} (n : ℕ) (f : ℕ → α) :
    (List.finRange n).map (fun i : Fin n => f i.val) = (List.range n).map f := by
  apply List.ext_getElem <;> simp

lemma flatMap_finRange_eq_range_flatMap {α : Type*} (n : ℕ) (f : ℕ → List α) :
    (List.finRange n).flatMap (fun i : Fin n => f i.val) = (List.range n).flatMap f := by
  rw [← List.flatMap_map (g := f) (f := Fin.val)]
  have hmap : (List.finRange n).map Fin.val = List.range n := by
    apply List.ext_getElem <;> simp
  rw [hmap]

lemma encodeTriInstance_reduce (φ : ThreeCNF) :
    encodeTriInstance (reduce φ) = targetBits φ := by
  unfold encodeTriInstance reduce targetBits
  dsimp only
  congr 1
  let m := φ.clauses.length
  let N := 3 * m
  let W := 3 * m + 1
  have hm_eq : m = φ.clauses.length := rfl
  have hN_eq : N = 3 * m := rfl
  have hW_eq : W = 3 * m + 1 := rfl
  have hRow : ∀ (u : Fin N) (a : Fin W),
      (List.finRange (N * W)).map (fun col =>
        decide (redMatrix φ
          ⟨u.val * W + a.val, by
            have h1 : u.val + 1 ≤ N := u.isLt
            calc u.val * W + a.val < u.val * W + W := Nat.add_lt_add_left a.isLt _
              _ = (u.val + 1) * W := by ring
              _ ≤ N * W := Nat.mul_le_mul_right W h1⟩ col = 1)) =
      (List.finRange N).flatMap (fun v =>
        if u = v then selfRowBits W a.val
        else List.replicate W (conflictAdj φ u v)) := by
    intro u a
    rw [finRange_mul_flatMap N W]
    congr 1
    funext v
    have h1 : ∀ b : Fin W,
        decide (redMatrix φ
          ⟨u.val * W + a.val, by
            have h1 : u.val + 1 ≤ N := u.isLt
            calc u.val * W + a.val < u.val * W + W := Nat.add_lt_add_left a.isLt _
              _ = (u.val + 1) * W := by ring
              _ ≤ N * W := Nat.mul_le_mul_right W h1⟩
          ⟨v.val * W + b.val, by
            have h1 : v.val + 1 ≤ N := v.isLt
            calc v.val * W + b.val < v.val * W + W := Nat.add_lt_add_left b.isLt _
              _ = (v.val + 1) * W := by ring
              _ ≤ N * W := Nat.mul_le_mul_right W h1⟩ = 1) =
        redEntry φ u v a b := by
      intro b
      dsimp [redMatrix]
      have hu_div : (u.val * W + a.val) / W = u.val := by
        rw [Nat.mul_comm _ W, Nat.mul_add_div (Nat.succ_pos _), Nat.div_eq_of_lt a.isLt, Nat.add_zero]
      have hv_div : (v.val * W + b.val) / W = v.val := by
        rw [Nat.mul_comm _ W, Nat.mul_add_div (Nat.succ_pos _), Nat.div_eq_of_lt b.isLt, Nat.add_zero]
      have hu_mod : (u.val * W + a.val) % W = a.val := by
        rw [Nat.mul_comm _ W, Nat.mul_add_mod, Nat.mod_eq_of_lt a.isLt]
      have hv_mod : (v.val * W + b.val) % W = b.val := by
        rw [Nat.mul_comm _ W, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
      have hu' : (⟨(u.val * W + a.val) / W, div_lt_of_fin_mul
          (⟨u.val * W + a.val, by
            have h1 : u.val + 1 ≤ N := u.isLt
            calc u.val * W + a.val < u.val * W + W := Nat.add_lt_add_left a.isLt _
              _ = (u.val + 1) * W := by ring
              _ ≤ N * W := Nat.mul_le_mul_right W h1⟩ : Fin (N * W))⟩ : Fin N) = u := Fin.ext hu_div
      have hv' : (⟨(v.val * W + b.val) / W, div_lt_of_fin_mul
          (⟨v.val * W + b.val, by
            have h1 : v.val + 1 ≤ N := v.isLt
            calc v.val * W + b.val < v.val * W + W := Nat.add_lt_add_left b.isLt _
              _ = (v.val + 1) * W := by ring
              _ ≤ N * W := Nat.mul_le_mul_right W h1⟩ : Fin (N * W))⟩ : Fin N) = v := Fin.ext hv_div
      have ha' : (⟨(u.val * W + a.val) % W, Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin W) = a := Fin.ext hu_mod
      have hb' : (⟨(v.val * W + b.val) % W, Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin W) = b := Fin.ext hv_mod
      have hcongr : ∀ (u₁ u₂ v₁ v₂ : Fin N) (a₁ a₂ b₁ b₂ : Fin W),
          u₁ = u₂ → v₁ = v₂ → a₁ = a₂ → b₁ = b₂ → redEntry φ u₁ v₁ a₁ b₁ = redEntry φ u₂ v₂ a₂ b₂ := by
        rintro _ _ _ _ _ _ _ _ rfl rfl rfl rfl; rfl
      have hre := hcongr _ u _ v _ a _ b hu' hv' ha' hb'
      change decide ((if redEntry φ _ _ _ _ then (1 : Fin 2) else 0) = 1) = redEntry φ u v a b
      rw [hre]
      cases redEntry φ u v a b <;> decide
    simp_rw [h1]
    unfold redEntry
    split_ifs with huv
    · exact selfRowBits_eq W a
    · simp [List.map_const']
  -- Now unfold matrixBits via finRange_mul_flatMap
  have hmat : matrixBits (N * W) (N * W) (redMatrix φ) =
      (List.finRange N).flatMap fun u =>
        (List.finRange W).flatMap fun a =>
          (List.finRange N).flatMap fun v =>
            if u = v then selfRowBits W a.val
            else List.replicate W (conflictAdj φ u v) := by
    unfold matrixBits
    rw [list_flatMap_eq_flatten_map, finRange_mul_flatMap N W]
    rw [list_flatten_flatMap]
    congr 1; funext u
    rw [← list_flatMap_eq_flatten_map]
    congr 1; funext a
    exact hRow u a
  rw [hmat]
  -- Match the outer flatMap over Fin (3 * m) with allClausesBits W [] φ.clauses
  have hfin3 : ∀ (f : Fin (3 * m) → List Bool),
      (List.finRange (3 * m)).flatMap f =
        (List.finRange m).flatMap fun j =>
          f ⟨3 * j.val, by omega⟩ ++
          f ⟨3 * j.val + 1, by omega⟩ ++
          f ⟨3 * j.val + 2, by omega⟩ := by
    intro f
    have h1 := finRange_mul_flatMap m 3 (fun x : Fin (m * 3) => f ⟨x.val, by omega⟩)
    have h2 : (List.finRange (3 * m)).map f =
        (List.finRange m).flatMap fun j =>
          [f ⟨3 * j.val, by omega⟩, f ⟨3 * j.val + 1, by omega⟩, f ⟨3 * j.val + 2, by omega⟩] := by
      have hm3 : 3 * m = m * 3 := Nat.mul_comm 3 m
      calc (List.finRange (3 * m)).map f
          = (List.finRange (m * 3)).map (fun x : Fin (m * 3) => f ⟨x.val, by omega⟩) := by
            apply List.ext_getElem
            · simp [hm3]
            · intro i hi1 hi2; simp
        _ = (List.finRange m).flatMap fun j =>
              (List.finRange 3).map fun p => f ⟨j.val * 3 + p.val, by omega⟩ := h1
        _ = (List.finRange m).flatMap fun j =>
              [f ⟨3 * j.val, by omega⟩, f ⟨3 * j.val + 1, by omega⟩, f ⟨3 * j.val + 2, by omega⟩] := by
            congr 1; funext j
            have hfr3 : List.finRange 3 = [0, 1, 2] := rfl
            rw [hfr3]
            simp only [List.map_cons, List.map_nil, Fin.val_zero, Fin.val_one, Fin.val_two]
            have hj : j.val < m := j.isLt
            have hf0 : (⟨j.val * 3 + 0, by omega⟩ : Fin (3 * m)) = ⟨3 * j.val, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            have hf1 : (⟨j.val * 3 + 1, by omega⟩ : Fin (3 * m)) = ⟨3 * j.val + 1, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            have hf2 : (⟨j.val * 3 + 2, by omega⟩ : Fin (3 * m)) = ⟨3 * j.val + 2, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hf0, hf1, hf2]
    rw [list_flatMap_eq_flatten_map, h2, list_flatten_flatMap]
    congr 1; funext j
    simp [List.append_assoc]
  -- Match a single row (j₁, p₁, a) with litRowBits
  have hrow_match : ∀ (j₁ : Fin m) (p₁ : Fin 3) (a : Fin W),
      let u : Fin N := ⟨3 * j₁.val + p₁.val, by have := p₁.isLt; omega⟩
      (List.finRange N).flatMap (fun v =>
        if u = v then selfRowBits W a.val
        else List.replicate W (conflictAdj φ u v)) =
      litRowBits W a.val (φ.clauses.take j₁.val) (φ.clauses.drop (j₁.val + 1)) p₁ (litAt φ u) := by
    intro j₁ p₁ a u
    rw [hfin3]
    -- Split List.finRange m at j₁.val
    have hsplit_fin : List.finRange m =
        ((List.range j₁.val).pmap (fun k hk => (⟨k, hk⟩ : Fin m)) (fun k hk => by
          rw [List.mem_range] at hk; omega)) ++
        [j₁] ++
        ((List.range (m - (j₁.val + 1))).pmap (fun k hk => (⟨j₁.val + 1 + k, hk⟩ : Fin m))
          (fun k hk => by rw [List.mem_range] at hk; omega)) := by
      apply List.ext_getElem
      · simp; omega
      · intro i hi1 hi2
        have him : i < m := by simpa using hi1
        rw [List.getElem_finRange]
        by_cases hlt : i < j₁.val
        · rw [List.getElem_append_left (by simp; omega),
            List.getElem_append_left (by simp; exact hlt), List.getElem_pmap]
          apply Fin.ext; simp
        · by_cases heq : i = j₁.val
          · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
            apply Fin.ext; simp [heq]
          · rw [List.getElem_append_right (by simp; omega), List.getElem_pmap]
            apply Fin.ext; simp; omega
    let g : Fin m → List Bool := fun j₂ =>
      (if u = ⟨3 * j₂.val, by omega⟩ then selfRowBits W a.val
        else List.replicate W (conflictAdj φ u ⟨3 * j₂.val, by omega⟩)) ++
      (if u = ⟨3 * j₂.val + 1, by omega⟩ then selfRowBits W a.val
        else List.replicate W (conflictAdj φ u ⟨3 * j₂.val + 1, by omega⟩)) ++
      (if u = ⟨3 * j₂.val + 2, by omega⟩ then selfRowBits W a.val
        else List.replicate W (conflictAdj φ u ⟨3 * j₂.val + 2, by omega⟩))
    change (List.finRange m).flatMap g = _
    rw [hsplit_fin, List.flatMap_append, List.flatMap_append, List.flatMap_singleton]
    unfold litRowBits
    -- Helper: for j₂ ≠ j₁, g j₂ = conflictRowBits W (litAt φ u) (clauseLits φ.clauses[j₂])
    have hg_ne : ∀ (j₂ : Fin m), j₂.val ≠ j₁.val →
        g j₂ = conflictRowBits W (litAt φ u) (clauseLits (φ.clauses[j₂.val]'j₂.isLt)) := by
      intro j₂ hne
      have hterm : ∀ (p₂ : Fin 3),
          (if u = ⟨3 * j₂.val + p₂.val, by have := p₂.isLt; omega⟩ then selfRowBits W a.val
            else List.replicate W (conflictAdj φ u ⟨3 * j₂.val + p₂.val, by have := p₂.isLt; omega⟩)) =
          List.replicate W (conflictLit (litAt φ u) (clauseLit (φ.clauses[j₂.val]'j₂.isLt) p₂)) := by
        intro p₂
        set v : Fin N := ⟨3 * j₂.val + p₂.val, by have := p₂.isLt; omega⟩
        have huv : u ≠ v := by
          intro h
          have hv := congrArg Fin.val h
          have hp1 := p₁.isLt; have hp2 := p₂.isLt
          dsimp [u, v] at hv; omega
        rw [if_neg huv]
        have hdiv : u.val / 3 ≠ v.val / 3 := by
          have hp1 := p₁.isLt; have hp2 := p₂.isLt
          dsimp [u, v]; omega
        have hc_eq : conflictAdj φ u v = conflictLit (litAt φ u) (litAt φ v) := by
          unfold conflictAdj
          cases hcl : conflictLit (litAt φ u) (litAt φ v) <;> simp [huv, hdiv]
        have hlitv : litAt φ v = clauseLit (φ.clauses[j₂.val]'j₂.isLt) p₂ :=
          litAt_eq φ v j₂ p₂ (by have := p₂.isLt; dsimp [v]; omega)
            (by have := p₂.isLt; dsimp [v]; omega)
        rw [hc_eq, hlitv]
      have h0 := hterm 0
      have h1 := hterm 1
      have h2 := hterm 2
      dsimp [g, conflictRowBits, clauseLits, clauseLit] at *
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [h0, h1, h2, List.append_assoc]
    -- Helper: for j₂ = j₁, g j₁ = selfClauseBits W a.val p₁
    have hg_eq : g j₁ = selfClauseBits W a.val p₁ := by
      have hterm : ∀ (p₂ : Fin 3),
          (if u = ⟨3 * j₁.val + p₂.val, by have := p₂.isLt; omega⟩ then selfRowBits W a.val
            else List.replicate W (conflictAdj φ u ⟨3 * j₁.val + p₂.val, by have := p₂.isLt; omega⟩)) =
          if p₁ = p₂ then selfRowBits W a.val else List.replicate W true := by
        intro p₂
        set v : Fin N := ⟨3 * j₁.val + p₂.val, by have := p₂.isLt; omega⟩
        by_cases hp : p₁ = p₂
        · subst hp
          have : u = v := Fin.ext rfl
          simp [this]
        · have huv : u ≠ v := by
            intro h; apply hp; apply Fin.ext
            have := congrArg Fin.val h; dsimp [u, v] at this; omega
          have hdiv : u.val / 3 = v.val / 3 := by
            have hp1 := p₁.isLt; have hp2 := p₂.isLt; dsimp [u, v]; omega
          have hca : conflictAdj φ u v = true := by
            unfold conflictAdj; exact decide_eq_true ⟨huv, Or.inl hdiv⟩
          simp [huv, hp, hca]
      have h0 := hterm 0
      have h1 := hterm 1
      have h2 := hterm 2
      dsimp [g, selfClauseBits] at *
      rw [h0, h1, h2]
    -- Assemble the three parts
    have hbef : ((List.range j₁.val).pmap (fun k hk => (⟨k, hk⟩ : Fin m)) (fun k hk => by
        rw [List.mem_range] at hk; omega)).flatMap g =
        conflictRowBits W (litAt φ u) (allLits (φ.clauses.take j₁.val)) := by
      unfold conflictRowBits allLits
      rw [list_flatMap_flatMap]
      have htake : φ.clauses.take j₁.val =
          (List.range j₁.val).pmap (fun k hk => φ.clauses[k]'hk)
            (fun k hk => by rw [List.mem_range] at hk; have hj1 := j₁.isLt; omega) := by
        apply List.ext_getElem
        · simp; exact Nat.le_of_lt j₁.isLt
        · intro i hi1 hi2; simp
      rw [htake, list_flatMap_pmap, list_flatMap_pmap]
      apply List.flatMap_congr
      intro x _
      have hk : x.1 < j₁.val := List.mem_range.mp x.2
      have hj1 := j₁.isLt
      exact hg_ne ⟨x.1, by omega⟩ (by dsimp; omega)
    have haft : ((List.range (m - (j₁.val + 1))).pmap (fun k hk => (⟨j₁.val + 1 + k, hk⟩ : Fin m))
        (fun k hk => by rw [List.mem_range] at hk; omega)).flatMap g =
        conflictRowBits W (litAt φ u) (allLits (φ.clauses.drop (j₁.val + 1))) := by
      unfold conflictRowBits allLits
      rw [list_flatMap_flatMap]
      have hdrop : φ.clauses.drop (j₁.val + 1) =
          (List.range (m - (j₁.val + 1))).pmap (fun k hk => φ.clauses[j₁.val + 1 + k]'hk)
            (fun k hk => by rw [List.mem_range] at hk; omega) := by
        apply List.ext_getElem
        · simp [m]
        · intro i hi1 hi2; simp [List.getElem_drop]
      rw [hdrop, list_flatMap_pmap, list_flatMap_pmap]
      apply List.flatMap_congr
      intro x _
      have hk : x.1 < m - (j₁.val + 1) := List.mem_range.mp x.2
      have hj1 := j₁.isLt
      exact hg_ne ⟨j₁.val + 1 + x.1, by omega⟩ (by dsimp; omega)
    rw [hbef, hg_eq, haft]
  -- Now finish matching the outer clause loop with allClausesBits
  rw [hfin3]
  have houter : ∀ (j : Fin m),
      ((List.finRange W).flatMap fun a =>
        (List.finRange N).flatMap fun v =>
          if (⟨3 * j.val, by have := j.isLt; omega⟩ : Fin N) = v then selfRowBits W a.val
          else List.replicate W (conflictAdj φ ⟨3 * j.val, by have := j.isLt; omega⟩ v)) ++
      ((List.finRange W).flatMap fun a =>
        (List.finRange N).flatMap fun v =>
          if (⟨3 * j.val + 1, by have := j.isLt; omega⟩ : Fin N) = v then selfRowBits W a.val
          else List.replicate W (conflictAdj φ ⟨3 * j.val + 1, by have := j.isLt; omega⟩ v)) ++
      ((List.finRange W).flatMap fun a =>
        (List.finRange N).flatMap fun v =>
          if (⟨3 * j.val + 2, by have := j.isLt; omega⟩ : Fin N) = v then selfRowBits W a.val
          else List.replicate W (conflictAdj φ ⟨3 * j.val + 2, by have := j.isLt; omega⟩ v)) =
      clauseBlockBits W (φ.clauses.take j.val) (φ.clauses[j.val]'j.isLt) (φ.clauses.drop (j.val + 1)) := by
    intro j
    have hlit : ∀ (p₁ : Fin 3),
        ((List.finRange W).flatMap fun a =>
          (List.finRange N).flatMap fun v =>
            if (⟨3 * j.val + p₁.val, by have := j.isLt; have := p₁.isLt; omega⟩ : Fin N) = v then selfRowBits W a.val
            else List.replicate W (conflictAdj φ ⟨3 * j.val + p₁.val, by have := j.isLt; have := p₁.isLt; omega⟩ v)) =
        litBlockBits W (φ.clauses.take j.val) (φ.clauses.drop (j.val + 1)) p₁
          (clauseLit (φ.clauses[j.val]'j.isLt) p₁) := by
      intro p₁
      have h1 : ∀ a : Fin W,
          (List.finRange N).flatMap (fun v =>
            if (⟨3 * j.val + p₁.val, by have := j.isLt; have := p₁.isLt; omega⟩ : Fin N) = v then selfRowBits W a.val
            else List.replicate W (conflictAdj φ ⟨3 * j.val + p₁.val, by have := j.isLt; have := p₁.isLt; omega⟩ v)) =
          litRowBits W a.val (φ.clauses.take j.val) (φ.clauses.drop (j.val + 1)) p₁
            (clauseLit (φ.clauses[j.val]'j.isLt) p₁) := by
        intro a
        have hr := hrow_match j p₁ a
        have hlu : litAt φ ⟨3 * j.val + p₁.val, by have := j.isLt; have := p₁.isLt; omega⟩ =
            clauseLit (φ.clauses[j.val]'j.isLt) p₁ :=
          litAt_eq φ ⟨3 * j.val + p₁.val, by have := j.isLt; have := p₁.isLt; omega⟩ j p₁
            (by have := p₁.isLt; dsimp; omega) (by have := p₁.isLt; dsimp; omega)
        rw [← hlu]; exact hr
      simp_rw [h1]
      unfold litBlockBits
      exact flatMap_finRange_eq_range_flatMap W
        (fun a => litRowBits W a (φ.clauses.take j.val) (φ.clauses.drop (j.val + 1)) p₁
          (clauseLit (φ.clauses[j.val]'j.isLt) p₁))
    have h0 := hlit 0
    have h1 := hlit 1
    have h2 := hlit 2
    have h0' : ((List.finRange W).flatMap fun a =>
        (List.finRange N).flatMap fun v =>
          if (⟨3 * j.val, by have := j.isLt; omega⟩ : Fin N) = v then selfRowBits W a.val
          else List.replicate W (conflictAdj φ ⟨3 * j.val, by have := j.isLt; omega⟩ v)) =
        litBlockBits W (φ.clauses.take j.val) (φ.clauses.drop (j.val + 1)) 0 (φ.clauses[j.val]'j.isLt).1 := h0
    have h1' : ((List.finRange W).flatMap fun a =>
        (List.finRange N).flatMap fun v =>
          if (⟨3 * j.val + 1, by have := j.isLt; omega⟩ : Fin N) = v then selfRowBits W a.val
          else List.replicate W (conflictAdj φ ⟨3 * j.val + 1, by have := j.isLt; omega⟩ v)) =
        litBlockBits W (φ.clauses.take j.val) (φ.clauses.drop (j.val + 1)) 1 (φ.clauses[j.val]'j.isLt).2.1 := h1
    have h2' : ((List.finRange W).flatMap fun a =>
        (List.finRange N).flatMap fun v =>
          if (⟨3 * j.val + 2, by have := j.isLt; omega⟩ : Fin N) = v then selfRowBits W a.val
          else List.replicate W (conflictAdj φ ⟨3 * j.val + 2, by have := j.isLt; omega⟩ v)) =
        litBlockBits W (φ.clauses.take j.val) (φ.clauses.drop (j.val + 1)) 2 (φ.clauses[j.val]'j.isLt).2.2 := h2
    unfold clauseBlockBits
    rw [h0', h1', h2']
  have houter_fm : (List.finRange m).flatMap (fun j =>
      ((List.finRange W).flatMap fun a =>
        (List.finRange N).flatMap fun v =>
          if (⟨3 * j.val, by have := j.isLt; omega⟩ : Fin N) = v then selfRowBits W a.val
          else List.replicate W (conflictAdj φ ⟨3 * j.val, by have := j.isLt; omega⟩ v)) ++
      ((List.finRange W).flatMap fun a =>
        (List.finRange N).flatMap fun v =>
          if (⟨3 * j.val + 1, by have := j.isLt; omega⟩ : Fin N) = v then selfRowBits W a.val
          else List.replicate W (conflictAdj φ ⟨3 * j.val + 1, by have := j.isLt; omega⟩ v)) ++
      ((List.finRange W).flatMap fun a =>
        (List.finRange N).flatMap fun v =>
          if (⟨3 * j.val + 2, by have := j.isLt; omega⟩ : Fin N) = v then selfRowBits W a.val
          else List.replicate W (conflictAdj φ ⟨3 * j.val + 2, by have := j.isLt; omega⟩ v))) =
      (List.finRange m).flatMap (fun j =>
        clauseBlockBits W (φ.clauses.take j.val) (φ.clauses[j.val]'j.isLt) (φ.clauses.drop (j.val + 1))) := by
    congr 1; funext j; exact houter j
  rw [houter_fm]
  have hall : ∀ (pref suf : List (Literal × Literal × Literal)),
      (List.finRange suf.length).flatMap (fun j =>
        clauseBlockBits W (pref ++ suf.take j.val) (suf[j.val]'j.isLt) (suf.drop (j.val + 1))) =
      allClausesBits W pref suf := by
    intro pref suf
    induction suf generalizing pref with
    | nil => simp [allClausesBits]
    | cons c cs ih =>
      have hfr : List.finRange (c :: cs).length =
          (0 : Fin (c :: cs).length) :: (List.finRange cs.length).map Fin.succ := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2
          cases i with
          | zero => simp
          | succ i => simp
      rw [hfr, List.flatMap_cons, List.flatMap_map]
      simp only [Fin.val_zero, List.take_zero, List.append_nil, List.getElem_cons_zero,
        Nat.zero_add, List.drop_succ_cons, List.drop_zero, allClausesBits]
      congr 1
      have hstep : ∀ j : Fin cs.length,
          clauseBlockBits W (pref ++ (c :: cs).take (j.val + 1))
            ((c :: cs)[j.val + 1]'(by simp)) ((c :: cs).drop (j.val + 1 + 1)) =
          clauseBlockBits W ((pref ++ [c]) ++ cs.take j.val) (cs[j.val]'j.isLt) (cs.drop (j.val + 1)) := by
        intro j
        have ht : (c :: cs).take (j.val + 1) = c :: cs.take j.val := rfl
        have hd : (c :: cs).drop (j.val + 1 + 1) = cs.drop (j.val + 1) := rfl
        rw [ht, hd]
        have happ : pref ++ c :: cs.take j.val = (pref ++ [c]) ++ cs.take j.val := by
          simp [List.append_assoc]
        rw [happ]
        rfl
      have hfm : (List.finRange cs.length).flatMap (fun j =>
          clauseBlockBits W (pref ++ (c :: cs).take (Fin.succ j).val)
            ((c :: cs)[(Fin.succ j).val]'(Fin.succ j).isLt) ((c :: cs).drop ((Fin.succ j).val + 1))) =
          (List.finRange cs.length).flatMap (fun j =>
            clauseBlockBits W ((pref ++ [c]) ++ cs.take j.val) (cs[j.val]'j.isLt) (cs.drop (j.val + 1))) := by
        congr 1; funext j; exact hstep j
      exact hfm.trans (ih (pref ++ [c]))
  have hres := hall [] φ.clauses
  simp only [List.nil_append] at hres
  exact hres

/-!  Section 3: Deterministic polynomial-time FinTM2 machine -/

abbrev sInp : Fin 15 := 0
abbrev sOut : Fin 15 := 1
abbrev sOutRev : Fin 15 := 2
abbrev sBefore : Fin 15 := 3
abbrev sAfter : Fin 15 := 4
abbrev sScan : Fin 15 := 5
abbrev sCurDone : Fin 15 := 6
abbrev sCurRem : Fin 15 := 7
abbrev sULit : Fin 15 := 8
abbrev sUSave : Fin 15 := 9
abbrev sA : Fin 15 := 10
abbrev sB : Fin 15 := 11
abbrev sW : Fin 15 := 12
abbrev sWScratch : Fin 15 := 13
abbrev sM : Fin 15 := 14

inductive Lab0
  | start
  | readClause
  | readClauseLit1
  | readClauseLit2
  | hdrLoop (stage : Fin 3)
  | hdrEmitW (stage : Fin 3)
  | hdrNext (stage : Fin 3)
  | copyWtoB
  | clauseLoop
  | loadCur1
  | loadCur2
  | loadCurPourRem
  | loadCurPourU
  | aLoop (p₁ : Fin 3)
  | scanLoop (side : Bool) (p₁ : Fin 3)
  | cmpTag (side : Bool) (p₁ : Fin 3)
  | cmpRestore (side : Bool) (p₁ : Fin 3) (res : Bool)
  | cmpEmit (side : Bool) (p₁ : Fin 3) (res : Bool)
  | selfClause (p₁ : Fin 3) (p₂ : Fin 3)
  | selfMid (p₁ : Fin 3) (p₂ : Fin 3)
  | aLoopNext (p₁ : Fin 3)
  | litDone (p₁ : Fin 3)
  | litAdvance (p₁ : Fin 3)
  | pourU (p₁ : Fin 3)
  | curToBefore
  | cleanW
  | cleanB
  | revOut
  | done
  deriving DecidableEq

def lab0Equiv :
    Lab0 ≃
      (Fin 15 ⊕ (Fin 3 ⊕ Fin 3 ⊕ Fin 3 ⊕ Fin 3 ⊕ Fin 3 ⊕ Fin 3 ⊕ Fin 3 ⊕ Fin 3)) ⊕
      ((Bool × Fin 3) ⊕ (Bool × Fin 3) ⊕ (Bool × Fin 3 × Bool) ⊕ (Bool × Fin 3 × Bool) ⊕
       (Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 3)) where
  toFun
    | .start => Sum.inl (Sum.inl 0)
    | .readClause => Sum.inl (Sum.inl 1)
    | .readClauseLit1 => Sum.inl (Sum.inl 2)
    | .readClauseLit2 => Sum.inl (Sum.inl 3)
    | .copyWtoB => Sum.inl (Sum.inl 4)
    | .clauseLoop => Sum.inl (Sum.inl 5)
    | .loadCur1 => Sum.inl (Sum.inl 6)
    | .loadCur2 => Sum.inl (Sum.inl 7)
    | .loadCurPourRem => Sum.inl (Sum.inl 8)
    | .loadCurPourU => Sum.inl (Sum.inl 9)
    | .curToBefore => Sum.inl (Sum.inl 10)
    | .cleanW => Sum.inl (Sum.inl 11)
    | .cleanB => Sum.inl (Sum.inl 12)
    | .revOut => Sum.inl (Sum.inl 13)
    | .done => Sum.inl (Sum.inl 14)
    | .hdrLoop s => Sum.inl (Sum.inr (Sum.inl s))
    | .hdrEmitW s => Sum.inl (Sum.inr (Sum.inr (Sum.inl s)))
    | .hdrNext s => Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl s))))
    | .aLoop p => Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))))
    | .aLoopNext p => Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p))))))
    | .litDone p => Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))))))
    | .litAdvance p => Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p))))))))
    | .pourU p => Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr p))))))))
    | .scanLoop s p => Sum.inr (Sum.inl (s, p))
    | .cmpTag s p => Sum.inr (Sum.inr (Sum.inl (s, p)))
    | .cmpRestore s p r => Sum.inr (Sum.inr (Sum.inr (Sum.inl (s, p, r))))
    | .cmpEmit s p r => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (s, p, r)))))
    | .selfClause p q => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, q))))))
    | .selfMid p q => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (p, q))))))
  invFun
    | Sum.inl (Sum.inl ⟨0, _⟩) => .start
    | Sum.inl (Sum.inl ⟨1, _⟩) => .readClause
    | Sum.inl (Sum.inl ⟨2, _⟩) => .readClauseLit1
    | Sum.inl (Sum.inl ⟨3, _⟩) => .readClauseLit2
    | Sum.inl (Sum.inl ⟨4, _⟩) => .copyWtoB
    | Sum.inl (Sum.inl ⟨5, _⟩) => .clauseLoop
    | Sum.inl (Sum.inl ⟨6, _⟩) => .loadCur1
    | Sum.inl (Sum.inl ⟨7, _⟩) => .loadCur2
    | Sum.inl (Sum.inl ⟨8, _⟩) => .loadCurPourRem
    | Sum.inl (Sum.inl ⟨9, _⟩) => .loadCurPourU
    | Sum.inl (Sum.inl ⟨10, _⟩) => .curToBefore
    | Sum.inl (Sum.inl ⟨11, _⟩) => .cleanW
    | Sum.inl (Sum.inl ⟨12, _⟩) => .cleanB
    | Sum.inl (Sum.inl ⟨13, _⟩) => .revOut
    | Sum.inl (Sum.inl ⟨14, _⟩) => .done
    | Sum.inl (Sum.inr (Sum.inl s)) => .hdrLoop s
    | Sum.inl (Sum.inr (Sum.inr (Sum.inl s))) => .hdrEmitW s
    | Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl s)))) => .hdrNext s
    | Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p))))) => .aLoop p
    | Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))))) => .aLoopNext p
    | Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p))))))) => .litDone p
    | Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))))))) => .litAdvance p
    | Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr p)))))))) => .pourU p
    | Sum.inr (Sum.inl (s, p)) => .scanLoop s p
    | Sum.inr (Sum.inr (Sum.inl (s, p))) => .cmpTag s p
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (s, p, r)))) => .cmpRestore s p r
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (s, p, r))))) => .cmpEmit s p r
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, q)))))) => .selfClause p q
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (p, q)))))) => .selfMid p q
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with (x | x | x | x | x | x | x | x | x) | (⟨s, p⟩ | ⟨s, p⟩ | ⟨s, p, r⟩ | ⟨s, p, r⟩ | ⟨p, q⟩ | ⟨p, q⟩)
    · fin_cases x <;> rfl
    all_goals rfl

instance instFintypeLab0 : Fintype Lab0 :=
  Fintype.ofEquiv _ lab0Equiv.symm

inductive Lab
  | base (c : Lab0)
  | pour (src dst : Fin 15) (cont : Lab0)
  | drain (k : Fin 15) (cont : Lab0)
  | drainDelim (src : Fin 15) (dst : Option (Fin 15)) (cont : Lab0)
  | emitStack (src : Fin 15) (bit : Bool) (cont : Lab0)
  deriving DecidableEq

def labEquiv :
    Lab ≃ Lab0 ⊕ (Fin 15 × Fin 15 × Lab0) ⊕ (Fin 15 × Lab0) ⊕
      (Fin 15 × Option (Fin 15) × Lab0) ⊕ (Fin 15 × Bool × Lab0) where
  toFun
    | .base c => Sum.inl c
    | .pour s d c => Sum.inr (Sum.inl (s, d, c))
    | .drain k c => Sum.inr (Sum.inr (Sum.inl (k, c)))
    | .drainDelim s d c => Sum.inr (Sum.inr (Sum.inr (Sum.inl (s, d, c))))
    | .emitStack s b c => Sum.inr (Sum.inr (Sum.inr (Sum.inr (s, b, c))))
  invFun
    | Sum.inl c => .base c
    | Sum.inr (Sum.inl (s, d, c)) => .pour s d c
    | Sum.inr (Sum.inr (Sum.inl (k, c))) => .drain k c
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (s, d, c)))) => .drainDelim s d c
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (s, b, c)))) => .emitStack s b c
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with c | ⟨s, d, c⟩ | ⟨k, c⟩ | ⟨s, d, c⟩ | ⟨s, b, c⟩ <;> rfl

instance instFintypeLab : Fintype Lab :=
  Fintype.ofEquiv _ labEquiv.symm

abbrev Reg := Option Bool × Option Bool
abbrev MStmt := Turing.TM2.Stmt (fun _ : Fin 15 => Bool) Lab Reg

def nextSelfCont (p₁ p₂ : Fin 3) : Lab0 :=
  match p₂ with
  | ⟨0, _⟩ => .selfClause p₁ 1
  | ⟨1, _⟩ => .selfClause p₁ 2
  | ⟨2, _⟩ => .scanLoop true p₁

def mkProg : Lab → MStmt
  | .pour src dst cont =>
      .pop src (fun _ b => (b, none))
        (.branch (fun v => v.1.isSome)
          (.push dst (fun v => v.1.getD false) (.goto fun _ => .pour src dst cont))
          (.goto fun _ => .base cont))
  | .drain k cont =>
      .pop k (fun _ b => (b, none))
        (.branch (fun v => v.1.isSome)
          (.goto fun _ => .drain k cont)
          (.goto fun _ => .base cont))
  | .drainDelim src dst cont =>
      .pop src (fun _ t => (t, none))
        (.branch (fun v => v.1 == some true)
          (match dst with
           | some d =>
               .push d (fun _ => true)
                 (.pop src (fun _ b => (none, b))
                   (.push d (fun v => v.2.getD false)
                     (.goto fun _ => .drainDelim src (some d) cont)))
           | none =>
               .pop src (fun _ _ => (none, none))
                 (.goto fun _ => .drainDelim src none cont))
          (match dst with
           | some d => .push d (fun _ => false) (.goto fun _ => .base cont)
           | none => .goto fun _ => .base cont))
  | .emitStack src bit cont =>
      .pop src (fun _ b => (b, none))
        (.branch (fun v => v.1.isSome)
          (.push sWScratch (fun v => v.1.getD false)
            (.push sOutRev (fun _ => bit) (.goto fun _ => .emitStack src bit cont)))
          (.goto fun _ => .pour sWScratch src cont))
  | .base .start =>
      .goto fun _ => .drainDelim sInp none .readClause
  | .base .readClause =>
      .pop sInp (fun _ b => (b, none))
        (.branch (fun v => v.1.isSome)
          (.push sScan (fun v => v.1.getD false)
            (.push sM (fun _ => true)
              (.push sW (fun _ => true)
                (.push sW (fun _ => true)
                  (.push sW (fun _ => true)
                    (.goto fun _ => .drainDelim sInp (some sScan) .readClauseLit1))))))
          (.push sW (fun _ => true)
            (.goto fun _ => .pour sScan sAfter (.hdrLoop 0))))
  | .base .readClauseLit1 =>
      .pop sInp (fun _ b => (b, none))
        (.push sScan (fun v => v.1.getD false)
          (.goto fun _ => .drainDelim sInp (some sScan) .readClauseLit2))
  | .base .readClauseLit2 =>
      .pop sInp (fun _ b => (b, none))
        (.push sScan (fun v => v.1.getD false)
          (.goto fun _ => .drainDelim sInp (some sScan) .readClause))
  | .base (.hdrLoop stage) =>
      .pop sM (fun _ b => (b, none))
        (.branch (fun v => v.1.isSome)
          (.push sScan (fun _ => true) (.goto fun _ => .base (.hdrEmitW stage)))
          (.push sOutRev (fun _ => false) (.goto fun _ => .pour sScan sM (.hdrNext stage))))
  | .base (.hdrEmitW stage) =>
      .pop sW (fun _ b => (b, none))
        (.branch (fun v => v.1.isSome)
          (.push sWScratch (fun _ => true)
            (if stage = 2 then
               .push sOutRev (fun _ => true) (.goto fun _ => .base (.hdrEmitW stage))
             else
               .push sOutRev (fun _ => true)
                 (.push sOutRev (fun _ => true)
                   (.push sOutRev (fun _ => true) (.goto fun _ => .base (.hdrEmitW stage))))))
          (.goto fun _ => .pour sWScratch sW (.hdrLoop stage)))
  | .base (.hdrNext stage) =>
      match stage with
      | ⟨0, _⟩ => .goto fun _ => .base (.hdrLoop 1)
      | ⟨1, _⟩ => .goto fun _ => .base (.hdrLoop 2)
      | ⟨2, _⟩ => .goto fun _ => .drain sM .copyWtoB
  | .base .copyWtoB =>
      .pop sW (fun _ b => (b, none))
        (.branch (fun v => v.1.isSome)
          (.push sWScratch (fun _ => true)
            (.push sB (fun _ => true) (.goto fun _ => .base .copyWtoB)))
          (.goto fun _ => .pour sWScratch sW .clauseLoop))
  | .base .clauseLoop =>
      .pop sAfter (fun _ b => (b, none))
        (.branch (fun v => v.1.isSome)
          (.push sUSave (fun v => v.1.getD false)
            (.goto fun _ => .drainDelim sAfter (some sUSave) .loadCur1))
          (.goto fun _ => .drain sBefore .cleanW))
  | .base .loadCur1 =>
      .pop sAfter (fun _ b => (b, none))
        (.push sScan (fun v => v.1.getD false)
          (.goto fun _ => .drainDelim sAfter (some sScan) .loadCur2))
  | .base .loadCur2 =>
      .pop sAfter (fun _ b => (b, none))
        (.push sScan (fun v => v.1.getD false)
          (.goto fun _ => .drainDelim sAfter (some sScan) .loadCurPourRem))
  | .base .loadCurPourRem =>
      .goto fun _ => .pour sScan sCurRem .loadCurPourU
  | .base .loadCurPourU =>
      .goto fun _ => .pour sUSave sULit (.aLoop 0)
  | .base (.aLoop p₁) =>
      .pop sB (fun _ b => (b, none))
        (.branch (fun v => v.1.isSome)
          (.goto fun _ => .pour sBefore sScan (.scanLoop false p₁))
          (.goto fun _ => .pour sA sB (.litDone p₁)))
  | .base (.scanLoop side p₁) =>
      let src := if side then sAfter else sScan
      let dst := if side then sScan else sBefore
      .pop src (fun _ b => (none, b))
        (.branch (fun v => v.2.isSome)
          (.push dst (fun v => v.2.getD false)
            (.pop sULit (fun v a => (a, v.2))
              (.push sUSave (fun v => v.1.getD false)
                (.branch (fun v => v.1 == v.2)
                  (.goto fun _ => .drainDelim src (some dst) (.cmpRestore side p₁ false))
                  (.goto fun _ => .base (.cmpTag side p₁))))))
          (if side then
             .goto fun _ => .pour sScan sAfter (.aLoopNext p₁)
           else
             .goto fun _ => .base (.selfClause p₁ 0)))
  | .base (.cmpTag side p₁) =>
      let src := if side then sAfter else sScan
      let dst := if side then sScan else sBefore
      .pop sULit (fun _ a => (a, none))
        (.push sUSave (fun v => v.1.getD false)
          (.pop src (fun v b => (v.1, b))
            (.push dst (fun v => v.2.getD false)
              (.branch (fun v => v.1 == some true)
                (.branch (fun v => v.2 == some true)
                  (.pop sULit (fun _ a => (a, none))
                    (.push sUSave (fun v => v.1.getD false)
                      (.pop src (fun v b => (v.1, b))
                        (.push dst (fun v => v.2.getD false)
                          (.branch (fun v => v.1 == v.2)
                            (.goto fun _ => .base (.cmpTag side p₁))
                            (.goto fun _ => .drainDelim src (some dst) (.cmpRestore side p₁ false)))))))
                  (.goto fun _ => .pour sUSave sULit (.cmpEmit side p₁ false)))
                (.branch (fun v => v.2 == some true)
                  (.pop src (fun _ b => (none, b))
                    (.push dst (fun v => v.2.getD false)
                      (.goto fun _ => .drainDelim src (some dst) (.cmpRestore side p₁ false))))
                  (.goto fun _ => .pour sUSave sULit (.cmpEmit side p₁ true)))))))
  | .base (.cmpRestore side p₁ res) =>
      .goto fun _ => .pour sUSave sULit (.cmpEmit side p₁ res)
  | .base (.cmpEmit side p₁ res) =>
      .goto fun _ => .emitStack sW res (.scanLoop side p₁)
  | .base (.selfClause p₁ p₂) =>
      if p₁ = p₂ then
        .goto fun _ => .emitStack sA false (.selfMid p₁ p₂)
      else
        .goto fun _ => .emitStack sW true (nextSelfCont p₁ p₂)
  | .base (.selfMid p₁ p₂) =>
      .push sOutRev (fun _ => true)
        (.goto fun _ => .emitStack sB false (nextSelfCont p₁ p₂))
  | .base (.aLoopNext p₁) =>
      .push sA (fun _ => true) (.goto fun _ => .base (.aLoop p₁))
  | .base (.litDone p₁) =>
      .goto fun _ => .pour sULit sCurDone (.litAdvance p₁)
  | .base (.litAdvance p₁) =>
      match p₁ with
      | ⟨0, _⟩ =>
          .pop sCurRem (fun _ b => (b, none))
            (.push sUSave (fun v => v.1.getD false)
              (.goto fun _ => .drainDelim sCurRem (some sUSave) (.pourU 1)))
      | ⟨1, _⟩ =>
          .pop sCurRem (fun _ b => (b, none))
            (.push sUSave (fun v => v.1.getD false)
              (.goto fun _ => .drainDelim sCurRem (some sUSave) (.pourU 2)))
      | ⟨2, _⟩ =>
          .goto fun _ => .pour sCurDone sScan .curToBefore
  | .base (.pourU p₁) =>
      .goto fun _ => .pour sUSave sULit (.aLoop p₁)
  | .base .curToBefore =>
      .goto fun _ => .pour sScan sBefore .clauseLoop
  | .base .cleanW =>
      .goto fun _ => .drain sW .cleanB
  | .base .cleanB =>
      .goto fun _ => .drain sB .revOut
  | .base .revOut =>
      .goto fun _ => .pour sOutRev sOut .done
  | .base .done =>
      .load (fun _ => (none, none)) .halt

def redTM : Turing.FinTM2 where
  K := Fin 15
  k₀ := sInp
  k₁ := sOut
  Γ _ := Bool
  Λ := Lab
  main := .base .start
  σ := Reg
  initialState := (none, none)
  m := mkProg

/-!  Section 4: Reachability framework and reusable subroutine proofs -/

def ReachesIn (a b : redTM.Cfg) (n : ℕ) : Prop :=
  ∃ k ≤ n, (flip bind redTM.step)^[k] (some a) = some b

lemma ReachesIn.refl (a : redTM.Cfg) : ReachesIn a a 0 :=
  ⟨0, le_rfl, rfl⟩

lemma ReachesIn.step {a b : redTM.Cfg} (h : redTM.step a = some b) :
    ReachesIn a b 1 :=
  ⟨1, le_rfl, by change Option.bind (some a) redTM.step = some b; exact h⟩

lemma ReachesIn.trans {a b c : redTM.Cfg} {n₁ n₂ : ℕ}
    (h₁ : ReachesIn a b n₁) (h₂ : ReachesIn b c n₂) :
    ReachesIn a c (n₁ + n₂) := by
  rcases h₁ with ⟨k₁, hk₁, he₁⟩
  rcases h₂ with ⟨k₂, hk₂, he₂⟩
  refine ⟨k₁ + k₂, by omega, ?_⟩
  rw [Nat.add_comm k₁ k₂, Function.iterate_add_apply, he₁, he₂]

lemma ReachesIn.mono {a b : redTM.Cfg} {n m : ℕ}
    (h : ReachesIn a b n) (hle : n ≤ m) : ReachesIn a b m := by
  rcases h with ⟨k, hk, he⟩
  exact ⟨k, le_trans hk hle, he⟩

lemma ReachesIn.of_eq {a a' b b' : redTM.Cfg} {n m : ℕ}
    (h : ReachesIn a b n) (ha : a = a') (hb : b = b') (hle : n ≤ m) :
    ReachesIn a' b' m := ha ▸ hb ▸ h.mono hle

abbrev Stk := Fin 15 → List Bool

def cfg (l : Option Lab) (v : Reg) (S : Stk) : redTM.Cfg :=
  ⟨l, v, S⟩

lemma step_cfg (l : Lab) (v : Reg) (S : Stk) :
    redTM.step (cfg (some l) v S) = some (Turing.TM2.stepAux (mkProg l) v S) := rfl

lemma fin15_eq (a b : Fin 15) : (a = b) ↔ a.val = b.val :=
  Fin.ext_iff

lemma fin15_val (n : ℕ) : (OfNat.ofNat n : Fin 15).val = n % 15 := rfl

lemma upd_apply {d : DecidableEq (Fin 15)} (S : Stk) (k i : Fin 15) (x : List Bool) :
    @Function.update _ _ d S k x i = if i = k then x else S i := by
  by_cases h : i = k
  · subst h; simp [Function.update]
  · simp [Function.update, h]

lemma upd_sym {d : DecidableEq (Fin 15)} (S : Stk) (k i : Fin 15) (x : List Bool) :
    @Function.update _ _ d S k x i = if i = k then x else S i :=
  upd_apply S k i x

lemma cfg_eq {l₁ l₂ : Option Lab} {v₁ v₂ : Reg} {S₁ S₂ : Stk}
    (hl : l₁ = l₂) (hv : v₁ = v₂) (hS : ∀ k : Fin 15, S₁ k = S₂ k) :
    (⟨l₁, v₁, S₁⟩ : redTM.Cfg) = ⟨l₂, v₂, S₂⟩ := by
  subst hl; subst hv; congr 1; exact funext hS

lemma upd_comm {S : Stk} {k₁ k₂ : Fin 15} (hne : k₁ ≠ k₂) (x₁ x₂ : List Bool) :
    Function.update (Function.update S k₁ x₁) k₂ x₂ =
      Function.update (Function.update S k₂ x₂) k₁ x₁ := by
  funext k; by_cases h1 : k = k₁ <;> by_cases h2 : k = k₂ <;> simp_all [upd_sym]

lemma upd_idem {S : Stk} {k : Fin 15} (x₁ x₂ : List Bool) :
    Function.update (Function.update S k x₁) k x₂ = Function.update S k x₂ := by
  funext i; by_cases h : i = k <;> simp_all [upd_sym]

lemma upd_eq_self {S : Stk} {k : Fin 15} (h : S k = x) :
    Function.update S k x = S := by
  funext i; by_cases hi : i = k <;> simp_all [upd_sym]

lemma run_pour (src dst : Fin 15) (hne : src ≠ dst) (cont : Lab0)
    (xs : List Bool) :
    ∀ (S : Stk) (v : Reg), S src = xs →
      ReachesIn (cfg (some (.pour src dst cont)) v S)
        (cfg (some (.base cont)) (none, none)
          (Function.update (Function.update S src []) dst (xs.reverse ++ S dst)))
        (xs.length + 1) := by
  induction xs with
  | nil =>
    intro S v hsrc
    have h1 : redTM.step (cfg (some (.pour src dst cont)) v S) =
        some (cfg (some (.base cont)) (none, none) S) := by
      rw [step_cfg]; congr 1
      dsimp only [mkProg, Turing.TM2.stepAux, cfg]
      rw [hsrc]; simp only [List.head?_nil, Option.isSome_none, cond_false, List.tail_nil]
      exact cfg_eq rfl rfl (fun k => by by_cases h : k = src <;> simp [upd_sym, h, hsrc])
    have heq : Function.update (Function.update S src []) dst (([] : List Bool).reverse ++ S dst) = S := by
      funext k
      by_cases h2 : k = dst
      · subst h2; simp [upd_sym]
      · by_cases h1 : k = src
        · subst h1; simp [upd_sym, h2, hsrc]
        · simp [upd_sym, h1, h2]
    rw [heq]; exact ReachesIn.step h1
  | cons b rest ih =>
    intro S v hsrc
    let S1 : Stk := Function.update (Function.update S src rest) dst (b :: S dst)
    have h1 : redTM.step (cfg (some (.pour src dst cont)) v S) =
        some (cfg (some (.pour src dst cont)) (some b, none) S1) := by
      rw [step_cfg]; congr 1
      dsimp only [mkProg, Turing.TM2.stepAux, cfg]
      rw [hsrc]; simp only [List.head?_cons, Option.isSome_some, cond_true, Option.getD_some, List.tail_cons]
      exact cfg_eq rfl rfl (fun k => by
        by_cases h1 : k = src <;> by_cases h2 : k = dst <;>
          simp [S1, upd_sym, h1, h2, hne, hne.symm])
    have hS1_src : S1 src = rest := by simp [S1, upd_sym, hne]
    have hS1_dst : S1 dst = b :: S dst := by simp [S1, upd_sym]
    have h2 := ih S1 (some b, none) hS1_src
    have hfin : Function.update (Function.update S1 src []) dst (rest.reverse ++ S1 dst) =
        Function.update (Function.update S src []) dst ((b :: rest).reverse ++ S dst) := by
      funext k; by_cases h1 : k = src <;> by_cases h2 : k = dst <;>
        simp [S1, upd_sym, h1, h2, hne, hne.symm, List.reverse_cons, List.append_assoc]
    rw [hfin] at h2
    exact (ReachesIn.step h1).trans h2 |>.mono (by simp; omega)

lemma run_drain (k : Fin 15) (cont : Lab0) (xs : List Bool) :
    ∀ (S : Stk) (v : Reg), S k = xs →
      ReachesIn (cfg (some (.drain k cont)) v S)
        (cfg (some (.base cont)) (none, none) (Function.update S k []))
        (xs.length + 1) := by
  induction xs with
  | nil =>
    intro S v hk
    have h1 : redTM.step (cfg (some (.drain k cont)) v S) =
        some (cfg (some (.base cont)) (none, none) S) := by
      rw [step_cfg]; congr 1
      dsimp only [mkProg, Turing.TM2.stepAux, cfg]
      rw [hk]; simp only [List.head?_nil, Option.isSome_none, cond_false, List.tail_nil]
      exact cfg_eq rfl rfl (fun i => by by_cases h : i = k <;> simp [upd_sym, h, hk])
    rw [upd_eq_self hk]; exact ReachesIn.step h1
  | cons b rest ih =>
    intro S v hk
    let S1 : Stk := Function.update S k rest
    have h1 : redTM.step (cfg (some (.drain k cont)) v S) =
        some (cfg (some (.drain k cont)) (some b, none) S1) := by
      rw [step_cfg]; congr 1
      dsimp only [mkProg, Turing.TM2.stepAux, cfg]
      rw [hk]; simp only [List.head?_cons, Option.isSome_some, cond_true, List.tail_cons]
      exact cfg_eq rfl rfl (fun i => by by_cases h : i = k <;> simp [S1, upd_sym, h])
    have h2 := ih S1 (some b, none) (by simp [S1, upd_sym])
    rw [upd_idem] at h2
    exact (ReachesIn.step h1).trans h2 |>.mono (by simp; omega)

lemma run_drainDelim_none (src : Fin 15) (cont : Lab0) (bs rest : List Bool) :
    ∀ (S : Stk) (v : Reg), S src = delimit bs ++ rest →
      ∃ v', ReachesIn (cfg (some (.drainDelim src none cont)) v S)
        (cfg (some (.base cont)) v' (Function.update S src rest))
        (bs.length + 1) := by
  induction bs with
  | nil =>
    intro S v hsrc
    refine ⟨(some false, none), ReachesIn.step ?_⟩
    rw [step_cfg]; congr 1
    dsimp only [mkProg, Turing.TM2.stepAux, cfg]
    rw [hsrc]; simp only [delimit, List.singleton_append, List.head?_cons, List.tail_cons]
    change (bif (some false == some true) then _ else _) = _
    simp only [show (some false == some true) = false from rfl, cond_false]
    exact cfg_eq rfl rfl (fun i => by by_cases h : i = src <;> simp [upd_sym, h])
  | cons b bs' ih =>
    intro S v hsrc
    let S1 : Stk := Function.update S src (delimit bs' ++ rest)
    have h1 : redTM.step (cfg (some (.drainDelim src none cont)) v S) =
        some (cfg (some (.drainDelim src none cont)) (none, none) S1) := by
      rw [step_cfg]; congr 1
      dsimp only [mkProg, Turing.TM2.stepAux, cfg]
      rw [hsrc]; simp only [delimit, List.cons_append, List.head?_cons, List.tail_cons,
        beq_self_eq_true, cond_true, upd_sym, ↓reduceIte]
      exact cfg_eq rfl rfl (fun i => by by_cases h : i = src <;> simp [S1, upd_sym, h])
    rcases ih S1 (none, none) (by simp [S1, upd_sym]) with ⟨v', h2⟩
    rw [upd_idem] at h2
    exact ⟨v', (ReachesIn.step h1).trans h2 |>.mono (by simp; omega)⟩

lemma run_drainDelim_some (src dst : Fin 15) (hne : src ≠ dst) (cont : Lab0)
    (bs rest : List Bool) :
    ∀ (S : Stk) (v : Reg), S src = delimit bs ++ rest →
      ∃ v', ReachesIn (cfg (some (.drainDelim src (some dst) cont)) v S)
        (cfg (some (.base cont)) v'
          (Function.update (Function.update S src rest) dst ((delimit bs).reverse ++ S dst)))
        (bs.length + 1) := by
  induction bs with
  | nil =>
    intro S v hsrc
    refine ⟨(some false, none), ReachesIn.step ?_⟩
    rw [step_cfg]; congr 1
    dsimp only [mkProg, Turing.TM2.stepAux, cfg]
    rw [hsrc]; simp only [delimit, List.singleton_append, List.head?_cons, List.tail_cons]
    change (bif (some false == some true) then _ else _) = _
    simp only [show (some false == some true) = false from rfl, cond_false]
    exact cfg_eq rfl rfl (fun i => by
      by_cases h1 : i = src <;> by_cases h2 : i = dst <;>
        simp [upd_sym, h1, h2, hne, hne.symm])
  | cons b bs' ih =>
    intro S v hsrc
    let S1 : Stk := Function.update (Function.update S src (delimit bs' ++ rest)) dst (b :: true :: S dst)
    have h1 : redTM.step (cfg (some (.drainDelim src (some dst) cont)) v S) =
        some (cfg (some (.drainDelim src (some dst) cont)) (none, some b) S1) := by
      rw [step_cfg]; congr 1
      dsimp only [mkProg, Turing.TM2.stepAux, cfg]
      rw [hsrc]; simp only [delimit, List.cons_append, List.head?_cons, List.tail_cons,
        beq_self_eq_true, cond_true, upd_sym, hne, ↓reduceIte, Option.getD_some]
      exact cfg_eq rfl rfl (fun i => by
        by_cases h1 : i = src <;> by_cases h2 : i = dst <;>
          simp [S1, upd_sym, h1, h2, hne, hne.symm])
    rcases ih S1 (none, some b) (by simp [S1, upd_sym, hne]) with ⟨v', h2⟩
    have hfin : Function.update (Function.update S1 src rest) dst ((delimit bs').reverse ++ S1 dst) =
        Function.update (Function.update S src rest) dst ((delimit (b :: bs')).reverse ++ S dst) := by
      funext i; by_cases h1 : i = src <;> by_cases h2 : i = dst <;>
        simp [S1, upd_sym, h1, h2, hne, hne.symm, delimit, List.reverse_cons, List.append_assoc]
    rw [hfin] at h2
    exact ⟨v', (ReachesIn.step h1).trans h2 |>.mono (by simp; omega)⟩

lemma run_emitStack_loop (src : Fin 15) (h1 : src ≠ sWScratch) (h2 : src ≠ sOutRev)
    (bit : Bool) (cont : Lab0) (xs : List Bool) :
    ∀ (S : Stk) (v : Reg), S src = xs →
      ReachesIn (cfg (some (.emitStack src bit cont)) v S)
        (cfg (some (.pour sWScratch src cont)) (none, none)
          (Function.update (Function.update (Function.update S src []) sWScratch (xs.reverse ++ S sWScratch))
            sOutRev (List.replicate xs.length bit ++ S sOutRev)))
        (xs.length + 1) := by
  have hwo : sWScratch ≠ sOutRev := by decide
  induction xs with
  | nil =>
    intro S v hsrc
    have hs : redTM.step (cfg (some (.emitStack src bit cont)) v S) =
        some (cfg (some (.pour sWScratch src cont)) (none, none) S) := by
      rw [step_cfg]; congr 1
      dsimp only [mkProg, Turing.TM2.stepAux, cfg]
      rw [hsrc]; simp only [List.head?_nil, Option.isSome_none, cond_false, List.tail_nil]
      exact cfg_eq rfl rfl (fun i => by by_cases h : i = src <;> simp [upd_sym, h, hsrc])
    have heq : Function.update (Function.update (Function.update S src []) sWScratch (([] : List Bool).reverse ++ S sWScratch))
        sOutRev (List.replicate 0 bit ++ S sOutRev) = S := by
      funext i
      by_cases hko : i = sOutRev
      · subst hko; simp [upd_sym]
      · by_cases hkw : i = sWScratch
        · subst hkw; simp [upd_sym, hko]
        · by_cases hks : i = src
          · subst hks; simp [upd_sym, hko, hkw, hsrc]
          · simp [upd_sym, hko, hkw, hks]
    simp only [List.length_nil]
    rw [heq]; exact (ReachesIn.step hs).mono (by simp)
  | cons b rest ih =>
    intro S v hsrc
    let S1 : Stk := Function.update (Function.update (Function.update S src rest) sWScratch (b :: S sWScratch))
      sOutRev (bit :: S sOutRev)
    have hs : redTM.step (cfg (some (.emitStack src bit cont)) v S) =
        some (cfg (some (.emitStack src bit cont)) (some b, none) S1) := by
      rw [step_cfg]; congr 1
      dsimp only [mkProg, Turing.TM2.stepAux, cfg]
      rw [hsrc]; simp only [List.head?_cons, Option.isSome_some, cond_true, Option.getD_some, List.tail_cons]
      exact cfg_eq rfl rfl (fun i => by
        by_cases hko : i = sOutRev <;> by_cases hkw : i = sWScratch <;> by_cases hks : i = src <;>
          simp [S1, upd_sym, hko, hkw, hks, h1, h1.symm, h2, h2.symm, hwo, hwo.symm])
    have hS1_src : S1 src = rest := by simp [S1, upd_sym, h1, h2]
    have hnext := ih S1 (some b, none) hS1_src
    have hfin : Function.update (Function.update (Function.update S1 src []) sWScratch (rest.reverse ++ S1 sWScratch))
        sOutRev (List.replicate rest.length bit ++ S1 sOutRev) =
        Function.update (Function.update (Function.update S src []) sWScratch ((b :: rest).reverse ++ S sWScratch))
        sOutRev (List.replicate (b :: rest).length bit ++ S sOutRev) := by
      funext k
      by_cases hko : k = sOutRev
      · subst hko
        simp only [S1, upd_sym, ↓reduceIte, List.length_cons, List.replicate_succ]
        have hrep : ∀ (n : ℕ) (ys : List Bool),
            List.replicate n bit ++ (bit :: ys) = bit :: (List.replicate n bit ++ ys) := by
          intro n ys; induction n with
          | zero => rfl
          | succ n ihn => simp [List.replicate_succ, ihn]
        exact hrep rest.length (S sOutRev)
      · by_cases hkw : k = sWScratch
        · subst hkw
          simp [S1, upd_sym, hko, hwo, List.reverse_cons, List.append_assoc]
        · by_cases hks : k = src
          · subst hks
            simp [S1, upd_sym, hko, hkw]
          · simp [S1, upd_sym, hko, hkw, hks]
    rw [hfin] at hnext
    exact (ReachesIn.step hs).trans hnext |>.mono (by simp; omega)

lemma run_emitStack (src : Fin 15) (h1 : src ≠ sWScratch) (h2 : src ≠ sOutRev)
    (bit : Bool) (cont : Lab0) (S : Stk) (v : Reg) (hws : S sWScratch = []) :
    ReachesIn (cfg (some (.emitStack src bit cont)) v S)
      (cfg (some (.base cont)) (none, none)
        (Function.update S sOutRev (List.replicate (S src).length bit ++ S sOutRev)))
      (2 * (S src).length + 2) := by
  have hwo : sWScratch ≠ sOutRev := by decide
  have ha := run_emitStack_loop src h1 h2 bit cont (S src) S v rfl
  let S1 := Function.update (Function.update (Function.update S src []) sWScratch ((S src).reverse ++ S sWScratch))
    sOutRev (List.replicate (S src).length bit ++ S sOutRev)
  have hS1_ws : S1 sWScratch = (S src).reverse := by
    simp [S1, upd_sym, hwo, hws]
  have hb := run_pour sWScratch src h1.symm cont (S src).reverse S1 (none, none) hS1_ws
  have hfin : Function.update (Function.update S1 sWScratch []) src ((S src).reverse.reverse ++ S1 src) =
      Function.update S sOutRev (List.replicate (S src).length bit ++ S sOutRev) := by
    funext k
    by_cases hks : k = src
    · subst hks; simp [S1, upd_sym, h1, h2]
    · by_cases hkw : k = sWScratch
      · subst hkw; simp [S1, upd_sym, hks, hwo, hws]
      · by_cases hko : k = sOutRev
        · subst hko; simp [S1, upd_sym, hks, hkw]
        · simp [S1, upd_sym, hks, hkw, hko]
  rw [hfin] at hb
  exact ha.trans hb |>.mono (by simp; omega)

/-!  Section 5: Phase-by-phase execution proofs -/

lemma run_readClauses (cs : List (Literal × Literal × Literal)) :
    ∀ (S : Stk) (v : Reg), S sInp = encClauses cs →
      ∃ v', ReachesIn (cfg (some (.base .readClause)) v S)
        (cfg (some (.base (.hdrLoop 0))) v'
          (Function.update
            (Function.update
              (Function.update
                (Function.update
                  (Function.update S sInp [])
                  sM (List.replicate cs.length true ++ S sM))
                sW (List.replicate (3 * cs.length + 1) true ++ S sW))
              sScan [])
            sAfter ((S sScan).reverse ++ encClauses cs ++ S sAfter)))
        (2 * (encClauses cs).length + (S sScan).length + 4 * cs.length + 2) := by
  induction cs with
  | nil =>
    intro S v hinp
    have hs1 : redTM.step (cfg (some (.base .readClause)) v S) =
        some (cfg (some (.pour sScan sAfter (.hdrLoop 0))) (none, none)
          (Function.update S sW (true :: S sW))) := by
      rw [step_cfg]; congr 1
      dsimp only [mkProg, Turing.TM2.stepAux, cfg]
      rw [hinp]; simp only [encClauses, List.flatMap_nil, List.head?_nil, Option.isSome_none,
        cond_false, List.tail_nil]
      exact cfg_eq rfl rfl (fun k => by fin_cases k <;> simp [upd_apply, fin15_eq, fin15_val, hinp, encClauses])
    let S1 := Function.update S sW (true :: S sW)
    have hS1_scan : S1 sScan = S sScan := by simp [S1, upd_apply, fin15_eq, fin15_val]
    have hp := run_pour sScan sAfter (by decide) (.hdrLoop 0) (S sScan) S1 (none, none) hS1_scan
    have hfin : Function.update (Function.update S1 sScan []) sAfter ((S sScan).reverse ++ S1 sAfter) =
        Function.update
          (Function.update
            (Function.update
              (Function.update
                (Function.update S sInp [])
                sM (List.replicate 0 true ++ S sM))
              sW (List.replicate (3 * 0 + 1) true ++ S sW))
            sScan [])
          sAfter ((S sScan).reverse ++ encClauses [] ++ S sAfter) := by
      funext k
      fin_cases k <;> simp [S1, upd_apply, fin15_eq, fin15_val, encClauses, hinp]
    rw [hfin] at hp
    exact ⟨(none, none), (ReachesIn.step hs1).trans hp |>.mono (by simp [encClauses]; omega)⟩
  | cons c rest ih =>
    intro S v hinp
    have henc : encClauses (c :: rest) =
        (c.1.pos :: delimit (Nat.bits c.1.var)) ++
        (c.2.1.pos :: delimit (Nat.bits c.2.1.var)) ++
        (c.2.2.pos :: delimit (Nat.bits c.2.2.var)) ++ encClauses rest := by
      simp [encClauses, encClause, encodeLiteral, encodeNat, List.append_assoc]
    -- Step 1: pop c.1.pos, push to sScan, push true to sM, push 3 trues to sW
    let S1 : Stk :=
      Function.update
        (Function.update
          (Function.update
            (Function.update S sInp (delimit (Nat.bits c.1.var) ++
              (c.2.1.pos :: delimit (Nat.bits c.2.1.var)) ++
              (c.2.2.pos :: delimit (Nat.bits c.2.2.var)) ++ encClauses rest))
            sScan (c.1.pos :: S sScan))
          sM (true :: S sM))
        sW (true :: true :: true :: S sW)
    have hs1 : redTM.step (cfg (some (.base .readClause)) v S) =
        some (cfg (some (.drainDelim sInp (some sScan) .readClauseLit1)) (some c.1.pos, none) S1) := by
      rw [step_cfg]; congr 1
      dsimp only [mkProg, Turing.TM2.stepAux, cfg]
      rw [hinp, henc]
      simp only [List.cons_append, List.head?_cons, Option.isSome_some, cond_true, Option.getD_some,
        List.tail_cons]
      exact cfg_eq rfl rfl (fun k => by fin_cases k <;> simp [S1, upd_apply, fin15_eq, fin15_val, List.append_assoc])
    have hS1_inp : S1 sInp = delimit (Nat.bits c.1.var) ++
        ((c.2.1.pos :: delimit (Nat.bits c.2.1.var)) ++
         (c.2.2.pos :: delimit (Nat.bits c.2.2.var)) ++ encClauses rest) := by
      simp [S1, upd_apply, fin15_eq, fin15_val, List.append_assoc]
    rcases run_drainDelim_some sInp sScan (by decide) .readClauseLit1
        (Nat.bits c.1.var) _ S1 (some c.1.pos, none) hS1_inp with ⟨v1, hd1⟩
    set S2 := Function.update (Function.update S1 sInp
        ((c.2.1.pos :: delimit (Nat.bits c.2.1.var)) ++
         (c.2.2.pos :: delimit (Nat.bits c.2.2.var)) ++ encClauses rest))
      sScan ((delimit (Nat.bits c.1.var)).reverse ++ S1 sScan)
    -- Step 2: lit 1
    let S3 := Function.update
      (Function.update S2 sInp (delimit (Nat.bits c.2.1.var) ++
        ((c.2.2.pos :: delimit (Nat.bits c.2.2.var)) ++ encClauses rest)))
      sScan (c.2.1.pos :: S2 sScan)
    have hs2 : redTM.step (cfg (some (.base .readClauseLit1)) v1 S2) =
        some (cfg (some (.drainDelim sInp (some sScan) .readClauseLit2)) (some c.2.1.pos, none) S3) := by
      have hS2_inp : S2 sInp = c.2.1.pos :: (delimit (Nat.bits c.2.1.var) ++
          ((c.2.2.pos :: delimit (Nat.bits c.2.2.var)) ++ encClauses rest)) := by
        simp [S2, upd_apply, fin15_eq, fin15_val, List.append_assoc]
      rw [step_cfg]; congr 1
      dsimp only [mkProg, Turing.TM2.stepAux, cfg]
      rw [hS2_inp]
      simp only [List.head?_cons, Option.getD_some, List.tail_cons]
      exact cfg_eq rfl rfl (fun k => by fin_cases k <;> simp [S3, upd_apply, fin15_eq, fin15_val])
    rcases run_drainDelim_some sInp sScan (by decide) .readClauseLit2
        (Nat.bits c.2.1.var) ((c.2.2.pos :: delimit (Nat.bits c.2.2.var)) ++ encClauses rest)
        S3 (some c.2.1.pos, none) (by simp [S3, upd_apply, fin15_eq, fin15_val]) with ⟨v2, hd2⟩
    set S4 := Function.update (Function.update S3 sInp
        ((c.2.2.pos :: delimit (Nat.bits c.2.2.var)) ++ encClauses rest))
      sScan ((delimit (Nat.bits c.2.1.var)).reverse ++ S3 sScan)
    -- Step 3: lit 2
    let S5 := Function.update
      (Function.update S4 sInp (delimit (Nat.bits c.2.2.var) ++ encClauses rest))
      sScan (c.2.2.pos :: S4 sScan)
    have hs3 : redTM.step (cfg (some (.base .readClauseLit2)) v2 S4) =
        some (cfg (some (.drainDelim sInp (some sScan) .readClause)) (some c.2.2.pos, none) S5) := by
      rw [step_cfg]; congr 1
    rcases run_drainDelim_some sInp sScan (by decide) .readClause
        (Nat.bits c.2.2.var) (encClauses rest) S5 (some c.2.2.pos, none) (by simp [S5, upd_apply, fin15_eq, fin15_val]) with ⟨v3, hd3⟩
    set S6 := Function.update (Function.update S5 sInp (encClauses rest))
      sScan ((delimit (Nat.bits c.2.2.var)).reverse ++ S5 sScan)
    have hS6_inp : S6 sInp = encClauses rest := by simp [S6, upd_apply, fin15_eq, fin15_val]
    have hS6_scan : S6 sScan = (encClause c).reverse ++ S sScan := by
      simp [S6, S5, S4, S3, S2, S1, upd_apply, fin15_eq, fin15_val, encClause, encodeLiteral, encodeNat,
        List.reverse_append, List.reverse_cons, List.append_assoc]
    rcases ih S6 v3 hS6_inp with ⟨v', hrest⟩
    have hfin : Function.update
        (Function.update
          (Function.update
            (Function.update
              (Function.update S6 sInp [])
              sM (List.replicate rest.length true ++ S6 sM))
            sW (List.replicate (3 * rest.length + 1) true ++ S6 sW))
          sScan [])
        sAfter ((S6 sScan).reverse ++ encClauses rest ++ S6 sAfter) =
        Function.update
          (Function.update
            (Function.update
              (Function.update
                (Function.update S sInp [])
                sM (List.replicate (c :: rest).length true ++ S sM))
              sW (List.replicate (3 * (c :: rest).length + 1) true ++ S sW))
            sScan [])
          sAfter ((S sScan).reverse ++ encClauses (c :: rest) ++ S sAfter) := by
      have hS6_m : S6 sM = true :: S sM := by simp [S6, S5, S4, S3, S2, S1, upd_apply, fin15_eq, fin15_val]
      have hS6_w : S6 sW = true :: true :: true :: S sW := by simp [S6, S5, S4, S3, S2, S1, upd_apply, fin15_eq, fin15_val]
      have hS6_a : S6 sAfter = S sAfter := by simp [S6, S5, S4, S3, S2, S1, upd_apply, fin15_eq, fin15_val]
      funext k
      by_cases hka : k = sAfter
      · subst hka
        simp [upd_apply, fin15_eq, fin15_val, hS6_scan, hS6_a, List.reverse_reverse, List.reverse_append,
          encClauses, List.flatMap_cons, List.append_assoc]
      · by_cases hkw : k = sW
        · subst hkw
          simp [upd_apply, fin15_eq, fin15_val, hS6_w, List.length_cons]
          have : true :: true :: true :: S sW = List.replicate 3 true ++ S sW := rfl
          have hlen : (3 * rest.length + 1) + 3 = 3 * (rest.length + 1) + 1 := by omega
          rw [this, ← List.append_assoc, ← List.replicate_add, hlen]
        · by_cases hkm : k = sM
          · subst hkm
            simp [upd_apply, fin15_eq, fin15_val, hS6_m, List.length_cons]
            have : true :: S sM = List.replicate 1 true ++ S sM := rfl
            rw [this, ← List.append_assoc, ← List.replicate_add]
          · fin_cases k <;> simp [S6, S5, S4, S3, S2, S1, upd_apply, fin15_eq, fin15_val] at hka hkw hkm ⊢
    rw [hfin] at hrest
    have hdel_len : ∀ bs : List Bool, (delimit bs).length = 2 * bs.length + 1 := by
      intro bs; induction bs with
      | nil => rfl
      | cons _ _ ih' => simp [delimit, ih']; omega
    have hcl_len : (encClause c).length =
        (2 * (Nat.bits c.1.var).length + 2) +
        (2 * (Nat.bits c.2.1.var).length + 2) +
        (2 * (Nat.bits c.2.2.var).length + 2) := by
      simp [encClause, encodeLiteral, encodeNat, hdel_len]; omega
    have htot : ReachesIn (cfg (some (.base .readClause)) v S) _ _ :=
      ((((((ReachesIn.step hs1).trans hd1).trans (ReachesIn.step hs2)).trans hd2).trans
        (ReachesIn.step hs3)).trans hd3).trans hrest
    refine ⟨v', htot.mono ?_⟩
    rw [hS6_scan, List.length_append, List.length_reverse]
    have henc_len : (encClauses (c :: rest)).length = (encClause c).length + (encClauses rest).length := by
      simp [encClauses]
    rw [henc_len, List.length_cons]
    omega

lemma run_hdrEmitW_loop (stage : Fin 3) (w : ℕ) :
    ∀ (S : Stk) (v : Reg), S sW = List.replicate w true →
      let mult := if stage = 2 then 1 else 3
      ReachesIn (cfg (some (.base (.hdrEmitW stage))) v S)
        (cfg (some (.pour sWScratch sW (.hdrLoop stage))) (none, none)
          (Function.update
            (Function.update
              (Function.update S sW [])
              sWScratch (List.replicate w true ++ S sWScratch))
            sOutRev (List.replicate (w * mult) true ++ S sOutRev)))
        (w + 1) := by
  induction w with
  | zero =>
    intro S v hW
    have hs : redTM.step (cfg (some (.base (.hdrEmitW stage))) v S) =
        some (cfg (some (.pour sWScratch sW (.hdrLoop stage))) (none, none) S) := by
      rw [step_cfg]; congr 1
      dsimp only [mkProg, Turing.TM2.stepAux, cfg]
      rw [hW]; simp only [List.replicate_zero, List.head?_nil, Option.isSome_none, cond_false,
        List.tail_nil]
      exact cfg_eq rfl rfl (fun k => by fin_cases k <;> simp [upd_apply, fin15_eq, fin15_val, hW])
    have heq : Function.update
        (Function.update
          (Function.update S sW [])
          sWScratch (List.replicate 0 true ++ S sWScratch))
        sOutRev (List.replicate (0 * (if stage = 2 then 1 else 3)) true ++ S sOutRev) = S := by
      funext k; fin_cases k <;> simp [upd_apply, fin15_eq, fin15_val, hW]
    dsimp only; rw [heq]; exact ReachesIn.step hs
  | succ w ih =>
    intro S v hW
    let mult := if stage = 2 then 1 else 3
    let S1 : Stk := Function.update
      (Function.update
        (Function.update S sW (List.replicate w true))
        sWScratch (true :: S sWScratch))
      sOutRev (List.replicate mult true ++ S sOutRev)
    have hs : redTM.step (cfg (some (.base (.hdrEmitW stage))) v S) =
        some (cfg (some (.base (.hdrEmitW stage))) (some true, none) S1) := by
      rw [step_cfg]; congr 1
      dsimp only [mkProg, Turing.TM2.stepAux, cfg]
      rw [hW]
      simp only [List.replicate_succ, List.head?_cons, Option.isSome_some, cond_true, List.tail_cons]
      by_cases hst : stage = 2
      · simp only [hst, ↓reduceIte, Turing.TM2.stepAux]
        exact cfg_eq rfl rfl (fun k => by fin_cases k <;> simp [S1, mult, hst, upd_apply, fin15_eq, fin15_val])
      · simp only [hst, ↓reduceIte, Turing.TM2.stepAux]
        exact cfg_eq rfl rfl (fun k => by fin_cases k <;> simp [S1, mult, hst, upd_apply, fin15_eq, fin15_val])
    have hnext := ih S1 (some true, none) (by simp [S1, upd_apply, fin15_eq, fin15_val])
    have hfin : Function.update
        (Function.update
          (Function.update S1 sW [])
          sWScratch (List.replicate w true ++ S1 sWScratch))
        sOutRev (List.replicate (w * mult) true ++ S1 sOutRev) =
        Function.update
          (Function.update
            (Function.update S sW [])
            sWScratch (List.replicate (w + 1) true ++ S sWScratch))
          sOutRev (List.replicate ((w + 1) * mult) true ++ S sOutRev) := by
      funext k
      by_cases hko : k = sOutRev
      · subst hko
        simp [upd_apply, fin15_eq, fin15_val, S1]
        rw [← List.append_assoc, ← List.replicate_add]
        congr 2; ring
      · by_cases hkws : k = sWScratch
        · subst hkws
          simp [upd_apply, fin15_eq, fin15_val, S1]
          have : true :: S sWScratch = List.replicate 1 true ++ S sWScratch := rfl
          rw [this, ← List.append_assoc, ← List.replicate_add]
        · fin_cases k <;> simp [S1, upd_apply, fin15_eq, fin15_val] at hko hkws ⊢
    dsimp only at hnext ⊢
    rw [hfin] at hnext
    exact (ReachesIn.step hs).trans hnext |>.mono (by omega)

lemma run_hdrLoop (stage : Fin 3) (w m : ℕ) :
    ∀ (S : Stk) (v : Reg),
      S sM = List.replicate m true →
      S sW = List.replicate w true →
      S sWScratch = [] →
      S sScan = [] →
      ReachesIn (cfg (some (.base (.hdrLoop stage))) v S)
        (cfg (some (.base (.hdrNext stage))) (none, none)
          (Function.update S sOutRev
            ((unary (m * (w * (if stage = 2 then 1 else 3)))).reverse ++ S sOutRev)))
        (m * (2 * w + 3) + m + 2) := by
  let mult := if stage = 2 then 1 else 3
  have hgen : ∀ (k : ℕ) (S : Stk) (v : Reg) (acc : ℕ),
      S sM = List.replicate k true →
      S sW = List.replicate w true →
      S sWScratch = [] →
      S sScan = List.replicate acc true →
      ReachesIn (cfg (some (.base (.hdrLoop stage))) v S)
        (cfg (some (.base (.hdrNext stage))) (none, none)
          (Function.update
            (Function.update
              (Function.update S sM (List.replicate (acc + k) true))
              sScan [])
            sOutRev ((unary (k * (w * mult))).reverse ++ S sOutRev)))
        (k * (2 * w + 3) + (acc + k) + 2) := by
    intro k
    induction k with
    | zero =>
      intro S v acc hM hW hWS hSc
      let S1 := Function.update S sOutRev (false :: S sOutRev)
      have hs1 : redTM.step (cfg (some (.base (.hdrLoop stage))) v S) =
          some (cfg (some (.pour sScan sM (.hdrNext stage))) (none, none) S1) := by
        rw [step_cfg]; congr 1
        dsimp only [mkProg, Turing.TM2.stepAux, cfg]
        rw [hM]; simp only [List.replicate_zero, List.head?_nil, Option.isSome_none, cond_false,
          List.tail_nil]
        exact cfg_eq rfl rfl (fun k => by fin_cases k <;> simp [S1, upd_apply, fin15_eq, fin15_val, hM])
      have hp := run_pour sScan sM (by decide) (.hdrNext stage) (List.replicate acc true)
        S1 (none, none) (by simp [S1, upd_apply, fin15_eq, fin15_val, hSc])
      have hfin : Function.update (Function.update S1 sScan []) sM
            ((List.replicate acc true).reverse ++ S1 sM) =
          Function.update
            (Function.update
              (Function.update S sM (List.replicate (acc + 0) true))
              sScan [])
            sOutRev ((unary (0 * (w * mult))).reverse ++ S sOutRev) := by
        funext k; fin_cases k <;> simp [S1, upd_apply, fin15_eq, fin15_val, hM, unary]
      rw [hfin] at hp
      exact (ReachesIn.step hs1).trans hp |>.mono (by simp; omega)
    | succ k ih =>
      intro S v acc hM hW hWS hSc
      let S1 := Function.update (Function.update S sM (List.replicate k true))
        sScan (true :: S sScan)
      have hs1 : redTM.step (cfg (some (.base (.hdrLoop stage))) v S) =
          some (cfg (some (.base (.hdrEmitW stage))) (some true, none) S1) := by
        rw [step_cfg]; congr 1
        dsimp only [mkProg, Turing.TM2.stepAux, cfg]
        rw [hM]; simp only [List.replicate_succ, List.head?_cons, Option.isSome_some, cond_true,
          List.tail_cons]
        exact cfg_eq rfl rfl (fun x => by fin_cases x <;> simp [S1, upd_apply, fin15_eq, fin15_val])
      have he := run_hdrEmitW_loop stage w S1 (some true, none) (by simp [S1, upd_apply, fin15_eq, fin15_val, hW])
      set S2 := Function.update
        (Function.update
          (Function.update S1 sW [])
          sWScratch (List.replicate w true ++ S1 sWScratch))
        sOutRev (List.replicate (w * mult) true ++ S1 sOutRev)
      have hp := run_pour sWScratch sW (by decide) (.hdrLoop stage) (List.replicate w true)
        S2 (none, none) (by simp [S2, S1, upd_apply, fin15_eq, fin15_val, hWS])
      set S3 := Function.update (Function.update S2 sWScratch []) sW
        ((List.replicate w true).reverse ++ S2 sW)
      have hS3_M : S3 sM = List.replicate k true := by simp [S3, S2, S1, upd_apply, fin15_eq, fin15_val]
      have hS3_W : S3 sW = List.replicate w true := by simp [S3, S2, S1, upd_apply, fin15_eq, fin15_val]
      have hS3_WS : S3 sWScratch = [] := by simp [S3, upd_apply, fin15_eq, fin15_val]
      have hS3_Sc : S3 sScan = List.replicate (acc + 1) true := by
        simp [S3, S2, S1, upd_apply, fin15_eq, fin15_val, hSc, List.replicate_succ]
      have hrest := ih S3 (none, none) (acc + 1) hS3_M hS3_W hS3_WS hS3_Sc
      have hfin : Function.update
          (Function.update
            (Function.update S3 sM (List.replicate (acc + 1 + k) true))
            sScan [])
          sOutRev ((unary (k * (w * mult))).reverse ++ S3 sOutRev) =
          Function.update
            (Function.update
              (Function.update S sM (List.replicate (acc + (k + 1)) true))
              sScan [])
            sOutRev ((unary ((k + 1) * (w * mult))).reverse ++ S sOutRev) := by
        funext x
        by_cases hxo : x = sOutRev
        · subst hxo
          simp [upd_apply, fin15_eq, fin15_val, S3, S2, S1, unary, List.reverse_append, List.reverse_singleton,
            List.reverse_replicate, List.singleton_append, List.cons_append, ← List.append_assoc,
            ← List.replicate_add]
          congr 2; ring
        · by_cases hxm : x = sM
          · subst hxm
            simp [upd_apply, fin15_eq, fin15_val]
            omega
          · fin_cases x <;> simp [S3, S2, S1, upd_apply, fin15_eq, fin15_val, hW, hWS] at hxo hxm ⊢
      rw [hfin] at hrest
      exact (((ReachesIn.step hs1).trans he).trans hp).trans hrest |>.mono (by
        simp only [List.length_replicate]
        have : (k + 1) * (2 * w + 3) = k * (2 * w + 3) + (2 * w + 3) := by ring
        omega)
  intro S v hM hW hWS hSc
  have h := hgen m S v 0 hM hW hWS (by simpa using hSc)
  have heq : Function.update
      (Function.update
        (Function.update S sM (List.replicate (0 + m) true))
        sScan [])
      sOutRev ((unary (m * (w * mult))).reverse ++ S sOutRev) =
      Function.update S sOutRev ((unary (m * (w * mult))).reverse ++ S sOutRev) := by
    funext k; fin_cases k <;> simp [upd_apply, fin15_eq, fin15_val, hM, hSc]
  rw [heq] at h
  exact h.mono (by omega)

lemma run_copyWtoB (w : ℕ) (S : Stk) (v : Reg)
    (hW : S sW = List.replicate w true) (hWS : S sWScratch = []) (hB : S sB = []) :
    ReachesIn (cfg (some (.base .copyWtoB)) v S)
      (cfg (some (.base .clauseLoop)) (none, none)
        (Function.update S sB (List.replicate w true)))
      (2 * w + 2) := by
  have hloop : ∀ (k : ℕ) (S : Stk) (v : Reg), S sW = List.replicate k true →
      ReachesIn (cfg (some (.base .copyWtoB)) v S)
        (cfg (some (.pour sWScratch sW .clauseLoop)) (none, none)
          (Function.update
            (Function.update
              (Function.update S sW [])
              sWScratch (List.replicate k true ++ S sWScratch))
            sB (List.replicate k true ++ S sB)))
        (k + 1) := by
    intro k
    induction k with
    | zero =>
      intro S v hWk
      have hs : redTM.step (cfg (some (.base .copyWtoB)) v S) =
          some (cfg (some (.pour sWScratch sW .clauseLoop)) (none, none) S) := by
        rw [step_cfg]; congr 1
        dsimp only [mkProg, Turing.TM2.stepAux, cfg]
        rw [hWk]; simp only [List.replicate_zero, List.head?_nil, Option.isSome_none, cond_false,
          List.tail_nil]
        exact cfg_eq rfl rfl (fun k => by fin_cases k <;> simp [upd_apply, fin15_eq, fin15_val, hWk])
      have heq : Function.update
          (Function.update
            (Function.update S sW [])
            sWScratch (List.replicate 0 true ++ S sWScratch))
          sB (List.replicate 0 true ++ S sB) = S := by
        funext k; fin_cases k <;> simp [upd_apply, fin15_eq, fin15_val, hWk]
      rw [heq]; exact (ReachesIn.step hs).mono (by simp)
    | succ k ih =>
      intro S v hWk
      let S1 := Function.update
        (Function.update
          (Function.update S sW (List.replicate k true))
          sWScratch (true :: S sWScratch))
        sB (true :: S sB)
      have hs : redTM.step (cfg (some (.base .copyWtoB)) v S) =
          some (cfg (some (.base .copyWtoB)) (some true, none) S1) := by
        rw [step_cfg]; congr 1
        dsimp only [mkProg, Turing.TM2.stepAux, cfg]
        rw [hWk]; simp only [List.replicate_succ, List.head?_cons, Option.isSome_some, cond_true,
          List.tail_cons]
        exact cfg_eq rfl rfl (fun x => by fin_cases x <;> simp [S1, upd_apply, fin15_eq, fin15_val])
      have hnext := ih S1 (some true, none) (by simp [S1, upd_apply, fin15_eq, fin15_val])
      have hfin : Function.update
          (Function.update
            (Function.update S1 sW [])
            sWScratch (List.replicate k true ++ S1 sWScratch))
          sB (List.replicate k true ++ S1 sB) =
          Function.update
            (Function.update
              (Function.update S sW [])
              sWScratch (List.replicate (k + 1) true ++ S sWScratch))
            sB (List.replicate (k + 1) true ++ S sB) := by
        funext x
        by_cases hxb : x = sB
        · subst hxb
          simp [upd_apply, fin15_eq, fin15_val, S1]
          have : true :: S sB = List.replicate 1 true ++ S sB := rfl
          rw [this, ← List.append_assoc, ← List.replicate_add]
        · by_cases hxws : x = sWScratch
          · subst hxws
            simp [upd_apply, fin15_eq, fin15_val, S1]
            have : true :: S sWScratch = List.replicate 1 true ++ S sWScratch := rfl
            rw [this, ← List.append_assoc, ← List.replicate_add]
          · fin_cases x <;> simp [S1, upd_apply, fin15_eq, fin15_val] at hxb hxws ⊢
      rw [hfin] at hnext
      exact (ReachesIn.step hs).trans hnext |>.mono (by omega)
  have h1 := hloop w S v hW
  set S1 := Function.update
    (Function.update
      (Function.update S sW [])
      sWScratch (List.replicate w true ++ S sWScratch))
    sB (List.replicate w true ++ S sB)
  have h2 := run_pour sWScratch sW (by decide) .clauseLoop (List.replicate w true)
    S1 (none, none) (by simp [S1, upd_apply, fin15_eq, fin15_val, hWS])
  have hfin : Function.update (Function.update S1 sWScratch []) sW
        ((List.replicate w true).reverse ++ S1 sW) =
      Function.update S sB (List.replicate w true) := by
    funext k; fin_cases k <;> simp [S1, upd_apply, fin15_eq, fin15_val, hW, hWS, hB]
  rw [hfin] at h2
  exact h1.trans h2 |>.mono (by simp; omega)

/-!  Section 6: Literal comparison and inner scan loops -/

lemma run_cmpTag (side : Bool) (p₁ : Fin 3) (bsU : List Bool) :
    let src := if side then sAfter else sScan
    let dst := if side then sScan else sBefore
    ∀ (bsV rest : List Bool) (S : Stk) (v : Reg) (uFull : List Bool),
      S sULit = delimit bsU →
      S src = delimit bsV ++ rest →
      (S sUSave).reverse ++ S sULit = uFull →
      ∃ v', ReachesIn (cfg (some (.base (.cmpTag side p₁))) v S)
        (cfg (some (.base (.cmpEmit side p₁ (decide (bsU = bsV))))) v'
          (Function.update
            (Function.update
              (Function.update
                (Function.update S src rest)
                dst ((delimit bsV).reverse ++ S dst))
              sULit uFull)
            sUSave []))
        (bsU.length + bsV.length + uFull.length + 5) := by
  intro src dst
  have hsd : src ≠ dst := by cases side <;> decide
  have hsu : src ≠ sULit := by cases side <;> decide
  have hss : src ≠ sUSave := by cases side <;> decide
  have hdu : dst ≠ sULit := by cases side <;> decide
  have hds : dst ≠ sUSave := by cases side <;> decide
  have hus : sULit ≠ sUSave := by decide
  induction bsU with
  | nil =>
    intro bsV rest S v uFull hU hV hfull
    cases bsV with
    | nil =>
      let S1 := Function.update
        (Function.update
          (Function.update
            (Function.update S sULit [])
            sUSave (false :: S sUSave))
          src rest)
        dst (false :: S dst)
      have hs1 : redTM.step (cfg (some (.base (.cmpTag side p₁))) v S) =
          some (cfg (some (.pour sUSave sULit (.cmpEmit side p₁ true))) (some false, some false) S1) := by
        cases side
        · simp only [src, dst, Bool.false_eq_true, ↓reduceIte] at hV S1 ⊢
          rw [step_cfg]; congr 1
          dsimp only [mkProg, Turing.TM2.stepAux, cfg, redTM]
          simp only [Bool.false_eq_true, ↓reduceIte]
          have ha : sScan ≠ sUSave := by decide
          have hb : sScan ≠ sULit := by decide
          rw [hU]; simp only [delimit, List.head?_cons, List.tail_cons, Option.getD_some,
            upd_sym, ha, hb, ↓reduceIte]
          rw [hV]; simp only [delimit, List.singleton_append, List.head?_cons, List.tail_cons,
            Option.getD_some, show (some false == some true) = false from rfl, cond_false]
          exact cfg_eq rfl rfl (fun k => by fin_cases k <;> simp [S1, src, dst, upd_apply, fin15_eq, fin15_val])
        · simp only [src, dst, ↓reduceIte] at hV S1 ⊢
          rw [step_cfg]; congr 1
          dsimp only [mkProg, Turing.TM2.stepAux, cfg, redTM]
          simp only [↓reduceIte]
          have ha : sAfter ≠ sUSave := by decide
          have hb : sAfter ≠ sULit := by decide
          rw [hU]; simp only [delimit, List.head?_cons, List.tail_cons, Option.getD_some,
            upd_sym, ha, hb, ↓reduceIte]
          rw [hV]; simp only [delimit, List.singleton_append, List.head?_cons, List.tail_cons,
            Option.getD_some, show (some false == some true) = false from rfl, cond_false]
          exact cfg_eq rfl rfl (fun k => by fin_cases k <;> simp [S1, src, dst, upd_apply, fin15_eq, fin15_val])
      have hp := run_pour sUSave sULit hus.symm (.cmpEmit side p₁ true)
        (false :: S sUSave) S1 (some false, some false) (by cases side <;> simp [S1, src, dst, upd_apply, fin15_eq, fin15_val])
      have hlen_us : (false :: S sUSave).length = uFull.length := by
        have := congrArg List.length hfull
        simp [hU, delimit] at this ⊢; omega
      have hfin : Function.update (Function.update S1 sUSave []) sULit
            ((false :: S sUSave).reverse ++ S1 sULit) =
          Function.update
            (Function.update
              (Function.update
                (Function.update S src rest)
                dst ((delimit []).reverse ++ S dst))
              sULit uFull)
            sUSave [] := by
        have hu' : (false :: S sUSave).reverse = uFull := by
          rw [← hfull, hU]; simp [delimit]
        have hS1_u : S1 sULit = [] := by simp [S1, upd_sym, hsu.symm, hdu.symm, hus]
        rw [hS1_u, List.append_nil, hu']
        funext k; cases side <;> fin_cases k <;> simp [S1, src, dst, delimit, upd_apply, fin15_eq, fin15_val]
      rw [hfin] at hp
      exact ⟨(none, none), (ReachesIn.step hs1).trans hp |>.mono (by simp only [List.length_cons] at hlen_us ⊢; omega)⟩
    | cons bv bsV' =>
      let S1 := Function.update
        (Function.update
          (Function.update
            (Function.update S sULit [])
            sUSave (false :: S sUSave))
          src (delimit bsV' ++ rest))
        dst (bv :: true :: S dst)
      have hs1 : redTM.step (cfg (some (.base (.cmpTag side p₁))) v S) =
          some (cfg (some (.drainDelim src (some dst) (.cmpRestore side p₁ false))) (none, some bv) S1) := by
        cases side
        · simp only [src, dst, Bool.false_eq_true, ↓reduceIte] at hV S1 ⊢
          rw [step_cfg]; congr 1
          dsimp only [mkProg, Turing.TM2.stepAux, cfg, redTM]
          simp only [Bool.false_eq_true, ↓reduceIte]
          have ha : sScan ≠ sUSave := by decide
          have hb : sScan ≠ sULit := by decide
          have hc : sScan ≠ sBefore := by decide
          rw [hU]; simp only [delimit, List.head?_cons, List.tail_cons, Option.getD_some,
            upd_sym, ha, hb, ↓reduceIte]
          rw [hV]; simp only [delimit, List.cons_append, List.head?_cons, List.tail_cons,
            Option.getD_some, show (some false == some true) = false from rfl, beq_self_eq_true,
            cond_false, cond_true, upd_sym, hc, ↓reduceIte]
          refine cfg_eq rfl rfl (fun k => ?_)
          by_cases h1 : k = sBefore
          · subst h1; simp [S1, src, dst, upd_apply, fin15_eq, fin15_val]
          · by_cases h2 : k = sScan
            · subst h2; simp [S1, src, dst, upd_apply, fin15_eq, fin15_val]
            · by_cases h3 : k = sUSave
              · subst h3; simp [S1, src, dst, upd_apply, fin15_eq, fin15_val]
              · by_cases h4 : k = sULit
                · subst h4; simp [S1, src, dst, upd_apply, fin15_eq, fin15_val]
                · simp [S1, src, dst, upd_sym, h1, h2, h3, h4]
        · simp only [src, dst, ↓reduceIte] at hV S1 ⊢
          rw [step_cfg]; congr 1
          dsimp only [mkProg, Turing.TM2.stepAux, cfg, redTM]
          simp only [↓reduceIte]
          have ha : sAfter ≠ sUSave := by decide
          have hb : sAfter ≠ sULit := by decide
          have hc : sAfter ≠ sScan := by decide
          rw [hU]; simp only [delimit, List.head?_cons, List.tail_cons, Option.getD_some,
            upd_sym, ha, hb, ↓reduceIte]
          rw [hV]; simp only [delimit, List.cons_append, List.head?_cons, List.tail_cons,
            Option.getD_some, show (some false == some true) = false from rfl, beq_self_eq_true,
            cond_false, cond_true, upd_sym, hc, ↓reduceIte]
          refine cfg_eq rfl rfl (fun k => ?_)
          by_cases h1 : k = sScan
          · subst h1; simp [S1, src, dst, upd_apply, fin15_eq, fin15_val]
          · by_cases h2 : k = sAfter
            · subst h2; simp [S1, src, dst, upd_apply, fin15_eq, fin15_val]
            · by_cases h3 : k = sUSave
              · subst h3; simp [S1, src, dst, upd_apply, fin15_eq, fin15_val]
              · by_cases h4 : k = sULit
                · subst h4; simp [S1, src, dst, upd_apply, fin15_eq, fin15_val]
                · simp [S1, src, dst, upd_sym, h1, h2, h3, h4]
      rcases run_drainDelim_some src dst hsd (.cmpRestore side p₁ false) bsV' rest
          S1 (none, some bv) (by simp [S1, upd_sym, hsd]) with ⟨v1, hd⟩
      set S2 := Function.update (Function.update S1 src rest) dst ((delimit bsV').reverse ++ S1 dst)
      have hs2 : redTM.step (cfg (some (.base (.cmpRestore side p₁ false))) v1 S2) =
          some (cfg (some (.pour sUSave sULit (.cmpEmit side p₁ false))) v1 S2) := by
        rw [step_cfg]; rfl
      have hp := run_pour sUSave sULit hus.symm (.cmpEmit side p₁ false)
        (false :: S sUSave) S2 v1 (by cases side <;> simp [S2, S1, src, dst, upd_apply, fin15_eq, fin15_val])
      have hlen_us : (false :: S sUSave).length = uFull.length := by
        have := congrArg List.length hfull
        simp [hU, delimit] at this ⊢; omega
      have hfin : Function.update (Function.update S2 sUSave []) sULit
            ((false :: S sUSave).reverse ++ S2 sULit) =
          Function.update
            (Function.update
              (Function.update
                (Function.update S src rest)
                dst ((delimit (bv :: bsV')).reverse ++ S dst))
              sULit uFull)
            sUSave [] := by
        have hu' : (false :: S sUSave).reverse = uFull := by
          rw [← hfull, hU]; simp [delimit]
        have hS2_u : S2 sULit = [] := by simp [S2, S1, upd_sym, hsu.symm, hdu.symm, hus]
        rw [hS2_u, List.append_nil, hu']
        funext k
        by_cases h1 : k = sUSave
        · subst h1; simp [upd_apply, fin15_eq, fin15_val]
        · by_cases h2 : k = sULit
          · subst h2; simp [upd_apply, fin15_eq, fin15_val]
          · by_cases h3 : k = dst
            · subst h3; cases side <;>
                simp [S2, S1, src, dst, delimit, upd_apply, fin15_eq, fin15_val,
                  List.reverse_cons, List.append_assoc]
            · by_cases h4 : k = src
              · subst h4; cases side <;> simp [S2, S1, src, dst, upd_apply, fin15_eq, fin15_val]
              · simp [S2, S1, upd_sym, h1, h2, h3, h4]
      rw [hfin] at hp
      exact ⟨(none, none), (((ReachesIn.step hs1).trans hd).trans (ReachesIn.step hs2)).trans hp
        |>.mono (by simp [hlen_us]; omega)⟩
  | cons bu bsU' ih =>
    intro bsV rest S v uFull hU hV hfull
    cases bsV with
    | nil =>
      let S1 := Function.update
        (Function.update
          (Function.update
            (Function.update S sULit (bu :: delimit bsU'))
            sUSave (true :: S sUSave))
          src rest)
        dst (false :: S dst)
      have hs1 : redTM.step (cfg (some (.base (.cmpTag side p₁))) v S) =
          some (cfg (some (.pour sUSave sULit (.cmpEmit side p₁ false))) (some true, some false) S1) := by
        cases side
        · simp only [src, dst, Bool.false_eq_true, ↓reduceIte] at hV S1 ⊢
          rw [step_cfg]; congr 1
          dsimp only [mkProg, Turing.TM2.stepAux, cfg, redTM]
          simp only [Bool.false_eq_true, ↓reduceIte]
          have ha : sScan ≠ sUSave := by decide
          have hb : sScan ≠ sULit := by decide
          rw [hU]; simp only [delimit, List.head?_cons, List.tail_cons, Option.getD_some,
            upd_sym, ha, hb, ↓reduceIte]
          rw [hV]; simp only [delimit, List.singleton_append, List.head?_cons, List.tail_cons,
            Option.getD_some, beq_self_eq_true, show (some false == some true) = false from rfl,
            cond_true, cond_false]
          refine cfg_eq rfl rfl (fun k => ?_)
          by_cases h1 : k = sBefore
          · subst h1; simp [S1, src, dst, upd_apply, fin15_eq, fin15_val]
          · by_cases h2 : k = sScan
            · subst h2; simp [S1, src, dst, upd_apply, fin15_eq, fin15_val]
            · by_cases h3 : k = sUSave
              · subst h3; simp [S1, src, dst, upd_apply, fin15_eq, fin15_val]
              · by_cases h4 : k = sULit
                · subst h4; simp [S1, src, dst, upd_apply, fin15_eq, fin15_val]
                · simp [S1, src, dst, upd_sym, h1, h2, h3, h4]
        · simp only [src, dst, ↓reduceIte] at hV S1 ⊢
          rw [step_cfg]; congr 1
          dsimp only [mkProg, Turing.TM2.stepAux, cfg, redTM]
          simp only [↓reduceIte]
          have ha : sAfter ≠ sUSave := by decide
          have hb : sAfter ≠ sULit := by decide
          rw [hU]; simp only [delimit, List.head?_cons, List.tail_cons, Option.getD_some,
            upd_sym, ha, hb, ↓reduceIte]
          rw [hV]; simp only [delimit, List.singleton_append, List.head?_cons, List.tail_cons,
            Option.getD_some, beq_self_eq_true, show (some false == some true) = false from rfl,
            cond_true, cond_false]
          refine cfg_eq rfl rfl (fun k => ?_)
          by_cases h1 : k = sScan
          · subst h1; simp [S1, src, dst, upd_apply, fin15_eq, fin15_val]
          · by_cases h2 : k = sAfter
            · subst h2; simp [S1, src, dst, upd_apply, fin15_eq, fin15_val]
            · by_cases h3 : k = sUSave
              · subst h3; simp [S1, src, dst, upd_apply, fin15_eq, fin15_val]
              · by_cases h4 : k = sULit
                · subst h4; simp [S1, src, dst, upd_apply, fin15_eq, fin15_val]
                · simp [S1, src, dst, upd_sym, h1, h2, h3, h4]
      have hp := run_pour sUSave sULit hus.symm (.cmpEmit side p₁ false)
        (true :: S sUSave) S1 (some true, some false) (by cases side <;> simp [S1, src, dst, upd_apply, fin15_eq, fin15_val])
      have hlen_us : (true :: S sUSave).length ≤ uFull.length := by
        have := congrArg List.length hfull
        simp [hU, delimit] at this ⊢; omega
      have hfin : Function.update (Function.update S1 sUSave []) sULit
            ((true :: S sUSave).reverse ++ S1 sULit) =
          Function.update
            (Function.update
              (Function.update
                (Function.update S src rest)
                dst ((delimit []).reverse ++ S dst))
              sULit uFull)
            sUSave [] := by
        have hS1_u : S1 sULit = bu :: delimit bsU' := by simp [S1, upd_sym, hsu.symm, hdu.symm, hus]
        have hu' : (true :: S sUSave).reverse ++ (bu :: delimit bsU') = uFull := by
          rw [← hfull, hU]; simp [delimit, List.reverse_cons, List.append_assoc]
        rw [hS1_u, hu']
        funext k
        by_cases h1 : k = sUSave
        · subst h1; simp [upd_apply, fin15_eq, fin15_val]
        · by_cases h2 : k = sULit
          · subst h2; simp [upd_apply, fin15_eq, fin15_val]
          · by_cases h3 : k = dst
            · subst h3; cases side <;> simp [S1, src, dst, delimit, upd_apply, fin15_eq, fin15_val]
            · by_cases h4 : k = src
              · subst h4; cases side <;> simp [S1, src, dst, upd_apply, fin15_eq, fin15_val]
              · simp [S1, upd_sym, h1, h2, h3, h4]
      rw [hfin] at hp
      exact ⟨(none, none), (ReachesIn.step hs1).trans hp |>.mono (by simp only [List.length_cons] at hlen_us ⊢; omega)⟩
    | cons bv bsV' =>
      let S1 := Function.update
        (Function.update
          (Function.update
            (Function.update S sULit (delimit bsU'))
            sUSave (bu :: true :: S sUSave))
          src (delimit bsV' ++ rest))
        dst (bv :: true :: S dst)
      by_cases hbb : bu = bv
      · subst hbb
        have hs1 : redTM.step (cfg (some (.base (.cmpTag side p₁))) v S) =
            some (cfg (some (.base (.cmpTag side p₁))) (some bu, some bu) S1) := by
          cases side
          · simp only [src, dst, Bool.false_eq_true, ↓reduceIte] at hV S1 ⊢
            rw [step_cfg]; congr 1
            dsimp only [mkProg, Turing.TM2.stepAux, cfg, redTM]
            simp only [Bool.false_eq_true, ↓reduceIte]
            have ha : sScan ≠ sUSave := by decide
            have hb : sScan ≠ sULit := by decide
            have hc : sULit ≠ sBefore := by decide
            have hd : sULit ≠ sScan := by decide
            have he : sULit ≠ sUSave := by decide
            have hf : sScan ≠ sBefore := by decide
            rw [hU]; simp only [delimit, List.head?_cons, List.tail_cons, Option.getD_some,
              upd_sym, ha, hb, ↓reduceIte]
            rw [hV]; simp only [delimit, List.cons_append, List.head?_cons, List.tail_cons,
              Option.getD_some, beq_self_eq_true, cond_true, upd_sym, hc, hd, he, hf, ha, hb, ↓reduceIte]
            refine cfg_eq rfl rfl (fun k => ?_)
            by_cases h1 : k = sBefore
            · subst h1; simp [S1, src, dst, upd_apply, fin15_eq, fin15_val]
            · by_cases h2 : k = sScan
              · subst h2; simp [S1, src, dst, upd_apply, fin15_eq, fin15_val]
              · by_cases h3 : k = sUSave
                · subst h3; simp [S1, src, dst, upd_apply, fin15_eq, fin15_val]
                · by_cases h4 : k = sULit
                  · subst h4; simp [S1, src, dst, upd_apply, fin15_eq, fin15_val]
                  · simp [S1, src, dst, upd_sym, h1, h2, h3, h4]
          · simp only [src, dst, ↓reduceIte] at hV S1 ⊢
            rw [step_cfg]; congr 1
            dsimp only [mkProg, Turing.TM2.stepAux, cfg, redTM]
            simp only [↓reduceIte]
            have ha : sAfter ≠ sUSave := by decide
            have hb : sAfter ≠ sULit := by decide
            have hc : sULit ≠ sScan := by decide
            have hd : sULit ≠ sAfter := by decide
            have he : sULit ≠ sUSave := by decide
            have hf : sAfter ≠ sScan := by decide
            rw [hU]; simp only [delimit, List.head?_cons, List.tail_cons, Option.getD_some,
              upd_sym, ha, hb, ↓reduceIte]
            rw [hV]; simp only [delimit, List.cons_append, List.head?_cons, List.tail_cons,
              Option.getD_some, beq_self_eq_true, cond_true, upd_sym, hc, hd, he, hf, ha, hb, ↓reduceIte]
            refine cfg_eq rfl rfl (fun k => ?_)
            by_cases h1 : k = sScan
            · subst h1; simp [S1, src, dst, upd_apply, fin15_eq, fin15_val]
            · by_cases h2 : k = sAfter
              · subst h2; simp [S1, src, dst, upd_apply, fin15_eq, fin15_val]
              · by_cases h3 : k = sUSave
                · subst h3; simp [S1, src, dst, upd_apply, fin15_eq, fin15_val]
                · by_cases h4 : k = sULit
                  · subst h4; simp [S1, src, dst, upd_apply, fin15_eq, fin15_val]
                  · simp [S1, src, dst, upd_sym, h1, h2, h3, h4]
        have hS1_full : (S1 sUSave).reverse ++ S1 sULit = uFull := by
          have h1 : S1 sUSave = bu :: true :: S sUSave := by simp [S1, upd_sym, hss.symm, hds.symm]
          have h2 : S1 sULit = delimit bsU' := by simp [S1, upd_sym, hsu.symm, hdu.symm, hus]
          rw [h1, h2, ← hfull, hU]
          simp [delimit, List.reverse_cons, List.append_assoc]
        rcases ih bsV' rest S1 (some bu, some bu) uFull
            (by simp [S1, upd_sym, hsu.symm, hdu.symm, hus]) (by simp [S1, upd_sym, hsd]) hS1_full with ⟨v', hrec⟩
        have hfin : Function.update
            (Function.update
              (Function.update
                (Function.update S1 src rest)
                dst ((delimit bsV').reverse ++ S1 dst))
              sULit uFull)
            sUSave [] =
            Function.update
              (Function.update
                (Function.update
                  (Function.update S src rest)
                  dst ((delimit (bu :: bsV')).reverse ++ S dst))
                sULit uFull)
              sUSave [] := by
          funext k
          by_cases h1 : k = sUSave
          · subst h1; simp [upd_apply, fin15_eq, fin15_val]
          · by_cases h2 : k = sULit
            · subst h2; simp [upd_apply, fin15_eq, fin15_val]
            · by_cases h3 : k = dst
              · subst h3; cases side <;>
                  simp [S1, src, dst, delimit, upd_apply, fin15_eq, fin15_val,
                    List.reverse_cons, List.append_assoc]
              · by_cases h4 : k = src
                · subst h4; cases side <;> simp [S1, src, dst, upd_apply, fin15_eq, fin15_val]
                · simp [S1, upd_sym, h1, h2, h3, h4]
        rw [hfin] at hrec
        have hdec : decide ((bu :: bsU') = (bu :: bsV')) = decide (bsU' = bsV') := by simp
        rw [hdec]
        exact ⟨v', (ReachesIn.step hs1).trans hrec |>.mono (by simp; omega)⟩
      · have hs1 : redTM.step (cfg (some (.base (.cmpTag side p₁))) v S) =
            some (cfg (some (.drainDelim src (some dst) (.cmpRestore side p₁ false)))
              (some bu, some bv) S1) := by
          have h2 : (some bu == some bv) = false := by cases bu <;> cases bv <;> simp_all
          cases side
          · simp only [src, dst, Bool.false_eq_true, ↓reduceIte] at hV S1 ⊢
            rw [step_cfg]; congr 1
            dsimp only [mkProg, Turing.TM2.stepAux, cfg, redTM]
            simp only [Bool.false_eq_true, ↓reduceIte]
            have ha : sScan ≠ sUSave := by decide
            have hb : sScan ≠ sULit := by decide
            have hc : sULit ≠ sBefore := by decide
            have hd : sULit ≠ sScan := by decide
            have he : sULit ≠ sUSave := by decide
            have hf : sScan ≠ sBefore := by decide
            rw [hU]; simp only [delimit, List.head?_cons, List.tail_cons, Option.getD_some,
              upd_sym, ha, hb, ↓reduceIte]
            rw [hV]; simp only [delimit, List.cons_append, List.head?_cons, List.tail_cons,
              Option.getD_some, beq_self_eq_true, cond_true, upd_sym, hc, hd, he, hf, ha, hb,
              ↓reduceIte, h2, cond_false]
            refine cfg_eq rfl rfl (fun k => ?_)
            by_cases h1 : k = sBefore
            · subst h1; simp [S1, src, dst, upd_apply, fin15_eq, fin15_val]
            · by_cases h2 : k = sScan
              · subst h2; simp [S1, src, dst, upd_apply, fin15_eq, fin15_val]
              · by_cases h3 : k = sUSave
                · subst h3; simp [S1, src, dst, upd_apply, fin15_eq, fin15_val]
                · by_cases h4 : k = sULit
                  · subst h4; simp [S1, src, dst, upd_apply, fin15_eq, fin15_val]
                  · simp [S1, src, dst, upd_sym, h1, h2, h3, h4]
          · simp only [src, dst, ↓reduceIte] at hV S1 ⊢
            rw [step_cfg]; congr 1
            dsimp only [mkProg, Turing.TM2.stepAux, cfg, redTM]
            simp only [↓reduceIte]
            have ha : sAfter ≠ sUSave := by decide
            have hb : sAfter ≠ sULit := by decide
            have hc : sULit ≠ sScan := by decide
            have hd : sULit ≠ sAfter := by decide
            have he : sULit ≠ sUSave := by decide
            have hf : sAfter ≠ sScan := by decide
            rw [hU]; simp only [delimit, List.head?_cons, List.tail_cons, Option.getD_some,
              upd_sym, ha, hb, ↓reduceIte]
            rw [hV]; simp only [delimit, List.cons_append, List.head?_cons, List.tail_cons,
              Option.getD_some, beq_self_eq_true, cond_true, upd_sym, hc, hd, he, hf, ha, hb,
              ↓reduceIte, h2, cond_false]
            refine cfg_eq rfl rfl (fun k => ?_)
            by_cases h1 : k = sScan
            · subst h1; simp [S1, src, dst, upd_apply, fin15_eq, fin15_val]
            · by_cases h2 : k = sAfter
              · subst h2; simp [S1, src, dst, upd_apply, fin15_eq, fin15_val]
              · by_cases h3 : k = sUSave
                · subst h3; simp [S1, src, dst, upd_apply, fin15_eq, fin15_val]
                · by_cases h4 : k = sULit
                  · subst h4; simp [S1, src, dst, upd_apply, fin15_eq, fin15_val]
                  · simp [S1, src, dst, upd_sym, h1, h2, h3, h4]
        rcases run_drainDelim_some src dst hsd (.cmpRestore side p₁ false) bsV' rest
            S1 (some bu, some bv) (by simp [S1, upd_sym, hsd]) with ⟨v1, hd⟩
        set S2 := Function.update (Function.update S1 src rest) dst ((delimit bsV').reverse ++ S1 dst)
        have hs2 : redTM.step (cfg (some (.base (.cmpRestore side p₁ false))) v1 S2) =
            some (cfg (some (.pour sUSave sULit (.cmpEmit side p₁ false))) v1 S2) := by
          rw [step_cfg]; rfl
        have hp := run_pour sUSave sULit hus.symm (.cmpEmit side p₁ false)
          (bu :: true :: S sUSave) S2 v1 (by cases side <;> simp [S2, S1, src, dst, upd_apply, fin15_eq, fin15_val])
        have hlen_us : (bu :: true :: S sUSave).length ≤ uFull.length := by
          have := congrArg List.length hfull
          simp [hU, delimit] at this ⊢; omega
        have hfin : Function.update (Function.update S2 sUSave []) sULit
              ((bu :: true :: S sUSave).reverse ++ S2 sULit) =
            Function.update
              (Function.update
                (Function.update
                  (Function.update S src rest)
                  dst ((delimit (bv :: bsV')).reverse ++ S dst))
                sULit uFull)
              sUSave [] := by
          have hS2_u : S2 sULit = delimit bsU' := by simp [S2, S1, upd_sym, hsu.symm, hdu.symm, hus]
          have hu' : (bu :: true :: S sUSave).reverse ++ delimit bsU' = uFull := by
            rw [← hfull, hU]; simp [delimit, List.reverse_cons, List.append_assoc]
          rw [hS2_u, hu']
          funext k
          by_cases h1 : k = sUSave
          · subst h1; simp [upd_apply, fin15_eq, fin15_val]
          · by_cases h2 : k = sULit
            · subst h2; simp [upd_apply, fin15_eq, fin15_val]
            · by_cases h3 : k = dst
              · subst h3; cases side <;>
                  simp [S2, S1, src, dst, delimit, upd_apply, fin15_eq, fin15_val,
                    List.reverse_cons, List.append_assoc]
              · by_cases h4 : k = src
                · subst h4; cases side <;> simp [S2, S1, src, dst, upd_apply, fin15_eq, fin15_val]
                · simp [S2, S1, upd_sym, h1, h2, h3, h4]
        rw [hfin] at hp
        have hdec : decide ((bu :: bsU') = (bv :: bsV')) = false := by simp [hbb]
        rw [hdec]
        exact ⟨(none, none), (((ReachesIn.step hs1).trans hd).trans (ReachesIn.step hs2)).trans hp
          |>.mono (by simp only [List.length_cons] at hlen_us ⊢; omega)⟩

def bitsVal : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsVal bs

lemma bitsVal_bits (n : ℕ) : bitsVal (Nat.bits n) = n := by
  induction n using Nat.binaryRec with
  | zero => rfl
  | bit b n ih =>
    by_cases h : b = false ∧ n = 0
    · rcases h with ⟨rfl, rfl⟩; rfl
    · rw [Nat.bits_append_bit n b (fun hn => by cases b <;> simp_all)]
      simp only [bitsVal, ih]
      cases b <;> simp [Nat.bit] <;> omega

lemma nat_bits_eq_iff (a b : ℕ) : Nat.bits a = Nat.bits b ↔ a = b := by
  constructor
  · intro h
    have := congrArg bitsVal h
    simpa [bitsVal_bits] using this
  · rintro rfl; rfl

lemma run_scanLoop_lits (side : Bool) (p₁ : Fin 3) (W : ℕ) (uLit : Literal) (vs : List Literal) :
    let src := if side then sAfter else sScan
    let dst := if side then sScan else sBefore
    ∀ (S : Stk) (v : Reg),
      S src = vs.flatMap encodeLiteral →
      S sULit = encodeLiteral uLit →
      S sUSave = [] →
      S sW = List.replicate W true →
      S sWScratch = [] →
      ReachesIn (cfg (some (.base (.scanLoop side p₁))) v S)
        (cfg (some (if side then .pour sScan sAfter (.aLoopNext p₁) else .base (.selfClause p₁ 0)))
          (none, none)
          (Function.update
            (Function.update
              (Function.update S src [])
              dst ((vs.flatMap encodeLiteral).reverse ++ S dst))
            sOutRev ((conflictRowBits W uLit vs).reverse ++ S sOutRev)))
        (vs.length * (2 * (encodeLiteral uLit).length + 2 * W + 15) +
          (vs.flatMap encodeLiteral).length + 1) := by
  intro src dst
  have hsd : src ≠ dst := by cases side <;> decide
  have hsu : src ≠ sULit := by cases side <;> decide
  have hss : src ≠ sUSave := by cases side <;> decide
  have hdu : dst ≠ sULit := by cases side <;> decide
  have hds : dst ≠ sUSave := by cases side <;> decide
  have hus : sULit ≠ sUSave := by decide
  induction vs with
  | nil =>
    intro S v hsrc hU hUS hW hWS
    have hs : redTM.step (cfg (some (.base (.scanLoop side p₁))) v S) =
        some (cfg (some (if side then .pour sScan sAfter (.aLoopNext p₁) else .base (.selfClause p₁ 0)))
          (none, none) S) := by
      rw [step_cfg]; congr 1
      dsimp only [mkProg, Turing.TM2.stepAux, cfg]
      cases side
      · have hsrc' : S sScan = [] := by simpa [src] using hsrc
        simp only [Bool.false_eq_true, ↓reduceIte, hsrc', List.head?_nil, Option.isSome_none,
          cond_false, List.tail_nil]
        exact cfg_eq rfl rfl (fun k => by fin_cases k <;> simp [upd_apply, fin15_eq, fin15_val, hsrc'])
      · have hsrc' : S sAfter = [] := by simpa [src] using hsrc
        simp only [↓reduceIte, hsrc', List.head?_nil, Option.isSome_none, cond_false, List.tail_nil]
        exact cfg_eq rfl rfl (fun k => by fin_cases k <;> simp [upd_apply, fin15_eq, fin15_val, hsrc'])
    have heq : Function.update
        (Function.update
          (Function.update S src [])
          dst ((([] : List Literal).flatMap encodeLiteral).reverse ++ S dst))
        sOutRev ((conflictRowBits W uLit []).reverse ++ S sOutRev) = S := by
      funext k
      cases side
      · have hsrc' : S sScan = [] := by simpa [src] using hsrc
        fin_cases k <;> simp [src, dst, conflictRowBits, upd_apply, fin15_eq, fin15_val, hsrc']
      · have hsrc' : S sAfter = [] := by simpa [src] using hsrc
        fin_cases k <;> simp [src, dst, conflictRowBits, upd_apply, fin15_eq, fin15_val, hsrc']
    rw [heq]; exact (ReachesIn.step hs).mono (by simp)
  | cons vLit rest ih =>
    intro S v hsrc hU hUS hW hWS
    have hsrc' : S src = vLit.pos :: (delimit (Nat.bits vLit.var) ++ rest.flatMap encodeLiteral) := by
      rw [hsrc]; simp [encodeLiteral, encodeNat]
    have hU' : S sULit = uLit.pos :: delimit (Nat.bits uLit.var) := by
      rw [hU]; simp [encodeLiteral, encodeNat]
    let S1 := Function.update
      (Function.update
        (Function.update
          (Function.update S src (delimit (Nat.bits vLit.var) ++ rest.flatMap encodeLiteral))
          dst (vLit.pos :: S dst))
        sULit (delimit (Nat.bits uLit.var)))
      sUSave [uLit.pos]
    let S2 := Function.update
      (Function.update S src (rest.flatMap encodeLiteral))
      dst ((encodeLiteral vLit).reverse ++ S dst)
    have hcmp_step : ∃ v1,
        ReachesIn (cfg (some (.base (.scanLoop side p₁))) v S)
          (cfg (some (.base (.cmpEmit side p₁ (conflictLit uLit vLit)))) v1 S2)
          (2 * (encodeLiteral uLit).length + (encodeLiteral vLit).length + 7) := by
      by_cases hpos : uLit.pos = vLit.pos
      · have hs1 : redTM.step (cfg (some (.base (.scanLoop side p₁))) v S) =
            some (cfg (some (.drainDelim src (some dst) (.cmpRestore side p₁ false)))
              (some uLit.pos, some vLit.pos) S1) := by
          have h1 : (some uLit.pos == some vLit.pos) = true := by simp [hpos]
          cases side
          · simp only [src, dst, Bool.false_eq_true, ↓reduceIte] at hsrc' S1 ⊢
            rw [step_cfg]; congr 1
            dsimp only [mkProg, Turing.TM2.stepAux, cfg, redTM]
            simp only [Bool.false_eq_true, ↓reduceIte]
            have ha : sULit ≠ sBefore := by decide
            have hb : sULit ≠ sScan := by decide
            rw [hsrc']; simp only [List.head?_cons, Option.isSome_some, cond_true, Option.getD_some,
              List.tail_cons, upd_sym, ha, hb, ↓reduceIte]
            rw [hU']; simp only [List.head?_cons, List.tail_cons, Option.getD_some, h1, cond_true]
            exact cfg_eq rfl rfl (fun k => by fin_cases k <;> simp [S1, src, dst, hUS, upd_apply, fin15_eq, fin15_val])
          · simp only [src, dst, ↓reduceIte] at hsrc' S1 ⊢
            rw [step_cfg]; congr 1
            dsimp only [mkProg, Turing.TM2.stepAux, cfg, redTM]
            simp only [↓reduceIte]
            have ha : sULit ≠ sScan := by decide
            have hb : sULit ≠ sAfter := by decide
            rw [hsrc']; simp only [List.head?_cons, Option.isSome_some, cond_true, Option.getD_some,
              List.tail_cons, upd_sym, ha, hb, ↓reduceIte]
            rw [hU']; simp only [List.head?_cons, List.tail_cons, Option.getD_some, h1, cond_true]
            exact cfg_eq rfl rfl (fun k => by fin_cases k <;> simp [S1, src, dst, hUS, upd_apply, fin15_eq, fin15_val])
        rcases run_drainDelim_some src dst hsd (.cmpRestore side p₁ false)
            (Nat.bits vLit.var) (rest.flatMap encodeLiteral) S1 (some uLit.pos, some vLit.pos)
            (by simp [S1, upd_sym, hss, hsu, hsd]) with ⟨v1, hd⟩
        set S1b := Function.update (Function.update S1 src (rest.flatMap encodeLiteral))
          dst ((delimit (Nat.bits vLit.var)).reverse ++ S1 dst)
        have hs2 : redTM.step (cfg (some (.base (.cmpRestore side p₁ false))) v1 S1b) =
            some (cfg (some (.pour sUSave sULit (.cmpEmit side p₁ false))) v1 S1b) := by
          rw [step_cfg]; rfl
        have hp := run_pour sUSave sULit hus.symm (.cmpEmit side p₁ false) [uLit.pos]
          S1b v1 (by simp [S1b, S1, upd_sym, hss.symm, hds.symm])
        have hfin : Function.update (Function.update S1b sUSave []) sULit
              ([uLit.pos].reverse ++ S1b sULit) = S2 := by
          funext k; cases side <;> fin_cases k <;>
            simp [S1b, S1, S2, src, dst, hU', hUS, upd_apply, fin15_eq, fin15_val, encodeLiteral, encodeNat, List.reverse_cons]
        rw [hfin] at hp
        have hcf : conflictLit uLit vLit = false := by simp [conflictLit, hpos]
        rw [hcf]
        have hlen_v : (Nat.bits vLit.var).length ≤ (encodeLiteral vLit).length := by
          have : ∀ bs : List Bool, bs.length ≤ (delimit bs).length := by
            intro bs; induction bs with
            | nil => simp [delimit]
            | cons _ _ ih' => simp [delimit]; omega
          simp [encodeLiteral, encodeNat]; exact Nat.le_trans (this _) (Nat.le_succ _)
        exact ⟨(none, none), (((ReachesIn.step hs1).trans hd).trans (ReachesIn.step hs2)).trans hp
          |>.mono (by simp; omega)⟩
      · have hs1 : redTM.step (cfg (some (.base (.scanLoop side p₁))) v S) =
            some (cfg (some (.base (.cmpTag side p₁))) (some uLit.pos, some vLit.pos) S1) := by
          have h1 : (some uLit.pos == some vLit.pos) = false := by
            cases hu : uLit.pos <;> cases hv : vLit.pos <;> simp_all
          cases side
          · simp only [src, dst, Bool.false_eq_true, ↓reduceIte] at hsrc' S1 ⊢
            rw [step_cfg]; congr 1
            dsimp only [mkProg, Turing.TM2.stepAux, cfg, redTM]
            simp only [Bool.false_eq_true, ↓reduceIte]
            have ha : sULit ≠ sBefore := by decide
            have hb : sULit ≠ sScan := by decide
            rw [hsrc']; simp only [List.head?_cons, Option.isSome_some, cond_true, Option.getD_some,
              List.tail_cons, upd_sym, ha, hb, ↓reduceIte]
            rw [hU']; simp only [List.head?_cons, List.tail_cons, Option.getD_some, h1, cond_false]
            exact cfg_eq rfl rfl (fun k => by fin_cases k <;> simp [S1, src, dst, hUS, upd_apply, fin15_eq, fin15_val])
          · simp only [src, dst, ↓reduceIte] at hsrc' S1 ⊢
            rw [step_cfg]; congr 1
            dsimp only [mkProg, Turing.TM2.stepAux, cfg, redTM]
            simp only [↓reduceIte]
            have ha : sULit ≠ sScan := by decide
            have hb : sULit ≠ sAfter := by decide
            rw [hsrc']; simp only [List.head?_cons, Option.isSome_some, cond_true, Option.getD_some,
              List.tail_cons, upd_sym, ha, hb, ↓reduceIte]
            rw [hU']; simp only [List.head?_cons, List.tail_cons, Option.getD_some, h1, cond_false]
            exact cfg_eq rfl rfl (fun k => by fin_cases k <;> simp [S1, src, dst, hUS, upd_apply, fin15_eq, fin15_val])
        have hS1_full : (S1 sUSave).reverse ++ S1 sULit = encodeLiteral uLit := by
          cases side <;> simp [S1, src, dst, upd_apply, fin15_eq, fin15_val, encodeLiteral, encodeNat]
        rcases run_cmpTag side p₁ (Nat.bits uLit.var) (Nat.bits vLit.var) (rest.flatMap encodeLiteral)
            S1 (some uLit.pos, some vLit.pos) (encodeLiteral uLit)
            (by cases side <;> simp [S1, src, dst, upd_apply, fin15_eq, fin15_val])
            (by cases side <;> simp [S1, src, dst, upd_apply, fin15_eq, fin15_val]) hS1_full with ⟨v1, hct⟩
        have hfin : Function.update
            (Function.update
              (Function.update
                (Function.update S1 src (rest.flatMap encodeLiteral))
                dst ((delimit (Nat.bits vLit.var)).reverse ++ S1 dst))
              sULit (encodeLiteral uLit))
            sUSave [] = S2 := by
          funext k; cases side <;> fin_cases k <;>
            simp [S1, S2, src, dst, hU, hUS, upd_apply, fin15_eq, fin15_val, encodeLiteral, encodeNat, List.reverse_cons]
        rw [hfin] at hct
        have hcf : conflictLit uLit vLit = decide (Nat.bits uLit.var = Nat.bits vLit.var) := by
          unfold conflictLit
          simp [nat_bits_eq_iff, hpos]
        rw [hcf]
        have hdel_le : ∀ bs : List Bool, bs.length ≤ (delimit bs).length := by
          intro bs; induction bs with
          | nil => simp [delimit]
          | cons _ _ ih' => simp [delimit]; omega
        have hlen_u : (Nat.bits uLit.var).length ≤ (encodeLiteral uLit).length := by
          simp [encodeLiteral, encodeNat]; exact Nat.le_trans (hdel_le _) (Nat.le_succ _)
        have hlen_v : (Nat.bits vLit.var).length ≤ (encodeLiteral vLit).length := by
          simp [encodeLiteral, encodeNat]; exact Nat.le_trans (hdel_le _) (Nat.le_succ _)
        have hct' := (ReachesIn.step hs1).trans hct
        exact ⟨v1, hct'.mono (by omega)⟩
    rcases hcmp_step with ⟨v1, hcmp⟩
    have hs_emit : redTM.step (cfg (some (.base (.cmpEmit side p₁ (conflictLit uLit vLit)))) v1 S2) =
        some (cfg (some (.emitStack sW (conflictLit uLit vLit) (.scanLoop side p₁))) v1 S2) := by
      rw [step_cfg]; rfl
    have he := run_emitStack sW (by decide) (by decide) (conflictLit uLit vLit)
      (.scanLoop side p₁) S2 v1 (by cases side <;> simp [S2, src, dst, upd_apply, fin15_eq, fin15_val, hWS])
    have hS2_W : (S2 sW).length = W := by cases side <;> simp [S2, src, dst, upd_apply, fin15_eq, fin15_val, hW]
    rw [hS2_W] at he
    set S3 := Function.update S2 sOutRev (List.replicate W (conflictLit uLit vLit) ++ S2 sOutRev)
    have hnext := ih S3 (none, none)
      (by cases side <;> simp [S3, S2, src, dst, upd_apply, fin15_eq, fin15_val])
      (by cases side <;> simp [S3, S2, src, dst, upd_apply, fin15_eq, fin15_val, hU])
      (by cases side <;> simp [S3, S2, src, dst, upd_apply, fin15_eq, fin15_val, hUS])
      (by cases side <;> simp [S3, S2, src, dst, upd_apply, fin15_eq, fin15_val, hW])
      (by cases side <;> simp [S3, S2, src, dst, upd_apply, fin15_eq, fin15_val, hWS])
    have hfin : Function.update
        (Function.update
          (Function.update S3 src [])
          dst ((rest.flatMap encodeLiteral).reverse ++ S3 dst))
        sOutRev ((conflictRowBits W uLit rest).reverse ++ S3 sOutRev) =
        Function.update
          (Function.update
            (Function.update S src [])
            dst (((vLit :: rest).flatMap encodeLiteral).reverse ++ S dst))
          sOutRev ((conflictRowBits W uLit (vLit :: rest)).reverse ++ S sOutRev) := by
      funext k; cases side <;> fin_cases k <;>
        simp [S3, S2, src, dst, upd_apply, fin15_eq, fin15_val, conflictRowBits, List.reverse_append, List.append_assoc]
    rw [hfin] at hnext
    exact ((hcmp.trans (ReachesIn.step hs_emit)).trans he).trans hnext |>.mono (by
      simp only [List.length_cons, List.flatMap_cons, List.length_append]
      ring_nf; omega)

lemma run_selfClause_step (p₁ p₂ : Fin 3) (W a : ℕ) (ha : a < W) (S : Stk) (v : Reg)
    (hA : S sA = List.replicate a true)
    (hB : S sB = List.replicate (W - 1 - a) true)
    (hW : S sW = List.replicate W true)
    (hWS : S sWScratch = []) :
    ReachesIn (cfg (some (.base (.selfClause p₁ p₂))) v S)
      (cfg (some (.base (nextSelfCont p₁ p₂))) (none, none)
        (Function.update S sOutRev
          ((if p₁ = p₂ then selfRowBits W a else List.replicate W true).reverse ++ S sOutRev)))
      (2 * W + 10) := by
  by_cases hp : p₁ = p₂
  · have hs1 : redTM.step (cfg (some (.base (.selfClause p₁ p₂))) v S) =
        some (cfg (some (.emitStack sA false (.selfMid p₁ p₂))) v S) := by
      rw [step_cfg]; congr 1
      dsimp only [mkProg, cfg]; rw [if_pos hp]; rfl
    have he1 := run_emitStack sA (by decide) (by decide) false (.selfMid p₁ p₂) S v hWS
    rw [hA, List.length_replicate] at he1
    set S1 := Function.update S sOutRev (List.replicate a false ++ S sOutRev)
    have hs2 : redTM.step (cfg (some (.base (.selfMid p₁ p₂))) (none, none) S1) =
        some (cfg (some (.emitStack sB false (nextSelfCont p₁ p₂))) (none, none)
          (Function.update S1 sOutRev (true :: S1 sOutRev))) := by
      rw [step_cfg]; rfl
    set S2 := Function.update S1 sOutRev (true :: S1 sOutRev)
    have he2 := run_emitStack sB (by decide) (by decide) false (nextSelfCont p₁ p₂)
      S2 (none, none) (by simp [S2, S1, upd_apply, fin15_eq, fin15_val, hWS])
    have hS2_B : (S2 sB).length = W - 1 - a := by simp [S2, S1, upd_apply, fin15_eq, fin15_val, hB]
    rw [hS2_B] at he2
    have hfin : Function.update S2 sOutRev (List.replicate (W - 1 - a) false ++ S2 sOutRev) =
        Function.update S sOutRev
          ((if p₁ = p₂ then selfRowBits W a else List.replicate W true).reverse ++ S sOutRev) := by
      funext k; fin_cases k <;>
        simp [S2, S1, hp, upd_apply, fin15_eq, fin15_val, selfRowBits, List.reverse_append, List.append_assoc]
    rw [hfin] at he2
    exact (((ReachesIn.step hs1).trans he1).trans (ReachesIn.step hs2)).trans he2 |>.mono (by omega)
  · have hs1 : redTM.step (cfg (some (.base (.selfClause p₁ p₂))) v S) =
        some (cfg (some (.emitStack sW true (nextSelfCont p₁ p₂))) v S) := by
      rw [step_cfg]; congr 1
      dsimp only [mkProg, cfg]; rw [if_neg hp]; rfl
    have he := run_emitStack sW (by decide) (by decide) true (nextSelfCont p₁ p₂) S v hWS
    rw [hW, List.length_replicate] at he
    have hfin : Function.update S sOutRev (List.replicate W true ++ S sOutRev) =
        Function.update S sOutRev
          ((if p₁ = p₂ then selfRowBits W a else List.replicate W true).reverse ++ S sOutRev) := by
      simp [hp]
    rw [hfin] at he
    exact (ReachesIn.step hs1).trans he |>.mono (by omega)

lemma run_selfClause (p₁ : Fin 3) (W a : ℕ) (ha : a < W) (S : Stk) (v : Reg)
    (hA : S sA = List.replicate a true)
    (hB : S sB = List.replicate (W - 1 - a) true)
    (hW : S sW = List.replicate W true)
    (hWS : S sWScratch = []) :
    ReachesIn (cfg (some (.base (.selfClause p₁ 0))) v S)
      (cfg (some (.base (.scanLoop true p₁))) (none, none)
        (Function.update S sOutRev ((selfClauseBits W a p₁).reverse ++ S sOutRev)))
      (6 * W + 30) := by
  have h0 := run_selfClause_step p₁ 0 W a ha S v hA hB hW hWS
  set S1 := Function.update S sOutRev
    ((if p₁ = 0 then selfRowBits W a else List.replicate W true).reverse ++ S sOutRev)
  have h1 := run_selfClause_step p₁ 1 W a ha S1 (none, none)
    (by simp [S1, upd_apply, fin15_eq, fin15_val, hA]) (by simp [S1, upd_apply, fin15_eq, fin15_val, hB])
    (by simp [S1, upd_apply, fin15_eq, fin15_val, hW]) (by simp [S1, upd_apply, fin15_eq, fin15_val, hWS])
  set S2 := Function.update S1 sOutRev
    ((if p₁ = 1 then selfRowBits W a else List.replicate W true).reverse ++ S1 sOutRev)
  have h2 := run_selfClause_step p₁ 2 W a ha S2 (none, none)
    (by simp [S2, S1, upd_apply, fin15_eq, fin15_val, hA]) (by simp [S2, S1, upd_apply, fin15_eq, fin15_val, hB])
    (by simp [S2, S1, upd_apply, fin15_eq, fin15_val, hW]) (by simp [S2, S1, upd_apply, fin15_eq, fin15_val, hWS])
  have hfin : Function.update S2 sOutRev
        ((if p₁ = 2 then selfRowBits W a else List.replicate W true).reverse ++ S2 sOutRev) =
      Function.update S sOutRev ((selfClauseBits W a p₁).reverse ++ S sOutRev) := by
    funext k; fin_cases k <;>
      simp [S2, S1, upd_apply, fin15_eq, fin15_val, selfClauseBits, List.reverse_append, List.append_assoc]
  rw [hfin] at h2
  exact (h0.trans h1).trans h2 |>.mono (by omega)

/-!  Section 7: Outer row loop (`aLoop`) and clause loop (`clauseLoop`) -/

lemma run_aLoop_from (p₁ : Fin 3) (W B : ℕ)
    (before after : List (Literal × Literal × Literal)) (uLit : Literal)
    (hB1 : 1 ≤ B) (hBW : W ≤ B)
    (hBall : (allLits before).length + (allLits after).length ≤ B)
    (hBenc : (encClauses before).length + (encClauses after).length ≤ B)
    (hBulit : (encodeLiteral uLit).length ≤ B) :
    ∀ (rem a : ℕ) (S : Stk) (v : Reg),
      a + rem = W →
      S sA = List.replicate a true →
      S sB = List.replicate rem true →
      S sBefore = (encClauses before).reverse →
      S sAfter = encClauses after →
      S sScan = [] →
      S sULit = encodeLiteral uLit →
      S sUSave = [] →
      S sW = List.replicate W true →
      S sWScratch = [] →
      ReachesIn (cfg (some (.base (.aLoop p₁))) v S)
        (cfg (some (.base (.litDone p₁))) (none, none)
          (Function.update
            (Function.update
              (Function.update S sA [])
              sB (List.replicate W true))
            sOutRev
              (((List.range rem).flatMap fun d =>
                litRowBits W (a + d) before after p₁ uLit).reverse ++ S sOutRev)))
        (rem * (65 * B ^ 2) + 3 * B) := by
  intro rem
  induction rem with
  | zero =>
    intro a S v haW hA hB hBef hAft hSc hU hUS hW hWS
    have ha_eq : a = W := by omega
    subst ha_eq
    have hs1 : redTM.step (cfg (some (.base (.aLoop p₁))) v S) =
        some (cfg (some (.pour sA sB (.litDone p₁))) (none, none) S) := by
      rw [step_cfg]; congr 1
      dsimp only [mkProg, Turing.TM2.stepAux, cfg]
      rw [hB]; simp only [List.replicate_zero, List.head?_nil, Option.isSome_none, cond_false,
        List.tail_nil]
      exact cfg_eq rfl rfl (fun k => by fin_cases k <;> simp [upd_apply, fin15_eq, fin15_val, hB])
    have hp := run_pour sA sB (by decide) (.litDone p₁) (List.replicate a true)
      S (none, none) hA
    have hfin : Function.update (Function.update S sA []) sB
          ((List.replicate a true).reverse ++ S sB) =
        Function.update
          (Function.update
            (Function.update S sA [])
            sB (List.replicate a true))
          sOutRev
            (((List.range 0).flatMap fun d =>
              litRowBits a (a + d) before after p₁ uLit).reverse ++ S sOutRev) := by
      funext k; fin_cases k <;> simp [upd_apply, fin15_eq, fin15_val, hB]
    rw [hfin] at hp
    exact (ReachesIn.step hs1).trans hp |>.mono (by simp; omega)
  | succ rem ih =>
    intro a S v haW hA hB hBef hAft hSc hU hUS hW hWS
    -- Pop one true from sB
    let S1 := Function.update S sB (List.replicate rem true)
    have hs1 : redTM.step (cfg (some (.base (.aLoop p₁))) v S) =
        some (cfg (some (.pour sBefore sScan (.scanLoop false p₁))) (some true, none) S1) := by
      rw [step_cfg]; congr 1
      dsimp only [mkProg, Turing.TM2.stepAux, cfg]
      rw [hB]; simp only [List.replicate_succ, List.head?_cons, Option.isSome_some, cond_true,
        List.tail_cons]
      exact cfg_eq rfl rfl (fun k => by fin_cases k <;> simp [S1, upd_apply, fin15_eq, fin15_val])
    -- Pour sBefore to sScan
    have hp1 := run_pour sBefore sScan (by decide) (.scanLoop false p₁)
      (encClauses before).reverse S1 (some true, none) (by simp [S1, upd_apply, fin15_eq, fin15_val, hBef])
    set S2 := Function.update (Function.update S1 sBefore []) sScan
      ((encClauses before).reverse.reverse ++ S1 sScan)
    -- Scan before
    have hS2_sc : S2 sScan = (allLits before).flatMap encodeLiteral := by
      simp [S2, S1, upd_apply, fin15_eq, fin15_val, hSc, encClauses_eq_flatMap]
    have hsc1 := run_scanLoop_lits false p₁ W uLit (allLits before) S2 (none, none)
      hS2_sc (by simp [S2, S1, upd_apply, fin15_eq, fin15_val, hU]) (by simp [S2, S1, upd_apply, fin15_eq, fin15_val, hUS])
      (by simp [S2, S1, upd_apply, fin15_eq, fin15_val, hW]) (by simp [S2, S1, upd_apply, fin15_eq, fin15_val, hWS])
    simp only [Bool.false_eq_true, ↓reduceIte] at hsc1
    set S3 := Function.update
      (Function.update
        (Function.update S2 sScan [])
        sBefore (((allLits before).flatMap encodeLiteral).reverse ++ S2 sBefore))
      sOutRev ((conflictRowBits W uLit (allLits before)).reverse ++ S2 sOutRev)
    -- Self clause
    have ha_lt : a < W := by omega
    have hrem_eq : rem = W - 1 - a := by omega
    have hself := run_selfClause p₁ W a ha_lt S3 (none, none)
      (by simp [S3, S2, S1, upd_apply, fin15_eq, fin15_val, hA]) (by simp [S3, S2, S1, upd_apply, fin15_eq, fin15_val, hrem_eq])
      (by simp [S3, S2, S1, upd_apply, fin15_eq, fin15_val, hW]) (by simp [S3, S2, S1, upd_apply, fin15_eq, fin15_val, hWS])
    set S4 := Function.update S3 sOutRev ((selfClauseBits W a p₁).reverse ++ S3 sOutRev)
    -- Scan after
    have hS4_aft : S4 sAfter = (allLits after).flatMap encodeLiteral := by
      simp [S4, S3, S2, S1, upd_apply, fin15_eq, fin15_val, hAft, encClauses_eq_flatMap]
    have hsc2 := run_scanLoop_lits true p₁ W uLit (allLits after) S4 (none, none)
      hS4_aft (by simp [S4, S3, S2, S1, upd_apply, fin15_eq, fin15_val, hU]) (by simp [S4, S3, S2, S1, upd_apply, fin15_eq, fin15_val, hUS])
      (by simp [S4, S3, S2, S1, upd_apply, fin15_eq, fin15_val, hW]) (by simp [S4, S3, S2, S1, upd_apply, fin15_eq, fin15_val, hWS])
    simp only [↓reduceIte] at hsc2
    set S5 := Function.update
      (Function.update
        (Function.update S4 sAfter [])
        sScan (((allLits after).flatMap encodeLiteral).reverse ++ S4 sScan))
      sOutRev ((conflictRowBits W uLit (allLits after)).reverse ++ S4 sOutRev)
    -- Pour sScan back to sAfter
    have hS5_sc : S5 sScan = (encClauses after).reverse := by
      simp [S5, S4, S3, S2, S1, upd_apply, fin15_eq, fin15_val, encClauses_eq_flatMap]
    have hp2 := run_pour sScan sAfter (by decide) (.aLoopNext p₁)
      (encClauses after).reverse S5 (none, none) hS5_sc
    set S6 := Function.update (Function.update S5 sScan []) sAfter
      ((encClauses after).reverse.reverse ++ S5 sAfter)
    -- aLoopNext: push true to sA
    let S7 := Function.update S6 sA (true :: S6 sA)
    have hs2 : redTM.step (cfg (some (.base (.aLoopNext p₁))) (none, none) S6) =
        some (cfg (some (.base (.aLoop p₁))) (none, none) S7) := by
      rw [step_cfg]; rfl
    -- Recurse on rem, a + 1
    have hrec := ih (a + 1) S7 (none, none) (by omega)
      (by simp [S7, S6, S5, S4, S3, S2, S1, upd_apply, fin15_eq, fin15_val, hA, List.replicate_succ])
      (by simp [S7, S6, S5, S4, S3, S2, S1, upd_apply, fin15_eq, fin15_val])
      (by simp [S7, S6, S5, S4, S3, S2, S1, upd_apply, fin15_eq, fin15_val, encClauses_eq_flatMap])
      (by simp [S7, S6, S5, S4, S3, S2, S1, upd_apply, fin15_eq, fin15_val])
      (by simp [S7, S6, upd_apply, fin15_eq, fin15_val])
      (by simp [S7, S6, S5, S4, S3, S2, S1, upd_apply, fin15_eq, fin15_val, hU])
      (by simp [S7, S6, S5, S4, S3, S2, S1, upd_apply, fin15_eq, fin15_val, hUS])
      (by simp [S7, S6, S5, S4, S3, S2, S1, upd_apply, fin15_eq, fin15_val, hW])
      (by simp [S7, S6, S5, S4, S3, S2, S1, upd_apply, fin15_eq, fin15_val, hWS])
    have hrange : (List.range (rem + 1)).flatMap (fun d => litRowBits W (a + d) before after p₁ uLit) =
        litRowBits W a before after p₁ uLit ++
        (List.range rem).flatMap (fun d => litRowBits W (a + 1 + d) before after p₁ uLit) := by
      rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
      simp only [Nat.add_zero]
      congr 1
      apply List.flatMap_congr
      intro d _
      congr 1; omega
    have hfin : Function.update
          (Function.update
            (Function.update S7 sA [])
            sB (List.replicate W true))
          sOutRev
            (((List.range rem).flatMap fun d =>
              litRowBits W (a + 1 + d) before after p₁ uLit).reverse ++ S7 sOutRev) =
        Function.update
          (Function.update
            (Function.update S sA [])
            sB (List.replicate W true))
          sOutRev
            (((List.range (rem + 1)).flatMap fun d =>
              litRowBits W (a + d) before after p₁ uLit).reverse ++ S sOutRev) := by
      funext k
      by_cases hko : k = sOutRev
      · subst hko
        rw [hrange]
        simp [S7, S6, S5, S4, S3, S2, S1, upd_apply, fin15_eq, fin15_val, litRowBits,
          List.reverse_append, List.append_assoc]
      · fin_cases k <;> simp [S7, S6, S5, S4, S3, S2, S1, upd_apply, fin15_eq, fin15_val, hBef, hAft, hSc,
          encClauses_eq_flatMap] at hko ⊢
    rw [hfin] at hrec
    have hstep := ((((((ReachesIn.step hs1).trans hp1).trans hsc1).trans hself).trans hsc2).trans hp2).trans
      ((ReachesIn.step hs2).trans hrec)
    refine hstep.mono ?_
    have h1 : 2 * (encodeLiteral uLit).length + 2 * W + 15 ≤ 19 * B := by omega
    have h2 : (allLits before).length * (2 * (encodeLiteral uLit).length + 2 * W + 15) +
              (allLits after).length * (2 * (encodeLiteral uLit).length + 2 * W + 15) ≤
              B * (19 * B) := by
      rw [← Nat.add_mul]
      exact Nat.mul_le_mul hBall h1
    have h3 : B ≤ B ^ 2 := by
      calc B = B * 1 := (Nat.mul_one B).symm
        _ ≤ B * B := Nat.mul_le_mul_left B hB1
        _ = B ^ 2 := (pow_two B).symm
    have h4 : ((allLits before).flatMap encodeLiteral).length = (encClauses before).length := by
      rw [encClauses_eq_flatMap]
    have h5 : ((allLits after).flatMap encodeLiteral).length = (encClauses after).length := by
      rw [encClauses_eq_flatMap]
    simp only [List.length_reverse]
    rw [h4, h5]
    have hmul : B * (19 * B) = 19 * B ^ 2 := by ring
    have hsucc : (rem + 1) * (65 * B ^ 2) = rem * (65 * B ^ 2) + 65 * B ^ 2 := by ring
    omega

lemma run_clause_part01 (W B : ℕ) (hB1 : 1 ≤ B) (hBW : W ≤ B)
    (c : Literal × Literal × Literal) (before rest : List (Literal × Literal × Literal))
    (S : Stk) (v : Reg)
    (hBall : (allLits before).length + (allLits (c :: rest)).length ≤ B)
    (hBenc : (encClauses before).length + (encClauses (c :: rest)).length ≤ B)
    (hBef : S sBefore = (encClauses before).reverse)
    (hAft : S sAfter = encClauses (c :: rest))
    (hSc : S sScan = [])
    (hCD : S sCurDone = [])
    (hCR : S sCurRem = [])
    (hU : S sULit = [])
    (hUS : S sUSave = [])
    (hA : S sA = [])
    (hB : S sB = List.replicate W true)
    (hW : S sW = List.replicate W true)
    (hWS : S sWScratch = []) :
    ReachesIn (cfg (some (.base .clauseLoop)) v S)
      (cfg (some (.base (.aLoop 1))) (none, none)
        (Function.update
          (Function.update
            (Function.update
              (Function.update
                (Function.update S sAfter (encClauses rest))
                sCurDone (encodeLiteral c.1).reverse)
              sCurRem (encodeLiteral c.2.2))
            sULit (encodeLiteral c.2.1))
          sOutRev ((litBlockBits W before rest 0 c.1).reverse ++ S sOutRev)))
      (95 * B ^ 3) := by
  have hdel_le : ∀ bs : List Bool, bs.length ≤ (delimit bs).length := by
    intro bs; induction bs with
    | nil => simp [delimit]
    | cons _ _ ih' => simp [delimit]; omega
  have hcl_len : (encClauses (c :: rest)).length =
      (encodeLiteral c.1).length + (encodeLiteral c.2.1).length + (encodeLiteral c.2.2).length +
      (encClauses rest).length := by
    simp [encClauses, encClause, List.append_assoc]; omega
  have hB_lit0 : (encodeLiteral c.1).length ≤ B := by omega
  have hB_lit1 : (encodeLiteral c.2.1).length ≤ B := by omega
  have hB_lit2 : (encodeLiteral c.2.2).length ≤ B := by omega
  have hB_b0 : (Nat.bits c.1.var).length ≤ B := by
    have : (Nat.bits c.1.var).length ≤ (encodeLiteral c.1).length := by
      simp [encodeLiteral, encodeNat]; exact Nat.le_trans (hdel_le _) (Nat.le_succ _)
    omega
  have hB_b1 : (Nat.bits c.2.1.var).length ≤ B := by
    have : (Nat.bits c.2.1.var).length ≤ (encodeLiteral c.2.1).length := by
      simp [encodeLiteral, encodeNat]; exact Nat.le_trans (hdel_le _) (Nat.le_succ _)
    omega
  have hB_b2 : (Nat.bits c.2.2.var).length ≤ B := by
    have : (Nat.bits c.2.2.var).length ≤ (encodeLiteral c.2.2).length := by
      simp [encodeLiteral, encodeNat]; exact Nat.le_trans (hdel_le _) (Nat.le_succ _)
    omega
  have hBall_sub : (allLits before).length + (allLits rest).length ≤ B := by
    simp only [allLits, List.flatMap_cons, List.length_append, clauseLits, List.length_cons,
      List.length_nil] at hBall ⊢; omega
  have hBenc_sub : (encClauses before).length + (encClauses rest).length ≤ B := by omega
  have hAft_eq : S sAfter =
      c.1.pos :: (delimit (Nat.bits c.1.var) ++
        (c.2.1.pos :: delimit (Nat.bits c.2.1.var) ++
          (c.2.2.pos :: delimit (Nat.bits c.2.2.var) ++ encClauses rest))) := by
    rw [hAft]; simp [encClauses, encClause, encodeLiteral, encodeNat, List.append_assoc]
  let S1 := Function.update
    (Function.update S sAfter (delimit (Nat.bits c.1.var) ++
      (c.2.1.pos :: delimit (Nat.bits c.2.1.var) ++
        (c.2.2.pos :: delimit (Nat.bits c.2.2.var) ++ encClauses rest))))
    sUSave [c.1.pos]
  have hs1 : redTM.step (cfg (some (.base .clauseLoop)) v S) =
      some (cfg (some (.drainDelim sAfter (some sUSave) .loadCur1)) (some c.1.pos, none) S1) := by
    rw [step_cfg]; congr 1
    dsimp only [mkProg, Turing.TM2.stepAux, cfg]
    rw [hAft_eq]; simp only [List.head?_cons, Option.isSome_some, cond_true, Option.getD_some,
      List.tail_cons]
    exact cfg_eq rfl rfl (fun k => by fin_cases k <;> simp [S1, hUS, upd_apply, fin15_eq, fin15_val])
  rcases run_drainDelim_some sAfter sUSave (by decide) .loadCur1 (Nat.bits c.1.var)
      (c.2.1.pos :: delimit (Nat.bits c.2.1.var) ++
        (c.2.2.pos :: delimit (Nat.bits c.2.2.var) ++ encClauses rest))
      S1 (some c.1.pos, none) (by simp [S1, upd_apply, fin15_eq, fin15_val]) with ⟨v1, hd1⟩
  set S2 := Function.update
    (Function.update S1 sAfter (c.2.1.pos :: delimit (Nat.bits c.2.1.var) ++
      (c.2.2.pos :: delimit (Nat.bits c.2.2.var) ++ encClauses rest)))
    sUSave ((delimit (Nat.bits c.1.var)).reverse ++ S1 sUSave)
  let S3 := Function.update
    (Function.update S2 sAfter (delimit (Nat.bits c.2.1.var) ++
      (c.2.2.pos :: delimit (Nat.bits c.2.2.var) ++ encClauses rest)))
    sScan [c.2.1.pos]
  have hs2 : redTM.step (cfg (some (.base .loadCur1)) v1 S2) =
      some (cfg (some (.drainDelim sAfter (some sScan) .loadCur2)) (some c.2.1.pos, none) S3) := by
    have hS2_a : S2 sAfter = c.2.1.pos :: (delimit (Nat.bits c.2.1.var) ++
        (c.2.2.pos :: delimit (Nat.bits c.2.2.var) ++ encClauses rest)) := by
      simp [S2, upd_apply, fin15_eq, fin15_val, List.append_assoc]
    rw [step_cfg]; congr 1
    dsimp only [mkProg, Turing.TM2.stepAux, cfg]
    rw [hS2_a]; simp only [List.head?_cons, Option.getD_some, List.tail_cons]
    exact cfg_eq rfl rfl (fun k => by fin_cases k <;> simp [S3, S2, S1, hSc, upd_apply, fin15_eq, fin15_val])
  rcases run_drainDelim_some sAfter sScan (by decide) .loadCur2 (Nat.bits c.2.1.var)
      (c.2.2.pos :: delimit (Nat.bits c.2.2.var) ++ encClauses rest)
      S3 (some c.2.1.pos, none) (by simp [S3, upd_apply, fin15_eq, fin15_val]) with ⟨v2, hd2⟩
  set S4 := Function.update
    (Function.update S3 sAfter (c.2.2.pos :: delimit (Nat.bits c.2.2.var) ++ encClauses rest))
    sScan ((delimit (Nat.bits c.2.1.var)).reverse ++ S3 sScan)
  let S5 := Function.update
    (Function.update S4 sAfter (delimit (Nat.bits c.2.2.var) ++ encClauses rest))
    sScan (c.2.2.pos :: S4 sScan)
  have hs3 : redTM.step (cfg (some (.base .loadCur2)) v2 S4) =
      some (cfg (some (.drainDelim sAfter (some sScan) .loadCurPourRem)) (some c.2.2.pos, none) S5) := by
    rw [step_cfg]; congr 1
  rcases run_drainDelim_some sAfter sScan (by decide) .loadCurPourRem (Nat.bits c.2.2.var)
      (encClauses rest) S5 (some c.2.2.pos, none) (by simp [S5, upd_apply, fin15_eq, fin15_val]) with ⟨v3, hd3⟩
  set S6 := Function.update (Function.update S5 sAfter (encClauses rest))
    sScan ((delimit (Nat.bits c.2.2.var)).reverse ++ S5 sScan)
  have hs4 : redTM.step (cfg (some (.base .loadCurPourRem)) v3 S6) =
      some (cfg (some (.pour sScan sCurRem .loadCurPourU)) v3 S6) := by rw [step_cfg]; rfl
  have hS6_sc : S6 sScan = (encodeLiteral c.2.1 ++ encodeLiteral c.2.2).reverse := by
    simp [S6, S5, S4, S3, upd_apply, fin15_eq, fin15_val, encodeLiteral, encodeNat, List.reverse_append, List.reverse_cons,
      List.append_assoc]
  have hp_rem := run_pour sScan sCurRem (by decide) .loadCurPourU
    (encodeLiteral c.2.1 ++ encodeLiteral c.2.2).reverse S6 v3 hS6_sc
  set S7 := Function.update (Function.update S6 sScan []) sCurRem
    ((encodeLiteral c.2.1 ++ encodeLiteral c.2.2).reverse.reverse ++ S6 sCurRem)
  have hs5 : redTM.step (cfg (some (.base .loadCurPourU)) (none, none) S7) =
      some (cfg (some (.pour sUSave sULit (.aLoop 0))) (none, none) S7) := by rw [step_cfg]; rfl
  have hS7_us : S7 sUSave = (encodeLiteral c.1).reverse := by
    simp [S7, S6, S5, S4, S3, S2, S1, upd_apply, fin15_eq, fin15_val, encodeLiteral, encodeNat, List.reverse_cons]
  have hp_u0 := run_pour sUSave sULit (by decide) (.aLoop 0)
    (encodeLiteral c.1).reverse S7 (none, none) hS7_us
  set S8 := Function.update (Function.update S7 sUSave []) sULit
    ((encodeLiteral c.1).reverse.reverse ++ S7 sULit)
  have hS8_eq : S8 = Function.update
      (Function.update (Function.update S sAfter (encClauses rest))
        sCurRem (encodeLiteral c.2.1 ++ encodeLiteral c.2.2))
      sULit (encodeLiteral c.1) := by
    funext k; fin_cases k <;> simp [S8, S7, S6, S5, S4, S3, S2, S1, upd_apply, fin15_eq, fin15_val, hSc, hCR, hU, hUS]
  have ha0 := run_aLoop_from 0 W B before rest c.1 hB1 hBW hBall_sub hBenc_sub hB_lit0
    W 0 S8 (none, none) (by omega)
    (by rw [hS8_eq]; simp [upd_apply, fin15_eq, fin15_val, hA])
    (by rw [hS8_eq]; simp [upd_apply, fin15_eq, fin15_val, hB])
    (by rw [hS8_eq]; simp [upd_apply, fin15_eq, fin15_val, hBef])
    (by rw [hS8_eq]; simp [upd_apply, fin15_eq, fin15_val])
    (by rw [hS8_eq]; simp [upd_apply, fin15_eq, fin15_val, hSc])
    (by rw [hS8_eq]; simp [upd_apply, fin15_eq, fin15_val])
    (by rw [hS8_eq]; simp [upd_apply, fin15_eq, fin15_val, hUS])
    (by rw [hS8_eq]; simp [upd_apply, fin15_eq, fin15_val, hW])
    (by rw [hS8_eq]; simp [upd_apply, fin15_eq, fin15_val, hWS])
  set S9 := Function.update
    (Function.update
      (Function.update S8 sA [])
      sB (List.replicate W true))
    sOutRev (((List.range W).flatMap fun d => litRowBits W (0 + d) before rest 0 c.1).reverse ++ S8 sOutRev)
  have hld0 : redTM.step (cfg (some (.base (.litDone 0))) (none, none) S9) =
      some (cfg (some (.pour sULit sCurDone (.litAdvance 0))) (none, none) S9) := by rw [step_cfg]; rfl
  have hp_d0 := run_pour sULit sCurDone (by decide) (.litAdvance 0) (encodeLiteral c.1)
    S9 (none, none) (by simp [S9, hS8_eq, upd_apply, fin15_eq, fin15_val])
  set S10 := Function.update (Function.update S9 sULit []) sCurDone
    ((encodeLiteral c.1).reverse ++ S9 sCurDone)
  let S11 := Function.update
    (Function.update S10 sCurRem (delimit (Nat.bits c.2.1.var) ++ encodeLiteral c.2.2))
    sUSave [c.2.1.pos]
  have hla0 : redTM.step (cfg (some (.base (.litAdvance 0))) (none, none) S10) =
      some (cfg (some (.drainDelim sCurRem (some sUSave) (.pourU 1))) (some c.2.1.pos, none) S11) := by
    have hS10_cr : S10 sCurRem = c.2.1.pos :: (delimit (Nat.bits c.2.1.var) ++ encodeLiteral c.2.2) := by
      simp [S10, S9, hS8_eq, upd_apply, fin15_eq, fin15_val, encodeLiteral, encodeNat]
    rw [step_cfg]; congr 1
    dsimp only [mkProg, Turing.TM2.stepAux, cfg]
    rw [hS10_cr]; simp only [List.head?_cons, Option.getD_some, List.tail_cons]
    exact cfg_eq rfl rfl (fun k => by fin_cases k <;> simp [S11, S10, S9, hS8_eq, hUS, upd_apply, fin15_eq, fin15_val])
  rcases run_drainDelim_some sCurRem sUSave (by decide) (.pourU 1) (Nat.bits c.2.1.var)
      (encodeLiteral c.2.2) S11 (some c.2.1.pos, none) (by simp [S11, upd_apply, fin15_eq, fin15_val]) with ⟨v4, hd4⟩
  set S12 := Function.update (Function.update S11 sCurRem (encodeLiteral c.2.2))
    sUSave ((delimit (Nat.bits c.2.1.var)).reverse ++ S11 sUSave)
  have hpu1_s : redTM.step (cfg (some (.base (.pourU 1))) v4 S12) =
      some (cfg (some (.pour sUSave sULit (.aLoop 1))) v4 S12) := by rw [step_cfg]; rfl
  have hS12_us : S12 sUSave = (encodeLiteral c.2.1).reverse := by
    simp [S12, S11, upd_apply, fin15_eq, fin15_val, encodeLiteral, encodeNat, List.reverse_cons]
  have hp_u1 := run_pour sUSave sULit (by decide) (.aLoop 1)
    (encodeLiteral c.2.1).reverse S12 v4 hS12_us
  set S13 := Function.update (Function.update S12 sUSave []) sULit
    ((encodeLiteral c.2.1).reverse.reverse ++ S12 sULit)
  have hS13_eq : S13 =
      Function.update
        (Function.update
          (Function.update
            (Function.update
              (Function.update S sAfter (encClauses rest))
              sCurDone (encodeLiteral c.1).reverse)
            sCurRem (encodeLiteral c.2.2))
          sULit (encodeLiteral c.2.1))
        sOutRev ((litBlockBits W before rest 0 c.1).reverse ++ S sOutRev) := by
    funext k
    have h9 : S9 = Function.update
        (Function.update (Function.update S8 sA []) sB (List.replicate W true))
        sOutRev (((List.range W).flatMap fun d => litRowBits W (0 + d) before rest 0 c.1).reverse ++ S8 sOutRev) := rfl
    rw [show S13 = Function.update (Function.update S12 sUSave []) sULit
        ((encodeLiteral c.2.1).reverse.reverse ++ S12 sULit) from rfl]
    simp only [S12, S11, S10, h9, hS8_eq, upd_apply, fin15_eq, fin15_val]
    fin_cases k <;> simp [fin15_eq, fin15_val, hCD, hUS, hA, hB, litBlockBits, Nat.zero_add]
  have hload := (((((((ReachesIn.step hs1).trans hd1).trans (ReachesIn.step hs2)).trans hd2).trans
    (ReachesIn.step hs3)).trans hd3).trans (ReachesIn.step hs4)).trans
    (hp_rem.trans ((ReachesIn.step hs5).trans hp_u0))
  have hpart0 := ha0.trans ((ReachesIn.step hld0).trans
    (hp_d0.trans ((ReachesIn.step hla0).trans (hd4.trans ((ReachesIn.step hpu1_s).trans hp_u1)))))
  have htot := hload.trans hpart0
  rw [hS13_eq] at htot
  refine htot.mono ?_
  have hB_le_B2 : B ≤ B ^ 2 := by
    calc B = B * 1 := (Nat.mul_one B).symm
      _ ≤ B * B := Nat.mul_le_mul_left B hB1
      _ = B ^ 2 := (pow_two B).symm
  have hB_le_B3 : B ≤ B ^ 3 := by
    calc B ≤ B ^ 2 := hB_le_B2
      _ = B ^ 2 * 1 := (Nat.mul_one _).symm
      _ ≤ B ^ 2 * B := Nat.mul_le_mul_left _ hB1
      _ = B ^ 3 := by ring
  have hW_B2 : W * (65 * B ^ 2) ≤ 65 * B ^ 3 := by
    calc W * (65 * B ^ 2) ≤ B * (65 * B ^ 2) := Nat.mul_le_mul_right _ hBW
      _ = 65 * B ^ 3 := by ring
  simp only [List.length_reverse, List.length_append]
  omega

lemma run_clause_part2 (W B : ℕ) (hB1 : 1 ≤ B) (hBW : W ≤ B)
    (c : Literal × Literal × Literal) (before rest : List (Literal × Literal × Literal))
    (S : Stk)
    (hBall : (allLits before).length + (allLits (c :: rest)).length ≤ B)
    (hBenc : (encClauses before).length + (encClauses (c :: rest)).length ≤ B)
    (hBef : S sBefore = (encClauses before).reverse)
    (hSc : S sScan = [])
    (hCD : S sCurDone = [])
    (hCR : S sCurRem = [])
    (hU : S sULit = [])
    (hUS : S sUSave = [])
    (hA : S sA = [])
    (hB : S sB = List.replicate W true)
    (hW : S sW = List.replicate W true)
    (hWS : S sWScratch = []) :
    let S13 := Function.update
      (Function.update
        (Function.update
          (Function.update
            (Function.update S sAfter (encClauses rest))
            sCurDone (encodeLiteral c.1).reverse)
          sCurRem (encodeLiteral c.2.2))
        sULit (encodeLiteral c.2.1))
      sOutRev ((litBlockBits W before rest 0 c.1).reverse ++ S sOutRev)
    ReachesIn (cfg (some (.base (.aLoop 1))) (none, none) S13)
      (cfg (some (.base .clauseLoop)) (none, none)
        (Function.update
          (Function.update
            (Function.update S sBefore (encClauses (before ++ [c])).reverse)
            sAfter (encClauses rest))
          sOutRev ((clauseBlockBits W before c rest).reverse ++ S sOutRev)))
      (155 * B ^ 3) := by
  intro S13
  have hdel_le : ∀ bs : List Bool, bs.length ≤ (delimit bs).length := by
    intro bs; induction bs with
    | nil => simp [delimit]
    | cons _ _ ih' => simp [delimit]; omega
  have hcl_len : (encClauses (c :: rest)).length =
      (encodeLiteral c.1).length + (encodeLiteral c.2.1).length + (encodeLiteral c.2.2).length +
      (encClauses rest).length := by
    simp [encClauses, encClause, List.append_assoc]; omega
  have hB_lit1 : (encodeLiteral c.2.1).length ≤ B := by omega
  have hB_lit2 : (encodeLiteral c.2.2).length ≤ B := by omega
  have hB_b2 : (Nat.bits c.2.2.var).length ≤ B := by
    have : (Nat.bits c.2.2.var).length ≤ (encodeLiteral c.2.2).length := by
      simp [encodeLiteral, encodeNat]; exact Nat.le_trans (hdel_le _) (Nat.le_succ _)
    omega
  have hBall_sub : (allLits before).length + (allLits rest).length ≤ B := by
    simp only [allLits, List.flatMap_cons, List.length_append, clauseLits, List.length_cons,
      List.length_nil] at hBall ⊢; omega
  have hBenc_sub : (encClauses before).length + (encClauses rest).length ≤ B := by omega
  have ha1 := run_aLoop_from 1 W B before rest c.2.1 hB1 hBW hBall_sub hBenc_sub hB_lit1
    W 0 S13 (none, none) (by omega)
    (by simp [S13, upd_apply, fin15_eq, fin15_val, hA])
    (by simp [S13, upd_apply, fin15_eq, fin15_val, hB])
    (by simp [S13, upd_apply, fin15_eq, fin15_val, hBef])
    (by simp [S13, upd_apply, fin15_eq, fin15_val])
    (by simp [S13, upd_apply, fin15_eq, fin15_val, hSc])
    (by simp [S13, upd_apply, fin15_eq, fin15_val])
    (by simp [S13, upd_apply, fin15_eq, fin15_val, hUS])
    (by simp [S13, upd_apply, fin15_eq, fin15_val, hW])
    (by simp [S13, upd_apply, fin15_eq, fin15_val, hWS])
  set S14 := Function.update
    (Function.update
      (Function.update S13 sA [])
      sB (List.replicate W true))
    sOutRev (((List.range W).flatMap fun d => litRowBits W (0 + d) before rest 1 c.2.1).reverse ++ S13 sOutRev)
  have hld1 : redTM.step (cfg (some (.base (.litDone 1))) (none, none) S14) =
      some (cfg (some (.pour sULit sCurDone (.litAdvance 1))) (none, none) S14) := by rw [step_cfg]; rfl
  have hp_d1 := run_pour sULit sCurDone (by decide) (.litAdvance 1) (encodeLiteral c.2.1)
    S14 (none, none) (by simp [S14, S13, upd_apply, fin15_eq, fin15_val])
  set S15 := Function.update (Function.update S14 sULit []) sCurDone
    ((encodeLiteral c.2.1).reverse ++ S14 sCurDone)
  let S16 := Function.update
    (Function.update S15 sCurRem (delimit (Nat.bits c.2.2.var) ++ []))
    sUSave [c.2.2.pos]
  have hla1 : redTM.step (cfg (some (.base (.litAdvance 1))) (none, none) S15) =
      some (cfg (some (.drainDelim sCurRem (some sUSave) (.pourU 2))) (some c.2.2.pos, none) S16) := by
    have hS15_cr : S15 sCurRem = c.2.2.pos :: (delimit (Nat.bits c.2.2.var) ++ []) := by
      simp [S15, S14, S13, upd_apply, fin15_eq, fin15_val, encodeLiteral, encodeNat]
    rw [step_cfg]; congr 1
    dsimp only [mkProg, Turing.TM2.stepAux, cfg]
    rw [hS15_cr]; simp only [List.head?_cons, Option.getD_some, List.tail_cons]
    exact cfg_eq rfl rfl (fun k => by fin_cases k <;> simp [S16, S15, S14, S13, hUS, upd_apply, fin15_eq, fin15_val])
  rcases run_drainDelim_some sCurRem sUSave (by decide) (.pourU 2) (Nat.bits c.2.2.var) []
      S16 (some c.2.2.pos, none) (by simp [S16, upd_apply, fin15_eq, fin15_val]) with ⟨v5, hd5⟩
  set S17 := Function.update (Function.update S16 sCurRem [])
    sUSave ((delimit (Nat.bits c.2.2.var)).reverse ++ S16 sUSave)
  have hpu2_s : redTM.step (cfg (some (.base (.pourU 2))) v5 S17) =
      some (cfg (some (.pour sUSave sULit (.aLoop 2))) v5 S17) := by rw [step_cfg]; rfl
  have hS17_us : S17 sUSave = (encodeLiteral c.2.2).reverse := by
    simp [S17, S16, upd_apply, fin15_eq, fin15_val, encodeLiteral, encodeNat, List.reverse_cons]
  have hp_u2 := run_pour sUSave sULit (by decide) (.aLoop 2)
    (encodeLiteral c.2.2).reverse S17 v5 hS17_us
  set S18 := Function.update (Function.update S17 sUSave []) sULit
    ((encodeLiteral c.2.2).reverse.reverse ++ S17 sULit)
  have hS18_eq : S18 =
      Function.update
        (Function.update
          (Function.update
            (Function.update
              (Function.update S sAfter (encClauses rest))
              sCurDone ((encodeLiteral c.2.1).reverse ++ (encodeLiteral c.1).reverse))
            sCurRem [])
          sULit (encodeLiteral c.2.2))
        sOutRev ((litBlockBits W before rest 1 c.2.1).reverse ++
          ((litBlockBits W before rest 0 c.1).reverse ++ S sOutRev)) := by
    funext k
    have h14 : S14 = Function.update
        (Function.update (Function.update S13 sA []) sB (List.replicate W true))
        sOutRev (((List.range W).flatMap fun d => litRowBits W (0 + d) before rest 1 c.2.1).reverse ++ S13 sOutRev) := rfl
    rw [show S18 = Function.update (Function.update S17 sUSave []) sULit
        ((encodeLiteral c.2.2).reverse.reverse ++ S17 sULit) from rfl]
    simp only [S17, S16, S15, h14, S13, upd_apply, fin15_eq, fin15_val]
    fin_cases k <;> simp [fin15_eq, fin15_val, hUS, hA, hB, litBlockBits, Nat.zero_add]
  have ha2 := run_aLoop_from 2 W B before rest c.2.2 hB1 hBW hBall_sub hBenc_sub hB_lit2
    W 0 S18 (none, none) (by omega)
    (by rw [hS18_eq]; simp [upd_apply, fin15_eq, fin15_val, hA])
    (by rw [hS18_eq]; simp [upd_apply, fin15_eq, fin15_val, hB])
    (by rw [hS18_eq]; simp [upd_apply, fin15_eq, fin15_val, hBef])
    (by rw [hS18_eq]; simp [upd_apply, fin15_eq, fin15_val])
    (by rw [hS18_eq]; simp [upd_apply, fin15_eq, fin15_val, hSc])
    (by rw [hS18_eq]; simp [upd_apply, fin15_eq, fin15_val])
    (by rw [hS18_eq]; simp [upd_apply, fin15_eq, fin15_val, hUS])
    (by rw [hS18_eq]; simp [upd_apply, fin15_eq, fin15_val, hW])
    (by rw [hS18_eq]; simp [upd_apply, fin15_eq, fin15_val, hWS])
  set S19 := Function.update
    (Function.update
      (Function.update S18 sA [])
      sB (List.replicate W true))
    sOutRev (((List.range W).flatMap fun d => litRowBits W (0 + d) before rest 2 c.2.2).reverse ++ S18 sOutRev)
  have hld2 : redTM.step (cfg (some (.base (.litDone 2))) (none, none) S19) =
      some (cfg (some (.pour sULit sCurDone (.litAdvance 2))) (none, none) S19) := by rw [step_cfg]; rfl
  have hp_d2 := run_pour sULit sCurDone (by decide) (.litAdvance 2) (encodeLiteral c.2.2)
    S19 (none, none) (by simp [S19, hS18_eq, upd_apply, fin15_eq, fin15_val])
  set S20 := Function.update (Function.update S19 sULit []) sCurDone
    ((encodeLiteral c.2.2).reverse ++ S19 sCurDone)
  have hla2 : redTM.step (cfg (some (.base (.litAdvance 2))) (none, none) S20) =
      some (cfg (some (.pour sCurDone sScan .curToBefore)) (none, none) S20) := by rw [step_cfg]; rfl
  have hS20_cd : S20 sCurDone = (encClause c).reverse := by
    simp [S20, S19, hS18_eq, upd_apply, fin15_eq, fin15_val, encClause, List.reverse_append, List.append_assoc]
  have hp_cd := run_pour sCurDone sScan (by decide) .curToBefore (encClause c).reverse
    S20 (none, none) hS20_cd
  set S21 := Function.update (Function.update S20 sCurDone []) sScan
    ((encClause c).reverse.reverse ++ S20 sScan)
  have hctb : redTM.step (cfg (some (.base .curToBefore)) (none, none) S21) =
      some (cfg (some (.pour sScan sBefore .clauseLoop)) (none, none) S21) := by rw [step_cfg]; rfl
  have hS21_sc : S21 sScan = encClause c := by
    simp [S21, S20, S19, hS18_eq, upd_apply, fin15_eq, fin15_val, hSc]
  have hp_sb := run_pour sScan sBefore (by decide) .clauseLoop (encClause c)
    S21 (none, none) hS21_sc
  set S22 := Function.update (Function.update S21 sScan []) sBefore
    ((encClause c).reverse ++ S21 sBefore)
  have hS22_eq : S22 = Function.update
      (Function.update
        (Function.update S sBefore (encClauses (before ++ [c])).reverse)
        sAfter (encClauses rest))
      sOutRev ((clauseBlockBits W before c rest).reverse ++ S sOutRev) := by
    funext k
    have h19 : S19 = Function.update
        (Function.update (Function.update S18 sA []) sB (List.replicate W true))
        sOutRev (((List.range W).flatMap fun d => litRowBits W (0 + d) before rest 2 c.2.2).reverse ++ S18 sOutRev) := rfl
    rw [show S22 = Function.update (Function.update S21 sScan []) sBefore
        ((encClause c).reverse ++ S21 sBefore) from rfl]
    simp only [S21, S20, h19, hS18_eq, upd_apply, fin15_eq, fin15_val]
    fin_cases k <;> simp [fin15_eq, fin15_val, hBef, hSc, hCD, hCR, hU, hUS, hA, hB, encClauses,
      clauseBlockBits, litBlockBits, Nat.zero_add, List.reverse_append, List.append_assoc]
  have hpart1 := ha1.trans ((ReachesIn.step hld1).trans
    (hp_d1.trans ((ReachesIn.step hla1).trans (hd5.trans ((ReachesIn.step hpu2_s).trans hp_u2)))))
  have hpart2 := ha2.trans ((ReachesIn.step hld2).trans
    (hp_d2.trans ((ReachesIn.step hla2).trans (hp_cd.trans ((ReachesIn.step hctb).trans hp_sb)))))
  have htot := hpart1.trans hpart2
  rw [hS22_eq] at htot
  refine htot.mono ?_
  have hB_le_B2 : B ≤ B ^ 2 := by
    calc B = B * 1 := (Nat.mul_one B).symm
      _ ≤ B * B := Nat.mul_le_mul_left B hB1
      _ = B ^ 2 := (pow_two B).symm
  have hB_le_B3 : B ≤ B ^ 3 := by
    calc B ≤ B ^ 2 := hB_le_B2
      _ = B ^ 2 * 1 := (Nat.mul_one _).symm
      _ ≤ B ^ 2 * B := Nat.mul_le_mul_left _ hB1
      _ = B ^ 3 := by ring
  have hW_B2 : W * (65 * B ^ 2) ≤ 65 * B ^ 3 := by
    calc W * (65 * B ^ 2) ≤ B * (65 * B ^ 2) := Nat.mul_le_mul_right _ hBW
      _ = 65 * B ^ 3 := by ring
  have hcl_B : (encClause c).length ≤ B := by
    have : (encClause c).length ≤ (encClauses (c :: rest)).length := by simp [encClauses]
    omega
  simp only [List.length_reverse, List.length_append]
  omega

lemma run_clauseLoop (W B : ℕ) (hB1 : 1 ≤ B) (hBW : W ≤ B) :
    ∀ (after before : List (Literal × Literal × Literal)) (S : Stk) (v : Reg),
      (allLits before).length + (allLits after).length ≤ B →
      (encClauses before).length + (encClauses after).length ≤ B →
      S sBefore = (encClauses before).reverse →
      S sAfter = encClauses after →
      S sScan = [] →
      S sCurDone = [] →
      S sCurRem = [] →
      S sULit = [] →
      S sUSave = [] →
      S sA = [] →
      S sB = List.replicate W true →
      S sW = List.replicate W true →
      S sWScratch = [] →
      ReachesIn (cfg (some (.base .clauseLoop)) v S)
        (cfg (some (.drain sBefore .cleanW)) (none, none)
          (Function.update
            (Function.update
              (Function.update S sBefore (encClauses (before ++ after)).reverse)
              sAfter [])
            sOutRev ((allClausesBits W before after).reverse ++ S sOutRev)))
        (after.length * (250 * B ^ 3) + 1) := by
  intro after
  induction after with
  | nil =>
    intro before S v _ _ hBef hAft _ _ _ _ _ _ _ _ _
    have hs : redTM.step (cfg (some (.base .clauseLoop)) v S) =
        some (cfg (some (.drain sBefore .cleanW)) (none, none) S) := by
      rw [step_cfg]; congr 1
      dsimp only [mkProg, Turing.TM2.stepAux, cfg]
      rw [hAft]; simp only [encClauses, List.flatMap_nil, List.head?_nil, Option.isSome_none,
        cond_false, List.tail_nil]
      exact cfg_eq rfl rfl (fun k => by fin_cases k <;> simp [upd_apply, fin15_eq, fin15_val, hAft, encClauses])
    have heq : Function.update
        (Function.update
          (Function.update S sBefore (encClauses (before ++ [])).reverse)
          sAfter [])
        sOutRev ((allClausesBits W before []).reverse ++ S sOutRev) = S := by
      funext k; fin_cases k <;> simp [upd_apply, fin15_eq, fin15_val, hBef, hAft, encClauses, allClausesBits]
    rw [heq]; exact (ReachesIn.step hs).mono (by simp)
  | cons c rest ih =>
    intro before S v hBall hBenc hBef hAft hSc hCD hCR hU hUS hA hB hW hWS
    have h01 := run_clause_part01 W B hB1 hBW c before rest S v hBall hBenc hBef hAft hSc hCD hCR hU hUS hA hB hW hWS
    have h2 := run_clause_part2 W B hB1 hBW c before rest S hBall hBenc hBef hSc hCD hCR hU hUS hA hB hW hWS
    set S22 := Function.update
      (Function.update
        (Function.update S sBefore (encClauses (before ++ [c])).reverse)
        sAfter (encClauses rest))
      sOutRev ((clauseBlockBits W before c rest).reverse ++ S sOutRev)
    have hBall_next : (allLits (before ++ [c])).length + (allLits rest).length ≤ B := by
      have : (allLits (before ++ [c])).length + (allLits rest).length =
          (allLits before).length + (allLits (c :: rest)).length := by
        simp [allLits, clauseLits]; omega
      omega
    have hBenc_next : (encClauses (before ++ [c])).length + (encClauses rest).length ≤ B := by
      have : (encClauses (before ++ [c])).length + (encClauses rest).length =
          (encClauses before).length + (encClauses (c :: rest)).length := by
        simp [encClauses]; omega
      omega
    have hrec := ih (before ++ [c]) S22 (none, none) hBall_next hBenc_next
      (by simp [S22, upd_apply, fin15_eq, fin15_val])
      (by simp [S22, upd_apply, fin15_eq, fin15_val])
      (by simp [S22, upd_apply, fin15_eq, fin15_val, hSc])
      (by simp [S22, upd_apply, fin15_eq, fin15_val, hCD])
      (by simp [S22, upd_apply, fin15_eq, fin15_val, hCR])
      (by simp [S22, upd_apply, fin15_eq, fin15_val, hU])
      (by simp [S22, upd_apply, fin15_eq, fin15_val, hUS])
      (by simp [S22, upd_apply, fin15_eq, fin15_val, hA])
      (by simp [S22, upd_apply, fin15_eq, fin15_val, hB])
      (by simp [S22, upd_apply, fin15_eq, fin15_val, hW])
      (by simp [S22, upd_apply, fin15_eq, fin15_val, hWS])
    have hfin : Function.update
          (Function.update
            (Function.update S22 sBefore (encClauses ((before ++ [c]) ++ rest)).reverse)
            sAfter [])
          sOutRev ((allClausesBits W (before ++ [c]) rest).reverse ++ S22 sOutRev) =
        Function.update
          (Function.update
            (Function.update S sBefore (encClauses (before ++ c :: rest)).reverse)
            sAfter [])
          sOutRev ((allClausesBits W before (c :: rest)).reverse ++ S sOutRev) := by
      funext k
      by_cases hko : k = sOutRev
      · subst hko
        simp [S22, upd_apply, fin15_eq, fin15_val, allClausesBits, List.reverse_append, List.append_assoc]
      · fin_cases k <;> simp [S22, upd_apply, fin15_eq, fin15_val, List.append_assoc] at hko ⊢
    rw [hfin] at hrec
    refine ((h01.trans h2).trans hrec).mono ?_
    simp only [List.length_cons]
    have hsucc : (rest.length + 1) * (250 * B ^ 3) = rest.length * (250 * B ^ 3) + 250 * B ^ 3 := by
      ring
    omega

/-!  Section 8: Full polynomial-time execution and main theorem -/

lemma polyTime_reduce : PolyTime encodeThreeCNF encodeTriInstance reduce := by
  let poly : Polynomial ℕ := Polynomial.C 400 * (Polynomial.X + 1) ^ 4
  have hrun : ∀ φ : ThreeCNF,
      ReachesIn (Turing.initList redTM (encodeThreeCNF φ))
        (Turing.haltList redTM (encodeTriInstance (reduce φ)))
        (poly.eval (encodeThreeCNF φ).length) := by
    intro φ
    let m := φ.clauses.length
    let W := 3 * m + 1
    let L := (encodeThreeCNF φ).length
    let B := L + 1
    have hB1 : 1 ≤ B := by omega
    have hdel_len : ∀ bs : List Bool, (delimit bs).length = 2 * bs.length + 1 := by
      intro bs; induction bs with
      | nil => rfl
      | cons _ _ ih' => simp [delimit, ih']; omega
    have hL_eq : L = (encodeNat φ.numVars).length + (encClauses φ.clauses).length := by
      unfold L encodeThreeCNF encClauses encClause
      rw [List.length_append]
    have hnv_le : (Nat.bits φ.numVars).length ≤ L := by
      have : (encodeNat φ.numVars).length = 2 * (Nat.bits φ.numVars).length + 1 := hdel_len _
      omega
    have henc_le : (encClauses φ.clauses).length ≤ L := by omega
    have hm_le : 6 * m ≤ (encClauses φ.clauses).length := by
      have hgen : ∀ cs : List (Literal × Literal × Literal), 6 * cs.length ≤ (encClauses cs).length := by
        intro cs; induction cs with
        | nil => simp [encClauses]
        | cons c rest ih =>
          have h1 : encClauses (c :: rest) = encClause c ++ encClauses rest := rfl
          rw [h1, List.length_cons, List.length_append]
          have hc_len : 6 ≤ (encClause c).length := by
            simp only [encClause, encodeLiteral, encodeNat, List.length_append, List.length_cons,
              hdel_len]
            omega
          omega
      exact hgen φ.clauses
    have hBW : W ≤ B := by omega
    have hBall : (allLits ([] : List (Literal × Literal × Literal))).length +
        (allLits φ.clauses).length ≤ B := by
      have h0 : (allLits ([] : List (Literal × Literal × Literal))).length = 0 := rfl
      rw [h0, length_allLits]; omega
    have hBenc : (encClauses ([] : List (Literal × Literal × Literal))).length +
        (encClauses φ.clauses).length ≤ B := by
      have h0 : (encClauses ([] : List (Literal × Literal × Literal))).length = 0 := rfl
      rw [h0]; omega
    -- Initial stack configuration
    let S0 : Stk := fun k => if k = sInp then encodeThreeCNF φ else []
    have hS0_eq : ∀ k : Fin 15, S0 k = if k.val = 0 then encodeThreeCNF φ else [] := by
      intro k; dsimp only [S0]
      by_cases h1 : k = sInp
      · subst h1; rfl
      · have h2 : k.val ≠ 0 := fun hv => h1 (Fin.ext hv)
        simp [h1, h2]
    have hinit : Turing.initList redTM (encodeThreeCNF φ) = cfg (some (.base .start)) (none, none) S0 := by
      rfl
    -- Phase 0: start -> drainDelim numVars -> readClause
    have hs0 : redTM.step (cfg (some (.base .start)) (none, none) S0) =
        some (cfg (some (.drainDelim sInp none .readClause)) (none, none) S0) := by
      rw [step_cfg]; rfl
    have hS0_inp : S0 sInp = delimit (Nat.bits φ.numVars) ++ encClauses φ.clauses := by
      simp only [hS0_eq, Fin.val_zero, ↓reduceIte, encodeThreeCNF, encodeNat, encClauses]
      congr 1
    rcases run_drainDelim_none sInp .readClause (Nat.bits φ.numVars) (encClauses φ.clauses)
        S0 (none, none) hS0_inp with ⟨v0, hd0⟩
    set S1 := Function.update S0 sInp (encClauses φ.clauses)
    -- Phase 1: readClauses
    rcases run_readClauses φ.clauses S1 v0 (by simp [S1, upd_apply, fin15_eq, fin15_val]) with ⟨v1, hrc⟩
    set S2 := Function.update
      (Function.update
        (Function.update
          (Function.update
            (Function.update S1 sInp [])
            sM (List.replicate m true ++ S1 sM))
          sW (List.replicate W true ++ S1 sW))
        sScan [])
      sAfter ((S1 sScan).reverse ++ encClauses φ.clauses ++ S1 sAfter)
    -- Phase 2: hdrLoop 0, 1, 2
    have hhdr0 := run_hdrLoop 0 W m S2 v1
      (by simp [S2, S1, hS0_eq, upd_apply, fin15_eq, fin15_val]) (by simp [S2, S1, hS0_eq, upd_apply, fin15_eq, fin15_val])
      (by simp [S2, S1, hS0_eq, upd_apply, fin15_eq, fin15_val]) (by simp [S2, upd_apply, fin15_eq, fin15_val])
    set S3 := Function.update S2 sOutRev
      ((unary (m * (W * 3))).reverse ++ S2 sOutRev)
    have hhn0 : redTM.step (cfg (some (.base (.hdrNext 0))) (none, none) S3) =
        some (cfg (some (.base (.hdrLoop 1))) (none, none) S3) := by rw [step_cfg]; rfl
    have hhdr1 := run_hdrLoop 1 W m S3 (none, none)
      (by simp [S3, S2, S1, hS0_eq, upd_apply, fin15_eq, fin15_val]) (by simp [S3, S2, S1, hS0_eq, upd_apply, fin15_eq, fin15_val])
      (by simp [S3, S2, S1, hS0_eq, upd_apply, fin15_eq, fin15_val]) (by simp [S3, S2, upd_apply, fin15_eq, fin15_val])
    set S4 := Function.update S3 sOutRev
      ((unary (m * (W * 3))).reverse ++ S3 sOutRev)
    have hhn1 : redTM.step (cfg (some (.base (.hdrNext 1))) (none, none) S4) =
        some (cfg (some (.base (.hdrLoop 2))) (none, none) S4) := by rw [step_cfg]; rfl
    have hhdr2 := run_hdrLoop 2 W m S4 (none, none)
      (by simp [S4, S3, S2, S1, hS0_eq, upd_apply, fin15_eq, fin15_val]) (by simp [S4, S3, S2, S1, hS0_eq, upd_apply, fin15_eq, fin15_val])
      (by simp [S4, S3, S2, S1, hS0_eq, upd_apply, fin15_eq, fin15_val]) (by simp [S4, S3, S2, upd_apply, fin15_eq, fin15_val])
    set S5 := Function.update S4 sOutRev
      ((unary (m * (W * 1))).reverse ++ S4 sOutRev)
    have hhn2 : redTM.step (cfg (some (.base (.hdrNext 2))) (none, none) S5) =
        some (cfg (some (.drain sM .copyWtoB)) (none, none) S5) := by rw [step_cfg]; rfl
    have hdrM := run_drain sM .copyWtoB (List.replicate m true) S5 (none, none)
      (by simp [S5, S4, S3, S2, S1, hS0_eq, upd_apply, fin15_eq, fin15_val])
    set S6 := Function.update S5 sM []
    have hcopy := run_copyWtoB W S6 (none, none)
      (by simp [S6, S5, S4, S3, S2, S1, hS0_eq, upd_apply, fin15_eq, fin15_val])
      (by simp [S6, S5, S4, S3, S2, S1, hS0_eq, upd_apply, fin15_eq, fin15_val])
      (by simp [S6, S5, S4, S3, S2, S1, hS0_eq, upd_apply, fin15_eq, fin15_val])
    set S7 := Function.update S6 sB (List.replicate W true)
    -- Phase 3: clauseLoop
    have hcl := run_clauseLoop W B hB1 hBW φ.clauses [] S7 (none, none) hBall hBenc
      (by simp [S7, S6, S5, S4, S3, S2, S1, hS0_eq, upd_apply, fin15_eq, fin15_val, encClauses])
      (by simp [S7, S6, S5, S4, S3, S2, S1, hS0_eq, upd_apply, fin15_eq, fin15_val])
      (by simp [S7, S6, S5, S4, S3, S2, upd_apply, fin15_eq, fin15_val])
      (by simp [S7, S6, S5, S4, S3, S2, S1, hS0_eq, upd_apply, fin15_eq, fin15_val])
      (by simp [S7, S6, S5, S4, S3, S2, S1, hS0_eq, upd_apply, fin15_eq, fin15_val])
      (by simp [S7, S6, S5, S4, S3, S2, S1, hS0_eq, upd_apply, fin15_eq, fin15_val])
      (by simp [S7, S6, S5, S4, S3, S2, S1, hS0_eq, upd_apply, fin15_eq, fin15_val])
      (by simp [S7, S6, S5, S4, S3, S2, S1, hS0_eq, upd_apply, fin15_eq, fin15_val])
      (by simp [S7, upd_apply, fin15_eq, fin15_val])
      (by simp [S7, S6, S5, S4, S3, S2, S1, hS0_eq, upd_apply, fin15_eq, fin15_val])
      (by simp [S7, S6, S5, S4, S3, S2, S1, hS0_eq, upd_apply, fin15_eq, fin15_val])
    set S8 := Function.update
      (Function.update
        (Function.update S7 sBefore (encClauses ([] ++ φ.clauses)).reverse)
        sAfter [])
      sOutRev ((allClausesBits W [] φ.clauses).reverse ++ S7 sOutRev)
    -- Phase 4: cleanup -> revOut -> done -> halt
    have hclBef := run_drain sBefore .cleanW (encClauses φ.clauses).reverse S8 (none, none)
      (by simp [S8, upd_apply, fin15_eq, fin15_val])
    set S9 := Function.update S8 sBefore []
    have hcw : redTM.step (cfg (some (.base .cleanW)) (none, none) S9) =
        some (cfg (some (.drain sW .cleanB)) (none, none) S9) := by rw [step_cfg]; rfl
    have hclW := run_drain sW .cleanB (List.replicate W true) S9 (none, none)
      (by simp [S9, S8, S7, S6, S5, S4, S3, S2, S1, hS0_eq, upd_apply, fin15_eq, fin15_val])
    set S10 := Function.update S9 sW []
    have hcb : redTM.step (cfg (some (.base .cleanB)) (none, none) S10) =
        some (cfg (some (.drain sB .revOut)) (none, none) S10) := by rw [step_cfg]; rfl
    have hclB := run_drain sB .revOut (List.replicate W true) S10 (none, none)
      (by simp [S10, S9, S8, S7, upd_apply, fin15_eq, fin15_val])
    set S11 := Function.update S10 sB []
    have hro : redTM.step (cfg (some (.base .revOut)) (none, none) S11) =
        some (cfg (some (.pour sOutRev sOut .done)) (none, none) S11) := by rw [step_cfg]; rfl
    have hS11_outRev : S11 sOutRev = (targetBits φ).reverse := by
      simp [S11, S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, hS0_eq, upd_apply, fin15_eq, fin15_val]
      unfold targetBits
      dsimp only [m, W]
      have hmul : φ.clauses.length * ((3 * φ.clauses.length + 1) * 3) =
          3 * φ.clauses.length * (3 * φ.clauses.length + 1) := by ring
      rw [hmul]
      simp only [List.reverse_append, List.append_assoc, List.append_nil]
    have hpout := run_pour sOutRev sOut (by decide) .done (targetBits φ).reverse
      S11 (none, none) hS11_outRev
    set S12 := Function.update (Function.update S11 sOutRev []) sOut
      ((targetBits φ).reverse.reverse ++ S11 sOut)
    have hdone : redTM.step (cfg (some (.base .done)) (none, none) S12) =
        some (cfg none (none, none) S12) := by
      rw [step_cfg]; rfl
    have hhalt : cfg none (none, none) S12 = Turing.haltList redTM (encodeTriInstance (reduce φ)) := by
      rw [encodeTriInstance_reduce]
      unfold Turing.haltList cfg
      congr 1
      funext k
      dsimp only [redTM]
      fin_cases k <;> (simp [S12, S11, S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, hS0_eq,
        upd_apply, fin15_eq, fin15_val]; try rfl)
    -- Compose all phases
    have h_p01 := ((ReachesIn.step hs0).trans hd0).trans hrc
    have h_p2a := ((hhdr0.trans (ReachesIn.step hhn0)).trans hhdr1).trans
      (((ReachesIn.step hhn1).trans hhdr2).trans (ReachesIn.step hhn2))
    have h_p2b := (hdrM.trans hcopy).trans hcl
    have h_p4a := ((hclBef.trans (ReachesIn.step hcw)).trans hclW).trans
      (((ReachesIn.step hcb).trans hclB).trans (ReachesIn.step hro))
    have h_p4b := hpout.trans (ReachesIn.step hdone)
    have hall := (((h_p01.trans h_p2a).trans h_p2b).trans h_p4a).trans h_p4b
    rw [hinit, ← hhalt]
    refine hall.mono ?_
    -- Bound total steps by poly.eval L = 400 * (L + 1) ^ 4 = 400 * B ^ 4
    have hpoly : poly.eval L = 400 * B ^ 4 := by
      simp [poly, B]
    rw [hpoly]
    have htarget_len : (targetBits φ).length ≤ 10 * B ^ 4 := by
      rw [← encodeTriInstance_reduce]
      unfold encodeTriInstance reduce matrixBits unary
      dsimp only
      have hmb : ((List.finRange (3 * φ.clauses.length * (3 * φ.clauses.length + 1))).flatMap fun i =>
          (List.finRange (3 * φ.clauses.length * (3 * φ.clauses.length + 1))).map fun j =>
            decide (redMatrix φ i j = 1)).length =
          (3 * m * W) * (3 * m * W) := by
        simp [m, W, List.length_flatMap, List.sum_replicate]
      simp only [List.length_append, List.length_replicate, List.length_singleton, hmb]
      have h3mW : 3 * m * W ≤ B ^ 2 := by
        calc 3 * m * W ≤ B * B := Nat.mul_le_mul (by omega) hBW
          _ = B ^ 2 := (pow_two B).symm
      have hmW : m * W ≤ B ^ 2 := by
        calc m * W ≤ 3 * m * W := Nat.mul_le_mul_right W (by omega)
          _ ≤ B ^ 2 := h3mW
      have hsq : (3 * m * W) * (3 * m * W) ≤ B ^ 4 := by
        calc (3 * m * W) * (3 * m * W) ≤ B ^ 2 * B ^ 2 := Nat.mul_le_mul h3mW h3mW
          _ = B ^ 4 := by ring
      have hB2_le : B ^ 2 ≤ B ^ 4 := by
        have h1 : 1 ≤ B ^ 2 := one_le_pow₀ hB1
        calc B ^ 2 = B ^ 2 * 1 := (Nat.mul_one _).symm
          _ ≤ B ^ 2 * B ^ 2 := Nat.mul_le_mul_left _ h1
          _ = B ^ 4 := by ring
      have h1_le : 1 ≤ B ^ 4 := one_le_pow₀ hB1
      dsimp only [m, W] at h3mW hmW hsq ⊢
      omega
    have hB_le_B2 : B ≤ B ^ 2 := by
      calc B = B * 1 := (Nat.mul_one B).symm
        _ ≤ B * B := Nat.mul_le_mul_left B hB1
        _ = B ^ 2 := (pow_two B).symm
    have hB2_le_B4 : B ^ 2 ≤ B ^ 4 := by
      have h1 : 1 ≤ B ^ 2 := one_le_pow₀ hB1
      calc B ^ 2 = B ^ 2 * 1 := (Nat.mul_one _).symm
        _ ≤ B ^ 2 * B ^ 2 := Nat.mul_le_mul_left _ h1
        _ = B ^ 4 := by ring
    have hB_le_B4 : B ≤ B ^ 4 := le_trans hB_le_B2 hB2_le_B4
    have h1_le_B4 : 1 ≤ B ^ 4 := one_le_pow₀ hB1
    have hhdr_b : m * (2 * W + 3) ≤ 5 * B ^ 2 := by
      calc m * (2 * W + 3) ≤ B * (5 * B) := Nat.mul_le_mul (by omega) (by omega)
        _ = 5 * B ^ 2 := by ring
    have hcl_b : m * (250 * B ^ 3) ≤ 250 * B ^ 4 := by
      calc m * (250 * B ^ 3) ≤ B * (250 * B ^ 3) := Nat.mul_le_mul_right _ (by omega)
        _ = 250 * B ^ 4 := by ring
    have hS1_sc : (S1 sScan).length = 0 := by simp [S1, hS0_eq, upd_apply, fin15_eq, fin15_val]
    simp only [List.length_replicate, List.length_reverse, hS1_sc]
    dsimp only [m, W] at hhdr_b hcl_b hBW hm_le ⊢
    omega
  refine ⟨⟨⟨redTM, Equiv.refl Bool, Equiv.refl Bool⟩, poly, ?_⟩, ?_⟩
  · intro φ
    have h := hrun φ
    refine ⟨⟨Classical.choose h, ?_⟩, (Classical.choose_spec h).1⟩
    have hEqIn : Turing.initList redTM (List.map (Equiv.refl Bool).invFun (encodeThreeCNF φ)) =
        Turing.initList redTM (encodeThreeCNF φ) :=
      congrArg (Turing.initList redTM) (List.map_id (encodeThreeCNF φ))
    have hEqOut : Turing.haltList redTM (List.map (Equiv.refl Bool).invFun (encodeTriInstance (reduce φ))) =
        Turing.haltList redTM (encodeTriInstance (reduce φ)) :=
      congrArg (Turing.haltList redTM) (List.map_id (encodeTriInstance (reduce φ)))
    change (flip bind redTM.step)^[Classical.choose h]
      (some (Turing.initList redTM (List.map (Equiv.refl Bool).invFun (encodeThreeCNF φ)))) =
      some (Turing.haltList redTM (List.map (Equiv.refl Bool).invFun (encodeTriInstance (reduce φ))))
    rw [hEqIn, hEqOut]
    exact (Classical.choose_spec h).2
  · intro k
    change Finite Bool
    infer_instance

end OMA.P_mo_261128_c3

theorem OMA.solution : type_of% @OMA.S_mo_261128_c3.main :=
  ⟨OMA.P_mo_261128_c3.reduce,
    OMA.P_mo_261128_c3.polyTime_reduce,
    OMA.P_mo_261128_c3.satisfiable_iff_hasTriangularAtLeast⟩

