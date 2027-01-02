import OMAStatements.S_oeis_a222777_c2
import Mathlib

section
open Finset OMA.S_oeis_a222777_c2

/-! The count is organised as in the former edition (statements/oeis-a222777.lean and its merged
proof proofs/oeis-a222777.lean upstream): a cell with `d` blocked colours takes one of the `k - d`
free introduced colours, or the next new colour. `T` and the closed forms `F_all` are that
edition's. Here the places are filled one at a time, and the count is of the arrays themselves. -/

def T (k d : ℕ) (g : ℕ → ℤ) :=
  ((k-d:ℕ):ℤ)*g k + if k < 7 then g (k+1) else 0

/-- Completions by `n` further full rows, starting from `k` colours (rows of index at least 2). -/
def F : ℕ → ℕ → ℤ
  | 0,_ => 1
  | n+1,k => T k 2 fun j => T j 2 (F n)

lemma F_all (n : ℕ) :
    F n 7 = 25 ^ n ∧ F n 6 = 25 ^ n ∧ 2 * F n 5 = 9 ^ n + 25 ^ n ∧
    6 * F n 4 = 2 * 4 ^ n + 3 * 9 ^ n + 25 ^ n ∧
    24 * F n 3 = 9 + 8 * 4 ^ n + 6 * 9 ^ n + 25 ^ n := by
  induction n with
  | zero => norm_num [F]
  | succ n ih =>
    obtain ⟨h7, h6, h5, h4, h3⟩ := ih
    simp only [F, T, pow_succ]
    norm_num
    refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

/-- The sum of `g (number of colours)` over the valid fillings of the first `m` places. -/
def W : ℕ → (ℕ → ℤ) → ℤ
  | 0, g => g 0
  | m+1, g => W m fun k => T k (min (m/2) 2) g

/-- The valid fillings of the first `m` places in row-major order. -/
def A (m : ℕ) : Finset (Fin m → Fin 7) :=
  {s | ∀ p, (∀ q < p, q.1+4 = p.1 ∨ q.1+1+p.1%2*2 = p.1 → s q ≠ s p) ∧
    ∀ c < s p, ∃ q < p, s q = c}

lemma sum_A (m : ℕ) : ∀ g : ℕ → ℤ, ∑ s ∈ A m, g #(univ.image s) = W m g := by
  induction m with
  | zero => intro g; simp [A, W]
  | succ m ih =>
    intro g
    rw [W, ← ih, ← Fintype.sum_ite_mem (A (m+1)), ← Fintype.sum_ite_mem (A m),
      ← (Fin.snocEquiv fun _ => Fin 7).sum_comp, Fintype.sum_prod_type_right]
    refine sum_congr rfl fun s _ => ?_
    have mem (c : Fin 7) : Fin.snoc s c ∈ A (m+1) ↔ s ∈ A m ∧
        (∀ q : Fin m, q.1+4 = m ∨ q.1+1+m%2*2 = m → s q ≠ c) ∧ ∀ d < c, ∃ q, s q = d := by
      simp [A, Fin.forall_fin_succ' (n := m), Fin.exists_fin_succ' (n := m), Fin.castSucc_lt_last, (Fin.castSucc_lt_last _).not_gt]
    have img (c : Fin 7) : univ.image (Fin.snoc s c : Fin (m+1) → Fin 7) = insert c (univ.image s) := by
      ext; simp [Fin.exists_fin_succ', or_comm, eq_comm]
    simp only [Fin.snocEquiv, Equiv.coe_fn_mk, mem, img]
    split_ifs with hs
    swap
    · simp [hs]
    simp only [hs, true_and]
    replace hs := (mem_filter_univ _).1 hs
    set I := univ.image s with hI
    have key (c : Fin 7) : c ∈ I ↔ c.1 < #I := by
      have low : ∀ a ∈ I, ∀ b ≤ a, b ∈ I := by
        intro a ha b hb
        rcases hb.lt_or_eq with h | rfl
        · obtain ⟨p, -, rfl⟩ := mem_image.1 ha
          obtain ⟨q, -, hq⟩ := (hs p).2 b h
          exact mem_image.2 ⟨q, mem_univ _, hq⟩
        · exact ha
      constructor
      · intro h
        have := card_le_card (s := Iic c) (t := I) fun b hb => low c h b (mem_Iic.1 hb)
        simp at this; omega
      · refine fun h => by_contra fun hc => ?_
        have := card_le_card (s := I) (t := Iio c) fun a ha =>
          mem_Iio.2 (lt_of_not_ge fun hca => hc (low a ha c hca))
        simp at this; omega
    set S : Finset (Fin m) := {q | q.1+4 = m ∨ q.1+1+m%2*2 = m} with hS
    have hB : #(S.image s) = min (m/2) 2 := by
      have e : S.image (fun q => q.1/2) = Ico (m/2-2) (m/2) := by
        ext r
        simp [hS]
        constructor
        · rintro ⟨q, h, rfl⟩; omega
        · intro h; exact ⟨⟨2*r+(m+m/2-r)%2, by omega⟩, by dsimp; omega, by dsimp; omega⟩
      rw [card_image_of_injOn, ← card_image_of_injOn (f := fun q : Fin m => q.1/2), e, Nat.card_Ico]
      · omega
      · intro a ha b hb h
        simp [hS] at ha hb h
        exact Fin.ext (by omega)
      · intro a ha b hb h
        simp [hS] at ha hb
        rcases lt_trichotomy a.1 b.1 with l | l | l
        · exact absurd h ((hs b).1 a l (by omega))
        · exact Fin.ext l
        · exact absurd h.symm ((hs a).1 b l (by omega))
    have BI : S.image s ⊆ I := image_subset_image (subset_univ _)
    have k7 := card_finset_fin_le I
    have e (c : Fin 7) : (if (∀ q : Fin m, q.1+4 = m ∨ q.1+1+m%2*2 = m → s q ≠ c) ∧ ∀ d < c, ∃ q, s q = d
        then g #(insert c I) else 0) =
        (if c ∈ I \ S.image s then g #I else 0) + (if c.1 = #I then g (#I+1) else 0) := by
      have h1 : (∀ q : Fin m, q.1+4 = m ∨ q.1+1+m%2*2 = m → s q ≠ c) ↔ c ∉ S.image s := by simp [hS]
      have h2 : (∀ d < c, ∃ q, s q = d) ↔ c.1 ≤ #I := by
        have : ∀ d, (∃ q, s q = d) ↔ d.1 < #I := fun d => by rw [← key]; simp [hI]
        simp only [this]
        refine ⟨fun h => not_lt.1 fun l => ?_, fun h d (l : d.1 < c.1) => by omega⟩
        exact lt_irrefl _ (h ⟨#I, by omega⟩ l)
      simp only [h1, h2]
      rcases lt_trichotomy c.1 #I with h | h | h
      · simp [h.le, h.ne, (key c).2 h]
      · have hc : c ∉ I := by rw [key]; omega
        have hc' : c ∉ S.image s := fun x => hc (BI x)
        simp [h, hc, hc']
      · have hc : c ∉ I := by rw [key]; omega
        simp [h.not_ge, h.ne', hc]
    rw [sum_congr rfl fun c _ => e c, sum_add_distrib, sum_ite_mem, univ_inter, sum_const,
      card_sdiff_of_subset BI, hB, Fin.sum_univ_eq_sum_range (fun c => if c = #I then g (#I+1) else 0),
      sum_ite_eq']
    simp [T]

lemma rows (t : ℕ) : ∀ j, W ((t+3)*2) (F j) = W 6 (F (t+j)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    intro j
    rw [show t+1+j = t+(j+1) by ring, ← ih, show (t+1+3)*2 = (t+3)*2+1+1 by ring, W, W,
      show min ((t+3)*2/2) 2 = 2 by omega, show min (((t+3)*2+1)/2) 2 = 2 by omega]
    rfl

lemma coeff_eq (n : ℕ) (hn : n ≠ 0) : coeff n = W (n*2) (F 0) := by
  set E := (Equiv.curry (Fin n) (Fin 2) (Fin 7)).symm.trans (finProdFinEquiv.arrowCongr (.refl _)) with hE
  have e : {x : Fin n → Fin 2 → Fin 7 // Good x} ≃ A (n*2) :=
    Equiv.subtypeEquiv E fun x => by
      have hx (i j) : E x (finProdFinEquiv (i,j)) = x i j := by simp [hE]
      simp only [A, mem_filter_univ, Good, ← finProdFinEquiv.forall_congr_right,
        ← finProdFinEquiv.exists_congr_right, Prod.forall, Prod.exists, Fin.lt_def, finProdFinEquiv_apply_val, hx]
      constructor
      · rintro ⟨h1, h2⟩ i j
        have := j.isLt
        refine ⟨fun i' j' _ hd => h1 _ _ _ _ ?_, fun c hc => ?_⟩
        · have := j'.isLt
          unfold Nat.dist; omega
        · obtain ⟨i', j', h, hv⟩ := h2 i j c hc
          unfold pos at h
          exact ⟨i', j', by omega, hv⟩
      · intro h
        refine ⟨fun i i' j j' hd e => ?_, fun i j c hc => ?_⟩
        · have := j.isLt
          have := j'.isLt
          unfold Nat.dist at hd
          rcases lt_trichotomy (j.1+2*i.1) (j'.1+2*i'.1) with l | l | l
          · exact (h i' j').1 i j l (by omega) e
          · omega
          · exact (h i j).1 i' j' l (by omega) e.symm
        · obtain ⟨i', j', l, hv⟩ := (h i j).2 c hc
          exact ⟨i', j', by unfold pos; omega, hv⟩
  rw [coeff, if_neg hn, Nat.card_congr e, ← sum_A]
  simp [F]

theorem OMA.solution : type_of% @OMA.S_oeis_a222777_c2.main := by
  have h (t : ℕ) : 4*coeff (t+3) = 9 + 32*4^t + 60*9^t + 35*25^t := by
    have e : W 6 (F t) = 6*F t 3 + 18*F t 4 + 9*F t 5 + F t 6 := by simp [W, T]; ring
    obtain ⟨_, h6, h5, h4, h3⟩ := F_all t
    rw [coeff_eq _ (by omega), rows, add_zero, e]; linarith
  refine ⟨fun m => ?_, fun t => by simp [h, pow_add, pow_mul]; ring⟩
  have a : coeff 1 = 2 := by rw [coeff_eq 1 one_ne_zero]; rfl
  have b : coeff 2 = 7 := by rw [coeff_eq 2 two_ne_zero]; rfl
  obtain _|_|_|_|_|_|_|t := m
  rotate_left 7
  · have h1 := h (t+1)
    have h2 := h (t+2)
    have h3 := h (t+3)
    have h4 := h (t+4)
    simp only [pow_succ] at h1 h2 h3 h4
    simp [shift,numerator]
    linarith [h t]
  all_goals
    have c := h 0
    have d := h 1
    have e := h 2
    have f := h 3
    norm_num [shift,numerator,
      show coeff 0=0 from rfl,a,b] at c d e f ⊢ <;> omega

end
