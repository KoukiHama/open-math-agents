import OMAStatements.S_oeis_a000425

-- This proof uses permutation bijections from commit 2cba2303ff9b83791d9577e12c977af976bb24ef.

namespace A425W

open Finset Equiv OMA.S_oeis_a000425

/-- Fixing one value of a permutation leaves a permutation of the smaller board. -/
theorem remove_card {n : ℕ} (r c : Fin (n+1)) (F : Fin (n+1) → Fin (n+1) → Prop)
    [DecidableRel F] :
    (univ.filter (fun p : Perm (Fin (n+1)) => p r = c ∧ ∀ i, i ≠ r → ¬ F i (p i))).card =
    (univ.filter (fun q : Perm (Fin n) => ∀ i, ¬ F (r.succAbove i) (c.succAbove (q i)))).card := by
  symm
  refine card_bij (fun q _ => (finSuccEquiv' r).trans (q.optionCongr.trans (finSuccEquiv' c).symm))
    (fun q hq => by simpa [Fin.forall_iff_succAbove r, Fin.succAbove_ne] using hq)
    (fun q _ q' _ h => Equiv.ext fun j => by simpa using DFunLike.congr_fun h (r.succAbove j))
    fun p hp => ?_
  obtain ⟨q, rfl⟩ : ∃ q : Perm (Fin n),
      (finSuccEquiv' r).trans (q.optionCongr.trans (finSuccEquiv' c).symm) = p :=
    ⟨removeNone ((finSuccEquiv' r).symm.trans (p.trans (finSuccEquiv' c))),
      Equiv.ext fun x => by simp [(mem_filter.1 hp).2.1]⟩
  exact ⟨q, by simpa [Fin.forall_iff_succAbove r, Fin.succAbove_ne] using hp, rfl⟩

abbrev Bd {m : ℕ} (x v : Fin m) : Prop := (v : ℕ) = x ∨ (v : ℕ) + 1 = x

def U (m : ℕ) : ℕ := (univ.filter (fun e : Perm (Fin m) => ∀ x, ¬ Bd x (e x))).card

/-- Row `k` takes a column satisfying `S`, all other rows avoid the board. -/
def N (m : ℕ) (k : Fin m) (S : Fin m → Prop) [DecidablePred S] : ℕ :=
  (univ.filter (fun e : Perm (Fin m) => S (e k) ∧ ∀ x, x ≠ k → ¬ Bd x (e x))).card

theorem N_add {m : ℕ} (k : Fin m) (S A B : Fin m → Prop) [DecidablePred S] [DecidablePred A]
    [DecidablePred B] (h : ∀ v, S v ↔ A v ∨ B v) (d : ∀ v, A v → ¬ B v) :
    N m k S = N m k A + N m k B := by
  unfold N
  rw [← card_union_of_disjoint (disjoint_filter.2 fun e _ a b => d _ a.1 b.1), ← filter_or]
  simp only [h, or_and_right]

theorem N_U {m : ℕ} (k : Fin m) : N m k (fun v => ¬ Bd k v) = U m :=
  congrArg card (filter_congr fun e _ => and_forall_ne (p := fun x => ¬ Bd x (e x)) k)

theorem T_split {m : ℕ} (k : Fin m) :
    N m k (Bd k) = N m k (· = k) + N m k (fun v => (v : ℕ) + 1 = k) :=
  N_add k _ _ _ (fun v => by simp [Bd, Fin.ext_iff]) fun v h => by simp [h]

def E (m : ℕ) : ℕ := ∑ k : Fin m, N m k (Bd k)

theorem rem {n : ℕ} (r c : Fin (n+1)) (j : Fin n) (S : Fin n → Prop) [DecidablePred S]
    (h : ∀ x v, Bd (r.succAbove x) (c.succAbove v) ↔ if x = j then ¬ S v else Bd x v) :
    N (n+1) r (· = c) = N n j S := by
  refine (remove_card r c Bd).trans (congrArg card (filter_congr fun q _ => ?_))
  refine (and_forall_ne j).symm.trans ?_
  simp +contextual [h]

theorem contr_row {m : ℕ} (k : Fin m) (e : Perm (Fin m)) :
    (∀ x : Fin (m+1), ¬ Bd x (Perm.decomposeFin.symm ((e k).succ, e) x)) ↔
      (k : ℕ) ≠ 0 ∧ ∀ x, x ≠ k → ¬ Bd x (e x) := by
  have h (y : Fin m) : ¬ Bd y.succ (Perm.decomposeFin.symm ((e k).succ, e) y.succ) ↔
      (y = k → (k : ℕ) ≠ 0) ∧ (y ≠ k → ¬ Bd y (e y)) := by
    rw [Perm.decomposeFin_symm_apply_succ]
    by_cases hy : y = k
    · subst hy; simp [Bd]
    · rw [swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (by simpa)]
      simp [Bd, hy]
  rw [Fin.forall_fin_succ, forall_congr' h, forall_and, forall_eq]
  simp [Bd]

/-- The decomposition of a permutation at zero marks the row where its smaller
permutation may violate the board condition. -/
theorem contr (m : ℕ) : U (m+1) = ∑ k : Fin m, if (k : ℕ) = 0 then 0 else N m k (fun _ => True) := by
  have h (e : Perm (Fin m)) :
      (∑ c : Fin (m+1), if ∀ x, ¬ Bd x (Perm.decomposeFin.symm (c, e) x) then 1 else 0) =
      ∑ k : Fin m, if (k : ℕ) ≠ 0 ∧ ∀ x, x ≠ k → ¬ Bd x (e x) then 1 else 0 := by
    rw [Fin.sum_univ_succ, if_neg fun h => h 0 (by simp [Bd]), zero_add, ← Equiv.sum_comp e]
    simp only [contr_row]
  rw [U, card_filter, ← Perm.decomposeFin.symm.sum_comp, Fintype.sum_prod_type_right,
    sum_congr rfl fun e _ => h e, sum_comm]
  refine sum_congr rfl fun k _ => ?_
  split_ifs with hk <;> simp [N, hk]

theorem recA (n : ℕ) : U (n+2) + U n = n * U (n+1) + E (n+1) := by
  have h (j : Fin (n+1)) : N (n+1) j (fun _ => True) = U (n+1) + N (n+1) j (Bd j) := by
    rw [← N_U j]
    exact N_add j _ _ _ (fun _ => (iff_true_intro (em' _)).symm) fun _ => id
  have hz : N (n+1) 0 (Bd 0) = U n := by
    refine Eq.trans ?_ ((remove_card (n := n) 0 0 Bd).trans (by simp [U, Bd]))
    simp [N, Bd]
  rw [contr (n+1), E, Fin.sum_univ_succ, Fin.sum_univ_succ, hz]
  simp [h, sum_add_distrib] <;> omega

theorem recB (n : ℕ) : E (n+1) = (2*n+1) * U n + E n := by
  have h0 (j : Fin n) : N (n+1) j.castSucc (· = j.castSucc) =
      U n + N n j (fun v => (v : ℕ) + 1 = j) := by
    rw [rem j.castSucc j.castSucc j (· ≠ j) (fun x v => by
      simp [Bd, Fin.succAbove, Fin.lt_def, apply_ite Fin.val, Fin.ext_iff, -Fin.val_fin_lt]
      split_ifs <;> omega), ← N_U j]
    exact N_add j _ _ _ (fun v => by simp [Bd, Fin.ext_iff]; omega) fun _ h e => h (Or.inr e)
  have h1 (j : Fin n) : N (n+1) j.succ (fun v => (v : ℕ) + 1 = j.succ) = U n + N n j (· = j) := by
    rw [show N (n+1) j.succ (fun v => (v : ℕ) + 1 = j.succ) = N (n+1) j.succ (· = j.castSucc) by
        simp [N, Fin.ext_iff],
      rem j.succ j.castSucc j (fun v => (v : ℕ) + 1 ≠ j) (fun x v => by
        simp [Bd, Fin.succAbove, Fin.lt_def, apply_ite Fin.val, Fin.ext_iff, -Fin.val_fin_lt]
        split_ifs <;> omega), ← N_U j]
    exact N_add j _ _ _ (fun v => by simp [Bd, Fin.ext_iff]; omega)
      fun _ h e => h (Or.inl (congrArg Fin.val e))
  have hl : N (n+1) (Fin.last n) (· = Fin.last n) = U n :=
    (remove_card _ _ Bd).trans (by simp [U, Bd])
  have hz : N (n+1) 0 (fun v => (v : ℕ) + 1 = (0 : Fin (n+1))) = 0 := by simp [N]
  simp only [E, T_split, sum_add_distrib]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  simp only [h0, h1, hl, hz, sum_add_distrib, sum_const, card_fin, smul_eq_mul]
  ring

theorem U_rec (n : ℕ) : U (n+3) = (n+2) * U (n+2) + (n+2) * U (n+1) + U n := by
  linarith [recA n, recA (n+1), recB (n+1)]

abbrev Hc {m : ℕ} (i v : Fin (m+1)) : Prop := v = i ∨ v = i + 1

abbrev one {m : ℕ} (s : Perm (Fin (m+1))) (k : Fin (m+1)) : Prop := ∀ i, Hc i (s i) ↔ i = k

theorem a_sum (m : ℕ) :
    (univ.filter (fun s : Perm (Fin (m+1)) => hits s = 1)).card =
      ∑ k : Fin (m+1), (univ.filter (fun s : Perm (Fin (m+1)) => one s k)).card := by
  rw [← card_biUnion fun k _ l _ h => disjoint_filter.2 fun s _ a b => h ((b k).1 ((a k).2 rfl))]
  congr 1
  ext s
  simp [hits, card_eq_one, Finset.ext_iff, one, Hc, Fin.ext_iff, Fin.val_add]

theorem one_card_eq {m : ℕ} (k : Fin (m+1)) :
    (univ.filter (fun s : Perm (Fin (m+1)) => one s k)).card =
    (univ.filter (fun s : Perm (Fin (m+1)) => one s (Fin.last m))).card := by
  obtain ⟨d, hd⟩ : ∃ d, k + d = Fin.last m := ⟨_, add_sub_cancel _ _⟩
  apply card_equiv (permCongr (Equiv.addRight d))
  intro s
  simp only [mem_filter, mem_univ, true_and, one, ← hd]
  exact (Equiv.addRight d).forall_congr fun j => by simp [Hc, add_right_comm j d 1]

theorem UA (m : ℕ) : U m = A000271 m := by
  refine card_equiv (Equiv.inv _) fun e => ?_
  simp only [mem_filter_univ, Equiv.inv_apply]
  exact e.forall_congr fun x => by simp [Bd]; omega

theorem one_last (m : ℕ) (hm : 1 ≤ m) :
    (univ.filter (fun s : Perm (Fin (m+1)) => one s (Fin.last m))).card = A000271 m + U m := by
  have h (s : Perm (Fin (m+1))) : one s (Fin.last m) ↔
      s (Fin.last m) = Fin.last m ∧ (∀ i, i ≠ Fin.last m → ¬ Hc i (s i)) ∨
      s (Fin.last m) = 0 ∧ ∀ i, i ≠ Fin.last m → ¬ Hc i (s i) := by
    rw [← or_and_right]
    refine (and_forall_ne (Fin.last m)).symm.trans ?_
    simp +contextual [Hc, Fin.last_add_one]
  rw [filter_congr fun s _ => h s, filter_or, card_union_of_disjoint, remove_card, remove_card]
  · simp only [A000271, U]
    congr 2 <;> refine filter_congr fun q _ => forall_congr' fun i => ?_ <;>
      simp [Bd, Hc, Fin.ext_iff] <;> omega
  · refine disjoint_filter.2 fun s _ a b => ?_
    have := congrArg Fin.val (a.1.symm.trans b.1)
    simp at this
    omega

theorem a_formula (n : ℕ) (hn : 1 ≤ n) : a n = 2 * n * A000271 (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain rfl | hm := Nat.eq_zero_or_pos m
  · rfl
  rw [a, if_neg (by omega), a_sum, sum_congr rfl fun k _ => one_card_eq k, sum_const, card_fin,
    smul_eq_mul, one_last m hm, UA, Nat.add_sub_cancel]
  ring

end A425W

open A425W OMA.S_oeis_a000425 in
theorem OMA.solution : type_of% @OMA.S_oeis_a000425.main := by
  refine ⟨fun n hn => ?_, a_formula⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  have hr := U_rec k
  simp only [UA] at hr
  simp (disch := omega) only [a_formula, Nat.reduceSubDiff]
  push_cast [hr]
  ring
