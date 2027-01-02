import OMAStatements.S_oeis_a181142_c2
import Mathlib

/-!
Proof of the completing edition of oeis-a181142.

For a list u of distinct values and a list M of disjoint pairs inside u, let S u M be the
rearrangements of u in which no two adjacent values form a pair of M. Gluing one pair p q into a
block gives card (S u M) = card (S u ((p,q) :: M)) + 2 card (S (u.erase q) M), so by induction
card (S u M) is F |u| |M| = Sum_k C(|M|,k) (-2)^k (|u| - k)!, and for u = [1, ..., 2n] with the
n - 1 pairs {i, 2n-1-i} this is the entry's formula; for values in 1..2n, x + y = 2n - 1 holds
exactly when {x, y} is one of these pairs.

The recurrence (the parent's statement by @ivillar, first proved by @yongukpark by creative
telescoping) follows here from two contiguity relations of F: Pascal's rule and
F (N+2) (m+1) = (N+2) F (N+1) (m+1) + 2 (m+1) F N m.
-/

namespace OMA.P_oeis_a181142_c2

open OMA.S_oeis_a181142_c2

/-- `bad M x y`: the two values form one of the pairs of `M`, in either order. -/
abbrev bad (M : List (ℕ × ℕ)) (x y : ℕ) : Prop := (x, y) ∈ M ∨ (y, x) ∈ M

/-- The rearrangements of `u` with no two adjacent values forming a pair of `M`. -/
def S (u : List ℕ) (M : List (ℕ × ℕ)) : Finset (List ℕ) :=
  u.permutations.toFinset.filter (fun l => l.IsChain (fun x y => ¬ bad M x y))

theorem mem_S {u : List ℕ} {M : List (ℕ × ℕ)} {l : List ℕ} :
    l ∈ S u M ↔ l.Perm u ∧ l.IsChain (fun x y => ¬ bad M x y) := by
  simp [S]

/-- The gluing recursion: the rearrangements avoiding the pairs of `M` split into those that also
avoid `p q` and those with `p q` or `q p` adjacent; erasing `q` maps the latter two-to-one onto the
rearrangements of `u` without `q` (with `p` standing for the glued block). -/
theorem glue (u : List ℕ) (hu : u.Nodup) (p q : ℕ) (hp : p ∈ u) (hq : q ∈ u) (hpq : p ≠ q)
    (M : List (ℕ × ℕ)) (hM : ∀ e ∈ M, p ≠ e.1 ∧ p ≠ e.2 ∧ q ≠ e.1 ∧ q ≠ e.2) :
    (S u M).card = (S u ((p, q) :: M)).card + 2 * (S (u.erase q) M).card := by
  have fp : ∀ y, (p, y) ∉ M := fun y h => (hM _ h).1 rfl
  have fp' : ∀ y, (y, p) ∉ M := fun y h => (hM _ h).2.1 rfl
  have fq : ∀ y, (q, y) ∉ M := fun y h => (hM _ h).2.2.1 rfl
  have fq' : ∀ y, (y, q) ∉ M := fun y h => (hM _ h).2.2.2 rfl
  have key : ∀ A B l, l = A ++ p :: q :: B ∨ l = A ++ q :: p :: B →
      (l ∈ S u M ↔ A ++ p :: B ∈ S (u.erase q) M) := fun A B l h => by
    have h1 : l.Perm (q :: (A ++ p :: B)) := by
      rcases h with rfl | rfl
      · simpa using List.perm_middle (a := q) (l₁ := A ++ [p]) (l₂ := B)
      · exact List.perm_middle
    have h2 : l.IsChain (fun x y => ¬ bad M x y) ↔ (A ++ p :: B).IsChain (fun x y => ¬ bad M x y) := by
      rcases h with rfl | rfl <;> simp [List.isChain_append, List.isChain_cons, fp, fq, fp', fq']
    rw [mem_S, mem_S, h2, h1.congr_left, List.cons_perm_iff_perm_erase, and_iff_right hq]
  have dec : ∀ l ∈ S u M, ¬ l.IsChain (fun x y => ¬ bad ((p, q) :: M) x y) ↔
      ∃ A B, l = A ++ p :: q :: B ∨ l = A ++ q :: p :: B := fun l hl => by
    have h := (mem_S.1 hl).2
    rw [List.isChain_iff_forall_rel_of_append_cons_cons] at h ⊢
    push Not
    constructor
    · rintro ⟨x, y, A, B, rfl, hxy⟩
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : x = p ∧ y = q ∨ y = p ∧ x = q := by
        simpa [bad, not_or.1 (h rfl)] using hxy
      exacts [⟨A, B, .inl rfl⟩, ⟨A, B, .inr rfl⟩]
    · rintro ⟨A, B, rfl | rfl⟩
      exacts [⟨p, q, A, B, rfl, by simp [bad]⟩, ⟨q, p, A, B, rfl, by simp [bad]⟩]
  have hA : (S u M).filter (fun l => l.IsChain (fun x y => ¬ bad ((p, q) :: M) x y)) = S u ((p, q) :: M) := by
    ext l
    simp only [Finset.mem_filter, mem_S]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.imp fun x y h hb =>
      h (hb.imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _))⟩, h.2⟩⟩
  have hD : ((S u M).filter (fun l => ¬ l.IsChain (fun x y => ¬ bad ((p, q) :: M) x y))).card =
      (S (u.erase q) M).card * 2 := by
    have er : ∀ A B l, l = A ++ p :: q :: B ∨ l = A ++ q :: p :: B → l ∈ S u M →
        l.erase q = A ++ p :: B := fun A B l h hl => by
      have : q ∉ A := fun c => hu.not_mem_erase
        ((mem_S.1 ((key A B l h).1 hl)).1.mem_iff.1 (List.mem_append_left _ c))
      rcases h with rfl | rfl <;> simp [List.erase_append, this, hpq]
    rw [Finset.card_eq_sum_card_fiberwise (f := fun l => l.erase q) (t := S (u.erase q) M)]
    · refine Finset.sum_const_nat fun l' hl' => ?_
      obtain ⟨A, B, rfl⟩ := List.append_of_mem
        ((mem_S.1 hl').1.mem_iff.2 ((List.mem_erase_of_ne hpq).2 hp))
      have h := (List.nodup_cons.1 (List.nodup_middle.1 ((mem_S.1 hl').1.nodup_iff.2 (hu.erase q)))).1
      rw [List.mem_append, not_or] at h
      rw [← Finset.card_pair (show A ++ p :: q :: B ≠ A ++ q :: p :: B by simp [hpq])]
      congr 1
      ext l
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hl, hn⟩, he⟩
        obtain ⟨C, E, h'⟩ := (dec l hl).1 hn
        rw [er C E l h' hl] at he
        obtain ⟨rfl, -, rfl⟩ := (List.append_cons_inj_of_notMem h.1 h.2).1 he.symm
        exact h'
      · intro h'
        have hl := (key A B l h').2 hl'
        exact ⟨⟨hl, (dec l hl).2 ⟨A, B, h'⟩⟩, er A B l h' hl⟩
    · intro l hl
      rw [Finset.mem_coe, Finset.mem_filter] at hl
      obtain ⟨A, B, h⟩ := (dec l hl.1).1 hl.2
      simpa [er A B l h hl.1] using (key A B l h).1 hl.1
  rw [← Finset.card_filter_add_card_filter_not (s := S u M)
    (fun l => l.IsChain (fun x y => ¬ bad ((p, q) :: M) x y)), hA, hD, mul_comm]

/-- The inclusion-exclusion sum. -/
def F (N m : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (m + 1), (m.choose k : ℤ) * (-2) ^ k * ((N - k).factorial : ℤ)

theorem F_succ (N m : ℕ) : F (N + 1) (m + 1) = F (N + 1) m - 2 * F N m := by
  simp only [F, mul_assoc, Finset.mul_sum]
  rw [Finset.sum_choose_succ_mul (fun k _ => (-2 : ℤ) ^ k * ((N + 1 - k).factorial : ℤ)),
    sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by rw [Nat.add_sub_add_right]; ring

/-- The second contiguity relation of `F`. -/
theorem F_N : ∀ m N : ℕ, m ≤ N →
    F (N + 2) (m + 1) = (N + 2) * F (N + 1) (m + 1) + 2 * (m + 1) * F N m
  | 0, N, _ => by
    simp [F, Finset.sum_range_succ, Nat.factorial_succ]
    ring
  | m + 1, N + 1, h => by
    have h1 := F_N m (N + 1) (by omega)
    have h2 := F_N m N (by omega)
    push_cast at h1 ⊢
    linear_combination F_succ (N + 2) (m + 1) - (N + 3) * F_succ (N + 1) (m + 1) + h1 - 2 * h2 -
      2 * (m + 1) * F_succ N m

/-- Valid pairs: inside `u`, two distinct values each, and pairwise disjoint. -/
def Valid (M : List (ℕ × ℕ)) (u : List ℕ) : Prop :=
  (∀ e ∈ M, e.1 ∈ u ∧ e.2 ∈ u ∧ e.1 ≠ e.2) ∧
    M.Pairwise (fun e f => e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2)

theorem S_formula : ∀ (M : List (ℕ × ℕ)) (u : List ℕ), u.Nodup → Valid M u →
    ((S u M).card : ℤ) = F u.length M.length := by
  intro M
  induction M with
  | nil =>
    intro u hu _
    have : S u [] = u.permutations.toFinset :=
      Finset.filter_true_of_mem fun l _ => (List.pairwise_of_forall (by simp [bad])).isChain
    rw [this, List.toFinset_card_of_nodup (List.nodup_permutations u hu), List.length_permutations]
    simp [F]
  | cons e M ih =>
    intro u hu ⟨hv1, hv2⟩
    obtain ⟨p, q⟩ := e
    rw [List.pairwise_cons] at hv2
    obtain ⟨hp, hq, hpq⟩ := hv1 (p, q) (by simp)
    have hv : ∀ f ∈ M, f.1 ∈ u ∧ f.2 ∈ u ∧ f.1 ≠ f.2 := fun f hf => hv1 f (List.mem_cons_of_mem _ hf)
    have hvM' : Valid M (u.erase q) := ⟨fun f hf => by
      have h := hv2.1 f hf
      exact ⟨(List.mem_erase_of_ne h.2.2.1.symm).2 (hv f hf).1,
        (List.mem_erase_of_ne h.2.2.2.symm).2 (hv f hf).2.1, (hv f hf).2.2⟩, hv2.2⟩
    have g := glue u hu p q hp hq hpq M hv2.1
    rw [List.length_cons, ← List.length_erase_add_one hq, F_succ, ← ih _ (hu.erase q) hvM',
      List.length_erase_add_one hq, ← ih u hu ⟨hv, hv2.2⟩]
    omega

/-- The pairs {i, 2n-1-i}, 1 ≤ i ≤ n-1. -/
def Mn (n : ℕ) : List (ℕ × ℕ) := (List.range' 1 (n - 1)).map (fun i => (i, 2 * n - 1 - i))

theorem Mn_valid (n : ℕ) : Valid (Mn n) (List.range' 1 (2 * n)) := by
  refine ⟨fun e he => ?_, List.pairwise_map.2 (List.Pairwise.imp_of_mem (fun hi hj hij => ?_) List.nodup_range')⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
    simp [List.mem_range'_1] at hi ⊢
    omega
  · simp [List.mem_range'_1] at hi hj ⊢
    omega

theorem A_eq (n : ℕ) (hn : 1 ≤ n) : (A n : ℤ) = a n := by
  have h : A n = (S (List.range' 1 (2 * n)) (Mn n)).card := by
    refine congrArg Finset.card (Finset.filter_congr fun l hl =>
      List.IsChain.iff_of_mem_imp fun x y hx hy => ?_)
    have h := fun z (hz : z ∈ l) =>
      List.mem_range'_1.1 ((List.mem_permutations.1 (List.mem_toFinset.1 hl)).mem_iff.1 hz)
    have := h x hx
    have := h y hy
    simp [bad, Mn, Prod.ext_iff]
    omega
  rw [h, S_formula _ _ List.nodup_range' (Mn_valid n), List.length_range', Mn, List.length_map,
    List.length_range', F, a, Nat.sub_add_cancel hn]

theorem sol : type_of% @main := by
  refine (fun h => ⟨h, A_eq, fun n hn => ?_⟩) fun n hn => ?_
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    change _ * F (2 * m + 6) (m + 2) + _ * F (2 * m + 4) (m + 1) + _ * F (2 * m + 2) m = 0
    linear_combination (norm := (push_cast; ring)) (-(m : ℤ) - 2) * (F_N (m + 1) (2 * m + 4) (by omega) + (2 * m + 6) *
        (F_N (m + 1) (2 * m + 3) (by omega) + (2 * m + 5) * F_succ (2 * m + 3) (m + 1))) -
      2 * (m + 3) ^ 2 * F_N m (2 * m + 2) (by omega)
  · rcases hn.eq_or_lt with rfl | h3
    · simp [A_eq, a, Finset.sum_range_succ, Nat.factorial]
    · simp (disch := omega) only [A_eq]
      exact h n h3

end OMA.P_oeis_a181142_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a181142_c2.main :=
  OMA.P_oeis_a181142_c2.sol
