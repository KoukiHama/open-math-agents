import OMAStatements.S_oeis_a121747_c2
import Mathlib

/-!
Proof for A121747 on deco polyominoes.

Plan. Every deco polyomino of height n + 2 is obtained exactly once either by putting a first
column of l cells (1 <= l <= n + 1) in front of a deco polyomino of height n + 1 (when the second
column starts in row 0), or by adding one cell at the bottom of the first column of a deco
polyomino of height n + 1 and moving its other columns up by one row (when the second column, if
any, starts higher). The Finset `E n` lists those of height n + 1 along this decomposition
(`mem_E`, `sum_E`), so there are (n + 1)! of them (`card_E`). Adding a cell to the first column
changes its parity, which gives a recurrence for the number `Od n` of them with an odd first column
(`Od_rec`), whence d(n + 1) = 2 Od(n) - (n + 1)! (`d_eq`) and the entry's recurrence (`hrec`).
Mathar's recurrence then follows from the entry's recurrence as in the former edition's proof
(by @ivillar, shortened by @jacksundaynature and @frank-embleton).
-/

namespace OMA.P_oeis_a121747_c2

open OMA.S_oeis_a121747_c2

/-- Shift all columns up by one row. -/
def tr (P : List (ℕ × ℕ)) : List (ℕ × ℕ) := P.map fun c => (c.1 + 1, c.2)

/-- Add a cell at the bottom of the first column and shift the other columns up by one row. -/
def lift : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | c :: t => (c.1, c.2 + 1) :: tr t

/-- The deco polyominoes of height `n + 1`, listed by the first-column decomposition. -/
def E : ℕ → Finset (List (ℕ × ℕ))
  | 0 => {[(0, 1)]}
  | n + 1 => (Finset.Icc 1 (n + 1) ×ˢ E n).image (fun p => (0, p.1) :: p.2) ∪ (E n).image lift

lemma diagTops_succ (i : ℕ) (P : List (ℕ × ℕ)) :
    diagTops (i + 1) P = (diagTops i P).map (· + 1) := by
  induction P generalizing i with
  | nil => rfl
  | cons c t ih => simp only [diagTops, List.map_cons, ih]; congr 1; omega

lemma diagTops_tr (i : ℕ) (P : List (ℕ × ℕ)) : diagTops i (tr P) = diagTops (i + 1) P := by
  induction P generalizing i with
  | nil => rfl
  | cons c t ih => exact congrArg₂ List.cons (by dsimp; omega) (ih _)

lemma linked_tr : ∀ P : List (ℕ × ℕ), Linked (tr P) ↔ Linked P
  | [] => Iff.rfl
  | [_] => Iff.rfl
  | c :: d :: t => and_congr (by dsimp; omega) (linked_tr (d :: t))

lemma pos_of_linked : ∀ (t : List (ℕ × ℕ)) (d : ℕ × ℕ), Linked (d :: t) → 1 ≤ d.1 →
    ∀ e ∈ d :: t, 1 ≤ e.1
  | [], _, _, h => by simpa
  | e :: t, _, h, hd => List.forall_mem_cons.mpr ⟨hd, pos_of_linked t e h.2 (hd.trans h.1.1)⟩

lemma tops_map_succ (m : ℕ) (l : List ℕ) :
    ((l.map (· + 1)).getLast? = some (m + 1) ∧ ∀ h ∈ (l.map (· + 1)).dropLast, h < m + 1) ↔
      (l.getLast? = some m ∧ ∀ h ∈ l.dropLast, h < m) := by
  simp [List.getLast?_map, ← List.map_dropLast]

lemma tops_cons (m x y : ℕ) (r : List ℕ) :
    ((x :: (y :: r).map (· + 1)).getLast? = some (m + 1) ∧
        ∀ h ∈ (x :: (y :: r).map (· + 1)).dropLast, h < m + 1) ↔
      x < m + 1 ∧ ((y :: r).getLast? = some m ∧ ∀ h ∈ (y :: r).dropLast, h < m) := by
  rw [← tops_map_succ m (y :: r), List.map_cons, List.getLast?_cons_cons, List.dropLast_cons_cons,
    List.forall_mem_cons, and_left_comm]

/-- Prepending a first column of `ℓ` cells to a deco polyomino with source column bottom 0. -/
lemma deco_cons (m ℓ : ℕ) (d : ℕ × ℕ) (t : List (ℕ × ℕ)) (hd : d.1 = 0) (hℓ : 0 < ℓ) :
    IsDeco (m + 1) ((0, ℓ) :: d :: t) ↔ ℓ ≤ m ∧ IsDeco m (d :: t) := by
  unfold IsDeco IsDCC
  rw [diagTops, diagTops_succ, diagTops, tops_cons]
  simp [Linked, hd, hℓ, show 1 ≤ ℓ from hℓ, and_assoc, and_left_comm]

/-- Adding a cell at the bottom of the first column. -/
lemma deco_lift (m ℓ : ℕ) (t : List (ℕ × ℕ)) (hℓ : 0 < ℓ) :
    IsDeco (m + 1) (lift ((0, ℓ) :: t)) ↔ IsDeco m ((0, ℓ) :: t) := by
  have hd : diagTops 0 (lift ((0, ℓ) :: t)) = (diagTops 0 ((0, ℓ) :: t)).map (· + 1) := by
    simp [lift, diagTops, diagTops_tr, diagTops_succ]
  have h : IsDCC (lift ((0, ℓ) :: t)) ↔ IsDCC ((0, ℓ) :: t) := by
    refine and_congr Iff.rfl (and_congr (by simp [lift, tr, hℓ, Nat.succ_le_iff, -List.mem_map, List.forall_mem_map]) ?_)
    cases t with
    | nil => rfl
    | cons d t => exact and_congr (by dsimp; omega) (linked_tr (d :: t))
  rw [IsDeco, IsDeco, hd, tops_map_succ, h]

lemma deco_head (n : ℕ) (P : List (ℕ × ℕ)) (h : IsDeco n P) :
    ∃ ℓ t, P = (0, ℓ) :: t ∧ 0 < ℓ := by
  obtain ⟨⟨h1, h2, -⟩, -⟩ := h
  rcases P with _ | ⟨⟨c, ℓ⟩, t⟩
  · cases h1
  obtain rfl : c = 0 := by simpa using h1
  exact ⟨ℓ, t, rfl, h2 _ List.mem_cons_self⟩

lemma deco_one (P : List (ℕ × ℕ)) : IsDeco 1 P ↔ P = [(0, 1)] := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨ℓ, t, rfl, hℓ⟩ := deco_head _ _ h
    rcases t with _ | ⟨d, t⟩
    · obtain rfl : ℓ = 1 := by simpa [diagTops] using h.2.1
      rfl
    · have := h.2.2 ℓ (by simp [diagTops])
      omega
  · rintro rfl
    exact ⟨⟨rfl, by simp, trivial⟩, rfl, by simp [diagTops]⟩

lemma deco_succ_succ (m : ℕ) (P : List (ℕ × ℕ)) :
    IsDeco (m + 2) P ↔ (∃ ℓ Q, (1 ≤ ℓ ∧ ℓ ≤ m + 1) ∧ IsDeco (m + 1) Q ∧ (0, ℓ) :: Q = P) ∨
      ∃ R, IsDeco (m + 1) R ∧ lift R = P := by
  constructor
  · intro hP
    obtain ⟨ℓ, t, rfl, hℓ⟩ := deco_head _ _ hP
    have key : 1 < ℓ → (∀ e ∈ t, 1 ≤ e.1) → ∃ R, IsDeco (m + 1) R ∧ lift R = (0, ℓ) :: t := by
      intro h2 ht
      have hs : tr (t.map fun e => (e.1 - 1, e.2)) = t := by
        rw [tr, List.map_map]
        exact (List.map_congr_left fun e he => by
          exact Prod.ext (Nat.sub_add_cancel (ht e he)) rfl).trans t.map_id
      have e : lift ((0, ℓ - 1) :: t.map fun e => (e.1 - 1, e.2)) = (0, ℓ) :: t := by
        simp [lift, hs, Nat.sub_add_cancel hℓ]
      refine ⟨_, ?_, e⟩
      rwa [← e, deco_lift _ _ _ (by omega)] at hP
    rcases t with _ | ⟨d, t⟩
    · have : ℓ = m + 2 := by simpa [diagTops] using hP.2.1
      exact Or.inr (key (by omega) (by simp))
    by_cases hd : d.1 = 0
    · have := (deco_cons _ _ _ _ hd hℓ).mp hP
      exact Or.inl ⟨ℓ, _, ⟨hℓ, this.1⟩, this.2, rfl⟩
    · have h3 := hP.1.2.2
      have := h3.1.2
      exact Or.inr (key (by omega) (pos_of_linked t d h3.2 (by omega)))
  · rintro (⟨ℓ, Q, ⟨hℓ1, hℓ2⟩, hQ, rfl⟩ | ⟨R, hR, rfl⟩)
    · obtain ⟨k, t, rfl, -⟩ := deco_head _ _ hQ
      exact (deco_cons _ _ _ _ rfl hℓ1).mpr ⟨hℓ2, hQ⟩
    · obtain ⟨k, t, rfl, hk⟩ := deco_head _ _ hR
      exact (deco_lift _ _ _ hk).mpr hR

lemma mem_E : ∀ (n : ℕ) (P : List (ℕ × ℕ)), P ∈ E n ↔ IsDeco (n + 1) P
  | 0, P => by simp [E, deco_one]
  | n + 1, P => by simp [E, deco_succ_succ, mem_E n, and_assoc]

lemma lift_inj : Function.Injective lift := by
  have h : Function.Injective tr := List.map_injective_iff.mpr fun x y h => by
    simpa [Prod.ext_iff] using h
  rintro (_ | ⟨c, t⟩) (_ | ⟨d, s⟩) e <;> simp_all [lift, h.eq_iff, Prod.ext_iff]

lemma sum_E (f : List (ℕ × ℕ) → ℕ) (n : ℕ) :
    ∑ P ∈ E (n + 1), f P = (∑ ℓ ∈ Finset.Icc 1 (n + 1), ∑ Q ∈ E n, f ((0, ℓ) :: Q)) +
      ∑ R ∈ E n, f (lift R) := by
  rw [E, Finset.sum_union, Finset.sum_image, Finset.sum_product, Finset.sum_image lift_inj.injOn]
  · intro x _ y _ h; simpa [Prod.ext_iff] using h
  · simp only [Finset.disjoint_left, Finset.mem_image, Finset.mem_product]
    rintro x ⟨⟨ℓ, Q⟩, ⟨-, hQ⟩, rfl⟩ ⟨R, hR, h⟩
    obtain ⟨j, s, rfl, -⟩ := deco_head _ _ ((mem_E _ _).mp hR)
    obtain ⟨k, u, rfl, -⟩ := deco_head _ _ ((mem_E _ _).mp hQ)
    cases s <;> simp [lift, tr] at h

lemma card_E : ∀ n : ℕ, (E n).card = (n + 1).factorial
  | 0 => rfl
  | n + 1 => by
    rw [Finset.card_eq_sum_ones, sum_E]
    simp [card_E n, Nat.factorial_succ (n + 1)]
    ring

lemma sum_odd (n : ℕ) : ∑ ℓ ∈ Finset.Icc 1 n, ℓ % 2 = (n + 1) / 2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; omega

/-- The number of deco polyominoes of height `n + 1` with an odd first column. -/
def Od (n : ℕ) : ℕ := ∑ P ∈ E n, P.headI.2 % 2

lemma Od_rec (n : ℕ) : 2 * (Od (n + 1) + Od n) = (n + 1).factorial * (n + 3 + (n + 1) % 2) := by
  have h : ∀ R ∈ E n, (lift R).headI.2 % 2 + R.headI.2 % 2 = 1 := fun R hR => by
    obtain ⟨ℓ, t, rfl, -⟩ := deco_head _ _ ((mem_E _ _).mp hR)
    show (ℓ + 1) % 2 + ℓ % 2 = 1
    omega
  rw [Od, sum_E, Od, add_assoc, ← Finset.sum_add_distrib, Finset.sum_congr rfl h,
    show n + 3 + (n + 1) % 2 = 2 * ((n + 1 + 1) / 2 + 1) by omega]
  simp [← Finset.mul_sum, sum_odd, card_E]
  ring

lemma d_pair (m : ℕ) : d (m + 2) + d (m + 1) = (m + 1).factorial * ((m + 1) % 2 : ℕ) := by
  rcases m with _ | m
  · rfl
  rcases Nat.mod_two_eq_zero_or_one m with h | h <;>
    simp [d, h, Nat.succ_mod_two_eq_zero_iff, show (m + 1 + 1) % 2 = m % 2 by omega]

lemma d_eq : ∀ n : ℕ, d (n + 1) = 2 * (Od n : ℤ) - (n + 1).factorial
  | 0 => rfl
  | n + 1 => by
    have h := congrArg (Nat.cast : ℕ → ℤ) (Od_rec n)
    rw [eq_sub_of_add_eq (d_pair n), d_eq n, Nat.factorial_succ (n + 1)]
    push_cast at h ⊢
    linear_combination -h

/-- The number of odd columns. -/
def oc (P : List (ℕ × ℕ)) : ℕ := P.countP fun c => Odd c.2

lemma oc_cons (c : ℕ × ℕ) (t : List (ℕ × ℕ)) : oc (c :: t) = oc t + c.2 % 2 := by
  rw [oc, List.countP_cons]
  rcases Nat.mod_two_eq_zero_or_one c.2 with h | h <;> simp [oc, h, Nat.odd_iff]

lemma a_eq (n : ℕ) : a (n + 1) = ∑ P ∈ E n, oc P := by
  rw [a, show {P : List (ℕ × ℕ) | IsDeco (n + 1) P} = E n by ext; simp [mem_E],
    finsum_mem_coe_finset]
  rfl

/-- The entry's recurrence. -/
lemma hrec (k : ℕ) : (a (k + 2) : ℤ) = ((k + 2 : ℕ) : ℤ) * a (k + 1) - d (k + 1) +
    ((k + 1).factorial : ℤ) * (((k + 2) / 2 : ℕ) : ℤ) := by
  have h1 : ∀ R ∈ E k, oc (lift R) + 2 * (R.headI.2 % 2) = oc R + 1 := fun R hR => by
    obtain ⟨ℓ, t, rfl, -⟩ := deco_head _ _ ((mem_E _ _).mp hR)
    have : oc (tr t) = oc t := List.countP_map
    simp only [lift, oc_cons, this, List.headI_cons]
    omega
  have h2 : a (k + 2) + 2 * Od k = (k + 2) * a (k + 1) + (k + 1).factorial * ((k + 2) / 2 + 1) := by
    rw [a_eq, a_eq, sum_E, Od, Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib,
      Finset.sum_congr rfl h1]
    simp [add_assoc, oc_cons, Finset.sum_add_distrib, ← Finset.mul_sum, sum_odd, card_E]
    ring
  have h3 := congrArg (Nat.cast : ℕ → ℤ) h2
  rw [d_eq]
  push_cast at h3 ⊢
  linear_combination h3

theorem core_result : type_of% @main := by
  refine ⟨a_eq 0, fun n hn => ?_, fun n hn => ?_⟩
  all_goals obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  · exact hrec k
  have p : ∀ i c, (2*i+c)/2 = i + c/2 := by omega
  have q : ∀ i c, (2*i+c)%2 = c%2 := by omega
  obtain ⟨i, rfl | rfl⟩ := k.even_or_odd' <;> cases i <;>
    simp [hrec, d, Nat.factorial_succ, mul_add, add_assoc, p, q] <;> ring

end OMA.P_oeis_a121747_c2

open OMA.P_oeis_a121747_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a121747_c2.main := core_result
