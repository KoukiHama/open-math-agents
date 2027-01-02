import OMAStatements.S_mo_222059
import Mathlib

section
open OMA.S_mo_222059

def ns (l : List ℕ) : ℕ := l.foldr (· ^^^ ·) 0

lemma ns_split (l₁ l₂ : List ℕ) (a : ℕ) : ns (l₁ ++ a :: l₂) = a ^^^ ns (l₁ ++ l₂) :=
  List.perm_middle.foldr_eq 0

lemma xor_le_add (b c : ℕ) : b ^^^ c ≤ b + c := by
  by_contra! h
  rcases Nat.lt_xor_cases h with h1 | h1
  · have := xor_le_add ((b + c) ^^^ c) c
    simp at this
    omega
  · have := xor_le_add ((b + c) ^^^ b) b
    simp at this
    omega
termination_by b + c

lemma nim_move (l : List ℕ) : ∀ a < ns l, ∃ h ∈ l, a ^^^ ns l ^^^ h < h := by
  induction l with
  | nil => simp [ns]
  | cons h t ih =>
    intro a (ha : a < h ^^^ ns t)
    rcases Nat.lt_xor_cases ha with h1 | h1
    · exact ⟨h, by simp, by simpa [ns, Nat.xor_comm h, ← Nat.xor_assoc] using h1⟩
    · obtain ⟨g, hg, hlt⟩ := ih _ h1
      rw [Nat.xor_assoc a h] at hlt
      exact ⟨g, by simp [hg], hlt⟩

def LP (p : List ℕ) : Prop :=
  ((∀ h ∈ p, h ≤ 1) ∧ Odd (p.count 1)) ∨ ((∃ h ∈ p, 2 ≤ h) ∧ ns p = 0)

lemma move_sum {p q : List ℕ} (h : Move p q) : q.sum < p.sum := by
  obtain ⟨l₁, l₂, a, b, c, hbc, rfl, rfl⟩ := h
  simp; omega

lemma lp_move {p q : List ℕ} (hp : LP p) (hm : Move p q) : ¬ LP q := by
  obtain ⟨l₁, l₂, a, b, c, hbc, rfl, rfl⟩ := hm
  rcases hp with ⟨hall, hodd⟩ | ⟨⟨h, hh, h2⟩, hx⟩
  · have := hall a (by simp)
    obtain ⟨rfl, rfl, rfl⟩ : a = 1 ∧ b = 0 ∧ c = 0 := by omega
    rintro (⟨-, hodd'⟩ | ⟨⟨h, hh, h2⟩, -⟩)
    · simp [Nat.odd_iff] at hodd hodd'
      omega
    · have : ∀ x ∈ l₁ ++ 0 :: 0 :: l₂, x ≤ 1 := by simp_all [or_imp, forall_and]
      have := this h hh
      omega
  · rw [ns_split, Nat.xor_eq_zero_iff] at hx
    have other : ∃ g ∈ l₁ ++ l₂, 2 ≤ g := by
      by_contra! hno
      have : ns (l₁ ++ l₂) < 2 :=
        List.foldrRecOn _ _ (motive := (· < 2)) two_pos fun _ hb x hx => Nat.xor_lt_two_pow (n := 1) (hno x hx) hb
      have : ∀ x ∈ l₁ ++ a :: l₂, x < 2 := by simp_all [or_imp, forall_and]
      have := this h hh
      omega
    obtain ⟨g, hg, g2⟩ := other
    rintro (⟨hall, -⟩ | ⟨-, hq⟩)
    · have := hall g (by simp at hg ⊢; tauto)
      omega
    · rw [ns_split, ns_split, ← Nat.xor_assoc, Nat.xor_eq_zero_iff, ← hx] at hq
      have := xor_le_add b c
      omega

lemma lp_escape {p : List ℕ} (hp : ¬ LP p) (hne : ∃ h ∈ p, h ≠ 0) : ∃ q, Move p q ∧ LP q := by
  have fin : ∀ l₁ l₂ h, p = l₁ ++ h :: l₂ → 0 < h → (∀ x ∈ l₁ ++ l₂, x ≤ 1) →
      (1 < h ∨ Odd ((l₁ ++ l₂).count 1)) → ∃ q, Move p q ∧ LP q := by
    rintro l₁ l₂ h rfl h0 hrest hodd
    refine ⟨_, ⟨l₁, l₂, h, (l₁.count 1 + l₂.count 1 + 1) % 2, 0, ?_, rfl, rfl⟩, .inl ⟨by simp_all [or_imp, forall_and]; omega, ?_⟩⟩
    · simp [Nat.odd_iff] at hodd
      omega
    · rcases Nat.mod_two_eq_zero_or_one (l₁.count 1 + l₂.count 1 + 1) with e | e <;>
        simp [e, Nat.odd_iff] <;> omega
  by_cases hall : ∀ h ∈ p, h ≤ 1
  · obtain ⟨h, hh, h0⟩ := hne
    obtain rfl : h = 1 := by have := hall h hh; omega
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hh
    refine fin l₁ l₂ 1 rfl one_pos (fun x hx => hall x (by simp at hx ⊢; tauto)) (.inr ?_)
    have : ¬ Odd ((l₁ ++ 1 :: l₂).count 1) := fun ho => hp (.inl ⟨hall, ho⟩)
    simp [Nat.odd_iff] at this ⊢
    omega
  · push_neg at hall
    obtain ⟨h0, hh0, h02⟩ := hall
    obtain ⟨h, hh, hlt⟩ := nim_move p 0 (Nat.pos_of_ne_zero fun hz => hp (.inr ⟨⟨h0, hh0, h02⟩, hz⟩))
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hh
    rw [Nat.zero_xor, ns_split, Nat.xor_comm h, Nat.xor_xor_cancel_right] at hlt
    by_cases hoth : ∃ g ∈ l₁ ++ l₂, 2 ≤ g
    · obtain ⟨g, hg, g2⟩ := hoth
      refine ⟨_, ⟨l₁, l₂, h, ns (l₁ ++ l₂), 0, hlt, rfl, rfl⟩, .inr ⟨⟨g, by simp at hg ⊢; tauto, g2⟩, ?_⟩⟩
      simp [ns_split]
    · push_neg at hoth
      exact fin l₁ l₂ h rfl (by omega) (fun x hx => by have := hoth x hx; omega) (.inl (by
        by_contra
        have : ∀ x ∈ l₁ ++ h :: l₂, x < 2 := by simp_all [or_imp, forall_and]
        have := this h0 hh0
        omega))

lemma both (p : List ℕ) : (LP p → MisereLoss p) ∧ (¬ LP p → MisereWin p) := by
  have mv : (∃ h ∈ p, h ≠ 0) → ∃ q, Move p q := by
    rintro ⟨a, ha, h0⟩
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem ha
    exact ⟨_, l₁, l₂, a, 0, 0, Nat.pos_of_ne_zero h0, rfl, rfl⟩
  refine ⟨fun hp => .intro p (mv ?_) fun q hq => ?_, fun hp => ?_⟩
  · rcases hp with ⟨-, hodd⟩ | ⟨⟨h, hh, h2⟩, -⟩
    · exact ⟨1, List.count_pos_iff.1 hodd.pos, one_ne_zero⟩
    · exact ⟨h, hh, by omega⟩
  · have := move_sum hq
    exact (both q).2 (lp_move hp hq)
  · by_cases hz : ∃ h ∈ p, h ≠ 0
    · obtain ⟨q, hq, hlq⟩ := lp_escape hp hz
      have := move_sum hq
      exact .move p q hq ((both q).1 hlq)
    · exact .terminal p fun q ⟨l₁, l₂, a, b, c, hbc, e, _⟩ => hz ⟨a, by simp [e], by omega⟩
termination_by p.sum

lemma excl (p : List ℕ) (hw : MisereWin p) (hl : MisereLoss p) : False := by
  obtain ⟨_, ⟨q0, hq0⟩, hall⟩ := hl
  rcases hw with ⟨_, hterm⟩ | ⟨_, q, hq, hlq⟩
  · exact hterm q0 hq0
  · have := move_sum hq
    exact excl q (hall q hq) hlq
termination_by p.sum

theorem OMA.solution : type_of% @OMA.S_mo_222059.main := by
  exact fun p => ⟨fun hl => not_not.1 fun hn => excl p ((both p).2 hn) hl, (both p).1⟩

end
