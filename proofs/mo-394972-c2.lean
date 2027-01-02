import OMAStatements.S_mo_394972_c2
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

open OMA.S_mo_394972_c2

private def extendZero (n : ℕ) (a : Fin n → Fin (n+1)) : SeqN :=
  fun i => if h : i < n then (a ⟨i,h⟩).val else 0

theorem OMA.solution : type_of% @OMA.S_mo_394972_c2.main := by
  constructor
  · intro A h y
    obtain ⟨x, hx, m, hm⟩ := h (fun n => y n + 1)
    refine ⟨x, hx, ?_⟩
    rintro ⟨k, hk⟩
    have h₁ := hm (max m k) (le_max_left _ _)
    have h₂ := hk (max m k) (le_max_right _ _)
    change y (max m k) + 1 ≤ x (max m k) at h₁
    omega
  · intro F hF
    classical
    let b : SeqN := fun n =>
      (Finset.univ : Finset (Fin n → Fin (n+1))).sup
        (fun a => F (extendZero n a) n) + 1
    let A : Set SeqN := {x | ∀ k : ℕ, ∃ n ≥ k, F x n < b n}
    refine ⟨A, ?_, ?_⟩
    · intro y
      have step : ∀ (z : SeqN) (l k : ℕ),
          ∃ w : SeqN, ∃ L n : ℕ, Agree w z l ∧ l < L ∧
            k ≤ n ∧ w l = y l + 1 ∧
            ∀ x, Agree x w L → F x n < b n := by
        intro z l k
        let v : SeqN := fun i => if i < l then z i else
          if i = l then y l + 1 else 0
        let n := max k (max (l+1) ((Finset.range (l+1)).sup v))
        have hl : l < n := by
          have := le_max_right k (max (l+1) ((Finset.range (l+1)).sup v))
          have := le_max_left (l+1) ((Finset.range (l+1)).sup v)
          omega
        have hv (i : ℕ) : v i ≤ n := by
          by_cases hi : i < l+1
          · exact (Finset.le_sup (f := v) (Finset.mem_range.mpr hi)).trans
              ((le_max_right _ _).trans (le_max_right _ _))
          · have hi₁ : ¬ i < l := by omega
            have hi₂ : i ≠ l := by omega
            simp [v, hi₁, hi₂]
        let a : Fin n → Fin (n+1) := fun i => ⟨v i, Nat.lt_succ_of_le (hv i)⟩
        have hva : extendZero n a = v := by
          funext i
          by_cases hi : i < n
          · simp [extendZero, hi, a]
          · have hi₁ : ¬ i < l := by omega
            have hi₂ : i ≠ l := by omega
            simp [extendZero, hi, v, hi₁, hi₂]
        obtain ⟨m, hm⟩ := hF v n
        refine ⟨v, max (l+1) m, n, ?_, ?_, le_max_left _ _, ?_, ?_⟩
        · intro i hi
          simp [v, hi]
        · exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
        · simp [v]
        · intro x hx
          rw [hm x (fun i hi => hx i (lt_of_lt_of_le hi (le_max_right _ _)))]
          apply Nat.lt_succ_of_le
          rw [← hva]
          exact Finset.le_sup (f := fun a => F (extendZero n a) n) (Finset.mem_univ a)
      let next (p : SeqN × ℕ) (k : ℕ) : SeqN × ℕ :=
        (Classical.choose (step p.1 p.2 k),
          Classical.choose (Classical.choose_spec (step p.1 p.2 k)))
      let s : ℕ → SeqN × ℕ := fun k =>
        Nat.rec (fun _ => 0, 0) (fun j p => next p j) k
      have hs (k : ℕ) : Agree (s (k+1)).1 (s k).1 (s k).2 ∧
          (s k).2 < (s (k+1)).2 ∧ (s (k+1)).1 (s k).2 = y (s k).2 + 1 ∧
          ∃ n ≥ k, ∀ x, Agree x (s (k+1)).1 (s (k+1)).2 → F x n < b n := by
        change Agree (next (s k) k).1 (s k).1 (s k).2 ∧ _
        obtain ⟨n, ha, hl, hk, hy, hf⟩ :=
          Classical.choose_spec (Classical.choose_spec (step (s k).1 (s k).2 k))
        exact ⟨ha, hl, hy, n, hk, hf⟩
      have hlen (k : ℕ) : k ≤ (s k).2 := by
        induction k with
        | zero => exact Nat.zero_le _
        | succ k ih =>
          have := (hs k).2.1
          omega
      have stable (j d i : ℕ) (hi : i < (s j).2) :
          i < (s (j+d)).2 ∧ (s (j+d)).1 i = (s j).1 i := by
        induction d with
        | zero => simpa using And.intro hi (rfl : (s j).1 i = (s j).1 i)
        | succ d ih =>
          exact ⟨lt_trans ih.1 (hs (j+d)).2.1,
            ((hs (j+d)).1 i ih.1).trans ih.2⟩
      let x : SeqN := fun i => (s (i+1)).1 i
      have hx (j : ℕ) : Agree x (s j).1 (s j).2 := by
        intro i hi
        change (s (i+1)).1 i = (s j).1 i
        by_cases h : j ≤ i+1
        · have e : j + (i+1-j) = i+1 := by omega
          simpa only [e] using (stable j (i+1-j) i hi).2
        · have e : i+1 + (j-(i+1)) = j := by omega
          have hj : i < (s (i+1)).2 := lt_of_lt_of_le (Nat.lt_succ_self _) (hlen _)
          simpa only [e] using (stable (i+1) (j-(i+1)) i hj).2.symm
      refine ⟨x, ?_, ?_⟩
      · intro k
        obtain ⟨n, hn, hf⟩ := (hs k).2.2.2
        exact ⟨n, hn, hf x (hx (k+1))⟩
      · rintro ⟨k, hk⟩
        have he := hx (k+1) (s k).2 (hs k).2.1
        have hy := (hs k).2.2.1
        have hb := hk (s k).2 (hlen k)
        omega
    · intro h
      obtain ⟨_, ⟨x, hx, rfl⟩, k, hk⟩ := h b
      obtain ⟨n, hn, hlt⟩ := hx k
      exact (Nat.not_lt_of_ge (hk n hn)) hlt
