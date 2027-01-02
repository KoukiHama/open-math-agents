import OMAReductions.R_oeis_a248590_R1

/-! Split the shift parameter d in {0, 2} into the two separate cases d = 0 and d = 2. -/

namespace OMA.R_oeis_a248590_R1_H1_R1

/-- Case d = 0. -/
def H1 : Prop :=
  ∀ n : ℕ, 6 ≤ n →
    (∀ k : ℕ, k = 1 ∨ k = 2 →
      let r := n - 0/k
      ∃ t, r ≤ t ∧ t ≤ 3*r+4 ∧ Nat.primeCounting (k*t+1) + r = t ∧
        ¬ Nat.Prime (k*(t+1)+1) ∧ ¬ Nat.Prime (k*t+1)) →
    ∀ S : Finset ℕ, S.Nonempty →
      (∀ x, x ∈ S ↔ ∃ k t : ℕ, 3 ≤ k ∧ n < t ∧ t < n^2 ∧
        x = k*t+1-0 ∧ Nat.count Nat.Prime x + 1 + n = t) →
      let A := fun i : ℕ => (S.filter fun x => (x / x.minFac)^i < x.minFac^(i+1)).card
      (∑ j ∈ Finset.Icc 3 10, A j) <
        ∑ j ∈ Finset.Icc 3 10, (A (j+1) + A (j*(j+2)))

/-- Case d = 2. -/
def H2 : Prop :=
  ∀ n : ℕ, 6 ≤ n →
    (∀ k : ℕ, k = 1 ∨ k = 2 →
      let r := n - 2/k
      ∃ t, r ≤ t ∧ t ≤ 3*r+4 ∧ Nat.primeCounting (k*t+1) + r = t ∧
        ¬ Nat.Prime (k*(t+1)+1) ∧ ¬ Nat.Prime (k*t+1)) →
    ∀ S : Finset ℕ, S.Nonempty →
      (∀ x, x ∈ S ↔ ∃ k t : ℕ, 3 ≤ k ∧ n < t ∧ t < n^2 ∧
        x = k*t+1-2 ∧ Nat.count Nat.Prime x + 1 + n = t) →
      let A := fun i : ℕ => (S.filter fun x => (x / x.minFac)^i < x.minFac^(i+1)).card
      (∑ j ∈ Finset.Icc 3 10, A j) <
        ∑ j ∈ Finset.Icc 3 10, (A (j+1) + A (j*(j+2)))

theorem main : H1 → H2 → OMA.R_oeis_a248590_R1.H1 := by
  intro h1 h2 n d hn hd
  rcases hd with rfl | rfl
  · exact h1 n hn
  · exact h2 n hn

end OMA.R_oeis_a248590_R1_H1_R1
