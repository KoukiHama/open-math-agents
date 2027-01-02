import OMAReductions.R_oeis_a269304_R4_H2_R1_H1_R1
import Mathlib

open OMA.S_oeis_a269304

def gpfT : List ℕ := [1, 1, 2, 3, 2, 5, 3, 7, 2, 3, 5, 11, 3, 13, 7, 5, 2, 17, 3, 19, 5, 7, 11, 23, 3, 5, 13, 3, 7, 29, 5, 31, 2, 11, 17, 7, 3, 37, 19, 13, 5, 41, 7, 43, 11, 5, 23, 47, 3, 7, 5, 17, 13, 53, 3, 11, 7, 19, 29, 59, 5, 61, 31, 7, 2, 13, 11, 67, 17, 23, 7, 71, 3, 73, 37, 5, 19, 11, 13, 79, 5, 3, 41, 83, 7, 17, 43, 29, 11, 89, 5, 13, 23, 31, 47, 19, 3, 97, 7, 11, 5, 101, 17, 103, 13, 7, 53, 107, 3, 109, 11, 37, 7, 113, 19, 23, 29, 13, 59, 17, 5, 11, 61, 41, 31, 5, 7, 127, 2, 43, 13, 131, 11, 19, 67, 5, 17, 137, 23, 139, 7, 47, 71, 13, 3, 29, 73, 7, 37, 149, 5, 151, 19, 17, 11, 31, 13, 157, 79, 53, 5, 23, 3, 163, 41, 11, 83, 167, 7, 13, 17, 19, 43, 173, 29, 7, 11, 59, 89, 179, 5, 181, 13, 61, 23, 37, 31, 17, 47, 7, 19, 191, 3, 193, 97, 13, 7, 197, 11, 199, 5, 67, 101, 29, 17, 41, 103, 23, 13, 19, 7, 211, 53, 71, 107, 43, 3, 31, 109, 73, 11, 17, 37, 223, 7, 5, 113, 227, 19, 229, 23, 11, 29, 233, 13, 47, 59, 79, 17, 239, 5, 241, 11, 3, 61, 7, 41, 19, 31, 83, 5, 251, 7, 23, 127, 17, 2, 257, 43, 37, 13, 29, 131, 263, 11, 53, 19, 89, 67, 269, 5, 271, 17, 13, 137, 11, 23, 277, 139, 31, 7, 281, 47, 283, 71, 19, 13, 41, 3, 17, 29, 97, 73, 293, 7, 59, 37, 11, 149, 23, 5, 43, 151, 101, 19, 61, 17, 307, 11, 103, 31, 311, 13, 313, 157, 7, 79, 317, 53, 29, 5, 107, 23, 19, 3, 13, 163, 109, 41, 47, 11, 331, 83, 37, 167, 67, 7, 337, 13, 113, 17, 31, 19, 7, 43, 23, 173, 347, 29, 349, 7, 13, 11, 353, 59, 71, 89, 17, 179, 359, 5, 19, 181, 11, 13, 73, 61, 367, 23, 41, 37, 53, 31, 373, 17, 5, 47, 29, 7, 379, 19, 127, 191, 383, 3, 11, 193, 43, 97, 389, 13, 23, 7, 131, 197, 79, 11, 397, 199, 19]

def st (n : ℕ) : ℕ := n + n / gpfT.getD n 1 + 1

theorem sup_eq {n g : ℕ} (hn : n ≠ 0) (hg : g.Prime) (hd : g ∣ n) (h : n ∣ g.factorial ^ 10) :
    n.primeFactors.sup id = g := by
  apply le_antisymm
  · refine Finset.sup_le fun q hq => ?_
    have hq' := Nat.mem_primeFactors.mp hq
    exact (hq'.1.dvd_factorial).mp (hq'.1.dvd_of_dvd_pow (hq'.2.1.trans h))
  · exact Finset.le_sup (f := id) (Nat.mem_primeFactors.mpr ⟨hg, hd, hn⟩)

theorem tab : ∀ n < 400, 2 ≤ n → (gpfT.getD n 1).Prime ∧ gpfT.getD n 1 ∣ n ∧ n ∣ (gpfT.getD n 1).factorial ^ 10 := by
  decide +kernel

theorem step_eq {n : ℕ} (h0 : 1 ≤ n) (h : n < 400) : step n = st n := by
  rcases Nat.lt_or_ge n 2 with h2 | h2
  · obtain rfl : n = 1 := by omega
    unfold step st
    have : Nat.primeFactors 1 = ∅ := Nat.primeFactors_one
    rw [this]
    decide
  · obtain ⟨a, b, c⟩ := tab n h h2
    unfold step st
    rw [sup_eq (by omega) a b c, max_eq_right a.one_lt.le]

def run : ℕ → ℕ → Option ℕ
  | 0, x => some x
  | k + 1, x => if 1 ≤ x ∧ x < 400 then run k (st x) else none

theorem run_eq (k : ℕ) : ∀ x y, run k x = some y → step^[k] x = y := by
  induction k with
  | zero => intro x y h; simpa [run] using h
  | succ k ih =>
    intro x y h
    unfold run at h
    split at h
    · rename_i hx
      rw [Function.iterate_succ_apply, step_eq hx.1 hx.2]
      exact ih _ _ h
    · exact absurd h (by simp)

theorem chk : ∀ p < 304, 3 < p ∧ p.Prime ∧ ¬ (p + 2).Prime →
    ∃ i < 8, ∃ j < 53, (run i p).isSome ∧ run i p = run j 1 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a269304_R4_H2_R1_H1_R1.H1 := by
  intro p h1 h2 hp hp2
  obtain ⟨i, _, j, _, h3, h4⟩ := chk p (by omega) ⟨h1, hp, hp2⟩
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp h3
  exact ⟨i, j, (run_eq i p y hy).trans (run_eq j 1 y (h4 ▸ hy)).symm⟩
