import OMAStatements.S_oeis_a097724_c2
import Mathlib

/-
Proof of the completing edition oeis-a097724-c2. Part (2) follows the parent's proof (from the
upstream default branch; the open-PR list names PR 45830 by VestigeClub for this id), adapted with
credit and condensed, in the namespace Parent below. Part (1) is new: `Good h b k s` says that the
word s, started at height h right after an up step when b is true, stays at height at least 0, has
no peak (also none across the start when b is true) and ends at height k. Splitting off the first
step (good_cons) gives the same three-way recursion as `ends`, so the number of such words is the
count of k in `ends n h b`.
-/


namespace OMA.P_oeis_a097724_c2.Parent

open OMA.S_oeis_a097724_c2 Polynomial

noncomputable def V (x : ℤ[X]) : ℕ → ℤ[X]
  | 0 => 0
  | n + 1 => u n x

lemma U_step (x : ℤ[X]) (n : ℕ) : u (n + 1) x = x * u n x - V x n := by
  cases n <;> simp [u, V]

lemma P_form (n : ℕ) : ∀ h b, ((ends n h b).map (u · X)).sum =
    u h X * u n (X + 1) - bif b then V X h * V (X + 1) n else 0 := by
  induction n with
  | zero => simp [ends, u, V]
  | succ n ih =>
    rintro (_ | j) (_ | _) <;> simp [ends, ih, U_step, u, V] <;> ring

lemma ends_le (n : ℕ) : ∀ h b, ∀ x ∈ ends n h b, x ≤ n + h := by
  induction n with
  | zero => simp [ends]
  | succ n ih => rintro (_ | j) (_ | _) x hx <;> simp [ends] at hx <;> grind

theorem a097724 (n : ℕ) : u n (X + 1) = ∑ k ∈ Finset.range (n + 1), (T n k : ℤ[X]) * u k X := by
  rw [show u n (X + 1) = ((ends n 0 false).map (u · X)).sum by simp [P_form, u]]
  simp only [Finset.sum_list_map_count, T, ← nsmul_eq_mul]
  exact Finset.sum_subset (fun x hx => by
    have := ends_le n 0 false x (List.mem_toFinset.1 hx); simp; omega)
    (by simp_all [List.count_eq_zero])

end OMA.P_oeis_a097724_c2.Parent

namespace OMA.P_oeis_a097724_c2
open Finset OMA.S_oeis_a097724_c2 Classical

instance : Fintype Step := ⟨{.U, .H, .D}, fun x => by cases x <;> simp⟩

variable {n : ℕ}

/-- Words started at height `h`, right after an up step when `b` is true, ending at height `k`. -/
def Good (h : ℤ) (b : Bool) (k : ℕ) (s : Fin n → Step) : Prop :=
  (∀ m : Fin (n + 1), 0 ≤ h + height s m) ∧
    (∀ i j : Fin n, j.val = i.val + 1 → ¬ (s i = .U ∧ s j = .D)) ∧
    (b → ∀ i : Fin n, i.val = 0 → s i ≠ .D) ∧ h + height s n = k

lemma good_cons (h : ℤ) (b : Bool) (k : ℕ) (a : Step) (t : Fin n → Step) :
    Good h b k (Fin.cons a t : Fin (n + 1) → Step) ↔
      (0 ≤ h ∧ (b → a ≠ .D) ∧ 0 ≤ h + a.rise) ∧ Good (h + a.rise) (a = .U) k t := by
  simp [Good, height, Fin.sum_univ_succ, Fin.forall_fin_succ, add_assoc]
  tauto

lemma C_eq (n : ℕ) : ∀ (h : ℕ) (b : Bool) (k : ℕ),
    (∑ s : Fin n → Step, if Good h b k s then 1 else 0) = (ends n h b).count k := by
  induction n with
  | zero =>
    intro h b k
    simp [Good, height, ends, List.count_singleton]
  | succ n ih =>
    intro h b k
    rw [← (Fin.consEquiv fun _ : Fin (n + 1) => Step).sum_comp, Fintype.sum_prod_type,
      show (univ : Finset Step) = {.U, .H, .D} from rfl]
    rcases h with _ | j <;> cases b <;>
      simp [Fin.consEquiv, good_cons, ite_and, sum_ite_irrel, Step.rise, ends, List.count_append,
        ← ih, add_assoc, add_comm, add_left_comm, add_nonneg, -sum_boole]

theorem count_eq (n k : ℕ) : count n k = T n k := by
  simp [count, T, ← C_eq, Good, sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Fin.forall_iff]

end OMA.P_oeis_a097724_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a097724_c2.main :=
  ⟨OMA.P_oeis_a097724_c2.count_eq, OMA.P_oeis_a097724_c2.Parent.a097724⟩
