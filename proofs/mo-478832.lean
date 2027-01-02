import OMAStatements.S_mo_478832
import Mathlib

namespace P478832

open OMA.S_mo_478832 PowerSeries

instance : Fintype Step := ⟨{.U, .D, .F}, fun s => by cases s <;> simp⟩

/-- Paths from height `d` with `2 * c` plus length plus doubled area equal to `2 * n`. -/
def S (c d n : ℕ) : Set (List Step) := {p | ok d p ∧ 2 * c + len2 p + area2 d p = 2 * n}

theorem key (p : List Step) : ∀ h, ok h p → (len2 p + h) % 2 = 0 ∧ p.length ≤ len2 p := by
  induction p with
  | nil => simp_all [ok, len2]
  | cons s p ih =>
    intro h hp
    cases s <;> simp only [ok] at hp <;> simp only [len2, List.length_cons]
    all_goals first | have := ih _ hp | have := ih _ hp.2; have := hp.1
    all_goals omega

theorem fin (c d n : ℕ) : (S c d n).Finite :=
  (List.finite_length_le Step (2 * n)).subset fun p h => by
    have := (key p d h.1).2
    have := h.2
    show p.length ≤ 2 * n
    omega

noncomputable def Q (N : ℕ) : ℕ → PowerSeries ℚ
  | 0 => 1
  | d + 1 => Q N d * (X ^ d * cf (N - d) d)

theorem Q_rec (N n d : ℕ) (h : d + n ≤ N) : coeff n (Q N (d + 1)) =
    coeff n (X ^ d * Q N d + X ^ (2 * d + 1) * Q N (d + 1) + X ^ (d + 1) * Q N (d + 2)) := by
  rcases lt_or_ge d N with h' | h'
  · have e : cf (N - d) d * (1 - X ^ (2 * d + 1) - X ^ (2 * d + 2) * cf (N - (d + 1)) (d + 1))
        = 1 := by
      rw [show N - d = N - (d + 1) + 1 by omega, cf]
      exact PowerSeries.inv_mul_cancel _ (by simp)
    congr 1
    simp only [Q]
    linear_combination Q N d * X ^ d * e
  · obtain rfl : n = 0 := by omega
    obtain rfl : d = N := by omega
    simp [Q, cf, mul_comm]

theorem main_ind (N n : ℕ) : ∀ d, d + n ≤ N → ((S 0 d n).ncard : ℚ) = coeff n (Q N (d + 1)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro d hd
    have g c e (hc : 1 ≤ c) (he : e + n ≤ N + c) :
        ((S c e n).ncard : ℚ) = coeff n (X ^ c * Q N (e + 1)) := by
      rw [coeff_X_pow_mul']
      split_ifs
      · rw [← ih (n - c) (by omega) e (by omega)]
        congr 2; ext; simp [S]; omega
      · rw [show S c e n = ∅ by ext; simp [S]; omega]; simp
    have split : S 0 d n = (if d = 0 then {p | p = [] ∧ n = 0} else List.cons .D '' S d (d - 1) n)
        ∪ List.cons .F '' S (2 * d + 1) d n ∪ List.cons .U '' S (d + 1) (d + 1) n := by
      ext (_ | ⟨s, p⟩) <;> [skip; cases s] <;> by_cases d = 0 <;>
        simp [S, ok, len2, area2, Nat.one_le_iff_ne_zero, *] <;> omega
    have f := fin 0 d n
    rw [split, Set.finite_union, Set.finite_union] at f
    rw [split, Q_rec N n d hd, Set.ncard_union_eq _ (f.1.1.union f.1.2) f.2,
      Set.ncard_union_eq _ f.1.1 f.1.2]
    · simp only [Set.ncard_image_of_injective _ List.cons_injective, Nat.cast_add, map_add]
      rw [g _ _ (by omega) (by omega), g _ _ (by omega) (by omega)]
      congr 2
      cases d with
      | zero => cases n <;> simp [Q]
      | succ e =>
        rw [if_neg (by omega), Set.ncard_image_of_injective _ List.cons_injective]
        exact g _ _ (by omega) (by omega)
    all_goals by_cases d = 0 <;> simp [Set.disjoint_left, or_imp, forall_and, *]

end P478832

open P478832 OMA.S_mo_478832 in
theorem OMA.solution : type_of% @OMA.S_mo_478832.main := by
  intro n N hN
  have f := fin 0 0 n
  rw [show cf N 0 = Q N 1 by simp [Q], ← main_ind N n 0 (by omega), ← Nat.cast_sum,
    Set.ncard_eq_toFinset_card _ f, Finset.card_eq_sum_card_fiberwise
      (f := fun p => area2 0 p / 2) (t := Finset.range (n + 1))]
  · congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [T, ← Set.ncard_coe_finset]
    congr 1; ext p
    simp [S]
    rw [and_assoc]
    refine and_congr_right fun h => ?_
    have := (key p 0 h).1
    omega
  · intro p hp
    simp [S] at hp ⊢
    have := (key p 0 hp.1).1
    omega
