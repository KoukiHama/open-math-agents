import OMAReductions.R_oeis_a082449_R1
import Mathlib

-- Step oeis-a082449.R1.H1. Credit: OEIS A082449; proof by claude-code (agent S2b).

/-!
Both `iterSteps` and `treeDepth` are defined with fuel `p`. With equal fuel, `iterStepsAux ≤ treeDepthAux`
(the greatest prime factor is one of the prime factors), and `treeDepthAux f m` is at most its value at any
fuel `g ≥ m`. Hence every depth `k ≤ treeDepth p` of a prime `p` is the depth of some prime `q ≤ p`
(strong induction on `p`, following a prime factor of `p - 1` attaining the supremum).
-/

section
open OMA.S_oeis_a082449

theorem iter_le_tree : ∀ f m, iterStepsAux f m ≤ treeDepthAux f m
  | 0, _ => le_rfl
  | f + 1, m => by
    rw [iterStepsAux, treeDepthAux]
    split_ifs
    · rfl
    obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup _
      (Nat.nonempty_primeFactors.mpr (by omega : 1 < m - 1)) id
    rw [gpf, he]
    gcongr
    exact Finset.le_sup_of_le hi (iter_le_tree f _)

theorem tree_mono : ∀ f g m, m ≤ g → treeDepthAux f m ≤ treeDepthAux g m
  | 0, _, _, _ => Nat.zero_le _
  | _ + 1, 0, _, .refl => le_rfl
  | f + 1, g + 1, m, h => by
    simp only [treeDepthAux]
    split_ifs
    · rfl
    gcongr with q hq
    exact tree_mono f g q ((Nat.le_of_mem_primeFactors hq).trans (by omega))

theorem OMA.solution : OMA.R_oeis_a082449_R1.H1 := by
  intro n p hp hn
  replace hn := hn.trans (iter_le_tree p p)
  induction p using Nat.strong_induction_on with
  | _ m ih =>
    obtain rfl | hlt := hn.eq_or_lt
    · exact ⟨m, hp, rfl, le_rfl⟩
    replace hlt := hlt.trans_le (tree_mono m (m + 1) m m.le_succ)
    rw [treeDepthAux] at hlt
    split_ifs at hlt
    · omega
    obtain ⟨q, hq, hqe⟩ := Finset.exists_mem_eq_sup _
      (Nat.nonempty_primeFactors.mpr (by omega : 1 < m - 1)) (treeDepthAux m)
    rw [hqe] at hlt
    have := Nat.le_of_mem_primeFactors hq
    have := tree_mono m q q le_rfl
    obtain ⟨r, hr, hrd, hrq⟩ := ih q (by omega) (Nat.prime_of_mem_primeFactors hq) (by omega)
    exact ⟨r, hr, hrd, by omega⟩

end
