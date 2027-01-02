import OMAStatements.S_oeis_a377727_c2
import Mathlib.Init

open OMA.S_oeis_a377727_c2

private def lookup (T : List (List Nat)) (i : Fin 9) (j : Fin 10) : Nat :=
  ((T[i.val]?.getD [])[j.val]?).getD 0

private theorem certify (p q : Nat) (T : List (List Nat)) (hc : Nat.gcd p q = 1)
    (ht : ∀ (i : Fin 9) (j : Fin 10), i.val+1 ≠ j.val →
      1 < lookup T i j ∧ lookup T i j < p*(i.val+1)+q*j.val ∧
      (p*(i.val+1)+q*j.val) % lookup T i j = 0) :
    examplePattern p q := by
  refine ⟨hc, ?_⟩
  intro a b ha ha' hb hab
  let i : Fin 9 := ⟨a-1, by omega⟩
  let j : Fin 10 := ⟨b, by omega⟩
  have he : i.val+1 = a := by unfold i; simp; omega
  have hf : j.val = b := rfl
  obtain ⟨h₁,h₂,h₃⟩ := ht i j (by omega)
  rw [he,hf] at h₂ h₃
  exact ⟨lookup T i j,h₁,h₂,Nat.dvd_of_mod_eq_zero h₃⟩

private def table1 : List (List Nat) :=
  [[2, 1, 2, 3, 2, 5, 2, 67, 2, 3],
   [2, 421, 1, 3, 2, 5, 2, 229, 2, 3],
   [2, 7, 2, 1, 2, 5, 2, 22027, 2, 3],
   [2, 233, 2, 3, 1, 5, 2, 17, 2, 3],
   [2, 16007, 2, 3, 2, 1, 2, 19, 2, 3],
   [2, 31, 2, 3, 2, 5, 1, 109, 2, 3],
   [2, 3089, 2, 3, 2, 5, 2, 1, 2, 3],
   [2, 353, 2, 3, 2, 5, 2, 13, 1, 3],
   [2, 29, 2, 3, 2, 5, 2, 857, 2, 1]]

private def table2 : List (List Nat) :=
  [[2293, 1, 7, 10733, 877, 37, 17, 709, 29, 7],
   [2, 2, 1, 2, 2, 2, 2, 2, 2, 2],
   [3, 3, 3, 1, 3, 3, 3, 3, 3, 3],
   [2, 2, 2, 2, 1, 2, 2, 2, 2, 2],
   [5, 5, 5, 5, 5, 1, 5, 5, 5, 5],
   [2, 2, 2, 2, 2, 2, 1, 2, 2, 2],
   [7, 19, 32213, 59, 4643, 3769, 397, 1, 17, 31],
   [2, 2, 2, 2, 2, 2, 2, 2, 1, 2],
   [3, 3, 3, 3, 3, 3, 3, 3, 3, 1]]

private def table3 : List (List Nat) :=
  [[2, 1, 2, 3, 2, 5, 2, 7573, 2, 3],
   [2, 797, 1, 3, 2, 5, 2, 19, 2, 3],
   [2, 19, 2, 1, 2, 5, 2, 103, 2, 3],
   [2, 37, 2, 3, 1, 5, 2, 79, 2, 3],
   [2, 7, 2, 3, 2, 1, 2, 379, 2, 3],
   [2, 29, 2, 3, 2, 5, 1, 13, 2, 3],
   [2, 17, 2, 3, 2, 5, 2, 1, 2, 3],
   [2, 31, 2, 3, 2, 5, 2, 23, 1, 3],
   [2, 1487, 2, 3, 2, 5, 2, 76421, 2, 1]]

theorem OMA.solution : type_of% @OMA.S_oeis_a377727_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · apply certify _ _ table1 (by decide)
    decide +kernel
  · apply certify _ _ table2 (by decide)
    decide +kernel
  · apply certify _ _ table3 (by decide)
    decide +kernel
