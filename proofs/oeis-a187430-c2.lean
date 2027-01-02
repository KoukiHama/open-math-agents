import OMAStatements.S_oeis_a187430_c2
import Mathlib.Tactic

open OMA.S_oeis_a187430_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a187430_c2.main := by
  have support (n h : Nat) (hh : 2*n < h) : walks n h = 0 := by
    induction n generalizing h with
    | zero =>
      rw [walks, if_neg (by omega)]
    | succ n ih =>
      rw [walks, if_neg (by omega), if_neg (by omega)]
      rw [ih (h+1) (by omega), ih (h+2) (by omega),
        ih (h-1) (by omega), ih (h-2) (by omega)]
  have top (n : Nat) : walks n (2*n) = 1 := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [walks, if_neg (by omega), if_neg (by omega)]
      rw [support n (2*(n+1)+1) (by omega),
        support n (2*(n+1)+2) (by omega),
        support n (2*(n+1)-1) (by omega),
        show 2*(n+1)-2 = 2*n by omega, ih]
  have next (n : Nat) : walks (n+1) (2*n+1) = n+1 := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [walks, if_neg (by omega), if_neg (by omega)]
      rw [support (n+1) (2*(n+1)+1+1) (by omega),
        support (n+1) (2*(n+1)+1+2) (by omega),
        show 2*(n+1)+1-1 = 2*(n+1) by omega,
        show 2*(n+1)+1-2 = 2*n+1 by omega, top, ih]
      omega
  refine ⟨fun n => ⟨support n, top n, next n⟩, ?_⟩
  intro m
  fin_cases m <;> decide
