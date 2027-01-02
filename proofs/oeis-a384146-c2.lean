import OMAStatements.S_oeis_a384146_c2
import Mathlib.Init

open OMA.S_oeis_a384146_c2

private theorem associative :
    ∀ t : Bool, ∀ x y z, mul t (mul t x y) z = mul t x (mul t y z) := by
  rintro t ⟨a,b⟩ ⟨c,d⟩ ⟨e,f⟩
  revert t a b c d e f
  decide +kernel

private theorem groupLaw (t : Bool) : law t := by
  refine ⟨associative t, ?_, ?_⟩ <;> rintro ⟨a,b⟩ <;> revert t a b <;> decide +kernel

theorem OMA.solution : type_of% @OMA.S_oeis_a384146_c2.main := by
  refine ⟨?_, groupLaw false, groupLaw true, ?_⟩
  · intro d hd
    have hl := Nat.le_of_dvd (show 0 < 6 by decide) hd
    by_cases h : d ≥ 3
    · have hh := Nat.mul_le_mul h h
      omega
    · have h' : d = 0 ∨ d = 1 ∨ d = 2 := by omega
      rcases h' with he | he | he <;> subst d <;> revert hd <;> decide
  · rintro ⟨f, _, hf, hm⟩
    have comm : ∀ x y : X, mul false x y = mul false y x := by
      rintro ⟨a,b⟩ ⟨c,d⟩
      revert a b c d
      decide +kernel
    obtain ⟨x,hx⟩ := hf (1,false)
    obtain ⟨y,hy⟩ := hf (0,true)
    have h := congrArg f (comm x y)
    rw [hm, hm, hx, hy] at h
    exact (by decide : mul true (1,false) (0,true) ≠ mul true (0,true) (1,false)) h
