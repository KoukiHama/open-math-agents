import OMAStatements.S_oeis_a171111_c2
import Mathlib

/-!
The three values are closed natural number computations from the Caporaso-Harris style recursion
of the statement file; the kernel evaluates them (sub-problems are shared by its reduction cache).
-/

theorem OMA.solution : type_of% @OMA.S_oeis_a171111_c2.main := by
  decide +kernel
