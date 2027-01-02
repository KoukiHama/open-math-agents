import OMAStatements.S_oeis_a339909_c2
import Mathlib

/-!
A chain has length strictly below its positive product. Take the greatest
possible length for each product and prepend the multiplier.
-/

open OMA.S_oeis_a339909_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a339909_c2.main := by
  intro n y hn hy he
  have bound : ∀ r m, chain r m → r < m := by
    intro r
    induction r with
    | zero => intro m h; exact h
    | succ r ih =>
      intro m h
      obtain ⟨a, b, ha, rfl, hb⟩ := h
      have := ih b hb
      nlinarith
  have existsMax : ∀ m, 0 < m → ∃ r, bigOmega m r := by
    intro m hm
    classical
    have hz : chain 0 m := hm
    refine ⟨Nat.findGreatest (fun r => chain r m) m, ?_, ?_⟩
    · exact Nat.findGreatest_spec (P := fun r => chain r m) (Nat.zero_le m) hz
    · intro k hk
      exact Nat.le_findGreatest (bound k m hk).le hk
  have hp : 0 < phi n := by
    by_contra! h
    rw [show phi n = 0 by omega, mul_zero] at he
    omega
  obtain ⟨r, hr⟩ := existsMax _ hp
  obtain ⟨s, hs⟩ := existsMax (n-1) (by omega)
  exact ⟨r, s, hr, hs, hs.2 (r+1) ⟨y, phi n, hy, he.symm, hr.1⟩⟩
