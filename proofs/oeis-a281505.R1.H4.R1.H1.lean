import OMAReductions.R_oeis_a281505_R1_H4_R1

-- Step oeis-a281505.R1.H4.R1.H1: hypothesis H1 of reduction oeis-a281505.R1.H4.R1
-- Credit: @mikkolaaks0

-- Source: https://oeis.org/A281505
-- Credit: Robert Israel, product parametrization in the OEIS comment of 2017-01-23.
-- Recover the two legs by taking the half-difference and half-sum.

theorem OMA.solution : OMA.R_oeis_a281505_R1_H4_R1.H1 := by
  intro u v hu huv ou ov hp
  let x := (v - u) / 2
  let y := (v + u) / 2
  have he : u + 2*x = v := by
    obtain ⟨i, hi⟩ := ou
    obtain ⟨j, hj⟩ := ov
    dsimp [x]
    omega
  have hy : y = x + u := by dsimp [y]; omega
  refine ⟨x, y, by omega, by omega, ?_, ?_⟩
  · have eq : y ^ 2 = x ^ 2 + u*v := by rw [hy, ← he]; ring
    omega
  · have eq : u^2 + v^2 = 2 * (x^2 + y^2) := by rw [hy, ← he]; ring
    rw [eq, Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at hp
    exact hp
