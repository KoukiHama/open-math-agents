import OMAStatements.S_oeis_a152939

-- Problem: A152939: Number of sets (in the Hausdorff metric geometry) at each location between two sets defining a polygonal configuration consisting of four 4-gonal polygonal components chained with string components of length l as l varies.
-- Upstream: formal-conjectures statements/oeis-a152939.lean:0 (declaration OMA.S_oeis_a152939.main)
-- Credit: @agchua (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
-- Proof idea: put y = F(j), z = F(j+1). At n = j+1 the Maple quantities are aa = y + 7z,
-- b = 7y + 8z, c = y + 8z, d = 8y + 9z, and with r = sqrt((d - aa)^2 + 4bc) > 0 the value
-- R lambda^3 + S delta^3 is the cubic form 4977y^3 + 26946y^2z + 48573yz^2 + 29153z^3
-- (an identity modulo r^2, closed by grind). The recurrence follows since (y, z) advances to
-- (z, y + z), and the g.f. follows by comparing coefficients.

open OMA.S_oeis_a152939 PowerSeries Real in
theorem OMA.solution : type_of% @OMA.S_oeis_a152939.main := by
  have f (n : ℕ) : fibR n = n.fib := by simp [fibR]
  have key (j : ℕ) : a (j+1) = 4977*(j.fib:ℝ)^3 + 26946*j.fib^2*(j+1).fib + 48573*j.fib*(j+1).fib^2 + 29153*(j+1).fib^3 := by
    have h : fibR ((j+1 : ℕ)-2) = (j+1).fib - j.fib := by
      cases j <;> simp [fibR, Nat.fib_add_two, add_assoc]
    have : (0:ℝ) < (1+j).fib := by simp
    simp only [a, Nat.succ_ne_zero, if_false, RR, SS, lamb, delt, aa, bb, cc, dd, lucR]
    rw [h, show ((j+1 : ℕ):ℤ)-1 = j by omega, f, f]
    norm_num [fibR, Int.toNat]
    ring_nf
    set r := √_
    have r2 : r^2 = _ := sq_sqrt (by positivity)
    have : 0 < r := sqrt_pos.2 (by positivity)
    grind
  refine ⟨fun n hn => ?_, ?_⟩
  obtain ⟨j, rfl⟩ := le_iff_exists_add'.1 hn
  swap
  ring_nf
  ext (_|_|_|_|_|m) <;> simp [← map_ofNat C, coeff_mul_X_pow', coeff_X, show a 0 = 0 from rfl]
  all_goals simp [key, Nat.fib_add_two] <;> ring
