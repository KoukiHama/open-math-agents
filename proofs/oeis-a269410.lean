import OMAStatements.S_oeis_a269410

-- Problem: A269410: Number of length-4 0..n arrays with no repeated value greater than or equal to the previous repeated value.
-- Upstream: formal-conjectures statements/oeis-a269410.lean:0 (declaration OMA.S_oeis_a269410.main)
-- Credit: @agchua (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
-- Proof idea: the indicator of an admissible (w, x, y, z) is 1 - [w = x = y] - [x = y = z]
-- + [w = x = y = z] - [w = x, y = z, x < y]. Summing over S^4 with S = 0..n gives
-- a(n) = (n+1)^4 - (5(n+1)^2 - 3(n+1))/2. The recurrence and the g.f. follow from this
-- closed form by evaluating both sides.

open Finset OMA.S_oeis_a269410 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a269410.main := by
  have hc : ∀ n, (a n : ℚ) = (n+1)^4 - (5*(n+1)^2 - 3*(n+1))/2 := by
    intro n
    have e : ∀ w x y z, (if ok w x y z then 1 else 0 : ℚ) = 1 - (if w = x then if x = y then 1 else 0 else 0) - (if x = y then if y = z then 1 else 0 else 0) + (if w = x then if x = y then if y = z then 1 else 0 else 0 else 0) - (if w = x then if y = z then if x < y then 1 else 0 else 0 else 0) := by
      intro w x y z
      simp only [ok]
      split_ifs <;> first | omega | norm_num
    have h : ∀ x, {y ∈ range (n+1) | x < y} = Ioc x n := fun x => by
      ext
      simp
      omega
    have g := congrArg (Nat.cast : ℕ → ℚ) (sum_range_id_mul_two (n+1))
    push_cast at g
    unfold a
    rw [card_filter]
    push_cast
    simp +contextual [sum_product, e, sum_add_distrib, sum_sub_distrib, sum_ite_irrel, filter_product_left, filter_eq, h]
    erw [sum_range_reflect (fun x => (x : ℚ)) (n+1)]
    linarith
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [← @Int.cast_inj ℚ]
    simp [hc]
    ring
  · ext m
    rw [← map_ofNat C 3, ← map_ofNat C 6]
    rcases m with _|_|_|_|_|k <;> simp [pow_succ, ← mul_assoc, mul_sub, mul_add, coeff_C, coeff_X, hc] <;> ring
