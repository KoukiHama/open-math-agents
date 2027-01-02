import OMAReductions.R_oeis_a087707_R1_H1_R1_H1_R1_H2_R1_H3_R1

private def step (k : ℕ) : ℕ := (5 * k + 2) / 3

private theorem one_step (x c t : ℕ) (hc : c ≤ 2) (h : 2 * x + c = 3 * t) :
    2 * step x + c = 5 * t := by
  have hcsub : c = 3 * t - 2 * x := by omega
  have hsum : 5 * x + c = 3 * (x + t) := by
    calc
      5 * x + c = 5 * x + (3 * t - 2 * x) := by rw [hcsub]
      _ = 3 * x + 3 * t := by omega
      _ = 3 * (x + t) := by ring
  have hrem : 5 * x + 2 = 3 * (x + t) + (2 - c) := by omega
  have hdiv : step x = x + t := by
    unfold step
    rw [hrem, Nat.mul_add_div (by decide : 0 < 3)]
    have : (2 - c) / 3 = 0 := by omega
    rw [this, Nat.add_zero]
  calc
    2 * step x + c = 2 * (x + t) + c := by rw [hdiv]
    _ = 2 * x + c + 2 * t := by ring
    _ = 3 * t + 2 * t := by rw [h]
    _ = 5 * t := by ring

theorem OMA.solution : OMA.R_oeis_a087707_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro m x c u hc1 hc2 h
  induction m generalizing x u with
  | zero =>
    simpa using h
  | succ m ih =>
    have ht : 2 * x + c = 3 * (3 ^ m * u) := by
      rw [h, pow_succ', Nat.mul_assoc]
    have hstep : 2 * step x + c = 5 * (3 ^ m * u) := one_step x c _ hc2 ht
    have hbase : 2 * step x + c = 3 ^ m * (5 * u) := by
      rw [hstep]
      ring
    have hih := ih (step x) (5 * u) hbase
    rw [Function.iterate_succ_apply, pow_succ, Nat.mul_assoc]
    simpa [step] using hih
