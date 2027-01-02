import OMAStatements.S_oeis_a189117_c2
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a189117_c2.main := by
  intro a b e f n ha hb he hf hn hgap hd
  obtain ⟨u, hu⟩ := Nat.gcd_dvd_left e f
  obtain ⟨v, hv⟩ := Nat.gcd_dvd_right e f
  let d := Nat.gcd e f
  let x := a ^ u
  let y := b ^ v
  have hx : 0 < x := pow_pos ha _
  have heq : a ^ e = x ^ d := by
    rw [hu, mul_comm d u, pow_mul]
  have hfeq : b ^ f = y ^ d := by
    rw [hv, mul_comm d v, pow_mul]
  have hxy : y ^ d = x ^ d + n := by
    simpa only [heq, hfeq] using hgap
  have hlt : x < y := by
    by_contra! h
    have hp : y ^ d ≤ x ^ d := by gcongr
    omega
  let k := d - 2
  have hk : d = 2 + k := by
    change 1 < d at hd
    dsimp [k]
    omega
  have hpk : x ^ k ≤ y ^ k := by gcongr
  have hpos : 0 < x ^ k := pow_pos hx _
  have hsq : (x ^ 2 + 2 * x + 1) ≤ y ^ 2 := by
    have hs : (x + 1) ^ 2 ≤ y ^ 2 := by
      gcongr
      omega
    nlinarith
  have hbound : (x ^ 2 + 2 * x + 1) * x ^ k ≤ y ^ 2 * y ^ k :=
    Nat.mul_le_mul hsq hpk
  have hg : (2 * x + 1) * x ^ k ≤ n := by
    rw [hk, pow_add, pow_add] at hxy
    nlinarith
  have hlarge : 2 * x * x ^ k < n := by nlinarith
  have hns : (2 * x * x ^ k) ^ 2 < n ^ 2 := by gcongr
  have hprod : x ^ 2 * x ^ k ≤ x ^ 2 * x ^ k * x ^ k := by
    calc
      x ^ 2 * x ^ k = x ^ 2 * x ^ k * 1 := by simp
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  rw [heq, hk, pow_add]
  nlinarith
