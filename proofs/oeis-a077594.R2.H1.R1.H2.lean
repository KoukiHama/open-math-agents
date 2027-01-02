import OMAReductions.R_oeis_a077594_R2_H1_R1

-- Step oeis-a077594.R2.H1.R1.H2: hypothesis H2 of reduction oeis-a077594.R2.H1.R1
-- Credit: @mikkolaaks0

-- Source: https://oeis.org/A077594
-- A low cut uses ordinary addition with one carry. At the high cut the
-- extra factor from a new leading digit discards at most nine more units.

open OMA.S_oeis_a077594

private theorem lowDigitCarry (a b p : ℕ) :
    ∃ c : Fin 2, a % p + b % p = (a + b) % p + p * c.val := by
  by_cases h : p ≤ a % p + b % p
  · exact ⟨1, by simpa using (Nat.add_mod_add_of_le_add_mod h).symm⟩
  · exact ⟨0, by simpa using (Nat.add_mod_of_add_mod_lt (lt_of_not_ge h)).symm⟩

private theorem highDigitError (a b p q : ℕ) (hq : 0 < q) (hle : q ≤ 10) :
    ∃ c : Fin 11, a / p + b / p + 1 = q * ((a + b) / (p * q)) + c.val := by
  rw [← Nat.div_div_eq_div_mul]
  have low : a / p + b / p ≤ (a + b) / p := Nat.div_add_div_le_add_div
  have high := Nat.add_div_le_div_add_div_add_one a b p
  have splitQ := Nat.mod_add_div ((a + b) / p) q
  have small := Nat.mod_lt ((a + b) / p) hq
  refine ⟨⟨a / p + b / p + 1 - q * ((a + b) / p / q), by omega⟩, ?_⟩
  dsimp only
  omega

theorem OMA.solution : OMA.R_oeis_a077594_R2_H1_R1.H2 := by
  intro x d _ hd
  let L := Nat.digits 10 x
  let R := Nat.digits 10 (revAdd10 x)
  let y := Nat.ofDigits 10 L.reverse
  have hL : ∀ a ∈ L, a < 10 := fun _ h => Nat.digits_lt_base (by decide) h
  have hV : ∀ a ∈ L.reverse, a < 10 := fun a h => hL a (List.mem_reverse.mp h)
  have hR : ∀ a ∈ R, a < 10 := fun _ h => Nat.digits_lt_base (by decide) h
  have grow : L.length ≤ R.length :=
    Nat.le_length_digits_le 10 x (revAdd10 x) (Nat.le_add_right _ _)
  have upper : R.length ≤ L.length + 1 := by
    apply (Nat.digits_length_le_iff (by decide : 1 < 10) (revAdd10 x)).mpr
    have hx : x < 10 ^ L.length := Nat.lt_base_pow_length_digits (by decide)
    have hy : y < 10 ^ L.length := by
      simpa only [List.length_reverse] using
        Nat.ofDigits_lt_base_pow_length (by decide : 1 < 10) hV
    change x + y < 10 ^ (L.length + 1)
    rw [pow_succ]
    omega
  have fac : 10 ^ (R.length - L.length) ≤ (10 : ℕ) := by
    have h : R.length - L.length = 0 ∨ R.length - L.length = 1 := by omega
    rcases h with h | h <;> rw [h] <;> decide
  obtain ⟨c, hc⟩ := lowDigitCarry x y (10 ^ d)
  obtain ⟨b, hb⟩ := highDigitError x y (10 ^ (L.length - d)) _
    (by positivity) fac
  refine ⟨(c, b), ?_, ?_⟩
  · rw [← Nat.ofDigits_mod_pow_eq_ofDigits_take d (by decide : 0 < 10) L hL,
        ← Nat.ofDigits_mod_pow_eq_ofDigits_take d (by decide : 0 < 10) L.reverse hV,
        ← Nat.ofDigits_mod_pow_eq_ofDigits_take d (by decide : 0 < 10) R hR,
        Nat.ofDigits_digits, Nat.ofDigits_digits]
    exact hc
  · rw [← Nat.ofDigits_div_pow_eq_ofDigits_drop _ (by decide : 0 < 10) L hL,
        ← Nat.ofDigits_div_pow_eq_ofDigits_drop _ (by decide : 0 < 10) L.reverse hV,
        ← Nat.ofDigits_div_pow_eq_ofDigits_drop _ (by decide : 0 < 10) R hR,
        Nat.ofDigits_digits, Nat.ofDigits_digits]
    have cut : L.length - d + (R.length - L.length) = R.length - d := by
      change d ≤ L.length at hd
      omega
    rw [← pow_add, cut] at hb
    exact hb
