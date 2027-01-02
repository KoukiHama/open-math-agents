-- Credit: @CainMinami
import OMAReductions.R_oeis_a000043_R1_H2_R1_H1_R1_H3_R1_H2_R1

/-!
Proof of `oeis-a000043.R1.H2.R1.H1.R1.H3.R1.H2.R1.H1`:
no odd composite multiple `k` of 3 in `(301, 602]` with `k % 7 ≠ 1` satisfies `k ∣ 2 ^ k - 2`.
There are only 50 odd multiples of 3 in `(301, 602]`, namely `k = 303 + 6 * i` for `0 ≤ i < 50`,
and we verify by binary modular exponentiation that none with `k % 7 ≠ 1` has `2 ^ k % k = 2`.
-/

private def powModAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, b, e, m =>
    if e = 0 then 1 % m
    else
      let half := powModAux fuel b (e / 2) m
      let sq := (half * half) % m
      if e % 2 = 0 then sq else (sq * b) % m

private lemma powModAux_eq : ∀ fuel b e m : ℕ, e < 2 ^ fuel → powModAux fuel b e m = b ^ e % m
  | 0, b, e, m, he => by
    have h0 : e = 0 := by omega
    subst h0
    simp [powModAux]
  | fuel + 1, b, e, m, he => by
    unfold powModAux
    split_ifs with h0 h2
    · subst h0; simp
    · have hlt : e / 2 < 2 ^ fuel := by
        rw [Nat.pow_succ] at he
        omega
      have ih := powModAux_eq fuel b (e / 2) m hlt
      dsimp only
      rw [ih, ← Nat.mul_mod, ← pow_add, show e / 2 + e / 2 = e by omega]
    · have hlt : e / 2 < 2 ^ fuel := by
        rw [Nat.pow_succ] at he
        omega
      have ih := powModAux_eq fuel b (e / 2) m hlt
      dsimp only
      rw [ih, ← Nat.mul_mod, ← pow_add, Nat.mod_mul_mod, ← pow_succ,
        show e / 2 + e / 2 + 1 = e by omega]

private lemma check_all_50 :
    ∀ i : Fin 50,
      let k := 303 + 6 * i.val
      k % 7 = 1 ∨ powModAux 10 2 k k ≠ 2 := by
  decide

theorem OMA.solution : OMA.R_oeis_a000043_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro k hlo hhi hodd _ h3 h7 _ hdvd _ _ _
  obtain ⟨r, rfl⟩ := h3
  obtain ⟨t, ht⟩ := hodd
  have hi_lt : (3 * r - 303) / 6 < 50 := by omega
  have hk_eq : 303 + 6 * ((3 * r - 303) / 6) = 3 * r := by omega
  have hchk := check_all_50 ⟨(3 * r - 303) / 6, hi_lt⟩
  dsimp only at hchk
  rw [hk_eq] at hchk
  have hne : powModAux 10 2 (3 * r) (3 * r) ≠ 2 := hchk.resolve_left h7
  rw [powModAux_eq 10 2 (3 * r) (3 * r) (by omega)] at hne
  obtain ⟨q, hq⟩ := hdvd
  have h2le : 2 ≤ 2 ^ (3 * r) := by
    calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ (3 * r) := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow : 2 ^ (3 * r) = 3 * r * q + 2 := by omega
  have hmod : 2 ^ (3 * r) % (3 * r) = 2 := by
    rw [hpow, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  exact hne hmod
