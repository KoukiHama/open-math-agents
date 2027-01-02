import OMAStatements.S_mo_511838_c2

open OMA.S_mo_511838_c2
open Finset

namespace OMA.P_mo_511838_c2

def alternating (k x : ℕ) : ℚ :=
  ∑ j ∈ range (k + 1), (k.choose j : ℚ) * ((-1 : ℚ) ^ j / ((x : ℚ) + j + 1))

lemma alternating_succ (k x : ℕ) :
    alternating (k + 1) x = alternating k x - alternating k (x + 1) := by
  unfold alternating
  rw [Finset.sum_choose_succ_mul (fun j _ => (-1 : ℚ) ^ j / ((x : ℚ) + j + 1))]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [show (x : ℚ) + ((j + 1 : ℕ) : ℚ) + 1 = ((x + 1 : ℕ) : ℚ) + j + 1 by
    push_cast
    ring]
  rw [pow_succ]
  simp [neg_div]

lemma alternating_value (k x : ℕ) :
    alternating k x = 1 / (((x + k + 1 : ℕ) : ℚ) * ((x + k).choose k : ℚ)) := by
  induction k generalizing x with
  | zero => simp [alternating]
  | succ k ih =>
    rw [alternating_succ, ih, ih]
    let b := (x + k + 1).choose k
    let c := (x + k + 1).choose (k + 1)
    have hb : (b : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (n := x + k + 1) (k := k) (by omega)).ne'
    have hc : (c : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (n := x + k + 1) (k := k + 1) (by omega)).ne'
    have hb₁ : (x + k + 1) * (x + k).choose k = b * (x + 1) := by
      simpa [b, Nat.mul_comm ((x + k).choose k), show x + k + 1 - k = x + 1 by omega]
        using Nat.choose_mul_succ_eq (x + k) k
    have hc₁ : c * (k + 1) = b * (x + 1) := by
      simpa [b, c, show x + k + 1 - k = x + 1 by omega]
        using Nat.choose_succ_right_eq (x + k + 1) k
    have hrel : (c : ℚ) * ((k : ℚ) + 1) = (b : ℚ) * ((x : ℚ) + 1) := by
      exact_mod_cast hc₁
    rw [← Nat.cast_mul, hb₁, show x + 1 + k = x + k + 1 by omega,
      show x + (k + 1) = x + k + 1 by omega]
    change 1 / ((b * (x + 1) : ℕ) : ℚ) - 1 / (((x + k + 1 + 1 : ℕ) : ℚ) * b) =
      1 / (((x + k + 1 + 1 : ℕ) : ℚ) * c)
    push_cast
    field_simp [hb, hc]
    linear_combination hrel

lemma even_count (m : ℕ) :
    (∑ j ∈ range (2 * m + 1), if Even j then (1 : ℚ) else 0) = (m : ℚ) + 1 := by
  induction m with
  | zero =>
    simp only [mul_zero, Finset.sum_range_one, if_pos (show Even (0 : ℕ) from ⟨0, rfl⟩),
      Nat.cast_zero, zero_add]
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih]
    simp [Nat.not_even_two_mul_add_one, show 2 * m + 1 + 1 = 2 * (m + 1) by omega,
      even_two_mul, add_assoc]

end OMA.P_mo_511838_c2

open OMA.P_mo_511838_c2

theorem OMA.solution : type_of% @OMA.S_mo_511838_c2.main := by
  intro k N n hk he hN hn
  let x := N - k - 1
  let h := k / 2 + 1
  have hpow : 2 ≤ (2 : ℕ) ^ k := by
    simpa using (pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 2) (show 1 ≤ k by omega))
  have hx : x + k + 1 = N := by dsimp [x]; omega
  have hlow : 2 ^ k ≤ x + 1 := by omega
  have hh : (h : ℚ) ≠ 0 := by dsimp [h]; positivity
  let d : ℕ ↪ ℕ := ⟨fun j => h * (x + j + 1), by
    intro a b hab
    change h * (x + a + 1) = h * (x + b + 1) at hab
    have := Nat.eq_of_mul_eq_mul_left (show 0 < h by dsimp [h]; omega) hab
    omega⟩
  let w := fun j => if j < k + 1 then
      if Even j then x + j + 1 - k.choose j else k.choose j
    else 0
  let c := Function.extend d w (fun _ => 0)
  have hw (j : ℕ) : c (d j) = w j := d.injective.extend_apply _ _ _
  have hsub : (range (k + 1)).map d ⊆ Icc 2 n := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hi
    have hj' := mem_range.mp hj
    rw [mem_Icc]
    change 2 ≤ h * (x + j + 1) ∧ h * (x + j + 1) ≤ n
    exact ⟨le_trans (by omega) (Nat.le_mul_of_pos_left _ (by dsimp [h]; omega)),
      (Nat.mul_le_mul_left h (by omega)).trans hn⟩
  have hs : sumOf c n = ∑ j ∈ range (k + 1), (w j : ℚ) / (d j : ℚ) := by
    unfold sumOf
    rw [← Finset.sum_subset hsub]
    · simp [Finset.sum_map, hw]
    · intro i _ hi
      have hz : c i = 0 := by
        by_cases hpre : ∃ j, d j = i
        · obtain ⟨j, rfl⟩ := hpre
          rw [hw]
          exact if_neg (fun hj => hi (mem_map.mpr ⟨j, mem_range.mpr hj, rfl⟩))
        · exact Function.extend_apply' w _ _ hpre
      simp [hz]
  obtain ⟨m, hm⟩ := even_iff_exists_two_mul.mp he
  have hcount : (∑ j ∈ range (k + 1), if Even j then (1 : ℚ) else 0) = h := by
    change _ = ((k / 2 + 1 : ℕ) : ℚ)
    rw [hm, even_count, show 2 * m / 2 = m by omega, Nat.cast_add, Nat.cast_one]
  have hterm (j : ℕ) (hj : j ∈ range (k + 1)) :
      (w j : ℚ) / (d j : ℚ) = (if Even j then 1 else 0) / (h : ℚ) -
        ((k.choose j : ℚ) * ((-1 : ℚ) ^ j / ((x : ℚ) + j + 1))) / (h : ℚ) := by
    have hj' := mem_range.mp hj
    have hb : k.choose j ≤ x + j + 1 := (Nat.choose_le_two_pow k j).trans (by omega)
    have hd : (x : ℚ) + j + 1 ≠ 0 := by positivity
    change (w j : ℚ) / ((h * (x + j + 1) : ℕ) : ℚ) = _
    simp only [w, if_pos hj', Nat.cast_mul, Nat.cast_add, Nat.cast_one, neg_one_pow_eq_ite]
    split
    · rw [Nat.cast_sub hb]
      push_cast
      field_simp [hh, hd]
      <;> ring
    · push_cast
      field_simp [hh, hd]
      <;> ring
  have hgap : sumOf c n =
      1 - (1 : ℚ) / ((h * N * (N - 1).choose k : ℕ) : ℚ) := by
    rw [hs, Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_div,
      ← Finset.sum_div, hcount, div_self hh]
    change 1 - alternating k x / (h : ℚ) = _
    rw [alternating_value, hx, show x + k = N - 1 by omega]
    push_cast
    ring
  refine ⟨c, hgap, ?_⟩
  rw [hgap]
  have hp : 0 < (N - 1).choose k := Nat.choose_pos (by omega)
  have hgap_pos : (0 : ℚ) < 1 / ((h * N * (N - 1).choose k : ℕ) : ℚ) := by
    have hn' : 0 < N := by omega
    have hh' : 0 < h := by dsimp [h]; omega
    positivity
  linarith
