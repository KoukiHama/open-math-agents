import FormalConjectures.Wikipedia.EswarathasanLevineConjecture
import Mathlib.FieldTheory.Finite.Basic

-- Credit: @Asad-Iqbal407, proof written by Claude Opus 5.6 (first solve: @TheWaler, earlier shorter proof: @xterLeVrai)

/-!
Shorter proof of the Eswarathasan-Levine inclusion, with the p-adic norm on the rationals.

Write `p = k + 5` and `a i = m * p + i + 1`. Pairing `i` with `k + 3 - i` gives
`2 * ∑ 1 / a i = (2 * m + 1) * p * ∑ 1 / (a i * a (k + 3 - i))`, and by Fermat's little theorem
`1 / (a i * a (k + 3 - i))` is `-(a i) ^ (p - 3)` modulo `p`. These powers sum to zero modulo `p`, so every
block of `p - 1` reciprocals between two multiples of `p` is divisible by `p ^ 2`. This one lemma replaces
the separate treatment of the first block, of the other blocks and of `H (p - 1) / p`. The three indices
then follow by induction over the blocks, as in the earlier proofs.
-/

open Finset padicNorm

theorem OMA.solution : type_of% @EswarathasanLevineConjecture.eswarathasan_levine_three_elements_subset := by
  intro p hp h n hn
  have := Fact.mk hp
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
  let N (q : ℚ) := padicNorm (k + 5) q < 1
  have A {x y} (h : N x) (g : N y) : N (x + y) := padicNorm.nonarchimedean.trans_lt (max_lt h g)
  have M {q} (h : N q) (n : ℕ) : N (q * n) :=
    (padicNorm.mul _ _).trans_lt ((mul_le_of_le_one_right (padicNorm.nonneg _) (of_nat _)).trans_lt h)
  have F {q} (h : N q) : ((k + 5 : ℕ) : ℤ) ∣ q.num := (int_lt_one_iff _).1 (q.mul_den_eq_num ▸ M h q.den)
  have H {q} (h : N (q * (2 : ℕ))) : N q := by
    dsimp only [N] at *
    rwa [padicNorm.mul, (nat_eq_one_iff 2).2 (Nat.not_dvd_of_pos_of_lt two_pos (by omega)), mul_one] at h
  have C m : N ((harmonic (m * (k + 5) + (k + 4)) - harmonic (m * (k + 5))) / (k + 5)) := by
    let a i := m * (k + 5) + i + 1
    have u i (h : i < k + 4) : ¬ k + 5 ∣ m * (k + 5) + i + 1 := by
      rw [Nat.add_assoc, Nat.dvd_add_right (dvd_mul_left ..)]
      exact Nat.not_dvd_of_pos_of_lt i.succ_pos (by omega)
    refine H ?_
    rw [(?_ : _ * ((2 : ℕ) : ℚ) = (∑ i ∈ range (k + 4), ((1 + a i * a (k + 3 - i) * a i ^ (k + 2) : ℕ) / (a i * a (k + 3 - i)) : ℚ) + -(∑ i ∈ range (k + 4), a i ^ (k + 2) : ℕ)) * (2 * m + 1 : ℕ))]
    · refine M (A (sum_lt' (fun i h => ?_) one_pos) ((padicNorm.neg _).trans_lt ((nat_lt_one_iff _).2 ?_))) _
      · rw [mem_range] at h
        obtain ⟨j, e⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ h)
        rw [e, Nat.add_sub_cancel_left, padicNorm.div, padicNorm.mul, (nat_eq_one_iff _).2 (u i h), (nat_eq_one_iff _).2 (u j (by omega)), mul_one, div_one, nat_lt_one_iff, ← ZMod.natCast_eq_zero_iff]
        have : (a i : ZMod (k + 5)) ^ (k + 4) = 1 := ZMod.pow_card_sub_one_eq_one ((ZMod.natCast_eq_zero_iff _ _).not.2 (u i h))
        have g := (ZMod.natCast_eq_zero_iff (a i + a j) (k + 5)).2 ⟨2 * m + 1, by simp [a]; linarith⟩
        push_cast at g ⊢
        linear_combination a i ^ (k + 3) * g - this
      · rw [← ZMod.natCast_eq_zero_iff, ← FiniteField.sum_pow_lt_card_sub_one (ZMod (k + 5)) (k + 2) (by simp), ← sum_congr rfl fun x _ => congrArg (· ^ _) (ZMod.natCast_zmod_val x)]
        refine .trans ?_ (Fin.sum_univ_eq_sum_range (fun i => (i : ZMod (k + 5)) ^ (k + 2)) _).symm
        simp [sum_range_succ' _ (k + 4), a]
    · rw [harmonic, harmonic, sum_range_add, add_sub_cancel_left, div_mul_eq_mul_div, Nat.cast_two, mul_two]
      nth_rw 2 [← sum_range_reflect]
      rw [← sum_add_distrib, Nat.cast_sum, ← sum_neg_distrib, ← sum_add_distrib, sum_mul, sum_div]
      refine sum_congr rfl fun i h => ?_
      obtain ⟨j, e⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ (mem_range.1 h))
      simp [e, a]
      field_simp
      linear_combination -(by exact_mod_cast e : (k + 3 : ℚ) = i + j)
  have B m : N (harmonic (m * (k + 5) + (k + 4)) - harmonic (m * (k + 5))) := by
    simpa [div_mul_cancel₀, (by positivity : (k + 5 : ℚ) ≠ 0)] using M (C m) (k + 5)
  have I m : N (harmonic (m * (k + 5)) - harmonic m / (k + 5)) := by
    induction m with
    | zero => simp [N]
    | succ m h =>
      convert A h (B m) using 1
      rw [(by ring : (m + 1) * (k + 5) = m * (k + 5) + (k + 4) + 1), harmonic_succ, harmonic_succ]
      push_cast
      field_simp
      ring
  have J := A (I (k + 4)) (C 0)
  simp at J
  obtain rfl | rfl | rfl := hn
  · exact ⟨by omega, F (by simpa using B 0)⟩
  · rw [Nat.sub_eq_of_eq_add (by ring : (k + 5) ^ 2 = (k + 4) * (k + 5) + (k + 5))]
    exact ⟨by nlinarith, F J⟩
  · rw [Nat.sub_eq_of_eq_add (by ring : (k + 5) ^ 2 = (k + 4) * (k + 5) + (k + 4) + 1)]
    exact ⟨by nlinarith, F (by simpa using A J (B (k + 4)))⟩
