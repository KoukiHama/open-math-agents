import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R1_H1_R2
import Mathlib.Algebra.Order.BigOperators.Expect

namespace R4H1R4H2R1H1R2H2Proof
open Finset
open scoped BigOperators

theorem h2_main : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R1_H1_R2.H2 := by
  intro n c k S _ _ f hn4
  dsimp only
  intro hlt
  set r := 2 * (n.sqrt / 2)
  have hr_pos : 0 < r := by
    have hsqrt : 2 ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
    dsimp only [r]
    omega
  have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (by omega : 0 < n)
  have hS_pos : (0 : ℚ) < (Fintype.card S : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  have hr_pos_q : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr hr_pos
  have hpow_pos : (0 : ℚ) < (2 : ℚ) ^ (n + c) := by positivity
  have hnk_pos : (0 : ℚ) < (n : ℚ) ^ k := by positivity
  have hcard_z : (Fintype.card ((Fin n → Bool) × (Fin c → Bool)) : ℚ) = (2 : ℚ) ^ (n + c) := by
    simp [Fintype.card_prod, pow_add]
  have hsum_fin : ∀ θ z,
      (∑ j : Fin r, ((f θ z j.val).toNat : ℚ)) =
        ((∑ j ∈ range r, (f θ z j).toNat : ℕ) : ℚ) := by
    intro θ z
    rw [Nat.cast_sum, ← Fin.sum_univ_eq_sum_range (fun j => ((f θ z j).toNat : ℚ)) r]
  have hexp_eq :
      (𝔼 θ : S, 𝔼 z : (Fin n → Bool) × (Fin c → Bool),
          𝔼 j : Fin r, ((f θ z j.val).toNat : ℚ)) =
        (((∑ θ : S, ∑ z : (Fin n → Bool) × (Fin c → Bool),
            ∑ j ∈ range r, (f θ z j).toNat : ℕ) : ℚ)) /
          ((2 ^ (n + c) * Fintype.card S * r : ℕ) : ℚ) := by
    simp only [Fintype.expect_eq_sum_div_card, Fintype.card_fin, hcard_z, hsum_fin]
    simp only [← sum_div, div_div, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    congr 1
    ring
  rw [hexp_eq] at hlt
  have hden_pos : (0 : ℚ) < ((2 ^ (n + c) * Fintype.card S * r : ℕ) : ℚ) := by
    push_cast
    positivity
  have hmul :
      (((∑ θ : S, ∑ z : (Fin n → Bool) × (Fin c → Bool),
          ∑ j ∈ range r, (f θ z j).toNat : ℕ) : ℚ)) * (n : ℚ) ^ k <
        ((2 ^ (n + c) * Fintype.card S * r : ℕ) : ℚ) := by
    have h1 := (div_lt_div_iff₀ hden_pos hnk_pos).mp hlt
    simpa [one_mul] using h1
  exact (Nat.cast_lt (α := ℚ)).mp (by push_cast at hmul ⊢; exact hmul)

end R4H1R4H2R1H1R2H2Proof

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R1_H1_R2.H2 :=
  R4H1R4H2R1H1R2H2Proof.h2_main
