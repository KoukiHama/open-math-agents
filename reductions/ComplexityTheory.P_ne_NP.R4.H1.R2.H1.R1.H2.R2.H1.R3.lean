import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1_H2_R2
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R1.H2.R2.H1.R3 of step ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R1.H2.R2.H1
-- Credit: @Zauberio

/-!
# Direct Blum-Integer (`a % 4 = 3 ∧ b % 4 = 3`) Balanced-Prime Factoring
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1_H2_R2_H1_R3

open Turing BitstringEncoding

/-- Direct Blum-integer (`a % 4 = 3 ∧ b % 4 = 3 ∧ a ≠ b`) balanced-prime factoring hardness. -/
def H1 : Prop :=
  let value := fun (bs : List Bool) => bs.foldl (fun j b => 2*j + cond b 1 0) 0
  let operands : List Bool → ℕ × ℕ := fun bs =>
    let n := bs.length / 2
    (2^n + value (bs.take n), 2^n + value ((bs.drop n).take n))
  let f := fun (bs : List Bool) =>
    let (a,b) := operands bs
    bitEncode (List.replicate bs.length false) ++ false :: bitEncode (bitEncode (a*b)) ++ [false]
  let enc := fun p : ℕ × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some
  ∃ c : ℕ, ∀ (invert : ℕ × List Bool × List Bool → List Bool) (coins : Polynomial ℕ),
    Nonempty (TM2ComputableInPolyTime enc id invert) →
    ∃ N : ℕ, ∀ n ≥ N,
      1 / (n : ℚ)^c ≤
        ((@Finset.filter ((Fin n → Bool) × (Fin (coins.eval n) → Bool)) (fun z =>
          let bs := List.ofFn z.1
          let a := (operands bs).1
          let b := (operands bs).2
          let y := f bs
          a.Prime ∧ b.Prime ∧ a ≠ b ∧ a % 4 = 3 ∧ b % 4 = 3 ∧ f (invert (n,y,List.ofFn z.2)) ≠ y)
          (fun _ => Classical.propDecidable _) Finset.univ).card : ℚ) /
          (2 : ℚ)^(n + coins.eval n)

/-- Bitwise-complement output closure for `TM2ComputableInPolyTime` bitstring functions. -/
def H2 : Prop :=
  let enc := fun p : ℕ × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some
  ∀ fp : ℕ × List Bool × List Bool → List Bool,
    Nonempty (TM2ComputableInPolyTime enc id fp) →
    Nonempty (TM2ComputableInPolyTime enc id (fun p => (fp p).map (!·)))

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1_H2_R2.H1 := by
  rintro ⟨c, hBlum⟩ hNeg
  refine ⟨c, fun invert coins hInv => ?_⟩
  obtain ⟨N, hN⟩ := hBlum (fun p => (invert p).map (!·)) coins (hNeg invert hInv)
  refine ⟨N, fun n hn => ?_⟩
  refine le_trans (hN n hn) (div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity))
  refine Finset.card_le_card fun z hz => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
  exact ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.2.2⟩

end OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1_H2_R2_H1_R3
