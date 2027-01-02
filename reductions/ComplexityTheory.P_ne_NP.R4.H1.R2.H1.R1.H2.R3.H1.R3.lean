import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1_H2_R3
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R1.H2.R3.H1.R3 of step ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R1.H2.R3.H1
-- Credit: @Zauberio

/-!
# Strictly Ordered Blum-Integer (`a % 4 = 3 ∧ b % 4 = 3 ∧ a < b`) Factoring
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1_H2_R3_H1_R3

open Turing BitstringEncoding

/-- Strictly ordered Blum-integer (`a % 4 = 3 ∧ b % 4 = 3 ∧ a < b`) factoring hardness. -/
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
          a.Prime ∧ b.Prime ∧ a < b ∧ a % 4 = 3 ∧ b % 4 = 3 ∧ f (invert (n,y,List.ofFn z.2)) ≠ y)
          (fun _ => Classical.propDecidable _) Finset.univ).card : ℚ) /
          (2 : ℚ)^(n + coins.eval n)

/-- Lower-bound subset-filter probability monotonicity for finite uniform distributions. -/
def H2 : Prop :=
  ∀ (α : Type) [Fintype α] (P Q : α → Prop) [DecidablePred P] [DecidablePred Q] (D B : ℚ),
    0 < D → (∀ x, P x → Q x) →
    B ≤ ((@Finset.filter α P _ Finset.univ).card : ℚ) / D →
    B ≤ ((@Finset.filter α Q _ Finset.univ).card : ℚ) / D

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1_H2_R3.H1 := by
  rintro ⟨c, hBlum⟩ hMono
  refine ⟨c, fun invert coins hInv => ?_⟩
  obtain ⟨N, hN⟩ := hBlum invert coins hInv
  refine ⟨N, fun n hn => ?_⟩
  exact @hMono ((Fin n → Bool) × (Fin (coins.eval n) → Bool)) _ _ _
    (fun _ => Classical.propDecidable _) (fun _ => Classical.propDecidable _)
    ((2 : ℚ)^(n + coins.eval n)) (1 / (n : ℚ)^c) (by positivity)
    (fun z hz => ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.2.2⟩) (hN n hn)

end OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1_H2_R3_H1_R3
