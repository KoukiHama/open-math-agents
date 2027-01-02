import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3_H3_R4_H1_R3
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R3.H3.R4.H1.R3.H1.R3 of step ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R3.H3.R4.H1.R3.H1
-- Credit: @Zauberio

/-!
# Direct (Un-Complemented) High-Support Ternary SIS Kernel (`< 1 / (n + 1)^k`)
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3_H3_R4_H1_R3_H1_R3

open Turing Finset
open scoped BigOperators

/-- Direct high-support ternary SIS kernel hardness (`< 1 / (n + 1)^k`). -/
def H1 : Prop :=
  let colVal := fun (d : ℕ) (a : List Bool) (i : ℕ) =>
    ∑ j ∈ range d, (a[i*d+j]?.getD false).toNat * 2^j
  let enc := fun p : ℕ × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some
  ∀ (fv : ℕ × List Bool × List Bool → List Bool) (coins : Polynomial ℕ),
    Nonempty (TM2ComputableInPolyTime enc id fv) →
    ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ r : Fin (coins.eval n) → Bool,
      let d := n.sqrt / 2
      let out := fun x : Fin n → Bool => fv (n, List.ofFn x, List.ofFn r)
      ((@Finset.filter (Fin n → Bool) (fun x =>
        let a := (List.ofFn x).drop (2*d)
        let m := (out x).take (2*d)
        let p := ((out x).drop n).take (2*d)
        (out x).length = 2*n ∧
        (∀ i : Fin (2*d), p[i.val]?.getD false = true → m[i.val]?.getD false = true) ∧
        (∃ i : Fin (2*d), m[i.val]?.getD false = true) ∧
        (∑ i ∈ range (2*d),
          (if m[i]?.getD false then
            if p[i]?.getD false then (colVal d a i : ZMod (2^d)) else -(colVal d a i : ZMod (2^d))
           else 0)) = 0 ∧
        d < 6 * (univ.filter fun i : Fin (2*d) => m[i.val]?.getD false = true).card)
        (fun _ => Classical.propDecidable _) univ).card : ℚ) / (2 : ℚ)^n < 1 / ((n : ℚ) + 1)^k

/-- Bitwise-complement output closure for `TM2ComputableInPolyTime` bitstring functions. -/
def H2 : Prop :=
  let enc := fun p : ℕ × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some
  ∀ fp : ℕ × List Bool × List Bool → List Bool,
    Nonempty (TM2ComputableInPolyTime enc id fp) →
    Nonempty (TM2ComputableInPolyTime enc id (fun p => (fp p).map (!·)))

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3_H3_R4_H1_R3.H1 := by
  intro hDir hNeg fv coins hfv k
  exact hDir (fun p => (fv p).map (!·)) coins (hNeg fv hfv) k

end OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3_H3_R4_H1_R3_H1_R3
