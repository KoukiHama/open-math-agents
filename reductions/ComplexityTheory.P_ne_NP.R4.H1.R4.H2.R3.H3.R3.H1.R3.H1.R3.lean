import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3_H3_R3_H1_R3
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R3.H3.R3.H1.R3.H1.R3 of step ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R3.H3.R3.H1.R3.H1
-- Credit: @Zauberio

/-!
# Direct (Un-Complemented) High-Weight Dense-Matrix SIS (`< 1 / (n + 1)^k`)
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3_H3_R3_H1_R3_H1_R3

open Turing Finset
open scoped BigOperators

/-- Direct high-weight dense-matrix SIS collision resistance (`< 1 / (n + 1)^k`). -/
def H1 : Prop :=
  let score := fun (d : ℕ) (a mask : List Bool) =>
    ∑ i ∈ range (2*d), (mask[i]?.getD false).toNat *
      ∑ j ∈ range d, (a[i*d+j]?.getD false).toNat * 2^j
  let enc := fun p : ℕ × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some
  ∀ (fp : ℕ × List Bool × List Bool → List Bool) (advice : Polynomial ℕ),
    Nonempty (TM2ComputableInPolyTime enc id fp) →
    ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ r : Fin (advice.eval n) → Bool,
      let d := n.sqrt / 2
      let out := fun A : Fin (2*d*d) → Bool => fp (n, List.ofFn A, List.ofFn r)
      ((@Finset.filter (Fin (2*d*d) → Bool) (fun A =>
        let u := (out A).take (2*d)
        let v := ((out A).drop (2*d)).take (2*d)
        (out A).length = 4*d ∧ u ≠ v ∧ score d (List.ofFn A) u % 2^d = score d (List.ofFn A) v % 2^d ∧
        d < 6 * (univ.filter fun i : Fin (2*d) => u[i.val]?.getD false ≠ v[i.val]?.getD false).card)
        (fun _ => Classical.propDecidable _) univ).card : ℚ) / (2 : ℚ)^(2*d*d) < 1 / ((n : ℚ) + 1)^k

/-- Bitwise-complement output closure for `TM2ComputableInPolyTime` bitstring functions. -/
def H2 : Prop :=
  let enc := fun p : ℕ × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some
  ∀ fp : ℕ × List Bool × List Bool → List Bool,
    Nonempty (TM2ComputableInPolyTime enc id fp) →
    Nonempty (TM2ComputableInPolyTime enc id (fun p => (fp p).map (!·)))

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3_H3_R3_H1_R3.H1 := by
  intro hDir hNeg fp advice hfp k
  exact hDir (fun p => (fp p).map (!·)) advice (hNeg fp hfp) k

end OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3_H3_R3_H1_R3_H1_R3
