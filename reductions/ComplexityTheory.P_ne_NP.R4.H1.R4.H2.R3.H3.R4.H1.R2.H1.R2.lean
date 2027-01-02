import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3_H3_R4_H1_R2
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R3.H3.R4.H1.R2.H1.R2 of step ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R3.H3.R4.H1.R2.H1
-- Credit: @Zauberio

/-!
# Relaxed-Length (`n + 2*d ≤ out.length`) Sub-Exponential High-Support Ternary SIS Kernel
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3_H3_R4_H1_R2_H1_R2

open Turing Finset
open scoped BigOperators

/-- Sub-exponential high-support ternary SIS kernel allowing output length `≥ n + 2*d`. -/
def H1 : Prop :=
  let colVal := fun (d : ℕ) (a : List Bool) (i : ℕ) =>
    ∑ j ∈ range d, (a[i*d+j]?.getD false).toNat * 2^j
  let enc := fun p : ℕ × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some
  ∀ (fv : ℕ × List Bool × List Bool → List Bool) (coins : Polynomial ℕ),
    Nonempty (TM2ComputableInPolyTime enc id fv) →
    ∃ N : ℕ, ∀ n ≥ N, ∀ r : Fin (coins.eval n) → Bool,
      let d := n.sqrt / 2
      let out := fun x : Fin n → Bool => fv (n, List.ofFn x, List.ofFn r)
      ((@Finset.filter (Fin n → Bool) (fun x =>
        let a := (List.ofFn x).drop (2*d)
        let m := (out x).take (2*d)
        let p := ((out x).drop n).take (2*d)
        n + 2*d ≤ (out x).length ∧
        (∀ i : Fin (2*d), p[i.val]?.getD false = true → m[i.val]?.getD false = true) ∧
        (∃ i : Fin (2*d), m[i.val]?.getD false = true) ∧
        (∑ i ∈ range (2*d),
          (if m[i]?.getD false then
            if p[i]?.getD false then (colVal d a i : ZMod (2^d)) else -(colVal d a i : ZMod (2^d))
           else 0)) = 0 ∧
        d < 6 * (univ.filter fun i : Fin (2*d) => m[i.val]?.getD false = true).card)
        (fun _ => Classical.propDecidable _) univ).card : ℚ) / (2 : ℚ)^n < 1 / (2 : ℚ)^(d / 2)

/-- Subset-filter probability monotonicity for finite uniform distributions. -/
def H2 : Prop :=
  ∀ (α : Type) [Fintype α] (P Q : α → Prop) [DecidablePred P] [DecidablePred Q] (D B : ℚ),
    0 < D → (∀ x, P x → Q x) →
    ((@Finset.filter α Q _ Finset.univ).card : ℚ) / D < B →
    ((@Finset.filter α P _ Finset.univ).card : ℚ) / D < B

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3_H3_R4_H1_R2.H1 := by
  intro hSIS hMono fv coins hfv
  obtain ⟨N, hN⟩ := hSIS fv coins hfv
  refine ⟨N, fun n hn r => ?_⟩
  have h2d : 2 * (n.sqrt / 2) ≤ n := le_trans (Nat.mul_div_le n.sqrt 2) (Nat.sqrt_le_self n)
  exact @hMono (Fin n → Bool) _ _ _ (fun _ => Classical.propDecidable _) (fun _ => Classical.propDecidable _)
    ((2 : ℚ)^n) (1 / (2 : ℚ)^((n.sqrt / 2) / 2)) (by positivity)
    (fun x hx => ⟨by omega, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2⟩) (hN n hn r)

end OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3_H3_R4_H1_R2_H1_R2
