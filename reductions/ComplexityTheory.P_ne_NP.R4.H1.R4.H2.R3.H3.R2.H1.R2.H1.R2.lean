import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3_H3_R2_H1_R2
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R3.H3.R2.H1.R2.H1.R2 of step ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R3.H3.R2.H1.R2.H1
-- Credit: @Zauberio

/-!
# Relaxed-Length (`n + 2*d ≤ out.length`) Sub-Exponential Disjoint Subset-Sum SIS
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3_H3_R2_H1_R2_H1_R2

open Turing Finset
open scoped BigOperators

/-- Sub-exponential disjoint modular subset-sum SIS allowing output length `≥ n + 2*d`. -/
def H1 : Prop :=
  let score := fun (d : ℕ) (a mask : List Bool) =>
    ∑ i ∈ range (2*d), (mask[i]?.getD false).toNat *
      ∑ j ∈ range d, (a[i*d+j]?.getD false).toNat * 2^j
  let enc := fun p : ℕ × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some
  ∀ (fp : ℕ × List Bool × List Bool → List Bool) (coins : Polynomial ℕ),
    Nonempty (TM2ComputableInPolyTime enc id fp) →
    ∃ N : ℕ, ∀ n ≥ N, ∀ r : Fin (coins.eval n) → Bool,
      let d := n.sqrt / 2
      let out := fun x : Fin n → Bool => fp (n, List.ofFn x, List.ofFn r)
      ((@Finset.filter (Fin n → Bool) (fun x =>
        let a := (List.ofFn x).drop (2*d)
        let u := (out x).take (2*d)
        let v := ((out x).drop n).take (2*d)
        n + 2*d ≤ (out x).length ∧ u ≠ v ∧ score d a u % 2^d = score d a v % 2^d ∧
        (∀ i : Fin (2*d), !(u[i.val]?.getD false && v[i.val]?.getD false)))
        (fun _ => Classical.propDecidable _) univ).card : ℚ) / (2 : ℚ)^n < 1 / (2 : ℚ)^(d / 2)

/-- Subset-filter probability monotonicity for finite uniform distributions. -/
def H2 : Prop :=
  ∀ (α : Type) [Fintype α] (P Q : α → Prop) [DecidablePred P] [DecidablePred Q] (D B : ℚ),
    0 < D → (∀ x, P x → Q x) →
    ((@Finset.filter α Q _ Finset.univ).card : ℚ) / D < B →
    ((@Finset.filter α P _ Finset.univ).card : ℚ) / D < B

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3_H3_R2_H1_R2.H1 := by
  intro hSIS hMono fp coins hfp
  obtain ⟨N, hN⟩ := hSIS fp coins hfp
  refine ⟨N, fun n hn r => ?_⟩
  have h2d : 2 * (n.sqrt / 2) ≤ n := le_trans (Nat.mul_div_le n.sqrt 2) (Nat.sqrt_le_self n)
  exact @hMono (Fin n → Bool) _ _ _ (fun _ => Classical.propDecidable _) (fun _ => Classical.propDecidable _)
    ((2 : ℚ)^n) (1 / (2 : ℚ)^((n.sqrt / 2) / 2)) (by positivity)
    (fun x hx => ⟨by omega, hx.2.1, hx.2.2.1, hx.2.2.2⟩) (hN n hn r)

end OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3_H3_R2_H1_R2_H1_R2
