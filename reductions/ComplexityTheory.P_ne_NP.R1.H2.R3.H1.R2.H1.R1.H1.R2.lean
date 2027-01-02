import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R2_H1_R1
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R2.H1.R1.H1.R2 of step ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R2.H1.R1.H1
-- Credit: @Zauberio

/-!
# Negated Hard-Core Predicate with Quadratic Advantage Bound (`ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R2.H1.R1.H1`)

Reduces the existence of a length-preserving injective OWP with a hard-core predicate (`ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R2.H1.R1.H1`)
to the existence of `(f, bit)` with separate polytime computability and quadratic advantage bound
`< 1/2 + 1 / (2 * (n + 1)^2)` (`H1`), witnessing `(f, fun x => !(bit x))` via polytime closure (`H2`).
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R2_H1_R1_H1_R2

open ComplexityTheory Finset

/-- Length-preserving injective OWP with quadratically hard-core predicate (`1 / (2 * (n + 1)^2)`). -/
def H1 : Prop :=
  ∃ (f : List Bool → List Bool) (bit : List Bool → Bool),
    IsPolyTime f ∧ IsPolyTime bit ∧ Function.Injective f ∧
    (∀ x, (f x).length = x.length) ∧
    ∀ P : List Bool × List Bool → Bool, IsPolyTime P → ∃ n : ℕ,
      ∀ r : List Bool, r.length ≤ n + 2 →
        ((univ.filter fun x : Fin n → Bool =>
          P (f (List.ofFn x), r) = bit (List.ofFn x)).card : ℚ) / 2 ^ n <
            1/2 + 1 / (2 * ((n : ℚ) + 1) ^ 2)

/-- Polynomial-time closure of negated hard-core bit consing and predictor output negation. -/
def H2 : Prop :=
  (∀ (f : List Bool → List Bool) (bit : List Bool → Bool),
    IsPolyTime f → IsPolyTime bit → IsPolyTime (fun x => (!(bit x)) :: f x)) ∧
  (∀ P : List Bool × List Bool → Bool, IsPolyTime P → IsPolyTime (fun p : List Bool × List Bool => !(P p)))

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R2_H1_R1.H1 := by
  rintro ⟨f, bit, hf, hbit, hinj, hlen, hsec⟩ ⟨hCons, hNeg⟩
  refine ⟨f, fun x => !(bit x), hCons f bit hf hbit, hinj, hlen, fun P hP => ?_⟩
  obtain ⟨n, hn⟩ := hsec (fun p => !(P p)) (hNeg P hP)
  refine ⟨n, fun r hr => ?_⟩
  have hlt : ((univ.filter fun x : Fin n → Bool =>
      (!(P (f (List.ofFn x), r))) = bit (List.ofFn x)).card : ℚ) / 2 ^ n <
      1 / 2 + 1 / (2 * ((n : ℚ) + 1) ^ 2) := hn r hr
  have hfilt : (univ.filter fun x : Fin n → Bool => P (f (List.ofFn x), r) = !(bit (List.ofFn x))) =
      (univ.filter fun x : Fin n → Bool => (!(P (f (List.ofFn x), r))) = bit (List.ofFn x)) := by
    ext x; simp only [mem_filter, mem_univ, true_and]
    cases P (f (List.ofFn x), r) <;> cases bit (List.ofFn x) <;> decide
  have hcard_eq : ((univ.filter fun x : Fin n → Bool => P (f (List.ofFn x), r) = !(bit (List.ofFn x))).card : ℚ) / 2 ^ n =
      ((univ.filter fun x : Fin n → Bool => (!(P (f (List.ofFn x), r))) = bit (List.ofFn x)).card : ℚ) / 2 ^ n := by
    rw [hfilt]
  rw [hcard_eq]
  have hmono : (1 : ℚ) / (2 * ((n : ℚ) + 1) ^ 2) ≤ 1 / (2 * ((n : ℚ) + 1)) := by
    have hpos : (0 : ℚ) < (n : ℚ) + 1 := by positivity
    have hle : 2 * ((n : ℚ) + 1) ≤ 2 * ((n : ℚ) + 1) ^ 2 := by nlinarith
    exact one_div_le_one_div_of_le (by positivity) hle
  exact lt_of_lt_of_le hlt (add_le_add (le_refl (1 / 2)) hmono)

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R2_H1_R1_H1_R2
