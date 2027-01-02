import OMAReductions.R_formulas_vs_linear_circuits_R2
import Mathlib

/-! Separate the trivial constant factor c = 0 from positive constants 1 <= c. -/

namespace OMA.R_formulas_vs_linear_circuits_R2_H2_R1

open OMA.S_formulas_vs_linear_circuits

/-- Degenerate case c = 0. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ (m : ℕ) (K : Circuit)
      (M : ((Fin m → Bool) → Prop) → ((Fin m → Bool) → Prop) → ℕ),
    1 ≤ m ∧ K.Valid m ∧ K.gates.length ≤ m ∧
    (∀ P Q : (Fin m → Bool) → Prop, (∀ x y, P x → Q y → False) ∨
      (∃ j : Fin m, ∀ x y : Fin m → Bool, P x → Q y → x j ≠ y j) → M P Q ≤ 1) ∧
    (∀ (P Q : (Fin m → Bool) → Prop) (b : (Fin m → Bool) → Bool),
      M P Q ≤ M (fun x => P x ∧ b x = true) Q + M (fun x => P x ∧ b x = false) Q) ∧
    (∀ (P Q : (Fin m → Bool) → Prop) (b : (Fin m → Bool) → Bool),
      M P Q ≤ M P (fun x => Q x ∧ b x = true) + M P (fun x => Q x ∧ b x = false)) ∧
    0 < M (fun x => K.eval (List.ofFn x) = true) (fun y => K.eval (List.ofFn y) = false)

/-- Positive constant regime 1 <= c. -/
def H2 : Prop :=
  ∀ c k : ℕ, 1 ≤ c → ∃ (m : ℕ) (K : Circuit)
      (M : ((Fin m → Bool) → Prop) → ((Fin m → Bool) → Prop) → ℕ),
    1 ≤ m ∧ K.Valid m ∧ K.gates.length ≤ m ∧
    (∀ P Q : (Fin m → Bool) → Prop, (∀ x y, P x → Q y → False) ∨
      (∃ j : Fin m, ∀ x y : Fin m → Bool, P x → Q y → x j ≠ y j) → M P Q ≤ 1) ∧
    (∀ (P Q : (Fin m → Bool) → Prop) (b : (Fin m → Bool) → Bool),
      M P Q ≤ M (fun x => P x ∧ b x = true) Q + M (fun x => P x ∧ b x = false) Q) ∧
    (∀ (P Q : (Fin m → Bool) → Prop) (b : (Fin m → Bool) → Bool),
      M P Q ≤ M P (fun x => Q x ∧ b x = true) + M P (fun x => Q x ∧ b x = false)) ∧
    c * ((m+2)^4 + 1)^k <
      M (fun x => K.eval (List.ofFn x) = true) (fun y => K.eval (List.ofFn y) = false)

theorem main : H1 → H2 → OMA.R_formulas_vs_linear_circuits_R2.H2 := by
  intro h1 h2 c k
  by_cases hc0 : c = 0
  · subst hc0
    simpa using h1 k
  · exact h2 c k (by omega)

end OMA.R_formulas_vs_linear_circuits_R2_H2_R1
