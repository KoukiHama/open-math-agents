import OMAReductions.R_yang_maximal_eigenvalue_k_electron_density_matrix_R2

/-! Separate the degenerate boundary sector (a = 0 or b = 0 or c = 0) from the strictly positive three-sector case (0 < a, 0 < b, 0 < c). -/

namespace OMA.R_yang_maximal_eigenvalue_k_electron_density_matrix_R2_H1_R1

open OMA.S_yang_maximal_eigenvalue_k_electron_density_matrix
open scoped BigOperators

/-- Boundary sector where at least one of a, b, c is zero. -/
def H1 : Prop := by
  classical
  let BasisIndex (M p : ℕ) := {s : Finset (Fin M) // s.card = p}
  let Form (M p : ℕ) := BasisIndex M p → ℂ
  let UnitForm {M p : ℕ} (x : Form M p) : Prop := ∑ s, ‖x s‖ ^ 2 = 1
  let topOverlap {M p q r : ℕ} (x : Form M p) (y : Form M q) (z : Form M r) : ℂ :=
    let inv (s t : Finset (Fin M)) := ∑ i ∈ s, (t.filter (fun j => j < i)).card
    ∑ s : BasisIndex M p, ∑ t : BasisIndex M q, ∑ u : BasisIndex M r,
      if Disjoint s.val t.val ∧ Disjoint s.val u.val ∧ Disjoint t.val u.val ∧
          s.val ∪ t.val ∪ u.val = Finset.univ then
        (-1 : ℂ) ^ (inv s.val t.val + inv s.val u.val + inv t.val u.val) * x s * y t * z u
      else 0
  exact ∀ a b c : ℕ, (a = 0 ∨ b = 0 ∨ c = 0) →
    ∀ (x : Form (2 * (a + b + c + 1)) (2 * a + 1))
      (y : Form (2 * (a + b + c + 1)) (2 * b + 1))
      (z : Form (2 * (a + b + c + 1)) (2 * c)),
      UnitForm x → UnitForm y → UnitForm z →
      ‖topOverlap x y z‖ ^ 2 ≤ yangBound (a + b + c + 1) (a + b + 1) a false

/-- Interior sector where a, b, c are all strictly positive. -/
def H2 : Prop := by
  classical
  let BasisIndex (M p : ℕ) := {s : Finset (Fin M) // s.card = p}
  let Form (M p : ℕ) := BasisIndex M p → ℂ
  let UnitForm {M p : ℕ} (x : Form M p) : Prop := ∑ s, ‖x s‖ ^ 2 = 1
  let topOverlap {M p q r : ℕ} (x : Form M p) (y : Form M q) (z : Form M r) : ℂ :=
    let inv (s t : Finset (Fin M)) := ∑ i ∈ s, (t.filter (fun j => j < i)).card
    ∑ s : BasisIndex M p, ∑ t : BasisIndex M q, ∑ u : BasisIndex M r,
      if Disjoint s.val t.val ∧ Disjoint s.val u.val ∧ Disjoint t.val u.val ∧
          s.val ∪ t.val ∪ u.val = Finset.univ then
        (-1 : ℂ) ^ (inv s.val t.val + inv s.val u.val + inv t.val u.val) * x s * y t * z u
      else 0
  exact ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
    ∀ (x : Form (2 * (a + b + c + 1)) (2 * a + 1))
      (y : Form (2 * (a + b + c + 1)) (2 * b + 1))
      (z : Form (2 * (a + b + c + 1)) (2 * c)),
      UnitForm x → UnitForm y → UnitForm z →
      ‖topOverlap x y z‖ ^ 2 ≤ yangBound (a + b + c + 1) (a + b + 1) a false

theorem main : H1 → H2 → OMA.R_yang_maximal_eigenvalue_k_electron_density_matrix_R2.H1 := by
  classical
  intro h1 h2 a b c x y z hx hy hz
  by_cases h0 : a = 0 ∨ b = 0 ∨ c = 0
  · exact h1 a b c h0 x y z hx hy hz
  · push Not at h0
    exact h2 a b c (Nat.pos_of_ne_zero h0.1) (Nat.pos_of_ne_zero h0.2.1) (Nat.pos_of_ne_zero h0.2.2) x y z hx hy hz

end OMA.R_yang_maximal_eigenvalue_k_electron_density_matrix_R2_H1_R1
