import OMAReductions.R_arxiv_2408_09654_c2_R1

/-! Separate small odd ground sets (n <= 3) from higher odd ground sets (5 <= n). -/

namespace OMA.R_arxiv_2408_09654_c2_R1_H2_R1

open OMA.S_arxiv_2408_09654_c2
open scoped BigOperators

/-- Small odd ground sets n <= 3. -/
def H1 : Prop :=
  ∀ (n : ℕ) (M : Matroid (Fin n)), n % 2 ≠ 0 → n ≤ 3 → M.Loopless →
    0 ≤ microlocalMultiplicity M ∧
      ((∀ e f : Fin n, e ∈ M.E → f ∈ M.E → e ≠ f → M.Indep {e, f}) →
        (microlocalMultiplicity M = 0 ↔ ∃ e, M.IsColoop e))

/-- Higher odd ground sets 5 <= n. -/
def H2 : Prop :=
  ∀ (n : ℕ) (M : Matroid (Fin n)), n % 2 ≠ 0 → 5 ≤ n → M.Loopless →
    0 ≤ microlocalMultiplicity M ∧
      ((∀ e f : Fin n, e ∈ M.E → f ∈ M.E → e ≠ f → M.Indep {e, f}) →
        (microlocalMultiplicity M = 0 ↔ ∃ e, M.IsColoop e))

theorem main : H1 → H2 → OMA.R_arxiv_2408_09654_c2_R1.H2 := by
  intro h1 h2 n M hodd hl
  by_cases hle : n ≤ 3
  · exact h1 n M hodd hle hl
  · exact h2 n M hodd (by omega) hl

end OMA.R_arxiv_2408_09654_c2_R1_H2_R1
