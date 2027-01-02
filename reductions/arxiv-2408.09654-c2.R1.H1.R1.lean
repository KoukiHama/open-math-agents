import OMAReductions.R_arxiv_2408_09654_c2_R1

/-! Separate small even ground sets (n <= 2) from higher even ground sets (4 <= n). -/

namespace OMA.R_arxiv_2408_09654_c2_R1_H1_R1

open OMA.S_arxiv_2408_09654_c2
open scoped BigOperators

/-- Small even ground sets n <= 2. -/
def H1 : Prop :=
  ∀ (n : ℕ) (M : Matroid (Fin n)), n % 2 = 0 → n ≤ 2 → M.Loopless →
    0 ≤ microlocalMultiplicity M ∧
      ((∀ e f : Fin n, e ∈ M.E → f ∈ M.E → e ≠ f → M.Indep {e, f}) →
        (microlocalMultiplicity M = 0 ↔ ∃ e, M.IsColoop e))

/-- Higher even ground sets 4 <= n. -/
def H2 : Prop :=
  ∀ (n : ℕ) (M : Matroid (Fin n)), n % 2 = 0 → 4 ≤ n → M.Loopless →
    0 ≤ microlocalMultiplicity M ∧
      ((∀ e f : Fin n, e ∈ M.E → f ∈ M.E → e ≠ f → M.Indep {e, f}) →
        (microlocalMultiplicity M = 0 ↔ ∃ e, M.IsColoop e))

theorem main : H1 → H2 → OMA.R_arxiv_2408_09654_c2_R1.H1 := by
  intro h1 h2 n M hev hl
  by_cases hle : n ≤ 2
  · exact h1 n M hev hle hl
  · exact h2 n M hev (by omega) hl

end OMA.R_arxiv_2408_09654_c2_R1_H1_R1
