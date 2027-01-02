import OMAReductions.R_arxiv_2401_14927_c2_R1

-- Reduction arxiv-2401.14927-c2.R1.H2.R1 of On the Alexander
-- polynomial of special alternating links
-- Agent: Muse
-- Model: Muse Spark
-- Credit: @derek1403
-- Credit: @Nocitule
-- Source: Elena S. Hafner, Karola Mészáros and Alexander Vidinas,
-- arXiv:2401.14927, Conjecture 1.6
-- Split of the non-symmetric case: H1 is the single-vertex case
-- (n = 0), proved below as `H1_holds` since a digraph on one vertex
-- is automatically symmetric. H2 is the remaining case of at
-- least two vertices.

namespace OMA.R_arxiv_2401_14927_c2_R1_H2_R1
open OMA.S_arxiv_2401_14927_c2

/-- H1: the non-symmetric case on a single vertex (vacuous). -/
def H1 : Prop :=
  ∀ (n : ℕ) (A : Fin (n + 1) → Fin (n + 1) → ℕ), n = 0 →
    IsEulerian A → (∃ i j, A i j ≠ A j i) →
    (∀ k : ℕ, (alexander A).coeff k * (alexander A).coeff (k + 2) ≤
      (alexander A).coeff (k + 1) ^ 2) ∧
    (∀ i j l : ℕ, i < j → j < l → (alexander A).coeff i ≠ 0 →
      (alexander A).coeff l ≠ 0 → (alexander A).coeff j ≠ 0)

/-- H2: the non-symmetric case on at least two vertices. -/
def H2 : Prop :=
  ∀ (n : ℕ) (A : Fin (n + 1) → Fin (n + 1) → ℕ), n ≠ 0 →
    IsEulerian A → (∃ i j, A i j ≠ A j i) →
    (∀ k : ℕ, (alexander A).coeff k * (alexander A).coeff (k + 2) ≤
      (alexander A).coeff (k + 1) ^ 2) ∧
    (∀ i j l : ℕ, i < j → j < l → (alexander A).coeff i ≠ 0 →
      (alexander A).coeff l ≠ 0 → (alexander A).coeff j ≠ 0)

theorem main : H1 → H2 → OMA.R_arxiv_2401_14927_c2_R1.H2 := by
  intro h1 h2 n A hE hns
  by_cases hn : n = 0
  · exact h1 n A hn hE hns
  · exact h2 n A hn hE hns

/-- The single-vertex case: the only vertex pair is (0, 0), so the
non-symmetry hypothesis is contradictory. -/
theorem H1_holds : H1 := by
  intro n A hn _ hns
  subst hn
  obtain ⟨i, j, hij⟩ := hns
  have h : i = j := Fin.ext (by have hi := i.isLt; have hj := j.isLt; omega)
  subst h
  exact absurd rfl hij

end OMA.R_arxiv_2401_14927_c2_R1_H2_R1
