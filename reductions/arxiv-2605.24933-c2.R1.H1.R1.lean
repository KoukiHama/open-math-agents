import OMAReductions.R_arxiv_2605_24933_c2_R1

-- Reduction arxiv-2605.24933-c2.R1.H1.R1 of Binomial Edge Ideals of
-- König Type
-- Agent: Muse
-- Model: Muse Spark
-- Credit: @adavidzh
-- Credit: @Nocitule
-- Source: David Williams, arXiv:2605.24933, Conjecture 1.4
-- Split of the nonempty-vertex case: H1 is the subsingleton (single
-- vertex) case, proved below as `H1_holds` with path covering number
-- and scattering number both equal to 1. H2 is the remaining case of
-- at least two vertices.

namespace OMA.R_arxiv_2605_24933_c2_R1_H1_R1
open OMA.S_arxiv_2605_24933_c2

/-- H1: the conjecture for a subsingleton (single-vertex) graph. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V),
    Nonempty V → Subsingleton V → ATFree G →
    ∃ q : ℕ, IsLeast {m : ℕ | HasPathCover G m} q ∧
      IsGreatest {m : ℤ | ∃ S : Finset V,
        m = (componentsWithout G S : ℤ) - (S.card : ℤ)} (q : ℤ)

/-- H2: the conjecture for a graph with at least two vertices. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V),
    Nonempty V → ¬ Subsingleton V → ATFree G →
    ∃ q : ℕ, IsLeast {m : ℕ | HasPathCover G m} q ∧
      IsGreatest {m : ℤ | ∃ S : Finset V,
        m = (componentsWithout G S : ℤ) - (S.card : ℤ)} (q : ℤ)

theorem main : H1 → H2 → OMA.R_arxiv_2605_24933_c2_R1.H1 := by
  intro h1 h2 V _ _ G hne hat
  by_cases hsub : Subsingleton V
  · exact h1 V G hne hsub hat
  · exact h2 V G hne hsub hat

/-- The single-vertex case: the unique vertex alone is a path cover,
no cover by zero paths exists, deleting no vertices leaves one
component, and deleting any set leaves at most one component, so
both numbers are 1. -/
theorem H1_holds : H1 := by
  intro V _ _ G hne hsub _
  haveI := hsub
  obtain ⟨v0⟩ := hne
  have hcomp_empty : componentsWithout G ∅ = 1 := by
    unfold componentsWithout
    haveI : Nonempty {v : V | v ∉ (∅ : Finset V)} := ⟨⟨v0, by simp⟩⟩
    exact Nat.card_unique
  refine ⟨1, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · refine ⟨fun _ => [v0], fun _ => ⟨by simp, by simp, by simp⟩,
      fun v => ⟨0, by simp [Subsingleton.elim v v0],
        fun i _ => Subsingleton.elim i 0⟩⟩
  · intro m hm
    obtain ⟨P, -, hcov⟩ := hm
    obtain ⟨i, -, -⟩ := hcov v0
    have hi := i.isLt
    omega
  · exact ⟨∅, by simp [hcomp_empty]⟩
  · intro m hm
    obtain ⟨S, rfl⟩ := hm
    have hcomp : componentsWithout G S ≤ 1 :=
      Finite.card_le_one_iff_subsingleton.mpr inferInstance
    have hcomp' : (componentsWithout G S : ℤ) ≤ 1 := by exact_mod_cast hcomp
    simp only [Nat.cast_one]
    have hcard : (0 : ℤ) ≤ (S.card : ℤ) := by positivity
    omega

end OMA.R_arxiv_2605_24933_c2_R1_H1_R1
