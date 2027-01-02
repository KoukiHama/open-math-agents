-- corrects: mo-247441
import Mathlib

/-!
Class of the locus where two sections are proportional, https://mathoverflow.net/questions/247441
Credit: @pankajarm
Background result, fibrewise: the earlier edition only tested a codimension-zero indicator for a
constant section; here, in one fibre K^r of E, with σ = s and μ = m, the span of s and m has
dimension at most 1 iff all 2x2 minors s_i m_j - s_j m_i vanish, and for m ≠ 0 iff s is a multiple
of m. So the locus is the rank ≤ 1 degeneracy locus of O ⊕ L → E, as in Allen Knutson's comments.
This is a partial answer: the Chern class (Thom-Porteous) formula itself is not covered.
-/

namespace OMA.S_mo_247441_c2

theorem main : ∀ (K : Type) [Field K] (r : ℕ) (s m : Fin r → K),
    (Module.finrank K (Submodule.span K ({s, m} : Set (Fin r → K))) ≤ 1 ↔
      ∀ i j, s i * m j = s j * m i) ∧
    (m ≠ 0 → (s ∈ K ∙ m ↔ ∀ i j, s i * m j = s j * m i)) := by
  sorry

end OMA.S_mo_247441_c2
