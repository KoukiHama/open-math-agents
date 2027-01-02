-- corrects: arxiv-2103.08831
import Mathlib

/-!
# Which sum-free sets give triangle-saturated Cayley graphs

Source: https://arxiv.org/abs/2103.08831
Credit: @pankajarm; Craig Timmons, who asks to study the sum-free sets whose Cayley graphs are
`C_{2k+1}`-saturated.

This is a partial answer: it settles the case `k = 1` (`C_3 = K_3`). For a symmetric set `S` with
`0 ∉ S` in any abelian group `G`, the Cayley graph `Cay(G, S)` (edge `x ~ y` iff `y - x ∈ S`) is
triangle-saturated (triangle-free, and adding any missing edge creates a triangle) if and only if
`S` is sum-free (`a + b ∉ S` for `a, b ∈ S`) and every nonzero element outside `S` is a sum of two
elements of `S`. The cases `k ≥ 2` and regularity questions are not covered.
-/

namespace OMA.S_arxiv_2103_08831_c2

/-- The Cayley graph of `G` with connection set `S`. -/
def cay {G : Type} [AddCommGroup G] (S : Set G) : SimpleGraph G :=
  SimpleGraph.fromRel (fun x y => y - x ∈ S)

/-- Triangle-saturated: no triangle, and adding any missing edge creates one. -/
def TriangleSaturated {G : Type} (H : SimpleGraph G) : Prop :=
  H.CliqueFree 3 ∧
    ∀ x y : G, x ≠ y → ¬ H.Adj x y → ¬ (H ⊔ SimpleGraph.edge x y).CliqueFree 3

theorem main : ∀ (G : Type) [AddCommGroup G] (S : Set G), (0 : G) ∉ S → (∀ s ∈ S, -s ∈ S) →
    (TriangleSaturated (cay S) ↔
      (∀ a ∈ S, ∀ b ∈ S, a + b ∉ S) ∧
      ∀ d : G, d ≠ 0 → d ∉ S → ∃ a ∈ S, ∃ b ∈ S, a + b = d) := by sorry

end OMA.S_arxiv_2103_08831_c2
