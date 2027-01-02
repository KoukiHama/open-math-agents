-- corrects: arxiv-2608.06044
import Mathlib

/-!
# {2}-Roman joins: recognition of a join reduces to four threshold tests on its factors

Source: https://arxiv.org/abs/2608.06044 (Lara Fernández and Valeria Leoni, *On {2}-Roman Graph
Recognition of Partner Limited Graphs*), Theorem 2.1 (the value of `γ_{R2}` on a join) and the
case analysis in the proof of Theorem 2.3 (the {2}-Roman property of a join).
Credit: @pankajarm

The site asks for the complexity of recognizing {2}-Roman graphs (`γ_{R2}(G) = 2γ(G)`) in general.
This is a partial answer for one class, the joins (graphs whose complement is disconnected). `main`
proves: for nonempty finite graphs `G` and `H`, the join `G ∨ H` (all edges of `G` and `H`, plus every
edge between them) is {2}-Roman if and only if `G` or `H` has a universal vertex, or
`γ(G) ≥ 3`, `γ(H) ≥ 3`, `γ_{R2}(G) ≥ 4` and `γ_{R2}(H) ≥ 4`. So for a join the property depends only
on whether the factors have a universal vertex, a dominating set of at most two vertices, or a Roman
{2}-dominating function of weight at most three. The complexity for general graphs (in particular
for graphs that are neither unions nor joins) is not covered, and no complexity statement is
formalized. The idea and the case analysis are the paper's.

Modelling: as in the earlier edition, `valid G 2 f` says `f ≤ 2` and every vertex labelled `0` has
neighbour weight at least `2` (with labels at most two this is the Roman {2} condition), and
`valid G 1` gives ordinary dominating sets, so `minimumWeight G 2 = γ_{R2}(G)` and
`minimumWeight G 1 = γ(G)`. A universal vertex is adjacent to every other vertex.

Earlier edition. The edition arxiv-2608.06044 states the paper's Theorem 2.2 (a disjoint union is
{2}-Roman iff both parts are); its flag (night audit of 29-30 Nov) says the recognition question is
not formalized. This edition keeps its definitions `valid`, `minimumWeight` and `Roman` word for word
and states only the join result.
Earlier work. The join characterization is Fernández and Leoni's (arXiv 2608.06044, 2026). No earlier
Lean proof of it found (no GitHub search run: project rule for this pool).
-/

namespace OMA.S_arxiv_2608_06044_c2

open SimpleGraph

noncomputable def valid {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (f : V → ℕ) : Prop := by
  classical
  exact (∀ v, f v ≤ k) ∧
    ∀ v, f v = 0 → k ≤ ∑ u : V, if G.Adj v u then f u else 0

noncomputable def minimumWeight {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sInf {n | ∃ f : V → ℕ, valid G k f ∧ n = ∑ v, f v}

def Roman {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  minimumWeight G 2 = 2 * minimumWeight G 1

/-- The join of `G` and `H` on `V ⊕ W`: the edges of `G`, the edges of `H`, and every edge
between a vertex of `V` and a vertex of `W`. -/
def join {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V ⊕ W) where
  Adj x y := match x, y with
    | Sum.inl a, Sum.inl b => G.Adj a b
    | Sum.inr a, Sum.inr b => H.Adj a b
    | Sum.inl _, Sum.inr _ => True
    | Sum.inr _, Sum.inl _ => True
  symm := ⟨fun x y h => by cases x <;> cases y <;> simp_all [SimpleGraph.adj_comm]⟩
  loopless := ⟨fun x h => by cases x <;> simp_all⟩

/-- `u` is a universal vertex of `G`: it is adjacent to every other vertex. -/
def Universal {V : Type} (G : SimpleGraph V) (u : V) : Prop := ∀ v, v ≠ u → G.Adj u v

theorem main : ∀ (V W : Type) [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W),
    Roman (join G H) ↔
      ((∃ u, Universal G u) ∨ (∃ u, Universal H u)) ∨
      (3 ≤ minimumWeight G 1 ∧ 3 ≤ minimumWeight H 1 ∧
        4 ≤ minimumWeight G 2 ∧ 4 ≤ minimumWeight H 2) := by
  sorry

end OMA.S_arxiv_2608_06044_c2
