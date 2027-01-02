import FormalConjectures.Wikipedia.BergeFulkersonConjecture
import Mathlib

-- Reduction BergeFulkersonConjecture.berge_fulkerson_conjecture.R3 of BergeFulkersonConjecture.berge_fulkerson_conjecture
-- Credit: @Zauberio

/-!
# Even-Order Handshaking Reduction for the Berge–Fulkerson Conjecture
-/

namespace OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R3

open SimpleGraph BergeFulkersonConjecture

/-- Berge–Fulkerson restricted to even-order finite bridgeless cubic graphs. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    IsCubic G → G.IsBridgeless → Even (Fintype.card V) →
      ∃ M : Fin 6 → G.Subgraph, IsPerfectMatchingCover G 6 2 M

/-- Handshaking lemma for cubic graphs: every finite 3-regular graph has an even number of vertices. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    IsCubic G → Even (Fintype.card V)

theorem main : H1 → H2 → type_of% @BergeFulkersonConjecture.berge_fulkerson_conjecture := by
  intro h1 h2 V _ _ G _ hcub hbr
  exact h1 G hcub hbr (h2 G hcub)

end OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R3
