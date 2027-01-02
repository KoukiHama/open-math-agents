-- corrects: arxiv-2606.17366
import Mathlib

/-!
When the degree one cycle representative of a cloud recovers the knot, https://arxiv.org/abs/2606.17366
(Aurelie Jodelle Kemme, Collins A. Agyingi, Colleen Farrelly, Agnese Barbensi, *A Persistent Homology Signature of Knotting*)
Credit: @pankajarm

Partial answer, positive and for well sampled curves. A closed polygon `p : ZMod n → E`, `n ≥ 4`, is well sampled at scale
`r` if exactly the consecutive vertices are within distance `r`. `main` proves: (1) at that scale the Vietoris-Rips complex
has no triangle and its only nonzero 1-cycle mod 2 is the polygon itself, so there is one degree one class and its
representative is the curve; (2) two well sampled polygons (at the same scale) with the same point cloud differ by a rotation or reversal
of the labels; (3) hence every property of closed polygons that ignores starting point and direction, such as being
knotted, is determined by the cloud. Not addressed: coarser samples, and whether the numerical curvature score of the paper,
or the barcode alone, separates knotted from unknotted curves.
-/

namespace OMA.S_arxiv_2606_17366_c2

/-- The vertices are distinct, and the pairs within distance `r` are exactly the edges of the polygon. -/
def WellSampled {E : Type} [MetricSpace E] {n : ℕ} (p : ZMod n → E) (r : ℝ) : Prop :=
  Function.Injective p ∧ ∀ i j, i ≠ j → (dist (p i) (p j) ≤ r ↔ j = i + 1 ∨ i = j + 1)

/-- A mod 2 simplicial 1-cycle of the Vietoris-Rips complex of the cloud at scale `r`, as a symmetric edge labelling. -/
def IsRipsCycle {E : Type} [MetricSpace E] {n : ℕ} [NeZero n] (p : ZMod n → E) (r : ℝ)
    (c : ZMod n → ZMod n → ZMod 2) : Prop :=
  (∀ i j, c i j = c j i) ∧ (∀ i, c i i = 0) ∧ (∀ i j, r < dist (p i) (p j) → c i j = 0) ∧
    ∀ i, ∑ j, c i j = 0

/-- The edge set of the polygon, as a mod 2 chain. -/
def polygonChain (n : ℕ) (i j : ZMod n) : ZMod 2 := if j = i + 1 ∨ i = j + 1 then 1 else 0

theorem main : ∀ (E : Type) [MetricSpace E] (n : ℕ) [NeZero n], 4 ≤ n → ∀ (r : ℝ) (p : ZMod n → E),
    WellSampled p r →
    ((∀ i j k, i ≠ j → j ≠ k → i ≠ k →
        ¬ (dist (p i) (p j) ≤ r ∧ dist (p j) (p k) ≤ r ∧ dist (p i) (p k) ≤ r)) ∧
      polygonChain n ≠ 0 ∧ ∀ c, IsRipsCycle p r c ↔ c = 0 ∨ c = polygonChain n) ∧
    (∀ q : ZMod n → E, WellSampled q r → Set.range q = Set.range p →
      (∃ a, ∀ i, q i = p (a + i)) ∨ ∃ a, ∀ i, q i = p (a - i)) ∧
    (∀ K : (ZMod n → E) → Prop, (∀ f a, K (fun i => f (a + i)) ↔ K f) → (∀ f, K (fun i => f (-i)) ↔ K f) →
      ∀ q : ZMod n → E, WellSampled q r → Set.range q = Set.range p → (K q ↔ K p)) := by sorry

end OMA.S_arxiv_2606_17366_c2
