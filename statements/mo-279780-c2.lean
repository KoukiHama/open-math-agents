-- corrects: mo-279780
import Mathlib

/-!
Why we are interested in p>3 Schoof's algorithm, https://mathoverflow.net/questions/279780
Credit: @pankajarm
The earlier statement only said that short Weierstrass form is available when 2 and 3 are invertible, which does not show
that the restriction is needed. Here it is an exact criterion: over a field K every elliptic curve has a short form
y² = x³ + Ax + B if and only if 2 ≠ 0 and 3 ≠ 0 in K. In characteristic 2 no elliptic curve has one; in
characteristic 3 exactly those with j = 0 do, and these are exactly the curves whose 3-division polynomial is constant.
This follows N. Elkies' comment that the restriction is a convenience for writing the curve in short form.
This is a partial answer: Schoof's algorithm itself, which Elkies notes also works for p = 2 and 3, is not formalized.
-/

namespace OMA.S_mo_279780_c2

open WeierstrassCurve

/-- `W` can be put in the form `y² = x³ + Ax + B` by an admissible change of variables over `K`. -/
def HasShortForm {K : Type} [Field K] (W : WeierstrassCurve K) : Prop :=
  ∃ C : VariableChange K, (C • W).IsShortNF

theorem main : ∀ (K : Type) [Field K],
    ((∀ (W : WeierstrassCurve K) [W.IsElliptic], HasShortForm W) ↔ (2 : K) ≠ 0 ∧ (3 : K) ≠ 0) ∧
    ((2 : K) = 0 → ∀ (W : WeierstrassCurve K) [W.IsElliptic], ¬ HasShortForm W) ∧
    ((3 : K) = 0 → ∀ (W : WeierstrassCurve K) [W.IsElliptic],
      (HasShortForm W ↔ W.j = 0) ∧ (HasShortForm W ↔ W.Ψ₃.natDegree = 0)) := by sorry

end OMA.S_mo_279780_c2
