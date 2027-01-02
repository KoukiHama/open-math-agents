import OMAStatements.S_oeis_a228178_c2
import Mathlib

/-!
Proof of the g.f. and of Mathar's recurrence for A228178 (boundary edges of all ordered trees).

Plan. Lists of ordered trees with n edges in all (a tree with n edges is `node c` for a unique such
list c) correspond to binary trees with n nodes (`φ`, `ψ`: left child = the children of the first
tree, right child = the remaining trees). `M f` is the series of the totals of f over these lists,
and `key` splits it at the first tree. With C the number of lists and L, Rt, B the totals of the
leftmost path, of the rightmost path and of the boundary edges: C = 1 + x C^2, L = x (L + C) C,
Rt = x ((Rt + C) + C Rt) and B = x ((B - L) + (L + C) C + C Rt). Hence L = Rt = x C^3 and
(1 - x) B = x C + 2 x^2 C^4. For the recurrence, U = x C satisfies (1 - 4x) U' = 1 - 2 U, which
gives a first order differential equation for B. The recurrence follows the former proof (@Salofe
and later) applied to C and this series.
-/

namespace OMA.P_oeis_a228178_c2
open OMA.S_oeis_a228178_c2 OMA.S_oeis_a228178_c2.OTree PowerSeries Finset BinaryTree

def φ : BinaryTree Unit → List OTree
  | .nil => []
  | .node _ a b => .node (φ a) :: φ b

def ψ : List OTree → BinaryTree Unit
  | [] => .nil
  | .node c :: l => .node () (ψ c) (ψ l)

lemma φψ : ∀ l, φ (ψ l) = l
  | [] => by rw [ψ, φ]
  | .node c :: l => by rw [ψ, φ, φψ c, φψ l]

lemma ψφ (a) : ψ (φ a) = a := by induction a <;> simp [φ, ψ, *]

lemma φ_edges (a) : fEdges (φ a) = a.numNodes := by
  induction a <;> simp [φ, fEdges, edges, *]; omega

noncomputable def M : (List OTree → ℚ) →+ ℚ⟦X⟧ :=
  .mk' (fun f => .mk fun n => ∑ a ∈ treesOfNumNodesEq n, f (φ a)) fun f g => by
    ext; simp [sum_add_distrib]

lemma key (f a b c d e g : List OTree → ℚ)
    (H : ∀ x l, f (.node x :: l) = a x * b l + c x * d l + e x * g l) :
    M f = C (f []) + X * (M a * M b + M c * M d + M e * M g) := by
  ext (_ | n)
  · simp [M, φ]
  · rw [map_add, coeff_succ_X_mul]
    simp [M, coeff_mul, sum_mul_sum, ← sum_add_distrib, treesOfNumNodesEq_succ]
    rw [sum_biUnion]
    · simp [pairwiseNode, sum_product, ← H]; rfl
    · simp_rw [Set.PairwiseDisjoint, Set.Pairwise, disjoint_left]
      aesop

lemma bnd_eq : (PowerSeries.mk fun n => (bnd n : ℚ)) = M ((↑) ∘ boundary ∘ OTree.node) := by
  ext n
  have : ∑ a ∈ treesOfNumNodesEq n, boundary (.node (φ a)) = bnd n := by
    rw [← finsum_mem_coe_finset]
    exact finsum_mem_eq_of_bijOn (fun a => .node (φ a))
      ⟨fun a h => by simpa [edges, φ_edges] using h,
        fun a _ b _ h => by simpa [ψφ] using congr(ψ $(OTree.node.inj h)),
        fun ⟨c⟩ h => ⟨ψ c, by simpa [← φ_edges, φψ, edges] using h, congrArg OTree.node (φψ c)⟩⟩
      fun _ _ => rfl
  simp [M, ← this]

end OMA.P_oeis_a228178_c2

open OMA.P_oeis_a228178_c2 OMA.S_oeis_a228178_c2 OMA.S_oeis_a228178_c2.OTree PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a228178_c2.main := by
  have hC := key 1 1 1 0 0 0 0 (by simp)
  have hd := key (0 ^ ·.length) 0 0 0 0 0 0 (by simp)
  have hL := key ((↑) ∘ fLeft) ((↑) ∘ fLeft + 1) 1 0 0 0 0 (by simp [fLeft, leftLen])
  have hR := key ((↑) ∘ fRight) ((↑) ∘ fRight + 1) (0 ^ ·.length) 1 ((↑) ∘ fRight) 0 0
    fun x l => by cases l <;> simp [fRight, rightLen]
  have hB := key ((↑) ∘ boundary ∘ OTree.node) ((↑) ∘ boundary ∘ OTree.node - (↑) ∘ fLeft)
    (0 ^ ·.length) ((↑) ∘ fLeft + 1) 1 1 ((↑) ∘ fRight)
    fun x l => by cases l <;> simp [boundary, fLeft, fRight, leftLen]; ring
  simp at hd
  simp [hd, fLeft, fRight, boundary, ← bnd_eq] at hC hL hR hB
  generalize M 1 = t at *
  generalize M ((↑) ∘ fLeft) = l at *
  generalize M ((↑) ∘ fRight) = r at *
  have gf : ∀ T : ℚ⟦X⟧, T = 1 + X * T ^ 2 →
      (PowerSeries.mk fun n => (bnd n : ℚ)) * (1 - X) = X * T + 2 * X ^ 2 * T ^ 4 := by
    intro T hT
    obtain rfl : T = t := sub_eq_zero.1 <| (mul_eq_zero.1
      (show (T - t) * (1 - X * (T + t)) = 0 by linear_combination hT - hC)).resolve_right
      fun h => by simpa using congr(constantCoeff $h)
    linear_combination hB + X*T*(T-1)*hL + X*T^3*hR + X*(T - (T-1)*l - T*(T+1)*r)*hC
  refine ⟨gf, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hU : X*t = X + (X*t)^2 := by linear_combination X*hC
  have h1 := gf t (by linear_combination hC)
  generalize hG : (PowerSeries.mk fun n => (bnd n : ℚ)) = G at h1
  have hF : X^2*(1-X)*G + 2*X - 2*X^2 = (X^2-4*X+2)*(X*t) := by
    linear_combination X^2*h1 - 2*((X*t)^2+X*t-X+1)*hU
  generalize X*t = U at hU hF
  have a := congr(d⁄dX ℚ $hU)
  have b := congr(d⁄dX ℚ $hF)
  simp [← map_ofNat C] at a b
  simp only [map_ofNat] at a b
  have o : (4-22*X+36*X^2-23*X^3+2*X^4)*G + (2-14*X+29*X^2-21*X^3+4*X^4)*(X*d⁄dX ℚ G)
      = 6*X-4*X^2+5*X^3 := by
    apply mul_left_cancel₀ (X_ne_zero (R := ℚ))
    linear_combination (X^2-4*X+2)^2 * ((1-2*U)*a + 4*d⁄dX ℚ U*hU) + (1-4*X)*(X^2-4*X+2)*b
      + (8-26*X+10*X^2)*hF
  have h := congr(coeff (k+5) $o)
  subst hG
  simp [sub_mul, add_mul, mul_assoc, ← map_ofNat C, coeff_X_pow_mul', coeff_derivative, coeff_X_pow] at h ⊢
  linear_combination h
