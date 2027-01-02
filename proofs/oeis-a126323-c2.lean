import OMAStatements.S_oeis_a126323_c2
import Mathlib

/-!
Proof of the g.f. and of Mathar's recurrence for A126323 (branches of length 1 of hex trees).

`hexes n` is the finite set of hex trees with n edges and `M f` the series of the sums of a weight f.
A weight with f (one d t) = g t and f (two l r) = α + p l + p r satisfies one series equation
(`mk_hex`), which gives the equations of the number of trees and of the branch counts, hence the g.f.
with S = 1 - 3x - 2x^2 H the square root of 1 - 6x + 5x^2. The coefficients of x / S satisfy a
recurrence of order 2, the counts are a fixed combination of them, and Mathar's recurrence is a
combination of six instances of the order 2 recurrence.
-/

namespace OMA.P_oeis_a126323_c2
open OMA.S_oeis_a126323_c2 OMA.S_oeis_a126323_c2.HexTree PowerSeries
open Classical

noncomputable def hexes : ℕ → Finset HexTree
  | 0 => {leaf}
  | n + 1 => (Finset.univ ×ˢ hexes n).image (fun x : Fin 3 × HexTree => one x.1 x.2) ∪
      (Finset.univ.sigma fun i : Fin n => hexes i ×ˢ hexes (n - 1 - i)).image fun x => two x.2.1 x.2.2

lemma mem_hexes (t : HexTree) : ∀ n, t ∈ hexes n ↔ t.edges = n := by
  induction t with
  | leaf => intro n; cases n <;> simp [hexes, edges]
  | one d t ih => intro n; cases n <;> simp [hexes, edges, ih]
  | two l r ihl ihr =>
    intro n
    cases n
    · simp [hexes, edges]
    simp [hexes, edges, ihl, ihr]
    exact ⟨fun ⟨i, _, _⟩ => by omega, fun h => ⟨⟨l.edges, by omega⟩, rfl, by simp; omega⟩⟩

noncomputable def M (f : HexTree → ℚ) : ℚ⟦X⟧ := .mk fun n => ∑ t ∈ hexes n, f t

lemma coeff_X_mul_mul (A B : ℚ⟦X⟧) (n : ℕ) :
    coeff n (X * (A * B)) = ∑ i : Fin n, coeff i A * coeff (n - 1 - i) B := by
  cases n
  · simp
  rw [coeff_succ_X_mul, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ← Fin.sum_univ_eq_sum_range]
  simp

lemma mk_hex (f g p : HexTree → ℚ) (α : ℚ) (hf1 : ∀ d t, f (one d t) = g t)
    (hf2 : ∀ l r, f (two l r) = α + p l + p r) :
    M f = C (f leaf) + X * (C 3 * M g + X * (C α * M 1 * M 1 + M p * M 1 + M 1 * M p)) := by
  ext n
  rcases n with _ | n
  · simp [M, hexes]
  have inj : Set.InjOn (fun x : Σ _ : Fin n, HexTree × HexTree => two x.2.1 x.2.2)
      (Finset.univ.sigma fun i : Fin n => hexes i ×ˢ hexes (n - 1 - i)) := by
    rintro ⟨i, l, r⟩ h ⟨j, l', r'⟩ h' e
    cases e
    simp [mem_hexes] at h h'
    obtain rfl : i = j := Fin.ext (h.1.symm.trans h'.1)
    rfl
  rw [M, coeff_mk, hexes, Finset.sum_union (Finset.disjoint_left.2 fun a h h' => by simp at h h'; grind),
    Finset.sum_image (by simp [Set.InjOn, Prod.ext_iff]), Finset.sum_image inj, Finset.sum_product,
    Finset.sum_sigma, map_add, coeff_C, if_neg n.succ_ne_zero, coeff_succ_X_mul, map_add, coeff_C_mul,
    mul_add, mul_add, map_add, map_add, coeff_X_mul_mul, coeff_X_mul_mul, coeff_X_mul_mul,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, zero_add]
  congr 1
  · simp [hf1, M]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Finset.sum_product, hf2, M, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  ring

noncomputable def Bs : ℚ⟦X⟧ := M fun t => shortB t
noncomputable def S : ℚ⟦X⟧ := 1 - 3 * X - 2 * X ^ 2 * M 1

lemma gf : 2 * X ^ 2 * S * Bs = (1 - 3 * X) ^ 2 * (2 - 9 * X + 5 * X ^ 2 - (2 - 3 * X) * S) ∧
    S ^ 2 = 1 - 6 * X + 5 * X ^ 2 := by
  have e : M (fun t => endInd t + sIn t) = M (fun t => endInd t) + M (fun t => sIn t) := by
    ext
    simp [M, Finset.sum_add_distrib]
  have z : M 0 = 0 := by
    ext
    simp [M]
  have hH := mk_hex 1 1 0 1 (by simp) (by simp)
  have hD := mk_hex (fun t => endInd t) 0 0 1 (by simp [endInd]) (by simp [endInd])
  have hJ := mk_hex (fun t => sIn t) (fun t => sIn t) (fun t => endInd t + sIn t) 0
    (by simp [sIn]) (fun _ _ => by simp [sIn]; ring)
  have hB := mk_hex (fun t => shortB t) (fun t => endInd t + sIn t) (fun t => endInd t + sIn t) 0
    (by simp [shortB]) (fun _ _ => by simp [shortB]; ring)
  simp only [z, e, sIn.eq_1, shortB.eq_1, endInd.eq_1, Pi.one_apply, map_one, map_zero, map_ofNat, Nat.cast_one,
    Nat.cast_zero] at hH hD hJ hB
  unfold S Bs
  constructor
  · linear_combination 2 * X ^ 2 * (1 - 3 * X - 2 * X ^ 2 * M 1) * hB
      + 2 * X ^ 2 * (3 * X + 2 * X ^ 2 * M 1) * hJ
      + (6 * X ^ 3 * (1 - 3 * X - 2 * X ^ 2 * M 1) + 4 * X ^ 4 * M 1) * hD
      + 2 * X ^ 2 * (3 * X - 1) * (2 * M 1 * X ^ 2 - 3 * X + 2) * hH
  · linear_combination -4 * X ^ 2 * hH

lemma hS : S * S⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp [S])

noncomputable def c (n : ℕ) : ℚ := coeff n (X * S⁻¹)

lemma c_rec (n : ℕ) : ((n : ℚ) + 1) * c (n + 2) - (6 * n + 3) * c (n + 1) + 5 * n * c n = 0 := by
  have θ : ∀ (F : ℚ⟦X⟧) n, coeff n (X * d⁄dX ℚ F) = n * coeff n F := fun F n => by
    cases n <;> simp [coeff_derivative, mul_comm]
  have h2 := congrArg (d⁄dX ℚ) gf.2
  simp [← map_ofNat C] at h2
  simp only [map_ofNat] at h2
  have h3 : S * d⁄dX ℚ S = 5 * X - 3 :=
    mul_left_cancel₀ (a := 2) (fun h => by simpa [map_ofNat] using congrArg constantCoeff h)
      (by linear_combination h2)
  have e : X * d⁄dX ℚ (X * S⁻¹) - C 6 * (X * (X * d⁄dX ℚ (X * S⁻¹)))
      + C 5 * (X * (X * (X * d⁄dX ℚ (X * S⁻¹)))) = X * S⁻¹ - C 3 * (X * (X * S⁻¹)) := by
    rw [Derivation.leibniz, derivative_inv', derivative_X]
    simp only [map_ofNat, smul_eq_mul]
    linear_combination X ^ 2 * (S⁻¹ ^ 2 * d⁄dX ℚ S * gf.2 - S⁻¹ * h3
      - S * S⁻¹ * d⁄dX ℚ S * hS)
  have := congrArg (coeff (n + 2)) e
  simp only [map_add, map_sub, coeff_C_mul, coeff_succ_X_mul, θ] at this
  push_cast at this
  unfold c
  simp only [coeff_succ_X_mul]
  linear_combination this

lemma a_eq (n : ℕ) : (a n : ℚ) = ∑ t ∈ hexes n, (shortB t : ℚ) := by
  simp [a, ← mem_hexes, finsum_mem_finset_eq_sum]

lemma a_val (i : ℕ) : (a (i + 1) : ℚ) = (2 * c (i + 4) - 21 * c (i + 3) + 77 * c (i + 2)
    - 111 * c (i + 1) + 45 * c i + if i = 0 then 27 else 0) / 2 := by
  have h : C 2 * (X ^ 3 * Bs) = C 2 * (X * S⁻¹) - C 21 * (X ^ 1 * (X * S⁻¹))
      + C 77 * (X ^ 2 * (X * S⁻¹)) - C 111 * (X ^ 3 * (X * S⁻¹)) + C 45 * (X ^ 4 * (X * S⁻¹))
      - C 2 * X ^ 1 + C 15 * X ^ 2 - C 36 * X ^ 3 + C 27 * X ^ 4 := by
    simp only [map_ofNat]
    linear_combination X * S⁻¹ * gf.1 - (2 * X ^ 3 * Bs + (1 - 3 * X) ^ 2 * (2 - 3 * X) * X) * hS
  have := congrArg (coeff (i + 4)) h
  simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow] at this
  simp [Bs, M] at this
  simp [a_eq, c]
  linear_combination this / 2

end OMA.P_oeis_a126323_c2

open OMA.P_oeis_a126323_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a126323_c2.main := by
  refine ⟨fun Q hQ hc => ?_, fun n hn => ?_⟩
  · rw [show PowerSeries.mk (fun n => (OMA.S_oeis_a126323_c2.a n : ℚ)) = Bs by
      ext; simp [Bs, M, a_eq]]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hQ.trans gf.2.symm) with rfl | rfl
    · exact gf.1
    simp [S] at hc
    norm_num at hc
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hk : (k : ℚ) * (if k = 0 then 27 else 0) = 0 := by cases k <;> simp
  simp only [Nat.reduceSubDiff, a_val]
  push_cast
  linear_combination (norm := (push_cast; ring_nf)) ((-2352 * (k : ℚ) ^ 2 - 719086 * k + 1351318) * c_rec (k + 5)
    + (8232 * (k : ℚ) ^ 2 + 9900525 * k - 18199452) * c_rec (k + 4)
    + (82320 * (k : ℚ) ^ 2 - 52110016 * k + 92727236) * c_rec (k + 3)
    + (-503328 * (k : ℚ) ^ 2 + 128562054 * k - 216524736) * c_rec (k + 2)
    + (860832 * (k : ℚ) ^ 2 - 142711002 * k + 213770070) * c_rec (k + 1)
    + (-370440 * (k : ℚ) ^ 2 + 50840325 * k - 49590900) * c_rec k
    - 15 * (2744 * (k : ℚ) ^ 2 - 376595 * k + 367340) * hk) / 2
