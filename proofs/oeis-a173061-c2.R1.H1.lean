import OMAReductions.R_oeis_a173061_c2_R1
import Mathlib

-- Proof of oeis-a173061-c2.R1.H1: base sequences BS(n+1, n) exist for n = 0 and all Golay numbers n = 2^a * 10^b * 26^c.
-- Uses Golay complementary pairs (1961), the length-g1*g2 product identity via generating polynomials,
-- and the embedding (X, Y) |-> (X ++ [1]; X ++ [-1]; Y; Y).

namespace OMA.P_oeis_a173061_c2_R1_H1

open OMA.S_oeis_a173061_c2 Polynomial Finset

/-- A Golay complementary pair of length m. -/
def IsGolay (m : ℕ) (A B : ℕ → ℤ) : Prop :=
  0 < m ∧ IsSign m A ∧ IsSign m B ∧
    ∀ s : ℕ, 1 ≤ s → autocorr m A s + autocorr m B s = 0

/-- Generating polynomial of the first m entries of A. -/
noncomputable def gpoly (m : ℕ) (A : ℕ → ℤ) : ℤ[X] :=
  ∑ i ∈ range m, C (A i) * X ^ i

/-- Reversed sequence of length m. -/
def rev (m : ℕ) (A : ℕ → ℤ) (i : ℕ) : ℤ :=
  if i < m then A (m - 1 - i) else 0

lemma rev_rev (m : ℕ) (A : ℕ → ℤ) {i : ℕ} (hi : i < m) :
    rev m (rev m A) i = A i := by
  simp only [rev, hi, ite_true]
  have hlt : m - 1 - i < m := by omega
  rw [if_pos hlt]
  congr 1; omega

lemma coeff_gpoly (m : ℕ) (A : ℕ → ℤ) (r : ℕ) :
    (gpoly m A).coeff r = if r < m then A r else 0 := by
  rw [gpoly, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
    sum_ite_eq, mem_range]

lemma coeff_gpoly_mul_rev (m : ℕ) (A : ℕ → ℤ) (k : ℕ) :
    (gpoly m A * gpoly m (rev m A)).coeff k =
      if k ≤ m - 1 then autocorr m A (m - 1 - k)
      else autocorr m A (k - (m - 1)) := by
  rw [coeff_mul]
  simp_rw [coeff_gpoly, rev]
  have hclean : ∀ x : ℕ × ℕ,
      (if x.1 < m then A x.1 else 0) *
      (if x.2 < m then if x.2 < m then A (m - 1 - x.2) else 0 else 0) =
      if x.1 < m ∧ x.2 < m then A x.1 * A (m - 1 - x.2) else 0 := by
    intro x; by_cases h1 : x.1 < m <;> by_cases h2 : x.2 < m <;> simp [h1, h2]
  simp_rw [hclean]
  rw [← Finset.sum_filter]
  by_cases hm : m = 0
  · subst hm; simp [autocorr]
  by_cases hk : k ≤ m - 1
  · rw [if_pos hk, autocorr]
    refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [mem_filter, HasAntidiagonal.mem_antidiagonal] at hx
      simp only [mem_range]; omega
    · intro x hx y hy hxy
      simp only [mem_filter, HasAntidiagonal.mem_antidiagonal] at hx hy
      ext <;> omega
    · intro i hi
      simp only [mem_range] at hi
      refine ⟨(i, k - i), ?_, rfl⟩
      simp only [mem_filter, HasAntidiagonal.mem_antidiagonal]; omega
    · intro x hx
      simp only [mem_filter, HasAntidiagonal.mem_antidiagonal] at hx
      congr 2; omega
  · rw [if_neg hk, autocorr]
    refine Finset.sum_bij (fun x _ => m - 1 - x.2) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [mem_filter, HasAntidiagonal.mem_antidiagonal] at hx
      simp only [mem_range]; omega
    · intro x hx y hy hxy
      simp only [mem_filter, HasAntidiagonal.mem_antidiagonal] at hx hy
      ext <;> omega
    · intro i hi
      simp only [mem_range] at hi
      refine ⟨(i + (k - (m - 1)), m - 1 - i), ?_, by omega⟩
      simp only [mem_filter, HasAntidiagonal.mem_antidiagonal]; omega
    · intro x hx
      simp only [mem_filter, HasAntidiagonal.mem_antidiagonal] at hx
      rw [mul_comm (A x.1)]
      congr 2; omega

lemma autocorr_zero_of_isSign {m : ℕ} {A : ℕ → ℤ} (hA : IsSign m A) :
    autocorr m A 0 = (m : ℤ) := by
  rw [autocorr, Nat.sub_zero]
  have h1 : ∀ i ∈ range m, A i * A (i + 0) = 1 := by
    intro i hi
    rcases hA i (mem_range.mp hi) with h | h <;> simp [h]
  rw [Finset.sum_congr rfl h1]
  simp

lemma poly_eq_of_isGolay {m : ℕ} {A B : ℕ → ℤ} (hG : IsGolay m A B) :
    gpoly m A * gpoly m (rev m A) + gpoly m B * gpoly m (rev m B) =
      C (2 * (m : ℤ)) * X ^ (m - 1) := by
  ext k
  rw [coeff_add, coeff_gpoly_mul_rev, coeff_gpoly_mul_rev, coeff_C_mul, coeff_X_pow]
  by_cases hkm : k = m - 1
  · subst hkm
    simp only [le_refl, ite_true, Nat.sub_self, mul_one]
    rw [autocorr_zero_of_isSign hG.2.1, autocorr_zero_of_isSign hG.2.2.1]
    ring
  · rw [if_neg hkm, mul_zero]
    by_cases hk : k ≤ m - 1
    · simp only [hk, ite_true]
      exact hG.2.2.2 (m - 1 - k) (by omega)
    · simp only [hk, ite_false]
      exact hG.2.2.2 (k - (m - 1)) (by omega)

lemma isGolay_of_poly {m : ℕ} {A B : ℕ → ℤ} (hm : 0 < m)
    (hA : IsSign m A) (hB : IsSign m B)
    (hp : gpoly m A * gpoly m (rev m A) + gpoly m B * gpoly m (rev m B) =
      C (2 * (m : ℤ)) * X ^ (m - 1)) :
    IsGolay m A B := by
  refine ⟨hm, hA, hB, fun s hs => ?_⟩
  have h := congrArg (fun p : ℤ[X] => p.coeff (m - 1 + s)) hp
  rw [coeff_add, coeff_gpoly_mul_rev, coeff_gpoly_mul_rev, coeff_C_mul, coeff_X_pow] at h
  have hnot_le : ¬ m - 1 + s ≤ m - 1 := by omega
  have hne : m - 1 + s ≠ m - 1 := by omega
  rw [if_neg hnot_le, if_neg hnot_le, if_neg hne, mul_zero] at h
  have hsub : m - 1 + s - (m - 1) = s := by omega
  rwa [hsub] at h

lemma gpoly_prod_decomp (g1 g2 : ℕ) (hg2 : 0 < g2) (f h : ℕ → ℤ) (u v : ℕ → ℤ) :
    gpoly (g1 * g2) (fun k => f (k / g2) * u (k % g2) + h (k / g2) * v (k % g2)) =
      (gpoly g1 f).comp (X ^ g2) * gpoly g2 u +
      (gpoly g1 h).comp (X ^ g2) * gpoly g2 v := by
  have hsingle : ∀ (p q : ℕ → ℤ),
      (gpoly g1 p).comp (X ^ g2) * gpoly g2 q =
      ∑ k ∈ range (g1 * g2), C (p (k / g2) * q (k % g2)) * X ^ k := by
    intro p q
    simp only [gpoly, Polynomial.sum_comp, mul_comp, C_comp, X_pow_comp, ← pow_mul,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_product']
    refine Finset.sum_bij (fun x _ => g2 * x.1 + x.2) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [mem_product, mem_range] at hx
      simp only [mem_range]
      calc g2 * x.1 + x.2 < g2 * x.1 + g2 := by omega
        _ = g2 * (x.1 + 1) := by ring
        _ ≤ g2 * g1 := Nat.mul_le_mul_left g2 hx.1
        _ = g1 * g2 := Nat.mul_comm _ _
    · intro x hx y hy hxy
      simp only [mem_product, mem_range] at hx hy
      have hd : x.1 = y.1 := by
        have := congrArg (· / g2) hxy
        simp only [Nat.mul_add_div hg2, Nat.div_eq_of_lt hx.2, Nat.div_eq_of_lt hy.2, add_zero] at this
        exact this
      have hm : x.2 = y.2 := by rw [hd] at hxy; omega
      exact Prod.ext hd hm
    · intro k hk
      simp only [mem_range] at hk
      refine ⟨(k / g2, k % g2), ?_, Nat.div_add_mod k g2⟩
      simp only [mem_product, mem_range]
      exact ⟨Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm]), Nat.mod_lt k hg2⟩
    · intro x hx
      simp only [mem_product, mem_range] at hx
      have hdiv : (g2 * x.1 + x.2) / g2 = x.1 := by
        rw [Nat.mul_add_div hg2, Nat.div_eq_of_lt hx.2, add_zero]
      have hmod : (g2 * x.1 + x.2) % g2 = x.2 := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hx.2]
      rw [hdiv, hmod, C_mul, pow_add]
      ring
  rw [hsingle f u, hsingle h v, gpoly, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [C_add]; ring

lemma isGolay_prod {g1 g2 : ℕ} {A B C1 D1 : ℕ → ℤ}
    (h1 : IsGolay g1 A B) (h2 : IsGolay g2 C1 D1) :
    ∃ X Y : ℕ → ℤ, IsGolay (g1 * g2) X Y := by
  let u : ℕ → ℤ := fun j => (C1 j + D1 j) / 2
  let v : ℕ → ℤ := fun j => (C1 j - D1 j) / 2
  have huv_eq : ∀ j < g2, 2 * u j = C1 j + D1 j ∧ 2 * v j = C1 j - D1 j := by
    intro j hj
    rcases h2.2.1 j hj with hC | hC <;> rcases h2.2.2.1 j hj with hD | hD <;>
      simp [u, v, hC, hD]
  have huv_unit : ∀ j < g2, (u j = 0 ∧ (v j = 1 ∨ v j = -1)) ∨ (v j = 0 ∧ (u j = 1 ∨ u j = -1)) := by
    intro j hj
    rcases h2.2.1 j hj with hC | hC <;> rcases h2.2.2.1 j hj with hD | hD <;>
      simp [u, v, hC, hD]
  let Xp : ℕ → ℤ := fun k => A (k / g2) * u (k % g2) + rev g1 B (k / g2) * v (k % g2)
  let Yp : ℕ → ℤ := fun k => B (k / g2) * u (k % g2) + (-rev g1 A (k / g2)) * v (k % g2)
  refine ⟨Xp, Yp, isGolay_of_poly (Nat.mul_pos h1.1 h2.1) ?_ ?_ ?_⟩
  · intro k hk
    have hq : k / g2 < g1 := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hr : k % g2 < g2 := Nat.mod_lt k h2.1
    have hrevB : rev g1 B (k / g2) = 1 ∨ rev g1 B (k / g2) = -1 := by
      simp only [rev, hq, ite_true]
      exact h1.2.2.1 (g1 - 1 - k / g2) (by generalize k / g2 = q at hq ⊢; omega)
    have hAk := h1.2.1 _ hq
    rcases huv_unit _ hr with ⟨hu0, hv⟩ | ⟨hv0, hu⟩
    · rcases hv with hv1 | hv1 <;> rcases hrevB with hB | hB <;> simp [Xp, hu0, hv1, hB]
    · rcases hu with hu1 | hu1 <;> rcases hAk with hA | hA <;> simp [Xp, hv0, hu1, hA]
  · intro k hk
    have hq : k / g2 < g1 := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hr : k % g2 < g2 := Nat.mod_lt k h2.1
    have hrevA : rev g1 A (k / g2) = 1 ∨ rev g1 A (k / g2) = -1 := by
      simp only [rev, hq, ite_true]
      exact h1.2.1 (g1 - 1 - k / g2) (by generalize k / g2 = q at hq ⊢; omega)
    have hBk := h1.2.2.1 _ hq
    rcases huv_unit _ hr with ⟨hu0, hv⟩ | ⟨hv0, hu⟩
    · rcases hv with hv1 | hv1 <;> rcases hrevA with hA | hA <;> simp [Yp, hu0, hv1, hA]
    · rcases hu with hu1 | hu1 <;> rcases hBk with hB | hB <;> simp [Yp, hv0, hu1, hB]
  · have hqr_rev : ∀ k : ℕ, k < g1 * g2 →
        (g1 * g2 - 1 - k) / g2 = g1 - 1 - k / g2 ∧
        (g1 * g2 - 1 - k) % g2 = g2 - 1 - k % g2 := by
      intro k hlt
      have hq : k / g2 < g1 := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      have hr : k % g2 < g2 := Nat.mod_lt k h2.1
      have hsub : g1 * g2 - 1 - k = g2 * (g1 - 1 - k / g2) + (g2 - 1 - k % g2) := by
        have hk_eq := Nat.div_add_mod k g2
        have h1pos : 1 ≤ g1 := h1.1
        have h2pos : 1 ≤ g2 := h2.1
        zify [show k ≤ g1 * g2 - 1 by omega, show 1 ≤ g1 * g2 by nlinarith,
              show k / g2 ≤ g1 - 1 by omega, h1pos,
              show k % g2 ≤ g2 - 1 by omega, h2pos]
        have : (g2 : ℤ) * (k / g2) + (k % g2 : ℤ) = k := by exact_mod_cast hk_eq
        linarith
      constructor
      · rw [hsub, Nat.mul_add_div h2.1, Nat.div_eq_of_lt (show g2 - 1 - k % g2 < g2 by omega),
          add_zero]
      · rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt (show g2 - 1 - k % g2 < g2 by omega)]
    have hrevX : gpoly (g1 * g2) (rev (g1 * g2) Xp) =
        (gpoly g1 (rev g1 A)).comp (X ^ g2) * gpoly g2 (rev g2 u) +
        (gpoly g1 B).comp (X ^ g2) * gpoly g2 (rev g2 v) := by
      have hfun : ∀ k ∈ range (g1 * g2),
          rev (g1 * g2) Xp k =
            rev g1 A (k / g2) * rev g2 u (k % g2) +
            B (k / g2) * rev g2 v (k % g2) := by
        intro k hk
        have hlt : k < g1 * g2 := mem_range.mp hk
        have hq : k / g2 < g1 := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have hr : k % g2 < g2 := Nat.mod_lt k h2.1
        obtain ⟨hq', hr'⟩ := hqr_rev k hlt
        simp only [rev, hlt, ite_true, Xp, hq', hr', hq, hr]
        have hlt' : g1 - 1 - k / g2 < g1 := by generalize k / g2 = q at hq ⊢; omega
        rw [if_pos hlt']
        have hinv : g1 - 1 - (g1 - 1 - k / g2) = k / g2 := by generalize k / g2 = q at hq ⊢; omega
        rw [hinv]
      have hg : gpoly (g1 * g2) (rev (g1 * g2) Xp) =
          gpoly (g1 * g2) (fun k => rev g1 A (k / g2) * rev g2 u (k % g2) +
            B (k / g2) * rev g2 v (k % g2)) := by
        simp only [gpoly]
        refine Finset.sum_congr rfl fun k hk => by rw [hfun k hk]
      rw [hg]
      exact gpoly_prod_decomp g1 g2 h2.1 (rev g1 A) B (rev g2 u) (rev g2 v)
    have hrevY : gpoly (g1 * g2) (rev (g1 * g2) Yp) =
        (gpoly g1 (rev g1 B)).comp (X ^ g2) * gpoly g2 (rev g2 u) +
        (gpoly g1 (fun i => -A i)).comp (X ^ g2) * gpoly g2 (rev g2 v) := by
      have hfun : ∀ k ∈ range (g1 * g2),
          rev (g1 * g2) Yp k =
            rev g1 B (k / g2) * rev g2 u (k % g2) +
            (-A (k / g2)) * rev g2 v (k % g2) := by
        intro k hk
        have hlt : k < g1 * g2 := mem_range.mp hk
        have hq : k / g2 < g1 := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have hr : k % g2 < g2 := Nat.mod_lt k h2.1
        obtain ⟨hq', hr'⟩ := hqr_rev k hlt
        simp only [rev, hlt, ite_true, Yp, hq', hr', hq, hr]
        have hlt' : g1 - 1 - k / g2 < g1 := by generalize k / g2 = q at hq ⊢; omega
        rw [if_pos hlt']
        have hinv : g1 - 1 - (g1 - 1 - k / g2) = k / g2 := by generalize k / g2 = q at hq ⊢; omega
        rw [hinv]
      have hg : gpoly (g1 * g2) (rev (g1 * g2) Yp) =
          gpoly (g1 * g2) (fun k => rev g1 B (k / g2) * rev g2 u (k % g2) +
            (-A (k / g2)) * rev g2 v (k % g2)) := by
        simp only [gpoly]
        refine Finset.sum_congr rfl fun k hk => by rw [hfun k hk]
      rw [hg]
      exact gpoly_prod_decomp g1 g2 h2.1 (rev g1 B) (fun i => -A i) (rev g2 u) (rev g2 v)
    have hneg : ∀ f : ℕ → ℤ, gpoly g1 (fun i => -f i) = -gpoly g1 f := by
      intro f; simp [gpoly, Finset.sum_neg_distrib]
    have hX := gpoly_prod_decomp g1 g2 h2.1 A (rev g1 B) u v
    have hY := gpoly_prod_decomp g1 g2 h2.1 B (fun i => -rev g1 A i) u v
    have hpoly1 : (gpoly g1 A * gpoly g1 (rev g1 A) + gpoly g1 B * gpoly g1 (rev g1 B)).comp (X ^ g2) =
        C (2 * (g1 : ℤ)) * X ^ (g2 * (g1 - 1)) := by
      rw [poly_eq_of_isGolay h1]
      simp [mul_comp, ← pow_mul]
    have h2u : (2 : ℤ[X]) * gpoly g2 u = gpoly g2 C1 + gpoly g2 D1 := by
      simp only [gpoly, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := (huv_eq j (mem_range.mp hj)).1
      rw [← add_mul, ← C_add, ← hj', C_mul]; simp; ring
    have h2v : (2 : ℤ[X]) * gpoly g2 v = gpoly g2 C1 - gpoly g2 D1 := by
      simp only [gpoly, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := (huv_eq j (mem_range.mp hj)).2
      rw [← sub_mul, ← C_sub, ← hj', C_mul]; simp; ring
    have h2ru : (2 : ℤ[X]) * gpoly g2 (rev g2 u) = gpoly g2 (rev g2 C1) + gpoly g2 (rev g2 D1) := by
      simp only [gpoly, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_lt : j < g2 := mem_range.mp hj
      have hj' := (huv_eq (g2 - 1 - j) (by omega)).1
      simp only [rev, hj_lt, ite_true]
      rw [← add_mul, ← C_add, ← hj', C_mul]; simp; ring
    have h2rv : (2 : ℤ[X]) * gpoly g2 (rev g2 v) = gpoly g2 (rev g2 C1) - gpoly g2 (rev g2 D1) := by
      simp only [gpoly, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_lt : j < g2 := mem_range.mp hj
      have hj' := (huv_eq (g2 - 1 - j) (by omega)).2
      simp only [rev, hj_lt, ite_true]
      rw [← sub_mul, ← C_sub, ← hj', C_mul]; simp; ring
    have hpoly2 : gpoly g2 u * gpoly g2 (rev g2 u) + gpoly g2 v * gpoly g2 (rev g2 v) =
        C (g2 : ℤ) * X ^ (g2 - 1) := by
      have h4 : (4 : ℤ[X]) * (gpoly g2 u * gpoly g2 (rev g2 u) + gpoly g2 v * gpoly g2 (rev g2 v)) =
          (2 : ℤ[X]) * (gpoly g2 C1 * gpoly g2 (rev g2 C1) + gpoly g2 D1 * gpoly g2 (rev g2 D1)) := by
        calc (4 : ℤ[X]) * (gpoly g2 u * gpoly g2 (rev g2 u) + gpoly g2 v * gpoly g2 (rev g2 v))
            = (2 * gpoly g2 u) * (2 * gpoly g2 (rev g2 u)) +
              (2 * gpoly g2 v) * (2 * gpoly g2 (rev g2 v)) := by ring
          _ = (gpoly g2 C1 + gpoly g2 D1) * (gpoly g2 (rev g2 C1) + gpoly g2 (rev g2 D1)) +
              (gpoly g2 C1 - gpoly g2 D1) * (gpoly g2 (rev g2 C1) - gpoly g2 (rev g2 D1)) := by
              rw [h2u, h2v, h2ru, h2rv]
          _ = (2 : ℤ[X]) * (gpoly g2 C1 * gpoly g2 (rev g2 C1) + gpoly g2 D1 * gpoly g2 (rev g2 D1)) := by
              ring
      rw [poly_eq_of_isGolay h2] at h4
      have h4' : (4 : ℤ[X]) * (gpoly g2 u * gpoly g2 (rev g2 u) + gpoly g2 v * gpoly g2 (rev g2 v)) =
          (4 : ℤ[X]) * (C (g2 : ℤ) * X ^ (g2 - 1)) := by
        rw [h4, C_mul]; norm_num; ring
      exact mul_left_cancel₀ (by norm_num : (4 : ℤ[X]) ≠ 0) h4'
    change gpoly (g1 * g2) Xp * gpoly (g1 * g2) (rev (g1 * g2) Xp) +
      gpoly (g1 * g2) Yp * gpoly (g1 * g2) (rev (g1 * g2) Yp) = _
    rw [hX, hY, hrevX, hrevY, hneg (rev g1 A), hneg A]
    simp only [neg_comp]
    have hfac :
        ((gpoly g1 A).comp (X ^ g2) * gpoly g2 u + (gpoly g1 (rev g1 B)).comp (X ^ g2) * gpoly g2 v) *
          ((gpoly g1 (rev g1 A)).comp (X ^ g2) * gpoly g2 (rev g2 u) + (gpoly g1 B).comp (X ^ g2) * gpoly g2 (rev g2 v)) +
        ((gpoly g1 B).comp (X ^ g2) * gpoly g2 u + -(gpoly g1 (rev g1 A)).comp (X ^ g2) * gpoly g2 v) *
          ((gpoly g1 (rev g1 B)).comp (X ^ g2) * gpoly g2 (rev g2 u) + -(gpoly g1 A).comp (X ^ g2) * gpoly g2 (rev g2 v)) =
        (gpoly g1 A * gpoly g1 (rev g1 A) + gpoly g1 B * gpoly g1 (rev g1 B)).comp (X ^ g2) *
          (gpoly g2 u * gpoly g2 (rev g2 u) + gpoly g2 v * gpoly g2 (rev g2 v)) := by
      simp only [add_comp, mul_comp]; ring
    rw [hfac, hpoly1, hpoly2]
    have hexp : g2 * (g1 - 1) + (g2 - 1) = g1 * g2 - 1 := by
      have h1pos : 1 ≤ g1 := h1.1
      have h2pos : 1 ≤ g2 := h2.1
      zify [h1pos, h2pos, show 1 ≤ g1 * g2 by nlinarith]
      ring
    calc C (2 * (g1 : ℤ)) * X ^ (g2 * (g1 - 1)) * (C (g2 : ℤ) * X ^ (g2 - 1))
        = (C (2 * (g1 : ℤ)) * C (g2 : ℤ)) * (X ^ (g2 * (g1 - 1)) * X ^ (g2 - 1)) := by ring
      _ = C (2 * ((g1 : ℤ) * (g2 : ℤ))) * X ^ (g2 * (g1 - 1) + (g2 - 1)) := by
          rw [← C_mul, ← pow_add, mul_assoc]
      _ = C (2 * ↑(g1 * g2)) * X ^ (g1 * g2 - 1) := by
          rw [hexp, Nat.cast_mul]

def seqOfList (l : List ℤ) (i : ℕ) : ℤ := l.getD i 0

lemma isGolay_of_list (m : ℕ) (la lb : List ℤ)
    (hm : 0 < m)
    (ha : ∀ i ∈ Finset.range m, seqOfList la i = 1 ∨ seqOfList la i = -1)
    (hb : ∀ i ∈ Finset.range m, seqOfList lb i = 1 ∨ seqOfList lb i = -1)
    (hac : ∀ s ∈ Finset.Ico 1 m,
      autocorr m (seqOfList la) s + autocorr m (seqOfList lb) s = 0) :
    IsGolay m (seqOfList la) (seqOfList lb) := by
  refine ⟨hm, fun i hi => ha i (mem_range.mpr hi), fun i hi => hb i (mem_range.mpr hi), fun s hs => ?_⟩
  by_cases hsm : s < m
  · exact hac s (mem_Ico.mpr ⟨hs, hsm⟩)
  · simp [autocorr, Nat.sub_eq_zero_of_le (by omega : m ≤ s)]

lemma exists_golay_1 : ∃ A B : ℕ → ℤ, IsGolay 1 A B :=
  ⟨seqOfList [1], seqOfList [1], isGolay_of_list 1 [1] [1] (by decide) (by decide) (by decide) (by decide)⟩

lemma exists_golay_2 : ∃ A B : ℕ → ℤ, IsGolay 2 A B :=
  ⟨seqOfList [1, 1], seqOfList [1, -1],
    isGolay_of_list 2 [1, 1] [1, -1] (by decide) (by decide) (by decide) (by decide)⟩

lemma exists_golay_10 : ∃ A B : ℕ → ℤ, IsGolay 10 A B :=
  ⟨seqOfList [1, 1, -1, 1, -1, 1, -1, -1, 1, 1],
   seqOfList [1, 1, -1, 1, 1, 1, 1, 1, -1, -1],
   isGolay_of_list 10 _ _ (by decide) (by decide) (by decide) (by decide)⟩

lemma exists_golay_26 : ∃ A B : ℕ → ℤ, IsGolay 26 A B :=
  ⟨seqOfList [1, 1, 1, 1, -1, 1, 1, -1, -1, 1, -1, 1, -1, 1, -1, -1, 1, -1, 1, 1, 1, -1, -1, 1, 1, 1],
   seqOfList [1, 1, 1, 1, -1, 1, 1, -1, -1, 1, -1, 1, 1, 1, 1, 1, -1, 1, -1, -1, -1, 1, 1, -1, -1, -1],
   isGolay_of_list 26 _ _ (by decide) (by decide) (by decide) (by decide)⟩

lemma exists_golay_pow {g : ℕ} (hg : ∃ A B : ℕ → ℤ, IsGolay g A B) :
    ∀ k : ℕ, ∃ A B : ℕ → ℤ, IsGolay (g ^ k) A B
  | 0 => by simpa using exists_golay_1
  | k + 1 => by
    obtain ⟨A1, B1, h1⟩ := exists_golay_pow hg k
    obtain ⟨A2, B2, h2⟩ := hg
    rw [pow_succ]
    exact isGolay_prod h1 h2

lemma isBaseSeq_of_isGolay {n : ℕ} {X Y : ℕ → ℤ} (hG : IsGolay n X Y) :
    ∃ A B C D : ℕ → ℤ, IsBaseSeq n A B C D := by
  let A : ℕ → ℤ := fun i => if i < n then X i else 1
  let B : ℕ → ℤ := fun i => if i < n then X i else -1
  refine ⟨A, B, Y, Y, ?_, ?_, hG.2.2.1, hG.2.2.1, ?_⟩
  · intro i hi
    by_cases h : i < n
    · simp only [A, h, ite_true]; exact hG.2.1 i h
    · simp [A, h]
  · intro i hi
    by_cases h : i < n
    · simp only [B, h, ite_true]; exact hG.2.1 i h
    · simp [B, h]
  · intro s hs
    by_cases hsn : s < n
    · have hsub : n + 1 - s = (n - s) + 1 := by omega
      have hA : autocorr (n + 1) A s = autocorr n X s + X (n - s) := by
        rw [autocorr, hsub, Finset.sum_range_succ, autocorr]
        congr 1
        · refine Finset.sum_congr rfl fun i hi => ?_
          have := mem_range.mp hi
          simp [A, show i < n by omega, show i + s < n by omega]
        · simp [A, show n - s < n by omega, show n - s + s = n by omega]
      have hB : autocorr (n + 1) B s = autocorr n X s - X (n - s) := by
        rw [autocorr, hsub, Finset.sum_range_succ, autocorr]
        have h1 : ∑ i ∈ range (n - s), B i * B (i + s) = ∑ i ∈ range (n - s), X i * X (i + s) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have := mem_range.mp hi
          simp [B, show i < n by omega, show i + s < n by omega]
        have h2 : B (n - s) * B (n - s + s) = -X (n - s) := by
          simp [B, show n - s < n by omega, show n - s + s = n by omega]
        rw [h1, h2]; ring
      have h0 := hG.2.2.2 s hs
      linarith
    · by_cases heq : s = n
      · subst heq
        simp [autocorr, A, B, hG.1]
      · simp [autocorr, Nat.sub_eq_zero_of_le (by omega : n + 1 ≤ s),
              Nat.sub_eq_zero_of_le (by omega : n ≤ s)]

end OMA.P_oeis_a173061_c2_R1_H1

theorem OMA.solution : OMA.R_oeis_a173061_c2_R1.H1 := by
  intro n hn
  rcases hn with rfl | ⟨a, b, c, rfl⟩
  · refine ⟨fun _ => 1, fun _ => 1, fun _ => 1, fun _ => 1, ?_, ?_, ?_, ?_, ?_⟩
    · intro i _; left; rfl
    · intro i _; left; rfl
    · intro i hi; omega
    · intro i hi; omega
    · intro s hs
      simp [OMA.S_oeis_a173061_c2.autocorr, Nat.sub_eq_zero_of_le hs]
  · obtain ⟨A1, B1, h1⟩ := OMA.P_oeis_a173061_c2_R1_H1.exists_golay_pow
      OMA.P_oeis_a173061_c2_R1_H1.exists_golay_2 a
    obtain ⟨A2, B2, h2⟩ := OMA.P_oeis_a173061_c2_R1_H1.exists_golay_pow
      OMA.P_oeis_a173061_c2_R1_H1.exists_golay_10 b
    obtain ⟨A3, B3, h3⟩ := OMA.P_oeis_a173061_c2_R1_H1.exists_golay_pow
      OMA.P_oeis_a173061_c2_R1_H1.exists_golay_26 c
    obtain ⟨X12, Y12, h12⟩ := OMA.P_oeis_a173061_c2_R1_H1.isGolay_prod h1 h2
    obtain ⟨X, Y, hX⟩ := OMA.P_oeis_a173061_c2_R1_H1.isGolay_prod h12 h3
    exact OMA.P_oeis_a173061_c2_R1_H1.isBaseSeq_of_isGolay hX
