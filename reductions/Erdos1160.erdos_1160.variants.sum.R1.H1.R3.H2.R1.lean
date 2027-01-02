import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R3
import Mathlib

/-!
Reduces the high 2-adic valuation branch (`3 * m < 4 * v_2(n)`) of
`Erdos1160.erdos_1160.variants.sum.R1.H1.R3` into:
- `H1`: exact fiber regrouping by `n = 2 ^ a * b` with `3 * m < 4 * a`, `a + 2 ≤ m`,
  and odd cofactor `b ∈ [3, 2 ^ (m - a))`.
- `H2`: eventual per-fiber domination by `Erdos1160.g (2 ^ (a + 1))`.

Since the shifted exponents `a ↦ a + 1` map `{a < m | 3 * m < 4 * a ∧ a + 2 ≤ m}`
injectively into `Finset.range m`, summing `H2` over `a` immediately bounds twice the
high-valuation sum by `∑ k ∈ Finset.range m, Erdos1160.g (2 ^ k)`.
-/

open Filter
open scoped BigOperators

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R3_H2_R1

/-- Regroup the non-2-power orders with `3 * m < 4 * v_2(n)` by their 2-adic exponent `a`
and odd cofactor `b ∈ [3, 2 ^ (m - a))`. -/
def H1 : Prop :=
  ∀ m : ℕ,
    (∑ n ∈ (Finset.Ico 1 (2 ^ m)).filter
      (fun n => (∀ k < m, n ≠ 2 ^ k) ∧ 3 * m < 4 * n.factorization 2), Erdos1160.g n)
    ≤ ∑ a ∈ (Finset.range m).filter (fun a => 3 * m < 4 * a ∧ a + 2 ≤ m),
        ∑ b ∈ (Finset.Ico 3 (2 ^ (m - a))).filter Odd, Erdos1160.g (2 ^ a * b)

/-- Each high-2-valuation odd-cofactor fiber contributes at most half of `g (2 ^ (a + 1))`. -/
def H2 : Prop :=
  ∀ᶠ m : ℕ in Filter.atTop, ∀ a : ℕ, 3 * m < 4 * a → a + 2 ≤ m →
    2 * (∑ b ∈ (Finset.Ico 3 (2 ^ (m - a))).filter Odd, Erdos1160.g (2 ^ a * b))
      ≤ Erdos1160.g (2 ^ (a + 1))

theorem main : H1 → H2 → OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R3.H2 := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  unfold OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R3.H2
  filter_upwards [h2] with m hm
  let A : Finset ℕ := (Finset.range m).filter (fun a => 3 * m < 4 * a ∧ a + 2 ≤ m)
  have hsub : A.image (fun a => a + 1) ⊆ Finset.range m := by
    intro k hk
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk
    have ha2 : a + 2 ≤ m := (Finset.mem_filter.mp ha).2.2
    exact Finset.mem_range.mpr (by omega)
  calc
    2 * (∑ n ∈ (Finset.Ico 1 (2 ^ m)).filter
      (fun n => (∀ k < m, n ≠ 2 ^ k) ∧ 3 * m < 4 * n.factorization 2), Erdos1160.g n)
      ≤ 2 * ∑ a ∈ A, ∑ b ∈ (Finset.Ico 3 (2 ^ (m - a))).filter Odd, Erdos1160.g (2 ^ a * b) :=
        Nat.mul_le_mul_left 2 (h1 m)
    _ = ∑ a ∈ A, 2 * (∑ b ∈ (Finset.Ico 3 (2 ^ (m - a))).filter Odd, Erdos1160.g (2 ^ a * b)) := by
        rw [Finset.mul_sum]
    _ ≤ ∑ a ∈ A, Erdos1160.g (2 ^ (a + 1)) := by
        refine Finset.sum_le_sum fun a ha => ?_
        have hcond := (Finset.mem_filter.mp ha).2
        exact hm a hcond.1 hcond.2
    _ = ∑ k ∈ A.image (fun a => a + 1), Erdos1160.g (2 ^ k) := by
        rw [Finset.sum_image]
        intro x _ y _ hxy
        exact Nat.succ_injective hxy
    _ ≤ ∑ k ∈ Finset.range m, Erdos1160.g (2 ^ k) :=
        Finset.sum_le_sum_of_subset hsub

end OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R3_H2_R1
