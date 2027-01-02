import OMAStatements.S_oeis_a399934_c2

/-!
# OEIS A399934

上界及单胞面积证明改编自 Pragyaan Gaur 的 Polyhex-Hull
（https://github.com/pragyaangaur/Polyhex-Hull，arXiv:2609.30310）。
将原模块合并，沿用题面坐标，并将截面积分加强为等式以处理下界。
下界部分按论文第 4 节构造三段路径，另证凸包面积可达。
-/

/-
MIT License

Copyright (c) 2026 Pragyaan Gaur

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the Software), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED AS IS, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

namespace OMA.S_oeis_a399934_c2

open Set
open scoped Pointwise

@[simp] lemma toPlane_fst (c : Cell) : (toPlane c).1 = c.1 := rfl
@[simp] lemma toPlane_snd (c : Cell) : (toPlane c).2 = c.2 := rfl

lemma toPlane_add (c d : Cell) : toPlane (c + d) = toPlane c + toPlane d := by
  ext <;> simp [toPlane]

lemma toPlane_sub (c d : Cell) : toPlane (c - d) = toPlane c - toPlane d := by
  ext <;> simp [toPlane]

/-- The planar determinant `det(v, p)`. -/
def det2 (v p : ℝ × ℝ) : ℝ := v.1 * p.2 - v.2 * p.1

/-- The three linear forms whose widths appear in the area formula. -/
def form : Fin 3 → Cell → ℤ
  | 0 => fun c => c.1 + 2 * c.2
  | 1 => fun c => c.1 - c.2
  | 2 => fun c => 2 * c.1 + c.2

lemma form_add (k : Fin 3) (c d : Cell) : form k (c + d) = form k c + form k d := by
  fin_cases k <;> simp [form] <;> ring

lemma form_sub (k : Fin 3) (c d : Cell) : form k (c - d) = form k c - form k d := by
  fin_cases k <;> simp [form] <;> ring

lemma form_sum (k : Fin 3) (s : Finset ℕ) (f : ℕ → Cell) :
    form k (∑ i ∈ s, f i) = ∑ i ∈ s, form k (f i) := by
  induction s using Finset.induction_on with
  | empty => fin_cases k <;> simp [form]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, form_add, ih]

/-- The direction class of a unit step: `±(1,0)`, `±(0,1)` or `±(1,-1)`. -/
def cls (e : Cell) : Fin 3 :=
  if e.2 = 0 then 0 else if e.1 = 0 then 1 else 2


/-!
# The arithmetic step

If a spanning tree has `a`, `b`, `c` edges in the three lattice directions, the geometric part of
the argument bounds the hull area by `1 + s + m/3 + (ab + bc + ca)/2`, where `s = a + b + c` and
`m = max a b c`. Here we show that this is at most `⌈n² + 14n/3⌉ / 6` for `n = s + 1`, which is
in turn at most Kurz's bound `⌊n² + 14n/3 + 1⌋ / 6`.

Instead of the balancing argument in the informal proof we use a direct inequality. With `c` the
largest count, `x = c - a` and `y = c - b`, the difference of the two sides is
`3(x² - xy + y²) - 2x - 2y + 1`, which is nonnegative for all integers `x, y ≥ 0`.
-/


lemma arith_of_max_right (a b c : ℤ) (ha : a ≤ c) (hb : b ≤ c) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) :
    3 * (6 + 6 * (a + b + c) + 2 * c + 3 * (a * b + b * c + c * a))
      ≤ 3 * (a + b + c + 1) ^ 2 + 14 * (a + b + c + 1) + 2 := by
  obtain ⟨x, hx, rfl⟩ : ∃ x, 0 ≤ x ∧ a = c - x := ⟨c - a, by linarith, by ring⟩
  obtain ⟨y, hy, rfl⟩ : ∃ y, 0 ≤ y ∧ b = c - y := ⟨c - b, by linarith, by ring⟩
  have hx' : 0 ≤ (x - 1) * (3 * x - 1) := by
    rcases (show x = 0 ∨ 1 ≤ x by omega) with h | h
    · subst h; norm_num
    · exact mul_nonneg (by linarith) (by linarith)
  have hy' : 0 ≤ (y - 1) * (3 * y - 1) := by
    rcases (show y = 0 ∨ 1 ≤ y by omega) with h | h
    · subst h; norm_num
    · exact mul_nonneg (by linarith) (by linarith)
  nlinarith [sq_nonneg (x - y)]

/-- The key arithmetic inequality, in integer form. -/
lemma arith_main (a b c : ℕ) :
    3 * (6 + 6 * ((a : ℤ) + b + c) + 2 * (max a (max b c) : ℕ) + 3 * (a * b + b * c + c * a))
      ≤ 3 * ((a : ℤ) + b + c + 1) ^ 2 + 14 * ((a : ℤ) + b + c + 1) + 2 := by
  rcases le_total a b with hab | hab <;> rcases le_total b c with hbc | hbc <;>
    rcases le_total a c with hac | hac
  all_goals first
    | (have hm : max a (max b c) = c := by omega
       rw [hm]
       exact arith_of_max_right a b c (by omega) (by omega)
         (by positivity) (by positivity))
    | (have hm : max a (max b c) = b := by omega
       rw [hm]
       have := arith_of_max_right a c b (by omega) (by omega)
         (by positivity) (by positivity)
       linarith)
    | (have hm : max a (max b c) = a := by omega
       rw [hm]
       have := arith_of_max_right b c a (by omega) (by omega)
         (by positivity) (by positivity)
       linarith)

/-- The sharper exact form: the bound is at most `⌈n² + 14n/3⌉ / 6`. -/
theorem arith_ceil (a b c : ℕ) :
    ((a * b + b * c + c * a : ℕ) : ℝ) / 2 + 1 + ((a + b + c : ℕ) : ℝ)
        + ((max a (max b c) : ℕ) : ℝ) / 3
      ≤ (⌈((a + b + c + 1 : ℕ) : ℝ) ^ 2 + 14 / 3 * ((a + b + c + 1 : ℕ) : ℝ)⌉ : ℝ) / 6 := by
  have key := arith_main a b c
  set L : ℤ := 6 + 6 * ((a : ℤ) + b + c) + 2 * (max a (max b c) : ℕ)
    + 3 * (a * b + b * c + c * a)
  have : (L : ℝ) ≤ ⌈((a + b + c + 1 : ℕ) : ℝ) ^ 2 + 14 / 3 * ((a + b + c + 1 : ℕ) : ℝ)⌉ := by
    exact_mod_cast (Int.le_ceil_iff.mpr (by
      have : (3 * L : ℝ) ≤ 3 * ((a : ℝ) + b + c + 1) ^ 2 + 14 * ((a : ℝ) + b + c + 1) + 2 := by
        exact_mod_cast key
      push_cast at this ⊢; linarith))
  simp only [L] at this
  push_cast at this ⊢
  linarith

end OMA.S_oeis_a399934_c2

namespace OMA.S_oeis_a399934_c2

/-!
# Growth orders (rooted spanning trees)

A connected polyhex can be listed as `pt 0, pt 1, …, pt s` so that every `pt j` with `j ≥ 1` is
adjacent to an earlier cell `pt (par j)`. The steps `e j = pt j - pt (par j)` are the edges of a
rooted spanning tree. We use this in place of graph-theoretic spanning trees.

The root chain `chain j` is the set of indices on the tree path from `j` up to the root (the root
itself excluded). Two basic facts drive the width estimate:
* `pt j = pt 0 + ∑ i ∈ chain j, e i`;
* any two indices on a common chain are comparable.
-/


open Finset

structure Growth (S : Finset Cell) where
  s : ℕ
  pt : ℕ → Cell
  par : ℕ → ℕ
  par_lt : ∀ j, 1 ≤ j → j ≤ s → par j < j
  step : ∀ j, 1 ≤ j → j ≤ s → pt j - pt (par j) ∈ units
  image_eq : (range (s + 1)).image pt = S
  injOn : Set.InjOn pt (range (s + 1))

namespace Growth

variable {S : Finset Cell} (g : Growth S)

/-- The tree edge ending at `j`. -/
def e (j : ℕ) : Cell := g.pt j - g.pt (g.par j)

lemma card_eq : g.s + 1 = S.card := by
  have h := card_image_of_injOn g.injOn
  rw [g.image_eq, card_range] at h
  exact h.symm

lemma pt_mem {i : ℕ} (hi : i ≤ g.s) : g.pt i ∈ S := by
  have h := mem_image_of_mem g.pt (show i ∈ range (g.s + 1) by simp; omega)
  rwa [g.image_eq] at h

lemma mem_iff {c : Cell} : c ∈ S ↔ ∃ i ≤ g.s, g.pt i = c := by
  constructor
  · intro hc
    have h := hc
    rw [← g.image_eq, mem_image] at h
    obtain ⟨i, hi, rfl⟩ := h
    exact ⟨i, by simp at hi; omega, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact g.pt_mem hi

/-- The indices on the path from `j` to the root, excluding the root. -/
def chain (j : ℕ) : Finset ℕ :=
  if _h : 1 ≤ j ∧ j ≤ g.s then insert j (chain (g.par j)) else ∅
termination_by j
decreasing_by exact g.par_lt j _h.1 _h.2

lemma chain_of_good {j : ℕ} (h : 1 ≤ j ∧ j ≤ g.s) : g.chain j = insert j (g.chain (g.par j)) := by
  rw [chain]; simp [h]

lemma chain_of_bad {j : ℕ} (h : ¬ (1 ≤ j ∧ j ≤ g.s)) : g.chain j = ∅ := by
  rw [chain]; simp [h]

lemma mem_chain_bounds {j i : ℕ} (hi : i ∈ g.chain j) : 1 ≤ i ∧ i ≤ j ∧ j ≤ g.s := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    by_cases h : 1 ≤ j ∧ j ≤ g.s
    · rw [g.chain_of_good h, mem_insert] at hi
      rcases hi with rfl | hi
      · exact ⟨h.1, le_rfl, h.2⟩
      · have hp := g.par_lt j h.1 h.2
        obtain ⟨h1, h2, _⟩ := ih _ hp hi
        exact ⟨h1, by omega, h.2⟩
    · rw [g.chain_of_bad h] at hi; simp at hi

lemma self_mem_chain {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ g.s) : j ∈ g.chain j := by
  rw [g.chain_of_good ⟨h1, h2⟩]; exact mem_insert_self _ _

lemma chain_subset {i j : ℕ} (hi : i ∈ g.chain j) : g.chain i ⊆ g.chain j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    by_cases h : 1 ≤ j ∧ j ≤ g.s
    · rw [g.chain_of_good h, mem_insert] at hi
      rw [g.chain_of_good h]
      rcases hi with rfl | hi
      · rw [g.chain_of_good h]
      · exact (ih _ (g.par_lt j h.1 h.2) hi).trans (subset_insert _ _)
    · rw [g.chain_of_bad h] at hi; simp at hi

lemma chain_total {i i' j : ℕ} (hi : i ∈ g.chain j) (hi' : i' ∈ g.chain j) :
    i ∈ g.chain i' ∨ i' ∈ g.chain i := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    by_cases h : 1 ≤ j ∧ j ≤ g.s
    · rw [g.chain_of_good h, mem_insert] at hi hi'
      rcases hi with rfl | hi
      · right; rw [g.chain_of_good h]; exact hi'.elim (fun h' => h' ▸ mem_insert_self _ _)
          (fun h' => mem_insert_of_mem h')
      · rcases hi' with rfl | hi'
        · left; rw [g.chain_of_good h]; exact mem_insert_of_mem hi
        · exact ih _ (g.par_lt j h.1 h.2) hi hi'
    · rw [g.chain_of_bad h] at hi; simp at hi

lemma pt_eq_sum {j : ℕ} (hj : j ≤ g.s) : g.pt j = g.pt 0 + ∑ i ∈ g.chain j, g.e i := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    by_cases h1 : 1 ≤ j
    · have h : 1 ≤ j ∧ j ≤ g.s := ⟨h1, hj⟩
      have hp := g.par_lt j h1 hj
      have hnot : j ∉ g.chain (g.par j) := fun hm => by
        have := g.mem_chain_bounds hm; omega
      rw [g.chain_of_good h, sum_insert hnot, ← add_assoc, add_comm (g.pt 0), add_assoc,
        ← ih _ hp (by omega), e]
      abel
    · have : j = 0 := by omega
      subst this
      rw [g.chain_of_bad (by omega)]; simp

lemma e_mem_units {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ g.s) : g.e i ∈ units := g.step i h1 h2

/-! ### Widths -/

/-- Sign of the edge `i` on the tree path from `N` to `M`. -/
def sgn (M N i : ℕ) : ℤ := (if i ∈ g.chain M then 1 else 0) - (if i ∈ g.chain N then 1 else 0)

lemma form_diff (k : Fin 3) {M N : ℕ} (hM : M ≤ g.s) (hN : N ≤ g.s) :
    form k (g.pt M) - form k (g.pt N)
      = ∑ i ∈ Icc 1 g.s, g.sgn M N i * form k (g.e i) := by
  have hsub : ∀ J, J ≤ g.s → g.chain J ⊆ Icc 1 g.s := fun J _ i hi => by
    have := g.mem_chain_bounds hi; simp only [mem_Icc]; omega
  rw [g.pt_eq_sum hM, g.pt_eq_sum hN, form_add, form_add, form_sum, form_sum]
  simp only [sgn, sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul]
  rw [← sum_filter, ← sum_filter, filter_mem_eq_inter, filter_mem_eq_inter,
    inter_eq_right.mpr (hsub M hM), inter_eq_right.mpr (hsub N hN)]
  ring

/-- Per-edge bound: the contribution of one edge to the sum of the three widths. -/
lemma edge_contrib (e : Cell) (he : e ∈ units) (σ : Fin 3 → ℤ)
    (hσ : ∀ k, σ k = 1 ∨ σ k = 0 ∨ σ k = -1) :
    ∑ k, σ k * form k e ≤ 3 + if (∀ k, 0 < σ k * form k e) then 1 else 0 := by
  simp only [units, mem_insert, mem_singleton] at he
  rw [Fin.sum_univ_three]
  split_ifs with hall
  · rcases hσ 0 with h0 | h0 | h0 <;> rcases hσ 1 with h1 | h1 | h1 <;>
      rcases hσ 2 with h2 | h2 | h2 <;>
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [h0, h1, h2, form] <;> omega
  · push Not at hall
    obtain ⟨k, hk⟩ := hall
    rcases hσ 0 with h0 | h0 | h0 <;> rcases hσ 1 with h1 | h1 | h1 <;>
      rcases hσ 2 with h2 | h2 | h2 <;>
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
      fin_cases k <;> simp only [h0, h1, h2, form, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hk ⊢ <;>
      omega

/-- Two full edges whose sign patterns agree up to a global sign are parallel. -/
lemma cls_eq_of_full (e e' : Cell) (he : e ∈ units) (he' : e' ∈ units) (σ τ : Fin 3 → ℤ)
    (hf : ∀ k, 0 < σ k * form k e) (hf' : ∀ k, 0 < τ k * form k e')
    (hστ : (∀ k, τ k = σ k) ∨ (∀ k, τ k = -σ k)) : cls e = cls e' := by
  simp only [units, mem_insert, mem_singleton] at he he'
  have h0 := hf 0; have h1 := hf 1; have h2 := hf 2
  have h0' := hf' 0; have h1' := hf' 1; have h2' := hf' 2
  rcases hστ with h | h <;> rw [h 0] at h0' <;> rw [h 1] at h1' <;> rw [h 2] at h2' <;>
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases he' with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [form, cls] at h0 h1 h2 h0' h1' h2' ⊢ <;> nlinarith

lemma sgn_cases (M N i : ℕ) : g.sgn M N i = 1 ∨ g.sgn M N i = 0 ∨ g.sgn M N i = -1 := by
  unfold sgn; split_ifs <;> simp

/-- The sign patterns of two edges that are nonzero in every coordinate agree up to sign. -/
lemma sgn_pattern (M N : Fin 3 → ℕ) {i i' : ℕ}
    (hi : ∀ k, g.sgn (M k) (N k) i ≠ 0) (hi' : ∀ k, g.sgn (M k) (N k) i' ≠ 0) :
    (∀ k, g.sgn (M k) (N k) i' = g.sgn (M k) (N k) i)
      ∨ (∀ k, g.sgn (M k) (N k) i' = -g.sgn (M k) (N k) i) := by
  -- each nonzero sign means membership in exactly one of the two chains
  have one : ∀ k j, g.sgn (M k) (N k) j ≠ 0 →
      (j ∈ g.chain (M k) ∧ j ∉ g.chain (N k)) ∨ (j ∉ g.chain (M k) ∧ j ∈ g.chain (N k)) := by
    intro k j hj
    unfold sgn at hj
    by_cases a : j ∈ g.chain (M k) <;> by_cases b : j ∈ g.chain (N k) <;> simp_all
  have val : ∀ k j, g.sgn (M k) (N k) j =
      (if j ∈ g.chain (M k) then 1 else 0) - (if j ∈ g.chain (N k) then 1 else 0) := fun _ _ => rfl
  by_cases hc : i ∈ g.chain i' ∨ i' ∈ g.chain i
  · left
    intro k
    rcases one k i (hi k) with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases one k i' (hi' k) with ⟨c, d⟩ | ⟨c, d⟩
    · rw [val, val]; simp [a, b, c, d]
    · exfalso
      rcases hc with hc | hc
      · exact b (g.chain_subset d hc)
      · exact c (g.chain_subset a hc)
    · exfalso
      rcases hc with hc | hc
      · exact a (g.chain_subset c hc)
      · exact d (g.chain_subset b hc)
    · rw [val, val]; simp [a, b, c, d]
  · right
    intro k
    push Not at hc
    rcases one k i (hi k) with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases one k i' (hi' k) with ⟨c, d⟩ | ⟨c, d⟩
    · exact absurd (g.chain_total a c) (by tauto)
    · rw [val, val]; simp [a, b, c, d]
    · rw [val, val]; simp [a, b, c, d]
    · exact absurd (g.chain_total b d) (by tauto)

/-- Number of tree edges in direction class `d`. -/
def count (d : Fin 3) : ℕ := #{i ∈ Icc 1 g.s | cls (g.e i) = d}

lemma count_sum : g.count 0 + g.count 1 + g.count 2 = g.s := by
  have h := card_eq_sum_card_fiberwise (f := fun i => cls (g.e i)) (s := Icc 1 g.s)
    (t := univ) (fun _ _ => mem_univ _)
  simp only [Fin.sum_univ_three, Nat.card_Icc, add_tsub_cancel_right] at h
  simp only [count]
  omega

/-- The width estimate: `w₀ + w₁ + w₂ ≤ 3s + max(a, b, c)`. -/
theorem width_sum_le (M N : Fin 3 → ℕ) (hM : ∀ k, M k ≤ g.s) (hN : ∀ k, N k ≤ g.s) :
    ∑ k, (form k (g.pt (M k)) - form k (g.pt (N k)))
      ≤ 3 * g.s + max (g.count 0) (max (g.count 1) (g.count 2)) := by
  classical
  simp_rw [g.form_diff _ (hM _) (hN _)]
  rw [sum_comm]
  set σ : ℕ → Fin 3 → ℤ := fun i k => g.sgn (M k) (N k) i with hσ
  let full : ℕ → Prop := fun i => ∀ k, 0 < σ i k * form k (g.e i)
  have hle : ∀ i ∈ Icc 1 g.s,
      ∑ k, g.sgn (M k) (N k) i * form k (g.e i) ≤ 3 + if full i then 1 else 0 := by
    intro i hi
    simp only [mem_Icc] at hi
    exact edge_contrib _ (g.e_mem_units hi.1 hi.2) (σ i) (fun k => g.sgn_cases _ _ _)
  refine (sum_le_sum hle).trans ?_
  rw [sum_add_distrib, sum_const, Nat.card_Icc, add_tsub_cancel_right, sum_boole]
  simp only [nsmul_eq_mul]
  -- all full edges are parallel
  by_cases hex : ∃ i₀ ∈ Icc 1 g.s, full i₀
  · obtain ⟨i₀, hi₀, hf₀⟩ := hex
    have hsub : {i ∈ Icc 1 g.s | full i} ⊆ {i ∈ Icc 1 g.s | cls (g.e i) = cls (g.e i₀)} := by
      intro i hi
      simp only [mem_filter, mem_Icc] at hi hi₀ ⊢
      refine ⟨hi.1, ?_⟩
      have nz : ∀ j, full j → ∀ k, g.sgn (M k) (N k) j ≠ 0 := fun j hj k h0 => by
        have := hj k; simp only [hσ, h0, zero_mul, lt_self_iff_false] at this
      refine (cls_eq_of_full _ _ (g.e_mem_units hi₀.1 hi₀.2) (g.e_mem_units hi.1.1 hi.1.2)
        (σ i₀) (σ i) hf₀ hi.2 ?_).symm
      exact g.sgn_pattern M N (nz _ hf₀) (nz _ hi.2)
    have hc := card_le_card hsub
    have hm : #{i ∈ Icc 1 g.s | cls (g.e i) = cls (g.e i₀)}
        ≤ max (g.count 0) (max (g.count 1) (g.count 2)) := by
      have : #{i ∈ Icc 1 g.s | cls (g.e i) = cls (g.e i₀)} = g.count (cls (g.e i₀)) := rfl
      rw [this]
      generalize cls (g.e i₀) = d
      fin_cases d <;> simp
    have : (#{i ∈ Icc 1 g.s | full i} : ℤ) ≤ max (g.count 0) (max (g.count 1) (g.count 2)) := by
      exact_mod_cast hc.trans hm
    push_cast at this ⊢
    linarith
  · push Not at hex
    have : {i ∈ Icc 1 g.s | full i} = ∅ := filter_eq_empty_iff.mpr (fun i hi => hex i hi)
    rw [this, card_empty]
    push_cast
    have : (0 : ℤ) ≤ max (g.count 0 : ℤ) (max (g.count 1) (g.count 2)) := by positivity
    linarith

end Growth


/-!
# Connected polyhexes have growth orders

Starting from one cell, repeatedly add a cell adjacent to the cells chosen so far. Connectivity of
the induced graph guarantees such a cell exists until every cell is used.
-/



/-- A connected polyhex has a growth order rooted at any chosen cell. -/
theorem exists_growth_root {S : Finset Cell} (hS : IsPolyhex S) {x0 : Cell} (hx0 : x0 ∈ S) :
    ∃ g : Growth S, g.pt 0 = x0 := by
  classical
  have claim : ∀ k, k < S.card → ∃ T ⊆ S, T.card = k + 1 ∧ ∃ g : Growth T, g.pt 0 = x0 := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨{x0}, by simpa using hx0, by simp, ?_⟩
      refine ⟨
        { s := 0
          pt := fun _ => x0
          par := fun _ => 0
          par_lt := fun j h1 h2 => by omega
          step := fun j h1 h2 => by omega
          image_eq := by ext; simp
          injOn := fun i hi j hj _ => by simp at hi hj; omega }, rfl⟩
    | succ k ih =>
      intro hk
      obtain ⟨T, hTS, hTc, g, hg0⟩ := ih (by omega)
      obtain ⟨w, hwS, hwT⟩ : ∃ w ∈ S, w ∉ T := by
        by_contra h
        push Not at h
        have := card_le_card (show S ⊆ T from h)
        omega
      have hT0 : g.pt 0 ∈ T := g.pt_mem (Nat.zero_le _)
      obtain ⟨p⟩ := hS.2.preconnected ⟨g.pt 0, hTS hT0⟩ ⟨w, hwS⟩
      obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart {v | v.1 ∈ T} hT0 hwT
      simp only [Set.mem_ofPred_eq] at hd1 hd2
      have hadj : hexGraph.Adj d.fst.1 d.snd.1 := d.adj
      obtain ⟨i, hi', hipt⟩ := g.mem_iff.mp hd1
      set u := d.snd.1 with hu
      refine ⟨insert u T, insert_subset_iff.mpr ⟨d.snd.2, hTS⟩,
        by rw [card_insert_of_notMem hd2, hTc], ?_⟩
      refine ⟨
        { s := g.s + 1
          pt := fun j => if j = g.s + 1 then u else g.pt j
          par := fun j => if j = g.s + 1 then i else g.par j
          par_lt := fun j h1 h2 => by
            by_cases hj : j = g.s + 1
            · simp only [hj, ite_true]; omega
            · simp only [hj, ite_false]; exact g.par_lt j h1 (by omega)
          step := fun j h1 h2 => by
            by_cases hj : j = g.s + 1
            · simp only [hj, ite_true, show i ≠ g.s + 1 by omega, ite_false, hipt]
              exact hadj
            · have hp := g.par_lt j h1 (by omega)
              simp only [hj, ite_false, show g.par j ≠ g.s + 1 by omega]
              exact g.step j h1 (by omega)
          image_eq := by
            rw [range_add_one, image_insert, if_pos rfl]
            congr 1
            refine Eq.trans (image_congr fun j hj => ?_) g.image_eq
            simp at hj
            simp [show j ≠ g.s + 1 by omega]
          injOn := by
            intro a ha b hb hab
            simp only [coe_range, Set.mem_Iio] at ha hb
            by_cases haa : a = g.s + 1 <;> by_cases hbb : b = g.s + 1
            · rw [haa, hbb]
            · simp only [haa, hbb, ite_true, ite_false] at hab
              exfalso; apply hd2
              rw [hab]; exact g.pt_mem (by omega)
            · simp only [haa, hbb, ite_true, ite_false] at hab
              exfalso; apply hd2
              rw [← hab]; exact g.pt_mem (by omega)
            · simp only [haa, hbb, ite_false] at hab
              exact g.injOn (by simp; omega) (by simp; omega) hab }, ?_⟩
      simp [hg0]
  obtain ⟨T, hTS, hTc, hg⟩ := claim (S.card - 1) (by have := hS.1.card_pos; omega)
  have : T = S := eq_of_subset_of_card_le hTS (by have := hS.1.card_pos; omega)
  subst this
  exact hg

theorem exists_growth {S : Finset Cell} (hS : IsPolyhex S) : Nonempty (Growth S) := by
  obtain ⟨x0, hx0⟩ := hS.1
  obtain ⟨g, -⟩ := exists_growth_root hS hx0
  exact ⟨g⟩

end OMA.S_oeis_a399934_c2

namespace OMA.S_oeis_a399934_c2

open scoped Pointwise

/-!
# Area growth by slicing

The two geometric inequalities of the proof are both of the form a convex set grows by at most
so much area when it is stretched in one direction. We prove them by slicing along horizontal
lines (Fubini) in coordinates where the stretching direction is `(1, 0)`, and then transport them
to an arbitrary direction `v` by a linear map of determinant one.

* `volume_add_segment_le`: `area(K + [0, v]) ≤ area K + width_{det(v,·)} K`.
* `volume_convexHull_insert_le`: for `x ∈ K`,
  `area(conv(K ∪ {x + v})) ≤ area K + ½ width_{det(v,·)} K`.
-/


open MeasureTheory Set

/-- Horizontal sections of a convex set are intervals. -/
lemma section_ordConnected {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) (y : ℝ) :
    ((fun x : ℝ => (x, y)) ⁻¹' K).OrdConnected := by
  have hc : Convex ℝ ((fun x : ℝ => (x, y)) ⁻¹' K) := by
    intro a ha b hb θ φ hθ hφ hθφ
    simp only [mem_preimage] at ha hb ⊢
    have := hK ha hb hθ hφ hθφ
    convert this using 1
    ext
    · simp [smul_eq_mul]
    · simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
      rw [← add_mul, hθφ, one_mul]
  exact hc.ordConnected

/-- The slicing lemma: if every point of `E` lies to the right of a point of the convex set `K` on
the same horizontal line, at distance at most `h y`, then `E` has at most `∫ h` more area. -/
theorem volume_le_of_slices {K E : Set (ℝ × ℝ)} (hK : Convex ℝ K) (hKc : IsClosed K)
    (hE : MeasurableSet E) (h : ℝ → ℝ)
    (hyp : ∀ p ∈ E, ∃ q ∈ K, q.2 = p.2 ∧ q.1 ≤ p.1 ∧ p.1 ≤ q.1 + h p.2) :
    volume E ≤ volume K + ∫⁻ y, ENNReal.ofReal (h y) := by
  have hmeas : MeasurableSet (E \ K) := hE.diff hKc.measurableSet
  calc volume E ≤ volume (E ∩ K) + volume (E \ K) := by
        conv_lhs => rw [← inter_union_sdiff E K]
        exact measure_union_le _ _
    _ ≤ volume K + volume (E \ K) := by gcongr; exact inter_subset_right
    _ ≤ volume K + ∫⁻ y, ENNReal.ofReal (h y) := by
        gcongr
        rw [Measure.volume_eq_prod, Measure.prod_apply_symm hmeas]
        refine lintegral_mono fun y => ?_
        set T := (fun x : ℝ => (x, y)) ⁻¹' (E \ K) with hT
        -- every point of the section lies strictly to the right of the section of `K`
        have right : ∀ x ∈ T, ∃ x₀, (x₀, y) ∈ K ∧ x ≤ x₀ + h y ∧
            ∀ k, (k, y) ∈ K → k < x := by
          intro x hx
          simp only [hT, mem_preimage, mem_sdiff] at hx
          obtain ⟨q, hq, hq2, hq1, hqh⟩ := hyp _ hx.1
          simp only at hq2 hq1 hqh
          have hqK : (q.1, y) ∈ K := by rw [← hq2]; exact hq
          refine ⟨q.1, hqK, hqh, fun k hk => ?_⟩
          by_contra hkx
          push Not at hkx
          have := (section_ordConnected hK y).out hqK hk ⟨hq1, hkx⟩
          exact hx.2 this
        have key : ∀ x ∈ T, ∀ x' ∈ T, x' - x ≤ h y := by
          intro x hx x' hx'
          obtain ⟨x₀, -, -, hlt⟩ := right x hx
          obtain ⟨x₀', hK', hle', -⟩ := right x' hx'
          have := hlt x₀' hK'
          linarith
        calc volume T ≤ Metric.ediam T := Real.volume_le_diam T
          _ ≤ ENNReal.ofReal (h y) := by
            apply Metric.ediam_le
            intro x hx x' hx'
            rw [edist_dist, Real.dist_eq]
            apply ENNReal.ofReal_le_ofReal
            rw [abs_le]
            constructor <;> linarith [key x hx x' hx', key x' hx' x hx]

/-! ### Stretching along the horizontal axis -/

lemma mem_segment_zero_e1 {u : ℝ × ℝ} (hu : u ∈ segment ℝ 0 ((1 : ℝ), (0 : ℝ))) :
    0 ≤ u.1 ∧ u.1 ≤ 1 ∧ u.2 = 0 := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hu
  simp only [smul_zero, zero_add, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero]
  exact ⟨hb, by linarith, trivial⟩

theorem volume_add_segment_e1_le {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) (hKc : IsClosed K)
    (hE : MeasurableSet (K + segment ℝ 0 ((1 : ℝ), (0 : ℝ)))) {lo hi : ℝ}
    (hb : ∀ k ∈ K, lo ≤ k.2 ∧ k.2 ≤ hi) :
    volume (K + segment ℝ 0 ((1 : ℝ), (0 : ℝ))) ≤ volume K + ENNReal.ofReal (hi - lo) := by
  classical
  let h : ℝ → ℝ := fun y => if y ∈ Icc lo hi then 1 else 0
  refine (volume_le_of_slices hK hKc hE h ?_).trans ?_
  · rintro p ⟨k, hk, u, hu, rfl⟩
    obtain ⟨hu0, hu1, hu2⟩ := mem_segment_zero_e1 hu
    refine ⟨k, hk, by simp [hu2], by simp; linarith, ?_⟩
    have : (k + u).2 ∈ Icc lo hi := by simp [hu2]; exact hb k hk
    simp only [h, this, ite_true]
    simp; linarith
  · gcongr
    have : (fun y => ENNReal.ofReal (h y)) = (Icc lo hi).indicator 1 := by
      funext y
      by_cases hy : y ∈ Icc lo hi
      · simp only [h, if_pos hy, ENNReal.ofReal_one, Set.indicator_of_mem hy, Pi.one_apply]
      · simp only [h, if_neg hy, ENNReal.ofReal_zero, Set.indicator_of_notMem hy]
    rw [this, lintegral_indicator_one measurableSet_Icc, Real.volume_Icc]

/-- The tent function used for point insertion. -/
noncomputable def tent (lo hi : ℝ) (y : ℝ) : ℝ :=
  if 0 ≤ y ∧ y ≤ hi then 1 - y / hi else if lo ≤ y ∧ y < 0 then 1 - y / lo else 0

lemma lintegral_ofReal_Icc {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b) (hf : Continuous f)
    (hnn : ∀ y ∈ Icc a b, 0 ≤ f y) (hint : ∫ y in a..b, f y = (b - a) / 2) :
    ∫⁻ y in Icc a b, ENNReal.ofReal (f y) = ENNReal.ofReal ((b - a) / 2) := by
  rw [← ofReal_integral_eq_lintegral_ofReal hf.integrableOn_Icc
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy; exact hnn y hy),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab, hint]

lemma lintegral_tent_eq {lo hi : ℝ} (hlo : lo ≤ 0) (hhi : 0 ≤ hi) :
    ∫⁻ y, ENNReal.ofReal (tent lo hi y) = ENNReal.ofReal ((hi - lo) / 2) := by
  classical
  have hsplit : (fun y => ENNReal.ofReal (tent lo hi y))
      = fun y => (Icc 0 hi).indicator (fun y => ENNReal.ofReal (1 - y / hi)) y
        + (Ico lo 0).indicator (fun y => ENNReal.ofReal (1 - y / lo)) y := by
    funext y
    simp only [tent, indicator, mem_Icc, mem_Ico]
    by_cases h1 : 0 ≤ y ∧ y ≤ hi
    · have h2 : ¬ (lo ≤ y ∧ y < 0) := fun h => by linarith [h.2, h1.1]
      simp [h1, h2]
    · by_cases h2 : lo ≤ y ∧ y < 0 <;> simp [h1, h2]
  rw [hsplit, lintegral_add_left' ((Measurable.ennreal_ofReal (by fun_prop)).indicator
      measurableSet_Icc).aemeasurable,
    lintegral_indicator measurableSet_Icc, lintegral_indicator measurableSet_Ico]
  have I1 : ∫⁻ y in Icc 0 hi, ENNReal.ofReal (1 - y / hi) = ENNReal.ofReal (hi / 2) := by
    refine (lintegral_ofReal_Icc hhi (by fun_prop) ?_ ?_).trans (by simp)
    · intro y hy
      rcases hhi.eq_or_lt with h0 | h0
      · subst h0; simp
      · have : y / hi ≤ 1 := (div_le_one h0).mpr hy.2; linarith
    · rcases hhi.eq_or_lt with h0 | h0
      · subst h0; simp
      · simp only [intervalIntegral.integral_sub intervalIntegrable_const
          (intervalIntegral.intervalIntegrable_id.div_const _), intervalIntegral.integral_const,
          intervalIntegral.integral_div, integral_id]
        field_simp; ring
  have I2 : ∫⁻ y in Ico lo 0, ENNReal.ofReal (1 - y / lo) = ENNReal.ofReal (-lo / 2) := by
    rw [setLIntegral_congr (Ico_ae_eq_Icc (μ := volume))]
    refine (lintegral_ofReal_Icc hlo (by fun_prop) ?_ ?_).trans (by ring_nf)
    · intro y hy
      rcases hlo.eq_or_lt with h0 | h0
      · subst h0; simp
      · have : y / lo ≤ 1 := by rw [div_le_one_of_neg h0]; exact hy.1
        linarith
    · rcases hlo.eq_or_lt with h0 | h0
      · subst h0; simp
      · simp only [intervalIntegral.integral_sub intervalIntegrable_const
          (intervalIntegral.intervalIntegrable_id.div_const _), intervalIntegral.integral_const,
          intervalIntegral.integral_div, integral_id]
        field_simp [h0.ne]; ring
  rw [I1, I2, ← ENNReal.ofReal_add (by linarith) (by linarith)]
  congr 1
  ring

theorem volume_convexHull_insert_e1_le {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) (hKc : IsClosed K)
    (h0 : (0 : ℝ × ℝ) ∈ K) (hE : MeasurableSet (convexHull ℝ (insert ((1 : ℝ), (0 : ℝ)) K)))
    {lo hi : ℝ} (hb : ∀ k ∈ K, lo ≤ k.2 ∧ k.2 ≤ hi) :
    volume (convexHull ℝ (insert ((1 : ℝ), (0 : ℝ)) K))
      ≤ volume K + ENNReal.ofReal ((hi - lo) / 2) := by
  have hlo : lo ≤ 0 := by simpa using (hb 0 h0).1
  have hhi : 0 ≤ hi := by simpa using (hb 0 h0).2
  refine (volume_le_of_slices hK hKc hE (tent lo hi) ?_).trans ?_
  · intro p hp
    rw [convexHull_insert ⟨0, h0⟩, hK.convexHull_eq, mem_convexJoin] at hp
    obtain ⟨v, hv, k, hk, a, b, ha, hb', hab, rfl⟩ := hp
    simp only [mem_singleton_iff] at hv
    subst hv
    -- the point is `b • k` shifted right by `a`
    have hbk : b • k ∈ K := hK.smul_mem_of_zero_mem h0 hk ⟨hb', by linarith⟩
    have hy : (a • ((1 : ℝ), (0 : ℝ)) + b • k).2 = b * k.2 := by simp
    have hx : (a • ((1 : ℝ), (0 : ℝ)) + b • k).1 = b * k.1 + a := by simp; ring
    refine ⟨b • k, hbk, by rw [hy]; simp, by rw [hx]; simp [ha], ?_⟩
    obtain ⟨hlk, hkh⟩ := hb k hk
    rw [hx, hy, Prod.smul_fst, smul_eq_mul, add_le_add_iff_left]
    have ha' : a = 1 - b := by linarith
    unfold tent
    by_cases hpos : 0 ≤ b * k.2
    · have hle : b * k.2 ≤ b * hi := mul_le_mul_of_nonneg_left hkh hb'
      have hle' : b * k.2 ≤ hi := by nlinarith
      rw [if_pos ⟨hpos, hle'⟩]
      rcases hhi.eq_or_lt with h0' | h0'
      · subst h0'; simp only [div_zero, sub_zero]; linarith
      · have : b * k.2 / hi ≤ b := by rw [div_le_iff₀ h0']; linarith
        linarith
    · push Not at hpos
      have hge : b * lo ≤ b * k.2 := mul_le_mul_of_nonneg_left hlk hb'
      have hge' : lo ≤ b * k.2 := by nlinarith
      rw [if_neg (fun h => by linarith [h.1]), if_pos ⟨hge', hpos⟩]
      rcases hlo.eq_or_lt with h0' | h0'
      · subst h0'; linarith
      · have : b * k.2 / lo ≤ b := by rw [div_le_iff_of_neg h0']; linarith
        linarith
  · gcongr
    exact (lintegral_tent_eq hlo hhi).le


/-!
# Arbitrary directions

For `v ≠ 0` the linear map `align v : p ↦ (⟪v, p⟫ / |v|², det(v, p))` has determinant one, sends
`v` to `(1, 0)`, and turns the functional `det(v, ·)` into the second coordinate. This transports
the horizontal inequalities of `PolyhexHull.Slicing` to every direction.

All convex sets here are convex hulls of finite sets, which keeps compactness trivial.
-/



variable {v : ℝ × ℝ}

/-- A determinant-one linear map sending `v` to `(1, 0)`. -/
noncomputable def align (v : ℝ × ℝ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun p := ((v.1 * p.1 + v.2 * p.2) / (v.1 ^ 2 + v.2 ^ 2), v.1 * p.2 - v.2 * p.1)
  map_add' p q := by ext <;> simp <;> ring
  map_smul' c p := by ext <;> simp <;> ring

lemma norm_sq_pos (hv : v ≠ 0) : 0 < v.1 ^ 2 + v.2 ^ 2 := by
  rcases v with ⟨a, b⟩
  have : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h; push Not at h; exact hv (by simp [h.1, h.2])
  rcases this with h | h
  · have := sq_pos_of_ne_zero h; positivity
  · have := sq_pos_of_ne_zero h; positivity

lemma align_self (hv : v ≠ 0) : align v v = ((1 : ℝ), (0 : ℝ)) := by
  have := norm_sq_pos hv
  ext
  · simp only [align, LinearMap.coe_mk, AddHom.coe_mk]; field_simp
  · simp only [align, LinearMap.coe_mk, AddHom.coe_mk]; ring

@[simp] lemma align_snd (p : ℝ × ℝ) : (align v p).2 = det2 v p := by
  simp [align, det2]

lemma align_det (hv : v ≠ 0) : LinearMap.det (align v) = 1 := by
  have hpos := norm_sq_pos hv
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one,
    Module.Basis.coe_finTwoProd_repr, align, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  field_simp
  ring

lemma volume_image_align (hv : v ≠ 0) (s : Set (ℝ × ℝ)) : volume (align v '' s) = volume s := by
  rw [Measure.addHaar_image_linearMap, align_det hv]
  simp

lemma volume_image_affine (hv : v ≠ 0) (x : ℝ × ℝ) (s : Set (ℝ × ℝ)) :
    volume ((fun p => align v (p - x)) '' s) = volume s := by
  have : (fun p => align v (p - x)) '' s = align v '' ((fun p => p - x) '' s) := by
    rw [image_image]
  rw [this, volume_image_align hv]
  simp only [sub_eq_add_neg, image_add_right, neg_neg]
  exact measure_preimage_add_right _ _ _

lemma isCompact_convexHull_finite {F : Set (ℝ × ℝ)} (hF : F.Finite) :
    IsCompact (convexHull ℝ F) := hF.isCompact_convexHull ℝ

/-- Bounds on a linear functional pass to convex hulls. -/
lemma det_bounds_convexHull {F : Set (ℝ × ℝ)} {lo hi : ℝ}
    (hb : ∀ p ∈ F, lo ≤ det2 v p ∧ det2 v p ≤ hi) :
    ∀ p ∈ convexHull ℝ F, lo ≤ det2 v p ∧ det2 v p ≤ hi := by
  have hconv : Convex ℝ {p : ℝ × ℝ | lo ≤ det2 v p ∧ det2 v p ≤ hi} := by
    have : {p : ℝ × ℝ | lo ≤ det2 v p ∧ det2 v p ≤ hi}
        = {p | lo ≤ (align v p).2} ∩ {p | (align v p).2 ≤ hi} := by
      ext p; simp
    rw [this]
    exact (convex_halfSpace_ge ((LinearMap.snd ℝ ℝ ℝ).comp (align v)).isLinear lo).inter
      (convex_halfSpace_le ((LinearMap.snd ℝ ℝ ℝ).comp (align v)).isLinear hi)
  exact fun p hp => convexHull_min hb hconv hp

/-- `area(conv F + [0, v]) ≤ area(conv F) + (hi - lo)` when `det(v, ·) ∈ [lo, hi]` on `F`. -/
theorem volume_add_segment_le {F : Set (ℝ × ℝ)} (hF : F.Finite) (hv : v ≠ 0) {lo hi : ℝ}
    (hb : ∀ p ∈ F, lo ≤ det2 v p ∧ det2 v p ≤ hi) :
    volume (convexHull ℝ F + segment ℝ 0 v) ≤ volume (convexHull ℝ F) + ENNReal.ofReal (hi - lo) := by
  set K := convexHull ℝ F
  have hKc : IsCompact K := hF.isCompact_convexHull ℝ
  have hseg : IsCompact (segment ℝ (0 : ℝ × ℝ) v) := by
    rw [← convexHull_pair]; exact (toFinite _).isCompact_convexHull ℝ
  have himg : align v '' (K + segment ℝ 0 v) = align v '' K + segment ℝ 0 ((1 : ℝ), (0 : ℝ)) := by
    rw [image_add, ← align_self hv]
    congr 1
    have := image_segment ℝ (align v).toAffineMap 0 v
    simpa using this
  have hcont : Continuous (align v) := LinearMap.continuous_of_finiteDimensional _
  rw [← volume_image_align hv, himg, ← volume_image_align hv K]
  apply volume_add_segment_e1_le
  · exact (convex_convexHull ℝ F).linear_image (align v)
  · exact (hKc.image hcont).isClosed
  · rw [← himg]; exact ((hKc.add hseg).image hcont).isClosed.measurableSet
  · rintro _ ⟨k, hk, rfl⟩
    simpa using det_bounds_convexHull hb k hk

/-- `area(conv (F ∪ {x + v})) ≤ area(conv F) + (hi - lo)/2` for `x ∈ conv F`. -/
theorem volume_convexHull_insert_le {F : Set (ℝ × ℝ)} (hF : F.Finite) (hv : v ≠ 0) {x : ℝ × ℝ}
    (hx : x ∈ convexHull ℝ F) {lo hi : ℝ} (hb : ∀ p ∈ F, lo ≤ det2 v p ∧ det2 v p ≤ hi) :
    volume (convexHull ℝ (insert (x + v) F))
      ≤ volume (convexHull ℝ F) + ENNReal.ofReal ((hi - lo) / 2) := by
  set T : ℝ × ℝ → ℝ × ℝ := fun p => align v (p - x) with hT
  set TA : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ) :=
    (align v).toAffineMap.comp (AffineMap.id ℝ (ℝ × ℝ) - AffineMap.const ℝ (ℝ × ℝ) x)
  have hTA : ⇑TA = T := by
    funext p; simp [TA, hT]
  have hdet : ∀ p, (T p).2 = det2 v p - det2 v x := by
    intro p; simp [hT, det2]
  have hK : T '' convexHull ℝ F = convexHull ℝ (T '' F) := by
    rw [← hTA, AffineMap.image_convexHull]
  have hE : T '' convexHull ℝ (insert (x + v) F)
      = convexHull ℝ (insert ((1 : ℝ), (0 : ℝ)) (convexHull ℝ (T '' F))) := by
    rw [← hTA, AffineMap.image_convexHull, image_insert_eq, hTA]
    have h1 : T (x + v) = ((1 : ℝ), (0 : ℝ)) := by simp [hT, align_self hv]
    rw [h1, insert_eq, insert_eq, convexHull_convexHull_union_right, ← insert_eq]
  have hfin : (T '' F).Finite := hF.image T
  rw [← volume_image_affine hv x, ← volume_image_affine hv x (convexHull ℝ F)]
  change volume (T '' _) ≤ volume (T '' _) + _
  rw [hE, hK]
  have h0 : (0 : ℝ × ℝ) ∈ convexHull ℝ (T '' F) := by
    rw [← hK]; exact ⟨x, hx, by simp [hT]⟩
  have hb' : ∀ k ∈ convexHull ℝ (T '' F), lo - det2 v x ≤ k.2 ∧ k.2 ≤ hi - det2 v x := by
    intro k hk
    rw [← hK] at hk
    obtain ⟨p, hp, rfl⟩ := hk
    rw [hdet]
    have := det_bounds_convexHull hb p hp
    constructor <;> linarith [this.1, this.2]
  have := volume_convexHull_insert_e1_le (convex_convexHull ℝ _)
    ((hfin.isCompact_convexHull ℝ).isClosed) h0 ?_ hb'
  · convert this using 3
    ring
  · have hfin' : (insert ((1 : ℝ), (0 : ℝ)) (T '' F)).Finite := hfin.insert _
    simp only [insert_eq]
    rw [convexHull_convexHull_union_right, ← insert_eq]
    exact (hfin'.isCompact_convexHull ℝ).isClosed.measurableSet


/-!
# Area of the hull of the centres

Inserting the cells of a growth order one at a time, each insertion along a unit step `v` adds at
most half the width of the current hull in the direction `det(v, ·)`. That width is at most the
number of earlier tree edges not parallel to `v`. Summing gives
`area(conv centres) ≤ (ab + bc + ca) / 2`.
-/


open MeasureTheory Set Finset

namespace Growth

variable {S : Finset Cell} (g : Growth S)

/-- Integer determinant of two lattice vectors. -/
def idet (e c : Cell) : ℤ := e.1 * c.2 - e.2 * c.1

lemma idet_add (e c d : Cell) : idet e (c + d) = idet e c + idet e d := by
  simp [idet]; ring

lemma det2_toPlane (e c : Cell) : det2 (toPlane e) (toPlane c) = idet e c := by
  simp [det2, idet, toPlane]

lemma abs_idet_units {e e' : Cell} (he : e ∈ units) (he' : e' ∈ units) :
    |idet e e'| = if cls e' = cls e then 0 else 1 := by
  simp only [units, Finset.mem_insert, Finset.mem_singleton] at he he'
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases he' with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

lemma toPlane_ne_zero {e : Cell} (he : e ∈ units) : toPlane e ≠ 0 := by
  simp only [units, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [toPlane, Prod.ext_iff]

/-- Prefix count of edges in class `d` among edges `1..j`. -/
def pcount (j : ℕ) (d : Fin 3) : ℕ := #{i ∈ Icc 1 j | cls (g.e i) = d}

/-- Pairs of nonparallel edges among edges `1..j`. -/
def pairs (j : ℕ) : ℕ :=
  g.pcount j 0 * g.pcount j 1 + g.pcount j 1 * g.pcount j 2 + g.pcount j 2 * g.pcount j 0

/-- Number of edges among `1..j` not parallel to direction class `d`. -/
def nonpar (j : ℕ) (d : Fin 3) : ℕ := #{i ∈ Icc 1 j | cls (g.e i) ≠ d}

lemma pcount_succ (j : ℕ) (d : Fin 3) :
    g.pcount (j + 1) d = g.pcount j d + if cls (g.e (j + 1)) = d then 1 else 0 := by
  unfold pcount
  rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega), filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp)]
  · rfl

lemma pcount_sum (j : ℕ) : g.pcount j 0 + g.pcount j 1 + g.pcount j 2 = j := by
  have h := card_eq_sum_card_fiberwise (f := fun i => cls (g.e i)) (s := Icc 1 j)
    (t := univ) (fun _ _ => mem_univ _)
  simp only [Fin.sum_univ_three, Nat.card_Icc, add_tsub_cancel_right] at h
  simp only [pcount]
  omega

lemma nonpar_add (j : ℕ) (d : Fin 3) : g.nonpar j d + g.pcount j d = j := by
  unfold nonpar pcount
  rw [add_comm, card_filter_add_card_filter_not]
  simp

lemma pairs_succ (j : ℕ) :
    g.pairs (j + 1) = g.pairs j + g.nonpar j (cls (g.e (j + 1))) := by
  have hs := g.pcount_sum j
  have hn := g.nonpar_add j (cls (g.e (j + 1)))
  unfold pairs
  simp only [pcount_succ]
  generalize cls (g.e (j + 1)) = d at hn ⊢
  fin_cases d <;> simp at hn ⊢ <;> nlinarith [hn, hs]

/-- The planar point set of the first `j + 1` centres. -/
def pts (j : ℕ) : Set (ℝ × ℝ) := (fun i => toPlane (g.pt i)) '' {i | i ≤ j}

lemma pts_finite (j : ℕ) : (g.pts j).Finite :=
  (Set.finite_le_nat j).image _

lemma pts_succ (j : ℕ) : g.pts (j + 1) = insert (toPlane (g.pt (j + 1))) (g.pts j) := by
  ext p
  simp only [pts, mem_image, mem_ofPred_eq, mem_insert_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rcases Nat.lt_or_ge i (j + 1) with h | h
    · right; exact ⟨i, by omega, rfl⟩
    · left; rw [show i = j + 1 by omega]
  · rintro (rfl | ⟨i, hi, rfl⟩)
    · exact ⟨j + 1, le_rfl, rfl⟩
    · exact ⟨i, by omega, rfl⟩

/-- Range of `idet v` over the first centres grows by at most one per nonparallel edge. -/
lemma idet_range (v : Cell) (hv : v ∈ units) (t : ℕ) (ht : t ≤ g.s) :
    ∃ lo hi : ℤ, hi - lo ≤ #{i ∈ Icc 1 t | cls (g.e i) ≠ cls v} ∧
      ∀ i ≤ t, lo ≤ idet v (g.pt i) ∧ idet v (g.pt i) ≤ hi := by
  induction t with
  | zero =>
    refine ⟨idet v (g.pt 0), idet v (g.pt 0), by simp, fun i hi => ?_⟩
    rw [Nat.le_zero.mp hi]; exact ⟨le_rfl, le_rfl⟩
  | succ t ih =>
    obtain ⟨lo, hi, hw, hb⟩ := ih (by omega)
    have hp := g.par_lt (t + 1) (by omega) ht
    have hpt : g.pt (t + 1) = g.pt (g.par (t + 1)) + g.e (t + 1) := by simp [e]
    have hval : idet v (g.pt (t + 1)) = idet v (g.pt (g.par (t + 1))) + idet v (g.e (t + 1)) := by
      rw [hpt, idet_add]
    have habs := abs_idet_units hv (g.e_mem_units (i := t + 1) (by omega) ht)
    obtain ⟨hlo, hhi⟩ := hb (g.par (t + 1)) (by omega)
    have hcount : #{i ∈ Icc 1 (t + 1) | cls (g.e i) ≠ cls v}
        = #{i ∈ Icc 1 t | cls (g.e i) ≠ cls v} + if cls (g.e (t + 1)) = cls v then 0 else 1 := by
      rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega), filter_insert]
      by_cases h1 : cls (g.e (t + 1)) = cls v
      · simp [h1]
      · rw [if_pos h1, if_neg h1, card_insert_of_notMem (by simp)]
    refine ⟨min lo (idet v (g.pt (t + 1))), max hi (idet v (g.pt (t + 1))), ?_, fun i hi' => ?_⟩
    · rw [hcount]
      split_ifs at habs ⊢ with h
      · have : idet v (g.e (t + 1)) = 0 := abs_eq_zero.mp habs
        push_cast
        rw [hval, this, add_zero]
        have := min_le_left lo (idet v (g.pt (g.par (t + 1))))
        have := le_max_left hi (idet v (g.pt (g.par (t + 1))))
        rw [min_eq_left hlo, max_eq_left hhi]
        linarith
      · push_cast
        have h1 := abs_le.mp habs.le
        rcases le_total lo (idet v (g.pt (t + 1))) with hl | hl <;>
          rcases le_total hi (idet v (g.pt (t + 1))) with hh | hh
        all_goals
          simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, hl, hh]
          linarith
    · rcases Nat.lt_or_ge i (t + 1) with h | h
      · obtain ⟨a, b⟩ := hb i (by omega)
        exact ⟨(min_le_left _ _).trans a, b.trans (le_max_left _ _)⟩
      · rw [show i = t + 1 by omega]
        exact ⟨min_le_right _ _, le_max_right _ _⟩

/-- The area of the hull of the first `j + 1` centres is at most `pairs j / 2`. -/
theorem volume_hull_pts_le (j : ℕ) (hj : j ≤ g.s) :
    volume (convexHull ℝ (g.pts j)) ≤ ENNReal.ofReal ((g.pairs j : ℝ) / 2) := by
  induction j with
  | zero =>
    have : g.pts 0 = {toPlane (g.pt 0)} := by
      ext p; simp [pts]
    rw [this, convexHull_singleton, measure_singleton]
    exact bot_le
  | succ j ih =>
    have hv := g.e_mem_units (i := j + 1) (by omega) hj
    obtain ⟨lo, hi, hw, hb⟩ := g.idet_range (g.e (j + 1)) hv j (by omega)
    have hp := g.par_lt (j + 1) (by omega) hj
    have hx : toPlane (g.pt (g.par (j + 1))) ∈ convexHull ℝ (g.pts j) :=
      subset_convexHull ℝ _ ⟨_, by show g.par (j + 1) ≤ j; omega, rfl⟩
    have hstep := volume_convexHull_insert_le (g.pts_finite j) (toPlane_ne_zero hv) hx
      (lo := lo) (hi := hi) (by
        rintro _ ⟨i, hi', rfl⟩
        rw [det2_toPlane]
        exact_mod_cast hb i hi')
    have hpt : toPlane (g.pt (g.par (j + 1))) + toPlane (g.e (j + 1)) = toPlane (g.pt (j + 1)) := by
      rw [← toPlane_add]; simp [e]
    rw [hpt, ← g.pts_succ] at hstep
    refine hstep.trans ?_
    refine (add_le_add (ih (by omega)) le_rfl).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by
      have : (lo : ℝ) ≤ hi := by
        exact_mod_cast (hb 0 (by omega)).1.trans (hb 0 (by omega)).2
      linarith)]
    apply ENNReal.ofReal_le_ofReal
    rw [g.pairs_succ]
    have hw' : ((hi - lo : ℤ) : ℝ) ≤ (g.nonpar j (cls (g.e (j + 1))) : ℝ) := by
      exact_mod_cast hw
    push_cast at hw' ⊢
    linarith

end Growth

end OMA.S_oeis_a399934_c2

namespace OMA.S_oeis_a399934_c2

open MeasureTheory Set
open scoped Pointwise

/-!
# The hexagon as a zonotope

The central cell is `z + [0, g₁] + [0, g₂] + [0, g₃]` with `z = (-1/3, -1/3)`, `g₁ = (2/3, -1/3)`,
`g₂ = (1/3, 1/3)` and `g₃ = (-1/3, 2/3)`.
-/



noncomputable def z0 : ℝ × ℝ := (-1/3, -1/3)
noncomputable def g1 : ℝ × ℝ := (2/3, -1/3)
noncomputable def g2 : ℝ × ℝ := (1/3, 1/3)
noncomputable def g3 : ℝ × ℝ := (-1/3, 2/3)

lemma zero_mem_hexagon : (0 : ℝ × ℝ) ∈ hexagon := by
  have h1 : ((1/3 : ℝ), (1/3 : ℝ)) ∈ hexagon := subset_convexHull ℝ _ (by simp [hexVertices])
  have h2 : ((-1/3 : ℝ), (-1/3 : ℝ)) ∈ hexagon := subset_convexHull ℝ _ (by simp [hexVertices])
  have := (convex_convexHull ℝ hexVertices) h1 h2 (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
  have e : (0 : ℝ × ℝ) = (1/2 : ℝ) • ((1/3 : ℝ), (1/3 : ℝ)) + (1/2 : ℝ) • ((-1/3 : ℝ), (-1/3 : ℝ)) := by
    ext <;> norm_num
  rw [e]; exact this

lemma hexagon_eq_zonotope :
    hexagon = {z0} + segment ℝ 0 g1 + segment ℝ 0 g2 + segment ℝ 0 g3 := by
  apply Subset.antisymm
  · -- the zonotope is convex and contains the six vertices
    have hconv : Convex ℝ ({z0} + segment ℝ 0 g1 + segment ℝ 0 g2 + segment ℝ 0 g3) :=
      (((convex_singleton z0).add (convex_segment 0 g1)).add (convex_segment 0 g2)).add
        (convex_segment 0 g3)
    refine convexHull_min ?_ hconv
    have mem : ∀ a b c : Bool,
        z0 + (if a then g1 else 0) + (if b then g2 else 0) + (if c then g3 else 0)
          ∈ {z0} + segment ℝ 0 g1 + segment ℝ 0 g2 + segment ℝ 0 g3 := by
      intro a b c
      refine add_mem_add (add_mem_add (add_mem_add (mem_singleton _) ?_) ?_) ?_ <;>
        split_ifs <;> first | exact left_mem_segment ℝ _ _ | exact right_mem_segment ℝ _ _
    intro p hp
    simp only [hexVertices, mem_insert_iff, mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · convert mem true true true using 1; norm_num [z0, g1, g2, g3]
    · convert mem false true true using 1; norm_num [z0, g1, g2, g3]
    · convert mem false false true using 1; norm_num [z0, g1, g2, g3]
    · convert mem false false false using 1; norm_num [z0, g1, g2, g3]
    · convert mem true false false using 1; norm_num [z0, g1, g2, g3]
    · convert mem true true false using 1; norm_num [z0, g1, g2, g3]
  · -- the zonotope is the convex hull of eight points, all in the hexagon
    rw [← convexHull_pair (𝕜 := ℝ) 0 g1, ← convexHull_pair (𝕜 := ℝ) 0 g2,
      ← convexHull_pair (𝕜 := ℝ) 0 g3, ← convexHull_singleton (𝕜 := ℝ) z0,
      ← convexHull_add, ← convexHull_add, ← convexHull_add]
    refine convexHull_min ?_ (convex_convexHull ℝ _)
    rintro p ⟨q, ⟨r, ⟨t, ht, w1, hw1, rfl⟩, w2, hw2, rfl⟩, w3, hw3, rfl⟩
    simp only [mem_singleton_iff, mem_insert_iff] at ht hw1 hw2 hw3
    subst ht
    have V : ∀ x ∈ hexVertices, x ∈ hexagon := fun x hx => subset_convexHull ℝ _ hx
    rcases hw1 with rfl | rfl <;> rcases hw2 with rfl | rfl <;> rcases hw3 with rfl | rfl
    · convert V _ (by simp [hexVertices] : ((-1/3 : ℝ), (-1/3 : ℝ)) ∈ hexVertices) using 1
      simp [z0]
    · convert V _ (by simp [hexVertices] : ((-2/3 : ℝ), (1/3 : ℝ)) ∈ hexVertices) using 1
      simp [z0, g3]; norm_num
    · convert zero_mem_hexagon using 1; simp [z0, g2]; norm_num
    · convert V _ (by simp [hexVertices] : ((-1/3 : ℝ), (2/3 : ℝ)) ∈ hexVertices) using 1
      simp [z0, g2, g3]; norm_num
    · convert V _ (by simp [hexVertices] : ((1/3 : ℝ), (-2/3 : ℝ)) ∈ hexVertices) using 1
      simp [z0, g1]; norm_num
    · convert zero_mem_hexagon using 1; simp [z0, g1, g3]; norm_num
    · convert V _ (by simp [hexVertices] : ((2/3 : ℝ), (-1/3 : ℝ)) ∈ hexVertices) using 1
      simp [z0, g1, g2]; norm_num
    · convert V _ (by simp [hexVertices] : ((1/3 : ℝ), (1/3 : ℝ)) ∈ hexVertices) using 1
      norm_num [z0, g1, g2, g3]

lemma convex_hexagon : Convex ℝ hexagon := convex_convexHull ℝ _


end OMA.S_oeis_a399934_c2

namespace OMA.S_oeis_a399934_c2

open Finset

/-!
# Widths of a set of cells

`wd k S` is the width of the finite set of cells `S` with respect to the linear form `form k`,
that is the largest value of `form k` on `S` minus the smallest. `Wsum S` is the sum of the three
widths. These depend on `S` alone, and for any growth order they are computed from a choice of
extremal cells.
-/



/-- The largest value of `form k` on `S` (zero for the empty set). -/
def hiF (k : Fin 3) (S : Finset Cell) : ℤ := if h : S.Nonempty then S.sup' h (form k) else 0

/-- The smallest value of `form k` on `S` (zero for the empty set). -/
def loF (k : Fin 3) (S : Finset Cell) : ℤ := if h : S.Nonempty then S.inf' h (form k) else 0

/-- The width of `S` with respect to `form k`. -/
def wd (k : Fin 3) (S : Finset Cell) : ℤ := hiF k S - loF k S

/-- The sum of the three widths. -/
def Wsum (S : Finset Cell) : ℤ := ∑ k, wd k S

lemma hiF_eq {k : Fin 3} {S : Finset Cell} {c : Cell} (hc : c ∈ S)
    (h : ∀ d ∈ S, form k d ≤ form k c) : hiF k S = form k c := by
  have hne : S.Nonempty := ⟨c, hc⟩
  rw [hiF, dif_pos hne]
  exact le_antisymm (sup'_le _ _ h) (le_sup' _ hc)

lemma loF_eq {k : Fin 3} {S : Finset Cell} {c : Cell} (hc : c ∈ S)
    (h : ∀ d ∈ S, form k c ≤ form k d) : loF k S = form k c := by
  have hne : S.Nonempty := ⟨c, hc⟩
  rw [loF, dif_pos hne]
  exact le_antisymm (inf'_le _ hc) (le_inf' _ _ h)

lemma le_hiF {k : Fin 3} {S : Finset Cell} {c : Cell} (hc : c ∈ S) : form k c ≤ hiF k S := by
  rw [hiF, dif_pos ⟨c, hc⟩]; exact le_sup' _ hc

lemma loF_le {k : Fin 3} {S : Finset Cell} {c : Cell} (hc : c ∈ S) : loF k S ≤ form k c := by
  rw [loF, dif_pos ⟨c, hc⟩]; exact inf'_le _ hc

lemma wd_nonneg (k : Fin 3) (S : Finset Cell) : 0 ≤ wd k S := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
  · simp [wd, hiF, loF]
  · have := (loF_le (k := k) hc).trans (le_hiF hc); simp only [wd]; omega

lemma Wsum_nonneg (S : Finset Cell) : 0 ≤ Wsum S :=
  Finset.sum_nonneg fun k _ => wd_nonneg k S

namespace Growth

variable {S : Finset Cell} (g : Growth S)

/-- `M` and `N` pick, for each form, a cell of the growth where it is largest and smallest. -/
def IsExt (M N : Fin 3 → ℕ) : Prop :=
  ∀ k, M k ≤ g.s ∧ N k ≤ g.s ∧ form k (g.pt (M k)) = hiF k S ∧ form k (g.pt (N k)) = loF k S

lemma exists_ext' : ∃ M N : Fin 3 → ℕ, g.IsExt M N := by
  classical
  have hne : (range (g.s + 1)).Nonempty := ⟨0, by simp⟩
  choose M hMr hM using fun k : Fin 3 => exists_max_image _ (fun i => form k (g.pt i)) hne
  choose N hNr hN using fun k : Fin 3 => exists_min_image _ (fun i => form k (g.pt i)) hne
  refine ⟨M, N, fun k => ?_⟩
  have hMs : M k ≤ g.s := by have := hMr k; simp at this; omega
  have hNs : N k ≤ g.s := by have := hNr k; simp at this; omega
  refine ⟨hMs, hNs, ?_, ?_⟩
  · refine (hiF_eq (g.pt_mem hMs) fun d hd => ?_).symm
    obtain ⟨i, hi, rfl⟩ := g.mem_iff.mp hd
    exact hM k i (by simp; omega)
  · refine (loF_eq (g.pt_mem hNs) fun d hd => ?_).symm
    obtain ⟨i, hi, rfl⟩ := g.mem_iff.mp hd
    exact hN k i (by simp; omega)

lemma Wsum_eq {M N : Fin 3 → ℕ} (h : g.IsExt M N) :
    Wsum S = ∑ k, (form k (g.pt (M k)) - form k (g.pt (N k))) := by
  unfold Wsum wd
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [(h k).2.2.1, (h k).2.2.2]

lemma Wsum_le : Wsum S ≤ 3 * g.s + max (g.count 0) (max (g.count 1) (g.count 2)) := by
  obtain ⟨M, N, h⟩ := g.exists_ext'
  rw [g.Wsum_eq h]
  exact g.width_sum_le M N (fun k => (h k).1) (fun k => (h k).2.1)

end Growth

end OMA.S_oeis_a399934_c2

namespace OMA.S_oeis_a399934_c2

open MeasureTheory Set
open scoped Pointwise

/-!
# Kurz's hexagon conjecture

**Conjecture 2 of S. Kurz, *Convex hulls of polyominoes* (Beiträge Algebra Geom. 49 (2008)).**
The area of the convex hull of any edge-to-edge connected system of `n` regular hexagons of unit
area is at most `⌊n² + 14n/3 + 1⌋ / 6`.

We prove the slightly sharper bound `⌈n² + 14n/3⌉ / 6` and deduce Kurz's form.
-/



/-- The union of translates of the hexagon is the Minkowski sum of centres and hexagon. -/
lemma region_eq (S : Finset Cell) :
    region S = ((fun c => toPlane c) '' (S : Set Cell)) + hexagon := by
  ext p
  simp only [region, mem_iUnion, mem_add, mem_image, Finset.mem_coe, mem_vadd_set, vadd_eq_add]
  constructor
  · rintro ⟨c, hc, h, hh, rfl⟩; exact ⟨_, ⟨c, hc, rfl⟩, h, hh, rfl⟩
  · rintro ⟨_, ⟨c, hc, rfl⟩, h, hh, rfl⟩; exact ⟨c, hc, h, hh, rfl⟩

lemma convexHull_region (S : Finset Cell) :
    convexHull ℝ (region S) = convexHull ℝ ((fun c => toPlane c) '' (S : Set Cell)) + hexagon := by
  rw [region_eq, convexHull_add, convex_hexagon.convexHull_eq]

/-- Bounds on `det(v, ·)` for a set `F + {0, u}` with `det(v, u) ≤ 0`. -/
lemma det_bounds_add_pair {F : Set (ℝ × ℝ)} {v u : ℝ × ℝ} {lo hi : ℝ}
    (hb : ∀ p ∈ F, lo ≤ det2 v p ∧ det2 v p ≤ hi) (hu : det2 v u ≤ 0) :
    ∀ p ∈ F + {0, u}, lo + det2 v u ≤ det2 v p ∧ det2 v p ≤ hi := by
  rintro _ ⟨f, hf, w, hw, rfl⟩
  have hadd : det2 v (f + w) = det2 v f + det2 v w := by simp [det2]; ring
  obtain ⟨h1, h2⟩ := hb f hf
  simp only [mem_insert_iff, mem_singleton_iff] at hw
  rcases hw with rfl | rfl
  · have h0 : det2 v 0 = 0 := by simp [det2]
    rw [hadd, h0]; constructor <;> linarith
  · rw [hadd]; constructor <;> linarith

lemma convexHull_add_pair (F : Set (ℝ × ℝ)) (u : ℝ × ℝ) :
    convexHull ℝ F + segment ℝ 0 u = convexHull ℝ (F + {0, u}) := by
  rw [convexHull_add, convexHull_pair]

lemma volume_add_singleton (s : Set (ℝ × ℝ)) (b : ℝ × ℝ) : volume (s + {b}) = volume s := by
  rw [add_singleton, image_add_right]
  exact measure_preimage_add_right _ _ _

/-- The main estimate, in terms of any growth order and the actual sum of the three widths. -/
theorem volume_hull_le_widths {S : Finset Cell} (g : Growth S) :
    volume (convexHull ℝ (region S)) ≤ ENNReal.ofReal
      ((g.pairs g.s : ℝ) / 2 + 1 + (Wsum S : ℝ) / 3) := by
  classical
  obtain ⟨M, N, hext⟩ := g.exists_ext'
  set A : Fin 3 → ℝ := fun k => form k (g.pt (M k))
  set B : Fin 3 → ℝ := fun k => form k (g.pt (N k))
  set C : Set (ℝ × ℝ) := (fun c => toPlane c) '' (S : Set Cell)
  have hC : C = g.pts g.s := by
    ext p
    simp only [C, Growth.pts, mem_image, Finset.mem_coe, mem_ofPred_eq]
    constructor
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨i, hi, rfl⟩ := g.mem_iff.mp hc
      exact ⟨i, hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨g.pt i, g.pt_mem hi, rfl⟩
  have hCfin : C.Finite := (S.finite_toSet).image _
  have hform : ∀ k, ∀ c ∈ S, (B k : ℝ) ≤ form k c ∧ (form k c : ℝ) ≤ A k := by
    intro k c hc
    have hlo := loF_le (k := k) hc
    have hhi := le_hiF (k := k) hc
    rw [← (hext k).2.2.2] at hlo
    rw [← (hext k).2.2.1] at hhi
    simp only [A, B]
    exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  -- the three stages
  set F0 : Set (ℝ × ℝ) := C + {z0}
  set F1 : Set (ℝ × ℝ) := F0 + {0, g1}
  set F2 : Set (ℝ × ℝ) := F1 + {0, g2}
  have hF0 : F0.Finite := hCfin.add (finite_singleton _)
  have hF1 : F1.Finite := hF0.add (toFinite _)
  have hF2 : F2.Finite := hF1.add (toFinite _)
  have hb0 : ∀ p ∈ F0, B 0 / 3 - 1/3 ≤ det2 g1 p ∧ det2 g1 p ≤ A 0 / 3 - 1/3 := by
    rintro _ ⟨_, ⟨c, hc, rfl⟩, w, hw, rfl⟩
    rw [mem_singleton_iff] at hw; subst hw
    have := hform 0 c hc
    simp only [det2, g1, z0, toPlane, form, Prod.fst_add, Prod.snd_add] at this ⊢
    push_cast at this
    constructor <;> linarith
  have hb1' : ∀ p ∈ F0, -A 1 / 3 ≤ det2 g2 p ∧ det2 g2 p ≤ -B 1 / 3 := by
    rintro _ ⟨_, ⟨c, hc, rfl⟩, w, hw, rfl⟩
    rw [mem_singleton_iff] at hw; subst hw
    have := hform 1 c hc
    simp only [det2, g2, z0, toPlane, form, Prod.fst_add, Prod.snd_add] at this ⊢
    push_cast at this
    constructor <;> linarith
  have hb1 := det_bounds_add_pair (u := g1) hb1' (by simp [det2, g1, g2]; norm_num)
  have hb2' : ∀ p ∈ F0, -A 2 / 3 + 1/3 ≤ det2 g3 p ∧ det2 g3 p ≤ -B 2 / 3 + 1/3 := by
    rintro _ ⟨_, ⟨c, hc, rfl⟩, w, hw, rfl⟩
    rw [mem_singleton_iff] at hw; subst hw
    have := hform 2 c hc
    simp only [det2, g3, z0, toPlane, form, Prod.fst_add, Prod.snd_add] at this ⊢
    push_cast at this
    constructor <;> linarith
  have hb2 := det_bounds_add_pair (u := g2)
    (det_bounds_add_pair (u := g1) hb2' (by simp [det2, g1, g3]; norm_num))
    (by simp [det2, g2, g3]; norm_num)
  have hg1 : g1 ≠ 0 := by simp [g1]
  have hg2 : g2 ≠ 0 := by simp [g2]
  have hg3 : g3 ≠ 0 := by simp [g3]
  -- rewrite the hull as a sum of segments
  have hhull : convexHull ℝ (region S)
      = convexHull ℝ F2 + segment ℝ 0 g3 := by
    rw [convexHull_region, hexagon_eq_zonotope, ← convexHull_add_pair, ← convexHull_add_pair]
    simp only [F0]
    rw [convexHull_add, convexHull_singleton]
    simp only [add_assoc]
    rfl
  have s3 := volume_add_segment_le hF2 hg3 hb2
  have s2 := volume_add_segment_le hF1 hg2 hb1
  have s1 := volume_add_segment_le hF0 hg1 hb0
  have htrans : volume (convexHull ℝ F0) = volume (convexHull ℝ C) := by
    simp only [F0]
    rw [convexHull_add, convexHull_singleton, volume_add_singleton]
  have harea := g.volume_hull_pts_le g.s le_rfl
  rw [← hC] at harea
  have hWeq : A 0 - B 0 + (A 1 - B 1) + (A 2 - B 2) = (Wsum S : ℝ) := by
    rw [g.Wsum_eq hext]
    simp only [A, B, Fin.sum_univ_three]
    push_cast
    ring
  have hAB : ∀ k, B k ≤ A k := fun k => by
    have := hform k _ (g.pt_mem (Nat.zero_le g.s))
    exact this.1.trans this.2
  have d21 : det2 g2 g1 = -1/3 := by simp [det2, g1, g2]; norm_num
  have d31 : det2 g3 g1 = -1/3 := by simp [det2, g1, g3]; norm_num
  have d32 : det2 g3 g2 = -1/3 := by simp [det2, g2, g3]; norm_num
  have e1 : convexHull ℝ F1 = convexHull ℝ F0 + segment ℝ 0 g1 := (convexHull_add_pair F0 g1).symm
  have e2 : convexHull ℝ F2 = convexHull ℝ F1 + segment ℝ 0 g2 := (convexHull_add_pair F1 g2).symm
  rw [d21] at s2
  rw [d31, d32] at s3
  have hA0 := hAB 0
  have hA1 := hAB 1
  have hA2 := hAB 2
  have hp0 : (0 : ℝ) ≤ g.pairs g.s := Nat.cast_nonneg _
  rw [hhull]
  calc volume (convexHull ℝ F2 + segment ℝ 0 g3)
      ≤ volume (convexHull ℝ F2)
          + ENNReal.ofReal ((-B 2 / 3 + 1/3) - (-A 2 / 3 + 1/3 + -1/3 + -1/3)) := s3
    _ = volume (convexHull ℝ F1 + segment ℝ 0 g2)
          + ENNReal.ofReal ((-B 2 / 3 + 1/3) - (-A 2 / 3 + 1/3 + -1/3 + -1/3)) := by rw [e2]
    _ ≤ volume (convexHull ℝ F1) + ENNReal.ofReal ((-B 1 / 3) - (-A 1 / 3 + -1/3))
          + ENNReal.ofReal ((-B 2 / 3 + 1/3) - (-A 2 / 3 + 1/3 + -1/3 + -1/3)) := by
        gcongr
    _ = volume (convexHull ℝ F0 + segment ℝ 0 g1)
          + ENNReal.ofReal ((-B 1 / 3) - (-A 1 / 3 + -1/3))
          + ENNReal.ofReal ((-B 2 / 3 + 1/3) - (-A 2 / 3 + 1/3 + -1/3 + -1/3)) := by rw [e1]
    _ ≤ volume (convexHull ℝ F0) + ENNReal.ofReal ((A 0 / 3 - 1/3) - (B 0 / 3 - 1/3))
          + ENNReal.ofReal ((-B 1 / 3) - (-A 1 / 3 + -1/3))
          + ENNReal.ofReal ((-B 2 / 3 + 1/3) - (-A 2 / 3 + 1/3 + -1/3 + -1/3)) := by
        gcongr
    _ ≤ ENNReal.ofReal ((g.pairs g.s : ℝ) / 2) + ENNReal.ofReal ((A 0 / 3 - 1/3) - (B 0 / 3 - 1/3))
          + ENNReal.ofReal ((-B 1 / 3) - (-A 1 / 3 + -1/3))
          + ENNReal.ofReal ((-B 2 / 3 + 1/3) - (-A 2 / 3 + 1/3 + -1/3 + -1/3)) := by
        rw [htrans]; gcongr
    _ = ENNReal.ofReal ((g.pairs g.s : ℝ) / 2 + ((A 0 / 3 - 1/3) - (B 0 / 3 - 1/3))
          + ((-B 1 / 3) - (-A 1 / 3 + -1/3))
          + ((-B 2 / 3 + 1/3) - (-A 2 / 3 + 1/3 + -1/3 + -1/3))) := by
        rw [ENNReal.ofReal_add, ENNReal.ofReal_add, ENNReal.ofReal_add] <;>
          first | positivity | linarith
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        linarith

/-- The main estimate, in terms of any growth order. -/
theorem volume_hull_le_growth {S : Finset Cell} (g : Growth S) :
    volume (convexHull ℝ (region S)) ≤ ENNReal.ofReal
      ((g.pairs g.s : ℝ) / 2 + 1 + g.s + (max (g.count 0) (max (g.count 1) (g.count 2)) : ℕ) / 3) := by
  refine (volume_hull_le_widths g).trans (ENNReal.ofReal_le_ofReal ?_)
  have hW : ((Wsum S : ℤ) : ℝ)
      ≤ ((3 * g.s + (max (g.count 0) (max (g.count 1) (g.count 2)) : ℕ) : ℤ) : ℝ) := by
    exact_mod_cast g.Wsum_le
  push_cast at hW ⊢
  linarith

/-- **Kurz's Conjecture 2, sharp form.** For an edge-connected set of `n` hexagonal cells, the
convex hull of their union has area at most `⌈n² + 14n/3⌉ / 6`. -/
theorem kurz_conjecture_sharp (S : Finset Cell) (hS : IsPolyhex S) :
    volume (convexHull ℝ (region S))
      ≤ ENNReal.ofReal ((⌈(S.card : ℝ) ^ 2 + 14 / 3 * S.card⌉ : ℝ) / 6) := by
  obtain ⟨g⟩ := exists_growth hS
  refine (volume_hull_le_growth g).trans (ENNReal.ofReal_le_ofReal ?_)
  have hcard : S.card = g.count 0 + g.count 1 + g.count 2 + 1 := by
    rw [← g.card_eq, g.count_sum]
  have hs : g.s = g.count 0 + g.count 1 + g.count 2 := g.count_sum.symm
  have key := arith_ceil (g.count 0) (g.count 1) (g.count 2)
  have hp : g.pairs g.s = g.count 0 * g.count 1 + g.count 1 * g.count 2 + g.count 2 * g.count 0 :=
    rfl
  rw [hcard, hp, hs]
  push_cast at key ⊢
  linarith


/-!
# The cell has area one

The upper bound comes from the zonotope form and the segment inequality. For the lower bound the
hexagon contains three rhombi of area `1/3` each, which overlap only along segments.
-/



/-- A line `a x + b y = c` with `b ≠ 0` has measure zero. -/
lemma volume_line {a b c : ℝ} (hb : b ≠ 0) :
    volume {p : ℝ × ℝ | a * p.1 + b * p.2 = c} = 0 := by
  have hmeas : MeasurableSet {p : ℝ × ℝ | a * p.1 + b * p.2 = c} :=
    (isClosed_eq (by fun_prop) continuous_const).measurableSet
  rw [Measure.volume_eq_prod, Measure.prod_apply hmeas]
  have : ∀ x : ℝ, volume (Prod.mk x ⁻¹' {p : ℝ × ℝ | a * p.1 + b * p.2 = c}) = 0 := by
    intro x
    have : Prod.mk x ⁻¹' {p : ℝ × ℝ | a * p.1 + b * p.2 = c} = {(c - a * x) / b} := by
      ext y
      simp only [mem_preimage, mem_ofPred_eq, mem_singleton_iff]
      constructor
      · intro h; field_simp; linarith
      · intro h; rw [h]; field_simp; ring
    rw [this, measure_singleton]
  exact (lintegral_congr fun x => this x).trans lintegral_zero

/-- The parallelogram `b + [0,1] u + [0,1] w`. -/
def rhombus (b u w : ℝ × ℝ) : Set (ℝ × ℝ) :=
  (fun st : ℝ × ℝ => b + st.1 • u + st.2 • w) '' (Icc 0 1 ×ˢ Icc 0 1)

/-- The linear map `(s, t) ↦ s u + t w`. -/
noncomputable def spanMap (u w : ℝ × ℝ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
  (LinearMap.fst ℝ ℝ ℝ).smulRight u + (LinearMap.snd ℝ ℝ ℝ).smulRight w

lemma spanMap_det (u w : ℝ × ℝ) : LinearMap.det (spanMap u w) = u.1 * w.2 - u.2 * w.1 := by
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, spanMap, Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one, Module.Basis.coe_finTwoProd_repr]
  ring

lemma volume_rhombus (b u w : ℝ × ℝ) :
    volume (rhombus b u w) = ENNReal.ofReal |u.1 * w.2 - u.2 * w.1| := by
  have : rhombus b u w = (fun p => b + p) '' (spanMap u w '' (Icc 0 1 ×ˢ Icc 0 1)) := by
    rw [rhombus, image_image]
    congr 1
    funext st
    simp [spanMap, add_assoc]
  rw [this, image_add_left, measure_preimage_add, Measure.addHaar_image_linearMap, spanMap_det,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
  simp

lemma isCompact_rhombus (b u w : ℝ × ℝ) : IsCompact (rhombus b u w) :=
  (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)

/-- Coordinates with respect to `g₁, g₂` based at `z₀`: `α = x - y`, `β = x + 2y` for
`(x, y) = p - z₀`. -/
lemma rhombus12_coords {p : ℝ × ℝ} (hp : p ∈ rhombus z0 g1 g2) :
    0 ≤ (p.1 + 1/3) - (p.2 + 1/3) ∧ (p.1 + 1/3) + 2 * (p.2 + 1/3) ≤ 1 ∧
      (p.1 + 1/3) - (p.2 + 1/3) ≤ 1 ∧ 0 ≤ (p.1 + 1/3) + 2 * (p.2 + 1/3) := by
  obtain ⟨⟨s, t⟩, ⟨⟨hs0, hs1⟩, ⟨ht0, ht1⟩⟩, rfl⟩ := hp
  simp only [z0, g1, g2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma rhombus23_coords {p : ℝ × ℝ} (hp : p ∈ rhombus z0 g2 g3) :
    (p.1 + 1/3) - (p.2 + 1/3) ≤ 0 ∧ (p.1 + 1/3) - (p.2 + 1/3) + ((p.1 + 1/3) + 2 * (p.2 + 1/3)) ≤ 1 := by
  obtain ⟨⟨s, t⟩, ⟨⟨hs0, hs1⟩, ⟨ht0, ht1⟩⟩, rfl⟩ := hp
  simp only [z0, g2, g3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  constructor <;> linarith

lemma rhombus13_coords {p : ℝ × ℝ} (hp : p ∈ rhombus (z0 + g2) g1 g3) :
    1 ≤ (p.1 + 1/3) + 2 * (p.2 + 1/3) ∧
      1 ≤ (p.1 + 1/3) - (p.2 + 1/3) + ((p.1 + 1/3) + 2 * (p.2 + 1/3)) := by
  obtain ⟨⟨s, t⟩, ⟨⟨hs0, hs1⟩, ⟨ht0, ht1⟩⟩, rfl⟩ := hp
  simp only [z0, g1, g2, g3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  constructor <;> linarith

lemma rhombus_subset_hexagon {b u w : ℝ × ℝ}
    (h : ∀ s t : ℝ, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 → b + s • u + t • w ∈ hexagon) :
    rhombus b u w ⊆ hexagon := by
  rintro _ ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
  exact h s t hs ht

lemma smul_mem_segment {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (u : ℝ × ℝ) : s • u ∈ segment ℝ 0 u :=
  ⟨1 - s, s, by linarith [hs.2], hs.1, by ring, by simp⟩

theorem volume_hexagon : volume hexagon = 1 := by
  apply le_antisymm
  · -- upper bound through the zonotope form
    have hb0 : ∀ p ∈ ({z0} : Set (ℝ × ℝ)), -1/3 ≤ det2 g1 p ∧ det2 g1 p ≤ -1/3 := by
      rintro _ rfl; simp [det2, g1, z0]; norm_num
    have hb1' : ∀ p ∈ ({z0} : Set (ℝ × ℝ)), 0 ≤ det2 g2 p ∧ det2 g2 p ≤ 0 := by
      rintro _ rfl; simp [det2, g2, z0]
    have hb2' : ∀ p ∈ ({z0} : Set (ℝ × ℝ)), 1/3 ≤ det2 g3 p ∧ det2 g3 p ≤ 1/3 := by
      rintro _ rfl; simp [det2, g3, z0]; norm_num
    have hb1 := det_bounds_add_pair (u := g1) hb1' (by simp [det2, g1, g2]; norm_num)
    have hb2 := det_bounds_add_pair (u := g2)
      (det_bounds_add_pair (u := g1) hb2' (by simp [det2, g1, g3]; norm_num))
      (by simp [det2, g2, g3]; norm_num)
    have hF0 : ({z0} : Set (ℝ × ℝ)).Finite := finite_singleton _
    have hF1 : ({z0} + {0, g1} : Set (ℝ × ℝ)).Finite := hF0.add (toFinite _)
    have hF2 : ({z0} + {0, g1} + {0, g2} : Set (ℝ × ℝ)).Finite := hF1.add (toFinite _)
    have s1 := volume_add_segment_le hF0 (by simp [g1, Prod.ext_iff]) hb0
    have s2 := volume_add_segment_le hF1 (by simp [g2, Prod.ext_iff]) hb1
    have s3 := volume_add_segment_le hF2 (by simp [g3, Prod.ext_iff]) hb2
    rw [convexHull_add_pair] at s1 s2 s3
    rw [convexHull_singleton, measure_singleton, zero_add] at s1
    have d21 : det2 g2 g1 = -1/3 := by simp [det2, g1, g2]; norm_num
    have d31 : det2 g3 g1 = -1/3 := by simp [det2, g1, g3]; norm_num
    have d32 : det2 g3 g2 = -1/3 := by simp [det2, g2, g3]; norm_num
    rw [d21] at s2
    rw [d31, d32] at s3
    have hhex : hexagon = convexHull ℝ ({z0} + {0, g1} + {0, g2} + {0, g3}) := by
      rw [hexagon_eq_zonotope, convexHull_add, convexHull_add, convexHull_add, convexHull_singleton,
        convexHull_pair, convexHull_pair, convexHull_pair]
    rw [hhex]
    refine ((s3.trans (add_le_add s2 le_rfl)).trans
      (add_le_add (add_le_add s1 le_rfl) le_rfl)).trans_eq ?_
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  · have hz : ∀ s t u : ℝ, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 → u ∈ Icc (0 : ℝ) 1 →
        z0 + s • g1 + t • g2 + u • g3 ∈ hexagon := fun s t u hs ht hu => by
      rw [hexagon_eq_zonotope]
      exact add_mem_add (add_mem_add (add_mem_add (mem_singleton _) (smul_mem_segment hs _))
        (smul_mem_segment ht _)) (smul_mem_segment hu _)
    have h12 : rhombus z0 g1 g2 ⊆ hexagon := rhombus_subset_hexagon fun s t hs ht => by
      simpa using hz s t 0 hs ht ⟨le_rfl, zero_le_one⟩
    have h23 : rhombus z0 g2 g3 ⊆ hexagon := rhombus_subset_hexagon fun s t hs ht => by
      simpa using hz 0 s t ⟨le_rfl, zero_le_one⟩ hs ht
    have h13 : rhombus (z0 + g2) g1 g3 ⊆ hexagon := rhombus_subset_hexagon fun s t hs ht => by
      convert hz s 1 t hs ⟨zero_le_one, le_rfl⟩ ht using 1; simp; abel
    have n1 : volume (rhombus z0 g1 g2 ∩ rhombus z0 g2 g3) = 0 :=
      measure_mono_null (fun p hp => by
        have := rhombus12_coords hp.1; have := rhombus23_coords hp.2
        simp only [mem_ofPred_eq]; linarith) (volume_line (a := 1) (b := -1) (c := 0) (by norm_num))
    have n2 : volume (rhombus z0 g1 g2 ∩ rhombus (z0 + g2) g1 g3) = 0 :=
      measure_mono_null (fun p hp => by
        have := rhombus12_coords hp.1; have := rhombus13_coords hp.2
        simp only [mem_ofPred_eq]; linarith) (volume_line (a := 1) (b := 2) (c := 0) (by norm_num))
    have n3 : volume (rhombus z0 g2 g3 ∩ rhombus (z0 + g2) g1 g3) = 0 :=
      measure_mono_null (fun p hp => by
        have := rhombus23_coords hp.1; have := rhombus13_coords hp.2
        simp only [mem_ofPred_eq]; linarith) (volume_line (a := 2) (b := 1) (c := 0) (by norm_num))
    have hunion : volume (rhombus z0 g1 g2 ∪ rhombus z0 g2 g3 ∪ rhombus (z0 + g2) g1 g3) = 1 := by
      rw [measure_union₀ (isCompact_rhombus _ _ _).isClosed.measurableSet.nullMeasurableSet,
        measure_union₀ (isCompact_rhombus _ _ _).isClosed.measurableSet.nullMeasurableSet n1,
        volume_rhombus, volume_rhombus, volume_rhombus]
      · rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _),
          ← ENNReal.ofReal_add (by positivity) (abs_nonneg _)]
        simp [g1, g2, g3]; norm_num
      · exact measure_mono_null (by rw [union_inter_distrib_right]) (measure_union_null n2 n3)
    exact hunion ▸ measure_mono (union_subset (union_subset h12 h23) h13)




lemma sqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)

lemma κ_sq : κ ^ 2 = 2 / Real.sqrt 3 := by
  rw [κ, Real.sq_sqrt (by positivity [sqrt3_pos])]

lemma euclid_det : LinearMap.det euclid = 1 := by
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, euclid, Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one, Module.Basis.coe_finTwoProd_repr]
  have h3 : Real.sqrt 3 ≠ 0 := sqrt3_pos.ne'
  have := κ_sq
  field_simp
  rw [this]
  field_simp

/-- The Euclidean cell has area one. -/
theorem volume_euclid_hexagon : volume (euclid '' hexagon) = 1 := by
  rw [Measure.addHaar_image_linearMap, euclid_det, volume_hexagon]
  simp

lemma hull_euclid (S : Finset Cell) :
    volume (convexHull ℝ (euclid '' region S)) = volume (convexHull ℝ (region S)) := by
  rw [← LinearMap.image_convexHull, Measure.addHaar_image_linearMap, euclid_det]
  simp




/-! ## 下界所需的两个切片估计 -/

lemma compact_segment_zero (v : ℝ × ℝ) : IsCompact (segment ℝ 0 v) := by
  rw [← convexHull_pair]
  exact (toFinite _).isCompact_convexHull ℝ

/-- 每一条非空的水平截线，在最右端之外至少新增一段长度 1 的区间。 -/
lemma stretch_horizontal {K : Set (ℝ × ℝ)} (hc : Convex ℝ K) (hk : IsCompact K)
    {p q : ℝ × ℝ} (hp : p ∈ K) (hq : q ∈ K) :
    volume K + ENNReal.ofReal (q.2 - p.2) ≤
      volume (K + segment ℝ 0 ((1 : ℝ), (0 : ℝ))) := by
  let E := K + segment ℝ 0 ((1 : ℝ), (0 : ℝ))
  have he : IsCompact E := hk.add (compact_segment_zero _)
  have hsub : K ⊆ E := by
    intro k h
    simpa using add_mem_add h (left_mem_segment ℝ (0 : ℝ × ℝ) ((1 : ℝ), (0 : ℝ)))
  suffices hl : ENNReal.ofReal (q.2 - p.2) ≤ volume (E \ K) by
    calc
      _ ≤ volume K + volume (E \ K) := by gcongr
      _ ≤ volume E := by
        rw [add_comm, ← measure_union disjoint_sdiff_left hk.isClosed.measurableSet]
        exact measure_mono (union_subset sdiff_subset hsub)
  rw [← Real.volume_Icc, ← lintegral_indicator_one measurableSet_Icc,
    Measure.volume_eq_prod, Measure.prod_apply_symm
      (he.isClosed.measurableSet.diff hk.isClosed.measurableSet)]
  refine lintegral_mono fun y => ?_
  by_cases hy : y ∈ Icc p.2 q.2
  · rw [indicator_of_mem hy, Pi.one_apply]
    have hsnd : Convex ℝ (Prod.snd '' K) := hc.linear_image (LinearMap.snd ℝ ℝ ℝ)
    obtain ⟨u, hu, huy⟩ := hsnd.ordConnected.out
      (mem_image_of_mem Prod.snd hp) (mem_image_of_mem Prod.snd hq) hy
    have ht : IsCompact (K ∩ {z : ℝ × ℝ | z.2 = y}) :=
      hk.inter_right (isClosed_eq continuous_snd continuous_const)
    obtain ⟨z, hz, hzmax⟩ := ht.exists_isMaxOn ⟨u, hu, huy⟩ continuous_fst.continuousOn
    have hzy : z.2 = y := hz.2
    calc
      (1 : ENNReal) = volume (Ioc z.1 (z.1 + 1)) := by rw [Real.volume_Ioc]; simp
      _ ≤ _ := by
        apply measure_mono
        intro x hx
        change (x, y) ∈ E \ K
        refine ⟨⟨z, hz.1, (x - z.1, 0), ?_, ?_⟩, fun hm => ?_⟩
        · refine ⟨1 - (x - z.1), x - z.1, by linarith [hx.2], by linarith [hx.1],
            by ring, ?_⟩
          simp
        · ext <;> simp [hzy]
        · exact hx.1.not_ge (hzmax (show (x,y) ∈ K ∩ {w : ℝ × ℝ | w.2 = y} from ⟨hm, rfl⟩))
  · rw [indicator_of_notMem hy]
    exact bot_le

/-- 沿 v 拉伸，选取任意两点的横向距离作为新增面积的下界。 -/
lemma stretch_lower {K : Set (ℝ × ℝ)} (hc : Convex ℝ K) (hk : IsCompact K)
    {v p q : ℝ × ℝ} (hv : v ≠ 0) (hp : p ∈ K) (hq : q ∈ K) :
    volume K + ENNReal.ofReal (det2 v q - det2 v p) ≤ volume (K + segment ℝ 0 v) := by
  have himg : align v '' (K + segment ℝ 0 v) = align v '' K + segment ℝ 0 ((1 : ℝ), (0 : ℝ)) := by
    rw [image_add, ← align_self hv]
    congr 1
    simpa using image_segment ℝ (align v).toAffineMap 0 v
  have h := stretch_horizontal (hc.linear_image (align v))
    (hk.image (LinearMap.continuous_of_finiteDimensional _))
    (mem_image_of_mem _ hp) (mem_image_of_mem _ hq)
  rw [← himg, volume_image_align hv, volume_image_align hv, align_snd, align_snd] at h
  exact h

/-- 以水平单位线段为公共底边的上下两个三角形给出一个帐篷函数。 -/
lemma tent_lower {K : Set (ℝ × ℝ)} (hc : Convex ℝ K) (hm : MeasurableSet K)
    (h0 : (0 : ℝ × ℝ) ∈ K) (h1 : ((1 : ℝ), (0 : ℝ)) ∈ K)
    {p q : ℝ × ℝ} (hp : p ∈ K) (hq : q ∈ K) (hl : p.2 ≤ 0) (hh : 0 ≤ q.2) :
    ENNReal.ofReal ((q.2 - p.2) / 2) ≤ volume K := by
  rw [← lintegral_tent_eq hl hh, Measure.volume_eq_prod, Measure.prod_apply_symm hm]
  refine lintegral_mono fun y => ?_
  have slice (w : ℝ × ℝ) (hw : w ∈ K) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
      (he : t * w.2 = y) :
      ENNReal.ofReal (1 - t) ≤ volume ((fun x : ℝ => (x, y)) ⁻¹' K) := by
    have ha : (t * w.1, y) ∈ K := by
      convert hc hw h0 ht (sub_nonneg.mpr ht') (by ring) using 1
      ext <;> simp [he]
    have hb : (t * w.1 + (1 - t), y) ∈ K := by
      convert hc hw h1 ht (sub_nonneg.mpr ht') (by ring) using 1
      ext <;> simp [he]
    have hv := measure_mono (μ := volume) ((section_ordConnected hc y).out ha hb)
    rwa [Real.volume_Icc, add_sub_cancel_left] at hv
  unfold tent
  split_ifs with h h'
  · rcases hh.eq_or_lt with he | he
    · rw [← he, div_zero]
      exact slice q hq 0 le_rfl zero_le_one (by linarith [h.1, h.2])
    · exact slice q hq _ (div_nonneg h.1 hh) ((div_le_one he).mpr h.2)
        (div_mul_cancel₀ _ he.ne')
  · have hn : p.2 < 0 := h'.1.trans_lt h'.2
    exact slice p hp _ (div_nonneg_of_nonpos h'.2.le hl) ((div_le_one_of_neg hn).mpr h'.1)
      (div_mul_cancel₀ _ hn.ne)
  · rw [ENNReal.ofReal_zero]
    exact bot_le

/-- 四边形沿对角线 v 分割，允许退化。 -/
lemma diagonal_lower {K : Set (ℝ × ℝ)} (hc : Convex ℝ K) (hk : IsCompact K)
    {v p q : ℝ × ℝ} (h0 : (0 : ℝ × ℝ) ∈ K) (hv : v ∈ K) (hp : p ∈ K) (hq : q ∈ K)
    (hl : det2 v p ≤ 0) (hh : 0 ≤ det2 v q) :
    ENNReal.ofReal ((det2 v q - det2 v p) / 2) ≤ volume K := by
  by_cases h : v = 0
  · simp [h, det2]
  have hi : IsCompact (align v '' K) := hk.image (LinearMap.continuous_of_finiteDimensional _)
  have ho : (0 : ℝ × ℝ) ∈ align v '' K := ⟨0, h0, map_zero _⟩
  have he : ((1 : ℝ), (0 : ℝ)) ∈ align v '' K := ⟨v, hv, align_self h⟩
  rw [← volume_image_align h]
  exact tent_lower (hc.linear_image (align v)) hi.isClosed.measurableSet ho he
    (mem_image_of_mem _ hp) (mem_image_of_mem _ hq) hl hh

/-- 三段路径的四个端点已经足以获得所需面积。
三次拉伸依次使用方向 g₁、g₂、g₃，新添的宽度包括前面线段的贡献。 -/
lemma four_corners {K : Set (ℝ × ℝ)} (hc : Convex ℝ K) (hk : IsCompact K)
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ c)
    (hO : (0 : ℝ × ℝ) ∈ K) (hB : (0, a) ∈ K) (hC : (b, a) ∈ K)
    (hD : (b + c, a - c) ∈ K) :
    ENNReal.ofReal ((a*b + b*c + c*a)/2 + 1 + (a+b+c) + b/3) ≤ volume (K + hexagon) := by
  have harea : ENNReal.ofReal ((a*b + b*c + c*a)/2) ≤ volume K := by
    convert diagonal_lower hc hk hO hC hD hB (by simp only [det2]; nlinarith)
      (by simp [det2]; positivity) using 2
    simp only [det2]; ring
  let K₁ := K + segment ℝ 0 g1
  let K₂ := K₁ + segment ℝ 0 g2
  have hc₁ : Convex ℝ K₁ := hc.add (convex_segment _ _)
  have hc₂ : Convex ℝ K₂ := hc₁.add (convex_segment _ _)
  have hk₁ : IsCompact K₁ := hk.add (compact_segment_zero _)
  have hk₂ : IsCompact K₂ := hk₁.add (compact_segment_zero _)
  have h₁ : volume K + ENNReal.ofReal ((2*a+b)/3) ≤ volume K₁ := by
    convert stretch_lower hc hk (v := g1) (by simp [g1, Prod.ext_iff]) hO hC using 2
    simp [det2, g1]; ring
  have h₂ : volume K₁ + ENNReal.ofReal ((b+2*c+1)/3) ≤ volume K₂ := by
    convert stretch_lower hc₁ hk₁ (v := g2) (by simp [g2, Prod.ext_iff])
      (add_mem_add hD (right_mem_segment ℝ _ _))
      (add_mem_add hB (left_mem_segment ℝ _ _)) using 2
    simp [det2, g1, g2]; ring
  have h₃ : volume K₂ + ENNReal.ofReal ((a+2*b+c+2)/3) ≤ volume (K₂ + segment ℝ 0 g3) := by
    convert stretch_lower hc₂ hk₂ (v := g3) (by simp [g3, Prod.ext_iff])
      (add_mem_add (add_mem_add hD (right_mem_segment ℝ _ _)) (right_mem_segment ℝ _ _))
      (add_mem_add (add_mem_add hO (left_mem_segment ℝ _ _)) (left_mem_segment ℝ _ _)) using 2
    simp [det2, g1, g2, g3]; ring
  have hh : K + hexagon = (K₂ + segment ℝ 0 g3) + {z0} := by
    unfold K₂ K₁; rw [hexagon_eq_zonotope]; ac_rfl
  rw [hh, volume_add_singleton, show (a*b + b*c + c*a)/2 + 1 + (a+b+c) + b/3 =
      (a*b + b*c + c*a)/2 + (2*a+b)/3 + (b+2*c+1)/3 + (a+2*b+c+2)/3 by ring,
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity)]
  exact (add_le_add ((add_le_add ((add_le_add harea le_rfl).trans h₁) le_rfl).trans h₂)
    le_rfl).trans h₃

/-! ## 可达性 -/

/-- 依次沿 (0,1)、(1,0)、(1,-1) 走，前两段分别长 a 和 b。 -/
def runPt (a b i : ℕ) : Cell :=
  if i ≤ a then (0, i)
  else if i ≤ a + b then ((i : ℤ) - a, a)
  else ((i : ℤ) - a, 2 * (a : ℤ) + b - i)

lemma runPt_injective (a b : ℕ) : Function.Injective (runPt a b) := by
  intro i j h
  unfold runPt at h
  split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> omega

lemma runPt_step (a b i : ℕ) : hexGraph.Adj (runPt a b i) (runPt a b (i+1)) := by
  have h : runPt a b (i+1) - runPt a b i = (0, 1) ∨
      runPt a b (i+1) - runPt a b i = (1, 0) ∨
      runPt a b (i+1) - runPt a b i = (1, -1) := by
    unfold runPt
    split_ifs <;> simp only [Prod.ext_iff, Prod.fst_sub, Prod.snd_sub] <;> omega
  change runPt a b (i+1) - runPt a b i ∈ units
  rcases h with h | h | h <;> rw [h] <;> decide

/-- 每个格胞都能沿原路径回到起点，且路径不会重复经过格胞。 -/
lemma path_polyhex (a b s : ℕ) :
    IsPolyhex ((Finset.range (s+1)).image (runPt a b)) ∧
    ((Finset.range (s+1)).image (runPt a b)).card = s+1 := by
  refine ⟨?_, by rw [Finset.card_image_of_injOn (runPt_injective a b).injOn, Finset.card_range]⟩
  let S := (Finset.range (s+1)).image (runPt a b)
  have hm (i : ℕ) (hi : i ≤ s) : runPt a b i ∈ S :=
    Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩
  let v (i : ℕ) (hi : i ≤ s) : (S : Set Cell) := ⟨_, hm i hi⟩
  let G := hexGraph.induce (S : Set Cell)
  let o := v 0 (Nat.zero_le _)
  have hr : ∀ i (hi : i ≤ s), G.Reachable o (v i hi) := by
    intro i
    induction i with
    | zero => intro hi; exact SimpleGraph.Reachable.rfl
    | succ i ih =>
      intro hi
      have h : i ≤ s := by omega
      have hadj : G.Adj (v i h) (v (i+1) hi) := runPt_step a b i
      exact (ih h).trans hadj.reachable
  have hall (x : (S : Set Cell)) : G.Reachable o x := by
    obtain ⟨i, hi, he⟩ := Finset.mem_image.mp x.2
    have his : i ≤ s := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    rw [show x = v i his from Subtype.ext he.symm]
    exact hr i his
  let : Nonempty (S : Set Cell) := ⟨o⟩
  exact ⟨⟨_, hm 0 (Nat.zero_le _)⟩, ⟨fun x y => (hall x).symm.trans (hall y)⟩⟩

/-- 取三段长度为 a、b、c 的路径，代入四个端点。 -/
lemma path_lower (a b c : ℕ) :
    ∃ S : Finset Cell, IsPolyhex S ∧ S.card = a+b+c+1 ∧
      ENNReal.ofReal (((a : ℝ)*b + (b : ℝ)*c + (c : ℝ)*a)/2 +
        1 + ((a : ℝ)+b+c) + (b : ℝ)/3) ≤ volume (convexHull ℝ (region S)) := by
  let S := (Finset.range (a+b+c+1)).image (runPt a b)
  obtain ⟨hp, hn⟩ := path_polyhex a b (a+b+c)
  refine ⟨S, hp, hn, ?_⟩
  let F := toPlane '' (S : Set Cell)
  have hf : F.Finite := S.finite_toSet.image _
  have hm (i : ℕ) (hi : i ≤ a+b+c) : toPlane (runPt a b i) ∈ convexHull ℝ F :=
    subset_convexHull ℝ F ⟨_, Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩, rfl⟩
  have ho : runPt a b 0 = (0, 0) := by simp [runPt]
  have hB : runPt a b a = (0, (a : ℤ)) := by simp [runPt]
  have hC : runPt a b (a+b) = ((b : ℤ), (a : ℤ)) := by
    by_cases h : a+b ≤ a
    · have hz : b = 0 := by omega
      subst b
      simp [runPt]
    · simp [runPt, h]
  have hD : runPt a b (a+b+c) = ((b : ℤ)+c, (a : ℤ)-c) := by
    unfold runPt
    split_ifs <;> simp only [Prod.mk.injEq] <;> omega
  rw [convexHull_region]
  apply four_corners (convex_convexHull ℝ F) (hf.isCompact_convexHull ℝ)
    (a := a) (b := b) (c := c) (by positivity) (by positivity) (by positivity)
  · change ((0 : ℝ), (0 : ℝ)) ∈ convexHull ℝ F
    simpa [ho, toPlane] using hm 0 (Nat.zero_le _)
  · simpa [hB, toPlane] using hm a (by omega)
  · simpa [hC, toPlane] using hm (a+b) (by omega)
  · simpa [hD, toPlane] using hm (a+b+c) le_rfl

/-- 将 n−1 步尽量均分，中间一段最长。三种余数同时确定两个取整值。 -/
lemma balanced (n : ℕ) (hn : 1 ≤ n) :
    ∃ a b c : ℕ, a+b+c+1 = n ∧
      (⌊(n : ℝ)^2 + 14 / 3 * n + 1⌋ : ℝ) - (if 3 ∣ n then 1 else 0) =
        (⌈(n : ℝ)^2 + 14 / 3 * n⌉ : ℝ) ∧
      (⌈(n : ℝ)^2 + 14 / 3 * n⌉ : ℝ) / 6 =
        ((a : ℝ)*b + (b : ℝ)*c + (c : ℝ)*a)/2 + 1 + ((a : ℝ)+b+c) + (b : ℝ)/3 := by
  let L (a b c : ℕ) : ℤ :=
    3 * ((a : ℤ)*b + (b : ℤ)*c + (c : ℤ)*a) + 6 + 6*((a : ℤ)+b+c) + 2*b
  obtain ⟨a,b,c,hs,hceil,hfloor⟩ :
      ∃ a b c : ℕ, a+b+c+1 = n ∧
        ⌈(n : ℝ)^2 + 14 / 3 * n⌉ = L a b c ∧
        ⌊(n : ℝ)^2 + 14 / 3 * n + 1⌋ = L a b c + (if 3 ∣ n then 1 else 0) := by
    obtain ⟨k,hk⟩ : ∃ k : ℕ, n = 3*k+1 ∨ n = 3*k+2 ∨ n = 3*k+3 :=
      ⟨(n-1)/3, by omega⟩
    rcases hk with rfl | rfl | rfl
    · refine ⟨k,k,k, by omega, ?_⟩
      rw [if_neg (show ¬ 3 ∣ 3*k+1 by omega), Int.ceil_eq_iff, Int.floor_eq_iff]
      unfold L
      push_cast
      constructor <;> constructor <;> linarith
    · refine ⟨k,k+1,k, by omega, ?_⟩
      rw [if_neg (show ¬ 3 ∣ 3*k+2 by omega), Int.ceil_eq_iff, Int.floor_eq_iff]
      unfold L
      push_cast
      constructor <;> constructor <;> linarith
    · refine ⟨k+1,k+1,k, by omega, ?_⟩
      rw [if_pos (show 3 ∣ 3*k+3 by omega), Int.ceil_eq_iff, Int.floor_eq_iff]
      unfold L
      push_cast
      constructor <;> constructor <;> linarith
  refine ⟨a,b,c,hs, ?_, ?_⟩
  · rw [hfloor, hceil]
    split_ifs <;> push_cast <;> ring
  · rw [hceil]
    unfold L
    push_cast
    ring


end OMA.S_oeis_a399934_c2

open OMA.S_oeis_a399934_c2 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_oeis_a399934_c2.main := by
  refine ⟨volume_euclid_hexagon, ?_⟩
  intro n hn
  obtain ⟨a,b,c,hs,hround,harea⟩ := balanced n hn
  rw [hround]
  have upper (S : Finset Cell) (hS : IsPolyhex S) (hcard : S.card = n) :
      volume (convexHull ℝ (euclid '' region S)) ≤
        ENNReal.ofReal ((⌈(n : ℝ)^2 + 14 / 3 * n⌉ : ℝ) / 6) := by
    rw [hull_euclid, ← hcard]
    exact kurz_conjecture_sharp S hS
  constructor
  · obtain ⟨S,hS,hcard,hl⟩ := path_lower a b c
    have hN := hcard.trans hs
    refine ⟨S,hS,hN, le_antisymm (upper S hS hN) ?_⟩
    rw [hull_euclid, harea]
    exact hl
  · rintro _ ⟨S,hS,hcard,rfl⟩
    exact upper S hS hcard
