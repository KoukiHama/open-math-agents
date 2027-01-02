import OMAReductions.R_wp_kusner_conjecture_R1

/-!
# Kusner's conjecture for the Manhattan distance in dimension 3

An equilateral set in `ℝ^3` with the `L^1` distance has at most 6 points
(Bandelt, Chepoi, Laurent 1998).

The four forms `a+b+c`, `c-a-b`, `b-a-c`, `a-b-c` of a point `(a, b, c)` have sum zero, and the `L^1`
distance of two points is the largest absolute difference of these forms. Let `r` be the common
distance and let `w k` be the `k`-th form, minus its least value on the set, divided by `r`. Then
`w k` lies in `[0, 1]` and the sum of the four `w k` is a constant `C`. So every point has a set `T`
of exactly `⌊C⌋₊` coordinates with `0 < w k` on `T` and `w k < 1` outside `T`. Two points with the
same `T` have all differences of the forms below `r`, hence are equal. So there are at most
`choose 4 ⌊C⌋₊ ≤ 6` points.
-/

open OMA.S_wp_kusner_conjecture OMA.R_wp_kusner_conjecture_R1 in
theorem OMA.solution : OMA.R_wp_kusner_conjecture_R1.H1 := by
  rintro S ⟨r, hr⟩
  rcases le_or_gt r 0 with h0 | h0
  · exact (card_le_one_of_nonpos S r h0 hr).trans (by norm_num)
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  let g : (Fin 3 → ℝ) → Fin 4 → ℝ := fun x =>
    ![x 0 + x 1 + x 2, x 2 - x 0 - x 1, x 1 - x 0 - x 2, x 0 - x 1 - x 2]
  choose p hp hmin using fun k => S.exists_min_image (g · k) hne
  let w : (Fin 3 → ℝ) → Fin 4 → ℝ := fun x k => (g x k - g (p k) k) / r
  have hb : ∀ x ∈ S, ∀ k, 0 ≤ w x k ∧ w x k ≤ 1 := by
    intro x hx k
    refine ⟨div_nonneg (sub_nonneg.2 (hmin k x hx)) h0.le, (div_le_one h0).2 ?_⟩
    by_cases h : x = p k
    · simp [← h, h0.le]
    rw [← hr x hx _ (hp k) h]
    generalize p k = y
    obtain ⟨_, _⟩ := abs_le.1 (le_refl |x 0 - y 0|)
    obtain ⟨_, _⟩ := abs_le.1 (le_refl |x 1 - y 1|)
    obtain ⟨_, _⟩ := abs_le.1 (le_refl |x 2 - y 2|)
    simp only [l1dist, Fin.sum_univ_three]
    fin_cases k <;> simp [g] <;> linarith
  refine (Finset.card_le_card_of_forall_subsingleton
    (fun x (T : Finset (Fin 4)) => ∀ k, if k ∈ T then 0 < w x k else w x k < 1)
    (t := Finset.univ.powersetCard ⌊∑ k, w (p 0) k⌋₊) ?_ ?_).trans
    ((Finset.card_powersetCard _ _).trans_le (Nat.choose_le_middle _ _))
  · intro x hx
    have hs : ∑ k, w x k = ∑ k, w (p 0) k := by
      simp [w, g, Fin.sum_univ_four]
      ring
    have key : ∀ k, (if w x k = 1 then 1 else 0 : ℝ) ≤ w x k ∧
        w x k ≤ if 0 < w x k then 1 else 0 := by
      intro k
      have := hb x hx k
      split_ifs <;> constructor <;> linarith
    have h1 := Finset.sum_le_sum (s := .univ) fun k _ => (key k).1
    have h2 := Finset.sum_le_sum (s := .univ) fun k _ => (key k).2
    rw [Finset.sum_boole, hs] at h1 h2
    obtain ⟨T, h3, h4, h5⟩ := Finset.exists_subsuperset_card_eq (fun k => by simp +contextual)
      (Nat.le_floor h1) (Nat.floor_le_of_le h2)
    refine ⟨T, Finset.mem_powersetCard.2 ⟨T.subset_univ, h5⟩, fun k => ?_⟩
    split_ifs with m
    · simpa using h4 m
    · exact (hb x hx k).2.lt_of_ne fun e => m (h3 (by simpa))
  · intro T _ x hx y hy
    by_contra hxy
    have h : ∀ k, |g x k - g y k| < r := by
      intro k
      have : |w x k - w y k| < 1 := by
        have := hb x hx.1 k
        have := hb y hy.1 k
        have := hx.2 k
        have := hy.2 k
        rw [abs_sub_lt_iff]
        split_ifs at * <;> constructor <;> linarith
      simpa only [w, ← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos h0, div_lt_one h0]
        using this
    simp [Fin.forall_fin_succ, g, abs_lt] at h
    obtain ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, _, _⟩ := h
    have := hr x hx.1 y hy.1 hxy
    simp only [l1dist, Fin.sum_univ_three, abs_eq_max_neg, max_def] at this
    split_ifs at this <;> linarith
