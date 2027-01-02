import OMAStatements.S_mo_339089_c2
import Mathlib.Tactic.FieldSimp

open OMA.S_mo_339089_c2

private theorem interval_bound (x y a b : ℝ) (hx : 0 < x) (hxy : x < y) :
    a^2 / x - a^2 / y + 2 * b^2 / y ≤
      2 * a^2 / x + 4 * ((b - a)^2 / (y - x)) := by
  have hy : 0 < y := hx.trans hxy
  have hd : 0 < y - x := sub_pos.mpr hxy
  have hp : 0 < x * y * (y - x) := mul_pos (mul_pos hx hy) hd
  have h :
      0 ≤ (2 * a^2 / x + 4 * ((b - a)^2 / (y - x)) -
        (a^2 / x - a^2 / y + 2 * b^2 / y)) * (x * y * (y - x)) := by
    have he :
        (2 * a^2 / x + 4 * ((b - a)^2 / (y - x)) -
          (a^2 / x - a^2 / y + 2 * b^2 / y)) * (x * y * (y - x)) =
        (a * (y - x) - 2 * x * (b - a))^2 + 2 * x * (y - x) * (b - a)^2 := by
      field_simp [hx.ne', hy.ne', hd.ne'] <;> ring
    rw [he]
    exact add_nonneg (sq_nonneg _) (mul_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) hx.le) hd.le) (sq_nonneg _))
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left h hp)

theorem OMA.solution : type_of% @OMA.S_mo_339089_c2.main := by
  intro u
  have mesh : ∀ t : ℕ → ℝ, Grid t → ∀ n,
      mass u t n + 2 * (u (t n))^2 / t n ≤
        2 * (u 1)^2 + 4 * energy u t n := by
    intro t ht
    obtain ⟨h0, hs⟩ := ht
    have hpos : ∀ n, 0 < t n := by
      intro n
      induction n with
      | zero => rw [h0]; norm_num
      | succ n ih => exact ih.trans (hs n)
    intro n
    induction n with
    | zero => simp [mass, energy, h0]
    | succ n ih =>
      rw [mass, energy]
      have h := interval_bound (t n) (t (n+1)) (u (t n)) (u (t (n+1)))
        (hpos n) (hs n)
      linarith only [ih, h]
  refine ⟨mesh, ?_⟩
  intro E I hE hI
  by_contra hn
  have hgap : 0 < I - (2 * (u 1)^2 + 4 * E) := sub_pos.mpr (lt_of_not_ge hn)
  obtain ⟨t, n, ht, ha⟩ := hI _ hgap
  have hp : ∀ n, 0 < t n := by
    intro k
    induction k with
    | zero => rw [ht.1]; norm_num
    | succ k ih => exact ih.trans (ht.2 k)
  have hb := mesh t ht n
  have he := hE t ht n
  have hn' : 0 ≤ 2 * (u (t n))^2 / t n :=
    div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (hp n).le
  have ha' := (abs_lt.mp ha).1
  linarith only [hb, he, hn', ha']
