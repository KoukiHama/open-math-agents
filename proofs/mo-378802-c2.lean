import OMAStatements.S_mo_378802_c2
import Mathlib

open OMA.S_mo_378802_c2

private theorem weight_bound (n : ℕ) (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    x * (1 - x) ≤ ((n : ℝ) + 1) * w n x := by
  induction n with
  | zero => simp [w]
  | succ n ih =>
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hw : 0 ≤ w n x := by
      by_contra! h
      have hneg := mul_neg_of_pos_of_neg (show 0 < (n : ℝ) + 1 by linarith) h
      have hpos := mul_nonneg hx (show 0 ≤ 1 - x by linarith)
      linarith
    rw [w, Nat.cast_succ]
    have hd : 0 < (n : ℝ) + 2 := by positivity
    rw [← mul_div_assoc, le_div_iff₀ hd]
    calc
      x * (1 - x) * ((n : ℝ) + 2) ≤
          (((n : ℝ) + 1) * w n x) * ((n : ℝ) + 2) :=
        mul_le_mul_of_nonneg_right ih hd.le
      _ ≤ ((n : ℝ) + 1 + 1) * (w n x * ((n : ℝ) + 2 - x)) := by
        have h := mul_nonneg (show 0 ≤ (n : ℝ) + 2 by positivity)
          (mul_nonneg hw (show 0 ≤ 1 - x by linarith))
        linarith only [h]

private theorem total_bound (a : ℕ → ℝ) (b : ℝ) (N : ℕ)
    (h : ∀ i < N, b ≤ a i) : (N : ℝ) * b ≤ total a N := by
  induction N with
  | zero => simp [total]
  | succ N ih =>
    rw [total, Nat.cast_succ, add_mul, one_mul]
    exact add_le_add (ih (fun i hi => h i (Nat.lt.step hi))) (h N (Nat.lt_succ_self N))

private theorem mesh_bound (n N : ℕ) (hN : 0 < N) :
    1 / (8 * ((n : ℝ) + 1)) ≤ mesh n N := by
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  have hd : 0 < 2 * (N : ℝ) := by positivity
  let a : ℕ → ℝ := fun i =>
    let x := (i : ℝ) / (2 * (N : ℝ))
    w n x + w n (x + 1/2)
  have hb : ∀ i < N, 1 / (4 * ((n : ℝ) + 1)) ≤ a i := by
    intro i hi
    have hir : (i : ℝ) ≤ (N : ℝ) := by exact_mod_cast hi.le
    let x : ℝ := (i : ℝ) / (2 * (N : ℝ))
    have hx : 0 ≤ x := div_nonneg (Nat.cast_nonneg _) hd.le
    have hx' : x ≤ 1/2 := by
      dsimp [x]
      rw [div_le_iff₀ hd]
      linarith
    have h₁ := weight_bound n x hx (by linarith)
    have h₂ := weight_bound n (x + 1/2) (by linarith) (by linarith)
    have hp := mul_nonneg hx (show 0 ≤ 1 - 2 * x by linarith)
    change 1 / (4 * ((n : ℝ) + 1)) ≤ w n x + w n (x + 1/2)
    rw [div_le_iff₀ (show 0 < 4 * ((n : ℝ) + 1) by positivity)]
    nlinarith only [h₁, h₂, hp]
  change 1 / (8 * ((n : ℝ) + 1)) ≤ total a N / (2 * (N : ℝ))
  rw [le_div_iff₀ hd]
  calc
    _ = (N : ℝ) * (1 / (4 * ((n : ℝ) + 1))) := by
      field_simp
      <;> ring
    _ ≤ _ := total_bound a _ N hb

private theorem total_shift (a : ℕ → ℝ) (N M : ℕ) :
    total a (N + M) = total a N + total (fun i => a (N + i)) M := by
  induction M with
  | zero => simp [total]
  | succ M ih => simp [Nat.add_succ, total, ih, add_assoc]

theorem OMA.solution : type_of% @OMA.S_mo_378802_c2.main := by
  intro G hG
  have hc : ∀ n : ℕ, 1 / (8 * ((n : ℝ) + 1)) ≤ column G n := by
    intro n
    by_contra! h
    obtain ⟨M, hM⟩ := hG n _ (sub_pos.mpr h)
    have ha := hM (M + 1) (Nat.le_succ M)
    have hb := mesh_bound n (M + 1) (Nat.succ_pos M)
    have ht := (abs_lt.mp ha).2
    linarith
  constructor
  · intro n
    have hd : 0 < 8 * ((n : ℝ) + 1) := by positivity
    simpa [mul_comm (column G n)] using (div_le_iff₀ hd).mp (hc n)
  · have hg : ∀ k : ℕ, ∃ N : ℕ, 0 < N ∧ (k : ℝ) ≤ 16 * total (column G) N := by
      intro k
      induction k with
      | zero =>
        refine ⟨1, by decide, ?_⟩
        have h := hc 0
        simp [total] at *
        linarith
      | succ k ih =>
        obtain ⟨N, hN, hk⟩ := ih
        have hr : 0 < (N : ℝ) := by exact_mod_cast hN
        let b : ℝ := 1 / (16 * (N : ℝ))
        have hb : ∀ i < N, b ≤ column G (N + i) := by
          intro i hi
          have hir : (i : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hi
          apply le_trans _ (hc (N + i))
          apply one_div_le_one_div_of_le (by positivity)
          push_cast
          linarith
        have hs := total_bound (fun i => column G (N + i)) b N hb
        have he : (N : ℝ) * b = 1 / 16 := by
          dsimp [b]
          field_simp
        rw [he] at hs
        refine ⟨N + N, Nat.add_pos_left hN N, ?_⟩
        rw [total_shift, Nat.cast_succ]
        linarith
    intro k
    obtain ⟨N, _, h⟩ := hg k
    exact ⟨N, h⟩
