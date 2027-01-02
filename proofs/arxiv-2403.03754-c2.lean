import OMAStatements.S_arxiv_2403_03754_c2
import Mathlib

/-!
Proof of arxiv-2403.03754-c2. Source of the argument: Joe Boninger, https://arxiv.org/abs/2403.03754 (the random walk
description of the Green's matrix and the two-strand Burau matrix, Theorem 1.2); the explicit inverse, the closed formula
and the factorisation that gives the sign of the coefficients are worked out here.

Idea. The Green's matrix of the closed 2-braid is the one of the open chain of crossings (powers of the two-strand Burau
matrix, whose eigenvalues are `1` and `-T`) plus a rank-one correction for the closing arc. This gives `det(I - A)`, all
the entries in `R₁`, and after summing geometric series the closed formula. With `F_n = (T^n - T^{-n}) / (T - T⁻¹)` the
formula factors as `δ₁ = -∑_{s < t} F_{t+s+1} F_{t-s}`, and `F_n` is a polynomial in `z²` with nonnegative coefficients.
-/

namespace OMA.Burau2
open OMA.S_arxiv_2403_03754_c2

section
variable {F : Type*} [Field F]

/-- generic-field copy of the transition matrix -/
noncomputable def gTrans (T : F) {n : ℕ} (D : UprightDiagram n) :
    Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) F :=
  ∑ c : Fin n,
    (Matrix.single (D.overIn c).castSucc (D.overIn c).succ (T ^ ((D.sign c : ℤˣ) : ℤ))
      + Matrix.single (D.overIn c).castSucc (D.underIn c).succ (1 - T ^ ((D.sign c : ℤˣ) : ℤ))
      + Matrix.single (D.underIn c).castSucc (D.underIn c).succ 1)

lemma single_mul_apply' {m : ℕ} (i j : Fin m) (x : F) (M : Matrix (Fin m) (Fin m) F) (a b : Fin m) :
    (Matrix.single i j x * M) a b = if i = a then x * M j b else 0 := by
  by_cases h : i = a
  · subst h; simp
  · simp [h, Matrix.single_mul_apply_of_ne _ _ _ _ _ (Ne.symm h)]

lemma trans_mul (T : F) (t : ℕ) (h : ℕ → ℕ → F) (a b : Fin (2 * (2 * t + 1) + 1)) :
    (gTrans T (torusDiagram t) * Matrix.of (fun x y : Fin (2 * (2 * t + 1) + 1) => h x.val y.val)) a b =
      if a.val < 2 * t + 1 then
        (if a.val % 2 = 0 then T * h (a.val + 1) b.val + (1 - T) * h (2 * t + 1 + a.val + 1) b.val
          else h (a.val + 1) b.val)
      else if a.val < 2 * (2 * t + 1) then
        (if (a.val - (2 * t + 1)) % 2 = 0 then h (a.val + 1) b.val
          else T * h (a.val + 1) b.val + (1 - T) * h (a.val - (2 * t + 1) + 1) b.val)
      else 0 := by
  have key : ∀ c : Fin (2 * t + 1),
      (((Matrix.single ((torusDiagram t).overIn c).castSucc ((torusDiagram t).overIn c).succ
          (T ^ (((torusDiagram t).sign c : ℤˣ) : ℤ))
        + Matrix.single ((torusDiagram t).overIn c).castSucc ((torusDiagram t).underIn c).succ
          (1 - T ^ (((torusDiagram t).sign c : ℤˣ) : ℤ))
        + Matrix.single ((torusDiagram t).underIn c).castSucc ((torusDiagram t).underIn c).succ 1)
        * Matrix.of (fun x y : Fin (2 * (2 * t + 1) + 1) => h x.val y.val) :
          Matrix (Fin (2 * (2 * t + 1) + 1)) (Fin (2 * (2 * t + 1) + 1)) F)) a b =
      if c.val % 2 = 0 then
        (if c.val = a.val then T * h (c.val + 1) b.val + (1 - T) * h (2 * t + 1 + c.val + 1) b.val else 0)
          + (if 2 * t + 1 + c.val = a.val then h (2 * t + 1 + c.val + 1) b.val else 0)
      else
        (if 2 * t + 1 + c.val = a.val then
            T * h (2 * t + 1 + c.val + 1) b.val + (1 - T) * h (c.val + 1) b.val else 0)
          + (if c.val = a.val then h (c.val + 1) b.val else 0) := by
    intro c
    simp only [add_mul, Matrix.add_apply, single_mul_apply']
    by_cases hc : c.val % 2 = 0
    · simp only [torusDiagram, hc, if_true, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, Matrix.of_apply,
        Units.val_one, zpow_one, one_mul]
      split_ifs <;> simp
    · simp only [torusDiagram, hc, if_false, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, Matrix.of_apply,
        Units.val_one, zpow_one, one_mul]
      split_ifs <;> simp
  unfold gTrans
  rw [Matrix.sum_mul, Matrix.sum_apply]
  rw [Finset.sum_congr rfl (fun c _ => key c)]
  by_cases h1 : a.val < 2 * t + 1
  · rw [if_pos h1, Finset.sum_eq_single (⟨a.val, h1⟩ : Fin (2 * t + 1))]
    · have e : ¬ (2 * t + 1 + a.val = a.val) := by omega
      simp only [e, if_false, if_true, add_zero, zero_add]
    · intro c _ hc
      have e1 : ¬ (c.val = a.val) := fun e => hc (Fin.ext e)
      have e2 : ¬ (2 * t + 1 + c.val = a.val) := by omega
      simp [e1, e2]
    · simp
  · rw [if_neg h1]
    by_cases h2 : a.val < 2 * (2 * t + 1)
    · rw [if_pos h2, Finset.sum_eq_single (⟨a.val - (2 * t + 1), by omega⟩ : Fin (2 * t + 1))]
      · have e : ¬ (a.val - (2 * t + 1) = a.val) := by omega
        have e2 : 2 * t + 1 + (a.val - (2 * t + 1)) = a.val := by omega
        simp only [e, e2, if_false, if_true, add_zero, zero_add]
      · intro c _ hc
        have e1 : ¬ (c.val = a.val) := by have := c.2; omega
        have e2 : ¬ (2 * t + 1 + c.val = a.val) := fun e => hc (Fin.ext (by simp; omega))
        simp [e1, e2]
      · simp
    · rw [if_neg h2]
      apply Finset.sum_eq_zero
      intro c _
      have := c.2
      have e1 : ¬ (c.val = a.val) := by omega
      have e2 : ¬ (2 * t + 1 + c.val = a.val) := by omega
      simp [e1, e2]

/-- level of a strand -/
def lv (q k : ℕ) : ℕ := if k < q then k else k - q
/-- whether the strand is on the left at its level -/
def lft (q k : ℕ) : Prop := if k < q then k % 2 = 0 else (k - q) % 2 = 1
instance (q k : ℕ) : Decidable (lft q k) := by unfold lft; infer_instance

/-- two-strand Burau walk: from level `l` (side constant `c`) to level `m` (side constants `p`, `d`) -/
noncomputable def gg (T : F) (l : ℕ) (c : F) (m : ℕ) (p d : F) : F :=
  if l ≤ m then (p + (-T) ^ (m - l) * c * d) / (1 + T) else 0

lemma gg_over (T : F) (hD : 1 + T ≠ 0) (l m : ℕ) (p d : F) :
    gg T l T m p d = T * gg T (l + 1) (-1) m p d + (1 - T) * gg T (l + 1) T m p d
      + if l = m then (p + T * d) / (1 + T) else 0 := by
  unfold gg
  rcases lt_trichotomy l m with h | h | h
  · obtain ⟨k, rfl⟩ : ∃ k, m = l + 1 + k := ⟨m - (l + 1), by omega⟩
    have e1 : l + 1 + k - l = k + 1 := by omega
    have e2 : l + 1 + k - (l + 1) = k := by omega
    rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), if_neg (by omega), e1, e2, pow_succ]
    field_simp
    ring
  · subst h
    simp
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    simp

lemma gg_under (T : F) (hD : 1 + T ≠ 0) (l m : ℕ) (p d : F) :
    gg T l (-1) m p d = gg T (l + 1) T m p d + if l = m then (p - d) / (1 + T) else 0 := by
  unfold gg
  rcases lt_trichotomy l m with h | h | h
  · obtain ⟨k, rfl⟩ : ∃ k, m = l + 1 + k := ⟨m - (l + 1), by omega⟩
    have e1 : l + 1 + k - l = k + 1 := by omega
    have e2 : l + 1 + k - (l + 1) = k := by omega
    rw [if_pos (by omega), if_pos (by omega), if_neg (by omega), e1, e2, pow_succ]
    field_simp
    ring
  · subst h
    simp [sub_eq_add_neg]
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    simp

/-- the Green's function of the open chain (without the closing arc) -/
noncomputable def hh (T : F) (q a b : ℕ) : F :=
  gg T (lv q a) (if lft q a then T else -1) (lv q b) (if lft q b then 1 else T) (if lft q b then 1 else -1)

lemma lv_lo {q k : ℕ} (h : k < q) : lv q k = k := by simp [lv, h]
lemma lv_hi (q k : ℕ) : lv q (q + k) = k := by simp [lv]
lemma lft_lo {q k : ℕ} (h : k < q) : lft q k ↔ k % 2 = 0 := by simp [lft, h]
lemma lft_hi (q k : ℕ) : lft q (q + k) ↔ k % 2 = 1 := by simp [lft]

/-- diagonal level -/
lemma hh_diag (T : F) (hD : 1 + T ≠ 0) (t a b : ℕ) (hl : lv (2 * t + 1) a = lv (2 * t + 1) b)
    (ha : a < 2 * (2 * t + 1) + 1) (hb : b < 2 * (2 * t + 1) + 1) :
    hh T (2 * t + 1) a b = if a = b then 1 else 0 := by
  have hab : a = b ↔ (lft (2 * t + 1) a ↔ lft (2 * t + 1) b) := by
    constructor
    · rintro rfl; rfl
    · intro h
      unfold lft at h
      unfold lv at hl
      split_ifs at h hl <;> omega
  unfold hh gg
  rw [hl, if_pos le_rfl]
  by_cases h1 : lft (2 * t + 1) a <;> by_cases h2 : lft (2 * t + 1) b <;> simp [hab, h1, h2, hD] <;>
    first | (rw [div_eq_one_iff_eq hD]; ring) | skip

lemma row_eq (T : F) (hD : 1 + T ≠ 0) (t a b : ℕ)
    (ha : a < 2 * (2 * t + 1) + 1) (hb : b < 2 * (2 * t + 1) + 1) :
    hh T (2 * t + 1) a b -
      (if a < 2 * t + 1 then
        (if a % 2 = 0 then T * hh T (2 * t + 1) (a + 1) b + (1 - T) * hh T (2 * t + 1) (2 * t + 1 + a + 1) b
          else hh T (2 * t + 1) (a + 1) b)
      else if a < 2 * (2 * t + 1) then
        (if (a - (2 * t + 1)) % 2 = 0 then hh T (2 * t + 1) (a + 1) b
          else T * hh T (2 * t + 1) (a + 1) b + (1 - T) * hh T (2 * t + 1) (a - (2 * t + 1) + 1) b)
      else 0) = (if a = b then 1 else 0) - if a = 2 * t then T * hh T (2 * t + 1) (2 * t + 1) b else 0 := by
  have hdiag := hh_diag T hD t a b
  set q := 2 * t + 1 with hq
  set P : F := if lft q b then 1 else T with hP
  set d : F := if lft q b then 1 else -1 with hd
  have hbl : lv q b ≤ q := by unfold lv; split_ifs <;> omega
  -- the delta term
  have hdel : ∀ c : F, (c = if lft q a then T else -1) →
      (if lv q a = lv q b then (P + c * d) / (1 + T) else 0) = if a = b then 1 else 0 := by
    intro c hc
    by_cases hl : lv q a = lv q b
    · rw [if_pos hl, ← hdiag hl ha hb]
      unfold hh gg
      rw [hl, if_pos le_rfl, hc]
      simp [hP, hd]
    · rw [if_neg hl, if_neg]
      rintro rfl; exact hl rfl
  by_cases h1 : a < q
  · rw [if_pos h1]
    by_cases h2 : a % 2 = 0
    · rw [if_pos h2]
      have hLa : lft q a := (lft_lo h1).2 h2
      have e0 : hh T q a b = gg T a T (lv q b) P d := by
        unfold hh; rw [lv_lo h1, if_pos hLa]
      have e2 : hh T q (q + a + 1) b = gg T (a + 1) T (lv q b) P d := by
        unfold hh; rw [add_assoc, lv_hi, if_pos ((lft_hi q _).2 (by omega))]
      have hde := hdel T (by rw [if_pos hLa])
      rw [lv_lo h1] at hde
      by_cases h3 : a = 2 * t
      · rw [if_pos h3]
        have h3' : a + 1 = q := by omega
        have hv : gg T (a + 1) (-1) (lv q b) P d = 0 := by
          unfold gg
          split_ifs with h4
          · have h5 : b = q + q := by unfold lv at h4; split_ifs at h4 <;> omega
            have h6 : lft q b := by rw [h5, lft_hi]; omega
            have h7 : lv q b = a + 1 := by rw [h5, lv_hi]; omega
            rw [h7]; simp [hP, hd, h6]
          · rfl
        rw [e0, e2, gg_over T hD, hde, hv, h3']
        ring
      · rw [if_neg h3]
        have e1 : hh T q (a + 1) b = gg T (a + 1) (-1) (lv q b) P d := by
          unfold hh; rw [lv_lo (by omega), if_neg (by rw [lft_lo (by omega)]; omega)]
        rw [e0, e1, e2, gg_over T hD, hde]
        ring
    · rw [if_neg h2, if_neg (by omega : ¬ a = 2 * t)]
      have hLa : ¬ lft q a := by rw [lft_lo h1]; exact h2
      have e0 : hh T q a b = gg T a (-1) (lv q b) P d := by
        unfold hh; rw [lv_lo h1, if_neg hLa]
      have e1 : hh T q (a + 1) b = gg T (a + 1) T (lv q b) P d := by
        unfold hh; rw [lv_lo (by omega), if_pos (by rw [lft_lo (by omega)]; omega)]
      have hde := hdel (-1) (by rw [if_neg hLa])
      rw [lv_lo h1] at hde
      rw [e0, e1, gg_under T hD, ← hde]
      ring
  · rw [if_neg h1]
    obtain ⟨k, rfl⟩ : ∃ k, a = q + k := ⟨a - q, by omega⟩
    have ek : q + k - q = k := by omega
    rw [ek, if_neg (by omega : ¬ q + k = 2 * t)]
    by_cases h4 : q + k < 2 * q
    · rw [if_pos h4]
      by_cases h2 : k % 2 = 0
      · rw [if_pos h2]
        have hLa : ¬ lft q (q + k) := by rw [lft_hi]; omega
        have e0 : hh T q (q + k) b = gg T k (-1) (lv q b) P d := by
          unfold hh; rw [lv_hi, if_neg hLa]
        have e1 : hh T q (q + k + 1) b = gg T (k + 1) T (lv q b) P d := by
          unfold hh; rw [add_assoc, lv_hi, if_pos (by rw [lft_hi]; omega)]
        have hde := hdel (-1) (by rw [if_neg hLa])
        rw [lv_hi] at hde
        rw [e0, e1, gg_under T hD, ← hde]
        ring
      · rw [if_neg h2]
        have hLa : lft q (q + k) := by rw [lft_hi]; omega
        have e0 : hh T q (q + k) b = gg T k T (lv q b) P d := by
          unfold hh; rw [lv_hi, if_pos hLa]
        have e1 : hh T q (q + k + 1) b = gg T (k + 1) (-1) (lv q b) P d := by
          unfold hh; rw [add_assoc, lv_hi, if_neg (by rw [lft_hi]; omega)]
        have e2 : hh T q (k + 1) b = gg T (k + 1) T (lv q b) P d := by
          unfold hh; rw [lv_lo (by omega), if_pos (by rw [lft_lo (by omega)]; omega)]
        have hde := hdel T (by rw [if_pos hLa])
        rw [lv_hi] at hde
        rw [e0, e1, e2, gg_over T hD, hde]
        ring
    · rw [if_neg h4]
      have hk : k = q := by omega
      subst hk
      have hLa : lft q (q + q) := by rw [lft_hi]; omega
      have hde := hdel T (by rw [if_pos hLa])
      rw [lv_hi] at hde
      rw [← hde]
      unfold hh gg
      rw [lv_hi, if_pos hLa]
      by_cases h5 : q = lv q b
      · rw [if_pos h5, if_pos h5.le, ← h5]; try simp [hP, hd]
      · rw [if_neg h5, if_neg (by omega)]; try simp

/-- the full Green's function -/
noncomputable def GG (T : F) (t a b : ℕ) : F :=
  hh T (2 * t + 1) a b + ((1 + T) / (1 - (-T) ^ (2 * t + 1))) * T * hh T (2 * t + 1) a (2 * t)
    * hh T (2 * t + 1) (2 * t + 1) b

lemma hh_ret (T : F) (hD : 1 + T ≠ 0) (t : ℕ) :
    1 - T * hh T (2 * t + 1) (2 * t + 1) (2 * t) = (1 - (-T) ^ (2 * t + 1)) / (1 + T) := by
  have h1 : lv (2 * t + 1) (2 * t + 1) = 0 := by simp [lv]
  have h2 : ¬ lft (2 * t + 1) (2 * t + 1) := by simp [lft]
  have h3 : lv (2 * t + 1) (2 * t) = 2 * t := by simp [lv]
  have h4 : lft (2 * t + 1) (2 * t) := by simp [lft]
  unfold hh gg
  rw [h1, if_neg h2, h3, if_pos h4, if_pos h4, if_pos (Nat.zero_le _), pow_succ]
  simp only [Nat.sub_zero]
  field_simp
  ring

/-- the rank-one defect -/
noncomputable def EE (T : F) (t : ℕ) (w : F) : Matrix (Fin (2 * (2 * t + 1) + 1)) (Fin (2 * (2 * t + 1) + 1)) F :=
  Matrix.of fun a b => if a.val = 2 * t then w * hh T (2 * t + 1) (2 * t + 1) b.val else 0

lemma mul_hh (T : F) (hD : 1 + T ≠ 0) (t : ℕ) :
    (1 - gTrans T (torusDiagram t)) * Matrix.of (fun a b : Fin (2 * (2 * t + 1) + 1) => hh T (2 * t + 1) a.val b.val) = 1 - EE T t T := by
  ext a b
  rw [sub_mul, one_mul, Matrix.sub_apply, trans_mul, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply,
    row_eq T hD t a.val b.val a.2 b.2]
  simp [EE, Fin.ext_iff]

lemma EE_mul (T : F) (t : ℕ) (w w' : F) :
    EE T t w * EE T t w' = EE T t (w * w' * hh T (2 * t + 1) (2 * t + 1) (2 * t)) := by
  ext a b
  rw [Matrix.mul_apply, Finset.sum_eq_single (⟨2 * t, by omega⟩ : Fin (2 * (2 * t + 1) + 1))]
  · simp only [EE, Matrix.of_apply]
    split_ifs
    · first | (simp; ring) | ring
    · first | (simp; done) | ring
  · intro c _ hc
    have : ¬ c.val = 2 * t := fun e => hc (Fin.ext e)
    simp [EE, this]
  · simp

lemma GG_eq (T : F) (t : ℕ) :
    Matrix.of (fun a b : Fin (2 * (2 * t + 1) + 1) => GG T t a.val b.val) =
      Matrix.of (fun a b : Fin (2 * (2 * t + 1) + 1) => hh T (2 * t + 1) a.val b.val)
        * (1 + EE T t ((1 + T) / (1 - (-T) ^ (2 * t + 1)) * T)) := by
  ext a b
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_apply, Matrix.mul_apply,
    Finset.sum_eq_single (⟨2 * t, by omega⟩ : Fin (2 * (2 * t + 1) + 1))]
  · simp [EE, GG]; ring
  · intro c _ hc
    have : ¬ c.val = 2 * t := fun e => hc (Fin.ext e)
    simp [EE, this]
  · simp

lemma mul_GG (T : F) (hD : 1 + T ≠ 0) (t : ℕ) (hQ : 1 - (-T) ^ (2 * t + 1) ≠ 0) :
    (1 - gTrans T (torusDiagram t)) *
      Matrix.of (fun a b : Fin (2 * (2 * t + 1) + 1) => GG T t a.val b.val) = 1 := by
  rw [GG_eq, ← mul_assoc, mul_hh T hD, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, EE_mul]
  have hr := hh_ret T hD t
  ext a b
  simp only [EE, Matrix.sub_apply, Matrix.add_apply, Matrix.of_apply]
  split_ifs
  · have h2 : T * hh T (2 * t + 1) (2 * t + 1) (2 * t) = 1 - (1 - (-T) ^ (2 * t + 1)) / (1 + T) := by
      linear_combination -hr
    have h3 : T * ((1 + T) / (1 - (-T) ^ (2 * t + 1)) * T) * hh T (2 * t + 1) (2 * t + 1) (2 * t)
      = (1 + T) / (1 - (-T) ^ (2 * t + 1)) * T * (1 - (1 - (-T) ^ (2 * t + 1)) / (1 + T)) := by
      rw [← h2]; ring
    rw [h3]
    field_simp
    ring
  · ring

lemma green_eq (T : F) (hD : 1 + T ≠ 0) (t : ℕ) (hQ : 1 - (-T) ^ (2 * t + 1) ≠ 0) :
    (1 - gTrans T (torusDiagram t))⁻¹ =
      Matrix.of (fun a b : Fin (2 * (2 * t + 1) + 1) => GG T t a.val b.val) :=
  Matrix.inv_eq_right_inv (mul_GG T hD t hQ)

lemma det_hh (T : F) (hD : 1 + T ≠ 0) (t : ℕ) :
    (Matrix.of (fun a b : Fin (2 * (2 * t + 1) + 1) => hh T (2 * t + 1) a.val b.val)).det = 1 := by
  have hb : Matrix.BlockTriangular
      (Matrix.of (fun a b : Fin (2 * (2 * t + 1) + 1) => hh T (2 * t + 1) a.val b.val))
      (fun a => lv (2 * t + 1) a.val) := by
    intro a b hab
    simp only [Matrix.of_apply, hh, gg]
    rw [if_neg (by simpa using hab)]
  rw [hb.det]
  apply Finset.prod_eq_one
  intro k _
  have : Matrix.toSquareBlock
      (Matrix.of (fun a b : Fin (2 * (2 * t + 1) + 1) => hh T (2 * t + 1) a.val b.val))
      (fun a => lv (2 * t + 1) a.val) k = 1 := by
    ext a b
    have h1 := a.2
    have h2 := b.2
    simp only [Matrix.toSquareBlock_def, Matrix.of_apply, Matrix.one_apply]
    rw [hh_diag T hD t _ _ (h1.trans h2.symm) a.1.2 b.1.2]
    simp [Subtype.ext_iff, Fin.ext_iff]
  rw [this, Matrix.det_one]

lemma det_eq (T : F) (hD : 1 + T ≠ 0) (t : ℕ) :
    (1 - gTrans T (torusDiagram t)).det = (1 - (-T) ^ (2 * t + 1)) / (1 + T) := by
  have h := congrArg Matrix.det (mul_hh T hD t)
  rw [Matrix.det_mul, det_hh T hD, mul_one] at h
  rw [h, ← hh_ret T hD]
  have : EE T t T = (Matrix.of fun (a : Fin (2 * (2 * t + 1) + 1)) (_ : Unit) => if a.val = 2 * t then T else 0)
      * (Matrix.of fun (_ : Unit) (b : Fin (2 * (2 * t + 1) + 1)) => hh T (2 * t + 1) (2 * t + 1) b.val) := by
    ext a b
    simp [EE, Matrix.mul_apply]
  rw [this, Matrix.det_one_sub_mul_comm, Matrix.det_unique, Matrix.sub_apply, Matrix.mul_apply,
    Finset.sum_eq_single (⟨2 * t, by omega⟩ : Fin (2 * (2 * t + 1) + 1))]
  · simp; ring
  · intro c _ hc
    have : ¬ c.val = 2 * t := fun e => hc (Fin.ext e)
    simp [this]
  · simp

end
end OMA.Burau2

namespace OMA.Burau2
open OMA.S_arxiv_2403_03754_c2
section
variable {F : Type*} [Field F]

/-- generic-field copy of `rho1` -/
noncomputable def gRho (T : F) {n : ℕ} (D : UprightDiagram n) : F :=
  (T ^ ((-totalTurning D - writhe D) / 2) * (1 - gTrans T D).det) ^ 2 *
    (∑ c, (((D.sign c : ℤˣ) : ℤ) : F) *
      ((1 - gTrans T D)⁻¹ (D.underIn c).castSucc (D.overIn c).castSucc *
        ((1 - gTrans T D)⁻¹ (D.underIn c).succ (D.underIn c).castSucc
          + (1 - gTrans T D)⁻¹ (D.underIn c).castSucc (D.underIn c).succ
          - (1 - gTrans T D)⁻¹ (D.overIn c).castSucc (D.underIn c).castSucc)
      - (1 - gTrans T D)⁻¹ (D.overIn c).castSucc (D.overIn c).castSucc *
          ((1 - gTrans T D)⁻¹ (D.underIn c).castSucc (D.underIn c).succ - 1)
      - 1 / 2)
      - ∑ k, (D.turning k : F) * ((1 - gTrans T D)⁻¹ k k - 1 / 2))

lemma R_val (T : F) (h2 : (2 : F) ≠ 0) (hD : 1 + T ≠ 0) (t c i j : ℕ) (hc : c < 2 * t + 1)
    (hQ : 1 - (-T) ^ (2 * t + 1) ≠ 0)
    (li : lv (2 * t + 1) i = c) (fi : lft (2 * t + 1) i)
    (lj : lv (2 * t + 1) j = c) (fj : ¬ lft (2 * t + 1) j)
    (lj' : lv (2 * t + 1) (j + 1) = c + 1) (fj' : lft (2 * t + 1) (j + 1)) :
    ((1 - (-T) ^ (2 * t + 1)) / (1 + T)) ^ 2 *
      (GG T t j i * (GG T t (j + 1) j + GG T t j (j + 1) - GG T t i j)
        - GG T t i i * (GG T t j (j + 1) - 1) - 1 / 2) =
    -(T ^ 2 / (1 + T) ^ 2) * ((-T) ^ (2 * t - c) - ((-T) ^ (2 * t - c)) ^ 2 - (-T) ^ (2 * t) * (-T) ^ c
        + ((-T) ^ (2 * t)) ^ 2)
      - ((1 - (-T) ^ (2 * t + 1)) / (1 + T)) * T / (1 + T) * ((-T) ^ c - (-T) ^ (2 * t))
      - ((1 - (-T) ^ (2 * t + 1)) / (1 + T)) ^ 2 / 2 := by
  have h1 : lv (2 * t + 1) (2 * t + 1) = 0 := by simp [lv]
  have h2' : ¬ lft (2 * t + 1) (2 * t + 1) := by simp [lft]
  have h3 : lv (2 * t + 1) (2 * t) = 2 * t := by simp [lv]
  have h4 : lft (2 * t + 1) (2 * t) := by simp [lft]
  have r1 : hh T (2 * t + 1) i (2 * t) = (1 + (-T) ^ (2 * t - c) * T) / (1 + T) := by
    unfold hh gg; rw [li, h3, if_pos fi, if_pos h4, if_pos h4, if_pos (by omega), mul_one]
  have r2 : hh T (2 * t + 1) j (2 * t) = (1 - (-T) ^ (2 * t - c)) / (1 + T) := by
    unfold hh gg; rw [lj, h3, if_neg fj, if_pos h4, if_pos h4, if_pos (by omega)]; congr 1; ring
  have r3 : T * hh T (2 * t + 1) (j + 1) (2 * t) = T * (1 - (-T) ^ (2 * t - c)) / (1 + T) := by
    unfold hh gg; rw [lj', h3, if_pos fj', if_pos h4, if_pos h4]
    split_ifs with h
    · obtain ⟨k, hk⟩ : ∃ k, 2 * t - c = k + 1 := ⟨2 * t - c - 1, by omega⟩
      have hk' : 2 * t - (c + 1) = k := by omega
      rw [hk, hk', pow_succ]; field_simp; ring
    · have hk : 2 * t - c = 0 := by omega
      rw [hk]; simp
  have s1 : hh T (2 * t + 1) (2 * t + 1) i = (1 - (-T) ^ c) / (1 + T) := by
    unfold hh gg; rw [li, h1, if_neg h2', if_pos fi, if_pos fi, if_pos (Nat.zero_le _), Nat.sub_zero]
    congr 1; ring
  have s2 : hh T (2 * t + 1) (2 * t + 1) j = (T + (-T) ^ c) / (1 + T) := by
    unfold hh gg; rw [lj, h1, if_neg h2', if_neg fj, if_neg fj, if_pos (Nat.zero_le _), Nat.sub_zero]
    congr 1; ring
  have s3 : hh T (2 * t + 1) (2 * t + 1) (j + 1) = (1 + T * (-T) ^ c) / (1 + T) := by
    unfold hh gg; rw [lj', h1, if_neg h2', if_pos fj', if_pos fj', if_pos (Nat.zero_le _), Nat.sub_zero, pow_succ]
    congr 1; ring
  have d1 : hh T (2 * t + 1) j i = 0 := by
    unfold hh gg; rw [lj, li, if_neg fj, if_pos fi, if_pos fi, if_pos le_rfl]; simp
  have d2 : hh T (2 * t + 1) (j + 1) j = 0 := by
    unfold hh gg; rw [lj, lj', if_neg (by omega)]
  have d3 : hh T (2 * t + 1) j (j + 1) = 1 := by
    unfold hh gg; rw [lj, lj', if_neg fj, if_pos fj', if_pos fj', if_pos (by omega), Nat.add_sub_cancel_left]
    rw [div_eq_one_iff_eq hD]; ring
  have d4 : hh T (2 * t + 1) i j = 0 := by
    unfold hh gg; rw [lj, li, if_neg fj, if_pos fi, if_neg fj, if_pos le_rfl]; simp
  have d5 : hh T (2 * t + 1) i i = 1 := by
    unfold hh gg; rw [li, if_pos fi, if_pos fi, if_pos fi, if_pos le_rfl]; simp [hD]
  have g1 : GG T t j i = 1 / (1 - (-T) ^ (2 * t + 1)) * (T * (1 - (-T) ^ (2 * t - c)) * (1 - (-T) ^ c)) / (1 + T) := by
    unfold GG; rw [d1, r2, s1]; field_simp; ring
  have g2 : GG T t (j + 1) j = 1 / (1 - (-T) ^ (2 * t + 1)) * (T * (1 - (-T) ^ (2 * t - c)) * (T + (-T) ^ c)) / (1 + T) := by
    unfold GG; rw [d2, mul_assoc ((1 + T) / _) T, r3, s2]; field_simp; ring
  have g3 : GG T t j (j + 1) = 1 + 1 / (1 - (-T) ^ (2 * t + 1)) * (T * (1 - (-T) ^ (2 * t - c)) * (1 + T * (-T) ^ c)) / (1 + T) := by
    unfold GG; rw [d3, r2, s3]; field_simp
  have g4 : GG T t i j = 1 / (1 - (-T) ^ (2 * t + 1)) * (T * (1 + (-T) ^ (2 * t - c) * T) * (T + (-T) ^ c)) / (1 + T) := by
    unfold GG; rw [d4, r1, s2]; field_simp; ring
  have g5 : GG T t i i = 1 + 1 / (1 - (-T) ^ (2 * t + 1)) * (T * (1 + (-T) ^ (2 * t - c) * T) * (1 - (-T) ^ c)) / (1 + T) := by
    unfold GG; rw [d5, r1, s1]; field_simp
  rw [g1, g2, g3, g4, g5]
  have e1 : (-T) ^ (2 * t) = (-T) ^ c * (-T) ^ (2 * t - c) := by rw [← pow_add]; congr 1; omega
  have e2 : (-T) ^ (2 * t + 1) = -T * ((-T) ^ c * (-T) ^ (2 * t - c)) := by rw [← e1, pow_succ]; ring
  rw [e2] at hQ ⊢
  rw [e1]
  generalize (-T) ^ c = y at *
  generalize (-T) ^ (2 * t - c) = v at *
  have hQ' : 1 + T * (y * v) ≠ 0 := by intro h; apply hQ; linear_combination h
  have e3 : 1 - -T * (y * v) = 1 + T * (y * v) := by ring
  rw [e3]
  obtain ⟨W, hW⟩ : ∃ W, W = 1 + T * (y * v) := ⟨_, rfl⟩
  rw [← hW] at hQ' ⊢
  field_simp
  rw [hW]
  ring

lemma rho_closed (T : F) (h2 : (2 : F) ≠ 0) (h0 : T ≠ 0) (hD : 1 + T ≠ 0) (hD' : 1 - T ^ 2 ≠ 0) (t : ℕ)
    (hQ : 1 - (-T) ^ (2 * t + 1) ≠ 0) :
    (1 + T) ^ 2 * (T ^ (2 * t) * gRho T (torusDiagram t)) =
      -(t : F) * (1 + T ^ (4 * t + 2)) + T ^ 2 * (1 - T ^ (4 * t)) / (1 - T ^ 2) := by
  have hw : writhe (torusDiagram t) = 2 * t + 1 := by simp [writhe, torusDiagram]
  have hf : totalTurning (torusDiagram t) = -1 := by
    unfold totalTurning
    rw [Finset.sum_eq_single (⟨2 * t + 1, by omega⟩ : Fin (2 * (2 * t + 1) + 1))]
    · simp [torusDiagram]
    · intro k _ hk
      have : ¬ k.val = 2 * t + 1 := fun e => hk (Fin.ext e)
      simp [torusDiagram, this]
    · simp
  have hex : (-totalTurning (torusDiagram t) - writhe (torusDiagram t)) / 2 = -(t : ℤ) := by
    rw [hw, hf]; omega
  have hk : ∑ k, ((torusDiagram t).turning k : F) * ((1 - gTrans T (torusDiagram t))⁻¹ k k - 1 / 2)
      = -((1 + T) / (1 - (-T) ^ (2 * t + 1)) - 1 / 2) := by
    rw [green_eq T hD t hQ, Finset.sum_eq_single (⟨2 * t + 1, by omega⟩ : Fin (2 * (2 * t + 1) + 1))]
    · have hr := hh_ret T hD t
      have hd := hh_diag T hD t (2 * t + 1) (2 * t + 1) rfl (by omega) (by omega)
      rw [if_pos rfl] at hd
      have h2 : T * hh T (2 * t + 1) (2 * t + 1) (2 * t) = 1 - (1 - (-T) ^ (2 * t + 1)) / (1 + T) := by
        linear_combination -hr
      have : GG T t (2 * t + 1) (2 * t + 1) = (1 + T) / (1 - (-T) ^ (2 * t + 1)) := by
        unfold GG
        rw [hd, mul_assoc ((1 + T) / _) T, h2]
        field_simp
        ring
      simp [torusDiagram, this]
    · intro k _ hk
      have : ¬ k.val = 2 * t + 1 := fun e => hk (Fin.ext e)
      simp [torusDiagram, this]
    · simp
  have hsum : ((1 - (-T) ^ (2 * t + 1)) / (1 + T)) ^ 2 *
      (∑ c, ((((torusDiagram t).sign c : ℤˣ) : ℤ) : F) *
      ((1 - gTrans T (torusDiagram t))⁻¹ ((torusDiagram t).underIn c).castSucc ((torusDiagram t).overIn c).castSucc *
        ((1 - gTrans T (torusDiagram t))⁻¹ ((torusDiagram t).underIn c).succ ((torusDiagram t).underIn c).castSucc
          + (1 - gTrans T (torusDiagram t))⁻¹ ((torusDiagram t).underIn c).castSucc ((torusDiagram t).underIn c).succ
          - (1 - gTrans T (torusDiagram t))⁻¹ ((torusDiagram t).overIn c).castSucc ((torusDiagram t).underIn c).castSucc)
      - (1 - gTrans T (torusDiagram t))⁻¹ ((torusDiagram t).overIn c).castSucc ((torusDiagram t).overIn c).castSucc *
          ((1 - gTrans T (torusDiagram t))⁻¹ ((torusDiagram t).underIn c).castSucc ((torusDiagram t).underIn c).succ - 1)
      - 1 / 2)) = ∑ c ∈ Finset.range (2 * t + 1),
      (-(T ^ 2 / (1 + T) ^ 2) * ((-T) ^ (2 * t - c) - ((-T) ^ (2 * t - c)) ^ 2 - (-T) ^ (2 * t) * (-T) ^ c
        + ((-T) ^ (2 * t)) ^ 2)
      - ((1 - (-T) ^ (2 * t + 1)) / (1 + T)) * T / (1 + T) * ((-T) ^ c - (-T) ^ (2 * t))
      - ((1 - (-T) ^ (2 * t + 1)) / (1 + T)) ^ 2 / 2) := by
    rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun c => (-(T ^ 2 / (1 + T) ^ 2) * ((-T) ^ (2 * t - c) - ((-T) ^ (2 * t - c)) ^ 2 - (-T) ^ (2 * t) * (-T) ^ c
        + ((-T) ^ (2 * t)) ^ 2)
      - ((1 - (-T) ^ (2 * t + 1)) / (1 + T)) * T / (1 + T) * ((-T) ^ c - (-T) ^ (2 * t))
      - ((1 - (-T) ^ (2 * t + 1)) / (1 + T)) ^ 2 / 2))]
    apply Finset.sum_congr rfl
    intro c _
    have hc := c.2
    have hs : ((((torusDiagram t).sign c : ℤˣ) : ℤ) : F) = 1 := by simp [torusDiagram]
    rw [green_eq T hD t hQ, hs, one_mul]
    simp only [Matrix.of_apply, Fin.val_castSucc, Fin.val_succ]
    apply R_val T h2 hD t c.val _ _ hc hQ <;>
    · simp only [torusDiagram, lv, lft]
      by_cases hp : c.val % 2 = 0
      · simp only [hp, if_true]
        split_ifs <;> first | omega | exact not_false | trivial
      · simp only [hp, if_false]
        split_ifs <;> first | omega | exact not_false | trivial
  have hx : -T ≠ 1 := by intro h; apply hD; linear_combination -h
  have hx2 : T ^ 2 ≠ 1 := by intro h; apply hD'; linear_combination -h
  have S1 : ∑ c ∈ Finset.range (2 * t + 1), (-T) ^ c = (1 - (-T) ^ (2 * t + 1)) / (1 + T) := by
    rw [geom_sum_eq hx]
    have : -T - 1 ≠ 0 := by intro h; apply hD; linear_combination -h
    rw [div_eq_div_iff this hD]; ring
  have S2 : ∑ c ∈ Finset.range (2 * t + 1), (-T) ^ (2 * t - c) = (1 - (-T) ^ (2 * t + 1)) / (1 + T) := by
    rw [← S1, ← Finset.sum_range_reflect (fun i => (-T) ^ i)]
    rfl
  have S3 : ∑ c ∈ Finset.range (2 * t + 1), ((-T) ^ (2 * t - c)) ^ 2 = (1 - (T ^ 2) ^ (2 * t + 1)) / (1 - T ^ 2) := by
    have : ∑ c ∈ Finset.range (2 * t + 1), ((-T) ^ (2 * t - c)) ^ 2 = ∑ c ∈ Finset.range (2 * t + 1), (T ^ 2) ^ c := by
      rw [← Finset.sum_range_reflect (fun i => (T ^ 2) ^ i)]
      apply Finset.sum_congr rfl
      intro c _
      rw [← pow_mul, mul_comm, pow_mul, neg_sq]
      rfl
    rw [this, geom_sum_eq hx2]
    have h3 : T ^ 2 - 1 ≠ 0 := sub_ne_zero.2 hx2
    rw [div_eq_div_iff h3 hD']; ring
  unfold gRho
  rw [hex, det_eq T hD, hk, mul_pow, mul_assoc, mul_sub, hsum]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, S1, S2, S3]
  have z1 : T ^ (2 * t) * ((T ^ (-(t : ℤ))) ^ 2) = 1 := by
    rw [zpow_neg, zpow_natCast, ← inv_pow, ← pow_mul, mul_comm t 2, ← mul_pow, mul_inv_cancel₀ h0, one_pow]
  have z2 : (-T) ^ (2 * t) = T ^ (2 * t) := by rw [pow_mul, neg_sq, ← pow_mul]
  have z3 : (-T) ^ (2 * t + 1) = -(T * T ^ (2 * t)) := by rw [pow_succ, z2]; ring
  have z4 : (T ^ 2) ^ (2 * t + 1) = T ^ 2 * (T ^ (2 * t)) ^ 2 := by ring
  have z5 : T ^ (4 * t + 2) = T ^ 2 * (T ^ (2 * t)) ^ 2 := by ring
  have z6 : T ^ (4 * t) = (T ^ (2 * t)) ^ 2 := by ring
  rw [← mul_assoc (T ^ (2 * t)), z1, one_mul]
  rw [z3] at hQ ⊢
  rw [z2, z4, z5, z6]
  generalize T ^ (2 * t) = k at *
  have hQ' : 1 + T * k ≠ 0 := by intro h; apply hQ; linear_combination h
  have e3 : 1 - -(T * k) = 1 + T * k := by ring
  rw [e3]
  push_cast
  field_simp
  ring
end
end OMA.Burau2

namespace OMA.Burau2
open OMA.S_arxiv_2403_03754_c2
open Polynomial

/-- the polynomials `F_n` with `(a - a⁻¹) F_n(a - 2 + a⁻¹) = a^n - a^{-n}`, paired with `F_{n+1} - F_n` -/
noncomputable def FE : ℕ → ℤ[X] × ℤ[X]
  | 0 => (0, 1)
  | n + 1 => ((FE n).1 + (FE n).2, X * ((FE n).1 + (FE n).2) + (FE n).2)

lemma FE_nonneg (n : ℕ) : ∀ k, 0 ≤ (FE n).1.coeff k ∧ 0 ≤ (FE n).2.coeff k := by
  induction n with
  | zero =>
    intro k
    refine ⟨by simp [FE], ?_⟩
    simp only [FE, coeff_one]
    split_ifs <;> norm_num
  | succ n ih =>
    intro k
    have h1 : ∀ k, 0 ≤ ((FE n).1 + (FE n).2).coeff k := by
      intro k; rw [coeff_add]; exact add_nonneg (ih k).1 (ih k).2
    refine ⟨h1 k, ?_⟩
    simp only [FE]
    rw [coeff_add]
    refine add_nonneg ?_ (ih k).2
    cases k with
    | zero => simp
    | succ k => rw [coeff_X_mul]; exact h1 k

/-- the perturbed Conway invariant of `T(2,2t+1)` as a polynomial in `z²` -/
noncomputable def PP (t : ℕ) : ℤ[X] := -∑ s ∈ Finset.range t, (FE (t + s + 1)).1 * (FE (t - s)).1

lemma PP_nonpos (t k : ℕ) : (PP t).coeff k ≤ 0 := by
  unfold PP
  rw [coeff_neg, neg_nonpos, finset_sum_coeff]
  refine Finset.sum_nonneg fun s _ => ?_
  rw [coeff_mul]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (FE_nonneg _ _).1 (FE_nonneg _ _).1

section
variable {K : Type*} [Field K]

lemma FE_eval (a b : K) (hab : a * b = 1) (n : ℕ) :
    (a - b) * aeval (a - 2 + b) (FE n).1 = a ^ n - b ^ n ∧
      (a - b) * aeval (a - 2 + b) (FE n).2 = a ^ (n + 1) - b ^ (n + 1) - a ^ n + b ^ n := by
  induction n with
  | zero => simp [FE]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    have h3 : (a - b) * (aeval (a - 2 + b) (FE n).1 + aeval (a - 2 + b) (FE n).2) = a ^ (n + 1) - b ^ (n + 1) := by
      rw [mul_add, h1, h2]; ring
    refine ⟨by simp only [FE, map_add]; exact h3, ?_⟩
    simp only [FE, map_add, map_mul, aeval_X]
    have e1 : b * a ^ (n + 1) = a ^ n := by rw [pow_succ]; linear_combination a ^ n * hab
    have e2 : a * b ^ (n + 1) = b ^ n := by rw [pow_succ]; linear_combination b ^ n * hab
    linear_combination (a - 2 + b) * h3 + h2 + e1 - e2

lemma PP_eval (a b : K) (hab : a * b = 1) (ha2 : 1 - a ^ 2 ≠ 0) (t : ℕ) :
    (1 + a) ^ 2 * (a ^ (2 * t) * ((a - 2 + b) * aeval (a - 2 + b) (PP t))) =
      -(t : K) * (1 + a ^ (4 * t + 2)) + a ^ 2 * (1 - a ^ (4 * t)) / (1 - a ^ 2) := by
  have h1 : (a - b) ^ 2 * aeval (a - 2 + b) (PP t) =
      -∑ s ∈ Finset.range t, (a ^ (t + s + 1) - b ^ (t + s + 1)) * (a ^ (t - s) - b ^ (t - s)) := by
    unfold PP
    rw [map_neg, map_sum, mul_neg, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_mul, ← (FE_eval a b hab _).1, ← (FE_eval a b hab _).1]; ring
  have h2 : a ^ (2 * t + 1) * ∑ s ∈ Finset.range t, (a ^ (t + s + 1) - b ^ (t + s + 1)) * (a ^ (t - s) - b ^ (t - s))
      = ∑ s ∈ Finset.range t, ((a ^ (4 * t + 2) + 1) - a ^ (2 * t + 2) * (a ^ 2) ^ s - a ^ 2 * (a ^ 2) ^ (t - 1 - s)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    obtain ⟨m, rfl⟩ : ∃ m, t = s + 1 + m := ⟨t - (s + 1), by have := Finset.mem_range.1 hs; omega⟩
    have e1 : s + 1 + m - s = m + 1 := by omega
    have e2 : s + 1 + m - 1 - s = m := by omega
    rw [e1, e2]
    have hp : ∀ n, a ^ n * b ^ n = 1 := fun n => by rw [← mul_pow, hab, one_pow]
    have q1 := hp (m + 1)
    have q2 := hp (s + 1 + m + s + 1)
    have r1 : a ^ (2 * (s + 1 + m) + 1) = a ^ (s + 1 + m + s + 1) * a ^ (m + 1) := by rw [← pow_add]; congr 1; omega
    have r2 : a ^ (4 * (s + 1 + m) + 2) = (a ^ (s + 1 + m + s + 1) * a ^ (m + 1)) ^ 2 := by
      rw [← pow_add, ← pow_mul]; congr 1; omega
    have r3 : a ^ (2 * (s + 1 + m) + 2) * (a ^ 2) ^ s = (a ^ (s + 1 + m + s + 1)) ^ 2 := by
      rw [← pow_mul, ← pow_add, ← pow_mul]; congr 1; omega
    have r4 : a ^ 2 * (a ^ 2) ^ m = (a ^ (m + 1)) ^ 2 := by
      rw [← pow_mul, ← pow_add, ← pow_mul]; congr 1; omega
    rw [r1, r2, r3, r4]
    generalize a ^ (s + 1 + m + s + 1) = A at *
    generalize b ^ (s + 1 + m + s + 1) = B at *
    generalize a ^ (m + 1) = A' at *
    generalize b ^ (m + 1) = B' at *
    linear_combination (A * B - A ^ 2) * q1 + (1 - A' ^ 2) * q2
  have hx : a ^ 2 ≠ 1 := by intro h; apply ha2; linear_combination -h
  have h3 : ∑ s ∈ Finset.range t, (a ^ 2) ^ s = (1 - a ^ (2 * t)) / (1 - a ^ 2) := by
    rw [geom_sum_eq hx, div_eq_div_iff (sub_ne_zero.2 hx) ha2]; ring
  have h4 : ∑ s ∈ Finset.range t, (a ^ 2) ^ (t - 1 - s) = (1 - a ^ (2 * t)) / (1 - a ^ 2) := by
    rw [Finset.sum_range_reflect (fun i => (a ^ 2) ^ i), h3]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h3, h4,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
  have h5 : (1 + a) ^ 2 * (a ^ (2 * t) * ((a - 2 + b) * aeval (a - 2 + b) (PP t))) =
      a ^ (2 * t + 1) * ((a - b) ^ 2 * aeval (a - 2 + b) (PP t)) := by
    have hps : a ^ (2 * t + 1) = a ^ (2 * t) * a := pow_succ _ _
    rw [hps]
    generalize aeval (a - 2 + b) (PP t) = Z
    generalize a ^ (2 * t) = k
    have : (1 + a) ^ 2 * (a - 2 + b) = a * (a - b) ^ 2 := by
      linear_combination (3 * a - b + 2 - 1 * a * 0) * hab
    linear_combination k * Z * this
  rw [h5, h1, mul_neg, h2]
  have z1 : a ^ (4 * t) = (a ^ (2 * t)) ^ 2 := by rw [← pow_mul]; congr 1; omega
  have z2 : a ^ (4 * t + 2) = a ^ 2 * (a ^ (2 * t)) ^ 2 := by rw [pow_add, z1]; ring
  have z3 : a ^ (2 * t + 2) = a ^ 2 * a ^ (2 * t) := by rw [pow_add]; ring
  rw [z1, z2, z3]
  generalize a ^ (2 * t) = k
  field_simp
  ring
end
end OMA.Burau2

namespace OMA.Burau2
open OMA.S_arxiv_2403_03754_c2
open Polynomial LaurentPolynomial
open scoped RatFunc

/-- the Laurent polynomial `ρ₁(T(2,2t+1))` -/
noncomputable def rhoP (t : ℕ) : ℤ[T;T⁻¹] :=
  (T 1 - 2 + T (-1)) * Polynomial.aeval (T 1 - 2 + T (-1) : ℤ[T;T⁻¹]) (PP t)

lemma rhoP_eval {K : Type*} [Field K] (u : Kˣ) (t : ℕ) :
    LaurentPolynomial.eval₂ (Int.castRingHom K) u (rhoP t) =
      ((u : K) - 2 + ((u⁻¹ : Kˣ) : K)) * Polynomial.aeval ((u : K) - 2 + ((u⁻¹ : Kˣ) : K)) (PP t) := by
  have h : LaurentPolynomial.eval₂ (Int.castRingHom K) u (T 1 - 2 + T (-1)) = (u : K) - 2 + ((u⁻¹ : Kˣ) : K) := by
    rw [map_add, map_sub, LaurentPolynomial.eval₂_T, LaurentPolynomial.eval₂_T, map_ofNat, zpow_one, zpow_neg_one]
  have h2 := Polynomial.aeval_algHom_apply (LaurentPolynomial.eval₂ (Int.castRingHom K) u).toIntAlgHom
    (T 1 - 2 + T (-1) : ℤ[T;T⁻¹]) (PP t)
  unfold rhoP
  rw [map_mul, h]
  congr 1
  simp only [RingHom.toIntAlgHom_apply] at h2
  rw [← h2, h]

lemma ne_of_eval (p : ℚ[X]) (h : p.eval 0 ≠ 0) : algebraMap ℚ[X] (RatFunc ℚ) p ≠ 0 := by
  intro h0
  apply h
  have : p = 0 := (map_eq_zero_iff _ (RatFunc.algebraMap_injective ℚ)).1 h0
  rw [this]; simp

lemma X1 : (1 + RatFunc.X : RatFunc ℚ) ≠ 0 := by
  have := ne_of_eval (1 + Polynomial.X) (by simp)
  simpa using this

lemma X2 : (1 - RatFunc.X ^ 2 : RatFunc ℚ) ≠ 0 := by
  have := ne_of_eval (1 - Polynomial.X ^ 2) (by simp)
  simpa using this

lemma X3 (t : ℕ) : (1 - (-RatFunc.X) ^ (2 * t + 1) : RatFunc ℚ) ≠ 0 := by
  have := ne_of_eval (1 - (-Polynomial.X) ^ (2 * t + 1)) (by simp)
  simpa using this

lemma toRat_T (n : ℤ) : toRat (T n) = RatFunc.X ^ n := by
  unfold toRat
  rw [LaurentPolynomial.eval₂_T, Units.val_zpow_eq_zpow_val]
  rfl

lemma toRat_rhoP (t : ℕ) : (1 + RatFunc.X) ^ 2 * (RatFunc.X ^ (2 * t) * toRat (rhoP t)) =
    -(t : RatFunc ℚ) * (1 + RatFunc.X ^ (4 * t + 2))
      + RatFunc.X ^ 2 * (1 - RatFunc.X ^ (4 * t)) / (1 - RatFunc.X ^ 2) := by
  unfold toRat
  rw [rhoP_eval]
  exact PP_eval (varUnit : RatFunc ℚ) ((varUnit⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) (by simp) X2 t

lemma rho_eq (t : ℕ) : toRat (rhoP t) = rho1 (torusDiagram t) := by
  have h1 := toRat_rhoP t
  have h2 : (1 + RatFunc.X) ^ 2 * (RatFunc.X ^ (2 * t) * rho1 (torusDiagram t)) = _ :=
    rho_closed (RatFunc.X : RatFunc ℚ) two_ne_zero RatFunc.X_ne_zero X1 X2 t (X3 t)
  rw [← h1] at h2
  exact (mul_left_cancel₀ (pow_ne_zero _ RatFunc.X_ne_zero) (mul_left_cancel₀ (pow_ne_zero _ X1) h2)).symm

lemma coeff_toRat (p : ℤ[T;T⁻¹]) (r : ℤ) :
    (algebraMap (RatFunc ℚ) (LaurentSeries ℚ) (toRat p)).coeff r = ((p.coeff r : ℤ) : ℚ) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | C_mul_T n a =>
    have h1 : toRat (LaurentPolynomial.C a * T n) = ((a : ℤ) : RatFunc ℚ) * RatFunc.X ^ n := by
      rw [map_mul, toRat_T]; congr 1; simp [toRat]
    have h2 : ((a : ℤ) : LaurentSeries ℚ) = HahnSeries.single 0 (a : ℚ) := by
      rw [← HahnSeries.C_apply, map_intCast]
    rw [h1, map_mul, map_zpow₀, RatFunc.coe_X, ← RatFunc.single_zpow, map_intCast, h2, HahnSeries.single_mul_single,
      ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, HahnSeries.coeff_single, Finsupp.single_apply]
    simp only [zero_add, mul_one, eq_comm (a := r)]
    split_ifs <;> simp

lemma toRat_inj : Function.Injective toRat := by
  intro p q h
  ext r
  have h1 := coeff_toRat p r
  rw [h, coeff_toRat q r] at h1
  exact_mod_cast h1.symm

lemma sum_Icc_sq {K : Type*} [Field K] (a : K) (ha : 1 - a ^ 2 ≠ 0) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, a ^ (2 * (k : ℤ)) = a ^ 2 * (1 - a ^ (2 * n)) / (1 - a ^ 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    have : a ^ (2 * ((n + 1 : ℕ) : ℤ)) = a ^ (2 * n) * a ^ 2 := by
      rw [← pow_add]; exact_mod_cast rfl
    rw [this, show 2 * (n + 1) = 2 * n + 2 by ring, pow_add]
    field_simp
    ring

lemma closed_laurent (t : ℕ) : (1 + T 1) ^ 2 * (T (2 * t) * rhoP t) =
    -(t : ℤ[T;T⁻¹]) * (1 + T (4 * t + 2)) + ∑ k ∈ Finset.Icc 1 (2 * t), T (2 * (k : ℤ)) := by
  apply toRat_inj
  simp only [map_mul, map_add, map_pow, map_neg, map_one, map_natCast, map_sum, toRat_T]
  rw [sum_Icc_sq _ X2, zpow_one]
  have h := toRat_rhoP t
  have e1 : (RatFunc.X : RatFunc ℚ) ^ (2 * (t : ℤ)) = RatFunc.X ^ (2 * t) := by exact_mod_cast rfl
  have e2 : (RatFunc.X : RatFunc ℚ) ^ (4 * (t : ℤ) + 2) = RatFunc.X ^ (4 * t + 2) := by exact_mod_cast rfl
  rw [e1, e2, h, show 2 * (2 * t) = 4 * t by ring]

lemma growth_eq (t : ℕ) : toRat (growth 2 rhoP t) = -1 / (1 + RatFunc.X) ^ 2 +
    RatFunc.X ^ (4 * t + 2) * (((t : RatFunc ℚ) + 1 + RatFunc.X ^ 2 - ((t : RatFunc ℚ) + 1) * RatFunc.X ^ 4) *
      ((1 + RatFunc.X) ^ 2)⁻¹) := by
  have h1 := toRat_rhoP t
  have h2 := toRat_rhoP (t + 1)
  have hX1 := X1
  have hX2 := X2
  unfold growth
  simp only [map_mul, map_sub, toRat_T]
  have e1 : (RatFunc.X : RatFunc ℚ) ^ ((t : ℤ) * 2 * (2 - 1)) = RatFunc.X ^ (2 * t) := by
    rw [show (t : ℤ) * 2 * (2 - 1) = ((2 * t : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  have e2 : (RatFunc.X : RatFunc ℚ) ^ ((2 : ℤ) * (2 - 1)) = RatFunc.X ^ 2 := by
    rw [show (2 : ℤ) * (2 - 1) = ((2 : ℕ) : ℤ) by norm_num, zpow_natCast]
  rw [e1, e2]
  have hX : ((1 + RatFunc.X : RatFunc ℚ)) ^ 2 ≠ 0 := pow_ne_zero _ X1
  apply mul_left_cancel₀ hX
  have h3 : (1 + RatFunc.X) ^ 2 * (RatFunc.X ^ (2 * t) * (RatFunc.X ^ 2 * toRat (rhoP (t + 1)) - toRat (rhoP t)))
    = (1 + RatFunc.X) ^ 2 * (RatFunc.X ^ (2 * (t + 1)) * toRat (rhoP (t + 1)))
      - (1 + RatFunc.X) ^ 2 * (RatFunc.X ^ (2 * t) * toRat (rhoP t)) := by ring
  rw [h3, h1, h2]
  have z1 : (RatFunc.X : RatFunc ℚ) ^ (4 * (t + 1) + 2) = RatFunc.X ^ (4 * t) * RatFunc.X ^ 6 := by ring
  have z2 : (RatFunc.X : RatFunc ℚ) ^ (4 * (t + 1)) = RatFunc.X ^ (4 * t) * RatFunc.X ^ 4 := by ring
  have z3 : (RatFunc.X : RatFunc ℚ) ^ (4 * t + 2) = RatFunc.X ^ (4 * t) * RatFunc.X ^ 2 := by ring
  rw [z1, z2, z3]
  generalize (RatFunc.X : RatFunc ℚ) ^ (4 * t) = k
  generalize (RatFunc.X : RatFunc ℚ) = x at *
  push_cast
  field_simp
  ring

lemma stab : StabilizesTo (growth 2 rhoP) (-1 / (1 + RatFunc.X) ^ 2) := by
  intro r₀
  refine ⟨r₀.toNat, fun t ht r hr => ?_⟩
  have hlt : r < ((4 * t + 2 : ℕ) : ℤ) := by push_cast; omega
  rw [← coeff_toRat, growth_eq, map_add, HahnSeries.coeff_add]
  have hz : (algebraMap (RatFunc ℚ) (LaurentSeries ℚ) (RatFunc.X ^ (4 * t + 2) *
      (((t : RatFunc ℚ) + 1 + RatFunc.X ^ 2 - ((t : RatFunc ℚ) + 1) * RatFunc.X ^ 4) * ((1 + RatFunc.X) ^ 2)⁻¹))).coeff r = 0 := by
    have hu : PowerSeries.constantCoeff ((1 + PowerSeries.X) ^ 2 : PowerSeries ℚ) ≠ 0 := by simp
    have hinv := PowerSeries.mul_inv_cancel _ hu
    have hXc : algebraMap (RatFunc ℚ) (LaurentSeries ℚ) RatFunc.X = ((PowerSeries.X : PowerSeries ℚ) : LaurentSeries ℚ) := by
      rw [RatFunc.coe_X, PowerSeries.coe_X]
    have h1 : algebraMap (RatFunc ℚ) (LaurentSeries ℚ) ((1 + RatFunc.X) ^ 2)⁻¹ =
        (((((1 + PowerSeries.X) ^ 2 : PowerSeries ℚ))⁻¹ : PowerSeries ℚ) : LaurentSeries ℚ) := by
      rw [map_inv₀, map_pow, map_add, map_one, hXc]
      apply inv_eq_of_mul_eq_one_right
      have h9 := congrArg (HahnSeries.ofPowerSeries ℤ ℚ) hinv
      simp only [map_mul, map_pow, map_add, map_one] at h9
      exact h9
    have h2 : algebraMap (RatFunc ℚ) (LaurentSeries ℚ) ((t : RatFunc ℚ) + 1 + RatFunc.X ^ 2 - ((t : RatFunc ℚ) + 1) * RatFunc.X ^ 4) =
        (((t : PowerSeries ℚ) + 1 + PowerSeries.X ^ 2 - ((t : PowerSeries ℚ) + 1) * PowerSeries.X ^ 4 : PowerSeries ℚ) : LaurentSeries ℚ) := by
      simp only [map_sub, map_add, map_mul, map_pow, map_natCast, map_one, hXc]
    rw [map_mul, map_mul, h1, h2, ← map_mul, map_pow, RatFunc.coe_X, ← RatFunc.single_one_eq_pow,
      HahnSeries.coeff_single_mul, PowerSeries.coeff_coe, if_pos (by omega), mul_zero]
  rw [hz, add_zero]

lemma conway (t : ℕ) : IsPerturbedConway (rhoP t) (Polynomial.expand ℤ 2 (PP t)) := by
  unfold IsPerturbedConway
  rw [rhoP_eval, Polynomial.expand_aeval]
  have h1 : (((varUnit ^ 2 : (RatFunc ℚ)ˣ)) : RatFunc ℚ) = RatFunc.X ^ 2 := by simp [varUnit]
  have h2 : ((((varUnit ^ 2 : (RatFunc ℚ)ˣ))⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) = (RatFunc.X ^ 2)⁻¹ := by simp [varUnit]
  have h0 : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have hX2 := X2
  have h3 : ((RatFunc.X : RatFunc ℚ) - RatFunc.X⁻¹) ^ 2 = RatFunc.X ^ 2 - 2 + (RatFunc.X ^ 2)⁻¹ := by
    field_simp; ring
  rw [h1, h2, h3, ← mul_assoc]
  have h4 : (RatFunc.X : RatFunc ℚ) ^ 2 / (1 - RatFunc.X ^ 2) ^ 2 * (RatFunc.X ^ 2 - 2 + (RatFunc.X ^ 2)⁻¹) = 1 := by
    field_simp; ring
  rw [h4, one_mul]
  simp only [Polynomial.aeval_def]
  congr 1
  exact RingHom.ext_int _ _

lemma conway_nonpos (t k : ℕ) : (Polynomial.expand ℤ 2 (PP t)).coeff k ≤ 0 := by
  rw [Polynomial.coeff_expand (by norm_num)]
  split_ifs
  · exact PP_nonpos _ _
  · exact le_rfl

end OMA.Burau2

open OMA.S_arxiv_2403_03754_c2 OMA.Burau2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2403_03754_c2.main :=
  ⟨rhoP, rho_eq, closed_laurent, stab, fun t => ⟨_, conway t, conway_nonpos t⟩⟩
