import OMAStatements.S_mo_326022_c2
import Mathlib

/-!
Credit: @asieke
-/

namespace OMA.S_mo_326022_c2_Proof

open OMA.S_mo_326022_c2

private lemma binomConv_succ (f h : ℕ → ℝ) (n : ℕ) :
    binomConv f h (n + 1) =
      binomConv f (fun k => h (k + 1)) n + binomConv (fun k => f (k + 1)) h n := by
  unfold binomConv
  rw [Finset.sum_range_succ']
  have hsplit :
      (∑ k ∈ Finset.range (n + 1),
          (Nat.choose (n + 1) (k + 1) : ℝ) * f (k + 1) * h (n + 1 - (k + 1))) =
        (∑ k ∈ Finset.range (n + 1),
          (Nat.choose n (k + 1) : ℝ) * f (k + 1) * h (n - k)) +
        (∑ k ∈ Finset.range (n + 1),
          (Nat.choose n k : ℝ) * f (k + 1) * h (n - k)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Nat.add_sub_add_right, Nat.choose_succ_succ]
    push_cast
    ring
  rw [hsplit]
  have hshift :
      (∑ k ∈ Finset.range (n + 1),
          (Nat.choose n (k + 1) : ℝ) * f (k + 1) * h (n - k)) +
        (Nat.choose (n + 1) 0 : ℝ) * f 0 * h (n + 1 - 0) =
      ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : ℝ) * f k * h (n - k + 1) := by
    rw [Finset.sum_range_succ (fun k => (Nat.choose n (k + 1) : ℝ) * f (k + 1) * h (n - k)) n]
    rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n)]
    rw [Finset.sum_range_succ' (fun k => (Nat.choose n k : ℝ) * f k * h (n - k + 1)) n]
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul,
      Nat.sub_zero]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k < n := Finset.mem_range.mp hk
    have hsub : n - (k + 1) + 1 = n - k := by omega
    rw [hsub]
  linarith

private lemma binomConv_comm (f h : ℕ → ℝ) (n : ℕ) :
    binomConv f h n = binomConv h f n := by
  unfold binomConv
  rw [← Finset.sum_range_reflect _ (n + 1)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  simp only [Nat.add_sub_cancel]
  rw [Nat.choose_symm hk', Nat.sub_sub_self hk']
  ring

private lemma binomConv_shift_gaussMoment (A : ℝ) (h : ℕ → ℝ) (n : ℕ) :
    binomConv (fun k => gaussMoment A (k + 1)) h (n + 1) =
      ((n + 1 : ℕ) : ℝ) * A * binomConv (gaussMoment A) h n := by
  unfold binomConv
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, gaussMoment, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Nat.add_sub_add_right]
  have hch :
      ((Nat.choose (n + 1) (k + 1) : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) =
        ((n + 1 : ℕ) : ℝ) * (Nat.choose n k : ℝ) := by
    exact_mod_cast (Nat.add_one_mul_choose_eq n k).symm
  calc
    (Nat.choose (n + 1) (k + 1) : ℝ) * (((k + 1 : ℕ) : ℝ) * A * gaussMoment A k) * h (n - k)
        = ((Nat.choose (n + 1) (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)) *
            (A * gaussMoment A k * h (n - k)) := by ring
    _ = (((n + 1 : ℕ) : ℝ) * (Nat.choose n k : ℝ)) *
            (A * gaussMoment A k * h (n - k)) := by rw [hch]
    _ = ((n + 1 : ℕ) : ℝ) * A * ((Nat.choose n k : ℝ) * gaussMoment A k * h (n - k)) := by ring

private lemma binomConv_gaussMoment (A B : ℝ) :
    ∀ n : ℕ, binomConv (gaussMoment A) (gaussMoment B) n = gaussMoment (A + B) n
  | 0 => by simp [binomConv, gaussMoment]
  | 1 => by simp [binomConv, Finset.sum_range_succ, gaussMoment]
  | n + 2 => by
      rw [binomConv_succ, binomConv_comm (gaussMoment A),
        binomConv_shift_gaussMoment, binomConv_shift_gaussMoment,
        binomConv_comm (gaussMoment B), binomConv_gaussMoment A B n, gaussMoment]
      ring

private lemma gaussMoment_zero : ∀ n : ℕ, 1 ≤ n → gaussMoment 0 n = 0
  | 0, h => by omega
  | 1, _ => rfl
  | n + 2, _ => by simp [gaussMoment]

private lemma binomConv_mul_right (f h : ℕ → ℝ) (x : ℝ) (n : ℕ) :
    binomConv f (fun k => x * h k) n = x * binomConv f h n := by
  unfold binomConv
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by ring

end OMA.S_mo_326022_c2_Proof

open OMA.S_mo_326022_c2 OMA.S_mo_326022_c2_Proof in
theorem OMA.solution : type_of% @OMA.S_mo_326022_c2.main := by
  intro C
  have h_inv :
      gaussMoment (-C) 0 = 1 ∧
        ∀ n : ℕ, 1 ≤ n → binomConv (gaussMoment (-C)) (gaussMoment C) n = 0 := by
    refine ⟨rfl, fun n hn => ?_⟩
    rw [binomConv_gaussMoment, neg_add_cancel]
    exact gaussMoment_zero n hn
  refine ⟨⟨gaussMoment (-C), h_inv, ?_⟩, h_inv, ?_⟩
  · rintro g ⟨hg0, hg⟩
    funext n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      cases n with
      | zero =>
        rw [hg0]
        rfl
      | succ m =>
        have h1 := hg (m + 1) (Nat.succ_le_succ (Nat.zero_le m))
        have h2 := h_inv.2 (m + 1) (Nat.succ_le_succ (Nat.zero_le m))
        unfold binomConv at h1 h2
        rw [Finset.sum_range_succ] at h1 h2
        simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, gaussMoment,
          mul_one] at h1 h2
        have hsum :
            (∑ k ∈ Finset.range (m + 1),
                (Nat.choose (m + 1) k : ℝ) * g k * gaussMoment C (m + 1 - k)) =
            (∑ k ∈ Finset.range (m + 1),
                (Nat.choose (m + 1) k : ℝ) * gaussMoment (-C) k * gaussMoment C (m + 1 - k)) :=
          Finset.sum_congr rfl fun k hk => by rw [ih k (Finset.mem_range.mp hk)]
        linarith
  · intro n x
    change binomConv (gaussMoment (-C)) (fun k => x ^ k) (n + 2) =
      x * binomConv (gaussMoment (-C)) (fun k => x ^ k) (n + 1) -
        ((n + 1 : ℕ) : ℝ) * C * binomConv (gaussMoment (-C)) (fun k => x ^ k) n
    rw [binomConv_succ, binomConv_shift_gaussMoment]
    have hpow : (fun k => x ^ (k + 1)) = (fun k => x * x ^ k) := by
      funext k
      ring
    rw [hpow, binomConv_mul_right]
    ring
