import OMAReductions.R_Erdos138_erdos_138_variants_upper_R1
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
Gowers' generalized von Neumann theorem over `ZMod P` (`Erdos138.erdos_138.variants.upper.R1.H1`).
-/

namespace OMA.Erdos138GvN

open Finset

private lemma avg_pow_le {ι : Type*} [Fintype ι] [Nonempty ι] (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    (n : ℕ) : ((Fintype.card ι : ℝ)⁻¹ * ∑ i, a i) ^ n ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i, a i ^ n := by
  simp only [mul_sum]
  exact Real.pow_arith_mean_le_arith_mean_pow _ _ _ (fun _ _ => by positivity) (by simp)
    (fun i _ => ha i) n

private lemma gowers_succ_eq {P : ℕ} [NeZero P] {m : ℕ} (u : ZMod P → ℝ) :
    ∑ h' : Fin (m + 1) → ZMod P, ∑ x : ZMod P,
        ∏ ω' : Fin (m + 1) → Bool,
          u (x + ∑ i, if ω' i then h' i else 0) =
      ∑ a : ZMod P, ∑ x : ZMod P, ∑ h : Fin m → ZMod P,
        ∏ ω : Fin m → Bool,
          (u (x + ∑ i, if ω i then h i else 0) *
            u ((x + ∑ i, if ω i then h i else 0) + a)) := by
  rw [← (Fin.snocEquiv fun _ => ZMod P).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun h _ => ?_
  rw [← (Fin.snocEquiv fun _ => Bool).prod_comp, Fintype.prod_prod_type, Fintype.prod_bool,
    ← prod_mul_distrib]
  simp [Fin.sum_univ_castSucc, mul_comm, add_assoc]

private theorem gvN_general {P : ℕ} [NeZero P] [Fact P.Prime] :
    ∀ (n : ℕ) (u : ZMod P → ℝ)
      (g : Fin (n + 1) → ZMod P → ℝ), (∀ i z, |g i z| ≤ 1) →
      ∀ (c : Fin (n + 1) → ZMod P), (∀ i, c i ≠ 0) →
        |((P : ℝ) ^ 2)⁻¹ * ∑ y : ZMod P, ∑ r : ZMod P,
            u y * ∏ i, g i (y + c i * r)| ^ (2 ^ (n + 1)) ≤
          ((P : ℝ) ^ (n + 2))⁻¹ * ∑ x : ZMod P, ∑ h : Fin (n + 1) → ZMod P,
            ∏ ω : Fin (n + 1) → Bool,
              u (x + ∑ i, if ω i then h i else 0)
  | 0, u, g, hg, c, hc => by
    have hP : (P : ℝ) ≠ 0 := NeZero.ne _
    have hg0 : |∑ z, g 0 z| ≤ P :=
      (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun z _ => hg 0 z).trans_eq (by simp))
    have hin : ∀ y, ∑ r, g 0 (y + c 0 * r) = ∑ z, g 0 z := fun y =>
      ((Equiv.mulLeft₀ _ (hc 0)).trans (Equiv.addLeft y)).sum_comp _
    have hU : ∑ x : ZMod P, ∑ h : Fin 1 → ZMod P, ∏ ω : Fin 1 → Bool,
        u (x + ∑ i, if ω i then h i else 0) = (∑ x, u x) ^ 2 := by
      rw [sum_comm, gowers_succ_eq u, sum_comm, sq, sum_mul_sum]
      refine sum_congr rfl fun x _ => ?_
      simpa using Equiv.sum_comp (Equiv.addLeft x) fun y => u x * u y
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, ← mul_sum, hin, ← sum_mul, hU]
    have h2 := pow_le_pow_left₀ (abs_nonneg _) hg0 2
    rw [sq_abs] at h2
    rw [pow_one, sq_abs, mul_pow, mul_pow, ← mul_assoc]
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_
    field_simp
    ring
  | n + 1, u, g, hg, c, hc => by
    let cL := c (Fin.last (n + 1))
    let ut (t y : ZMod P) : ℝ := u y * u (y + -cL * t)
    let gt (t : ZMod P) (i : Fin (n + 1)) (w : ZMod P) : ℝ :=
      g i.castSucc w * g i.castSucc (w + (c i.castSucc - cL) * t)
    let Xt (t : ZMod P) : ℝ :=
      ((P : ℝ) ^ 2)⁻¹ * ∑ y : ZMod P, ∑ r : ZMod P,
        ut t y * ∏ i, gt t i (y + c i.castSucc * r)
    let F (y r : ZMod P) : ℝ := u y * ∏ i : Fin (n + 1), g i.castSucc (y + c i.castSucc * r)
    let B (z : ZMod P) : ℝ := ∑ r, F (z - cL * r) r
    have hS : ∑ y : ZMod P, ∑ r : ZMod P, u y * ∏ i, g i (y + c i * r) =
        ∑ z, g (Fin.last (n + 1)) z * B z := by
      simp only [B, mul_sum]
      refine sum_comm.trans (.trans (sum_congr rfl fun r _ => ?_) sum_comm)
      refine Fintype.sum_equiv (Equiv.addRight (cL * r)) _ _ fun y => ?_
      simp [F, cL, Fin.prod_univ_castSucc]
      ring
    have hB : ∑ z, B z ^ 2 = ∑ t, ∑ y : ZMod P, ∑ r : ZMod P,
        ut t y * ∏ i, gt t i (y + c i.castSucc * r) := by
      have h1 : ∀ z, B z ^ 2 = ∑ t, ∑ r, F (z - cL * r) r * F (z - cL * (r + t)) (r + t) := by
        intro z
        simp only [B, sq, sum_mul_sum]
        refine (sum_congr rfl fun r _ => ?_).trans sum_comm
        exact (Equiv.sum_comp (Equiv.addLeft r) fun s => F (z - cL * r) r * F (z - cL * s) s).symm
      simp only [h1]
      rw [sum_comm]
      refine sum_congr rfl fun t _ => sum_comm.trans (.trans (sum_congr rfl fun r _ => ?_) sum_comm)
      rw [← Equiv.sum_comp (Equiv.addRight (cL * r))]
      refine sum_congr rfl fun y _ => ?_
      simp only [F, ut, gt, Equiv.coe_addRight, add_sub_cancel_right, prod_mul_distrib]
      ring_nf
      ring_nf
    have hS2 : |((P : ℝ) ^ 2)⁻¹ * ∑ y : ZMod P, ∑ r : ZMod P,
        u y * ∏ i, g i (y + c i * r)| ^ 2 ≤ (P : ℝ)⁻¹ * ∑ t, |Xt t| := by
      have h0 := avg_pow_le (fun z => |(P : ℝ)⁻¹ * B z|) (fun _ => abs_nonneg _) 2
      simp only [ZMod.card, sq_abs] at h0
      refine (pow_le_pow_left₀ (abs_nonneg _) ?_ 2).trans (h0.trans ?_)
      · rw [hS, sq, mul_inv, mul_assoc, abs_mul, abs_inv, Nat.abs_cast, mul_sum]
        gcongr
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
        rw [mul_left_comm, abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (hg _ _)
      · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        simp only [mul_pow, inv_pow, ← mul_sum]
        rw [hB, mul_sum]
        exact sum_le_sum fun t _ => le_abs_self _
    rw [pow_succ' 2, pow_mul]
    refine (pow_le_pow_left₀ (sq_nonneg _) hS2 _).trans ?_
    have h0 := avg_pow_le (fun t => |Xt t|) (fun _ => abs_nonneg _) (2 ^ (n + 1))
    rw [ZMod.card] at h0
    refine h0.trans ((mul_le_mul_of_nonneg_left (sum_le_sum fun t _ =>
      gvN_general n (ut t) (gt t) (fun i z => ?_) _ fun i => hc i.castSucc)
      (by positivity)).trans_eq ?_)
    · simp only [gt, abs_mul]
      exact mul_le_one₀ (hg _ _) (abs_nonneg _) (hg _ _)
    · rw [← mul_sum, ← mul_assoc, ← mul_inv, ← pow_succ']
      congr 1
      refine .trans ?_ ((gowers_succ_eq u).symm.trans sum_comm)
      refine .trans ?_ (Equiv.sum_comp (Equiv.mulLeft₀ (-cL) (neg_ne_zero.2 (hc _))) _)
      rfl

end OMA.Erdos138GvN

theorem OMA.solution : OMA.R_Erdos138_erdos_138_variants_upper_R1.H1 := by
  intro k _ P _ hP hkP f hf j₀
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  let c : Fin (n + 1) → ZMod P := fun i => (j₀.succAbove i).1 - (j₀.1 : ZMod P)
  have hc : ∀ i, c i ≠ 0 := fun i h0 => Fin.succAbove_ne j₀ i <| Fin.ext <|
    ((ZMod.natCast_eq_natCast_iff _ _ _).1 (sub_eq_zero.1 h0)).eq_of_lt_of_lt
      ((j₀.succAbove i).2.trans_le hkP) (j₀.2.trans_le hkP)
  have hsum :
      ∑ x : ZMod P, ∑ r : ZMod P, ∏ j : Fin (n + 2), f j (x + (j.1 : ZMod P) * r) =
        ∑ y : ZMod P, ∑ r : ZMod P, f j₀ y * ∏ i, f (j₀.succAbove i) (y + c i * r) := by
    refine Finset.sum_comm.trans (.trans (Finset.sum_congr rfl fun r _ => ?_) Finset.sum_comm)
    refine Fintype.sum_equiv (Equiv.addRight ((j₀.1 : ZMod P) * r)) _ _ fun x => ?_
    rw [Fin.prod_univ_succAbove _ j₀]
    simp [c, sub_mul]
  rw [hsum]
  exact @OMA.Erdos138GvN.gvN_general P _ ⟨hP⟩ n _ _ (fun i => hf _) c hc
