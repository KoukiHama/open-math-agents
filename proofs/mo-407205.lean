import OMAStatements.S_mo_407205
import Mathlib.NumberTheory.SmoothNumbers
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic

section

open OMA.S_mo_407205
open Finset Filter Real Chebyshev

namespace OMA.P_mo_407205

def block (x : ℕ) := (Ioc x (8*x)).filter Nat.Prime

lemma block_mem {x p : ℕ} : p ∈ block x ↔ x < p ∧ p ≤ 8*x ∧ p.Prime := by
  simp [block, and_assoc]

lemma block_sum (x : ℕ) : ∑ p ∈ block x, log p = theta (8*x : ℕ) - theta x := by
  simp only [block, theta, Nat.floor_natCast, sum_filter]
  rw [← sum_Ioc_consecutive _ x.zero_le (by omega : x ≤ 8*x), add_sub_cancel_left]

lemma tendsto_log_sqrt : Tendsto (fun x : ℕ => log x / √x) atTop (nhds 0) := by
  simp_rw [sqrt_eq_rpow]
  exact (isLittleO_log_rpow_atTop one_half_pos).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop

lemma block_bounds : ∀ᶠ x : ℕ in atTop, (x:ℝ) ≤ (block x).card * log x := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 (tendsto_log_sqrt.eventually_le_const (u := 1/64) (by norm_num))
  filter_upwards [eventually_ge_atTop (M+8)] with x hx
  have h8 : (8:ℝ) ≤ x := by exact_mod_cast (show 8 ≤ x by omega)
  have hN := hM (8*x) (by omega)
  have H := theta_ge (8*x)
  have hu := theta_le_log4_mul_x (x := x) (by positivity)
  have hs : ∑ p ∈ block x, log p ≤ (block x).card * (2 * log x) := by
    rw [← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun p hp => ?_
    have h := block_mem.1 hp
    refine (log_le_log (mod_cast h.2.2.pos) (?_ : (p:ℝ) ≤ x^2)).trans_eq (by rw [log_pow]; norm_num)
    exact_mod_cast h.2.1.trans (by nlinarith : 8*x ≤ x^2)
  rw [block_sum] at hs
  rw [div_le_iff₀ (sqrt_pos.2 (Nat.cast_pos.2 (by omega : 0 < 8*x)))] at hN
  push_cast at H hN hs
  have hl : log (8*x+1) ≤ 2 * log (8*x) :=
    (log_le_log (by positivity) (by nlinarith : (8*x+1:ℝ) ≤ (8*x)^2)).trans_eq (by rw [log_pow]; norm_num)
  rw [show (4:ℝ) = 2^2 by norm_num, log_pow] at hu
  push_cast at hu
  nlinarith [mul_le_mul_of_nonneg_left hN (sqrt_nonneg (8*x)), sq_sqrt (show (0:ℝ) ≤ 8*x by positivity),
    mul_le_mul_of_nonneg_left (one_le_sqrt.2 (show (1:ℝ) ≤ 8*x by linarith)) (sqrt_nonneg (8*x)),
    mul_le_mul_of_nonneg_right (one_sub_inv_le_log_of_pos two_pos) x.cast_nonneg]

lemma block_recip (x : ℕ) (hx : 1 < x) : ∑ p ∈ block x, (p:ℝ)⁻¹ ≤ 8 * log 4 / log x := by
  have hx0 : (0:ℝ) < x := by exact_mod_cast (zero_lt_one.trans hx)
  have h1 : ∑ p ∈ block x, (p:ℝ)⁻¹ ≤ (block x).card * (x:ℝ)⁻¹ := by
    rw [← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun p hp => inv_anti₀ hx0 (mod_cast (block_mem.1 hp).1.le)
  have h2 : (block x).card * log x ≤ ∑ p ∈ block x, log p := by
    rw [← nsmul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun p hp => log_le_log hx0 (mod_cast (block_mem.1 hp).1.le)
  rw [block_sum] at h2
  have := theta_le_log4_mul_x (x := (8*x : ℕ)) (Nat.cast_nonneg _)
  refine h1.trans ?_
  rw [← div_eq_mul_inv, div_le_div_iff₀ hx0 (log_pos (mod_cast hx))]
  push_cast at this h2
  linarith [theta_nonneg x]

lemma next_exists (y : ℕ) : ∀ᶠ x : ℕ in atTop, 8*y < x ∧ (x:ℝ) ≤ (block x).card * log x ∧
    2 ^ (8*y+1).primesBelow.card * (log x / √x) ≤ (1/2:ℝ)^y ∧ ∑ p ∈ block x, (p:ℝ)⁻¹ ≤ (1/2)^y := by
  have h0 : (0:ℝ) < (1/2)^y := by positivity
  have h1 := (tendsto_log_sqrt.const_mul (2 ^ (8*y+1).primesBelow.card : ℝ)).eventually_le_const (by rwa [mul_zero])
  have h2 := ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop (8 * log 4)).eventually_le_const h0
  filter_upwards [eventually_gt_atTop (8*y), eventually_gt_atTop 1, block_bounds, h1, h2] with x a b c d e
  exact ⟨a, c, d, (block_recip x b).trans e⟩

end OMA.P_mo_407205

open OMA.P_mo_407205

theorem OMA.solution : type_of% @OMA.S_mo_407205.main := by
  classical
  choose f h1 h2 h3 h4 using fun y => (next_exists y).exists
  let a : ℕ → ℕ := Nat.rec 0 fun _ y => f y
  have hm : StrictMono a := strictMono_nat_of_lt_succ fun n => (by omega : _ ≤ 8 * a n).trans_lt (h1 _)
  let P : Set ℕ := {p | ∃ n, p ∈ block (f (a n))}
  have hbig n : (f (a n) : ℝ) ≤ count P (8 * f (a n)) * log (f (a n)) := by
    refine (h2 _).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_le_card fun p hp => ?_)) (log_natCast_nonneg _))
    have h := block_mem.1 hp
    refine mem_filter.2 ⟨mem_Icc.2 ⟨h.2.2.one_lt.le, h.2.1⟩, ?_⟩
    rw [h.2.2.primeFactors]
    exact fun q hq => mem_singleton.1 hq ▸ ⟨n, hp⟩
  have hsmall n : normalized P (f (a n)) ≤ (1/2)^(a n) := by
    refine le_trans ?_ (h3 _)
    have : count P (f (a n)) ≤ 2 ^ (8*a n+1).primesBelow.card * (f (a n)).sqrt := by
      refine (card_le_card fun m hm' => ?_).trans (Nat.smoothNumbersUpTo_card_le _ (8*a n+1))
      rw [mem_filter, mem_Icc] at hm'
      refine Nat.mem_smoothNumbersUpTo.2 ⟨hm'.1.2, Nat.mem_smoothNumbers_of_primeFactors_subset (by omega) fun p hp => mem_range.2 ?_⟩
      obtain ⟨j, hj⟩ := hm'.2 p hp
      have h := block_mem.1 hj
      have : j+1 < n+1 := hm.lt_iff_lt.1 (h.1.trans_le ((Nat.le_of_mem_primeFactors hp).trans hm'.1.2))
      have : f (a j) ≤ a n := hm.monotone (Nat.le_of_lt_succ this)
      omega
    have hc : (count P (f (a n)) : ℝ) ≤ 2 ^ (8*a n+1).primesBelow.card * √(f (a n)) :=
      (Nat.cast_le.2 this).trans (by push_cast; gcongr; exact nat_sqrt_le_real_sqrt)
    unfold normalized
    rw [mul_div_assoc]
    refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq ?_
    rw [mul_assoc, mul_div_left_comm, sqrt_div_self, ← div_eq_mul_inv]
  have hsum : Summable (fun p : P => ((p : ℕ) : ℝ)⁻¹) := by
    have hg : Summable fun z : Σ n, block (f (a n)) => (z.2.1 : ℝ)⁻¹ :=
      (summable_sigma_of_nonneg fun _ => by positivity).2 ⟨fun _ => .of_finite,
        .of_nonneg_of_le (fun _ => by positivity) (fun n =>
          ((block (f (a n))).tsum_subtype fun p : ℕ => (p:ℝ)⁻¹).trans_le ((h4 (a n)).trans
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) (hm.le_apply (x := n))))) summable_geometric_two⟩
    exact (hg.comp_injective (i := fun p : P => ⟨p.2.choose, p.1, p.2.choose_spec⟩)
      fun p q h => Subtype.ext (congrArg (·.2.1) h) :)
  have key (ε : ℝ) (hε : 0 < ε) (N : ℕ) : ∃ n, N ≤ f (a n) ∧ normalized P (f (a n)) < ε := by
    obtain ⟨n, hn, hN⟩ := ((((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) one_half_lt_one).comp
      hm.tendsto_atTop).eventually_lt_const hε).and (eventually_ge_atTop N)).exists
    exact ⟨n, (hN.trans hm.le_apply).trans (hm n.lt_succ_self).le, (hsmall n).trans_lt hn⟩
  refine ⟨P, fun p ⟨n, hn⟩ => (block_mem.1 hn).2.2, hsum, fun ε hε N => ?_,
    ⟨1/8, by norm_num, fun N => ⟨8 * f (a N), ?_, ?_⟩⟩, fun ε hε N => ?_⟩
  · obtain ⟨n, h⟩ := key ε hε N
    exact ⟨_, h⟩
  · have : N ≤ a N := hm.le_apply
    have := h1 (a N)
    omega
  · have hx : (0:ℝ) < f (a N) := Nat.cast_pos.2 (by have := h1 (a N); omega)
    unfold normalized
    rw [le_div_iff₀ (by have := h1 (a N); exact Nat.cast_pos.2 (by omega))]
    push_cast
    have := log_le_log hx (by linarith : (f (a N):ℝ) ≤ 8 * f (a N))
    linarith [hbig N, mul_le_mul_of_nonneg_left this (count P (8 * f (a N))).cast_nonneg]
  · obtain ⟨n, hn, h⟩ := key ε hε N
    have hx : (0:ℝ) < f (a n) := Nat.cast_pos.2 (by have := h1 (a n); omega)
    have hc : (0:ℝ) < count P (8 * f (a n)) := pos_of_mul_pos_left (hx.trans_le (hbig n)) (log_natCast_nonneg _)
    rw [normalized, div_lt_iff₀ hx] at h
    refine ⟨_, hn, (div_lt_iff₀ hc).2 (lt_of_mul_lt_mul_right (h.trans_le ?_) (log_natCast_nonneg (f (a n))))⟩
    rw [mul_assoc]
    gcongr
    exact hbig n

end
