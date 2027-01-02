import OMAStatements.S_mo_234932_c2
import Mathlib

namespace CE
open OMA.S_mo_234932_c2

def ρ : ℕ → ℕ
  | 0 => 0
  | k + 1 => if ρ k ≤ 2 * k then (k + 1) ^ 2 else ρ k + 1

lemma ρ_lt (k : ℕ) : ρ k < ρ (k + 1) := by
  rw [ρ]
  split_ifs
  · nlinarith
  · omega

lemma trigger (N : ℕ) : ∃ k ≥ N, ρ k ≤ 2 * k := by
  by_contra! hc
  have key : ∀ j, ρ (N + j) = ρ N + j := fun j => by
    induction j with
    | zero => rfl
    | succ j ih => exact (if_neg (hc (N + j) (by omega)).not_ge).trans (congrArg (· + 1) ih)
  have := hc (N + ρ N) (by omega)
  rw [key] at this
  omega

noncomputable def π (k : ℕ) : ℂ := (1 / 2) ^ ρ k
noncomputable def w (k : ℕ) : ℂ := (1 / 2) ^ (ρ (k + 1) - ρ k)
noncomputable def c : ℕ → ℂ := Function.extend (fun k => 2 ^ (k + 1)) w 0

lemma c_pow (k : ℕ) : c (2 ^ (k + 1)) = w k :=
  Function.Injective.extend_apply (fun a b h => by
    have := Nat.pow_right_injective le_rfl h; omega) _ _ _

lemma c_zero {i : ℕ} (h : ¬∃ k, 2 ^ (k + 1) = i) : c i = 0 := Function.extend_apply' _ _ _ h

lemma c_le (i : ℕ) : ‖c i‖ ≤ 1 / 2 := by
  by_cases h : ∃ k, 2 ^ (k + 1) = i
  · obtain ⟨k, rfl⟩ := h
    rw [c_pow, w, norm_pow]
    exact (pow_le_of_le_one (norm_nonneg _) (by norm_num) (by have := ρ_lt k; omega)).trans (by norm_num)
  · simp [c_zero h]

noncomputable def W (x : SeqSpace) : SeqSpace := fun i => c i * x (i / 2)

noncomputable def T (x : SeqSpace) : SeqSpace := x - W x

lemma W_le (x : SeqSpace) (i : ℕ) : ‖W x i‖ ≤ ‖x (i / 2)‖ / 2 :=
  (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right (c_le i) (norm_nonneg _)).trans_eq (by ring))

lemma contRapid : ContinuousOnRapid T := fun p => ⟨2 * p, 2, two_pos, fun x _ C hC hx j => by
  have h1 : ((j : ℝ) + 1) ^ p * ‖x j‖ ≤ C := (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)) (by omega)) (norm_nonneg _)).trans (hx j)
  have h2 : ((j : ℝ) + 1) ^ p * ‖W x j‖ ≤ C := by
    rcases eq_or_ne j 1 with rfl | hj
    · simp [W, c_zero, hC]
    refine (mul_le_mul ?_ ((W_le x j).trans (half_le_self (norm_nonneg _))) (norm_nonneg _)
      (by positivity)).trans (hx (j / 2))
    rw [pow_mul]
    gcongr
    exact_mod_cast show j + 1 ≤ (j / 2 + 1) ^ 2 by
      nlinarith [Nat.le_self_pow two_ne_zero (j / 2), show j ≤ 3 * (j / 2) by omega]
  exact (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)).trans (by linarith)⟩

lemma contDual : ContinuousOnDual T := fun p => ⟨p, 2, two_pos, fun x C hC hx j => by
  have h : ‖W x j‖ ≤ C * ((j : ℝ) + 1) ^ p :=
    ((W_le x j).trans (half_le_self (norm_nonneg _))).trans
      ((hx (j / 2)).trans (by gcongr; exact Nat.div_le_self _ _))
  exact (norm_sub_le _ _).trans (by linarith [hx j])⟩

lemma linT : LinearOnDual T :=
  ⟨fun x y _ _ => funext fun i => by simp [T, W]; ring,
    fun a x _ => funext fun i => by simp [T, W]; ring⟩

lemma W_sq_sum (x : HilbertSeq) (s : Finset ℕ) :
    ∑ i ∈ s, ‖W x i‖ ^ (2 : ENNReal).toReal ≤ (3 / 4 * ‖x‖) ^ (2 : ENNReal).toReal := by
  have h : HasSum (fun k => ‖x k‖ ^ 2) (‖x‖ ^ 2) := by
    simpa using lp.hasSum_norm (p := 2) (by norm_num) x
  have h2 := sum_le_hasSum s (fun _ _ => by positivity)
    (HasSum.even_add_odd (f := fun i => ‖x (i / 2)‖ ^ 2) (by simpa using h)
      (by simpa [Nat.mul_add_div] using h))
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  refine (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (W_le x i) 2).trans ?_
  simp only [div_pow, ← Finset.sum_div]
  nlinarith [sq_nonneg ‖x‖]

noncomputable def Wop : HilbertSeq →L[ℂ] HilbertSeq :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨W x, memℓp_gen' (W_sq_sum x)⟩
      map_add' := fun x y => lp.ext (funext fun i => mul_add _ _ _)
      map_smul' := fun a x => lp.ext (funext fun i => mul_left_comm _ _ _) }
    (3 / 4) fun x => lp.norm_le_of_forall_sum_le (by norm_num) (by positivity) (W_sq_sum x)

lemma isoT : IsoOnHilbert T :=
  ⟨1 - Wop, isUnit_one_sub_of_norm_lt_one
    ((LinearMap.mkContinuous_norm_le _ (by norm_num) _).trans_lt (by norm_num)), fun _ => rfl⟩

lemma S_at (a : SeqSpace) (m i : ℕ) : (∑ j ∈ Finset.range m, a j • T (e j)) i =
    (if i < m then a i else 0) - c i * (if i / 2 < m then a (i / 2) else 0) := by
  simp [T, W, e, mul_sub, mul_comm]

lemma T_e (k : ℕ) : T (e (2 ^ k)) = e (2 ^ k) - w k • e (2 ^ (k + 1)) := by
  refine congrArg (e (2 ^ k) - ·) (funext fun i => ?_)
  by_cases h : ∃ m, 2 ^ (m + 1) = i
  · obtain ⟨m, rfl⟩ := h
    rcases eq_or_ne m k with rfl | h <;> simp only [W, c_pow] <;> simp [e, pow_succ, *]
  · simp [W, c_zero h, e, Ne.symm (not_exists.1 h k)]

lemma e1_in_span : InClosedSpan (fun j => T (e j)) (e 1) := by
  refine ⟨fun p => ⟨2 ^ p, fun j => ?_⟩, fun p ε hε => ?_⟩
  · by_cases h : j = 1 <;> simp [e, h]; norm_num
  obtain ⟨n0, hn0⟩ := exists_pow_lt_of_lt_one hε one_half_lt_one
  obtain ⟨n, hn, hρ⟩ := trigger (p + n0 + 1)
  set f : ℕ → SeqSpace := fun k => π k • e (2 ^ k) with hf
  refine ⟨∑ k ∈ Finset.range (n + 1), (f k - f (k + 1)), Submodule.sum_mem _ fun k _ => ?_, fun j => ?_⟩
  · rw [show f k - f (k + 1) = π k • T (e (2 ^ k)) by
      simp only [hf, T_e, smul_sub, smul_smul, π, w, pow_mul_pow_sub _ (ρ_lt k).le]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  rw [Finset.sum_range_sub', show f 0 = e 1 by simp [hf, π, ρ], sub_sub_cancel]
  by_cases h : j = 2 ^ (n + 1)
  · subst h
    have : ((2 : ℝ) ^ (n + 1) + 1) ^ p * (1 / 2) ^ ρ (n + 1) ≤ ε := by
      rw [show ρ (n + 1) = (n + 1) ^ 2 from if_pos hρ]
      calc _ ≤ ((2 : ℝ) ^ (n + 2)) ^ p * (1 / 2) ^ ((n + 2) * p + n0) := by
            gcongr ?_ ^ p * ?_
            · rw [pow_succ 2 (n + 1)]; linarith [one_le_pow₀ (M₀ := ℝ) (n := n + 1) one_le_two]
            · exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by nlinarith)
        _ = (1 / 2) ^ n0 := by rw [← pow_mul, pow_add (1 / 2 : ℝ), ← mul_assoc, ← mul_pow]; norm_num
        _ ≤ ε := hn0.le
    simpa [hf, e, π] using this
  · simp [hf, e, h, hε.le]

theorem disproof_aux : ¬ Basic (fun j => T (e j)) := by
  rintro ⟨_, hB⟩
  obtain ⟨a, ha, _⟩ := hB (e 1) e1_in_span
  have hrec : ∀ i, a i = e 1 i + c i * a (i / 2) := by
    intro i
    refine (sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))).symm
    obtain ⟨N, hN⟩ := ha 0 ε hε
    have := hN (max N (i + 1)) (le_max_left _ _) i
    rw [Pi.sub_apply, S_at, if_pos (by omega), if_pos (by omega)] at this
    simpa [sub_sub_eq_add_sub] using this
  have hcoef : ∀ k, a (2 ^ k) = π k := by
    intro k
    induction k with
    | zero => simp [hrec 1, c_zero, e, π, ρ]
    | succ k ih =>
      rw [hrec, c_pow, pow_succ, Nat.mul_div_cancel _ two_pos, ih, mul_comm (w k)]
      simp [e]
      exact pow_mul_pow_sub _ (ρ_lt k).le
  obtain ⟨N, hN⟩ := ha 2 (1 / 2) one_half_pos
  obtain ⟨k, hk, hρ⟩ := trigger N
  have := hN (2 ^ k) (hk.trans k.lt_two_pow_self.le) (2 ^ k)
  rw [Pi.sub_apply, S_at, if_neg (lt_irrefl _), if_pos (Nat.div_lt_self (by positivity) one_lt_two),
    zero_sub, sub_neg_eq_add, ← hrec, hcoef, π, norm_pow] at this
  have h : (1 : ℝ) ≤ (((2 ^ k : ℕ) : ℝ) + 1) ^ 2 * (1 / 2) ^ ρ k := calc
    (1 : ℝ) = (2 ^ k) ^ 2 * (1 / 2) ^ (2 * k) := by rw [pow_mul', ← mul_pow, ← mul_pow]; norm_num
    _ ≤ _ := by
      gcongr ?_ ^ 2 * ?_
      · push_cast; linarith
      · exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hρ
  norm_num at this h
  linarith

end CE

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_234932_c2.main) := by
  intro h
  exact CE.disproof_aux (h CE.T CE.linT CE.contRapid CE.contDual CE.isoT)
