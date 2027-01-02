import OMAReductions.R_arxiv_2408_08178_R1_H2_R1
import Mathlib

-- Step arxiv-2408.08178.R1.H2.R1.H2: hypothesis H2 of reduction arxiv-2408.08178.R1.H2.R1
-- Credit: @PythonProgrammer77
-- Source: K. Mahler (1935), Uber transzendente P-adische Zahlen, Compositio Math. 2, 259-275
-- Complete self-contained proof of the 2-logarithm p-adic Gelfond-Schneider theorem in C_p
-- via Schneider's method: ultrametric power-series division (Schwarz lemma), formal-derivative
-- algebraic independence of z and exp_p(c z), Siegel's lemma, and a Matrix.charpoly Liouville bound.

namespace OMA_Arxiv2408_H2

open OMA.S_arxiv_2408_08178 Polynomial Filter Topology BigOperators

-- =========================================================================
-- Section 1: Basic p-adic Norm and Valuation Helpers in C_p
-- =========================================================================

section PadicHelpers

variable (p : ℕ) [Fact p.Prime]

private lemma prime_two_le : 2 ≤ p := (Fact.out : p.Prime).two_le

private lemma prime_pos_real : (0 : ℝ) < (p : ℝ) := by
  exact_mod_cast (Fact.out : p.Prime).pos

private lemma prime_one_lt_real : (1 : ℝ) < (p : ℝ) := by
  exact_mod_cast (Fact.out : p.Prime).one_lt

private lemma inv_p_pos : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr (prime_pos_real p)

private lemma inv_p_lt_one : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (prime_one_lt_real p)

private lemma norm_ratCast_eq (q : ℚ) : ‖(q : ℂ_[p])‖ = ‖(q : ℚ_[p])‖ := by
  have h : ((q : ℚ_[p]) : ℂ_[p]) = (q : ℂ_[p]) := map_ratCast (algebraMap ℚ_[p] ℂ_[p]) q
  rw [← h, PadicComplex.norm_extends']

private lemma norm_intCast_eq (z : ℤ) : ‖(z : ℂ_[p])‖ = ‖(z : ℚ_[p])‖ := by
  simpa using norm_ratCast_eq p (z : ℚ)

private lemma norm_natCast_eq (n : ℕ) : ‖(n : ℂ_[p])‖ = ‖(n : ℚ_[p])‖ := by
  simpa using norm_intCast_eq p (n : ℤ)

private lemma norm_intCast_le_one (z : ℤ) : ‖(z : ℂ_[p])‖ ≤ 1 := by
  rw [norm_intCast_eq]
  exact Padic.norm_int_le_one z

private lemma norm_natCast_le_one (n : ℕ) : ‖(n : ℂ_[p])‖ ≤ 1 := by
  simpa using norm_intCast_le_one p (n : ℤ)

private lemma norm_p_cp : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  rw [norm_natCast_eq]
  exact Padic.norm_p

private lemma norm_natCast_eq_pow {n : ℕ} (hn : n ≠ 0) :
    ‖(n : ℂ_[p])‖ = ((p : ℝ)⁻¹) ^ (padicValNat p n) := by
  rw [norm_natCast_eq, Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr hn),
      Padic.valuation_natCast]
  rw [zpow_neg, zpow_natCast, inv_pow]

private lemma inv_nat_le_norm_natCast {n : ℕ} (hn : n ≠ 0) :
    ((n : ℝ))⁻¹ ≤ ‖(n : ℂ_[p])‖ := by
  rw [norm_natCast_eq_pow p hn, inv_pow]
  have hdvd : p ^ padicValNat p n ∣ n := pow_padicValNat_dvd
  have hle : p ^ padicValNat p n ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd
  have hleR : ((p : ℝ) ^ padicValNat p n) ≤ (n : ℝ) := by exact_mod_cast hle
  exact inv_anti₀ (pow_pos (prime_pos_real p) _) hleR

private lemma inv_abs_le_norm_intCast {z : ℤ} (hz : z ≠ 0) :
    ((|z| : ℤ) : ℝ)⁻¹ ≤ ‖(z : ℂ_[p])‖ := by
  have hna : z.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hz
  have hnorm : ‖(z : ℂ_[p])‖ = ‖(z.natAbs : ℂ_[p])‖ := by
    rcases Int.natAbs_eq z with h | h
    · conv_lhs => rw [h]
      simp
    · conv_lhs => rw [h]
      simp
  have habs : ((|z| : ℤ) : ℝ) = (z.natAbs : ℝ) := by
    rw [Int.abs_eq_natAbs z]
    simp
  rw [habs, hnorm]
  exact inv_nat_le_norm_natCast p hna

private lemma nat_le_p_pow_pred {n : ℕ} (hn : 1 ≤ n) : n ≤ p ^ (n - 1) := by
  have hp2 : 2 ≤ p := prime_two_le p
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : m + 1 ≤ p ^ m := ih (by omega)
    have h2 : 1 ≤ p ^ m := Nat.one_le_pow m p (Fact.out : p.Prime).pos
    calc m + 1 + 1 ≤ p ^ m + p ^ m := by omega
      _ = 2 * p ^ m := by ring
      _ ≤ p * p ^ m := Nat.mul_le_mul_right _ hp2
      _ = p ^ (m + 1) := by rw [pow_succ']

private lemma padicValNat_factorial_le (n : ℕ) : padicValNat p n.factorial ≤ n := by
  have hb : Nat.log p n < Nat.log p n + 1 := Nat.lt_succ_self _
  rw [padicValNat_factorial hb]
  have hreal : ((∑ i ∈ Finset.Ico 1 (Nat.log p n + 1), n / p ^ i : ℕ) : ℝ) ≤ (n : ℝ) := by
    rw [Nat.cast_sum]
    have hterm : ∀ i ∈ Finset.Ico 1 (Nat.log p n + 1),
        ((n / p ^ i : ℕ) : ℝ) ≤ (n : ℝ) * ((p : ℝ)⁻¹) ^ i := by
      intro i _
      rw [inv_pow, ← div_eq_mul_inv]
      have hppos : (0 : ℝ) < (p : ℝ) ^ i := pow_pos (prime_pos_real p) i
      rw [le_div_iff₀ hppos]
      exact_mod_cast Nat.div_mul_le_self n (p ^ i)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    have hgeom : ∑ i ∈ Finset.Ico 1 (Nat.log p n + 1), ((p : ℝ)⁻¹) ^ i ≤ 1 := by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast prime_two_le p
      have hhalf : (p : ℝ)⁻¹ ≤ (1 / 2 : ℝ) := by
        rw [inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) hp2
      have hle2 : ∑ i ∈ Finset.Ico 1 (Nat.log p n + 1), ((p : ℝ)⁻¹) ^ i ≤
          ∑ i ∈ Finset.Ico 1 (Nat.log p n + 1), (1 / 2 : ℝ) ^ i :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (inv_p_pos p).le hhalf i
      refine hle2.trans ?_
      have hsum : ∀ k : ℕ, ∑ i ∈ Finset.Ico 1 (k + 1), (1 / 2 : ℝ) ^ i = 1 - (1 / 2 : ℝ) ^ k := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ k + 1), ih]
          ring
      rw [hsum]
      have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (Nat.log p n) := by positivity
      linarith
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  exact_mod_cast hreal

private lemma norm_factorial_ge (n : ℕ) : ((p : ℝ)⁻¹) ^ n ≤ ‖(n.factorial : ℂ_[p])‖ := by
  rw [norm_natCast_eq_pow p (Nat.factorial_ne_zero n)]
  exact pow_le_pow_of_le_one (inv_p_pos p).le (inv_p_lt_one p).le (padicValNat_factorial_le p n)

private lemma norm_sum_le_of_forall_le {ι : Type*} (s : Finset ι) (f : ι → ℂ_[p]) {B : ℝ}
    (hB : 0 ≤ B) (hf : ∀ i ∈ s, ‖f i‖ ≤ B) : ‖∑ i ∈ s, f i‖ ≤ B :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hB hf

private lemma norm_sub_le_max (x y : ℂ_[p]) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg]
  simpa [norm_neg] using IsUltrametricDist.norm_add_le_max x (-y)

private lemma norm_tsum_le_of_forall_le {ι : Type*} (f : ι → ℂ_[p]) {B : ℝ}
    (hB : 0 ≤ B) (hf : ∀ i, ‖f i‖ ≤ B) : ‖∑' i, f i‖ ≤ B := by
  by_cases hne : Nonempty ι
  · exact (IsUltrametricDist.norm_tsum_le f).trans (ciSup_le hf)
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    simp [hB]

private lemma norm_eq_one_of_sub_one_lt_one {u : ℂ_[p]} (hu : ‖u - 1‖ < 1) : ‖u‖ = 1 := by
  have h1 : ‖(1 : ℂ_[p])‖ = 1 := norm_one
  have hne : ‖u - 1‖ ≠ ‖(1 : ℂ_[p])‖ := by rw [h1]; exact ne_of_lt hu
  have hadd := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne
  rw [sub_add_cancel, h1, max_eq_right hu.le] at hadd
  exact hadd

private lemma ne_zero_of_sub_one_lt_one {u : ℂ_[p]} (hu : ‖u - 1‖ < 1) : u ≠ 0 := by
  intro h
  have := norm_eq_one_of_sub_one_lt_one p hu
  rw [h, norm_zero] at this
  norm_num at this

private lemma sub_one_mul_lt_one {u v : ℂ_[p]} (hu : ‖u - 1‖ < 1) (hv : ‖v - 1‖ < 1) :
    ‖u * v - 1‖ < 1 := by
  have hdec : u * v - 1 = (u - 1) * v + (v - 1) := by ring
  rw [hdec]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ hv)
  rw [norm_mul, norm_eq_one_of_sub_one_lt_one p hv, mul_one]
  exact hu

private lemma sub_one_inv_lt_one {u : ℂ_[p]} (hu : ‖u - 1‖ < 1) : ‖u⁻¹ - 1‖ < 1 := by
  have hunz : u ≠ 0 := ne_zero_of_sub_one_lt_one p hu
  have hdec : u⁻¹ - 1 = -(u⁻¹ * (u - 1)) := by field_simp [hunz]; ring
  rw [hdec, norm_neg, norm_mul, norm_inv, norm_eq_one_of_sub_one_lt_one p hu, inv_one, one_mul]
  exact hu

private lemma sub_one_pow_lt_one {u : ℂ_[p]} (hu : ‖u - 1‖ < 1) (k : ℕ) :
    ‖u ^ k - 1‖ < 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    exact sub_one_mul_lt_one p ih hu

private lemma sub_one_zpow_lt_one {u : ℂ_[p]} (hu : ‖u - 1‖ < 1) (k : ℤ) :
    ‖u ^ k - 1‖ < 1 := by
  cases k with
  | ofNat n => simpa using sub_one_pow_lt_one p hu n
  | negSucc n =>
    rw [zpow_negSucc]
    exact sub_one_inv_lt_one p (sub_one_pow_lt_one p hu (n + 1))

private lemma norm_pow_p_sub_one_le {u : ℂ_[p]} (hu : ‖u - 1‖ < 1) :
    ‖u ^ p - 1‖ ≤ max ((p : ℝ)⁻¹ * ‖u - 1‖) (‖u - 1‖ ^ p) := by
  set ε : ℂ_[p] := u - 1
  have hu_eq : u = 1 + ε := by simp [ε]
  have hbin : u ^ p - 1 = ∑ k ∈ Finset.Icc 1 p, (Nat.choose p k : ℂ_[p]) * ε ^ k := by
    rw [hu_eq, add_comm, add_pow]
    have h0 : Finset.range (p + 1) = insert 0 (Finset.Icc 1 p) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [h0, Finset.sum_insert (by simp)]
    simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one, add_sub_cancel_left]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hbin]
  refine norm_sum_le_of_forall_le p _ _ (by positivity) fun k hk => ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hkp : k ≤ p := (Finset.mem_Icc.mp hk).2
  by_cases hkeq : k = p
  · subst hkeq
    simp only [Nat.choose_self, Nat.cast_one, one_mul, norm_pow]
    exact le_max_right _ _
  · have hklt : k < p := lt_of_le_of_ne hkp hkeq
    have hdvd : p ∣ Nat.choose p k := (Fact.out : p.Prime).dvd_choose_self (by omega) hklt
    obtain ⟨m, hm⟩ := hdvd
    have hch : ‖(Nat.choose p k : ℂ_[p])‖ ≤ (p : ℝ)⁻¹ := by
      rw [hm, Nat.cast_mul, norm_mul, norm_p_cp p]
      have hm1 := norm_natCast_le_one p m
      nlinarith [inv_p_pos p]
    have hpow : ‖ε ^ k‖ ≤ ‖ε‖ := by
      rw [norm_pow]
      have h1 : ‖ε‖ ^ k ≤ ‖ε‖ ^ 1 := pow_le_pow_of_le_one (norm_nonneg _) hu.le hk1
      simpa using h1
    rw [norm_mul]
    exact (mul_le_mul hch hpow (norm_nonneg _) (inv_p_pos p).le).trans (le_max_left _ _)

private lemma exists_pow_p_sub_one_lt {u : ℂ_[p]} (hu : ‖u - 1‖ < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℕ, ‖u ^ (p ^ r) - 1‖ < δ := by
  set q : ℝ := max (p : ℝ)⁻¹ ‖u - 1‖
  have hq0 : 0 ≤ q := le_trans (inv_p_pos p).le (le_max_left _ _)
  have hq1 : q < 1 := max_lt (inv_p_lt_one p) hu
  have hstep : ∀ r : ℕ, ‖u ^ (p ^ r) - 1‖ ≤ q ^ (r + 1) := by
    intro r
    induction r with
    | zero =>
      simp only [pow_zero, pow_one, zero_add]
      exact le_max_right (p : ℝ)⁻¹ ‖u - 1‖
    | succ r ih =>
      rw [pow_succ, pow_mul]
      have hlt1 : ‖u ^ (p ^ r) - 1‖ < 1 :=
        lt_of_le_of_lt ih (pow_lt_one₀ hq0 hq1 (Nat.succ_ne_zero r))
      refine (norm_pow_p_sub_one_le p hlt1).trans (max_le ?_ ?_)
      · calc (p : ℝ)⁻¹ * ‖u ^ (p ^ r) - 1‖
            ≤ q * q ^ (r + 1) := mul_le_mul (le_max_left _ _) ih (norm_nonneg _) hq0
          _ = q ^ (r + 2) := by ring
      · have hp2 : 2 ≤ p := prime_two_le p
        calc ‖u ^ (p ^ r) - 1‖ ^ p
            ≤ (q ^ (r + 1)) ^ p := pow_le_pow_left₀ (norm_nonneg _) ih p
          _ = q ^ ((r + 1) * p) := by rw [← pow_mul]
          _ ≤ q ^ (r + 2) := pow_le_pow_of_le_one hq0 hq1.le (by nlinarith)
  obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one hδ hq1
  refine ⟨r, lt_of_le_of_lt (hstep r) ?_⟩
  exact lt_of_le_of_lt (pow_le_pow_of_le_one hq0 hq1.le (Nat.le_succ r)) hr

-- =========================================================================
-- Section 2: p-adic Logarithm and Exponential via Polynomial Truncation
-- =========================================================================

private lemma summable_nat_mul_pow_of_lt_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun n : ℕ => (n : ℝ) * r ^ n := by
  by_cases hr : r = 0
  · subst hr
    have hz : (fun n : ℕ => (n : ℝ) * (0 : ℝ) ^ n) = 0 := by
      funext n
      cases n with
      | zero => simp
      | succ n => simp [zero_pow (Nat.succ_ne_zero n)]
    rw [hz]
    exact summable_zero
  · have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr)
    let t : ℝ := (1 - r) / (2 * r)
    have htpos : 0 < t := div_pos (by linarith) (by positivity)
    have hbern : ∀ n : ℕ, (n : ℝ) * t ≤ (1 + t) ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have h1 : (1 : ℝ) ≤ (1 + t) ^ n := one_le_pow₀ (by linarith)
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, pow_succ]
        nlinarith
    have hrt : r * (1 + t) = (1 + r) / 2 := by
      dsimp only [t]
      field_simp [hrpos.ne']
      ring
    have hbd : ∀ n : ℕ, (n : ℝ) * r ^ n ≤ t⁻¹ * ((1 + r) / 2) ^ n := by
      intro n
      have h1 : (n : ℝ) * r ^ n = t⁻¹ * ((n : ℝ) * t * r ^ n) := by
        field_simp [htpos.ne']
      rw [h1, ← hrt, mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr htpos).le
      calc (n : ℝ) * t * r ^ n ≤ (1 + t) ^ n * r ^ n :=
            mul_le_mul_of_nonneg_right (hbern n) (by positivity)
        _ = r ^ n * (1 + t) ^ n := by ring
    exact Summable.of_nonneg_of_le (fun _ => by positivity) hbd
      ((summable_geometric_of_lt_one (by linarith) (by linarith)).mul_left _)

private lemma summable_norm_log_term {a : ℂ_[p]} (ha : ‖a‖ < 1) :
    Summable fun j : ℕ => ‖(-1 : ℂ_[p]) ^ j * a ^ (j + 1) / ((j + 1 : ℕ) : ℂ_[p])‖ := by
  have hbound : ∀ j : ℕ, ‖(-1 : ℂ_[p]) ^ j * a ^ (j + 1) / ((j + 1 : ℕ) : ℂ_[p])‖ ≤
      ((j + 1 : ℕ) : ℝ) * ‖a‖ ^ (j + 1) := by
    intro j
    rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
    have hinv := inv_nat_le_norm_natCast p (Nat.succ_ne_zero j)
    have hpos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ)⁻¹ := inv_pos.mpr (by positivity)
    rw [div_eq_mul_inv]
    have hle : ‖((j + 1 : ℕ) : ℂ_[p])‖⁻¹ ≤ ((j + 1 : ℕ) : ℝ) := by
      have := inv_anti₀ hpos hinv
      rwa [inv_inv] at this
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hle (by positivity)
  have hsum_maj : Summable fun j : ℕ => ((j + 1 : ℕ) : ℝ) * ‖a‖ ^ (j + 1) := by
    have h1 := summable_nat_mul_pow_of_lt_one (norm_nonneg a) ha
    have h2 := summable_geometric_of_lt_one (norm_nonneg a) ha
    have hadd := h1.add h2
    refine (hadd.mul_left ‖a‖).congr fun j => ?_
    push_cast
    ring
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound hsum_maj

private noncomputable def padicExp (z : ℂ_[p]) : ℂ_[p] :=
  ∑' n : ℕ, z ^ n / (n.factorial : ℂ_[p])

private lemma summable_norm_exp_term {z : ℂ_[p]} (hz : ‖z‖ ≤ ((p : ℝ)⁻¹) ^ 2) :
    Summable fun n : ℕ => ‖z ^ n / (n.factorial : ℂ_[p])‖ := by
  have hbound : ∀ n : ℕ, ‖z ^ n / (n.factorial : ℂ_[p])‖ ≤ ((p : ℝ)⁻¹) ^ n := by
    intro n
    rw [norm_div, norm_pow]
    have hfac := norm_factorial_ge p n
    have hpos : (0 : ℝ) < ((p : ℝ)⁻¹) ^ n := pow_pos (inv_p_pos p) n
    rw [div_le_iff₀ (lt_of_lt_of_le hpos hfac)]
    calc ‖z‖ ^ n ≤ (((p : ℝ)⁻¹) ^ 2) ^ n := pow_le_pow_left₀ (norm_nonneg _) hz n
      _ = ((p : ℝ)⁻¹) ^ n * ((p : ℝ)⁻¹) ^ n := by rw [← pow_mul, mul_comm, pow_mul, sq]
      _ ≤ ((p : ℝ)⁻¹) ^ n * ‖(n.factorial : ℂ_[p])‖ :=
          mul_le_mul_of_nonneg_left hfac hpos.le
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound
    (summable_geometric_of_lt_one (inv_p_pos p).le (inv_p_lt_one p))

private lemma padicExp_zero : padicExp p 0 = 1 := by
  unfold padicExp
  rw [tsum_eq_single 0]
  · simp
  · intro n hn; simp [zero_pow hn]

private lemma padicExp_add {z w : ℂ_[p]} (hz : ‖z‖ ≤ ((p : ℝ)⁻¹) ^ 2)
    (hw : ‖w‖ ≤ ((p : ℝ)⁻¹) ^ 2) :
    padicExp p (z + w) = padicExp p z * padicExp p w := by
  have hzw : ‖z + w‖ ≤ ((p : ℝ)⁻¹) ^ 2 :=
    (IsUltrametricDist.norm_add_le_max z w).trans (max_le hz hw)
  let E (N : ℕ) (x : ℂ_[p]) : ℂ_[p] := ∑ n ∈ Finset.range (N + 1), x ^ n / (n.factorial : ℂ_[p])
  have hlim : ∀ x : ℂ_[p], ‖x‖ ≤ ((p : ℝ)⁻¹) ^ 2 →
      Tendsto (fun N => E N x) atTop (nhds (padicExp p x)) := by
    intro x hx
    have hs := (summable_norm_exp_term p hx).of_norm
    exact (hs.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  have hdiff : ∀ N : ℕ, ‖E N (z + w) - E N z * E N w‖ ≤ ((p : ℝ)⁻¹) ^ (N + 1) := by
    intro N
    have hbin : E N (z + w) = ∑ k ∈ Finset.range (N + 1),
        ∑ i ∈ Finset.range (k + 1), (z ^ i / (i.factorial : ℂ_[p])) *
          (w ^ (k - i) / ((k - i).factorial : ℂ_[p])) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [add_pow, Finset.sum_div]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hch : (k.choose i : ℂ_[p]) * (i.factorial : ℂ_[p]) * ((k - i).factorial : ℂ_[p]) =
          (k.factorial : ℂ_[p]) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hik
      have h0 : (k.choose i : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hik).ne'
      have h1 : (i.factorial : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
      have h2 : ((k - i).factorial : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h3 : (k.factorial : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      rw [← hch]
      field_simp [h0, h1, h2, h3]
    have hprod : E N z * E N w = ∑ p_ij ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
        (z ^ p_ij.1 / (p_ij.1.factorial : ℂ_[p])) * (w ^ p_ij.2 / (p_ij.2.factorial : ℂ_[p])) := by
      simp only [E, Finset.sum_mul, Finset.mul_sum, Finset.sum_product]
      rw [Finset.sum_comm]
    let f : ℕ × ℕ → ℂ_[p] := fun q =>
      (z ^ q.1 / (q.1.factorial : ℂ_[p])) * (w ^ q.2 / (q.2.factorial : ℂ_[p]))
    have htri : E N (z + w) =
        ∑ q ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter (fun q => q.1 + q.2 ≤ N), f q := by
      rw [hbin]
      symm
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun q : ℕ × ℕ => q.1 + q.2)
          (t := Finset.range (N + 1)) (fun q hq => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hq).2))]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      refine Finset.sum_bij (fun q _ => q.1) ?_ ?_ ?_ ?_
      · intro q hq
        have := (Finset.mem_filter.mp hq).2
        exact Finset.mem_range.mpr (by omega)
      · intro q₁ hq₁ q₂ hq₂ heq
        have h1 := (Finset.mem_filter.mp hq₁).2
        have h2 := (Finset.mem_filter.mp hq₂).2
        ext <;> omega
      · intro i hi
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        refine ⟨(i, k - i), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
      · intro q hq
        have h1 := (Finset.mem_filter.mp hq).2
        have h2 : q.2 = k - q.1 := by omega
        simp [f, h2]
    have hsub : E N (z + w) - E N z * E N w =
        -∑ q ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter (fun q => ¬ q.1 + q.2 ≤ N), f q := by
      rw [htri, hprod]
      have hpart := (Finset.sum_filter_add_sum_filter_not
        (Finset.range (N + 1) ×ˢ Finset.range (N + 1)) (fun q : ℕ × ℕ => q.1 + q.2 ≤ N) f).symm
      rw [hpart]
      abel
    rw [hsub, norm_neg]
    refine norm_sum_le_of_forall_le p _ _ (by positivity) fun q hq => ?_
    have hgt : N + 1 ≤ q.1 + q.2 := by
      have := (Finset.mem_filter.mp hq).2
      omega
    have hterm : ∀ (x : ℂ_[p]) (n : ℕ), ‖x‖ ≤ ((p : ℝ)⁻¹) ^ 2 →
        ‖x ^ n / (n.factorial : ℂ_[p])‖ ≤ ((p : ℝ)⁻¹) ^ n := by
      intro x n hx
      rw [norm_div, norm_pow]
      have hfac := norm_factorial_ge p n
      have hpos : (0 : ℝ) < ((p : ℝ)⁻¹) ^ n := pow_pos (inv_p_pos p) n
      rw [div_le_iff₀ (lt_of_lt_of_le hpos hfac)]
      calc ‖x‖ ^ n ≤ (((p : ℝ)⁻¹) ^ 2) ^ n := pow_le_pow_left₀ (norm_nonneg _) hx n
        _ = ((p : ℝ)⁻¹) ^ n * ((p : ℝ)⁻¹) ^ n := by rw [← pow_mul, mul_comm, pow_mul, sq]
        _ ≤ ((p : ℝ)⁻¹) ^ n * ‖(n.factorial : ℂ_[p])‖ :=
            mul_le_mul_of_nonneg_left hfac hpos.le
    calc ‖f q‖ = ‖z ^ q.1 / (q.1.factorial : ℂ_[p])‖ * ‖w ^ q.2 / (q.2.factorial : ℂ_[p])‖ :=
          norm_mul _ _
      _ ≤ ((p : ℝ)⁻¹) ^ q.1 * ((p : ℝ)⁻¹) ^ q.2 :=
          mul_le_mul (hterm z q.1 hz) (hterm w q.2 hw) (norm_nonneg _) (by positivity)
      _ = ((p : ℝ)⁻¹) ^ (q.1 + q.2) := by rw [pow_add]
      _ ≤ ((p : ℝ)⁻¹) ^ (N + 1) :=
          pow_le_pow_of_le_one (inv_p_pos p).le (inv_p_lt_one p).le hgt
  have htend_diff : Tendsto (fun N => E N (z + w) - E N z * E N w) atTop
      (nhds (padicExp p (z + w) - padicExp p z * padicExp p w)) :=
    (hlim (z + w) hzw).sub ((hlim z hz).mul (hlim w hw))
  have htend_zero : Tendsto (fun N => E N (z + w) - E N z * E N w) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) hdiff
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (inv_p_pos p).le (inv_p_lt_one p)).comp
        (tendsto_add_atTop_nat 1))
  exact sub_eq_zero.mp (tendsto_nhds_unique htend_diff htend_zero)

private lemma padicExp_nsmul {z : ℂ_[p]} (hz : ‖z‖ ≤ ((p : ℝ)⁻¹) ^ 2) (n : ℕ) :
    padicExp p ((n : ℂ_[p]) * z) = (padicExp p z) ^ n := by
  induction n with
  | zero => simp [padicExp_zero]
  | succ n ih =>
    have hnz : ‖(n : ℂ_[p]) * z‖ ≤ ((p : ℝ)⁻¹) ^ 2 := by
      rw [norm_mul]
      calc ‖(n : ℂ_[p])‖ * ‖z‖ ≤ 1 * ((p : ℝ)⁻¹) ^ 2 :=
            mul_le_mul (norm_natCast_le_one p n) hz (norm_nonneg _) zero_le_one
        _ = ((p : ℝ)⁻¹) ^ 2 := one_mul _
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, padicExp_add p hnz hz, ih, pow_succ]

-- Real polynomial vanishing helper: if |eval x P| <= C * |x|^(N+1) near 0 then coeff_d(P) = 0 for d <= N
private lemma poly_coeff_eq_zero_of_isBigO {P : Polynomial ℝ} {N : ℕ} {C δ : ℝ}
    (hδ : 0 < δ) (hbd : ∀ x : ℝ, |x| < δ → |P.eval x| ≤ C * |x| ^ (N + 1)) :
    ∀ d ≤ N, P.coeff d = 0 := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hdN
    have hzero_lt : ∀ j < d, P.coeff j = 0 := fun j hj => ih j hj (le_trans hj.le hdN)
    have hfac : ∀ x : ℝ, P.eval x = x ^ d * (P.coeff d +
        ∑ j ∈ Finset.Ico (d + 1) (P.natDegree + 1), P.coeff j * x ^ (j - d)) := by
      intro x
      rw [Polynomial.eval_eq_sum_range]
      have hsplit : ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * x ^ j =
          ∑ j ∈ Finset.Ico d (P.natDegree + 1), P.coeff j * x ^ j := by
        symm
        apply Finset.sum_subset (fun j hj => Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)
        intro j hj hnot
        have hjlt : j < d := by
          have := Finset.mem_range.mp hj
          simp only [Finset.mem_Ico, not_and_or, not_le, not_lt] at hnot
          omega
        simp [hzero_lt j hjlt]
      rw [hsplit]
      by_cases hdeg : d ≤ P.natDegree
      · rw [Finset.sum_eq_sum_Ico_succ_bot (Nat.lt_succ_of_le hdeg), mul_add, Finset.mul_sum]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun j hj => ?_
          have hdj : d ≤ j := le_of_lt (Finset.mem_Ico.mp hj).1
          rw [← mul_assoc, mul_comm (x ^ d), mul_assoc, ← pow_add, Nat.add_sub_of_le hdj]
      · have hzero_d : P.coeff d = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        have hemp1 : Finset.Ico d (P.natDegree + 1) = ∅ := Finset.Ico_eq_empty (by omega)
        have hemp2 : Finset.Ico (d + 1) (P.natDegree + 1) = ∅ := Finset.Ico_eq_empty (by omega)
        simp [hzero_d, hemp1, hemp2]
    let g : ℝ → ℝ := fun x => P.coeff d +
      ∑ j ∈ Finset.Ico (d + 1) (P.natDegree + 1), P.coeff j * x ^ (j - d)
    have hcont : Tendsto g (𝓝[≠] 0) (nhds (P.coeff d)) := by
      have h0 : g 0 = P.coeff d := by
        simp only [g, add_eq_left]
        refine Finset.sum_eq_zero fun j hj => ?_
        have hpos : 0 < j - d := by have := (Finset.mem_Ico.mp hj).1; omega
        simp [zero_pow (Nat.ne_of_gt hpos)]
      have hc : Continuous g := by
        unfold g
        fun_prop
      rw [← h0]
      exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hzero : Tendsto g (𝓝[≠] 0) (nhds 0) := by
      have hC : Tendsto (fun x : ℝ => max C 0 * |x| ^ (N + 1 - d)) (𝓝[≠] 0) (nhds 0) := by
        have hpos : 0 < N + 1 - d := by omega
        have h0 : (max C 0 : ℝ) * |(0 : ℝ)| ^ (N + 1 - d) = 0 := by
          simp [zero_pow (Nat.ne_of_gt hpos)]
        have hc : Continuous (fun x : ℝ => max C 0 * |x| ^ (N + 1 - d)) := by fun_prop
        have ht := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
        rwa [h0] at ht
      refine squeeze_zero_norm' ?_ hC
      filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ)] with x hxne hxball
      have hxd : |x| < δ := by simpa [Real.dist_eq] using hxball
      have hxpos : 0 < |x| := abs_pos.mpr hxne
      have hev := hbd x hxd
      rw [hfac x, abs_mul, abs_pow] at hev
      rw [Real.norm_eq_abs]
      have hle1 : |x| ^ d * |g x| ≤ max C 0 * (|x| ^ d * |x| ^ (N + 1 - d)) := by
        rw [← pow_add, Nat.add_sub_of_le (by omega : d ≤ N + 1)]
        exact hev.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      exact le_of_mul_le_mul_left (by linarith) (pow_pos hxpos d)
    exact tendsto_nhds_unique hcont hzero

private noncomputable def truncLogPoly (N : ℕ) : Polynomial ℚ :=
  ∑ j ∈ Finset.range N, Polynomial.C ((-1 : ℚ) ^ j / ((j + 1 : ℕ) : ℚ)) * Polynomial.X ^ (j + 1)

private noncomputable def truncExpPoly (N : ℕ) : Polynomial ℚ :=
  ∑ k ∈ Finset.range (N + 1), Polynomial.C ((k.factorial : ℚ)⁻¹) * Polynomial.X ^ k

private lemma real_log_sub_truncLog_bound (N : ℕ) {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.log (1 + x) - ((truncLogPoly N).map (Rat.castHom ℝ)).eval x| ≤ 2 * |x| ^ (N + 1) := by
  have hhas : HasSum (fun j : ℕ => (-1 : ℝ) ^ j * x ^ (j + 1) / ((j + 1 : ℕ) : ℝ))
      (Real.log (1 + x)) := by
    have h1 := Real.hasSum_pow_div_log_of_abs_lt_one (by rw [abs_neg]; linarith : |(-x)| < 1)
    have h2 := h1.neg
    have h3 : (1 : ℝ) - (-x) = 1 + x := by ring
    rw [h3, neg_neg] at h2
    refine h2.congr_fun fun j => ?_
    rw [neg_eq_neg_one_mul x, mul_pow, pow_succ]
    push_cast
    ring
  have heval : ((truncLogPoly N).map (Rat.castHom ℝ)).eval x =
      ∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * x ^ (j + 1) / ((j + 1 : ℕ) : ℝ) := by
    simp only [truncLogPoly, Polynomial.map_sum, Polynomial.eval_finsetSum,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Rat.coe_castHom, Rat.cast_div, Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_natCast]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [heval]
  have htail : HasSum (fun k : ℕ => (-1 : ℝ) ^ (k + N) * x ^ (k + N + 1) / ((k + N + 1 : ℕ) : ℝ))
      (Real.log (1 + x) - ∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * x ^ (j + 1) / ((j + 1 : ℕ) : ℝ)) :=
    (hasSum_nat_add_iff' N).mpr hhas
  have hmaj : Summable fun k : ℕ => |x| ^ (N + 1) * (1 / 2 : ℝ) ^ k :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hterm : ∀ k : ℕ, ‖(-1 : ℝ) ^ (k + N) * x ^ (k + N + 1) / ((k + N + 1 : ℕ) : ℝ)‖ ≤
      |x| ^ (N + 1) * (1 / 2 : ℝ) ^ k := by
    intro k
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((k + N + 1 : ℕ) : ℝ))]
    have hge1 : (1 : ℝ) ≤ ((k + N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (k + N)
    calc |x| ^ (k + N + 1) / ((k + N + 1 : ℕ) : ℝ)
        ≤ |x| ^ (k + N + 1) / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hge1
      _ = |x| ^ (N + 1) * |x| ^ k := by rw [div_one, ← pow_add]; congr 1; omega
      _ ≤ |x| ^ (N + 1) * (1 / 2 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hx k) (by positivity)
  have hnorm_sum : Summable fun k : ℕ => ‖(-1 : ℝ) ^ (k + N) * x ^ (k + N + 1) / ((k + N + 1 : ℕ) : ℝ)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hmaj
  have hle : |Real.log (1 + x) - ∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * x ^ (j + 1) / ((j + 1 : ℕ) : ℝ)| ≤
      ∑' k : ℕ, |x| ^ (N + 1) * (1 / 2 : ℝ) ^ k := by
    rw [← htail.tsum_eq, ← Real.norm_eq_abs]
    exact (norm_tsum_le_tsum_norm hnorm_sum).trans (hnorm_sum.tsum_le_tsum hterm hmaj)
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hle
  linarith

private lemma real_exp_sub_truncExp_bound (N : ℕ) {y : ℝ} (hy : |y| ≤ 1) :
    |Real.exp y - ((truncExpPoly N).map (Rat.castHom ℝ)).eval y| ≤ 3 * |y| ^ (N + 1) := by
  have heval : ((truncExpPoly N).map (Rat.castHom ℝ)).eval y =
      ∑ k ∈ Finset.range (N + 1), y ^ k / (k.factorial : ℝ) := by
    simp only [truncExpPoly, Polynomial.map_sum, Polynomial.eval_finsetSum,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Rat.coe_castHom, Rat.cast_inv, Rat.cast_natCast]
    refine Finset.sum_congr rfl fun k _ => by rw [div_eq_inv_mul]
  rw [heval]
  have hhas : HasSum (fun k : ℕ => y ^ k / (k.factorial : ℝ)) (Real.exp y) := by
    simpa [Real.exp_eq_exp_ℝ] using (NormedSpace.expSeries_div_hasSum_exp y)
  have htail := (hasSum_nat_add_iff' (N + 1)).mpr hhas
  have hmaj : Summable fun k : ℕ => |y| ^ (N + 1) * (k.factorial : ℝ)⁻¹ :=
    (Real.summable_pow_div_factorial 1).congr (fun k => by simp [div_eq_inv_mul]) |>.mul_left _
  have hterm : ∀ k : ℕ, ‖y ^ (k + (N + 1)) / ((k + (N + 1)).factorial : ℝ)‖ ≤
      |y| ^ (N + 1) * (k.factorial : ℝ)⁻¹ := by
    intro k
    rw [Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
    have hfac : (k.factorial : ℝ) ≤ ((k + (N + 1)).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_add_right k (N + 1))
    rw [div_eq_mul_inv]
    calc |y| ^ (k + (N + 1)) * ((k + (N + 1)).factorial : ℝ)⁻¹
        = |y| ^ (N + 1) * |y| ^ k * ((k + (N + 1)).factorial : ℝ)⁻¹ := by
            rw [add_comm, pow_add]
      _ ≤ |y| ^ (N + 1) * 1 * (k.factorial : ℝ)⁻¹ := by
            have hyk : |y| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg _) hy
            have hinv : ((k + (N + 1)).factorial : ℝ)⁻¹ ≤ (k.factorial : ℝ)⁻¹ :=
              inv_anti₀ (by positivity) hfac
            have h1 : |y| ^ (N + 1) * |y| ^ k ≤ |y| ^ (N + 1) * 1 :=
              mul_le_mul_of_nonneg_left hyk (by positivity)
            exact mul_le_mul h1 hinv (by positivity) (by positivity)
      _ = |y| ^ (N + 1) * (k.factorial : ℝ)⁻¹ := by rw [mul_one]
  have hnorm_sum : Summable fun k : ℕ => ‖y ^ (k + (N + 1)) / ((k + (N + 1)).factorial : ℝ)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hmaj
  have hle : |Real.exp y - ∑ k ∈ Finset.range (N + 1), y ^ k / (k.factorial : ℝ)| ≤
      ∑' k : ℕ, |y| ^ (N + 1) * (k.factorial : ℝ)⁻¹ := by
    rw [← htail.tsum_eq, ← Real.norm_eq_abs]
    exact (norm_tsum_le_tsum_norm hnorm_sum).trans (hnorm_sum.tsum_le_tsum hterm hmaj)
  have he1 : ∑' k : ℕ, (k.factorial : ℝ)⁻¹ = Real.exp 1 := by
    have := (NormedSpace.expSeries_div_hasSum_exp (1 : ℝ)).tsum_eq
    simpa [Real.exp_eq_exp_ℝ] using this
  rw [tsum_mul_left, he1] at hle
  have hexp3 : Real.exp 1 ≤ 3 := le_of_lt (Real.exp_one_lt_d9.trans (by norm_num))
  nlinarith [pow_nonneg (abs_nonneg y) (N + 1)]

private lemma principalUnitLog_mul {u v : ℂ_[p]} (hu : ‖u - 1‖ < 1) (hv : ‖v - 1‖ < 1) :
    principalUnitLog p (u * v) = principalUnitLog p u + principalUnitLog p v := by
  set a : ℂ_[p] := u - 1
  set b : ℂ_[p] := v - 1
  have hab : u * v - 1 = a + b + a * b := by simp [a, b]; ring
  set r : ℝ := max ‖a‖ ‖b‖
  have hr0 : 0 ≤ r := le_trans (norm_nonneg a) (le_max_left _ _)
  have hr1 : r < 1 := max_lt hu hv
  have hlim : ∀ w : ℂ_[p], ‖w - 1‖ < 1 →
      Tendsto (fun N => ((truncLogPoly N).map (Rat.castHom ℂ_[p])).eval (w - 1))
        atTop (nhds (principalUnitLog p w)) := by
    intro w hw
    have hs := (summable_norm_log_term p hw).of_norm
    have hfun : ∀ N, ((truncLogPoly N).map (Rat.castHom ℂ_[p])).eval (w - 1) =
        ∑ j ∈ Finset.range N, (-1 : ℂ_[p]) ^ j * (w - 1) ^ (j + 1) / ((j + 1 : ℕ) : ℂ_[p]) := by
      intro N
      simp only [truncLogPoly, Polynomial.map_sum, Polynomial.eval_finsetSum,
        Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        Rat.coe_castHom, Rat.cast_div, Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_natCast]
      refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hfun]
    exact hs.hasSum.tendsto_sum_nat
  -- Expand truncLogPoly N (a + b + a*b) - truncLogPoly N a - truncLogPoly N b in MvPolynomial (Fin 2) ℚ
  have hdiff : ∀ N : ℕ,
      ‖((truncLogPoly N).map (Rat.castHom ℂ_[p])).eval (a + b + a * b) -
       ((truncLogPoly N).map (Rat.castHom ℂ_[p])).eval a -
       ((truncLogPoly N).map (Rat.castHom ℂ_[p])).eval b‖ ≤ (N : ℝ) * r ^ (N + 1) := by
    intro N
    let X0 : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0
    let X1 : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 1
    let evalMv (P : Polynomial ℚ) (q : MvPolynomial (Fin 2) ℚ) : MvPolynomial (Fin 2) ℚ :=
      Polynomial.aeval q P
    let Q : MvPolynomial (Fin 2) ℚ :=
      evalMv (truncLogPoly N) (X0 + X1 + X0 * X1) - evalMv (truncLogPoly N) X0 -
        evalMv (truncLogPoly N) X1
    -- 1. Every monomial of total degree <= N in Q has coefficient 0!
    have hcoeff0 : ∀ d : Fin 2 →₀ ℕ, d 0 + d 1 ≤ N → Q.coeff d = 0 := by
      -- For fixed x, y in R, t -> eval (t*x, t*y) Q is O(|t|^(N+1)), so each homogeneous part vanishes!
      have hhom : ∀ k ≤ N, ∀ x y : ℝ,
          ∑ d ∈ Q.support.filter (fun d => d 0 + d 1 = k),
            ((Q.coeff d : ℚ) : ℝ) * x ^ (d 0) * y ^ (d 1) = 0 := by
        intro k hk x y
        let Pxy : Polynomial ℝ :=
          ∑ d ∈ Q.support, Polynomial.C (((Q.coeff d : ℚ) : ℝ) * x ^ (d 0) * y ^ (d 1)) *
            Polynomial.X ^ (d 0 + d 1)
        have hPxy_eval : ∀ t : ℝ, Pxy.eval t =
            ((truncLogPoly N).map (Rat.castHom ℝ)).eval (t * x + t * y + t * x * (t * y)) -
            ((truncLogPoly N).map (Rat.castHom ℝ)).eval (t * x) -
            ((truncLogPoly N).map (Rat.castHom ℝ)).eval (t * y) := by
          intro t
          have h1 : Pxy.eval t = MvPolynomial.eval (fun i : Fin 2 => if i = 0 then t * x else t * y)
              (MvPolynomial.map (Rat.castHom ℝ) Q) := by
            rw [MvPolynomial.eval_eq', MvPolynomial.support_map_of_injective _ (Rat.castHom ℝ).injective]
            simp only [Pxy, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
              Polynomial.eval_pow, Polynomial.eval_X, MvPolynomial.coeff_map, Rat.coe_castHom,
              Fin.prod_univ_two]
            refine Finset.sum_congr rfl fun d _ => ?_
            have h10 : (1 : Fin 2) ≠ 0 := by decide
            simp only [ite_true, h10, ite_false, mul_pow, pow_add]
            ring
          rw [h1]
          have haeval : ∀ (R : Polynomial ℚ) (q : MvPolynomial (Fin 2) ℚ),
              MvPolynomial.eval (fun i : Fin 2 => if i = 0 then t * x else t * y)
                (MvPolynomial.map (Rat.castHom ℝ) (Polynomial.aeval q R)) =
              (R.map (Rat.castHom ℝ)).eval
                (MvPolynomial.eval (fun i : Fin 2 => if i = 0 then t * x else t * y)
                  (MvPolynomial.map (Rat.castHom ℝ) q)) := by
            intro R q
            induction R using Polynomial.induction_on' with
            | add p1 p2 ih1 ih2 => simp [ih1, ih2]
            | monomial n c => simp [Polynomial.aeval_monomial]
          have h10 : (1 : Fin 2) ≠ 0 := by decide
          simp only [Q, evalMv, map_sub, haeval, X0, X1, map_add, map_mul,
            MvPolynomial.map_X, MvPolynomial.eval_X, ite_true, h10, ite_false]
        set M : ℝ := max (|x| + |y|) 1
        have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
        have hδ : 0 < (8 * M)⁻¹ := inv_pos.mpr (by positivity)
        have hbigO : ∀ t : ℝ, |t| < (8 * M)⁻¹ → |Pxy.eval t| ≤ (16 * (2 * M) ^ (N + 1)) * |t| ^ (N + 1) := by
          intro t ht
          have htM : |t| * M < 1 / 8 := by
            have := (mul_lt_mul_iff_of_pos_right hMpos).mpr ht
            have h8 : (8 * M)⁻¹ * M = 1 / 8 := by field_simp [hMpos.ne']
            linarith
          have htx : |t * x| ≤ 1 / 8 := by
            rw [abs_mul]
            have hxM : |x| ≤ M := le_trans (le_add_of_nonneg_right (abs_nonneg y)) (le_max_left _ _)
            nlinarith [abs_nonneg t]
          have hty : |t * y| ≤ 1 / 8 := by
            rw [abs_mul]
            have hyM : |y| ≤ M := le_trans (le_add_of_nonneg_left (abs_nonneg x)) (le_max_left _ _)
            nlinarith [abs_nonneg t]
          have htxy : |t * x + t * y + t * x * (t * y)| ≤ 1 / 2 := by
            have ha1 := abs_add_le (t * x + t * y) (t * x * (t * y))
            have ha2 := abs_add_le (t * x) (t * y)
            have hm1 : |t * x * (t * y)| = |t * x| * |t * y| := abs_mul _ _
            have hm2 : |t * x| * |t * y| ≤ (1 / 8) * (1 / 8) :=
              mul_le_mul htx hty (abs_nonneg _) (by norm_num)
            linarith
          have htxy_bd : |t * x + t * y + t * x * (t * y)| ≤ (2 * M) * |t| := by
            have ha1 := abs_add_le (t * x + t * y) (t * x * (t * y))
            have ha2 := abs_add_le (t * x) (t * y)
            have hm1 : |t * x * (t * y)| = |t * x| * |t * y| := abs_mul _ _
            have hm2 : |t * x| * |t * y| ≤ |t * x| * (1 / 8) :=
              mul_le_mul_of_nonneg_left hty (abs_nonneg _)
            have hmx : |t * x| = |t| * |x| := abs_mul _ _
            have hmy : |t * y| = |t| * |y| := abs_mul _ _
            have hxyM : |x| + |y| ≤ M := le_max_left _ _
            nlinarith [abs_nonneg t, abs_nonneg x, abs_nonneg y]
          have hlog_id : Real.log (1 + (t * x + t * y + t * x * (t * y))) =
              Real.log (1 + t * x) + Real.log (1 + t * y) := by
            have hfac : 1 + (t * x + t * y + t * x * (t * y)) = (1 + t * x) * (1 + t * y) := by ring
            rw [hfac, Real.log_mul (by linarith [abs_le.mp htx]) (by linarith [abs_le.mp hty])]
          have hb1 := real_log_sub_truncLog_bound N htxy
          have hb2 := real_log_sub_truncLog_bound N (by linarith : |t * x| ≤ 1 / 2)
          have hb3 := real_log_sub_truncLog_bound N (by linarith : |t * y| ≤ 1 / 2)
          rw [hPxy_eval t]
          have hsplit : ((truncLogPoly N).map (Rat.castHom ℝ)).eval (t * x + t * y + t * x * (t * y)) -
              ((truncLogPoly N).map (Rat.castHom ℝ)).eval (t * x) -
              ((truncLogPoly N).map (Rat.castHom ℝ)).eval (t * y) =
              -(Real.log (1 + (t * x + t * y + t * x * (t * y))) -
                ((truncLogPoly N).map (Rat.castHom ℝ)).eval (t * x + t * y + t * x * (t * y))) +
              (Real.log (1 + t * x) - ((truncLogPoly N).map (Rat.castHom ℝ)).eval (t * x)) +
              (Real.log (1 + t * y) - ((truncLogPoly N).map (Rat.castHom ℝ)).eval (t * y)) := by
            rw [hlog_id]; ring
          rw [hsplit]
          have htri : |-(Real.log (1 + (t * x + t * y + t * x * (t * y))) -
                ((truncLogPoly N).map (Rat.castHom ℝ)).eval (t * x + t * y + t * x * (t * y))) +
              (Real.log (1 + t * x) - ((truncLogPoly N).map (Rat.castHom ℝ)).eval (t * x)) +
              (Real.log (1 + t * y) - ((truncLogPoly N).map (Rat.castHom ℝ)).eval (t * y))| ≤
              2 * |t * x + t * y + t * x * (t * y)| ^ (N + 1) +
              2 * |t * x| ^ (N + 1) + 2 * |t * y| ^ (N + 1) := by
            have h1 := abs_add_le
              (-(Real.log (1 + (t * x + t * y + t * x * (t * y))) -
                ((truncLogPoly N).map (Rat.castHom ℝ)).eval (t * x + t * y + t * x * (t * y))) +
                (Real.log (1 + t * x) - ((truncLogPoly N).map (Rat.castHom ℝ)).eval (t * x)))
              (Real.log (1 + t * y) - ((truncLogPoly N).map (Rat.castHom ℝ)).eval (t * y))
            have h2 := abs_add_le
              (-(Real.log (1 + (t * x + t * y + t * x * (t * y))) -
                ((truncLogPoly N).map (Rat.castHom ℝ)).eval (t * x + t * y + t * x * (t * y))))
              (Real.log (1 + t * x) - ((truncLogPoly N).map (Rat.castHom ℝ)).eval (t * x))
            rw [abs_neg] at h2
            linarith
          have hp1 : |t * x + t * y + t * x * (t * y)| ^ (N + 1) ≤ (2 * M) ^ (N + 1) * |t| ^ (N + 1) := by
            rw [← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) htxy_bd _
          have hp2 : |t * x| ^ (N + 1) ≤ (2 * M) ^ (N + 1) * |t| ^ (N + 1) := by
            rw [← mul_pow, abs_mul]
            have hxM : |x| ≤ M := le_trans (le_add_of_nonneg_right (abs_nonneg y)) (le_max_left _ _)
            exact pow_le_pow_left₀ (by positivity) (by nlinarith [abs_nonneg t]) _
          have hp3 : |t * y| ^ (N + 1) ≤ (2 * M) ^ (N + 1) * |t| ^ (N + 1) := by
            rw [← mul_pow, abs_mul]
            have hyM : |y| ≤ M := le_trans (le_add_of_nonneg_left (abs_nonneg x)) (le_max_left _ _)
            exact pow_le_pow_left₀ (by positivity) (by nlinarith [abs_nonneg t]) _
          have hnn : 0 ≤ (2 * M) ^ (N + 1) * |t| ^ (N + 1) := by positivity
          linarith
        have hck := poly_coeff_eq_zero_of_isBigO hδ hbigO k hk
        rw [Finset.sum_filter]
        simp only [Pxy, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow] at hck
        simpa [eq_comm] using hck
      intro d hd
      let k := d 0 + d 1
      let Uk : Polynomial ℝ :=
        ∑ e ∈ Q.support.filter (fun e => e 0 + e 1 = k),
          Polynomial.C ((Q.coeff e : ℚ) : ℝ) * Polynomial.X ^ (e 0)
      have hUk0 : ∀ x : ℝ, Uk.eval x = 0 := by
        intro x
        have h1 := hhom k hd x 1
        simpa [Uk, Polynomial.eval_finsetSum] using h1
      have hUk_eq : Uk = 0 := Polynomial.funext fun x => by simp [hUk0 x]
      have hcd : Uk.coeff (d 0) = ((Q.coeff d : ℚ) : ℝ) := by
        simp only [Uk, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
        by_cases hmem : d ∈ Q.support
        · rw [Finset.sum_eq_single d]
          · simp
          · intro e he hne
            have hek : e 0 + e 1 = d 0 + d 1 := (Finset.mem_filter.mp he).2
            have he0 : e 0 ≠ d 0 := by
              intro h0; apply hne; ext i; fin_cases i
              · exact h0
              · change e 1 = d 1; omega
            simp [he0.symm]
          · intro hnot
            exact absurd (Finset.mem_filter.mpr ⟨hmem, (rfl : d 0 + d 1 = k)⟩) hnot
        · have hz : Q.coeff d = 0 := MvPolynomial.notMem_support_iff.mp hmem
          rw [hz, Rat.cast_zero]
          refine Finset.sum_eq_zero fun e he => ?_
          have hek : e 0 + e 1 = d 0 + d 1 := (Finset.mem_filter.mp he).2
          have hene : e ≠ d := fun h => hmem (h ▸ (Finset.mem_filter.mp he).1)
          have he0 : e 0 ≠ d 0 := by
            intro h0; apply hene; ext i; fin_cases i
            · exact h0
            · change e 1 = d 1; omega
          simp [he0.symm]
      have hzeroR : ((Q.coeff d : ℚ) : ℝ) = 0 := by rw [← hcd, hUk_eq, Polynomial.coeff_zero]
      exact_mod_cast hzeroR
    -- 2. Every coefficient of Q in C_p has norm <= N!
    have hcoeff_norm : ∀ d : Fin 2 →₀ ℕ, ‖((Q.coeff d : ℚ) : ℂ_[p])‖ ≤ (N : ℝ) := by
      intro d
      have hQ_eq : Q = ∑ j ∈ Finset.range N,
          MvPolynomial.C ((-1 : ℚ) ^ j / ((j + 1 : ℕ) : ℚ)) *
            ((X0 + X1 + X0 * X1) ^ (j + 1) - X0 ^ (j + 1) - X1 ^ (j + 1)) := by
        have hlin : ∀ q : MvPolynomial (Fin 2) ℚ,
            evalMv (truncLogPoly N) q =
              ∑ j ∈ Finset.range N, MvPolynomial.C ((-1 : ℚ) ^ j / ((j + 1 : ℕ) : ℚ)) * q ^ (j + 1) := by
          intro q
          simp [evalMv, truncLogPoly, map_sum, Polynomial.aeval_C]
        simp only [Q, hlin, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hQ_eq, MvPolynomial.coeff_sum, Rat.cast_sum]
      refine norm_sum_le_of_forall_le p _ _ (Nat.cast_nonneg N) fun j hj => ?_
      have hjN : j + 1 ≤ N := Finset.mem_range.mp hj
      -- The polynomial (X0 + X1 + X0*X1)^(j+1) - X0^(j+1) - X1^(j+1) has integer coefficients!
      let Pz : MvPolynomial (Fin 2) ℤ :=
        (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 0 * MvPolynomial.X 1) ^ (j + 1) -
        (MvPolynomial.X 0) ^ (j + 1) - (MvPolynomial.X 1) ^ (j + 1)
      have hPz : (X0 + X1 + X0 * X1) ^ (j + 1) - X0 ^ (j + 1) - X1 ^ (j + 1) =
          MvPolynomial.map (Int.castRingHom ℚ) Pz := by
        simp [Pz, X0, X1]
      rw [hPz, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, Int.coe_castRingHom,
          Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_neg, Rat.cast_one,
          Rat.cast_natCast, Rat.cast_intCast, norm_mul, norm_div, norm_pow, norm_neg,
          norm_one, one_pow, one_div]
      have hinv := inv_nat_le_norm_natCast p (Nat.succ_ne_zero j)
      have h1 : ‖((j + 1 : ℕ) : ℂ_[p])‖⁻¹ ≤ ((j + 1 : ℕ) : ℝ) := by
        have := inv_anti₀ (inv_pos.mpr (by positivity : (0 : ℝ) < ((j + 1 : ℕ) : ℝ))) hinv
        rwa [inv_inv] at this
      have h2 : ((j + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hjN
      have h3 := norm_intCast_le_one p (Pz.coeff d)
      nlinarith [norm_nonneg ((Pz.coeff d : ℤ) : ℂ_[p]), norm_nonneg (((j + 1 : ℕ) : ℂ_[p])⁻¹)]
    -- 3. Evaluate Q at (a, b) in C_p!
    have hevalQ : MvPolynomial.eval (fun i : Fin 2 => if i = 0 then a else b)
        (MvPolynomial.map (Rat.castHom ℂ_[p]) Q) =
        ((truncLogPoly N).map (Rat.castHom ℂ_[p])).eval (a + b + a * b) -
        ((truncLogPoly N).map (Rat.castHom ℂ_[p])).eval a -
        ((truncLogPoly N).map (Rat.castHom ℂ_[p])).eval b := by
      have haeval : ∀ (R : Polynomial ℚ) (q : MvPolynomial (Fin 2) ℚ),
          MvPolynomial.eval (fun i : Fin 2 => if i = 0 then a else b)
            (MvPolynomial.map (Rat.castHom ℂ_[p]) (Polynomial.aeval q R)) =
          (R.map (Rat.castHom ℂ_[p])).eval
            (MvPolynomial.eval (fun i : Fin 2 => if i = 0 then a else b)
              (MvPolynomial.map (Rat.castHom ℂ_[p]) q)) := by
        intro R q
        induction R using Polynomial.induction_on' with
        | add p1 p2 ih1 ih2 => simp [ih1, ih2]
        | monomial n c => simp [Polynomial.aeval_monomial]
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [Q, evalMv, map_sub, haeval, X0, X1, map_add, map_mul,
        MvPolynomial.map_X, MvPolynomial.eval_X, ite_true, h10, ite_false]
    rw [← hevalQ, MvPolynomial.eval_eq']
    refine norm_sum_le_of_forall_le p _ _ (by positivity) fun d hd => ?_
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    rw [MvPolynomial.coeff_map, Rat.coe_castHom, Fin.prod_univ_two]
    simp only [ite_true, h10, ite_false]
    have hgt : N + 1 ≤ d 0 + d 1 := by
      by_contra hle
      have h0 := hcoeff0 d (by omega)
      have hmem : d ∈ Q.support := by
        rw [MvPolynomial.support_map_of_injective _ (Rat.castHom ℂ_[p]).injective] at hd
        exact hd
      exact MvPolynomial.mem_support_iff.mp hmem h0
    rw [norm_mul, norm_mul, norm_pow, norm_pow]
    calc ‖((Q.coeff d : ℚ) : ℂ_[p])‖ * (‖a‖ ^ (d 0) * ‖b‖ ^ (d 1))
        ≤ (N : ℝ) * (r ^ (d 0) * r ^ (d 1)) := by
          refine mul_le_mul (hcoeff_norm d)
            (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) _)
                        (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _)
                        (by positivity) (by positivity))
            (by positivity) (Nat.cast_nonneg N)
      _ = (N : ℝ) * r ^ (d 0 + d 1) := by rw [pow_add]
      _ ≤ (N : ℝ) * r ^ (N + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0 hr1.le hgt) (Nat.cast_nonneg N)
  have htend1 : Tendsto (fun N =>
      ((truncLogPoly N).map (Rat.castHom ℂ_[p])).eval (a + b + a * b) -
      ((truncLogPoly N).map (Rat.castHom ℂ_[p])).eval a -
      ((truncLogPoly N).map (Rat.castHom ℂ_[p])).eval b) atTop
      (nhds (principalUnitLog p (u * v) - principalUnitLog p u - principalUnitLog p v)) := by
    have h1 := hlim (u * v) (sub_one_mul_lt_one p hu hv)
    rw [hab] at h1
    exact (h1.sub (hlim u hu)).sub (hlim v hv)
  have htend0 : Tendsto (fun N =>
      ((truncLogPoly N).map (Rat.castHom ℂ_[p])).eval (a + b + a * b) -
      ((truncLogPoly N).map (Rat.castHom ℂ_[p])).eval a -
      ((truncLogPoly N).map (Rat.castHom ℂ_[p])).eval b) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsum : Summable fun N : ℕ => (N : ℝ) * r ^ (N + 1) := by
      have h1 := summable_nat_mul_pow_of_lt_one hr0 hr1
      exact (h1.mul_right r).congr fun N => by rw [pow_succ]; ring
    exact squeeze_zero (fun _ => norm_nonneg _) hdiff hsum.tendsto_atTop_zero
  have heq := tendsto_nhds_unique htend1 htend0
  linear_combination heq

private lemma principalUnitLog_one : principalUnitLog p 1 = 0 := by
  simp [principalUnitLog]

private lemma principalUnitLog_inv {u : ℂ_[p]} (hu : ‖u - 1‖ < 1) :
    principalUnitLog p u⁻¹ = -principalUnitLog p u := by
  have h1 := principalUnitLog_mul p hu (sub_one_inv_lt_one p hu)
  rw [mul_inv_cancel₀ (ne_zero_of_sub_one_lt_one p hu), principalUnitLog_one] at h1
  linear_combination -h1

private lemma principalUnitLog_pow {u : ℂ_[p]} (hu : ‖u - 1‖ < 1) (n : ℕ) :
    principalUnitLog p (u ^ n) = (n : ℂ_[p]) * principalUnitLog p u := by
  induction n with
  | zero => simp [principalUnitLog_one]
  | succ n ih =>
    rw [pow_succ, principalUnitLog_mul p (sub_one_pow_lt_one p hu n) hu, ih, Nat.cast_add, Nat.cast_one]
    ring

private lemma principalUnitLog_zpow {u : ℂ_[p]} (hu : ‖u - 1‖ < 1) (k : ℤ) :
    principalUnitLog p (u ^ k) = (k : ℂ_[p]) * principalUnitLog p u := by
  cases k with
  | ofNat n => simpa using principalUnitLog_pow p hu n
  | negSucc n =>
    rw [zpow_negSucc, principalUnitLog_inv p (sub_one_pow_lt_one p hu (n + 1)),
        principalUnitLog_pow p hu (n + 1), Int.cast_negSucc]
    push_cast
    ring

private lemma norm_principalUnitLog_le {u : ℂ_[p]} (hu : ‖u - 1‖ ≤ ((p : ℝ)⁻¹) ^ 2) :
    ‖principalUnitLog p u‖ ≤ ‖u - 1‖ := by
  unfold principalUnitLog
  refine norm_tsum_le_of_forall_le p _ (norm_nonneg _) fun j => ?_
  rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
  have hinv := inv_nat_le_norm_natCast p (Nat.succ_ne_zero j)
  have h1 : ‖((j + 1 : ℕ) : ℂ_[p])‖⁻¹ ≤ ((j + 1 : ℕ) : ℝ) := by
    have := inv_anti₀ (inv_pos.mpr (by positivity : (0 : ℝ) < ((j + 1 : ℕ) : ℝ))) hinv
    rwa [inv_inv] at this
  have h2 : ((j + 1 : ℕ) : ℝ) ≤ (p : ℝ) ^ j := by
    exact_mod_cast nat_le_p_pow_pred p (Nat.succ_pos j)
  have h3 : ‖u - 1‖ ^ j ≤ ((p : ℝ)⁻¹) ^ j := by
    calc ‖u - 1‖ ^ j ≤ (((p : ℝ)⁻¹) ^ 2) ^ j := pow_le_pow_left₀ (norm_nonneg _) hu j
      _ ≤ ((p : ℝ)⁻¹) ^ j := by
        rw [← pow_mul]
        exact pow_le_pow_of_le_one (inv_p_pos p).le (inv_p_lt_one p).le (by omega)
  rw [div_eq_mul_inv, pow_succ', mul_assoc]
  calc ‖u - 1‖ * (‖u - 1‖ ^ j * ‖((j + 1 : ℕ) : ℂ_[p])‖⁻¹)
      ≤ ‖u - 1‖ * (((p : ℝ)⁻¹) ^ j * (p : ℝ) ^ j) := by
        refine mul_le_mul_of_nonneg_left
          (mul_le_mul h3 (h1.trans h2) (by positivity) (by positivity)) (norm_nonneg _)
    _ = ‖u - 1‖ := by rw [← mul_pow, inv_mul_cancel₀ (prime_pos_real p).ne', one_pow, mul_one]

private lemma padicExp_principalUnitLog {u : ℂ_[p]} (hu : ‖u - 1‖ ≤ ((p : ℝ)⁻¹) ^ 2) :
    padicExp p (principalUnitLog p u) = u := by
  set a : ℂ_[p] := u - 1
  have ha1 : ‖a‖ < 1 := lt_of_le_of_lt hu (by
    have hlt := inv_p_lt_one p
    nlinarith [inv_p_pos p])
  have hlog_bd : ‖principalUnitLog p u‖ ≤ ((p : ℝ)⁻¹) ^ 2 :=
    (norm_principalUnitLog_le p hu).trans hu
  -- Step 1: E_N(L_N(X)) - (1 + X) has zero coeffs up to degree N, and coeff d has norm <= p^d!
  have hcomp_bound : ∀ N : ℕ,
      ‖((truncExpPoly N).comp (truncLogPoly N) - (1 + Polynomial.X)).map (Rat.castHom ℂ_[p]) |>.eval a‖ ≤
        ((p : ℝ)⁻¹) ^ (N + 1) := by
    intro N
    set R : Polynomial ℚ := (truncExpPoly N).comp (truncLogPoly N) - (1 + Polynomial.X)
    -- 1a. Coeffs d <= N vanish (checked over R!)
    have hcoeff0 : ∀ d ≤ N, R.coeff d = 0 := by
      have hbd : ∀ x : ℝ, |x| < 1 / 4 →
          |(R.map (Rat.castHom ℝ)).eval x| ≤ (3 * 4 ^ (N + 1) + 6) * |x| ^ (N + 1) := by
        intro x hx
        have hx2 : |x| ≤ 1 / 2 := by linarith
        have hL := real_log_sub_truncLog_bound N hx2
        set Lx : ℝ := ((truncLogPoly N).map (Rat.castHom ℝ)).eval x
        have hlog_le : |Real.log (1 + x)| ≤ 2 * |x| := by
          have h1 := real_log_sub_truncLog_bound 0 hx2
          simp [truncLogPoly] at h1
          exact h1
        have hLx_le : |Lx| ≤ 4 * |x| := by
          have h1 := abs_sub_abs_le_abs_sub Lx (Real.log (1 + x))
          rw [abs_sub_comm] at h1
          have hxpow : |x| ^ (N + 1) ≤ |x| := by
            have := pow_le_pow_of_le_one (abs_nonneg x) (by linarith : |x| ≤ 1) (Nat.succ_pos N)
            simpa using this
          linarith
        have hLx1 : |Lx| ≤ 1 := by linarith
        have hE := real_exp_sub_truncExp_bound N hLx1
        have hR_eval : (R.map (Rat.castHom ℝ)).eval x =
            ((truncExpPoly N).map (Rat.castHom ℝ)).eval Lx - (1 + x) := by
          simp [R, Lx, Polynomial.map_comp, Polynomial.eval_comp]
        rw [hR_eval]
        have h1px : 0 < 1 + x := by linarith [abs_le.mp hx2]
        have hexp_diff : |Real.exp Lx - (1 + x)| ≤ 3 * |Real.log (1 + x) - Lx| := by
          conv_lhs => rw [← Real.exp_log h1px]
          have hmv : ∃ c ∈ Set.Icc (min Lx (Real.log (1 + x))) (max Lx (Real.log (1 + x))),
              Real.exp Lx - Real.exp (Real.log (1 + x)) = Real.exp c * (Lx - Real.log (1 + x)) := by
            by_cases hle : Lx ≤ Real.log (1 + x)
            · rcases eq_or_lt_of_le hle with heq | hlt
              · rw [heq]; exact ⟨Real.log (1 + x), ⟨by simp, by simp⟩, by simp⟩
              · obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope Real.exp hlt
                  Real.continuous_exp.continuousOn Real.differentiable_exp.differentiableOn
                rw [Real.deriv_exp] at hslope
                refine ⟨c, ⟨by rw [min_eq_left hle]; exact hc.1.le, by rw [max_eq_right hle]; exact hc.2.le⟩, ?_⟩
                have hne : Real.log (1 + x) - Lx ≠ 0 := by linarith
                have hmul := (eq_div_iff hne).mp hslope
                linarith
            · push Not at hle
              obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope Real.exp hle
                Real.continuous_exp.continuousOn Real.differentiable_exp.differentiableOn
              rw [Real.deriv_exp] at hslope
              refine ⟨c, ⟨by rw [min_eq_right hle.le]; exact hc.1.le, by rw [max_eq_left hle.le]; exact hc.2.le⟩, ?_⟩
              have hne : Lx - Real.log (1 + x) ≠ 0 := by linarith
              have hmul := (eq_div_iff hne).mp hslope
              linarith
          obtain ⟨c, hc, heq⟩ := hmv
          have hc1 : c ≤ 1 := by
            have h1 : Real.log (1 + x) ≤ 1 := le_trans (le_abs_self _) (by linarith)
            have h2 : Lx ≤ 1 := le_trans (le_abs_self _) hLx1
            exact le_trans hc.2 (max_le h2 h1)
          have hexpc : Real.exp c ≤ 3 :=
            (Real.exp_le_exp.mpr hc1).trans (le_of_lt (Real.exp_one_lt_d9.trans (by norm_num)))
          rw [heq, abs_mul, abs_of_pos (Real.exp_pos c), abs_sub_comm Lx]
          exact mul_le_mul_of_nonneg_right hexpc (abs_nonneg _)
        have htri : |((truncExpPoly N).map (Rat.castHom ℝ)).eval Lx - (1 + x)| ≤
            |Real.exp Lx - ((truncExpPoly N).map (Rat.castHom ℝ)).eval Lx| + |Real.exp Lx - (1 + x)| := by
          have h1 := abs_add_le (((truncExpPoly N).map (Rat.castHom ℝ)).eval Lx - Real.exp Lx)
            (Real.exp Lx - (1 + x))
          have h2 : (((truncExpPoly N).map (Rat.castHom ℝ)).eval Lx - Real.exp Lx) +
              (Real.exp Lx - (1 + x)) = ((truncExpPoly N).map (Rat.castHom ℝ)).eval Lx - (1 + x) := by ring
          rw [h2, abs_sub_comm (((truncExpPoly N).map (Rat.castHom ℝ)).eval Lx) (Real.exp Lx)] at h1
          exact h1
        have hpowLx : |Lx| ^ (N + 1) ≤ 4 ^ (N + 1) * |x| ^ (N + 1) := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hLx_le _
        linarith
      intro d hd
      have h0 := poly_coeff_eq_zero_of_isBigO (by norm_num : (0 : ℝ) < 1 / 4) hbd d hd
      rw [Polynomial.coeff_map, Rat.coe_castHom] at h0
      exact_mod_cast h0
    -- 1b. Every coeff d of (truncExpPoly N).comp (truncLogPoly N) has norm <= p^d!
    have hpow_log_coeff : ∀ (k d : ℕ),
        ‖(((truncLogPoly N) ^ k).coeff d : ℂ_[p])‖ ≤ (p : ℝ) ^ d / (p : ℝ) ^ k := by
      intro k
      induction k with
      | zero =>
        intro d
        by_cases hd : d = 0
        · subst hd; simp
        · simp [Polynomial.coeff_one, hd]
      | succ k ih =>
        intro d
        rw [pow_succ, Polynomial.coeff_mul, Rat.cast_sum]
        refine norm_sum_le_of_forall_le p _ _ (by positivity) fun q hq => ?_
        have hqd : q.1 + q.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
        rw [Rat.cast_mul, norm_mul]
        have hlogc : ‖((truncLogPoly N).coeff q.2 : ℂ_[p])‖ ≤ (p : ℝ) ^ q.2 / (p : ℝ) := by
          by_cases hq2 : 1 ≤ q.2 ∧ q.2 ≤ N
          · have hce : (truncLogPoly N).coeff q.2 = (-1 : ℚ) ^ (q.2 - 1) / (q.2 : ℚ) := by
              simp only [truncLogPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
              rw [Finset.sum_eq_single (q.2 - 1)]
              · have : q.2 - 1 + 1 = q.2 := by omega
                simp [this]
              · intro j _ hne
                have : q.2 ≠ j + 1 := by omega
                simp [this]
              · intro hnot
                exact absurd (Finset.mem_range.mpr (by omega)) hnot
            rw [hce, Rat.cast_div, Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_natCast,
                norm_div, norm_pow, norm_neg, norm_one, one_pow, one_div]
            have hinv := inv_nat_le_norm_natCast p (by omega : q.2 ≠ 0)
            have hq2_pos : (0 : ℝ) < (q.2 : ℝ) := Nat.cast_pos.mpr (by omega)
            have h1 : ‖(q.2 : ℂ_[p])‖⁻¹ ≤ (q.2 : ℝ) := by
              have := inv_anti₀ (inv_pos.mpr hq2_pos) hinv
              rwa [inv_inv] at this
            have h2 : (q.2 : ℝ) ≤ (p : ℝ) ^ (q.2 - 1) := by
              exact_mod_cast nat_le_p_pow_pred p hq2.1
            have h3 : (p : ℝ) ^ (q.2 - 1) = (p : ℝ) ^ q.2 / (p : ℝ) := by
              rw [eq_div_iff (prime_pos_real p).ne', ← pow_succ, Nat.sub_add_cancel hq2.1]
            linarith
          · have hce : (truncLogPoly N).coeff q.2 = 0 := by
              simp only [truncLogPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
              refine Finset.sum_eq_zero fun j hj => ?_
              have hjN : j < N := Finset.mem_range.mp hj
              have hne : q.2 ≠ j + 1 := by omega
              simp [hne]
            rw [hce, Rat.cast_zero, norm_zero]
            positivity
        calc ‖(((truncLogPoly N) ^ k).coeff q.1 : ℂ_[p])‖ * ‖((truncLogPoly N).coeff q.2 : ℂ_[p])‖
            ≤ ((p : ℝ) ^ q.1 / (p : ℝ) ^ k) * ((p : ℝ) ^ q.2 / (p : ℝ)) :=
              mul_le_mul (ih q.1) hlogc (norm_nonneg _) (by positivity)
          _ = (p : ℝ) ^ d / (p : ℝ) ^ (k + 1) := by
              rw [div_mul_div_comm, ← pow_add, hqd, ← pow_succ]
    have hRcoeff : ∀ d : ℕ, N + 1 ≤ d → ‖((R.coeff d : ℚ) : ℂ_[p])‖ ≤ (p : ℝ) ^ d := by
      intro d _
      have hcomp_eq : ((truncExpPoly N).comp (truncLogPoly N)).coeff d =
          ∑ k ∈ Finset.range (N + 1), (k.factorial : ℚ)⁻¹ * ((truncLogPoly N) ^ k).coeff d := by
        simp only [truncExpPoly, Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp,
          Polynomial.pow_comp, Polynomial.X_comp, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
      have hcomp_norm : ‖((((truncExpPoly N).comp (truncLogPoly N)).coeff d : ℚ) : ℂ_[p])‖ ≤ (p : ℝ) ^ d := by
        rw [hcomp_eq, Rat.cast_sum]
        refine norm_sum_le_of_forall_le p _ _ (by positivity) fun k _ => ?_
        rw [Rat.cast_mul, Rat.cast_inv, Rat.cast_natCast, norm_mul, norm_inv]
        have hfac := norm_factorial_ge p k
        have hinv : ‖(k.factorial : ℂ_[p])‖⁻¹ ≤ (p : ℝ) ^ k := by
          have := inv_anti₀ (pow_pos (inv_p_pos p) k) hfac
          rwa [inv_pow, inv_inv] at this
        calc ‖(k.factorial : ℂ_[p])‖⁻¹ * ‖(((truncLogPoly N) ^ k).coeff d : ℂ_[p])‖
            ≤ (p : ℝ) ^ k * ((p : ℝ) ^ d / (p : ℝ) ^ k) :=
              mul_le_mul hinv (hpow_log_coeff k d) (norm_nonneg _) (by positivity)
          _ = (p : ℝ) ^ d := mul_div_cancel₀ _ (pow_pos (prime_pos_real p) k).ne'
      simp only [R, Polynomial.coeff_sub, Rat.cast_sub]
      refine (norm_sub_le_max p _ _).trans (max_le hcomp_norm ?_)
      have h1x : ‖(((1 + Polynomial.X : Polynomial ℚ).coeff d : ℚ) : ℂ_[p])‖ ≤ 1 := by
        simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X]
        split_ifs <;> first | omega | simp
      exact h1x.trans (one_le_pow₀ (prime_one_lt_real p).le)
    rw [Polynomial.eval_eq_sum_range]
    refine norm_sum_le_of_forall_le p _ _ (by positivity) fun d _ => ?_
    rw [Polynomial.coeff_map, Rat.coe_castHom, norm_mul, norm_pow]
    by_cases hd : d ≤ N
    · simp [hcoeff0 d hd]
    · have hge : N + 1 ≤ d := by omega
      calc ‖((R.coeff d : ℚ) : ℂ_[p])‖ * ‖a‖ ^ d
          ≤ (p : ℝ) ^ d * (((p : ℝ)⁻¹) ^ 2) ^ d :=
            mul_le_mul (hRcoeff d hge) (pow_le_pow_left₀ (norm_nonneg _) hu d)
              (by positivity) (by positivity)
        _ = ((p : ℝ)⁻¹) ^ d := by
            rw [← pow_mul, mul_comm 2 d, pow_mul, sq, ← mul_assoc, ← mul_pow,
                mul_inv_cancel₀ (prime_pos_real p).ne', one_pow, one_mul]
        _ ≤ ((p : ℝ)⁻¹) ^ (N + 1) :=
            pow_le_pow_of_le_one (inv_p_pos p).le (inv_p_lt_one p).le hge
  -- Step 2: E_N(log_p u) - E_N(L_N(a)) -> 0 as N -> ∞!
  have hlog_tail : ∀ N : ℕ, ‖principalUnitLog p u - ((truncLogPoly N).map (Rat.castHom ℂ_[p])).eval a‖ ≤
      ((p : ℝ)⁻¹) ^ (N + 1) := by
    intro N
    have hhas := (summable_norm_log_term p ha1).of_norm.hasSum
    have hev : ((truncLogPoly N).map (Rat.castHom ℂ_[p])).eval a =
        ∑ j ∈ Finset.range N, (-1 : ℂ_[p]) ^ j * a ^ (j + 1) / ((j + 1 : ℕ) : ℂ_[p]) := by
      simp only [truncLogPoly, Polynomial.map_sum, Polynomial.eval_finsetSum,
        Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        Rat.coe_castHom, Rat.cast_div, Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_natCast]
      refine Finset.sum_congr rfl fun j _ => by ring
    have htail := (hasSum_nat_add_iff' N).mpr hhas
    have hsub : principalUnitLog p u - ((truncLogPoly N).map (Rat.castHom ℂ_[p])).eval a =
        ∑' k : ℕ, (-1 : ℂ_[p]) ^ (k + N) * a ^ (k + N + 1) / ((k + N + 1 : ℕ) : ℂ_[p]) := by
      rw [hev, htail.tsum_eq]; rfl
    rw [hsub]
    refine norm_tsum_le_of_forall_le p _ (by positivity) fun k => ?_
    rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
    have hinv := inv_nat_le_norm_natCast p (Nat.succ_ne_zero (k + N))
    have h1 : ‖((k + N + 1 : ℕ) : ℂ_[p])‖⁻¹ ≤ ((k + N + 1 : ℕ) : ℝ) := by
      have := inv_anti₀ (inv_pos.mpr (by positivity : (0 : ℝ) < ((k + N + 1 : ℕ) : ℝ))) hinv
      rwa [inv_inv] at this
    have h2 : ((k + N + 1 : ℕ) : ℝ) ≤ (p : ℝ) ^ (k + N) := by
      exact_mod_cast nat_le_p_pow_pred p (Nat.succ_pos (k + N))
    rw [div_eq_mul_inv]
    calc ‖a‖ ^ (k + N + 1) * ‖((k + N + 1 : ℕ) : ℂ_[p])‖⁻¹
        ≤ (((p : ℝ)⁻¹) ^ 2) ^ (k + N + 1) * (p : ℝ) ^ (k + N) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hu _) (h1.trans h2) (by positivity) (by positivity)
      _ = ((p : ℝ)⁻¹) ^ (k + N + 2) := by
          have hpne : (p : ℝ) ≠ 0 := (prime_pos_real p).ne'
          rw [← pow_mul, inv_pow, inv_pow]
          field_simp [hpne]
          ring
      _ ≤ ((p : ℝ)⁻¹) ^ (N + 1) :=
          pow_le_pow_of_le_one (inv_p_pos p).le (inv_p_lt_one p).le (by omega)
  have hEL_diff : ∀ N : ℕ,
      ‖((truncExpPoly N).map (Rat.castHom ℂ_[p])).eval (principalUnitLog p u) -
       ((truncExpPoly N).map (Rat.castHom ℂ_[p])).eval (((truncLogPoly N).map (Rat.castHom ℂ_[p])).eval a)‖ ≤
        ((p : ℝ)⁻¹) ^ (N + 1) := by
    intro N
    set y1 : ℂ_[p] := principalUnitLog p u
    set y2 : ℂ_[p] := ((truncLogPoly N).map (Rat.castHom ℂ_[p])).eval a
    have hy2 : ‖y2‖ ≤ ((p : ℝ)⁻¹) ^ 2 := by
      by_cases hN0 : N = 0
      · subst hN0
        simp [y2, truncLogPoly]
      · have h1 : y2 = y1 - (y1 - y2) := by ring
        rw [h1]
        refine (norm_sub_le_max p y1 (y1 - y2)).trans (max_le hlog_bd ?_)
        exact (hlog_tail N).trans (pow_le_pow_of_le_one (inv_p_pos p).le (inv_p_lt_one p).le (by omega))
    have hev : ∀ y : ℂ_[p], ((truncExpPoly N).map (Rat.castHom ℂ_[p])).eval y =
        ∑ k ∈ Finset.range (N + 1), y ^ k / (k.factorial : ℂ_[p]) := by
      intro y
      simp only [truncExpPoly, Polynomial.map_sum, Polynomial.eval_finsetSum,
        Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        Rat.coe_castHom, Rat.cast_inv, Rat.cast_natCast]
      refine Finset.sum_congr rfl fun k _ => by rw [div_eq_inv_mul]
    rw [hev y1, hev y2, ← Finset.sum_sub_distrib]
    refine norm_sum_le_of_forall_le p _ _ (by positivity) fun k _ => ?_
    rw [← sub_div, norm_div]
    cases k with
    | zero => simp
    | succ k =>
      have hpow_sub : y1 ^ (k + 1) - y2 ^ (k + 1) =
          (y1 - y2) * ∑ j ∈ Finset.range (k + 1), y1 ^ j * y2 ^ (k - j) := by
        simpa [mul_comm] using geom_sum₂_mul y1 y2 (k + 1) |>.symm
      rw [hpow_sub, norm_mul]
      have hsum_le : ‖∑ j ∈ Finset.range (k + 1), y1 ^ j * y2 ^ (k - j)‖ ≤ (((p : ℝ)⁻¹) ^ 2) ^ k := by
        refine norm_sum_le_of_forall_le p _ _ (by positivity) fun j hj => ?_
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [norm_mul, norm_pow, norm_pow]
        calc ‖y1‖ ^ j * ‖y2‖ ^ (k - j)
            ≤ (((p : ℝ)⁻¹) ^ 2) ^ j * (((p : ℝ)⁻¹) ^ 2) ^ (k - j) :=
              mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hlog_bd j)
                         (pow_le_pow_left₀ (norm_nonneg _) hy2 (k - j))
                         (by positivity) (by positivity)
          _ = (((p : ℝ)⁻¹) ^ 2) ^ k := by rw [← pow_add, Nat.add_sub_of_le hjk]
      have hfac := norm_factorial_ge p (k + 1)
      have hinv : ‖((k + 1).factorial : ℂ_[p])‖⁻¹ ≤ (p : ℝ) ^ (k + 1) := by
        have := inv_anti₀ (pow_pos (inv_p_pos p) (k + 1)) hfac
        rwa [inv_pow, inv_inv] at this
      rw [div_eq_mul_inv]
      have hmul_le : ‖y1 - y2‖ * ‖∑ j ∈ Finset.range (k + 1), y1 ^ j * y2 ^ (k - j)‖ *
          ‖((k + 1).factorial : ℂ_[p])‖⁻¹ ≤
          ((p : ℝ)⁻¹) ^ (N + 1) * ((((p : ℝ)⁻¹) ^ 2) ^ k * (p : ℝ) ^ (k + 1)) := by
        rw [mul_assoc]
        exact mul_le_mul (hlog_tail N)
          (mul_le_mul hsum_le hinv (by positivity) (by positivity))
          (by positivity) (by positivity)
      cases k with
      | zero =>
        simp only [Nat.zero_add, Nat.factorial_one, Nat.cast_one, norm_one, inv_one, mul_one,
          Finset.sum_range_one, pow_zero, Nat.sub_zero]
        exact hlog_tail N
      | succ k =>
        have hpk : (((p : ℝ)⁻¹) ^ 2) ^ (k + 1) * (p : ℝ) ^ (k + 1 + 1) ≤ 1 := by
          have hpne : (p : ℝ) ≠ 0 := (prime_pos_real p).ne'
          have heq : (((p : ℝ)⁻¹) ^ 2) ^ (k + 1) * (p : ℝ) ^ (k + 1 + 1) = ((p : ℝ)⁻¹) ^ k := by
            rw [← pow_mul, inv_pow, inv_pow]
            field_simp [hpne]
            ring
          rw [heq]
          exact pow_le_one₀ (inv_p_pos p).le (inv_p_lt_one p).le
        calc ‖y1 - y2‖ * ‖∑ j ∈ Finset.range (k + 1 + 1), y1 ^ j * y2 ^ (k + 1 - j)‖ *
              ‖((k + 1 + 1).factorial : ℂ_[p])‖⁻¹
            ≤ ((p : ℝ)⁻¹) ^ (N + 1) * ((((p : ℝ)⁻¹) ^ 2) ^ (k + 1) * (p : ℝ) ^ (k + 1 + 1)) := hmul_le
          _ ≤ ((p : ℝ)⁻¹) ^ (N + 1) * 1 := mul_le_mul_of_nonneg_left hpk (by positivity)
          _ = ((p : ℝ)⁻¹) ^ (N + 1) := mul_one _
  -- Step 3: Conclude by taking N -> ∞!
  have htend_exp : Tendsto (fun N => ((truncExpPoly N).map (Rat.castHom ℂ_[p])).eval (principalUnitLog p u))
      atTop (nhds (padicExp p (principalUnitLog p u))) := by
    have hs := (summable_norm_exp_term p hlog_bd).of_norm
    have hfun : ∀ N, ((truncExpPoly N).map (Rat.castHom ℂ_[p])).eval (principalUnitLog p u) =
        ∑ k ∈ Finset.range (N + 1), (principalUnitLog p u) ^ k / (k.factorial : ℂ_[p]) := by
      intro N
      simp only [truncExpPoly, Polynomial.map_sum, Polynomial.eval_finsetSum,
        Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        Rat.coe_castHom, Rat.cast_inv, Rat.cast_natCast]
      refine Finset.sum_congr rfl fun k _ => by rw [div_eq_inv_mul]
    simp_rw [hfun]
    exact (hs.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  have htend_u : Tendsto (fun N => ((truncExpPoly N).map (Rat.castHom ℂ_[p])).eval (principalUnitLog p u) - u)
      atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_)
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (inv_p_pos p).le (inv_p_lt_one p)).comp
        (tendsto_add_atTop_nat 1))
    have h1pa : (1 : ℂ_[p]) + a = u := by simp [a]
    have hsplit : ((truncExpPoly N).map (Rat.castHom ℂ_[p])).eval (principalUnitLog p u) - u =
        (((truncExpPoly N).map (Rat.castHom ℂ_[p])).eval (principalUnitLog p u) -
         ((truncExpPoly N).map (Rat.castHom ℂ_[p])).eval (((truncLogPoly N).map (Rat.castHom ℂ_[p])).eval a)) +
        (((truncExpPoly N).comp (truncLogPoly N) - (1 + Polynomial.X)).map (Rat.castHom ℂ_[p]) |>.eval a) := by
      simp only [Polynomial.map_sub, Polynomial.map_comp, Polynomial.map_add, Polynomial.map_one,
        Polynomial.map_X, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
        Polynomial.eval_one, Polynomial.eval_X, h1pa]
      ring
    rw [hsplit]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hEL_diff N) (hcomp_bound N))
  exact sub_eq_zero.mp (tendsto_nhds_unique (htend_exp.sub tendsto_const_nhds) htend_u)

-- =========================================================================
-- Section 3: Ultrametric Schwarz Lemma & Algebraic Independence of z, exp_p(c z)
-- =========================================================================

private noncomputable def psEval (c : ℕ → ℂ_[p]) (z : ℂ_[p]) : ℂ_[p] :=
  ∑' k : ℕ, c k * z ^ k

private lemma psEval_summable_norm {c : ℕ → ℂ_[p]} {R B r : ℝ} (hR : 0 < R) (_hB : 0 ≤ B)
    (hr : 0 ≤ r) (hrR : r < R) (hc : ∀ k, ‖c k‖ * R ^ k ≤ B) {z : ℂ_[p]} (hz : ‖z‖ ≤ r) :
    Summable fun k : ℕ => ‖c k * z ^ k‖ := by
  have hbd : ∀ k : ℕ, ‖c k * z ^ k‖ ≤ B * (r / R) ^ k := by
    intro k
    rw [norm_mul, norm_pow, div_pow]
    have hRk : 0 < R ^ k := pow_pos hR k
    calc ‖c k‖ * ‖z‖ ^ k ≤ ‖c k‖ * r ^ k :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz k) (norm_nonneg _)
      _ = (‖c k‖ * R ^ k) * (r ^ k / R ^ k) := by field_simp [hRk.ne']
      _ ≤ B * (r ^ k / R ^ k) := mul_le_mul_of_nonneg_right (hc k) (by positivity)
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbd
    ((summable_geometric_of_lt_one (div_nonneg hr hR.le) ((div_lt_one hR).mpr hrR)).mul_left B)

private lemma norm_psEval_le {c : ℕ → ℂ_[p]} {R B r : ℝ} (hR : 0 < R) (hB : 0 ≤ B)
    (_hr : 0 ≤ r) (hrR : r < R) (hc : ∀ k, ‖c k‖ * R ^ k ≤ B) {z : ℂ_[p]} (hz : ‖z‖ ≤ r) :
    ‖psEval p c z‖ ≤ B := by
  refine norm_tsum_le_of_forall_le p _ hB fun k => ?_
  rw [norm_mul, norm_pow]
  have hRk : 0 < R ^ k := pow_pos hR k
  calc ‖c k‖ * ‖z‖ ^ k ≤ ‖c k‖ * R ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hz.trans hrR.le) k) (norm_nonneg _)
    _ ≤ B := hc k

private lemma psEval_div_linear {c : ℕ → ℂ_[p]} {R B r : ℝ} (hR : 0 < R) (hB : 0 ≤ B)
    (hr : 0 ≤ r) (hrR : r < R) (hc : ∀ k, ‖c k‖ * R ^ k ≤ B)
    {a : ℂ_[p]} (ha : ‖a‖ ≤ r) (hzero : psEval p c a = 0) :
    ∃ d : ℕ → ℂ_[p], (∀ k, ‖d k‖ * R ^ k ≤ B / R) ∧
      ∀ z : ℂ_[p], ‖z‖ ≤ r → psEval p c z = (z - a) * psEval p d z := by
  let d : ℕ → ℂ_[p] := fun k => ∑' m : ℕ, c (k + 1 + m) * a ^ m
  have hd_summ : ∀ k : ℕ, Summable fun m : ℕ => ‖c (k + 1 + m) * a ^ m‖ := by
    intro k
    have hbd : ∀ m : ℕ, ‖c (k + 1 + m) * a ^ m‖ ≤ (B / R ^ (k + 1)) * (r / R) ^ m := by
      intro m
      rw [norm_mul, norm_pow, div_pow]
      have hRpos : 0 < R ^ (k + 1 + m) := pow_pos hR _
      calc ‖c (k + 1 + m)‖ * ‖a‖ ^ m ≤ ‖c (k + 1 + m)‖ * r ^ m :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ha m) (norm_nonneg _)
        _ = (‖c (k + 1 + m)‖ * R ^ (k + 1 + m)) * (r ^ m / (R ^ (k + 1) * R ^ m)) := by
            rw [← pow_add]; field_simp [hRpos.ne']
        _ ≤ B * (r ^ m / (R ^ (k + 1) * R ^ m)) := mul_le_mul_of_nonneg_right (hc _) (by positivity)
        _ = B / R ^ (k + 1) * (r ^ m / R ^ m) := by ring
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbd
      ((summable_geometric_of_lt_one (div_nonneg hr hR.le) ((div_lt_one hR).mpr hrR)).mul_left _)
  have hd_bd : ∀ k : ℕ, ‖d k‖ * R ^ k ≤ B / R := by
    intro k
    have h1 : ‖d k‖ ≤ B / R ^ (k + 1) := by
      refine norm_tsum_le_of_forall_le p _ (by positivity) fun m => ?_
      rw [norm_mul, norm_pow]
      have hRpos : 0 < R ^ (k + 1 + m) := pow_pos hR _
      calc ‖c (k + 1 + m)‖ * ‖a‖ ^ m ≤ ‖c (k + 1 + m)‖ * R ^ m :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (ha.trans hrR.le) m) (norm_nonneg _)
        _ = (‖c (k + 1 + m)‖ * R ^ (k + 1 + m)) / R ^ (k + 1) := by
            rw [pow_add]; field_simp [(pow_pos hR (k + 1)).ne']
        _ ≤ B / R ^ (k + 1) := div_le_div_of_nonneg_right (hc _) (by positivity)
    calc ‖d k‖ * R ^ k ≤ (B / R ^ (k + 1)) * R ^ k := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = B / R := by rw [pow_succ]; field_simp [hR.ne', (pow_pos hR k).ne']
  have hd_rec : ∀ k : ℕ, d k - a * d (k + 1) = c (k + 1) := by
    intro k
    have h1 : d k = c (k + 1) + ∑' m : ℕ, c (k + 1 + (m + 1)) * a ^ (m + 1) := by
      simpa [d] using (hd_summ k).of_norm.tsum_eq_zero_add
    have h2 : a * d (k + 1) = ∑' m : ℕ, c (k + 1 + (m + 1)) * a ^ (m + 1) := by
      rw [← tsum_mul_left]
      congr 1; funext m
      have : k + 1 + 1 + m = k + 1 + (m + 1) := by omega
      rw [this, pow_succ']; ring
    rw [h1, h2, add_sub_cancel_right]
  have hd_0 : -a * d 0 = c 0 := by
    have h1 : psEval p c a = c 0 + ∑' m : ℕ, c (m + 1) * a ^ (m + 1) := by
      simpa [psEval] using (psEval_summable_norm p hR hB hr hrR hc ha).of_norm.tsum_eq_zero_add
    have h2 : a * d 0 = ∑' m : ℕ, c (m + 1) * a ^ (m + 1) := by
      rw [← tsum_mul_left]
      congr 1; funext m
      have : 0 + 1 + m = m + 1 := by omega
      rw [this, pow_succ']; ring
    rw [hzero, ← h2] at h1
    linear_combination h1
  refine ⟨d, hd_bd, fun z hz => ?_⟩
  have hds := (psEval_summable_norm p hR (div_nonneg hB hR.le) hr hrR hd_bd hz).of_norm
  have h1 : z * psEval p d z = ∑' k : ℕ, d k * z ^ (k + 1) := by
    rw [psEval, ← tsum_mul_left]
    congr 1; funext k; rw [pow_succ']; ring
  have h2 : a * psEval p d z = a * d 0 + ∑' k : ℕ, a * d (k + 1) * z ^ (k + 1) := by
    rw [psEval, ← tsum_mul_left, (hds.mul_left a).tsum_eq_zero_add]
    simp only [pow_zero, mul_one]
    congr 1; congr 1; funext k; ring
  have h3 : (z - a) * psEval p d z =
      -a * d 0 + ∑' k : ℕ, (d k - a * d (k + 1)) * z ^ (k + 1) := by
    rw [sub_mul, h1, h2]
    have hs1 : Summable fun k : ℕ => d k * z ^ (k + 1) :=
      (hds.mul_left z).congr fun k => by rw [pow_succ']; ring
    have hs2 : Summable fun k : ℕ => a * d (k + 1) * z ^ (k + 1) :=
      ((hds.comp_injective (add_left_injective 1)).mul_left a).congr fun k => by
        simp only [Function.comp_def]; ring
    have hsub := hs1.tsum_sub hs2
    have hsub_eq : (∑' k : ℕ, (d k * z ^ (k + 1) - a * d (k + 1) * z ^ (k + 1))) =
        ∑' k : ℕ, (d k - a * d (k + 1)) * z ^ (k + 1) := by
      congr 1; funext k; ring
    rw [← hsub_eq, hsub]
    ring
  rw [h3, hd_0]
  simp_rw [hd_rec]
  have hcs := (psEval_summable_norm p hR hB hr hrR hc hz).of_norm
  simpa [psEval] using hcs.tsum_eq_zero_add

private lemma psEval_schwarz {c : ℕ → ℂ_[p]} {R B r : ℝ} (hR : 0 < R) (hB : 0 ≤ B)
    (hr : 0 ≤ r) (hrR : r < R) (hc : ∀ k, ‖c k‖ * R ^ k ≤ B)
    (Z : Finset ℂ_[p]) (hZ : ∀ a ∈ Z, ‖a‖ ≤ r ∧ psEval p c a = 0) :
    ∀ w : ℂ_[p], ‖w‖ ≤ r → ‖psEval p c w‖ ≤ (r / R) ^ Z.card * B := by
  classical
  have hfac : ∀ (Z : Finset ℂ_[p]), (∀ a ∈ Z, ‖a‖ ≤ r ∧ psEval p c a = 0) →
      ∃ d : ℕ → ℂ_[p], (∀ k, ‖d k‖ * R ^ k ≤ B / R ^ Z.card) ∧
        ∀ w : ℂ_[p], ‖w‖ ≤ r → psEval p c w = (∏ a ∈ Z, (w - a)) * psEval p d w := by
    intro Z
    induction Z using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨c, fun k => by simpa using hc k, fun w _ => by simp⟩
    | insert a Z ha ih =>
      intro hZa
      obtain ⟨d, hd_bd, hd_eq⟩ := ih fun x hx => hZa x (Finset.mem_insert_of_mem hx)
      have ha_mem := hZa a (Finset.mem_insert_self a Z)
      have hda_zero : psEval p d a = 0 := by
        have h1 := hd_eq a ha_mem.1
        rw [ha_mem.2] at h1
        have hprod_ne : (∏ x ∈ Z, (a - x)) ≠ 0 := by
          rw [Finset.prod_ne_zero_iff]
          intro x hx
          exact sub_ne_zero.mpr fun h => ha (h ▸ hx)
        exact (mul_eq_zero.mp h1.symm).resolve_left hprod_ne
      obtain ⟨d', hd'_bd, hd'_eq⟩ := psEval_div_linear p hR (div_nonneg hB (by positivity)) hr hrR
        hd_bd ha_mem.1 hda_zero
      refine ⟨d', fun k => ?_, fun w hw => ?_⟩
      · rw [Finset.card_insert_of_notMem ha, pow_succ]
        have := hd'_bd k
        rwa [div_div] at this
      · rw [hd_eq w hw, hd'_eq w hw, Finset.prod_insert ha]
        ring
  obtain ⟨d, hd_bd, hd_eq⟩ := hfac Z hZ
  intro w hw
  rw [hd_eq w hw, norm_mul]
  have hprod : ‖∏ a ∈ Z, (w - a)‖ ≤ r ^ Z.card := by
    rw [norm_prod]
    calc ∏ a ∈ Z, ‖w - a‖ ≤ ∏ _a ∈ Z, r :=
          Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun a ha =>
            (norm_sub_le_max p w a).trans (max_le hw (hZ a ha).1)
      _ = r ^ Z.card := by simp
  have hd_w := norm_psEval_le p hR (div_nonneg hB (by positivity)) hr hrR hd_bd hw
  calc ‖∏ a ∈ Z, (w - a)‖ * ‖psEval p d w‖ ≤ r ^ Z.card * (B / R ^ Z.card) :=
        mul_le_mul hprod hd_w (norm_nonneg _) (by positivity)
    _ = (r / R) ^ Z.card * B := by rw [div_pow]; ring

private lemma psEval_coeffs_zero_of_all_zeros {c : ℕ → ℂ_[p]} {R B r : ℝ}
    (hR : 0 < R) (hB : 0 ≤ B) (hr : 0 < r) (hrR : r < R)
    (hc : ∀ k, ‖c k‖ * R ^ k ≤ B)
    (hinf : ∀ S : ℕ, ∃ Z : Finset ℂ_[p], Z.card = S ∧ ∀ a ∈ Z, ‖a‖ ≤ r ∧ psEval p c a = 0) :
    ∀ k, c k = 0 := by
  have hall : ∀ w : ℂ_[p], ‖w‖ ≤ r → psEval p c w = 0 := by
    intro w hw
    have hnorm0 : ‖psEval p c w‖ ≤ 0 := by
      have ht : Tendsto (fun S : ℕ => (r / R) ^ S * B) atTop (nhds 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hr.le hR.le)
          ((div_lt_one hR).mpr hrR)).mul_const B
      refine ge_of_tendsto' ht fun S => ?_
      obtain ⟨Z, hZc, hZ⟩ := hinf S
      simpa [hZc] using psEval_schwarz p hR hB hr.le hrR hc Z hZ w hw
    exact norm_eq_zero.mp (le_antisymm hnorm0 (norm_nonneg _))
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    -- Evaluate at w_m = p^m for large m so ‖w_m‖ = p^-m <= r
    have hnorm_le : ∀ m : ℕ, ((p : ℝ)⁻¹) ^ m ≤ r →
        ‖c k‖ ≤ (B / R ^ (k + 1)) * ((p : ℝ)⁻¹) ^ m := by
      intro m hm
      let w : ℂ_[p] := (p : ℂ_[p]) ^ m
      have hw : ‖w‖ ≤ r := by simpa [w, norm_pow, norm_p_cp p] using hm
      have hwnz : w ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
      have h0 : psEval p c w = 0 := hall w hw
      have hshift : psEval p c w = ∑' j : ℕ, c (j + k) * w ^ (j + k) := by
        unfold psEval
        have hs := (psEval_summable_norm p hR hB hr.le hrR hc hw).of_norm
        have h1 := (hasSum_nat_add_iff' k).mpr hs.hasSum
        have hpref : ∑ i ∈ Finset.range k, c i * w ^ i = 0 :=
          Finset.sum_eq_zero fun i hi => by simp [ih i (Finset.mem_range.mp hi)]
        rw [hpref, sub_zero] at h1
        exact h1.tsum_eq.symm
      rw [hshift] at h0
      have hs2 : Summable fun j : ℕ => c (j + k) * w ^ (j + k) :=
        ((psEval_summable_norm p hR hB hr.le hrR hc hw).of_norm).comp_injective (add_left_injective k)
      have hstep := hs2.tsum_eq_zero_add
      rw [h0] at hstep
      simp only [zero_add] at hstep
      have hck : c k * w ^ k = -∑' j : ℕ, c (j + 1 + k) * w ^ (j + 1 + k) := by
        linear_combination -hstep
      have hdiv : c k = -∑' j : ℕ, c (j + 1 + k) * w ^ (j + 1) := by
        have h1 : (∑' j : ℕ, c (j + 1 + k) * w ^ (j + 1 + k)) =
            (∑' j : ℕ, c (j + 1 + k) * w ^ (j + 1)) * w ^ k := by
          rw [← tsum_mul_right]
          congr 1; funext j; rw [pow_add]; ring
        rw [h1, ← neg_mul] at hck
        exact mul_right_cancel₀ (pow_ne_zero k hwnz) hck
      rw [hdiv, norm_neg]
      refine norm_tsum_le_of_forall_le p _ (by positivity) fun j => ?_
      rw [norm_mul, norm_pow]
      have hwn : ‖w‖ = ((p : ℝ)⁻¹) ^ m := by simp [w, norm_pow, norm_p_cp p]
      have hRpos : 0 < R ^ (j + 1 + k) := pow_pos hR _
      calc ‖c (j + 1 + k)‖ * ‖w‖ ^ (j + 1)
          = (‖c (j + 1 + k)‖ * R ^ (j + 1 + k)) / R ^ (k + 1) * (‖w‖ / R) ^ j * ‖w‖ := by
            rw [div_pow, pow_succ]
            have h1 : j + 1 + k = k + 1 + j := by omega
            rw [h1, pow_add]
            field_simp [(pow_pos hR (k + 1)).ne', (pow_pos hR j).ne']
        _ ≤ (B / R ^ (k + 1)) * 1 * ((p : ℝ)⁻¹) ^ m := by
            have h1 : ‖c (j + 1 + k)‖ * R ^ (j + 1 + k) / R ^ (k + 1) ≤ B / R ^ (k + 1) :=
              div_le_div_of_nonneg_right (hc _) (by positivity)
            have h2 : (‖w‖ / R) ^ j ≤ 1 :=
              pow_le_one₀ (div_nonneg (norm_nonneg _) hR.le)
                ((div_le_one hR).mpr (hw.trans hrR.le))
            have h3 : (‖c (j + 1 + k)‖ * R ^ (j + 1 + k) / R ^ (k + 1)) * (‖w‖ / R) ^ j ≤
                (B / R ^ (k + 1)) * 1 :=
              mul_le_mul h1 h2 (by positivity) (by positivity)
            rw [← hwn]
            exact mul_le_mul_of_nonneg_right h3 (norm_nonneg w)
        _ = (B / R ^ (k + 1)) * ((p : ℝ)⁻¹) ^ m := by rw [mul_one]
    have hnorm0 : ‖c k‖ ≤ 0 := by
      have ht : Tendsto (fun m : ℕ => (B / R ^ (k + 1)) * ((p : ℝ)⁻¹) ^ m) atTop (nhds 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_p_pos p).le (inv_p_lt_one p)).const_mul _
      refine ge_of_tendsto ht ?_
      filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one (inv_p_pos p).le (inv_p_lt_one p)).eventually
        (Iio_mem_nhds hr)] with m hm
      exact hnorm_le m (le_of_lt hm)
    exact norm_eq_zero.mp (le_antisymm hnorm0 (norm_nonneg _))

-- Algebraic independence of z and exp_p(c z) via formal derivative on Taylor coefficients
private noncomputable def expPolyCoeff {n : ℕ} (P : Fin n → Polynomial ℂ_[p])
    (μ : Fin n → ℂ_[p]) (k : ℕ) : ℂ_[p] :=
  ∑ j : Fin n, ∑ i ∈ Finset.range (k + 1),
    (P j).coeff i * (μ j) ^ (k - i) / ((k - i).factorial : ℂ_[p])

private lemma expPolyCoeff_deriv {n : ℕ} (P : Fin n → Polynomial ℂ_[p]) (μ : Fin n → ℂ_[p])
    (k : ℕ) :
    ((k + 1 : ℕ) : ℂ_[p]) * expPolyCoeff p P μ (k + 1) =
      expPolyCoeff p (fun j => (P j).derivative + Polynomial.C (μ j) * P j) μ k := by
  simp only [expPolyCoeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hsplit : ∀ i ∈ Finset.range (k + 2),
      ((k + 1 : ℕ) : ℂ_[p]) * ((P j).coeff i * (μ j) ^ (k + 1 - i) / ((k + 1 - i).factorial : ℂ_[p])) =
      ((i : ℂ_[p]) * (P j).coeff i * (μ j) ^ (k + 1 - i) / ((k + 1 - i).factorial : ℂ_[p])) +
      (((k + 1 - i : ℕ) : ℂ_[p]) * (P j).coeff i * (μ j) ^ (k + 1 - i) / ((k + 1 - i).factorial : ℂ_[p])) := by
    intro i hi
    have hik : i ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hsum : ((k + 1 : ℕ) : ℂ_[p]) = (i : ℂ_[p]) + ((k + 1 - i : ℕ) : ℂ_[p]) := by
      exact_mod_cast (Nat.add_sub_of_le hik).symm
    rw [hsum]; ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  -- Term 1: shift i -> i + 1 (i = 0 gives 0)
  have hterm1 : ∑ i ∈ Finset.range (k + 2),
      (i : ℂ_[p]) * (P j).coeff i * (μ j) ^ (k + 1 - i) / ((k + 1 - i).factorial : ℂ_[p]) =
      ∑ i ∈ Finset.range (k + 1),
        (P j).derivative.coeff i * (μ j) ^ (k - i) / ((k - i).factorial : ℂ_[p]) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, zero_div, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.coeff_derivative]
    have hsub : k + 1 - (i + 1) = k - i := by omega
    rw [hsub]
    push_cast
    ring
  -- Term 2: i = k + 1 gives 0, and for i <= k cancel (k + 1 - i) against (k + 1 - i)!
  have hterm2 : ∑ i ∈ Finset.range (k + 2),
      ((k + 1 - i : ℕ) : ℂ_[p]) * (P j).coeff i * (μ j) ^ (k + 1 - i) / ((k + 1 - i).factorial : ℂ_[p]) =
      ∑ i ∈ Finset.range (k + 1),
        (Polynomial.C (μ j) * P j).coeff i * (μ j) ^ (k - i) / ((k - i).factorial : ℂ_[p]) := by
    rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, zero_div, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hsub : k + 1 - i = (k - i) + 1 := by omega
    rw [hsub, Nat.factorial_succ, Nat.cast_mul, pow_succ', Polynomial.coeff_C_mul]
    have hne : (((k - i) + 1 : ℕ) : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    field_simp [hne]
  rw [hterm1, hterm2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.coeff_add, add_mul, add_div]

private lemma expPolyCoeff_shift_op {n : ℕ} (P : Fin n → Polynomial ℂ_[p]) (μ : Fin n → ℂ_[p])
    (α : ℂ_[p]) (h0 : ∀ k, expPolyCoeff p P μ k = 0) :
    ∀ k, expPolyCoeff p (fun j => (P j).derivative + Polynomial.C (μ j - α) * P j) μ k = 0 := by
  intro k
  have h1 := expPolyCoeff_deriv p P μ k
  rw [h0 (k + 1), mul_zero] at h1
  have h2 : expPolyCoeff p (fun j => (P j).derivative + Polynomial.C (μ j - α) * P j) μ k =
      expPolyCoeff p (fun j => (P j).derivative + Polynomial.C (μ j) * P j) μ k -
      α * expPolyCoeff p P μ k := by
    simp only [expPolyCoeff, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul]
    ring
  rw [h2, ← h1, h0 k, mul_zero, sub_zero]

private lemma poly_deriv_add_const_ne_zero {Q : Polynomial ℂ_[p]} {a : ℂ_[p]}
    (hQ : Q ≠ 0) (ha : a ≠ 0) : Q.derivative + Polynomial.C a * Q ≠ 0 := by
  intro heq
  have hcoeff := congrArg (fun R : Polynomial ℂ_[p] => R.coeff Q.natDegree) heq
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_zero] at hcoeff
  have hder0 : Q.derivative.coeff Q.natDegree = 0 := by
    by_cases h0 : Q.natDegree = 0
    · rw [Polynomial.natDegree_eq_zero_iff_degree_le_zero.mp h0 |> Polynomial.eq_C_of_degree_le_zero,
          Polynomial.derivative_C, Polynomial.coeff_zero]
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (Polynomial.natDegree_derivative_le Q) (Nat.sub_lt (Nat.pos_of_ne_zero h0) zero_lt_one))
  rw [hder0, zero_add] at hcoeff
  exact mul_ne_zero ha (Polynomial.leadingCoeff_ne_zero.mpr hQ) hcoeff

private lemma expPolyCoeff_eq_zero_imp :
    ∀ (n : ℕ) (P : Fin n → Polynomial ℂ_[p]) (μ : Fin n → ℂ_[p]),
      Function.Injective μ → (∀ k, expPolyCoeff p P μ k = 0) → ∀ j, P j = 0 := by
  intro n
  induction n with
  | zero => intro _ _ _ _ j; exact Fin.elim0 j
  | succ n ih =>
    intro P μ hμ h0
    -- Apply T(Q)_j = Q'_j + (μ j - μ last) * Q_j iteratively m = (P last).natDegree + 1 times!
    let α : ℂ_[p] := μ (Fin.last n)
    let step : (Fin (n + 1) → Polynomial ℂ_[p]) → (Fin (n + 1) → Polynomial ℂ_[p]) :=
      fun Q j => (Q j).derivative + Polynomial.C (μ j - α) * Q j
    have hstep0 : ∀ m k, expPolyCoeff p (step^[m] P) μ k = 0 := by
      intro m
      induction m with
      | zero => exact h0
      | succ m ihm =>
        rw [Function.iterate_succ_apply']
        exact expPolyCoeff_shift_op p (step^[m] P) μ α ihm
    have hstep_last : ∀ m, (step^[m] P) (Fin.last n) = (Polynomial.derivative^[m] (P (Fin.last n))) := by
      intro m
      induction m with
      | zero => rfl
      | succ m ihm =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ihm]
        simp [step, α]
    have hstep_ne : ∀ (m : ℕ) (j : Fin n), P j.castSucc ≠ 0 → (step^[m] P) j.castSucc ≠ 0 := by
      intro m j hne
      induction m with
      | zero => exact hne
      | succ m ihm =>
        rw [Function.iterate_succ_apply']
        have hsub_ne : μ j.castSucc - α ≠ 0 :=
          sub_ne_zero.mpr fun h => Fin.castSucc_ne_last j (hμ h)
        exact poly_deriv_add_const_ne_zero p ihm hsub_ne
    let m := (P (Fin.last n)).natDegree + 1
    have hlast0 : (step^[m] P) (Fin.last n) = 0 := by
      rw [hstep_last]
      exact Polynomial.iterate_derivative_eq_zero (Nat.lt_succ_self _)
    -- Restrict to Fin n!
    let Q' : Fin n → Polynomial ℂ_[p] := fun j => (step^[m] P) j.castSucc
    let μ' : Fin n → ℂ_[p] := fun j => μ j.castSucc
    have hQ'0 : ∀ k, expPolyCoeff p Q' μ' k = 0 := by
      intro k
      have hk := hstep0 m k
      unfold expPolyCoeff at hk ⊢
      rw [Fin.sum_univ_castSucc] at hk
      simp only [hlast0, Polynomial.coeff_zero, zero_mul, zero_div, Finset.sum_const_zero, add_zero] at hk
      exact hk
    have hQ'zero : ∀ j : Fin n, Q' j = 0 :=
      ih Q' μ' (hμ.comp (Fin.castSucc_injective n)) hQ'0
    have hPcast : ∀ j : Fin n, P j.castSucc = 0 := by
      intro j
      by_contra hne
      exact hstep_ne m j hne (hQ'zero j)
    have hPlast : P (Fin.last n) = 0 := by
      by_contra hne
      let d := (P (Fin.last n)).natDegree
      have hlast_only : ∀ k, expPolyCoeff p (fun _ : Fin 1 => P (Fin.last n)) (fun _ => α) k = 0 := by
        intro k
        have hk := h0 k
        unfold expPolyCoeff at hk ⊢
        rw [Fin.sum_univ_castSucc] at hk
        have hzero_rest : ∑ j : Fin n, ∑ i ∈ Finset.range (k + 1),
            (P j.castSucc).coeff i * (μ j.castSucc) ^ (k - i) / ((k - i).factorial : ℂ_[p]) = 0 :=
          Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun i _ => by simp [hPcast j]
        rw [hzero_rest, zero_add] at hk
        simpa [α] using hk
      -- Apply shift by α d times: derivative^[d] (P last) = C (d! * leadingCoeff)
      let step1 : (Fin 1 → Polynomial ℂ_[p]) → (Fin 1 → Polynomial ℂ_[p]) :=
        fun Q _ => (Q 0).derivative + Polynomial.C (α - α) * Q 0
      have h1_0 : ∀ r k, expPolyCoeff p (step1^[r] (fun _ => P (Fin.last n))) (fun _ => α) k = 0 := by
        intro r
        induction r with
        | zero => exact hlast_only
        | succ r ihr =>
          rw [Function.iterate_succ_apply']
          exact expPolyCoeff_shift_op p _ _ α ihr
      have h1_eq : ∀ r, (step1^[r] (fun _ => P (Fin.last n))) 0 =
          Polynomial.derivative^[r] (P (Fin.last n)) := by
        intro r
        induction r with
        | zero => rfl
        | succ r ihr =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ihr]
          simp [step1]
      have hd0 := h1_0 d 0
      simp only [expPolyCoeff, Fin.sum_univ_one, Nat.zero_add, Finset.sum_range_one, Nat.sub_zero,
        pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one, h1_eq] at hd0
      have hlead : (Polynomial.derivative^[d] (P (Fin.last n))).coeff 0 =
          (d.factorial : ℂ_[p]) * (P (Fin.last n)).leadingCoeff := by
        rw [Polynomial.coeff_iterate_derivative, zero_add, Nat.descFactorial_self, nsmul_eq_mul]
        rfl
      rw [hlead] at hd0
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d))
        (Polynomial.leadingCoeff_ne_zero.mpr hne) hd0
    intro j
    refine Fin.lastCases hPlast hPcast j

-- =========================================================================
-- Section 4: Siegel's Lemma in Z^N
-- =========================================================================

private lemma siegel_lemma {E N H : ℕ} (hH : 1 ≤ H) (hN : 0 < N) (hNE : 2 * E ≤ N)
    (A : Fin E → Fin N → ℤ) (hA : ∀ e j, |A e j| ≤ H) :
    ∃ x : Fin N → ℤ, x ≠ 0 ∧ (∀ e, ∑ j, A e j * x j = 0) ∧
      ∀ j, |x j| ≤ (4 * N * H : ℕ) := by
  let B : ℕ := 4 * N * H
  let M : ℕ := N * H * B
  have hbound : ∀ (y : Fin N → Fin (B + 1)) (e : Fin E),
      |∑ j, A e j * (y j : ℤ)| ≤ (M : ℤ) := by
    intro y e
    calc |∑ j, A e j * (y j : ℤ)|
        ≤ ∑ j : Fin N, |A e j * (y j : ℤ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin N, (H : ℤ) * (B : ℤ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
          exact mul_le_mul (hA e j) (by exact_mod_cast Nat.lt_succ_iff.mp (y j).isLt)
            (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      _ = (M : ℤ) := by simp [M]; ring
  let Φ : (Fin N → Fin (B + 1)) → (Fin E → Fin (2 * M + 1)) := fun y e =>
    ⟨((∑ j, A e j * (y j : ℤ)) + (M : ℤ)).toNat, by
      have hb := abs_le.mp (hbound y e)
      omega⟩
  by_cases hE0 : E = 0
  · subst hE0
    refine ⟨fun _ => 1, fun h => by have := congrFun h ⟨0, hN⟩; norm_num at this,
      fun e => Fin.elim0 e, fun _ => ?_⟩
    have h1 : 1 ≤ 4 * N * H := by nlinarith
    simp only [abs_one]
    exact_mod_cast h1
  · have hcard' : Fintype.card (Fin E → Fin (2 * M + 1)) < Fintype.card (Fin N → Fin (B + 1)) := by
      simp only [Fintype.card_fun, Fintype.card_fin]
      have hsq : 2 * M + 1 < (B + 1) ^ 2 := by
        have h1 : 1 ≤ N * H := Nat.mul_pos hN (by omega)
        dsimp only [M, B]
        nlinarith
      calc (2 * M + 1) ^ E < ((B + 1) ^ 2) ^ E := Nat.pow_lt_pow_left hsq hE0
        _ = (B + 1) ^ (2 * E) := by rw [← pow_mul]
        _ ≤ (B + 1) ^ N := Nat.pow_le_pow_right (Nat.succ_pos B) hNE
    obtain ⟨y₁, y₂, hne, hΦ⟩ := Fintype.exists_ne_map_eq_of_card_lt Φ hcard'
    refine ⟨fun j => (y₁ j : ℤ) - (y₂ j : ℤ), ?_, ?_, ?_⟩
    · intro hz
      apply hne
      funext j
      have h1 := congrFun hz j
      have h2 : (y₁ j : ℤ) = (y₂ j : ℤ) := sub_eq_zero.mp h1
      exact Fin.ext (by exact_mod_cast h2)
    · intro e
      have he := congrArg Fin.val (congrFun hΦ e)
      dsimp only [Φ] at he
      have hb1 := abs_le.mp (hbound y₁ e)
      have hb2 := abs_le.mp (hbound y₂ e)
      have heq : ∑ j, A e j * (y₁ j : ℤ) = ∑ j, A e j * (y₂ j : ℤ) := by omega
      have hsub : ∑ j, A e j * ((y₁ j : ℤ) - (y₂ j : ℤ)) =
          (∑ j, A e j * (y₁ j : ℤ)) - (∑ j, A e j * (y₂ j : ℤ)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsub, heq, sub_self]
    · intro j
      have h1 : (y₁ j : ℤ) ≤ B := by exact_mod_cast Nat.lt_succ_iff.mp (y₁ j).isLt
      have h2 : (y₂ j : ℤ) ≤ B := by exact_mod_cast Nat.lt_succ_iff.mp (y₂ j).isLt
      have h1' : (0 : ℤ) ≤ y₁ j := Int.natCast_nonneg _
      have h2' : (0 : ℤ) ≤ y₂ j := Int.natCast_nonneg _
      dsimp only
      rw [abs_le]
      exact ⟨by omega, by omega⟩

-- =========================================================================
-- Section 5: Finite Z-Lattice Representation & Cayley-Hamilton Liouville Bound
-- =========================================================================

private lemma exists_int_monic_multiple {x : ℂ_[p]} (hx : IsAlgebraic ℚ x) :
    ∃ (d : ℕ) (D : ℕ) (c : Fin d → ℤ), 0 < d ∧ 0 < D ∧
      ((D : ℂ_[p]) * x) ^ d = ∑ r : Fin d, (c r : ℂ_[p]) * ((D : ℂ_[p]) * x) ^ (r : ℕ) := by
  obtain ⟨P, hPne, hPx⟩ := hx
  -- Clear denominators of P ∈ ℚ[X]
  let den : ℕ := ∏ i ∈ P.support, (P.coeff i).den
  have hden_pos : 0 < den := Finset.prod_pos fun i _ => (P.coeff i).pos
  let Q : Polynomial ℤ :=
    ∑ i ∈ P.support, Polynomial.C (((P.coeff i) * (den : ℚ)).num) * Polynomial.X ^ i
  have hQ_map : Q.map (Int.castRingHom ℚ) = Polynomial.C (den : ℚ) * P := by
    ext i
    simp only [Q, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero, Int.coe_castRingHom]
    by_cases hi : i ∈ P.support
    · rw [Finset.sum_eq_single i]
      · simp only [ite_true]
        have hdvd : (P.coeff i).den ∣ den := Finset.dvd_prod_of_mem _ hi
        obtain ⟨k, hk⟩ := hdvd
        have hq : P.coeff i * (den : ℚ) = ((P.coeff i).num * (k : ℤ) : ℤ) := by
          have h1 : P.coeff i = ((P.coeff i).num : ℚ) / ((P.coeff i).den : ℚ) :=
            (Rat.num_div_den (P.coeff i)).symm
          conv_lhs => rw [h1, hk]
          push_cast
          have hne : ((P.coeff i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (P.coeff i).pos.ne'
          field_simp [hne]
        rw [hq, Rat.num_intCast, mul_comm (den : ℚ), hq]
      · intro j _ hji; simp [hji.symm]
      · intro hnot; exact absurd hi hnot
    · have h0 : P.coeff i = 0 := Polynomial.notMem_support_iff.mp hi
      rw [h0, mul_zero]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hne : i ≠ j := fun h => hi (h ▸ hj)
      simp [hne]
  have hQne : Q ≠ 0 := by
    intro h0
    rw [h0, Polynomial.map_zero] at hQ_map
    have h1 : Polynomial.C (den : ℚ) ≠ 0 := Polynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr hden_pos.ne')
    exact hPne ((mul_eq_zero.mp hQ_map.symm).resolve_left h1)
  have hQx : Polynomial.aeval x Q = 0 := by
    have h1 : Polynomial.aeval x (Q.map (Int.castRingHom ℚ)) = Polynomial.aeval x Q := by
      have : Int.castRingHom ℚ = algebraMap ℤ ℚ := rfl
      rw [this, Polynomial.aeval_map_algebraMap]
    rw [← h1, hQ_map, map_mul, hPx, mul_zero]
  let d := Q.natDegree
  have hd_pos : 0 < d := by
    by_contra h0
    have hd0 : Q.natDegree = 0 := by omega
    have hQc : Q = Polynomial.C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
    have hc0 : Q.coeff 0 ≠ 0 := by
      intro hc; apply hQne; rw [hQc, hc, map_zero]
    rw [hQc, Polynomial.aeval_C] at hQx
    exact hc0 (by simpa using hQx)
  let a : ℤ := Q.leadingCoeff
  have ha_ne : a ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQne
  let D : ℕ := a.natAbs
  have hD_pos : 0 < D := Int.natAbs_pos.mpr ha_ne
  -- Multiply Q(x) = 0 by a^(d-1) * sign(a)^d to make (D * x)^d monic!
  let sgn : ℤ := if 0 ≤ a then 1 else -1
  have hsgn_mul : sgn * a = (D : ℤ) := by
    dsimp only [sgn, D]
    split_ifs with h
    · simp [Int.natAbs_of_nonneg h]
    · have : a < 0 := by omega
      have hna : (a.natAbs : ℤ) = -a := Int.ofNat_natAbs_of_nonpos this.le
      omega
  have hsgn2 : sgn * sgn = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
  let c : Fin d → ℤ := fun r => -(sgn ^ d * a ^ (d - 1 - r.val) * sgn ^ r.val * Q.coeff r.val)
  refine ⟨d, D, c, hd_pos, hD_pos, ?_⟩
  have hsumQ : a * x ^ d + ∑ r : Fin d, (Q.coeff r.val : ℂ_[p]) * x ^ r.val = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ,
        ← Fin.sum_univ_eq_sum_range] at hQx
    simp only [eq_intCast] at hQx
    have hlead : (Q.coeff d : ℂ_[p]) = (a : ℂ_[p]) := rfl
    rw [add_comm] at hQx
    simpa [d, hlead] using hQx
  have hmul := congrArg (fun t : ℂ_[p] => ((sgn : ℂ_[p]) ^ d * (a : ℂ_[p]) ^ (d - 1)) * t) hsumQ
  rw [mul_zero, mul_add, Finset.mul_sum] at hmul
  have hlead_term : ((sgn : ℂ_[p]) ^ d * (a : ℂ_[p]) ^ (d - 1)) * ((a : ℂ_[p]) * x ^ d) =
      ((D : ℂ_[p]) * x) ^ d := by
    have hda : ((sgn : ℂ_[p]) * (a : ℂ_[p])) = (D : ℂ_[p]) := by exact_mod_cast hsgn_mul
    rw [← hda, mul_pow, mul_pow]
    have hd1 : d - 1 + 1 = d := Nat.sub_add_cancel hd_pos
    calc ((sgn : ℂ_[p]) ^ d * (a : ℂ_[p]) ^ (d - 1)) * ((a : ℂ_[p]) * x ^ d)
        = (sgn : ℂ_[p]) ^ d * ((a : ℂ_[p]) ^ (d - 1) * (a : ℂ_[p])) * x ^ d := by ring
      _ = (sgn : ℂ_[p]) ^ d * (a : ℂ_[p]) ^ d * x ^ d := by rw [← pow_succ, hd1]
  have hrest : ∀ r : Fin d,
      ((sgn : ℂ_[p]) ^ d * (a : ℂ_[p]) ^ (d - 1)) * ((Q.coeff r.val : ℂ_[p]) * x ^ r.val) =
      -((c r : ℂ_[p]) * ((D : ℂ_[p]) * x) ^ r.val) := by
    intro r
    have hda : ((sgn : ℂ_[p]) * (a : ℂ_[p])) = (D : ℂ_[p]) := by exact_mod_cast hsgn_mul
    have hsgn2c : (sgn : ℂ_[p]) * (sgn : ℂ_[p]) = 1 := by exact_mod_cast hsgn2
    have hsgn2r : (sgn : ℂ_[p]) ^ r.val * (sgn : ℂ_[p]) ^ r.val = 1 := by
      rw [← mul_pow, hsgn2c, one_pow]
    have hr1 : d - 1 - r.val + r.val = d - 1 := Nat.sub_add_cancel (Nat.le_sub_one_of_lt r.isLt)
    dsimp only [c]
    push_cast
    rw [← hda, mul_pow, mul_pow]
    calc (sgn : ℂ_[p]) ^ d * (a : ℂ_[p]) ^ (d - 1) * ((Q.coeff r.val : ℂ_[p]) * x ^ r.val)
        = (sgn : ℂ_[p]) ^ d * ((a : ℂ_[p]) ^ (d - 1 - r.val) * (a : ℂ_[p]) ^ r.val) *
            ((sgn : ℂ_[p]) ^ r.val * (sgn : ℂ_[p]) ^ r.val) *
            ((Q.coeff r.val : ℂ_[p]) * x ^ r.val) := by rw [← pow_add, hr1, hsgn2r, mul_one]
      _ = -(-((sgn : ℂ_[p]) ^ d * (a : ℂ_[p]) ^ (d - 1 - r.val) * (sgn : ℂ_[p]) ^ r.val *
            (Q.coeff r.val : ℂ_[p])) * ((sgn : ℂ_[p]) ^ r.val * (a : ℂ_[p]) ^ r.val * x ^ r.val)) := by ring
  rw [hlead_term, Finset.sum_congr rfl fun r _ => hrest r, Finset.sum_neg_distrib] at hmul
  exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hmul)

private lemma int_monic_scale {x : ℂ_[p]} {d D : ℕ} {c : Fin d → ℤ}
    (h : ((D : ℂ_[p]) * x) ^ d = ∑ r : Fin d, (c r : ℂ_[p]) * ((D : ℂ_[p]) * x) ^ (r : ℕ))
    (K : ℕ) :
    ∃ c' : Fin d → ℤ, (((K * D : ℕ) : ℂ_[p]) * x) ^ d =
      ∑ r : Fin d, (c' r : ℂ_[p]) * (((K * D : ℕ) : ℂ_[p]) * x) ^ (r : ℕ) := by
  refine ⟨fun r => (K : ℤ) ^ (d - r.val) * c r, ?_⟩
  have h1 : (((K * D : ℕ) : ℂ_[p]) * x) = (K : ℂ_[p]) * ((D : ℂ_[p]) * x) := by push_cast; ring
  rw [h1, mul_pow, h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  push_cast
  rw [mul_pow (K : ℂ_[p]) ((D : ℂ_[p]) * x)]
  have hrd : d - r.val + r.val = d := Nat.sub_add_cancel r.isLt.le
  calc (K : ℂ_[p]) ^ d * ((c r : ℂ_[p]) * ((D : ℂ_[p]) * x) ^ r.val)
      = ((K : ℂ_[p]) ^ (d - r.val) * (K : ℂ_[p]) ^ r.val) * ((c r : ℂ_[p]) * ((D : ℂ_[p]) * x) ^ r.val) := by
        rw [← pow_add, hrd]
    _ = (K : ℂ_[p]) ^ (d - r.val) * (c r : ℂ_[p]) * ((K : ℂ_[p]) ^ r.val * ((D : ℂ_[p]) * x) ^ r.val) := by ring

private lemma pow_in_span_bound {x : ℂ_[p]} {d : ℕ} (hd : 0 < d) {c : Fin d → ℤ}
    (hx : x ^ d = ∑ r : Fin d, (c r : ℂ_[p]) * x ^ (r : ℕ)) :
    let M : ℕ := 1 + ∑ r : Fin d, (c r).natAbs
    ∀ n : ℕ, ∃ v : Fin d → ℤ,
      x ^ n = ∑ r : Fin d, (v r : ℂ_[p]) * x ^ (r : ℕ) ∧ ∀ r, |v r| ≤ (M : ℤ) ^ n := by
  intro M n
  have hM1 : 1 ≤ M := Nat.le_add_right 1 _
  induction n with
  | zero =>
    refine ⟨fun r => if r.val = 0 then 1 else 0, ?_, fun r => ?_⟩
    · rw [Finset.sum_eq_single ⟨0, hd⟩]
      · simp
      · intro r _ hne
        have : r.val ≠ 0 := fun h => hne (Fin.ext h)
        simp [this]
      · simp
    · dsimp only; split_ifs <;> simp
  | succ n ih =>
    obtain ⟨v, hv_eq, hv_bd⟩ := ih
    let v' : Fin d → ℤ := fun r =>
      (if h : 0 < r.val then v ⟨r.val - 1, by omega⟩ else 0) + v ⟨d - 1, by omega⟩ * c r
    refine ⟨v', ?_, ?_⟩
    · rw [pow_succ, hv_eq, Finset.sum_mul]
      have hsplit : ∑ r : Fin d, (v r : ℂ_[p]) * x ^ r.val * x =
          (∑ r : Fin d, if h : 0 < r.val then (v ⟨r.val - 1, by omega⟩ : ℂ_[p]) * x ^ r.val else 0) +
          (v ⟨d - 1, by omega⟩ : ℂ_[p]) * x ^ d := by
        have hlast : ⟨d - 1, by omega⟩ ∈ (Finset.univ : Finset (Fin d)) := Finset.mem_univ _
        rw [← Finset.add_sum_erase _ _ hlast, add_comm]
        congr 1
        · symm
          have h0 : ⟨0, hd⟩ ∈ (Finset.univ : Finset (Fin d)) := Finset.mem_univ _
          rw [← Finset.add_sum_erase _ _ h0]
          simp only [lt_irrefl, dite_false, zero_add]
          refine Finset.sum_bij (fun r hr => ⟨r.val - 1, by
            have hne : r ≠ ⟨0, hd⟩ := (Finset.mem_erase.mp hr).1
            have : 0 < r.val := Nat.pos_of_ne_zero fun h => hne (Fin.ext h)
            omega⟩) ?_ ?_ ?_ ?_
          · intro r hr
            have hne : r ≠ ⟨0, hd⟩ := (Finset.mem_erase.mp hr).1
            have hpos : 0 < r.val := Nat.pos_of_ne_zero fun h => hne (Fin.ext h)
            exact Finset.mem_erase.mpr ⟨fun h => by
              have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩
          · intro r1 hr1 r2 hr2 heq
            have h1 : 0 < r1.val := Nat.pos_of_ne_zero fun h => (Finset.mem_erase.mp hr1).1 (Fin.ext h)
            have h2 : 0 < r2.val := Nat.pos_of_ne_zero fun h => (Finset.mem_erase.mp hr2).1 (Fin.ext h)
            have hv := congrArg Fin.val heq; dsimp at hv
            exact Fin.ext (by omega)
          · intro r hr
            have hne : r ≠ ⟨d - 1, by omega⟩ := (Finset.mem_erase.mp hr).1
            have hlt : r.val + 1 < d := by
              have : r.val ≠ d - 1 := fun h => hne (Fin.ext h)
              omega
            refine ⟨⟨r.val + 1, hlt⟩, Finset.mem_erase.mpr ⟨fun h => by
              have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩, ?_⟩
            exact Fin.ext (by simp)
          · intro r hr
            have hpos : 0 < r.val := Nat.pos_of_ne_zero fun h => (Finset.mem_erase.mp hr).1 (Fin.ext h)
            simp only [hpos, dite_true]
            rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hpos]
        · have : d - 1 + 1 = d := Nat.sub_add_cancel hd
          rw [mul_assoc, ← pow_succ, this]
      rw [hsplit, hx, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp only [v']
      split_ifs <;> push_cast <;> ring
    · intro r
      have hcr : |c r| ≤ (∑ t : Fin d, (c t).natAbs : ℕ) := by
        have h1 : (c r).natAbs ≤ ∑ t : Fin d, (c t).natAbs :=
          Finset.single_le_sum (f := fun t : Fin d => (c t).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
        have h2 : |c r| = ((c r).natAbs : ℤ) := Int.abs_eq_natAbs (c r)
        rw [h2]; exact_mod_cast h1
      have h1 : |if h : 0 < r.val then v ⟨r.val - 1, by omega⟩ else 0| ≤ (M : ℤ) ^ n := by
        split_ifs
        · exact hv_bd _
        · simp
      have h2 : |v ⟨d - 1, by omega⟩ * c r| ≤ (M : ℤ) ^ n * ((∑ t : Fin d, (c t).natAbs : ℕ) : ℤ) := by
        rw [abs_mul]
        exact mul_le_mul (hv_bd _) hcr (abs_nonneg _) (by positivity)
      calc |v' r| ≤ |if h : 0 < r.val then v ⟨r.val - 1, by omega⟩ else 0| +
              |v ⟨d - 1, by omega⟩ * c r| := abs_add_le _ _
        _ ≤ (M : ℤ) ^ n + (M : ℤ) ^ n * ((∑ t : Fin d, (c t).natAbs : ℕ) : ℤ) := add_le_add h1 h2
        _ = (M : ℤ) ^ n * (1 + ((∑ t : Fin d, (c t).natAbs : ℕ) : ℤ)) := by ring
        _ = (M : ℤ) ^ (n + 1) := by rw [pow_succ]; dsimp only [M]; push_cast; rfl

-- Coefficient l1-norm bound for Matrix.charpoly
private lemma poly_l1_mul_le (P Q : Polynomial ℤ) :
    (∑ k ∈ (P * Q).support, |(P * Q).coeff k|) ≤
      (∑ i ∈ P.support, |P.coeff i|) * (∑ j ∈ Q.support, |Q.coeff j|) := by
  have h1 : ∑ k ∈ (P * Q).support, |(P * Q).coeff k| ≤
      ∑ k ∈ (P * Q).support, ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k, |P.coeff ij.1 * Q.coeff ij.2| := by
    refine Finset.sum_le_sum fun k _ => ?_
    rw [Polynomial.coeff_mul]
    exact Finset.abs_sum_le_sum_abs _ _
  refine h1.trans ?_
  have h2 : ∑ k ∈ (P * Q).support, ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k, |P.coeff ij.1 * Q.coeff ij.2| ≤
      ∑ ij ∈ P.support ×ˢ Q.support, |P.coeff ij.1 * Q.coeff ij.2| := by
    have hsub : ∀ k ∈ (P * Q).support,
        ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k, |P.coeff ij.1 * Q.coeff ij.2| =
        ∑ ij ∈ (P.support ×ˢ Q.support).filter (fun ij => ij.1 + ij.2 = k), |P.coeff ij.1 * Q.coeff ij.2| := by
      intro k _
      symm
      refine Finset.sum_subset (fun ij hij => Finset.HasAntidiagonal.mem_antidiagonal.mpr (Finset.mem_filter.mp hij).2)
        fun ij hij hnot => ?_
      have hadd := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
      simp only [Finset.mem_filter, Finset.mem_product, Polynomial.mem_support_iff, hadd, and_true,
        not_and_or, not_ne_iff] at hnot
      rcases hnot with h | h <;> simp [h]
    rw [Finset.sum_congr rfl hsub, ← Finset.sum_biUnion]
    · exact Finset.sum_le_sum_of_subset_of_nonneg (by
        intro ij hij
        rcases Finset.mem_biUnion.mp hij with ⟨_, _, h⟩
        exact (Finset.mem_filter.mp h).1) (fun _ _ _ => abs_nonneg _)
    · intro k1 _ k2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro ij h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  refine h2.trans ?_
  simp_rw [abs_mul]
  rw [Finset.sum_product]
  dsimp only
  rw [← Finset.sum_mul_sum]

private lemma poly_l1_prod_le {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ) :
    (∑ k ∈ (∏ i ∈ s, f i).support, |(∏ i ∈ s, f i).coeff k|) ≤
      ∏ i ∈ s, (∑ k ∈ (f i).support, |(f i).coeff k|) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    have h1 : (1 : Polynomial ℤ).support = {0} := by
      ext k
      simp [Polynomial.mem_support_iff, Polynomial.coeff_one]
    rw [h1]
    simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (poly_l1_mul_le (f a) (∏ i ∈ s, f i)).trans
      (mul_le_mul_of_nonneg_left ih (Finset.sum_nonneg fun _ _ => abs_nonneg _))

private lemma charpoly_coeff_abs_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℤ) {H : ℤ} (_hH : 0 ≤ H) (hM : ∀ i j, |M i j| ≤ H) (k : ℕ) :
    |M.charpoly.coeff k| ≤ ((Fintype.card ι).factorial : ℤ) * (1 + H) ^ (Fintype.card ι) := by
  rw [Matrix.charpoly, Matrix.det_apply, Polynomial.finsetSum_coeff]
  calc |∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ • ∏ i : ι, M.charmatrix (σ i) i).coeff k|
      ≤ ∑ σ : Equiv.Perm ι, |(Equiv.Perm.sign σ • ∏ i : ι, M.charmatrix (σ i) i).coeff k| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm ι, (1 + H) ^ Fintype.card ι := by
        refine Finset.sum_le_sum fun σ _ => ?_
        have hsign : |(Equiv.Perm.sign σ • ∏ i : ι, M.charmatrix (σ i) i).coeff k| =
            |(∏ i : ι, M.charmatrix (σ i) i).coeff k| := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hsign]
        have hle_sum : |(∏ i : ι, M.charmatrix (σ i) i).coeff k| ≤
            ∑ j ∈ (∏ i : ι, M.charmatrix (σ i) i).support, |(∏ i : ι, M.charmatrix (σ i) i).coeff j| := by
          by_cases hk : k ∈ (∏ i : ι, M.charmatrix (σ i) i).support
          · exact Finset.single_le_sum (f := fun j => |(∏ i : ι, M.charmatrix (σ i) i).coeff j|)
              (fun _ _ => abs_nonneg _) hk
          · rw [Polynomial.notMem_support_iff.mp hk, abs_zero]
            exact Finset.sum_nonneg fun _ _ => abs_nonneg _
        refine hle_sum.trans ((poly_l1_prod_le Finset.univ _).trans ?_)
        calc ∏ i : ι, ∑ j ∈ (M.charmatrix (σ i) i).support, |(M.charmatrix (σ i) i).coeff j|
            ≤ ∏ _i : ι, (1 + H) := by
              refine Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) fun i _ => ?_
              by_cases heq : σ i = i
              · rw [heq, Matrix.charmatrix_apply_eq]
                have hsub : (Polynomial.X - Polynomial.C (M i i)).support ⊆ {0, 1} := by
                  intro j hj
                  by_contra hnot
                  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
                  have h0 : (Polynomial.X - Polynomial.C (M i i)).coeff j = 0 := by
                    rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C,
                        if_neg (Ne.symm hnot.2), if_neg hnot.1, sub_self]
                  exact Polynomial.mem_support_iff.mp hj h0
                refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)).trans ?_
                rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
                simp only [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
                norm_num
                linarith [hM i i]
              · rw [Matrix.charmatrix_apply_ne M (σ i) i heq]
                have hsub : (-Polynomial.C (M (σ i) i)).support ⊆ {0} := by
                  intro j hj
                  by_contra hnot
                  simp only [Finset.mem_singleton] at hnot
                  have h0 : (-Polynomial.C (M (σ i) i)).coeff j = 0 := by
                    rw [Polynomial.coeff_neg, Polynomial.coeff_C, if_neg hnot, neg_zero]
                  exact Polynomial.mem_support_iff.mp hj h0
                refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)).trans ?_
                simp only [Finset.sum_singleton, Polynomial.coeff_neg, Polynomial.coeff_C_zero, abs_neg]
                linarith [hM (σ i) i]
          _ = (1 + H) ^ Fintype.card ι := by simp
    _ = ((Fintype.card ι).factorial : ℤ) * (1 + H) ^ Fintype.card ι := by
        simp [Fintype.card_perm]

private lemma liouville_from_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : ι → ℂ_[p]) (s0 : ι) (hs0 : e s0 = 1)
    {ξ : ℂ_[p]} (hξ_ne : ξ ≠ 0) (hξ_norm : ‖ξ‖ ≤ 1)
    (M : Matrix ι ι ℤ) (hMul : ∀ s, ξ * e s = ∑ t, (M s t : ℂ_[p]) * e t)
    {H : ℤ} (hH : 0 ≤ H) (hM : ∀ s t, |M s t| ≤ H) :
    (((Fintype.card ι).factorial : ℝ) * (1 + (H : ℝ)) ^ Fintype.card ι)⁻¹ ≤ ‖ξ‖ := by
  let P : Polynomial ℤ := M.charpoly
  have hP_eval : Polynomial.aeval ξ P = 0 := by
    have hpow : ∀ k : ℕ, ∀ s : ι, ξ ^ k * e s = ∑ t : ι, ((M ^ k) s t : ℂ_[p]) * e t := by
      intro k
      induction k with
      | zero =>
        intro s
        simp [Matrix.one_apply]
      | succ k ih =>
        intro s
        calc ξ ^ (k + 1) * e s = ξ * (ξ ^ k * e s) := by rw [pow_succ']; ring
          _ = ξ * ∑ t, ((M ^ k) s t : ℂ_[p]) * e t := by rw [ih s]
          _ = ∑ t, ((M ^ k) s t : ℂ_[p]) * (ξ * e t) := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
          _ = ∑ t, ((M ^ k) s t : ℂ_[p]) * ∑ u, (M t u : ℂ_[p]) * e u := by simp_rw [hMul]
          _ = ∑ u, (∑ t, ((M ^ k) s t : ℂ_[p]) * (M t u : ℂ_[p])) * e u := by
              simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
              rw [Finset.sum_comm]
          _ = ∑ u, (((M ^ (k + 1)) s u : ℤ) : ℂ_[p]) * e u := by
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [pow_succ, Matrix.mul_apply, Int.cast_sum]
              congr 1; refine Finset.sum_congr rfl fun t _ => by push_cast; rfl
    have hch := Matrix.aeval_self_charpoly M
    have hsum_zero : ∑ t : ι, ((Polynomial.aeval M P) s0 t : ℂ_[p]) * e t = 0 := by
      rw [hch]; simp
    have hsum_eq : ∑ t : ι, ((Polynomial.aeval M P) s0 t : ℂ_[p]) * e t = Polynomial.aeval ξ P * e s0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Polynomial.aeval_def,
          Polynomial.eval₂_eq_sum_range, Finset.sum_mul]
      simp only [Matrix.sum_apply, Int.cast_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_assoc, hpow k s0, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_mul]
      simp only [Pi.algebraMap_apply, Algebra.algebraMap_self, eq_intCast]
      push_cast
      ring
    rw [hsum_eq, hs0, mul_one] at hsum_zero
    exact hsum_zero
  have hP_ne : P ≠ 0 := (Matrix.charpoly_monic M).ne_zero
  let k := P.natTrailingDegree
  have hck_ne : P.coeff k ≠ 0 := Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hP_ne
  have hsplit : Polynomial.aeval ξ P =
      ξ ^ k * ((P.coeff k : ℂ_[p]) + ξ * ∑ j ∈ Finset.Ico (k + 1) (P.natDegree + 1),
        (P.coeff j : ℂ_[p]) * ξ ^ (j - (k + 1))) := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
    simp only [eq_intCast]
    have hcut : ∑ j ∈ Finset.range (P.natDegree + 1), (P.coeff j : ℂ_[p]) * ξ ^ j =
        ∑ j ∈ Finset.Ico k (P.natDegree + 1), (P.coeff j : ℂ_[p]) * ξ ^ j := by
      symm
      apply Finset.sum_subset (fun j hj => Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)
      intro j hj hnot
      have hjlt : j < k := by
        have := Finset.mem_range.mp hj
        simp only [Finset.mem_Ico, not_and_or, not_le, not_lt] at hnot
        omega
      simp [Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hjlt]
    rw [hcut]
    have hk_le : k ≤ P.natDegree := Polynomial.natTrailingDegree_le_natDegree P
    rw [Finset.sum_eq_sum_Ico_succ_bot (Nat.lt_succ_of_le hk_le), mul_add, ← mul_assoc,
        Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hkj : k + 1 ≤ j := (Finset.mem_Ico.mp hj).1
      calc (P.coeff j : ℂ_[p]) * ξ ^ j = (P.coeff j : ℂ_[p]) * (ξ ^ (k + 1) * ξ ^ (j - (k + 1))) := by
            rw [← pow_add, Nat.add_sub_of_le hkj]
        _ = ξ ^ k * ξ * ((P.coeff j : ℂ_[p]) * ξ ^ (j - (k + 1))) := by rw [pow_succ]; ring
  rw [hsplit] at hP_eval
  have hinner : (P.coeff k : ℂ_[p]) =
      -(ξ * ∑ j ∈ Finset.Ico (k + 1) (P.natDegree + 1),
        (P.coeff j : ℂ_[p]) * ξ ^ (j - (k + 1))) := by
    have h0 := (mul_eq_zero.mp hP_eval).resolve_left (pow_ne_zero k hξ_ne)
    linear_combination h0
  have hck_le_ξ : ‖(P.coeff k : ℂ_[p])‖ ≤ ‖ξ‖ := by
    rw [hinner, norm_neg, norm_mul]
    have hsum1 : ‖∑ j ∈ Finset.Ico (k + 1) (P.natDegree + 1),
        (P.coeff j : ℂ_[p]) * ξ ^ (j - (k + 1))‖ ≤ 1 := by
      refine norm_sum_le_of_forall_le p _ _ zero_le_one fun j _ => ?_
      rw [norm_mul, norm_pow]
      exact mul_le_one₀ (norm_intCast_le_one p _) (by positivity) (pow_le_one₀ (norm_nonneg _) hξ_norm)
    calc ‖ξ‖ * ‖∑ j ∈ Finset.Ico (k + 1) (P.natDegree + 1),
            (P.coeff j : ℂ_[p]) * ξ ^ (j - (k + 1))‖
        ≤ ‖ξ‖ * 1 := mul_le_mul_of_nonneg_left hsum1 (norm_nonneg _)
      _ = ‖ξ‖ := mul_one _
  have hck_abs : |P.coeff k| ≤ ((Fintype.card ι).factorial : ℤ) * (1 + H) ^ Fintype.card ι :=
    charpoly_coeff_abs_le M hH hM k
  have hck_absR : ((|P.coeff k| : ℤ) : ℝ) ≤
      ((Fintype.card ι).factorial : ℝ) * (1 + (H : ℝ)) ^ Fintype.card ι := by
    exact_mod_cast hck_abs
  have hpos_ck : (0 : ℝ) < ((|P.coeff k| : ℤ) : ℝ) := by
    exact_mod_cast abs_pos.mpr hck_ne
  exact (inv_anti₀ hpos_ck hck_absR).trans ((inv_abs_le_norm_intCast p hck_ne).trans hck_le_ξ)

-- =========================================================================
-- Section 6: Elementary Integer Exponential Inequality & Main Theorem
-- =========================================================================

private lemma sq_le_two_pow (n : ℕ) (hn : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h4 : n < 4
    · have : n = 3 := by omega
      subst this
      norm_num
    · have hih := ih (by omega)
      have hlin : 2 * n + 1 ≤ n ^ 2 := by nlinarith
      calc (n + 1) ^ 2 = n ^ 2 + (2 * n + 1) := by ring
        _ ≤ n ^ 2 + n ^ 2 := Nat.add_le_add_left hlin _
        _ = 2 * n ^ 2 := by ring
        _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 hih
        _ = 2 ^ (n + 1) := by rw [pow_succ']

private lemma isAlgebraic_zpow_cp {x : ℂ_[p]} (hx : IsAlgebraic ℚ x) (k : ℤ) :
    IsAlgebraic ℚ (x ^ k) := by
  cases k with
  | ofNat n => simpa using hx.pow n
  | negSucc n =>
    rw [zpow_negSucc]
    exact (hx.pow (n + 1)).inv

private lemma exists_rat_log_rep {y : ℂ_[p]}
    (hy : y ∈ Submodule.span ℚ {x : ℂ_[p] | IsPadicLogValue p x}) :
    ∃ (m : ℕ) (w : ℂ_[p]), 0 < m ∧ IsAlgebraic ℚ w ∧ ‖w - 1‖ < 1 ∧
      (m : ℂ_[p]) * y = principalUnitLog p w := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
  · intro x hx
    rcases hx with ⟨x0, m, a, hx0_ne, hx0_alg, hm_pos, hu_lt, rfl⟩
    let w : ℂ_[p] := x0 ^ m / (p : ℂ_[p]) ^ a
    have hw_alg : IsAlgebraic ℚ w := by
      have hp_alg : IsAlgebraic ℚ (p : ℂ_[p]) := by
        simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℂ_[p]) (p : ℚ)
      rw [show w = x0 ^ m * ((p : ℂ_[p]) ^ a)⁻¹ from div_eq_mul_inv _ _]
      exact (hx0_alg.pow m).mul (isAlgebraic_zpow_cp p hp_alg a).inv
    refine ⟨m, w, hm_pos, hw_alg, hu_lt, ?_⟩
    have hm_ne : (m : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    exact mul_div_cancel₀ _ hm_ne
  · exact ⟨1, 1, zero_lt_one, isAlgebraic_one, by simp, by simp [principalUnitLog_one]⟩
  · rintro y₁ y₂ _ _ ⟨m₁, w₁, hm₁, hw₁_alg, hw₁_lt, heq₁⟩ ⟨m₂, w₂, hm₂, hw₂_alg, hw₂_lt, heq₂⟩
    refine ⟨m₁ * m₂, w₁ ^ m₂ * w₂ ^ m₁, Nat.mul_pos hm₁ hm₂,
      (hw₁_alg.pow m₂).mul (hw₂_alg.pow m₁),
      sub_one_mul_lt_one p (sub_one_pow_lt_one p hw₁_lt m₂) (sub_one_pow_lt_one p hw₂_lt m₁), ?_⟩
    rw [principalUnitLog_mul p (sub_one_pow_lt_one p hw₁_lt m₂) (sub_one_pow_lt_one p hw₂_lt m₁),
        principalUnitLog_pow p hw₁_lt m₂, principalUnitLog_pow p hw₂_lt m₁, ← heq₁, ← heq₂]
    push_cast
    ring
  · rintro q y _ ⟨m, w, hm, hw_alg, hw_lt, heq⟩
    refine ⟨m * q.den, w ^ q.num, Nat.mul_pos hm q.pos, isAlgebraic_zpow_cp p hw_alg q.num,
      sub_one_zpow_lt_one p hw_lt q.num, ?_⟩
    rw [principalUnitLog_zpow p hw_lt q.num, ← heq]
    have hq_eq : (q : ℂ_[p]) = (q.num : ℂ_[p]) / (q.den : ℂ_[p]) := by
      have := Rat.num_div_den q
      exact_mod_cast this.symm
    have hden_ne : (q.den : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
    rw [Algebra.smul_def]
    change ((m * q.den : ℕ) : ℂ_[p]) * ((q : ℂ_[p]) * y) = (q.num : ℂ_[p]) * ((m : ℂ_[p]) * y)
    rw [hq_eq, Nat.cast_mul]
    field_simp [hden_ne]

private lemma term_span_lemma {S : Type*} [Fintype S] (gen : S → ℂ_[p]) (γ α β : ℂ_[p])
    (D M_base : ℕ) (hD_pos : 0 < D) (hMb1 : 1 ≤ M_base)
    (hmon_span : ∀ a b k : ℕ, ∃ v : S → ℤ,
      ((D : ℂ_[p]) * γ) ^ a * ((D : ℂ_[p]) * α) ^ b * ((D : ℂ_[p]) * β) ^ k =
        ∑ s : S, (v s : ℂ_[p]) * gen s ∧
      ∀ s : S, |v s| ≤ (M_base : ℤ) ^ (a + b + k))
    (L₁ L₂ B_grid i j m n : ℕ) (hi : i ≤ L₁) (hj : j ≤ L₂) (hm : m ≤ B_grid) (hn : n ≤ B_grid) :
    ∃ v : S → ℤ,
      (D : ℂ_[p]) ^ (L₁ + 2 * L₂ * B_grid) * (((m : ℂ_[p]) + (n : ℂ_[p]) * β) ^ i * γ ^ (j * m) * α ^ (j * n)) =
        ∑ t : S, (v t : ℂ_[p]) * gen t ∧
      ∀ t : S, |v t| ≤ (((2 * D * M_base) * (B_grid + 1)) ^ L₁ * (2 * D * M_base) ^ (2 * L₂ * B_grid) : ℕ) := by
  let x₁ : ℂ_[p] := (D : ℂ_[p]) * γ
  let x₂ : ℂ_[p] := (D : ℂ_[p]) * α
  let x₃ : ℂ_[p] := (D : ℂ_[p]) * β
  have hjm_le : j * m + j * n ≤ 2 * L₂ * B_grid := by
    have h1 : j * m ≤ L₂ * B_grid := Nat.mul_le_mul hj hm
    have h2 : j * n ≤ L₂ * B_grid := Nat.mul_le_mul hj hn
    linarith
  have hpow_alg : (D : ℂ_[p]) ^ (L₁ + 2 * L₂ * B_grid) *
      (((m : ℂ_[p]) + (n : ℂ_[p]) * β) ^ i * γ ^ (j * m) * α ^ (j * n)) =
      ∑ k ∈ Finset.range (i + 1),
        ((D ^ (L₁ - i + (2 * L₂ * B_grid - (j * m + j * n))) * i.choose k * (D * m) ^ (i - k) * n ^ k : ℕ) : ℂ_[p]) *
          (x₁ ^ (j * m) * x₂ ^ (j * n) * x₃ ^ k) := by
    have hDsplit : (D : ℂ_[p]) ^ (L₁ + 2 * L₂ * B_grid) =
        (D : ℂ_[p]) ^ (L₁ - i + (2 * L₂ * B_grid - (j * m + j * n))) *
        (D : ℂ_[p]) ^ i * (D : ℂ_[p]) ^ (j * m) * (D : ℂ_[p]) ^ (j * n) := by
      rw [← pow_add, ← pow_add, ← pow_add]
      congr 1; omega
    have hDx3 : (D : ℂ_[p]) * ((m : ℂ_[p]) + (n : ℂ_[p]) * β) = ((D * m : ℕ) : ℂ_[p]) + (n : ℂ_[p]) * x₃ := by
      dsimp only [x₃]; push_cast; ring
    rw [hDsplit]
    have hregroup :
        (D : ℂ_[p]) ^ (L₁ - i + (2 * L₂ * B_grid - (j * m + j * n))) *
        (D : ℂ_[p]) ^ i * (D : ℂ_[p]) ^ (j * m) * (D : ℂ_[p]) ^ (j * n) *
        (((m : ℂ_[p]) + (n : ℂ_[p]) * β) ^ i * γ ^ (j * m) * α ^ (j * n)) =
        (D : ℂ_[p]) ^ (L₁ - i + (2 * L₂ * B_grid - (j * m + j * n))) *
        (((D : ℂ_[p]) * ((m : ℂ_[p]) + (n : ℂ_[p]) * β)) ^ i *
          (x₁ ^ (j * m) * x₂ ^ (j * n))) := by
      dsimp only [x₁, x₂]; rw [mul_pow, mul_pow, mul_pow]; ring
    rw [hregroup, hDx3, add_comm ((D * m : ℕ) : ℂ_[p]), add_pow, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow]
    push_cast; ring
  choose W hW_eq hW_bd using fun k : ℕ => hmon_span (j * m) (j * n) k
  let coeffN (k : ℕ) : ℕ :=
    D ^ (L₁ - i + (2 * L₂ * B_grid - (j * m + j * n))) * i.choose k * (D * m) ^ (i - k) * n ^ k
  refine ⟨fun t => ∑ k ∈ Finset.range (i + 1), (coeffN k : ℤ) * W k t, ?_, fun t => ?_⟩
  · rw [hpow_alg]
    simp_rw [show ∀ k, x₁ ^ (j * m) * x₂ ^ (j * n) * x₃ ^ k = ∑ t : S, (W k t : ℂ_[p]) * gen t from hW_eq,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by dsimp only [coeffN]; push_cast; ring
  · calc |∑ k ∈ Finset.range (i + 1), (coeffN k : ℤ) * W k t|
        ≤ ∑ k ∈ Finset.range (i + 1), |(coeffN k : ℤ) * W k t| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range (i + 1),
            ((i.choose k : ℕ) : ℤ) * (((D * M_base * (B_grid + 1)) ^ L₁ * (D * M_base) ^ (2 * L₂ * B_grid) : ℕ) : ℤ) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hki : k ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
          have hle_nat : coeffN k * M_base ^ (j * m + j * n + k) ≤
              i.choose k * ((D * M_base * (B_grid + 1)) ^ L₁ * (D * M_base) ^ (2 * L₂ * B_grid)) := by
            have h1 : D ^ (L₁ - i + (2 * L₂ * B_grid - (j * m + j * n))) * (D * m) ^ (i - k) * n ^ k ≤
                D ^ (L₁ + 2 * L₂ * B_grid) * (B_grid + 1) ^ L₁ := by
              have hmB : m ≤ B_grid + 1 := by omega
              have hnB : n ≤ B_grid + 1 := by omega
              calc D ^ (L₁ - i + (2 * L₂ * B_grid - (j * m + j * n))) * (D * m) ^ (i - k) * n ^ k
                  = (D ^ (L₁ - i + (2 * L₂ * B_grid - (j * m + j * n))) * D ^ (i - k)) * (m ^ (i - k) * n ^ k) := by
                    rw [mul_pow]; ring
                _ ≤ D ^ (L₁ + 2 * L₂ * B_grid) * ((B_grid + 1) ^ (i - k) * (B_grid + 1) ^ k) := by
                    refine Nat.mul_le_mul ?_ (Nat.mul_le_mul (Nat.pow_le_pow_left hmB _) (Nat.pow_le_pow_left hnB _))
                    rw [← pow_add]
                    exact Nat.pow_le_pow_right hD_pos (by omega)
                _ = D ^ (L₁ + 2 * L₂ * B_grid) * (B_grid + 1) ^ i := by
                    rw [← pow_add, Nat.sub_add_cancel hki]
                _ ≤ D ^ (L₁ + 2 * L₂ * B_grid) * (B_grid + 1) ^ L₁ :=
                    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) hi)
            have h2 : M_base ^ (j * m + j * n + k) ≤ M_base ^ (L₁ + 2 * L₂ * B_grid) :=
              Nat.pow_le_pow_right hMb1 (by omega)
            calc coeffN k * M_base ^ (j * m + j * n + k)
                = i.choose k * ((D ^ (L₁ - i + (2 * L₂ * B_grid - (j * m + j * n))) * (D * m) ^ (i - k) * n ^ k) *
                    M_base ^ (j * m + j * n + k)) := by dsimp only [coeffN]; ring
              _ ≤ i.choose k * ((D ^ (L₁ + 2 * L₂ * B_grid) * (B_grid + 1) ^ L₁) *
                    M_base ^ (L₁ + 2 * L₂ * B_grid)) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
              _ = i.choose k * ((D * M_base * (B_grid + 1)) ^ L₁ * (D * M_base) ^ (2 * L₂ * B_grid)) := by
                  rw [pow_add, pow_add, mul_pow, mul_pow, mul_pow]; ring
          calc (coeffN k : ℤ) * |W k t|
              ≤ (coeffN k : ℤ) * (M_base : ℤ) ^ (j * m + j * n + k) :=
                mul_le_mul_of_nonneg_left (hW_bd k t) (Int.natCast_nonneg _)
            _ ≤ ((i.choose k : ℕ) : ℤ) *
                  (((D * M_base * (B_grid + 1)) ^ L₁ * (D * M_base) ^ (2 * L₂ * B_grid) : ℕ) : ℤ) := by
                exact_mod_cast hle_nat
      _ = ((2 ^ i * ((D * M_base * (B_grid + 1)) ^ L₁ * (D * M_base) ^ (2 * L₂ * B_grid)) : ℕ) : ℤ) := by
          rw [← Finset.sum_mul]
          have hsum_ch : ∑ k ∈ Finset.range (i + 1), ((i.choose k : ℕ) : ℤ) = ((2 ^ i : ℕ) : ℤ) := by
            exact_mod_cast Nat.sum_range_choose i
          rw [hsum_ch]; push_cast; ring
      _ ≤ ((((2 * D * M_base) * (B_grid + 1)) ^ L₁ * (2 * D * M_base) ^ (2 * L₂ * B_grid) : ℕ) : ℤ) := by
          have hnat : 2 ^ i * ((D * M_base * (B_grid + 1)) ^ L₁ * (D * M_base) ^ (2 * L₂ * B_grid)) ≤
              ((2 * D * M_base) * (B_grid + 1)) ^ L₁ * (2 * D * M_base) ^ (2 * L₂ * B_grid) := by
            have h2i : 2 ^ i ≤ 2 ^ L₁ := Nat.pow_le_pow_right (by norm_num) hi
            have h1 : 2 ^ L₁ * (D * M_base * (B_grid + 1)) ^ L₁ = ((2 * D * M_base) * (B_grid + 1)) ^ L₁ := by
              rw [← mul_pow]; congr 1; ring
            have h2 : (D * M_base) ^ (2 * L₂ * B_grid) ≤ (2 * D * M_base) ^ (2 * L₂ * B_grid) :=
              Nat.pow_le_pow_left (by nlinarith) _
            calc 2 ^ i * ((D * M_base * (B_grid + 1)) ^ L₁ * (D * M_base) ^ (2 * L₂ * B_grid))
                ≤ 2 ^ L₁ * ((D * M_base * (B_grid + 1)) ^ L₁ * (2 * D * M_base) ^ (2 * L₂ * B_grid)) :=
                  Nat.mul_le_mul h2i (Nat.mul_le_mul_left _ h2)
              _ = (2 ^ L₁ * (D * M_base * (B_grid + 1)) ^ L₁) * (2 * D * M_base) ^ (2 * L₂ * B_grid) := by ring
              _ = ((2 * D * M_base) * (B_grid + 1)) ^ L₁ * (2 * D * M_base) ^ (2 * L₂ * B_grid) := by rw [h1]
          exact_mod_cast hnat

private lemma schneider_arith_lt (p Rlat K_r C_step C_lat s M₀ : ℕ)
    (_hp2 : 2 ≤ p) (hRlat : 0 < Rlat) (hCstep : 2 ≤ C_step) (hClat : 1 ≤ C_lat)
    (hs16 : 16 ≤ s)
    (hs_big : 64 * ((K_r + 1 + 3 * Rlat) * (2 * Rlat)) ^ 2 * (4 * Rlat) *
      (48 * C_lat * Rlat * C_step + p + Rlat.factorial) ≤ s)
    (hM0_ge : s ^ 3 ≤ M₀) :
    let L₁ := 2 * Rlat * s ^ 4
    let L₂ := s ^ 2
    let M := s ^ 3
    let N_unk := (L₁ + 1) * (L₂ + 1)
    let H_mat := (C_step * (M + 1)) ^ L₁ * C_step ^ (2 * L₂ * M)
    let H_term0 := (C_step * (M₀ + 1)) ^ L₁ * C_step ^ (2 * L₂ * M₀)
    let H_ξ := N_unk * (4 * N_unk * H_mat) * H_term0
    p ^ (K_r * L₁) * (Rlat.factorial * (1 + C_lat * H_ξ) ^ Rlat) < 2 ^ (M₀ ^ 2) := by
  intro L₁ L₂ M N_unk H_mat H_term0 H_ξ
  let C_all : ℕ := 48 * C_lat * Rlat * C_step
  let C_big : ℕ := C_all + p + Rlat.factorial
  let A₁ : ℕ := (K_r + 1 + 3 * Rlat) * (2 * Rlat)
  let B₁ : ℕ := 4 * Rlat
  have hs_pos : 0 < s := by omega
  have hA1_pos : 1 ≤ A₁ := Nat.mul_pos (by omega) (by omega)
  have hB1_pos : 1 ≤ B₁ := by dsimp only [B₁]; omega
  have hCall_pos : 48 ≤ C_all := by
    calc 48 = 48 * 1 * 1 * 1 := by norm_num
      _ ≤ 48 * C_lat * Rlat * C_step :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 48 hClat) hRlat) (by omega)
  have hCbig_pos : 48 ≤ C_big := by dsimp only [C_big]; omega
  have hs_ge_big : 64 * A₁ ^ 2 * B₁ * C_big ≤ s := hs_big
  have hs4_ge2 : 2 ≤ s ^ 4 := by
    calc 2 ≤ s := by omega
      _ = s ^ 1 := (pow_one s).symm
      _ ≤ s ^ 4 := Nat.pow_le_pow_right hs_pos (by norm_num)
  have hL1_ge4 : 4 ≤ L₁ := by
    calc 4 = 2 * 1 * 2 := by norm_num
      _ ≤ 2 * Rlat * s ^ 4 := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hRlat) hs4_ge2
  have hHmat_le : H_mat ≤ H_term0 := by
    dsimp only [H_mat, H_term0, M]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) _)
      (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ hM0_ge))
  have hHmat_pos : 1 ≤ H_mat :=
    Nat.mul_pos (pow_pos (Nat.mul_pos (by omega) (Nat.succ_pos _)) _) (pow_pos (by omega) _)
  have hHterm0_pos : 1 ≤ H_term0 :=
    Nat.mul_pos (pow_pos (Nat.mul_pos (by omega) (Nat.succ_pos _)) _) (pow_pos (by omega) _)
  have hN_pos : 1 ≤ N_unk := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hHξ_pos : 1 ≤ H_ξ :=
    Nat.mul_pos (Nat.mul_pos hN_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) hN_pos) hHmat_pos)) hHterm0_pos
  have hN_le : N_unk ≤ 6 * Rlat * (M₀ + 1) ^ 2 := by
    have hL1 : L₁ + 1 ≤ 3 * Rlat * s ^ 4 := by
      have h1 : 1 ≤ Rlat * s ^ 4 := Nat.mul_pos hRlat (pow_pos hs_pos 4)
      dsimp only [L₁]
      calc 2 * Rlat * s ^ 4 + 1 ≤ 2 * (Rlat * s ^ 4) + Rlat * s ^ 4 := by linarith
        _ = 3 * Rlat * s ^ 4 := by ring
    have hL2 : L₂ + 1 ≤ 2 * s ^ 2 := by
      have h1 : 1 ≤ s ^ 2 := pow_pos hs_pos 2
      dsimp only [L₂]; omega
    have hs6 : s ^ 6 ≤ (M₀ + 1) ^ 2 := by
      have h1 : s ^ 3 ≤ M₀ + 1 := by omega
      calc s ^ 6 = (s ^ 3) ^ 2 := by ring
        _ ≤ (M₀ + 1) ^ 2 := Nat.pow_le_pow_left h1 2
    calc N_unk = (L₁ + 1) * (L₂ + 1) := rfl
      _ ≤ (3 * Rlat * s ^ 4) * (2 * s ^ 2) := Nat.mul_le_mul hL1 hL2
      _ = 6 * Rlat * s ^ 6 := by ring
      _ ≤ 6 * Rlat * (M₀ + 1) ^ 2 := Nat.mul_le_mul_left _ hs6
  have hpref_le : 8 * C_lat * N_unk ^ 2 ≤ (C_all * (M₀ + 1)) ^ L₁ := by
    have h1 : 8 * C_lat * N_unk ^ 2 ≤ (C_all * (M₀ + 1)) ^ 4 := by
      have hN2 : N_unk ^ 2 ≤ (6 * Rlat) ^ 2 * (M₀ + 1) ^ 4 := by
        calc N_unk ^ 2 ≤ (6 * Rlat * (M₀ + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left hN_le 2
          _ = (6 * Rlat) ^ 2 * (M₀ + 1) ^ 4 := by ring
      have hcoef : 8 * C_lat * (6 * Rlat) ^ 2 ≤ C_all ^ 4 := by
        have h48 : 8 * C_lat * (6 * Rlat) ^ 2 ≤ (48 * C_lat * Rlat) ^ 2 := by
          calc 8 * C_lat * (6 * Rlat) ^ 2 = (288 * C_lat) * Rlat ^ 2 := by ring
            _ ≤ (2304 * (C_lat * C_lat)) * Rlat ^ 2 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul (by norm_num) (Nat.le_mul_of_pos_right C_lat hClat))
            _ = (48 * C_lat * Rlat) ^ 2 := by ring
        have h24 : (48 * C_lat * Rlat) ^ 2 ≤ C_all ^ 2 :=
          Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ (by omega : 0 < C_step)) 2
        have hsq : C_all ^ 2 ≤ C_all ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
        exact le_trans h48 (le_trans h24 hsq)
      calc 8 * C_lat * N_unk ^ 2 ≤ 8 * C_lat * ((6 * Rlat) ^ 2 * (M₀ + 1) ^ 4) :=
            Nat.mul_le_mul_left _ hN2
        _ = (8 * C_lat * (6 * Rlat) ^ 2) * (M₀ + 1) ^ 4 := by ring
        _ ≤ C_all ^ 4 * (M₀ + 1) ^ 4 := Nat.mul_le_mul_right _ hcoef
        _ = (C_all * (M₀ + 1)) ^ 4 := by rw [← mul_pow]
    exact h1.trans (Nat.pow_le_pow_right (Nat.mul_pos (by omega) (Nat.succ_pos _)) hL1_ge4)
  have hbase_bd : 1 + C_lat * H_ξ ≤ (C_all * (M₀ + 1)) ^ (3 * L₁) * C_all ^ (4 * L₂ * M₀) := by
    have h1 : 1 + C_lat * H_ξ ≤ 2 * (C_lat * H_ξ) := by
      have : 1 ≤ C_lat * H_ξ := Nat.mul_pos hClat hHξ_pos
      omega
    have h2 : 2 * (C_lat * H_ξ) ≤ 8 * C_lat * N_unk ^ 2 * H_term0 ^ 2 := by
      dsimp only [H_ξ]
      have hhm : H_mat * H_term0 ≤ H_term0 ^ 2 := by
        rw [sq]; exact Nat.mul_le_mul_right _ hHmat_le
      calc 2 * (C_lat * (N_unk * (4 * N_unk * H_mat) * H_term0))
          = (8 * C_lat * N_unk ^ 2) * (H_mat * H_term0) := by ring
        _ ≤ (8 * C_lat * N_unk ^ 2) * H_term0 ^ 2 := Nat.mul_le_mul_left _ hhm
    have hCstep_le : C_step ≤ C_all := by
      calc C_step = 1 * C_step := (one_mul _).symm
        _ ≤ (48 * C_lat * Rlat) * C_step :=
          Nat.mul_le_mul_right _ (Nat.mul_pos (Nat.mul_pos (by norm_num) hClat) hRlat)
    have hHt2 : H_term0 ^ 2 ≤ (C_all * (M₀ + 1)) ^ (2 * L₁) * C_all ^ (4 * L₂ * M₀) := by
      dsimp only [H_term0]
      rw [mul_pow, ← pow_mul, ← pow_mul]
      have he1 : L₁ * 2 = 2 * L₁ := by ring
      have he2 : 2 * L₂ * M₀ * 2 = 4 * L₂ * M₀ := by ring
      rw [he1, he2]
      exact Nat.mul_le_mul
        (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hCstep_le) _)
        (Nat.pow_le_pow_left hCstep_le _)
    calc 1 + C_lat * H_ξ ≤ 8 * C_lat * N_unk ^ 2 * H_term0 ^ 2 := h1.trans h2
      _ ≤ (C_all * (M₀ + 1)) ^ L₁ * ((C_all * (M₀ + 1)) ^ (2 * L₁) * C_all ^ (4 * L₂ * M₀)) :=
          Nat.mul_le_mul hpref_le hHt2
      _ = (C_all * (M₀ + 1)) ^ (L₁ + 2 * L₁) * C_all ^ (4 * L₂ * M₀) := by rw [← mul_assoc, ← pow_add]
      _ = (C_all * (M₀ + 1)) ^ (3 * L₁) * C_all ^ (4 * L₂ * M₀) := by congr 2; ring
  have hRHS_bd : p ^ (K_r * L₁) * (Rlat.factorial * (1 + C_lat * H_ξ) ^ Rlat) ≤
      (C_big * (M₀ + 1)) ^ (A₁ * s ^ 4) * C_big ^ (B₁ * s ^ 2 * M₀) := by
    have hp_le : p ^ (K_r * L₁) ≤ (C_big * (M₀ + 1)) ^ (K_r * L₁) :=
      Nat.pow_le_pow_left (le_trans (by dsimp only [C_big]; omega) (Nat.le_mul_of_pos_right C_big (Nat.succ_pos _))) _
    have hfac_le : Rlat.factorial ≤ (C_big * (M₀ + 1)) ^ L₁ := by
      have h1 : Rlat.factorial ≤ C_big * (M₀ + 1) :=
        le_trans (by dsimp only [C_big]; omega) (Nat.le_mul_of_pos_right C_big (Nat.succ_pos _))
      exact h1.trans (Nat.le_self_pow (by omega : L₁ ≠ 0) _)
    have hpow_le : (1 + C_lat * H_ξ) ^ Rlat ≤
        (C_big * (M₀ + 1)) ^ (3 * Rlat * L₁) * C_big ^ (B₁ * s ^ 2 * M₀) := by
      calc (1 + C_lat * H_ξ) ^ Rlat
          ≤ ((C_all * (M₀ + 1)) ^ (3 * L₁) * C_all ^ (4 * L₂ * M₀)) ^ Rlat :=
            Nat.pow_le_pow_left hbase_bd Rlat
        _ = (C_all * (M₀ + 1)) ^ (3 * Rlat * L₁) * C_all ^ (4 * Rlat * L₂ * M₀) := by
            rw [mul_pow, ← pow_mul, ← pow_mul]
            congr 1
            · congr 1; ring
            · congr 1; ring
        _ ≤ (C_big * (M₀ + 1)) ^ (3 * Rlat * L₁) * C_big ^ (B₁ * s ^ 2 * M₀) := by
            have hle_cb : C_all ≤ C_big := by dsimp only [C_big]; omega
            have heq : 4 * Rlat * L₂ * M₀ = B₁ * s ^ 2 * M₀ := rfl
            rw [heq]
            exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hle_cb) _)
              (Nat.pow_le_pow_left hle_cb _)
    calc p ^ (K_r * L₁) * (Rlat.factorial * (1 + C_lat * H_ξ) ^ Rlat)
        ≤ (C_big * (M₀ + 1)) ^ (K_r * L₁) * ((C_big * (M₀ + 1)) ^ L₁ *
            ((C_big * (M₀ + 1)) ^ (3 * Rlat * L₁) * C_big ^ (B₁ * s ^ 2 * M₀))) :=
          Nat.mul_le_mul hp_le (Nat.mul_le_mul hfac_le hpow_le)
      _ = (C_big * (M₀ + 1)) ^ (K_r * L₁ + L₁ + 3 * Rlat * L₁) * C_big ^ (B₁ * s ^ 2 * M₀) := by
          rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]
      _ = (C_big * (M₀ + 1)) ^ (A₁ * s ^ 4) * C_big ^ (B₁ * s ^ 2 * M₀) := by
          congr 2; dsimp only [A₁, L₁]; ring
  have hfac1 : (C_big * (M₀ + 1)) ^ (A₁ * s ^ 4) < 2 ^ (M₀ ^ 2 / 2) := by
    let q : ℕ := M₀ ^ 2 / (2 * A₁ * s ^ 4)
    have hden_pos : 0 < 2 * A₁ * s ^ 4 := Nat.mul_pos (Nat.mul_pos (by norm_num) hA1_pos) (pow_pos hs_pos 4)
    have hq_mul : q * (A₁ * s ^ 4) ≤ M₀ ^ 2 / 2 := by
      have h1 : 2 * (q * (A₁ * s ^ 4)) ≤ M₀ ^ 2 := by
        calc 2 * (q * (A₁ * s ^ 4)) = q * (2 * A₁ * s ^ 4) := by ring
          _ ≤ M₀ ^ 2 := Nat.div_mul_le_self (M₀ ^ 2) (2 * A₁ * s ^ 4)
      omega
    have hq_ge4 : 4 ≤ q := by
      rw [Nat.le_div_iff_mul_le hden_pos]
      have hs6 : s ^ 6 ≤ M₀ ^ 2 := by
        calc s ^ 6 = (s ^ 3) ^ 2 := by ring
          _ ≤ M₀ ^ 2 := Nat.pow_le_pow_left hM0_ge 2
      have h8A : 8 * A₁ ≤ s ^ 2 := by
        have h1 : 8 * A₁ ≤ s := by
          calc 8 * A₁ = (8 * A₁) * 1 * 1 := by ring
            _ ≤ (64 * (A₁ * A₁)) * B₁ * C_big :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) (Nat.le_mul_of_pos_right A₁ hA1_pos)) hB1_pos) (by omega)
            _ = 64 * A₁ ^ 2 * B₁ * C_big := by ring
            _ ≤ s := hs_ge_big
        have h2 : s ≤ s ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right s hs_pos
        omega
      calc 4 * (2 * A₁ * s ^ 4) = (8 * A₁) * s ^ 4 := by ring
        _ ≤ s ^ 2 * s ^ 4 := Nat.mul_le_mul_right _ h8A
        _ = s ^ 6 := by ring
        _ ≤ M₀ ^ 2 := hs6
    have hM0_lt_q : M₀ ^ 2 < 4 * A₁ * s ^ 4 * q := by
      have h1 : M₀ ^ 2 < (q + 1) * (2 * A₁ * s ^ 4) := by
        have := Nat.lt_mul_div_succ (M₀ ^ 2) hden_pos
        simpa [q, mul_comm] using this
      have hq2 : q + 1 ≤ 2 * q := by omega
      calc M₀ ^ 2 < (q + 1) * (2 * A₁ * s ^ 4) := h1
        _ ≤ (2 * q) * (2 * A₁ * s ^ 4) := Nat.mul_le_mul_right _ hq2
        _ = 4 * A₁ * s ^ 4 * q := by ring
    have hbase_lt_q2 : C_big * (M₀ + 1) < q ^ 2 := by
      have hM4_lt : M₀ ^ 4 < (16 * A₁ ^ 2 * s ^ 8) * q ^ 2 := by
        calc M₀ ^ 4 = (M₀ ^ 2) ^ 2 := by ring
          _ < (4 * A₁ * s ^ 4 * q) ^ 2 := Nat.pow_lt_pow_left hM0_lt_q (by norm_num)
          _ = (16 * A₁ ^ 2 * s ^ 8) * q ^ 2 := by ring
      have hM4_ge : (16 * A₁ ^ 2 * s ^ 8) * (C_big * (M₀ + 1)) < M₀ ^ 4 := by
        have hM0_pos : 0 < M₀ := lt_of_lt_of_le (pow_pos hs_pos 3) hM0_ge
        have hM1 : M₀ + 1 ≤ 2 * M₀ := by omega
        have h32 : 32 * A₁ ^ 2 * C_big < s := by
          have hpos_ac : 0 < A₁ ^ 2 * C_big := Nat.mul_pos (pow_pos hA1_pos 2) (by omega)
          calc 32 * A₁ ^ 2 * C_big = 32 * (A₁ ^ 2 * C_big) := by ring
            _ < 64 * (A₁ ^ 2 * C_big) := by omega
            _ = (64 * A₁ ^ 2 * C_big) * 1 := by ring
            _ ≤ (64 * A₁ ^ 2 * C_big) * B₁ := Nat.mul_le_mul_left _ hB1_pos
            _ = 64 * A₁ ^ 2 * B₁ * C_big := by ring
            _ ≤ s := hs_ge_big
        have hs9 : s ^ 9 ≤ M₀ ^ 3 := by
          calc s ^ 9 = (s ^ 3) ^ 3 := by ring
            _ ≤ M₀ ^ 3 := Nat.pow_le_pow_left hM0_ge 3
        have hpos_s8M : 0 < s ^ 8 * M₀ := Nat.mul_pos (pow_pos hs_pos 8) hM0_pos
        calc (16 * A₁ ^ 2 * s ^ 8) * (C_big * (M₀ + 1))
            ≤ (16 * A₁ ^ 2 * s ^ 8) * (C_big * (2 * M₀)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hM1)
          _ = (32 * A₁ ^ 2 * C_big) * (s ^ 8 * M₀) := by ring
          _ < s * (s ^ 8 * M₀) := Nat.mul_lt_mul_of_pos_right h32 hpos_s8M
          _ = s ^ 9 * M₀ := by ring
          _ ≤ M₀ ^ 3 * M₀ := Nat.mul_le_mul_right _ hs9
          _ = M₀ ^ 4 := by ring
      exact Nat.lt_of_mul_lt_mul_left (lt_trans hM4_ge hM4_lt)
    have hbase_lt_2q : C_big * (M₀ + 1) < 2 ^ q := lt_of_lt_of_le hbase_lt_q2 (sq_le_two_pow q hq_ge4)
    calc (C_big * (M₀ + 1)) ^ (A₁ * s ^ 4)
        < (2 ^ q) ^ (A₁ * s ^ 4) := Nat.pow_lt_pow_left hbase_lt_2q (Nat.mul_pos hA1_pos (pow_pos hs_pos 4)).ne'
      _ = 2 ^ (q * (A₁ * s ^ 4)) := by rw [← pow_mul]
      _ ≤ 2 ^ (M₀ ^ 2 / 2) := Nat.pow_le_pow_right (by norm_num) hq_mul
  have hfac2 : C_big ^ (B₁ * s ^ 2 * M₀) ≤ 2 ^ (M₀ ^ 2 / 2) := by
    have hcb2 : C_big ≤ 2 ^ C_big := Nat.lt_two_pow_self.le
    have hexp : C_big * (B₁ * s ^ 2 * M₀) ≤ M₀ ^ 2 / 2 := by
      have h2cb : 2 * (C_big * B₁) ≤ s := by
        calc 2 * (C_big * B₁) = (2 * 1) * B₁ * C_big := by ring
          _ ≤ (64 * A₁ ^ 2) * B₁ * C_big :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by norm_num) (Nat.succ_le_of_lt (pow_pos hA1_pos 2))))
          _ = 64 * A₁ ^ 2 * B₁ * C_big := by ring
          _ ≤ s := hs_ge_big
      have h1 : 2 * (C_big * (B₁ * s ^ 2 * M₀)) ≤ M₀ ^ 2 := by
        calc 2 * (C_big * (B₁ * s ^ 2 * M₀)) = (2 * (C_big * B₁)) * s ^ 2 * M₀ := by ring
          _ ≤ s * s ^ 2 * M₀ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2cb)
          _ = s ^ 3 * M₀ := by ring
          _ ≤ M₀ * M₀ := Nat.mul_le_mul_right _ hM0_ge
          _ = M₀ ^ 2 := by ring
      omega
    calc C_big ^ (B₁ * s ^ 2 * M₀)
        ≤ (2 ^ C_big) ^ (B₁ * s ^ 2 * M₀) := Nat.pow_le_pow_left hcb2 _
      _ = 2 ^ (C_big * (B₁ * s ^ 2 * M₀)) := by rw [← pow_mul]
      _ ≤ 2 ^ (M₀ ^ 2 / 2) := Nat.pow_le_pow_right (by norm_num) hexp
  calc p ^ (K_r * L₁) * (Rlat.factorial * (1 + C_lat * H_ξ) ^ Rlat)
      ≤ (C_big * (M₀ + 1)) ^ (A₁ * s ^ 4) * C_big ^ (B₁ * s ^ 2 * M₀) := hRHS_bd
    _ < 2 ^ (M₀ ^ 2 / 2) * 2 ^ (M₀ ^ 2 / 2) :=
        Nat.mul_lt_mul_of_lt_of_le' hfac1 hfac2 (pow_pos (by omega : 0 < C_big) _)
    _ = 2 ^ (M₀ ^ 2 / 2 + M₀ ^ 2 / 2) := by rw [← pow_add]
    _ ≤ 2 ^ (M₀ ^ 2) := Nat.pow_le_pow_right (by norm_num) (by omega)

private theorem schneider_core {S : Type} [Fintype S] [DecidableEq S]
    (γ α β c : ℂ_[p]) (r R : ℝ) (D C_lat C_step : ℕ) (gen : S → ℂ_[p]) (s0 : S)
    (hrat : ∀ q : ℚ, (q : ℂ_[p]) ≠ β)
    (hc_ne : c ≠ 0) (hr1 : 1 ≤ r) (hβ_le_r : ‖β‖ ≤ r) (hR_eq : R = (p : ℝ) * r)
    (hcR_bd : ‖c‖ * R ≤ ((p : ℝ)⁻¹) ^ 2)
    (hexp_grid : ∀ m n : ℕ, padicExp p (((m : ℂ_[p]) + (n : ℂ_[p]) * β) * c) = γ ^ m * α ^ n)
    (hD_pos : 0 < D) (hRlat_pos : 0 < Fintype.card S) (hClat_pos : 1 ≤ C_lat) (hCstep_pos : 2 ≤ C_step)
    (hs0 : gen s0 = 1)
    (hx₁_norm : ‖(D : ℂ_[p]) * γ‖ ≤ 1) (hx₂_norm : ‖(D : ℂ_[p]) * α‖ ≤ 1) (hx₃_norm : ‖(D : ℂ_[p]) * β‖ ≤ 1)
    (hmul_mat : ∀ (u : S → ℤ) (Hξ : ℕ), (∀ s, |u s| ≤ Hξ) →
      ∃ M : Matrix S S ℤ,
        (∀ s, (∑ t : S, (u t : ℂ_[p]) * gen t) * gen s = ∑ t : S, (M s t : ℂ_[p]) * gen t) ∧
        (∀ s t, |M s t| ≤ (C_lat * Hξ : ℕ)))
    (hterm_span : ∀ (L₁ L₂ B_grid i j m n : ℕ), i ≤ L₁ → j ≤ L₂ → m ≤ B_grid → n ≤ B_grid →
      ∃ v : S → ℤ,
        (D : ℂ_[p]) ^ (L₁ + 2 * L₂ * B_grid) * (((m : ℂ_[p]) + (n : ℂ_[p]) * β) ^ i * γ ^ (j * m) * α ^ (j * n)) =
          ∑ t : S, (v t : ℂ_[p]) * gen t ∧
        ∀ t : S, |v t| ≤ ((C_step * (B_grid + 1)) ^ L₁ * C_step ^ (2 * L₂ * B_grid) : ℕ)) :
    False := by
  classical
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr1
  have hR_pos : 0 < R := by rw [hR_eq]; exact mul_pos (prime_pos_real p) hr_pos
  have hrR : r < R := by rw [hR_eq]; have hp1 := prime_one_lt_real p; nlinarith
  have hD_ne : (D : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  let Rlat : ℕ := Fintype.card S
  let x₁ : ℂ_[p] := (D : ℂ_[p]) * γ
  let x₂ : ℂ_[p] := (D : ℂ_[p]) * α
  let x₃ : ℂ_[p] := (D : ℂ_[p]) * β
  -- Step 3: Pick large parameter s and run Schneider's method!
  obtain ⟨K_r, hKr⟩ : ∃ K_r : ℕ, R ≤ (p : ℝ) ^ K_r := by
    obtain ⟨n, hn⟩ := exists_nat_gt R
    refine ⟨n, hn.le.trans ?_⟩
    exact_mod_cast (show n ≤ p ^ n by
      have hp2 := prime_two_le p
      exact le_trans (Nat.lt_two_pow_self.le) (Nat.pow_le_pow_left hp2 n))
  obtain ⟨s, hs16, hs_big⟩ : ∃ s : ℕ, 16 ≤ s ∧
      64 * ((K_r + 1 + 3 * Rlat) * (2 * Rlat)) ^ 2 * (4 * Rlat) *
        (48 * C_lat * Rlat * C_step + p + Rlat.factorial) ≤ s :=
    ⟨max 16 (64 * ((K_r + 1 + 3 * Rlat) * (2 * Rlat)) ^ 2 * (4 * Rlat) *
        (48 * C_lat * Rlat * C_step + p + Rlat.factorial)), le_max_left _ _, le_max_right _ _⟩
  have hs_pos : 0 < s := by omega
  let L₁ : ℕ := 2 * Rlat * s ^ 4
  let L₂ : ℕ := s ^ 2
  let M : ℕ := s ^ 3
  have hM_pos : 0 < M := pow_pos hs_pos 3
  let N_unk : ℕ := (L₁ + 1) * (L₂ + 1)
  let E_eq : ℕ := M * M * Rlat
  have hNE : 2 * E_eq ≤ N_unk := by
    calc 2 * E_eq = (2 * Rlat * s ^ 4) * s ^ 2 := by dsimp only [E_eq, M]; ring
      _ = L₁ * L₂ := rfl
      _ ≤ (L₁ + 1) * (L₂ + 1) := Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
  have hN_pos : 0 < N_unk := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  let e_idx := (Fin M × Fin M) × S
  let u_idx := Fin (L₁ + 1) × Fin (L₂ + 1)
  have hcard_e : Fintype.card e_idx = E_eq := by
    simp [e_idx, E_eq, Rlat, Fintype.card_prod, Fintype.card_fin]
  have hcard_u : Fintype.card u_idx = N_unk := by
    simp [u_idx, N_unk, Fintype.card_prod, Fintype.card_fin]
  let eqE : Fin E_eq ≃ e_idx := (Fintype.equivFinOfCardEq hcard_e).symm
  let eqU : Fin N_unk ≃ u_idx := (Fintype.equivFinOfCardEq hcard_u).symm
  let H_mat : ℕ := (C_step * (M + 1)) ^ L₁ * C_step ^ (2 * L₂ * M)
  have hHmat_pos : 1 ≤ H_mat :=
    Nat.mul_pos (pow_pos (Nat.mul_pos (by omega) (Nat.succ_pos _)) _) (pow_pos (by omega) _)
  have hterm_M : ∀ (ij : u_idx) (mn : Fin M × Fin M),
      ∃ v : S → ℤ,
        (D : ℂ_[p]) ^ (L₁ + 2 * L₂ * M) *
          (((mn.1.val : ℂ_[p]) + (mn.2.val : ℂ_[p]) * β) ^ ij.1.val *
            γ ^ (ij.2.val * mn.1.val) * α ^ (ij.2.val * mn.2.val)) =
          ∑ t : S, (v t : ℂ_[p]) * gen t ∧
        ∀ t : S, |v t| ≤ (H_mat : ℤ) := fun ij mn =>
    hterm_span L₁ L₂ M ij.1.val ij.2.val mn.1.val mn.2.val
      (Nat.lt_succ_iff.mp ij.1.isLt) (Nat.lt_succ_iff.mp ij.2.isLt) mn.1.isLt.le mn.2.isLt.le
  choose Vmat hVmat_eq hVmat_bd using hterm_M
  let A_mat : Fin E_eq → Fin N_unk → ℤ := fun e u =>
    let p_e := eqE e
    let p_u := eqU u
    Vmat p_u p_e.1 p_e.2
  have hA_bd : ∀ e u, |A_mat e u| ≤ (H_mat : ℤ) := fun e u => hVmat_bd (eqU u) (eqE e).1 (eqE e).2
  obtain ⟨a_vec, ha_ne, ha_sol, ha_bd⟩ := siegel_lemma hHmat_pos hN_pos hNE A_mat hA_bd
  let a : Fin (L₁ + 1) → Fin (L₂ + 1) → ℤ := fun i j => a_vec (eqU.symm (i, j))
  have ha_nz : ∃ i j, a i j ≠ 0 := by
    by_contra hall
    push Not at hall
    apply ha_ne
    funext u
    have h1 := hall (eqU u).1 (eqU u).2
    simpa [a] using h1
  have ha_abs : ∀ i j, |a i j| ≤ ((4 * N_unk * H_mat : ℕ) : ℤ) := fun i j => ha_bd (eqU.symm (i, j))
  let P_aux : Fin (L₂ + 1) → Polynomial ℂ_[p] := fun j =>
    ∑ i : Fin (L₁ + 1), Polynomial.C (a i j : ℂ_[p]) * Polynomial.X ^ i.val
  let μ_aux : Fin (L₂ + 1) → ℂ_[p] := fun j => (j.val : ℂ_[p]) * c
  let Fcoeff : ℕ → ℂ_[p] := expPolyCoeff p P_aux μ_aux
  have hFcoeff_bd : ∀ k : ℕ, ‖Fcoeff k‖ * R ^ k ≤ R ^ L₁ := by
    intro k
    have hnorm : ‖Fcoeff k‖ ≤ R ^ L₁ / R ^ k := by
      unfold Fcoeff expPolyCoeff
      have hRL_nonneg : 0 ≤ R ^ L₁ / R ^ k := div_nonneg (pow_nonneg hR_pos.le L₁) (pow_nonneg hR_pos.le k)
      refine norm_sum_le_of_forall_le p _ _ hRL_nonneg fun j _ => ?_
      refine norm_sum_le_of_forall_le p _ _ hRL_nonneg fun i hi => ?_
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      by_cases hiL : i ≤ L₁
      · have hci : (P_aux j).coeff i = (a ⟨i, Nat.lt_succ_of_le hiL⟩ j : ℂ_[p]) := by
          simp only [P_aux, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
          rw [Finset.sum_eq_single ⟨i, Nat.lt_succ_of_le hiL⟩]
          · simp
          · intro i' _ hne
            have : i ≠ i'.val := fun h => hne (Fin.ext h.symm)
            simp [this]
          · simp
        rw [hci, norm_div, norm_mul, norm_pow]
        have hμj : ‖μ_aux j‖ * R ≤ ((p : ℝ)⁻¹) ^ 2 := by
          dsimp only [μ_aux]
          rw [norm_mul, mul_assoc]
          calc ‖(j.val : ℂ_[p])‖ * (‖c‖ * R) ≤ 1 * ((p : ℝ)⁻¹) ^ 2 :=
                mul_le_mul (norm_natCast_le_one p _) hcR_bd (by positivity) zero_le_one
            _ = ((p : ℝ)⁻¹) ^ 2 := one_mul _
        have hfac := norm_factorial_ge p (k - i)
        have hinv : ‖((k - i).factorial : ℂ_[p])‖⁻¹ ≤ (p : ℝ) ^ (k - i) := by
          have := inv_anti₀ (pow_pos (inv_p_pos p) (k - i)) hfac
          rwa [inv_pow, inv_inv] at this
        have hterm_le : ‖μ_aux j‖ ^ (k - i) / ‖((k - i).factorial : ℂ_[p])‖ ≤ (R ^ (k - i))⁻¹ := by
          rw [div_eq_mul_inv]
          have h1 : (‖μ_aux j‖ * R) ^ (k - i) * (p : ℝ) ^ (k - i) ≤ 1 := by
            rw [← mul_pow]
            have hbase : ‖μ_aux j‖ * R * (p : ℝ) ≤ 1 := by
              have h2 := mul_le_mul_of_nonneg_right hμj (prime_pos_real p).le
              have h3 : ((p : ℝ)⁻¹) ^ 2 * (p : ℝ) = (p : ℝ)⁻¹ := by
                field_simp [(prime_pos_real p).ne']
              linarith [inv_p_lt_one p]
            exact pow_le_one₀ (by positivity) hbase
          have hRki : 0 < R ^ (k - i) := pow_pos hR_pos (k - i)
          rw [mul_pow] at h1
          calc ‖μ_aux j‖ ^ (k - i) * ‖((k - i).factorial : ℂ_[p])‖⁻¹
              ≤ ‖μ_aux j‖ ^ (k - i) * (p : ℝ) ^ (k - i) :=
                mul_le_mul_of_nonneg_left hinv (by positivity)
            _ = (‖μ_aux j‖ ^ (k - i) * R ^ (k - i) * (p : ℝ) ^ (k - i)) * (R ^ (k - i))⁻¹ := by
                field_simp [hRki.ne']
            _ ≤ 1 * (R ^ (k - i))⁻¹ := mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = (R ^ (k - i))⁻¹ := one_mul _
        have hRi : R ^ i ≤ R ^ L₁ := pow_le_pow_right₀ (hr1.trans hrR.le) hiL
        rw [div_eq_mul_inv]
        calc ‖(a ⟨i, Nat.lt_succ_of_le hiL⟩ j : ℂ_[p])‖ * ‖μ_aux j‖ ^ (k - i) *
              ‖((k - i).factorial : ℂ_[p])‖⁻¹
            = ‖(a ⟨i, Nat.lt_succ_of_le hiL⟩ j : ℂ_[p])‖ *
              (‖μ_aux j‖ ^ (k - i) / ‖((k - i).factorial : ℂ_[p])‖) := by rw [div_eq_mul_inv, mul_assoc]
          _ ≤ 1 * (R ^ (k - i))⁻¹ :=
              mul_le_mul (norm_intCast_le_one p _) hterm_le (by positivity) zero_le_one
          _ = R ^ i / R ^ k := by
              rw [one_mul, inv_eq_one_div]
              have hRk : R ^ k = R ^ i * R ^ (k - i) := by rw [← pow_add, Nat.add_sub_of_le hik]
              rw [hRk]; field_simp [(pow_pos hR_pos i).ne', (pow_pos hR_pos (k - i)).ne']
          _ ≤ R ^ L₁ / R ^ k := div_le_div_of_nonneg_right hRi (by positivity)
      · have hci0 : (P_aux j).coeff i = 0 := by
          simp only [P_aux, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
          refine Finset.sum_eq_zero fun i' _ => ?_
          have : i ≠ i'.val := by have := i'.isLt; omega
          simp [this]
        rw [hci0, zero_mul, zero_div, norm_zero]
        exact hRL_nonneg
    calc ‖Fcoeff k‖ * R ^ k ≤ (R ^ L₁ / R ^ k) * R ^ k := mul_le_mul_of_nonneg_right hnorm (by positivity)
      _ = R ^ L₁ := div_mul_cancel₀ _ (pow_pos hR_pos k).ne'
  have hF_eval : ∀ z : ℂ_[p], ‖z‖ ≤ r →
      psEval p Fcoeff z = ∑ i : Fin (L₁ + 1), ∑ j : Fin (L₂ + 1),
        (a i j : ℂ_[p]) * z ^ i.val * padicExp p (μ_aux j * z) := by
    intro z hz
    have hμz : ∀ j : Fin (L₂ + 1), ‖μ_aux j * z‖ ≤ ((p : ℝ)⁻¹) ^ 2 := by
      intro j
      dsimp only [μ_aux]
      rw [norm_mul, norm_mul, mul_assoc]
      calc ‖(j.val : ℂ_[p])‖ * (‖c‖ * ‖z‖) ≤ 1 * (‖c‖ * R) :=
            mul_le_mul (norm_natCast_le_one p _) (mul_le_mul_of_nonneg_left (hz.trans hrR.le) (norm_nonneg _))
              (by positivity) zero_le_one
        _ ≤ ((p : ℝ)⁻¹) ^ 2 := by rw [one_mul]; exact hcR_bd
    have hterm_eval : ∀ (i : Fin (L₁ + 1)) (j : Fin (L₂ + 1)),
        (a i j : ℂ_[p]) * z ^ i.val * padicExp p (μ_aux j * z) =
        ∑' k : ℕ, if i.val ≤ k then
          (a i j : ℂ_[p]) * (μ_aux j) ^ (k - i.val) / ((k - i.val).factorial : ℂ_[p]) * z ^ k else 0 := by
      intro i j
      unfold padicExp
      rw [← tsum_mul_left]
      have hs : Summable fun n : ℕ => (a i j : ℂ_[p]) * z ^ i.val * ((μ_aux j * z) ^ n / (n.factorial : ℂ_[p])) :=
        ((summable_norm_exp_term p (hμz j)).of_norm).mul_left _
      have hpref : ∑ k ∈ Finset.range i.val, (if i.val ≤ k then
          (a i j : ℂ_[p]) * (μ_aux j) ^ (k - i.val) / ((k - i.val).factorial : ℂ_[p]) * z ^ k else 0) = 0 :=
        Finset.sum_eq_zero fun k hk => by simp [not_le.mpr (Finset.mem_range.mp hk)]
      have hcongr : (fun n : ℕ => if i.val ≤ n + i.val then
          (a i j : ℂ_[p]) * (μ_aux j) ^ (n + i.val - i.val) / ((n + i.val - i.val).factorial : ℂ_[p]) * z ^ (n + i.val) else 0) =
          (fun n : ℕ => (a i j : ℂ_[p]) * z ^ i.val * ((μ_aux j * z) ^ n / (n.factorial : ℂ_[p]))) := by
        funext n
        simp only [Nat.le_add_left, ite_true, Nat.add_sub_cancel, mul_pow, pow_add]
        ring
      have hhas : HasSum (fun k : ℕ => if i.val ≤ k then
          (a i j : ℂ_[p]) * (μ_aux j) ^ (k - i.val) / ((k - i.val).factorial : ℂ_[p]) * z ^ k else 0)
          (∑' n : ℕ, (a i j : ℂ_[p]) * z ^ i.val * ((μ_aux j * z) ^ n / (n.factorial : ℂ_[p]))) := by
        rw [← hasSum_nat_add_iff' i.val, hpref, sub_zero, hcongr]
        exact hs.hasSum
      exact hhas.tsum_eq.symm
    simp_rw [hterm_eval]
    have hsumm_ij : ∀ (i : Fin (L₁ + 1)) (j : Fin (L₂ + 1)),
        Summable fun k : ℕ => if i.val ≤ k then
          (a i j : ℂ_[p]) * (μ_aux j) ^ (k - i.val) / ((k - i.val).factorial : ℂ_[p]) * z ^ k else 0 := by
      intro i j
      have hs : Summable fun n : ℕ => (a i j : ℂ_[p]) * z ^ i.val * ((μ_aux j * z) ^ n / (n.factorial : ℂ_[p])) :=
        ((summable_norm_exp_term p (hμz j)).of_norm).mul_left _
      refine (summable_nat_add_iff i.val).mp ?_
      refine hs.congr fun n => ?_
      simp only [Nat.le_add_left, ite_true, Nat.add_sub_cancel, mul_pow, pow_add]
      ring
    have hinner : ∀ i : Fin (L₁ + 1),
        (∑ j : Fin (L₂ + 1), ∑' k : ℕ, if i.val ≤ k then
          (a i j : ℂ_[p]) * (μ_aux j) ^ (k - i.val) / ((k - i.val).factorial : ℂ_[p]) * z ^ k else 0) =
        ∑' k : ℕ, ∑ j : Fin (L₂ + 1), if i.val ≤ k then
          (a i j : ℂ_[p]) * (μ_aux j) ^ (k - i.val) / ((k - i.val).factorial : ℂ_[p]) * z ^ k else 0 :=
      fun i => (Summable.tsum_finsetSum fun j _ => hsumm_ij i j).symm
    simp_rw [hinner]
    rw [(Summable.tsum_finsetSum fun i _ => summable_sum fun j _ => hsumm_ij i j).symm]
    unfold psEval Fcoeff expPolyCoeff
    congr 1; funext k
    rw [Finset.sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    have hPcoeff : ∀ i : ℕ, (P_aux j).coeff i =
        if h : i ≤ L₁ then (a ⟨i, Nat.lt_succ_of_le h⟩ j : ℂ_[p]) else 0 := by
      intro i
      simp only [P_aux, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      by_cases hi : i ≤ L₁
      · rw [dif_pos hi, Finset.sum_eq_single ⟨i, Nat.lt_succ_of_le hi⟩]
        · simp
        · intro i' _ hne
          have : i ≠ i'.val := fun h => hne (Fin.ext h.symm)
          simp [this]
        · simp
      · rw [dif_neg hi]
        refine Finset.sum_eq_zero fun i' _ => ?_
        have : i ≠ i'.val := by have := i'.isLt; omega
        simp [this]
    have hlhs : ∑ i ∈ Finset.range (k + 1),
        (P_aux j).coeff i * (μ_aux j) ^ (k - i) / ((k - i).factorial : ℂ_[p]) * z ^ k =
        ∑ i ∈ (Finset.range (k + 1)).filter (fun i => i ≤ L₁),
          (P_aux j).coeff i * (μ_aux j) ^ (k - i) / ((k - i).factorial : ℂ_[p]) * z ^ k := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hnot => ?_
      have hgt : ¬ i ≤ L₁ := fun h => hnot (Finset.mem_filter.mpr ⟨hi, h⟩)
      simp [hPcoeff i, hgt]
    have hrhs : ∑ i : Fin (L₁ + 1),
        (if i.val ≤ k then (a i j : ℂ_[p]) * (μ_aux j) ^ (k - i.val) / ((k - i.val).factorial : ℂ_[p]) * z ^ k else 0) =
        ∑ i ∈ (Finset.univ : Finset (Fin (L₁ + 1))).filter (fun i => i.val ≤ k),
          (a i j : ℂ_[p]) * (μ_aux j) ^ (k - i.val) / ((k - i.val).factorial : ℂ_[p]) * z ^ k := by
      rw [Finset.sum_filter]
    rw [hlhs, hrhs]
    refine Finset.sum_bij (fun i hi => ⟨i, Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)⟩
    · intro i1 _ i2 _ heq
      exact congrArg Fin.val heq
    · intro i hi
      refine ⟨i.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2),
        Nat.lt_succ_iff.mp i.isLt⟩, Fin.eta i _⟩
    · intro i hi
      have hle : i ≤ L₁ := (Finset.mem_filter.mp hi).2
      simp [hPcoeff i, hle]
  have hgrid_norm : ∀ m n : ℕ, ‖(m : ℂ_[p]) + (n : ℂ_[p]) * β‖ ≤ r := by
    intro m n
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((norm_natCast_le_one p m).trans hr1) ?_)
    rw [norm_mul]
    calc ‖(n : ℂ_[p])‖ * ‖β‖ ≤ 1 * ‖β‖ := mul_le_mul_of_nonneg_right (norm_natCast_le_one p n) (norm_nonneg _)
      _ = ‖β‖ := one_mul _
      _ ≤ r := hβ_le_r
  have hF_grid : ∀ m n : ℕ,
      psEval p Fcoeff ((m : ℂ_[p]) + (n : ℂ_[p]) * β) =
      ∑ i : Fin (L₁ + 1), ∑ j : Fin (L₂ + 1),
        (a i j : ℂ_[p]) * ((m : ℂ_[p]) + (n : ℂ_[p]) * β) ^ i.val * γ ^ (j.val * m) * α ^ (j.val * n) := by
    intro m n
    rw [hF_eval _ (hgrid_norm m n)]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hμ : μ_aux j * ((m : ℂ_[p]) + (n : ℂ_[p]) * β) =
        ((j.val : ℂ_[p]) * (((m : ℂ_[p]) + (n : ℂ_[p]) * β) * c)) := by dsimp only [μ_aux]; ring
    have hbase_bd : ‖((m : ℂ_[p]) + (n : ℂ_[p]) * β) * c‖ ≤ ((p : ℝ)⁻¹) ^ 2 := by
      rw [norm_mul, mul_comm]
      exact (mul_le_mul_of_nonneg_left ((hgrid_norm m n).trans hrR.le) (norm_nonneg _)).trans hcR_bd
    rw [hμ, padicExp_nsmul p hbase_bd j.val, hexp_grid m n, mul_pow, ← pow_mul γ, ← pow_mul α,
        mul_comm m j.val, mul_comm n j.val]
    ring
  have hF_zero_M : ∀ m n : ℕ, m < M → n < M → psEval p Fcoeff ((m : ℂ_[p]) + (n : ℂ_[p]) * β) = 0 := by
    intro m n hm hn
    have hDmul : (D : ℂ_[p]) ^ (L₁ + 2 * L₂ * M) * psEval p Fcoeff ((m : ℂ_[p]) + (n : ℂ_[p]) * β) = 0 := by
      rw [hF_grid m n, Finset.mul_sum]
      have h1 : ∀ i : Fin (L₁ + 1),
          (D : ℂ_[p]) ^ (L₁ + 2 * L₂ * M) *
            ∑ j : Fin (L₂ + 1), (a i j : ℂ_[p]) * ((m : ℂ_[p]) + (n : ℂ_[p]) * β) ^ i.val * γ ^ (j.val * m) * α ^ (j.val * n) =
          ∑ j : Fin (L₂ + 1), (a i j : ℂ_[p]) *
            ∑ t : S, (Vmat (i, j) (⟨m, hm⟩, ⟨n, hn⟩) t : ℂ_[p]) * gen t := by
        intro i
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hveq := hVmat_eq (i, j) (⟨m, hm⟩, ⟨n, hn⟩)
        dsimp only at hveq
        rw [← hveq]; ring
      simp_rw [h1, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hswap : (∑ j : Fin (L₂ + 1), ∑ i : Fin (L₁ + 1), ∑ t : S,
            (a i j : ℂ_[p]) * ((Vmat (i, j) (⟨m, hm⟩, ⟨n, hn⟩) t : ℂ_[p]) * gen t)) =
          ∑ t : S, (((∑ u : Fin N_unk, A_mat (eqE.symm ((⟨m, hm⟩, ⟨n, hn⟩), t)) u * a_vec u) : ℤ) : ℂ_[p]) * gen t := by
        calc (∑ j : Fin (L₂ + 1), ∑ i : Fin (L₁ + 1), ∑ t : S,
                (a i j : ℂ_[p]) * ((Vmat (i, j) (⟨m, hm⟩, ⟨n, hn⟩) t : ℂ_[p]) * gen t))
            = ∑ ij : u_idx, ∑ t : S, (a ij.1 ij.2 : ℂ_[p]) * ((Vmat ij (⟨m, hm⟩, ⟨n, hn⟩) t : ℂ_[p]) * gen t) := by
              rw [Fintype.sum_prod_type, Finset.sum_comm]
          _ = ∑ t : S, ∑ ij : u_idx, ((Vmat ij (⟨m, hm⟩, ⟨n, hn⟩) t * a ij.1 ij.2 : ℤ) : ℂ_[p]) * gen t := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun ij _ => by push_cast; ring
          _ = ∑ t : S, (∑ u : Fin N_unk, ((A_mat (eqE.symm ((⟨m, hm⟩, ⟨n, hn⟩), t)) u * a_vec u : ℤ) : ℂ_[p])) * gen t := by
              refine Finset.sum_congr rfl fun t _ => ?_
              rw [Finset.sum_mul]
              refine Fintype.sum_equiv eqU.symm _ _ fun ij => ?_
              simp [A_mat, a]
          _ = ∑ t : S, (((∑ u : Fin N_unk, A_mat (eqE.symm ((⟨m, hm⟩, ⟨n, hn⟩), t)) u * a_vec u) : ℤ) : ℂ_[p]) * gen t := by
              refine Finset.sum_congr rfl fun t _ => by rw [Int.cast_sum]
      rw [hswap]
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [ha_sol (eqE.symm ((⟨m, hm⟩, ⟨n, hn⟩), t)), Int.cast_zero, zero_mul]
    exact (mul_eq_zero.mp hDmul).resolve_left (pow_ne_zero _ hD_ne)
  -- Step 4: Since Fcoeff is NOT identically zero, find maximal M0 >= M where F vanishes on {0..M0-1}^2!
  have hFcoeff_ne : ∃ k, Fcoeff k ≠ 0 := by
    by_contra h0
    push Not at h0
    have hμ_inj : Function.Injective μ_aux := by
      intro j₁ j₂ heq
      dsimp only [μ_aux] at heq
      have hcast : (j₁.val : ℂ_[p]) = (j₂.val : ℂ_[p]) := mul_right_cancel₀ hc_ne heq
      exact Fin.ext (Nat.cast_injective hcast)
    have hP0 := expPolyCoeff_eq_zero_imp p (L₂ + 1) P_aux μ_aux hμ_inj h0
    obtain ⟨i, j, hij⟩ := ha_nz
    have hci : (P_aux j).coeff i.val = (a i j : ℂ_[p]) := by
      simp only [P_aux, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single i]
      · simp
      · intro i' _ hne
        have : i.val ≠ i'.val := fun h => hne (Fin.ext h.symm)
        simp [this]
      · simp
    rw [hP0 j, Polynomial.coeff_zero] at hci
    exact hij (Int.cast_eq_zero.mp hci.symm)
  have hgrid_inj : Function.Injective (fun mn : ℕ × ℕ => (mn.1 : ℂ_[p]) + (mn.2 : ℂ_[p]) * β) := by
    rintro ⟨m₁, n₁⟩ ⟨m₂, n₂⟩ heq
    by_cases hn : n₁ = n₂
    · subst hn
      have hm : (m₁ : ℂ_[p]) = (m₂ : ℂ_[p]) := add_right_cancel heq
      exact Prod.ext (Nat.cast_injective hm) rfl
    · exfalso
      have hsub : ((m₁ : ℤ) - (m₂ : ℤ) : ℂ_[p]) = ((n₂ : ℤ) - (n₁ : ℤ) : ℂ_[p]) * β := by
        push_cast; linear_combination heq
      have hne : ((n₂ : ℤ) - (n₁ : ℤ) : ℚ) ≠ 0 := by
        intro h; apply hn; have : (n₂ : ℤ) - (n₁ : ℤ) = 0 := by exact_mod_cast h
        omega
      let q : ℚ := ((m₁ : ℤ) - (m₂ : ℤ) : ℚ) / ((n₂ : ℤ) - (n₁ : ℤ) : ℚ)
      apply hrat q
      have hq_cast : (q : ℂ_[p]) = ((m₁ : ℤ) - (m₂ : ℤ) : ℂ_[p]) / ((n₂ : ℤ) - (n₁ : ℤ) : ℂ_[p]) := by
        dsimp only [q]; push_cast; rfl
      rw [hq_cast, hsub, mul_div_cancel_left₀ _ (by exact_mod_cast hne)]
  have hex_nz_grid : ∃ K_grid : ℕ, ∃ m n : ℕ, m < K_grid ∧ n < K_grid ∧
      psEval p Fcoeff ((m : ℂ_[p]) + (n : ℂ_[p]) * β) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hinf : ∀ S_cnt : ℕ, ∃ Z : Finset ℂ_[p], Z.card = S_cnt ∧
        ∀ w ∈ Z, ‖w‖ ≤ r ∧ psEval p Fcoeff w = 0 := by
      intro S_cnt
      let Z : Finset ℂ_[p] := (Finset.range S_cnt).image (fun m : ℕ => (m : ℂ_[p]) + (0 : ℂ_[p]) * β)
      refine ⟨Z, ?_, ?_⟩
      · rw [Finset.card_image_of_injective _ (fun m₁ m₂ h => by
          have := hgrid_inj (a₁ := (m₁, 0)) (a₂ := (m₂, 0)) h
          exact congrArg Prod.fst this), Finset.card_range]
      · intro w hw
        rcases Finset.mem_image.mp hw with ⟨m, hm, rfl⟩
        exact ⟨hgrid_norm m 0, hall (S_cnt + 1) m 0 (by have := Finset.mem_range.mp hm; omega) (Nat.succ_pos _)⟩
    have hall0 := psEval_coeffs_zero_of_all_zeros p hR_pos (pow_nonneg hR_pos.le L₁) hr_pos hrR hFcoeff_bd hinf
    obtain ⟨k, hk⟩ := hFcoeff_ne
    exact hk (hall0 k)
  obtain ⟨M₀, m', n', hM_le_M0, hm'_le, hn'_le, hF_ne, hF_zero_M0⟩ :
      ∃ M₀ m' n' : ℕ, M ≤ M₀ ∧ m' ≤ M₀ ∧ n' ≤ M₀ ∧
        psEval p Fcoeff ((m' : ℂ_[p]) + (n' : ℂ_[p]) * β) ≠ 0 ∧
        ∀ m n : ℕ, m < M₀ → n < M₀ → psEval p Fcoeff ((m : ℂ_[p]) + (n : ℂ_[p]) * β) = 0 := by
    let K_min := Nat.find hex_nz_grid
    obtain ⟨m', n', hm', hn', hF_ne⟩ := Nat.find_spec hex_nz_grid
    have hM_lt_Kmin : M < K_min := by
      by_contra hle
      have h1 : m' < M := lt_of_lt_of_le hm' (not_lt.mp hle)
      have h2 : n' < M := lt_of_lt_of_le hn' (not_lt.mp hle)
      exact hF_ne (hF_zero_M m' n' h1 h2)
    refine ⟨K_min - 1, m', n', by omega, by omega, by omega, hF_ne, fun m n hm hn => ?_⟩
    have hlt : K_min - 1 < K_min := by omega
    have hnot := Nat.find_min hex_nz_grid hlt
    push Not at hnot
    exact hnot m n hm hn
  -- Step 5: Ultrametric Schwarz upper bound on ‖F(m' + n'*β)‖!
  let w' : ℂ_[p] := (m' : ℂ_[p]) + (n' : ℂ_[p]) * β
  have hschwarz : ‖psEval p Fcoeff w'‖ ≤ ((p : ℝ)⁻¹) ^ (M₀ ^ 2) * (p : ℝ) ^ (K_r * L₁) := by
    let Z : Finset ℂ_[p] :=
      (Finset.range M₀ ×ˢ Finset.range M₀).image (fun mn : ℕ × ℕ => (mn.1 : ℂ_[p]) + (mn.2 : ℂ_[p]) * β)
    have hZ_card : Z.card = M₀ ^ 2 := by
      rw [Finset.card_image_of_injective _ hgrid_inj, Finset.card_product, Finset.card_range, sq]
    have hZ_mem : ∀ z ∈ Z, ‖z‖ ≤ r ∧ psEval p Fcoeff z = 0 := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨⟨m, n⟩, hmn, rfl⟩
      rcases Finset.mem_product.mp hmn with ⟨hm, hn⟩
      exact ⟨hgrid_norm m n, hF_zero_M0 m n (Finset.mem_range.mp hm) (Finset.mem_range.mp hn)⟩
    have hsc := psEval_schwarz p hR_pos (pow_nonneg hR_pos.le L₁) hr_pos.le hrR hFcoeff_bd Z hZ_mem w' (hgrid_norm m' n')
    have hrR_eq : r / R = (p : ℝ)⁻¹ := by rw [hR_eq]; field_simp [hr_pos.ne', (prime_pos_real p).ne']
    rw [hZ_card, hrR_eq] at hsc
    exact hsc.trans (mul_le_mul_of_nonneg_left
      (by rw [pow_mul (p : ℝ) K_r L₁]; exact pow_le_pow_left₀ hR_pos.le hKr L₁)
      (pow_nonneg (inv_p_pos p).le (M₀ ^ 2)))
  -- Step 6: Cayley-Hamilton Liouville lower bound on ‖D^(L1 + 2*L2*M0) * F(w')‖!
  let ξ : ℂ_[p] := (D : ℂ_[p]) ^ (L₁ + 2 * L₂ * M₀) * psEval p Fcoeff w'
  have hξ_ne : ξ ≠ 0 := mul_ne_zero (pow_ne_zero _ hD_ne) hF_ne
  have hξ_le_F : ‖ξ‖ ≤ ‖psEval p Fcoeff w'‖ := by
    dsimp only [ξ]
    rw [norm_mul, norm_pow]
    calc ‖(D : ℂ_[p])‖ ^ (L₁ + 2 * L₂ * M₀) * ‖psEval p Fcoeff w'‖
        ≤ 1 * ‖psEval p Fcoeff w'‖ :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) (norm_natCast_le_one p D)) (norm_nonneg _)
      _ = ‖psEval p Fcoeff w'‖ := one_mul _
  have hξ_norm1 : ‖ξ‖ ≤ 1 := by
    dsimp only [ξ]
    rw [hF_grid m' n', Finset.mul_sum]
    refine norm_sum_le_of_forall_le p _ _ zero_le_one fun i _ => ?_
    rw [Finset.mul_sum]
    refine norm_sum_le_of_forall_le p _ _ zero_le_one fun j _ => ?_
    have hi : i.val ≤ L₁ := Nat.lt_succ_iff.mp i.isLt
    have hj : j.val ≤ L₂ := Nat.lt_succ_iff.mp j.isLt
    have hjm_le : j.val * m' + j.val * n' ≤ 2 * L₂ * M₀ := by
      have h1 : j.val * m' ≤ L₂ * M₀ := Nat.mul_le_mul hj hm'_le
      have h2 : j.val * n' ≤ L₂ * M₀ := Nat.mul_le_mul hj hn'_le
      linarith
    have hDsplit : (D : ℂ_[p]) ^ (L₁ + 2 * L₂ * M₀) *
        ((a i j : ℂ_[p]) * ((m' : ℂ_[p]) + (n' : ℂ_[p]) * β) ^ i.val * γ ^ (j.val * m') * α ^ (j.val * n')) =
        (a i j : ℂ_[p]) * (D : ℂ_[p]) ^ (L₁ - i.val + (2 * L₂ * M₀ - (j.val * m' + j.val * n'))) *
        ((D : ℂ_[p]) * (m' : ℂ_[p]) + (n' : ℂ_[p]) * x₃) ^ i.val * x₁ ^ (j.val * m') * x₂ ^ (j.val * n') := by
      have hDp : (D : ℂ_[p]) ^ (L₁ + 2 * L₂ * M₀) =
          (D : ℂ_[p]) ^ (L₁ - i.val + (2 * L₂ * M₀ - (j.val * m' + j.val * n'))) *
          (D : ℂ_[p]) ^ i.val * (D : ℂ_[p]) ^ (j.val * m') * (D : ℂ_[p]) ^ (j.val * n') := by
        rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
      have hDx3 : (D : ℂ_[p]) * ((m' : ℂ_[p]) + (n' : ℂ_[p]) * β) = (D : ℂ_[p]) * (m' : ℂ_[p]) + (n' : ℂ_[p]) * x₃ := by
        dsimp only [x₃]; ring
      rw [hDp]
      dsimp only [x₁, x₂]
      rw [mul_pow, mul_pow, ← hDx3, mul_pow]
      ring
    rw [hDsplit, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, norm_pow]
    have hlin1 : ‖(D : ℂ_[p]) * (m' : ℂ_[p]) + (n' : ℂ_[p]) * x₃‖ ≤ 1 := by
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [norm_mul]; exact mul_le_one₀ (norm_natCast_le_one p D) (norm_nonneg _) (norm_natCast_le_one p m')
      · rw [norm_mul]; exact mul_le_one₀ (norm_natCast_le_one p n') (norm_nonneg _) hx₃_norm
    exact mul_le_one₀
      (mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (norm_intCast_le_one p _) (pow_nonneg (norm_nonneg _) _)
        (pow_le_one₀ (norm_nonneg _) (norm_natCast_le_one p D))) (pow_nonneg (norm_nonneg _) _)
        (pow_le_one₀ (norm_nonneg _) hlin1)) (pow_nonneg (norm_nonneg _) _)
        (pow_le_one₀ (norm_nonneg _) hx₁_norm)) (pow_nonneg (norm_nonneg _) _)
      (pow_le_one₀ (norm_nonneg _) hx₂_norm)
  let H_term0 : ℕ := (C_step * (M₀ + 1)) ^ L₁ * C_step ^ (2 * L₂ * M₀)
  let H_ξ : ℕ := N_unk * (4 * N_unk * H_mat) * H_term0
  have hterm_M0 : ∀ i : Fin (L₁ + 1), ∀ j : Fin (L₂ + 1),
      ∃ v : S → ℤ,
        (D : ℂ_[p]) ^ (L₁ + 2 * L₂ * M₀) * (w' ^ i.val * γ ^ (j.val * m') * α ^ (j.val * n')) =
          ∑ t : S, (v t : ℂ_[p]) * gen t ∧ ∀ t : S, |v t| ≤ (H_term0 : ℤ) := fun i j =>
    hterm_span L₁ L₂ M₀ i.val j.val m' n' (Nat.lt_succ_iff.mp i.isLt) (Nat.lt_succ_iff.mp j.isLt) hm'_le hn'_le
  choose V0 hV0_eq hV0_bd using hterm_M0
  let u_ξ : S → ℤ := fun t => ∑ i : Fin (L₁ + 1), ∑ j : Fin (L₂ + 1), a i j * V0 i j t
  have hξ_span : ξ = ∑ t : S, (u_ξ t : ℂ_[p]) * gen t := by
    dsimp only [ξ]
    rw [hF_grid m' n', Finset.mul_sum]
    have h1 : ∀ i : Fin (L₁ + 1),
        (D : ℂ_[p]) ^ (L₁ + 2 * L₂ * M₀) *
          ∑ j : Fin (L₂ + 1), (a i j : ℂ_[p]) * w' ^ i.val * γ ^ (j.val * m') * α ^ (j.val * n') =
        ∑ j : Fin (L₂ + 1), (a i j : ℂ_[p]) * ∑ t : S, (V0 i j t : ℂ_[p]) * gen t := by
      intro i; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by rw [← hV0_eq i j]; ring
    dsimp only [w'] at h1
    simp_rw [h1, Finset.mul_sum]
    calc ∑ i : Fin (L₁ + 1), ∑ j : Fin (L₂ + 1), ∑ t : S, (a i j : ℂ_[p]) * ((V0 i j t : ℂ_[p]) * gen t)
        = ∑ i : Fin (L₁ + 1), ∑ t : S, ∑ j : Fin (L₂ + 1), (a i j : ℂ_[p]) * ((V0 i j t : ℂ_[p]) * gen t) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ t : S, ∑ i : Fin (L₁ + 1), ∑ j : Fin (L₂ + 1), (a i j : ℂ_[p]) * ((V0 i j t : ℂ_[p]) * gen t) :=
          Finset.sum_comm
      _ = ∑ t : S, (u_ξ t : ℂ_[p]) * gen t := by
          refine Finset.sum_congr rfl fun t _ => ?_
          simp only [u_ξ, Int.cast_sum, Int.cast_mul, Finset.sum_mul, mul_assoc]
  have hu_ξ_bd : ∀ t : S, |u_ξ t| ≤ (H_ξ : ℤ) := by
    intro t
    calc |u_ξ t| ≤ ∑ i : Fin (L₁ + 1), |∑ j : Fin (L₂ + 1), a i j * V0 i j t| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin (L₁ + 1), ∑ j : Fin (L₂ + 1), |a i j * V0 i j t| :=
          Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin (L₁ + 1), ∑ _j : Fin (L₂ + 1),
            ((4 * N_unk * H_mat : ℕ) : ℤ) * (H_term0 : ℤ) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]
          exact mul_le_mul (ha_abs i j) (hV0_bd i j t) (abs_nonneg _) (Int.natCast_nonneg _)
      _ = (H_ξ : ℤ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, H_ξ, N_unk]
          push_cast; ring
  obtain ⟨M_ξ, hMξ_mul, hMξ_bd⟩ := hmul_mat u_ξ H_ξ hu_ξ_bd
  have hliouv := liouville_from_matrix p gen s0 hs0 hξ_ne hξ_norm1 M_ξ
    (fun t => by rw [hξ_span]; exact hMξ_mul t) (Int.natCast_nonneg _) hMξ_bd
  -- Step 7: Pure natural-number arithmetic contradiction between Liouville and Schwarz!
  have hcomb : ((Rlat.factorial : ℝ) * (1 + ((C_lat * H_ξ : ℕ) : ℝ)) ^ Rlat)⁻¹ ≤
      ((p : ℝ)⁻¹) ^ (M₀ ^ 2) * (p : ℝ) ^ (K_r * L₁) :=
    hliouv.trans (hξ_le_F.trans hschwarz)
  have hnat_ineq : p ^ (M₀ ^ 2) ≤ p ^ (K_r * L₁) * (Rlat.factorial * (1 + C_lat * H_ξ) ^ Rlat) := by
    have hpos1 : (0 : ℝ) < (Rlat.factorial : ℝ) * (1 + ((C_lat * H_ξ : ℕ) : ℝ)) ^ Rlat :=
      mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos Rlat))
        (pow_pos (by linarith [Nat.cast_nonneg (α := ℝ) (C_lat * H_ξ)]) Rlat)
    have hpos2 : (0 : ℝ) < (p : ℝ) ^ (M₀ ^ 2) := pow_pos (prime_pos_real p) _
    rw [inv_pow] at hcomb
    have hmul1 := mul_le_mul_of_nonneg_left hcomb hpos1.le
    rw [mul_inv_cancel₀ hpos1.ne'] at hmul1
    have hmul2 := mul_le_mul_of_nonneg_left hmul1 hpos2.le
    have hrhs : (p : ℝ) ^ (M₀ ^ 2) * ((Rlat.factorial : ℝ) * (1 + ((C_lat * H_ξ : ℕ) : ℝ)) ^ Rlat *
        (((p : ℝ) ^ (M₀ ^ 2))⁻¹ * (p : ℝ) ^ (K_r * L₁))) =
        (p : ℝ) ^ (K_r * L₁) * ((Rlat.factorial : ℝ) * (1 + ((C_lat * H_ξ : ℕ) : ℝ)) ^ Rlat) := by
      field_simp [hpos2.ne']
    rw [mul_one, hrhs] at hmul2
    exact_mod_cast hmul2
  have hlt_pow : p ^ (K_r * L₁) * (Rlat.factorial * (1 + C_lat * H_ξ) ^ Rlat) < 2 ^ (M₀ ^ 2) :=
    schneider_arith_lt p Rlat K_r C_step C_lat s M₀ (prime_two_le p) hRlat_pos hCstep_pos hClat_pos
      hs16 hs_big hM_le_M0
  have h2_le_p : 2 ^ (M₀ ^ 2) ≤ p ^ (M₀ ^ 2) := Nat.pow_le_pow_left (prime_two_le p) _
  omega

private theorem padic_gelfond_schneider {t u : ℂ_[p]}
    (ht : t ∈ Submodule.span ℚ {x : ℂ_[p] | IsPadicLogValue p x})
    (hu : u ∈ Submodule.span ℚ {x : ℂ_[p] | IsPadicLogValue p x})
    (hu_ne : u ≠ 0) (halg : IsAlgebraic ℚ (t / u)) :
    t ∈ Submodule.span ℚ {u} := by
  set β : ℂ_[p] := t / u
  by_cases hrat : ∃ q : ℚ, (q : ℂ_[p]) = β
  · rcases hrat with ⟨q, hq⟩
    refine Submodule.mem_span_singleton.mpr ⟨q, ?_⟩
    rw [Algebra.smul_def]
    change (q : ℂ_[p]) * u = t
    rw [hq]
    exact div_mul_cancel₀ t hu_ne
  push Not at hrat
  exfalso
  -- Step 1: Extract algebraic γ, α with small ‖γ - 1‖, ‖α - 1‖ and log_p α = β * log_p γ
  obtain ⟨m₁, w₁, hm₁, hw₁_alg, hw₁_lt, heq₁⟩ := exists_rat_log_rep p ht
  obtain ⟨m₂, w₂, hm₂, hw₂_alg, hw₂_lt, heq₂⟩ := exists_rat_log_rep p hu
  let γ₀ : ℂ_[p] := w₂ ^ m₁
  let α₀ : ℂ_[p] := w₁ ^ m₂
  have hγ₀_alg : IsAlgebraic ℚ γ₀ := hw₂_alg.pow m₁
  have hα₀_alg : IsAlgebraic ℚ α₀ := hw₁_alg.pow m₂
  have hγ₀_lt : ‖γ₀ - 1‖ < 1 := sub_one_pow_lt_one p hw₂_lt m₁
  have hα₀_lt : ‖α₀ - 1‖ < 1 := sub_one_pow_lt_one p hw₁_lt m₂
  have hlog_rel₀ : principalUnitLog p α₀ = β * principalUnitLog p γ₀ := by
    rw [principalUnitLog_pow p hw₁_lt m₂, principalUnitLog_pow p hw₂_lt m₁, ← heq₁, ← heq₂]
    have ht_eq : t = β * u := (div_mul_cancel₀ t hu_ne).symm
    rw [ht_eq]; ring
  have hlogγ₀_ne : principalUnitLog p γ₀ ≠ 0 := by
    rw [principalUnitLog_pow p hw₂_lt m₁, ← heq₂]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hm₁.ne')
      (mul_ne_zero (Nat.cast_ne_zero.mpr hm₂.ne') hu_ne)
  -- Choose r = max 1 ‖β‖, R = p * r, and raise (γ₀, α₀) to p^K so that
  -- ‖γ - 1‖ <= p^-2, ‖α - 1‖ <= p^-2, and ‖log_p γ‖ * R <= p^-2!
  let r : ℝ := max 1 ‖β‖
  have hr1 : 1 ≤ r := le_max_left 1 ‖β‖
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr1
  let R : ℝ := (p : ℝ) * r
  have hR_pos : 0 < R := mul_pos (prime_pos_real p) hr_pos
  have hrR : r < R := by
    have hp1 := prime_one_lt_real p
    nlinarith
  let δ : ℝ := min (((p : ℝ)⁻¹) ^ 2) (((p : ℝ)⁻¹) ^ 2 / R)
  have hδ_pos : 0 < δ := lt_min (pow_pos (inv_p_pos p) 2) (div_pos (pow_pos (inv_p_pos p) 2) hR_pos)
  obtain ⟨K₁, hK₁⟩ := exists_pow_p_sub_one_lt p hγ₀_lt hδ_pos
  obtain ⟨K₂, hK₂⟩ := exists_pow_p_sub_one_lt p hα₀_lt hδ_pos
  -- Ensure K >= max K₁ K₂ so both norms stay < δ (Wait: use max with pow_p_sub_one_le!)
  -- Even simpler: pick K large enough that p^-K * ‖log γ₀‖ * R <= p^-2 AND ‖γ₀^{p^K} - 1‖ <= p^-2 AND ‖α₀^{p^K} - 1‖ <= p^-2!
  have hpow_mono : ∀ {w : ℂ_[p]}, ‖w - 1‖ ≤ ((p : ℝ)⁻¹) ^ 2 →
      ∀ m : ℕ, ‖w ^ (p ^ m) - 1‖ ≤ ((p : ℝ)⁻¹) ^ 2 := by
    intro w hw m
    induction m with
    | zero => simpa using hw
    | succ m ih =>
      rw [pow_succ, pow_mul]
      have hlt1 : ‖w ^ (p ^ m) - 1‖ < 1 :=
        lt_of_le_of_lt ih (by have := inv_p_lt_one p; nlinarith [inv_p_pos p])
      refine (norm_pow_p_sub_one_le p hlt1).trans (max_le ?_ ?_)
      · calc (p : ℝ)⁻¹ * ‖w ^ (p ^ m) - 1‖ ≤ 1 * ((p : ℝ)⁻¹) ^ 2 :=
              mul_le_mul (inv_p_lt_one p).le ih (norm_nonneg _) zero_le_one
          _ = ((p : ℝ)⁻¹) ^ 2 := one_mul _
      · calc ‖w ^ (p ^ m) - 1‖ ^ p ≤ (((p : ℝ)⁻¹) ^ 2) ^ p := pow_le_pow_left₀ (norm_nonneg _) ih p
          _ ≤ ((p : ℝ)⁻¹) ^ 2 := by
              rw [← pow_mul]
              exact pow_le_pow_of_le_one (inv_p_pos p).le (inv_p_lt_one p).le
                (by have := prime_two_le p; nlinarith)
  let K : ℕ := max K₁ K₂
  let γ : ℂ_[p] := γ₀ ^ (p ^ K)
  let α : ℂ_[p] := α₀ ^ (p ^ K)
  have hγ_alg : IsAlgebraic ℚ γ := hγ₀_alg.pow (p ^ K)
  have hα_alg : IsAlgebraic ℚ α := hα₀_alg.pow (p ^ K)
  have hγ_bd : ‖γ - 1‖ ≤ ((p : ℝ)⁻¹) ^ 2 := by
    have hK1_le : K₁ ≤ K := le_max_left K₁ K₂
    have h1 : ‖γ₀ ^ (p ^ K₁) - 1‖ ≤ ((p : ℝ)⁻¹) ^ 2 := hK₁.le.trans (min_le_left _ _)
    have hEq : γ = (γ₀ ^ (p ^ K₁)) ^ (p ^ (K - K₁)) := by
      calc γ = γ₀ ^ (p ^ K) := rfl
        _ = γ₀ ^ (p ^ K₁ * p ^ (K - K₁)) := by rw [← pow_add, Nat.add_sub_of_le hK1_le]
        _ = (γ₀ ^ (p ^ K₁)) ^ (p ^ (K - K₁)) := by rw [pow_mul]
    rw [hEq]
    exact hpow_mono h1 (K - K₁)
  have hα_bd : ‖α - 1‖ ≤ ((p : ℝ)⁻¹) ^ 2 := by
    have hK2_le : K₂ ≤ K := le_max_right K₁ K₂
    have h1 : ‖α₀ ^ (p ^ K₂) - 1‖ ≤ ((p : ℝ)⁻¹) ^ 2 := hK₂.le.trans (min_le_left _ _)
    have hEq : α = (α₀ ^ (p ^ K₂)) ^ (p ^ (K - K₂)) := by
      calc α = α₀ ^ (p ^ K) := rfl
        _ = α₀ ^ (p ^ K₂ * p ^ (K - K₂)) := by rw [← pow_add, Nat.add_sub_of_le hK2_le]
        _ = (α₀ ^ (p ^ K₂)) ^ (p ^ (K - K₂)) := by rw [pow_mul]
    rw [hEq]
    exact hpow_mono h1 (K - K₂)
  set c : ℂ_[p] := principalUnitLog p γ
  have hc_ne : c ≠ 0 := by
    dsimp only [c, γ]
    rw [principalUnitLog_pow p hγ₀_lt (p ^ K)]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (pow_ne_zero K (Fact.out : p.Prime).ne_zero)) hlogγ₀_ne
  have hlogα_eq : principalUnitLog p α = β * c := by
    dsimp only [c, α, γ]
    rw [principalUnitLog_pow p hα₀_lt (p ^ K), principalUnitLog_pow p hγ₀_lt (p ^ K), hlog_rel₀]
    ring
  have hcR_bd : ‖c‖ * R ≤ ((p : ℝ)⁻¹) ^ 2 := by
    have hK1_le : K₁ ≤ K := le_max_left K₁ K₂
    have h1 : ‖principalUnitLog p (γ₀ ^ (p ^ K₁))‖ ≤ ((p : ℝ)⁻¹) ^ 2 / R := by
      have hsub : ‖γ₀ ^ (p ^ K₁) - 1‖ ≤ ((p : ℝ)⁻¹) ^ 2 := hK₁.le.trans (min_le_left _ _)
      exact (norm_principalUnitLog_le p hsub).trans (hK₁.le.trans (min_le_right _ _))
    have hc_eq : c = ((p ^ (K - K₁) : ℕ) : ℂ_[p]) * principalUnitLog p (γ₀ ^ (p ^ K₁)) := by
      dsimp only [c, γ]
      have hEq : γ₀ ^ (p ^ K) = (γ₀ ^ (p ^ K₁)) ^ (p ^ (K - K₁)) := by
        calc γ₀ ^ (p ^ K) = γ₀ ^ (p ^ K₁ * p ^ (K - K₁)) := by rw [← pow_add, Nat.add_sub_of_le hK1_le]
          _ = (γ₀ ^ (p ^ K₁)) ^ (p ^ (K - K₁)) := by rw [pow_mul]
      rw [hEq, principalUnitLog_pow p (sub_one_pow_lt_one p hγ₀_lt _)]
    have hc_le : ‖c‖ ≤ ((p : ℝ)⁻¹) ^ 2 / R := by
      rw [hc_eq, norm_mul]
      calc ‖((p ^ (K - K₁) : ℕ) : ℂ_[p])‖ * ‖principalUnitLog p (γ₀ ^ (p ^ K₁))‖
          ≤ 1 * (((p : ℝ)⁻¹) ^ 2 / R) :=
            mul_le_mul (norm_natCast_le_one p _) h1 (norm_nonneg _) zero_le_one
        _ = ((p : ℝ)⁻¹) ^ 2 / R := one_mul _
    exact (le_div_iff₀ hR_pos).mp hc_le
  -- Check interpolation identity: padicExp ((m + n * β) * c) = γ^m * α^n!
  have hexp_grid : ∀ m n : ℕ, padicExp p (((m : ℂ_[p]) + (n : ℂ_[p]) * β) * c) = γ ^ m * α ^ n := by
    intro m n
    have hmc : ‖(m : ℂ_[p]) * c‖ ≤ ((p : ℝ)⁻¹) ^ 2 := by
      have h1 : ‖c‖ ≤ ((p : ℝ)⁻¹) ^ 2 := (norm_principalUnitLog_le p hγ_bd).trans hγ_bd
      rw [norm_mul]
      calc ‖(m : ℂ_[p])‖ * ‖c‖ ≤ 1 * ((p : ℝ)⁻¹) ^ 2 :=
            mul_le_mul (norm_natCast_le_one p m) h1 (norm_nonneg _) zero_le_one
        _ = ((p : ℝ)⁻¹) ^ 2 := one_mul _
    have hnc : ‖(n : ℂ_[p]) * (β * c)‖ ≤ ((p : ℝ)⁻¹) ^ 2 := by
      have h1 : ‖β * c‖ ≤ ((p : ℝ)⁻¹) ^ 2 := by
        rw [← hlogα_eq]; exact (norm_principalUnitLog_le p hα_bd).trans hα_bd
      rw [norm_mul]
      calc ‖(n : ℂ_[p])‖ * ‖β * c‖ ≤ 1 * ((p : ℝ)⁻¹) ^ 2 :=
            mul_le_mul (norm_natCast_le_one p n) h1 (norm_nonneg _) zero_le_one
        _ = ((p : ℝ)⁻¹) ^ 2 := one_mul _
    have hadd : ((m : ℂ_[p]) + (n : ℂ_[p]) * β) * c = (m : ℂ_[p]) * c + (n : ℂ_[p]) * (β * c) := by ring
    rw [hadd, padicExp_add p hmc hnc,
        padicExp_nsmul p ((norm_principalUnitLog_le p hγ_bd).trans hγ_bd) m,
        padicExp_nsmul p (by rw [← hlogα_eq]; exact (norm_principalUnitLog_le p hα_bd).trans hα_bd) n,
        ← hlogα_eq, padicExp_principalUnitLog p hγ_bd, padicExp_principalUnitLog p hα_bd]
  -- Step 2: Common integer denominator D and finite Z-lattice for D*γ, D*α, D*β!
  obtain ⟨d₁, D₁, c₁₀, hd₁, hD₁, hmon₁⟩ := exists_int_monic_multiple p hγ_alg
  obtain ⟨d₂, D₂, c₂₀, hd₂, hD₂, hmon₂⟩ := exists_int_monic_multiple p hα_alg
  obtain ⟨d₃, D₃, c₃₀, hd₃, hD₃, hmon₃⟩ := exists_int_monic_multiple p halg
  obtain ⟨eβ, heβ⟩ : ∃ e : ℕ, ((p : ℝ)⁻¹) ^ e * ‖β‖ ≤ 1 := by
    by_cases hβ0 : ‖β‖ = 0
    · exact ⟨0, by simp [hβ0]⟩
    · have hβpos : 0 < ‖β‖ := lt_of_le_of_ne (norm_nonneg β) (Ne.symm hβ0)
      obtain ⟨e, he⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr hβpos) (inv_p_lt_one p)
      refine ⟨e, ?_⟩
      have := (mul_lt_mul_iff_of_pos_right hβpos).mpr he
      rw [inv_mul_cancel₀ hβpos.ne'] at this
      exact this.le
  let D : ℕ := p ^ eβ * D₁ * D₂ * D₃
  have hD_pos : 0 < D :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos (Fact.out : p.Prime).pos eβ) hD₁) hD₂) hD₃
  have hD_ne : (D : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  obtain ⟨c₁, hx₁_mon⟩ : ∃ c₁ : Fin d₁ → ℤ, ((D : ℂ_[p]) * γ) ^ d₁ =
      ∑ r : Fin d₁, (c₁ r : ℂ_[p]) * ((D : ℂ_[p]) * γ) ^ (r : ℕ) := by
    have hD_eq : D = (p ^ eβ * D₂ * D₃) * D₁ := by dsimp only [D]; ring
    rw [hD_eq]; exact int_monic_scale p hmon₁ _
  obtain ⟨c₂, hx₂_mon⟩ : ∃ c₂ : Fin d₂ → ℤ, ((D : ℂ_[p]) * α) ^ d₂ =
      ∑ r : Fin d₂, (c₂ r : ℂ_[p]) * ((D : ℂ_[p]) * α) ^ (r : ℕ) := by
    have hD_eq : D = (p ^ eβ * D₁ * D₃) * D₂ := by dsimp only [D]; ring
    rw [hD_eq]; exact int_monic_scale p hmon₂ _
  obtain ⟨c₃, hx₃_mon⟩ : ∃ c₃ : Fin d₃ → ℤ, ((D : ℂ_[p]) * β) ^ d₃ =
      ∑ r : Fin d₃, (c₃ r : ℂ_[p]) * ((D : ℂ_[p]) * β) ^ (r : ℕ) := by
    have hD_eq : D = (p ^ eβ * D₁ * D₂) * D₃ := rfl
    rw [hD_eq]; exact int_monic_scale p hmon₃ _
  let x₁ : ℂ_[p] := (D : ℂ_[p]) * γ
  let x₂ : ℂ_[p] := (D : ℂ_[p]) * α
  let x₃ : ℂ_[p] := (D : ℂ_[p]) * β
  have hx₁_norm : ‖x₁‖ ≤ 1 := by
    have hγ1 : ‖γ‖ = 1 := norm_eq_one_of_sub_one_lt_one p
      (lt_of_le_of_lt hγ_bd (by have := inv_p_lt_one p; nlinarith [inv_p_pos p]))
    rw [show x₁ = (D : ℂ_[p]) * γ from rfl, norm_mul, hγ1, mul_one]
    exact norm_natCast_le_one p D
  have hx₂_norm : ‖x₂‖ ≤ 1 := by
    have hα1 : ‖α‖ = 1 := norm_eq_one_of_sub_one_lt_one p
      (lt_of_le_of_lt hα_bd (by have := inv_p_lt_one p; nlinarith [inv_p_pos p]))
    rw [show x₂ = (D : ℂ_[p]) * α from rfl, norm_mul, hα1, mul_one]
    exact norm_natCast_le_one p D
  have hx₃_norm : ‖x₃‖ ≤ 1 := by
    have hD_fac : (D : ℂ_[p]) = (p : ℂ_[p]) ^ eβ * ((D₁ * D₂ * D₃ : ℕ) : ℂ_[p]) := by
      dsimp only [D]; push_cast; ring
    rw [show x₃ = (D : ℂ_[p]) * β from rfl, hD_fac, norm_mul, norm_mul, norm_pow, norm_p_cp p]
    calc ((p : ℝ)⁻¹) ^ eβ * ‖((D₁ * D₂ * D₃ : ℕ) : ℂ_[p])‖ * ‖β‖
        ≤ ((p : ℝ)⁻¹) ^ eβ * 1 * ‖β‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (norm_natCast_le_one p _) (by positivity)) (norm_nonneg _)
      _ = ((p : ℝ)⁻¹) ^ eβ * ‖β‖ := by rw [mul_one]
      _ ≤ 1 := heβ
  let M₁ : ℕ := 1 + ∑ r : Fin d₁, (c₁ r).natAbs
  let M₂ : ℕ := 1 + ∑ r : Fin d₂, (c₂ r).natAbs
  let M₃ : ℕ := 1 + ∑ r : Fin d₃, (c₃ r).natAbs
  let M_base : ℕ := max (max M₁ M₂) M₃
  have hMb1 : 1 ≤ M_base := le_trans (Nat.le_add_right 1 _) (le_trans (le_max_left M₁ M₂) (le_max_left _ _))
  let S := Fin d₁ × Fin d₂ × Fin d₃
  let Rlat : ℕ := Fintype.card S
  have hRlat_pos : 0 < Rlat := by
    dsimp only [Rlat, S]
    simp only [Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_pos hd₁ (Nat.mul_pos hd₂ hd₃)
  let gen : S → ℂ_[p] := fun s => x₁ ^ s.1.val * x₂ ^ s.2.1.val * x₃ ^ s.2.2.val
  let s0 : S := (⟨0, hd₁⟩, ⟨0, hd₂⟩, ⟨0, hd₃⟩)
  have hs0 : gen s0 = 1 := by simp [gen, s0]
  have hmon_span : ∀ a b k : ℕ, ∃ v : S → ℤ,
      x₁ ^ a * x₂ ^ b * x₃ ^ k = ∑ s : S, (v s : ℂ_[p]) * gen s ∧
      ∀ s : S, |v s| ≤ (M_base : ℤ) ^ (a + b + k) := by
    intro a b k
    obtain ⟨v₁, hv₁_eq, hv₁_bd⟩ := pow_in_span_bound p hd₁ hx₁_mon a
    obtain ⟨v₂, hv₂_eq, hv₂_bd⟩ := pow_in_span_bound p hd₂ hx₂_mon b
    obtain ⟨v₃, hv₃_eq, hv₃_bd⟩ := pow_in_span_bound p hd₃ hx₃_mon k
    refine ⟨fun s => v₁ s.1 * v₂ s.2.1 * v₃ s.2.2, ?_, fun s => ?_⟩
    · rw [hv₁_eq, hv₂_eq, hv₃_eq]
      calc (∑ r₁ : Fin d₁, (v₁ r₁ : ℂ_[p]) * x₁ ^ r₁.val) *
            (∑ r₂ : Fin d₂, (v₂ r₂ : ℂ_[p]) * x₂ ^ r₂.val) *
            (∑ r₃ : Fin d₃, (v₃ r₃ : ℂ_[p]) * x₃ ^ r₃.val)
          = ∑ r₁ : Fin d₁, ∑ r₂ : Fin d₂, ∑ r₃ : Fin d₃,
              ((v₁ r₁ * v₂ r₂ * v₃ r₃ : ℤ) : ℂ_[p]) * (x₁ ^ r₁.val * x₂ ^ r₂.val * x₃ ^ r₃.val) := by
            rw [mul_assoc, Finset.sum_mul]
            refine Finset.sum_congr rfl fun r₁ _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r₂ _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r₃ _ => by push_cast; ring
        _ = ∑ s : S, ((v₁ s.1 * v₂ s.2.1 * v₃ s.2.2 : ℤ) : ℂ_[p]) * gen s := by
            symm
            dsimp only [S]
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun r₁ _ => ?_
            rw [Fintype.sum_prod_type]
    · have h1 : (M₁ : ℤ) ≤ (M_base : ℤ) := by exact_mod_cast le_trans (le_max_left M₁ M₂) (le_max_left _ _)
      have h2 : (M₂ : ℤ) ≤ (M_base : ℤ) := by exact_mod_cast le_trans (le_max_right M₁ M₂) (le_max_left _ _)
      have h3 : (M₃ : ℤ) ≤ (M_base : ℤ) := by exact_mod_cast le_max_right (max M₁ M₂) M₃
      rw [abs_mul, abs_mul, pow_add, pow_add]
      exact mul_le_mul (mul_le_mul ((hv₁_bd s.1).trans (pow_le_pow_left₀ (Int.natCast_nonneg _) h1 a))
        ((hv₂_bd s.2.1).trans (pow_le_pow_left₀ (Int.natCast_nonneg _) h2 b)) (abs_nonneg _) (by positivity))
        ((hv₃_bd s.2.2).trans (pow_le_pow_left₀ (Int.natCast_nonneg _) h3 k)) (abs_nonneg _) (by positivity)
  -- For any ξ = ∑ u_s gen s with |u_s| <= Hξ, build integer mul-matrix M with |M s t| <= C_lat * Hξ
  let C_lat : ℕ := Rlat * M_base ^ (2 * (d₁ + d₂ + d₃))
  have hClat_pos : 1 ≤ C_lat := Nat.mul_pos hRlat_pos (pow_pos (by omega) _)
  have hmul_mat : ∀ (u : S → ℤ) (Hξ : ℕ), (∀ s, |u s| ≤ Hξ) →
      ∃ M : Matrix S S ℤ,
        (∀ s, (∑ t : S, (u t : ℂ_[p]) * gen t) * gen s = ∑ t : S, (M s t : ℂ_[p]) * gen t) ∧
        (∀ s t, |M s t| ≤ (C_lat * Hξ : ℕ)) := by
    intro u Hξ hu_bd
    have hprod_gen : ∀ t s : S, ∃ w : S → ℤ,
        gen t * gen s = ∑ r : S, (w r : ℂ_[p]) * gen r ∧
        ∀ r : S, |w r| ≤ (M_base : ℤ) ^ (2 * (d₁ + d₂ + d₃)) := by
      intro t s
      obtain ⟨w, hw_eq, hw_bd⟩ := hmon_span (t.1.val + s.1.val) (t.2.1.val + s.2.1.val) (t.2.2.val + s.2.2.val)
      refine ⟨w, ?_, fun r => (hw_bd r).trans ?_⟩
      · calc gen t * gen s
            = x₁ ^ (t.1.val + s.1.val) * x₂ ^ (t.2.1.val + s.2.1.val) * x₃ ^ (t.2.2.val + s.2.2.val) := by
              dsimp only [gen]; rw [pow_add, pow_add, pow_add]; ring
          _ = ∑ r : S, (w r : ℂ_[p]) * gen r := hw_eq
      · have hle : t.1.val + s.1.val + (t.2.1.val + s.2.1.val) + (t.2.2.val + s.2.2.val) ≤
            2 * (d₁ + d₂ + d₃) := by
          have := t.1.isLt; have := s.1.isLt
          have := t.2.1.isLt; have := s.2.1.isLt
          have := t.2.2.isLt; have := s.2.2.isLt
          omega
        exact pow_le_pow_right₀ (by exact_mod_cast hMb1) hle
    choose W hW_eq hW_bd using hprod_gen
    let M : Matrix S S ℤ := Matrix.of fun s r => ∑ t : S, u t * W t s r
    refine ⟨M, fun s => ?_, fun s r => ?_⟩
    · rw [Finset.sum_mul]
      calc ∑ t : S, (u t : ℂ_[p]) * gen t * gen s
          = ∑ t : S, (u t : ℂ_[p]) * ∑ r : S, (W t s r : ℂ_[p]) * gen r := by
            refine Finset.sum_congr rfl fun t _ => by rw [mul_assoc, hW_eq t s]
        _ = ∑ r : S, (∑ t : S, (u t : ℂ_[p]) * (W t s r : ℂ_[p])) * gen r := by
            simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
        _ = ∑ r : S, (M s r : ℂ_[p]) * gen r := by
            refine Finset.sum_congr rfl fun r _ => by simp [M, Int.cast_sum]
    · simp only [M, Matrix.of_apply]
      calc |∑ t : S, u t * W t s r|
          ≤ ∑ t : S, |u t * W t s r| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _t : S, (Hξ : ℤ) * (M_base : ℤ) ^ (2 * (d₁ + d₂ + d₃)) := by
            refine Finset.sum_le_sum fun t _ => ?_
            rw [abs_mul]
            exact mul_le_mul (hu_bd t) (hW_bd t s r) (abs_nonneg _) (Int.natCast_nonneg _)
        _ = ((C_lat * Hξ : ℕ) : ℤ) := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, C_lat, Rlat]
            push_cast; ring
  -- Helper: represent D^(L1 + 2*L2*B_grid) * (m + n*β)^i * γ^(j*m) * α^(j*n) in span of gen
  -- with bound ((2 * D * M_base) * (B_grid + 1)) ^ L1 * (D * M_base) ^ (2 * L2 * B_grid)
  let C_step : ℕ := 2 * D * M_base
  have hCstep_pos : 2 ≤ C_step := by
    calc 2 = 2 * 1 * 1 := by norm_num
      _ ≤ 2 * D * M_base := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hD_pos) hMb1
  have hterm_span : ∀ (L₁ L₂ B_grid i j m n : ℕ), i ≤ L₁ → j ≤ L₂ → m ≤ B_grid → n ≤ B_grid →
      ∃ v : S → ℤ,
        (D : ℂ_[p]) ^ (L₁ + 2 * L₂ * B_grid) * (((m : ℂ_[p]) + (n : ℂ_[p]) * β) ^ i * γ ^ (j * m) * α ^ (j * n)) =
          ∑ t : S, (v t : ℂ_[p]) * gen t ∧
        ∀ t : S, |v t| ≤ ((C_step * (B_grid + 1)) ^ L₁ * C_step ^ (2 * L₂ * B_grid) : ℕ) :=
    fun L₁ L₂ B_grid i j m n hi hj hm hn =>
      term_span_lemma p gen γ α β D M_base hD_pos hMb1 hmon_span L₁ L₂ B_grid i j m n hi hj hm hn
  exact schneider_core p γ α β c r R D C_lat C_step gen s0
    hrat hc_ne hr1 (le_max_right 1 ‖β‖) rfl hcR_bd hexp_grid
    hD_pos hRlat_pos hClat_pos hCstep_pos hs0 hx₁_norm hx₂_norm hx₃_norm
    hmul_mat hterm_span

end PadicHelpers

theorem solution_H2 : OMA.R_arxiv_2408_08178_R1_H2_R1.H2 := by
  intro p _ L t ht u hu hu_ne halg
  exact padic_gelfond_schneider p ht hu hu_ne halg

end OMA_Arxiv2408_H2

theorem OMA.solution : OMA.R_arxiv_2408_08178_R1_H2_R1.H2 :=
  OMA_Arxiv2408_H2.solution_H2
