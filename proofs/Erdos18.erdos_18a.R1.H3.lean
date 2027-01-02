import OMAReductions.R_Erdos18_erdos_18a_R1

/-!
# Proof of `Erdos18.erdos_18a.R1.H3`

Given short representations of all integers `< 2 ^ T` as sums of at most
`C * (Nat.log 2 T + 1) ^ 6` distinct divisors of `(4 * T)!` for all sufficiently
large `T`, we prove that for all sufficiently large `n`, every `1 ≤ R ≤ n!` is a
sum of at most `K < (Real.log (Real.log (n! : ℝ))) ^ (9 : ℝ)` distinct divisors
of `n!`.

Method:
1. For bounded `n`, `n!` is practical, and a set of divisors of `n!` has at most
   `n!` elements, which is bounded by a constant.
2. For large `n`, set `T = n / 8` and `s = T / (Nat.log 2 n + 1)`. Steps of length
   at most `s` from `4 * T` to `n` give radix bases `m! / (4 * T)!` whose ratios are
   at most `n ^ s < 2 ^ T`. Peeling digits via the hypothesis on `T` writes any
   `r < n! / (4 * T)!` as a sum of `O(C * (log n)^7)` distinct divisors of `n!`.
3. Recursing on the quotient `R / (n! / (4 * T)!) ≤ (4 * T)!` halves `n` at each
   level, giving `O(C * (log n)^8)` distinct divisors of `n!` (plus a constant),
   which is less than `(log (log (n!))) ^ 9` for all large `n`.
-/

namespace OMA.P_Erdos18_erdos_18a_R1_H3

open Filter Finset Real
open scoped Nat

/-- One radix step: digits of `R / B` on divisors of `a`, together with a
representation of `R % B`, represent `R` by distinct divisors of `N`. -/
lemma combine {a B N R : ℕ} {D E : Finset ℕ} (hN : N ≠ 0) (hB : 0 < B) (haB : a * B ∣ N)
    (hD : D ⊆ a.divisors) (hE : E ⊆ N.divisors) (hDs : D.sum id = R / B)
    (hEs : E.sum id = R % B) :
    ∃ F : Finset ℕ, F ⊆ N.divisors ∧ F.sum id = R ∧ F.card ≤ E.card + D.card := by
  have hdisj : Disjoint E (D.image (· * B)) := by
    simp only [disjoint_left, mem_image]
    rintro _ hy ⟨u, hu, rfl⟩
    have h1 := Nat.le_mul_of_pos_left B (Nat.pos_of_mem_divisors (hD hu))
    have h2 := single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hy
    rw [hEs] at h2
    exact (h2.trans_lt (Nat.mod_lt R hB)).not_ge h1
  refine ⟨E ∪ D.image (· * B), union_subset hE (image_subset_iff.2 fun u hu => Nat.mem_divisors.2
    ⟨(mul_dvd_mul_right (Nat.dvd_of_mem_divisors (hD hu)) B).trans haB, hN⟩), ?_,
    (card_union_of_disjoint hdisj).trans_le (Nat.add_le_add_left card_image_le _)⟩
  rw [sum_union hdisj, sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right hB h), hEs]
  simp only [id, ← sum_mul] at hDs ⊢
  rw [hDs, Nat.mod_add_div']

/-- Combined recursive representation bound for all `n` and `R ≤ n!`. -/
lemma rep_factorial_poly {C T₀ : ℕ} (hT₀ : 16 ≤ T₀)
    (hrep : ∀ T ≥ T₀, ∀ q < 2 ^ T, ∃ D : Finset ℕ,
      D ⊆ (4 * T)!.divisors ∧ D.sum id = q ∧ D.card ≤ C * (Nat.log 2 T + 1) ^ 6)
    (n : ℕ) : ∀ R ≤ n !, ∃ D : Finset ℕ,
      D ⊆ (n !).divisors ∧ D.sum id = R ∧
      D.card ≤ (8 * T₀)! + 16 * C * (Nat.log 2 n + 1) ^ 8 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro R hR
    by_cases hsmall : n < 8 * T₀
    · obtain ⟨D, hsub, hsum⟩ := Erdos18.factorial_isPractical n R hR
      rw [coe_subset] at hsub
      exact ⟨D, hsub, hsum.symm, le_add_right ((card_le_card hsub).trans
        ((Nat.card_divisors_le_self _).trans (Nat.factorial_le hsmall.le)))⟩
    set T := n / 8 with hT
    set x := Nat.log 2 n with hx
    set s := T / (x + 1) with hs
    obtain ⟨j, hj⟩ : ∃ j, x = 7 + j := Nat.exists_eq_add_of_le
      (Nat.le_log_of_pow_le one_lt_two (show 2 ^ 7 ≤ n by omega))
    have hs1 : 0 < s := by
      refine Nat.div_pos ?_ x.succ_pos
      have := Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
      rw [← hx, hj, pow_add] at this
      have := j.lt_two_pow_self
      omega
    have hpow : n ^ s < 2 ^ T := by
      refine (Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self one_lt_two n) hs1.ne').trans_le ?_
      rw [← pow_mul]
      exact Nat.pow_le_pow_right two_pos (Nat.mul_div_le _ _)
    have peel : ∀ k m r : ℕ, m ≤ 4 * T + k * s → 4 * T ≤ m → m ≤ n → r < m ! / (4 * T)! →
        ∃ D : Finset ℕ, D ⊆ (m !).divisors ∧ D.sum id = r ∧
          D.card ≤ k * (C * (Nat.log 2 T + 1) ^ 6) := by
      intro k
      induction k with
      | zero =>
        intro m r _ _ _ hr
        obtain rfl : m = 4 * T := by omega
        rw [Nat.div_self (Nat.factorial_pos _), Nat.lt_one_iff] at hr
        exact ⟨∅, by simp [hr]⟩
      | succ k ih =>
        intro m r h1 _ _ hr
        rw [add_one_mul] at h1
        set m' := max (4 * T) (m - s) with hm
        have hle : m' ≤ m := by omega
        have hd : (4 * T)! ∣ m' ! := Nat.factorial_dvd_factorial (by omega)
        have hd' : m' ! ∣ m ! := Nat.factorial_dvd_factorial hle
        have hB : 0 < m' ! / (4 * T)! :=
          Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos _) hd) (Nat.factorial_pos _)
        have hQ : m ! / m' ! < 2 ^ T := by
          rw [← Nat.sub_sub_self hle, ← Nat.descFactorial_eq_div (Nat.sub_le _ _)]
          exact ((Nat.descFactorial_le_pow _ _).trans ((Nat.pow_le_pow_left ‹m ≤ n› _).trans
            (Nat.pow_le_pow_right (by omega) (by omega)))).trans_lt hpow
        obtain ⟨D, hD, hDs, hDc⟩ := hrep T (by omega) (r / (m' ! / (4 * T)!))
          ((Nat.div_lt_of_lt_mul
            (by rwa [← Nat.mul_div_right_comm hd, Nat.mul_div_cancel' hd'])).trans hQ)
        obtain ⟨E, hE, hEs, hEc⟩ := ih m' (r % (m' ! / (4 * T)!)) (by omega) (by omega) (by omega)
          (Nat.mod_lt _ hB)
        obtain ⟨F, hF, hFs, hFc⟩ := combine m.factorial_ne_zero hB
          (by rwa [Nat.mul_div_cancel' hd]) hD
          (hE.trans (Nat.divisors_subset_of_dvd m.factorial_ne_zero hd')) hDs hEs
        exact ⟨F, hF, hFs, by linarith⟩
    have h4 : (4 * T)! ∣ n ! := Nat.factorial_dvd_factorial (by omega)
    have hB : 0 < n ! / (4 * T)! :=
      Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos _) h4) (Nat.factorial_pos _)
    obtain ⟨D, hD, hDs, hDc⟩ := ih (4 * T) (by omega) (R / (n ! / (4 * T)!))
      (Nat.div_le_of_le_mul (by rwa [Nat.div_mul_cancel h4]))
    have hn : n ≤ 4 * T + 16 * (x + 1) * s := by
      have : T < (x + 1) * (s + 1) := Nat.lt_mul_div_succ T x.succ_pos
      have := Nat.le_mul_of_pos_right (x + 1) hs1
      linarith [show n ≤ 8 * T + 7 by omega]
    obtain ⟨E, hE, hEs, hEc⟩ := peel _ n (R % (n ! / (4 * T)!)) hn (by omega) le_rfl
      (Nat.mod_lt _ hB)
    obtain ⟨F, hF, hFs, hFc⟩ := combine n.factorial_ne_zero hB
      (by rw [Nat.mul_div_cancel' h4]) hD hE hDs hEs
    refine ⟨F, hF, hFs, hFc.trans ?_⟩
    have h1 : Nat.log 2 (4 * T) + 1 ≤ x := by
      have := Nat.log_mono_right (b := 2) (show 4 * T ≤ n / 2 by omega)
      rw [Nat.log_div_base] at this
      omega
    have h2 : Nat.log 2 T ≤ x := Nat.log_mono_right (by omega)
    have h3 : x ^ 8 + (x + 1) ^ 7 ≤ (x + 1) ^ 8 := by
      linarith [Nat.mul_le_mul_left x (Nat.pow_le_pow_left x.le_succ 7)]
    calc E.card + D.card
        ≤ 16 * (x + 1) * (C * (x + 1) ^ 6) + ((8 * T₀)! + 16 * C * x ^ 8) := by
          refine add_le_add (hEc.trans ?_) (hDc.trans ?_) <;> gcongr
      _ = (8 * T₀)! + 16 * C * (x ^ 8 + (x + 1) ^ 7) := by ring
      _ ≤ _ := by gcongr

/-- Asymptotic comparison: for any constants `A, B`, eventually
`A + B * (Nat.log 2 n + 1) ^ 8 < (Real.log (Real.log (n! : ℝ))) ^ (9 : ℝ)`. -/
lemma poly_log_lt (A B : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      ((A + B * (Nat.log 2 n + 1) ^ 8 : ℕ) : ℝ) < log (log (n ! : ℝ)) ^ (9 : ℝ) := by
  filter_upwards [eventually_ge_atTop 16, (tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop).eventually_gt_atTop (512 * (A + B * 3 ^ 8) + 4 : ℝ)] with n hn h
  dsimp at h
  have := log_two_gt_d9
  have := log_two_lt_d9
  have hA : (0 : ℝ) ≤ A + B * 3 ^ 8 := by positivity
  have h1 : (1 : ℝ) ≤ log n := by linarith
  have hlog : (Nat.log 2 n : ℝ) + 1 ≤ 3 * log n := by
    have := log_le_log (by positivity) (show (2 : ℝ) ^ Nat.log 2 n ≤ n by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega))
    rw [log_pow] at this
    nlinarith
  have hfac : log n / 2 ≤ log (log n !) := by
    have := log_le_log (by positivity) (show (2 : ℝ) ^ (n - 1) ≤ (n !) by
      exact_mod_cast (by simpa [show 1 + (n - 1) = n by omega] using
        Nat.factorial_mul_pow_le_factorial (m := 1) (n := n - 1) : 2 ^ (n - 1) ≤ n !))
    rw [log_pow, Nat.cast_pred (by omega)] at this
    have : (16 : ℝ) ≤ n := by exact_mod_cast hn
    have := log_le_log (by positivity) (show (n : ℝ) / 2 ≤ log n ! by nlinarith)
    rw [log_div (by positivity) two_ne_zero] at this
    linarith
  calc _ ≤ (A + B * 3 ^ 8) * log n ^ 8 := by
        push_cast
        have := pow_le_pow_left₀ (by positivity) hlog 8
        have := one_le_pow₀ h1 (n := 8)
        nlinarith
    _ < log n / 512 * log n ^ 8 :=
        mul_lt_mul_of_pos_right (by linarith) (pow_pos (by linarith) _)
    _ = (log n / 2) ^ 9 := by ring
    _ ≤ _ := by rw [rpow_ofNat]; gcongr

end OMA.P_Erdos18_erdos_18a_R1_H3

theorem OMA.solution : OMA.R_Erdos18_erdos_18a_R1.H3 := by
  rintro ⟨C, hT⟩
  obtain ⟨T₁, hT₁⟩ := Filter.eventually_atTop.mp hT
  filter_upwards [OMA.P_Erdos18_erdos_18a_R1_H3.poly_log_lt
    (8 * max T₁ 16).factorial (16 * C)] with n hn
  exact ⟨_, hn, fun R _ hR => OMA.P_Erdos18_erdos_18a_R1_H3.rep_factorial_poly (le_max_right T₁ 16)
    (fun T h => hT₁ T ((le_max_left _ _).trans h)) n R hR⟩
