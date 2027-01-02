import OMAStatements.S_oeis_a238776

-- Reduction oeis-a238776.R1 of A238776: Primes p with prime(p) - p + 1 and prime(q) - q + 1 both prime, where q = prime(2*pi(p)+1) with pi(.) given by A000720.
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a238776_R1

open OMA.S_oeis_a238776
open Finset

/- For positive ranks j, test F at j and 2j+1. R k keeps both values when
   their least prime divisors exceed their respective k-th roots.
   Write S = R 3 and B = R 4 ∖ R 3, suppressing the prefix length.

   A composite value in S has a divisor d with 1/3 < log d / log a ≤ 1/2.
   Its weight is at least 2/9. Counting a failure twice is harmless.
   If G counts prime pairs in S and L and R are the two sums of weights,
      2 (4 |S| - 5 |B|) ≤ 8 G + (36 L - 5 |B|) + (36 R - 5 |B|).
   The last two differences receive zero contribution from prime pairs.
   Only their upper bounds are needed, with arbitrary constant errors. -/

/-- The excess of four times the survivor count over five times the discarded count is unbounded. -/
def H1 : Prop :=
  let F (j : ℕ) := pr (pr j) - pr j + 1
  let R (k N : ℕ) := (Icc 1 N).filter fun j =>
    F j < (F j).minFac ^ k ∧ F (2 * j + 1) < (F (2 * j + 1)).minFac ^ k
  let B (N : ℕ) := R 4 N \ R 3 N
  ∀ M : ℕ, ∃ N : ℕ, 5 * (B N).card + M < 4 * (R 3 N).card

/-- Upper bound on the divisor moment in the first coordinate, up to a bounded error. -/
def H2 : Prop :=
  let F (j : ℕ) := pr (pr j) - pr j + 1
  let R (k N : ℕ) := (Icc 1 N).filter fun j =>
    F j < (F j).minFac ^ k ∧ F (2 * j + 1) < (F (2 * j + 1)).minFac ^ k
  let B (N : ℕ) := R 4 N \ R 3 N
  let W := fun a : ℕ => ∑ d ∈ a.divisors.filter (fun d => 1 < d ∧ d ^ 2 ≤ a),
      (Real.log d / Real.log a) * (1 - Real.log d / Real.log a)
  ∃ C : ℕ, ∀ N : ℕ, 36 * (∑ j ∈ R 3 N, W (F j)) ≤ 5 * ((B N).card : ℝ) + C

/-- Upper bound on the divisor moment in the second coordinate, up to a bounded error. -/
def H3 : Prop :=
  let F (j : ℕ) := pr (pr j) - pr j + 1
  let R (k N : ℕ) := (Icc 1 N).filter fun j =>
    F j < (F j).minFac ^ k ∧ F (2 * j + 1) < (F (2 * j + 1)).minFac ^ k
  let B (N : ℕ) := R 4 N \ R 3 N
  let W := fun a : ℕ => ∑ d ∈ a.divisors.filter (fun d => 1 < d ∧ d ^ 2 ≤ a),
      (Real.log d / Real.log a) * (1 - Real.log d / Real.log a)
  ∃ C : ℕ, ∀ N : ℕ, 36 * (∑ j ∈ R 3 N, W (F (2 * j + 1))) ≤ 5 * ((B N).card : ℝ) + C

lemma rank_pr (j : ℕ) (hj : 0 < j) : Nat.primeCounting (pr j) = j := by
  unfold Nat.primeCounting Nat.primeCounting' pr
  rw [Nat.count_succ, Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime,
    if_pos (Nat.prime_nth_prime _)]
  omega

lemma prime_index (p : ℕ) (hp : p.Prime) :
    0 < Nat.primeCounting p ∧ pr (Nat.primeCounting p) = p := by
  unfold Nat.primeCounting Nat.primeCounting' pr
  rw [Nat.count_succ, if_pos hp, Nat.add_sub_cancel, Nat.nth_count hp]
  exact ⟨Nat.succ_pos _, rfl⟩

lemma index_lt (j : ℕ) : j < pr j := by
  unfold pr
  have := Nat.add_two_le_nth_prime (j - 1)
  omega

lemma shift_two (p : ℕ) : 2 ≤ pr p - p + 1 := by
  have := index_lt p
  omega

/-- Exact transfer between primes and positive ranks, in both directions. -/
lemma rank_iff :
    Set.Infinite {p : ℕ | p.Prime ∧ (pr p - p + 1).Prime ∧
       (pr (pr (2 * Nat.primeCounting p + 1)) - pr (2 * Nat.primeCounting p + 1) + 1).Prime} ↔
    ∀ n : ℕ, ∃ j > n, (pr (pr j) - pr j + 1).Prime ∧
       (pr (pr (2 * j + 1)) - pr (2 * j + 1) + 1).Prime := by
  rw [Set.infinite_iff_exists_gt]
  constructor
  · intro h n
    obtain ⟨p, ⟨hp, ha, hb⟩, hbig⟩ := h (pr (n + 1))
    have hpi := Nat.monotone_primeCounting hbig.le
    rw [rank_pr _ (Nat.succ_pos _)] at hpi
    refine ⟨Nat.primeCounting p, hpi, ?_, hb⟩
    rw [(prime_index p hp).2]
    exact ha
  · intro h n
    obtain ⟨j, hj, ha, hb⟩ := h n
    refine ⟨pr j, ⟨Nat.prime_nth_prime _, ha, ?_⟩, hj.trans (index_lt j)⟩
    rw [rank_pr _ (by omega)]
    exact hb

lemma factor_score (a d : ℕ) (ha : 2 ≤ a) (hd : 0 < d) (h : d ^ 2 ≤ a) :
    0 ≤ (Real.log d / Real.log a) * (1 - Real.log d / Real.log a) ∧
    (a < d ^ 3 → 2 ≤ 9 * ((Real.log d / Real.log a) * (1 - Real.log d / Real.log a))) := by
  have la : 0 < Real.log a := Real.log_pos (by exact_mod_cast (show 1 < a by omega))
  have ld : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast (show 1 ≤ d by omega))
  have h2 : Real.log ((d : ℝ) ^ 2) ≤ Real.log a :=
    Real.log_le_log (by positivity) (by exact_mod_cast h)
  rw [Real.log_pow] at h2
  norm_num at h2
  have hlo := div_nonneg ld la.le
  have hhi : Real.log d / Real.log a ≤ (1 : ℝ) / 2 := by
    apply (div_le_iff₀ la).mpr
    linarith
  refine ⟨mul_nonneg hlo (by linarith), ?_⟩
  intro h3
  have hh : Real.log a < Real.log ((d : ℝ) ^ 3) :=
    Real.log_lt_log (by positivity) (by exact_mod_cast h3)
  rw [Real.log_pow] at hh
  norm_num at hh
  have hthird : (1 : ℝ) / 3 ≤ Real.log d / Real.log a := by
    apply (le_div_iff₀ la).mpr
    linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hthird)
    (show 0 ≤ 2 / 3 - Real.log d / Real.log a by linarith)]

/-- The least factor alone pays the required weight for a composite, including a square. -/
lemma divisor_loss (a : ℕ) (ha : 2 ≤ a) (hr : a < a.minFac ^ 3) :
    let W := fun a : ℕ => ∑ d ∈ a.divisors.filter (fun d => 1 < d ∧ d ^ 2 ≤ a),
      (Real.log d / Real.log a) * (1 - Real.log d / Real.log a)
    0 ≤ W a ∧ (¬ a.Prime → 2 ≤ 9 * W a) := by
  let f (d : ℕ) := (Real.log d / Real.log a) * (1 - Real.log d / Real.log a)
  let ds := a.divisors.filter (fun d => 1 < d ∧ d ^ 2 ≤ a)
  have hpos : ∀ d ∈ ds, 0 ≤ f d := by
    intro d hd
    obtain ⟨hdv, _, hsq⟩ := Finset.mem_filter.mp hd
    exact (factor_score a d ha (Nat.pos_of_mem_divisors hdv) hsq).1
  refine ⟨Finset.sum_nonneg hpos, ?_⟩
  intro hn
  have hsq := Nat.minFac_sq_le_self (show 0 < a by omega) hn
  have hd : a.minFac ∈ ds := Finset.mem_filter.mpr
    ⟨Nat.mem_divisors.mpr ⟨Nat.minFac_dvd a, by omega⟩, (Nat.minFac_prime (show a ≠ 1 by omega)).one_lt, hsq⟩
  have lo := (factor_score a _ ha (Nat.minFac_pos a) hsq).2 hr
  exact lo.trans (mul_le_mul_of_nonneg_left (Finset.single_le_sum hpos hd) (by norm_num))

/-- A finite lower bound for simultaneous hits valid for any two sequences. -/
lemma sifted_pair_bound (s : Finset ℕ) (a b : ℕ → ℕ)
    (hs : ∀ j ∈ s, 2 ≤ a j ∧ 2 ≤ b j ∧ a j < (a j).minFac ^ 3 ∧ b j < (b j).minFac ^ 3) :
    let W := fun a : ℕ => ∑ d ∈ a.divisors.filter (fun d => 1 < d ∧ d ^ 2 ≤ a),
      (Real.log d / Real.log a) * (1 - Real.log d / Real.log a)
    2 * (s.card : ℝ) ≤ 2 * ((s.filter (fun j => (a j).Prime ∧ (b j).Prime)).card : ℝ)
      + 9 * ((∑ j ∈ s, W (a j)) + ∑ j ∈ s, W (b j)) := by
  intro W
  have h : ∀ j ∈ s, (2 : ℝ) ≤
      (if (a j).Prime ∧ (b j).Prime then (2 : ℝ) else 0) + 9 * (W (a j) + W (b j)) := by
    intro j hj
    obtain ⟨ha, hb, hca, hcb⟩ := hs j hj
    have la : 0 ≤ W (a j) ∧ (¬ (a j).Prime → 2 ≤ 9 * W (a j)) :=
      divisor_loss _ ha hca
    have lb : 0 ≤ W (b j) ∧ (¬ (b j).Prime → 2 ≤ 9 * W (b j)) :=
      divisor_loss _ hb hcb
    split
    · linarith [la.1, lb.1]
    · rename_i hn
      rcases not_and_or.mp hn with hna | hnb
      · linarith [la.2 hna, lb.1]
      · linarith [la.1, lb.2 hnb]
  have k := Finset.sum_le_sum h
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul] at k
  linarith

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a238776.main := by
  intro h₁ h₂ h₃
  let F (j : ℕ) := pr (pr j) - pr j + 1
  let R (k N : ℕ) := (Icc 1 N).filter fun j =>
    F j < (F j).minFac ^ k ∧ F (2 * j + 1) < (F (2 * j + 1)).minFac ^ k
  let B (N : ℕ) := R 4 N \ R 3 N
  let W := fun a : ℕ => ∑ d ∈ a.divisors.filter (fun d => 1 < d ∧ d ^ 2 ≤ a),
      (Real.log d / Real.log a) * (1 - Real.log d / Real.log a)
  obtain ⟨C, hC⟩ := h₂
  obtain ⟨D, hD⟩ := h₃
  apply rank_iff.mpr
  intro m
  obtain ⟨N, hN⟩ := h₁ (4 * m + (C + D))
  let good := (R 3 N).filter fun j => (F j).Prime ∧ (F (2 * j + 1)).Prime
  have c : 36 * (∑ j ∈ R 3 N, W (F j)) ≤ 5 * ((B N).card : ℝ) + C := hC N
  have d : 36 * (∑ j ∈ R 3 N, W (F (2 * j + 1))) ≤ 5 * ((B N).card : ℝ) + D := hD N
  have mass : 2 * ((R 3 N).card : ℝ) ≤ 2 * (good.card : ℝ)
      + 9 * ((∑ j ∈ R 3 N, W (F j)) + ∑ j ∈ R 3 N, W (F (2 * j + 1))) := by
    apply sifted_pair_bound (R 3 N) F (fun j => F (2 * j + 1))
    intro j hj
    exact ⟨shift_two _, shift_two _, (Finset.mem_filter.mp hj).2⟩
  have large : m < good.card := by
    have e : 5 * ((B N).card : ℝ) + (4 * (m : ℝ) + ((C : ℝ) + D)) <
        4 * ((R 3 N).card : ℝ) := by exact_mod_cast hN
    have h : (m : ℝ) < good.card := by
      linarith only [e, c, d, mass, Nat.cast_nonneg (α := ℝ) C, Nat.cast_nonneg (α := ℝ) D]
    exact_mod_cast h
  have outside : ¬ good ⊆ Icc 1 m := by
    intro sub
    have size := Finset.card_le_card sub
    rw [Nat.card_Icc] at size
    omega
  obtain ⟨j, hj, hnj⟩ := Finset.not_subset.mp outside
  obtain ⟨hjR, prime_pair⟩ := Finset.mem_filter.mp hj
  have lo := (Finset.mem_Icc.mp (Finset.mem_filter.mp hjR).1).1
  exact ⟨j, lt_of_not_ge fun h => hnj (Finset.mem_Icc.mpr ⟨lo, h⟩), prime_pair⟩

end OMA.R_oeis_a238776_R1
