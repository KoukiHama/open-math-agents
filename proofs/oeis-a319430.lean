import OMAStatements.S_oeis_a319430
import Mathlib

/-!
Proof for A319430 (Sloane's conjecture on the first differences of A003726).

Idea. Write g(j) = floor(6*2^j/7) (binary 110110... with j digits), the largest number below 2^j
without 111. Every number m without 111 can be written m = y*2^(j+1) + g(j) with y not ending
in 11; then the next number without 111 is (2y+1)*2^j, so the difference is 2^j - g(j) =
ceiling(2^j/7). The number of such numbers below 2^k is the tribonacci number A000073(k+3), and
the difference ceiling(2^k/7) appears for the first time just before 2^k.
-/

namespace OMA.P_oeis_a319430

open OMA.S_oeis_a319430
open Classical

lemma P_iff (m : ℕ) : NoThreeOnes m ↔ m % 8 ≠ 7 ∧ NoThreeOnes (m / 2) := by
  unfold NoThreeOnes
  refine Nat.and_forall_add_one.symm.trans (and_congr ?_ (by simp only [Nat.testBit_succ]))
  simp only [Nat.testBit_succ, Nat.testBit_zero, zero_add, decide_eq_true_eq]
  omega

lemma P_step {m q : ℕ} (h : m % 8 ≠ 7) (e : m / 2 = q) : NoThreeOnes m ↔ NoThreeOnes q := by
  rw [P_iff, e, and_iff_right h]

lemma P2 (x : ℕ) : NoThreeOnes (2 * x) ↔ NoThreeOnes x := P_step (by omega) (by omega)

lemma P41 (x : ℕ) : NoThreeOnes (2 * (2 * x) + 1) ↔ NoThreeOnes x :=
  (P_step (by omega) (by omega)).trans (P2 x)

lemma P83 (x : ℕ) : NoThreeOnes (2 * (2 * (2 * x) + 1) + 1) ↔ NoThreeOnes x :=
  (P_step (by omega) (by omega)).trans (P41 x)

lemma P4 {k : ℕ} (hk : k < 4) : NoThreeOnes k := fun i h => by
  have := Nat.ge_two_pow_of_testBit h.2.2
  rw [pow_add] at this
  have := Nat.one_le_two_pow (n := i)
  omega

lemma P_mul_pow {x : ℕ} (h : NoThreeOnes x) (j : ℕ) : NoThreeOnes (x * 2 ^ j) := by
  induction j with
  | zero => simpa
  | succ j ih => rwa [pow_succ', mul_left_comm, P2]

lemma P_div_pow {m : ℕ} (h : NoThreeOnes m) (j : ℕ) : NoThreeOnes (m / 2 ^ j) := fun i => by
  simpa only [Nat.testBit_div_two_pow, add_right_comm _ _ j] using h (i + j)

lemma P_mod_pow {m : ℕ} (h : NoThreeOnes m) (j : ℕ) : NoThreeOnes (m % 2 ^ j) := fun i hi => by
  simp only [Nat.testBit_mod_two_pow, Bool.and_eq_true] at hi
  exact h i ⟨hi.1.2, hi.2.1.2, hi.2.2.2⟩

lemma P_pow (k : ℕ) : NoThreeOnes (2 ^ k) := by
  simpa using P_mul_pow (P4 (k := 1) (by norm_num)) k

lemma hinf : (setOf NoThreeOnes).Infinite :=
  Set.infinite_of_injective_forall_mem (Nat.pow_right_injective le_rfl) P_pow

lemma bound (j : ℕ) : ∀ w < 2 ^ j, NoThreeOnes w → 7 * w + 3 ≤ 6 * 2 ^ j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro w hw hP
    rcases j with _ | _ | _ | k
    iterate 3 norm_num at hw ⊢; omega
    rw [show 2 ^ (k + 1 + 1 + 1) = 2 ^ k * 8 by ring] at hw ⊢
    have h7 := ((P_iff _).1 (P_div_pow hP k)).1
    have := Nat.div_lt_of_lt_mul hw
    have := Nat.mul_le_mul_left (2 ^ k) (show w / 2 ^ k ≤ 6 by omega)
    have := ih k (by omega) _ (Nat.mod_lt _ (Nat.two_pow_pos k)) (P_mod_pow hP k)
    have := Nat.div_add_mod w (2 ^ k)
    omega

lemma decomp (y j : ℕ) (hP : NoThreeOnes y) : ∃ j' y', y * 2 ^ (j + 1) + 6 * 2 ^ j / 7 =
    y' * 2 ^ (j' + 1) + 6 * 2 ^ j' / 7 ∧ y' % 4 ≠ 3 := by
  by_cases h : y % 4 = 3
  · have := ((P_iff y).1 hP).1
    obtain ⟨z, rfl⟩ : ∃ z, y = 2 * (2 * (2 * z) + 1) + 1 := ⟨y / 8, by omega⟩
    obtain ⟨j', y', h1, h2⟩ := decomp z (j + 3) ((P83 z).1 hP)
    refine ⟨j', y', ?_, h2⟩
    rw [← h1]
    simp only [pow_succ]
    ring_nf
    omega
  · exact ⟨j, y, rfl, h⟩
termination_by y

/-- ceiling(2^j/7) as a natural number expression. -/
def c (j : ℕ) : ℕ := 2 ^ j - 6 * 2 ^ j / 7

lemma step (n : ℕ) : ∃ j y, t (n + 1) = (2 * y + 1) * 2 ^ j ∧ a n = c j := by
  have hP : NoThreeOnes (t n) := Nat.nth_mem_of_infinite hinf n
  obtain ⟨i, hi⟩ : ∃ i, t n % 2 ^ (i + 1) = 6 * 2 ^ i / 7 := by
    have := ((P_iff _).1 hP).1
    rcases (show t n % 2 = 0 ∨ t n % 4 = 1 ∨ t n % 8 = 3 by omega) with h | h | h
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]
  obtain ⟨j, y, hm, hy⟩ := decomp _ i (P_div_pow hP (i + 1))
  rw [← hi, Nat.div_add_mod'] at hm
  have e : (2 * y + 1) * 2 ^ j = y * 2 ^ (j + 1) + 2 ^ j := by ring
  have e' := pow_succ' 2 j
  have := Nat.two_pow_pos j
  have hdiv : ∀ z, t n ≤ z → z < (2 * y + 1) * 2 ^ j → z / 2 ^ (j + 1) = y := fun z _ _ =>
    Nat.div_eq_of_lt_le (by omega) (by rw [add_one_mul]; omega)
  have hlt : t n < (2 * y + 1) * 2 ^ j := by omega
  have hy' : NoThreeOnes y := hdiv _ le_rfl hlt ▸ P_div_pow hP _
  have h1 : t (n + 1) = (2 * y + 1) * 2 ^ j := by
    rw [t, Nat.nth_eq_sInf]
    refine IsLeast.csInf_eq ⟨⟨P_mul_pow ((P_step (by omega) (by omega)).2 hy') j, fun k hk =>
      (Nat.nth_monotone hinf (Nat.le_of_lt_succ hk)).trans_lt hlt⟩, fun z hz => not_lt.1 fun h => ?_⟩
    have h2 : t n < z := hz.2 n n.lt_succ_self
    have h3 := Nat.div_add_mod' z (2 ^ (j + 1))
    rw [hdiv z h2.le h] at h3
    have := bound j (z % 2 ^ (j + 1)) (by omega) (P_mod_pow hz.1 _)
    omega
  refine ⟨j, y, h1, ?_⟩
  unfold a c
  omega

lemma ceil_eq (k : ℕ) : ⌈(2 : ℚ) ^ k / 7⌉₊ = c k := by
  have := Nat.two_pow_pos k
  have h : (c k - 1) * 7 < 2 ^ k ∧ 2 ^ k ≤ c k * 7 := by unfold c; omega
  rw [Nat.ceil_eq_iff (by omega : c k ≠ 0), lt_div_iff₀ (by norm_num), div_le_iff₀ (by norm_num)]
  exact_mod_cast h

lemma c_lt {j k : ℕ} (hk : 3 ≤ k) (hjk : j < k) : c j < c k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h : c j ≤ c (d + 2) :=
    monotone_nat_of_le_succ (f := c) (fun i => by unfold c; rw [pow_succ]; omega) (by omega)
  refine h.trans_lt ?_
  rcases d with _ | d
  · decide
  have := Nat.two_pow_pos d
  unfold c
  simp only [pow_succ]
  omega

/-- The number of terms below 2^k. -/
noncomputable def T (k : ℕ) : ℕ := Nat.count NoThreeOnes (2 ^ k)

lemma t_T (k : ℕ) : t (T k) = 2 ^ k :=
  Nat.nth_count (P_pow k)

lemma split (q : ℕ → Prop) [DecidablePred q] (n : ℕ) :
    Nat.count q (2 * n) = Nat.count (fun x => q (2 * x)) n + Nat.count (fun x => q (2 * x + 1)) n := by
  induction n with
  | zero => simp
  | succ n ih => simp only [Nat.mul_succ, Nat.count_succ, ih]; omega

lemma T_rec (k : ℕ) : T (k + 3) = T (k + 2) + T (k + 1) + T k := by
  have h (x) : NoThreeOnes (2 * (2 * (2 * x + 1) + 1) + 1) ↔ False :=
    iff_false_intro fun h => ((P_iff _).1 h).1 (by omega)
  simp only [T, pow_succ', split, P2, P41, P83, h, Nat.count_false]
  ring

lemma T_trib : ∀ k, T k = trib (k + 3)
  | 0 | 1 | 2 => Nat.count_iff_forall.2 fun _ _ => P4 (by omega)
  | k + 3 => by rw [T_rec, T_trib k, T_trib (k + 1), T_trib (k + 2)]; rfl

lemma a_T (k : ℕ) : a (T k - 1) = c k := by
  obtain ⟨j, y, hnext, ha⟩ := step (T k - 1)
  have hT : 0 < T k := Nat.zero_lt_of_lt (Nat.count_strict_mono (P4 (by norm_num)) (Nat.two_pow_pos k))
  rw [Nat.sub_add_cancel hT, t_T] at hnext
  have hjk : j ≤ k :=
    (Nat.pow_dvd_pow_iff_le_right one_lt_two).1 ⟨2 * y + 1, by rw [hnext, mul_comm]⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
  rw [pow_add, mul_comm] at hnext
  have h2 := Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos j) hnext
  rcases d with _ | d
  · exact ha
  · rw [pow_succ] at h2; omega

/-- The claimed record positions. -/
def R (n : ℕ) : Prop := n = 0 ∨ ∃ j : ℕ, 6 ≤ j ∧ n + 1 = trib j

lemma first_R (n : ℕ) (h : ∀ m < n, a m ≠ a n) : R n := by
  rcases n.eq_zero_or_pos with hn | hn
  · exact Or.inl hn
  obtain ⟨j, y, hnext, ha⟩ := step n
  have hj : 3 ≤ j := by
    by_contra hcon
    have := a_T 0
    rw [T_trib] at this
    exact h 0 hn (this.trans (by rw [ha]; interval_cases j <;> rfl))
  refine Or.inr ⟨j + 3, by omega, ?_⟩
  rw [← T_trib]
  have : t (T j) ≤ t (n + 1) := by
    rw [t_T, hnext]
    exact Nat.le_mul_of_pos_left _ (by omega)
  have := (Nat.nth_le_nth hinf).1 this
  have : ¬ T j - 1 < n := fun hlt => h _ hlt (by rw [a_T, ha])
  omega

lemma R_record (n : ℕ) (h : R n) : ∀ m < n, a m < a n := by
  intro m hm
  rcases h with rfl | ⟨j, hj, hn⟩
  · omega
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ j by omega)
  rw [← T_trib] at hn
  obtain ⟨j', y, hnext, ha⟩ := step m
  rw [ha, show n = T k - 1 by omega, a_T]
  have h1 : t (m + 1) < t (T k) := Nat.nth_strictMono hinf (by omega)
  rw [t_T, hnext] at h1
  exact c_lt (by omega) ((Nat.pow_lt_pow_iff_right one_lt_two).1
    (lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by omega)) h1))

end OMA.P_oeis_a319430

open OMA.P_oeis_a319430 in
theorem OMA.solution : type_of% @OMA.S_oeis_a319430.main := by
  refine ⟨fun n => ?_, fun k => ⟨T k - 1, by rw [a_T, ceil_eq]⟩, fun n => ?_, fun n => ?_⟩
  · obtain ⟨j, y, _, ha⟩ := step n
    exact ⟨j, by rw [ha, ceil_eq]⟩
  · exact ⟨fun h => R_record n (first_R n h), fun h m hm => (h m hm).ne⟩
  · exact ⟨fun h => first_R n fun m hm => (h m hm).ne, R_record n⟩
