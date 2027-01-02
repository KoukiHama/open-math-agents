import OMAStatements.S_mo_433031_c2
import Mathlib

namespace W2_433031

open OMA.S_mo_433031_c2

lemma prime_pr (i : ℕ) : (pr i).Prime := Nat.prime_nth_prime i

lemma pr_strictMono : StrictMono pr := Nat.nth_strictMono Nat.infinite_setOfPred_prime

lemma two_le_pr (i : ℕ) : 2 ≤ pr i := (prime_pr i).two_le

lemma prod_pos (n : ℕ) : 0 < ∏ i ∈ Finset.range n, pr i :=
  Finset.prod_pos fun i _ => (prime_pr i).pos

lemma pr_dvd_prod {i n : ℕ} (h : i < n) : pr i ∣ ∏ j ∈ Finset.range n, pr j :=
  Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr h)

/-- If `d ≥ 2` divides `N > 0` then `N - 1` has residue `d - 1` modulo `d`. -/
lemma sub_one_mod_of_dvd {N d : ℕ} (hd : 2 ≤ d) (hdvd : d ∣ N) (hN : 0 < N) :
    (N - 1) % d = d - 1 := by
  obtain ⟨k, rfl⟩ := hdvd
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simp at hN
    · exact h
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hrw : d * (k' + 1) - 1 = d * k' + (d - 1) := by
    have : d * (k' + 1) = d * k' + d := by ring
    omega
  rw [hrw, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

/-- Every `b` with pairwise distinct residues at the first `n` primes has at least `n - 1`. -/
lemma card_bound {n b : ℕ} (h : DistinctResidues n b) : n ≤ b + 1 := by
  have hmaps : ∀ i ∈ Finset.range n, b % pr i ∈ Finset.range (b + 1) := by
    intro i _
    exact Finset.mem_range.mpr (by have := Nat.mod_le b (pr i); omega)
  have hinj : ∀ i ∈ Finset.range n, ∀ j ∈ Finset.range n,
      b % pr i = b % pr j → i = j := by
    intro i hi j hj hij
    exact h i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) hij
  have := Finset.card_le_card_of_injOn (fun i => b % pr i) hmaps hinj
  simpa using this

/-- For `n ≥ 2`, distinct residues force `b` to be at least the second largest prime used. -/
lemma lower_bound {n b : ℕ} (hn : 2 ≤ n) (h : DistinctResidues n b) : pr (n - 2) ≤ b := by
  by_contra hlt
  push Not at hlt
  have h1 : n - 2 < n := by omega
  have h2 : n - 1 < n := by omega
  have hmono : pr (n - 2) < pr (n - 1) := pr_strictMono (by omega)
  have e1 : b % pr (n - 2) = b := Nat.mod_eq_of_lt hlt
  have e2 : b % pr (n - 1) = b := Nat.mod_eq_of_lt (by omega)
  have := h (n - 2) h1 (n - 1) h2 (by rw [e1, e2])
  omega

lemma dr_succ_iff {n b : ℕ} :
    DistinctResidues (n + 1) b ↔
      DistinctResidues n b ∧ ∀ i < n, b % pr n ≠ b % pr i := by
  constructor
  · intro h
    refine ⟨fun i hi j hj hij => h i (by omega) j (by omega) hij, ?_⟩
    intro i hi hEq
    have := h n (by omega) i (by omega) hEq
    omega
  · rintro ⟨h, hnew⟩ i hi j hj hij
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
      · exact h i hi' j hj' hij
      · exact absurd hij.symm (hnew i hi')
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
      · exact absurd hij (hnew j hj')
      · rfl

end W2_433031

open W2_433031 OMA.S_mo_433031_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_433031_c2.main := by
  intro n a a' hn ha ha'
  have hsub : ∀ b, DistinctResidues (n + 1) b → DistinctResidues n b :=
    fun b hb => (dr_succ_iff.mp hb).1
  have hle : a ≤ a' := ha.2 ⟨ha'.1.1, hsub a' ha'.1.2⟩
  have hiff : a' = a ↔ ∀ i < n, a % pr n ≠ a % pr i := by
    constructor
    · intro h
      have h1 := ha'.1.2
      rw [h] at h1
      exact (dr_succ_iff.mp h1).2
    · intro h
      have hmem : a ∈ {b : ℕ | 0 < b ∧ DistinctResidues (n + 1) b} :=
        ⟨ha.1.1, dr_succ_iff.mpr ⟨ha.1.2, h⟩⟩
      have := ha'.2 hmem
      omega
  refine ⟨hle, hiff, ?_, ?_⟩
  · intro h
    have h1 := ha'.1.2
    rw [h] at h1
    have := lower_bound (n := n + 1) (by omega) h1
    simpa using this
  · intro hlo hhi
    apply hiff.mpr
    intro i hi hEq
    rw [Nat.mod_eq_of_lt hhi] at hEq
    have hlt : a % pr i < pr i := Nat.mod_lt _ (prime_pr i).pos
    have hmono : pr i ≤ pr (n - 1) := pr_strictMono.monotone (by omega)
    omega
