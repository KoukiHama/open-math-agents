import OMAStatements.S_mo_376778_c2
import Mathlib

namespace W14F
open OMA.S_mo_376778_c2

lemma fib_seven {n : ℕ} (h : 7 ∣ Nat.fib n) : 21 ∣ Nat.fib n := by
  have h8 : Nat.fib 8 = 21 := by decide
  have h1 : 7 ∣ Nat.fib (Nat.gcd n 8) := by
    rw [Nat.fib_gcd, h8]
    exact Nat.dvd_gcd h (by norm_num)
  have h2 : Nat.gcd n 8 ∈ Nat.divisors 8 := Nat.mem_divisors.2 ⟨Nat.gcd_dvd_right n 8, by norm_num⟩
  have h3 : Nat.divisors 8 = {1, 2, 4, 8} := by decide
  rw [h3] at h2
  simp only [Finset.mem_insert, Finset.mem_singleton] at h2
  have h4 : Nat.gcd n 8 = 8 := by
    rcases h2 with h2 | h2 | h2 | h2
    · rw [h2] at h1; exact absurd h1 (by decide)
    · rw [h2] at h1; exact absurd h1 (by decide)
    · rw [h2] at h1; exact absurd h1 (by decide)
    · exact h2
  rw [← h8]
  exact Nat.fib_dvd _ _ (Nat.gcd_eq_right_iff_dvd.1 h4)

lemma seven {m : ℕ} (hm : m ∈ M) (h : 7 ∣ m) : 21 ∣ m := by
  obtain ⟨s, -, rfl⟩ := hm
  obtain ⟨a, ha, h7⟩ := (Nat.Prime.prime (by norm_num : Nat.Prime 7)).exists_mem_multiset_dvd h
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 ha
  exact (fib_seven h7).trans (Multiset.dvd_prod ha)

lemma one_mem : 1 ∈ M := ⟨0, by simp, by simp⟩

lemma mul_mem {a b : ℕ} (ha : a ∈ M) (hb : b ∈ M) : a * b ∈ M := by
  obtain ⟨s, hs, rfl⟩ := ha
  obtain ⟨t, ht, rfl⟩ := hb
  refine ⟨s + t, fun i hi => ?_, by simp⟩
  rcases Multiset.mem_add.1 hi with h | h
  exacts [hs i h, ht i h]

lemma fib_mem {i : ℕ} (hi : 1 ≤ i) : Nat.fib i ∈ M := ⟨{i}, by simpa using hi, by simp⟩

lemma cassini (j : ℕ) : Nat.fib (2 * j + 2) ^ 2 + 1 =
    Nat.fib (2 * j + 1) ^ 2 + Nat.fib (2 * j + 1) * Nat.fib (2 * j + 2) := by
  induction j with
  | zero => decide
  | succ j ih =>
    have h3 : Nat.fib (2 * (j + 1) + 1) = Nat.fib (2 * j + 1) + Nat.fib (2 * j + 2) := Nat.fib_add_two
    have h4 : Nat.fib (2 * (j + 1) + 2) = Nat.fib (2 * j + 2) + Nat.fib (2 * (j + 1) + 1) :=
      Nat.fib_add_two
    rw [h4, h3]
    nlinarith

/-- The triples of the question. -/
lemma triple (j : ℕ) : Run 3 (Nat.fib (2 * j + 2) * Nat.fib (2 * j + 4)) := by
  have h3 : Nat.fib (2 * j + 3) = Nat.fib (2 * j + 1) + Nat.fib (2 * j + 2) := Nat.fib_add_two
  have h4 : Nat.fib (2 * j + 4) = Nat.fib (2 * j + 2) + Nat.fib (2 * j + 3) := Nat.fib_add_two
  have h5 : Nat.fib (2 * j + 5) = Nat.fib (2 * j + 3) + Nat.fib (2 * j + 4) := Nat.fib_add_two
  have hc := cassini j
  intro i hi
  interval_cases i
  · exact mul_mem (fib_mem (by omega)) (fib_mem (by omega))
  · have : Nat.fib (2 * j + 2) * Nat.fib (2 * j + 4) + 1 =
        Nat.fib (2 * j + 3) * Nat.fib (2 * j + 3) := by rw [h4, h3]; nlinarith
    rw [this]
    exact mul_mem (fib_mem (by omega)) (fib_mem (by omega))
  · have : Nat.fib (2 * j + 2) * Nat.fib (2 * j + 4) + 2 =
        Nat.fib (2 * j + 1) * Nat.fib (2 * j + 5) := by rw [h5, h4, h3]; nlinarith
    rw [this]
    exact mul_mem (fib_mem (by omega)) (fib_mem (by omega))

lemma triple_inj : Function.Injective (fun j => Nat.fib (2 * j + 2) * Nat.fib (2 * j + 4)) := by
  apply StrictMono.injective
  intro a b hab
  have h1 : Nat.fib (2 * a + 2) < Nat.fib (2 * b + 2) := Nat.fib_add_two_strictMono (by omega)
  have h2 : Nat.fib (2 * a + 2 + 2) < Nat.fib (2 * b + 2 + 2) :=
    Nat.fib_add_two_strictMono (by omega)
  exact Nat.mul_lt_mul'' h1 h2

end W14F

open W14F OMA.S_mo_376778_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_376778_c2.main := by
  have m2 : 2 ∈ M := fib_mem (i := 3) (by norm_num)
  have m3 : 3 ∈ M := fib_mem (i := 4) (by norm_num)
  have m5 : 5 ∈ M := fib_mem (i := 5) (by norm_num)
  have m8 : 8 ∈ M := fib_mem (i := 6) (by norm_num)
  have m13 : 13 ∈ M := fib_mem (i := 7) (by norm_num)
  refine ⟨fun m hm h => seven hm h, fun k hk n h => ?_,
    Set.infinite_of_injective_forall_mem triple_inj triple, ?_, ?_, fun h => ?_⟩
  · have h1 := seven (h ((7 - n % 7) % 7) (by omega)) (by omega)
    have h2 := seven (h ((7 - n % 7) % 7 + 7) (by omega)) (by omega)
    omega
  · intro i hi
    interval_cases i
    exacts [one_mem, m2, m3, mul_mem m2 m2, m5, mul_mem m2 m3]
  · intro i hi
    interval_cases i
    exacts [mul_mem m3 m8, mul_mem m5 m5, mul_mem m2 m13, mul_mem m3 (mul_mem m3 m3)]
  · exact absurd (seven h (dvd_refl 7)) (by norm_num)
