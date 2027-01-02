import OMAStatements.S_oeis_a234344
import Mathlib

/-!
# A234344 (Sun): a counterexample at n = 37581

This file disproves `OMA.S_oeis_a234344.main`. For `n = 37581` there are no `k`, `a`, `b` with
`0 < k < n`, `φ k = 2 * a`, `φ (n - k) = 2 * b` and `2 ^ a + 3 ^ b` prime.

Credit: the conjecture is Zhi-Wei Sun's (OEIS A234344). The counterexample `n = 37581` was found
by Ryan Opatka, by computation, in github.com/ryan-opatka/settled-conjectures (Apache License
2.0). The kernel totient of the first module is adapted from the earlier port, by this project's
agents, of Opatka's Lean development `Sun46` from the same repository (same license). The
certificates below were computed independently for this file.

How the proof goes: for each `k` with `φ k` and `φ (n - k)` even, the number `2 ^ a + 3 ^ b` is
shown composite by one of: a common factor with the product of the primes below `10000`; the
algebraic factor `2 ^ (a / o) + 3 ^ (b / o)`, where `o > 1` is the odd part of `gcd a b`; an
explicit divisor listed in the file; or a failed Fermat test to base `2`, evaluated by the kernel.
-/

/-! ## Module Basic -/

/-!
# Euler's totient for the kernel

Adapted from the module `Arith` (and the totient part of `Sweep`) of the earlier port, by this
project's agents, of Ryan Opatka's Lean development `Sun46` (github.com/ryan-opatka/settled-conjectures,
Apache License 2.0). Only what is needed for numbers below `197 ^ 2 = 38809` is kept:

* `P` is the product of the primes below `197`, so a number `x` in `(193, 38809)` is prime
  exactly when `Nat.gcd x P = 1`.
* `phiA` computes Euler's totient by splitting off one small prime factor at a time, finding it
  by testing blocks of ten primes with one `gcd`; it is written with recursors, which the kernel
  evaluates directly, and proved equal to `Nat.totient`.
-/

namespace A344

open Nat

/-- The primes below `197`. -/
def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
   97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181,
   191, 193]

/-- The product of the primes below `197`. -/
def P : ℕ := 198962376391690981640415251545285153602734402721821058212203976095413910572270

theorem P_eq : P = smallPrimes.prod := by decide +kernel

theorem smallPrimes_prime : ∀ p ∈ smallPrimes, p.Prime := by
  have key : ∀ p ∈ smallPrimes, 2 ≤ p ∧ ∀ m < p, m ∣ p → m = 1 := by decide +kernel
  intro p hp
  exact Nat.prime_def_lt.mpr (key p hp)

theorem mem_smallPrimes {p : ℕ} (hp : p.Prime) (h : p < 197) : p ∈ smallPrimes := by
  have key : ∀ p < 197, (2 ≤ p ∧ ∀ m < p, m ∣ p → m = 1) → p ∈ smallPrimes := by
    decide +kernel
  exact key p h (Nat.prime_def_lt.mp hp)

theorem smallPrimes_le : ∀ p ∈ smallPrimes, p ≤ 193 := by decide +kernel

theorem dvd_P {p : ℕ} (hp : p ∈ smallPrimes) : p ∣ P := by
  rw [P_eq]
  exact List.dvd_prod hp

/-- A number below `197 ^ 2` with no prime factor below `197` is prime. -/
theorem prime_of_no_small {x : ℕ} (h2 : 2 ≤ x) (hx : x < 38809)
    (h : ∀ p ∈ smallPrimes, ¬ p ∣ x) : x.Prime := by
  by_contra hnp
  have hmf : (x.minFac).Prime := Nat.minFac_prime (by omega)
  have hsq : x.minFac ^ 2 ≤ x := Nat.minFac_sq_le_self (by omega) hnp
  have hlt : x.minFac < 197 := by
    by_contra hge
    have h197 : 197 ^ 2 ≤ x.minFac ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  exact h _ (mem_smallPrimes hmf hlt) (Nat.minFac_dvd x)

theorem prime_of_gcd {x : ℕ} (h2 : 2 ≤ x) (hx : x < 38809) (h : Nat.gcd x P = 1) :
    x.Prime :=
  prime_of_no_small h2 hx fun p hp hpx => by
    have hd : p ∣ Nat.gcd x P := Nat.dvd_gcd hpx (dvd_P hp)
    rw [h] at hd
    exact (smallPrimes_prime p hp).one_lt.ne' (Nat.dvd_one.mp hd)

/-- The first element of the list that divides `k`, or `0` if there is none. -/
def firstDiv (k : ℕ) : List ℕ → ℕ
  | [] => 0
  | p :: ps => bif Nat.beq (k % p) 0 then p else firstDiv k ps

theorem firstDiv_spec (k : ℕ) : ∀ L : List ℕ, (∀ p ∈ L, p ≠ 0) →
    (firstDiv k L = 0 ∧ ∀ p ∈ L, ¬ p ∣ k) ∨ (firstDiv k L ∈ L ∧ firstDiv k L ∣ k)
  | [], _ => Or.inl ⟨rfl, by simp⟩
  | p :: ps, h => by
    by_cases hd : k % p = 0
    · right
      have hb : Nat.beq (k % p) 0 = true := by rw [hd]; rfl
      simp only [firstDiv, hb, Bool.cond_true]
      exact ⟨List.mem_cons_self, Nat.dvd_of_mod_eq_zero hd⟩
    · have hb : Nat.beq (k % p) 0 = false := by
        cases hbb : Nat.beq (k % p) 0
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true hbb) hd
      simp only [firstDiv, hb, Bool.cond_false]
      rcases firstDiv_spec k ps (fun x hx => h x (List.mem_cons_of_mem _ hx)) with
        ⟨h0, hn⟩ | ⟨hm, hdv⟩
      · left
        refine ⟨h0, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact fun hx => hd (Nat.mod_eq_zero_of_dvd hx)
        · exact hn x hx'
      · right
        exact ⟨List.mem_cons_of_mem _ hm, hdv⟩

theorem beq_false_of_ne {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hb) h

theorem beq_true_of_eq {a b : ℕ} (h : a = b) : Nat.beq a b = true := by
  subst h; exact Nat.beq_refl a

/-- `firstDiv`, written with `List.rec`. -/
noncomputable def fdL (k : ℕ) (L : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun p _ r => bif Nat.beq (Nat.mod k p) 0 then p else r) L

theorem fdL_eq (k : ℕ) : ∀ L : List ℕ, fdL k L = firstDiv k L
  | [] => rfl
  | p :: ps => by
    show (bif Nat.beq (k % p) 0 then p else fdL k ps) = firstDiv k (p :: ps)
    rw [fdL_eq k ps]
    rfl

/-- The first prime found dividing `k`, testing each block `(c, b)` (with `c` the product of
`b`) by one `gcd` first; `0` if there is none. -/
noncomputable def fdB (k : ℕ) (BL : List (ℕ × List ℕ)) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun cb _ r =>
    bif Nat.beq (Nat.gcd k cb.1) 1 then r
    else bif Nat.beq (fdL k cb.2) 0 then r else fdL k cb.2) BL

theorem fdB_spec (k : ℕ) : ∀ BL : List (ℕ × List ℕ),
    (∀ cb ∈ BL, cb.1 = cb.2.prod ∧ ∀ p ∈ cb.2, 2 ≤ p) →
    (fdB k BL = 0 ∧ ∀ cb ∈ BL, ∀ p ∈ cb.2, ¬ p ∣ k) ∨
      (∃ cb ∈ BL, fdB k BL ∈ cb.2 ∧ fdB k BL ∣ k)
  | [], _ => Or.inl ⟨rfl, by simp⟩
  | cb :: rest, h => by
    have hfd : fdB k (cb :: rest) = bif Nat.beq (Nat.gcd k cb.1) 1 then fdB k rest
        else bif Nat.beq (fdL k cb.2) 0 then fdB k rest else fdL k cb.2 := rfl
    have ih := fdB_spec k rest (fun x hx => h x (List.mem_cons_of_mem _ hx))
    obtain ⟨hc, h2⟩ := h cb List.mem_cons_self
    have hpos : ∀ p ∈ cb.2, p ≠ 0 := fun p hp => by have := h2 p hp; omega
    have skip : (∀ p ∈ cb.2, ¬ p ∣ k) →
        (fdB k rest = 0 ∧ ∀ y ∈ cb :: rest, ∀ p ∈ y.2, ¬ p ∣ k) ∨
          (∃ y ∈ cb :: rest, fdB k rest ∈ y.2 ∧ fdB k rest ∣ k) := by
      intro hn
      rcases ih with ⟨h0, hn'⟩ | ⟨cb', hm, hm', hdv⟩
      · left
        refine ⟨h0, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hn
        · exact hn' x hx'
      · right
        exact ⟨cb', List.mem_cons_of_mem _ hm, hm', hdv⟩
    rw [hfd]
    by_cases hg : Nat.gcd k cb.1 = 1
    · have hn : ∀ p ∈ cb.2, ¬ p ∣ k := fun p hp hpk => by
        have hpc : p ∣ cb.1 := by rw [hc]; exact List.dvd_prod hp
        have hd : p ∣ Nat.gcd k cb.1 := Nat.dvd_gcd hpk hpc
        rw [hg] at hd
        have h1 := Nat.le_of_dvd Nat.one_pos hd
        have h2' := h2 p hp
        omega
      simp only [beq_true_of_eq hg, Bool.cond_true]
      exact skip hn
    · simp only [beq_false_of_ne hg, Bool.cond_false]
      rw [fdL_eq]
      rcases firstDiv_spec k cb.2 hpos with ⟨h0, hn⟩ | ⟨hm, hdv⟩
      · simp only [beq_true_of_eq h0, Bool.cond_true]
        exact skip hn
      · have hne : firstDiv k cb.2 ≠ 0 := hpos _ hm
        simp only [beq_false_of_ne hne, Bool.cond_false]
        exact Or.inr ⟨cb, List.mem_cons_self, hm, hdv⟩

/-- The primes below `197` in blocks of ten, each with its product. -/
def blks : List (ℕ × List ℕ) :=
  [
   (6469693230, [2, 3, 5, 7, 11, 13, 17, 19, 23, 29]),
   (86239147714071593, [31, 37, 41, 43, 47, 53, 59, 61, 67, 71]),
   (56654851076662550441, [73, 79, 83, 89, 97, 101, 103, 107, 109, 113]),
   (5270155514831604903329, [127, 131, 137, 139, 149, 151, 157, 163, 167, 173]),
   (1194324337, [179, 181, 191, 193])]

theorem blks_ok : ∀ cb ∈ blks, cb.1 = cb.2.prod ∧ ∀ p ∈ cb.2, 2 ≤ p := by decide +kernel

theorem blks_flat : blks.flatMap Prod.snd = smallPrimes := by decide +kernel

theorem fdS_spec (k : ℕ) : (fdB k blks = 0 ∧ ∀ p ∈ smallPrimes, ¬ p ∣ k) ∨
    (fdB k blks ∈ smallPrimes ∧ fdB k blks ∣ k) := by
  have hmem : ∀ p, p ∈ smallPrimes ↔ ∃ cb ∈ blks, p ∈ cb.2 := by
    intro p
    rw [← blks_flat, List.mem_flatMap]
  rcases fdB_spec k blks blks_ok with ⟨h0, hn⟩ | ⟨cb, hcb, hm, hdv⟩
  · left
    refine ⟨h0, fun p hp => ?_⟩
    obtain ⟨cb, hcb, hp'⟩ := (hmem p).mp hp
    exact hn cb hcb p hp'
  · exact Or.inr ⟨(hmem _).mpr ⟨cb, hcb, hm⟩, hdv⟩

/-- Euler's totient for arguments below `197 ^ 2`; the first argument bounds the steps. The
arithmetic is written with `Nat.sub`, `Nat.div`, `Nat.mod` and `Nat.mul` themselves, which the
kernel evaluates without first unfolding the instances behind `-`, `/`, `%` and `*`. -/
noncomputable def phiA (f : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) (fun _ ih k =>
    bif Nat.ble k 1 then 1
    else bif Nat.beq (Nat.gcd k P) 1 then Nat.sub k 1
    else bif Nat.beq (fdB k blks) 0 then Nat.sub k 1
    else bif Nat.beq (Nat.mod (Nat.div k (fdB k blks)) (fdB k blks)) 0 then
      Nat.mul (fdB k blks) (ih (Nat.div k (fdB k blks)))
    else Nat.mul (Nat.sub (fdB k blks) 1) (ih (Nat.div k (fdB k blks)))) f

theorem phiA_succ (f k : ℕ) : phiA (f + 1) k =
    bif Nat.ble k 1 then 1
    else bif Nat.beq (Nat.gcd k P) 1 then k - 1
    else bif Nat.beq (fdB k blks) 0 then k - 1
    else bif Nat.beq ((k / fdB k blks) % fdB k blks) 0 then
      fdB k blks * phiA f (k / fdB k blks)
    else (fdB k blks - 1) * phiA f (k / fdB k blks) := rfl

theorem phiA_eq : ∀ f k : ℕ, 1 ≤ k → k < 2 ^ f → k < 38809 → phiA f k = φ k
  | 0, k, h1, hf, _ => by simp at hf; omega
  | f + 1, k, h1, hf, hk => by
    rw [phiA_succ]
    by_cases hk1 : k ≤ 1
    · have : k = 1 := by omega
      subst this
      rfl
    have hble : Nat.ble k 1 = false := by
      cases hb : Nat.ble k 1
      · rfl
      · exact absurd (Nat.le_of_ble_eq_true hb) hk1
    by_cases hg : Nat.gcd k P = 1
    · have hp : k.Prime := prime_of_gcd (by omega) hk hg
      simp only [hble, Bool.cond_false, beq_true_of_eq hg, Bool.cond_true]
      exact (Nat.totient_prime hp).symm
    simp only [hble, Bool.cond_false, beq_false_of_ne hg]
    rcases fdS_spec k with ⟨h0, hn⟩ | ⟨hm, hdv⟩
    · have hp : k.Prime := prime_of_no_small (by omega) hk hn
      simp only [beq_true_of_eq h0, Bool.cond_true]
      exact (Nat.totient_prime hp).symm
    · generalize fdB k blks = p at hm hdv ⊢
      have hpp : p.Prime := smallPrimes_prime p hm
      have hp0 : p ≠ 0 := hpp.pos.ne'
      simp only [beq_false_of_ne hp0, Bool.cond_false]
      obtain ⟨r, rfl⟩ := hdv
      have hr : p * r / p = r := Nat.mul_div_cancel_left r hpp.pos
      rw [hr]
      have hr1 : 1 ≤ r := by
        rcases Nat.eq_zero_or_pos r with h | h
        · subst h; simp at h1
        · exact h
      have hrf : r < 2 ^ f := by
        have h2 : 2 * r ≤ p * r := Nat.mul_le_mul_right r hpp.two_le
        have : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
        omega
      have hrk : r < 38809 := by
        have h2 : 2 * r ≤ p * r := Nat.mul_le_mul_right r hpp.two_le
        omega
      have ih := phiA_eq f r hr1 hrf hrk
      by_cases hd : r % p = 0
      · simp only [beq_true_of_eq hd, Bool.cond_true, ih]
        exact (Nat.totient_mul_of_prime_of_dvd hpp (Nat.dvd_of_mod_eq_zero hd)).symm
      · simp only [beq_false_of_ne hd, Bool.cond_false, ih]
        exact (Nat.totient_mul_of_prime_of_not_dvd hpp
          (fun h => hd (Nat.mod_eq_zero_of_dvd h))).symm

end A344

/-! ## Module Fermat -/

/-!
# Fermat's test to base `2`, for the kernel

`pmW N e i acc` runs `i` steps of left-to-right powering with a window of four bits: each step
squares the accumulator four times modulo `N` and multiplies it by `2 ^ d`, where `d` is the next
four-bit digit of `e` (a shift, since the base is `2`; the product is reduced by the next
squaring). The accumulator goes through `force`, so that the kernel evaluates it at every step
and passes on a literal.
-/

namespace A344

open Nat

/-- `x ^ 16 % N`, by squaring four times. -/
def sq4 (N x : ℕ) : ℕ :=
  let x1 := x * x % N
  let x2 := x1 * x1 % N
  let x3 := x2 * x2 % N
  x3 * x3 % N

theorem mulself_mod (y N : ℕ) : (y % N) * (y % N) % N = y ^ 2 % N := by
  rw [← Nat.mul_mod, sq]

theorem sq4_eq (N x : ℕ) : sq4 N x = x ^ 16 % N := by
  have e1 : x * x % N = x ^ 2 % N := by rw [sq]
  simp only [sq4, e1, mulself_mod, ← pow_mul]

/-- `sq4` written with `Nat.mul` and `Nat.mod` themselves, which the kernel evaluates without first
unfolding the instances behind `*` and `%`. -/
def sq4N (N x : ℕ) : ℕ :=
  let x1 := Nat.mod (Nat.mul x x) N
  let x2 := Nat.mod (Nat.mul x1 x1) N
  let x3 := Nat.mod (Nat.mul x2 x2) N
  Nat.mod (Nat.mul x3 x3) N

/-- `force k f = f k`. It is a `Nat.rec` on `k`, so the kernel first evaluates `k` to a literal and
then hands `f` a literal (the successor of the predecessor), not the expression `k`. This keeps
the terms the kernel works on small. -/
noncomputable def force (k : ℕ) (f : ℕ → ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) (f 0) (fun p _ => f (Nat.succ p)) k

theorem force_eq (k : ℕ) (f : ℕ → ℕ) : force k f = f k := by
  cases k <;> rfl

/-- Windowed powering of `2`: `i` steps, digits `i - 1, ..., 0` of `e` in base `16`. The
accumulator is reduced modulo `N` only by the squarings. -/
noncomputable def pmW (N e : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun acc => acc)
    (fun i ih acc =>
      force (Nat.shiftLeft (sq4N N acc) (Nat.land (Nat.shiftRight e (Nat.mul 4 i)) 15)) ih)

theorem pmW_zero (N e acc : ℕ) : pmW N e 0 acc = acc := rfl

theorem pmW_succ (N e i acc : ℕ) : pmW N e (i + 1) acc =
    pmW N e i (Nat.shiftLeft (sq4 N acc) (Nat.land (Nat.shiftRight e (4 * i)) 15)) :=
  force_eq _ _

theorem sr_eq (m n : ℕ) : Nat.shiftRight m n = m / 2 ^ n := Nat.shiftRight_eq_div_pow m n

theorem sl_eq (m n : ℕ) : Nat.shiftLeft m n = m * 2 ^ n := Nat.shiftLeft_eq m n

theorem digit_split (e i : ℕ) : Nat.shiftRight e (4 * i) =
    16 * Nat.shiftRight e (4 * (i + 1)) + Nat.land (Nat.shiftRight e (4 * i)) 15 := by
  have hl : Nat.land (Nat.shiftRight e (4 * i)) 15 = Nat.shiftRight e (4 * i) % 2 ^ 4 :=
    Nat.and_two_pow_sub_one_eq_mod _ 4
  have h1 : Nat.shiftRight e (4 * i) = e / 2 ^ (4 * i) := sr_eq e _
  have h2 : Nat.shiftRight e (4 * (i + 1)) = e / 2 ^ (4 * i) / 2 ^ 4 := by
    rw [sr_eq, Nat.div_div_eq_div_mul, ← pow_add]
    ring_nf
  rw [hl, h2, h1]
  have := Nat.div_add_mod (e / 2 ^ (4 * i)) (2 ^ 4)
  omega

theorem pmW_eq (N e : ℕ) : ∀ i acc, acc % N = 2 ^ Nat.shiftRight e (4 * i) % N →
    pmW N e i acc % N = 2 ^ e % N
  | 0, acc, h => by simpa [pmW_zero] using h
  | i + 1, acc, h => by
    rw [pmW_succ]
    apply pmW_eq N e i
    rw [sl_eq, sq4_eq, Nat.mod_mul_mod, Nat.mul_mod, Nat.pow_mod acc 16 N, h,
      ← Nat.pow_mod (2 ^ Nat.shiftRight e (4 * (i + 1))) 16 N, ← Nat.mul_mod, ← pow_mul,
      ← pow_add]
    conv_rhs => rw [digit_split e i]
    ring_nf

/-- Fermat's test to base `2` fails for `N` (so `N` is not prime), run with `s` windows; `s` is
given as a literal, with `N - 1 < 16 ^ s` (checked). When the kernel has to work out the number of
steps from `N` itself, it is sometimes much slower, for reasons we have not pinned down. -/
noncomputable def fermS (N s : ℕ) : Bool :=
  Nat.ble 3 N && Nat.beq (Nat.shiftRight (Nat.sub N 1) (Nat.mul 4 s)) 0 &&
    !(Nat.beq (Nat.mod (pmW N (Nat.sub N 1) s 1) N) 1)

/-- Fermat's test to base `2`. -/
theorem not_prime_of_fermat {N : ℕ} (hN : 2 < N) (h : 2 ^ (N - 1) % N ≠ 1) : ¬ N.Prime := by
  intro hp
  have hcop : Nat.Coprime 2 N := by
    rw [Nat.coprime_comm]
    exact (Nat.Prime.coprime_iff_not_dvd hp).mpr fun hd => by
      have := Nat.le_of_dvd (by norm_num) hd
      omega
  have hmod := Nat.ModEq.pow_totient hcop
  rw [Nat.totient_prime hp] at hmod
  have h1 : 1 % N = 1 := Nat.mod_eq_of_lt (by omega)
  exact h (by rw [hmod, h1])

theorem fermS_sound {N s : ℕ} (h : fermS N s = true) : ¬ N.Prime := by
  unfold fermS at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨h3, hsh⟩, hne⟩ := h
  have hne : Nat.beq (pmW N (N - 1) s 1 % N) 1 = false := hne
  have hN : 3 ≤ N := Nat.le_of_ble_eq_true h3
  have hsh' : Nat.shiftRight (N - 1) (4 * s) = 0 := Nat.eq_of_beq_eq_true hsh
  have hpm := pmW_eq N (N - 1) s 1 (by rw [hsh', pow_zero])
  refine not_prime_of_fermat (by omega) ?_
  rw [← hpm]
  intro h1
  rw [h1] at hne
  exact absurd hne (by decide)

end A344

/-! ## Module Sweep -/

/-!
# The sweep over `k`

For a fixed `n`, `rangeS n T c k L` checks each `k` in `[k, k + c)`: if `φ(k)` and `φ(n - k)` are
both even, with `a = φ(k)/2` and `b = φ(n - k)/2`, then `2 ^ a + 3 ^ b` is shown composite by

* a proper divisor found by the kernel itself: `gcd(2 ^ a + 3 ^ b, Q)` for a fixed number `Q`, or
  `2 ^ (a/d) + 3 ^ (b/d)` where `d` is the odd part of `gcd(a, b)` (when `d > 1` this divides
  `2 ^ a + 3 ^ b`, since `x + y` divides `x ^ d + y ^ d` for odd `d`); or else
* the next entry `f` of the list `L`: a proper divisor, or `0`, meaning that the pair `(a, b)`
  lies in the list `T`, whose numbers are shown composite by Fermat's test.

Only divisibility is ever used, so nothing needs to be proved about `Q` or about the odd part.
-/

namespace A344

open Nat

/-- `Bad x` says that `2 ^ x.1 + 3 ^ x.2` is not prime. -/
def Bad (x : ℕ × ℕ) : Prop := ¬ (2 ^ x.1 + 3 ^ x.2).Prime

/-- Fermat's test for every pair `(N, s)` of a list (see `fermS`). In the generated file each `N`
is written as `2 ^ a + 3 ^ b` and each `s` as a literal. -/
noncomputable def fermAllP (L : List (ℕ × ℕ)) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun x _ r => bif fermS x.1 x.2 then r else false) L

theorem fermAllP_sound : ∀ L : List (ℕ × ℕ), fermAllP L = true → ∀ x ∈ L, ¬ x.1.Prime
  | [], _, x, hx => by simp at hx
  | y :: ys, h, x, hx => by
    have h' : (bif fermS y.1 y.2 then fermAllP ys else false) = true := h
    cases hf : fermS y.1 y.2
    · rw [hf] at h'; simp at h'
    · rw [hf] at h'
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact fermS_sound hf
      · exact fermAllP_sound ys (by simpa using h') x hx'

theorem bad_drop {T : List (ℕ × ℕ)} {s l : ℕ} (G : List (ℕ × ℕ))
    (hG : ((T.drop s).take l).map (fun x => 2 ^ x.1 + 3 ^ x.2) = G.map Prod.fst)
    (h1 : fermAllP G = true)
    (h2 : ∀ x ∈ T.drop (s + l), Bad x) : ∀ x ∈ T.drop s, Bad x := by
  intro x hx
  rw [← List.take_append_drop l (T.drop s)] at hx
  rcases List.mem_append.mp hx with h | h
  · have hm : 2 ^ x.1 + 3 ^ x.2 ∈ G.map Prod.fst := hG ▸ List.mem_map_of_mem h
    obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hm
    have := fermAllP_sound G h1 y hy
    rw [hyx] at this
    exact this
  · rw [List.drop_drop] at h
    exact h2 x h

theorem bad_end {T : List (ℕ × ℕ)} {s : ℕ} (h : T.length ≤ s) : ∀ x ∈ T.drop s, Bad x := by
  simp [List.drop_eq_nil_of_le h]

/-- Membership of `(a, b)` in `T`, written with `List.rec`. -/
noncomputable def memK (a b : ℕ) (T : List (ℕ × ℕ)) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun y _ r => bif Nat.beq y.1 a && Nat.beq y.2 b then true else r) T

theorem memK_sound (a b : ℕ) : ∀ T : List (ℕ × ℕ), memK a b T = true → (a, b) ∈ T
  | [], h => by simp [memK] at h
  | y :: ys, h => by
    have h' : (bif Nat.beq y.1 a && Nat.beq y.2 b then true else memK a b ys) = true := h
    by_cases hy : y.1 = a ∧ y.2 = b
    · obtain ⟨y1, y2⟩ := y
      obtain ⟨rfl, rfl⟩ := hy
      exact List.mem_cons_self
    · have hf : (Nat.beq y.1 a && Nat.beq y.2 b) = false := by
        by_cases h1 : y.1 = a
        · rw [beq_true_of_eq h1, beq_false_of_ne (fun h2 => hy ⟨h1, h2⟩)]; rfl
        · rw [beq_false_of_ne h1]; rfl
      rw [hf, Bool.cond_false] at h'
      exact List.mem_cons_of_mem _ (memK_sound a b ys h')

/-- `f` is a proper divisor of `N`. -/
def divOK (N f : ℕ) : Bool := Nat.ble 2 f && (Nat.ble (Nat.succ f) N && Nat.beq (Nat.mod N f) 0)

theorem divOK_eq (N f : ℕ) :
    divOK N f = (Nat.ble 2 f && (Nat.ble (f + 1) N && Nat.beq (N % f) 0)) :=
  rfl

theorem divOK_sound {N f : ℕ} (h : divOK N f = true) : ¬ N.Prime := by
  rw [divOK_eq] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨h2, h3, h4⟩ := h
  have hf2 : 2 ≤ f := Nat.le_of_ble_eq_true h2
  have hfN : f + 1 ≤ N := Nat.le_of_ble_eq_true h3
  have hd : f ∣ N := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h4)
  exact Nat.not_prime_of_dvd_of_lt hd hf2 (by omega)

/-- The odd part of `d` (for `d > 0`). -/
def oddPart (d : ℕ) : ℕ := Nat.div d (Nat.sub d (Nat.land d (Nat.sub d 1)))

/-- A divisor found without data: `gcd(N, Q)`, or the algebraic factor. -/
def autoC (Q a b : ℕ) : Bool :=
  bif divOK (Nat.add (Nat.pow 2 a) (Nat.pow 3 b)) (Nat.gcd (Nat.add (Nat.pow 2 a) (Nat.pow 3 b)) Q)
  then true
  else divOK (Nat.add (Nat.pow 2 a) (Nat.pow 3 b))
    (Nat.add (Nat.pow 2 (Nat.div a (oddPart (Nat.gcd a b))))
      (Nat.pow 3 (Nat.div b (oddPart (Nat.gcd a b)))))

theorem autoC_eq (Q a b : ℕ) : autoC Q a b =
    (bif divOK (2 ^ a + 3 ^ b) (Nat.gcd (2 ^ a + 3 ^ b) Q) then true
    else divOK (2 ^ a + 3 ^ b)
      (2 ^ (a / oddPart (Nat.gcd a b)) + 3 ^ (b / oddPart (Nat.gcd a b)))) :=
  rfl

theorem autoC_sound {Q a b : ℕ} (h : autoC Q a b = true) : ¬ (2 ^ a + 3 ^ b).Prime := by
  rw [autoC_eq] at h
  cases h1 : divOK (2 ^ a + 3 ^ b) (Nat.gcd (2 ^ a + 3 ^ b) Q)
  · rw [h1, Bool.cond_false] at h
    exact divOK_sound h
  · exact divOK_sound h1

/-- The certificate `f` from the list. -/
noncomputable def certC (T : List (ℕ × ℕ)) (a b f : ℕ) : Bool :=
  bif Nat.beq f 0 then memK a b T else divOK (Nat.add (Nat.pow 2 a) (Nat.pow 3 b)) f

theorem certC_eq (T : List (ℕ × ℕ)) (a b f : ℕ) :
    certC T a b f = (bif Nat.beq f 0 then memK a b T else divOK (2 ^ a + 3 ^ b) f) :=
  rfl

theorem certC_sound {T : List (ℕ × ℕ)} (hT : ∀ x ∈ T, Bad x) {a b f : ℕ}
    (h : certC T a b f = true) : ¬ (2 ^ a + 3 ^ b).Prime := by
  rw [certC_eq] at h
  by_cases hf : f = 0
  · rw [beq_true_of_eq hf, Bool.cond_true] at h
    exact hT _ (memK_sound a b T h)
  · rw [beq_false_of_ne hf, Bool.cond_false] at h
    exact divOK_sound h

/-- Use the next certificate in the list, then continue with `g` on the rest of the list. -/
noncomputable def streamC (T : List (ℕ × ℕ)) (a b : ℕ) (g : List ℕ → Bool) (L : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun f L' _ => bif certC T a b f then g L' else false) L

/-- The check for one `k`, continuing with `g`. -/
noncomputable def stepS (n Q : ℕ) (T : List (ℕ × ℕ)) (k : ℕ) (g : List ℕ → Bool) (L : List ℕ) : Bool :=
  bif Nat.beq (Nat.mod (phiA 19 k) 2) 0 && Nat.beq (Nat.mod (phiA 19 (Nat.sub n k)) 2) 0 then
    bif autoC Q (Nat.div (phiA 19 k) 2) (Nat.div (phiA 19 (Nat.sub n k)) 2) then g L
    else streamC T (Nat.div (phiA 19 k) 2) (Nat.div (phiA 19 (Nat.sub n k)) 2) g L
  else g L

theorem stepS_eq (n Q : ℕ) (T : List (ℕ × ℕ)) (k : ℕ) (g : List ℕ → Bool) (L : List ℕ) :
    stepS n Q T k g L =
      bif Nat.beq (phiA 19 k % 2) 0 && Nat.beq (phiA 19 (n - k) % 2) 0 then
        bif autoC Q (phiA 19 k / 2) (phiA 19 (n - k) / 2) then g L
        else streamC T (phiA 19 k / 2) (phiA 19 (n - k) / 2) g L
      else g L :=
  rfl

/-- The checks for every `k` in `[k, k + c)`, with certificate list `L`. -/
noncomputable def rangeS (n Q : ℕ) (T : List (ℕ × ℕ)) (c : ℕ) : ℕ → List ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → List ℕ → Bool) (fun _ _ => true)
    (fun _ ih k L => stepS n Q T k (ih (Nat.succ k)) L) c

theorem rangeS_succ (n Q : ℕ) (T : List (ℕ × ℕ)) (c k : ℕ) (L : List ℕ) :
    rangeS n Q T (c + 1) k L = stepS n Q T k (rangeS n Q T c (k + 1)) L := rfl

/-- What has to be shown for `k`. -/
def Good (n k : ℕ) : Prop :=
  ∀ a b : ℕ, φ k = 2 * a → φ (n - k) = 2 * b → ¬ (2 ^ a + 3 ^ b).Prime

theorem streamC_next {T : List (ℕ × ℕ)} {a b : ℕ} {g : List ℕ → Bool} :
    ∀ {L : List ℕ}, streamC T a b g L = true → (∃ f ∈ L, certC T a b f = true) ∧ ∃ L', g L' = true
  | [], h => by simp [streamC] at h
  | f :: L', h => by
    have h' : (bif certC T a b f then g L' else false) = true := h
    cases hc : certC T a b f
    · rw [hc] at h'; simp at h'
    · rw [hc, Bool.cond_true] at h'
      exact ⟨⟨f, List.mem_cons_self, hc⟩, L', h'⟩

theorem stepS_next {n Q : ℕ} {T : List (ℕ × ℕ)} {k : ℕ} {g : List ℕ → Bool} {L : List ℕ}
    (h : stepS n Q T k g L = true) : ∃ L', g L' = true := by
  rw [stepS_eq] at h
  cases h1 : (Nat.beq (phiA 19 k % 2) 0 && Nat.beq (phiA 19 (n - k) % 2) 0)
  · rw [h1, Bool.cond_false] at h
    exact ⟨L, h⟩
  · rw [h1, Bool.cond_true] at h
    cases h2 : autoC Q (phiA 19 k / 2) (phiA 19 (n - k) / 2)
    · rw [h2, Bool.cond_false] at h
      exact (streamC_next h).2
    · rw [h2, Bool.cond_true] at h
      exact ⟨L, h⟩

theorem stepS_good {n Q : ℕ} {T : List (ℕ × ℕ)} (hT : ∀ x ∈ T, Bad x) (hn : n ≤ 38809) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k < n) {g : List ℕ → Bool} {L : List ℕ}
    (h : stepS n Q T k g L = true) : Good n k := by
  intro a b ha hb
  have hp : phiA 19 k = φ k := phiA_eq 19 k hk1 (by omega) (by omega)
  have hq : phiA 19 (n - k) = φ (n - k) := phiA_eq 19 (n - k) (by omega) (by omega) (by omega)
  rw [stepS_eq] at h
  rw [hp, hq, ha, hb] at h
  have e1 : 2 * a % 2 = 0 := by omega
  have e2 : 2 * b % 2 = 0 := by omega
  have e3 : 2 * a / 2 = a := by omega
  have e4 : 2 * b / 2 = b := by omega
  rw [e1, e2, e3, e4, beq_true_of_eq rfl, Bool.and_true, Bool.cond_true] at h
  cases h2 : autoC Q a b
  · rw [h2, Bool.cond_false] at h
    obtain ⟨⟨f, _, hf⟩, _⟩ := streamC_next h
    exact certC_sound hT hf
  · exact autoC_sound h2

theorem rangeS_sound {n Q : ℕ} {T : List (ℕ × ℕ)} (hT : ∀ x ∈ T, Bad x) (hn : n ≤ 38809) :
    ∀ c k L, 1 ≤ k → k + c ≤ n → rangeS n Q T c k L = true → ∀ j, k ≤ j → j < k + c → Good n j
  | 0, k, L, _, _, _, j, h1, h2 => by omega
  | c + 1, k, L, hk1, hkc, h, j, h1, h2 => by
    rw [rangeS_succ] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact stepS_good hT hn hk1 (by omega) h
    · obtain ⟨L', hL'⟩ := stepS_next h
      exact rangeS_sound hT hn c (k + 1) L' (by omega) (by omega) hL' j hlt (by omega)

end A344

/-! ## Module Gen -/

/-!
# The data for `n = 37581`

The sweep over `k` in chunks. Each chunk has its list of certificates and its own list of
Fermat keys, checked in groups.
-/

namespace A344

open Nat

/-- The product of the primes below `10000`. -/
def Q : ℕ := 59490679579998635868564022242503445659680322440679327938309703916140405638383434744833220555452130558140772894046169700747186409941317550665821619479140098743288335106272856533978719769677794737287419461899922456614256826709727133515885581878614846298251428096512495590545989536239739285290509870860732435109794045491640561011775744617218426011793283330497878491137999673760740717904979730106994180691956740996319139767941335979146924614249205862051182094081815447356600355657858936442589201739350474320966093143098768914226528498860747050474426418211313776073365498029087492308102876323562641651940555529817223923967479711293692697592800750806084802623966596666156361791014935954720420383555300213829134029560826306201326905674141090667002959274513478562033467485802590354539887133866434256562999666615074220857502563011098759348850149774083443643246907501430076141377431759984926248272553982527014011245310690986644461251576837779050124866641531488351016070300247918750613207952783437248236577750579092103591540592540838395240861443615842939673889972504776455114767522430347610500271801944701491874649306605557851914677316523034726044356368337787113190245601235705959816327016988315321850324065292964680148884818699916224411245926491625245571963741062587277736372090007125908660590314049976206281064703285728879581199596401313352724403492043120507597057004633720111008838673185885941472392623805512709896864520875740497617898566981218781313900004406341154884180472153171064617953661517880143988867189622824081729539392205701820144922307223627345876707465251206005262622236311161449785941834002795854996108322186230425179217618301526151712928790928933798369678844576216735378555233905935973195721247604933753363412045618703247367192610615234835041956551569232557323060407648325565048712478527583315981204846341857095134567470182330491262285172727037299211391244340592936174221176781260586188162350081192408213470101717320475998863222409777310443027421196981193126541663212124245716187453863438039402316877152286468198891603632606578778749292403571792687832081974134637014026451921536576338243322267400651083805535119025415817887075652758045539565968044552126338330231434466204888993650859153585380124240540573308417330478048240203241631072371322849430883727355239704116556046700749530006852187064160849175332758172150251213637470549781080491037088372092203085237973008861896576796238915011886636658033019385943299986285181723378096425117379056207797455963451889971988904466449319007760192467211209692128894691704353648198130409333996534250878389064152054828983825841234644875996912485916827004219887033833599723481903489316488764021700996686817244736947119285629049355809027206179193628292018441744552168286541735687924729198455883895791600170372255284216915442808139396541702893732917062958054499525549626455191658842064247047426187897146172971001949767308335268505414284088528125611263685734457560292833389995980698745893243832547007166243476192958601735336260255598581701267151224204461879782815468518040925292817115377696676461775120750971210951527384637825092221708015393564320979357698186262039029460777050248162599194429941464248920952161182024344007059684970270762248243899640259750891406957836740989312390963091260380990901672119736141666856448171380781556117025832312710039041398538035351795267732240730608951176127282191528457681241590895740457571038936173983449289126574141189374690274057472401359482497502067814596008557725079835212621242944853319496441084441343866446380876967613370281793088540430288658573281302876742323336651987699532240686371751448290351615451932054274752105688318766958111191822471878078268490672607804265064578569581247796205593441336042254502454646980009177290888726099355974892680373341371214123450598691915802122913613669446370194221846225597401405625536693874723700374068542217340621938985167525416725638580266200550048001242788847319217369432802469735271132107428204697172144851088692772696511622350096452418244968500432645305761138012204888798724453956720733374364721511323104353496583927094760495687785031050687852300161433757934364774351673531859394855389527851678630166084819717354779333605871648837631164630550613112327670353108353791304451834904017538583880634608113426156225757314283269948216017294095002859515842577481167417167637534527111130468710

set_option maxRecDepth 100000 in
/-- Pairs `(a, b)` looked up by the sweep over `[1, 1501)`: `2 ^ a + 3 ^ b` fails Fermat's test. -/
def T0 : List (ℕ × ℕ) :=
  [(2, 18786), (29, 9216), (15, 17648), (16, 15312), (41, 9374), (18, 12490), (44, 7800),
   (48, 9365), (32, 16020), (40, 18032), (80, 9216), (44, 18200), (68, 18653), (112, 6204),
   (64, 12396), (108, 6196), (60, 12376), (119, 16860), (80, 11376), (131, 14820), (128, 12960),
   (140, 18509), (284, 8748), (138, 18461), (176, 14736), (160, 18416), (368, 8996), (344, 8976),
   (396, 7340), (300, 9176), (148, 10476), (468, 9160), (485, 6264), (392, 7836), (224, 13488),
   (336, 8924), (240, 18263), (252, 18239), (281, 13904), (208, 9072), (320, 6048), (280, 14144),
   (641, 9074), (216, 9280), (216, 11872), (192, 9664), (576, 7244), (256, 17472), (644, 7128),
   (560, 6912)]

abbrev T0_d31 : ∀ x ∈ T0.drop 50, Bad x := bad_end (by decide +kernel)

abbrev T0_d30 : ∀ x ∈ T0.drop 48, Bad x :=
  bad_drop (l := 2)
    [(2 ^ 644 + 3 ^ 7128, 2825), (2 ^ 560 + 3 ^ 6912, 2739)]
    (by decide +kernel) (by decide +kernel) T0_d31

abbrev T0_d29 : ∀ x ∈ T0.drop 47, Bad x :=
  bad_drop (l := 1)
    [(2 ^ 256 + 3 ^ 17472, 6924)]
    (by decide +kernel) (by decide +kernel) T0_d30

abbrev T0_d28 : ∀ x ∈ T0.drop 46, Bad x :=
  bad_drop (l := 1)
    [(2 ^ 576 + 3 ^ 7244, 2871)]
    (by decide +kernel) (by decide +kernel) T0_d29

abbrev T0_d27 : ∀ x ∈ T0.drop 43, Bad x :=
  bad_drop (l := 3)
    [(2 ^ 216 + 3 ^ 9280, 3678), (2 ^ 216 + 3 ^ 11872, 4705), (2 ^ 192 + 3 ^ 9664, 3830)]
    (by decide +kernel) (by decide +kernel) T0_d28

abbrev T0_d26 : ∀ x ∈ T0.drop 41, Bad x :=
  bad_drop (l := 2)
    [(2 ^ 280 + 3 ^ 14144, 5605), (2 ^ 641 + 3 ^ 9074, 3596)]
    (by decide +kernel) (by decide +kernel) T0_d27

abbrev T0_d25 : ∀ x ∈ T0.drop 38, Bad x :=
  bad_drop (l := 3)
    [(2 ^ 281 + 3 ^ 13904, 5510), (2 ^ 208 + 3 ^ 9072, 3595), (2 ^ 320 + 3 ^ 6048, 2397)]
    (by decide +kernel) (by decide +kernel) T0_d26

abbrev T0_d24 : ∀ x ∈ T0.drop 37, Bad x :=
  bad_drop (l := 1)
    [(2 ^ 252 + 3 ^ 18239, 7228)]
    (by decide +kernel) (by decide +kernel) T0_d25

abbrev T0_d23 : ∀ x ∈ T0.drop 36, Bad x :=
  bad_drop (l := 1)
    [(2 ^ 240 + 3 ^ 18263, 7237)]
    (by decide +kernel) (by decide +kernel) T0_d24

abbrev T0_d22 : ∀ x ∈ T0.drop 34, Bad x :=
  bad_drop (l := 2)
    [(2 ^ 224 + 3 ^ 13488, 5345), (2 ^ 336 + 3 ^ 8924, 3537)]
    (by decide +kernel) (by decide +kernel) T0_d23

abbrev T0_d21 : ∀ x ∈ T0.drop 30, Bad x :=
  bad_drop (l := 4)
    [(2 ^ 148 + 3 ^ 10476, 4152), (2 ^ 468 + 3 ^ 9160, 3630), (2 ^ 485 + 3 ^ 6264, 2483),
     (2 ^ 392 + 3 ^ 7836, 3105)]
    (by decide +kernel) (by decide +kernel) T0_d22

abbrev T0_d20 : ∀ x ∈ T0.drop 26, Bad x :=
  bad_drop (l := 4)
    [(2 ^ 368 + 3 ^ 8996, 3565), (2 ^ 344 + 3 ^ 8976, 3557), (2 ^ 396 + 3 ^ 7340, 2909),
     (2 ^ 300 + 3 ^ 9176, 3636)]
    (by decide +kernel) (by decide +kernel) T0_d21

abbrev T0_d19 : ∀ x ∈ T0.drop 25, Bad x :=
  bad_drop (l := 1)
    [(2 ^ 160 + 3 ^ 18416, 7298)]
    (by decide +kernel) (by decide +kernel) T0_d20

abbrev T0_d18 : ∀ x ∈ T0.drop 24, Bad x :=
  bad_drop (l := 1)
    [(2 ^ 176 + 3 ^ 14736, 5840)]
    (by decide +kernel) (by decide +kernel) T0_d19

abbrev T0_d17 : ∀ x ∈ T0.drop 23, Bad x :=
  bad_drop (l := 1)
    [(2 ^ 138 + 3 ^ 18461, 7315)]
    (by decide +kernel) (by decide +kernel) T0_d18

abbrev T0_d16 : ∀ x ∈ T0.drop 22, Bad x :=
  bad_drop (l := 1)
    [(2 ^ 284 + 3 ^ 8748, 3467)]
    (by decide +kernel) (by decide +kernel) T0_d17

abbrev T0_d15 : ∀ x ∈ T0.drop 21, Bad x :=
  bad_drop (l := 1)
    [(2 ^ 140 + 3 ^ 18509, 7335)]
    (by decide +kernel) (by decide +kernel) T0_d16

abbrev T0_d14 : ∀ x ∈ T0.drop 20, Bad x :=
  bad_drop (l := 1)
    [(2 ^ 128 + 3 ^ 12960, 5136)]
    (by decide +kernel) (by decide +kernel) T0_d15

abbrev T0_d13 : ∀ x ∈ T0.drop 18, Bad x :=
  bad_drop (l := 2)
    [(2 ^ 80 + 3 ^ 11376, 4508), (2 ^ 131 + 3 ^ 14820, 5873)]
    (by decide +kernel) (by decide +kernel) T0_d14

abbrev T0_d12 : ∀ x ∈ T0.drop 17, Bad x :=
  bad_drop (l := 1)
    [(2 ^ 119 + 3 ^ 16860, 6681)]
    (by decide +kernel) (by decide +kernel) T0_d13

abbrev T0_d11 : ∀ x ∈ T0.drop 16, Bad x :=
  bad_drop (l := 1)
    [(2 ^ 60 + 3 ^ 12376, 4904)]
    (by decide +kernel) (by decide +kernel) T0_d12

abbrev T0_d10 : ∀ x ∈ T0.drop 13, Bad x :=
  bad_drop (l := 3)
    [(2 ^ 112 + 3 ^ 6204, 2459), (2 ^ 64 + 3 ^ 12396, 4912), (2 ^ 108 + 3 ^ 6196, 2456)]
    (by decide +kernel) (by decide +kernel) T0_d11

abbrev T0_d9 : ∀ x ∈ T0.drop 12, Bad x :=
  bad_drop (l := 1)
    [(2 ^ 68 + 3 ^ 18653, 7392)]
    (by decide +kernel) (by decide +kernel) T0_d10

abbrev T0_d8 : ∀ x ∈ T0.drop 11, Bad x :=
  bad_drop (l := 1)
    [(2 ^ 44 + 3 ^ 18200, 7212)]
    (by decide +kernel) (by decide +kernel) T0_d9

abbrev T0_d7 : ∀ x ∈ T0.drop 10, Bad x :=
  bad_drop (l := 1)
    [(2 ^ 80 + 3 ^ 9216, 3652)]
    (by decide +kernel) (by decide +kernel) T0_d8

abbrev T0_d6 : ∀ x ∈ T0.drop 9, Bad x :=
  bad_drop (l := 1)
    [(2 ^ 40 + 3 ^ 18032, 7146)]
    (by decide +kernel) (by decide +kernel) T0_d7

abbrev T0_d5 : ∀ x ∈ T0.drop 8, Bad x :=
  bad_drop (l := 1)
    [(2 ^ 32 + 3 ^ 16020, 6348)]
    (by decide +kernel) (by decide +kernel) T0_d6

abbrev T0_d4 : ∀ x ∈ T0.drop 5, Bad x :=
  bad_drop (l := 3)
    [(2 ^ 18 + 3 ^ 12490, 4950), (2 ^ 44 + 3 ^ 7800, 3091), (2 ^ 48 + 3 ^ 9365, 3711)]
    (by decide +kernel) (by decide +kernel) T0_d5

abbrev T0_d3 : ∀ x ∈ T0.drop 3, Bad x :=
  bad_drop (l := 2)
    [(2 ^ 16 + 3 ^ 15312, 6068), (2 ^ 41 + 3 ^ 9374, 3715)]
    (by decide +kernel) (by decide +kernel) T0_d4

abbrev T0_d2 : ∀ x ∈ T0.drop 2, Bad x :=
  bad_drop (l := 1)
    [(2 ^ 15 + 3 ^ 17648, 6993)]
    (by decide +kernel) (by decide +kernel) T0_d3

abbrev T0_d1 : ∀ x ∈ T0.drop 1, Bad x :=
  bad_drop (l := 1)
    [(2 ^ 29 + 3 ^ 9216, 3652)]
    (by decide +kernel) (by decide +kernel) T0_d2

abbrev T0_d0 : ∀ x ∈ T0.drop 0, Bad x :=
  bad_drop (l := 1)
    [(2 ^ 2 + 3 ^ 18786, 7444)]
    (by decide +kernel) (by decide +kernel) T0_d1

theorem T0_bad : ∀ x ∈ T0, Bad x := fun x hx => T0_d0 x hx

set_option maxRecDepth 100000 in
/-- Certificates for `k` in `[1, 1501)`. -/
def L0 : List ℕ :=
  [123953, 0, 1678889, 12240501121, 51773893, 3880905361, 0, 2537366633, 0, 0, 618510979, 5260529,
   1744993, 72251, 0, 1034449729, 80153, 1856147, 0, 0, 0, 384934201, 56629, 4707841, 14489,
   30681902771699, 334475041, 0, 10617707033651, 431801, 0, 0, 24215489, 20446369, 0, 43969,
   719377, 1936602467, 428091152441, 70309537, 4760201, 10529, 24001, 0, 18772662166756397681,
   9368632026433, 16927201, 84315141522206959246924961, 0, 13965697, 563041, 25309, 453351649,
   6494990869153, 0, 0, 739573817, 214282847496961, 20129, 0, 222903137, 0, 326867, 56923, 0,
   52632961, 136030409, 11057, 0, 27739, 0, 198529, 0, 101921, 0, 116453393581309, 46889, 244481,
   258721, 130043, 11777, 16498632193, 0, 1127062193, 70397514833, 1774121, 27017, 68359088029,
   705269, 262489, 12212820491, 0, 0, 902753, 310154417, 811691, 43277249, 719753, 0, 162856921,
   28001, 26849, 606077, 0, 0, 0, 1653521, 0, 7941139, 13633, 1708909, 2517379, 282241, 49409,
   9115957595819, 0, 1763539073, 0, 0, 0, 17872513, 42817078771, 0, 166457, 23873, 90353, 0,
   1040425121, 3514451035961, 92801, 3233962407799, 123593, 0, 23196659, 6775337, 0, 7408147,
   8723321, 14177, 81958753, 939713, 20129, 468320609, 0, 0, 0, 3005222694343, 0, 167873, 0,
   63506497, 38590457, 0, 725080801, 0, 81237300343, 32401, 14081, 77801, 0, 101921, 0, 0, 872369,
   176522209121, 70019, 651546465841, 14009, 0, 15019073, 23286284447201,
   240665683549516283516657, 7042404049, 85442627, 17569, 18855937, 116201, 536353, 92821, 15073,
   10590198329]

abbrev C0 : ∀ k, 1 ≤ k → k < 1 + 1500 → Good 37581 k :=
  rangeS_sound (Q := Q) T0_bad (by norm_num) 1500 1 L0 (by norm_num) (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Pairs `(a, b)` looked up by the sweep over `[1501, 3001)`: `2 ^ a + 3 ^ b` fails Fermat's test. -/
def T1 : List (ℕ × ℕ) :=
  [(791, 8760), (268, 11340), (332, 17955), (272, 10224), (416, 17388), (264, 11620), (816, 8492),
   (509, 17771), (1019, 8196), (512, 11760), (480, 17753), (836, 8060), (468, 17240),
   (522, 17669), (1155, 7052), (504, 16544), (616, 15552), (416, 10944), (641, 13616),
   (512, 17316), (1304, 7488), (605, 17459), (1331, 7488), (536, 15840), (464, 9264),
   (640, 13056), (713, 13200), (984, 8668), (729, 16304), (1376, 6912), (1481, 8190)]

abbrev T1_d22 : ∀ x ∈ T1.drop 31, Bad x := bad_end (by decide +kernel)

abbrev T1_d21 : ∀ x ∈ T1.drop 30, Bad x :=
  bad_drop (l := 1)
    [(2 ^ 1481 + 3 ^ 8190, 3246)]
    (by decide +kernel) (by decide +kernel) T1_d22

abbrev T1_d20 : ∀ x ∈ T1.drop 28, Bad x :=
  bad_drop (l := 2)
    [(2 ^ 729 + 3 ^ 16304, 6461), (2 ^ 1376 + 3 ^ 6912, 2739)]
    (by decide +kernel) (by decide +kernel) T1_d21

abbrev T1_d19 : ∀ x ∈ T1.drop 26, Bad x :=
  bad_drop (l := 2)
    [(2 ^ 713 + 3 ^ 13200, 5231), (2 ^ 984 + 3 ^ 8668, 3435)]
    (by decide +kernel) (by decide +kernel) T1_d20

abbrev T1_d18 : ∀ x ∈ T1.drop 24, Bad x :=
  bad_drop (l := 2)
    [(2 ^ 464 + 3 ^ 9264, 3671), (2 ^ 640 + 3 ^ 13056, 5174)]
    (by decide +kernel) (by decide +kernel) T1_d19

abbrev T1_d17 : ∀ x ∈ T1.drop 22, Bad x :=
  bad_drop (l := 2)
    [(2 ^ 1331 + 3 ^ 7488, 2968), (2 ^ 536 + 3 ^ 15840, 6277)]
    (by decide +kernel) (by decide +kernel) T1_d18

abbrev T1_d16 : ∀ x ∈ T1.drop 21, Bad x :=
  bad_drop (l := 1)
    [(2 ^ 605 + 3 ^ 17459, 6918)]
    (by decide +kernel) (by decide +kernel) T1_d17

abbrev T1_d15 : ∀ x ∈ T1.drop 20, Bad x :=
  bad_drop (l := 1)
    [(2 ^ 1304 + 3 ^ 7488, 2968)]
    (by decide +kernel) (by decide +kernel) T1_d16

abbrev T1_d14 : ∀ x ∈ T1.drop 19, Bad x :=
  bad_drop (l := 1)
    [(2 ^ 512 + 3 ^ 17316, 6862)]
    (by decide +kernel) (by decide +kernel) T1_d15

abbrev T1_d13 : ∀ x ∈ T1.drop 17, Bad x :=
  bad_drop (l := 2)
    [(2 ^ 416 + 3 ^ 10944, 4337), (2 ^ 641 + 3 ^ 13616, 5396)]
    (by decide +kernel) (by decide +kernel) T1_d14

abbrev T1_d12 : ∀ x ∈ T1.drop 16, Bad x :=
  bad_drop (l := 1)
    [(2 ^ 616 + 3 ^ 15552, 6163)]
    (by decide +kernel) (by decide +kernel) T1_d13

abbrev T1_d11 : ∀ x ∈ T1.drop 14, Bad x :=
  bad_drop (l := 2)
    [(2 ^ 1155 + 3 ^ 7052, 2795), (2 ^ 504 + 3 ^ 16544, 6556)]
    (by decide +kernel) (by decide +kernel) T1_d12

abbrev T1_d10 : ∀ x ∈ T1.drop 13, Bad x :=
  bad_drop (l := 1)
    [(2 ^ 522 + 3 ^ 17669, 7002)]
    (by decide +kernel) (by decide +kernel) T1_d11

abbrev T1_d9 : ∀ x ∈ T1.drop 12, Bad x :=
  bad_drop (l := 1)
    [(2 ^ 468 + 3 ^ 17240, 6832)]
    (by decide +kernel) (by decide +kernel) T1_d10

abbrev T1_d8 : ∀ x ∈ T1.drop 11, Bad x :=
  bad_drop (l := 1)
    [(2 ^ 836 + 3 ^ 8060, 3194)]
    (by decide +kernel) (by decide +kernel) T1_d9

abbrev T1_d7 : ∀ x ∈ T1.drop 10, Bad x :=
  bad_drop (l := 1)
    [(2 ^ 480 + 3 ^ 17753, 7035)]
    (by decide +kernel) (by decide +kernel) T1_d8

abbrev T1_d6 : ∀ x ∈ T1.drop 8, Bad x :=
  bad_drop (l := 2)
    [(2 ^ 1019 + 3 ^ 8196, 3248), (2 ^ 512 + 3 ^ 11760, 4660)]
    (by decide +kernel) (by decide +kernel) T1_d7

abbrev T1_d5 : ∀ x ∈ T1.drop 7, Bad x :=
  bad_drop (l := 1)
    [(2 ^ 509 + 3 ^ 17771, 7042)]
    (by decide +kernel) (by decide +kernel) T1_d6

abbrev T1_d4 : ∀ x ∈ T1.drop 5, Bad x :=
  bad_drop (l := 2)
    [(2 ^ 264 + 3 ^ 11620, 4605), (2 ^ 816 + 3 ^ 8492, 3365)]
    (by decide +kernel) (by decide +kernel) T1_d5

abbrev T1_d3 : ∀ x ∈ T1.drop 4, Bad x :=
  bad_drop (l := 1)
    [(2 ^ 416 + 3 ^ 17388, 6890)]
    (by decide +kernel) (by decide +kernel) T1_d4

abbrev T1_d2 : ∀ x ∈ T1.drop 3, Bad x :=
  bad_drop (l := 1)
    [(2 ^ 272 + 3 ^ 10224, 4052)]
    (by decide +kernel) (by decide +kernel) T1_d3

abbrev T1_d1 : ∀ x ∈ T1.drop 2, Bad x :=
  bad_drop (l := 1)
    [(2 ^ 332 + 3 ^ 17955, 7115)]
    (by decide +kernel) (by decide +kernel) T1_d2

abbrev T1_d0 : ∀ x ∈ T1.drop 0, Bad x :=
  bad_drop (l := 2)
    [(2 ^ 791 + 3 ^ 8760, 3472), (2 ^ 268 + 3 ^ 11340, 4494)]
    (by decide +kernel) (by decide +kernel) T1_d1

theorem T1_bad : ∀ x ∈ T1, Bad x := fun x hx => T1_d0 x hx

set_option maxRecDepth 100000 in
/-- Certificates for `k` in `[1501, 3001)`. -/
def L1 : List ℕ :=
  [81737, 271169, 533139331, 0, 1355513, 5696641, 14401, 0, 54305723, 994829551, 640104038593769,
   4788097, 14683, 0, 50955157653155199601, 82163, 85447, 0, 32321, 104145019871542258177, 0,
   36057760441, 21601, 102683137, 525709, 5645716577, 23041, 3569093377, 71059, 2180321849, 10273,
   1410289, 4439046964081, 6648553690900100449, 13154944409, 8049401, 0, 0, 37317395377927297, 0,
   0, 42078433, 0, 6017221051, 0, 610817, 0, 164881, 8823647857, 1874347001, 396314249, 19777,
   129275873773, 558913, 25601, 123298818465899, 26881, 1215209, 9997817, 1126361, 0,
   9678943900097229634063788465121, 41611441, 33024001, 0, 12704338963, 157241281, 147547,
   18390343, 568586849, 91841, 210743563, 2017409, 4071329, 23201, 0, 32833, 40911977, 127835707,
   107201, 16144369, 92489, 119129, 2100097, 0, 33773011912769, 1336422251, 68633, 9448456841,
   19441, 12713, 0, 244997503327, 110810881, 195212971, 10989409, 0, 248218297164737, 0, 0,
   2418991433, 709057, 501121, 50343323, 4176833, 48673, 8036993, 0, 3351553, 0, 0,
   80884728651497, 47137, 19777, 109187201, 0, 11003, 20921, 3097049, 36292105202833, 0, 0, 19979,
   101921, 584894137, 17032264433, 13121, 0, 5640904347062233, 22698257943499249, 0, 184476007, 0,
   10989859009, 35221, 1319419, 0, 17442156337, 57173201, 316769, 0, 27247321873, 2194556763361]

abbrev C1 : ∀ k, 1501 ≤ k → k < 1501 + 1500 → Good 37581 k :=
  rangeS_sound (Q := Q) T1_bad (by norm_num) 1500 1501 L1 (by norm_num) (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Pairs `(a, b)` looked up by the sweep over `[3001, 4501)`: `2 ^ a + 3 ^ b` fails Fermat's test. -/
def T2 : List (ℕ × ℕ) :=
  [(1008, 5756), (1314, 8626), (772, 13608), (576, 17243), (1512, 6880), (678, 17201),
   (800, 16704), (864, 5696), (1284, 8591), (512, 10800), (1568, 8448), (740, 17151),
   (750, 17129), (672, 17105), (1352, 8364), (848, 16080), (1458, 8542), (972, 5692),
   (1080, 4544), (1711, 6000), (928, 4752), (1400, 7296), (1192, 5664), (716, 16092),
   (904, 15968), (939, 16724), (928, 13520), (1536, 8432), (880, 15552), (1824, 8420),
   (1892, 8216), (928, 16784), (1000, 11424), (540, 11176), (1013, 15468), (1620, 8381),
   (876, 16739), (1408, 5184), (704, 7776), (832, 12960), (2141, 8324), (1760, 6144),
   (1724, 8316), (2048, 7524), (1088, 16368), (504, 11056), (1103, 15600), (2225, 6624),
   (2228, 6552), (1116, 16556)]

abbrev T2_d25 : ∀ x ∈ T2.drop 50, Bad x := bad_end (by decide +kernel)

abbrev T2_d24 : ∀ x ∈ T2.drop 49, Bad x :=
  bad_drop (l := 1)
    [(2 ^ 1116 + 3 ^ 16556, 6561)]
    (by decide +kernel) (by decide +kernel) T2_d25

abbrev T2_d23 : ∀ x ∈ T2.drop 46, Bad x :=
  bad_drop (l := 3)
    [(2 ^ 1103 + 3 ^ 15600, 6182), (2 ^ 2225 + 3 ^ 6624, 2625), (2 ^ 2228 + 3 ^ 6552, 2597)]
    (by decide +kernel) (by decide +kernel) T2_d24

abbrev T2_d22 : ∀ x ∈ T2.drop 45, Bad x :=
  bad_drop (l := 1)
    [(2 ^ 504 + 3 ^ 11056, 4381)]
    (by decide +kernel) (by decide +kernel) T2_d23

abbrev T2_d21 : ∀ x ∈ T2.drop 44, Bad x :=
  bad_drop (l := 1)
    [(2 ^ 1088 + 3 ^ 16368, 6486)]
    (by decide +kernel) (by decide +kernel) T2_d22

abbrev T2_d20 : ∀ x ∈ T2.drop 42, Bad x :=
  bad_drop (l := 2)
    [(2 ^ 1724 + 3 ^ 8316, 3296), (2 ^ 2048 + 3 ^ 7524, 2982)]
    (by decide +kernel) (by decide +kernel) T2_d21

abbrev T2_d19 : ∀ x ∈ T2.drop 38, Bad x :=
  bad_drop (l := 4)
    [(2 ^ 704 + 3 ^ 7776, 3082), (2 ^ 832 + 3 ^ 12960, 5136), (2 ^ 2141 + 3 ^ 8324, 3299),
     (2 ^ 1760 + 3 ^ 6144, 2435)]
    (by decide +kernel) (by decide +kernel) T2_d20

abbrev T2_d18 : ∀ x ∈ T2.drop 36, Bad x :=
  bad_drop (l := 2)
    [(2 ^ 876 + 3 ^ 16739, 6633), (2 ^ 1408 + 3 ^ 5184, 2055)]
    (by decide +kernel) (by decide +kernel) T2_d19

abbrev T2_d17 : ∀ x ∈ T2.drop 34, Bad x :=
  bad_drop (l := 2)
    [(2 ^ 1013 + 3 ^ 15468, 6130), (2 ^ 1620 + 3 ^ 8381, 3321)]
    (by decide +kernel) (by decide +kernel) T2_d18

abbrev T2_d16 : ∀ x ∈ T2.drop 32, Bad x :=
  bad_drop (l := 2)
    [(2 ^ 1000 + 3 ^ 11424, 4527), (2 ^ 540 + 3 ^ 11176, 4429)]
    (by decide +kernel) (by decide +kernel) T2_d17

abbrev T2_d15 : ∀ x ∈ T2.drop 30, Bad x :=
  bad_drop (l := 2)
    [(2 ^ 1892 + 3 ^ 8216, 3256), (2 ^ 928 + 3 ^ 16784, 6651)]
    (by decide +kernel) (by decide +kernel) T2_d16

abbrev T2_d14 : ∀ x ∈ T2.drop 28, Bad x :=
  bad_drop (l := 2)
    [(2 ^ 880 + 3 ^ 15552, 6163), (2 ^ 1824 + 3 ^ 8420, 3337)]
    (by decide +kernel) (by decide +kernel) T2_d15

abbrev T2_d13 : ∀ x ∈ T2.drop 26, Bad x :=
  bad_drop (l := 2)
    [(2 ^ 928 + 3 ^ 13520, 5358), (2 ^ 1536 + 3 ^ 8432, 3342)]
    (by decide +kernel) (by decide +kernel) T2_d14

abbrev T2_d12 : ∀ x ∈ T2.drop 25, Bad x :=
  bad_drop (l := 1)
    [(2 ^ 939 + 3 ^ 16724, 6627)]
    (by decide +kernel) (by decide +kernel) T2_d13

abbrev T2_d11 : ∀ x ∈ T2.drop 24, Bad x :=
  bad_drop (l := 1)
    [(2 ^ 904 + 3 ^ 15968, 6328)]
    (by decide +kernel) (by decide +kernel) T2_d12

abbrev T2_d10 : ∀ x ∈ T2.drop 23, Bad x :=
  bad_drop (l := 1)
    [(2 ^ 716 + 3 ^ 16092, 6377)]
    (by decide +kernel) (by decide +kernel) T2_d11

abbrev T2_d9 : ∀ x ∈ T2.drop 16, Bad x :=
  bad_drop (l := 7)
    [(2 ^ 1458 + 3 ^ 8542, 3385), (2 ^ 972 + 3 ^ 5692, 2256), (2 ^ 1080 + 3 ^ 4544, 1801),
     (2 ^ 1711 + 3 ^ 6000, 2378), (2 ^ 928 + 3 ^ 4752, 1883), (2 ^ 1400 + 3 ^ 7296, 2891),
     (2 ^ 1192 + 3 ^ 5664, 2245)]
    (by decide +kernel) (by decide +kernel) T2_d10

abbrev T2_d8 : ∀ x ∈ T2.drop 14, Bad x :=
  bad_drop (l := 2)
    [(2 ^ 1352 + 3 ^ 8364, 3315), (2 ^ 848 + 3 ^ 16080, 6372)]
    (by decide +kernel) (by decide +kernel) T2_d9

abbrev T2_d7 : ∀ x ∈ T2.drop 13, Bad x :=
  bad_drop (l := 1)
    [(2 ^ 672 + 3 ^ 17105, 6778)]
    (by decide +kernel) (by decide +kernel) T2_d8

abbrev T2_d6 : ∀ x ∈ T2.drop 12, Bad x :=
  bad_drop (l := 1)
    [(2 ^ 750 + 3 ^ 17129, 6788)]
    (by decide +kernel) (by decide +kernel) T2_d7

abbrev T2_d5 : ∀ x ∈ T2.drop 11, Bad x :=
  bad_drop (l := 1)
    [(2 ^ 740 + 3 ^ 17151, 6796)]
    (by decide +kernel) (by decide +kernel) T2_d6

abbrev T2_d4 : ∀ x ∈ T2.drop 8, Bad x :=
  bad_drop (l := 3)
    [(2 ^ 1284 + 3 ^ 8591, 3405), (2 ^ 512 + 3 ^ 10800, 4280), (2 ^ 1568 + 3 ^ 8448, 3348)]
    (by decide +kernel) (by decide +kernel) T2_d5

abbrev T2_d3 : ∀ x ∈ T2.drop 6, Bad x :=
  bad_drop (l := 2)
    [(2 ^ 800 + 3 ^ 16704, 6619), (2 ^ 864 + 3 ^ 5696, 2257)]
    (by decide +kernel) (by decide +kernel) T2_d4

abbrev T2_d2 : ∀ x ∈ T2.drop 5, Bad x :=
  bad_drop (l := 1)
    [(2 ^ 678 + 3 ^ 17201, 6816)]
    (by decide +kernel) (by decide +kernel) T2_d3

abbrev T2_d1 : ∀ x ∈ T2.drop 3, Bad x :=
  bad_drop (l := 2)
    [(2 ^ 576 + 3 ^ 17243, 6833), (2 ^ 1512 + 3 ^ 6880, 2727)]
    (by decide +kernel) (by decide +kernel) T2_d2

abbrev T2_d0 : ∀ x ∈ T2.drop 0, Bad x :=
  bad_drop (l := 3)
    [(2 ^ 1008 + 3 ^ 5756, 2281), (2 ^ 1314 + 3 ^ 8626, 3418), (2 ^ 772 + 3 ^ 13608, 5393)]
    (by decide +kernel) (by decide +kernel) T2_d1

theorem T2_bad : ∀ x ∈ T2, Bad x := fun x hx => T2_d0 x hx

set_option maxRecDepth 100000 in
/-- Certificates for `k` in `[3001, 4501)`. -/
def L2 : List ℕ :=
  [10091, 857009, 0, 35535926977, 0, 508307131, 0, 0, 8135068431667, 269923, 425473, 2679617,
   12343393, 0, 927313, 0, 13160370662095361, 85009, 760170049, 67753472687569, 0, 0, 0,
   598853033417, 16481, 2403805360549, 7402303, 12289, 0, 0, 0, 409177, 755719, 0, 2086321,
   15435288683411, 0, 0, 0, 139210621441, 0, 6156089, 0, 3210501857, 44482831, 0, 665089, 7300963,
   0, 524203, 0, 0, 56427367267, 44257, 7158060434113, 3188791, 0, 651169, 0, 98689, 2851873, 0,
   69473, 17924209, 105649, 39041, 38654608403, 244573246102529, 22073, 154479603329, 11489,
   30342709, 88721, 0, 207329, 0, 1210421081, 2190246433, 15083, 13613, 35617, 0, 36913, 12535937,
   22071041, 0, 124518473, 0, 33521, 2289312995201, 10889, 298723, 30203233, 66912903793, 0,
   13711, 3387348783977, 200009, 129313, 19433, 0, 0, 37007609, 0, 0, 0, 2484673, 2472929, 19979,
   60521, 65539, 8521561, 65729, 0, 59009, 1276638920929, 1361291, 5675838473, 1366851931, 19379,
   97169, 27961, 3865837081, 0, 120833, 0, 0, 90173926328269362433, 7262161567907, 0,
   118574071451186961840641, 86939617, 0, 219109721, 0, 123621676854787, 3699457, 12577, 488641,
   955925107, 0, 2317057, 0, 0, 0, 244040689, 3246547, 8179729, 0, 0, 282696331, 0, 88237777,
   1213033]

abbrev C2 : ∀ k, 3001 ≤ k → k < 3001 + 1500 → Good 37581 k :=
  rangeS_sound (Q := Q) T2_bad (by norm_num) 1500 3001 L2 (by norm_num) (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Pairs `(a, b)` looked up by the sweep over `[4501, 6001)`: `2 ^ a + 3 ^ b` fails Fermat's test. -/
def T3 : List (ℕ × ℕ) :=
  [(736, 10800), (2184, 7876), (1440, 5456), (1216, 16356), (1944, 6160), (1232, 13056),
   (1440, 8128), (2525, 6504), (2178, 8122), (2549, 7992), (2000, 8112), (2573, 8108),
   (1289, 16211), (1232, 15248), (2589, 7616), (864, 10480), (2096, 7728), (1048, 16160),
   (880, 8608), (1312, 15180), (2304, 7568), (896, 10692), (936, 16025), (1112, 12864),
   (1188, 16004), (928, 10396), (2756, 6380), (2841, 7760), (2320, 7456), (2919, 7772),
   (2921, 6798), (1408, 15440), (784, 9504), (1728, 4780)]

abbrev T3_d16 : ∀ x ∈ T3.drop 34, Bad x := bad_end (by decide +kernel)

abbrev T3_d15 : ∀ x ∈ T3.drop 32, Bad x :=
  bad_drop (l := 2)
    [(2 ^ 784 + 3 ^ 9504, 3766), (2 ^ 1728 + 3 ^ 4780, 1895)]
    (by decide +kernel) (by decide +kernel) T3_d16

abbrev T3_d14 : ∀ x ∈ T3.drop 30, Bad x :=
  bad_drop (l := 2)
    [(2 ^ 2921 + 3 ^ 6798, 2694), (2 ^ 1408 + 3 ^ 15440, 6118)]
    (by decide +kernel) (by decide +kernel) T3_d15

abbrev T3_d13 : ∀ x ∈ T3.drop 25, Bad x :=
  bad_drop (l := 5)
    [(2 ^ 928 + 3 ^ 10396, 4120), (2 ^ 2756 + 3 ^ 6380, 2529), (2 ^ 2841 + 3 ^ 7760, 3075),
     (2 ^ 2320 + 3 ^ 7456, 2955), (2 ^ 2919 + 3 ^ 7772, 3080)]
    (by decide +kernel) (by decide +kernel) T3_d14

abbrev T3_d12 : ∀ x ∈ T3.drop 24, Bad x :=
  bad_drop (l := 1)
    [(2 ^ 1188 + 3 ^ 16004, 6342)]
    (by decide +kernel) (by decide +kernel) T3_d13

abbrev T3_d11 : ∀ x ∈ T3.drop 23, Bad x :=
  bad_drop (l := 1)
    [(2 ^ 1112 + 3 ^ 12864, 5098)]
    (by decide +kernel) (by decide +kernel) T3_d12

abbrev T3_d10 : ∀ x ∈ T3.drop 22, Bad x :=
  bad_drop (l := 1)
    [(2 ^ 936 + 3 ^ 16025, 6350)]
    (by decide +kernel) (by decide +kernel) T3_d11

abbrev T3_d9 : ∀ x ∈ T3.drop 21, Bad x :=
  bad_drop (l := 1)
    [(2 ^ 896 + 3 ^ 10692, 4237)]
    (by decide +kernel) (by decide +kernel) T3_d10

abbrev T3_d8 : ∀ x ∈ T3.drop 19, Bad x :=
  bad_drop (l := 2)
    [(2 ^ 1312 + 3 ^ 15180, 6015), (2 ^ 2304 + 3 ^ 7568, 2999)]
    (by decide +kernel) (by decide +kernel) T3_d9

abbrev T3_d7 : ∀ x ∈ T3.drop 17, Bad x :=
  bad_drop (l := 2)
    [(2 ^ 1048 + 3 ^ 16160, 6404), (2 ^ 880 + 3 ^ 8608, 3411)]
    (by decide +kernel) (by decide +kernel) T3_d8

abbrev T3_d6 : ∀ x ∈ T3.drop 15, Bad x :=
  bad_drop (l := 2)
    [(2 ^ 864 + 3 ^ 10480, 4153), (2 ^ 2096 + 3 ^ 7728, 3063)]
    (by decide +kernel) (by decide +kernel) T3_d7

abbrev T3_d5 : ∀ x ∈ T3.drop 13, Bad x :=
  bad_drop (l := 2)
    [(2 ^ 1232 + 3 ^ 15248, 6042), (2 ^ 2589 + 3 ^ 7616, 3018)]
    (by decide +kernel) (by decide +kernel) T3_d6

abbrev T3_d4 : ∀ x ∈ T3.drop 12, Bad x :=
  bad_drop (l := 1)
    [(2 ^ 1289 + 3 ^ 16211, 6424)]
    (by decide +kernel) (by decide +kernel) T3_d5

abbrev T3_d3 : ∀ x ∈ T3.drop 9, Bad x :=
  bad_drop (l := 3)
    [(2 ^ 2549 + 3 ^ 7992, 3167), (2 ^ 2000 + 3 ^ 8112, 3215), (2 ^ 2573 + 3 ^ 8108, 3213)]
    (by decide +kernel) (by decide +kernel) T3_d4

abbrev T3_d2 : ∀ x ∈ T3.drop 5, Bad x :=
  bad_drop (l := 4)
    [(2 ^ 1232 + 3 ^ 13056, 5174), (2 ^ 1440 + 3 ^ 8128, 3221), (2 ^ 2525 + 3 ^ 6504, 2578),
     (2 ^ 2178 + 3 ^ 8122, 3219)]
    (by decide +kernel) (by decide +kernel) T3_d3

abbrev T3_d1 : ∀ x ∈ T3.drop 3, Bad x :=
  bad_drop (l := 2)
    [(2 ^ 1216 + 3 ^ 16356, 6481), (2 ^ 1944 + 3 ^ 6160, 2441)]
    (by decide +kernel) (by decide +kernel) T3_d2

abbrev T3_d0 : ∀ x ∈ T3.drop 0, Bad x :=
  bad_drop (l := 3)
    [(2 ^ 736 + 3 ^ 10800, 4280), (2 ^ 2184 + 3 ^ 7876, 3121), (2 ^ 1440 + 3 ^ 5456, 2162)]
    (by decide +kernel) (by decide +kernel) T3_d1

theorem T3_bad : ∀ x ∈ T3, Bad x := fun x hx => T3_d0 x hx

set_option maxRecDepth 100000 in
/-- Certificates for `k` in `[4501, 6001)`. -/
def L3 : List ℕ :=
  [92899, 0, 47085002295553, 69827, 989943307, 132830153, 0, 1820302976761, 1918979,
   1793647253537, 246937, 132949414398041, 652417, 14051, 393665014993, 4050209, 191137, 19777, 0,
   30577, 196912993, 0, 1323041, 91393, 22271201, 7925220141889, 842169482641, 906011, 9262361, 0,
   16481, 0, 134655804449, 314113, 74561, 75991033, 0, 1873769, 4945673, 50028636809361851, 21193,
   0, 310721, 6756241, 112741, 85601, 0, 119251681, 0, 0, 13009, 33889, 38977, 0, 6006761, 0, 0,
   0, 47569, 2679559, 5273053, 0, 4709610089, 0, 97037761, 14401, 24534401, 0, 0, 3973649, 0,
   68829661, 239489, 133201, 263489, 290113, 110710049, 1277863, 15361, 0, 9879641,
   8844995547391802545048092018817, 0, 49993162081, 9482612897, 58352641, 396043, 28023091, 22619,
   8172481, 0, 25601, 39670723, 2714885377, 0, 0, 0, 754446211, 191449, 2215833457249, 660281, 0,
   10037532480257, 2009377, 0, 75180107, 118757716653529, 8587769, 2421553, 14177, 9954407329,
   71569, 19273, 3121913, 372833, 0, 60816858743041, 0, 0, 10177, 60631, 2262192113, 0,
   1239821377, 0, 1768523, 444753868193, 10433, 153089, 160135465677977, 0, 13074079]

abbrev C3 : ∀ k, 4501 ≤ k → k < 4501 + 1500 → Good 37581 k :=
  rangeS_sound (Q := Q) T3_bad (by norm_num) 1500 4501 L3 (by norm_num) (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Pairs `(a, b)` looked up by the sweep over `[6001, 7501)`: `2 ^ a + 3 ^ b` fails Fermat's test. -/
def T4 : List (ℕ × ℕ) :=
  [(1212, 15755), (2864, 7869), (1936, 4160), (1024, 8964), (2052, 5236), (1496, 15120),
   (1048, 8928), (832, 10404), (1595, 13368), (1616, 14352), (1836, 5180), (3245, 6216),
   (3275, 5936), (3303, 7280), (1328, 14256), (3359, 7116), (2680, 6048), (3168, 7360),
   (3276, 6164), (1136, 9504), (1716, 12284), (1724, 15060), (3479, 7500), (1711, 15048),
   (2520, 7643), (920, 10176), (3551, 6510), (3344, 7488), (1424, 14672), (1144, 9396),
   (1792, 14768), (3743, 7320)]

abbrev T4_d12 : ∀ x ∈ T4.drop 32, Bad x := bad_end (by decide +kernel)

abbrev T4_d11 : ∀ x ∈ T4.drop 30, Bad x :=
  bad_drop (l := 2)
    [(2 ^ 1792 + 3 ^ 14768, 5852), (2 ^ 3743 + 3 ^ 7320, 2901)]
    (by decide +kernel) (by decide +kernel) T4_d12

abbrev T4_d10 : ∀ x ∈ T4.drop 28, Bad x :=
  bad_drop (l := 2)
    [(2 ^ 1424 + 3 ^ 14672, 5814), (2 ^ 1144 + 3 ^ 9396, 3724)]
    (by decide +kernel) (by decide +kernel) T4_d11

abbrev T4_d9 : ∀ x ∈ T4.drop 25, Bad x :=
  bad_drop (l := 3)
    [(2 ^ 920 + 3 ^ 10176, 4033), (2 ^ 3551 + 3 ^ 6510, 2580), (2 ^ 3344 + 3 ^ 7488, 2968)]
    (by decide +kernel) (by decide +kernel) T4_d10

abbrev T4_d8 : ∀ x ∈ T4.drop 23, Bad x :=
  bad_drop (l := 2)
    [(2 ^ 1711 + 3 ^ 15048, 5963), (2 ^ 2520 + 3 ^ 7643, 3029)]
    (by decide +kernel) (by decide +kernel) T4_d9

abbrev T4_d7 : ∀ x ∈ T4.drop 21, Bad x :=
  bad_drop (l := 2)
    [(2 ^ 1724 + 3 ^ 15060, 5968), (2 ^ 3479 + 3 ^ 7500, 2972)]
    (by decide +kernel) (by decide +kernel) T4_d8

abbrev T4_d6 : ∀ x ∈ T4.drop 17, Bad x :=
  bad_drop (l := 4)
    [(2 ^ 3168 + 3 ^ 7360, 2917), (2 ^ 3276 + 3 ^ 6164, 2443), (2 ^ 1136 + 3 ^ 9504, 3766),
     (2 ^ 1716 + 3 ^ 12284, 4868)]
    (by decide +kernel) (by decide +kernel) T4_d7

abbrev T4_d5 : ∀ x ∈ T4.drop 13, Bad x :=
  bad_drop (l := 4)
    [(2 ^ 3303 + 3 ^ 7280, 2885), (2 ^ 1328 + 3 ^ 14256, 5649), (2 ^ 3359 + 3 ^ 7116, 2820),
     (2 ^ 2680 + 3 ^ 6048, 2397)]
    (by decide +kernel) (by decide +kernel) T4_d6

abbrev T4_d4 : ∀ x ∈ T4.drop 9, Bad x :=
  bad_drop (l := 4)
    [(2 ^ 1616 + 3 ^ 14352, 5687), (2 ^ 1836 + 3 ^ 5180, 2053), (2 ^ 3245 + 3 ^ 6216, 2464),
     (2 ^ 3275 + 3 ^ 5936, 2353)]
    (by decide +kernel) (by decide +kernel) T4_d5

abbrev T4_d3 : ∀ x ∈ T4.drop 8, Bad x :=
  bad_drop (l := 1)
    [(2 ^ 1595 + 3 ^ 13368, 5297)]
    (by decide +kernel) (by decide +kernel) T4_d4

abbrev T4_d2 : ∀ x ∈ T4.drop 6, Bad x :=
  bad_drop (l := 2)
    [(2 ^ 1048 + 3 ^ 8928, 3538), (2 ^ 832 + 3 ^ 10404, 4123)]
    (by decide +kernel) (by decide +kernel) T4_d3

abbrev T4_d1 : ∀ x ∈ T4.drop 3, Bad x :=
  bad_drop (l := 3)
    [(2 ^ 1024 + 3 ^ 8964, 3552), (2 ^ 2052 + 3 ^ 5236, 2075), (2 ^ 1496 + 3 ^ 15120, 5992)]
    (by decide +kernel) (by decide +kernel) T4_d2

abbrev T4_d0 : ∀ x ∈ T4.drop 0, Bad x :=
  bad_drop (l := 3)
    [(2 ^ 1212 + 3 ^ 15755, 6243), (2 ^ 2864 + 3 ^ 7869, 3119), (2 ^ 1936 + 3 ^ 4160, 1649)]
    (by decide +kernel) (by decide +kernel) T4_d1

theorem T4_bad : ∀ x ∈ T4, Bad x := fun x hx => T4_d0 x hx

set_option maxRecDepth 100000 in
/-- Certificates for `k` in `[6001, 7501)`. -/
def L4 : List ℕ :=
  [51445129, 27851, 183809, 0, 0, 2218361, 0, 1345691, 0, 19073, 0, 27673, 109931839937, 18049,
   342049, 3032041, 27361, 11369, 64553473, 12289, 11492846929, 2240321, 15576577, 14629, 439577,
   15679, 21871937, 0, 0, 264331, 18861943297, 0, 825311237814953, 0, 119033, 101921, 3018919,
   81349153, 14401, 25411, 27361, 0, 0, 0, 47521, 25981, 4651021, 548116259609, 0, 8673011,
   9995812961009, 964289, 382073, 17569, 0, 21601, 250697506921, 140523946513, 452968024492609,
   37249099, 239137, 0, 119507257, 581911838689, 0, 0, 272761, 658807, 0, 0, 2751041, 158449,
   252001, 62135971, 52945855363, 49003, 390033820801, 4961129, 0, 248087991937, 0, 10957, 0,
   27059, 10581937, 141568808011, 0, 0, 2269481, 4494781961, 50849, 0, 252641, 108289, 36097,
   484609, 0, 154409, 4331513761, 5528357729, 0, 1272001, 0, 129089, 123593, 12377,
   10968634427801, 0, 182561, 107377, 961313, 11801, 17952953, 32609, 2260446382531, 21612445531,
   20212481, 188635841, 226753, 0, 5401027, 2291579455729, 15233, 0, 136753, 71809, 18433, 14629,
   0]

abbrev C4 : ∀ k, 6001 ≤ k → k < 6001 + 1500 → Good 37581 k :=
  rangeS_sound (Q := Q) T4_bad (by norm_num) 1500 6001 L4 (by norm_num) (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Pairs `(a, b)` looked up by the sweep over `[7501, 9001)`: `2 ^ a + 3 ^ b` fails Fermat's test. -/
def T5 : List (ℕ × ℕ) :=
  [(3779, 7056), (880, 9216), (1264, 9792), (1730, 14973), (1904, 14544), (3288, 7475),
   (1925, 14939), (1808, 14931), (1288, 9948), (3648, 7168), (1552, 14016), (2464, 4608),
   (3140, 7304), (1964, 14861), (3953, 7200), (3164, 5832), (2656, 3312), (3660, 7379),
   (1072, 9828), (2376, 4916), (4043, 7373), (2024, 14741), (1344, 13856), (3920, 6768),
   (1958, 14673), (4136, 6880), (4155, 5852), (2080, 12096), (1676, 14595), (1408, 9360),
   (2121, 10120), (2592, 3520), (2112, 11600), (1848, 14429), (4373, 6648), (2928, 4796),
   (2344, 4320), (1536, 14000), (2520, 3824), (1772, 14355), (3828, 7160), (2808, 4768)]

abbrev T5_d17 : ∀ x ∈ T5.drop 42, Bad x := bad_end (by decide +kernel)

abbrev T5_d16 : ∀ x ∈ T5.drop 39, Bad x :=
  bad_drop (l := 3)
    [(2 ^ 1772 + 3 ^ 14355, 5689), (2 ^ 3828 + 3 ^ 7160, 2838), (2 ^ 2808 + 3 ^ 4768, 1890)]
    (by decide +kernel) (by decide +kernel) T5_d17

abbrev T5_d15 : ∀ x ∈ T5.drop 37, Bad x :=
  bad_drop (l := 2)
    [(2 ^ 1536 + 3 ^ 14000, 5548), (2 ^ 2520 + 3 ^ 3824, 1516)]
    (by decide +kernel) (by decide +kernel) T5_d16

abbrev T5_d14 : ∀ x ∈ T5.drop 33, Bad x :=
  bad_drop (l := 4)
    [(2 ^ 1848 + 3 ^ 14429, 5718), (2 ^ 4373 + 3 ^ 6648, 2635), (2 ^ 2928 + 3 ^ 4796, 1901),
     (2 ^ 2344 + 3 ^ 4320, 1712)]
    (by decide +kernel) (by decide +kernel) T5_d15

abbrev T5_d13 : ∀ x ∈ T5.drop 30, Bad x :=
  bad_drop (l := 3)
    [(2 ^ 2121 + 3 ^ 10120, 4010), (2 ^ 2592 + 3 ^ 3520, 1395), (2 ^ 2112 + 3 ^ 11600, 4597)]
    (by decide +kernel) (by decide +kernel) T5_d14

abbrev T5_d12 : ∀ x ∈ T5.drop 28, Bad x :=
  bad_drop (l := 2)
    [(2 ^ 1676 + 3 ^ 14595, 5784), (2 ^ 1408 + 3 ^ 9360, 3709)]
    (by decide +kernel) (by decide +kernel) T5_d13

abbrev T5_d11 : ∀ x ∈ T5.drop 27, Bad x :=
  bad_drop (l := 1)
    [(2 ^ 2080 + 3 ^ 12096, 4793)]
    (by decide +kernel) (by decide +kernel) T5_d12

abbrev T5_d10 : ∀ x ∈ T5.drop 24, Bad x :=
  bad_drop (l := 3)
    [(2 ^ 1958 + 3 ^ 14673, 5815), (2 ^ 4136 + 3 ^ 6880, 2727), (2 ^ 4155 + 3 ^ 5852, 2319)]
    (by decide +kernel) (by decide +kernel) T5_d11

abbrev T5_d9 : ∀ x ∈ T5.drop 22, Bad x :=
  bad_drop (l := 2)
    [(2 ^ 1344 + 3 ^ 13856, 5491), (2 ^ 3920 + 3 ^ 6768, 2682)]
    (by decide +kernel) (by decide +kernel) T5_d10

abbrev T5_d8 : ∀ x ∈ T5.drop 21, Bad x :=
  bad_drop (l := 1)
    [(2 ^ 2024 + 3 ^ 14741, 5841)]
    (by decide +kernel) (by decide +kernel) T5_d9

abbrev T5_d7 : ∀ x ∈ T5.drop 17, Bad x :=
  bad_drop (l := 4)
    [(2 ^ 3660 + 3 ^ 7379, 2924), (2 ^ 1072 + 3 ^ 9828, 3895), (2 ^ 2376 + 3 ^ 4916, 1948),
     (2 ^ 4043 + 3 ^ 7373, 2922)]
    (by decide +kernel) (by decide +kernel) T5_d8

abbrev T5_d6 : ∀ x ∈ T5.drop 13, Bad x :=
  bad_drop (l := 4)
    [(2 ^ 1964 + 3 ^ 14861, 5889), (2 ^ 3953 + 3 ^ 7200, 2853), (2 ^ 3164 + 3 ^ 5832, 2311),
     (2 ^ 2656 + 3 ^ 3312, 1313)]
    (by decide +kernel) (by decide +kernel) T5_d7

abbrev T5_d5 : ∀ x ∈ T5.drop 9, Bad x :=
  bad_drop (l := 4)
    [(2 ^ 3648 + 3 ^ 7168, 2841), (2 ^ 1552 + 3 ^ 14016, 5554), (2 ^ 2464 + 3 ^ 4608, 1826),
     (2 ^ 3140 + 3 ^ 7304, 2895)]
    (by decide +kernel) (by decide +kernel) T5_d6

abbrev T5_d4 : ∀ x ∈ T5.drop 7, Bad x :=
  bad_drop (l := 2)
    [(2 ^ 1808 + 3 ^ 14931, 5917), (2 ^ 1288 + 3 ^ 9948, 3942)]
    (by decide +kernel) (by decide +kernel) T5_d5

abbrev T5_d3 : ∀ x ∈ T5.drop 6, Bad x :=
  bad_drop (l := 1)
    [(2 ^ 1925 + 3 ^ 14939, 5920)]
    (by decide +kernel) (by decide +kernel) T5_d4

abbrev T5_d2 : ∀ x ∈ T5.drop 4, Bad x :=
  bad_drop (l := 2)
    [(2 ^ 1904 + 3 ^ 14544, 5763), (2 ^ 3288 + 3 ^ 7475, 2962)]
    (by decide +kernel) (by decide +kernel) T5_d3

abbrev T5_d1 : ∀ x ∈ T5.drop 3, Bad x :=
  bad_drop (l := 1)
    [(2 ^ 1730 + 3 ^ 14973, 5933)]
    (by decide +kernel) (by decide +kernel) T5_d2

abbrev T5_d0 : ∀ x ∈ T5.drop 0, Bad x :=
  bad_drop (l := 3)
    [(2 ^ 3779 + 3 ^ 7056, 2796), (2 ^ 880 + 3 ^ 9216, 3652), (2 ^ 1264 + 3 ^ 9792, 3880)]
    (by decide +kernel) (by decide +kernel) T5_d1

theorem T5_bad : ∀ x ∈ T5, Bad x := fun x hx => T5_d0 x hx

set_option maxRecDepth 100000 in
/-- Certificates for `k` in `[7501, 9001)`. -/
def L5 : List ℕ :=
  [6270933560833, 395589059, 83873, 16729777, 234193, 135353, 0, 0, 102544339, 123787, 0, 254833,
   0, 20731, 0, 42209, 0, 789126588388609, 211243169, 15137, 0, 128257, 0, 1481849, 0, 0, 0,
   2175713, 76001, 0, 49893121, 19959889, 1494956216707, 0, 0, 9145489, 663661771, 577153, 0,
   11953, 0, 800497, 1020961, 106965569537, 40841, 399188686229076818881, 465281, 22193,
   4782851531678886034529, 117979, 0, 5860052833, 0, 34064489, 0, 0, 42805793, 80273, 0, 1044569,
   0, 12886428717632177, 31157317, 0, 29537, 504126241, 0, 64609, 24057861478541106141697,
   13596049, 9956113, 0, 35809, 262147, 27997, 142169, 0, 379073, 30193021, 1637161, 27361, 71569,
   0, 162529, 555393182398289, 585569, 1485761, 73133369, 0, 0, 10001281, 28597, 6774412067,
   4799323, 2862113, 35893102913, 0, 0, 53633, 15570761, 1523044961, 52609, 819913048341900353,
   17351681, 0, 159233, 15881, 39217, 701629, 32363, 12801793, 0, 19132097, 27697, 2041537, 76289,
   9305089, 15073, 9127873, 18481, 15233, 300042217, 0, 1873827379, 1858369, 0, 119297,
   1002542509, 78059, 13720666121, 129943955894369, 160063577, 0, 1694270537, 0, 9686113, 766273,
   0, 0, 29636683, 0, 2806800769, 5962497017, 52609, 2079769, 0, 1310585953, 0, 41177, 2113003,
   109553792737]

abbrev C5 : ∀ k, 7501 ≤ k → k < 7501 + 1500 → Good 37581 k :=
  rangeS_sound (Q := Q) T5_bad (by norm_num) 1500 7501 L5 (by norm_num) (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Pairs `(a, b)` looked up by the sweep over `[9001, 10501)`: `2 ^ a + 3 ^ b` fails Fermat's test. -/
def T6 : List (ℕ × ℕ) :=
  [(2256, 11420), (2291, 11364), (2301, 11300), (2308, 11336), (2464, 4720), (1856, 13392),
   (2200, 14144), (2324, 14141), (1600, 11664), (3752, 5616), (2052, 11276), (2208, 14081),
   (4733, 7028), (4628, 6380), (4608, 6160), (2046, 14009), (4496, 5600), (2393, 12000),
   (3208, 4656), (3680, 6864), (3860, 6981), (2584, 4400), (3040, 3584), (2444, 13901),
   (1964, 13875), (1644, 7384), (1536, 8380), (4964, 6660), (2112, 13520), (2280, 13763),
   (2485, 13568), (2112, 10964), (1344, 9136), (1696, 9132), (5096, 6640), (5105, 4224),
   (2552, 10080), (3412, 3780), (5216, 6160), (5096, 5104), (5243, 5940), (4928, 6240)]

abbrev T6_d16 : ∀ x ∈ T6.drop 42, Bad x := bad_end (by decide +kernel)

abbrev T6_d15 : ∀ x ∈ T6.drop 38, Bad x :=
  bad_drop (l := 4)
    [(2 ^ 5216 + 3 ^ 6160, 2441), (2 ^ 5096 + 3 ^ 5104, 2023), (2 ^ 5243 + 3 ^ 5940, 2354),
     (2 ^ 4928 + 3 ^ 6240, 2473)]
    (by decide +kernel) (by decide +kernel) T6_d16

abbrev T6_d14 : ∀ x ∈ T6.drop 32, Bad x :=
  bad_drop (l := 6)
    [(2 ^ 1344 + 3 ^ 9136, 3621), (2 ^ 1696 + 3 ^ 9132, 3619), (2 ^ 5096 + 3 ^ 6640, 2632),
     (2 ^ 5105 + 3 ^ 4224, 1674), (2 ^ 2552 + 3 ^ 10080, 3995), (2 ^ 3412 + 3 ^ 3780, 1498)]
    (by decide +kernel) (by decide +kernel) T6_d15

abbrev T6_d13 : ∀ x ∈ T6.drop 30, Bad x :=
  bad_drop (l := 2)
    [(2 ^ 2485 + 3 ^ 13568, 5377), (2 ^ 2112 + 3 ^ 10964, 4345)]
    (by decide +kernel) (by decide +kernel) T6_d14

abbrev T6_d12 : ∀ x ∈ T6.drop 29, Bad x :=
  bad_drop (l := 1)
    [(2 ^ 2280 + 3 ^ 13763, 5454)]
    (by decide +kernel) (by decide +kernel) T6_d13

abbrev T6_d11 : ∀ x ∈ T6.drop 27, Bad x :=
  bad_drop (l := 2)
    [(2 ^ 4964 + 3 ^ 6660, 2639), (2 ^ 2112 + 3 ^ 13520, 5358)]
    (by decide +kernel) (by decide +kernel) T6_d12

abbrev T6_d10 : ∀ x ∈ T6.drop 24, Bad x :=
  bad_drop (l := 3)
    [(2 ^ 1964 + 3 ^ 13875, 5498), (2 ^ 1644 + 3 ^ 7384, 2926), (2 ^ 1536 + 3 ^ 8380, 3321)]
    (by decide +kernel) (by decide +kernel) T6_d11

abbrev T6_d9 : ∀ x ∈ T6.drop 23, Bad x :=
  bad_drop (l := 1)
    [(2 ^ 2444 + 3 ^ 13901, 5509)]
    (by decide +kernel) (by decide +kernel) T6_d10

abbrev T6_d8 : ∀ x ∈ T6.drop 17, Bad x :=
  bad_drop (l := 6)
    [(2 ^ 2393 + 3 ^ 12000, 4755), (2 ^ 3208 + 3 ^ 4656, 1845), (2 ^ 3680 + 3 ^ 6864, 2720),
     (2 ^ 3860 + 3 ^ 6981, 2767), (2 ^ 2584 + 3 ^ 4400, 1744), (2 ^ 3040 + 3 ^ 3584, 1421)]
    (by decide +kernel) (by decide +kernel) T6_d9

abbrev T6_d7 : ∀ x ∈ T6.drop 15, Bad x :=
  bad_drop (l := 2)
    [(2 ^ 2046 + 3 ^ 14009, 5551), (2 ^ 4496 + 3 ^ 5600, 2219)]
    (by decide +kernel) (by decide +kernel) T6_d8

abbrev T6_d6 : ∀ x ∈ T6.drop 11, Bad x :=
  bad_drop (l := 4)
    [(2 ^ 2208 + 3 ^ 14081, 5580), (2 ^ 4733 + 3 ^ 7028, 2785), (2 ^ 4628 + 3 ^ 6380, 2529),
     (2 ^ 4608 + 3 ^ 6160, 2441)]
    (by decide +kernel) (by decide +kernel) T6_d7

abbrev T6_d5 : ∀ x ∈ T6.drop 9, Bad x :=
  bad_drop (l := 2)
    [(2 ^ 3752 + 3 ^ 5616, 2226), (2 ^ 2052 + 3 ^ 11276, 4469)]
    (by decide +kernel) (by decide +kernel) T6_d6

abbrev T6_d4 : ∀ x ∈ T6.drop 7, Bad x :=
  bad_drop (l := 2)
    [(2 ^ 2324 + 3 ^ 14141, 5604), (2 ^ 1600 + 3 ^ 11664, 4622)]
    (by decide +kernel) (by decide +kernel) T6_d5

abbrev T6_d3 : ∀ x ∈ T6.drop 6, Bad x :=
  bad_drop (l := 1)
    [(2 ^ 2200 + 3 ^ 14144, 5605)]
    (by decide +kernel) (by decide +kernel) T6_d4

abbrev T6_d2 : ∀ x ∈ T6.drop 5, Bad x :=
  bad_drop (l := 1)
    [(2 ^ 1856 + 3 ^ 13392, 5307)]
    (by decide +kernel) (by decide +kernel) T6_d3

abbrev T6_d1 : ∀ x ∈ T6.drop 2, Bad x :=
  bad_drop (l := 3)
    [(2 ^ 2301 + 3 ^ 11300, 4478), (2 ^ 2308 + 3 ^ 11336, 4492), (2 ^ 2464 + 3 ^ 4720, 1871)]
    (by decide +kernel) (by decide +kernel) T6_d2

abbrev T6_d0 : ∀ x ∈ T6.drop 0, Bad x :=
  bad_drop (l := 2)
    [(2 ^ 2256 + 3 ^ 11420, 4526), (2 ^ 2291 + 3 ^ 11364, 4503)]
    (by decide +kernel) (by decide +kernel) T6_d1

theorem T6_bad : ∀ x ∈ T6, Bad x := fun x hx => T6_d0 x hx

set_option maxRecDepth 100000 in
/-- Certificates for `k` in `[9001, 10501)`. -/
def L6 : List ℕ :=
  [51291450279181235831131, 4215641, 0, 3451980623513, 15361, 68040088161876577, 30539, 20959,
   99929, 34564441, 0, 579290729, 691337, 1256732513, 50969, 7928897, 0, 101921, 0, 2115457, 0,
   14593, 4295953, 0, 0, 0, 1807991057072737, 16657, 11738898817, 0, 169329565241, 153089,
   83043137, 56316829417, 0, 0, 53377, 0, 56976523, 24346913, 29633, 59809681, 214186629337, 0,
   4439317, 0, 14593, 0, 2395496500073, 610135777, 72953, 290138921, 51473, 0, 0, 0, 75041,
   1120513, 71809, 1977574889, 14667131, 0, 50671, 0, 49201, 0, 32801, 3767977952129, 7448034401,
   46769, 142763537233, 0, 26881, 73361, 0, 36913, 71233, 542535620801, 19489, 0, 6577873,
   8903459222521, 36217, 583937, 0, 40289, 134769671724769, 174443, 19699, 74561, 0, 10095011, 0,
   2349962777, 8280737, 680631409, 176353, 39841, 0, 751629060535762273, 0, 138157, 2539777,
   397834609, 1333153, 10273, 13624033, 1301919361, 0, 166351, 105635897, 34749375649, 104114797,
   0, 3028577, 17713, 65921, 885894673, 1407793, 3274177, 0, 0, 465749991937, 0, 16279721,
   121911470304022481, 0, 322417, 94529, 0, 0, 0, 82449077681, 716521387, 5306309537, 12896449,
   2438881, 15937, 26177, 130817, 19417, 290201, 60029, 475297, 14369, 41201, 444806282766577, 0,
   124673, 0, 816961, 141353, 0, 0, 833857]

abbrev C6 : ∀ k, 9001 ≤ k → k < 9001 + 1500 → Good 37581 k :=
  rangeS_sound (Q := Q) T6_bad (by norm_num) 1500 9001 L6 (by norm_num) (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Pairs `(a, b)` looked up by the sweep over `[10501, 12001)`: `2 ^ a + 3 ^ b` fails Fermat's test. -/
def T7 : List (ℕ × ℕ) :=
  [(2636, 10812), (2484, 13508), (2656, 13476), (5325, 5384), (2280, 13463), (4260, 6731),
   (5333, 6728), (2520, 13451), (5345, 5376), (2600, 13419), (2872, 3360), (2304, 13040),
   (2880, 4448), (2192, 11616), (2664, 10304), (5513, 5600), (2592, 4000), (4160, 5664),
   (2788, 9000), (2388, 13211), (1856, 7524), (2756, 9560), (2828, 13133), (2836, 12744),
   (2112, 11900), (5699, 5616), (5705, 5232), (2628, 12920), (1904, 5904), (1912, 6720),
   (5744, 5920), (3960, 6521), (1912, 6624), (3832, 3564), (2872, 12848), (2784, 4160),
   (1792, 6912), (1908, 6920), (3616, 3920), (4352, 6480), (5844, 6472), (1948, 8628),
   (3772, 4068), (2933, 12923), (5436, 5156), (2956, 10152), (1792, 8580), (2972, 9320),
   (2700, 12839), (2376, 12833), (2384, 12656), (4784, 6400), (5984, 6048), (5993, 6270)]

abbrev T7_d16 : ∀ x ∈ T7.drop 54, Bad x := bad_end (by decide +kernel)

abbrev T7_d15 : ∀ x ∈ T7.drop 50, Bad x :=
  bad_drop (l := 4)
    [(2 ^ 2384 + 3 ^ 12656, 5015), (2 ^ 4784 + 3 ^ 6400, 2536), (2 ^ 5984 + 3 ^ 6048, 2397),
     (2 ^ 5993 + 3 ^ 6270, 2485)]
    (by decide +kernel) (by decide +kernel) T7_d16

abbrev T7_d14 : ∀ x ∈ T7.drop 48, Bad x :=
  bad_drop (l := 2)
    [(2 ^ 2700 + 3 ^ 12839, 5088), (2 ^ 2376 + 3 ^ 12833, 5085)]
    (by decide +kernel) (by decide +kernel) T7_d15

abbrev T7_d13 : ∀ x ∈ T7.drop 44, Bad x :=
  bad_drop (l := 4)
    [(2 ^ 5436 + 3 ^ 5156, 2044), (2 ^ 2956 + 3 ^ 10152, 4023), (2 ^ 1792 + 3 ^ 8580, 3400),
     (2 ^ 2972 + 3 ^ 9320, 3693)]
    (by decide +kernel) (by decide +kernel) T7_d14

abbrev T7_d12 : ∀ x ∈ T7.drop 39, Bad x :=
  bad_drop (l := 5)
    [(2 ^ 4352 + 3 ^ 6480, 2568), (2 ^ 5844 + 3 ^ 6472, 2565), (2 ^ 1948 + 3 ^ 8628, 3419),
     (2 ^ 3772 + 3 ^ 4068, 1612), (2 ^ 2933 + 3 ^ 12923, 5121)]
    (by decide +kernel) (by decide +kernel) T7_d13

abbrev T7_d11 : ∀ x ∈ T7.drop 32, Bad x :=
  bad_drop (l := 7)
    [(2 ^ 1912 + 3 ^ 6624, 2625), (2 ^ 3832 + 3 ^ 3564, 1413), (2 ^ 2872 + 3 ^ 12848, 5091),
     (2 ^ 2784 + 3 ^ 4160, 1649), (2 ^ 1792 + 3 ^ 6912, 2739), (2 ^ 1908 + 3 ^ 6920, 2742),
     (2 ^ 3616 + 3 ^ 3920, 1554)]
    (by decide +kernel) (by decide +kernel) T7_d12

abbrev T7_d10 : ∀ x ∈ T7.drop 27, Bad x :=
  bad_drop (l := 5)
    [(2 ^ 2628 + 3 ^ 12920, 5120), (2 ^ 1904 + 3 ^ 5904, 2340), (2 ^ 1912 + 3 ^ 6720, 2663),
     (2 ^ 5744 + 3 ^ 5920, 2346), (2 ^ 3960 + 3 ^ 6521, 2584)]
    (by decide +kernel) (by decide +kernel) T7_d11

abbrev T7_d9 : ∀ x ∈ T7.drop 24, Bad x :=
  bad_drop (l := 3)
    [(2 ^ 2112 + 3 ^ 11900, 4716), (2 ^ 5699 + 3 ^ 5616, 2226), (2 ^ 5705 + 3 ^ 5232, 2074)]
    (by decide +kernel) (by decide +kernel) T7_d10

abbrev T7_d8 : ∀ x ∈ T7.drop 22, Bad x :=
  bad_drop (l := 2)
    [(2 ^ 2828 + 3 ^ 13133, 5204), (2 ^ 2836 + 3 ^ 12744, 5050)]
    (by decide +kernel) (by decide +kernel) T7_d9

abbrev T7_d7 : ∀ x ∈ T7.drop 19, Bad x :=
  bad_drop (l := 3)
    [(2 ^ 2388 + 3 ^ 13211, 5235), (2 ^ 1856 + 3 ^ 7524, 2982), (2 ^ 2756 + 3 ^ 9560, 3789)]
    (by decide +kernel) (by decide +kernel) T7_d8

abbrev T7_d6 : ∀ x ∈ T7.drop 14, Bad x :=
  bad_drop (l := 5)
    [(2 ^ 2664 + 3 ^ 10304, 4083), (2 ^ 5513 + 3 ^ 5600, 2219), (2 ^ 2592 + 3 ^ 4000, 1585),
     (2 ^ 4160 + 3 ^ 5664, 2245), (2 ^ 2788 + 3 ^ 9000, 3567)]
    (by decide +kernel) (by decide +kernel) T7_d7

abbrev T7_d5 : ∀ x ∈ T7.drop 11, Bad x :=
  bad_drop (l := 3)
    [(2 ^ 2304 + 3 ^ 13040, 5167), (2 ^ 2880 + 3 ^ 4448, 1763), (2 ^ 2192 + 3 ^ 11616, 4603)]
    (by decide +kernel) (by decide +kernel) T7_d6

abbrev T7_d4 : ∀ x ∈ T7.drop 9, Bad x :=
  bad_drop (l := 2)
    [(2 ^ 2600 + 3 ^ 13419, 5318), (2 ^ 2872 + 3 ^ 3360, 1332)]
    (by decide +kernel) (by decide +kernel) T7_d5

abbrev T7_d3 : ∀ x ∈ T7.drop 7, Bad x :=
  bad_drop (l := 2)
    [(2 ^ 2520 + 3 ^ 13451, 5330), (2 ^ 5345 + 3 ^ 5376, 2131)]
    (by decide +kernel) (by decide +kernel) T7_d4

abbrev T7_d2 : ∀ x ∈ T7.drop 4, Bad x :=
  bad_drop (l := 3)
    [(2 ^ 2280 + 3 ^ 13463, 5335), (2 ^ 4260 + 3 ^ 6731, 2668), (2 ^ 5333 + 3 ^ 6728, 2666)]
    (by decide +kernel) (by decide +kernel) T7_d3

abbrev T7_d1 : ∀ x ∈ T7.drop 2, Bad x :=
  bad_drop (l := 2)
    [(2 ^ 2656 + 3 ^ 13476, 5340), (2 ^ 5325 + 3 ^ 5384, 2134)]
    (by decide +kernel) (by decide +kernel) T7_d2

abbrev T7_d0 : ∀ x ∈ T7.drop 0, Bad x :=
  bad_drop (l := 2)
    [(2 ^ 2636 + 3 ^ 10812, 4285), (2 ^ 2484 + 3 ^ 13508, 5353)]
    (by decide +kernel) (by decide +kernel) T7_d1

theorem T7_bad : ∀ x ∈ T7, Bad x := fun x hx => T7_d0 x hx

set_option maxRecDepth 100000 in
/-- Certificates for `k` in `[10501, 12001)`. -/
def L7 : List ℕ :=
  [26016281, 0, 4889692321, 663001, 0, 103879980257, 1946641, 35985163, 0, 1129410031, 26881,
   61441, 0, 143136821101, 0, 0, 0, 318740715324833, 0, 0, 0, 136031873, 171329, 57193, 119107, 0,
   0, 87101369, 2913587, 72337, 0, 5387219449, 21377742784513, 560249, 337910593, 101921,
   414797102334473, 0, 6245382029311, 142049, 14419712241401, 163477, 2690657, 7703681, 14657,
   163633, 0, 0, 2425648231843, 26900762561, 215444509835257, 13465297, 10457, 29526593, 9025937,
   0, 24179, 334343320780561, 10177, 0, 16634017, 16433281, 0, 0, 0, 3375233, 306049, 309571,
   18401149320769, 205633, 19759, 0, 964213, 838023654116147, 84673, 460793, 11801, 0,
   16466161496036921, 127085809, 0, 0, 42793, 0, 0, 0, 59389339969, 1588608078667, 0, 0, 116993,
   0, 0, 0, 0, 0, 0, 0, 4884041, 0, 0, 4774176031, 341658041, 96582881, 18049, 166931353, 0,
   152857, 31817, 0, 0, 0, 38080001, 649478227898977, 0, 114679, 987473, 141649, 60289, 110527,
   4951091, 638081, 0, 29609617, 176691806113, 0, 0, 421049, 74148346049, 3916177, 0, 0,
   777850193, 109433, 0, 351457, 0, 1195506630977, 683904737, 298817, 0, 0, 28537, 0, 62731]

abbrev C7 : ∀ k, 10501 ≤ k → k < 10501 + 1500 → Good 37581 k :=
  rangeS_sound (Q := Q) T7_bad (by norm_num) 1500 10501 L7 (by norm_num) (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Pairs `(a, b)` looked up by the sweep over `[12001, 13501)`: `2 ^ a + 3 ^ b` fails Fermat's test. -/
def T8 : List (ℕ × ℕ) :=
  [(2944, 12320), (6021, 6328), (5664, 6380), (3036, 10172), (2032, 6336), (4892, 5544),
   (3065, 10848), (3071, 10116), (5580, 6323), (3088, 10080), (3360, 3344), (4784, 5904),
   (4156, 3240), (6245, 4608), (2808, 9280), (3128, 10740), (4608, 5680), (4048, 3552),
   (6048, 5632), (2516, 12276), (6132, 6245), (5936, 4980), (3080, 12471), (6188, 6228),
   (3166, 10674), (4228, 4140), (5084, 6216), (3384, 4000), (3168, 3680), (4000, 2784),
   (3208, 8400), (1696, 8244), (6188, 6068), (4288, 4116), (2576, 12345), (2880, 9872),
   (2592, 12305), (3264, 4096), (6348, 6140), (4464, 6131), (2048, 6480), (5400, 5696),
   (3309, 11060), (6629, 6080), (3248, 12123), (6683, 6053), (5300, 4536), (4192, 3744),
   (3359, 10344), (1792, 7452), (6749, 6020)]

abbrev T8_d10 : ∀ x ∈ T8.drop 51, Bad x := bad_end (by decide +kernel)

abbrev T8_d9 : ∀ x ∈ T8.drop 46, Bad x :=
  bad_drop (l := 5)
    [(2 ^ 5300 + 3 ^ 4536, 1798), (2 ^ 4192 + 3 ^ 3744, 1484), (2 ^ 3359 + 3 ^ 10344, 4099),
     (2 ^ 1792 + 3 ^ 7452, 2953), (2 ^ 6749 + 3 ^ 6020, 2386)]
    (by decide +kernel) (by decide +kernel) T8_d10

abbrev T8_d8 : ∀ x ∈ T8.drop 42, Bad x :=
  bad_drop (l := 4)
    [(2 ^ 3309 + 3 ^ 11060, 4383), (2 ^ 6629 + 3 ^ 6080, 2410), (2 ^ 3248 + 3 ^ 12123, 4804),
     (2 ^ 6683 + 3 ^ 6053, 2399)]
    (by decide +kernel) (by decide +kernel) T8_d9

abbrev T8_d7 : ∀ x ∈ T8.drop 36, Bad x :=
  bad_drop (l := 6)
    [(2 ^ 2592 + 3 ^ 12305, 4876), (2 ^ 3264 + 3 ^ 4096, 1624), (2 ^ 6348 + 3 ^ 6140, 2433),
     (2 ^ 4464 + 3 ^ 6131, 2430), (2 ^ 2048 + 3 ^ 6480, 2568), (2 ^ 5400 + 3 ^ 5696, 2257)]
    (by decide +kernel) (by decide +kernel) T8_d8

abbrev T8_d6 : ∀ x ∈ T8.drop 32, Bad x :=
  bad_drop (l := 4)
    [(2 ^ 6188 + 3 ^ 6068, 2405), (2 ^ 4288 + 3 ^ 4116, 1631), (2 ^ 2576 + 3 ^ 12345, 4892),
     (2 ^ 2880 + 3 ^ 9872, 3912)]
    (by decide +kernel) (by decide +kernel) T8_d7

abbrev T8_d5 : ∀ x ∈ T8.drop 24, Bad x :=
  bad_drop (l := 8)
    [(2 ^ 3166 + 3 ^ 10674, 4230), (2 ^ 4228 + 3 ^ 4140, 1641), (2 ^ 5084 + 3 ^ 6216, 2464),
     (2 ^ 3384 + 3 ^ 4000, 1585), (2 ^ 3168 + 3 ^ 3680, 1459), (2 ^ 4000 + 3 ^ 2784, 1104),
     (2 ^ 3208 + 3 ^ 8400, 3329), (2 ^ 1696 + 3 ^ 8244, 3267)]
    (by decide +kernel) (by decide +kernel) T8_d6

abbrev T8_d4 : ∀ x ∈ T8.drop 20, Bad x :=
  bad_drop (l := 4)
    [(2 ^ 6132 + 3 ^ 6245, 2475), (2 ^ 5936 + 3 ^ 4980, 1974), (2 ^ 3080 + 3 ^ 12471, 4942),
     (2 ^ 6188 + 3 ^ 6228, 2468)]
    (by decide +kernel) (by decide +kernel) T8_d5

abbrev T8_d3 : ∀ x ∈ T8.drop 15, Bad x :=
  bad_drop (l := 5)
    [(2 ^ 3128 + 3 ^ 10740, 4256), (2 ^ 4608 + 3 ^ 5680, 2251), (2 ^ 4048 + 3 ^ 3552, 1408),
     (2 ^ 6048 + 3 ^ 5632, 2232), (2 ^ 2516 + 3 ^ 12276, 4865)]
    (by decide +kernel) (by decide +kernel) T8_d4

abbrev T8_d2 : ∀ x ∈ T8.drop 9, Bad x :=
  bad_drop (l := 6)
    [(2 ^ 3088 + 3 ^ 10080, 3995), (2 ^ 3360 + 3 ^ 3344, 1326), (2 ^ 4784 + 3 ^ 5904, 2340),
     (2 ^ 4156 + 3 ^ 3240, 1284), (2 ^ 6245 + 3 ^ 4608, 1826), (2 ^ 2808 + 3 ^ 9280, 3678)]
    (by decide +kernel) (by decide +kernel) T8_d3

abbrev T8_d1 : ∀ x ∈ T8.drop 4, Bad x :=
  bad_drop (l := 5)
    [(2 ^ 2032 + 3 ^ 6336, 2511), (2 ^ 4892 + 3 ^ 5544, 2197), (2 ^ 3065 + 3 ^ 10848, 4299),
     (2 ^ 3071 + 3 ^ 10116, 4009), (2 ^ 5580 + 3 ^ 6323, 2506)]
    (by decide +kernel) (by decide +kernel) T8_d2

abbrev T8_d0 : ∀ x ∈ T8.drop 0, Bad x :=
  bad_drop (l := 4)
    [(2 ^ 2944 + 3 ^ 12320, 4882), (2 ^ 6021 + 3 ^ 6328, 2508), (2 ^ 5664 + 3 ^ 6380, 2529),
     (2 ^ 3036 + 3 ^ 10172, 4031)]
    (by decide +kernel) (by decide +kernel) T8_d1

theorem T8_bad : ∀ x ∈ T8, Bad x := fun x hx => T8_d0 x hx

set_option maxRecDepth 100000 in
/-- Certificates for `k` in `[12001, 13501)`. -/
def L8 : List ℕ :=
  [10370467, 751349666497, 14593, 0, 0, 0, 6404353, 74626897, 5974359379, 226753, 92892161, 30689,
   53182321, 5866369, 208261, 0, 17041, 7813249, 77899, 1248111939711809, 1004737, 14221, 0,
   43370467009, 0, 13541551069, 137593, 0, 610369297, 32917, 11953, 1825177537, 0, 0, 47547649,
   508022149, 66083, 35300080481, 0, 62497, 168089, 0, 0, 13633, 0, 83085089, 0, 0, 0, 0, 0, 0, 0,
   10163, 0, 258977, 31729, 0, 0, 94529, 178097937920172289, 0, 0, 19993, 80860673, 875681,
   809108205953, 0, 251233, 2638529, 244029438721, 0, 2259951203584897, 0, 28108609, 0,
   299196855649, 405401, 274177, 0, 0, 0, 0, 0, 364417, 31015178777566663, 0, 0, 2923633, 54401,
   70529, 31721, 48473, 1183745310596433322189, 79284630401, 37665569, 632053, 0, 172673,
   11057017, 0, 7698547, 15107969, 0, 14593, 2176753, 8769617, 0, 0, 49921, 1563170877361,
   724954369, 397331387777, 516746391529, 10937, 1162717803041, 129856449313249, 4299741080614561,
   208001, 15017, 101921, 0, 0, 16831, 0, 831607489, 20921, 21641897, 243209, 17761, 15361,
   294067, 887617, 0, 52752641, 537007, 13841, 14401, 0, 0, 39079630260089, 70657, 315719326339,
   0, 8447809, 64976609973641, 0, 37633, 0, 34849, 110581, 892351, 324097, 0]

abbrev C8 : ∀ k, 12001 ≤ k → k < 12001 + 1500 → Good 37581 k :=
  rangeS_sound (Q := Q) T8_bad (by norm_num) 1500 12001 L8 (by norm_num) (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Pairs `(a, b)` looked up by the sweep over `[13501, 15001)`: `2 ^ a + 3 ^ b` fails Fermat's test. -/
def T9 : List (ℕ × ℕ) :=
  [(6368, 6000), (5328, 6005), (2552, 11076), (6256, 5460), (3132, 11564), (3401, 8160),
   (3168, 9584), (6636, 4780), (2400, 11792), (5760, 4784), (3412, 11964), (3640, 3984),
   (6720, 5969), (4288, 3840), (2744, 10560), (6875, 4764), (6881, 5954), (1932, 7832),
   (4180, 3816), (3456, 11876), (4368, 3956), (5336, 4620), (3468, 8600), (2768, 11696),
   (6941, 5440), (1848, 7696), (3491, 9444), (4032, 3904), (4576, 2800), (3539, 11484),
   (3784, 3888), (3560, 11669), (3800, 3456), (6930, 5806), (3328, 8960), (7211, 5789),
   (4104, 3616), (3336, 11549), (7259, 5316), (3476, 11340), (5544, 5728), (6912, 4592),
   (3904, 3820), (7328, 5200), (3674, 9786), (3384, 8576), (3928, 3440), (4932, 3796),
   (4936, 2640), (7425, 4544), (3180, 11363), (7433, 5520), (7445, 4536)]

abbrev T9_d10 : ∀ x ∈ T9.drop 53, Bad x := bad_end (by decide +kernel)

abbrev T9_d9 : ∀ x ∈ T9.drop 45, Bad x :=
  bad_drop (l := 8)
    [(2 ^ 3384 + 3 ^ 8576, 3399), (2 ^ 3928 + 3 ^ 3440, 1364), (2 ^ 4932 + 3 ^ 3796, 1505),
     (2 ^ 4936 + 3 ^ 2640, 1235), (2 ^ 7425 + 3 ^ 4544, 1857), (2 ^ 3180 + 3 ^ 11363, 4503),
     (2 ^ 7433 + 3 ^ 5520, 2188), (2 ^ 7445 + 3 ^ 4536, 1862)]
    (by decide +kernel) (by decide +kernel) T9_d10

abbrev T9_d8 : ∀ x ∈ T9.drop 39, Bad x :=
  bad_drop (l := 6)
    [(2 ^ 3476 + 3 ^ 11340, 4494), (2 ^ 5544 + 3 ^ 5728, 2270), (2 ^ 6912 + 3 ^ 4592, 1820),
     (2 ^ 3904 + 3 ^ 3820, 1514), (2 ^ 7328 + 3 ^ 5200, 2061), (2 ^ 3674 + 3 ^ 9786, 3878)]
    (by decide +kernel) (by decide +kernel) T9_d9

abbrev T9_d7 : ∀ x ∈ T9.drop 34, Bad x :=
  bad_drop (l := 5)
    [(2 ^ 3328 + 3 ^ 8960, 3551), (2 ^ 7211 + 3 ^ 5789, 2294), (2 ^ 4104 + 3 ^ 3616, 1433),
     (2 ^ 3336 + 3 ^ 11549, 4577), (2 ^ 7259 + 3 ^ 5316, 2107)]
    (by decide +kernel) (by decide +kernel) T9_d8

abbrev T9_d6 : ∀ x ∈ T9.drop 29, Bad x :=
  bad_drop (l := 5)
    [(2 ^ 3539 + 3 ^ 11484, 4551), (2 ^ 3784 + 3 ^ 3888, 1541), (2 ^ 3560 + 3 ^ 11669, 4624),
     (2 ^ 3800 + 3 ^ 3456, 1370), (2 ^ 6930 + 3 ^ 5806, 2301)]
    (by decide +kernel) (by decide +kernel) T9_d7

abbrev T9_d5 : ∀ x ∈ T9.drop 23, Bad x :=
  bad_drop (l := 6)
    [(2 ^ 2768 + 3 ^ 11696, 4635), (2 ^ 6941 + 3 ^ 5440, 2156), (2 ^ 1848 + 3 ^ 7696, 3050),
     (2 ^ 3491 + 3 ^ 9444, 3743), (2 ^ 4032 + 3 ^ 3904, 1547), (2 ^ 4576 + 3 ^ 2800, 1145)]
    (by decide +kernel) (by decide +kernel) T9_d6

abbrev T9_d4 : ∀ x ∈ T9.drop 19, Bad x :=
  bad_drop (l := 4)
    [(2 ^ 3456 + 3 ^ 11876, 4706), (2 ^ 4368 + 3 ^ 3956, 1568), (2 ^ 5336 + 3 ^ 4620, 1831),
     (2 ^ 3468 + 3 ^ 8600, 3408)]
    (by decide +kernel) (by decide +kernel) T9_d5

abbrev T9_d3 : ∀ x ∈ T9.drop 12, Bad x :=
  bad_drop (l := 7)
    [(2 ^ 6720 + 3 ^ 5969, 2366), (2 ^ 4288 + 3 ^ 3840, 1522), (2 ^ 2744 + 3 ^ 10560, 4185),
     (2 ^ 6875 + 3 ^ 4764, 1888), (2 ^ 6881 + 3 ^ 5954, 2360), (2 ^ 1932 + 3 ^ 7832, 3104),
     (2 ^ 4180 + 3 ^ 3816, 1513)]
    (by decide +kernel) (by decide +kernel) T9_d4

abbrev T9_d2 : ∀ x ∈ T9.drop 8, Bad x :=
  bad_drop (l := 4)
    [(2 ^ 2400 + 3 ^ 11792, 4673), (2 ^ 5760 + 3 ^ 4784, 1896), (2 ^ 3412 + 3 ^ 11964, 4741),
     (2 ^ 3640 + 3 ^ 3984, 1579)]
    (by decide +kernel) (by decide +kernel) T9_d3

abbrev T9_d1 : ∀ x ∈ T9.drop 4, Bad x :=
  bad_drop (l := 4)
    [(2 ^ 3132 + 3 ^ 11564, 4583), (2 ^ 3401 + 3 ^ 8160, 3234), (2 ^ 3168 + 3 ^ 9584, 3798),
     (2 ^ 6636 + 3 ^ 4780, 1895)]
    (by decide +kernel) (by decide +kernel) T9_d2

abbrev T9_d0 : ∀ x ∈ T9.drop 0, Bad x :=
  bad_drop (l := 4)
    [(2 ^ 6368 + 3 ^ 6000, 2378), (2 ^ 5328 + 3 ^ 6005, 2380), (2 ^ 2552 + 3 ^ 11076, 4389),
     (2 ^ 6256 + 3 ^ 5460, 2164)]
    (by decide +kernel) (by decide +kernel) T9_d1

theorem T9_bad : ∀ x ∈ T9, Bad x := fun x hx => T9_d0 x hx

set_option maxRecDepth 100000 in
/-- Certificates for `k` in `[13501, 15001)`. -/
def L9 : List ℕ :=
  [16649, 881889649, 11310202015792481, 0, 1378048538957561, 0, 0, 25411, 0, 680161, 0, 0,
   640771072066565752219, 0, 24483812137855162657, 15649, 0, 0, 3337409, 80449, 0, 0, 545062657,
   0, 5073787, 2579191, 0, 981377, 0, 0, 0, 2925281, 0, 13916844446479679297, 168449, 60913,
   3953201496995801, 88979329, 1432177, 105953, 19937, 0, 0, 0, 0, 905491, 346574881, 550763,
   345181, 0, 0, 61485169, 0, 0, 0, 733146185153, 36137, 187010801, 27409, 148457, 37057, 0,
   5254301473, 12973, 5062868449, 760258897, 65921, 1622419, 22433, 69576833, 10601, 2428577,
   95401, 120641, 0, 0, 0, 50849, 1419871777, 50849, 0, 14320937, 305633, 0, 587172342325163137,
   13049, 13121, 5895448001, 415201, 246342881, 20641, 4967108353, 0, 343267, 580417, 18121,
   632993, 0, 2761176383570593, 47137, 2731276993, 1902480055937, 0, 0, 0, 93650113,
   1971961071303329, 0, 81618521, 38113, 68968880142541, 0, 3235489, 13171, 9281737, 200682467137,
   10457, 17569, 6224924887, 0, 3284933420737, 0, 0, 52673, 16477, 41801, 0, 0, 184577, 438953,
   8373249874177, 68752502849, 35515481143, 0, 2364356459, 0, 28752903791257, 234498241, 0,
   36257563, 11777, 0, 0, 389117420558017, 839617, 43269971, 0, 0, 6489313, 88607041, 2290994921,
   0, 0, 162473, 13389196897, 1152783833, 13729, 168170233489, 322346833, 1171921, 184081,
   59532495874081, 3867649, 15073]

abbrev C9 : ∀ k, 13501 ≤ k → k < 13501 + 1500 → Good 37581 k :=
  rangeS_sound (Q := Q) T9_bad (by norm_num) 1500 13501 L9 (by norm_num) (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Pairs `(a, b)` looked up by the sweep over `[15001, 16501)`: `2 ^ a + 3 ^ b` fails Fermat's test. -/
def T10 : List (ℕ × ℕ) :=
  [(7172, 5432), (7380, 5639), (5008, 3204), (3536, 9648), (7088, 5625), (6860, 5619),
   (7452, 4484), (3788, 10920), (3791, 8964), (5696, 5460), (3500, 11079), (5280, 5501),
   (7728, 5468), (3696, 10919), (5104, 3392), (3848, 10893), (3840, 10823), (3630, 10793),
   (8000, 3936), (2464, 6624), (6416, 5376), (3920, 8352), (4012, 10764), (8043, 4880),
   (8045, 3672), (4016, 8592), (6440, 4176), (8069, 5250), (7784, 4860), (2688, 6380),
   (3520, 10512), (3168, 10691), (4061, 8000), (4096, 9200), (8213, 4530), (4109, 10571),
   (2176, 6804), (4384, 3012)]

abbrev T10_d7 : ∀ x ∈ T10.drop 38, Bad x := bad_end (by decide +kernel)

abbrev T10_d6 : ∀ x ∈ T10.drop 32, Bad x :=
  bad_drop (l := 6)
    [(2 ^ 4061 + 3 ^ 8000, 3170), (2 ^ 4096 + 3 ^ 9200, 3646), (2 ^ 8213 + 3 ^ 4530, 2054),
     (2 ^ 4109 + 3 ^ 10571, 4189), (2 ^ 2176 + 3 ^ 6804, 2697), (2 ^ 4384 + 3 ^ 3012, 1194)]
    (by decide +kernel) (by decide +kernel) T10_d7

abbrev T10_d5 : ∀ x ∈ T10.drop 27, Bad x :=
  bad_drop (l := 5)
    [(2 ^ 8069 + 3 ^ 5250, 2081), (2 ^ 7784 + 3 ^ 4860, 1947), (2 ^ 2688 + 3 ^ 6380, 2529),
     (2 ^ 3520 + 3 ^ 10512, 4166), (2 ^ 3168 + 3 ^ 10691, 4237)]
    (by decide +kernel) (by decide +kernel) T10_d6

abbrev T10_d4 : ∀ x ∈ T10.drop 21, Bad x :=
  bad_drop (l := 6)
    [(2 ^ 3920 + 3 ^ 8352, 3310), (2 ^ 4012 + 3 ^ 10764, 4266), (2 ^ 8043 + 3 ^ 4880, 2011),
     (2 ^ 8045 + 3 ^ 3672, 2012), (2 ^ 4016 + 3 ^ 8592, 3405), (2 ^ 6440 + 3 ^ 4176, 1655)]
    (by decide +kernel) (by decide +kernel) T10_d5

abbrev T10_d3 : ∀ x ∈ T10.drop 16, Bad x :=
  bad_drop (l := 5)
    [(2 ^ 3840 + 3 ^ 10823, 4289), (2 ^ 3630 + 3 ^ 10793, 4277), (2 ^ 8000 + 3 ^ 3936, 2001),
     (2 ^ 2464 + 3 ^ 6624, 2625), (2 ^ 6416 + 3 ^ 5376, 2131)]
    (by decide +kernel) (by decide +kernel) T10_d4

abbrev T10_d2 : ∀ x ∈ T10.drop 11, Bad x :=
  bad_drop (l := 5)
    [(2 ^ 5280 + 3 ^ 5501, 2180), (2 ^ 7728 + 3 ^ 5468, 2167), (2 ^ 3696 + 3 ^ 10919, 4327),
     (2 ^ 5104 + 3 ^ 3392, 1345), (2 ^ 3848 + 3 ^ 10893, 4317)]
    (by decide +kernel) (by decide +kernel) T10_d3

abbrev T10_d1 : ∀ x ∈ T10.drop 7, Bad x :=
  bad_drop (l := 4)
    [(2 ^ 3788 + 3 ^ 10920, 4327), (2 ^ 3791 + 3 ^ 8964, 3552), (2 ^ 5696 + 3 ^ 5460, 2164),
     (2 ^ 3500 + 3 ^ 11079, 4390)]
    (by decide +kernel) (by decide +kernel) T10_d2

abbrev T10_d0 : ∀ x ∈ T10.drop 0, Bad x :=
  bad_drop (l := 7)
    [(2 ^ 7172 + 3 ^ 5432, 2153), (2 ^ 7380 + 3 ^ 5639, 2235), (2 ^ 5008 + 3 ^ 3204, 1270),
     (2 ^ 3536 + 3 ^ 9648, 3823), (2 ^ 7088 + 3 ^ 5625, 2229), (2 ^ 6860 + 3 ^ 5619, 2227),
     (2 ^ 7452 + 3 ^ 4484, 1864)]
    (by decide +kernel) (by decide +kernel) T10_d1

theorem T10_bad : ∀ x ∈ T10, Bad x := fun x hx => T10_d0 x hx

set_option maxRecDepth 100000 in
/-- Certificates for `k` in `[15001, 16501)`. -/
def L10 : List ℕ :=
  [99809, 20177, 0, 0, 0, 794077, 16369, 0, 13292349569, 0, 69319582841, 0, 80513, 1042899668353,
   5742783521, 0, 0, 0, 12289, 1149606782353, 250944193, 27361, 0, 2442393977, 88993, 66337,
   15233, 108438595211, 21577, 10433, 927018756031153, 35809, 212379649, 102063889, 21577,
   3013313, 430697, 152641, 0, 55415587, 15881, 11156604235043, 209995804735681, 270507869815097,
   19457, 69593, 13249, 1098782223049807987673, 2018593, 1154753, 19441, 147424816510990273,
   2197880685281, 0, 25564161743749, 98369, 44694269153, 354260801, 240113, 239232767569,
   51409601, 0, 5046577, 405529, 74053471155457, 107201, 92333657417, 1752954113, 0, 0, 9249419,
   7946134817, 18371, 0, 11953, 27281299995353, 80513, 53197, 15361, 1425889, 16657, 36215819,
   696569, 161281, 8049089, 15361, 14108737, 528673, 0, 241793, 2122753, 36721, 548177648209,
   88663681, 2151868057219, 421704781, 331652129, 286483, 0, 163188250939921, 0, 0, 18989249,
   55201, 76801, 54361, 13697, 8543009, 0, 0, 0, 667441, 59393, 20595143740649, 0, 0, 37416097, 0,
   353473, 0, 121484603, 0, 5453281, 0, 26744449, 0, 60829441, 21881, 4853297, 0, 0, 101921,
   159270593, 747804326304001, 466913, 28289, 7535417, 0, 8922289, 413601323, 3268694449, 15649,
   757220870017, 98737, 26347969, 0, 811755137, 16326721, 0, 47057, 86369, 0, 0, 314778265389089,
   0, 16240769, 1878281]

abbrev C10 : ∀ k, 15001 ≤ k → k < 15001 + 1500 → Good 37581 k :=
  rangeS_sound (Q := Q) T10_bad (by norm_num) 1500 15001 L10 (by norm_num) (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Pairs `(a, b)` looked up by the sweep over `[16501, 18001)`: `2 ^ a + 3 ^ b` fails Fermat's test. -/
def T11 : List (ℕ × ℕ) :=
  [(4131, 8420), (6624, 4192), (4136, 9888), (2500, 5592), (3312, 10505), (2668, 6408),
   (2776, 6588), (3552, 9824), (8345, 4176), (8351, 4320), (4176, 8300), (4176, 10436),
   (2788, 6948), (3808, 10260), (2796, 6664), (3168, 9776), (7392, 4640), (5184, 4400),
   (6804, 4136), (4228, 8264), (7248, 5165), (8471, 4848), (4240, 7584), (2664, 5488),
   (4088, 8256), (2844, 5464), (2592, 6832), (7320, 5123), (2304, 5152), (5716, 2712),
   (4288, 8144), (8468, 4968), (6920, 4896), (3708, 10124), (4349, 10091), (8733, 4928),
   (4372, 10044), (4376, 7200), (7980, 5003), (3200, 8736), (4202, 9981), (2016, 5984),
   (2816, 6636), (4456, 9876), (3564, 9875), (4268, 9843), (4768, 3072), (2984, 4752),
   (5400, 3136), (5796, 2600), (7184, 4896)]

abbrev T11_d9 : ∀ x ∈ T11.drop 51, Bad x := bad_end (by decide +kernel)

abbrev T11_d8 : ∀ x ∈ T11.drop 44, Bad x :=
  bad_drop (l := 7)
    [(2 ^ 3564 + 3 ^ 9875, 3913), (2 ^ 4268 + 3 ^ 9843, 3901), (2 ^ 4768 + 3 ^ 3072, 1218),
     (2 ^ 2984 + 3 ^ 4752, 1883), (2 ^ 5400 + 3 ^ 3136, 1351), (2 ^ 5796 + 3 ^ 2600, 1450),
     (2 ^ 7184 + 3 ^ 4896, 1940)]
    (by decide +kernel) (by decide +kernel) T11_d9

abbrev T11_d7 : ∀ x ∈ T11.drop 40, Bad x :=
  bad_drop (l := 4)
    [(2 ^ 4202 + 3 ^ 9981, 3955), (2 ^ 2016 + 3 ^ 5984, 2372), (2 ^ 2816 + 3 ^ 6636, 2630),
     (2 ^ 4456 + 3 ^ 9876, 3914)]
    (by decide +kernel) (by decide +kernel) T11_d8

abbrev T11_d6 : ∀ x ∈ T11.drop 36, Bad x :=
  bad_drop (l := 4)
    [(2 ^ 4372 + 3 ^ 10044, 3980), (2 ^ 4376 + 3 ^ 7200, 2853), (2 ^ 7980 + 3 ^ 5003, 1996),
     (2 ^ 3200 + 3 ^ 8736, 3462)]
    (by decide +kernel) (by decide +kernel) T11_d7

abbrev T11_d5 : ∀ x ∈ T11.drop 32, Bad x :=
  bad_drop (l := 4)
    [(2 ^ 6920 + 3 ^ 4896, 1940), (2 ^ 3708 + 3 ^ 10124, 4012), (2 ^ 4349 + 3 ^ 10091, 3999),
     (2 ^ 8733 + 3 ^ 4928, 2184)]
    (by decide +kernel) (by decide +kernel) T11_d6

abbrev T11_d4 : ∀ x ∈ T11.drop 23, Bad x :=
  bad_drop (l := 9)
    [(2 ^ 2664 + 3 ^ 5488, 2175), (2 ^ 4088 + 3 ^ 8256, 3272), (2 ^ 2844 + 3 ^ 5464, 2166),
     (2 ^ 2592 + 3 ^ 6832, 2708), (2 ^ 7320 + 3 ^ 5123, 2030), (2 ^ 2304 + 3 ^ 5152, 2042),
     (2 ^ 5716 + 3 ^ 2712, 1430), (2 ^ 4288 + 3 ^ 8144, 3227), (2 ^ 8468 + 3 ^ 4968, 2118)]
    (by decide +kernel) (by decide +kernel) T11_d5

abbrev T11_d3 : ∀ x ∈ T11.drop 15, Bad x :=
  bad_drop (l := 8)
    [(2 ^ 3168 + 3 ^ 9776, 3874), (2 ^ 7392 + 3 ^ 4640, 1849), (2 ^ 5184 + 3 ^ 4400, 1744),
     (2 ^ 6804 + 3 ^ 4136, 1702), (2 ^ 4228 + 3 ^ 8264, 3275), (2 ^ 7248 + 3 ^ 5165, 2047),
     (2 ^ 8471 + 3 ^ 4848, 2118), (2 ^ 4240 + 3 ^ 7584, 3006)]
    (by decide +kernel) (by decide +kernel) T11_d4

abbrev T11_d2 : ∀ x ∈ T11.drop 11, Bad x :=
  bad_drop (l := 4)
    [(2 ^ 4176 + 3 ^ 10436, 4136), (2 ^ 2788 + 3 ^ 6948, 2754), (2 ^ 3808 + 3 ^ 10260, 4066),
     (2 ^ 2796 + 3 ^ 6664, 2641)]
    (by decide +kernel) (by decide +kernel) T11_d3

abbrev T11_d1 : ∀ x ∈ T11.drop 5, Bad x :=
  bad_drop (l := 6)
    [(2 ^ 2668 + 3 ^ 6408, 2540), (2 ^ 2776 + 3 ^ 6588, 2611), (2 ^ 3552 + 3 ^ 9824, 3893),
     (2 ^ 8345 + 3 ^ 4176, 2087), (2 ^ 8351 + 3 ^ 4320, 2088), (2 ^ 4176 + 3 ^ 8300, 3289)]
    (by decide +kernel) (by decide +kernel) T11_d2

abbrev T11_d0 : ∀ x ∈ T11.drop 0, Bad x :=
  bad_drop (l := 5)
    [(2 ^ 4131 + 3 ^ 8420, 3337), (2 ^ 6624 + 3 ^ 4192, 1662), (2 ^ 4136 + 3 ^ 9888, 3919),
     (2 ^ 2500 + 3 ^ 5592, 2216), (2 ^ 3312 + 3 ^ 10505, 4163)]
    (by decide +kernel) (by decide +kernel) T11_d1

theorem T11_bad : ∀ x ∈ T11, Bad x := fun x hx => T11_d0 x hx

set_option maxRecDepth 100000 in
/-- Certificates for `k` in `[16501, 18001)`. -/
def L11 : List ℕ :=
  [150042508998913, 17959, 98081, 0, 0, 5306113, 200891, 0, 494025201073, 94460101, 0, 0,
   20974951, 2656640266169, 130261, 0, 6233833593737, 0, 16007809, 38301161, 1339320588163,
   13424641, 0, 0, 954911631049, 101917, 0, 0, 0, 27361, 159521, 0, 40243361, 0, 99251, 0, 0,
   88993, 0, 438953, 1188341443605674521, 378571, 0, 911873, 132961, 49339, 45819871499,
   238748236361, 0, 91795716499, 171878753, 0, 0, 19273, 0, 225665767, 9126913, 0, 0, 0, 14593,
   820361, 292267069249, 28069, 0, 0, 0, 79721246777, 704161, 43003, 54377, 0, 0, 101921,
   196317313, 254921059, 0, 59362420869601, 20897, 19457, 346930417, 11489, 26881, 5191489,
   175963, 81689, 0, 418177, 20161, 0, 13121, 2343179, 238523947, 0, 12161417, 1848641, 72673,
   28173677908723, 13217, 158633053, 25295513, 0, 50210559984583, 200088844141057, 96739, 4300633,
   179169377, 0, 0, 7361503, 0, 21089, 306703, 16673, 65152755649, 2454686363, 0, 95233,
   230394401, 171329, 7017281, 0, 0, 137369, 0, 0, 94447, 9074929, 19777, 93371, 3901843931,
   6401348802353813584363, 544097, 41521, 0, 0, 59561, 0, 0, 800898799361, 123774373001, 0, 0, 0,
   0, 11517689]

abbrev C11 : ∀ k, 16501 ≤ k → k < 16501 + 1500 → Good 37581 k :=
  rangeS_sound (Q := Q) T11_bad (by norm_num) 1500 16501 L11 (by norm_num) (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Pairs `(a, b)` looked up by the sweep over `[18001, 19501)`: `2 ^ a + 3 ^ b` fails Fermat's test. -/
def T12 : List (ℕ × ℕ) :=
  [(2808, 5920), (4496, 6048), (7776, 3520), (4340, 9771), (9029, 4746), (2720, 6336),
   (6048, 3236), (9099, 4400), (7040, 4832), (3040, 5152), (2848, 6048), (3040, 6256),
   (8924, 4824), (4288, 9644), (7316, 4821), (5724, 3212), (6112, 3204), (9185, 3584),
   (7968, 4745), (4550, 9489), (3672, 7532), (8816, 3216), (9216, 3760), (3016, 5760),
   (6256, 2160), (4560, 9401), (3760, 9216), (7556, 4671), (3144, 4480), (9128, 4524),
   (8748, 4520), (4664, 6720), (5832, 2464), (3824, 9225), (9629, 4580), (6448, 3036),
   (9396, 3644), (4400, 9099), (7776, 4532), (4716, 9059), (4871, 5520), (3896, 8892),
   (6336, 2720)]

abbrev T12_d6 : ∀ x ∈ T12.drop 43, Bad x := bad_end (by decide +kernel)

abbrev T12_d5 : ∀ x ∈ T12.drop 41, Bad x :=
  bad_drop (l := 2)
    [(2 ^ 3896 + 3 ^ 8892, 3524), (2 ^ 6336 + 3 ^ 2720, 1585)]
    (by decide +kernel) (by decide +kernel) T12_d6

abbrev T12_d4 : ∀ x ∈ T12.drop 34, Bad x :=
  bad_drop (l := 7)
    [(2 ^ 9629 + 3 ^ 4580, 2408), (2 ^ 6448 + 3 ^ 3036, 1613), (2 ^ 9396 + 3 ^ 3644, 2350),
     (2 ^ 4400 + 3 ^ 9099, 3606), (2 ^ 7776 + 3 ^ 4532, 1945), (2 ^ 4716 + 3 ^ 9059, 3590),
     (2 ^ 4871 + 3 ^ 5520, 2188)]
    (by decide +kernel) (by decide +kernel) T12_d5

abbrev T12_d3 : ∀ x ∈ T12.drop 26, Bad x :=
  bad_drop (l := 8)
    [(2 ^ 3760 + 3 ^ 9216, 3652), (2 ^ 7556 + 3 ^ 4671, 1890), (2 ^ 3144 + 3 ^ 4480, 1776),
     (2 ^ 9128 + 3 ^ 4524, 2283), (2 ^ 8748 + 3 ^ 4520, 2188), (2 ^ 4664 + 3 ^ 6720, 2663),
     (2 ^ 5832 + 3 ^ 2464, 1459), (2 ^ 3824 + 3 ^ 9225, 3656)]
    (by decide +kernel) (by decide +kernel) T12_d4

abbrev T12_d2 : ∀ x ∈ T12.drop 19, Bad x :=
  bad_drop (l := 7)
    [(2 ^ 4550 + 3 ^ 9489, 3760), (2 ^ 3672 + 3 ^ 7532, 2985), (2 ^ 8816 + 3 ^ 3216, 2205),
     (2 ^ 9216 + 3 ^ 3760, 2305), (2 ^ 3016 + 3 ^ 5760, 2283), (2 ^ 6256 + 3 ^ 2160, 1565),
     (2 ^ 4560 + 3 ^ 9401, 3726)]
    (by decide +kernel) (by decide +kernel) T12_d3

abbrev T12_d1 : ∀ x ∈ T12.drop 9, Bad x :=
  bad_drop (l := 10)
    [(2 ^ 3040 + 3 ^ 5152, 2042), (2 ^ 2848 + 3 ^ 6048, 2397), (2 ^ 3040 + 3 ^ 6256, 2479),
     (2 ^ 8924 + 3 ^ 4824, 2232), (2 ^ 4288 + 3 ^ 9644, 3822), (2 ^ 7316 + 3 ^ 4821, 1911),
     (2 ^ 5724 + 3 ^ 3212, 1432), (2 ^ 6112 + 3 ^ 3204, 1529), (2 ^ 9185 + 3 ^ 3584, 2297),
     (2 ^ 7968 + 3 ^ 4745, 1993)]
    (by decide +kernel) (by decide +kernel) T12_d2

abbrev T12_d0 : ∀ x ∈ T12.drop 0, Bad x :=
  bad_drop (l := 9)
    [(2 ^ 2808 + 3 ^ 5920, 2346), (2 ^ 4496 + 3 ^ 6048, 2397), (2 ^ 7776 + 3 ^ 3520, 1945),
     (2 ^ 4340 + 3 ^ 9771, 3872), (2 ^ 9029 + 3 ^ 4746, 2258), (2 ^ 2720 + 3 ^ 6336, 2511),
     (2 ^ 6048 + 3 ^ 3236, 1513), (2 ^ 9099 + 3 ^ 4400, 2275), (2 ^ 7040 + 3 ^ 4832, 1915)]
    (by decide +kernel) (by decide +kernel) T12_d1

theorem T12_bad : ∀ x ∈ T12, Bad x := fun x hx => T12_d0 x hx

set_option maxRecDepth 100000 in
/-- Certificates for `k` in `[18001, 19501)`. -/
def L12 : List ℕ :=
  [0, 0, 0, 0, 0, 19777, 0, 1427329, 297779, 8499937, 0, 14593, 119809, 10753, 25643, 329533, 0,
   37011956163430848099763179733, 13009, 700635601, 18049, 0, 0, 0, 10243, 1196401, 0, 129121, 0,
   0, 0, 0, 14593, 56790157, 694964508041, 0, 12641, 0, 47372161, 5005261, 112289, 60833537,
   49779671844289, 890378273, 6623857738163, 339841, 35801, 955874570921, 10889, 13241,
   356446501753, 843640129, 139962499, 0, 0, 215617, 156104076518969, 13226568044401, 703489,
   56681, 23917279, 69857, 108885377, 119866913, 101921, 0, 0, 0, 0, 42089, 0, 0, 248971,
   410505041, 0, 253633, 48353, 2800321, 31537481, 32353, 66186833519041, 2408201, 31153, 166657,
   37821601, 13729, 0, 1185671657, 5549569, 13217, 10139, 35326730405443, 0, 0, 711649, 381697,
   461466689, 0, 867457, 15233, 558452953, 0, 54646129, 4222657, 0, 407369, 0, 789571, 58913,
   4555489, 10429, 152897, 12289, 545473, 111249409, 16097, 151169, 4017752833, 0, 27652993,
   82021, 4865548609, 4445321, 12497, 16146432721, 14083, 78401, 16193, 0, 0, 284833, 0,
   18145758019, 1265295667, 82561, 174049, 22721, 174049, 14355436174601, 6151235969, 23057, 0,
   516568850923, 0, 0, 0, 0]

abbrev C12 : ∀ k, 18001 ≤ k → k < 18001 + 1500 → Good 37581 k :=
  rangeS_sound (Q := Q) T12_bad (by norm_num) 1500 18001 L12 (by norm_num) (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Pairs `(a, b)` looked up by the sweep over `[19501, 21001)`: `2 ^ a + 3 ^ b` fails Fermat's test. -/
def T13 : List (ℕ × ℕ) :=
  [(5224, 2544), (3072, 4768), (9416, 3572), (7424, 4000), (7568, 4284), (5984, 2016),
   (4688, 8811), (4992, 8804), (4550, 8769), (4844, 6980), (5039, 7020), (5045, 8568),
   (4284, 8696), (6736, 2304), (6424, 2892), (3264, 8675), (8096, 3920), (4320, 8663),
   (5081, 5376), (4800, 6896), (8144, 4288), (4862, 8601), (10196, 4296), (10064, 4032),
   (3872, 8400), (6552, 2272), (5129, 8400), (10271, 3648), (4998, 8513), (4032, 6560),
   (7584, 4240), (4848, 8471), (10319, 4116), (3448, 5184), (10379, 3876), (4640, 7392),
   (4464, 6692), (8064, 4181), (10448, 4032), (5231, 6660), (3216, 5020)]

abbrev T13_d6 : ∀ x ∈ T13.drop 41, Bad x := bad_end (by decide +kernel)

abbrev T13_d5 : ∀ x ∈ T13.drop 34, Bad x :=
  bad_drop (l := 7)
    [(2 ^ 10379 + 3 ^ 3876, 2595), (2 ^ 4640 + 3 ^ 7392, 2930), (2 ^ 4464 + 3 ^ 6692, 2652),
     (2 ^ 8064 + 3 ^ 4181, 2017), (2 ^ 10448 + 3 ^ 4032, 2613), (2 ^ 5231 + 3 ^ 6660, 2639),
     (2 ^ 3216 + 3 ^ 5020, 1990)]
    (by decide +kernel) (by decide +kernel) T13_d6

abbrev T13_d4 : ∀ x ∈ T13.drop 27, Bad x :=
  bad_drop (l := 7)
    [(2 ^ 10271 + 3 ^ 3648, 2568), (2 ^ 4998 + 3 ^ 8513, 3374), (2 ^ 4032 + 3 ^ 6560, 2600),
     (2 ^ 7584 + 3 ^ 4240, 1897), (2 ^ 4848 + 3 ^ 8471, 3357), (2 ^ 10319 + 3 ^ 4116, 2580),
     (2 ^ 3448 + 3 ^ 5184, 2055)]
    (by decide +kernel) (by decide +kernel) T13_d5

abbrev T13_d3 : ∀ x ∈ T13.drop 21, Bad x :=
  bad_drop (l := 6)
    [(2 ^ 4862 + 3 ^ 8601, 3409), (2 ^ 10196 + 3 ^ 4296, 2550), (2 ^ 10064 + 3 ^ 4032, 2517),
     (2 ^ 3872 + 3 ^ 8400, 3329), (2 ^ 6552 + 3 ^ 2272, 1639), (2 ^ 5129 + 3 ^ 8400, 3329)]
    (by decide +kernel) (by decide +kernel) T13_d4

abbrev T13_d2 : ∀ x ∈ T13.drop 14, Bad x :=
  bad_drop (l := 7)
    [(2 ^ 6424 + 3 ^ 2892, 1607), (2 ^ 3264 + 3 ^ 8675, 3438), (2 ^ 8096 + 3 ^ 3920, 2025),
     (2 ^ 4320 + 3 ^ 8663, 3433), (2 ^ 5081 + 3 ^ 5376, 2131), (2 ^ 4800 + 3 ^ 6896, 2733),
     (2 ^ 8144 + 3 ^ 4288, 2037)]
    (by decide +kernel) (by decide +kernel) T13_d3

abbrev T13_d1 : ∀ x ∈ T13.drop 8, Bad x :=
  bad_drop (l := 6)
    [(2 ^ 4550 + 3 ^ 8769, 3475), (2 ^ 4844 + 3 ^ 6980, 2766), (2 ^ 5039 + 3 ^ 7020, 2782),
     (2 ^ 5045 + 3 ^ 8568, 3395), (2 ^ 4284 + 3 ^ 8696, 3446), (2 ^ 6736 + 3 ^ 2304, 1685)]
    (by decide +kernel) (by decide +kernel) T13_d2

abbrev T13_d0 : ∀ x ∈ T13.drop 0, Bad x :=
  bad_drop (l := 8)
    [(2 ^ 5224 + 3 ^ 2544, 1307), (2 ^ 3072 + 3 ^ 4768, 1890), (2 ^ 9416 + 3 ^ 3572, 2355),
     (2 ^ 7424 + 3 ^ 4000, 1857), (2 ^ 7568 + 3 ^ 4284, 1893), (2 ^ 5984 + 3 ^ 2016, 1497),
     (2 ^ 4688 + 3 ^ 8811, 3492), (2 ^ 4992 + 3 ^ 8804, 3489)]
    (by decide +kernel) (by decide +kernel) T13_d1

theorem T13_bad : ∀ x ∈ T13, Bad x := fun x hx => T13_d0 x hx

set_option maxRecDepth 100000 in
/-- Certificates for `k` in `[19501, 21001)`. -/
def L13 : List ℕ :=
  [13009, 301057, 692353, 574657, 339841, 0, 270417700193, 3401036041009, 19441, 1454324612759009,
   27361, 2260961, 578514809, 62081, 0, 63381569, 0, 100560949, 7186513354961, 45776161,
   33345576286826113, 694457, 355057, 1031137, 269057, 56021761, 10889, 0, 5321347, 147010049617,
   121735997137, 151834246127041, 184409, 3355489, 0, 17417, 768161, 107137, 0, 28573393, 0, 0,
   118370576057, 24151, 55691, 2396335489, 43721, 1651249601, 57881, 242119, 13633, 394369, 0,
   34499, 3763573217, 13171, 31183, 11066977, 4566702617, 0, 93195169049, 0, 0, 744077, 0, 60107,
   0, 0, 0, 0, 110881, 10657, 0, 3317441, 45953, 99233, 16657, 958150177, 0, 0, 136252813,
   43496130038401, 0, 366517, 0, 788321, 0, 19489, 0, 101921, 363863041, 11057281, 4463780539,
   2591773, 30113, 0, 70999, 18133, 1258337, 3889441, 921139433, 0, 13681, 0, 14009, 136417,
   107201, 0, 64081, 14401, 0, 0, 76649, 0, 3398357022754633, 11393, 1142454750817, 89833,
   10735577, 0, 0, 1708321, 6126079, 639713, 11452796513, 12187828873249, 226063, 3046920754337,
   2285302480521169, 0, 226501633, 561168449, 40039, 0, 0, 188801, 2197633, 854849, 534562010921,
   636899297, 68747476577855241259, 457387961, 13693, 0, 532283306977, 236853377, 12522857, 0,
   267978097, 14593, 3185713, 10691, 74297, 18049, 0, 344017, 558241, 10321, 40243361, 0, 131617,
   0, 88129, 14298931]

abbrev C13 : ∀ k, 19501 ≤ k → k < 19501 + 1500 → Good 37581 k :=
  rangeS_sound (Q := Q) T13_bad (by norm_num) 1500 19501 L13 (by norm_num) (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Pairs `(a, b)` looked up by the sweep over `[21001, 22501)`: `2 ^ a + 3 ^ b` fails Fermat's test. -/
def T14 : List (ℕ × ℕ) :=
  [(5568, 2752), (5248, 2592), (9200, 4096), (8280, 3808), (10695, 3236), (8564, 3944),
   (3572, 4860), (3576, 5200), (4304, 6876), (10805, 3192), (10656, 2800), (2880, 5296),
   (3616, 5148), (7236, 2024), (5429, 7644), (5444, 7901), (10893, 3848), (6552, 2096),
   (8192, 3360), (3744, 7835), (10656, 2816), (5488, 7200), (5840, 2448), (5832, 2320),
   (8800, 3888), (5506, 7650), (11061, 3770), (5543, 6300), (5040, 7691), (10976, 3056),
   (5136, 7649), (11141, 3824), (8964, 3791), (4176, 7580), (4484, 7452), (10736, 3020),
   (8424, 3712), (5621, 6036)]

abbrev T14_d5 : ∀ x ∈ T14.drop 38, Bad x := bad_end (by decide +kernel)

abbrev T14_d4 : ∀ x ∈ T14.drop 34, Bad x :=
  bad_drop (l := 4)
    [(2 ^ 4484 + 3 ^ 7452, 2953), (2 ^ 10736 + 3 ^ 3020, 2685), (2 ^ 8424 + 3 ^ 3712, 2107),
     (2 ^ 5621 + 3 ^ 6036, 2392)]
    (by decide +kernel) (by decide +kernel) T14_d5

abbrev T14_d3 : ∀ x ∈ T14.drop 28, Bad x :=
  bad_drop (l := 6)
    [(2 ^ 5040 + 3 ^ 7691, 3048), (2 ^ 10976 + 3 ^ 3056, 2745), (2 ^ 5136 + 3 ^ 7649, 3031),
     (2 ^ 11141 + 3 ^ 3824, 2786), (2 ^ 8964 + 3 ^ 3791, 2242), (2 ^ 4176 + 3 ^ 7580, 3004)]
    (by decide +kernel) (by decide +kernel) T14_d4

abbrev T14_d2 : ∀ x ∈ T14.drop 20, Bad x :=
  bad_drop (l := 8)
    [(2 ^ 10656 + 3 ^ 2816, 2665), (2 ^ 5488 + 3 ^ 7200, 2853), (2 ^ 5840 + 3 ^ 2448, 1461),
     (2 ^ 5832 + 3 ^ 2320, 1459), (2 ^ 8800 + 3 ^ 3888, 2201), (2 ^ 5506 + 3 ^ 7650, 3032),
     (2 ^ 11061 + 3 ^ 3770, 2766), (2 ^ 5543 + 3 ^ 6300, 2497)]
    (by decide +kernel) (by decide +kernel) T14_d3

abbrev T14_d1 : ∀ x ∈ T14.drop 11, Bad x :=
  bad_drop (l := 9)
    [(2 ^ 2880 + 3 ^ 5296, 2099), (2 ^ 3616 + 3 ^ 5148, 2040), (2 ^ 7236 + 3 ^ 2024, 1810),
     (2 ^ 5429 + 3 ^ 7644, 3029), (2 ^ 5444 + 3 ^ 7901, 3131), (2 ^ 10893 + 3 ^ 3848, 2724),
     (2 ^ 6552 + 3 ^ 2096, 1639), (2 ^ 8192 + 3 ^ 3360, 2049), (2 ^ 3744 + 3 ^ 7835, 3105)]
    (by decide +kernel) (by decide +kernel) T14_d2

abbrev T14_d0 : ∀ x ∈ T14.drop 0, Bad x :=
  bad_drop (l := 11)
    [(2 ^ 5568 + 3 ^ 2752, 1393), (2 ^ 5248 + 3 ^ 2592, 1313), (2 ^ 9200 + 3 ^ 4096, 2301),
     (2 ^ 8280 + 3 ^ 3808, 2071), (2 ^ 10695 + 3 ^ 3236, 2674), (2 ^ 8564 + 3 ^ 3944, 2142),
     (2 ^ 3572 + 3 ^ 4860, 1926), (2 ^ 3576 + 3 ^ 5200, 2061), (2 ^ 4304 + 3 ^ 6876, 2725),
     (2 ^ 10805 + 3 ^ 3192, 2702), (2 ^ 10656 + 3 ^ 2800, 2665)]
    (by decide +kernel) (by decide +kernel) T14_d1

theorem T14_bad : ∀ x ∈ T14, Bad x := fun x hx => T14_d0 x hx

set_option maxRecDepth 100000 in
/-- Certificates for `k` in `[21001, 22501)`. -/
def L14 : List ℕ :=
  [226636481, 308641, 43932289, 0, 19457, 11827, 63806441, 185467229953, 99577, 7665547, 0, 0,
   115046694953, 18392275578659, 11057, 101921, 71569, 927361, 386641, 266353, 70687121,
   6177931457, 16167905921, 2374810409, 0, 10387369, 41549993, 12161, 732964232449,
   2484463788606593, 206641, 123121, 49409, 104801, 188707, 0, 57793, 76561, 0, 21104857, 0,
   108161, 9957151, 6805821109939, 0, 14561, 57571, 7190793793, 448321, 491137, 41808668479, 0,
   148961, 477614209, 88861, 650761, 53857537, 2920207, 3898082177921, 2279633, 0, 22129, 0,
   23096641, 20177, 2065153, 54979, 13378241, 4329518593, 927361, 0, 0, 0, 0, 200225020883,
   16257401, 284957, 759553, 0, 0, 55921, 0, 105817, 18049, 5206413368713, 0, 79193, 519634457,
   226636481, 0, 163207721561, 9374749, 0, 0, 0, 27457, 0, 58691827, 75659393, 0, 0, 17683,
   2836849, 18875393, 207799, 23608866473, 4008985217, 12289, 902186113, 0, 152058209, 2403091,
   13121, 185089, 0, 705665314033, 0, 6687427, 1153216513, 54427937917729, 20034433, 52937,
   3454313, 2442378977, 0, 0, 0, 18514753, 3415681, 341057, 30689, 33449341873, 276257,
   40114190089, 0, 101921, 0, 26497, 0, 3137617215137, 759553, 0, 14656616409139, 0, 0, 217107841,
   196870441523491]

abbrev C14 : ∀ k, 21001 ≤ k → k < 21001 + 1500 → Good 37581 k :=
  rangeS_sound (Q := Q) T14_bad (by norm_num) 1500 21001 L14 (by norm_num) (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Pairs `(a, b)` looked up by the sweep over `[22501, 24001)`: `2 ^ a + 3 ^ b` fails Fermat's test. -/
def T15 : List (ℕ × ℕ) :=
  [(5432, 7172), (5632, 6912), (9044, 3204), (11309, 3740), (11321, 2880), (11339, 3725),
   (5520, 7433), (4544, 7425), (11369, 3600), (4872, 7373), (5711, 5040), (5716, 7356),
   (11288, 3675), (5376, 7349), (3564, 4888), (5736, 7316), (3824, 3600), (4592, 6912),
   (7128, 2432), (5744, 6864), (11513, 3438), (8960, 3328), (9276, 3596), (5800, 4992),
   (5806, 6930), (4400, 7056), (11669, 3560), (10976, 2816), (5040, 7103), (3888, 4732),
   (3772, 3240), (7560, 1856), (3904, 4032), (2880, 4672), (11783, 2520), (11801, 3360),
   (11804, 2988), (11813, 3488), (11843, 3473), (11696, 2768), (3816, 4180), (7936, 1728),
   (5112, 6848), (5600, 2272), (5120, 5456), (5984, 5844), (11564, 3132)]

abbrev T15_d6 : ∀ x ∈ T15.drop 47, Bad x := bad_end (by decide +kernel)

abbrev T15_d5 : ∀ x ∈ T15.drop 41, Bad x :=
  bad_drop (l := 6)
    [(2 ^ 7936 + 3 ^ 1728, 1985), (2 ^ 5112 + 3 ^ 6848, 2714), (2 ^ 5600 + 3 ^ 2272, 1401),
     (2 ^ 5120 + 3 ^ 5456, 2162), (2 ^ 5984 + 3 ^ 5844, 2316), (2 ^ 11564 + 3 ^ 3132, 2892)]
    (by decide +kernel) (by decide +kernel) T15_d6

abbrev T15_d4 : ∀ x ∈ T15.drop 34, Bad x :=
  bad_drop (l := 7)
    [(2 ^ 11783 + 3 ^ 2520, 2946), (2 ^ 11801 + 3 ^ 3360, 2951), (2 ^ 11804 + 3 ^ 2988, 2952),
     (2 ^ 11813 + 3 ^ 3488, 2954), (2 ^ 11843 + 3 ^ 3473, 2961), (2 ^ 11696 + 3 ^ 2768, 2925),
     (2 ^ 3816 + 3 ^ 4180, 1657)]
    (by decide +kernel) (by decide +kernel) T15_d5

abbrev T15_d3 : ∀ x ∈ T15.drop 24, Bad x :=
  bad_drop (l := 10)
    [(2 ^ 5806 + 3 ^ 6930, 2746), (2 ^ 4400 + 3 ^ 7056, 2796), (2 ^ 11669 + 3 ^ 3560, 2918),
     (2 ^ 10976 + 3 ^ 2816, 2745), (2 ^ 5040 + 3 ^ 7103, 2815), (2 ^ 3888 + 3 ^ 4732, 1876),
     (2 ^ 3772 + 3 ^ 3240, 1284), (2 ^ 7560 + 3 ^ 1856, 1891), (2 ^ 3904 + 3 ^ 4032, 1598),
     (2 ^ 2880 + 3 ^ 4672, 1852)]
    (by decide +kernel) (by decide +kernel) T15_d4

abbrev T15_d2 : ∀ x ∈ T15.drop 14, Bad x :=
  bad_drop (l := 10)
    [(2 ^ 3564 + 3 ^ 4888, 1937), (2 ^ 5736 + 3 ^ 7316, 2899), (2 ^ 3824 + 3 ^ 3600, 1427),
     (2 ^ 4592 + 3 ^ 6912, 2739), (2 ^ 7128 + 3 ^ 2432, 1783), (2 ^ 5744 + 3 ^ 6864, 2720),
     (2 ^ 11513 + 3 ^ 3438, 2879), (2 ^ 8960 + 3 ^ 3328, 2241), (2 ^ 9276 + 3 ^ 3596, 2320),
     (2 ^ 5800 + 3 ^ 4992, 1979)]
    (by decide +kernel) (by decide +kernel) T15_d3

abbrev T15_d1 : ∀ x ∈ T15.drop 7, Bad x :=
  bad_drop (l := 7)
    [(2 ^ 4544 + 3 ^ 7425, 2943), (2 ^ 11369 + 3 ^ 3600, 2843), (2 ^ 4872 + 3 ^ 7373, 2922),
     (2 ^ 5711 + 3 ^ 5040, 1998), (2 ^ 5716 + 3 ^ 7356, 2915), (2 ^ 11288 + 3 ^ 3675, 2823),
     (2 ^ 5376 + 3 ^ 7349, 2912)]
    (by decide +kernel) (by decide +kernel) T15_d2

abbrev T15_d0 : ∀ x ∈ T15.drop 0, Bad x :=
  bad_drop (l := 7)
    [(2 ^ 5432 + 3 ^ 7172, 2842), (2 ^ 5632 + 3 ^ 6912, 2739), (2 ^ 9044 + 3 ^ 3204, 2262),
     (2 ^ 11309 + 3 ^ 3740, 2828), (2 ^ 11321 + 3 ^ 2880, 2831), (2 ^ 11339 + 3 ^ 3725, 2835),
     (2 ^ 5520 + 3 ^ 7433, 2946)]
    (by decide +kernel) (by decide +kernel) T15_d1

theorem T15_bad : ∀ x ∈ T15, Bad x := fun x hx => T15_d0 x hx

set_option maxRecDepth 100000 in
/-- Certificates for `k` in `[22501, 24001)`. -/
def L15 : List ℕ :=
  [43649, 45213569, 19777, 93889, 112429, 137353, 534241, 0, 29253313, 3415108969, 2495321,
   15202849, 0, 174337, 613955699589919, 13217, 912626607833, 0, 0, 0, 232081, 72161, 732468379,
   18017089, 0, 45697, 3870721, 49473122497, 2690657, 621241697, 2250201576225857129, 0, 764689,
   1276165993, 0, 1530097, 0, 85009, 22129, 1676641, 7488769, 65827, 994321, 20625402617, 101921,
   0, 0, 0, 258241, 0, 0, 69576833, 11613401, 127740203, 0, 634177, 0, 18427, 0, 2903389, 0, 0, 0,
   104161, 94649, 150427, 0, 34217, 494721961, 441443, 616789, 101921, 32993, 1875011, 377617, 0,
   715193, 7238401, 0, 2284481, 21737, 0, 8625889, 224401, 994478113, 0, 0, 4713356226433,
   1063009, 45148289, 5097153097, 3876405217, 3767674457, 81458929, 33889751801033, 381881287, 0,
   0, 43649, 3312097, 24721594081, 0, 184528021, 0, 48857, 19073, 0, 571720801, 86220913, 0,
   1241259667, 0, 188904941059, 8373249874177, 7414129, 120041, 17592400129, 14593, 0,
   137135262137, 0, 12387233, 721337, 0, 0, 19387, 0, 65809, 17033, 34880689, 0, 36284513, 0,
   48313, 0, 160615414837531, 608497657, 0, 52609, 8730091, 13697, 578778353, 207481, 0, 760321,
   10753, 52609, 22433, 0, 16903297, 0, 0, 205064833, 37057, 36732793682833, 0, 7624232765707,
   71809, 839176693]

abbrev C15 : ∀ k, 22501 ≤ k → k < 22501 + 1500 → Good 37581 k :=
  rangeS_sound (Q := Q) T15_bad (by norm_num) 1500 22501 L15 (by norm_num) (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Pairs `(a, b)` looked up by the sweep over `[24001, 25501)`: `2 ^ a + 3 ^ b` fails Fermat's test. -/
def T16 : List (ℕ × ℕ) :=
  [(7488, 1792), (3168, 4516), (5742, 6761), (3712, 4212), (6020, 6749), (5820, 6731),
   (3744, 4192), (6448, 2112), (5764, 5352), (6912, 2224), (8928, 3332), (11060, 3309),
   (8116, 1512), (12179, 3000), (12096, 2612), (3864, 4348), (4480, 6336), (4928, 5184),
   (5040, 6449), (12345, 2576), (4136, 3888), (4960, 5856), (12461, 3164), (12471, 3080),
   (12485, 2304), (6020, 6291), (5616, 6284), (12560, 2112), (9752, 3108), (9936, 2948),
   (5760, 2048), (4968, 6020), (5056, 5500), (12428, 2376), (6230, 6081)]

abbrev T16_d5 : ∀ x ∈ T16.drop 35, Bad x := bad_end (by decide +kernel)

abbrev T16_d4 : ∀ x ∈ T16.drop 34, Bad x :=
  bad_drop (l := 1)
    [(2 ^ 6230 + 3 ^ 6081, 2410)]
    (by decide +kernel) (by decide +kernel) T16_d5

abbrev T16_d3 : ∀ x ∈ T16.drop 26, Bad x :=
  bad_drop (l := 8)
    [(2 ^ 5616 + 3 ^ 6284, 2490), (2 ^ 12560 + 3 ^ 2112, 3141), (2 ^ 9752 + 3 ^ 3108, 2439),
     (2 ^ 9936 + 3 ^ 2948, 2485), (2 ^ 5760 + 3 ^ 2048, 1441), (2 ^ 4968 + 3 ^ 6020, 2386),
     (2 ^ 5056 + 3 ^ 5500, 2180), (2 ^ 12428 + 3 ^ 2376, 3108)]
    (by decide +kernel) (by decide +kernel) T16_d4

abbrev T16_d2 : ∀ x ∈ T16.drop 19, Bad x :=
  bad_drop (l := 7)
    [(2 ^ 12345 + 3 ^ 2576, 3087), (2 ^ 4136 + 3 ^ 3888, 1541), (2 ^ 4960 + 3 ^ 5856, 2321),
     (2 ^ 12461 + 3 ^ 3164, 3116), (2 ^ 12471 + 3 ^ 3080, 3118), (2 ^ 12485 + 3 ^ 2304, 3122),
     (2 ^ 6020 + 3 ^ 6291, 2493)]
    (by decide +kernel) (by decide +kernel) T16_d3

abbrev T16_d1 : ∀ x ∈ T16.drop 11, Bad x :=
  bad_drop (l := 8)
    [(2 ^ 11060 + 3 ^ 3309, 2766), (2 ^ 8116 + 3 ^ 1512, 2030), (2 ^ 12179 + 3 ^ 3000, 3045),
     (2 ^ 12096 + 3 ^ 2612, 3025), (2 ^ 3864 + 3 ^ 4348, 1723), (2 ^ 4480 + 3 ^ 6336, 2511),
     (2 ^ 4928 + 3 ^ 5184, 2055), (2 ^ 5040 + 3 ^ 6449, 2556)]
    (by decide +kernel) (by decide +kernel) T16_d2

abbrev T16_d0 : ∀ x ∈ T16.drop 0, Bad x :=
  bad_drop (l := 11)
    [(2 ^ 7488 + 3 ^ 1792, 1873), (2 ^ 3168 + 3 ^ 4516, 1790), (2 ^ 5742 + 3 ^ 6761, 2679),
     (2 ^ 3712 + 3 ^ 4212, 1669), (2 ^ 6020 + 3 ^ 6749, 2675), (2 ^ 5820 + 3 ^ 6731, 2668),
     (2 ^ 3744 + 3 ^ 4192, 1662), (2 ^ 6448 + 3 ^ 2112, 1613), (2 ^ 5764 + 3 ^ 5352, 2121),
     (2 ^ 6912 + 3 ^ 2224, 1729), (2 ^ 8928 + 3 ^ 3332, 2233)]
    (by decide +kernel) (by decide +kernel) T16_d1

theorem T16_bad : ∀ x ∈ T16, Bad x := fun x hx => T16_d0 x hx

set_option maxRecDepth 100000 in
/-- Certificates for `k` in `[24001, 25501)`. -/
def L16 : List ℕ :=
  [2572033, 151681, 40871377, 7827329, 0, 0, 207041, 0, 55691561, 20444729, 725390830379, 0, 0,
   989104937, 18049, 12041, 15361, 153546626603, 425281, 0, 3697407737, 0, 31512857867873,
   2318482963969, 0, 0, 0, 3042401, 0, 220083355081, 99229217, 246913, 390673, 70529, 10667,
   3081881753, 1758209, 0, 0, 107201, 0, 14561, 196072321, 70051, 163411649953, 791699,
   4668200231809, 124769, 13313, 36383968991707, 50811279637, 1220833, 16193, 1723670525910689,
   337898881, 32040553, 0, 221537, 49003, 0, 512729857, 10482467, 1261313, 89855809, 9405390977,
   2185173688724129, 5509577, 108692993, 2680813, 182593, 596826189601, 0, 130610539, 755147,
   943477, 3074593, 0, 0, 110017, 12043, 0, 46601, 757577, 2642004726079594188097, 18401,
   73288129, 27361, 0, 10321937, 14593, 104469789649, 28962161, 0, 174393601, 20192257, 85009,
   10088761, 0, 15739, 10962727, 0, 0, 52291, 0, 0, 337956161, 517246657, 201688033, 86251537,
   7164051003937, 41807677, 336769, 10459, 0, 4668087313, 0, 3461537, 134153, 2190583, 0,
   1625894593, 64009692673, 15346561, 123127, 0, 1027242706965457, 1027767731982907, 37764550069,
   13121, 0, 17569, 16481, 217429, 12589833401, 4282273, 10939, 15973, 110977, 35393, 0, 16571521,
   82189, 152897, 70849, 0, 361409, 61099, 58049, 37633, 14107, 0, 1121686391401, 38384180485537,
   18064777, 19441, 251233, 29017]

abbrev C16 : ∀ k, 24001 ≤ k → k < 24001 + 1500 → Good 37581 k :=
  rangeS_sound (Q := Q) T16_bad (by norm_num) 1500 24001 L16 (by norm_num) (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Pairs `(a, b)` looked up by the sweep over `[25501, 27001)`: `2 ^ a + 3 ^ b` fails Fermat's test. -/
def T17 : List (ℕ × ℕ) :=
  [(6240, 1856), (7968, 1600), (3528, 4000), (6400, 4784), (12821, 2898), (11016, 2372),
   (4304, 3024), (12923, 2933), (8856, 2800), (6479, 5724), (6912, 1760), (6320, 5793),
   (12864, 2864), (10080, 2864), (9000, 2848), (5232, 5705), (3456, 3796), (10584, 2272),
   (6272, 4544), (12744, 2836), (6560, 4928), (8064, 1888), (6576, 5636), (12956, 1848),
   (4384, 3300), (5264, 5625), (13173, 2720), (4264, 3360), (13056, 2000), (4408, 3036),
   (6486, 5489), (6668, 5028), (4456, 3612), (13040, 2304), (12180, 2693), (6688, 4304),
   (11538, 2662), (5184, 4256), (13479, 2576)]

abbrev T17_d5 : ∀ x ∈ T17.drop 39, Bad x := bad_end (by decide +kernel)

abbrev T17_d4 : ∀ x ∈ T17.drop 38, Bad x :=
  bad_drop (l := 1)
    [(2 ^ 13479 + 3 ^ 2576, 3370)]
    (by decide +kernel) (by decide +kernel) T17_d5

abbrev T17_d3 : ∀ x ∈ T17.drop 30, Bad x :=
  bad_drop (l := 8)
    [(2 ^ 6486 + 3 ^ 5489, 2175), (2 ^ 6668 + 3 ^ 5028, 1993), (2 ^ 4456 + 3 ^ 3612, 1432),
     (2 ^ 13040 + 3 ^ 2304, 3261), (2 ^ 12180 + 3 ^ 2693, 3046), (2 ^ 6688 + 3 ^ 4304, 1706),
     (2 ^ 11538 + 3 ^ 2662, 2885), (2 ^ 5184 + 3 ^ 4256, 1687)]
    (by decide +kernel) (by decide +kernel) T17_d4

abbrev T17_d2 : ∀ x ∈ T17.drop 20, Bad x :=
  bad_drop (l := 10)
    [(2 ^ 6560 + 3 ^ 4928, 1953), (2 ^ 8064 + 3 ^ 1888, 2017), (2 ^ 6576 + 3 ^ 5636, 2234),
     (2 ^ 12956 + 3 ^ 1848, 3240), (2 ^ 4384 + 3 ^ 3300, 1308), (2 ^ 5264 + 3 ^ 5625, 2229),
     (2 ^ 13173 + 3 ^ 2720, 3294), (2 ^ 4264 + 3 ^ 3360, 1332), (2 ^ 13056 + 3 ^ 2000, 3265),
     (2 ^ 4408 + 3 ^ 3036, 1203)]
    (by decide +kernel) (by decide +kernel) T17_d3

abbrev T17_d1 : ∀ x ∈ T17.drop 11, Bad x :=
  bad_drop (l := 9)
    [(2 ^ 6320 + 3 ^ 5793, 2296), (2 ^ 12864 + 3 ^ 2864, 3217), (2 ^ 10080 + 3 ^ 2864, 2521),
     (2 ^ 9000 + 3 ^ 2848, 2251), (2 ^ 5232 + 3 ^ 5705, 2261), (2 ^ 3456 + 3 ^ 3796, 1505),
     (2 ^ 10584 + 3 ^ 2272, 2647), (2 ^ 6272 + 3 ^ 4544, 1801), (2 ^ 12744 + 3 ^ 2836, 3187)]
    (by decide +kernel) (by decide +kernel) T17_d2

abbrev T17_d0 : ∀ x ∈ T17.drop 0, Bad x :=
  bad_drop (l := 11)
    [(2 ^ 6240 + 3 ^ 1856, 1561), (2 ^ 7968 + 3 ^ 1600, 1993), (2 ^ 3528 + 3 ^ 4000, 1585),
     (2 ^ 6400 + 3 ^ 4784, 1896), (2 ^ 12821 + 3 ^ 2898, 3206), (2 ^ 11016 + 3 ^ 2372, 2755),
     (2 ^ 4304 + 3 ^ 3024, 1199), (2 ^ 12923 + 3 ^ 2933, 3231), (2 ^ 8856 + 3 ^ 2800, 2215),
     (2 ^ 6479 + 3 ^ 5724, 2269), (2 ^ 6912 + 3 ^ 1760, 1729)]
    (by decide +kernel) (by decide +kernel) T17_d1

theorem T17_bad : ∀ x ∈ T17, Bad x := fun x hx => T17_d0 x hx

set_option maxRecDepth 100000 in
/-- Certificates for `k` in `[25501, 27001)`. -/
def L17 : List ℕ :=
  [1773957330563973377, 1287553, 0, 15021473, 0, 110977, 89487589, 0, 16714356073, 263411,
   25293881, 403969, 0, 375257, 0, 11489, 2278223293, 0, 67776931479438499, 7688077, 70186297,
   165857, 26707433, 1462434097, 7498262566609, 95370877601, 4038243014753, 17345288161, 25393057,
   1927041121, 0, 0, 0, 173273, 0, 24515971, 2478017, 0, 53006689, 70241, 0, 90787026087339847,
   1892857, 167873, 623617, 329089, 0, 3336481, 745543, 1810649, 1726489, 0, 61409, 0, 274177,
   19825150603, 19695113309297, 0, 15643, 39864001, 0, 0, 116201, 0, 592228466209, 0, 0,
   10830907261, 0, 12289, 37313, 17567281, 0, 0, 54824129, 0, 0, 0, 13009, 47741377921,
   47464399933813429689288749221400071363, 15113467, 16369, 0, 29359873, 53683627, 55313,
   61329409, 331777, 529802860125649153, 8847353, 0, 0, 31516983937, 136770961, 250259, 550513,
   140417, 131041, 2013046360934977, 501121, 8279461, 254627137, 6118729, 0, 2935549754201,
   105719281, 0, 665153, 1194209, 295887929, 2120116651, 65077249, 14401, 0, 0, 29490495098512993,
   0, 67489, 0, 45467137, 486470689, 142049, 16488289, 439633334737, 16963, 43969, 0,
   1257110381749, 0, 353921, 250700657, 0, 835721, 124881410208159377, 98731, 491297]

abbrev C17 : ∀ k, 25501 ≤ k → k < 25501 + 1500 → Good 37581 k :=
  rangeS_sound (Q := Q) T17_bad (by norm_num) 1500 25501 L17 (by norm_num) (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Pairs `(a, b)` looked up by the sweep over `[27001, 28501)`: `2 ^ a + 3 ^ b` fails Fermat's test. -/
def T18 : List (ℕ × ℕ) :=
  [(4496, 3168), (6240, 4928), (4516, 2988), (13589, 2226), (10872, 2464), (6813, 4928),
   (6512, 5151), (6824, 4032), (12848, 2196), (6462, 5129), (6496, 3744), (10952, 2548),
   (6862, 4338), (6728, 3900), (6879, 4844), (4584, 2464), (13520, 2112), (6896, 3984),
   (8800, 1392), (6804, 3956), (13883, 2100), (5552, 4905), (6951, 3520), (4648, 3228),
   (6976, 4544), (9040, 1056), (13973, 2408), (6804, 3608), (10920, 2368), (6160, 4608),
   (14055, 1892), (7028, 4733), (6608, 4731), (9184, 1572), (13338, 2350), (11304, 2176),
   (9696, 2240), (7552, 1452), (5672, 4500), (11364, 2291), (9472, 1524), (4704, 4580),
   (14219, 1956), (4600, 3024), (14249, 2142)]

abbrev T18_d5 : ∀ x ∈ T18.drop 45, Bad x := bad_end (by decide +kernel)

abbrev T18_d4 : ∀ x ∈ T18.drop 40, Bad x :=
  bad_drop (l := 5)
    [(2 ^ 9472 + 3 ^ 1524, 2369), (2 ^ 4704 + 3 ^ 4580, 1815), (2 ^ 14219 + 3 ^ 1956, 3555),
     (2 ^ 4600 + 3 ^ 3024, 1199), (2 ^ 14249 + 3 ^ 2142, 3563)]
    (by decide +kernel) (by decide +kernel) T18_d5

abbrev T18_d3 : ∀ x ∈ T18.drop 31, Bad x :=
  bad_drop (l := 9)
    [(2 ^ 7028 + 3 ^ 4733, 1876), (2 ^ 6608 + 3 ^ 4731, 1875), (2 ^ 9184 + 3 ^ 1572, 2297),
     (2 ^ 13338 + 3 ^ 2350, 3335), (2 ^ 11304 + 3 ^ 2176, 2827), (2 ^ 9696 + 3 ^ 2240, 2425),
     (2 ^ 7552 + 3 ^ 1452, 1889), (2 ^ 5672 + 3 ^ 4500, 1784), (2 ^ 11364 + 3 ^ 2291, 2842)]
    (by decide +kernel) (by decide +kernel) T18_d4

abbrev T18_d2 : ∀ x ∈ T18.drop 21, Bad x :=
  bad_drop (l := 10)
    [(2 ^ 5552 + 3 ^ 4905, 1944), (2 ^ 6951 + 3 ^ 3520, 1738), (2 ^ 4648 + 3 ^ 3228, 1280),
     (2 ^ 6976 + 3 ^ 4544, 1801), (2 ^ 9040 + 3 ^ 1056, 2261), (2 ^ 13973 + 3 ^ 2408, 3494),
     (2 ^ 6804 + 3 ^ 3608, 1702), (2 ^ 10920 + 3 ^ 2368, 2731), (2 ^ 6160 + 3 ^ 4608, 1826),
     (2 ^ 14055 + 3 ^ 1892, 3514)]
    (by decide +kernel) (by decide +kernel) T18_d3

abbrev T18_d1 : ∀ x ∈ T18.drop 11, Bad x :=
  bad_drop (l := 10)
    [(2 ^ 10952 + 3 ^ 2548, 2739), (2 ^ 6862 + 3 ^ 4338, 1719), (2 ^ 6728 + 3 ^ 3900, 1683),
     (2 ^ 6879 + 3 ^ 4844, 1920), (2 ^ 4584 + 3 ^ 2464, 1147), (2 ^ 13520 + 3 ^ 2112, 3381),
     (2 ^ 6896 + 3 ^ 3984, 1725), (2 ^ 8800 + 3 ^ 1392, 2201), (2 ^ 6804 + 3 ^ 3956, 1702),
     (2 ^ 13883 + 3 ^ 2100, 3471)]
    (by decide +kernel) (by decide +kernel) T18_d2

abbrev T18_d0 : ∀ x ∈ T18.drop 0, Bad x :=
  bad_drop (l := 11)
    [(2 ^ 4496 + 3 ^ 3168, 1256), (2 ^ 6240 + 3 ^ 4928, 1953), (2 ^ 4516 + 3 ^ 2988, 1184),
     (2 ^ 13589 + 3 ^ 2226, 3398), (2 ^ 10872 + 3 ^ 2464, 2719), (2 ^ 6813 + 3 ^ 4928, 1953),
     (2 ^ 6512 + 3 ^ 5151, 2042), (2 ^ 6824 + 3 ^ 4032, 1707), (2 ^ 12848 + 3 ^ 2196, 3213),
     (2 ^ 6462 + 3 ^ 5129, 2033), (2 ^ 6496 + 3 ^ 3744, 1625)]
    (by decide +kernel) (by decide +kernel) T18_d1

theorem T18_bad : ∀ x ∈ T18, Bad x := fun x hx => T18_d0 x hx

set_option maxRecDepth 100000 in
/-- Certificates for `k` in `[27001, 28501)`. -/
def L18 : List ℕ :=
  [38011937, 3328836558913, 10876929149065927, 0, 2130133199681, 242057,
   6856122817350373274898785760569, 3016890699043313, 36209, 0, 1073410489, 0, 11980839463,
   2943713, 121721, 732097, 78721, 819307, 99041, 0, 0, 2513249, 68993, 69929, 32909, 19417, 0,
   3494801, 108263687691048377, 49863840265148981307521, 496774161953, 0, 576769, 82241,
   544497281, 0, 307273, 20873, 0, 0, 680502577, 340577, 261089, 0, 0, 186113, 12152449, 1229377,
   1480596283207, 0, 1046867, 0, 32833, 0, 4093409, 4192129, 26881, 435553, 1266963079, 0,
   7434387073, 0, 0, 308537, 763942897, 484976641, 0, 0, 5687833, 71821472349761,
   385966892134198824477811, 2513940009419873, 0, 0, 55552309, 28859, 501893232361, 0, 628673,
   23808193, 496289, 28136833, 14369, 1498001, 16481, 980249, 161967889, 19305942003965569, 0,
   999217, 649793, 0, 0, 2071411, 0, 7598389, 482689, 127873, 242211617, 64609, 45697, 2083010273,
   833583149430821089, 50753, 213217, 0, 81248393, 0, 89561, 14593, 5473409, 0, 1777708759,
   2392961, 0, 0, 0, 0, 5795753263, 1522904705052161, 7503469, 0, 734273, 51570621169, 197641,
   18450123024433, 5983297, 1605611989, 0, 17094139, 77159281, 628801, 530672689, 13729, 0,
   369947, 234809, 0, 5480743552385281, 0, 26921, 31337, 4720047641, 0, 0, 0, 34306817, 0, 19447,
   322433, 411632788366753, 11633, 756271, 0, 0]

abbrev C18 : ∀ k, 27001 ≤ k → k < 27001 + 1500 → Good 37581 k :=
  rangeS_sound (Q := Q) T18_bad (by norm_num) 1500 27001 L18 (by norm_num) (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Pairs `(a, b)` looked up by the sweep over `[28501, 30001)`: `2 ^ a + 3 ^ b` fails Fermat's test. -/
def T19 : List (ℕ × ℕ) :=
  [(6704, 3620), (4764, 2392), (14303, 1920), (7728, 1492), (4784, 2916), (13536, 1600),
   (14204, 2132), (7203, 3980), (4816, 2620), (6840, 4331), (9648, 1436), (5792, 4212),
   (14336, 1440), (7072, 4268), (11624, 2128), (3456, 2836), (5816, 3636), (10120, 2121),
   (7752, 1312), (6848, 4221), (14573, 2108), (4704, 2756), (13600, 2096), (12096, 2080),
   (5760, 3808), (14621, 1890), (6655, 4032), (6896, 3180), (4176, 2740), (14036, 1640),
   (7348, 3272), (7373, 4043), (7112, 4029), (11800, 1872), (7389, 3920), (7872, 1040),
   (14168, 1983), (8424, 1316), (4536, 2620), (14861, 1964), (7168, 3648), (14936, 1840),
   (4784, 2320), (14963, 1848), (9792, 1264), (7332, 3791)]

abbrev T19_d6 : ∀ x ∈ T19.drop 46, Bad x := bad_end (by decide +kernel)

abbrev T19_d5 : ∀ x ∈ T19.drop 44, Bad x :=
  bad_drop (l := 2)
    [(2 ^ 9792 + 3 ^ 1264, 2449), (2 ^ 7332 + 3 ^ 3791, 1834)]
    (by decide +kernel) (by decide +kernel) T19_d6

abbrev T19_d4 : ∀ x ∈ T19.drop 37, Bad x :=
  bad_drop (l := 7)
    [(2 ^ 8424 + 3 ^ 1316, 2107), (2 ^ 4536 + 3 ^ 2620, 1135), (2 ^ 14861 + 3 ^ 1964, 3716),
     (2 ^ 7168 + 3 ^ 3648, 1793), (2 ^ 14936 + 3 ^ 1840, 3735), (2 ^ 4784 + 3 ^ 2320, 1197),
     (2 ^ 14963 + 3 ^ 1848, 3741)]
    (by decide +kernel) (by decide +kernel) T19_d5

abbrev T19_d3 : ∀ x ∈ T19.drop 27, Bad x :=
  bad_drop (l := 10)
    [(2 ^ 6896 + 3 ^ 3180, 1725), (2 ^ 4176 + 3 ^ 2740, 1086), (2 ^ 14036 + 3 ^ 1640, 3510),
     (2 ^ 7348 + 3 ^ 3272, 1838), (2 ^ 7373 + 3 ^ 4043, 1844), (2 ^ 7112 + 3 ^ 4029, 1779),
     (2 ^ 11800 + 3 ^ 1872, 2951), (2 ^ 7389 + 3 ^ 3920, 1848), (2 ^ 7872 + 3 ^ 1040, 1969),
     (2 ^ 14168 + 3 ^ 1983, 3543)]
    (by decide +kernel) (by decide +kernel) T19_d4

abbrev T19_d2 : ∀ x ∈ T19.drop 20, Bad x :=
  bad_drop (l := 7)
    [(2 ^ 14573 + 3 ^ 2108, 3644), (2 ^ 4704 + 3 ^ 2756, 1177), (2 ^ 13600 + 3 ^ 2096, 3401),
     (2 ^ 12096 + 3 ^ 2080, 3025), (2 ^ 5760 + 3 ^ 3808, 1509), (2 ^ 14621 + 3 ^ 1890, 3656),
     (2 ^ 6655 + 3 ^ 4032, 1664)]
    (by decide +kernel) (by decide +kernel) T19_d3

abbrev T19_d1 : ∀ x ∈ T19.drop 10, Bad x :=
  bad_drop (l := 10)
    [(2 ^ 9648 + 3 ^ 1436, 2413), (2 ^ 5792 + 3 ^ 4212, 1669), (2 ^ 14336 + 3 ^ 1440, 3585),
     (2 ^ 7072 + 3 ^ 4268, 1769), (2 ^ 11624 + 3 ^ 2128, 2907), (2 ^ 3456 + 3 ^ 2836, 1124),
     (2 ^ 5816 + 3 ^ 3636, 1455), (2 ^ 10120 + 3 ^ 2121, 2531), (2 ^ 7752 + 3 ^ 1312, 1939),
     (2 ^ 6848 + 3 ^ 4221, 1713)]
    (by decide +kernel) (by decide +kernel) T19_d2

abbrev T19_d0 : ∀ x ∈ T19.drop 0, Bad x :=
  bad_drop (l := 10)
    [(2 ^ 6704 + 3 ^ 3620, 1677), (2 ^ 4764 + 3 ^ 2392, 1192), (2 ^ 14303 + 3 ^ 1920, 3576),
     (2 ^ 7728 + 3 ^ 1492, 1933), (2 ^ 4784 + 3 ^ 2916, 1197), (2 ^ 13536 + 3 ^ 1600, 3385),
     (2 ^ 14204 + 3 ^ 2132, 3552), (2 ^ 7203 + 3 ^ 3980, 1801), (2 ^ 4816 + 3 ^ 2620, 1205),
     (2 ^ 6840 + 3 ^ 4331, 1717)]
    (by decide +kernel) (by decide +kernel) T19_d1

theorem T19_bad : ∀ x ∈ T19, Bad x := fun x hx => T19_d0 x hx

set_option maxRecDepth 100000 in
/-- Certificates for `k` in `[28501, 30001)`. -/
def L19 : List ℕ :=
  [10877230923089, 406117, 0, 6687461002591, 728881, 603217, 491677, 12872632769, 14401, 27361, 0,
   0, 13711, 99817, 0, 5991451, 991206721, 16657, 103567, 117219530081, 80833, 53756609,
   100441905141649, 0, 35993, 330456769009, 0, 0, 34217, 0, 155137, 66499, 5930235331169, 1946647,
   10601, 107201, 0, 0, 439441, 0, 55207, 0, 2306107, 238307969, 80929, 111860417, 4493921,
   1042241, 0, 0, 3091037, 0, 0, 9726097, 18245281, 0, 0, 15649, 16661417, 0, 59206969,
   1062385119781, 0, 0, 0, 363588983054317, 33521, 13841, 0, 144751, 0, 0, 1744493041, 0, 26177,
   410257, 62969, 93797153, 613953499, 0, 12473, 25537, 175560053, 4851265729, 28250659337,
   499969, 39901, 16035816473, 0, 0, 6124273, 11897, 0, 437137, 221803009, 0, 658831051, 4774817,
   6186312415267489, 14081, 0, 14593, 10110497, 3368111249, 10433, 0, 0, 28189409, 0, 260812609,
   11052449, 16649, 27817, 324634112717926369, 0, 148513, 0, 0, 1049599, 16693, 171169, 61246363,
   117156961, 104947, 0, 0, 14561, 90583, 1830113, 3150001, 699073, 230017, 126571124513, 0,
   256609, 48226441, 0, 24311060401, 0, 308801, 58771, 14009, 0, 92801, 132184573537,
   567710120454859664942288049121, 68227, 0, 394633, 12758593, 0]

abbrev C19 : ∀ k, 28501 ≤ k → k < 28501 + 1500 → Good 37581 k :=
  rangeS_sound (Q := Q) T19_bad (by norm_num) 1500 28501 L19 (by norm_num) (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Pairs `(a, b)` looked up by the sweep over `[30001, 31501)`: `2 ^ a + 3 ^ b` fails Fermat's test. -/
def T20 : List (ℕ × ℕ) :=
  [(12000, 1888), (15029, 1880), (3712, 2260), (7088, 3420), (9856, 864), (7568, 3653),
   (12600, 1808), (6048, 3536), (8104, 1056), (14672, 1424), (14840, 1779), (9072, 1172),
   (7642, 3402), (7643, 2520), (10192, 1164), (8136, 1088), (6990, 3401), (7702, 2898),
   (5088, 1600), (15425, 1344), (7280, 3303), (9856, 800), (15491, 1649), (7488, 1088),
   (14616, 1600), (15575, 1284), (5184, 2140), (6236, 2460), (13280, 1584), (10432, 1044),
   (15653, 1568), (15663, 1508), (7841, 2240), (6272, 3105), (12240, 1541), (15392, 1536),
   (9520, 864)]

abbrev T20_d6 : ∀ x ∈ T20.drop 37, Bad x := bad_end (by decide +kernel)

abbrev T20_d5 : ∀ x ∈ T20.drop 35, Bad x :=
  bad_drop (l := 2)
    [(2 ^ 15392 + 3 ^ 1536, 3849), (2 ^ 9520 + 3 ^ 864, 2381)]
    (by decide +kernel) (by decide +kernel) T20_d6

abbrev T20_d4 : ∀ x ∈ T20.drop 30, Bad x :=
  bad_drop (l := 5)
    [(2 ^ 15653 + 3 ^ 1568, 3914), (2 ^ 15663 + 3 ^ 1508, 3916), (2 ^ 7841 + 3 ^ 2240, 1961),
     (2 ^ 6272 + 3 ^ 3105, 1569), (2 ^ 12240 + 3 ^ 1541, 3061)]
    (by decide +kernel) (by decide +kernel) T20_d5

abbrev T20_d3 : ∀ x ∈ T20.drop 24, Bad x :=
  bad_drop (l := 6)
    [(2 ^ 14616 + 3 ^ 1600, 3655), (2 ^ 15575 + 3 ^ 1284, 3894), (2 ^ 5184 + 3 ^ 2140, 1297),
     (2 ^ 6236 + 3 ^ 2460, 1560), (2 ^ 13280 + 3 ^ 1584, 3321), (2 ^ 10432 + 3 ^ 1044, 2609)]
    (by decide +kernel) (by decide +kernel) T20_d4

abbrev T20_d2 : ∀ x ∈ T20.drop 17, Bad x :=
  bad_drop (l := 7)
    [(2 ^ 7702 + 3 ^ 2898, 1926), (2 ^ 5088 + 3 ^ 1600, 1273), (2 ^ 15425 + 3 ^ 1344, 3857),
     (2 ^ 7280 + 3 ^ 3303, 1821), (2 ^ 9856 + 3 ^ 800, 2465), (2 ^ 15491 + 3 ^ 1649, 3873),
     (2 ^ 7488 + 3 ^ 1088, 1873)]
    (by decide +kernel) (by decide +kernel) T20_d3

abbrev T20_d1 : ∀ x ∈ T20.drop 9, Bad x :=
  bad_drop (l := 8)
    [(2 ^ 14672 + 3 ^ 1424, 3669), (2 ^ 14840 + 3 ^ 1779, 3711), (2 ^ 9072 + 3 ^ 1172, 2269),
     (2 ^ 7642 + 3 ^ 3402, 1911), (2 ^ 7643 + 3 ^ 2520, 1911), (2 ^ 10192 + 3 ^ 1164, 2549),
     (2 ^ 8136 + 3 ^ 1088, 2035), (2 ^ 6990 + 3 ^ 3401, 1748)]
    (by decide +kernel) (by decide +kernel) T20_d2

abbrev T20_d0 : ∀ x ∈ T20.drop 0, Bad x :=
  bad_drop (l := 9)
    [(2 ^ 12000 + 3 ^ 1888, 3001), (2 ^ 15029 + 3 ^ 1880, 3758), (2 ^ 3712 + 3 ^ 2260, 929),
     (2 ^ 7088 + 3 ^ 3420, 1773), (2 ^ 9856 + 3 ^ 864, 2465), (2 ^ 7568 + 3 ^ 3653, 1893),
     (2 ^ 12600 + 3 ^ 1808, 3151), (2 ^ 6048 + 3 ^ 3536, 1513), (2 ^ 8104 + 3 ^ 1056, 2027)]
    (by decide +kernel) (by decide +kernel) T20_d1

theorem T20_bad : ∀ x ∈ T20, Bad x := fun x hx => T20_d0 x hx

set_option maxRecDepth 100000 in
/-- Certificates for `k` in `[30001, 31501)`. -/
def L20 : List ℕ :=
  [613673, 563816211669569, 98911, 0, 186351762881, 25461248077, 0, 101921, 0, 31863524550337,
   53377, 482689, 18401, 74149, 8088689377, 164729, 22587841, 0, 0, 217422017, 40169, 51522953,
   14221, 626113, 0, 308521, 389561, 122393, 581654281963301377, 0, 0, 66593, 183007267, 4342409,
   688147911553, 337201, 82657, 1404850328964233, 0, 147457, 0, 6014871809, 14593, 31516989761, 0,
   95569, 25063824864769, 1082499793, 7608661, 0, 3896071356641, 0, 0, 38153, 0, 250507645057,
   521317, 101921, 4294753, 16193, 0, 187073, 3746089, 214849, 24090337, 781217, 23873, 430697, 0,
   38113, 342929, 0, 0, 26393, 511183385716673, 10753, 15361, 0, 14557, 10020931, 67922311,
   20980501, 259681, 1113849761, 0, 0, 185551, 0, 13531827497, 1114912661777, 0, 134873, 1128577,
   95461, 145417, 26497, 0, 4962803, 201789761, 156241, 405935078430809, 4865243427928817, 14177,
   0, 0, 519285203, 0, 49398961, 365894377, 3334896163, 0, 30696769, 25054192897, 2491289,
   406262977, 167809, 0, 36883053937, 0, 145681, 0, 6501409, 0, 37161217, 0, 579127743704017,
   1056301003, 1426939, 3802369, 0, 122497, 0, 14561, 0, 36767251, 3525952416337921,
   1241417546921]

abbrev C20 : ∀ k, 30001 ≤ k → k < 30001 + 1500 → Good 37581 k :=
  rangeS_sound (Q := Q) T20_bad (by norm_num) 1500 30001 L20 (by norm_num) (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Pairs `(a, b)` looked up by the sweep over `[31501, 33001)`: `2 ^ a + 3 ^ b` fails Fermat's test. -/
def T21 : List (ℕ × ℕ) :=
  [(7424, 2160), (3888, 1996), (15552, 1492), (5272, 1692), (15828, 1480), (9504, 784),
   (7800, 2933), (10368, 976), (4048, 1740), (12852, 1448), (7332, 2891), (10120, 864),
   (7956, 2300), (15945, 1136), (5472, 2795), (8003, 2628), (16013, 1388), (10752, 1376),
   (7290, 2741), (8045, 2699), (5364, 1432), (8051, 2100), (12896, 1232), (4288, 1620),
   (15908, 1323), (12944, 1296), (8096, 2064), (4104, 1696), (12672, 1271), (7380, 2024),
   (7956, 2519), (7704, 1856), (16301, 1170), (5152, 1620), (8181, 1940), (14040, 1184),
   (10672, 784), (15456, 928), (13608, 1168), (10972, 648), (7490, 2301), (14616, 880),
   (16493, 1148), (7068, 2291)]

abbrev T21_d7 : ∀ x ∈ T21.drop 44, Bad x := bad_end (by decide +kernel)

abbrev T21_d6 : ∀ x ∈ T21.drop 42, Bad x :=
  bad_drop (l := 2)
    [(2 ^ 16493 + 3 ^ 1148, 4124), (2 ^ 7068 + 3 ^ 2291, 1768)]
    (by decide +kernel) (by decide +kernel) T21_d7

abbrev T21_d5 : ∀ x ∈ T21.drop 37, Bad x :=
  bad_drop (l := 5)
    [(2 ^ 15456 + 3 ^ 928, 3865), (2 ^ 13608 + 3 ^ 1168, 3403), (2 ^ 10972 + 3 ^ 648, 2744),
     (2 ^ 7490 + 3 ^ 2301, 1873), (2 ^ 14616 + 3 ^ 880, 3655)]
    (by decide +kernel) (by decide +kernel) T21_d6

abbrev T21_d4 : ∀ x ∈ T21.drop 32, Bad x :=
  bad_drop (l := 5)
    [(2 ^ 16301 + 3 ^ 1170, 4076), (2 ^ 5152 + 3 ^ 1620, 1289), (2 ^ 8181 + 3 ^ 1940, 2046),
     (2 ^ 14040 + 3 ^ 1184, 3511), (2 ^ 10672 + 3 ^ 784, 2669)]
    (by decide +kernel) (by decide +kernel) T21_d5

abbrev T21_d3 : ∀ x ∈ T21.drop 24, Bad x :=
  bad_drop (l := 8)
    [(2 ^ 15908 + 3 ^ 1323, 3978), (2 ^ 12944 + 3 ^ 1296, 3237), (2 ^ 8096 + 3 ^ 2064, 2025),
     (2 ^ 4104 + 3 ^ 1696, 1027), (2 ^ 12672 + 3 ^ 1271, 3169), (2 ^ 7380 + 3 ^ 2024, 1846),
     (2 ^ 7956 + 3 ^ 2519, 1990), (2 ^ 7704 + 3 ^ 1856, 1927)]
    (by decide +kernel) (by decide +kernel) T21_d4

abbrev T21_d2 : ∀ x ∈ T21.drop 16, Bad x :=
  bad_drop (l := 8)
    [(2 ^ 16013 + 3 ^ 1388, 4004), (2 ^ 10752 + 3 ^ 1376, 2689), (2 ^ 7290 + 3 ^ 2741, 1823),
     (2 ^ 8045 + 3 ^ 2699, 2012), (2 ^ 5364 + 3 ^ 1432, 1342), (2 ^ 8051 + 3 ^ 2100, 2013),
     (2 ^ 12896 + 3 ^ 1232, 3225), (2 ^ 4288 + 3 ^ 1620, 1073)]
    (by decide +kernel) (by decide +kernel) T21_d3

abbrev T21_d1 : ∀ x ∈ T21.drop 9, Bad x :=
  bad_drop (l := 7)
    [(2 ^ 12852 + 3 ^ 1448, 3214), (2 ^ 7332 + 3 ^ 2891, 1834), (2 ^ 10120 + 3 ^ 864, 2531),
     (2 ^ 7956 + 3 ^ 2300, 1990), (2 ^ 15945 + 3 ^ 1136, 3987), (2 ^ 5472 + 3 ^ 2795, 1369),
     (2 ^ 8003 + 3 ^ 2628, 2001)]
    (by decide +kernel) (by decide +kernel) T21_d2

abbrev T21_d0 : ∀ x ∈ T21.drop 0, Bad x :=
  bad_drop (l := 9)
    [(2 ^ 7424 + 3 ^ 2160, 1857), (2 ^ 3888 + 3 ^ 1996, 973), (2 ^ 15552 + 3 ^ 1492, 3889),
     (2 ^ 5272 + 3 ^ 1692, 1319), (2 ^ 15828 + 3 ^ 1480, 3958), (2 ^ 9504 + 3 ^ 784, 2377),
     (2 ^ 7800 + 3 ^ 2933, 1951), (2 ^ 10368 + 3 ^ 976, 2593), (2 ^ 4048 + 3 ^ 1740, 1013)]
    (by decide +kernel) (by decide +kernel) T21_d1

theorem T21_bad : ∀ x ∈ T21, Bad x := fun x hx => T21_d0 x hx

set_option maxRecDepth 100000 in
/-- Certificates for `k` in `[31501, 33001)`. -/
def L21 : List ℕ :=
  [860113, 10655724769, 41491, 869657, 1294579931, 0, 55049, 0, 21089, 244731809532961, 848203, 0,
   518041577, 16889, 237936737, 219301, 0, 14081, 158892109, 0, 14610491179, 402547169, 0, 72661,
   4586539961, 27059, 106649, 0, 0, 30313685569, 0, 109482977, 14057, 12031729, 564812929, 0, 0,
   0, 294337, 0, 279168682321, 383110197477887064958361, 5071169, 101921, 0, 470689, 95393,
   107137, 12776321, 105649, 7937473, 83203, 0, 4260001, 0, 13121, 0, 83732605475921, 2371337, 0,
   11423851, 4738457, 7604298247961, 29033, 1097446657, 37217, 0, 34913, 2098363, 45659,
   558745793, 917849, 471041, 0, 267786689, 3778574210169919, 0, 563513481793, 0, 218481541,
   817793, 104161, 6831499, 287873, 0, 70549, 32390977, 0, 0, 375169, 1371213671713, 172133441,
   26729, 0, 357652697, 23297, 261332881, 0, 88129, 920053, 468289, 270583, 0, 10433, 998520361,
   0, 98689, 18191809, 457804481, 0, 581209132001, 0, 0, 17729, 11685073, 0, 6937569388313,
   4775685857, 104801, 0, 0, 416833, 19489, 0, 66146791, 322746890441, 0, 0, 271177, 117977,
   12161, 0, 27809, 20452629047803, 0, 509660370433, 216113, 0, 0, 75426529, 0, 273601, 0]

abbrev C21 : ∀ k, 31501 ≤ k → k < 31501 + 1500 → Good 37581 k :=
  rangeS_sound (Q := Q) T21_bad (by norm_num) 1500 31501 L21 (by norm_num) (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Pairs `(a, b)` looked up by the sweep over `[33001, 34501)`: `2 ^ a + 3 ^ b` fails Fermat's test. -/
def T22 : List (ℕ × ℕ) :=
  [(7876, 2184), (5504, 1200), (8264, 2261), (16545, 896), (6624, 2225), (8120, 2211),
   (16595, 876), (11968, 1040), (8315, 1848), (12960, 832), (6640, 2016), (7986, 2069),
   (7164, 1652), (5580, 1288), (8120, 1872), (16760, 672), (8250, 1973), (14436, 776),
   (8300, 1923), (8432, 1536), (12992, 864), (13520, 928), (16724, 939), (9612, 500),
   (4824, 1228), (7968, 1760), (4512, 1120), (16808, 873), (6824, 1344), (8000, 1248),
   (17105, 672), (15792, 836), (17129, 750), (7790, 1386), (17151, 740), (10692, 424),
   (17228, 700), (11488, 516), (11484, 460)]

abbrev T22_d8 : ∀ x ∈ T22.drop 39, Bad x := bad_end (by decide +kernel)

abbrev T22_d7 : ∀ x ∈ T22.drop 38, Bad x :=
  bad_drop (l := 1)
    [(2 ^ 11484 + 3 ^ 460, 2872)]
    (by decide +kernel) (by decide +kernel) T22_d8

abbrev T22_d6 : ∀ x ∈ T22.drop 34, Bad x :=
  bad_drop (l := 4)
    [(2 ^ 17151 + 3 ^ 740, 4288), (2 ^ 10692 + 3 ^ 424, 2674), (2 ^ 17228 + 3 ^ 700, 4308),
     (2 ^ 11488 + 3 ^ 516, 2873)]
    (by decide +kernel) (by decide +kernel) T22_d7

abbrev T22_d5 : ∀ x ∈ T22.drop 31, Bad x :=
  bad_drop (l := 3)
    [(2 ^ 15792 + 3 ^ 836, 3949), (2 ^ 17129 + 3 ^ 750, 4283), (2 ^ 7790 + 3 ^ 1386, 1948)]
    (by decide +kernel) (by decide +kernel) T22_d6

abbrev T22_d4 : ∀ x ∈ T22.drop 27, Bad x :=
  bad_drop (l := 4)
    [(2 ^ 16808 + 3 ^ 873, 4203), (2 ^ 6824 + 3 ^ 1344, 1707), (2 ^ 8000 + 3 ^ 1248, 2001),
     (2 ^ 17105 + 3 ^ 672, 4277)]
    (by decide +kernel) (by decide +kernel) T22_d5

abbrev T22_d3 : ∀ x ∈ T22.drop 21, Bad x :=
  bad_drop (l := 6)
    [(2 ^ 13520 + 3 ^ 928, 3381), (2 ^ 16724 + 3 ^ 939, 4182), (2 ^ 9612 + 3 ^ 500, 2404),
     (2 ^ 4824 + 3 ^ 1228, 1207), (2 ^ 7968 + 3 ^ 1760, 1993), (2 ^ 4512 + 3 ^ 1120, 1129)]
    (by decide +kernel) (by decide +kernel) T22_d4

abbrev T22_d2 : ∀ x ∈ T22.drop 15, Bad x :=
  bad_drop (l := 6)
    [(2 ^ 16760 + 3 ^ 672, 4191), (2 ^ 8250 + 3 ^ 1973, 2063), (2 ^ 14436 + 3 ^ 776, 3610),
     (2 ^ 8300 + 3 ^ 1923, 2076), (2 ^ 8432 + 3 ^ 1536, 2109), (2 ^ 12992 + 3 ^ 864, 3249)]
    (by decide +kernel) (by decide +kernel) T22_d3

abbrev T22_d1 : ∀ x ∈ T22.drop 7, Bad x :=
  bad_drop (l := 8)
    [(2 ^ 11968 + 3 ^ 1040, 2993), (2 ^ 8315 + 3 ^ 1848, 2079), (2 ^ 12960 + 3 ^ 832, 3241),
     (2 ^ 6640 + 3 ^ 2016, 1661), (2 ^ 7986 + 3 ^ 2069, 1997), (2 ^ 7164 + 3 ^ 1652, 1792),
     (2 ^ 5580 + 3 ^ 1288, 1396), (2 ^ 8120 + 3 ^ 1872, 2031)]
    (by decide +kernel) (by decide +kernel) T22_d2

abbrev T22_d0 : ∀ x ∈ T22.drop 0, Bad x :=
  bad_drop (l := 7)
    [(2 ^ 7876 + 3 ^ 2184, 1970), (2 ^ 5504 + 3 ^ 1200, 1377), (2 ^ 8264 + 3 ^ 2261, 2067),
     (2 ^ 16545 + 3 ^ 896, 4137), (2 ^ 6624 + 3 ^ 2225, 1657), (2 ^ 8120 + 3 ^ 2211, 2031),
     (2 ^ 16595 + 3 ^ 876, 4149)]
    (by decide +kernel) (by decide +kernel) T22_d1

theorem T22_bad : ∀ x ∈ T22, Bad x := fun x hx => T22_d0 x hx

set_option maxRecDepth 100000 in
/-- Certificates for `k` in `[33001, 34501)`. -/
def L22 : List ℕ :=
  [4246102433, 0, 0, 2356219, 12709681, 0, 86561, 675841, 0, 161201, 81841624867, 0, 341619281, 0,
   10567, 0, 10858753, 16356793, 0, 282691, 148961, 0, 75608184721, 26177, 75467629, 566237149,
   1271251193478577, 3915473391953, 13512689473, 55921, 0, 1478273, 3444289, 16959521, 0, 4124929,
   10243, 736793, 234969461849, 0, 0, 174056833, 0, 1940945084149, 64609, 0, 0, 2738714796721,
   22433, 262039837, 18433, 36045881953, 18967177620241, 532033, 19934689, 18057763, 13241,
   1881246364350337, 0, 14898929, 229509121, 0, 34337, 28687, 70849, 53377, 4341572867547296081,
   6932917, 0, 0, 35061869627, 0, 35401, 0, 0, 0, 88129, 1413116815433, 35461547969, 22418821,
   49422598229359, 0, 240511987, 851475721, 99041, 166657, 0, 164024599, 38713, 0, 29633,
   349964897, 6253001, 386321239, 83873, 99259529, 67911043897, 0, 381097, 521417058523, 3404377,
   0, 68502623513336153, 1632046590034489, 0, 30976640656761633570307, 612095537, 15329, 88993,
   422636761, 0, 0, 57468349889, 17921, 0, 150289917983761, 169430791, 0, 16369, 0, 422600513,
   33889, 112571, 4321123, 151337, 953321947, 567793, 534064265951633, 0, 989481582147871, 88471,
   41789353, 51137, 146431262255521, 0, 38404801, 0, 97519239113, 0, 4722049]

abbrev C22 : ∀ k, 33001 ≤ k → k < 33001 + 1500 → Good 37581 k :=
  rangeS_sound (Q := Q) T22_bad (by norm_num) 1500 33001 L22 (by norm_num) (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Pairs `(a, b)` looked up by the sweep over `[34501, 36001)`: `2 ^ a + 3 ^ b` fails Fermat's test. -/
def T23 : List (ℕ × ℕ) :=
  [(13812, 761), (6912, 1505), (8645, 1499), (8096, 1260), (6912, 1376), (11596, 360),
   (15488, 636), (8708, 1320), (14976, 524), (14024, 576), (8792, 864), (8316, 1196),
   (8646, 1169), (17625, 464), (14040, 448), (14994, 562), (11776, 300), (8600, 1119),
   (16016, 444), (11788, 360), (8856, 860), (14204, 516), (14240, 432), (8913, 920), (7128, 896),
   (10188, 316), (8460, 911), (6048, 905), (7120, 816), (17696, 320), (5824, 540)]

abbrev T23_d6 : ∀ x ∈ T23.drop 31, Bad x := bad_end (by decide +kernel)

abbrev T23_d5 : ∀ x ∈ T23.drop 29, Bad x :=
  bad_drop (l := 2)
    [(2 ^ 17696 + 3 ^ 320, 4425), (2 ^ 5824 + 3 ^ 540, 1457)]
    (by decide +kernel) (by decide +kernel) T23_d6

abbrev T23_d4 : ∀ x ∈ T23.drop 22, Bad x :=
  bad_drop (l := 7)
    [(2 ^ 14240 + 3 ^ 432, 3561), (2 ^ 8913 + 3 ^ 920, 2229), (2 ^ 7128 + 3 ^ 896, 1783),
     (2 ^ 10188 + 3 ^ 316, 2548), (2 ^ 8460 + 3 ^ 911, 2116), (2 ^ 6048 + 3 ^ 905, 1513),
     (2 ^ 7120 + 3 ^ 816, 1781)]
    (by decide +kernel) (by decide +kernel) T23_d5

abbrev T23_d3 : ∀ x ∈ T23.drop 17, Bad x :=
  bad_drop (l := 5)
    [(2 ^ 8600 + 3 ^ 1119, 2151), (2 ^ 16016 + 3 ^ 444, 4005), (2 ^ 11788 + 3 ^ 360, 2948),
     (2 ^ 8856 + 3 ^ 860, 2215), (2 ^ 14204 + 3 ^ 516, 3552)]
    (by decide +kernel) (by decide +kernel) T23_d4

abbrev T23_d2 : ∀ x ∈ T23.drop 13, Bad x :=
  bad_drop (l := 4)
    [(2 ^ 17625 + 3 ^ 464, 4407), (2 ^ 14040 + 3 ^ 448, 3511), (2 ^ 14994 + 3 ^ 562, 3749),
     (2 ^ 11776 + 3 ^ 300, 2945)]
    (by decide +kernel) (by decide +kernel) T23_d3

abbrev T23_d1 : ∀ x ∈ T23.drop 8, Bad x :=
  bad_drop (l := 5)
    [(2 ^ 14976 + 3 ^ 524, 3745), (2 ^ 14024 + 3 ^ 576, 3507), (2 ^ 8792 + 3 ^ 864, 2199),
     (2 ^ 8316 + 3 ^ 1196, 2080), (2 ^ 8646 + 3 ^ 1169, 2162)]
    (by decide +kernel) (by decide +kernel) T23_d2

abbrev T23_d0 : ∀ x ∈ T23.drop 0, Bad x :=
  bad_drop (l := 8)
    [(2 ^ 13812 + 3 ^ 761, 3454), (2 ^ 6912 + 3 ^ 1505, 1729), (2 ^ 8645 + 3 ^ 1499, 2162),
     (2 ^ 8096 + 3 ^ 1260, 2025), (2 ^ 6912 + 3 ^ 1376, 1729), (2 ^ 11596 + 3 ^ 360, 2900),
     (2 ^ 15488 + 3 ^ 636, 3873), (2 ^ 8708 + 3 ^ 1320, 2178)]
    (by decide +kernel) (by decide +kernel) T23_d1

theorem T23_bad : ∀ x ∈ T23, Bad x := fun x hx => T23_d0 x hx

set_option maxRecDepth 100000 in
/-- Certificates for `k` in `[34501, 36001)`. -/
def L23 : List ℕ :=
  [115286389, 5341497369473, 0, 5462689, 17713, 191112881873, 0, 19777, 11969, 0, 2274137273, 0,
   16382257, 53297204353, 361873, 19457, 0, 43717, 197179248089, 163993, 9045643, 231169, 136753,
   131595517, 457634590521149, 2130901, 25889, 1174463233, 0, 0, 45967553, 0, 29153, 47017411237,
   287233, 987457, 585853, 10341559358209, 473034061793, 126011, 0, 14561, 139721, 64961249,
   1984459, 164513, 4470209, 78401, 0, 95280679482909929, 147728257, 23099, 1153441, 449241128029,
   40697, 0, 0, 72770833, 22425353, 70849, 104978353, 17801281, 28579, 0, 0, 20543478049,
   309017381377, 11016448673, 25938536387, 0, 0, 0, 3303667753, 0, 21169, 0,
   2513302509960848877121, 375643, 786997431567187, 0, 10273, 123593, 337201, 19457,
   25018829462369, 0, 338369, 5324393, 7654529, 17938988731, 5747281, 5423897, 20483, 0,
   36168618529, 322213, 16693249, 13336928993, 13297, 7417759, 3820443841, 1323442667137, 382267,
   0, 306913, 0, 0, 0, 13833646824427, 838897, 0, 352585641242533, 0, 21881, 0, 49121, 0,
   89817400961, 1412884553589331528001, 0, 49572181, 594934673, 670129, 156539, 352841, 2141123]

abbrev C23 : ∀ k, 34501 ≤ k → k < 34501 + 1500 → Good 37581 k :=
  rangeS_sound (Q := Q) T23_bad (by norm_num) 1500 34501 L23 (by norm_num) (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Pairs `(a, b)` looked up by the sweep over `[36001, 37501)`: `2 ^ a + 3 ^ b` fails Fermat's test. -/
def T24 : List (ℕ × ℕ) :=
  [(8180, 783), (17816, 300), (9028, 584), (9032, 544), (10332, 232), (17732, 345), (11776, 192),
   (8352, 512), (11664, 212), (9096, 560), (5760, 352), (9116, 444), (18281, 254), (7836, 392),
   (14696, 180), (12276, 100), (5824, 180), (8380, 216), (14432, 144), (9232, 252), (4896, 196),
   (8120, 288), (4928, 160), (15888, 125), (8556, 239), (9291, 164), (7968, 191), (9308, 173),
   (14900, 81), (8768, 141), (8820, 104), (9108, 131), (18348, 65), (8838, 113), (9568, 36),
   (9365, 48)]

abbrev T24_d6 : ∀ x ∈ T24.drop 36, Bad x := bad_end (by decide +kernel)

abbrev T24_d5 : ∀ x ∈ T24.drop 33, Bad x :=
  bad_drop (l := 3)
    [(2 ^ 8838 + 3 ^ 113, 2210), (2 ^ 9568 + 3 ^ 36, 2393), (2 ^ 9365 + 3 ^ 48, 2342)]
    (by decide +kernel) (by decide +kernel) T24_d6

abbrev T24_d4 : ∀ x ∈ T24.drop 27, Bad x :=
  bad_drop (l := 6)
    [(2 ^ 9308 + 3 ^ 173, 2328), (2 ^ 14900 + 3 ^ 81, 3726), (2 ^ 8768 + 3 ^ 141, 2193),
     (2 ^ 8820 + 3 ^ 104, 2206), (2 ^ 9108 + 3 ^ 131, 2278), (2 ^ 18348 + 3 ^ 65, 4588)]
    (by decide +kernel) (by decide +kernel) T24_d5

abbrev T24_d3 : ∀ x ∈ T24.drop 18, Bad x :=
  bad_drop (l := 9)
    [(2 ^ 14432 + 3 ^ 144, 3609), (2 ^ 9232 + 3 ^ 252, 2309), (2 ^ 4896 + 3 ^ 196, 1225),
     (2 ^ 8120 + 3 ^ 288, 2031), (2 ^ 4928 + 3 ^ 160, 1233), (2 ^ 15888 + 3 ^ 125, 3973),
     (2 ^ 8556 + 3 ^ 239, 2140), (2 ^ 9291 + 3 ^ 164, 2323), (2 ^ 7968 + 3 ^ 191, 1993)]
    (by decide +kernel) (by decide +kernel) T24_d4

abbrev T24_d2 : ∀ x ∈ T24.drop 12, Bad x :=
  bad_drop (l := 6)
    [(2 ^ 18281 + 3 ^ 254, 4571), (2 ^ 7836 + 3 ^ 392, 1960), (2 ^ 14696 + 3 ^ 180, 3675),
     (2 ^ 12276 + 3 ^ 100, 3070), (2 ^ 5824 + 3 ^ 180, 1457), (2 ^ 8380 + 3 ^ 216, 2096)]
    (by decide +kernel) (by decide +kernel) T24_d3

abbrev T24_d1 : ∀ x ∈ T24.drop 5, Bad x :=
  bad_drop (l := 7)
    [(2 ^ 17732 + 3 ^ 345, 4434), (2 ^ 11776 + 3 ^ 192, 2945), (2 ^ 8352 + 3 ^ 512, 2089),
     (2 ^ 11664 + 3 ^ 212, 2917), (2 ^ 9096 + 3 ^ 560, 2275), (2 ^ 5760 + 3 ^ 352, 1441),
     (2 ^ 9116 + 3 ^ 444, 2280)]
    (by decide +kernel) (by decide +kernel) T24_d2

abbrev T24_d0 : ∀ x ∈ T24.drop 0, Bad x :=
  bad_drop (l := 5)
    [(2 ^ 8180 + 3 ^ 783, 2046), (2 ^ 17816 + 3 ^ 300, 4455), (2 ^ 9028 + 3 ^ 584, 2258),
     (2 ^ 9032 + 3 ^ 544, 2259), (2 ^ 10332 + 3 ^ 232, 2584)]
    (by decide +kernel) (by decide +kernel) T24_d1

theorem T24_bad : ∀ x ∈ T24, Bad x := fun x hx => T24_d0 x hx

set_option maxRecDepth 100000 in
/-- Certificates for `k` in `[36001, 37501)`. -/
def L24 : List ℕ :=
  [0, 0, 107835127553, 10627293024641, 186433376118620929, 20347, 147137, 0, 26177, 20375881, 0,
   18591624477277, 14401, 113233, 0, 0, 120737, 1057479011887087, 570881, 90401, 0,
   16942981884769, 333449, 112534273, 23873, 576031, 9375649, 449582641, 2068769, 0, 0, 70034561,
   809569, 17033, 637446603481207297, 5682969889, 0, 428353, 0, 12996297689, 260526337, 166351,
   3131377, 8716289, 0, 4383713, 15643, 96329, 740321, 32299, 1155937, 42689, 25423777, 1861697,
   6473540641, 139969, 63353, 261881, 107995582890001, 15509562433, 396657887796161, 0, 761129,
   2377729, 32029, 36353, 64243796257, 571633, 0, 6455017, 944274193, 247099, 57193, 2139036391,
   57793, 9014221, 135328001, 407969, 90019, 696481, 12441060045793, 20345375329, 119678795521,
   663143809, 27112927, 2108611, 61696277921, 126613, 981319, 0, 20707, 50587, 167035769, 567607,
   0, 44129, 65449637791, 0, 146849, 0, 0, 153869068193, 0, 2155691, 153895175081, 0, 192617,
   1902699274753, 0, 11859457, 119191, 0, 178087831, 2476654361, 0, 21569, 10529, 0, 1311933199,
   1112977, 24367921, 3647263, 131713, 13190977, 0, 24292897, 278154923, 38921, 1525631321, 0,
   283873, 43969, 112452805601, 0, 0, 6872593702360531, 57601, 0, 1012011881, 34513, 0, 0, 0,
   974177, 32405221, 0, 88071376505473, 0, 1029116609, 314002162763, 12289, 13729, 0, 541417,
   772766807993, 10243, 1360889, 45259, 14265931]

abbrev C24 : ∀ k, 36001 ≤ k → k < 36001 + 1500 → Good 37581 k :=
  rangeS_sound (Q := Q) T24_bad (by norm_num) 1500 36001 L24 (by norm_num) (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Pairs `(a, b)` looked up by the sweep over `[37501, 37581)`: `2 ^ a + 3 ^ b` fails Fermat's test. -/
def T25 : List (ℕ × ℕ) :=
  [(9376, 36), (12516, 4), (9960, 1)]

abbrev T25_d1 : ∀ x ∈ T25.drop 3, Bad x := bad_end (by decide +kernel)

abbrev T25_d0 : ∀ x ∈ T25.drop 0, Bad x :=
  bad_drop (l := 3)
    [(2 ^ 9376 + 3 ^ 36, 2345), (2 ^ 12516 + 3 ^ 4, 3130), (2 ^ 9960 + 3 ^ 1, 2491)]
    (by decide +kernel) (by decide +kernel) T25_d1

theorem T25_bad : ∀ x ∈ T25, Bad x := fun x hx => T25_d0 x hx

set_option maxRecDepth 100000 in
/-- Certificates for `k` in `[37501, 37581)`. -/
def L25 : List ℕ :=
  [3396392947097, 0, 151783, 183588673, 1564553, 0, 1047252043, 23989536721, 171541, 0,
   5557633579]

abbrev C25 : ∀ k, 37501 ≤ k → k < 37501 + 80 → Good 37581 k :=
  rangeS_sound (Q := Q) T25_bad (by norm_num) 80 37501 L25 (by norm_num) (by norm_num) (by decide +kernel)

theorem all_good (k : ℕ) (h0 : 0 < k) (h1 : k < 37581) : Good 37581 k :=
  if h0 : k < 1501 then C0 k (by omega) (by omega) else
    if h1 : k < 3001 then C1 k (by omega) (by omega) else
      if h2 : k < 4501 then C2 k (by omega) (by omega) else
        if h3 : k < 6001 then C3 k (by omega) (by omega) else
          if h4 : k < 7501 then C4 k (by omega) (by omega) else
            if h5 : k < 9001 then C5 k (by omega) (by omega) else
              if h6 : k < 10501 then C6 k (by omega) (by omega) else
                if h7 : k < 12001 then C7 k (by omega) (by omega) else
                  if h8 : k < 13501 then C8 k (by omega) (by omega) else
                    if h9 : k < 15001 then C9 k (by omega) (by omega) else
                      if h10 : k < 16501 then C10 k (by omega) (by omega) else
                        if h11 : k < 18001 then C11 k (by omega) (by omega) else
                          if h12 : k < 19501 then C12 k (by omega) (by omega) else
                            if h13 : k < 21001 then C13 k (by omega) (by omega) else
                              if h14 : k < 22501 then C14 k (by omega) (by omega) else
                                if h15 : k < 24001 then C15 k (by omega) (by omega) else
                                  if h16 : k < 25501 then C16 k (by omega) (by omega) else
                                    if h17 : k < 27001 then C17 k (by omega) (by omega) else
                                      if h18 : k < 28501 then C18 k (by omega) (by omega) else
                                        if h19 : k < 30001 then C19 k (by omega) (by omega) else
                                          if h20 : k < 31501 then C20 k (by omega) (by omega) else
                                            if h21 : k < 33001 then C21 k (by omega) (by omega) else
                                              if h22 : k < 34501 then C22 k (by omega) (by omega) else
                                                if h23 : k < 36001 then C23 k (by omega) (by omega) else
                                                  if h24 : k < 37501 then C24 k (by omega) (by omega) else
                                                    C25 k (by omega) (by omega)

end A344

/-- The statement of `OMA.S_oeis_a234344.main` fails at `n = 37581`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a234344.main) := by
  intro h
  obtain ⟨k, a, b, hk0, hkn, ha, hb, hp⟩ := h 37581 (by norm_num)
  exact A344.all_good k hk0 hkn a b ha hb hp
