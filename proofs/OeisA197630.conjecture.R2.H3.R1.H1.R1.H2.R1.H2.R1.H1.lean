import OMAReductions.R_OeisA197630_conjecture_R2_H3_R1_H1_R1_H2_R1_H2_R1
import Mathlib

open OeisA197630

/-- Square-and-multiply modulo `M`, as a structural recursion the kernel can run. -/
def pm (M : ℕ) (f : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (fun _ _ c => c)
    (fun _ ih a e c => cond (Nat.beq (a * a % M + e + c) 0) (ih (a * a % M) (e / 2) (cond (Nat.beq (e % 2) 1) (c * a % M) c))
      (ih (a * a % M) (e / 2) (cond (Nat.beq (e % 2) 1) (c * a % M) c))) f

theorem pm_eq (M f : ℕ) : ∀ a e c, e < 2 ^ f → pm M f a e c ≡ c * a ^ e [MOD M] := by
  induction f with
  | zero =>
    intro a e c h
    obtain rfl : e = 0 := by simpa using h
    simp [pm]; rfl
  | succ f ih =>
    intro a e c h
    have h1 : pm M (f + 1) a e c =
        pm M f (a * a % M) (e / 2) (cond (Nat.beq (e % 2) 1) (c * a % M) c) := by
      change cond _ _ _ = _
      cases Nat.beq (a * a % M + e + c) 0 <;> rfl
    have h2 : e / 2 < 2 ^ f := by rw [pow_succ] at h; omega
    rw [h1]
    refine (ih _ _ _ h2).trans ?_
    have h3 : (a * a % M) ^ (e / 2) ≡ a ^ (2 * (e / 2)) [MOD M] := by
      rw [pow_mul, sq]; exact (Nat.mod_modEq _ _).pow _
    rcases Nat.mod_two_eq_zero_or_one e with h4 | h4
    · rw [h4]
      have h5 : 2 * (e / 2) = e := by omega
      rw [h5] at h3
      exact h3.mul_left c
    · rw [h4]
      have h5 : e = 2 * (e / 2) + 1 := by omega
      have h6 := (Nat.mod_modEq (c * a) M).mul h3
      have h7 : c * a * a ^ (2 * (e / 2)) = c * a ^ e := by
        conv_rhs => rw [h5]
        rw [pow_succ]; ring
      rw [h7] at h6
      exact h6

/-- `∑_{1 ≤ k ≤ n} (k^(p-1) - 1) / p` in the natural numbers. -/
def sQ (p : ℕ) (n : ℕ) : ℕ := Nat.rec 0 (fun k s => s + ((k + 1) ^ (p - 1) - 1) / p) n

def fac (n : ℕ) : ℕ := Nat.rec 1 (fun k s => (k + 1) * s) n

def lq (p : ℕ) : ℕ := (sQ p (p - 1) - (fac (p - 1) + 1) / p) / p

theorem fac_eq (n : ℕ) : fac n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.factorial_succ, ← ih]; rfl

theorem sQ_eq (p n : ℕ) : ((sQ p n : ℕ) : ℤ) = ∑ k ∈ Finset.Ico 1 (n + 1), fermatQuotient k p := by
  induction n with
  | zero => simp [sQ]
  | succ n ih =>
    rw [Finset.sum_Ico_succ_top (by omega), ← ih]
    have h : sQ p (n + 1) = sQ p n + ((n + 1) ^ (p - 1) - 1) / p := rfl
    have h1 : 1 ≤ (n + 1) ^ (p - 1) := Nat.one_le_pow _ _ (by omega)
    rw [h]
    unfold fermatQuotient
    push_cast [Nat.cast_sub h1]
    rfl

theorem lq_eq {p : ℕ} (hp : 1 ≤ p) (h : (fac (p - 1) + 1) / p ≤ sQ p (p - 1)) :
    lerchQuotient p = lq p := by
  have h1 := sQ_eq p (p - 1)
  rw [Nat.sub_add_cancel hp] at h1
  have h2 : wilsonQuotient p = (((fac (p - 1) + 1) / p : ℕ) : ℤ) := by
    unfold wilsonQuotient
    rw [fac_eq]
    push_cast
    rfl
  unfold lerchQuotient
  simp only
  rw [← h1, h2, ← Nat.cast_sub h, ← Int.natCast_div, Int.natAbs_natCast]
  rfl

/-- A prime other than 3 passes the Fermat test to base 3. -/
theorem fermat_test {N f : ℕ} (hf : N - 1 < 2 ^ f) (h3 : N % 3 ≠ 0)
    (h : Nat.beq (pm N f 3 (N - 1) 1 % N) 1 = false) : ¬ N.Prime := by
  intro hN
  have hc : Nat.Coprime 3 N := (Nat.coprime_primes Nat.prime_three hN).mpr (fun h => h3 (by rw [← h]))
  have e0 : 3 ^ (N - 1) ≡ 1 [MOD N] := by
    rw [← Nat.totient_prime hN]; exact Nat.ModEq.pow_totient hc
  have e := pm_eq N f 3 (N - 1) 1 hf
  rw [one_mul] at e
  replace e := e.trans e0
  unfold Nat.ModEq at e
  rw [Nat.mod_eq_of_lt hN.one_lt] at e
  rw [e] at h
  exact absurd h (by decide)

theorem which : ∀ p < 1201, 1000 ≤ p ∧ p % 12 = 1 ∧ p.Prime ∧ ((p + 1) / 2).Prime →
    p = 1093 ∨ p = 1153 := by
  decide +kernel

theorem le1 : (fac (1093 - 1) + 1) / 1093 ≤ sQ 1093 (1093 - 1) := by decide +kernel
theorem le2 : (fac (1153 - 1) + 1) / 1153 ≤ sQ 1153 (1153 - 1) := by decide +kernel
theorem size1 : lq 1093 - 1 < 2 ^ 11002 := by decide +kernel
theorem three1 : lq 1093 % 3 ≠ 0 := by decide +kernel
theorem test1 : Nat.beq (pm (lq 1093) 11002 3 (lq 1093 - 1) 1 % lq 1093) 1 = false := by decide +kernel
theorem div2 : lq 1153 % 17 = 0 := by decide +kernel

theorem OMA.solution : OMA.R_OeisA197630_conjecture_R2_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro p _ h1 h2 h3 h4 h5 _ _ _ h6
  rcases which p (by omega) ⟨h3, h4, h2, h5⟩ with rfl | rfl
  · rw [lq_eq (by norm_num) le1]
    exact fermat_test size1 three1 test1
  · exact absurd (by rw [lq_eq (by norm_num) le2]; exact Nat.dvd_of_mod_eq_zero div2)
      (h6 17 (by norm_num) (by norm_num))
