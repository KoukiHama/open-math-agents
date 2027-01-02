import OMAReductions.R_DubnerConjecture_dubner_conjecture_R1_H2_R2_H2_R1
import Mathlib

-- Credit: @Cameron-Lyons
-- Source: Harvey Dubner, Twin Prime Conjectures, Conjecture 4a
-- Source: https://oeis.org/A007534/a007534.pdf

open DubnerConjecture

private abbrev T (n : ℕ) : Prop := 1 < n ∧ n < 32761 ∧ n.gcd (Nat.factorial 180) = 1

private theorem P {n : ℕ} (h : T n) : n.Prime := by
  obtain ⟨h1, h2, hg⟩ := h
  by_contra h
  have := Nat.minFac_sq_le_self (by omega) h
  have hp := Nat.minFac_prime (show n ≠ 1 by omega)
  exact hp.not_dvd_one (hg ▸ Nat.dvd_gcd n.minFac_dvd (Nat.dvd_factorial hp.pos (by nlinarith)))

private abbrev W (p : ℕ) : Prop := T p ∧ (T (p - 2) ∨ T (p + 2))

private theorem Q {p : ℕ} (h : W p) : IsTwinPrime p := ⟨P h.1, h.2.imp P P⟩

private theorem C : ∀ i < 500, (30002 + 2 * i) % 6 ≠ 0 →
    (List.range' 191 5300).any (fun p => decide (W p ∧ W (30002 + 2 * i - p))) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_DubnerConjecture_dubner_conjecture_R1_H2_R2_H2_R1.H1 := by
  rintro n _ _ ⟨k, rfl⟩ _
  obtain ⟨p, _, h⟩ := List.any_eq_true.1 (C (k - 15001) (by omega) (by omega))
  obtain ⟨h, h'⟩ := of_decide_eq_true h
  exact ⟨p, _, Q h, Q h', by omega⟩
