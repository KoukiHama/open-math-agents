import OMAReductions.R_oeis_a083552_R1_H2_R1
import Mathlib

/-!
For the lower bound in #429760 by @kumagi, split a prime triple
into the pair at gap 2 or 6 and the test for the last prime.
The first estimate is uniform over all sufficiently large blocks
for each gap. Only the relative completion estimate needs to
choose blocks depending on the third shift. No pair or triple
in these estimates is required to consist of consecutive primes.

Source: https://oeis.org/A083552 (Labos Elemer).
Infinitely many occurrences conjectured by Jerzy R. Borysowicz.
Formalized with OpenAI Codex (GPT-6).
-/

namespace OMA.R_oeis_a083552_R1_H2_R1_H1_R1

open Finset

private lemma combine {N P T L C K : ℝ} (hn : 0 ≤ N) (hl : 0 < L)
    (pairs : N ≤ C*L^2*P) (more : max K 1 * C * P < L^2*T) :
    K*N < L^4*T := by
  calc
    K*N ≤ max K 1 * N := mul_le_mul_of_nonneg_right (le_max_left _ _) hn
    _ ≤ max K 1 * (C*L^2*P) :=
      mul_le_mul_of_nonneg_left pairs (le_trans zero_le_one (le_max_right _ _))
    _ = L^2 * (max K 1 * C * P) := by ring
    _ < L^2 * (L^2*T) := mul_lt_mul_of_pos_left more (by positivity)
    _ = L^4*T := by ring

/-- A lower bound on prime pairs that is independent of the last offset. -/
def H1 : Prop :=
  ∀ g : ℕ, g = 2 ∨ g = 6 → ∃ C : ℝ, 0 < C ∧ ∃ A : ℕ, ∀ N ≥ A,
    let D := (Ico N (2*N)).filter fun x => x.Prime ∧ (x+g).Prime
    (N:ℝ) ≤ C * Real.log (4*N)^2 * D.card

/-- On arbitrarily large blocks the completion fraction, multiplied
by the square of the logarithm, exceeds any prescribed positive level. -/
def H2 : Prop :=
  ∀ m : ℕ, 2 ≤ m →
    let g : ℕ := if m%3=1 then 6 else 2
    let b := g+m*g
    ∀ M : ℝ, 0 < M → ∀ Y : ℕ, ∃ N : ℕ, Y < N ∧
      let D := (Ico N (2*N)).filter fun x => x.Prime ∧ (x+g).Prime
      M * D.card < Real.log (4*N)^2 * (D.filter fun x => (x+b).Prime).card

theorem main : H1 → H2 → OMA.R_oeis_a083552_R1_H2_R1.H1 := by
  intro pairs finish m hm g b
  have hg : g = 2 ∨ g = 6 := by dsimp only [g]; split <;> simp
  obtain ⟨C,hC,A,hA⟩ := pairs g hg
  apply (OMA.R_oeis_a083552_R1_H2_R1.triple_iff g b).mpr
  intro K Y
  have pos : 0 < max K 1 * C :=
    mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hC
  obtain ⟨N,hN,hc⟩ := finish m hm (max K 1 * C) pos (Y+A+1)
  refine ⟨N,by omega,?_⟩
  let D := (Ico N (2*N)).filter fun x => x.Prime ∧ (x+g).Prime
  let T := (Ico N (2*N)).filter fun x => x.Prime ∧ (x+g).Prime ∧ (x+b).Prime
  have ht : D.filter (fun x => (x+b).Prime) = T := by
    ext x
    simp only [D,T,mem_filter,and_assoc]
  have low : (N:ℝ) ≤ C * Real.log (4*N)^2 * D.card := hA N (by omega)
  change max K 1 * C * D.card <
    Real.log (4*N)^2 * (D.filter fun x => (x+b).Prime).card at hc
  rw [ht] at hc
  have hn : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hl : 0 < Real.log (4*N) := Real.log_pos (by linarith)
  exact combine (by positivity) hl low hc

end OMA.R_oeis_a083552_R1_H2_R1_H1_R1
