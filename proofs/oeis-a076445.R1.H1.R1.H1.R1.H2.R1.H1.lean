import OMAReductions.R_oeis_a076445_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/- An odd prime divides one of the two linear terms exactly once,
   except at t = 560. There the quadratic has a single factor of 7. -/
private def factors : List ℕ :=
  [5, 227, 5, 11, 7, 5, 13, 37, 29, 19, 5, 7, 5, 23, 11,
   13, 7, 5, 7, 13, 5, 967, 5, 7, 61, 5, 491, 5, 13, 31,
   5, 499, 7, 17, 19, 5, 11, 5, 509, 7, 41, 13, 5, 11, 7,
   5, 7, 5, 131, 263, 5, 7, 5, 7, 11, 5, 29, 43, 11, 23,
   5, 17, 5, 547, 137, 7, 19, 5, 277, 11, 5, 13, 5, 281, 23,
   5, 11, 5, 17, 7, 5, 7, 23, 577, 13, 5, 7, 5, 7, 293,
   47, 11, 5, 7, 593, 5, 149, 5, 11, 601, 5, 17, 5, 607, 19,
   5, 13, 613, 307, 7, 5, 619, 5, 11, 7, 1249, 7, 5, 17, 13,
   5, 7, 5, 13, 11, 5, 641, 5, 7, 17, 5, 11, 13, 163, 653,
   5, 13, 5, 659, 661, 53, 83, 5, 23, 7, 5, 11, 5, 19, 7,
   5, 7, 5, 11, 683, 5, 1373, 11, 7, 691, 5, 19, 5, 7, 11,
   7, 23, 5, 11, 17, 5, 13, 5, 89, 23, 5, 179, 5, 719, 7,
   5, 181, 29, 727, 7, 5, 7, 5, 13, 23, 11, 7, 5, 7, 743,
   5, 373, 5, 7, 19, 5, 11, 5, 17, 37, 5, 761, 7, 11, 383,
   5, 29, 5, 193, 7, 31, 97, 5, 19, 7, 5, 1567, 5, 13, 19,
   5, 7, 5, 7, 37, 5, 17, 1601, 7, 11, 5, 13, 5, 809, 811,
   7, 11, 5, 19, 409, 5, 31, 5, 17, 7, 5, 829, 5, 13, 17,
   5, 7, 67, 23, 0, 5, 7, 5, 7, 53, 17, 13, 5, 7, 29,
   5, 17, 5, 431, 11, 5, 433, 5, 11, 13, 5, 19, 7, 877, 7,
   5, 41, 5, 13, 7, 71, 7, 5, 223, 19, 5, 7, 5, 7, 17]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem checkFactors : ∀ i : Fin 300,
    let t := 301 + i.val
    let p := factors.getD i.val 0
    t = 560 ∨ (p.Prime ∧ p ≠ 2 ∧
      ((p ∣ 3 * t + 1 ∧ ¬ p ^ 2 ∣ 3 * t + 1) ∨
       (p ∣ 3 * t + 2 ∧ ¬ p ^ 2 ∣ 3 * t + 2))) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a076445_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro t lo hi h
  let i : Fin 300 := ⟨t - 301, by omega⟩
  have e : 301 + i.val = t := by dsimp [i]; omega
  have fact := checkFactors i
  dsimp only at fact
  rw [e] at fact
  rcases fact with he | hp
  · rw [he] at h
    exact ((by decide : ¬ 7 ^ 2 ∣ 36 * 560 * (560 + 1) + 7)
      (h.2 7 (by decide) (by decide))).elim
  · exact ⟨factors.getD i.val 0, hp⟩
