import OMAReductions.R_Erdos11_erdos_11_variants_not_four_dvd_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/- For each odd input check all possible square divisors up to 28 squared.
   One of the first four positive exponents always works. -/
set_option maxHeartbeats 4000000 in
private theorem oddRange : ∀ i : Fin 150,
    let m := 501 + 2 * i.val
    ∃ j : Fin 5, 0 < j.val ∧ 2 ^ j.val < m ∧
      m % 9 ≠ (2 : ℕ) ^ (j.val % 6) % 9 ∧
      ∀ d : Fin 29, 2 ≤ d.val → ¬ d.val * d.val ∣ m - 2 ^ j.val := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos11_erdos_11_variants_not_four_dvd_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro m lo hi parity _ _
  let i : Fin 150 := ⟨(m - 501) / 2, by omega⟩
  have e : 501 + 2 * i.val = m := by dsimp [i]; omega
  have h := oddRange i
  dsimp only at h
  rw [e] at h
  obtain ⟨j, pos, small, residue, checked⟩ := h
  refine ⟨j.val, pos, small, residue, ?_⟩
  intro p _ hp hd
  have le := Nat.le_of_dvd (Nat.sub_pos_of_lt small) hd
  have bound : p < 29 := by
    by_contra! big
    exact (by decide : ¬ (29 : ℕ) * 29 ≤ 800)
      ((Nat.mul_le_mul big big).trans (le.trans ((Nat.sub_le _ _).trans hi)))
  exact checked ⟨p, bound⟩ (by change 2 ≤ p; omega) hd
