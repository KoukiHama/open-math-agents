import OMAReductions.R_oeis_a302092_R1_H1_R1_H2_R1
import Mathlib

open OMA.S_oeis_a302092

theorem OMA.solution : OMA.R_oeis_a302092_R1_H1_R1_H2_R1.H1 := by
  intro x hlo hhi h
  rcases h with ⟨⟨n, hn⟩, hsemi⟩
  have bell_step : ∀ k, k.bell ≤ (k + 1).bell := by
    intro k
    rw [Nat.bell_succ]
    have hmem : (0 : ℕ) ∈ Finset.Iic k := Finset.mem_Iic.mpr (Nat.zero_le _)
    have hsum :=
      Finset.single_le_sum (f := fun i => Nat.choose k i * (k - i).bell)
        (fun i _ => Nat.zero_le _) hmem
    simpa using hsum
  have bell_from7 : ∀ t, 877 ≤ (7 + t).bell := by
    intro t
    induction t with
    | zero => decide +kernel
    | succ t ih =>
        exact Nat.le_trans ih (bell_step (7 + t))
  have bell_ge : ∀ k, 7 ≤ k → 877 ≤ k.bell := by
    intro k hk
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact bell_from7 t
  have rev_pos : ∀ b, 0 < b → 0 < reverseDigits b := by
    intro b hb
    unfold reverseDigits
    have hne : (Nat.digits 10 b) ≠ [] := by
      simpa [Nat.digits_eq_nil_iff_eq_zero] using hb.ne'
    have hlast := Nat.getLast_digit_ne_zero 10 hb.ne'
    rw [List.getLast_eq_head_reverse] at hlast
    cases h : (Nat.digits 10 b).reverse with
    | nil =>
        simp [List.reverse_eq_nil_iff] at h
        exact (hne h).elim
    | cons d ds =>
        have hd : d ≠ 0 := by simpa [h, List.head_cons] using hlast
        rw [Nat.ofDigits_cons]
        exact Nat.add_pos_left (Nat.pos_of_ne_zero hd) _
  by_cases h7 : 7 ≤ n
  · have hbell : 600 < n.bell := by
      have := bell_ge n h7
      omega
    have ha : 600 < a n := by
      unfold a
      have hb : 0 < n.bell := by omega
      have hr : 0 < reverseDigits n.bell := rev_pos _ hb
      have : n.bell ≤ n.bell * reverseDigits n.bell :=
        Nat.le_mul_of_pos_right _ hr
      omega
    rw [hn] at ha
    omega
  · have hn6 : n ≤ 6 := by omega
    have b3 : (3 : ℕ).bell = 5 := by decide +kernel
    have b4 : (4 : ℕ).bell = 15 := by decide +kernel
    have b5 : (5 : ℕ).bell = 52 := by decide +kernel
    have b6 : (6 : ℕ).bell = 203 := by decide +kernel
    interval_cases n
    · have : a 0 = 1 := by simp [a, reverseDigits, Nat.bell_zero]
      omega
    · have : a 1 = 1 := by simp [a, reverseDigits, Nat.bell_one]
      omega
    · have : a 2 = 4 := by simp [a, reverseDigits, Nat.bell_two]
      omega
    · have : a 3 = 25 := by simp [a, reverseDigits, b3]
      omega
    · have hx : x = 765 := by
        have : a 4 = 765 := by simp [a, reverseDigits, b4]; decide
        omega
      have hnot : ¬ IsSemiprime 765 := by
        unfold IsSemiprime
        decide +kernel
      exact (hnot (hx ▸ hsemi)).elim
    · have : a 5 = 1300 := by simp [a, reverseDigits, b5]; decide
      omega
    · have : a 6 = 61306 := by simp [a, reverseDigits, b6]; decide
      omega
