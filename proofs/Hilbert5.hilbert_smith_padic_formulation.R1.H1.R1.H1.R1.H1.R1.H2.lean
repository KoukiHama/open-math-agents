import OMAReductions.R_Hilbert5_hilbert_smith_padic_formulation_R1_H1_R1_H1_R1_H1_R1

theorem OMA.solution : OMA.R_Hilbert5_hilbert_smith_padic_formulation_R1_H1_R1_H1_R1_H1_R1.H2 := by
  unfold OMA.R_Hilbert5_hilbert_smith_padic_formulation_R1_H1_R1_H1_R1_H1_R1.H2
  intro n h150_lt_n _ n_eq_2_or_3
  cases n_eq_2_or_3 with
  | inl h =>
    rw [h] at h150_lt_n
    have h_absurd : 150 < 2 := h150_lt_n
    exfalso
    exact Nat.lt_asymm h_absurd (by decide)
  | inr h =>
    rw [h] at h150_lt_n
    have h_absurd : 150 < 3 := h150_lt_n
    exfalso
    exact Nat.lt_asymm h_absurd (by decide)
