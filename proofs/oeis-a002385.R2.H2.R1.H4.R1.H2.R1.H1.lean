-- Credit: @CainMinami
import OMAReductions.R_oeis_a002385_R2_H2_R1_H4_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a002385_R2_H2_R1_H4_R1_H2_R1.H1 := by
  intro p hlo hhi _ _ _ _ hlen _ _
  have h1 : (Nat.digits 10 p).length = Nat.log 10 p + 1 :=
    Nat.length_digits 10 p (by decide) (by omega)
  have h2 : Nat.log 10 p < 3 :=
    Nat.log_lt_of_lt_pow (by omega) (by omega : p < 10 ^ 3)
  omega
