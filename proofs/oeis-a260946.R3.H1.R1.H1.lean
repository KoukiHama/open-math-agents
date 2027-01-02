import OMAReductions.R_oeis_a260946_R3_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a260946_R3_H1_R1.H1 := by
  intro p v hp hv h
  haveI : Fact p.Prime := ⟨hp⟩
  have hv0 : (v : ZMod p) ≠ 0 := by
    intro h0
    exact hv ((ZMod.natCast_eq_zero_iff v p).1 h0)
  have hpow : (v : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hv0
  have hpos : 0 < p - 1 := by
    have : 2 ≤ p := hp.two_le
    omega
  have hord : orderOf (v : ZMod p) = p - 1 :=
    orderOf_eq_of_pow_and_pow_div_prime hpos hpow h
  exact IsPrimitiveRoot.iff_orderOf.2 hord
